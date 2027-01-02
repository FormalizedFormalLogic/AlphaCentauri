module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.StandardProvabilityAt
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.Syntax.Proof.Closure
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.Syntax.Proof.FvSubst

/-!
# Derivability from assumptions over a represented set of axioms

Derivability in `LJ` on codes, inside a model of `𝗜𝚺₁`, from a coded finite set of formulas and
finitely many sentences represented by an arithmetical formula. With no assumptions it is
`FefermanProvableᵢ`.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- `p` is derivable in `LJ` from `s` and finitely many sentences satisfying `τ`. -/
def FefermanDerivableᵢ (τ : ArithmeticSemisentence 1) (s p : V) : Prop :=
  ∃ a : V, (∀ x ∈ a, IsSentenceᵢ ℒₒᵣ x ∧ V ⊧/![x] τ) ∧ Derivableᵢ ℒₒᵣ (a ∪ s) p

noncomputable def fefermanDerivableᵢ (τ : 𝚺ᴬ₁.Semisentence 1) : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “s p. ∃ a, (∀ x ∈' a, !(isSentenceᵢ ℒₒᵣ).sigma x ∧ !τ x) ∧
    ∃ t, !unionDef t a s ∧ !(derivableᵢ ℒₒᵣ) t p”

instance FefermanDerivableᵢ.defined (τ : 𝚺ᴬ₁.Semisentence 1) :
    𝚺ᴬ₁-Relation[V] FefermanDerivableᵢ τ.val via fefermanDerivableᵢ τ :=
  .mk fun v ↦ by simp [fefermanDerivableᵢ, FefermanDerivableᵢ]

instance FefermanDerivableᵢ.definable (τ : 𝚺ᴬ₁.Semisentence 1) :
    𝚺ᴬ₁-Relation[V] FefermanDerivableᵢ τ.val := (FefermanDerivableᵢ.defined τ).to_definable

/-- instance for definability tactic -/
instance FefermanDerivableᵢ.definable' (τ : 𝚺ᴬ₁.Semisentence 1) :
    𝚺ᴬ_[0 + 1]-Relation[V] FefermanDerivableᵢ τ.val := FefermanDerivableᵢ.definable τ

lemma models_fefermanDerivableᵢ_iff (τ : 𝚺ᴬ₁.Semisentence 1) {v : Fin 2 → V} :
    V ⊧/v (fefermanDerivableᵢ τ).val ↔ FefermanDerivableᵢ τ.val (v 0) (v 1) :=
  (FefermanDerivableᵢ.defined τ).iff

variable {τ τ' : ArithmeticSemisentence 1} {p q r s t u : V}

@[grind =]
lemma fefermanDerivableᵢ_empty_iff : FefermanDerivableᵢ τ ∅ p ↔ FefermanProvableᵢ τ p := by
  simp [FefermanDerivableᵢ, FefermanProvableᵢ]

namespace FefermanDerivableᵢ

private lemma union_insert (a s p : V) : a ∪ insert p s = insert p (a ∪ s) :=
  mem_ext fun x ↦ by grind [mem_cup_iff, mem_bitInsert_iff]

private lemma setShiftᵢ_union_eq {a : V} (ha : ∀ x ∈ a, IsSentenceᵢ ℒₒᵣ x ∧ V ⊧/![x] τ) (s : V) :
    setShiftᵢ ℒₒᵣ (a ∪ s) = a ∪ setShiftᵢ ℒₒᵣ s := by
  rw [setShiftᵢ_union, setShiftᵢ_eq_self fun x hx ↦ (ha x hx).1.shift_eq]

private lemma isFormulaSetᵢ_union {a : V} (ha : ∀ x ∈ a, IsSentenceᵢ ℒₒᵣ x ∧ V ⊧/![x] τ)
    (hs : IsFormulaSetᵢ ℒₒᵣ s) : IsFormulaSetᵢ ℒₒᵣ (a ∪ s) := fun x hx ↦
  (mem_cup_iff.mp hx).elim (fun h ↦ (ha x h).1.isFormulaᵢ) (hs x)

@[grind →]
lemma isFormulaSetᵢ (h : FefermanDerivableᵢ τ s p) : IsFormulaSetᵢ ℒₒᵣ s := by
  obtain ⟨a, _, d⟩ := h
  exact fun x hx ↦ d.isFormulaSetᵢ x (mem_cup_iff.mpr <| .inr hx)

@[grind →]
lemma isFormulaᵢ (h : FefermanDerivableᵢ τ s p) : IsFormulaᵢ ℒₒᵣ p := by
  obtain ⟨_, _, d⟩ := h
  exact d.isFormulaᵢ

private lemma of_premise
    (h : ∀ a : V, (∀ x ∈ a, IsSentenceᵢ ℒₒᵣ x ∧ V ⊧/![x] τ) → Derivableᵢ ℒₒᵣ (a ∪ s) p →
      Derivableᵢ ℒₒᵣ (a ∪ t) q) (h₁ : FefermanDerivableᵢ τ s p) : FefermanDerivableᵢ τ t q := by
  obtain ⟨a, ha, d⟩ := h₁
  exact ⟨a, ha, h a ha d⟩

private lemma of_premises {s₁ s₂ p₁ p₂ : V}
    (h : ∀ a : V, (∀ x ∈ a, IsSentenceᵢ ℒₒᵣ x ∧ V ⊧/![x] τ) → Derivableᵢ ℒₒᵣ (a ∪ s₁) p₁ →
      Derivableᵢ ℒₒᵣ (a ∪ s₂) p₂ → Derivableᵢ ℒₒᵣ (a ∪ t) q)
    (h₁ : FefermanDerivableᵢ τ s₁ p₁) (h₂ : FefermanDerivableᵢ τ s₂ p₂) :
    FefermanDerivableᵢ τ t q := by
  have hs₁ := h₁.isFormulaSetᵢ
  have hs₂ := h₂.isFormulaSetᵢ
  obtain ⟨a₁, ha₁, d₁⟩ := h₁
  obtain ⟨a₂, ha₂, d₂⟩ := h₂
  have ha : ∀ x ∈ a₁ ∪ a₂, IsSentenceᵢ ℒₒᵣ x ∧ V ⊧/![x] τ := fun x hx ↦
    (mem_cup_iff.mp hx).elim (ha₁ x) (ha₂ x)
  use a₁ ∪ a₂, ha
  apply h _ ha
  · exact .weakening (isFormulaSetᵢ_union ha hs₁) (fun x hx ↦ by grind [mem_cup_iff]) d₁
  · exact .weakening (isFormulaSetᵢ_union ha hs₂) (fun x hx ↦ by grind [mem_cup_iff]) d₂

lemma of_derivableᵢ (h : Derivableᵢ ℒₒᵣ s p) : FefermanDerivableᵢ τ s p :=
  ⟨∅, by simp, by simpa using h⟩

lemma of_provable (hs : IsFormulaSetᵢ ℒₒᵣ s) (h : FefermanProvableᵢ τ p) :
    FefermanDerivableᵢ τ s p := by
  obtain ⟨a, ha, d⟩ := h
  exact ⟨a, ha, .weakening (isFormulaSetᵢ_union ha hs) (fun x hx ↦ mem_cup_iff.mpr <| .inl hx) d⟩

lemma mono (h : ∀ x : V, IsSentenceᵢ ℒₒᵣ x → V ⊧/![x] τ → V ⊧/![x] τ') :
    FefermanDerivableᵢ τ s p → FefermanDerivableᵢ τ' s p := by
  rintro ⟨a, ha, d⟩
  exact ⟨a, fun x hx ↦ ⟨(ha x hx).1, h x (ha x hx).1 (ha x hx).2⟩, d⟩

@[grind .]
lemma initial (hs : IsFormulaSetᵢ ℒₒᵣ s) (h : p ∈ s) : FefermanDerivableᵢ τ s p :=
  of_derivableᵢ <| .initial hs h

lemma falsum (hp : IsFormulaᵢ ℒₒᵣ p) (h : FefermanDerivableᵢ τ s ^⊥) :
    FefermanDerivableᵢ τ s p := by
  exact of_premise (fun a ha d ↦
    d.cut <| .falsum (by simp [d.isFormulaSetᵢ]) hp (by simp)) h

lemma weakening (hs : IsFormulaSetᵢ ℒₒᵣ s) (h : t ⊆ s) (hd : FefermanDerivableᵢ τ t p) :
    FefermanDerivableᵢ τ s p :=
  of_premise (fun _ ha d ↦ .weakening (isFormulaSetᵢ_union ha hs)
    (fun _ hx ↦ mem_cup_iff.mpr <| (mem_cup_iff.mp hx).imp id (h ·)) d) hd

lemma weakening_insert (hq : IsFormulaᵢ ℒₒᵣ q) (h : FefermanDerivableᵢ τ s p) :
    FefermanDerivableᵢ τ (insert q s) p :=
  h.weakening (by simp [hq, h.isFormulaSetᵢ]) fun x hx ↦ by simp [hx]

lemma cut (h₁ : FefermanDerivableᵢ τ s p) (h₂ : FefermanDerivableᵢ τ (insert p s) r) :
    FefermanDerivableᵢ τ s r :=
  of_premises (fun a _ d₁ d₂ ↦ d₁.cut (by rwa [← union_insert])) h₁ h₂

lemma cut_of_subset (h : FefermanDerivableᵢ τ (insert p s) r) (hst : s ⊆ t)
    (hp : FefermanDerivableᵢ τ t p) : FefermanDerivableᵢ τ t r :=
  hp.cut <| h.weakening (by simp [hp.isFormulaᵢ, hp.isFormulaSetᵢ]) fun x hx ↦ by
    rcases mem_bitInsert_iff.mp hx with rfl | hx
    · simp
    · simp [hst hx]

lemma cut_singleton (h : FefermanDerivableᵢ τ {p} r) (hp : FefermanDerivableᵢ τ s p) :
    FefermanDerivableᵢ τ s r :=
  cut_of_subset (by rwa [singleton_eq_insert] at h) (fun x hx ↦ by simp at hx) hp

lemma shift (h : FefermanDerivableᵢ τ s p) :
    FefermanDerivableᵢ τ (setShiftᵢ ℒₒᵣ s) (shiftᵢ ℒₒᵣ p) :=
  of_premise (fun a ha d ↦ by rw [← setShiftᵢ_union_eq ha]; exact d.shift) h

lemma andRight (h₁ : FefermanDerivableᵢ τ s p) (h₂ : FefermanDerivableᵢ τ s q) :
    FefermanDerivableᵢ τ s (p ^⋏ q) :=
  of_premises (fun _ _ d₁ d₂ ↦ d₁.andRight d₂) h₁ h₂

lemma impRight (h : FefermanDerivableᵢ τ (insert p s) q) :
    FefermanDerivableᵢ τ s (p ^🡒 q) :=
  of_premise (fun a _ d ↦ .impRight (by rwa [← union_insert])) h

lemma mp (h₁ : FefermanDerivableᵢ τ s (p ^🡒 q)) (h₂ : FefermanDerivableᵢ τ s p) :
    FefermanDerivableᵢ τ s q :=
  of_premises (fun _ _ d₁ d₂ ↦ d₁.mp d₂) h₁ h₂

lemma and_left (h : FefermanDerivableᵢ τ s (p ^⋏ q)) : FefermanDerivableᵢ τ s p := by
  have hpq : IsFormulaᵢ ℒₒᵣ p ∧ IsFormulaᵢ ℒₒᵣ q := by simpa using h.isFormulaᵢ
  exact of_premise (fun a ha d ↦ d.cut <| .andLeft (p := p) (q := q) (by simp) <|
    .initial (by simp [hpq, d.isFormulaSetᵢ]) (by simp)) h

lemma and_right (h : FefermanDerivableᵢ τ s (p ^⋏ q)) : FefermanDerivableᵢ τ s q := by
  have hpq : IsFormulaᵢ ℒₒᵣ p ∧ IsFormulaᵢ ℒₒᵣ q := by simpa using h.isFormulaᵢ
  exact of_premise (fun a ha d ↦ d.cut <| .andLeft (p := p) (q := q) (by simp) <|
    .initial (by simp [hpq, d.isFormulaSetᵢ]) (by simp)) h

lemma orRight₁ (hq : IsFormulaᵢ ℒₒᵣ q) (h : FefermanDerivableᵢ τ s p) :
    FefermanDerivableᵢ τ s (p ^⋎ q) :=
  of_premise (fun _ _ d ↦ d.orRight₁ hq) h

lemma orRight₂ (hp : IsFormulaᵢ ℒₒᵣ p) (h : FefermanDerivableᵢ τ s q) :
    FefermanDerivableᵢ τ s (p ^⋎ q) :=
  of_premise (fun _ _ d ↦ d.orRight₂ hp) h

lemma orLeft (h₁ : FefermanDerivableᵢ τ (insert p s) r)
    (h₂ : FefermanDerivableᵢ τ (insert q s) r) :
    FefermanDerivableᵢ τ (insert (p ^⋎ q) s) r := by
  have hp : IsFormulaᵢ ℒₒᵣ p := by grind
  have hq : IsFormulaᵢ ℒₒᵣ q := by grind
  apply of_premises _ (h₁.weakening_insert (q := p ^⋎ q) (by simp [hp, hq]))
    (h₂.weakening_insert (q := p ^⋎ q) (by simp [hp, hq]))
  intro a ha d₁ d₂
  have e (x : V) : a ∪ insert (p ^⋎ q) (insert x s) =
      insert x (a ∪ insert (p ^⋎ q) s) := by
    simp only [union_insert]
    exact mem_ext fun y ↦ by grind [mem_bitInsert_iff]
  rw [e] at d₁ d₂
  exact .orLeft (by simp) d₁ d₂

lemma allRight (hp : IsSemiformulaᵢ ℒₒᵣ 1 p)
    (h : FefermanDerivableᵢ τ (setShiftᵢ ℒₒᵣ s) (freeᵢ ℒₒᵣ p)) : FefermanDerivableᵢ τ s (^∀ p) :=
  of_premise (fun _ ha d ↦ .allRight hp (by rwa [setShiftᵢ_union_eq ha])) h

lemma specialize (h : FefermanDerivableᵢ τ s (^∀ p)) (hu : IsTerm ℒₒᵣ u) :
    FefermanDerivableᵢ τ s (substs1ᵢ ℒₒᵣ u p) :=
  of_premise (fun _ _ d ↦ d.specialize hu) h

lemma exsRight (hp : IsSemiformulaᵢ ℒₒᵣ 1 p) (hu : IsTerm ℒₒᵣ u)
    (h : FefermanDerivableᵢ τ s (substs1ᵢ ℒₒᵣ u p)) : FefermanDerivableᵢ τ s (^∃ p) :=
  of_premise (fun _ _ d ↦ d.exsRight hp hu) h

lemma exsLeft (hp : IsSemiformulaᵢ ℒₒᵣ 1 p)
    (h : FefermanDerivableᵢ τ (insert (freeᵢ ℒₒᵣ p) (setShiftᵢ ℒₒᵣ s)) (shiftᵢ ℒₒᵣ r)) :
    FefermanDerivableᵢ τ (insert (^∃ p) s) r := by
  apply of_premise _ (h.weakening_insert (q := shiftᵢ ℒₒᵣ (^∃ p)) (by simpa using hp))
  intro a ha d
  apply Derivableᵢ.exsLeft (p := p) (by simp)
  have e : a ∪ insert (shiftᵢ ℒₒᵣ (^∃ p))
        (insert (freeᵢ ℒₒᵣ p) (setShiftᵢ ℒₒᵣ s)) =
      insert (freeᵢ ℒₒᵣ p) (setShiftᵢ ℒₒᵣ (a ∪ insert (^∃ p) s)) := by
    rw [setShiftᵢ_union_eq ha, setShiftᵢ_insert]
    simp only [union_insert]
    exact mem_ext fun y ↦ by grind [mem_bitInsert_iff]
  rwa [← e]

lemma fvSubst (hu : IsSemitermVec ℒₒᵣ (len u) 0 u) (h : FefermanDerivableᵢ τ s p) :
    FefermanDerivableᵢ τ (fvSubstImageᵢ ℒₒᵣ u s) (fvSubstᵢ ℒₒᵣ u p) :=
  of_premise (fun a ha d ↦ by
    simpa [fvSubstImageᵢ_union, fvSubstImageᵢ_eq_self fun x hx ↦ (ha x hx).1] using d.fvSubst hu) h

/-- Cut for a coded finite set of formulas. -/
lemma cut_set {τ : 𝚺ᴬ₁.Semisentence 1} (hs : IsFormulaSetᵢ ℒₒᵣ s)
    (h : ∀ x ∈ t, FefermanDerivableᵢ τ.val s x) (hp : FefermanDerivableᵢ τ.val t p) :
    FefermanDerivableᵢ τ.val s p := by
  have key : ∀ t', t' ⊆ t →
      ∃ u, (∀ x ∈ u, x ∈ t ∧ x ∉ t') ∧ FefermanDerivableᵢ τ.val (s ∪ u) p := by
    intro t'
    induction t' using insert_induction_sigmaOne with
    | hP => definability
    | hempty =>
      have ht := hp.isFormulaSetᵢ
      exact fun _ ↦ ⟨t, by simp, hp.weakening
        (fun x hx ↦ (mem_cup_iff.mp hx).elim (hs x) (ht x)) fun x hx ↦ mem_cup_iff.mpr <| .inr hx⟩
    | hinsert x t' _ ih =>
      intro hsub
      obtain ⟨u, hu, d⟩ := ih fun y hy ↦ hsub (by simp [hy])
      have hx : x ∈ t := hsub (by simp)
      have hx' := (h x hx).isFormulaᵢ
      have hu' : IsFormulaSetᵢ ℒₒᵣ (s ∪ bitRemove x u) := fun y hy ↦
        d.isFormulaSetᵢ y <| by grind [mem_cup_iff, mem_bitRemove_iff]
      use bitRemove x u, by grind [mem_bitRemove_iff, mem_bitInsert_iff]
      apply cut ((h x hx).weakening hu' fun y hy ↦ mem_cup_iff.mpr <| .inl hy)
      exact d.weakening (by simp [hx', hu']) fun y hy ↦ by
        grind [mem_cup_iff, mem_bitRemove_iff, mem_bitInsert_iff]
  obtain ⟨u, hu, d⟩ := key t fun _ h ↦ h
  exact d.weakening hs fun x hx ↦ by grind [mem_cup_iff]

end FefermanDerivableᵢ

/-! ### Instances of standard formulas at coded terms -/

section

variable {k l m n : ℕ}

/-- The instance of `φ` at the coded terms `t` is derivable from `s` and sentences satisfying
`τ`. -/
def FefermanDerivableAtᵢ (τ : ArithmeticSemisentence 1) (s : V) (φ : Semisentenceᵢ ℒₒᵣ k)
    (t : Fin k → V) : Prop :=
  FefermanDerivableᵢ τ s (substᵢ ℒₒᵣ (matrixToVec t) ⌜φ⌝)

namespace FefermanDerivableAtᵢ

variable {τ : 𝚺ᴬ₁.Semisentence 1} {s : V} {t : Fin n → V}

lemma of_allClosure {φ : Semisentenceᵢ ℒₒᵣ n} (ht : ∀ i, IsTerm ℒₒᵣ (t i))
    (h : FefermanDerivableᵢ τ.val s ⌜∀¹* φ⌝) : FefermanDerivableAtᵢ τ.val s φ t := by
  obtain ⟨a, ha, d⟩ := h
  use a, ha
  apply substᵢ_of_qqAlls (P := Derivableᵢ ℒₒᵣ _) (by definability)
    (fun _ _ _ ht d ↦ d.specialize ht) (Sentenceᵢ.quote_isSemiformulaᵢ φ)
    (IsSemitermVec.matrixToVec ht)
  have e : (Rewriting.emb (∀¹* φ) : Propositionᵢ ℒₒᵣ) = ∀¹* (Rewriting.emb φ) := by simp
  rwa [Sentenceᵢ.quote_def, e, Semiformulaᵢ.quote_allClosure] at d

variable (H : ∀ σ : Sentenceᵢ ℒₒᵣ, 𝗛𝗔 ⊢ σ → FefermanProvableᵢ τ.val (⌜σ⌝ : V))

include H

lemma of_models_sigma1 (hs : IsFormulaSetᵢ ℒₒᵣ s) {φ : ArithmeticSemisentence n}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) {v : Fin n → V} (h : V ⊧/v φ) :
    FefermanDerivableAtᵢ τ.val s φⁱ fun i ↦ Arithmetic.numeral (v i) :=
  .of_provable hs <| FefermanProvableAtᵢ.of_models_sigma1 H hφ v h

/-- A consequence of `𝗜𝚺₁` between instances, when the conclusion is `𝚺ᴬ₁`. -/
lemma of_models (ht : ∀ i, IsTerm ℒₒᵣ (t i)) {φ ψ : ArithmeticSemisentence n}
    (hψ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ψ)
    (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (v : Fin n → M), M ⊧/v φ → M ⊧/v ψ)
    (hφ : FefermanDerivableAtᵢ τ.val s φⁱ t) : FefermanDerivableAtᵢ τ.val s ψⁱ t := by
  have h₁ : FefermanDerivableAtᵢ τ.val s (φⁱ 🡒 ψⁱ) t := by
    apply of_allClosure ht
    exact .of_provable (FefermanDerivableᵢ.isFormulaSetᵢ hφ) <| H _ <|
      HeytingArithmetic.provable_imp_of_models hψ h
  rw [FefermanDerivableAtᵢ, Sentenceᵢ.quote_imp,
    substᵢ_imp (Sentenceᵢ.quote_isUFormulaᵢ _) (Sentenceᵢ.quote_isUFormulaᵢ _)] at h₁
  exact h₁.mp hφ

omit H in
lemma rename_iff (ht : ∀ i, IsTerm ℒₒᵣ (t i)) {φ : ArithmeticSemisentence k} (f : Fin k → Fin n) :
    FefermanDerivableAtᵢ τ.val s (φ ⇜ fun i ↦ #(f i))ⁱ t ↔
      FefermanDerivableAtᵢ τ.val s φⁱ (t ∘ f) := by
  rw [FefermanDerivableAtᵢ, Rewriting.subst, Semiformula.toIntuitionistic_rew, ← Rewriting.subst,
    substᵢ_matrixToVec_quote_rename _ _ ht]
  rfl

omit H in
lemma and {φ ψ : ArithmeticSemisentence n} (h₁ : FefermanDerivableAtᵢ τ.val s φⁱ t)
    (h₂ : FefermanDerivableAtᵢ τ.val s ψⁱ t) : FefermanDerivableAtᵢ τ.val s (φ ⋏ ψ)ⁱ t := by
  rw [FefermanDerivableAtᵢ, Semiformula.toIntuitionistic_and, Sentenceᵢ.quote_and,
    substᵢ_and (Sentenceᵢ.quote_isUFormulaᵢ _) (Sentenceᵢ.quote_isUFormulaᵢ _)]
  exact FefermanDerivableᵢ.andRight h₁ h₂

variable {φ : ArithmeticSemisentence k} {φ₁ : ArithmeticSemisentence l}
  {ψ : ArithmeticSemisentence m} (f : Fin k → Fin n) (f₁ : Fin l → Fin n) (g : Fin m → Fin n)

omit f f₁ in
/-- A theorem of `𝗜𝚺₁` at some of the terms `t`. -/
lemma of_models₀ (hs : IsFormulaSetᵢ ℒₒᵣ s) (ht : ∀ i, IsTerm ℒₒᵣ (t i))
    (hψ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ψ)
    (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (v : Fin n → M), M ⊧/(v ∘ g) ψ) :
    FefermanDerivableAtᵢ τ.val s ψⁱ (t ∘ g) := by
  apply (rename_iff ht g).mp
  apply of_models H ht (hψ.rew _) (φ := ⊤)
  · intro M _ _ v _
    simpa [Semiformula.eval_substs, Function.comp_def] using h M v
  · rw [FefermanDerivableAtᵢ, Semiformula.toIntuitionistic_verum, Sentenceᵢ.quote_verum,
      substᵢ_imp (by simp) (by simp), substᵢ_falsum]
    exact .impRight <| .initial (by simp [hs]) (by simp)

/-- A consequence of `𝗜𝚺₁` between instances at some of the terms `t`. -/
lemma of_models₁ (ht : ∀ i, IsTerm ℒₒᵣ (t i)) (hψ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ψ)
    (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (v : Fin n → M),
      M ⊧/(v ∘ f) φ → M ⊧/(v ∘ g) ψ)
    (hφ : FefermanDerivableAtᵢ τ.val s φⁱ (t ∘ f)) :
    FefermanDerivableAtᵢ τ.val s ψⁱ (t ∘ g) := by
  apply (rename_iff ht g).mp
  apply of_models H ht (hψ.rew _) (φ := φ ⇜ fun i ↦ #(f i)) _ ((rename_iff ht f).mpr hφ)
  intro M _ _ v
  simpa [Semiformula.eval_substs, Function.comp_def] using h M v

lemma of_models₂ (ht : ∀ i, IsTerm ℒₒᵣ (t i)) (hψ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ψ)
    (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (v : Fin n → M),
      M ⊧/(v ∘ f) φ → M ⊧/(v ∘ f₁) φ₁ → M ⊧/(v ∘ g) ψ)
    (hφ : FefermanDerivableAtᵢ τ.val s φⁱ (t ∘ f))
    (hφ₁ : FefermanDerivableAtᵢ τ.val s φ₁ⁱ (t ∘ f₁)) :
    FefermanDerivableAtᵢ τ.val s ψⁱ (t ∘ g) := by
  apply (rename_iff ht g).mp
  apply of_models H ht (hψ.rew _) (φ := (φ ⇜ fun i ↦ #(f i)) ⋏ (φ₁ ⇜ fun i ↦ #(f₁ i))) _
    (((rename_iff ht f).mpr hφ).and ((rename_iff ht f₁).mpr hφ₁))
  intro M _ _ v
  simpa [Semiformula.eval_substs, Function.comp_def] using h M v

lemma of_models₃ {l₂ : ℕ} {φ₂ : ArithmeticSemisentence l₂} (f₂ : Fin l₂ → Fin n)
    (ht : ∀ i, IsTerm ℒₒᵣ (t i)) (hψ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ψ)
    (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (v : Fin n → M),
      M ⊧/(v ∘ f) φ → M ⊧/(v ∘ f₁) φ₁ → M ⊧/(v ∘ f₂) φ₂ → M ⊧/(v ∘ g) ψ)
    (hφ : FefermanDerivableAtᵢ τ.val s φⁱ (t ∘ f))
    (hφ₁ : FefermanDerivableAtᵢ τ.val s φ₁ⁱ (t ∘ f₁))
    (hφ₂ : FefermanDerivableAtᵢ τ.val s φ₂ⁱ (t ∘ f₂)) :
    FefermanDerivableAtᵢ τ.val s ψⁱ (t ∘ g) := by
  apply of_models₂ H id f₂ g ht hψ _
    (((rename_iff ht f).mpr hφ).and ((rename_iff ht f₁).mpr hφ₁)) hφ₂
  intro M _ _ v
  simpa [Semiformula.eval_substs, Function.comp_def] using h M v

lemma of_models₄ {l₂ l₃ : ℕ} {φ₂ : ArithmeticSemisentence l₂} {φ₃ : ArithmeticSemisentence l₃}
    (f₂ : Fin l₂ → Fin n) (f₃ : Fin l₃ → Fin n)
    (ht : ∀ i, IsTerm ℒₒᵣ (t i)) (hψ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ψ)
    (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (v : Fin n → M),
      M ⊧/(v ∘ f) φ → M ⊧/(v ∘ f₁) φ₁ → M ⊧/(v ∘ f₂) φ₂ → M ⊧/(v ∘ f₃) φ₃ → M ⊧/(v ∘ g) ψ)
    (hφ : FefermanDerivableAtᵢ τ.val s φⁱ (t ∘ f))
    (hφ₁ : FefermanDerivableAtᵢ τ.val s φ₁ⁱ (t ∘ f₁))
    (hφ₂ : FefermanDerivableAtᵢ τ.val s φ₂ⁱ (t ∘ f₂))
    (hφ₃ : FefermanDerivableAtᵢ τ.val s φ₃ⁱ (t ∘ f₃)) :
    FefermanDerivableAtᵢ τ.val s ψⁱ (t ∘ g) := by
  apply of_models₃ H id f₂ g f₃ ht hψ _
    (((rename_iff ht f).mpr hφ).and ((rename_iff ht f₁).mpr hφ₁)) hφ₂ hφ₃
  intro M _ _ v
  simpa [Semiformula.eval_substs, Function.comp_def] using h M v

lemma conj (hs : IsFormulaSetᵢ ℒₒᵣ s) (ht : ∀ i, IsTerm ℒₒᵣ (t i)) {k : ℕ}
    {φ : Fin k → ArithmeticSemisentence n} (h : ∀ i, FefermanDerivableAtᵢ τ.val s (φ i)ⁱ t) :
    FefermanDerivableAtᵢ τ.val s (Matrix.conj φ)ⁱ t := by
  induction k with
  | zero => exact of_models₀ H (ψ := ⊤) id hs ht (by simp) (by simp)
  | succ k ih => exact (h 0).and (ih (φ := Matrix.vecTail φ) fun i ↦ h i.succ)

end FefermanDerivableAtᵢ

end

end FFL.FirstOrder.Arithmetic.Bootstrapping
