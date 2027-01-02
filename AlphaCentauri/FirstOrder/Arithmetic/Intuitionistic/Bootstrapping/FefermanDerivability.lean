module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.DerivabilityRelation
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

open HeytingArithmetic Theoryᵢ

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

private lemma of_step (hs : IsFormulaSetᵢ ℒₒᵣ s) (hr : IsFormulaᵢ ℒₒᵣ r)
    (h : Stepᵢ ℒₒᵣ (fun _ ↦ FefermanDerivableᵢ τ) s r p q 0 0) : FefermanDerivableᵢ τ s r := by
  let ι := {a : V // ∀ x ∈ a, IsSentenceᵢ ℒₒᵣ x ∧ V ⊧/![x] τ}
  let D (a : ι) (_ s r : V) : Prop := Derivableᵢ ℒₒᵣ (s ∪ a) r
  have : Nonempty ι := ⟨∅, by simp⟩
  have hD : Directed (· ≤ ·) D := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    have hab : ∀ x ∈ a ∪ b, IsSentenceᵢ ℒₒᵣ x ∧ V ⊧/![x] τ := fun x hx ↦
      (mem_cup_iff.mp hx).elim (ha x) (hb x)
    have key {c s r : V} (hc : c ⊆ a ∪ b) (d : Derivableᵢ ℒₒᵣ (s ∪ c) r) :
        Derivableᵢ ℒₒᵣ (s ∪ (a ∪ b)) r := by
      apply d.weakening
      · intro x hx
        exact (mem_cup_iff.mp hx).elim (fun hx ↦ d.isFormulaSetᵢ x <| by simp [hx])
          fun hx ↦ (hab x hx).1.isFormulaᵢ
      · exact fun x hx ↦ mem_cup_iff.mpr <| (mem_cup_iff.mp hx).imp id (hc ·)
    exact ⟨⟨a ∪ b, hab⟩, fun _ _ _ ↦ key fun x hx ↦ mem_cup_iff.mpr <| .inl hx,
      fun _ _ _ ↦ key fun x hx ↦ mem_cup_iff.mpr <| .inr hx⟩
  have hB (s r : V) : FefermanDerivableᵢ τ s r → ∃ a d, D a d s r := by
    rintro ⟨a, ha, h⟩
    rw [union_comm] at h
    exact ⟨⟨a, ha⟩, 0, h⟩
  obtain ⟨⟨a, ha⟩, _, _, h⟩ := Stepᵢ.exists_of_directed hD <|
    Stepᵢ.mono (D' := fun _ s r ↦ ∃ a d, D a d s r) hB hB h
  obtain ⟨_, _, h⟩ := h.union (D := fun _ ↦ Derivableᵢ ℒₒᵣ) <|
    setShiftᵢ_eq_self fun x hx ↦ (ha x hx).1.shift_eq
  obtain ⟨_, _, _, h⟩ := Stepᵢ.exists_of_directed (ι := Unit)
    (D := fun _ ↦ DerivationOfᵢ ℒₒᵣ) (directed_of_isDirected_le fun _ _ _ ↦ le_rfl) <|
    Stepᵢ.mono (D' := fun _ s r ↦ ∃ (_ : Unit) (d : V), DerivationOfᵢ ℒₒᵣ d s r)
      (fun _ _ ⟨d, hd⟩ ↦ ⟨(), d, hd⟩) (fun _ _ ⟨d, hd⟩ ↦ ⟨(), d, hd⟩) h
  rw [union_comm] at h
  exact ⟨a, ha, _, derivationOfᵢ_iff.mpr ⟨_, _, _, _, rfl, isFormulaSetᵢ_union ha hs, hr, h⟩⟩

lemma isDerivabilityᵢ (τ : 𝚺ᴬ₁.Semisentence 1) (n : V) :
    IsDerivabilityᵢ n (FefermanDerivableᵢ τ.val) where
  definable := FefermanDerivableᵢ.definable τ
  isFormulaSetᵢ := isFormulaSetᵢ
  isFormulaᵢ := isFormulaᵢ
  of_step hs hr _ _ := of_step hs hr
  fvSubst := fvSubst

/-- Cut for a coded finite set of formulas. -/
lemma cut_set {τ : 𝚺ᴬ₁.Semisentence 1} (hs : IsFormulaSetᵢ ℒₒᵣ s)
    (h : ∀ x ∈ t, FefermanDerivableᵢ τ.val s x) (hp : FefermanDerivableᵢ τ.val t p) :
    FefermanDerivableᵢ τ.val s p :=
  (isDerivabilityᵢ τ (s + t + p)).cut_set hs
    (fun x hx ↦ (depthᵢ_le_self x).trans <| (lt_of_mem hx).le.trans <|
      le_self_add.trans le_self_add)
    (fun x hx ↦ (depthᵢ_le_self x).trans <| (lt_of_mem hx).le.trans <|
      le_add_self.trans le_self_add)
    ((depthᵢ_le_self p).trans le_add_self) h hp

lemma isHeytingTheoryᵢ {τ : 𝚺ᴬ₁.Semisentence 1}
    (H : ∀ σ : Sentenceᵢ ℒₒᵣ, 𝗛𝗔 ⊢ σ → FefermanProvableᵢ τ.val (⌜σ⌝ : V))
    (hs : IsFormulaSetᵢ ℒₒᵣ s) : IsHeytingTheoryᵢ (FefermanDerivableᵢ τ.val s) where
  definable := by definability
  isFormulaᵢ := isFormulaᵢ
  mp := mp
  specialize := specialize
  of_provable h := of_provable hs (H _ h)

end FefermanDerivableᵢ

/-! ### Instances of standard formulas at coded terms -/

section

variable {k l m n : ℕ} {ι : Type*} {P : V → Prop}

lemma ProvableAtTermsᵢ.rename_iff {t : Fin n → V} (ht : ∀ i, IsTerm ℒₒᵣ (t i))
    {φ : ArithmeticSemisentence k} (f : Fin k → Fin n) :
    ProvableAtTermsᵢ P (φ ⇜ fun i ↦ #(f i))ⁱ t ↔ ProvableAtTermsᵢ P φⁱ (t ∘ f) := by
  rw [ProvableAtTermsᵢ, Rewriting.subst, Semiformula.toIntuitionistic_rew, ← Rewriting.subst,
    substᵢ_matrixToVec_quote_rename _ _ ht]
  rfl

namespace IsHeytingTheoryᵢ

variable (H : IsHeytingTheoryᵢ P)

include H

lemma of_models_sigma1 {φ : ArithmeticSemisentence n} (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ)
    {v : Fin n → V} (h : V ⊧/v φ) :
    ProvableAtTermsᵢ P φⁱ fun i ↦ Arithmetic.numeral (v i) :=
  ProvableAtᵢ.of_models_sigma1 H hφ v h

private lemma at_mp {t : Fin n → V} (ht : ∀ i, IsTerm ℒₒᵣ (t i)) {φ ψ : Semisentenceᵢ ℒₒᵣ n}
    (h : 𝗛𝗔 ⊢ ∀¹* (φ 🡒 ψ)) (hφ : ProvableAtTermsᵢ P φ t) : ProvableAtTermsᵢ P ψ t := by
  have h := ProvableAtTermsᵢ.of_allClosure H.specialize (IsSemitermVec.matrixToVec ht)
    (H.of_provable h)
  rw [ProvableAtTermsᵢ, Sentenceᵢ.quote_imp,
    substᵢ_imp (Sentenceᵢ.quote_isUFormulaᵢ _) (Sentenceᵢ.quote_isUFormulaᵢ _)] at h
  exact H.mp h hφ

private lemma at_and {t : Fin n → V} (ht : ∀ i, IsTerm ℒₒᵣ (t i)) {φ ψ : Semisentenceᵢ ℒₒᵣ n}
    (h₁ : ProvableAtTermsᵢ P φ t) (h₂ : ProvableAtTermsᵢ P ψ t) :
    ProvableAtTermsᵢ P (φ ⋏ ψ) t := by
  have h := H.at_mp ht (φ := φ) (ψ := ψ 🡒 φ ⋏ ψ) (provable_allClosure_imp_imp_iff.mp <|
    provable_allClosure_imp_iff_kripke.mpr fun _ _ _ _ _ h ↦ h) h₁
  rw [ProvableAtTermsᵢ, Sentenceᵢ.quote_imp,
    substᵢ_imp (Sentenceᵢ.quote_isUFormulaᵢ _) (Sentenceᵢ.quote_isUFormulaᵢ _)] at h
  exact H.mp h h₂

variable [Finite ι] {t : ι → V}
  {φ : ArithmeticSemisentence k} {φ₁ : ArithmeticSemisentence l} {ψ : ArithmeticSemisentence m}
  (f : Fin k → ι) (f₁ : Fin l → ι) (g : Fin m → ι)

/-- A consequence of `𝗜𝚺₁` between instances at some of the terms `t`, when the conclusion is
`𝚺ᴬ₁`. -/
lemma of_models₁ (ht : ∀ i, IsTerm ℒₒᵣ (t i)) (hψ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ψ)
    (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (v : ι → M),
      M ⊧/(v ∘ f) φ → M ⊧/(v ∘ g) ψ)
    (hφ : ProvableAtTermsᵢ P φⁱ (t ∘ f)) : ProvableAtTermsᵢ P ψⁱ (t ∘ g) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨t, rfl⟩ : ∃ t' : Fin n → V, t = t' ∘ e := ⟨t ∘ e.symm, by simp [Function.comp_assoc]⟩
  replace ht : ∀ i, IsTerm ℒₒᵣ (t i) := fun i ↦ by simpa using ht (e.symm i)
  apply (ProvableAtTermsᵢ.rename_iff ht (e ∘ g)).mp
  apply H.at_mp ht _ <| (ProvableAtTermsᵢ.rename_iff ht (e ∘ f)).mpr hφ
  apply provable_imp_of_models (hψ.rew _)
  intro M _ _ v
  simpa [Semiformula.eval_substs, Function.comp_def] using h M (v ∘ e)

omit f f₁ in
/-- A theorem of `𝗜𝚺₁` at some of the terms `t`. -/
lemma of_models₀ (ht : ∀ i, IsTerm ℒₒᵣ (t i)) (hψ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ψ)
    (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (v : ι → M), M ⊧/(v ∘ g) ψ) :
    ProvableAtTermsᵢ P ψⁱ (t ∘ g) :=
  H.of_models₁ (φ := (⊤ : ArithmeticSemisentence 0)) (fun i ↦ i.elim0) g ht hψ
    (fun M _ _ v _ ↦ h M v) (H.of_models_sigma1 (v := ![]) (by simp) (by simp))

omit [Finite ι] in
private lemma and_rename (ht : ∀ i, IsTerm ℒₒᵣ (t i)) (hφ : ProvableAtTermsᵢ P φⁱ (t ∘ f))
    (hφ₁ : ProvableAtTermsᵢ P φ₁ⁱ (t ∘ f₁)) :
    ProvableAtTermsᵢ P ((φ ⇜ fun i ↦ #(Fin.castAdd l i)) ⋏ (φ₁ ⇜ fun i ↦ #(Fin.natAdd k i)))ⁱ
      (t ∘ Fin.addCases f f₁) := by
  have h (i) : IsTerm ℒₒᵣ ((t ∘ Fin.addCases f f₁ : Fin (k + l) → V) i) := ht _
  rw [Semiformula.toIntuitionistic_and]
  apply H.at_and h
  · apply (ProvableAtTermsᵢ.rename_iff h _).mpr
    simpa [Function.comp_def] using hφ
  · apply (ProvableAtTermsᵢ.rename_iff h _).mpr
    simpa [Function.comp_def] using hφ₁

lemma of_models₂ (ht : ∀ i, IsTerm ℒₒᵣ (t i)) (hψ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ψ)
    (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (v : ι → M),
      M ⊧/(v ∘ f) φ → M ⊧/(v ∘ f₁) φ₁ → M ⊧/(v ∘ g) ψ)
    (hφ : ProvableAtTermsᵢ P φⁱ (t ∘ f)) (hφ₁ : ProvableAtTermsᵢ P φ₁ⁱ (t ∘ f₁)) :
    ProvableAtTermsᵢ P ψⁱ (t ∘ g) := by
  apply H.of_models₁ _ g ht hψ _ (H.and_rename f f₁ ht hφ hφ₁)
  intro M _ _ v
  simpa [Semiformula.eval_substs, Function.comp_def] using h M v

lemma of_models₃ {l₂ : ℕ} {φ₂ : ArithmeticSemisentence l₂} (f₂ : Fin l₂ → ι)
    (ht : ∀ i, IsTerm ℒₒᵣ (t i)) (hψ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ψ)
    (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (v : ι → M),
      M ⊧/(v ∘ f) φ → M ⊧/(v ∘ f₁) φ₁ → M ⊧/(v ∘ f₂) φ₂ → M ⊧/(v ∘ g) ψ)
    (hφ : ProvableAtTermsᵢ P φⁱ (t ∘ f)) (hφ₁ : ProvableAtTermsᵢ P φ₁ⁱ (t ∘ f₁))
    (hφ₂ : ProvableAtTermsᵢ P φ₂ⁱ (t ∘ f₂)) : ProvableAtTermsᵢ P ψⁱ (t ∘ g) := by
  apply H.of_models₂ _ f₂ g ht hψ _ (H.and_rename f f₁ ht hφ hφ₁) hφ₂
  intro M _ _ v
  simpa [Semiformula.eval_substs, Function.comp_def] using h M v

lemma of_models₄ {l₂ l₃ : ℕ} {φ₂ : ArithmeticSemisentence l₂} {φ₃ : ArithmeticSemisentence l₃}
    (f₂ : Fin l₂ → ι) (f₃ : Fin l₃ → ι)
    (ht : ∀ i, IsTerm ℒₒᵣ (t i)) (hψ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ψ)
    (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (v : ι → M),
      M ⊧/(v ∘ f) φ → M ⊧/(v ∘ f₁) φ₁ → M ⊧/(v ∘ f₂) φ₂ → M ⊧/(v ∘ f₃) φ₃ → M ⊧/(v ∘ g) ψ)
    (hφ : ProvableAtTermsᵢ P φⁱ (t ∘ f)) (hφ₁ : ProvableAtTermsᵢ P φ₁ⁱ (t ∘ f₁))
    (hφ₂ : ProvableAtTermsᵢ P φ₂ⁱ (t ∘ f₂)) (hφ₃ : ProvableAtTermsᵢ P φ₃ⁱ (t ∘ f₃)) :
    ProvableAtTermsᵢ P ψⁱ (t ∘ g) := by
  apply H.of_models₃ _ f₂ g f₃ ht hψ _ (H.and_rename f f₁ ht hφ hφ₁) hφ₂ hφ₃
  intro M _ _ v
  simpa [Semiformula.eval_substs, Function.comp_def] using h M v

omit [Finite ι] in
lemma conj {t : Fin n → V} (ht : ∀ i, IsTerm ℒₒᵣ (t i)) {k : ℕ}
    {φ : Fin k → ArithmeticSemisentence n} (h : ∀ i, ProvableAtTermsᵢ P (φ i)ⁱ t) :
    ProvableAtTermsᵢ P (Matrix.conj φ)ⁱ t := by
  induction k with
  | zero => exact H.of_models₀ (ψ := ⊤) id ht (by simp) (by simp)
  | succ k ih =>
    have h := H.at_and ht (h 0) (ih (φ := Matrix.vecTail φ) fun i ↦ h i.succ)
    rwa [← Semiformula.toIntuitionistic_and] at h

end IsHeytingTheoryᵢ

/-- The instance of `φ` at the coded terms `t` is derivable from `s` and sentences satisfying
`τ`. -/
abbrev FefermanDerivableAtᵢ (τ : ArithmeticSemisentence 1) (s : V) (φ : Semisentenceᵢ ℒₒᵣ k)
    (t : Fin k → V) : Prop :=
  ProvableAtTermsᵢ (FefermanDerivableᵢ τ s) φ t

end

end FFL.FirstOrder.Arithmetic.Bootstrapping
