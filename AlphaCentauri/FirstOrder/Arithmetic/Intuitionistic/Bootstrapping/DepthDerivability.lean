module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.Definability
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.DerivabilityCondition.D3
public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.DerivabilityRelation
public import AlphaCentauri.FirstOrder.Arithmetic.Model.Compactness

/-!
# Derivations of bounded depth from the axioms of `𝗛𝗔`

Derivability from the axioms of `𝗛𝗔` by derivations in which every formula has depth at most `n`,
inside a model of `𝗜𝚺₁`. It takes the place of the restricted provability of the source, which
bounds the axioms only.

- [Vis02]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

open HeytingArithmetic Bootstrapping.Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {a d₁ d₂ m n p q r s s' t w : V}

/-- The sequent with antecedent `s` and succedent `r` is derivable from axioms of `𝗛𝗔` by a
derivation in which every formula has depth at most `n`. -/
def DepthDerivableᵢ (n s r : V) : Prop :=
  ∃ a, (∀ x ∈ a, IsSentenceᵢ ℒₒᵣ x ∧ IsAxiom x) ∧ BoundedDerivableᵢ ℒₒᵣ n (s ∪ a) r

noncomputable def depthDerivableᵢ : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “n s r. ∃ a, (∀ x ∈' a, !(isSentenceᵢ ℒₒᵣ).sigma x ∧ !isAxiom x) ∧
    ∃ t, !unionDef t s a ∧ !(boundedDerivableᵢ ℒₒᵣ) n t r”

instance DepthDerivableᵢ.defined :
    𝚺ᴬ₁-Relation₃ (DepthDerivableᵢ : V → V → V → Prop) via depthDerivableᵢ := .mk fun v ↦ by
  simp [depthDerivableᵢ, DepthDerivableᵢ, BoundedDerivableᵢ.defined.df, IsAxiom.defined.df]

instance DepthDerivableᵢ.definable : 𝚺ᴬ₁-Relation₃ (DepthDerivableᵢ : V → V → V → Prop) :=
  DepthDerivableᵢ.defined.to_definable

/-- The formula saying of `n` that `π` is derivable from `σ` and axioms of `𝗛𝗔` by a derivation in
which every formula has depth at most `n`. -/
noncomputable def depthDerivabilityᵢ (σ π : Sentenceᵢ ℒₒᵣ) : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “n. ∃ s, !insertDef s ↑(Encodable.encode σ) 0 ∧ !depthDerivableᵢ n s ↑(Encodable.encode π)”

instance depthDerivabilityᵢ.defined (σ π : Sentenceᵢ ℒₒᵣ) :
    𝚺ᴬ₁-Predicate (fun n : V ↦ DepthDerivableᵢ n {⌜σ⌝} ⌜π⌝) via depthDerivabilityᵢ σ π :=
  .mk fun v ↦ by
    simp [depthDerivabilityᵢ, DepthDerivableᵢ.defined.df, Sentenceᵢ.quote_eq_encode,
      singleton_eq_insert, emptyset_def]

/-- Derivability from finitely many axioms of `𝗛𝗔` is derivability of some bounded depth. -/
theorem exists_derivableᵢ_iff_exists_depthDerivableᵢ :
    (∃ a, (∀ x ∈ a, IsSentenceᵢ ℒₒᵣ x ∧ IsAxiom x) ∧ Derivableᵢ ℒₒᵣ (s ∪ a) r) ↔
      ∃ n, DepthDerivableᵢ n s r := by
  simp only [derivableᵢ_iff_exists_boundedDerivableᵢ, DepthDerivableᵢ]
  tauto

theorem fefermanProvableᵢ_iff_exists_depthDerivableᵢ :
    FefermanProvableᵢ isAxiom.val p ↔ ∃ n, DepthDerivableᵢ n ∅ p := by
  rw [← exists_derivableᵢ_iff_exists_depthDerivableᵢ]
  simp [FefermanProvableᵢ]

lemma fefermanProvableᵢ_imp_iff_exists_depthDerivableᵢ :
    FefermanProvableᵢ isAxiom.val (p ^🡒 q) ↔ ∃ n, DepthDerivableᵢ n {p} q := by
  have e (a : V) : {p} ∪ a = insert p a := mem_ext <| by simp
  simp only [← exists_derivableᵢ_iff_exists_depthDerivableᵢ, e]
  constructor
  · rintro ⟨a, ha, h⟩
    have hp : IsFormulaᵢ ℒₒᵣ p ∧ IsFormulaᵢ ℒₒᵣ q := by simpa using h.isFormulaᵢ
    have hs : IsFormulaSetᵢ ℒₒᵣ (insert p a) := by simp [hp, h.isFormulaSetᵢ]
    use a, by simpa using ha
    exact (h.weakening hs fun x hx ↦ by simp [hx]).mp <| .initial hs (by simp)
  · rintro ⟨a, ha, h⟩
    exact ⟨a, by simpa using ha, h.impRight⟩

namespace DepthDerivableᵢ

lemma isFormulaSetᵢ (h : DepthDerivableᵢ n s r) : IsFormulaSetᵢ ℒₒᵣ s := by
  obtain ⟨a, -, h⟩ := h
  exact fun x hx ↦ h.derivableᵢ.isFormulaSetᵢ x (by simp [hx])

@[grind →]
lemma isFormulaᵢ (h : DepthDerivableᵢ n s r) : IsFormulaᵢ ℒₒᵣ r := by
  obtain ⟨a, -, h⟩ := h
  exact h.derivableᵢ.isFormulaᵢ

lemma depthᵢ_antecedent_le (h : DepthDerivableᵢ n s r) : ∀ x ∈ s, depthᵢ ℒₒᵣ x ≤ n := by
  obtain ⟨a, -, h⟩ := h
  exact fun x hx ↦ h.depthᵢ_antecedent_le x (by simp [hx])

@[grind →]
lemma depthᵢ_succedent_le (h : DepthDerivableᵢ n s r) : depthᵢ ℒₒᵣ r ≤ n := by
  obtain ⟨a, -, h⟩ := h
  exact h.depthᵢ_succedent_le

/-- Derivability of bounded depth is monotone in the bound and in the antecedent. -/
theorem weakening (hnm : n ≤ m) (hs : IsFormulaSetᵢ ℒₒᵣ s') (hsm : ∀ x ∈ s', depthᵢ ℒₒᵣ x ≤ m)
    (hss : s ⊆ s') (h : DepthDerivableᵢ n s r) : DepthDerivableᵢ m s' r := by
  obtain ⟨a, ha, h⟩ := h
  use a, ha
  have hsa := h.depthᵢ_antecedent_le
  apply (h.mono hnm).weakening
  · intro x hx
    exact (mem_cup_iff.mp hx).elim (hs x) fun hx ↦ (ha x hx).1.isFormulaᵢ
  · intro x hx
    exact (mem_cup_iff.mp hx).elim (hsm x) fun hx ↦ (hsa x (by simp [hx])).trans hnm
  · intro x hx
    exact mem_cup_iff.mpr <| (mem_cup_iff.mp hx).imp (hss ·) id

@[grind →]
lemma mono (hnm : n ≤ m) (h : DepthDerivableᵢ n s r) : DepthDerivableᵢ m s r :=
  h.weakening hnm h.isFormulaSetᵢ (fun x hx ↦ (h.depthᵢ_antecedent_le x hx).trans hnm) (by simp)

/-- Every rule of `LJ` whose conclusion consists of formulas of depth at most `n` holds for
derivability of depth at most `n`. -/
theorem of_step (hs : IsFormulaSetᵢ ℒₒᵣ s) (hr : IsFormulaᵢ ℒₒᵣ r)
    (hsn : ∀ x ∈ s, depthᵢ ℒₒᵣ x ≤ n) (hrn : depthᵢ ℒₒᵣ r ≤ n)
    (h : Stepᵢ ℒₒᵣ (fun _ s r ↦ DepthDerivableᵢ n s r) s r p q 0 0) : DepthDerivableᵢ n s r := by
  let ι := {a : V // ∀ x ∈ a, (IsSentenceᵢ ℒₒᵣ x ∧ IsAxiom x) ∧ depthᵢ ℒₒᵣ x ≤ n}
  let D (a : ι) (_ s r : V) : Prop := BoundedDerivableᵢ ℒₒᵣ n (s ∪ a) r
  have : Nonempty ι := ⟨∅, by simp⟩
  have hD : Directed (· ≤ ·) D := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    use ⟨a ∪ b, fun x hx ↦ (mem_cup_iff.mp hx).elim (ha x) (hb x)⟩
    constructor
    · intro _ s r h
      have e : s ∪ (a ∪ b) = s ∪ a ∪ b := mem_ext <| by simp [or_assoc]
      change BoundedDerivableᵢ ℒₒᵣ n (s ∪ (a ∪ b)) r
      rw [e]
      exact h.union (fun x hx ↦ (hb x hx).1.1.isFormulaᵢ) fun x hx ↦ (hb x hx).2
    · intro _ s r h
      have e : s ∪ (a ∪ b) = s ∪ b ∪ a := mem_ext fun x ↦ by simp only [mem_cup_iff]; tauto
      change BoundedDerivableᵢ ℒₒᵣ n (s ∪ (a ∪ b)) r
      rw [e]
      exact h.union (fun x hx ↦ (ha x hx).1.1.isFormulaᵢ) fun x hx ↦ (ha x hx).2
  have hB (s r : V) : DepthDerivableᵢ n s r → ∃ a d, D a d s r := by
    rintro ⟨a, ha, h⟩
    exact ⟨⟨a, fun x hx ↦ ⟨ha x hx, h.depthᵢ_antecedent_le x (by simp [hx])⟩⟩, 0, h⟩
  obtain ⟨⟨a, ha⟩, e₁, e₂, h⟩ := Stepᵢ.exists_of_directed hD <|
    Stepᵢ.mono (D := fun _ ↦ DepthDerivableᵢ n) (D' := fun _ s r ↦ ∃ a d, D a d s r) hB hB h
  obtain ⟨p', q', h⟩ := h.union (D := fun _ ↦ BoundedDerivableᵢ ℒₒᵣ n) <|
    setShiftᵢ_eq_self fun x hx ↦ (ha x hx).1.1.shift_eq
  use a, fun x hx ↦ (ha x hx).1
  apply BoundedDerivableᵢ.of_step _ hr _ hrn h
  · intro x hx
    exact (mem_cup_iff.mp hx).elim (hs x) fun hx ↦ (ha x hx).1.1.isFormulaᵢ
  · intro x hx
    exact (mem_cup_iff.mp hx).elim (hsn x) fun hx ↦ (ha x hx).2

lemma initial (hs : IsFormulaSetᵢ ℒₒᵣ s) (hsn : ∀ x ∈ s, depthᵢ ℒₒᵣ x ≤ n) (h : r ∈ s) :
    DepthDerivableᵢ n s r :=
  of_step (p := 0) (q := 0) hs (hs r h) hsn (hsn r h) (.initial h)

lemma of_isAxiom (hr : IsSentenceᵢ ℒₒᵣ r) (h : IsAxiom r) (hrn : depthᵢ ℒₒᵣ r ≤ n) :
    DepthDerivableᵢ n ∅ r := by
  have e (x : V) (hx : x ∈ ({r} : V)) : x = r := by simpa using hx
  use {r}, fun x hx ↦ e x hx ▸ ⟨hr, h⟩
  have hs : IsFormulaSetᵢ ℒₒᵣ (∅ ∪ {r} : V) := by simpa using hr.isFormulaᵢ
  have hsn : ∀ x ∈ (∅ ∪ {r} : V), depthᵢ ℒₒᵣ x ≤ n := by simpa
  exact .of_step (p := 0) (q := 0) (d₁ := 0) (d₂ := 0) hs hr.isFormulaᵢ hsn hrn
    (.initial (by simp))

lemma falsum (hs : IsFormulaSetᵢ ℒₒᵣ s) (hsn : ∀ x ∈ s, depthᵢ ℒₒᵣ x ≤ n)
    (hr : IsFormulaᵢ ℒₒᵣ r) (hrn : depthᵢ ℒₒᵣ r ≤ n) (h : ^⊥ ∈ s) : DepthDerivableᵢ n s r :=
  of_step (p := 0) (q := 0) hs hr hsn hrn (.falsum h)

@[grind →]
lemma shift (h : DepthDerivableᵢ n s r) :
    DepthDerivableᵢ n (setShiftᵢ ℒₒᵣ s) (shiftᵢ ℒₒᵣ r) := by
  apply of_step (IsFormulaSetᵢ.setShiftᵢ_iff.mpr h.isFormulaSetᵢ) h.isFormulaᵢ.shift _ _
    (.shift rfl rfl h)
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_setShiftᵢ_iff.mp hx
    simpa using h.depthᵢ_antecedent_le y hy
  · simpa using h.depthᵢ_succedent_le

/-- The cut rule for derivability of bounded depth. -/
theorem cut (h₁ : DepthDerivableᵢ n s p) (h₂ : DepthDerivableᵢ n (insert p s) r) :
    DepthDerivableᵢ n s r :=
  of_step (q := 0) h₁.isFormulaSetᵢ h₂.isFormulaᵢ h₁.depthᵢ_antecedent_le h₂.depthᵢ_succedent_le
    (.cut h₁ h₂)

@[grind .]
lemma andRight (h₁ : DepthDerivableᵢ n s p) (h₂ : DepthDerivableᵢ n s q) :
    DepthDerivableᵢ n s (p ^⋏ q) := by
  apply of_step h₁.isFormulaSetᵢ (by simp [h₁.isFormulaᵢ, h₂.isFormulaᵢ])
    h₁.depthᵢ_antecedent_le _ (.andRight rfl h₁ h₂)
  simp [h₁.isFormulaᵢ.isUFormulaᵢ, h₂.isFormulaᵢ.isUFormulaᵢ, h₁.depthᵢ_succedent_le,
    h₂.depthᵢ_succedent_le]

@[grind →]
lemma andLeft (h : p ^⋏ q ∈ s) (hd : DepthDerivableᵢ n (insert p (insert q s)) r) :
    DepthDerivableᵢ n s r := by
  have hs := hd.isFormulaSetᵢ
  have hsn := hd.depthᵢ_antecedent_le
  simp only [mem_bitInsert_iff, forall_eq_or_imp, IsFormulaSetᵢ.insert_iff] at hs hsn
  exact of_step hs.2.2 hd.isFormulaᵢ hsn.2.2 hd.depthᵢ_succedent_le (.andLeft h hd)

@[grind .]
lemma impRight (hn : depthᵢ ℒₒᵣ (p ^🡒 q) ≤ n) (h : DepthDerivableᵢ n (insert p s) q) :
    DepthDerivableᵢ n s (p ^🡒 q) := by
  have hs := h.isFormulaSetᵢ
  have hsn := h.depthᵢ_antecedent_le
  simp only [mem_bitInsert_iff, forall_eq_or_imp, IsFormulaSetᵢ.insert_iff] at hs hsn
  exact of_step hs.2 (by simp [hs.1, h.isFormulaᵢ]) hsn.2 hn (.impRight rfl h)

@[grind →]
lemma impLeft (h : p ^🡒 q ∈ s) (h₁ : DepthDerivableᵢ n s p)
    (h₂ : DepthDerivableᵢ n (insert q s) r) : DepthDerivableᵢ n s r :=
  of_step h₁.isFormulaSetᵢ h₂.isFormulaᵢ h₁.depthᵢ_antecedent_le h₂.depthᵢ_succedent_le
    (.impLeft h h₁ h₂)

@[grind →]
lemma negLeft (h : p ^🡒 ^⊥ ∈ s) (hp : DepthDerivableᵢ n s p) : DepthDerivableᵢ n s ^⊥ := by
  apply impLeft h hp
  exact initial (by simp [hp.isFormulaSetᵢ]) (by simpa using hp.depthᵢ_antecedent_le) (by simp)

@[grind .]
lemma allRight (hp : IsSemiformulaᵢ ℒₒᵣ 1 p) (hn : depthᵢ ℒₒᵣ (^∀ p) ≤ n)
    (h : DepthDerivableᵢ n (setShiftᵢ ℒₒᵣ s) (freeᵢ ℒₒᵣ p)) : DepthDerivableᵢ n s (^∀ p) := by
  apply of_step (q := 0) (IsFormulaSetᵢ.setShiftᵢ_iff.mp h.isFormulaSetᵢ) (by simpa using hp) _ hn
    (.allRight rfl h)
  intro x hx
  simpa using h.depthᵢ_antecedent_le _ <| mem_setShiftᵢ_iff.mpr ⟨x, hx, rfl⟩

@[grind →]
lemma allLeft (h : ^∀ p ∈ s) (ht : IsTerm ℒₒᵣ t)
    (hd : DepthDerivableᵢ n (insert (substs1ᵢ ℒₒᵣ t p) s) r) : DepthDerivableᵢ n s r := by
  have hs := hd.isFormulaSetᵢ
  have hsn := hd.depthᵢ_antecedent_le
  simp only [mem_bitInsert_iff, forall_eq_or_imp, IsFormulaSetᵢ.insert_iff] at hs hsn
  exact of_step hs.2 hd.isFormulaᵢ hsn.2 hd.depthᵢ_succedent_le (.allLeft h ht hd)

lemma mp (h₁ : DepthDerivableᵢ n s (p ^🡒 q)) (h₂ : DepthDerivableᵢ n s p) :
    DepthDerivableᵢ n s q := by
  have hpq : IsFormulaᵢ ℒₒᵣ p ∧ IsFormulaᵢ ℒₒᵣ q := by simpa using h₁.isFormulaᵢ
  have hd := h₁.depthᵢ_succedent_le
  have hq : depthᵢ ℒₒᵣ q ≤ n := by
    rw [depthᵢ_imp hpq.1.isUFormulaᵢ hpq.2.isUFormulaᵢ] at hd
    exact (le_max_right _ _).trans <| le_self_add.trans hd
  have hs : IsFormulaSetᵢ ℒₒᵣ (insert (p ^🡒 q) s) := by simp [hpq, h₁.isFormulaSetᵢ]
  have hsn : ∀ x ∈ insert (p ^🡒 q) s, depthᵢ ℒₒᵣ x ≤ n := by
    simpa [hd] using h₁.depthᵢ_antecedent_le
  apply h₁.cut <| of_step hs hpq.2 hsn hq <| .impLeft (p := p) (q := q) (by simp) _ _
  · exact h₂.weakening le_rfl hs hsn fun x hx ↦ by simp [hx]
  · exact initial (by simp [hpq, h₁.isFormulaSetᵢ]) (by simpa [hq] using hsn) (by simp)

lemma specialize (h : DepthDerivableᵢ n s (^∀ p)) (ht : IsTerm ℒₒᵣ t) :
    DepthDerivableᵢ n s (substs1ᵢ ℒₒᵣ t p) := by
  have hp : IsSemiformulaᵢ ℒₒᵣ 1 p := by simpa using h.isFormulaᵢ
  have hd := h.depthᵢ_succedent_le
  have hpn : depthᵢ ℒₒᵣ (substs1ᵢ ℒₒᵣ t p) ≤ n := by
    rw [depthᵢ_all hp.isUFormulaᵢ] at hd
    rw [depthᵢ_substs1ᵢ ht hp]
    exact le_self_add.trans hd
  have hs : IsFormulaSetᵢ ℒₒᵣ (insert (^∀ p) s) := by simp [hp, h.isFormulaSetᵢ]
  have hsn : ∀ x ∈ insert (^∀ p) s, depthᵢ ℒₒᵣ x ≤ n := by
    simpa [hd] using h.depthᵢ_antecedent_le
  apply h.cut <| of_step hs (hp.substs1 ht) hsn hpn <| .allLeft (p := p) (by simp) ht _
  exact initial (by simp [hp, hp.substs1 ht, h.isFormulaSetᵢ]) (by simpa [hpn] using hsn) (by simp)

@[simp, grind =]
lemma and_iff : DepthDerivableᵢ n s (p ^⋏ q) ↔ DepthDerivableᵢ n s p ∧ DepthDerivableᵢ n s q := by
  constructor
  · intro h
    have hpq : IsFormulaᵢ ℒₒᵣ p ∧ IsFormulaᵢ ℒₒᵣ q := by simpa using h.isFormulaᵢ
    have hd := h.depthᵢ_succedent_le
    have hd' : depthᵢ ℒₒᵣ p ≤ n ∧ depthᵢ ℒₒᵣ q ≤ n := by
      rwa [depthᵢ_and hpq.1.isUFormulaᵢ hpq.2.isUFormulaᵢ, max_le_iff] at hd
    have hs := h.isFormulaSetᵢ
    have hsn := h.depthᵢ_antecedent_le
    have h' (r : V) (hr : r = p ∨ r = q) :
        DepthDerivableᵢ n (insert p (insert q (insert (p ^⋏ q) s))) r :=
      initial (by simp [hpq, hs]) (by simpa [hd, hd'] using hsn) (by simp; tauto)
    constructor
    · exact h.cut <| of_step (by simp [hpq, hs]) hpq.1 (by simpa [hd] using hsn) hd'.1 <|
        .andLeft (by simp) <| h' p <| .inl rfl
    · exact h.cut <| of_step (by simp [hpq, hs]) hpq.2 (by simpa [hd] using hsn) hd'.2 <|
        .andLeft (by simp) <| h' q <| .inr rfl
  · intro ⟨h₁, h₂⟩
    have hp := h₁.isFormulaᵢ
    have hq := h₂.isFormulaᵢ
    apply of_step h₁.isFormulaSetᵢ (by simp [hp, hq]) h₁.depthᵢ_antecedent_le _
      (.andRight rfl h₁ h₂)
    rw [depthᵢ_and hp.isUFormulaᵢ hq.isUFormulaᵢ]
    exact max_le h₁.depthᵢ_succedent_le h₂.depthᵢ_succedent_le

/-- The antecedent `⊤` can be left out if the bound is not `0`. -/
lemma singleton_quote_verum_iff (hn : 1 ≤ n) :
    DepthDerivableᵢ n {⌜(⊤ : Sentenceᵢ ℒₒᵣ)⌝} r ↔ DepthDerivableᵢ n ∅ r := by
  have hd : depthᵢ ℒₒᵣ (⌜(⊤ : Sentenceᵢ ℒₒᵣ)⌝ : V) ≤ n := by simpa using hn
  constructor
  · have h : DepthDerivableᵢ n ∅ (⌜(⊤ : Sentenceᵢ ℒₒᵣ)⌝ : V) :=
      of_step (by simp) (by simp) (by simp) hd <| .impRight (p := ^⊥) (q := ^⊥) (by simp) <|
        initial (by simp) (by simp) (by simp)
    intro h'
    exact h.cut <| by rwa [singleton_eq_insert] at h'
  · exact weakening le_rfl (by simp) (by simpa using hd) (by simp)

/-- Derivability of bounded depth is closed under the substitution of terms for free variables. -/
theorem fvSubst (hw : IsSemitermVec ℒₒᵣ (len w) 0 w) (h : DepthDerivableᵢ n s r) :
    DepthDerivableᵢ n (fvSubstImageᵢ ℒₒᵣ w s) (fvSubstᵢ ℒₒᵣ w r) := by
  obtain ⟨a, ha, h⟩ := h
  use a, ha
  simpa [fvSubstImageᵢ_eq_self fun x hx ↦ (ha x hx).1] using h.fvSubst hw

lemma isDerivabilityᵢ (n : V) : IsDerivabilityᵢ n (DepthDerivableᵢ n) where
  definable := by definability
  isFormulaSetᵢ := isFormulaSetᵢ
  isFormulaᵢ := isFormulaᵢ
  of_step := of_step
  fvSubst := fvSubst

end DepthDerivableᵢ

/-! ### `𝚺ᴬ₁`-completeness -/

universe u

/-- Every theorem of `𝗛𝗔` is derivable, in all models of `𝗜𝚺₁`, by derivations of some standard
depth. -/
lemma exists_forall_depthDerivableᵢ_of_provable {σ : Sentenceᵢ ℒₒᵣ} (h : 𝗛𝗔 ⊢ σ) :
    ∃ m : ℕ, ∀ (V : Type u) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (n : V), ↑m ≤ n →
      DepthDerivableᵢ n ∅ ⌜σ⌝ := by
  obtain ⟨m, hm⟩ : ∃ m, DepthDerivableᵢ m ∅ (⌜σ⌝ : ℕ) :=
    fefermanProvableᵢ_iff_exists_depthDerivableᵢ.mp <|
      fefermanProvableᵢ_formula_iff (T := 𝗛𝗔) |>.mpr h
  use m
  intro V _ _ n hn
  have h := nat_extention_sigmaOne V (σ := depthDerivableᵢ.val ⇜ ![↑m, ‘0’, ⌜σ⌝])
    (depthDerivableᵢ.sigma_prop.rew _) <| by
    simpa [Semiformula.eval_substs, emptyset_def] using hm
  exact .mono hn <| by simpa [Semiformula.eval_substs, emptyset_def] using h

/-- A nonstandard bound on the depth suffices for all theorems of `𝗛𝗔`. -/
lemma DepthDerivableᵢ.isHeytingTheoryᵢ (hn : IsNonstandardElement n) (hs : IsFormulaSetᵢ ℒₒᵣ s)
    (hsn : ∀ x ∈ s, depthᵢ ℒₒᵣ x ≤ n) : IsHeytingTheoryᵢ (DepthDerivableᵢ n s) where
  definable := by definability
  isFormulaᵢ h := h.isFormulaᵢ
  mp := .mp
  specialize := .specialize
  of_provable h := by
    obtain ⟨m, hm⟩ := exists_forall_depthDerivableᵢ_of_provable h
    exact (hm V n (hn m).le).weakening le_rfl hs hsn (by simp)

/-- The formula saying of `n :> v` that `φ` is derivable at the numerals of `v` by derivations of
depth at most `n` if it is true at `v`. -/
private noncomputable def sigma1Completeness {k : ℕ} (φ : ArithmeticSemisentence k) :
    ArithmeticSemisentence (k + 1) :=
  φ ⇜ (fun i ↦ #i.succ) 🡒
    ∃¹ (ssnumsᵢ.val ⇜ (#0 :> ⌜φⁱ⌝ :> fun i ↦ #i.succ.succ) ⋏ depthDerivableᵢ.val ⇜ ![#1, ‘0’, #0])

private lemma models_sigma1Completeness_iff {k : ℕ} {φ : ArithmeticSemisentence k}
    {v : Fin k → V} : V ⊧/(n :> v) (sigma1Completeness φ) ↔
      (V ⊧/v φ → DepthDerivableᵢ n ∅ (substNumeralsᵢ ⌜φⁱ⌝ v)) := by
  simp [sigma1Completeness, Semiformula.eval_substs, Function.comp_def, Matrix.comp_vecCons',
    emptyset_def, Matrix.constant_eq_singleton, Matrix.empty_eq]

/-- Formalized `𝚺ᴬ₁`-completeness of `𝗛𝗔` by derivations of bounded depth: a bound depending on the
formula only suffices for its true instances. The class is that of `Hierarchy`, which contains the
formulas with bounded quantifiers. -/
theorem exists_forall_depthDerivableᵢ_of_models_sigma1 {k : ℕ} {φ : ArithmeticSemisentence k}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) :
    ∃ m : ℕ, ∀ (V : Type u) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (n : V) (v : Fin k → V),
      ↑m ≤ n → V ⊧/v φ → DepthDerivableᵢ n ∅ (substNumeralsᵢ ⌜φⁱ⌝ v) := by
  obtain ⟨m, hm⟩ := exists_forall_of_isNonstandardElement.{u} (T := 𝗜𝚺₁)
    (φ := sigma1Completeness φ) fun M _ _ _ n v hn ↦ models_sigma1Completeness_iff.mpr <|
      ProvableAtᵢ.of_models_sigma1 (DepthDerivableᵢ.isHeytingTheoryᵢ hn (by simp) (by simp)) hφ v
  exact ⟨m, fun V _ _ n v hn ↦ models_sigma1Completeness_iff.mp <| hm V n v hn⟩

end FFL.FirstOrder.Arithmetic.Bootstrapping
