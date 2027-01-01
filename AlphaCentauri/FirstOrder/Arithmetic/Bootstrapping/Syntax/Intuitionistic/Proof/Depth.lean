module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Intuitionistic.FvSubst

/-!
# Coded derivations of `LJ` of bounded depth

Derivability in `LJ` on codes by derivations in which every formula has depth at most `n`. Such a
derivation is given by a finite set of coded derivations that contains the premises of its elements.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.Encodable] [L.LORDefinable]

variable {C d m n p q r s s' t u w d₁ d₂ : V}

/-! ### Transformations of a rule -/

namespace Stepᵢ

/-- The premises of a rule in a directed union are in one member of it. -/
lemma exists_of_directed {ι : Type*} [Nonempty ι] {D : ι → V → V → V → Prop}
    (hD : Directed (· ≤ ·) D) (h : Stepᵢ L (fun _ s r ↦ ∃ i d, D i d s r) s r p q d₁ d₂) :
    ∃ i e₁ e₂, Stepᵢ L (D i) s r p q e₁ e₂ := by
  have h₂ {s₁ r₁ s₂ r₂ : V} : (∃ i d, D i d s₁ r₁) → (∃ i d, D i d s₂ r₂) →
      ∃ i e₁ e₂, D i e₁ s₁ r₁ ∧ D i e₂ s₂ r₂ := by
    rintro ⟨i, e₁, h₁⟩ ⟨j, e₂, h₂⟩
    obtain ⟨k, hi, hj⟩ := hD i j
    exact ⟨k, e₁, e₂, hi _ _ _ h₁, hj _ _ _ h₂⟩
  have i₀ := Classical.arbitrary ι
  cases h with
  | initial h => exact ⟨i₀, 0, 0, .initial h⟩
  | falsum h => exact ⟨i₀, 0, 0, .falsum h⟩
  | weakening h hd =>
    obtain ⟨i, d, hd⟩ := hd
    exact ⟨i, d, 0, .weakening h hd⟩
  | shift e e' hd =>
    obtain ⟨i, d, hd⟩ := hd
    exact ⟨i, d, 0, .shift e e' hd⟩
  | cut hd hd' =>
    obtain ⟨i, e₁, e₂, hd, hd'⟩ := h₂ hd hd'
    exact ⟨i, e₁, e₂, .cut hd hd'⟩
  | andRight h hd hd' =>
    obtain ⟨i, e₁, e₂, hd, hd'⟩ := h₂ hd hd'
    exact ⟨i, e₁, e₂, .andRight h hd hd'⟩
  | andLeft h hd =>
    obtain ⟨i, d, hd⟩ := hd
    exact ⟨i, d, 0, .andLeft h hd⟩
  | orRight₁ h hd =>
    obtain ⟨i, d, hd⟩ := hd
    exact ⟨i, d, 0, .orRight₁ h hd⟩
  | orRight₂ h hd =>
    obtain ⟨i, d, hd⟩ := hd
    exact ⟨i, d, 0, .orRight₂ h hd⟩
  | orLeft h hd hd' =>
    obtain ⟨i, e₁, e₂, hd, hd'⟩ := h₂ hd hd'
    exact ⟨i, e₁, e₂, .orLeft h hd hd'⟩
  | impRight h hd =>
    obtain ⟨i, d, hd⟩ := hd
    exact ⟨i, d, 0, .impRight h hd⟩
  | impLeft h hd hd' =>
    obtain ⟨i, e₁, e₂, hd, hd'⟩ := h₂ hd hd'
    exact ⟨i, e₁, e₂, .impLeft h hd hd'⟩
  | allRight h hd =>
    obtain ⟨i, d, hd⟩ := hd
    exact ⟨i, d, 0, .allRight h hd⟩
  | allLeft h ht hd =>
    obtain ⟨i, d, hd⟩ := hd
    exact ⟨i, d, 0, .allLeft h ht hd⟩
  | exsRight h ht hd =>
    obtain ⟨i, d, hd⟩ := hd
    exact ⟨i, d, 0, .exsRight h ht hd⟩
  | exsLeft h hd =>
    obtain ⟨i, d, hd⟩ := hd
    exact ⟨i, d, 0, .exsLeft h hd⟩

/-- A rule remains one when a finite set of formulas without free variables is added to all
antecedents. -/
lemma union {D : V → V → V → Prop} {a : V} (ha : setShiftᵢ L a = a)
    (h : Stepᵢ L (fun d s r ↦ D d (s ∪ a) r) s r p q d₁ d₂) :
    ∃ p' q', Stepᵢ L D (s ∪ a) r p' q' d₁ d₂ := by
  have e (p s : V) : insert p s ∪ a = insert p (s ∪ a) := mem_ext <| by simp [or_assoc]
  cases h with
  | initial h => exact ⟨p, q, .initial (by simp [h])⟩
  | falsum h => exact ⟨p, q, .falsum (by simp [h])⟩
  | weakening h hd =>
    use p ∪ a, q
    apply Stepᵢ.weakening _ hd
    intro x hx
    exact mem_cup_iff.mpr <| (mem_cup_iff.mp hx).imp (h ·) id
  | shift h h' hd => exact ⟨p ∪ a, q, .shift (by rw [h, setShiftᵢ_union, ha]) h' hd⟩
  | cut hd hd' => exact ⟨p, q, .cut hd (e _ _ ▸ hd')⟩
  | andRight h hd hd' => exact ⟨p, q, .andRight h hd hd'⟩
  | andLeft h hd => exact ⟨p, q, .andLeft (by simp [h]) (by simpa only [e] using hd)⟩
  | orRight₁ h hd => exact ⟨p, q, .orRight₁ h hd⟩
  | orRight₂ h hd => exact ⟨p, q, .orRight₂ h hd⟩
  | orLeft h hd hd' => exact ⟨p, q, .orLeft (by simp [h]) (e _ _ ▸ hd) (e _ _ ▸ hd')⟩
  | impRight h hd => exact ⟨p, q, .impRight h (e _ _ ▸ hd)⟩
  | impLeft h hd hd' => exact ⟨p, q, .impLeft (by simp [h]) hd (e _ _ ▸ hd')⟩
  | allRight h hd => exact ⟨p, q, .allRight h (by rwa [setShiftᵢ_union, ha])⟩
  | allLeft h ht hd => exact ⟨p, q, .allLeft (by simp [h]) ht (e _ _ ▸ hd)⟩
  | exsRight h ht hd => exact ⟨p, q, .exsRight h ht hd⟩
  | exsLeft h hd =>
    exact ⟨p, q, .exsLeft (by simp [h]) (by rwa [setShiftᵢ_union, ha, ← e])⟩

end Stepᵢ

/-! ### Derivability of bounded depth -/

section

variable (L)

/-- `C` is a finite set of coded derivations that contains the premises of its elements, and the
formulas in the sequents derived by its elements have depth at most `n`. -/
def IsDerivationSetᵢ (n C : V) : Prop :=
  ∀ d ∈ C, Derivationᵢ.Phi L {x | x ∈ C} d ∧
    (∀ p ∈ π₁ (fstIdx d), depthᵢ L p ≤ n) ∧ depthᵢ L (π₂ (fstIdx d)) ≤ n

/-- The sequent with antecedent `s` and succedent `r` has a derivation in `LJ` in which every
formula has depth at most `n`. -/
def BoundedDerivableᵢ (n s r : V) : Prop :=
  ∃ C, IsDerivationSetᵢ L n C ∧ ∃ d ∈ C, fstIdx d = ⟪s, r⟫

noncomputable def isDerivationSetᵢ : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “n C. ∀ d ∈' C, !(Derivationᵢ.blueprint L).core.sigma d C ∧ ∃ c, !fstIdxDef c d ∧
    (∃ s, !pi₁Def s c ∧ ∀ p ∈' s, ∃ m, !(depthᵢGraph L) m p ∧ m ≤ n) ∧
    ∃ r, !pi₂Def r c ∧ ∃ m, !(depthᵢGraph L) m r ∧ m ≤ n”

noncomputable def boundedDerivableᵢ : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “n s r. ∃ C, !(isDerivationSetᵢ L) n C ∧ ∃ d ∈' C, ∃ c, !fstIdxDef c d ∧ !pairDef c s r”

variable {L}

instance IsDerivationSetᵢ.defined :
    𝚺ᴬ₁-Relation[V] IsDerivationSetᵢ L via isDerivationSetᵢ L := .mk fun v ↦ by
  have h := (Derivationᵢ.Phi_definable (V := V) L).df
  simp [isDerivationSetᵢ, IsDerivationSetᵢ, Bounding.HierarchySymbol.Semiformula.val_sigma, h]

instance BoundedDerivableᵢ.defined :
    𝚺ᴬ₁-Relation₃[V] BoundedDerivableᵢ L via boundedDerivableᵢ L := .mk fun v ↦ by
  simp [boundedDerivableᵢ, BoundedDerivableᵢ, IsDerivationSetᵢ.defined.df]

instance BoundedDerivableᵢ.definable : 𝚺ᴬ₁-Relation₃[V] BoundedDerivableᵢ L :=
  BoundedDerivableᵢ.defined.to_definable

/-- instance for definability tactic -/
instance BoundedDerivableᵢ.definable' : 𝚺ᴬ_[0 + 1]-Relation₃[V] BoundedDerivableᵢ L :=
  BoundedDerivableᵢ.definable

end

lemma IsDerivationSetᵢ.derivationᵢ (hC : IsDerivationSetᵢ L n C) (hd : d ∈ C) :
    Derivationᵢ L d := by
  induction d using ISigma1.sigma1_order_induction with
  | hP => definability
  | ind d ih =>
    have h := Fixpoint.Construction.StrongFinite.strong_finite
      (c := Derivationᵢ.construction (V := V) L) (v := ![]) (hC d hd).1
    have hsub : {x ∈ {x | x ∈ C} | x < d} ⊆ {x | Derivationᵢ L x} := fun x hx ↦ ih x hx.2 hx.1
    exact (Derivationᵢ.construction L).case.mpr <| (Derivationᵢ.construction L).monotone hsub h

lemma IsDerivationSetᵢ.mono (h : n ≤ m) (hC : IsDerivationSetᵢ L n C) : IsDerivationSetᵢ L m C :=
  fun d hd ↦ ⟨(hC d hd).1, fun p hp ↦ ((hC d hd).2.1 p hp).trans h, (hC d hd).2.2.trans h⟩

lemma IsDerivationSetᵢ.union {C' : V} (hC : IsDerivationSetᵢ L n C)
    (hC' : IsDerivationSetᵢ L n C') : IsDerivationSetᵢ L n (C ∪ C') := by
  intro d hd
  rcases mem_cup_iff.mp hd with h | h
  · exact ⟨(Derivationᵢ.construction L).monotone (v := ![]) (fun x hx ↦ mem_cup_iff.mpr (.inl hx))
      (hC d h).1, (hC d h).2⟩
  · exact ⟨(Derivationᵢ.construction L).monotone (v := ![]) (fun x hx ↦ mem_cup_iff.mpr (.inr hx))
      (hC' d h).1, (hC' d h).2⟩

/-- A derivation is a derivation of some bounded depth. -/
lemma derivableᵢ_iff_exists_boundedDerivableᵢ :
    Derivableᵢ L s r ↔ ∃ n, BoundedDerivableᵢ L n s r := by
  constructor
  · rintro ⟨d, e, hd⟩
    obtain ⟨C, hC, -⟩ : ∃! C : V, ∀ x, x ∈ C ↔ x < d + 1 ∧ Derivationᵢ L x :=
      finite_comprehension₁! (Γ := 𝚺) (by definability) ⟨d + 1, fun i hi ↦ hi.1⟩
    use d, C
    and_intros
    · intro x hx
      obtain ⟨hxd, hx⟩ := (hC x).mp hx
      have hle := (fstIdx_le_self x).trans <| lt_succ_iff_le.mp hxd
      and_intros
      · apply (Derivationᵢ.construction L).monotone (v := ![]) _ <|
          Fixpoint.Construction.StrongFinite.strong_finite <|
          (Derivationᵢ.construction L).case.mp hx
        intro y (hy : Derivationᵢ L y ∧ y < x)
        exact (hC y).mpr ⟨hy.2.trans hxd, hy.1⟩
      · intro p hp
        exact (depthᵢ_le_self p).trans <| (lt_of_mem hp).le.trans <| (pi₁_le_self _).trans hle
      · exact (depthᵢ_le_self _).trans <| (pi₂_le_self _).trans hle
    · exact ⟨d, (hC d).mpr ⟨by simp, hd⟩, e⟩
  · rintro ⟨n, C, hC, d, hd, e⟩
    exact ⟨d, e, hC.derivationᵢ hd⟩

namespace BoundedDerivableᵢ

@[grind →]
lemma derivableᵢ (h : BoundedDerivableᵢ L n s r) : Derivableᵢ L s r :=
  derivableᵢ_iff_exists_boundedDerivableᵢ.mpr ⟨n, h⟩

lemma depthᵢ_antecedent_le (h : BoundedDerivableᵢ L n s r) : ∀ p ∈ s, depthᵢ L p ≤ n := by
  obtain ⟨C, hC, d, hd, e⟩ := h
  simpa [e] using (hC d hd).2.1

@[grind →]
lemma depthᵢ_succedent_le (h : BoundedDerivableᵢ L n s r) : depthᵢ L r ≤ n := by
  obtain ⟨C, hC, d, hd, e⟩ := h
  simpa [e] using (hC d hd).2.2

/-- Every rule of `LJ` whose conclusion consists of formulas of depth at most `n` holds for
derivability of depth at most `n`. -/
lemma of_step (hs : IsFormulaSetᵢ L s) (hr : IsFormulaᵢ L r) (hsn : ∀ p ∈ s, depthᵢ L p ≤ n)
    (hrn : depthᵢ L r ≤ n)
    (h : Stepᵢ L (fun _ s r ↦ BoundedDerivableᵢ L n s r) s r p q d₁ d₂) :
    BoundedDerivableᵢ L n s r := by
  let D (C : {C : V // IsDerivationSetᵢ L n C}) (d s r : V) : Prop := fstIdx d = ⟪s, r⟫ ∧ d ∈ C.val
  have : Nonempty {C : V // IsDerivationSetᵢ L n C} := ⟨∅, by simp [IsDerivationSetᵢ]⟩
  have hD : Directed (· ≤ ·) D := fun C C' ↦
    ⟨⟨_, C.property.union C'.property⟩, fun _ _ _ h ↦ ⟨h.1, mem_cup_iff.mpr (.inl h.2)⟩,
      fun _ _ _ h ↦ ⟨h.1, mem_cup_iff.mpr (.inr h.2)⟩⟩
  have hB (s r : V) : BoundedDerivableᵢ L n s r → ∃ C d, D C d s r := by
    rintro ⟨C, hC, d, hd, e⟩
    exact ⟨⟨C, hC⟩, d, e, hd⟩
  obtain ⟨⟨C, hC⟩, e₁, e₂, h⟩ := Stepᵢ.exists_of_directed hD <|
    Stepᵢ.mono (D := fun _ ↦ BoundedDerivableᵢ L n) (D' := fun _ s r ↦ ∃ C d, D C d s r) hB hB h
  let d := derivationNodeᵢ ⟪s, r⟫ p q e₁ e₂
  use insert d C
  and_intros
  · intro x hx
    rcases mem_bitInsert_iff.mp hx with rfl | hx
    · and_intros
      · have hd (e s r : V) (h : D ⟨C, hC⟩ e s r) : fstIdx e = ⟪s, r⟫ ∧ e ∈ insert d C :=
          ⟨h.1, by simp [h.2]⟩
        exact ⟨s, r, p, q, e₁, e₂, rfl, hs, hr, h.mono (hd e₁) (hd e₂)⟩
      · simpa [d] using hsn
      · simpa [d] using hrn
    · have hsub : {y | y ∈ C} ⊆ {y | y ∈ insert d C} := fun y hy ↦ by simp_all
      exact ⟨(Derivationᵢ.construction L).monotone (v := ![]) hsub (hC x hx).1, (hC x hx).2⟩
  · exact ⟨d, by simp, by simp [d]⟩

lemma mono (hnm : n ≤ m) (h : BoundedDerivableᵢ L n s r) : BoundedDerivableᵢ L m s r := by
  obtain ⟨C, hC, h⟩ := h
  exact ⟨C, hC.mono hnm, h⟩

lemma weakening (hs : IsFormulaSetᵢ L s') (hsn : ∀ p ∈ s', depthᵢ L p ≤ n) (hss : s ⊆ s')
    (h : BoundedDerivableᵢ L n s r) : BoundedDerivableᵢ L n s' r :=
  of_step (q := 0) (d₁ := 0) (d₂ := 0) hs h.derivableᵢ.isFormulaᵢ hsn h.depthᵢ_succedent_le
    (.weakening hss h)

lemma union (ht : IsFormulaSetᵢ L t) (htn : ∀ p ∈ t, depthᵢ L p ≤ n)
    (h : BoundedDerivableᵢ L n s r) : BoundedDerivableᵢ L n (s ∪ t) r := by
  apply h.weakening
  · exact fun p hp ↦ (mem_cup_iff.mp hp).elim (h.derivableᵢ.isFormulaSetᵢ p) (ht p)
  · exact fun p hp ↦ (mem_cup_iff.mp hp).elim (h.depthᵢ_antecedent_le p) (htn p)
  · exact fun p hp ↦ mem_cup_iff.mpr <| .inl hp

lemma initial (hs : IsFormulaSetᵢ L s) (hsn : ∀ p ∈ s, depthᵢ L p ≤ n) (h : r ∈ s) :
    BoundedDerivableᵢ L n s r :=
  of_step (p := 0) (q := 0) (d₁ := 0) (d₂ := 0) hs (hs r h) hsn (hsn r h) (.initial h)

lemma andRight (h₁ : BoundedDerivableᵢ L n s p) (h₂ : BoundedDerivableᵢ L n s q) :
    BoundedDerivableᵢ L n s (p ^⋏ q) := by
  have hp := h₁.derivableᵢ.isFormulaᵢ
  have hq := h₂.derivableᵢ.isFormulaᵢ
  exact of_step (d₁ := 0) (d₂ := 0) h₁.derivableᵢ.isFormulaSetᵢ (by simp [hp, hq])
    h₁.depthᵢ_antecedent_le
    (by simp [hp.isUFormulaᵢ, hq.isUFormulaᵢ, h₁.depthᵢ_succedent_le, h₂.depthᵢ_succedent_le])
    (.andRight rfl h₁ h₂)

private lemma of_and (h : BoundedDerivableᵢ L n s (p ^⋏ q)) (hr : r = p ∨ r = q) :
    BoundedDerivableᵢ L n s r := by
  have hs := h.derivableᵢ.isFormulaSetᵢ
  have hsn := h.depthᵢ_antecedent_le
  have hpq : IsFormulaᵢ L p ∧ IsFormulaᵢ L q := by simpa using h.derivableᵢ.isFormulaᵢ
  have hn : depthᵢ L p ≤ n ∧ depthᵢ L q ≤ n := by
    simpa [hpq.1.isUFormulaᵢ, hpq.2.isUFormulaᵢ] using h.depthᵢ_succedent_le
  have hsn' : ∀ x ∈ insert (p ^⋏ q) s, depthᵢ L x ≤ n := by
    simpa [hpq.1.isUFormulaᵢ, hpq.2.isUFormulaᵢ, hn] using hsn
  have hr' : IsFormulaᵢ L r ∧ depthᵢ L r ≤ n := by
    rcases hr with rfl | rfl
    · exact ⟨hpq.1, hn.1⟩
    · exact ⟨hpq.2, hn.2⟩
  apply of_step (q := 0) (d₁ := 0) (d₂ := 0) hs hr'.1 hsn hr'.2 (.cut h _)
  apply of_step (d₁ := 0) (d₂ := 0) (by simp [hpq, hs]) hr'.1 hsn' hr'.2
  apply Stepᵢ.andLeft (p := p) (q := q) (by simp)
  exact initial (by simp [hpq, hs]) (by simpa [hn] using hsn')
    (by simpa [← or_assoc] using .inl (.inl hr))

lemma and_left (h : BoundedDerivableᵢ L n s (p ^⋏ q)) : BoundedDerivableᵢ L n s p :=
  h.of_and (.inl rfl)

lemma and_right (h : BoundedDerivableᵢ L n s (p ^⋏ q)) : BoundedDerivableᵢ L n s q :=
  h.of_and (.inr rfl)

lemma orRight₁ (hq : IsFormulaᵢ L q) (hqn : depthᵢ L q ≤ n) (h : BoundedDerivableᵢ L n s p) :
    BoundedDerivableᵢ L n s (p ^⋎ q) := by
  have hp := h.derivableᵢ.isFormulaᵢ
  exact of_step (d₁ := 0) (d₂ := 0) h.derivableᵢ.isFormulaSetᵢ (by simp [hp, hq])
    h.depthᵢ_antecedent_le
    (by simp [hp.isUFormulaᵢ, hq.isUFormulaᵢ, h.depthᵢ_succedent_le, hqn]) (.orRight₁ rfl h)

lemma orRight₂ (hp : IsFormulaᵢ L p) (hpn : depthᵢ L p ≤ n) (h : BoundedDerivableᵢ L n s q) :
    BoundedDerivableᵢ L n s (p ^⋎ q) := by
  have hq := h.derivableᵢ.isFormulaᵢ
  exact of_step (d₁ := 0) (d₂ := 0) h.derivableᵢ.isFormulaSetᵢ (by simp [hp, hq])
    h.depthᵢ_antecedent_le
    (by simp [hp.isUFormulaᵢ, hq.isUFormulaᵢ, h.depthᵢ_succedent_le, hpn]) (.orRight₂ rfl h)

lemma exsRight (hp : IsSemiformulaᵢ L 1 p) (hpn : depthᵢ L (^∃ p) ≤ n) (hu : IsTerm L u)
    (h : BoundedDerivableᵢ L n s (substs1ᵢ L u p)) : BoundedDerivableᵢ L n s (^∃ p) :=
  of_step (d₁ := 0) (d₂ := 0) h.derivableᵢ.isFormulaSetᵢ (by simp [hp]) h.depthᵢ_antecedent_le
    hpn (.exsRight rfl hu h)

lemma mp (h₁ : BoundedDerivableᵢ L n s (p ^🡒 q)) (h₂ : BoundedDerivableᵢ L n s p) :
    BoundedDerivableᵢ L n s q := by
  have hs := h₁.derivableᵢ.isFormulaSetᵢ
  have hsn := h₁.depthᵢ_antecedent_le
  have hpq : IsFormulaᵢ L p ∧ IsFormulaᵢ L q := by simpa using h₁.derivableᵢ.isFormulaᵢ
  have hpqn := h₁.depthᵢ_succedent_le
  have hqn : depthᵢ L q ≤ n := by
    have h : depthᵢ L p < n ∧ depthᵢ L q < n := by
      simpa [hpq.1.isUFormulaᵢ, hpq.2.isUFormulaᵢ] using hpqn
    exact h.2.le
  have hs' : IsFormulaSetᵢ L (insert (p ^🡒 q) s) := by simp [hpq, hs]
  have hsn' : ∀ x ∈ insert (p ^🡒 q) s, depthᵢ L x ≤ n := by
    intro x hx
    rcases mem_bitInsert_iff.mp hx with rfl | hx
    · exact hpqn
    · exact hsn x hx
  apply of_step (q := 0) (d₁ := 0) (d₂ := 0) hs hpq.2 hsn hqn (.cut h₁ _)
  have h₂ := h₂.weakening hs' hsn' fun _ h ↦ by simp [h]
  apply of_step (d₁ := 0) (d₂ := 0) hs' hpq.2 hsn' hqn
  apply Stepᵢ.impLeft (D := fun _ ↦ BoundedDerivableᵢ L n) (p := p) (q := q) (by simp) h₂
  exact initial (by simp [hpq, hs]) (by simpa [hqn] using hsn') (by simp)

lemma specialize (h : BoundedDerivableᵢ L n s (^∀ p)) (hu : IsTerm L u) :
    BoundedDerivableᵢ L n s (substs1ᵢ L u p) := by
  have hs := h.derivableᵢ.isFormulaSetᵢ
  have hsn := h.depthᵢ_antecedent_le
  have hp : IsSemiformulaᵢ L 1 p := by simpa using h.derivableᵢ.isFormulaᵢ
  have hpn : depthᵢ L (^∀ p) ≤ n := h.depthᵢ_succedent_le
  have hq := IsSemiformulaᵢ.substs1 hu hp
  have hqn : depthᵢ L (substs1ᵢ L u p) ≤ n := by
    rw [depthᵢ_substs1ᵢ hu hp]
    exact le_of_lt <| by simpa [hp.isUFormulaᵢ] using hpn
  apply of_step (q := 0) (d₁ := 0) (d₂ := 0) hs hq hsn hqn (.cut h _)
  apply of_step (d₁ := 0) (d₂ := 0) (by simp [hp, hs]) hq (by simpa [hpn] using hsn) hqn
  apply Stepᵢ.allLeft (p := p) (by simp) hu
  exact initial (by simp [hp, hs, hq]) (by simpa [hpn, hqn] using hsn) (by simp)

end BoundedDerivableᵢ

/-! ### Substitution of free variables -/

/-- The vector that sends `&x` for `x < u` where `w` sends `&(x + 1)`. -/
private noncomputable def unshiftVec (L : Language) [L.Encodable] [L.LORDefinable] (u w : V) : V :=
  termFvSubstVec L u w (termShiftVec L u (fvarVec u))

private instance unshiftVec_definable : 𝚺ᴬ₁-Function₂[V] unshiftVec L := by
  unfold unshiftVec
  definability

private lemma len_unshiftVec : len (unshiftVec L u w) = u :=
  len_termFvSubstVec (isSemitermVec_fvarVec u 0).termShiftVec.isUTerm

private lemma isSemitermVec_unshiftVec (hw : IsSemitermVec L (len w) 0 w) :
    IsSemitermVec L (len (unshiftVec L u w)) 0 (unshiftVec L u w) := by
  rw [len_unshiftVec]
  exact hw.termFvSubstVec (isSemitermVec_fvarVec u 0).termShiftVec

private lemma nth_unshiftVec (x : V) (hx : x < u) :
    x < len (unshiftVec L u w) ∧ (unshiftVec L u w).[x] = termFvSubst L w ^&(x + 1) := by
  have h := isSemitermVec_fvarVec (L := L) u 0
  use by rwa [len_unshiftVec]
  rw [unshiftVec, nth_termFvSubstVec h.termShiftVec.isUTerm hx, nth_termShiftVec h.isUTerm hx,
    nth_fvarVec u x hx, termShift_fvar]

/-- A rule remains one when terms are substituted for the free variables. The premise of a rule with
an eigenvariable is substituted with the eigenvariable fixed, and that of a shift with the
variables renumbered. -/
private lemma Stepᵢ.fvSubst {D : V → V → V → Prop} {D' : V → V → Prop}
    (hw : IsSemitermVec L (len w) 0 w) (hs : IsFormulaSetᵢ L s) (hr : IsFormulaᵢ L r)
    (hD : ∀ d s r, D d s r → IsFormulaSetᵢ L s ∧ IsFormulaᵢ L r) (hp : p ≤ u) (hq : q ≤ u)
    (h₀ : ∀ d s r, D d s r → D' (fvSubstImageᵢ L w s) (fvSubstᵢ L w r))
    (h₁ : ∀ d s r, D d s r → D' (fvSubstImageᵢ L (^&0 ∷ termShiftVec L (len w) w) s)
      (fvSubstᵢ L (^&0 ∷ termShiftVec L (len w) w) r))
    (h₂ : ∀ d s r, D d s r → D' (fvSubstImageᵢ L (unshiftVec L u w) s)
      (fvSubstᵢ L (unshiftVec L u w) r))
    (h : Stepᵢ L D s r p q d₁ d₂) :
    ∃ p' q', Stepᵢ L (fun _ ↦ D') (fvSubstImageᵢ L w s) (fvSubstᵢ L w r) p' q' 0 0 := by
  cases h with
  | initial h => exact ⟨0, 0, .initial (mem_fvSubstImageᵢ_iff.mpr ⟨r, h, rfl⟩)⟩
  | falsum h => exact ⟨0, 0, .falsum (mem_fvSubstImageᵢ_iff.mpr ⟨^⊥, h, by simp⟩)⟩
  | weakening h hd =>
    use fvSubstImageᵢ L w p, 0
    apply Stepᵢ.weakening _ (h₀ _ _ _ hd)
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_fvSubstImageᵢ_iff.mp hy
    exact mem_fvSubstImageᵢ_iff.mpr ⟨x, h hx, rfl⟩
  | shift e e' hd =>
    obtain ⟨hps, hqf⟩ := hD _ _ _ hd
    use fvSubstImageᵢ L w s, 0
    apply Stepᵢ.weakening (by simp)
    rw [e, e', fvSubstImageᵢ_setShiftᵢ nth_unshiftVec hps hp,
      fvSubstᵢ_shiftᵢ (v := unshiftVec L u w) hqf.isUFormulaᵢ fun x hx ↦ by
        obtain ⟨h₁, h₂⟩ := nth_unshiftVec (L := L) (w := w) x <|
          lt_of_lt_of_le (lt_of_mem_freeVariablesᵢ hqf.isUFormulaᵢ x hx) hq
        rw [termFvSubst_fvar (unshiftVec L u w), ite_eq_left h₁, h₂]]
    exact h₂ _ _ _ hd
  | cut hd hd' =>
    exact ⟨fvSubstᵢ L w p, 0, .cut (h₀ _ _ _ hd) (by simpa using h₀ _ _ _ hd')⟩
  | andRight h hd hd' =>
    have hpq : IsFormulaᵢ L p ∧ IsFormulaᵢ L q := by simpa [h] using hr
    exact ⟨fvSubstᵢ L w p, fvSubstᵢ L w q,
      .andRight (by simp [h, hpq.1.isUFormulaᵢ, hpq.2.isUFormulaᵢ]) (h₀ _ _ _ hd) (h₀ _ _ _ hd')⟩
  | andLeft h hd =>
    have hpq : IsFormulaᵢ L p ∧ IsFormulaᵢ L q := by simpa using hs _ h
    exact ⟨fvSubstᵢ L w p, fvSubstᵢ L w q,
      .andLeft (mem_fvSubstImageᵢ_iff.mpr ⟨_, h, by simp [hpq.1.isUFormulaᵢ, hpq.2.isUFormulaᵢ]⟩)
        (by simpa using h₀ _ _ _ hd)⟩
  | orRight₁ h hd =>
    have hpq : IsFormulaᵢ L p ∧ IsFormulaᵢ L q := by simpa [h] using hr
    exact ⟨fvSubstᵢ L w p, fvSubstᵢ L w q,
      .orRight₁ (by simp [h, hpq.1.isUFormulaᵢ, hpq.2.isUFormulaᵢ]) (h₀ _ _ _ hd)⟩
  | orRight₂ h hd =>
    have hpq : IsFormulaᵢ L p ∧ IsFormulaᵢ L q := by simpa [h] using hr
    exact ⟨fvSubstᵢ L w p, fvSubstᵢ L w q,
      .orRight₂ (by simp [h, hpq.1.isUFormulaᵢ, hpq.2.isUFormulaᵢ]) (h₀ _ _ _ hd)⟩
  | orLeft h hd hd' =>
    have hpq : IsFormulaᵢ L p ∧ IsFormulaᵢ L q := by simpa using hs _ h
    exact ⟨fvSubstᵢ L w p, fvSubstᵢ L w q,
      .orLeft (mem_fvSubstImageᵢ_iff.mpr ⟨_, h, by simp [hpq.1.isUFormulaᵢ, hpq.2.isUFormulaᵢ]⟩)
        (by simpa using h₀ _ _ _ hd) (by simpa using h₀ _ _ _ hd')⟩
  | impRight h hd =>
    have hpq : IsFormulaᵢ L p ∧ IsFormulaᵢ L q := by simpa [h] using hr
    exact ⟨fvSubstᵢ L w p, fvSubstᵢ L w q,
      .impRight (by simp [h, hpq.1.isUFormulaᵢ, hpq.2.isUFormulaᵢ]) (by simpa using h₀ _ _ _ hd)⟩
  | impLeft h hd hd' =>
    have hpq : IsFormulaᵢ L p ∧ IsFormulaᵢ L q := by simpa using hs _ h
    exact ⟨fvSubstᵢ L w p, fvSubstᵢ L w q,
      .impLeft (mem_fvSubstImageᵢ_iff.mpr ⟨_, h, by simp [hpq.1.isUFormulaᵢ, hpq.2.isUFormulaᵢ]⟩)
        (h₀ _ _ _ hd) (by simpa using h₀ _ _ _ hd')⟩
  | allRight h hd =>
    have hpf : IsSemiformulaᵢ L 1 p := by simpa [h] using hr
    use fvSubstᵢ L w p, 0
    apply Stepᵢ.allRight (by simp [h, hpf.isUFormulaᵢ])
    rw [setShiftᵢ_fvSubstImageᵢ hw hs, freeᵢ_fvSubstᵢ hw hpf]
    exact h₁ _ _ _ hd
  | allLeft h ht hd =>
    have hpf : IsSemiformulaᵢ L 1 p := by simpa using hs _ h
    use fvSubstᵢ L w p, termFvSubst L w q
    apply Stepᵢ.allLeft (mem_fvSubstImageᵢ_iff.mpr ⟨_, h, by simp [hpf.isUFormulaᵢ]⟩)
      (ht.termFvSubst hw)
    simpa [fvSubstᵢ_substs1ᵢ hw ht hpf] using h₀ _ _ _ hd
  | exsRight h ht hd =>
    have hpf : IsSemiformulaᵢ L 1 p := by simpa [h] using hr
    use fvSubstᵢ L w p, termFvSubst L w q
    apply Stepᵢ.exsRight (by simp [h, hpf.isUFormulaᵢ]) (ht.termFvSubst hw)
    simpa [fvSubstᵢ_substs1ᵢ hw ht hpf] using h₀ _ _ _ hd
  | exsLeft h hd =>
    have hpf : IsSemiformulaᵢ L 1 p := by simpa using hs _ h
    use fvSubstᵢ L w p, 0
    apply Stepᵢ.exsLeft (mem_fvSubstImageᵢ_iff.mpr ⟨_, h, by simp [hpf.isUFormulaᵢ]⟩)
    rw [setShiftᵢ_fvSubstImageᵢ hw hs, freeᵢ_fvSubstᵢ hw hpf, shiftᵢ_fvSubstᵢ hw hr,
      ← fvSubstImageᵢ_insert]
    exact h₁ _ _ _ hd

namespace BoundedDerivableᵢ

/-- Derivability of bounded depth is closed under the substitution of terms for free variables. -/
lemma fvSubst (hw : IsSemitermVec L (len w) 0 w) (h : BoundedDerivableᵢ L n s r) :
    BoundedDerivableᵢ L n (fvSubstImageᵢ L w s) (fvSubstᵢ L w r) := by
  obtain ⟨C, hC, d, hd, e⟩ := h
  suffices ∀ d w, d ∈ C → IsSemitermVec L (len w) 0 w → BoundedDerivableᵢ L n
      (fvSubstImageᵢ L w (π₁ (fstIdx d))) (fvSubstᵢ L w (π₂ (fstIdx d))) by
    simpa [e] using this d w hd hw
  clear! d w
  let f (d w : V) : V := w + (^&0 ∷ termShiftVec L (len w) w) + unshiftVec L d w
  have hf : 𝚺ᴬ₁-Function₂ f := by
    unfold f
    definability
  intro d w
  induction d, w using bounded_all_sigma1_order_induction'' hf with
  | definable => definability
  | ind d w ih =>
    intro hd hw
    have hsn := (hC d hd).2.1
    have hrn := (hC d hd).2.2
    obtain ⟨s, r, p, q, d₁, d₂, rfl, hs, hr, h⟩ :=
      Fixpoint.Construction.StrongFinite.strong_finite
        (c := Derivationᵢ.construction (V := V) L) (v := ![]) (hC d hd).1
    set d := derivationNodeᵢ ⟪s, r⟫ p q d₁ d₂ with hde
    have ih (w' : V) (hw' : w' ≤ f d w) (hwt : IsSemitermVec L (len w') 0 w') (e s r : V)
        (h : fstIdx e = ⟪s, r⟫ ∧ e ∈ C ∧ e < d) :
        BoundedDerivableᵢ L n (fvSubstImageᵢ L w' s) (fvSubstᵢ L w' r) := by
      simpa [h.1] using ih e h.2.2 w' hw' h.2.1 hwt
    have hD (e s r : V) (h : fstIdx e = ⟪s, r⟫ ∧ e ∈ C ∧ e < d) :
        IsFormulaSetᵢ L s ∧ IsFormulaᵢ L r := by
      have h : Derivableᵢ L s r := ⟨e, h.1, hC.derivationᵢ h.2.1⟩
      exact ⟨h.isFormulaSetᵢ, h.isFormulaᵢ⟩
    obtain ⟨p', q', h⟩ := h.fvSubst hw hs hr hD (by simp [hde, le_of_lt])
      (by simp [hde, le_of_lt]) (ih w (le_trans le_self_add le_self_add) hw)
      (ih _ (le_trans le_add_self le_self_add) hw.fvar_cons_termShiftVec)
      (ih _ le_add_self (isSemitermVec_unshiftVec hw))
    simp only [hde, fstIdx_derivationNodeᵢ, pi₁_pair, pi₂_pair] at hsn hrn ⊢
    apply of_step (hs.fvSubstImage hw) (hr.fvSubst hw) _ (by rwa [depthᵢ_fvSubstᵢ hw hr]) h
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_fvSubstImageᵢ_iff.mp hx
    rw [depthᵢ_fvSubstᵢ hw (hs y hy)]
    exact hsn y hy

end BoundedDerivableᵢ

end FFL.FirstOrder.Arithmetic.Bootstrapping
