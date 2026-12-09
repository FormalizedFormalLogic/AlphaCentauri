module

public import AlphaCentauri.Model.Basic
public import Foundation.FirstOrder.Arithmetic.PeanoMinus.Functions
public import Mathlib.Order.Antisymmetrization
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.Sum.Order

/-!
# The order type of a model of $\mathsf{PA}^-$

The galaxies of a model of $\mathsf{PA}^-$ and its order type $\mathbb{N} + \mathbb{Z} \cdot \nu$.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {a b : NonstandardElement M}

variable (M) in
/-- The nonstandard elements of `M`, preordered by finite distance. -/
def GalaxyOrder : Type _ := NonstandardElement M

instance : Preorder (GalaxyOrder M) where
  le := fun (a b : NonstandardElement M) ↦ ∃ n : ℕ, (a : M) ≤ b + n
  le_refl := by
    intro (a : NonstandardElement M)
    use 0
    simp
  le_trans := by
    rintro (a : NonstandardElement M) (b : NonstandardElement M) (c : NonstandardElement M)
      ⟨n, hn⟩ ⟨m, hm⟩
    use m + n
    calc
      (a : M) ≤ b + n := hn
      _ ≤ c + m + n := by gcongr
      _ = c + ↑(m + n) := by push_cast; rw [add_assoc]

instance : Std.Total (α := GalaxyOrder M) (· ≤ ·) where
  total := by
    intro (a : NonstandardElement M) (b : NonstandardElement M)
    rcases le_total (a : M) b with h | h
    · left
      use 0
      simpa using h
    · right
      use 0
      simpa using h

variable (M) in
/-- The galaxies of `M`: its nonstandard elements up to finite distance.
- [Kay91, §6.2] -/
def Galaxy : Type _ := Antisymmetrization (GalaxyOrder M) (· ≤ ·)

noncomputable instance : LinearOrder (Galaxy M) := by
  classical
  exact inferInstanceAs (LinearOrder (Antisymmetrization (GalaxyOrder M) (· ≤ ·)))

namespace Galaxy

/-- The galaxy of a nonstandard element. -/
def mk (a : NonstandardElement M) : Galaxy M :=
  toAntisymmetrization (α := GalaxyOrder M) (· ≤ ·) a

/-- A nonstandard element of a galaxy. -/
noncomputable def rep (γ : Galaxy M) : NonstandardElement M :=
  ofAntisymmetrization (α := GalaxyOrder M) (· ≤ ·) γ

lemma mk_rep (γ : Galaxy M) : mk (rep γ) = γ :=
  toAntisymmetrization_ofAntisymmetrization (α := GalaxyOrder M) (· ≤ ·) γ

lemma mk_le_mk : mk a ≤ mk b ↔ ∃ n : ℕ, (a : M) ≤ b + n :=
  toAntisymmetrization_le_toAntisymmetrization_iff (α := GalaxyOrder M)

lemma mk_lt_mk : mk a < mk b ↔ ∀ n : ℕ, (a : M) + n < b := by
  rw [← not_le, mk_le_mk]
  push Not
  exact Iff.rfl

lemma mk_eq_mk : mk a = mk b ↔ (∃ n : ℕ, (a : M) ≤ b + n) ∧ ∃ n : ℕ, (b : M) ≤ a + n := by
  rw [le_antisymm_iff, mk_le_mk, mk_le_mk]

instance : NoMaxOrder (Galaxy M) where
  exists_gt γ := by
    let c : NonstandardElement M :=
      ⟨rep γ + rep γ, fun n ↦ lt_of_lt_of_le ((rep γ).natCast_lt n) le_add_self⟩
    use mk c
    have : mk (rep γ) < mk c := mk_lt_mk.mpr fun n ↦ add_lt_add_right ((rep γ).natCast_lt n) _
    rwa [mk_rep] at this

lemma nonempty_galaxy_iff : Nonempty (Galaxy M) ↔ IsNonstandard M :=
  ⟨fun ⟨γ⟩ ↦ ⟨rep γ⟩, fun ⟨a⟩ ↦ ⟨mk a⟩⟩

instance [IsNonstandard M] : Nonempty (Galaxy M) := nonempty_galaxy_iff.mpr ‹_›

end Galaxy

/-- Shifts `a` by an integer, truncating at zero. -/
noncomputable def intShift (a : M) (z : ℤ) : M := if 0 ≤ z then a + z.toNat else a - (-z).toNat

private lemma intShift_le_add_toNat (x : M) (z : ℤ) : intShift x z ≤ x + z.toNat := by
  unfold intShift
  split_ifs
  · exact le_rfl
  · exact (sub_le_self _ _).trans le_self_add

private lemma le_intShift_add_toNat (x : M) (z : ℤ) : x ≤ intShift x z + (-z).toNat := by
  unfold intShift
  split_ifs
  · exact le_self_add.trans le_self_add
  · exact le_tsub_add

private lemma natCast_lt_intShift (a : NonstandardElement M) (z : ℤ) (n : ℕ) :
    (n : M) < intShift (a : M) z := by
  by_contra! h
  have := (le_intShift_add_toNat (a : M) z).trans (add_le_add h le_rfl)
  have := lt_of_le_of_lt (by simpa using this) (a.natCast_lt (n + (-z).toNat))
  exact lt_irrefl _ this

private lemma intShift_add_one (a : NonstandardElement M) (z : ℤ) :
    intShift (a : M) (z + 1) = intShift (a : M) z + 1 := by
  unfold intShift
  split_ifs with h h'
  · rw [show (z + 1).toNat = z.toNat + 1 by omega]
    push_cast
    rw [add_assoc]
  · obtain rfl : z = -1 := by omega
    have h₁ : 1 ≤ (a : M) := by simpa using (a.natCast_lt 1).le
    simpa using (tsub_add_cancel_of_le h₁).symm
  · omega
  · obtain ⟨t, ht⟩ : ∃ t : ℕ, t = (-(z + 1)).toNat := ⟨_, rfl⟩
    rw [show (-z).toNat = t + 1 by omega, ← ht]
    simpa using (sub_succ_add_succ (a.natCast_lt t) 0).symm

private lemma strictMono_intShift (a : NonstandardElement M) : StrictMono (intShift (a : M)) :=
  strictMono_int_of_lt_succ fun z ↦ by rw [intShift_add_one]; exact lt_add_one _

/-- The embedding of $\mathbb{N} + \mathbb{Z} \cdot \nu$ into `M` by shifts of representatives. -/
private noncomputable def orderTypeToModel : ℕ ⊕ₗ (Galaxy M ×ₗ ℤ) → M := fun x ↦
  Sum.elim (fun n : ℕ ↦ (n : M))
    (fun p : Galaxy M ×ₗ ℤ ↦ intShift (Galaxy.rep (ofLex p).1) (ofLex p).2) (ofLex x)

private lemma strictMono_orderTypeToModel :
    StrictMono (orderTypeToModel : ℕ ⊕ₗ (Galaxy M ×ₗ ℤ) → M) := by
  intro x y h
  obtain ⟨x, rfl⟩ := toLex.surjective x
  obtain ⟨y, rfl⟩ := toLex.surjective y
  rcases x with n | p <;> rcases y with m | q
  · simpa [orderTypeToModel] using h
  · exact natCast_lt_intShift _ _ _
  · simp at h
  · obtain ⟨γ, z⟩ := p
    obtain ⟨γ', z'⟩ := q
    change intShift (Galaxy.rep γ : M) z < intShift (Galaxy.rep γ' : M) z'
    rcases Prod.Lex.toLex_lt_toLex.mp (Sum.Lex.inr_lt_inr_iff.mp h) with h | ⟨rfl, h⟩
    · by_contra! hle
      have : Galaxy.mk (Galaxy.rep γ') ≤ Galaxy.mk (Galaxy.rep γ) := by
        rw [Galaxy.mk_le_mk]
        use z.toNat + (-z').toNat
        calc
          (Galaxy.rep γ' : M) ≤ intShift (Galaxy.rep γ' : M) z' + (-z').toNat :=
            le_intShift_add_toNat _ _
          _ ≤ intShift (Galaxy.rep γ : M) z + (-z').toNat := add_le_add hle le_rfl
          _ ≤ Galaxy.rep γ + z.toNat + (-z').toNat :=
            add_le_add (intShift_le_add_toNat _ _) le_rfl
          _ = _ := by push_cast; rw [add_assoc]
      rw [Galaxy.mk_rep, Galaxy.mk_rep] at this
      exact not_le_of_gt h this
    · exact strictMono_intShift _ h

private lemma surjective_orderTypeToModel :
    Function.Surjective (orderTypeToModel : ℕ ⊕ₗ (Galaxy M ×ₗ ℤ) → M) := by
  have key (x y : M) (n : ℕ) (h : x ≤ y) (h' : y ≤ x + n) : ∃ k : ℕ, y = x + k := by
    obtain ⟨d, rfl⟩ := exists_add_of_le h
    obtain ⟨k, rfl⟩ := eq_nat_of_le_nat (le_of_add_le_add_left h')
    use k
  intro x
  by_cases hx : IsNonstandardElement x
  · obtain ⟨a, rfl⟩ : ∃ a : NonstandardElement M, (a : M) = x := by use ⟨x, hx⟩
    obtain ⟨⟨n, hn⟩, ⟨m, hm⟩⟩ := Galaxy.mk_eq_mk.mp (Galaxy.mk_rep (Galaxy.mk a))
    rcases le_total (a : M) (Galaxy.rep (Galaxy.mk a)) with h | h
    · obtain ⟨k, hk⟩ := key _ _ _ h hn
      use toLex (Sum.inr (toLex (Galaxy.mk a, -k)))
      simp [orderTypeToModel, intShift, hk]
    · obtain ⟨k, hk⟩ := key _ _ _ h hm
      use toLex (Sum.inr (toLex (Galaxy.mk a, k)))
      simp [orderTypeToModel, intShift, hk]
  · change ¬∀ m : ℕ, (m : M) < x at hx
    push Not at hx
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, rfl⟩ := eq_nat_of_le_nat hm
    use toLex (Sum.inl n)
    rfl

variable (M) in
/-- A model of $\mathsf{PA}^-$ has order type $\mathbb{N} + \mathbb{Z} \cdot \nu$, where $\nu$ is
the order of its galaxies.
- [Kay91, §6.2] -/
@[no_expose]
noncomputable def orderIsoGalaxy : M ≃o ℕ ⊕ₗ (Galaxy M ×ₗ ℤ) :=
  (StrictMono.orderIsoOfSurjective _ strictMono_orderTypeToModel
    surjective_orderTypeToModel).symm

end FFL.FirstOrder.Arithmetic
