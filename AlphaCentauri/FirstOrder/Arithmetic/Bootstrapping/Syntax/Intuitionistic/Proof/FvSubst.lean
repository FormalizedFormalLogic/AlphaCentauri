module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Intuitionistic.FvSubst
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Intuitionistic.Proof.Basic

/-!
# Substitution for free variables in coded derivations of `LJ`

Derivability in `LJ` on codes inside a model of `𝗜𝚺₁` is closed under substitution of terms for
the free variables.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.Encodable] [L.LORDefinable]

/-! ### Substitution in a set of formulas -/

section setFvSubstᵢ

variable (L)

noncomputable def setFvSubstᵢ (w s : V) : V :=
  Classical.choose! (sigma₁_replacement (f := fvSubstᵢ L w) (by definability) s)

noncomputable def setFvSubstᵢGraph : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “t w s. (∀ y ∈' t, ∃ x ∈' s, !(fvSubstᵢGraph L) y w x) ∧
    (∀ x ∈' s, ∃ y, !(fvSubstᵢGraph L) y w x ∧ y ∈ t)”

variable {L} {p s t w x y : V}

@[simp, grind =]
lemma mem_setFvSubstᵢ_iff : y ∈ setFvSubstᵢ L w s ↔ ∃ x ∈ s, y = fvSubstᵢ L w x :=
  Classical.choose!_spec (sigma₁_replacement (f := fvSubstᵢ L w) (by definability) s) y

lemma fvSubstᵢ_mem_setFvSubstᵢ (h : p ∈ s) : fvSubstᵢ L w p ∈ setFvSubstᵢ L w s :=
  mem_setFvSubstᵢ_iff.mpr ⟨p, h, rfl⟩

private lemma setFvSubstᵢ_graph : t = setFvSubstᵢ L w s ↔
    (∀ y ∈ t, ∃ x ∈ s, y = fvSubstᵢ L w x) ∧ (∀ x ∈ s, fvSubstᵢ L w x ∈ t) := by
  constructor
  · rintro rfl
    exact ⟨fun _ ↦ mem_setFvSubstᵢ_iff.mp, fun x hx ↦ fvSubstᵢ_mem_setFvSubstᵢ hx⟩
  · rintro ⟨h₁, h₂⟩
    apply mem_ext
    intro y
    grind

instance setFvSubstᵢ.defined : 𝚺ᴬ₁-Function₂[V] setFvSubstᵢ L via setFvSubstᵢGraph L :=
  .mk fun v ↦ by simp [setFvSubstᵢGraph, setFvSubstᵢ_graph]

instance setFvSubstᵢ.definable : 𝚺ᴬ₁-Function₂[V] setFvSubstᵢ L := setFvSubstᵢ.defined.to_definable

@[simp, grind =]
lemma setFvSubstᵢ_insert :
    setFvSubstᵢ L w (insert p s) = insert (fvSubstᵢ L w p) (setFvSubstᵢ L w s) :=
  mem_ext <| by simp

@[grind =]
lemma setFvSubstᵢ_union : setFvSubstᵢ L w (s ∪ t) = setFvSubstᵢ L w s ∪ setFvSubstᵢ L w t :=
  mem_ext <| by simp [or_and_right, exists_or]

@[grind .]
lemma IsFormulaSetᵢ.setFvSubstᵢ (hw : IsSemitermVec L (len w) 0 w) (hs : IsFormulaSetᵢ L s) :
    IsFormulaSetᵢ L (setFvSubstᵢ L w s) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_setFvSubstᵢ_iff.mp hy
  exact (hs x hx).fvSubst hw

lemma setFvSubstᵢ_eq_self (h : ∀ x ∈ s, IsSentenceᵢ L x) : setFvSubstᵢ L w s = s := by
  apply mem_ext
  intro y
  rw [mem_setFvSubstᵢ_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [(h x hx).fvSubstᵢ_eq_self]
  · exact fun hy ↦ ⟨y, hy, (h y hy).fvSubstᵢ_eq_self.symm⟩

lemma setShiftᵢ_setFvSubstᵢ (hw : IsSemitermVec L (len w) 0 w) (hs : IsFormulaSetᵢ L s) :
    setShiftᵢ L (setFvSubstᵢ L w s) =
      setFvSubstᵢ L (^&0 ∷ termShiftVec L (len w) w) (setShiftᵢ L s) := mem_ext fun y ↦ by
  simp only [mem_setShiftᵢ_iff, mem_setFvSubstᵢ_iff]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, shiftᵢ_fvSubstᵢ hw (hs x hx)⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, (shiftᵢ_fvSubstᵢ hw (hs x hx)).symm⟩

end setFvSubstᵢ

/-! ### Derivations -/

section

variable {d p r s w : V}

/-- The entries `termFvSubst L w ^&(x + 1)` for `x < d`. -/
private noncomputable def tailVec (L : Language) [L.Encodable] [L.LORDefinable] (d w : V) : V :=
  termFvSubstVec L d w (termShiftVec L d (fvarVec d))

private lemma isSemitermVec_tailVec (hw : IsSemitermVec L (len w) 0 w) :
    IsSemitermVec L d 0 (tailVec L d w) :=
  hw.termFvSubstVec (isSemitermVec_fvarVec d 0).termShiftVec

private lemma termFvSubst_tailVec_fvar {x : V} (hx : x < d) :
    termFvSubst L (tailVec L d w) ^&x = termFvSubst L w ^&(x + 1) := by
  have h : IsUTermVec L d (termShiftVec L d (fvarVec d) : V) :=
    (isSemitermVec_fvarVec d 0).termShiftVec.isUTerm
  have hl : len (tailVec L d w) = d := len_termFvSubstVec h
  rw [termFvSubst_fvar, hl, ite_eq_left hx, tailVec, nth_termFvSubstVec h hx,
    nth_termShiftVec (isSemitermVec_fvarVec d 0).isUTerm hx, nth_fvarVec d x hx, termShift_fvar]

private lemma fvSubstᵢ_shiftᵢ_tailVec (hp : IsFormulaᵢ L p) (hd : p ≤ d) :
    fvSubstᵢ L w (shiftᵢ L p) = fvSubstᵢ L (tailVec L d w) p :=
  fvSubstᵢ_shiftᵢ_eq hp.isUFormulaᵢ fun x hx ↦
    (termFvSubst_tailVec_fvar <| lt_of_lt_of_le (lt_of_mem_freeVariablesᵢ hp.isUFormulaᵢ x hx)
      hd).symm

private lemma setFvSubstᵢ_setShiftᵢ_tailVec (hs : IsFormulaSetᵢ L s) (hd : s ≤ d) :
    setFvSubstᵢ L w (setShiftᵢ L s) = setFvSubstᵢ L (tailVec L d w) s := by
  have e (x : V) (hx : x ∈ s) : fvSubstᵢ L w (shiftᵢ L x) = fvSubstᵢ L (tailVec L d w) x :=
    fvSubstᵢ_shiftᵢ_tailVec (hs x hx) (le_trans (le_of_lt <| lt_of_mem hx) hd)
  apply mem_ext
  intro y
  simp only [mem_setShiftᵢ_iff, mem_setFvSubstᵢ_iff]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, e x hx⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, (e x hx).symm⟩

/-- A bound on the vectors substituted in the premises of the derivation `d`. -/
private noncomputable def fvSubstBound (L : Language) [L.Encodable] [L.LORDefinable]
    (d w : V) : V :=
  w + (^&0 ∷ termShiftVec L (len w) w) + tailVec L d w

private instance : 𝚺ᴬ₁-Function₂ (fvSubstBound L : V → V → V) := by
  unfold fvSubstBound tailVec
  definability

private lemma derivableᵢ_fvSubst_aux (d w : V) :
    Derivationᵢ L d → IsSemitermVec L (len w) 0 w →
      Derivableᵢ L (setFvSubstᵢ L w (π₁ (fstIdx d))) (fvSubstᵢ L w (π₂ (fstIdx d))) := by
  induction d, w using bounded_all_sigma1_order_induction'' (V := V)
      (f := fvSubstBound L) inferInstance with
  | definable => definability
  | ind d w ih =>
    intro hd hw
    obtain ⟨s, r, p, q, d₁, d₂, rfl, hs, hr, hstep⟩ : ∃ s r p q d₁ d₂,
        d = derivationNodeᵢ ⟪s, r⟫ p q d₁ d₂ ∧ IsFormulaSetᵢ L s ∧ IsFormulaᵢ L r ∧
          Stepᵢ L (DerivationOfᵢ L) s r p q d₁ d₂ := by
      obtain ⟨p, q, d₁, d₂, h⟩ := derivationOfᵢ_iff.mp
        (show DerivationOfᵢ L d (π₁ (fstIdx d)) (π₂ (fstIdx d)) from ⟨by simp, hd⟩)
      exact ⟨_, _, p, q, d₁, d₂, h⟩
    rw [fstIdx_derivationNodeᵢ, pi₁_pair, pi₂_pair]
    set d := derivationNodeᵢ ⟪s, r⟫ p q d₁ d₂
    have hsw := hs.setFvSubstᵢ hw
    have hrw := hr.fvSubst hw
    have key {e s' r' w' : V} (h : DerivationOfᵢ L e s' r') (he : e < d)
        (hb : w' ≤ fvSubstBound L d w) (hw' : IsSemitermVec L (len w') 0 w') :
        Derivableᵢ L (setFvSubstᵢ L w' s') (fvSubstᵢ L w' r') := by
      simpa [h.1] using ih e he w' hb h.2 hw'
    have same {e s' r' : V} (h : DerivationOfᵢ L e s' r') (he : e < d) :
        Derivableᵢ L (setFvSubstᵢ L w s') (fvSubstᵢ L w r') :=
      key h he (le_trans le_self_add le_self_add) hw
    have up {e s' r' : V} (h : DerivationOfᵢ L e s' r') (he : e < d) :=
      key h he (le_trans le_add_self le_self_add) hw.fvar_cons_termShiftVec
    have hd₁ : d₁ < d := by simp [d]
    have hd₂ : d₂ < d := by simp [d]
    have formula {e s' r' : V} (h : DerivationOfᵢ L e s' r') :
        IsFormulaSetᵢ L s' ∧ IsFormulaᵢ L r' :=
      have h' : Derivableᵢ L s' r' := ⟨e, h⟩
      ⟨h'.isFormulaSetᵢ, h'.isFormulaᵢ⟩
    cases hstep with
    | initial h => exact .initial hsw (fvSubstᵢ_mem_setFvSubstᵢ h)
    | falsum h =>
      exact .falsum hsw hrw (by simpa using fvSubstᵢ_mem_setFvSubstᵢ (L := L) (w := w) h)
    | weakening h h₁ =>
      apply Derivableᵢ.weakening hsw _ (same h₁ hd₁)
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_setFvSubstᵢ_iff.mp hy
      exact fvSubstᵢ_mem_setFvSubstᵢ (h hx)
    | shift e e' h₁ =>
      obtain ⟨hp, hq⟩ := formula h₁
      have hl : IsSemitermVec L d 0 (tailVec L d w) := isSemitermVec_tailVec hw
      rw [e, e', setFvSubstᵢ_setShiftᵢ_tailVec (d := d) hp (by simp [d, le_of_lt]),
        fvSubstᵢ_shiftᵢ_tailVec (d := d) hq (by simp [d, le_of_lt])]
      exact key h₁ hd₁ le_add_self (by rw [hl.lh]; exact hl)
    | cut h₁ h₂ =>
      exact (same h₁ hd₁).cut (by simpa using same h₂ hd₂)
    | andRight e h₁ h₂ =>
      have hp := (formula h₁).2.isUFormulaᵢ
      have hq := (formula h₂).2.isUFormulaᵢ
      rw [e, fvSubstᵢ_and hp hq]
      exact (same h₁ hd₁).andRight (same h₂ hd₂)
    | andLeft h h₁ =>
      have hpq := (IsSemiformulaᵢ.and.mp (hs _ h))
      have h' := fvSubstᵢ_mem_setFvSubstᵢ (L := L) (w := w) h
      rw [fvSubstᵢ_and hpq.1.isUFormulaᵢ hpq.2.isUFormulaᵢ] at h'
      exact .andLeft h' (by simpa using same h₁ hd₁)
    | orRight₁ e h₁ =>
      have hpq := IsSemiformulaᵢ.or.mp (e ▸ hr)
      rw [e, fvSubstᵢ_or hpq.1.isUFormulaᵢ hpq.2.isUFormulaᵢ]
      exact .orRight₁ (hpq.2.fvSubst hw) (same h₁ hd₁)
    | orRight₂ e h₁ =>
      have hpq := IsSemiformulaᵢ.or.mp (e ▸ hr)
      rw [e, fvSubstᵢ_or hpq.1.isUFormulaᵢ hpq.2.isUFormulaᵢ]
      exact .orRight₂ (hpq.1.fvSubst hw) (same h₁ hd₁)
    | orLeft h h₁ h₂ =>
      have hpq := (IsSemiformulaᵢ.or.mp (hs _ h))
      have h' := fvSubstᵢ_mem_setFvSubstᵢ (L := L) (w := w) h
      rw [fvSubstᵢ_or hpq.1.isUFormulaᵢ hpq.2.isUFormulaᵢ] at h'
      exact .orLeft h' (by simpa using same h₁ hd₁) (by simpa using same h₂ hd₂)
    | impRight e h₁ =>
      have hpq := IsSemiformulaᵢ.imp.mp (e ▸ hr)
      rw [e, fvSubstᵢ_imp hpq.1.isUFormulaᵢ hpq.2.isUFormulaᵢ]
      exact .impRight (by simpa using same h₁ hd₁)
    | impLeft h h₁ h₂ =>
      have hpq := (IsSemiformulaᵢ.imp.mp (hs _ h))
      have h' := fvSubstᵢ_mem_setFvSubstᵢ (L := L) (w := w) h
      rw [fvSubstᵢ_imp hpq.1.isUFormulaᵢ hpq.2.isUFormulaᵢ] at h'
      exact .impLeft h' (same h₁ hd₁) (by simpa using same h₂ hd₂)
    | allRight e h₁ =>
      have hp : IsSemiformulaᵢ L 1 p := by simpa [e] using hr
      rw [e, fvSubstᵢ_all hp.isUFormulaᵢ]
      apply Derivableᵢ.allRight (hp.fvSubst hw)
      rw [setShiftᵢ_setFvSubstᵢ hw hs, freeᵢ_fvSubstᵢ hw hp]
      exact up h₁ hd₁
    | allLeft h ht h₁ =>
      have hp : IsSemiformulaᵢ L 1 p := by simpa using hs _ h
      have h' := fvSubstᵢ_mem_setFvSubstᵢ (L := L) (w := w) h
      rw [fvSubstᵢ_all hp.isUFormulaᵢ] at h'
      apply Derivableᵢ.allLeft h' (ht.termFvSubst hw)
      simpa [fvSubstᵢ_substs1ᵢ hw ht hp] using same h₁ hd₁
    | exsRight e ht h₁ =>
      have hp : IsSemiformulaᵢ L 1 p := by simpa [e] using hr
      rw [e, fvSubstᵢ_exs hp.isUFormulaᵢ]
      apply Derivableᵢ.exsRight (hp.fvSubst hw) (ht.termFvSubst hw)
      simpa [fvSubstᵢ_substs1ᵢ hw ht hp] using same h₁ hd₁
    | exsLeft h h₁ =>
      have hp : IsSemiformulaᵢ L 1 p := by simpa using hs _ h
      have h' := fvSubstᵢ_mem_setFvSubstᵢ (L := L) (w := w) h
      rw [fvSubstᵢ_exs hp.isUFormulaᵢ] at h'
      apply Derivableᵢ.exsLeft h'
      rw [setShiftᵢ_setFvSubstᵢ hw hs, freeᵢ_fvSubstᵢ hw hp, shiftᵢ_fvSubstᵢ hw hr,
        ← setFvSubstᵢ_insert]
      exact up h₁ hd₁

/-- Derivability is closed under substitution of terms for free variables. -/
theorem Derivableᵢ.fvSubst (hw : IsSemitermVec L (len w) 0 w) (h : Derivableᵢ L s r) :
    Derivableᵢ L (setFvSubstᵢ L w s) (fvSubstᵢ L w r) := by
  obtain ⟨d, hd⟩ := h
  simpa [hd.1] using derivableᵢ_fvSubst_aux d w hd.2 hw

end

end FFL.FirstOrder.Arithmetic.Bootstrapping
