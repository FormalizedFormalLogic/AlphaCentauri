module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.FefermanDerivability

/-!
# Equivalence of coded formulas with bound variables

Inside a model of `𝗜𝚺₁`, the derivability of two coded formulas from each other over a represented
set of axioms, for formulas that may have bound variables.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ### Equivalence -/

/-- `p` and `q`, with `n` bound variables, are derivable from each other, in `LJ` with finitely many
sentences satisfying `τ`, at fresh variables. -/
def FefermanEquivᵢ (τ : ArithmeticSemisentence 1) (n p q : V) : Prop :=
  IsSemiformulaᵢ ℒₒᵣ n p ∧ IsSemiformulaᵢ ℒₒᵣ n q ∧
    FefermanDerivableᵢ τ
      {substᵢ ℒₒᵣ (fvarVecFrom ‖freeVariablesᵢ ℒₒᵣ (p ^🡒 q)‖ n) p}
      (substᵢ ℒₒᵣ (fvarVecFrom ‖freeVariablesᵢ ℒₒᵣ (p ^🡒 q)‖ n) q) ∧
    FefermanDerivableᵢ τ
      {substᵢ ℒₒᵣ (fvarVecFrom ‖freeVariablesᵢ ℒₒᵣ (p ^🡒 q)‖ n) q}
      (substᵢ ℒₒᵣ (fvarVecFrom ‖freeVariablesᵢ ℒₒᵣ (p ^🡒 q)‖ n) p)

instance FefermanEquivᵢ.definable (τ : 𝚺ᴬ₁.Semisentence 1) :
    𝚺ᴬ₁-Relation₃[V] FefermanEquivᵢ τ.val := by
  unfold FefermanEquivᵢ
  definability

/-- instance for definability tactic -/
instance FefermanEquivᵢ.definable' (τ : 𝚺ᴬ₁.Semisentence 1) :
    𝚺ᴬ_[0 + 1]-Relation₃[V] FefermanEquivᵢ τ.val := FefermanEquivᵢ.definable τ

namespace FefermanEquivᵢ

variable {τ : ArithmeticSemisentence 1} {m n p p₁ p₂ q q₁ q₂ r s v : V}

@[grind →]
lemma isSemiformulaᵢ_left (h : FefermanEquivᵢ τ n p q) : IsSemiformulaᵢ ℒₒᵣ n p := h.1

@[grind →]
lemma isSemiformulaᵢ_right (h : FefermanEquivᵢ τ n p q) : IsSemiformulaᵢ ℒₒᵣ n q := h.2.1

private lemma derivable_of_fvarVecFrom (hp : IsSemiformulaᵢ ℒₒᵣ n p) (hq : IsSemiformulaᵢ ℒₒᵣ n q)
    (hmp : ∀ x ∈ freeVariablesᵢ ℒₒᵣ p, x < m) (hmq : ∀ x ∈ freeVariablesᵢ ℒₒᵣ q, x < m)
    (h : FefermanDerivableᵢ τ {substᵢ ℒₒᵣ (fvarVecFrom m n) p}
      (substᵢ ℒₒᵣ (fvarVecFrom m n) q)) (hv : IsSemitermVec ℒₒᵣ n 0 v)
    (hs : FefermanDerivableᵢ τ s (substᵢ ℒₒᵣ v p)) :
    FefermanDerivableᵢ τ s (substᵢ ℒₒᵣ v q) := by
  replace h := h.fvSubst (isSemitermVec_vecAppend_fvarVec (m := m) hv)
  have e (x w : V) : fvSubstImageᵢ ℒₒᵣ w {x} = ({fvSubstᵢ ℒₒᵣ w x} : V) := mem_ext <| by simp
  rw [e, fvSubstᵢ_substᵢ_fvarVecFrom hp hmp hv, fvSubstᵢ_substᵢ_fvarVecFrom hq hmq hv] at h
  exact h.cut_singleton hs

/-- Equivalent formulas are derivable from the same formulas at all terms. -/
theorem derivable_iff (h : FefermanEquivᵢ τ n p q) (hv : IsSemitermVec ℒₒᵣ n 0 v) :
    FefermanDerivableᵢ τ s (substᵢ ℒₒᵣ v p) ↔ FefermanDerivableᵢ τ s (substᵢ ℒₒᵣ v q) := by
  obtain ⟨hp, hq, h₁, h₂⟩ := h
  have hmp : ∀ x ∈ freeVariablesᵢ ℒₒᵣ p, x < ‖freeVariablesᵢ ℒₒᵣ (p ^🡒 q)‖ := fun x hx ↦
    lt_length_of_mem <| by simp [hp.isUFormulaᵢ, hq.isUFormulaᵢ, hx]
  have hmq : ∀ x ∈ freeVariablesᵢ ℒₒᵣ q, x < ‖freeVariablesᵢ ℒₒᵣ (p ^🡒 q)‖ := fun x hx ↦
    lt_length_of_mem <| by simp [hp.isUFormulaᵢ, hq.isUFormulaᵢ, hx]
  exact ⟨derivable_of_fvarVecFrom hp hq hmp hmq h₁ hv,
    derivable_of_fvarVecFrom hq hp hmq hmp h₂ hv⟩

lemma derivable_iff_zero (h : FefermanEquivᵢ τ 0 p q) :
    FefermanDerivableᵢ τ s p ↔ FefermanDerivableᵢ τ s q := by
  have := h.derivable_iff (s := s) (v := 0) (by simp)
  rwa [substᵢ_eq_self h.1 (by simp) (by simp), substᵢ_eq_self h.2.1 (by simp) (by simp)] at this

lemma intro (hp : IsSemiformulaᵢ ℒₒᵣ n p) (hq : IsSemiformulaᵢ ℒₒᵣ n q)
    (h : ∀ v s : V, IsSemitermVec ℒₒᵣ n 0 v → IsFormulaSetᵢ ℒₒᵣ s →
      (FefermanDerivableᵢ τ s (substᵢ ℒₒᵣ v p) ↔ FefermanDerivableᵢ τ s (substᵢ ℒₒᵣ v q))) :
    FefermanEquivᵢ τ n p q := by
  have hv := isSemitermVec_fvarVecFrom (L := ℒₒᵣ) ‖freeVariablesᵢ ℒₒᵣ (p ^🡒 q)‖ n 0
  use hp, hq
  constructor
  · exact (h _ _ hv (by simp [hp.subst hv])).mp <| .initial (by simp [hp.subst hv]) (by simp)
  · exact (h _ _ hv (by simp [hq.subst hv])).mpr <| .initial (by simp [hq.subst hv]) (by simp)

private lemma of_fvarVecFrom (hp : IsSemiformulaᵢ ℒₒᵣ n p) (hq : IsSemiformulaᵢ ℒₒᵣ n q)
    (hmp : ∀ x ∈ freeVariablesᵢ ℒₒᵣ p, x < m) (hmq : ∀ x ∈ freeVariablesᵢ ℒₒᵣ q, x < m)
    (h₁ : FefermanDerivableᵢ τ {substᵢ ℒₒᵣ (fvarVecFrom m n) p}
      (substᵢ ℒₒᵣ (fvarVecFrom m n) q))
    (h₂ : FefermanDerivableᵢ τ {substᵢ ℒₒᵣ (fvarVecFrom m n) q}
      (substᵢ ℒₒᵣ (fvarVecFrom m n) p)) :
    FefermanEquivᵢ τ n p q :=
  .intro hp hq fun _ _ hv _ ↦ ⟨derivable_of_fvarVecFrom hp hq hmp hmq h₁ hv,
    derivable_of_fvarVecFrom hq hp hmq hmp h₂ hv⟩

@[refl]
lemma refl (hp : IsSemiformulaᵢ ℒₒᵣ n p) : FefermanEquivᵢ τ n p p :=
  .intro hp hp fun _ _ _ _ ↦ Iff.rfl

@[symm]
lemma symm (h : FefermanEquivᵢ τ n p q) : FefermanEquivᵢ τ n q p :=
  .intro h.2.1 h.1 fun _ _ hv _ ↦ (h.derivable_iff hv).symm

@[trans]
lemma trans (h₁ : FefermanEquivᵢ τ n p q) (h₂ : FefermanEquivᵢ τ n q r) :
    FefermanEquivᵢ τ n p r :=
  .intro h₁.1 h₂.2.1 fun _ _ hv _ ↦ (h₁.derivable_iff hv).trans (h₂.derivable_iff hv)

/-! ### Congruence -/

private lemma and_mp (h₁ : FefermanEquivᵢ τ n p₁ q₁) (h₂ : FefermanEquivᵢ τ n p₂ q₂)
    (hv : IsSemitermVec ℒₒᵣ n 0 v) (h : FefermanDerivableᵢ τ s (substᵢ ℒₒᵣ v (p₁ ^⋏ p₂))) :
    FefermanDerivableᵢ τ s (substᵢ ℒₒᵣ v (q₁ ^⋏ q₂)) := by
  rw [substᵢ_and h₁.1.isUFormulaᵢ h₂.1.isUFormulaᵢ] at h
  rw [substᵢ_and h₁.2.1.isUFormulaᵢ h₂.2.1.isUFormulaᵢ]
  exact ((h₁.derivable_iff hv).mp h.and_left).andRight ((h₂.derivable_iff hv).mp h.and_right)

@[grind .]
lemma and (h₁ : FefermanEquivᵢ τ n p₁ q₁) (h₂ : FefermanEquivᵢ τ n p₂ q₂) :
    FefermanEquivᵢ τ n (p₁ ^⋏ p₂) (q₁ ^⋏ q₂) :=
  .intro (by simp [h₁.1, h₂.1]) (by simp [h₁.2.1, h₂.2.1]) fun _ _ hv _ ↦
    ⟨and_mp h₁ h₂ hv, and_mp h₁.symm h₂.symm hv⟩

private lemma or_mp (h₁ : FefermanEquivᵢ τ n p₁ q₁) (h₂ : FefermanEquivᵢ τ n p₂ q₂)
    (hv : IsSemitermVec ℒₒᵣ n 0 v) (h : FefermanDerivableᵢ τ s (substᵢ ℒₒᵣ v (p₁ ^⋎ p₂))) :
    FefermanDerivableᵢ τ s (substᵢ ℒₒᵣ v (q₁ ^⋎ q₂)) := by
  have hs := h.isFormulaSetᵢ
  rw [substᵢ_or h₁.1.isUFormulaᵢ h₂.1.isUFormulaᵢ] at h
  rw [substᵢ_or h₁.2.1.isUFormulaᵢ h₂.2.1.isUFormulaᵢ]
  apply h.cut
  apply FefermanDerivableᵢ.orLeft
  · apply FefermanDerivableᵢ.orRight₁ (h₂.2.1.subst hv)
    exact (h₁.derivable_iff hv).mp <| .initial (by simp [hs, h₁.1.subst hv]) (by simp)
  · apply FefermanDerivableᵢ.orRight₂ (h₁.2.1.subst hv)
    exact (h₂.derivable_iff hv).mp <| .initial (by simp [hs, h₂.1.subst hv]) (by simp)

@[grind .]
lemma or (h₁ : FefermanEquivᵢ τ n p₁ q₁) (h₂ : FefermanEquivᵢ τ n p₂ q₂) :
    FefermanEquivᵢ τ n (p₁ ^⋎ p₂) (q₁ ^⋎ q₂) :=
  .intro (by simp [h₁.1, h₂.1]) (by simp [h₁.2.1, h₂.2.1]) fun _ _ hv _ ↦
    ⟨or_mp h₁ h₂ hv, or_mp h₁.symm h₂.symm hv⟩

private lemma imp_mp (h₁ : FefermanEquivᵢ τ n p₁ q₁) (h₂ : FefermanEquivᵢ τ n p₂ q₂)
    (hv : IsSemitermVec ℒₒᵣ n 0 v) (h : FefermanDerivableᵢ τ s (substᵢ ℒₒᵣ v (p₁ ^🡒 p₂))) :
    FefermanDerivableᵢ τ s (substᵢ ℒₒᵣ v (q₁ ^🡒 q₂)) := by
  have hs := h.isFormulaSetᵢ
  have hq₁ := h₁.2.1.subst hv
  rw [substᵢ_imp h₁.1.isUFormulaᵢ h₂.1.isUFormulaᵢ] at h
  rw [substᵢ_imp h₁.2.1.isUFormulaᵢ h₂.2.1.isUFormulaᵢ]
  apply FefermanDerivableᵢ.impRight
  apply (h₂.derivable_iff hv).mp
  exact (h.weakening_insert hq₁).mp <| (h₁.derivable_iff hv).mpr <|
    .initial (by simp [hs, hq₁]) (by simp)

@[grind .]
lemma imp (h₁ : FefermanEquivᵢ τ n p₁ q₁) (h₂ : FefermanEquivᵢ τ n p₂ q₂) :
    FefermanEquivᵢ τ n (p₁ ^🡒 p₂) (q₁ ^🡒 q₂) :=
  .intro (by simp [h₁.1, h₂.1]) (by simp [h₁.2.1, h₂.2.1]) fun _ _ hv _ ↦
    ⟨imp_mp h₁ h₂ hv, imp_mp h₁.symm h₂.symm hv⟩

@[grind .]
lemma subst {w : V} (h : FefermanEquivᵢ τ n p q) (hw : IsSemitermVec ℒₒᵣ n m w) :
    FefermanEquivᵢ τ m (substᵢ ℒₒᵣ w p) (substᵢ ℒₒᵣ w q) :=
  .intro (h.1.subst hw) (h.2.1.subst hw) fun v s hv _ ↦ by
    rw [substᵢ_substᵢ h.1 hv hw, substᵢ_substᵢ h.2.1 hv hw]
    exact h.derivable_iff (hv.termSubstVec hw)

private lemma shift_mp (h : FefermanEquivᵢ τ n p q) (m : V) :
    FefermanDerivableᵢ τ {substᵢ ℒₒᵣ (fvarVecFrom (m + 1) n) (shiftᵢ ℒₒᵣ p)}
      (substᵢ ℒₒᵣ (fvarVecFrom (m + 1) n) (shiftᵢ ℒₒᵣ q)) := by
  have hv := isSemitermVec_fvarVecFrom (L := ℒₒᵣ) m n 0
  have h₁ : FefermanDerivableᵢ τ {substᵢ ℒₒᵣ (fvarVecFrom m n) p}
      (substᵢ ℒₒᵣ (fvarVecFrom m n) q) :=
    (h.derivable_iff hv).mp <| .initial (by simp [h.1.subst hv]) (by simp)
  have e (x : V) : setShiftᵢ ℒₒᵣ {x} = ({shiftᵢ ℒₒᵣ x} : V) := mem_ext <| by simp
  simpa [e, shiftᵢ_substᵢ h.1 hv, shiftᵢ_substᵢ h.2.1 hv, termShiftVec_fvarVecFrom] using h₁.shift

@[grind .]
lemma shift (h : FefermanEquivᵢ τ n p q) :
    FefermanEquivᵢ τ n (shiftᵢ ℒₒᵣ p) (shiftᵢ ℒₒᵣ q) := by
  have hm (x : V) (hx : x ∈ freeVariablesᵢ ℒₒᵣ (shiftᵢ ℒₒᵣ p ^🡒 shiftᵢ ℒₒᵣ q)) :
      x < ‖freeVariablesᵢ ℒₒᵣ (shiftᵢ ℒₒᵣ p ^🡒 shiftᵢ ℒₒᵣ q)‖ + 1 :=
    (lt_length_of_mem hx).trans <| by simp
  rw [freeVariablesᵢ_imp h.1.shift.isUFormulaᵢ h.2.1.shift.isUFormulaᵢ] at hm
  exact of_fvarVecFrom h.1.shift h.2.1.shift (fun x hx ↦ hm x <| by simp [hx])
    (fun x hx ↦ hm x <| by simp [hx]) (h.shift_mp _) (h.symm.shift_mp _)

private lemma free_substᵢ_qVec_iff (h : FefermanEquivᵢ τ (n + 1) p q)
    (hv : IsSemitermVec ℒₒᵣ n 0 v) :
    FefermanDerivableᵢ τ s (freeᵢ ℒₒᵣ (substᵢ ℒₒᵣ (qVec ℒₒᵣ v) p)) ↔
      FefermanDerivableᵢ τ s (freeᵢ ℒₒᵣ (substᵢ ℒₒᵣ (qVec ℒₒᵣ v) q)) := by
  rw [freeᵢ_substᵢ_qVec h.1 hv, freeᵢ_substᵢ_qVec h.2.1 hv]
  exact h.shift.derivable_iff (by simp [hv.termShiftVec])

private lemma all_mp (h₁ : FefermanEquivᵢ τ (n + 1) p q) (hv : IsSemitermVec ℒₒᵣ n 0 v)
    (h : FefermanDerivableᵢ τ s (substᵢ ℒₒᵣ v (^∀ p))) :
    FefermanDerivableᵢ τ s (substᵢ ℒₒᵣ v (^∀ q)) := by
  have hv' : IsSemitermVec ℒₒᵣ (n + 1) 1 (qVec ℒₒᵣ v) := by simpa using hv.qVec
  rw [substᵢ_all h₁.1.isUFormulaᵢ] at h
  rw [substᵢ_all h₁.2.1.isUFormulaᵢ]
  apply FefermanDerivableᵢ.allRight (h₁.2.1.subst hv')
  apply (h₁.free_substᵢ_qVec_iff hv).mp
  have h := h.shift
  rw [shiftᵢ_all (h₁.1.subst hv').isUFormulaᵢ] at h
  exact h.specialize (by simp)

@[grind .]
lemma all (h : FefermanEquivᵢ τ (n + 1) p q) : FefermanEquivᵢ τ n (^∀ p) (^∀ q) :=
  .intro (by simp [h.1]) (by simp [h.2.1]) fun _ _ hv _ ↦ ⟨all_mp h hv, all_mp h.symm hv⟩

private lemma exs_mp (h₁ : FefermanEquivᵢ τ (n + 1) p q) (hv : IsSemitermVec ℒₒᵣ n 0 v)
    (h : FefermanDerivableᵢ τ s (substᵢ ℒₒᵣ v (^∃ p))) :
    FefermanDerivableᵢ τ s (substᵢ ℒₒᵣ v (^∃ q)) := by
  have hs := h.isFormulaSetᵢ
  have hv' : IsSemitermVec ℒₒᵣ (n + 1) 1 (qVec ℒₒᵣ v) := by simpa using hv.qVec
  have hp := h₁.1.subst hv'
  have hq := h₁.2.1.subst hv'
  rw [substᵢ_exs h₁.1.isUFormulaᵢ] at h
  rw [substᵢ_exs h₁.2.1.isUFormulaᵢ]
  apply h.cut
  apply FefermanDerivableᵢ.exsLeft hp
  rw [shiftᵢ_exs hq.isUFormulaᵢ]
  apply FefermanDerivableᵢ.exsRight hq.shift (show IsTerm ℒₒᵣ ^&0 by simp)
  exact (h₁.free_substᵢ_qVec_iff hv).mp <| .initial (by simp [hs, hp]) (by simp)

@[grind .]
lemma exs (h : FefermanEquivᵢ τ (n + 1) p q) : FefermanEquivᵢ τ n (^∃ p) (^∃ q) :=
  .intro (by simp [h.1]) (by simp [h.2.1]) fun _ _ hv _ ↦ ⟨exs_mp h hv, exs_mp h.symm hv⟩

end FefermanEquivᵢ

end FFL.FirstOrder.Arithmetic.Bootstrapping
