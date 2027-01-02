module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.Syntax.Proof.Depth

/-!
# Derivability relations on codes

Inside a model of `𝗜𝚺₁`, the relations between coded finite sets of formulas and coded formulas that
are closed under the rules of `LJ` as far as these lead to formulas of bounded depth.
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma depthᵢ_setShiftᵢ_le {n s : V} (h : ∀ x ∈ s, depthᵢ ℒₒᵣ x ≤ n) :
    ∀ x ∈ setShiftᵢ ℒₒᵣ s, depthᵢ ℒₒᵣ x ≤ n := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_setShiftᵢ_iff.mp hx
  simpa using h y hy

/-- `D` is a `𝚺ᴬ₁`-definable relation closed under substitution and under every rule of `LJ` whose
conclusion consists of formulas of depth at most `n`. -/
structure IsDerivabilityᵢ (n : V) (D : V → V → Prop) : Prop where
  definable : 𝚺ᴬ₁-Relation D
  isFormulaSetᵢ {s r : V} : D s r → IsFormulaSetᵢ ℒₒᵣ s
  isFormulaᵢ {s r : V} : D s r → IsFormulaᵢ ℒₒᵣ r
  of_step {s r p q : V} : IsFormulaSetᵢ ℒₒᵣ s → IsFormulaᵢ ℒₒᵣ r → (∀ x ∈ s, depthᵢ ℒₒᵣ x ≤ n) →
    depthᵢ ℒₒᵣ r ≤ n → Stepᵢ ℒₒᵣ (fun _ ↦ D) s r p q 0 0 → D s r
  fvSubst {s r w : V} : IsSemitermVec ℒₒᵣ (len w) 0 w → D s r →
    D (fvSubstImageᵢ ℒₒᵣ w s) (fvSubstᵢ ℒₒᵣ w r)

namespace IsDerivabilityᵢ

variable {n p p' q q' r s t : V} {D : V → V → Prop} (hD : IsDerivabilityᵢ n D)

include hD

lemma initial (hs : IsFormulaSetᵢ ℒₒᵣ s) (hsn : ∀ x ∈ s, depthᵢ ℒₒᵣ x ≤ n) (h : r ∈ s) : D s r :=
  hD.of_step (p := 0) (q := 0) hs (hs r h) hsn (hsn r h) (.initial h)

lemma weakening (hs : IsFormulaSetᵢ ℒₒᵣ s) (hsn : ∀ x ∈ s, depthᵢ ℒₒᵣ x ≤ n)
    (hrn : depthᵢ ℒₒᵣ r ≤ n) (hts : t ⊆ s) (h : D t r) : D s r :=
  hD.of_step (q := 0) hs (hD.isFormulaᵢ h) hsn hrn (.weakening hts h)

lemma cut (hsn : ∀ x ∈ s, depthᵢ ℒₒᵣ x ≤ n) (hrn : depthᵢ ℒₒᵣ r ≤ n) (h₁ : D s p)
    (h₂ : D (insert p s) r) : D s r :=
  hD.of_step (q := 0) (hD.isFormulaSetᵢ h₁) (hD.isFormulaᵢ h₂) hsn hrn (.cut h₁ h₂)

/-- Cut for a coded finite set of formulas. -/
lemma cut_set (hs : IsFormulaSetᵢ ℒₒᵣ s) (hsn : ∀ x ∈ s, depthᵢ ℒₒᵣ x ≤ n)
    (htn : ∀ x ∈ t, depthᵢ ℒₒᵣ x ≤ n) (hpn : depthᵢ ℒₒᵣ p ≤ n) (h : ∀ x ∈ t, D s x)
    (hp : D t p) : D s p := by
  have ht := hD.isFormulaSetᵢ hp
  have : 𝚺ᴬ_[0 + 1]-Relation D := hD.definable
  have key : ∀ t', t' ⊆ t → ∃ u, (∀ x ∈ u, x ∈ t ∧ x ∉ t') ∧ D (s ∪ u) p := by
    intro t'
    induction t' using insert_induction_sigmaOne with
    | hP => definability
    | hempty =>
      exact fun _ ↦ ⟨t, by simp, hD.weakening
        (fun x hx ↦ (mem_cup_iff.mp hx).elim (hs x) (ht x))
        (fun x hx ↦ (mem_cup_iff.mp hx).elim (hsn x) (htn x)) hpn
        (fun x hx ↦ mem_cup_iff.mpr <| .inr hx) hp⟩
    | hinsert x t' _ ih =>
      intro hsub
      obtain ⟨u, hu, d⟩ := ih fun y hy ↦ hsub (by simp [hy])
      have hx : x ∈ t := hsub (by simp)
      have hu' : IsFormulaSetᵢ ℒₒᵣ (s ∪ bitRemove x u) := fun y hy ↦
        hD.isFormulaSetᵢ d y <| by grind [mem_cup_iff, mem_bitRemove_iff]
      have hun : ∀ y ∈ s ∪ bitRemove x u, depthᵢ ℒₒᵣ y ≤ n := fun y hy ↦
        (mem_cup_iff.mp hy).elim (hsn y) fun hy ↦ htn y (hu y (mem_bitRemove_iff.mp hy).2).1
      use bitRemove x u, by grind [mem_bitRemove_iff, mem_bitInsert_iff]
      apply hD.cut hun hpn
      · exact hD.weakening hu' hun (htn x hx) (fun y hy ↦ mem_cup_iff.mpr <| .inl hy) (h x hx)
      · exact hD.weakening (by simp [ht x hx, hu']) (by simpa [htn x hx] using hun) hpn
          (fun y hy ↦ by grind [mem_cup_iff, mem_bitRemove_iff, mem_bitInsert_iff]) d
  obtain ⟨u, hu, d⟩ := key t fun _ h ↦ h
  exact hD.weakening hs hsn hpn (fun x hx ↦ by grind [mem_cup_iff]) d

/-! ### Replacement of subformulas -/

private lemma weakening_insert (ht : IsFormulaSetᵢ ℒₒᵣ t) (htn : ∀ x ∈ t, depthᵢ ℒₒᵣ x ≤ n)
    (hrn : depthᵢ ℒₒᵣ r ≤ n) (hp : p ∈ t) (hst : s ⊆ t) (h : D (insert p s) r) : D t r :=
  hD.weakening ht htn hrn (fun x hx ↦ by
    rcases mem_bitInsert_iff.mp hx with rfl | hx
    · exact hp
    · exact hst hx) h

section

variable (hsn : ∀ x ∈ s, depthᵢ ℒₒᵣ x ≤ n)

include hsn

lemma and_congr (hn : depthᵢ ℒₒᵣ (p ^⋏ q) ≤ n) (hn' : depthᵢ ℒₒᵣ (p' ^⋏ q') ≤ n)
    (h₁ : D (insert p s) p') (h₂ : D (insert q s) q') : D (insert (p ^⋏ q) s) (p' ^⋏ q') := by
  have hp : IsFormulaᵢ ℒₒᵣ p ∧ IsFormulaSetᵢ ℒₒᵣ s := by simpa using hD.isFormulaSetᵢ h₁
  have hq : IsFormulaᵢ ℒₒᵣ q ∧ IsFormulaSetᵢ ℒₒᵣ s := by simpa using hD.isFormulaSetᵢ h₂
  have hp' := hD.isFormulaᵢ h₁
  have hq' := hD.isFormulaᵢ h₂
  have hd : depthᵢ ℒₒᵣ p ≤ n ∧ depthᵢ ℒₒᵣ q ≤ n := by
    simpa [hp.1.isUFormulaᵢ, hq.1.isUFormulaᵢ] using hn
  have hd' : depthᵢ ℒₒᵣ p' ≤ n ∧ depthᵢ ℒₒᵣ q' ≤ n := by
    simpa [hp'.isUFormulaᵢ, hq'.isUFormulaᵢ] using hn'
  have hs : IsFormulaSetᵢ ℒₒᵣ (insert (p ^⋏ q) s) := by simp [hp, hq]
  have hsn' : ∀ x ∈ insert (p ^⋏ q) s, depthᵢ ℒₒᵣ x ≤ n := by
    simpa only [mem_bitInsert_iff, forall_eq_or_imp] using And.intro hn hsn
  apply hD.of_step hs (by simp [hp', hq']) hsn' hn' <| .andRight rfl _ _
  · exact hD.of_step hs hp' hsn' hd'.1 <| .andLeft (p := p) (q := q) (by simp) <|
      hD.weakening_insert (by simp [hp, hq]) (by simpa [hd] using hsn') hd'.1 (by simp)
        (fun x hx ↦ by simp [hx]) h₁
  · exact hD.of_step hs hq' hsn' hd'.2 <| .andLeft (p := p) (q := q) (by simp) <|
      hD.weakening_insert (by simp [hp, hq]) (by simpa [hd] using hsn') hd'.2 (by simp)
        (fun x hx ↦ by simp [hx]) h₂

lemma or_congr (hn : depthᵢ ℒₒᵣ (p ^⋎ q) ≤ n) (hn' : depthᵢ ℒₒᵣ (p' ^⋎ q') ≤ n)
    (h₁ : D (insert p s) p') (h₂ : D (insert q s) q') : D (insert (p ^⋎ q) s) (p' ^⋎ q') := by
  have hp : IsFormulaᵢ ℒₒᵣ p ∧ IsFormulaSetᵢ ℒₒᵣ s := by simpa using hD.isFormulaSetᵢ h₁
  have hq : IsFormulaᵢ ℒₒᵣ q ∧ IsFormulaSetᵢ ℒₒᵣ s := by simpa using hD.isFormulaSetᵢ h₂
  have hp' := hD.isFormulaᵢ h₁
  have hq' := hD.isFormulaᵢ h₂
  have hpq : IsFormulaᵢ ℒₒᵣ (p' ^⋎ q') := by simp [hp', hq']
  have hd : depthᵢ ℒₒᵣ p ≤ n ∧ depthᵢ ℒₒᵣ q ≤ n := by
    simpa [hp.1.isUFormulaᵢ, hq.1.isUFormulaᵢ] using hn
  have hd' : depthᵢ ℒₒᵣ p' ≤ n ∧ depthᵢ ℒₒᵣ q' ≤ n := by
    simpa [hp'.isUFormulaᵢ, hq'.isUFormulaᵢ] using hn'
  have hsn' : ∀ x ∈ insert (p ^⋎ q) s, depthᵢ ℒₒᵣ x ≤ n := by
    simpa only [mem_bitInsert_iff, forall_eq_or_imp] using And.intro hn hsn
  have hps : IsFormulaSetᵢ ℒₒᵣ (insert p (insert (p ^⋎ q) s)) := by simp [hp, hq]
  have hqs : IsFormulaSetᵢ ℒₒᵣ (insert q (insert (p ^⋎ q) s)) := by simp [hp, hq]
  have hpn : ∀ x ∈ insert p (insert (p ^⋎ q) s), depthᵢ ℒₒᵣ x ≤ n := by simpa [hd] using hsn'
  have hqn : ∀ x ∈ insert q (insert (p ^⋎ q) s), depthᵢ ℒₒᵣ x ≤ n := by simpa [hd] using hsn'
  apply hD.of_step (by simp [hp, hq]) hpq hsn' hn' <| .orLeft (p := p) (q := q) (by simp) _ _
  · exact hD.of_step (q := q') hps hpq hpn hn' <| .orRight₁ rfl <|
      hD.weakening_insert hps hpn hd'.1 (by simp) (fun x hx ↦ by simp [hx]) h₁
  · exact hD.of_step (p := p') hqs hpq hqn hn' <| .orRight₂ rfl <|
      hD.weakening_insert hqs hqn hd'.2 (by simp) (fun x hx ↦ by simp [hx]) h₂

lemma imp_congr (hn : depthᵢ ℒₒᵣ (p ^🡒 q) ≤ n) (hn' : depthᵢ ℒₒᵣ (p' ^🡒 q') ≤ n)
    (h₁ : D (insert p' s) p) (h₂ : D (insert q s) q') : D (insert (p ^🡒 q) s) (p' ^🡒 q') := by
  have hp' : IsFormulaᵢ ℒₒᵣ p' ∧ IsFormulaSetᵢ ℒₒᵣ s := by simpa using hD.isFormulaSetᵢ h₁
  have hq : IsFormulaᵢ ℒₒᵣ q ∧ IsFormulaSetᵢ ℒₒᵣ s := by simpa using hD.isFormulaSetᵢ h₂
  have hp := hD.isFormulaᵢ h₁
  have hq' := hD.isFormulaᵢ h₂
  have hd : depthᵢ ℒₒᵣ p ≤ n ∧ depthᵢ ℒₒᵣ q ≤ n := by
    rw [depthᵢ_imp hp.isUFormulaᵢ hq.1.isUFormulaᵢ] at hn
    exact max_le_iff.mp <| le_trans le_self_add hn
  have hd' : depthᵢ ℒₒᵣ p' ≤ n ∧ depthᵢ ℒₒᵣ q' ≤ n := by
    rw [depthᵢ_imp hp'.1.isUFormulaᵢ hq'.isUFormulaᵢ] at hn'
    exact max_le_iff.mp <| le_trans le_self_add hn'
  have hsn' : ∀ x ∈ insert (p ^🡒 q) s, depthᵢ ℒₒᵣ x ≤ n := by
    simpa only [mem_bitInsert_iff, forall_eq_or_imp] using And.intro hn hsn
  have hps : IsFormulaSetᵢ ℒₒᵣ (insert p' (insert (p ^🡒 q) s)) := by simp [hp, hq, hp']
  have hpn : ∀ x ∈ insert p' (insert (p ^🡒 q) s), depthᵢ ℒₒᵣ x ≤ n := by
    simpa [hd'] using hsn'
  apply hD.of_step (by simp [hp, hq]) (by simp [hp', hq']) hsn' hn' <| .impRight rfl _
  apply hD.of_step hps hq' hpn hd'.2 <| .impLeft (p := p) (q := q) (by simp) _ _
  · exact hD.weakening_insert hps hpn hd.1 (by simp) (fun x hx ↦ by simp [hx]) h₁
  · exact hD.weakening_insert (by simp [hp, hq, hp']) (by simpa [hd] using hpn) hd'.2 (by simp)
      (fun x hx ↦ by simp [hx]) h₂

end

section

variable (hp : IsSemiformulaᵢ ℒₒᵣ 1 p) (hp' : IsSemiformulaᵢ ℒₒᵣ 1 p')
  (hsn : ∀ x ∈ s, depthᵢ ℒₒᵣ x ≤ n)
  (h : D (insert (freeᵢ ℒₒᵣ p) (setShiftᵢ ℒₒᵣ s)) (freeᵢ ℒₒᵣ p'))

include hp hp' hsn h

lemma all_congr (hn : depthᵢ ℒₒᵣ (^∀ p) ≤ n) (hn' : depthᵢ ℒₒᵣ (^∀ p') ≤ n) :
    D (insert (^∀ p) s) (^∀ p') := by
  have hs : IsFormulaᵢ ℒₒᵣ (freeᵢ ℒₒᵣ p) ∧ IsFormulaSetᵢ ℒₒᵣ s := by
    simpa using hD.isFormulaSetᵢ h
  have hsn' : ∀ x ∈ insert (^∀ p) s, depthᵢ ℒₒᵣ x ≤ n := by
    simpa only [mem_bitInsert_iff, forall_eq_or_imp] using And.intro hn hsn
  have hd : depthᵢ ℒₒᵣ (freeᵢ ℒₒᵣ p) ≤ n ∧ depthᵢ ℒₒᵣ (freeᵢ ℒₒᵣ p') ≤ n := by
    rw [depthᵢ_all hp.isUFormulaᵢ] at hn
    rw [depthᵢ_all hp'.isUFormulaᵢ] at hn'
    rw [depthᵢ_freeᵢ hp, depthᵢ_freeᵢ hp']
    exact ⟨le_trans le_self_add hn, le_trans le_self_add hn'⟩
  have hs₁ : IsFormulaSetᵢ ℒₒᵣ (setShiftᵢ ℒₒᵣ (insert (^∀ p) s)) := by simp [hp, hs]
  have hsn₁ := depthᵢ_setShiftᵢ_le hsn'
  apply hD.of_step (q := 0) (by simp [hp, hs]) (by simp [hp']) hsn' hn' <| .allRight rfl _
  apply hD.of_step hs₁ hp'.free hsn₁ hd.2 <| .allLeft (p := shiftᵢ ℒₒᵣ p) (t := ^&0)
    (by simp [hp.isUFormulaᵢ]) (by simp) _
  change D (insert (freeᵢ ℒₒᵣ p) _) _
  exact hD.weakening_insert (by simp [hp, hs]) (by simpa [hd] using hsn₁) hd.2 (by simp)
    (fun x hx ↦ by simp [hx]) h

lemma exs_congr (hn : depthᵢ ℒₒᵣ (^∃ p) ≤ n) (hn' : depthᵢ ℒₒᵣ (^∃ p') ≤ n) :
    D (insert (^∃ p) s) (^∃ p') := by
  have hs : IsFormulaᵢ ℒₒᵣ (freeᵢ ℒₒᵣ p) ∧ IsFormulaSetᵢ ℒₒᵣ s := by
    simpa using hD.isFormulaSetᵢ h
  have hsn' : ∀ x ∈ insert (^∃ p) s, depthᵢ ℒₒᵣ x ≤ n := by
    simpa only [mem_bitInsert_iff, forall_eq_or_imp] using And.intro hn hsn
  have hd : depthᵢ ℒₒᵣ (freeᵢ ℒₒᵣ p) ≤ n ∧ depthᵢ ℒₒᵣ (freeᵢ ℒₒᵣ p') ≤ n := by
    rw [depthᵢ_exs hp.isUFormulaᵢ] at hn
    rw [depthᵢ_exs hp'.isUFormulaᵢ] at hn'
    rw [depthᵢ_freeᵢ hp, depthᵢ_freeᵢ hp']
    exact ⟨le_trans le_self_add hn, le_trans le_self_add hn'⟩
  have hs₁ : IsFormulaSetᵢ ℒₒᵣ (insert (freeᵢ ℒₒᵣ p) (setShiftᵢ ℒₒᵣ (insert (^∃ p) s))) := by
    simp [hp, hs]
  have hsn₁ : ∀ x ∈ insert (freeᵢ ℒₒᵣ p) (setShiftᵢ ℒₒᵣ (insert (^∃ p) s)),
      depthᵢ ℒₒᵣ x ≤ n := by simpa [hd] using depthᵢ_setShiftᵢ_le hsn'
  apply hD.of_step (q := 0) (by simp [hp, hs]) (by simp [hp']) hsn' hn' <|
    .exsLeft (p := p) (by simp) _
  apply hD.of_step hs₁ (by simp [hp']) hsn₁ (by rwa [depthᵢ_shiftᵢ]) <|
    .exsRight (p := shiftᵢ ℒₒᵣ p') (t := ^&0) (by simp [hp'.isUFormulaᵢ]) (by simp) _
  exact hD.weakening_insert hs₁ hsn₁ hd.2 (by simp) (fun x hx ↦ by simp [hx]) h

end

end IsDerivabilityᵢ

end FFL.FirstOrder.Arithmetic.Bootstrapping
