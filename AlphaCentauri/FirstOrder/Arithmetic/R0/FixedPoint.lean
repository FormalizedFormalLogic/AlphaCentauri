module

public import AlphaCentauri.FirstOrder.Arithmetic.R0.Cobham
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.FixedPoint

/-!
# Fixed points over `𝗥₀`
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace FFL.FirstOrder.Arithmetic.R0

open Bootstrapping Bootstrapping.Arithmetic

variable {k n : ℕ} {Γ : Polarity}

section computableSubst

variable {f : ℕ → ℕ} {θ : ArithmeticSemisentence (k + 1)}

/-- For computable `f`, a formula that says `θ(f(x), y₁, …, yₖ)` when `x` is a numeral. For `1 ≤ n`
it is `ℬ[<, ℒₒᵣ].Hierarchy Γ n` if `θ` is. -/
noncomputable def computableSubst (f : ℕ → ℕ) (θ : ArithmeticSemisentence (k + 1)) :
    Polarity → ArithmeticSemisentence (k + 1)
  | 𝚺 => “x. ∃ y, !(sigma1Representation f).val x y ∧ !θ y ⋯”
  | 𝚷 => “x. ∀ y, !(sigma1Representation f).val x y → !θ y ⋯”

lemma computableSubst_hierarchy (hθ : ℬ[<, ℒₒᵣ].Hierarchy Γ (n + 1) θ) :
    ℬ[<, ℒₒᵣ].Hierarchy Γ (n + 1) (computableSubst f θ Γ) := by
  have h : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (n + 1) (sigma1Representation f).val :=
    (sigma1Representation f).sigma_prop.mono (by simp)
  match Γ with
  | 𝚺 => simp [computableSubst, hθ, h]
  | 𝚷 => simp [computableSubst, hθ, h]

lemma eval_computableSubst {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗥₀] (hf : Computable f)
    (m : ℕ) (v : Fin k → V) :
    V ⊧/((ORingStructure.numeral m : V) :> v) (computableSubst f θ Γ) ↔
      V ⊧/((ORingStructure.numeral (f m) : V) :> v) θ := by
  have h : ∀ y : V, V ⊧/![ORingStructure.numeral m, y] (sigma1Representation f).val ↔
      y = ORingStructure.numeral (f m) := by
    simpa using models_of_provable (M := V) inferInstance (sigma1Representation_spec hf m)
  match Γ with
  | 𝚺 => simp [computableSubst, h, BinderNotation.finSuccItr, Function.comp_def,
      Matrix.comp_vecCons', Matrix.constant_eq_singleton]
  | 𝚷 => simp [computableSubst, h, BinderNotation.finSuccItr, Function.comp_def,
      Matrix.comp_vecCons', Matrix.constant_eq_singleton]

end computableSubst

section parameterizedFixedpoint

variable {θ : ArithmeticSemisentence (k + 1)}

/-- A formula `ξ(y₁, …, yₖ)` that is equivalent to `θ(⌜ξ⌝, y₁, …, yₖ)` in `𝗥₀`. For `1 ≤ n` it is
`ℬ[<, ℒₒᵣ].Hierarchy Γ n` if `θ` is. -/
noncomputable def parameterizedFixedpoint (θ : ArithmeticSemisentence (k + 1)) (Γ : Polarity) :
    ArithmeticSemisentence k :=
  let δ := computableSubst (fun e ↦ substNumeralParams k e e) θ Γ
  (Rew.subst (⌜δ⌝ :> fun i ↦ #i)) ▹ δ

lemma parameterizedFixedpoint_hierarchy (hθ : ℬ[<, ℒₒᵣ].Hierarchy Γ (n + 1) θ) :
    ℬ[<, ℒₒᵣ].Hierarchy Γ (n + 1) (parameterizedFixedpoint θ Γ) := by
  simpa [parameterizedFixedpoint] using computableSubst_hierarchy hθ

lemma computable_substNumeralParams_self : Computable fun e : ℕ ↦ substNumeralParams k e e := by
  have : 𝚺ᴬ₁-Function₂ (substNumeralParams k : ℕ → ℕ → ℕ) := ssnumParams.defined.to_definable
  exact (computable₂_iff_sigma1.mpr this).comp Computable.id Computable.id

lemma eval_parameterizedFixedpoint {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗥₀]
    (v : Fin k → V) :
    V ⊧/v (parameterizedFixedpoint θ Γ) ↔
      V ⊧/((ORingStructure.numeral (⌜parameterizedFixedpoint θ Γ⌝ : ℕ) : V) :> v) θ := by
  let δ := computableSubst (fun e ↦ substNumeralParams k e e) θ Γ
  calc
    V ⊧/v (parameterizedFixedpoint θ Γ)
      ↔ V ⊧/((ORingStructure.numeral (⌜δ⌝ : ℕ) : V) :> v) δ := by
        simp [parameterizedFixedpoint, δ, Matrix.comp_vecCons', Function.comp_def, Matrix.empty_eq,
          gödelNumber'_eq_coe_encode, Sentence.quote_eq_encode_nat]
    _ ↔ _ := by
        rw [eval_computableSubst computable_substNumeralParams_self, substNumeralParams_app_quote]
        rfl

/-- The diagonal lemma with parameters over `𝗥₀`.
- [HP98]
- [Lin97]
-/
theorem parameterized_diagonal (θ : ArithmeticSemisentence (k + 1)) (Γ : Polarity) :
    𝗥₀ ⊢ ∀¹* (parameterizedFixedpoint θ Γ 🡘 “!θ !!(⌜parameterizedFixedpoint θ Γ⌝) ⋯”) := by
  apply complete.{0}
  intro V _ _
  simpa [Matrix.comp_vecCons', BinderNotation.finSuccItr, Function.comp_def, Matrix.empty_eq,
    gödelNumber'_eq_coe_encode, Sentence.quote_eq_encode_nat] using
    fun v : Fin k → V ↦ eval_parameterizedFixedpoint (θ := θ) (Γ := Γ) v

/-- The diagonal lemma over `𝗥₀`.
- [HP98]
- [Lin97]
-/
theorem diagonal (θ : ArithmeticSemisentence 1) (Γ : Polarity) :
    𝗥₀ ⊢ parameterizedFixedpoint θ Γ 🡘 θ/[⌜parameterizedFixedpoint θ Γ⌝] := by
  simpa [allClosure, BinderNotation.finSuccItr, Matrix.fun_eq_vec_one] using
    parameterized_diagonal θ Γ

end parameterizedFixedpoint

section numeralwiseFixedpoint

/-- The function `(e + x) * (e + x) + (e + x) + x ↦ ⌜σ(x)⌝`, where `e = ⌜σ⌝`. -/
noncomputable def unpairedSubstNumeral (n : ℕ) : ℕ :=
  substNumeral (n.unpair.1 - n.unpair.2) n.unpair.2

lemma unpairedSubstNumeral_apply (e x : ℕ) :
    unpairedSubstNumeral ((e + x) * (e + x) + (e + x) + x) = substNumeral e x := by
  have h : (e + x) * (e + x) + (e + x) + x = Nat.pair (e + x) x := by simp [Nat.pair]
  simp [unpairedSubstNumeral, h]

lemma computable_unpairedSubstNumeral : Computable unpairedSubstNumeral := by
  have h : Primrec fun n : ℕ ↦ n.unpair.2 := Primrec.snd.comp .unpair
  exact (computable₂_iff_sigma1.mpr <| by definability).comp
    (Primrec.nat_sub.comp (Primrec.fst.comp .unpair) h).to_comp h.to_comp

variable {θ : ArithmeticSemisentence 2}

/-- A formula `ξ(x)` such that `ξ(k)` is equivalent to `θ(k, ⌜ξ(k)⌝)` in `𝗥₀` for every numeral `k`.
For `1 ≤ n` it is `ℬ[<, ℒₒᵣ].Hierarchy Γ n` if `θ` is. -/
noncomputable def numeralwiseFixedpoint (θ : ArithmeticSemisentence 2) (Γ : Polarity) :
    ArithmeticSemisentence 1 :=
  let ψ := computableSubst unpairedSubstNumeral “z x. !θ x z” Γ
  parameterizedFixedpoint “e x. !ψ ((e + x) * (e + x) + (e + x) + x) x” Γ

lemma numeralwiseFixedpoint_hierarchy (hθ : ℬ[<, ℒₒᵣ].Hierarchy Γ (n + 1) θ) :
    ℬ[<, ℒₒᵣ].Hierarchy Γ (n + 1) (numeralwiseFixedpoint θ Γ) := by
  apply parameterizedFixedpoint_hierarchy
  simpa using computableSubst_hierarchy (by simpa using hθ)

/-- The diagonal lemma over `𝗥₀` for the instances of a formula at numerals.
- [HP98]
- [Lin97]
-/
theorem numeralwise_diagonal (θ : ArithmeticSemisentence 2) (Γ : Polarity) (k : ℕ) :
    𝗥₀ ⊢ (numeralwiseFixedpoint θ Γ)/[k] 🡘
      θ/[k, ⌜((numeralwiseFixedpoint θ Γ)/[k] : ArithmeticSentence)⌝] := by
  apply complete.{0}
  intro V _ _
  let ξ := numeralwiseFixedpoint θ Γ
  have h₁ : substNumeral (⌜ξ⌝ : ℕ) k = ⌜(ξ/[k] : ArithmeticSentence)⌝ := by
    simpa [substNumeral, substNumerals, Matrix.fun_eq_vec_one] using
      substNumerals_app_quote (V := ℕ) ξ ![k]
  have h₂ : V ⊧/![ORingStructure.numeral k] ξ ↔ V ⊧/![ORingStructure.numeral k,
      ORingStructure.numeral (⌜(ξ/[k] : ArithmeticSentence)⌝ : ℕ)] θ := by
    have h₃ := eval_computableSubst (V := V) (θ := “z x. !θ x z”) (Γ := Γ)
      computable_unpairedSubstNumeral ((⌜ξ⌝ + k) * (⌜ξ⌝ + k) + (⌜ξ⌝ + k) + k)
      ![ORingStructure.numeral k]
    rw [unpairedSubstNumeral_apply, h₁] at h₃
    apply (eval_parameterizedFixedpoint _).trans
    simpa [ξ, numeralwiseFixedpoint, numeral_add_numeral, numeral_mul_numeral] using h₃
  simpa [Matrix.constant_eq_singleton, gödelNumber'_eq_coe_encode, Sentence.quote_eq_encode_nat]
    using h₂

end numeralwiseFixedpoint

end FFL.FirstOrder.Arithmetic.R0
