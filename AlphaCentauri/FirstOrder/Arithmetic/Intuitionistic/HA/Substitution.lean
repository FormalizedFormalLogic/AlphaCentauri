module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.HA.Basic
public import AlphaCentauri.FirstOrder.Kripke.Eq
public import AlphaCentauri.FirstOrder.LJ.RelSubst

@[expose] public section
/-!
# Substitution of formulas for a predicate symbol in `𝗛𝗔`

`𝗛𝗔ˣ[k]` is Heyting arithmetic over `ℒₒᵣ` with an additional predicate symbol of arity `k`.
Substituting a formula for the predicate symbol maps its theorems to theorems.
-/

namespace FFL.FirstOrder.Arithmetic

open Language Semiformulaᵢ

variable {k : ℕ}

/-- `𝗛𝗔` with a predicate symbol of arity `k`: the axioms of `𝗶𝗣𝗔⁻`, the equality axioms of the
extended language, and the induction scheme for every formula of the extended language. -/
def HeytingArithmeticPredicate (k : ℕ) : Theoryᵢ (Language.add ℒₒᵣ (predicate k)) :=
  Semiformulaᵢ.lMap (Hom.add₁ ℒₒᵣ (predicate k)) '' 𝗶𝗣𝗔⁻ ∪ 𝗘𝗤ᵢ (Language.add ℒₒᵣ (predicate k)) ∪
    InductionSchemeᵢ (Language.add ℒₒᵣ (predicate k)) fun _ ↦ True

@[inherit_doc]
notation "𝗛𝗔ˣ[" k "]" => HeytingArithmeticPredicate k

namespace HeytingArithmetic

section

variable {L₁ L₂ : Language} [L₁.ORing] [L₂.ORing] (s : L₁.RelSubst L₂)
  (hzero : s.func (Language.Zero.zero : L₁.Func 0) = Language.Zero.zero)
  (hone : s.func (Language.One.one : L₁.Func 0) = Language.One.one)
  (hadd : s.func (Language.Add.add : L₁.Func 2) = Language.Add.add)

include hzero hone hadd in
private lemma substRel_succIndᵢ {ξ : Type*} (φ : Semiformulaᵢ L₁ ξ 1) :
    substRel s (succIndᵢ φ) = succIndᵢ (substRel s φ) := by
  have h₀ : Semiterm.mapFunc s.func (‘0’ : Semiterm L₁ ξ 0) = ‘0’ := by
    simp [Semiterm.Operator.operator, Semiterm.Operator.numeral_zero,
      Semiterm.Operator.Zero.term_eq, Rew.func, Matrix.empty_eq, hzero]
  have h₁ : Semiterm.mapFunc s.func (‘#0 + 1’ : Semiterm L₁ ξ 1) = ‘#0 + 1’ := by
    simp [Semiterm.Operator.operator, Semiterm.Operator.numeral_one, Semiterm.Operator.One.term_eq,
      Semiterm.Operator.Add.term_eq, Rew.func, Matrix.fun_eq_vec_two, Matrix.empty_eq, hone, hadd]
  simp [succIndᵢ_eq, h₀, h₁, -substRel_subst]

include hzero hone hadd in
private lemma provable_substRel_inductionAxiom {T : Theoryᵢ L₂}
    (hT : InductionSchemeᵢ L₂ (fun _ ↦ True) ⊆ T) (φ : Semiformulaᵢ L₁ ℕ 1) :
    T ⊢ substRel s (succIndᵢ φ).univCl := by
  have h : T ⊢ (succIndᵢ (substRel s φ)).univCl :=
    Entailment.by_axm <| hT ⟨_, trivial, rfl⟩
  rw [univCl, substRel_allClosure, substRel_rew, substRel_succIndᵢ s hzero hone hadd]
  exact Theoryᵢ.provable_allClosure_of_univCl h _

end

section

variable {L₁ L₂ : Language} [L₁.Eq] [L₂.Eq] (s : L₁.RelSubst L₂)

variable (heq : s.rel (Language.Eq.eq : L₁.Rel 2) = .rel Language.Eq.eq (#·))

include heq

private lemma substRel_eq {ξ : Type*} {n : ℕ} (t u : Semiterm L₁ ξ n) :
    substRel s (ᵢ“!!t = !!u” : Semiformulaᵢ L₁ ξ n) =
      ᵢ“!!(t.mapFunc s.func) = !!(u.mapFunc s.func)” := by
  simp [substRel_rel, heq, rew_rel, Matrix.fun_eq_vec_two]

private lemma substRel_funcExt {m : ℕ} (f : L₁.Func m) :
    substRel s (Theoryᵢ.Eq.funcExt f) = Theoryᵢ.Eq.funcExt (s.func f) := by
  simp [Theoryᵢ.Eq.funcExt, substRel_eq s heq, Function.comp_def]

private lemma substRel_relExt {m : ℕ} (R : L₁.Rel m) :
    substRel s (Theoryᵢ.Eq.relExt R) =
      ∀¹* ((Matrix.conj fun i : Fin m ↦ ᵢ“#(i.addCast m) = #(i.addNat m)”) 🡒
        (Rew.embSubsts (fun i ↦ #(i.addCast m)) ▹ s.rel R) 🡒
          (Rew.embSubsts (fun i ↦ #(i.addNat m)) ▹ s.rel R)) := by
  simp [Theoryᵢ.Eq.relExt, substRel_eq s heq, substRel_rel, Function.comp_def]

end

section

variable {M : Language} [M.ORing] [M.Encodable] {T : Theoryᵢ M} (Φ : ℒₒᵣ →ᵥ M)
  (heq : Φ.rel Language.Eq.eq = Language.Eq.eq)
  (hzero : Φ.func Language.Zero.zero = Language.Zero.zero)
  (hone : Φ.func Language.One.one = Language.One.one)
  (hadd : Φ.func Language.Add.add = Language.Add.add)

include heq hzero hone hadd in
private lemma provable_substPredicate_of (hPA : ∀ σ ∈ 𝗶𝗣𝗔⁻, T ⊢ Semiformulaᵢ.lMap Φ σ)
    (hEQ : 𝗘𝗤ᵢ M ⊆ T) (hInd : InductionSchemeᵢ M (fun _ ↦ True) ⊆ T)
    (Ξ : Semisentenceᵢ M k) {θ : Sentenceᵢ (Language.add ℒₒᵣ (predicate k))} :
    𝗛𝗔ˣ[k] ⊢ θ → T ⊢ substPredicate Φ Ξ θ := by
  apply Theoryᵢ.provable_substRel
  have hs : (RelSubst.ofPredicate Φ Ξ).rel Language.Eq.eq =
      .rel Language.Eq.eq (#·) :=
    congrArg (fun R ↦ Semiformulaᵢ.rel R (#·)) heq
  have axm {σ} (h : IsEqAxiomᵢ M σ) : T ⊢ σ := Entailment.by_axm (hEQ h)
  rintro σ ((⟨τ, hτ, rfl⟩ | hσ) | ⟨φ, -, rfl⟩)
  · change T ⊢ substPredicate Φ Ξ (Semiformulaᵢ.lMap _ τ)
    rw [substPredicate_lMap_add₁]
    exact hPA τ hτ
  · cases hσ with
    | refl => simpa [Theoryᵢ.Eq.refl, substRel_eq _ hs] using axm .refl
    | symm => simpa [Theoryᵢ.Eq.symm, substRel_eq _ hs] using axm .symm
    | trans => simpa [Theoryᵢ.Eq.trans, substRel_eq _ hs] using axm .trans
    | funcExt f =>
      rw [substRel_funcExt _ hs]
      exact axm (.funcExt _)
    | relExt R =>
      rw [substRel_relExt _ hs]
      rcases R with R | ⟨⟨⟩⟩
      · simpa [Theoryᵢ.Eq.relExt, RelSubst.ofPredicate, rew_rel] using axm (.relExt (Φ.rel R))
      · exact Theoryᵢ.provable_formulaExt hEQ Ξ
  · exact provable_substRel_inductionAxiom _ hzero hone hadd hInd φ

end

/-- Substituting a formula of arithmetic for the predicate symbol maps the theorems of `𝗛𝗔ˣ[k]`
to theorems of `𝗛𝗔`. -/
theorem provable_substPredicate (Ξ : Semisentenceᵢ ℒₒᵣ k)
    {θ : Sentenceᵢ (Language.add ℒₒᵣ (predicate k))} (h : 𝗛𝗔ˣ[k] ⊢ θ) :
    𝗛𝗔 ⊢ substPredicate (.id ℒₒᵣ) Ξ θ :=
  provable_substPredicate_of (.id ℒₒᵣ) rfl rfl rfl rfl
    (fun _ hσ ↦ by
      rw [lMap_id]
      exact Entailment.by_axm <| Set.mem_union_left _ hσ)
    (fun σ h ↦ Set.mem_union_left _ <| IsIntuitionisticPeanoMinusAxiom.equal σ h)
    Set.subset_union_right Ξ h

/-- Substituting a formula of the extended language for the predicate symbol maps the theorems of
`𝗛𝗔ˣ[k]` to theorems of `𝗛𝗔ˣ[k]`. -/
theorem provable_substPredicate_add₁ (Ξ : Semisentenceᵢ (Language.add ℒₒᵣ (predicate k)) k)
    {θ : Sentenceᵢ (Language.add ℒₒᵣ (predicate k))} (h : 𝗛𝗔ˣ[k] ⊢ θ) :
    𝗛𝗔ˣ[k] ⊢ substPredicate (Hom.add₁ ℒₒᵣ (predicate k)) Ξ θ :=
  provable_substPredicate_of (Hom.add₁ ℒₒᵣ (predicate k)) rfl rfl rfl rfl
    (fun _ hσ ↦ Entailment.by_axm <|
      Set.mem_union_left _ <| Set.mem_union_left _ (Set.mem_image_of_mem _ hσ))
    (fun _ h ↦ Set.mem_union_left _ <| Set.mem_union_right _ h) Set.subset_union_right Ξ h

/-- `𝗛𝗔ˣ[k]` is a conservative extension of `𝗛𝗔`. -/
theorem provable_lMap_add₁_iff {σ : Sentenceᵢ ℒₒᵣ} :
    𝗛𝗔ˣ[k] ⊢ Semiformulaᵢ.lMap (Hom.add₁ ℒₒᵣ (predicate k)) σ ↔ 𝗛𝗔 ⊢ σ := by
  constructor
  · intro h
    simpa using provable_substPredicate ⊥ h
  · apply Theoryᵢ.provable_substRel
    rintro τ (hτ | ⟨φ, -, rfl⟩)
    · exact Entailment.by_axm <|
        Set.mem_union_left _ <| Set.mem_union_left _ (Set.mem_image_of_mem _ hτ)
    · exact provable_substRel_inductionAxiom _ rfl rfl rfl Set.subset_union_right φ

end HeytingArithmetic

end FFL.FirstOrder.Arithmetic
