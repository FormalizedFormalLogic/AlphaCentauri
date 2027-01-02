module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.DepthDerivability
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.StandardProvabilityAt

/-!
# Derivability of bounded depth of formulas with free variables

The predicate saying that the instance of a formula at the numerals of the values of its variables
is derivable from a sentence and axioms of `𝗛𝗔` by derivations of bounded depth, its closure
properties in `𝗛𝗔`, formalized `𝚺ᴬ₁`-completeness and the substitution lemma.

- [Vis02]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

open FFL.Entailment HeytingArithmetic Bootstrapping.Arithmetic Theoryᵢ Kripke.Structure

/-! ### Derivability at numerals inside a model -/

/-- The instance of `φ` at the numerals of `v` is derivable from `σ` and axioms of `𝗛𝗔` by a
derivation in which every formula has depth at most `d`. -/
def DepthDerivableAtᵢ {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {n : ℕ} (σ : Sentenceᵢ ℒₒᵣ)
    (d : V) (φ : Semisentenceᵢ ℒₒᵣ n) (v : Fin n → V) : Prop :=
  ProvableAtᵢ (DepthDerivableᵢ d {⌜σ⌝}) φ v

namespace DepthDerivableAtᵢ

section

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {k n : ℕ} {σ : Sentenceᵢ ℒₒᵣ} {d : V}
  {φ ψ : Semisentenceᵢ ℒₒᵣ n} {v : Fin n → V}

@[grind →]
lemma mp (h₁ : DepthDerivableAtᵢ σ d (φ 🡒 ψ) v) (h₂ : DepthDerivableAtᵢ σ d φ v) :
    DepthDerivableAtᵢ σ d ψ v := ProvableAtᵢ.mp .mp h₁ h₂

@[grind →]
lemma mono {d' : V} (hd : d ≤ d') (h : DepthDerivableAtᵢ σ d φ v) :
    DepthDerivableAtᵢ σ d' φ v := DepthDerivableᵢ.mono hd h

@[simp, grind =]
lemma and_iff : DepthDerivableAtᵢ σ d (φ ⋏ ψ) v ↔
    DepthDerivableAtᵢ σ d φ v ∧ DepthDerivableAtᵢ σ d ψ v := by
  rw [DepthDerivableAtᵢ, ProvableAtᵢ, substNumeralsᵢ, Sentenceᵢ.quote_and,
    substᵢ_and (Sentenceᵢ.quote_isUFormulaᵢ _) (Sentenceᵢ.quote_isUFormulaᵢ _)]
  exact DepthDerivableᵢ.and_iff

lemma of_all {φ : Semisentenceᵢ ℒₒᵣ (n + 1)} (h : DepthDerivableAtᵢ σ d (∀¹ φ) v) (a : V) :
    DepthDerivableAtᵢ σ d φ (a :> v) := ProvableAtᵢ.of_all .specialize h a

lemma rename_iff (φ : Semisentenceᵢ ℒₒᵣ n) (f : Fin n → Fin k) {w : Fin k → V}
    (h : ∀ i, w (f i) = v i) :
    DepthDerivableAtᵢ σ d (φ ⇜ fun i ↦ #(f i)) w ↔ DepthDerivableAtᵢ σ d φ v :=
  provableAtᵢ_rename_iff φ f h

@[simp, grind =]
lemma zero_iff {π : Sentenceᵢ ℒₒᵣ} {v : Fin 0 → V} :
    DepthDerivableAtᵢ σ d π v ↔ DepthDerivableᵢ d {⌜σ⌝} ⌜π⌝ := ProvableAtᵢ.zero_iff

end

universe u

variable (σ : Sentenceᵢ ℒₒᵣ) {k n : ℕ}

private lemma exists_forall_of_depthDerivableᵢ :
    ∃ m : ℕ, ∀ (V : Type u) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (d r : V), ↑m ≤ d →
      DepthDerivableᵢ d ∅ r → DepthDerivableᵢ d {⌜σ⌝} r := by
  use (Rewriting.emb σ : Propositionᵢ ℒₒᵣ).depth
  intro V _ _ d r hd h
  apply h.weakening le_rfl
  · simp
  · simpa [Sentenceᵢ.quote_def] using hd
  · simp

lemma exists_forall_subst_of_provable {φ : Semisentenceᵢ ℒₒᵣ n} (h : 𝗛𝗔 ⊢ ∀¹* φ) :
    ∃ m : ℕ, ∀ (V : Type u) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (d : V), ↑m ≤ d →
      ∀ {k : ℕ} (s : Fin n → ClosedSemiterm ℒₒᵣ k) (w : Fin k → V),
        DepthDerivableAtᵢ σ d (φ ⇜ s) w := by
  obtain ⟨m₁, h₁⟩ := exists_forall_of_depthDerivableᵢ.{u} σ
  obtain ⟨m₂, h₂⟩ := exists_forall_depthDerivableᵢ_of_provable.{u} h
  use max m₁ m₂
  intro V _ _ d hd k s w
  simp only [Nat.cast_max, max_le_iff] at hd
  exact ProvableAtᵢ.subst_of_allClosure .specialize (h₁ V d _ hd.1 (h₂ V d hd.2)) s w

lemma exists_forall_of_provable {φ : Semisentenceᵢ ℒₒᵣ n} (h : 𝗛𝗔 ⊢ ∀¹* φ) :
    ∃ m : ℕ, ∀ (V : Type u) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (d : V), ↑m ≤ d →
      ∀ v : Fin n → V, DepthDerivableAtᵢ σ d φ v := by
  obtain ⟨m, hm⟩ := exists_forall_subst_of_provable.{u} σ h
  use m
  intro V _ _ d hd v
  simpa [Rewriting.subst] using hm V d hd (fun i ↦ #i) v

lemma exists_forall_of_models_sigma1 {φ : ArithmeticSemisentence n}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) :
    ∃ m : ℕ, ∀ (V : Type u) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (d : V), ↑m ≤ d →
      ∀ v : Fin n → V, V ⊧/v φ → DepthDerivableAtᵢ σ d φⁱ v := by
  obtain ⟨m₁, h₁⟩ := exists_forall_of_depthDerivableᵢ.{u} σ
  obtain ⟨m₂, h₂⟩ := exists_forall_depthDerivableᵢ_of_models_sigma1.{u} hφ
  use max m₁ m₂
  intro V _ _ d hd v h
  simp only [Nat.cast_max, max_le_iff] at hd
  exact h₁ V d _ hd.1 (h₂ V d v hd.2 h)

lemma exists_forall_subst_of_models {φ ψ : ArithmeticSemisentence n}
    (hψ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ψ)
    (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (v : Fin n → M),
      M ⊧/v φ → M ⊧/v ψ) :
    ∃ m : ℕ, ∀ (V : Type u) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (d : V), ↑m ≤ d →
      ∀ {k : ℕ} (s : Fin n → ClosedSemiterm ℒₒᵣ k) (w : Fin k → V),
        DepthDerivableAtᵢ σ d (φⁱ ⇜ s) w → DepthDerivableAtᵢ σ d (ψⁱ ⇜ s) w := by
  obtain ⟨m, hm⟩ := exists_forall_subst_of_provable.{u} σ (provable_imp_of_models.{0} hψ h)
  use m
  intro V _ _ d hd k s w hφ
  exact (by simpa using hm V d hd s w : DepthDerivableAtᵢ σ d (φⁱ ⇜ s 🡒 ψⁱ ⇜ s) w).mp hφ

private lemma toIntuitionistic_eq (t u : ClosedSemiterm ℒₒᵣ n) :
    (“!!t = !!u” : ArithmeticSemisentence n)ⁱ = ᵢ“!!t = !!u” := by
  simp [Semiformula.Operator.eq_def, Matrix.fun_eq_vec_two]

private lemma exists_forall_eq_subst (u : ClosedSemiterm ℒₒᵣ 2) :
    ∃ m : ℕ, ∀ (V : Type u) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (d : V), ↑m ≤ d →
      ∀ {k : ℕ} (t : Fin 2 → ClosedSemiterm ℒₒᵣ k) (i : Fin k) (w : Fin k → V) (x y : V),
        w i = u.valb ![x, y] →
        DepthDerivableAtᵢ σ d ᵢ“#0 = !!(Rew.subst (fun j ↦ #j.succ.succ) (t 0))” (x :> y :> w) →
        DepthDerivableAtᵢ σ d ᵢ“#1 = !!(Rew.subst (fun j ↦ #j.succ.succ) (t 1))” (x :> y :> w) →
        DepthDerivableAtᵢ σ d ᵢ“#i = !!(Rew.subst t u)” w := by
  obtain ⟨m₁, h₁⟩ := exists_forall_of_models_sigma1.{u} σ
    (φ := (“#0 = !!(Rew.subst ![#1, #2] u)” : ArithmeticSemisentence 3)) (by simp)
  obtain ⟨m₂, h₂⟩ := exists_forall_subst_of_models.{u} σ
    (φ := (“(#1 = #3 ∧ #2 = #4) ∧ #0 = !!(Rew.subst ![#1, #2] u)” : ArithmeticSemisentence 5))
    (ψ := (“#0 = !!(Rew.subst ![#3, #4] u)” : ArithmeticSemisentence 5)) (by simp)
    fun M _ _ v ↦ by simp [FirstOrder.Semiterm.val_substs]; grind
  use max m₁ m₂
  intro V _ _ d hd k t i w x y hw hx hy
  simp only [Nat.cast_max, max_le_iff] at hd
  simp only [toIntuitionistic_eq, Semiformula.toIntuitionistic_and] at h₁ h₂
  have h₃ := (rename_iff _ ![i.succ.succ, 0, 1] (w := x :> y :> w)
    (by simp [Fin.forall_fin_succ])).mpr <| h₁ V d hd.1 ![w i, x, y] <| by
      simpa [FirstOrder.Semiterm.val_substs] using hw
  have h₄ := h₂ V d hd.2 (#i.succ.succ :> #0 :> #1 :> fun j ↦
    Rew.subst (fun j ↦ #j.succ.succ) (t j)) (x :> y :> w)
  apply (rename_iff _ (·.succ.succ) (w := x :> y :> w) (v := w) fun _ ↦ rfl).mp
  have e : (Rew.subst (fun j ↦ #j.succ.succ) ∘ t : Fin 2 → ClosedSemiterm ℒₒᵣ (k + 2)) =
      ![Rew.subst (fun j ↦ #j.succ.succ) (t 0), Rew.subst (fun j ↦ #j.succ.succ) (t 1)] :=
    Matrix.fun_eq_vec_two _
  have h := h₄ <| by
    simpa [Rewriting.subst, ← Rew.comp_app, Rew.subst_comp_subst] using
      And.intro (And.intro hx hy) h₃
  simpa [Rewriting.subst, ← Rew.comp_app, Rew.subst_comp_subst, e] using h

/-- A bound that depends on `σ` only suffices for the equations between terms and their values. -/
private lemma exists_forall_eq_of_val :
    ∃ m : ℕ, ∀ (V : Type u) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (d : V), ↑m ≤ d →
      ∀ {k l : ℕ} (t : ClosedSemiterm ℒₒᵣ k) (f : Fin k → Fin l) (i : Fin l) (w : Fin l → V),
        w i = t.valb (w ∘ f) →
          DepthDerivableAtᵢ σ d ᵢ“#i = !!(Rew.subst (fun j ↦ #(f j)) t)” w := by
  obtain ⟨m₁, h₁⟩ := exists_forall_of_models_sigma1.{u} σ
    (φ := (“x y. x = y” : ArithmeticSemisentence 2)) (by simp)
  obtain ⟨m₂, h₂⟩ := exists_forall_of_models_sigma1.{u} σ
    (φ := (“x. x = 0” : ArithmeticSemisentence 1)) (by simp)
  obtain ⟨m₃, h₃⟩ := exists_forall_of_models_sigma1.{u} σ
    (φ := (“x. x = 1” : ArithmeticSemisentence 1)) (by simp)
  obtain ⟨m₄, h₄⟩ := exists_forall_eq_subst.{u} σ ‘#0 + #1’
  obtain ⟨m₅, h₅⟩ := exists_forall_eq_subst.{u} σ ‘#0 * #1’
  use max m₁ (max m₂ (max m₃ (max m₄ m₅)))
  intro V _ _ d hd k l t
  simp only [Nat.cast_max, max_le_iff] at hd
  simp only [toIntuitionistic_eq] at h₁ h₂ h₃
  induction t generalizing l with
  | bvar j =>
    intro f i w hw
    have h := (rename_iff _ ![i, f j] (w := w) (by simp [Fin.forall_fin_succ])).mpr <|
      h₁ V d hd.1 ![w i, w (f j)] (by simpa using hw)
    simpa [Rewriting.subst] using h
  | fvar x => exact x.elim
  | func g ts ih =>
    intro f i w hw
    cases g with
    | zero =>
      have e : FirstOrder.Semiterm.func Language.ORing.Func.zero ts = ‘0’ :=
        congrArg (FirstOrder.Semiterm.func (L := ℒₒᵣ) _) <| funext fun i ↦ i.elim0
      have h := (rename_iff _ ![i] (w := w) (by simp)).mpr <|
        h₂ V d hd.2.1 ![w i] (by simpa [e] using hw)
      simpa [Rewriting.subst, e] using h
    | one =>
      have e : FirstOrder.Semiterm.func Language.ORing.Func.one ts = ‘1’ :=
        congrArg (FirstOrder.Semiterm.func (L := ℒₒᵣ) _) <| funext fun i ↦ i.elim0
      have h := (rename_iff _ ![i] (w := w) (by simp)).mpr <|
        h₃ V d hd.2.2.1 ![w i] (by simpa [e] using hw)
      simpa [Rewriting.subst, e] using h
    | add =>
      have e : FirstOrder.Semiterm.func Language.ORing.Func.add ts = ‘!!(ts 0) + !!(ts 1)’ :=
        congrArg (FirstOrder.Semiterm.func (L := ℒₒᵣ) _) <| funext <|
          Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
      have h := h₄ V d hd.2.2.2.1 (fun j ↦ Rew.subst (fun j ↦ #(f j)) (ts j)) i w
        ((ts 0).valb (w ∘ f)) ((ts 1).valb (w ∘ f)) (by simpa [e] using hw)
        (by simpa [← Rew.comp_app, Rew.subst_comp_subst, Function.comp_def] using
          ih 0 (fun j ↦ (f j).succ.succ) 0 _ rfl)
        (by simpa [← Rew.comp_app, Rew.subst_comp_subst, Function.comp_def] using
          ih 1 (fun j ↦ (f j).succ.succ) 1 _ rfl)
      simpa [e] using h
    | mul =>
      have e : FirstOrder.Semiterm.func Language.ORing.Func.mul ts = ‘!!(ts 0) * !!(ts 1)’ :=
        congrArg (FirstOrder.Semiterm.func (L := ℒₒᵣ) _) <| funext <|
          Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
      have h := h₅ V d hd.2.2.2.2 (fun j ↦ Rew.subst (fun j ↦ #(f j)) (ts j)) i w
        ((ts 0).valb (w ∘ f)) ((ts 1).valb (w ∘ f)) (by simpa [e] using hw)
        (by simpa [← Rew.comp_app, Rew.subst_comp_subst, Function.comp_def] using
          ih 0 (fun j ↦ (f j).succ.succ) 0 _ rfl)
        (by simpa [← Rew.comp_app, Rew.subst_comp_subst, Function.comp_def] using
          ih 1 (fun j ↦ (f j).succ.succ) 1 _ rfl)
      simpa [e] using h

/-- Substitution lemma: derivability of `φ ⇜ s` at numerals is derivability of `φ` at the numerals
of the values of `s`. The bound does not depend on the terms in `s`. -/
lemma exists_forall_subst_iff (φ : Semisentenceᵢ ℒₒᵣ n) :
    ∃ m : ℕ, ∀ (V : Type u) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (d : V), ↑m ≤ d →
      ∀ {k : ℕ} (s : Fin n → ClosedSemiterm ℒₒᵣ k) (w : Fin k → V),
        DepthDerivableAtᵢ σ d (φ ⇜ s) w ↔ DepthDerivableAtᵢ σ d φ fun i ↦ (s i).valb w := by
  have hEQ : 𝗘𝗤ᵢ ℒₒᵣ ⊆ 𝗛𝗔 := fun σ h ↦ .inl (.equal σ h)
  obtain ⟨m₁, h₁⟩ := exists_forall_eq_of_val.{u} σ
  obtain ⟨m₂, h₂⟩ := exists_forall_subst_of_provable.{u} σ
    (φ := (⊤ : Semisentenceᵢ ℒₒᵣ 0)) (by simp)
  obtain ⟨m₃, h₃⟩ := exists_forall_subst_of_provable.{u} σ <|
    provable_allClosure_eq_imp_subst_iff hEQ φ (fun i ↦ #(Fin.castAdd n i))
      (fun i ↦ #(Fin.natAdd n i))
  use max m₁ (max m₂ m₃)
  intro V _ _ d hd k s w
  simp only [Nat.cast_max, max_le_iff] at hd
  let x (i : Fin n) : V := (s i).valb w
  let u : Fin (n + k) → V := Fin.addCases x w
  let t (i : Fin n) : ClosedSemiterm ℒₒᵣ (n + k) := Rew.subst (fun j ↦ #(Fin.natAdd n j)) (s i)
  have hC : ∀ {j : ℕ} {χ : Fin j → Semisentenceᵢ ℒₒᵣ (n + k)},
      (∀ i, DepthDerivableAtᵢ σ d (χ i) u) → DepthDerivableAtᵢ σ d (Matrix.conj χ) u := by
    intro j χ h
    induction j with
    | zero => simpa [Rewriting.subst] using h₂ V d hd.2.1 ![] u
    | succ j ih => exact and_iff.mpr ⟨h 0, ih fun i ↦ h i.succ⟩
  have h := h₃ V d hd.2.2 (Fin.addCases (fun i ↦ #(Fin.castAdd k i)) t) u
  have e₁ : DepthDerivableAtᵢ σ d (φ ⇜ fun i ↦ #(Fin.castAdd k i)) u ↔
      DepthDerivableAtᵢ σ d φ x := rename_iff φ _ (by simp [u])
  have e₂ : DepthDerivableAtᵢ σ d (φ ⇜ t) u ↔ DepthDerivableAtᵢ σ d (φ ⇜ s) w := by
    have e : φ ⇜ t = (φ ⇜ s) ⇜ fun j ↦ #(Fin.natAdd n j) := by
      simp [Rewriting.subst, ← TransitiveRewriting.comp_app, Rew.subst_comp_subst,
        Function.comp_def, t]
    rw [e]
    exact rename_iff _ _ (by simp [u])
  have e (i : Fin n) : Rew.subst (Fin.addCases (fun i ↦ #(Fin.castAdd k i)) t)
      (#(Fin.natAdd n i) : ClosedSemiterm ℒₒᵣ (n + n)) = t i := by
    rw [Rew.subst_bvar, Fin.addCases_right]
  replace h : DepthDerivableAtᵢ σ d ((Matrix.conj fun i ↦ ᵢ“#(Fin.castAdd k i) = !!(t i)”) 🡒
      (φ ⇜ (fun i ↦ #(Fin.castAdd k i)) 🡘 φ ⇜ t)) u := by
    simpa [Rewriting.subst, ← TransitiveRewriting.comp_app, Rew.subst_comp_subst, e,
      Function.comp_def, -Fin.natAdd_eq_addNat] using h
  replace h := h.mp <| hC fun i ↦ h₁ V d hd.1 (s i) (Fin.natAdd n) (Fin.castAdd k i) u (by
    simp [u, x, Function.comp_def, -Fin.natAdd_eq_addNat])
  rw [LogicalConnective.iff, and_iff] at h
  exact e₂.symm.trans <| (Iff.intro h.2.mp h.1.mp).trans e₁

lemma exists_forall_exs (φ : Semisentenceᵢ ℒₒᵣ (n + 1)) :
    ∃ m : ℕ, ∀ (V : Type u) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (d : V), ↑m ≤ d →
      ∀ (a : V) (v : Fin n → V), DepthDerivableAtᵢ σ d φ (a :> v) →
        DepthDerivableAtᵢ σ d (∃¹ φ) v := by
  have h : 𝗛𝗔 ⊢ ∀¹* (φ 🡒 (∃¹ φ) ⇜ fun i ↦ #i.succ) := by
    apply provable_allClosure_imp_iff_kripke.mpr
    intro K hK x bv hbv h
    exact Forces.rename.mpr ⟨bv 0, hbv 0, (Matrix.cons_head_tail bv).symm ▸ h⟩
  obtain ⟨m, hm⟩ := exists_forall_of_provable.{u} σ h
  use m
  intro V _ _ d hd a v h
  have h := (hm V d hd (a :> v)).mp h
  exact (rename_iff (v := v) (∃¹ φ) Fin.succ fun _ ↦ rfl).mp h

end DepthDerivableAtᵢ

/-- The formula saying of `v` and `d` that `φ` is derivable at the numerals of `v` from `σ` by
derivations of depth at most `d`, where `d` is the last variable. -/
noncomputable def depthDerivableAtᵢ {n : ℕ} (σ : Sentenceᵢ ℒₒᵣ) (φ : Semisentenceᵢ ℒₒᵣ n) :
    ArithmeticSemisentence (n + 1) :=
  ∃¹ ∃¹ (insertDef.val ⇜ ![#1, ⌜σ⌝, ‘0’] ⋏
    ssnumsᵢ.val ⇜ (#0 :> ⌜φ⌝ :> fun i ↦ #i.castSucc.succ.succ) ⋏
    depthDerivableᵢ.val ⇜ ![#(Fin.last n).succ.succ, #1, #0])

section

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {n : ℕ} {σ : Sentenceᵢ ℒₒᵣ}
  {φ : Semisentenceᵢ ℒₒᵣ n}

/-- Provability in `𝗛𝗔` is derivability of some bounded depth. -/
lemma fefermanProvableAtᵢ_iff_exists_depthDerivableAtᵢ {v : Fin n → V} :
    FefermanProvableAtᵢ isAxiom.val φ v ↔ ∃ d, DepthDerivableAtᵢ ⊤ d φ v := by
  apply fefermanProvableᵢ_iff_exists_depthDerivableᵢ.trans
  constructor
  · rintro ⟨d, h⟩
    exact ⟨max d 1, (DepthDerivableᵢ.singleton_quote_verum_iff (by simp)).mpr <| h.mono (by simp)⟩
  · rintro ⟨d, h⟩
    exact ⟨max d 1, (DepthDerivableᵢ.singleton_quote_verum_iff (by simp)).mp <|
      DepthDerivableᵢ.mono (by simp) h⟩

@[simp, grind =]
lemma models_depthDerivableAtᵢ_iff {v : Fin (n + 1) → V} :
    V ⊧/v (depthDerivableAtᵢ σ φ) ↔
      DepthDerivableAtᵢ σ (v (Fin.last n)) φ (v ·.castSucc) := by
  have e : (insert ⌜σ⌝ 0 : V) = {⌜σ⌝} := insert_empty_eq _
  simp [depthDerivableAtᵢ, DepthDerivableAtᵢ, ProvableAtᵢ, Semiformula.eval_substs,
    Function.comp_def, Matrix.comp_vecCons', Matrix.constant_eq_singleton,
    Matrix.empty_eq, e]

@[simp, grind .]
lemma hierarchy_depthDerivableAtᵢ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 (depthDerivableAtᵢ σ φ) := by
  simp [depthDerivableAtᵢ]

end

end FFL.FirstOrder.Arithmetic.Bootstrapping

/-! ### Derivability at numerals in `𝗛𝗔` -/

namespace FFL.FirstOrder.Arithmetic.HeytingArithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding FFL.FirstOrder.KripkeStructure

open FFL.Entailment Bootstrapping Theoryᵢ Kripke.Structure

/-- The formula with the free variables of `φ` and the last variable `d`, saying that `φ` is
derivable at the numerals of the values of its variables from `σ` and axioms of `𝗛𝗔` by a
derivation in which every formula has depth at most `d`.

- [Vis02] -/
noncomputable def depthDerivabilityAt {n : ℕ} (σ : Sentenceᵢ ℒₒᵣ) (φ : Semisentenceᵢ ℒₒᵣ n) :
    Semisentenceᵢ ℒₒᵣ (n + 1) :=
  (depthDerivableAtᵢ σ φ)ⁱ

variable {n : ℕ} {σ : Sentenceᵢ ℒₒᵣ} {φ ψ : Semisentenceᵢ ℒₒᵣ n}

private lemma toIntuitionistic_le (t u : ClosedSemiterm ℒₒᵣ n) :
    (“!!t ≤ !!u” : ArithmeticSemisentence n)ⁱ = ᵢ“!!t ≤ !!u” := by
  simp [Semiformula.Operator.le_def]

/-- In a Kripke model of `𝗛𝗔`, what lies above the larger of two standard numbers lies above
both. -/
@[grind =>]
lemma forces_natCast_le_of_max {K : Kripke.Structure ℒₒᵣ} (hK : K ⊧* 𝗛𝗔) {x : K.World}
    {bv : Fin n → K.Carrier} (hbv : ∀ i, bv i ∈ K.Domain x) {m₁ m₂ : ℕ} {i : Fin n}
    (h : x ⊩[bv|Empty.elim] ᵢ“↑(max m₁ m₂) ≤ #i”) :
    x ⊩[bv|Empty.elim] ᵢ“↑m₁ ≤ #i” ∧ x ⊩[bv|Empty.elim] ᵢ“↑m₂ ≤ #i” := by
  have h' := provable_imp_of_models.{0} (φ := “↑(max m₁ m₂) ≤ #i”) (ψ := “↑m₁ ≤ #i” ⋏ “↑m₂ ≤ #i”)
    (by simp) fun M _ _ v ↦ by simp
  simp only [Semiformula.toIntuitionistic_and, toIntuitionistic_le] at h'
  exact (K.sound_theory h' hK x).of_allClosure hbv x (K.rel_refl x) h

lemma exists_provable_imp_of_models {φ ψ : ArithmeticSemisentence (n + 1)}
    (hψ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 ψ) (m : ℕ)
    (h : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (v : Fin (n + 1) → M),
      ↑m ≤ v (Fin.last n) → M ⊧/v φ → M ⊧/v ψ) :
    𝗛𝗔 ⊢ ∀¹* (ᵢ“↑m ≤ #(Fin.last n)” ⋏ φⁱ 🡒 ψⁱ) := by
  have h := provable_imp_of_models.{0} (φ := “↑m ≤ #(Fin.last n)” ⋏ φ) hψ fun M _ _ v ↦ by
    simpa using h M v
  rwa [Semiformula.toIntuitionistic_and, toIntuitionistic_le] at h

lemma provable_depthDerivabilityAt_mono (σ : Sentenceᵢ ℒₒᵣ) (φ : Semisentenceᵢ ℒₒᵣ n) :
    𝗛𝗔 ⊢ ∀¹* ((depthDerivabilityAt σ φ ⇜ fun i ↦ #i.castSucc) ⋏
      ᵢ“#(Fin.last n).castSucc ≤ #(Fin.last (n + 1))” 🡒
        depthDerivabilityAt σ φ ⇜ ((fun i ↦ #i.castSucc.castSucc) <: #(Fin.last (n + 1)))) := by
  have h := provable_imp_of_models
    (φ := (depthDerivableAtᵢ σ φ ⇜ fun i ↦ #i.castSucc) ⋏
      “#(Fin.last n).castSucc ≤ #(Fin.last (n + 1))”)
    (ψ := depthDerivableAtᵢ σ φ ⇜ ((fun i ↦ #i.castSucc.castSucc) <: #(Fin.last (n + 1))))
    (hierarchy_depthDerivableAtᵢ.rew _) fun M _ _ v h ↦ by
      obtain ⟨h, h'⟩ : DepthDerivableAtᵢ σ (v (Fin.last n).castSucc) φ
          (fun i ↦ v i.castSucc.castSucc) ∧ v (Fin.last n).castSucc ≤ v (Fin.last (n + 1)) := by
        simpa [Semiformula.eval_substs, Function.comp_def, Matrix.comp_vecCons',
          Matrix.constant_eq_singleton] using h
      simpa [Semiformula.eval_substs, Function.comp_def] using h.mono h'
  rwa [Semiformula.toIntuitionistic_and, toIntuitionistic_le, Rewriting.subst, Rewriting.subst,
    Semiformula.toIntuitionistic_rew, Semiformula.toIntuitionistic_rew] at h

/-- `𝗛𝗔` proves that provability in `𝗛𝗔` is derivability of some bounded depth, with free
variables. -/
theorem provable_standardProvabilityAt_iff_exs_depthDerivabilityAt (φ : Semisentenceᵢ ℒₒᵣ n) :
    𝗛𝗔 ⊢ ∀¹* (𝗛𝗔.standardProvabilityAt φ 🡘
      ∃¹ (depthDerivabilityAt ⊤ φ ⇜ ((fun i ↦ #i.succ) <: #0))) := by
  have h (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (v : Fin n → M) :
      M ⊧/v (fefermanProvableAtᵢ isAxiom.val φ) ↔
        M ⊧/v (∃¹ (depthDerivableAtᵢ ⊤ φ ⇜ ((fun i ↦ #i.succ) <: #0))) := by
    simp [fefermanProvableAtᵢ_iff_exists_depthDerivableAtᵢ, Semiformula.eval_substs,
      Function.comp_def]
  apply provable_allClosure_and_iff.mpr
  constructor
  · have h := provable_imp_of_models (hierarchy_depthDerivableAtᵢ.rew _).exs fun M _ _ v ↦
      (h M v).mp
    rwa [Semiformula.toIntuitionistic_exs, Semiformula.toIntuitionistic_rew] at h
  · have h := provable_imp_of_models (hierarchy_fefermanProvableAtᵢ isAxiom.sigma_prop φ)
      fun M _ _ v ↦ (h M v).mpr
    rwa [Semiformula.toIntuitionistic_exs, Semiformula.toIntuitionistic_rew] at h

/-- For sentences `depthDerivabilityAt` agrees with `depthDerivabilityᵢ`. -/
lemma provable_depthDerivabilityAt_iff_depthDerivabilityᵢ (σ π : Sentenceᵢ ℒₒᵣ) :
    𝗛𝗔 ⊢ ∀¹ (depthDerivabilityAt σ π 🡘 (depthDerivabilityᵢ σ π).valⁱ) := by
  have h (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (v : Fin 1 → M) :
      M ⊧/v (depthDerivableAtᵢ σ π) ↔ M ⊧/v (depthDerivabilityᵢ σ π).val := by
    rw [models_depthDerivableAtᵢ_iff, DepthDerivableAtᵢ.zero_iff]
    simp [(depthDerivabilityᵢ.defined σ π).df]
  apply provable_allClosure_and_iff (n := 1).mpr
  exact ⟨provable_imp_of_models (by simp) fun M _ _ v ↦ (h M v).mp,
    provable_imp_of_models (by simp) fun M _ _ v ↦ (h M v).mpr⟩

lemma _root_.FFL.FirstOrder.Arithmetic.Bootstrapping.FefermanProvableAtᵢ.mp_of_natCast_le
    {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {m : ℕ} {φ ψ : Semisentenceᵢ ℒₒᵣ (n + 1)}
    {v : Fin (n + 1) → V} (h : 𝗛𝗔 ⊢ ∀¹* (ᵢ“↑m ≤ #(Fin.last n)” ⋏ φ 🡒 ψ))
    (hm : ↑m ≤ v (Fin.last n)) (hφ : FefermanProvableAtᵢ isAxiom.val φ v) :
    FefermanProvableAtᵢ isAxiom.val ψ v := by
  have H := fefermanProvableᵢ_of_provable_heyting (T := 𝗛𝗔) (V := V)
  have h₁ := FefermanProvableAtᵢ.of_models_sigma1 H (φ := “↑m ≤ #(Fin.last n)”) (by simp) v
    (by simpa using hm)
  rw [toIntuitionistic_natCast_le] at h₁
  exact (FefermanProvableAtᵢ.of_allClosure (H _ h) v).mp (h₁.and hφ)

/-- For sentences `depthDerivabilityAt` agrees with `depthDerivabilityᵢ`. -/
lemma provable_depthDerivabilityAt_iff_depthDerivabilityᵢ (σ π : Sentenceᵢ ℒₒᵣ) :
    𝗛𝗔 ⊢ ∀¹ (depthDerivabilityAt σ π 🡘 (depthDerivabilityᵢ σ π).valⁱ) := by
  have h (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (v : Fin 1 → M) :
      M ⊧/v (depthDerivableAtᵢ σ π) ↔ M ⊧/v (depthDerivabilityᵢ σ π).val := by
    rw [models_depthDerivableAtᵢ_iff, DepthDerivableAtᵢ.zero_iff]
    simp [(depthDerivabilityᵢ.defined σ π).df]
  apply provable_allClosure_and_iff (n := 1).mpr
  exact ⟨provable_imp_of_models (by simp) fun M _ _ v ↦ (h M v).mp,
    provable_imp_of_models (by simp) fun M _ _ v ↦ (h M v).mpr⟩

lemma exists_provable_depthDerivabilityAt_of_provable (σ : Sentenceᵢ ℒₒᵣ) (h : 𝗛𝗔 ⊢ ∀¹* φ) :
    ∃ m : ℕ, 𝗛𝗔 ⊢ ∀¹* (ᵢ“↑m ≤ #(Fin.last n)” 🡒 depthDerivabilityAt σ φ) := by
  obtain ⟨m, hm⟩ := DepthDerivableAtᵢ.exists_forall_of_provable.{0} σ h
  use m
  have h := provable_imp_of_models.{0} (φ := “↑m ≤ #(Fin.last n)”)
    (hierarchy_depthDerivableAtᵢ (σ := σ) (φ := φ)) fun M _ _ v hv ↦ by
      simpa using hm M _ (by simpa using hv) _
  rwa [toIntuitionistic_le] at h

lemma provable_depthDerivabilityAt_imp (σ : Sentenceᵢ ℒₒᵣ) (φ ψ : Semisentenceᵢ ℒₒᵣ n) :
    𝗛𝗔 ⊢ ∀¹* (depthDerivabilityAt σ (φ 🡒 ψ) 🡒 depthDerivabilityAt σ φ 🡒
      depthDerivabilityAt σ ψ) := by
  apply provable_allClosure_imp_imp_iff.mp
  have h := provable_imp_of_models.{0} (φ := depthDerivableAtᵢ σ (φ 🡒 ψ) ⋏ depthDerivableAtᵢ σ φ)
    (hierarchy_depthDerivableAtᵢ (σ := σ) (φ := ψ)) fun M _ _ v h ↦ by
      simp only [LogicalConnective.HomClass.map_and, models_depthDerivableAtᵢ_iff] at h ⊢
      exact h.1.mp h.2
  rwa [Semiformula.toIntuitionistic_and] at h

@[simp, grind .]
lemma provable_depthDerivabilityAt_and_iff (σ : Sentenceᵢ ℒₒᵣ) (φ ψ : Semisentenceᵢ ℒₒᵣ n) :
    𝗛𝗔 ⊢ ∀¹* (depthDerivabilityAt σ (φ ⋏ ψ) 🡘
      depthDerivabilityAt σ φ ⋏ depthDerivabilityAt σ ψ) := by
  apply provable_allClosure_and_iff.mpr
  constructor
  · have h := provable_imp_of_models.{0} (φ := depthDerivableAtᵢ σ (φ ⋏ ψ))
      (ψ := depthDerivableAtᵢ σ φ ⋏ depthDerivableAtᵢ σ ψ) (by simp) fun M _ _ v ↦ by simp
    rwa [Semiformula.toIntuitionistic_and] at h
  · have h := provable_imp_of_models.{0} (φ := depthDerivableAtᵢ σ φ ⋏ depthDerivableAtᵢ σ ψ)
      (ψ := depthDerivableAtᵢ σ (φ ⋏ ψ)) (by simp) fun M _ _ v ↦ by simp
    rwa [Semiformula.toIntuitionistic_and] at h

lemma provable_depthDerivabilityAt_all (σ : Sentenceᵢ ℒₒᵣ) (φ : Semisentenceᵢ ℒₒᵣ (n + 1)) :
    𝗛𝗔 ⊢ ∀¹* (depthDerivabilityAt σ (∀¹ φ) 🡒 ∀¹ depthDerivabilityAt σ φ) := by
  apply provable_allClosure_imp_all_iff.mp
  have h := provable_imp_of_models.{0} (φ := depthDerivableAtᵢ σ (∀¹ φ) ⇜ fun i ↦ #i.succ)
    (hierarchy_depthDerivableAtᵢ (σ := σ) (φ := φ)) fun M _ _ v h ↦ by
      replace h : DepthDerivableAtᵢ σ (v (Fin.last _)) (∀¹ φ) fun i ↦ v i.castSucc.succ := by
        simpa [Semiformula.eval_substs, Function.comp_def] using h
      have e : (v 0 :> fun i : Fin n ↦ v i.castSucc.succ) = (v ·.castSucc) :=
        Matrix.cons_head_tail (v ·.castSucc)
      simpa [e] using h.of_all (v 0)
  rwa [Semiformula.toIntuitionistic_rew] at h

lemma exists_provable_depthDerivabilityAt_exs (σ : Sentenceᵢ ℒₒᵣ)
    (φ : Semisentenceᵢ ℒₒᵣ (n + 1)) :
    ∃ m : ℕ, 𝗛𝗔 ⊢ ∀¹* (ᵢ“↑m ≤ #(Fin.last n)” ⋏ (∃¹ depthDerivabilityAt σ φ) 🡒
      depthDerivabilityAt σ (∃¹ φ)) := by
  obtain ⟨m, hm⟩ := DepthDerivableAtᵢ.exists_forall_exs.{0} σ φ
  use m
  apply exists_provable_imp_of_models (φ := ∃¹ depthDerivableAtᵢ σ φ)
    (hierarchy_depthDerivableAtᵢ (σ := σ) (φ := ∃¹ φ))
  intro M _ _ v hv h
  obtain ⟨a, h⟩ : ∃ a, M ⊧/(a :> v) (depthDerivableAtᵢ σ φ) := by simpa using h
  rw [models_depthDerivableAtᵢ_iff] at h ⊢
  have e : (fun i : Fin (n + 1) ↦ (a :> v) i.castSucc) = a :> fun i ↦ v i.castSucc :=
    funext <| Fin.cases rfl fun _ ↦ rfl
  exact hm M _ hv a _ <| e ▸ h

lemma exists_provable_depthDerivabilityAt_mono (σ : Sentenceᵢ ℒₒᵣ) (h : 𝗛𝗔 ⊢ ∀¹* (φ 🡒 ψ)) :
    ∃ m : ℕ, 𝗛𝗔 ⊢ ∀¹* (ᵢ“↑m ≤ #(Fin.last n)” ⋏ depthDerivabilityAt σ φ 🡒
      depthDerivabilityAt σ ψ) := by
  obtain ⟨m, h₁⟩ := exists_provable_depthDerivabilityAt_of_provable σ h
  have h₂ := provable_depthDerivabilityAt_imp σ φ ψ
  use m
  rw [provable_allClosure_imp_iff_kripke] at h₁ h₂ ⊢
  intro K hK x bv hbv ⟨h, h'⟩
  exact h₂ K hK x bv hbv (h₁ K hK x bv hbv h) x (K.rel_refl x) h'

lemma exists_provable_depthDerivabilityAt_or (σ : Sentenceᵢ ℒₒᵣ) (φ ψ : Semisentenceᵢ ℒₒᵣ n) :
    ∃ m : ℕ, 𝗛𝗔 ⊢ ∀¹* (ᵢ“↑m ≤ #(Fin.last n)” ⋏
      (depthDerivabilityAt σ φ ⋎ depthDerivabilityAt σ ψ) 🡒 depthDerivabilityAt σ (φ ⋎ ψ)) := by
  obtain ⟨m₁, h₁⟩ := exists_provable_depthDerivabilityAt_mono σ (φ := φ) (ψ := φ ⋎ ψ) <|
    provable_allClosure_imp_iff_kripke.mpr fun _ _ _ _ _ ↦ .inl
  obtain ⟨m₂, h₂⟩ := exists_provable_depthDerivabilityAt_mono σ (φ := ψ) (ψ := φ ⋎ ψ) <|
    provable_allClosure_imp_iff_kripke.mpr fun _ _ _ _ _ ↦ .inr
  use max m₁ m₂
  rw [provable_allClosure_imp_iff_kripke] at h₁ h₂ ⊢
  intro K hK x bv hbv ⟨hm, h⟩
  have hm := forces_natCast_le_of_max hK hbv hm
  exact h.elim (fun h ↦ h₁ K hK x bv hbv ⟨hm.1, h⟩) fun h ↦ h₂ K hK x bv hbv ⟨hm.2, h⟩

/-- Formalized `𝚺ᴬ₁`-completeness of `𝗛𝗔` by derivations of bounded depth, with free variables. The
class is that of `Hierarchy`, which contains the formulas with bounded quantifiers.

- [Vis02] -/
theorem exists_provable_imp_depthDerivabilityAt (σ : Sentenceᵢ ℒₒᵣ) {φ : ArithmeticSemisentence n}
    (hφ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ) :
    ∃ m : ℕ, 𝗛𝗔 ⊢ ∀¹* (ᵢ“↑m ≤ #(Fin.last n)” ⋏ (φⁱ ⇜ fun i ↦ #i.castSucc) 🡒
      depthDerivabilityAt σ φⁱ) := by
  obtain ⟨m, hm⟩ := DepthDerivableAtᵢ.exists_forall_of_models_sigma1.{0} σ hφ
  use m
  have h := exists_provable_imp_of_models (φ := φ ⇜ fun i ↦ #i.castSucc)
    (hierarchy_depthDerivableAtᵢ (σ := σ) (φ := φⁱ)) m fun M _ _ v hv h ↦
      models_depthDerivableAtᵢ_iff.mpr <| hm M _ hv _ <| by
        simpa [Semiformula.eval_substs, Function.comp_def] using h
  rwa [Semiformula.toIntuitionistic_rew] at h

lemma exists_provable_imp_depthDerivabilityAt_of_open (σ : Sentenceᵢ ℒₒᵣ) (hφ : φ.Open) :
    ∃ m : ℕ, 𝗛𝗔 ⊢ ∀¹* (ᵢ“↑m ≤ #(Fin.last n)” ⋏ (φ ⇜ fun i ↦ #i.castSucc) 🡒
      depthDerivabilityAt σ φ) := by
  have h₁ : 𝗛𝗔 ⊢ ∀¹* (φ 🡘 φᶜⁱ) :=
    WeakerThan.pbl <| IntuitionisticPeanoMinus.provable_iff_toIntuitionistic_toClassical_of_open hφ
  obtain ⟨m₁, h₂⟩ := exists_provable_imp_depthDerivabilityAt σ (φ := φᶜ) <|
    .of_open (by simpa using hφ)
  obtain ⟨m₂, h₃⟩ := exists_provable_depthDerivabilityAt_mono σ
    (provable_allClosure_and_iff.mp h₁).2
  use max m₁ m₂
  rw [provable_allClosure_imp_iff_kripke] at h₂ h₃ ⊢
  rw [provable_allClosure_iff_iff_kripke] at h₁
  intro K hK x bv hbv ⟨hm, hφ⟩
  have hm := forces_natCast_le_of_max hK hbv hm
  apply h₃ K hK x bv hbv ⟨hm.2, h₂ K hK x bv hbv ⟨hm.1, _⟩⟩
  rw [Forces.rename] at hφ ⊢
  exact (h₁ K hK x _ fun i ↦ hbv i.castSucc).mp hφ

/-- Substitution lemma: substituting terms into `depthDerivabilityAt σ φ` agrees with substituting
them into `φ`, with a bound that does not depend on the terms.

- [Vis02] -/
theorem exists_provable_depthDerivabilityAt_subst (σ : Sentenceᵢ ℒₒᵣ) (φ : Semisentenceᵢ ℒₒᵣ n) :
    ∃ m : ℕ, ∀ {k : ℕ} (s : Fin n → ClosedSemiterm ℒₒᵣ k),
      𝗛𝗔 ⊢ ∀¹* (ᵢ“↑m ≤ #(Fin.last k)” 🡒 (depthDerivabilityAt σ (φ ⇜ s) 🡘
        depthDerivabilityAt σ φ ⇜
          ((fun i ↦ Rew.subst (fun j ↦ #j.castSucc) (s i)) <: #(Fin.last k)))) := by
  obtain ⟨m, hm⟩ := DepthDerivableAtᵢ.exists_forall_subst_iff.{0} σ φ
  use m
  intro k s
  let t : Fin (n + 1) → ClosedSemiterm ℒₒᵣ (k + 1) :=
    (fun i ↦ Rew.subst (fun j ↦ #j.castSucc) (s i)) <: #(Fin.last k)
  have e (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (v : Fin (k + 1) → M)
      (hv : ↑m ≤ v (Fin.last k)) : M ⊧/v (depthDerivableAtᵢ σ (φ ⇜ s)) ↔
        M ⊧/v (depthDerivableAtᵢ σ φ ⇜ t) := by
    rw [models_depthDerivableAtᵢ_iff, hm M _ hv]
    simp [Semiformula.eval_substs, Function.comp_def, FirstOrder.Semiterm.val_substs, t]
  have h₁ := exists_provable_imp_of_models (φ := depthDerivableAtᵢ σ (φ ⇜ s))
    (ψ := depthDerivableAtᵢ σ φ ⇜ t) (hierarchy_depthDerivableAtᵢ.rew _) m
    fun M _ _ v hv ↦ (e M v hv).mp
  have h₂ := exists_provable_imp_of_models (φ := depthDerivableAtᵢ σ φ ⇜ t)
    (ψ := depthDerivableAtᵢ σ (φ ⇜ s)) hierarchy_depthDerivableAtᵢ m
    fun M _ _ v hv ↦ (e M v hv).mpr
  rw [Rewriting.subst, Semiformula.toIntuitionistic_rew,
    provable_allClosure_imp_iff_kripke] at h₁ h₂
  apply provable_allClosure_imp_iff_iff_kripke.mpr
  intro K hK x bv hbv h
  exact ⟨fun h' ↦ h₁ K hK x bv hbv ⟨h, h'⟩, fun h' ↦ h₂ K hK x bv hbv ⟨h, h'⟩⟩

end FFL.FirstOrder.Arithmetic.HeytingArithmetic
