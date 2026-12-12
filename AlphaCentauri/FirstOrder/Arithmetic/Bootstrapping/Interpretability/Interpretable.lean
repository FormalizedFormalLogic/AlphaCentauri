module

public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Interpretability.Composition
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Interpretability.Soundness
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Interpretability.Translation
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Functions
public import AlphaCentauri.FirstOrder.Arithmetic.Bootstrapping.Syntax.Proof.Basic
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.CraigTrick

/-!
# Interpretability in a model of `𝗜𝚺₁`
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

section Congruence

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]


section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding



open _root_.FFL.Entailment

section congruence

variable {L₁ L₂ : Language} [L₁.Encodable] [L₁.LORDefinable] [L₁.Eq]
  [L₂.Encodable] [L₂.LORDefinable] {S : Theory L₁} [S.Δ₁] {tbl tbl' : V}
  {hT : IsTable L₁ L₂ tbl} {hT' : IsTable L₁ L₂ tbl'}
  (hd : ∀ u : Term V L₁, S.internalize V ⊢ hT.domT.subst ![u] 🡘 hT'.domT.subst ![u])
  (hr : ∀ {k : ℕ} (R : L₂.Rel k) (w : Fin k → Term V L₁),
    S.internalize V ⊢ (hT.relT R).subst w 🡘 (hT'.relT R).subst w)
  (hf : ∀ {k : ℕ} (F : L₂.Func k) (w : Fin (k + 1) → Term V L₁),
    S.internalize V ⊢ (hT.funcT F).subst w 🡘 (hT'.funcT F).subst w)

include hd in
lemma tprovable_all_domT_iff : S.internalize V ⊢ ∀¹ (hT.domT 🡘 hT'.domT) := by
  apply TProof.all!
  rw [Semiformula.free_iff, Semiformula.free, Semiformula.free, hT.domT_shift, hT'.domT_shift]
  exact hd _

include hd in
lemma tprovable_all_and_imp_and {A B : Semiformula V L₁ 1}
    (h : S.internalize V ⊢ ∀¹ (A 🡘 B)) :
    S.internalize V ⊢ ∀¹ (hT'.domT ⋏ B 🡒 hT.domT ⋏ A) := by
  have h₁ : S.internalize V ⊢ ∀¹ ((hT.domT 🡘 hT'.domT) 🡒 (A 🡘 B) 🡒
      (hT'.domT ⋏ B 🡒 hT.domT ⋏ A)) := by
    apply TProof.all!
    simp only [Semiformula.free_imp, Semiformula.free_iff, Semiformula.free_and]
    cl_prover
  exact tprovable_all_of_all_imp_imp h₁ (tprovable_all_domT_iff hd) h

include hd hf in
lemma tprovable_funcGraph_iff {k : ℕ} (F : L₂.Func k) (A B : Fin k → Semiformula V L₁ 1)
    (h : ∀ i, S.internalize V ⊢ ∀¹ (A i 🡘 B i)) :
    S.internalize V ⊢ ∀¹ (funcGraph hT.domT A (hT.funcT F) 🡘
      funcGraph hT'.domT B (hT'.funcT F)) := by
  have e (γ : Semiformula V L₁ (k + 1)) (hγ : γ.shift = γ) :
      (Semiformula.shift^[k] (γ.subst ((Semiterm.fvar 0 : Semiterm V L₁ (0 + k)) :>
        fun i : Fin k ↦ Semiterm.bvar (i.addCast 0)))).subst
          (fun i : Fin (0 + k) ↦ (Semiterm.fvar (i : V) : Term V L₁)) =
      γ.subst fun j ↦ (Semiterm.shift^[k] (((Semiterm.fvar 0 : Semiterm V L₁ (0 + k)) :>
        fun i : Fin k ↦ Semiterm.bvar (i.addCast 0)) j)).subst
          fun i : Fin (0 + k) ↦ (Semiterm.fvar (i : V) : Term V L₁) := by
    rw [Semiformula.shift_iterate_subst, Function.iterate_fixed hγ, Semiformula.substs_substs]
    rfl
  have hs (i : Fin k) : S.internalize V ⊢ ∀¹ ((A i).shift 🡘 (B i).shift) := by
    simpa only [Semiformula.shift_all, Semiformula.shift_iff] using TProof.shift! (h i)
  have hd' (u : Term V L₁) : S.internalize V ⊢ hT'.domT.subst ![u] 🡘 hT.domT.subst ![u] := by
    have := hd u
    cl_prover [this]
  let w : Fin (k + 1) → Semiterm V L₁ (0 + k) :=
    Semiterm.fvar 0 :> fun i : Fin k ↦ Semiterm.bvar (i.addCast 0)
  have h₁ := relativizedImp_imp_relativizedImp_of_imp hT.domT hT'.domT
    (fun i ↦ (A i).shift) (fun i ↦ (B i).shift) ((hT.funcT F).subst w) ((hT'.funcT F).subst w)
    (fun i ↦ tprovable_all_and_imp_and hd (hs i)) (by
      rw [e _ (hT.funcT_shift F), e _ (hT'.funcT_shift F)]
      exact K_left (hf F _))
  have h₂ := relativizedImp_imp_relativizedImp_of_imp hT'.domT hT.domT
    (fun i ↦ (B i).shift) (fun i ↦ (A i).shift) ((hT'.funcT F).subst w) ((hT.funcT F).subst w)
    (fun i ↦ tprovable_all_and_imp_and hd' (by
      have h₃ : S.internalize V ⊢ ∀¹ (((A i).shift 🡘 (B i).shift) 🡒
          ((B i).shift 🡘 (A i).shift)) := by
        apply TProof.all!
        simp only [Semiformula.free_imp, Semiformula.free_iff]
        cl_prover
      exact tprovable_all_imp_imp_all _ _ ⨀ h₃ ⨀ hs i)) (by
      rw [e _ (hT.funcT_shift F), e _ (hT'.funcT_shift F)]
      exact K_right (hf F _))
  apply TProof.all!
  rw [Semiformula.free_iff, Semiformula.free, Semiformula.free, shift_funcGraph, shift_funcGraph,
    funcGraph_subst_fvar, funcGraph_subst_fvar, hT.domT_shift, hT'.domT_shift, hT.funcT_shift,
    hT'.funcT_shift]
  cl_prover [h₁, h₂]

include hd hf in
lemma tprovable_varEqualT_iff (hL : L₂.SymbolsStandard V) (t : Term V L₂) :
    S.internalize V ⊢ ∀¹ (varEqualT hT t 🡘 varEqualT hT' t) := by
  have hE (t : Term V L₂) : (∀¹ (varEqualT hT t 🡘 varEqualT hT' t)).val =
      ^∀ iff L₁ (varEqual L₁ L₂ tbl t.val) (varEqual L₁ L₂ tbl' t.val) := by
    simp only [Semiformula.val_all, Semiformula.val_iff, varEqualT_val]
  have hP : 𝚺ᴬ₁-Predicate fun t : V ↦
      Provable S (^∀ iff L₁ (varEqual L₁ L₂ tbl t) (varEqual L₁ L₂ tbl' t)) := by
    definability
  have key := IsSemiterm.sigma1_induction hP (n := 0) (fun z hz ↦ by simp at hz) ?_ ?_ t.val
    t.isSemiterm
  · rw [tprovable_iff_provable, hE]
    exact key
  · intro x
    have h₁ : S.internalize V ⊢ ∀¹ (varEqualT hT (Semiterm.fvar x) 🡘
        varEqualT hT' (Semiterm.fvar x)) := by
      rw [varEqualT_fvar, varEqualT_fvar]
      apply TProof.all!
      rw [Semiformula.free_iff]
      cl_prover
    rwa [tprovable_iff_provable, hE] at h₁
  · intro k f v hf' hv ih
    obtain ⟨k, F, u, rfl, rfl, rfl⟩ := exists_func_termVec hL (IsSemiterm.func.mpr ⟨hf', hv⟩)
    have ih' (i : Fin k) : S.internalize V ⊢ ∀¹ (varEqualT hT (u i) 🡘 varEqualT hT' (u i)) := by
      rw [tprovable_iff_provable, hE]
      simpa using ih ((i : ℕ) : V) (by simp)
    have h₁ := tprovable_funcGraph_iff hd hf F _ _ ih'
    rwa [← varEqualT_func, ← varEqualT_func, tprovable_iff_provable, hE, Semiterm.func_val] at h₁

include hd hr hf in
lemma tprovable_translate_rel_iff (hL : L₂.SymbolsStandard V) {k : ℕ} (R : L₂.Rel k)
    (u : Fin k → Term V L₂) :
    S.internalize V ⊢ relativizedImp hT.domT (fun i ↦ varEqualT hT (u i))
        ((hT.relT R).subst fun i ↦ Semiterm.bvar (i.addCast 0)) 🡘
      relativizedImp hT'.domT (fun i ↦ varEqualT hT' (u i))
        ((hT'.relT R).subst fun i ↦ Semiterm.bvar (i.addCast 0)) := by
  have e (γ : Semiformula V L₁ k) (hγ : γ.shift = γ) :
      (Semiformula.shift^[k] (γ.subst fun i : Fin k ↦
        (Semiterm.bvar (i.addCast 0) : Semiterm V L₁ (0 + k)))).subst
          (fun i : Fin (0 + k) ↦ (Semiterm.fvar (i : V) : Term V L₁)) =
      γ.subst fun j ↦ (Semiterm.shift^[k] (Semiterm.bvar (j.addCast 0) :
        Semiterm V L₁ (0 + k))).subst
          fun i : Fin (0 + k) ↦ (Semiterm.fvar (i : V) : Term V L₁) := by
    rw [Semiformula.shift_iterate_subst, Function.iterate_fixed hγ, Semiformula.substs_substs]
    rfl
  have hu (i : Fin k) := tprovable_varEqualT_iff hd hf hL (u i)
  have hd' (u : Term V L₁) : S.internalize V ⊢ hT'.domT.subst ![u] 🡘 hT.domT.subst ![u] := by
    have := hd u
    cl_prover [this]
  have h₁ := relativizedImp_imp_relativizedImp_of_imp hT.domT hT'.domT _ _
    ((hT.relT R).subst fun i ↦ Semiterm.bvar (i.addCast 0))
    ((hT'.relT R).subst fun i ↦ Semiterm.bvar (i.addCast 0))
    (fun i ↦ tprovable_all_and_imp_and hd (hu i)) (by
      rw [e _ (hT.relT_shift R), e _ (hT'.relT_shift R)]
      exact K_left (hr R _))
  have h₂ := relativizedImp_imp_relativizedImp_of_imp hT'.domT hT.domT _ _
    ((hT'.relT R).subst fun i ↦ Semiterm.bvar (i.addCast 0))
    ((hT.relT R).subst fun i ↦ Semiterm.bvar (i.addCast 0))
    (fun i ↦ tprovable_all_and_imp_and hd' (tprovable_all_iff_symm (hu i))) (by
      rw [e _ (hT.relT_shift R), e _ (hT'.relT_shift R)]
      exact K_right (hr R _))
  cl_prover [h₁, h₂]

include hd hr hf in
lemma provable_iff_translate_rel_of_equiv (hL : L₂.SymbolsStandard V) {k r v : V}
    (hR : L₂.IsRel k r) (hv : IsTermVec L₂ k v) :
    Provable S (iff L₁ (translate L₁ L₂ tbl (^rel k r v)) (translate L₁ L₂ tbl' (^rel k r v))) := by
  obtain ⟨k, R, rfl, rfl⟩ := hL.1 _ _ hR
  obtain ⟨u, rfl⟩ := exists_termVec hv
  have h₁ := tprovable_translate_rel_iff hd hr hf hL R u
  rw [tprovable_iff_provable, Semiformula.val_iff, ← translate_rel_typed,
    ← translate_rel_typed] at h₁
  rwa [Semiformula.rel_val] at h₁

include hd hr hf in
/-- Along two tables whose entries are provably equivalent in `S`, every formula code has
provably equivalent translations. -/
theorem provable_iff_translate_of_equiv (hL : L₂.SymbolsStandard V) {p : V}
    (hp : IsFormula L₂ p) :
    Provable S (iff L₁ (translate L₁ L₂ tbl p) (translate L₁ L₂ tbl' p)) := by
  have hdd : Provable S (^∀ iff L₁ tbl.[0] tbl'.[0]) := by
    simpa only [tprovable_iff_provable, Semiformula.val_all, Semiformula.val_iff,
      IsTable.domT_val, tableDomain] using tprovable_all_domT_iff hd
  apply IsFormula.sigma1_structural_induction (by definability) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · intro k r v hR hv
    exact provable_iff_translate_rel_of_equiv hd hr hf hL hR hv
  · intro k r v hR hv
    have h₁ := provable_iff_translate_rel_of_equiv hd hr hf hL hR hv
    have h₂ : IsFormula L₂ (^rel k r v) := IsSemiformula.rel.mpr ⟨hR, hv⟩
    rw [translate_nrel hR hv.isUTerm, translate_nrel hR hv.isUTerm, ← translate_rel hR hv.isUTerm,
      ← translate_rel hR hv.isUTerm (tbl := tbl')]
    exact provable_iff_neg (IsSemiformula.translate hT h₂) (IsSemiformula.translate hT' h₂) h₁
  · have h₁ : S.internalize V ⊢ (⊤ : Formula V L₁) 🡘 ⊤ := by cl_prover
    simpa only [translate_verum, tprovable_iff_provable, Semiformula.val_iff,
      Semiformula.val_verum] using h₁
  · have h₁ : S.internalize V ⊢ (⊥ : Formula V L₁) 🡘 ⊥ := by cl_prover
    simpa only [translate_falsum, tprovable_iff_provable, Semiformula.val_iff,
      Semiformula.val_falsum] using h₁
  · intro p q hp hq ihp ihq
    rw [translate_and hp.isUFormula hq.isUFormula, translate_and hp.isUFormula hq.isUFormula]
    exact provable_iff_and (IsSemiformula.translate hT hp) (IsSemiformula.translate hT' hp)
      (IsSemiformula.translate hT hq) (IsSemiformula.translate hT' hq) ihp ihq
  · intro p q hp hq ihp ihq
    rw [translate_or hp.isUFormula hq.isUFormula, translate_or hp.isUFormula hq.isUFormula]
    exact provable_iff_or (IsSemiformula.translate hT hp) (IsSemiformula.translate hT' hp)
      (IsSemiformula.translate hT hq) (IsSemiformula.translate hT' hq) ihp ihq
  · intro p hp ih
    rw [translate_free hT hp, translate_free hT' hp] at ih
    rw [translate_all hp.isUFormula, translate_all hp.isUFormula, domainAt_zero hT,
      domainAt_zero hT']
    exact provable_all_imp_iff_all_imp hT.domain.isSemiformula hT'.domain.isSemiformula hdd
      (IsSemiformula.translate hT hp) (IsSemiformula.translate hT' hp) ih
  · intro p hp ih
    rw [translate_free hT hp, translate_free hT' hp] at ih
    rw [translate_exs hp.isUFormula, translate_exs hp.isUFormula, domainAt_zero hT,
      domainAt_zero hT']
    exact provable_exs_and_iff_exs_and hT.domain.isSemiformula hT'.domain.isSemiformula hdd
      (IsSemiformula.translate hT hp) (IsSemiformula.translate hT' hp) ih

include hd in
lemma tprovable_conj_domT_imp {m : ℕ} (u : Fin m → Term V L₁) :
    S.internalize V ⊢ Matrix.conj (fun i ↦ hT'.domT.subst ![u i]) 🡒
      Matrix.conj (fun i ↦ hT.domT.subst ![u i]) := by
  have h₁ := matrixConj_imp_matrixConj (𝓢 := S.internalize V) (φ := ⊤)
    (v := fun i ↦ hT'.domT.subst ![u i]) (u := fun i ↦ hT.domT.subst ![u i]) fun i ↦ by
      have := hd (u i)
      cl_prover [this]
  cl_prover [h₁]

include hd hf in
lemma tprovable_funcUniqueBody_imp {k : ℕ} (F : L₂.Func k) (w : Fin (k + 2) → Term V L₁) :
    S.internalize V ⊢ (funcUniqueBody hT.domT (hT.funcT F)).subst w 🡒
      (funcUniqueBody hT'.domT (hT'.funcT F)).subst w := by
  simp only [funcUniqueBody, Semiformula.substs_imp, Semiformula.substs_and,
    Semiformula.substs_conj, Semiformula.substs_substs, Semiformula.substs_equal,
    Matrix.vecMap_cons', Matrix.head_cons, Matrix.vecMap_nil, Semiterm.substs_bvar]
  have key {C C' D₀ D₀' D₁ D₁' G₀ G₀' G₁ G₁' E : Formula V L₁}
      (h₁ : S.internalize V ⊢ C' 🡒 C) (h₂ : S.internalize V ⊢ D₀ 🡘 D₀')
      (h₃ : S.internalize V ⊢ D₁ 🡘 D₁') (h₄ : S.internalize V ⊢ G₀ 🡘 G₀')
      (h₅ : S.internalize V ⊢ G₁ 🡘 G₁') :
      S.internalize V ⊢ (C ⋏ D₀ ⋏ D₁ ⋏ G₀ ⋏ G₁ 🡒 E) 🡒 (C' ⋏ D₀' ⋏ D₁' ⋏ G₀' ⋏ G₁' 🡒 E) := by
    have h₆ : S.internalize V ⊢ C' ⋏ D₀' ⋏ D₁' ⋏ G₀' ⋏ G₁' 🡒 C ⋏ D₀ ⋏ D₁ ⋏ G₀ ⋏ G₁ := by
      cl_prover 100 [h₁, h₂, h₃, h₄, h₅]
    cl_prover [h₆]
  exact key (tprovable_conj_domT_imp hd _) (hd _) (hd _) (hf F _) (hf F _)

include hf in
lemma tprovable_funcCongrBody_imp {k : ℕ} (F : L₂.Func k)
    (w : Fin (k + 1 + (k + 1)) → Term V L₁) :
    S.internalize V ⊢ (funcCongrBody (hT.funcT F)).subst w 🡒
      (funcCongrBody (hT'.funcT F)).subst w := by
  simp only [funcCongrBody, Semiformula.substs_imp, Semiformula.substs_substs]
  have key {E G₀ G₀' G₁ G₁' : Formula V L₁} (h₁ : S.internalize V ⊢ G₀ 🡘 G₀')
      (h₂ : S.internalize V ⊢ G₁ 🡘 G₁') :
      S.internalize V ⊢ (E 🡒 G₀ 🡒 G₁) 🡒 (E 🡒 G₀' 🡒 G₁') := by
    cl_prover [h₁, h₂]
  exact key (hf F _) (hf F _)

include hd hf in
lemma tprovable_funcExistsBody_imp {k : ℕ} (F : L₂.Func k) (w : Fin k → Term V L₁) :
    S.internalize V ⊢ (funcExistsBody hT.domT (hT.funcT F)).subst w 🡒
      (funcExistsBody hT'.domT (hT'.funcT F)).subst w := by
  have key {C C' : Formula V L₁} {X X' : Semiformula V L₁ 1} (h₁ : S.internalize V ⊢ C' 🡒 C)
      (h₂ : S.internalize V ⊢ ∀¹ (X 🡘 X')) :
      S.internalize V ⊢ (C 🡒 ∃¹ X) 🡒 (C' 🡒 ∃¹ X') := by
    have h₃ := tprovable_all_iff_exs X X' ⨀ h₂
    cl_prover [h₁, h₃]
  have key₂ {D D' G G' : Formula V L₁} (h₁ : S.internalize V ⊢ D 🡘 D')
      (h₂ : S.internalize V ⊢ G 🡘 G') : S.internalize V ⊢ D ⋏ G 🡘 D' ⋏ G' := by
    cl_prover [h₁, h₂]
  simp only [funcExistsBody, Semiformula.substs_imp, Semiformula.substs_conj,
    Semiformula.substs_substs, Semiformula.substs_ex, Matrix.vecMap_cons', Matrix.head_cons,
    Matrix.vecMap_nil, Semiterm.substs_bvar]
  apply key (tprovable_conj_domT_imp hd _)
  apply TProof.all!
  simp only [Semiformula.free, Semiformula.shift_iff, Semiformula.shift_and,
    Semiformula.shift_substs, Semiformula.substs_imply, Semiformula.substs_and,
    Semiformula.substs_substs, hT.domT_shift, hT'.domT_shift, hT.funcT_shift, hT'.funcT_shift,
    Matrix.vecMap_cons', Matrix.head_cons, Matrix.vecMap_nil]
  exact key₂ (hd _) (hf F _)

include hd hr in
lemma tprovable_preserveEqBody_imp [L₂.Eq] (w : Fin 2 → Term V L₁) :
    S.internalize V ⊢ (preserveEqBody hT.domT (hT.relT (Language.Eq.eq : L₂.Rel 2))).subst w 🡒
      (preserveEqBody hT'.domT (hT'.relT (Language.Eq.eq : L₂.Rel 2))).subst w := by
  simp only [preserveEqBody, LogicalConnective.iff, Semiformula.substs_imp, Semiformula.substs_and,
    Semiformula.substs_substs, Matrix.vecMap_cons', Matrix.head_cons, Matrix.vecMap_nil,
    Semiterm.substs_bvar]
  have key {D₁ D₁' D₀ D₀' E E' Q : Formula V L₁} (h₁ : S.internalize V ⊢ D₁ 🡘 D₁')
      (h₂ : S.internalize V ⊢ D₀ 🡘 D₀') (h₃ : S.internalize V ⊢ E 🡘 E') :
      S.internalize V ⊢ (D₁ 🡒 D₀ 🡒 (E 🡒 Q) ⋏ (Q 🡒 E)) 🡒 (D₁' 🡒 D₀' 🡒 (E' 🡒 Q) ⋏ (Q 🡒 E')) := by
    cl_prover 100 [h₁, h₂, h₃]
  exact key (hd _) (hd _) (hr _ _)

include hd hr hf in
/-- A table whose domain formula and the entries of whose symbols are provably equivalent in `S`
to those of a table of a translation in `S` is itself a table of a translation in `S`. -/
theorem IsTranslationTable.of_provable_iff [L₂.Eq] (h : IsTranslationTable L₂ S tbl)
    (hL : L₂.SymbolsStandard V) : IsTranslationTable L₂ S tbl' where
  toIsTable := hT'
  exs_domain := by
    have h₁ : S.internalize V ⊢ ∃¹ hT.domT := tprovable_iff_provable.mpr h.exs_domain
    exact tprovable_iff_provable.mp <| K_left (tprovable_all_iff_exs _ _ ⨀
      tprovable_all_domT_iff hd) ⨀ h₁
  func_exists {k f} hf' := by
    obtain ⟨k, F, rfl, rfl⟩ := hL.2 _ _ hf'
    rw [← funcExistsBody_val hT'.domT rfl (hT'.funcT F) rfl]
    apply provable_qqAlls_of_forall_tprovable _ (funcExistsBody_shift hT'.domT_shift
      (hT'.funcT_shift F))
    intro w
    apply tprovable_funcExistsBody_imp hd hf F w ⨀ tprovable_subst_of_provable_qqAlls _ w _
    rw [funcExistsBody_val _ rfl _ rfl]
    exact h.func_exists hf'
  func_unique {k f} hf' := by
    obtain ⟨k, F, rfl, rfl⟩ := hL.2 _ _ hf'
    have h₁ := provable_qqAlls_of_forall_tprovable (S := S) _ (funcUniqueBody_shift
      hT'.domT_shift (hT'.funcT_shift F)) fun w ↦
        tprovable_funcUniqueBody_imp hd hf F w ⨀ tprovable_subst_of_provable_qqAlls _ w (by
          rw [funcUniqueBody_val _ rfl _ rfl]
          simpa [add_assoc, one_add_one_eq_two] using h.func_unique hf')
    rw [funcUniqueBody_val _ rfl _ rfl] at h₁
    simpa [add_assoc, one_add_one_eq_two] using h₁
  func_congr {k f} hf' := by
    obtain ⟨k, F, rfl, rfl⟩ := hL.2 _ _ hf'
    have h₁ := provable_qqAlls_of_forall_tprovable (S := S) _ (funcCongrBody_shift
      (hT'.funcT_shift F)) fun w ↦
        tprovable_funcCongrBody_imp hf F w ⨀ tprovable_subst_of_provable_qqAlls _ w (by
          rw [funcCongrBody_val _ rfl]
          simpa using h.func_congr hf')
    rw [funcCongrBody_val _ rfl] at h₁
    simpa using h₁
  preserve_eq := by
    have h₁ := provable_qqAlls_of_forall_tprovable (S := S) _ (preserveEqBody_shift
      hT'.domT_shift (hT'.relT_shift (Language.Eq.eq : L₂.Rel 2))) fun w ↦
        tprovable_preserveEqBody_imp hd hr w ⨀ tprovable_subst_of_provable_qqAlls _ w (by
          rw [preserveEqBody_val _ rfl (hT.relT (Language.Eq.eq : L₂.Rel 2)) rfl]
          simpa using h.preserve_eq)
    rw [preserveEqBody_val _ rfl (hT'.relT (Language.Eq.eq : L₂.Rel 2)) rfl] at h₁
    simpa using h₁

end congruence

end

end Congruence

section Identity

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]


section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding



open _root_.FFL.Entailment

variable {L : Language} [L.Encodable] [L.LORDefinable] [L.Eq] {S : Theory L} [S.Δ₁] [𝗘𝗤 L ⪯ S]
  {tbl : V} (h : IsTableOf (DirectTranslation.id S) tbl) (hL : L.SymbolsStandard V)

namespace IsTableOf

include h hL

omit [S.Δ₁] in
lemma id_domT : (h.isTable hL).domT = ⊤ := by
  rw [show (h.isTable hL).domT = ⌜(DirectTranslation.id S).domain.sentence⌝ from
    Semiformula.ext h.domain]
  simp [DirectTranslation.id]

omit [S.Δ₁] in
lemma id_relT {k : ℕ} (R : L.Rel k) : (h.isTable hL).relT R = Semiformula.rel R Semiterm.bvar := by
  rw [show (h.isTable hL).relT R = ⌜((DirectTranslation.id S).rel R).sentence⌝ from
    Semiformula.ext (h.rel R)]
  simp [DirectTranslation.id_rel_def]

omit [S.Δ₁] in
lemma id_funcT {k : ℕ} (F : L.Func k) : (h.isTable hL).funcT F =
    Semiformula.equal (Semiterm.bvar 0) (Semiterm.func F fun i ↦ Semiterm.bvar i.succ) := by
  rw [show (h.isTable hL).funcT F = ⌜((DirectTranslation.id S).func F).sentence⌝ from
    Semiformula.ext (h.func F)]
  simp [DirectTranslation.id_func_def]

lemma id_tprovable_domT_subst (t : Term V L) :
    S.internalize V ⊢ (h.isTable hL).domT.subst ![t] := by
  rw [h.id_domT hL, Semiformula.substs_verum]
  cl_prover

lemma id_tprovable_varEqualT_func {k : ℕ} (F : L.Func k) (u : Fin k → Term V L)
    (ih : ∀ i, S.internalize V ⊢ ∀¹ (varEqualT (h.isTable hL) (u i) 🡘
      Semiformula.equal (Semiterm.bvar 0) (u i).bShift)) :
    S.internalize V ⊢ ∀¹ (varEqualT (h.isTable hL) (Semiterm.func F u) 🡘
      Semiformula.equal (Semiterm.bvar 0) (Semiterm.func F u).bShift) := by
  have hs (j : ℕ) : Semiformula.shift^[j]
      (Semiformula.equal (Semiterm.fvar 0) (Semiterm.func F Semiterm.bvar) : Semiformula V L k) =
        Semiformula.equal (Semiterm.fvar (j : V)) (Semiterm.func F Semiterm.bvar) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, Semiformula.shift_equal, Semiterm.shift_fvar,
        Semiterm.shift_func]
      congr 2
      funext i
      simp
  have hX (j : ℕ) (s w : Fin k → Term V L) : S.internalize V ⊢
      Matrix.conj (fun i ↦ Semiformula.equal (s i) (w i)) 🡒
        (Semiformula.shift^[j] (Semiformula.equal (Semiterm.fvar 0)
          (Semiterm.func F Semiterm.bvar))).subst w 🡒
        (Semiformula.shift^[j] (Semiformula.equal (Semiterm.fvar 0)
          (Semiterm.func F Semiterm.bvar))).subst s := by
    rw [hs]
    simp only [Semiformula.substs_equal, Semiterm.substs_fvar, Semiterm.substs_func,
      Semiterm.substs_vecMap_bvar_id]
    have h₁ := tprovable_equal_func_imp S F s w
    have h₂ := tprovable_equal_symm_imp S (Semiterm.func F s) (Semiterm.func F w)
    have h₃ := tprovable_equal_trans_imp S (Semiterm.fvar (j : V)) (Semiterm.func F w)
      (Semiterm.func F s)
    cl_prover [h₁, h₂, h₃]
  have h₄ := tprovable_relativizedImp_equal_iff (T := S) (h.isTable hL).domT
    (h.id_tprovable_domT_subst hL) (fun i ↦ (u i).shift) _ hX
  have h₅ : S.internalize V ⊢ ∀¹ (funcGraph (h.isTable hL).domT
      (fun i ↦ Semiformula.equal (Semiterm.bvar 0) (u i).bShift) ((h.isTable hL).funcT F) 🡘
        Semiformula.equal (Semiterm.bvar 0) (Semiterm.func F u).bShift) := by
    apply TProof.all!
    rw [Semiformula.free_iff, Semiformula.free, Semiformula.free, shift_funcGraph,
      funcGraph_subst_fvar, (h.isTable hL).domT_shift, (h.isTable hL).funcT_shift, h.id_funcT hL]
    simp only [Semiformula.substs_equal, Semiterm.substs_fvar, Semiterm.substs_func,
      Semiterm.substs_vecMap_bvar_id, Semiformula.shift_equal, Semiterm.shift_bvar,
      Semiterm.substs_bvar, Matrix.cons_val_zero, Semiterm.substs_vecMap_bvar, Matrix.cons_val_succ,
      Semiterm.bShift_func, Semiterm.shift_func, Matrix.cons_val_fin_one] at h₄ ⊢
    convert h₄ using 4 <;> try funext i
    · simp [Semiterm.bShift_shift_comm]
    · change ((u i).bShift.shift).subst ![Semiterm.fvar 0] = (u i).shift
      rw [← Semiterm.bShift_shift_comm, Semiterm.bShift_substs_sing]
  have h₁ := funcGraph_congr (T := S) (h.isTable hL).domT
    (fun i ↦ varEqualT (h.isTable hL) (u i))
    (fun i ↦ Semiformula.equal (Semiterm.bvar 0) (u i).bShift) ((h.isTable hL).funcT F)
  have h₂ : S.internalize V ⊢ Matrix.conj fun i ↦ ∀¹ ((h.isTable hL).domT 🡒
      (varEqualT (h.isTable hL) (u i) 🡘 Semiformula.equal (Semiterm.bvar 0) (u i).bShift)) :=
    tprovable_conj S fun i ↦ tprovable_all_imp_all _ _ ⨀ ih i
  rw [varEqualT_func]
  exact tprovable_all_iff_trans (h₁ ⨀ h₂) h₅

lemma id_tprovable_varEqualT (t : Term V L) :
    S.internalize V ⊢ ∀¹ (varEqualT (h.isTable hL) t 🡘
      Semiformula.equal (Semiterm.bvar 0) t.bShift) := by
  have hE (t : Term V L) : (∀¹ (varEqualT (h.isTable hL) t 🡘
      Semiformula.equal (Semiterm.bvar 0) t.bShift)).val = ^∀ iff L (varEqual L L tbl t.val)
        (^rel 2 (Encodable.encode (Language.Eq.eq : L.Rel 2) : V) ?[^#0, t.val]) := by
    simp [Semiformula.equal, termBShift_zero t.isSemiterm]
    rfl
  have hP : 𝚺ᴬ₁-Predicate fun t : V ↦ Provable S (^∀ iff L (varEqual L L tbl t)
      (^rel 2 (Encodable.encode (Language.Eq.eq : L.Rel 2) : V) ?[^#0, t])) := by
    definability
  have key := IsSemiterm.sigma1_induction hP (n := 0) (fun z hz ↦ by simp at hz) ?_ ?_ t.val
    t.isSemiterm
  · rw [tprovable_iff_provable, hE]
    exact key
  · intro x
    have h₁ : S.internalize V ⊢ ∀¹ (varEqualT (h.isTable hL) (Semiterm.fvar x) 🡘
        Semiformula.equal (Semiterm.bvar 0) (Semiterm.fvar x : Term V L).bShift) := by
      rw [varEqualT_fvar, Semiterm.bShift_fvar]
      apply TProof.all!
      rw [Semiformula.free_iff]
      cl_prover
    rwa [tprovable_iff_provable, hE] at h₁
  · intro k f v hf hv ih
    obtain ⟨k, F, u, rfl, rfl, rfl⟩ := exists_func_termVec hL (IsSemiterm.func.mpr ⟨hf, hv⟩)
    have ih' (i : Fin k) : S.internalize V ⊢ ∀¹ (varEqualT (h.isTable hL) (u i) 🡘
        Semiformula.equal (Semiterm.bvar 0) (u i).bShift) := by
      rw [tprovable_iff_provable, hE]
      simpa using ih ((i : ℕ) : V) (by simp)
    have h₁ := h.id_tprovable_varEqualT_func hL F u ih'
    rwa [tprovable_iff_provable, hE, Semiterm.func_val] at h₁

lemma id_tprovable_rel_iff {k : ℕ} (R : L.Rel k) (u : Fin k → Term V L) :
    S.internalize V ⊢ Semiformula.rel R u 🡘 relativizedImp (h.isTable hL).domT
      (fun i ↦ varEqualT (h.isTable hL) (u i))
      (((h.isTable hL).relT R).subst fun i ↦ Semiterm.bvar (i.addCast 0)) := by
  have hX (j : ℕ) (s w : Fin k → Term V L) : S.internalize V ⊢
      Matrix.conj (fun i ↦ Semiformula.equal (s i) (w i)) 🡒
        (Semiformula.shift^[j] (Semiformula.rel R Semiterm.bvar)).subst w 🡒
          (Semiformula.shift^[j] (Semiformula.rel R Semiterm.bvar)).subst s := by
    have h₀ : (Semiformula.rel R Semiterm.bvar : Semiformula V L k).shift =
        Semiformula.rel R Semiterm.bvar := by
      rw [Semiformula.shift_rel]
      congr 1
      funext i
      simp
    rw [Function.iterate_fixed h₀ j]
    have h₁ := tprovable_rel_congr_imp S R w s
    have h₂ := matrixConj_imp_matrixConj (𝓢 := S.internalize V) (φ := ⊤)
      (v := fun i ↦ Semiformula.equal (s i) (w i)) (u := fun i ↦ Semiformula.equal (w i) (s i))
      fun i ↦ by
        have := tprovable_equal_symm_imp S (s i) (w i)
        cl_prover [this]
    rw [Semiformula.substs_rel, Semiformula.substs_rel, Semiterm.substs_vecMap_bvar_id,
      Semiterm.substs_vecMap_bvar_id]
    cl_prover [h₁, h₂]
  have h₁ := relativizedImp_congr (T := S) (h.isTable hL).domT
    (fun i ↦ varEqualT (h.isTable hL) (u i))
    (fun i ↦ Semiformula.equal (Semiterm.bvar 0) (u i).bShift)
    (((h.isTable hL).relT R).subst fun i ↦ Semiterm.bvar (i.addCast 0))
  have h₂ : S.internalize V ⊢ Matrix.conj fun i ↦ ∀¹ ((h.isTable hL).domT 🡒
      (varEqualT (h.isTable hL) (u i) 🡘 Semiformula.equal (Semiterm.bvar 0) (u i).bShift)) :=
    tprovable_conj S fun i ↦ tprovable_all_imp_all _ _ ⨀ h.id_tprovable_varEqualT hL (u i)
  have h₃ := tprovable_relativizedImp_equal_iff (T := S) (h.isTable hL).domT
    (h.id_tprovable_domT_subst hL) u _ hX
  rw [h.id_relT hL] at h₁ ⊢
  simp only [Semiformula.substs_rel, Semiterm.substs_vecMap_bvar_id] at h₁ h₃ ⊢
  cl_prover [h₁, h₂, h₃]

lemma id_provable_iff_translate_rel {k r v : V} (hR : L.IsRel k r) (hv : IsTermVec L k v) :
    Provable S (iff L (^rel k r v) (translate L L tbl (^rel k r v))) := by
  obtain ⟨k, R, rfl, rfl⟩ := hL.1 _ _ hR
  obtain ⟨u, rfl⟩ := exists_termVec hv
  have h₁ := h.id_tprovable_rel_iff hL R u
  rw [tprovable_iff_provable, Semiformula.val_iff, ← translate_rel_typed] at h₁
  rwa [Semiformula.rel_val] at h₁

/-- Along a table of the identity translation, every formula code is provably equivalent to its
translation. -/
theorem id_provable_iff_translate {p : V} (hp : IsFormula L p) :
    Provable S (iff L p (translate L L tbl p)) := by
  have hT := h.isTable hL
  have hd : Provable S (^∀ tbl.[0]) := by
    have h₁ : S.internalize V ⊢ ∀¹ hT.domT := by
      rw [h.id_domT hL]
      exact TProof.all! (by simp [Semiformula.free])
    exact tprovable_iff_provable.mp h₁
  apply IsFormula.sigma1_structural_induction (by definability) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hp
  · intro k r v hR hv
    exact h.id_provable_iff_translate_rel hL hR hv
  · intro k r v hR hv
    have h₁ := h.id_provable_iff_translate_rel hL hR hv
    have h₂ : IsFormula L (^rel k r v) := IsSemiformula.rel.mpr ⟨hR, hv⟩
    rw [translate_nrel hR hv.isUTerm, ← translate_rel hR hv.isUTerm, ← neg_rel hR hv.isUTerm]
    exact provable_iff_neg h₂ (IsSemiformula.translate hT h₂) h₁
  · have h₁ : S.internalize V ⊢ (⊤ : Formula V L) 🡘 ⊤ := by cl_prover
    simpa only [translate_verum, tprovable_iff_provable, Semiformula.val_iff,
      Semiformula.val_verum] using h₁
  · have h₁ : S.internalize V ⊢ (⊥ : Formula V L) 🡘 ⊥ := by cl_prover
    simpa only [translate_falsum, tprovable_iff_provable, Semiformula.val_iff,
      Semiformula.val_falsum] using h₁
  · intro p q hp hq ihp ihq
    rw [translate_and hp.isUFormula hq.isUFormula]
    exact provable_iff_and hp (IsSemiformula.translate hT hp) hq (IsSemiformula.translate hT hq)
      ihp ihq
  · intro p q hp hq ihp ihq
    rw [translate_or hp.isUFormula hq.isUFormula]
    exact provable_iff_or hp (IsSemiformula.translate hT hp) hq (IsSemiformula.translate hT hq)
      ihp ihq
  · intro p hp ih
    rw [translate_free hT hp] at ih
    rw [translate_all hp.isUFormula, domainAt_zero hT]
    exact provable_all_iff_all_of_domain hT.domain.isSemiformula hd hp
      (IsSemiformula.translate hT hp) ih
  · intro p hp ih
    rw [translate_free hT hp] at ih
    rw [translate_exs hp.isUFormula, domainAt_zero hT]
    exact provable_exs_iff_exs_of_domain hT.domain.isSemiformula hd hp
      (IsSemiformula.translate hT hp) ih

/-- Along a table of the identity translation, the translation of a provable formula code is
provable. -/
theorem id_provable_translate {p : V} (hpr : Provable S p) : Provable S (translate L L tbl p) := by
  have hp : IsFormula L p := (IsFormulaSet.insert_iff.mp hpr.toDerivable.isFormulaSet).1
  have hq : IsFormula L (translate L L tbl p) := IsSemiformula.translate (h.isTable hL) hp
  have h₁ := (provable_iff_iff_tprovable hp hq).mp (h.id_provable_iff_translate hL hp)
  have h₂ : S.internalize V ⊢ (⟨p, hp⟩ : Formula V L) := tprovable_iff_provable.mpr hpr
  exact tprovable_iff_provable.mp (K_left h₁ ⨀ h₂)

end IsTableOf

end

end Identity

section CaseSplit

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]


section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding



open _root_.FFL.Entailment

section caseCode

variable (L : Language) [L.Encodable] [L.LORDefinable]

/-- The code of `(σ ∧ p) ∨ (¬σ ∧ q)`. -/
noncomputable def caseCode (s p q : V) : V := (s ^⋏ p) ^⋎ (neg L s ^⋏ q)

/-- The `𝚺ᴬ₁` graph of `caseCode`, with argument order `(y, s, p, q)`. -/
noncomputable def caseCodeGraph : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “y s p q. ∃ n, !(negGraph L) n s ∧ ∃ a, !qqAndDef a s p ∧ ∃ b, !qqAndDef b n q ∧
    !qqOrDef y a b”

noncomputable def caseVec.blueprint : PR.Blueprint 3 where
  zero := .mkSigma “y s u v. y = 0”
  succ := .mkSigma
    “y ih k s u v. ∃ a, !nthDef a u k ∧ ∃ b, !nthDef b v k ∧ ∃ c, !(caseCodeGraph L) c s a b ∧
      !concatDef y ih c”

variable {L}

instance caseCode.defined : 𝚺ᴬ₁-Function₃[V] caseCode L via caseCodeGraph L :=
  .mk fun v ↦ by simp [caseCodeGraph, caseCode]

variable (L)

noncomputable def caseVec.construction : PR.Construction V (caseVec.blueprint L) where
  zero := fun _ ↦ 0
  succ := fun x k ih ↦ concat ih (caseCode L (x 0) (x 1).[k] (x 2).[k])
  zero_defined := .mk fun v ↦ by simp [blueprint]
  succ_defined := .mk fun v ↦ by simp [blueprint]

/-- `caseVec L s u v k` is the vector of length `k` whose `j`-th entry is
`caseCode L s u.[j] v.[j]`. -/
noncomputable def caseVec (s u v k : V) : V := (caseVec.construction L).result ![s, u, v] k

/-- The table whose entries are `(σ ∧ e₁) ∨ (¬σ ∧ e₂)` for the entries `e₁` of `tbl₁` and `e₂` of
`tbl₂`. -/
noncomputable def caseTable (s tbl₁ tbl₂ : V) : V :=
  ?[caseCode L s tbl₁.[0] tbl₂.[0], caseVec L s tbl₁.[1] tbl₂.[1] (len tbl₁.[1]),
    caseVec L s tbl₁.[2] tbl₂.[2] (len tbl₁.[2])]

/-- The `𝚺ᴬ₁` graph of `caseVec`, with argument order `(y, s, u, v, k)`. -/
noncomputable def caseVecGraph : 𝚺ᴬ₁.Semisentence 5 :=
  (caseVec.blueprint L).resultDef |>.rew (Rew.subst ![#0, #4, #1, #2, #3])

variable {L}

instance caseCode.definable : 𝚺ᴬ₁-Function₃[V] caseCode L := caseCode.defined.to_definable

instance caseVec.defined : 𝚺ᴬ₁-Function₄[V] caseVec L via caseVecGraph L := .mk fun v ↦ by
  simp [(caseVec.construction L).result_defined_iff, caseVecGraph]; rfl

instance caseVec.definable : 𝚺ᴬ₁-Function₄[V] caseVec L := caseVec.defined.to_definable

@[simp]
lemma caseVec_zero (s u v : V) : caseVec L s u v 0 = 0 := by
  simp [caseVec, caseVec.construction]

@[simp]
lemma caseVec_succ (s u v k : V) :
    caseVec L s u v (k + 1) = concat (caseVec L s u v k) (caseCode L s u.[k] v.[k]) := by
  simp [caseVec, caseVec.construction]

@[simp]
lemma len_caseVec (s u v k : V) : len (caseVec L s u v k) = k := by
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ k ih => simp [ih]

lemma nth_caseVec (s u v k : V) :
    ∀ j < k, (caseVec L s u v k).[j] = caseCode L s u.[j] v.[j] := by
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ k ih =>
    intro j hj
    rcases (lt_succ_iff_le.mp hj).lt_or_eq with hlt | rfl
    · rw [caseVec_succ, concat_nth_lt _ _ (by simpa using hlt)]
      exact ih j hlt
    · rw [caseVec_succ, concat_nth_len' _ _ (by simp)]

lemma tableDomain_caseTable (s tbl₁ tbl₂ : V) :
    tableDomain (caseTable L s tbl₁ tbl₂) = caseCode L s (tableDomain tbl₁) (tableDomain tbl₂) := by
  simp [caseTable, tableDomain]

lemma tableRel_caseTable {s tbl₁ tbl₂ k r : V} (h : ⟪k, r⟫ < len tbl₁.[1]) :
    tableRel (caseTable L s tbl₁ tbl₂) k r =
      caseCode L s (tableRel tbl₁ k r) (tableRel tbl₂ k r) := by
  simp [caseTable, tableRel, nth_caseVec _ _ _ _ _ h]

lemma tableFunc_caseTable {s tbl₁ tbl₂ k f : V} (h : ⟪k, f⟫ < len tbl₁.[2]) :
    tableFunc (caseTable L s tbl₁ tbl₂) k f =
      caseCode L s (tableFunc tbl₁ k f) (tableFunc tbl₂ k f) := by
  simp [caseTable, tableFunc, nth_caseVec _ _ _ _ _ h]

end caseCode

section sentence

variable (φ : ArithmeticSentence) {L₂ : Language} [L₂.Encodable] [L₂.LORDefinable] {tbl₁ tbl₂ : V}

lemma _root_.FFL.FirstOrder.Language.IsSemisentence.caseCode {n p q : V}
    (hp : (ℒₒᵣ).IsSemisentence n p) (hq : (ℒₒᵣ).IsSemisentence n q) :
    (ℒₒᵣ).IsSemisentence n (caseCode ℒₒᵣ ⌜φ⌝ p q) := by
  have hφ : IsSemiformula ℒₒᵣ 0 (⌜φ⌝ : V) := Sentence.quote_isSemiformula₀ φ
  have hp' := hp.isSemiformula
  have hq' := hq.isSemiformula
  apply Language.IsSemisentence.of_shift_eq
    (by simp [Bootstrapping.caseCode, hφ.weaken (by simp), hp', hq'])
  simp [Bootstrapping.caseCode, hp'.isUFormula, hq'.isUFormula, hφ.isUFormula, shift_neg hφ,
    hp.shift_eq, hq.shift_eq]

/-- The case-split table of two tables is a table. -/
lemma IsTable.caseTable (hT₁ : IsTable ℒₒᵣ L₂ tbl₁) (hT₂ : IsTable ℒₒᵣ L₂ tbl₂) :
    IsTable ℒₒᵣ L₂ (caseTable ℒₒᵣ ⌜φ⌝ tbl₁ tbl₂) where
  domain := by
    rw [tableDomain_caseTable]
    exact .caseCode φ hT₁.domain hT₂.domain
  rel h := by
    rw [tableRel_caseTable (hT₁.lt_len_rel h)]
    exact .caseCode φ (hT₁.rel h) (hT₂.rel h)
  func h := by
    rw [tableFunc_caseTable (hT₁.lt_len_func h)]
    exact .caseCode φ (hT₁.func h) (hT₂.func h)

section

variable (hT₁ : IsTable ℒₒᵣ L₂ tbl₁) (hT₂ : IsTable ℒₒᵣ L₂ tbl₂)

lemma IsTable.caseTable_domT_val :
    (hT₁.caseTable φ hT₂).domT.val = caseCode ℒₒᵣ ⌜φ⌝ hT₁.domT.val hT₂.domT.val := by
  simp only [IsTable.domT_val, tableDomain_caseTable]

lemma IsTable.caseTable_relT_val {k : ℕ} (R : L₂.Rel k) :
    ((hT₁.caseTable φ hT₂).relT R).val = caseCode ℒₒᵣ ⌜φ⌝ (hT₁.relT R).val (hT₂.relT R).val := by
  simp only [IsTable.relT_val, tableRel_caseTable (hT₁.lt_len_rel (codeIn_rel_quote R))]

lemma IsTable.caseTable_funcT_val {k : ℕ} (F : L₂.Func k) :
    ((hT₁.caseTable φ hT₂).funcT F).val =
      caseCode ℒₒᵣ ⌜φ⌝ (hT₁.funcT F).val (hT₂.funcT F).val := by
  simp only [IsTable.funcT_val, tableFunc_caseTable (hT₁.lt_len_func (codeIn_func_quote F))]

end

lemma subst_eq_of_val_eq_caseCode {n : ℕ} {e e₁ e₂ : Semiformula V ℒₒᵣ n}
    (h : e.val = caseCode ℒₒᵣ ⌜φ⌝ e₁.val e₂.val) (w : SemitermVec V ℒₒᵣ n 0) :
    e.subst w = ((⌜φ⌝ : Formula V ℒₒᵣ) ⋏ e₁.subst w) ⋎ (∼⌜φ⌝ ⋏ e₂.subst w) := by
  have hφ : IsSemiformula ℒₒᵣ 0 (⌜φ⌝ : V) := Sentence.quote_isSemiformula₀ φ
  have hw : IsUTermVec ℒₒᵣ (n : V) w.val := w.isSemitermVec.isUTerm
  have h₁ : subst ℒₒᵣ w.val (⌜φ⌝ : V) = ⌜φ⌝ :=
    subst_eq_self_of_le hφ hw (by simp) (by simp)
  ext
  rw [Semiformula.val_substs, h]
  simp [Bootstrapping.caseCode, Semiformula.val_substs, e₁.isSemiformula.isUFormula,
    e₂.isSemiformula.isUFormula, ← Sentence.quote_eq, h₁,
    substs_neg (hφ.weaken (by simp : (0 : V) ≤ n)) w.isSemitermVec]

end sentence

end

end CaseSplit

section InterpretableIn

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]


section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding



/-! ## Graphs of the codes of the conditions on a table -/

section graphs

variable (L : Language) [L.Encodable] [L.LORDefinable] [L.Eq]

/-- The `𝚺ᴬ₁` graph of `funcExistsCode`, with argument order `(y, tbl, k, f)`. -/
noncomputable def funcExistsCodeGraph : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “y tbl k f. ∃ dv, !(domainVecGraph L) dv tbl 0 k ∧ ∃ c, !qqConjGraph c dv ∧
    ∃ d, !(domainAtGraph L) d tbl 0 ∧ ∃ g, !tableFuncGraph g tbl k f ∧ ∃ b, !qqBvarDef b 0 ∧
    ∃ bs, !bvarVecDef bs 1 k ∧ ∃ w, !adjoinDef w b bs ∧ ∃ sg, !(substsGraph L) sg w g ∧
    ∃ a, !qqAndDef a d sg ∧ ∃ e, !qqExsDef e a ∧ !(impGraph L) y c e”

/-- The `𝚺ᴬ₁` graph of `funcUniqueCode`, with argument order `(y, tbl, k, f)`. -/
noncomputable def funcUniqueCodeGraph : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “y tbl k f. ∃ dv, !(domainVecGraph L) dv tbl 2 k ∧ ∃ c, !qqConjGraph c dv ∧
    ∃ d₀, !(domainAtGraph L) d₀ tbl 0 ∧ ∃ d₁, !(domainAtGraph L) d₁ tbl 1 ∧
    ∃ g, !tableFuncGraph g tbl k f ∧ ∃ b₀, !qqBvarDef b₀ 0 ∧ ∃ b₁, !qqBvarDef b₁ 1 ∧
    ∃ bs, !bvarVecDef bs 2 k ∧ ∃ w₀, !adjoinDef w₀ b₀ bs ∧ ∃ w₁, !adjoinDef w₁ b₁ bs ∧
    ∃ s₀, !(substsGraph L) s₀ w₀ g ∧ ∃ s₁, !(substsGraph L) s₁ w₁ g ∧
    ∃ a₃, !qqAndDef a₃ s₀ s₁ ∧ ∃ a₂, !qqAndDef a₂ d₁ a₃ ∧ ∃ a₁, !qqAndDef a₁ d₀ a₂ ∧
    ∃ a₀, !qqAndDef a₀ c a₁ ∧ ∃ e, !mkVec₂Def e b₀ b₁ ∧
    ∃ r, !qqRelDef r 2 ↑(Encodable.encode (Language.Eq.eq : L.Rel 2)) e ∧ !(impGraph L) y a₀ r”

/-- The `𝚺ᴬ₁` graph of `funcCongrCode`, with argument order `(y, tbl, k, f)`. -/
noncomputable def funcCongrCodeGraph : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “y tbl k f. ∃ ev, !(equationVecGraph L) ev 0 (k + 1) (k + 1) ∧ ∃ c, !qqConjGraph c ev ∧
    ∃ g, !tableFuncGraph g tbl k f ∧ ∃ bs₀, !bvarVecDef bs₀ 0 (k + 1) ∧
    ∃ bs₁, !bvarVecDef bs₁ (k + 1) (k + 1) ∧ ∃ s₀, !(substsGraph L) s₀ bs₀ g ∧
    ∃ s₁, !(substsGraph L) s₁ bs₁ g ∧ ∃ i, !(impGraph L) i s₀ s₁ ∧ !(impGraph L) y c i”

variable {L}

instance funcExistsCode.defined :
    𝚺ᴬ₁-Function₃[V] funcExistsCode L via funcExistsCodeGraph L :=
  .mk fun v ↦ by simp [funcExistsCodeGraph, funcExistsCode]

instance funcUniqueCode.defined :
    𝚺ᴬ₁-Function₃[V] funcUniqueCode L via funcUniqueCodeGraph L :=
  .mk fun v ↦ by simp [funcUniqueCodeGraph, funcUniqueCode, numeral_eq_natCast]

instance funcCongrCode.defined :
    𝚺ᴬ₁-Function₃[V] funcCongrCode L via funcCongrCodeGraph L :=
  .mk fun v ↦ by simp [funcCongrCodeGraph, funcCongrCode]

variable (L₁ L₂ : Language) [L₁.Encodable] [L₁.LORDefinable] [L₁.Eq]
  [L₂.Encodable] [L₂.LORDefinable] [L₂.Eq]

/-- The `𝚺ᴬ₁` graph of `preserveEqCode`, with argument order `(y, tbl)`. -/
noncomputable def preserveEqCodeGraph : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “y tbl. ∃ d₁, !(domainAtGraph L₁) d₁ tbl 1 ∧ ∃ d₀, !(domainAtGraph L₁) d₀ tbl 0 ∧
    ∃ b₁, !qqBvarDef b₁ 1 ∧ ∃ b₀, !qqBvarDef b₀ 0 ∧ ∃ w, !mkVec₂Def w b₁ b₀ ∧
    ∃ r, !tableRelGraph r tbl 2 ↑(Encodable.encode (Language.Eq.eq : L₂.Rel 2)) ∧
    ∃ s, !(substsGraph L₁) s w r ∧
    ∃ e, !qqRelDef e 2 ↑(Encodable.encode (Language.Eq.eq : L₁.Rel 2)) w ∧
    ∃ i, !(iffGraph L₁) i s e ∧ ∃ j, !(impGraph L₁) j d₀ i ∧ !(impGraph L₁) y d₁ j”

variable {L₁ L₂}

instance preserveEqCode.defined :
    𝚺ᴬ₁-Function₁[V] preserveEqCode L₁ L₂ via preserveEqCodeGraph L₁ L₂ :=
  .mk fun v ↦ by simp [preserveEqCodeGraph, preserveEqCode, numeral_eq_natCast]

end graphs

/-! ## Interpretability in a model -/

section interpretable

variable {L₁ L₂ : Language} [L₁.Encodable] [L₁.LORDefinable] [L₁.Eq]
  [L₂.Encodable] [L₂.LORDefinable] [L₂.Eq]

/-- `tbl` is a table of a translation of `L₂` in `S` along which every axiom of `U` in `V`
translates to a formula provable in `S`.
- [Vis90, §5.5] -/
structure IsInterpretationTable (S : Theory L₁) [S.Δ₁] (U : Theory L₂) [U.Δ₁] (tbl : V) : Prop
    extends IsTranslationTable L₂ S tbl where
  translate_axiom {p : V} :
    p ∈ U.Δ₁Class → IsFormula L₂ p → Provable S (translate L₁ L₂ tbl p)

variable (V) in
/-- `U` is interpretable in `S` in the model `V`: some table interprets `U` in `S`.
- [Vis90, §5.5] -/
def Interpretable (S : Theory L₁) [S.Δ₁] (U : Theory L₂) [U.Δ₁] : Prop :=
  ∃ tbl : V, IsInterpretationTable S U tbl

/-- If `U` is interpretable in `S` and `S` is consistent in `V`, so is `U`. -/
theorem Interpretable.consistent {S : Theory L₁} [S.Δ₁] [𝗘𝗤 _ ⪯ S] {U : Theory L₂} [U.Δ₁]
    (hS : ∀ p ∈ S.Δ₁Class (V := V), L₁.IsSentence p) (hL₂ : L₂.SymbolsStandard V)
    (h : Interpretable V S U) (hcon : S.Consistent V) : U.Consistent V := by
  obtain ⟨tbl, h⟩ := h
  exact consistent_of_translate hS h.toIsTranslationTable hL₂
    (fun _ hp hf ↦ h.translate_axiom hp hf) hcon

end interpretable

section provableIff

open _root_.FFL.Entailment

variable {L₁ L₂ : Language} [L₁.Encodable] [L₁.LORDefinable] [L₁.Eq]
  [L₂.Encodable] [L₂.LORDefinable] [L₂.Eq] {S : Theory L₁} [S.Δ₁] {U : Theory L₂} [U.Δ₁]
  {tbl tbl' : V}
  {hT : IsTable L₁ L₂ tbl} {hT' : IsTable L₁ L₂ tbl'}
  (hd : ∀ u : Term V L₁, S.internalize V ⊢ hT.domT.subst ![u] 🡘 hT'.domT.subst ![u])
  (hr : ∀ {k : ℕ} (R : L₂.Rel k) (w : Fin k → Term V L₁),
    S.internalize V ⊢ (hT.relT R).subst w 🡘 (hT'.relT R).subst w)
  (hf : ∀ {k : ℕ} (F : L₂.Func k) (w : Fin (k + 1) → Term V L₁),
    S.internalize V ⊢ (hT.funcT F).subst w 🡘 (hT'.funcT F).subst w)

include hd hr hf in
/-- A table whose entries are provably equivalent in `S` to those of a table interpreting `U` in
`S` interprets `U` in `S`. -/
theorem IsInterpretationTable.of_provable_iff (h : IsInterpretationTable S U tbl)
    (hL : L₂.SymbolsStandard V) : IsInterpretationTable S U tbl' where
  toIsTranslationTable := h.toIsTranslationTable.of_provable_iff hd hr hf hL
  translate_axiom {p} hp hp' := by
    have hq := IsSemiformula.translate hT hp'
    have h₁ := (provable_iff_iff_tprovable hq (IsSemiformula.translate hT' hp')).mp
      (provable_iff_translate_of_equiv hd hr hf hL hp')
    have h₂ : S.internalize V ⊢ (⟨_, hq⟩ : Formula V L₁) :=
      tprovable_iff_provable.mpr (h.translate_axiom hp hp')
    exact tprovable_iff_provable.mp (K_left h₁ ⨀ h₂)

lemma IsInterpretationTable.of_subset {S' : Theory L₁} [S'.Δ₁] (h : IsInterpretationTable S U tbl)
    (hS : S.Δ₁Class (V := V) ⊆ S'.Δ₁Class) : IsInterpretationTable S' U tbl where
  toIsTable := h.toIsTable
  exs_domain := Derivable.of_ss hS h.exs_domain
  func_exists hf := Derivable.of_ss hS (h.func_exists hf)
  func_unique hf := Derivable.of_ss hS (h.func_unique hf)
  func_congr hf := Derivable.of_ss hS (h.func_congr hf)
  preserve_eq := Derivable.of_ss hS h.preserve_eq
  translate_axiom hp hp' := Derivable.of_ss hS (h.translate_axiom hp hp')

end provableIff

section caseSplit

variable (φ : ArithmeticSentence) {L₂ : Language} [L₂.Encodable] [L₂.LORDefinable] [L₂.Eq]
  {tbl₁ tbl₂ : V}
  {S : ArithmeticTheory} [S.Δ₁] {U : Theory L₂} [U.Δ₁]

/-- Along a table `tbl₁` interpreting `U` in `S`, the case-split table of `tbl₁` and `tbl₂` by a
sentence `φ` provable in `S` interprets `U` in `S`. -/
lemma IsInterpretationTable.caseTable_left (h₁ : IsInterpretationTable S U tbl₁)
    (hT₂ : IsTable ℒₒᵣ L₂ tbl₂) (hφ : S.internalize V ⊢ ⌜φ⌝) (hL : L₂.SymbolsStandard V) :
    IsInterpretationTable S U (caseTable ℒₒᵣ ⌜φ⌝ tbl₁ tbl₂) := by
  have hT := h₁.toIsTable.caseTable φ hT₂
  have hd (u : Term V ℒₒᵣ) : S.internalize V ⊢ h₁.domT.subst ![u] 🡘 hT.domT.subst ![u] := by
    rw [subst_eq_of_val_eq_caseCode φ (h₁.toIsTable.caseTable_domT_val φ hT₂)]
    cl_prover [hφ]
  have hr {k : ℕ} (R : L₂.Rel k) (w : Fin k → Term V ℒₒᵣ) :
      S.internalize V ⊢ (h₁.relT R).subst w 🡘 (hT.relT R).subst w := by
    rw [subst_eq_of_val_eq_caseCode φ (h₁.toIsTable.caseTable_relT_val φ hT₂ R)]
    cl_prover [hφ]
  have hf {k : ℕ} (F : L₂.Func k) (w : Fin (k + 1) → Term V ℒₒᵣ) :
      S.internalize V ⊢ (h₁.funcT F).subst w 🡘 (hT.funcT F).subst w := by
    rw [subst_eq_of_val_eq_caseCode φ (h₁.toIsTable.caseTable_funcT_val φ hT₂ F)]
    cl_prover [hφ]
  exact h₁.of_provable_iff hd hr hf hL

/-- Along a table `tbl₂` interpreting `U` in `S`, the case-split table of `tbl₁` and `tbl₂` by a
sentence `φ` refutable in `S` interprets `U` in `S`. -/
lemma IsInterpretationTable.caseTable_right (h₂ : IsInterpretationTable S U tbl₂)
    (hT₁ : IsTable ℒₒᵣ L₂ tbl₁) (hφ : S.internalize V ⊢ ∼⌜φ⌝) (hL : L₂.SymbolsStandard V) :
    IsInterpretationTable S U (caseTable ℒₒᵣ ⌜φ⌝ tbl₁ tbl₂) := by
  have hT := hT₁.caseTable φ h₂.toIsTable
  have hd (u : Term V ℒₒᵣ) : S.internalize V ⊢ h₂.domT.subst ![u] 🡘 hT.domT.subst ![u] := by
    rw [subst_eq_of_val_eq_caseCode φ (hT₁.caseTable_domT_val φ h₂.toIsTable)]
    cl_prover [hφ]
  have hr {k : ℕ} (R : L₂.Rel k) (w : Fin k → Term V ℒₒᵣ) :
      S.internalize V ⊢ (h₂.relT R).subst w 🡘 (hT.relT R).subst w := by
    rw [subst_eq_of_val_eq_caseCode φ (hT₁.caseTable_relT_val φ h₂.toIsTable R)]
    cl_prover [hφ]
  have hf {k : ℕ} (F : L₂.Func k) (w : Fin (k + 1) → Term V ℒₒᵣ) :
      S.internalize V ⊢ (h₂.funcT F).subst w 🡘 (hT.funcT F).subst w := by
    rw [subst_eq_of_val_eq_caseCode φ (hT₁.caseTable_funcT_val φ h₂.toIsTable F)]
    cl_prover [hφ]
  exact h₂.of_provable_iff hd hr hf hL

end caseSplit

/-- Every theory of arithmetic has, in every model of `𝗜𝚺₁`, a table of a
translation of arithmetic along which every provable formula translates to a provable formula.
- [Vis90, §5.5] -/
theorem exists_isTranslationTable_provable_translate (V : Type*) [ORingStructure V]
    [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (S : ArithmeticTheory) [S.Δ₁] [𝗘𝗤 ℒₒᵣ ⪯ S] :
    ∃ tbl : V, IsTranslationTable ℒₒᵣ S tbl ∧
      ∀ p : V, Provable S p → Provable S (translate ℒₒᵣ ℒₒᵣ tbl p) := by
  have h := isTableOf_arithmeticTable (V := V) (DirectTranslation.id S)
  use arithmeticTable (DirectTranslation.id S)
  and_intros
  · exact h.isTranslationTable Language.SymbolsStandard.oRing
  · intro p hp
    exact h.id_provable_translate Language.SymbolsStandard.oRing hp

open _root_.FFL.Entailment in
/-- Interpretability is transitive.
- [Vis90, §6.1] -/
theorem Interpretable.trans {S U W : ArithmeticTheory} [S.Δ₁] [U.Δ₁] [W.Δ₁] [𝗘𝗤 ℒₒᵣ ⪯ S]
    (hS : ∀ p ∈ S.Δ₁Class (V := V), (ℒₒᵣ).IsSentence p)
    (hW : ∀ p ∈ W.Δ₁Class (V := V), (ℒₒᵣ).IsSentence p)
    (h₁ : Interpretable V S U) (h₂ : Interpretable V U W) : Interpretable V S W := by
  obtain ⟨tbl₁, h₁⟩ := h₁
  obtain ⟨tbl₂, h₂⟩ := h₂
  have hL := Language.SymbolsStandard.oRing (V := V)
  have hsound : ∀ φ : V, (ℒₒᵣ).IsSentence φ → Provable U φ →
      Provable S (translate ℒₒᵣ ℒₒᵣ tbl₁ φ) := fun φ hφ hpr ↦
    provable_translate hS h₁.toIsTranslationTable hL (fun _ hp hf ↦ h₁.translate_axiom hp hf) hφ hpr
  have hc := h₁.toIsTable.compTable h₂.toIsTable
  use compTable ℒₒᵣ ℒₒᵣ tbl₁ tbl₂
  exact { toIsTranslationTable := h₁.toIsTranslationTable.compTable h₂.toIsTranslationTable hsound
          translate_axiom := fun {p} hp hp' ↦ by
            have hps := hW p hp
            have h₃ := hsound _ (h₂.toIsTable.isSemisentence_translate hps)
              (h₂.translate_axiom hp hp')
            have ha := IsSemiformula.translate hc hp'
            have hb := IsSemiformula.translate h₁.toIsTable
              (IsSemiformula.translate h₂.toIsTable hp')
            have h₄ := (provable_iff_iff_tprovable ha hb).mp
              (provable_comp_translate_iff h₁.toIsTranslationTable h₂.toIsTable hc hS hL hps)
            have h₅ : S.internalize V ⊢ (⟨_, hb⟩ : Formula V ℒₒᵣ) := tprovable_iff_provable.mpr h₃
            exact tprovable_iff_provable.mp (K_right h₄ ⨀ h₅) }

/-- If `W` is interpretable both in `T + φ` and in `T + ψ`, it is interpretable in
`T + (φ ∨ ψ)`.
- [Vis90, §6.1] -/
theorem Interpretable.union_or {T W : ArithmeticTheory} [T.Δ₁] [W.Δ₁] {φ ψ : ArithmeticSentence}
    (h₁ : Interpretable V (T ∪ {φ}) W) (h₂ : Interpretable V (T ∪ {ψ}) W) :
    Interpretable V (T ∪ {φ ⋎ ψ}) W := by
  obtain ⟨tbl₁, h₁⟩ := h₁
  obtain ⟨tbl₂, h₂⟩ := h₂
  have hL := Language.SymbolsStandard.oRing (V := V)
  have hφ : (T ∪ {ψ} ∪ {∼φ}).internalize V ⊢ ∼⌜φ⌝ := by
    have h₃ : (T ∪ {ψ} ∪ {∼φ}).internalize V ⊢ (⌜∼φ⌝ : Formula V ℒₒᵣ) :=
      tprovable_union_singleton _
    rwa [show (⌜∼φ⌝ : Formula V ℒₒᵣ) = ∼⌜φ⌝ by ext; simp [← Sentence.quote_eq]] at h₃
  have c₁ := h₁.caseTable_left φ h₂.toIsTable (tprovable_union_singleton φ) hL
  have c₂ := (h₂.of_subset (S' := T ∪ {ψ} ∪ {∼φ}) (by intro p hp; simp [hp])).caseTable_right φ
    h₁.toIsTable hφ hL
  use caseTable ℒₒᵣ ⌜φ⌝ tbl₁ tbl₂
  exact { toIsTable := c₁.toIsTable
          exs_domain := provable_union_or c₁.exs_domain c₂.exs_domain
          func_exists hf := provable_union_or (c₁.func_exists hf) (c₂.func_exists hf)
          func_unique hf := provable_union_or (c₁.func_unique hf) (c₂.func_unique hf)
          func_congr hf := provable_union_or (c₁.func_congr hf) (c₂.func_congr hf)
          preserve_eq := provable_union_or c₁.preserve_eq c₂.preserve_eq
          translate_axiom hp hp' :=
            provable_union_or (c₁.translate_axiom hp hp') (c₂.translate_axiom hp hp') }


/-! ## The sentence of interpretability -/

section sentence

variable (L₁ L₂ : Language) [L₁.Encodable] [L₁.LORDefinable] [L₁.Eq]
  [L₂.Encodable] [L₂.LORDefinable] [L₂.Eq]

/-- The formula defining `IsTable L₁ L₂`. -/
noncomputable def isTableDef : ArithmeticSemisentence 1 :=
  “tbl. ∃ d, !tableDomainGraph.val d tbl ∧ !(isSemisentence L₁).val 1 d ∧
    (∀ k r, !L₂.isRel.val k r → ∃ e, !tableRelGraph.val e tbl k r ∧ !(isSemisentence L₁).val k e) ∧
    (∀ k f, !L₂.isFunc.val k f →
      ∃ e, !tableFuncGraph.val e tbl k f ∧ !(isSemisentence L₁).val (k + 1) e)”

omit [L₂.Eq] in
variable {L₁ L₂} in
lemma eval_isTableDef (tbl : V) : V ⊧/![tbl] (isTableDef L₁ L₂) ↔ IsTable L₁ L₂ tbl := by
  simp only [isTableDef, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Semiformula.eval_ex,
    LogicalConnective.HomClass.map_and, Semiformula.eval_substs, Matrix.comp₂, Semiterm.val_bvar,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.Fin1.eq_one, Matrix.cons_val_fin_one,
    Bounding.HierarchySymbol.Defined.iff, Fin.succ_zero_eq_one, Semiterm.val_operator, Matrix.comp₀,
    Tarski.Structure.numeral_eq_numeral, ORingStructure.one_eq_one, Semiformula.eval_all,
    LogicalConnective.HomClass.map_imply, Matrix.comp₄, Matrix.cons_app_four, Matrix.cons_app_three,
    Matrix.cons_app_two, Fin.succ_one_eq_two, Fin.succ_two_eq_three, LogicalConnective.Prop.and_eq,
    exists_eq_left, LogicalConnective.Prop.arrow_eq, Tarski.Structure.Add.add]
  constructor
  · rintro ⟨hd, hr, hf⟩
    exact ⟨hd, fun h ↦ hr _ _ h, fun h ↦ hf _ _ h⟩
  · intro h
    exact ⟨h.domain, fun _ _ hr ↦ h.rel hr, fun _ _ hf ↦ h.func hf⟩

variable (S : Theory L₁) [S.Δ₁] (U : Theory L₂) [U.Δ₁]

/-- The sentence saying that `U` is interpretable in `S`.
- [Vis90, §5.5] -/
noncomputable def interpretableDef : ArithmeticSentence :=
  “∃ tbl, !(isTableDef L₁ L₂) tbl ∧
    (∃ d, !tableDomainGraph.val d tbl ∧ ∃ e, !qqExsDef.val e d ∧ !(provable S).val e) ∧
    (∃ c, !(preserveEqCodeGraph L₁ L₂).val c tbl ∧ ∃ a, !qqAllsDef.val a c 2 ∧
      !(provable S).val a) ∧
    (∀ k f, !L₂.isFunc.val k f →
      (∃ c, !(funcExistsCodeGraph L₁).val c tbl k f ∧ ∃ a, !qqAllsDef.val a c k ∧
        !(provable S).val a) ∧
      (∃ c, !(funcUniqueCodeGraph L₁).val c tbl k f ∧ ∃ a, !qqAllsDef.val a c (k + 2) ∧
        !(provable S).val a) ∧
      (∃ c, !(funcCongrCodeGraph L₁).val c tbl k f ∧ ∃ a, !qqAllsDef.val a c (k + 1 + (k + 1)) ∧
        !(provable S).val a)) ∧
    ∀ p, !U.Δ₁ch.val p → !(isSemiformula L₂).val 0 p →
      ∃ q, !(translateGraph L₁ L₂).val q tbl p ∧ !(provable S).val q”

variable {L₁ L₂ S U}

lemma isInterpretationTable_iff {tbl : V} : IsInterpretationTable S U tbl ↔
    IsTable L₁ L₂ tbl ∧ Provable S (^∃ tableDomain tbl) ∧
      Provable S (qqAlls (preserveEqCode L₁ L₂ tbl) 2) ∧
      (∀ k f : V, L₂.IsFunc k f → Provable S (qqAlls (funcExistsCode L₁ tbl k f) k) ∧
        Provable S (qqAlls (funcUniqueCode L₁ tbl k f) (k + 2)) ∧
        Provable S (qqAlls (funcCongrCode L₁ tbl k f) (k + 1 + (k + 1)))) ∧
      ∀ p ∈ U.Δ₁Class, IsFormula L₂ p → Provable S (translate L₁ L₂ tbl p) := by
  constructor
  · intro h
    exact ⟨h.toIsTable, h.exs_domain, h.preserve_eq,
      fun _ _ hf ↦ ⟨h.func_exists hf, h.func_unique hf, h.func_congr hf⟩,
      fun _ hp hf ↦ h.translate_axiom hp hf⟩
  · rintro ⟨hT, hd, he, hf, ha⟩
    exact { toIsTable := hT, exs_domain := hd, func_exists := fun h ↦ (hf _ _ h).1
            func_unique := fun h ↦ (hf _ _ h).2.1, func_congr := fun h ↦ (hf _ _ h).2.2
            preserve_eq := he, translate_axiom := fun hp hf ↦ ha _ hp hf }

lemma models_interpretableDef_iff [Nonempty V] :
    V↓[ℒₒᵣ] ⊧ interpretableDef L₁ L₂ S U ↔ Interpretable V S U := by
  simp [interpretableDef, models_iff, eval_isTableDef, Interpretable, isInterpretationTable_iff]

end sentence

end

end InterpretableIn

end FFL.FirstOrder.Arithmetic.Bootstrapping

namespace FFL.FirstOrder

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

section TaggedTheory
open Arithmetic Bootstrapping

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

namespace DirectInterpretation

variable {T U : ArithmeticTheory} [T.Δ₁] [𝗘𝗤 ℒₒᵣ ⪯ T] (π : T ⊳ U)

/-- The axioms of `U` padded with codes of `T`-proofs of their `π`-translations.
- [HP98, Lemma III.4.7] -/
def taggedTheory : ArithmeticTheory :=
  { φ | ∃ σ ∈ U, ∃ s : ℕ, Proof T s (⌜π.trln.translate σ⌝ : ℕ) ∧ φ = σ.padding s }

variable [U.Δ₁]

/-- `x` codes a sentence `p ^⋏ qqVerums s` where `p` is an axiom of `U` and `s` is a `T`-proof of
the translation of `p` along the table of `π`. -/
def IsTaggedAxiom (x : V) : Prop :=
  (∃ s p, x = p ^⋏ qqVerums s ∧ p ∈ U.Δ₁Class ∧
    Proof T s (Bootstrapping.translate ℒₒᵣ ℒₒᵣ (arithmeticTable π.trln) p)) ∧
    Language.IsSentence ℒₒᵣ x

/-- The formula defining `IsTaggedAxiom π`. -/
noncomputable def taggedAxiomDef : 𝚫ᴬ₁.Semisentence 1 := .mkDelta
  (.mkSigma “x. (∃ s < x, ∃ p < x, ∃ v < x, !qqVerumsGraph v s ∧ !qqAndDef x p v ∧
    !U.Δ₁ch.sigma p ∧ ∃ q, !(translateGraph ℒₒᵣ ℒₒᵣ) q ↑(arithmeticTable π.trln : ℕ) p ∧
    !(proof T).sigma s q) ∧ !(isSentence ℒₒᵣ).sigma x”)
  (.mkPi “x. (∃ s < x, ∃ p < x, ∃ v < x, (∀ v', !qqVerumsGraph v' s → v' = v) ∧
    !qqAndDef x p v ∧ !U.Δ₁ch.pi p ∧
    ∀ q, !(translateGraph ℒₒᵣ ℒₒᵣ) q ↑(arithmeticTable π.trln : ℕ) p → !(proof T).pi s q) ∧
    !(isSentence ℒₒᵣ).pi x”)

instance IsTaggedAxiom.defined : 𝚫ᴬ₁-Predicate[V] π.IsTaggedAxiom via π.taggedAxiomDef := .mk <| by
  have h {P : V → V → Prop} (x : V) : (∃ s < x, ∃ p < x, qqVerums s < x ∧ x = p ^⋏ qqVerums s ∧
      P s p) ↔ ∃ s p, x = p ^⋏ qqVerums s ∧ P s p := by
    constructor
    · rintro ⟨s, _, p, _, _, hx, hP⟩
      use s, p
    · rintro ⟨s, p, rfl, hP⟩
      use s
      and_intros
      · exact lt_of_le_of_lt (le_qqVerums s) (lt_K!_right _ _)
      · use p
        and_intros
        · exact lt_K!_left _ _
        · exact lt_K!_right _ _
        · rfl
        · exact hP
  constructor
  · intro v
    simp [taggedAxiomDef, numeral_eq_natCast, natCast_arithmeticTable]
  · intro v
    simp [taggedAxiomDef, IsTaggedAxiom, numeral_eq_natCast, natCast_arithmeticTable, h]

lemma isTaggedAxiom_quote_iff (φ : Proposition ℒₒᵣ) :
    π.IsTaggedAxiom (⌜φ⌝ : ℕ) ↔ ∃ σ ∈ π.taggedTheory, φ = σ := by
  have ht := isTableOf_arithmeticTable (V := ℕ) π.trln
  constructor
  · rintro ⟨⟨s, p, hφ, hp, hs⟩, -⟩
    obtain ⟨φ₁, φ₂, rfl, rfl, h₂⟩ := quote_eq_qqAnd_iff.mp hφ
    obtain ⟨σ, hσ, rfl⟩ := Δ₁Class.mem_iff_s.mp hp
    rw [← Sentence.quote_def, ht.translate_quote_sentence] at hs
    use σ.padding s
    and_intros
    · use σ
      and_intros
      · exact hσ
      · use s
    · rw [Semiformula.rew_padding]
      simp [Semiformula.padding, Semiformula.weight, quote_eq_qqVerums h₂.symm]
  · rintro ⟨_, ⟨σ, hσ, s, hs, rfl⟩, rfl⟩
    have h : (⌜(σ.padding s : Proposition ℒₒᵣ)⌝ : ℕ) = ⌜σ⌝ ^⋏ qqVerums s := by
      rw [← Sentence.quote_def, Sentence.quote_padding]
      simp
    constructor
    · use s, ⌜σ⌝
      rw [ht.translate_quote_sentence]
      exact ⟨h, Δ₁Class.mem_iff.mpr hσ, hs⟩
    · rw [← Sentence.quote_def]
      exact .quote _

noncomputable instance : π.taggedTheory.Δ₁ where
  ch := π.taggedAxiomDef
  mem_iff φ := (IsTaggedAxiom.defined π (V := ℕ)).iff.trans (π.isTaggedAxiom_quote_iff φ)
  isDelta1 :=
    Bounding.HierarchySymbol.Semiformula.ProvablyProperOn.arithmetic_ofProperOn.{0} _
      fun _ _ _ ↦ (IsTaggedAxiom.defined π).proper

lemma mem_taggedTheory_Δ₁Class_iff {x : V} :
    x ∈ π.taggedTheory.Δ₁Class ↔ π.IsTaggedAxiom x := (IsTaggedAxiom.defined π).iff

instance : Theory.Δ₁.Sentential π.taggedTheory where
  isSentence h := ((mem_taggedTheory_Δ₁Class_iff π).mp h).2

open _root_.FFL.Entailment in
instance : π.taggedTheory ⪯ U := WeakerThan.ofAxm! <| by
  rintro _ ⟨σ, hσ, s, -, rfl⟩
  exact mdp (C_of_E_mpr (Entailment.padding_iff σ s)) (by_axm hσ)

open _root_.FFL.Entailment in
instance : U ⪯ π.taggedTheory := WeakerThan.ofAxm! <| by
  intro σ hσ
  obtain ⟨s, hs⟩ := internalize_provability (V := ℕ) (π.interpret_theory σ hσ)
  have h : σ.padding s ∈ π.taggedTheory := by
    use σ
    and_intros
    · exact hσ
    · use s
  exact mdp (C_of_E_mp (Entailment.padding_iff σ s)) (by_axm h)

instance : π.taggedTheory ≊ U := Entailment.Equiv.antisymm_iff.mpr ⟨inferInstance, inferInstance⟩

/-- In every model of `𝗜𝚺₁`, `π` interprets the tagged axiomatization of `U` in `T`.
- [HP98, Lemma III.4.7] -/
theorem interpretable_taggedTheory : Interpretable V T π.taggedTheory := by
  have h := isTableOf_arithmeticTable (V := V) π.trln
  have hT := h.isTable Language.SymbolsStandard.oRing
  use arithmeticTable π.trln
  constructor
  · exact h.isTranslationTable Language.SymbolsStandard.oRing
  · intro x hx hf
    obtain ⟨⟨s, p, rfl, -, hs⟩, -⟩ := (mem_taggedTheory_Δ₁Class_iff π).mp hx
    have hp : IsFormula ℒₒᵣ p := (IsSemiformula.and.mp hf).1
    have hq := IsSemiformula.translate hT hp
    rw [translate_and hp.isUFormula (IsSemiformula.qqVerums (n := 0) s).isUFormula,
      translate_qqVerums]
    have h₁ : T.internalize V ⊢ (⟨_, hq⟩ : Bootstrapping.Formula V ℒₒᵣ) :=
      tprovable_iff_provable.mpr ⟨s, hs⟩
    have h₂ : T.internalize V ⊢ (verums s : Bootstrapping.Formula V ℒₒᵣ) :=
      tprovable_iff_provable.mpr (provable_qqVerums s)
    exact tprovable_iff_provable.mp (Entailment.K_intro h₁ h₂)

end DirectInterpretation

end TaggedTheory

end FFL.FirstOrder
