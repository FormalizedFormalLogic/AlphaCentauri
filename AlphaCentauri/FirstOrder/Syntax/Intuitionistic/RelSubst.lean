module

public import AlphaCentauri.Syntax.Predicate.Language
public import AlphaCentauri.FirstOrder.Syntax.Intuitionistic.FreeVariables

@[expose] public section
/-!
# Substitution of formulas for relation symbols
-/

namespace FFL.FirstOrder

variable {L L₁ L₂ M : Language} {ξ ξ₁ ξ₂ : Type*} {n n₁ n₂ k : ℕ}

/-- A translation of function symbols to function symbols, and of each relation symbol to a
formula of the same arity without free variables. -/
structure Language.RelSubst (L₁ L₂ : Language) where
  func : {k : ℕ} → L₁.Func k → L₂.Func k
  rel : {k : ℕ} → L₁.Rel k → Semisentenceᵢ L₂ k

namespace Semiterm

def mapFunc (f : {k : ℕ} → L₁.Func k → L₂.Func k) : Semiterm L₁ ξ n → Semiterm L₂ ξ n
  | #x => #x
  | &x => &x
  | .func g v => .func (f g) fun i ↦ mapFunc f (v i)

variable (f : {k : ℕ} → L₁.Func k → L₂.Func k)

@[simp, grind =]
lemma mapFunc_bvar (x : Fin n) : (#x : Semiterm L₁ ξ n).mapFunc f = #x := rfl

@[simp, grind =]
lemma mapFunc_fvar (x : ξ) : (&x : Semiterm L₁ ξ n).mapFunc f = &x := rfl

@[simp, grind =]
lemma mapFunc_func (g : L₁.Func k) (v : Fin k → Semiterm L₁ ξ n) :
    (func g v).mapFunc f = func (f g) fun i ↦ (v i).mapFunc f := rfl

lemma mapFunc_eq_lMap (Φ : L₁ →ᵥ L₂) (t : Semiterm L₁ ξ n) : t.mapFunc Φ.func = t.lMap Φ := by
  induction t with
  | bvar x => rfl
  | fvar x => rfl
  | func g v ih => exact congrArg _ (funext ih)

@[simp, grind =]
lemma mapFunc_id (t : Semiterm L ξ n) : t.mapFunc (fun f ↦ f) = t := by
  induction t with
  | bvar x => rfl
  | fvar x => rfl
  | func g v ih => exact congrArg _ (funext ih)

@[simp, grind =]
lemma mapFunc_mapFunc (f : {k : ℕ} → L₁.Func k → L₂.Func k) (g : {k : ℕ} → L₂.Func k → M.Func k)
    (t : Semiterm L₁ ξ n) : (t.mapFunc f).mapFunc g = t.mapFunc fun h ↦ g (f h) := by
  induction t with
  | bvar x => rfl
  | fvar x => rfl
  | func h v ih => exact congrArg _ (funext ih)

@[simp, grind =]
lemma lMap_id (t : Semiterm L ξ n) : t.lMap (.id L) = t :=
  (mapFunc_eq_lMap _ t).symm.trans (mapFunc_id t)

end Semiterm

namespace Rew

variable (f : {k : ℕ} → L₁.Func k → L₂.Func k)

def mapFunc (ω : Rew L₁ ξ₁ n₁ ξ₂ n₂) : Rew L₂ ξ₁ n₁ ξ₂ n₂ :=
  Rew.bind (fun x ↦ (ω #x).mapFunc f) fun x ↦ (ω &x).mapFunc f

@[simp, grind =]
lemma mapFunc_apply_bvar (ω : Rew L₁ ξ₁ n₁ ξ₂ n₂) (x : Fin n₁) :
    ω.mapFunc f #x = (ω #x).mapFunc f := by simp [mapFunc]

@[simp, grind =]
lemma mapFunc_apply_fvar (ω : Rew L₁ ξ₁ n₁ ξ₂ n₂) (x : ξ₁) :
    ω.mapFunc f &x = (ω &x).mapFunc f := by simp [mapFunc]

@[grind =]
lemma _root_.FFL.FirstOrder.Semiterm.mapFunc_rew (ω : Rew L₁ ξ₁ n₁ ξ₂ n₂)
    (t : Semiterm L₁ ξ₁ n₁) : (ω t).mapFunc f = ω.mapFunc f (t.mapFunc f) := by
  induction t with
  | bvar x => simp
  | fvar x => simp
  | func g v ih => simp [Rew.func, ih, Function.comp_def]

@[simp, grind =]
lemma mapFunc_bShift :
    (bShift : Rew L₁ ξ n ξ (n + 1)).mapFunc f = bShift := by
  ext x <;> simp

@[simp, grind =]
lemma mapFunc_q (ω : Rew L₁ ξ₁ n₁ ξ₂ n₂) : ω.q.mapFunc f = (ω.mapFunc f).q := by
  ext x
  · cases x using Fin.cases with
    | zero => simp
    | succ x =>
      rw [mapFunc_apply_bvar, q_bvar_succ, q_bvar_succ, Semiterm.mapFunc_rew, mapFunc_bShift,
        mapFunc_apply_bvar]
  · rw [mapFunc_apply_fvar, q_fvar, q_fvar, Semiterm.mapFunc_rew, mapFunc_bShift,
      mapFunc_apply_fvar]

@[simp, grind =]
lemma mapFunc_subst (w : Fin n₁ → Semiterm L₁ ξ n₂) :
    (subst w).mapFunc f = subst fun i ↦ (w i).mapFunc f := by
  ext x <;> simp

@[simp, grind =]
lemma mapFunc_shift : (shift : SyntacticRew L₁ n n).mapFunc f = shift := by
  ext x <;> simp

@[simp, grind =]
lemma mapFunc_free : (free : SyntacticRew L₁ (n + 1) n).mapFunc f = free := by
  ext x
  · cases x using Fin.lastCases <;> simp
  · simp

@[simp, grind =]
lemma mapFunc_emb : (emb : Rew L₁ Empty n ξ n).mapFunc f = emb := by
  ext x
  · simp
  · exact x.elim

end Rew

namespace Semiformulaᵢ

variable (s : L₁.RelSubst L₂)

def substRelAux {n} : Semiformulaᵢ L₁ ξ n → Semiformulaᵢ L₂ ξ n
  | .rel R v => Rew.embSubsts (fun i ↦ (v i).mapFunc s.func) ▹ s.rel R
  |       ⊥ => ⊥
  |   φ ⋏ ψ => substRelAux φ ⋏ substRelAux ψ
  |   φ ⋎ ψ => substRelAux φ ⋎ substRelAux ψ
  |   φ 🡒 ψ => substRelAux φ 🡒 substRelAux ψ
  |    ∀¹ φ => ∀¹ substRelAux φ
  |    ∃¹ φ => ∃¹ substRelAux φ

/-- `substRel s φ` replaces every atomic formula `R t₁ … tₖ` of `φ` by the formula which `s`
assigns to `R`, applied to `t₁ … tₖ`. -/
def substRel {n} : Semiformulaᵢ L₁ ξ n →ˡᶜ Semiformulaᵢ L₂ ξ n where
  toTr := substRelAux s
  map_top' := rfl
  map_bot' := rfl
  map_neg' := by simp [neg_def, substRelAux]
  map_and' := fun _ _ ↦ rfl
  map_or' := fun _ _ ↦ rfl
  map_imply' := fun _ _ ↦ rfl

@[grind =]
lemma substRel_rel (R : L₁.Rel k) (v : Fin k → Semiterm L₁ ξ n) :
    substRel s (rel R v) = Rew.embSubsts (fun i ↦ (v i).mapFunc s.func) ▹ s.rel R := rfl

@[simp, grind =]
lemma substRel_all (φ : Semiformulaᵢ L₁ ξ (n + 1)) : substRel s (∀¹ φ) = ∀¹ substRel s φ := rfl

@[simp, grind =]
lemma substRel_exs (φ : Semiformulaᵢ L₁ ξ (n + 1)) : substRel s (∃¹ φ) = ∃¹ substRel s φ := rfl

@[simp, grind =]
lemma substRel_allClosure (φ : Semiformulaᵢ L₁ ξ n) :
    substRel s (∀¹* φ) = ∀¹* substRel s φ := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih (∀¹ φ)

@[grind =]
lemma substRel_rew (ω : Rew L₁ ξ₁ n₁ ξ₂ n₂) (φ : Semiformulaᵢ L₁ ξ₁ n₁) :
    substRel s (ω ▹ φ) = ω.mapFunc s.func ▹ substRel s φ := by
  induction φ using rec' generalizing n₂ with
  | hRel R v =>
    simp only [rew_rel, substRel_rel, ← TransitiveRewriting.comp_app]
    congr 2
    ext x
    · simp [Rew.comp_app, Semiterm.mapFunc_rew]
    · exact x.elim
  | hFalsum => simp
  | hAnd φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | hOr φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | hImp φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | hAll φ ih => simp [Rewriting.app_all, ih]
  | hExs φ ih => simp [Rewriting.app_exs, ih]

@[simp, grind =]
lemma substRel_subst (φ : Semiformulaᵢ L₁ ξ k) (w : Fin k → Semiterm L₁ ξ n) :
    substRel s (φ ⇜ w) = substRel s φ ⇜ fun i ↦ (w i).mapFunc s.func := by
  simp [Rewriting.subst, substRel_rew]

@[simp, grind =]
lemma substRel_subst₁ (φ : Semiformulaᵢ L₁ ξ 1) (t : Semiterm L₁ ξ n) :
    substRel s (φ/[t]) = (substRel s φ)/[t.mapFunc s.func] := by
  rw [substRel_subst]
  congr 2
  funext i
  simp

@[simp, grind =]
lemma substRel_shift (φ : Semipropositionᵢ L₁ n) :
    substRel s (Rewriting.shift φ) = Rewriting.shift (substRel s φ) := by
  simp [Rewriting.shift, substRel_rew]

@[simp, grind =]
lemma substRel_free (φ : Semipropositionᵢ L₁ (n + 1)) :
    substRel s (Rewriting.free φ) = Rewriting.free (substRel s φ) := by
  simp [Rewriting.free, substRel_rew]

@[simp, grind =]
lemma substRel_emb (σ : Semisentenceᵢ L₁ n) :
    substRel s (Rewriting.emb σ : Semiformulaᵢ L₁ ξ n) = Rewriting.emb (substRel s σ) := by
  simp [Rewriting.emb, substRel_rew]

end Semiformulaᵢ

namespace Language.RelSubst

def ofHom (Φ : L₁ →ᵥ L₂) : L₁.RelSubst L₂ where
  func := Φ.func
  rel R := .rel (Φ.rel R) (#·)

/-- The substitution of `Ξ` for the predicate symbol, the other symbols being renamed along
`Φ`. -/
def ofPredicate (Φ : L →ᵥ M) (Ξ : Semisentenceᵢ M k) : (L.add (predicate k)).RelSubst M where
  func
    | .inl f => Φ.func f
  rel
    | .inl R => .rel (Φ.rel R) (#·)
    | .inr .pred => Ξ

end Language.RelSubst

namespace Semiformulaᵢ

/-- The renaming of the symbols of a formula along a homomorphism of languages. -/
abbrev lMap (Φ : L₁ →ᵥ L₂) : Semiformulaᵢ L₁ ξ n →ˡᶜ Semiformulaᵢ L₂ ξ n :=
  substRel (.ofHom Φ)

/-- `θ.substPredicate Φ Ξ` replaces every atomic formula `X t₁ … tₖ` of the predicate symbol `X`
in `θ` by `Ξ` applied to `t₁ … tₖ`, the other symbols being renamed along `Φ`. -/
abbrev substPredicate (Φ : L →ᵥ M) (Ξ : Semisentenceᵢ M k) :
    Semiformulaᵢ (L.add (Language.predicate k)) ξ n →ˡᶜ Semiformulaᵢ M ξ n :=
  substRel (.ofPredicate Φ Ξ)

@[simp, grind =]
lemma lMap_rel (Φ : L₁ →ᵥ L₂) (R : L₁.Rel k) (v : Fin k → Semiterm L₁ ξ n) :
    lMap Φ (rel R v) = rel (Φ.rel R) fun i ↦ (v i).lMap Φ := by
  simp [lMap, substRel_rel, Language.RelSubst.ofHom, rew_rel, Semiterm.mapFunc_eq_lMap]

@[simp]
lemma lMap_id (φ : Semiformulaᵢ L ξ n) : lMap (.id L) φ = φ := by
  induction φ using rec' with
  | hRel R v =>
    rw [lMap_rel]
    exact congrArg _ <| funext fun i ↦ by
      rw [← Semiterm.mapFunc_eq_lMap]
      exact Semiterm.mapFunc_id _
  | hFalsum => simp
  | hAnd φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | hOr φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | hImp φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | hAll φ ih => simp [lMap, ih]
  | hExs φ ih => simp [lMap, ih]

@[simp, grind =]
lemma substPredicate_rel_pred (Φ : L →ᵥ M) (Ξ : Semisentenceᵢ M k)
    (v : Fin k → Semiterm (L.add (Language.predicate k)) ξ n) :
    substPredicate Φ Ξ (rel ((Language.Hom.add₂ L (Language.predicate k)).rel .pred) v) =
      Rew.embSubsts (fun i ↦ (v i).mapFunc (Language.RelSubst.ofPredicate Φ Ξ).func) ▹ Ξ := rfl

variable (L k) in
/-- The atomic formula `X x₁ … xₖ` of the predicate symbol `X`. -/
def predicateAtom : Semisentenceᵢ (L.add (Language.predicate k)) k :=
  rel ((Language.Hom.add₂ L (Language.predicate k)).rel .pred) (#·)

@[simp, grind =]
lemma substPredicate_predicateAtom (Φ : L →ᵥ M) (Ξ : Semisentenceᵢ M k) :
    substPredicate Φ Ξ (predicateAtom L k) = Ξ := by
  rw [predicateAtom, substPredicate_rel_pred]
  have h : Rew.embSubsts (fun i : Fin k ↦ Semiterm.mapFunc (L₁ := L.add (Language.predicate k))
      (Language.RelSubst.ofPredicate Φ Ξ).func (#i)) = (Rew.id : Rew M Empty k Empty k) :=
    Rew.ext _ _ (fun i ↦ by simp [Semiterm.mapFunc]) fun i ↦ i.elim
  rw [h, ReflectiveRewriting.id_app]

@[simp, grind =]
lemma substPredicate_rel_inl {m : ℕ} (Φ : L →ᵥ M) (Ξ : Semisentenceᵢ M k) (R : L.Rel m)
    (v : Fin m → Semiterm (L.add (Language.predicate k)) ξ n) :
    substPredicate Φ Ξ (rel ((Language.Hom.add₁ L (Language.predicate k)).rel R) v) =
      rel (Φ.rel R) fun i ↦ (v i).mapFunc (Language.RelSubst.ofPredicate Φ Ξ).func := by
  exact (substRel_rel _ _ _).trans <| by
    simp [Language.RelSubst.ofPredicate, Language.Hom.rel_add₁, rew_rel]

@[simp, grind =]
lemma mapFunc_ofPredicate_lMap_add₁ (Φ : L →ᵥ M) (Ξ : Semisentenceᵢ M k)
    (t : Semiterm L ξ n) :
    (t.lMap (Language.Hom.add₁ L (Language.predicate k))).mapFunc
      (Language.RelSubst.ofPredicate Φ Ξ).func = t.mapFunc Φ.func := by
  induction t with
  | bvar x => rfl
  | fvar x => rfl
  | func g v ih => exact congrArg _ (funext ih)

/-- A formula without the predicate symbol is only renamed by a substitution for it. -/
@[simp, grind =]
lemma substPredicate_lMap_add₁ (Φ : L →ᵥ M) (Ξ : Semisentenceᵢ M k) (φ : Semiformulaᵢ L ξ n) :
    substPredicate Φ Ξ (lMap (Language.Hom.add₁ L (Language.predicate k)) φ) = lMap Φ φ := by
  induction φ using rec' with
  | hRel R v =>
    rw [lMap_rel, lMap_rel]
    simp only [substPredicate, Language.RelSubst.ofPredicate, Language.Hom.rel_add₁]
    exact congrArg _ <| funext fun i ↦
      (mapFunc_ofPredicate_lMap_add₁ Φ Ξ (v i)).trans (Semiterm.mapFunc_eq_lMap Φ (v i))
  | hFalsum => simp
  | hAnd φ ψ ihφ ihψ => simp only [LogicalConnective.HomClass.map_and, ihφ, ihψ]
  | hOr φ ψ ihφ ihψ => simp only [LogicalConnective.HomClass.map_or, ihφ, ihψ]
  | hImp φ ψ ihφ ihψ => simp only [LogicalConnective.HomClass.map_imply, ihφ, ihψ]
  | hAll φ ih => simpa [substPredicate, lMap] using ih
  | hExs φ ih => simpa [substPredicate, lMap] using ih

end Semiformulaᵢ

end FFL.FirstOrder
