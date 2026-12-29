module

public import AlphaCentauri.FirstOrder.Arithmetic.Definability.Parameter
public import AlphaCentauri.FirstOrder.Arithmetic.Model.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.PA.Induction
public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Conservative extensions of models of `𝗣𝗔`

- [Kay91]
-/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open Filter Bootstrapping Tarski.Structure
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

universe u

variable {M : Type u} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {k : ℕ}

/-! ## Definable ultrafilters -/

private lemma definable_frequently_atTop {R : (Fin k → M) → M → Prop}
    (hR : (ℒₒᵣ).Definable fun w ↦ R (w ·.succ) (w 0)) :
    (ℒₒᵣ).Definable fun v ↦ ∃ᶠ x in atTop, R v x := by
  simp only [frequently_atTop, le_iff_eq_or_lt]
  apply Language.Definable.all
  apply Language.Definable.exs
  apply Language.Definable.and (by definability)
  exact (hR.retraction (0 :> (·.succ.succ))).of_iff (by simp)

/-- The elements `s` of `X` deciding each `b < a` the way unboundedly many elements of `X` do that
agree with `s` below `b`. -/
private lemma exists_branch {X : M → Prop} (hX : ℒₒᵣ-predicate X) (hX' : ∃ᶠ x in atTop, X x)
    {R : M → M → Prop} (hR : ℒₒᵣ-relation R) :
    ∃ G : M → M → Prop, (ℒₒᵣ-relation G) ∧ (∀ a, ∃ s, G a s) ∧
      (∀ {a s}, G a s → ∃ᶠ x in atTop, X x ∧ ∀ b < a, (R x b ↔ R s b)) ∧
      ∀ {a s}, G a s → ∀ b < a,
        (R s b ↔ ∃ᶠ x in atTop, (X x ∧ ∀ c < b, (R x c ↔ R s c)) ∧ R x b) := by
  -- `A`, `U` and `C` are opaque because `definability` is too slow on the unfolded formulas.
  obtain ⟨A, hA⟩ : ∃ A : M → M → M → Prop, ∀ a s t, A a s t ↔ ∀ b < a, (R s b ↔ R t b) :=
    ⟨_, fun _ _ _ ↦ Iff.rfl⟩
  have hA' : ℒₒᵣ-relation₃ A := by
    apply Language.Definable.of_iff _ fun _ ↦ hA _ _ _
    clear * - hR
    definability
  obtain ⟨U, hU⟩ : ∃ U : M → M → Prop, ∀ b s, U b s ↔ ∃ᶠ x in atTop, (X x ∧ A b x s) ∧ R x b :=
    ⟨_, fun _ _ ↦ Iff.rfl⟩
  have hU' : ℒₒᵣ-relation U := by
    apply Language.Definable.of_iff _ fun _ ↦ hU _ _
    apply definable_frequently_atTop
    clear * - hX hR hA'
    definability
  obtain ⟨C, hC⟩ : ∃ C : M → M → Prop, ∀ a s, C a s ↔ ∃ᶠ x in atTop, X x ∧ A a x s :=
    ⟨_, fun _ _ ↦ Iff.rfl⟩
  have hC' : ℒₒᵣ-relation C := by
    apply Language.Definable.of_iff _ fun _ ↦ hC _ _
    apply definable_frequently_atTop
    clear * - hX hA'
    definability
  have hG : ℒₒᵣ-relation fun a s ↦ C a s ∧ ∀ b < a, (R s b ↔ U b s) := by
    clear * - hR hU' hC'
    definability
  -- The induction: in the step, `a` is decided as unboundedly many elements agreeing with `s` do.
  have h₁ : ∀ a, ∃ s, C a s ∧ ∀ b < a, (R s b ↔ U b s) := by
    apply Peano.succ_induction (P := fun a ↦ ∃ s, C a s ∧ ∀ b < a, (R s b ↔ U b s))
      (.exs (hG.retraction ![1, 0]))
    · obtain ⟨s, -⟩ := hX'.exists
      use s
      simpa [hC, hA] using hX'
    · rintro a ⟨s, hs, hsU⟩
      have hAs (b x : M) (hb : b ≤ a) {t : M} (ht : A a t s) : A b x t ↔ A b x s := by
        rw [hA, hA]
        exact forall₂_congr fun c hc ↦
          iff_congr Iff.rfl ((hA _ _ _).mp ht c (hc.trans_le hb))
      have h₂ {t : M} (ht : A a t s) (h : ∃ᶠ x in atTop, (X x ∧ A a x s) ∧ (R x a ↔ R t a))
          (h' : R t a ↔ U a s) : C (a + 1) t ∧ ∀ b < a + 1, (R t b ↔ U b t) := by
        have h₃ : ∀ b ≤ a, U b t ↔ U b s := by
          intro b hb
          simp only [hU, hAs b _ hb ht]
        constructor
        · apply (hC _ _).mpr
          apply h.mono
          rintro x ⟨⟨hx, hxs⟩, hxa⟩
          use hx
          apply (hA _ _ _).mpr
          intro b hb
          rcases (Arithmetic.lt_succ_iff_le.mp hb).eq_or_lt with rfl | hb
          · exact hxa
          · exact ((hA _ _ _).mp hxs b hb).trans ((hA _ _ _).mp ht b hb).symm
        · intro b hb
          rcases (Arithmetic.lt_succ_iff_le.mp hb).eq_or_lt with rfl | hb
          · rw [h', h₃ b le_rfl]
          · rw [h₃ b hb.le, ← hsU b hb]
            exact (hA _ _ _).mp ht b hb
      by_cases h : U a s
      · have h₃ := (hU a s).mp h
        obtain ⟨t, ⟨-, ht⟩, hta⟩ := h₃.exists
        use t
        apply h₂ ht (h₃.mono fun x hx ↦ ⟨hx.1, iff_of_true hx.2 hta⟩) (iff_of_true hta h)
      · have h₃ : ∃ᶠ x in atTop, (X x ∧ A a x s) ∧ ¬R x a :=
          (((hC a s).mp hs).and_eventually (not_frequently.mp <| (hU a s).not.mp h)).mono
            fun x hx ↦ ⟨hx.1, fun hxa ↦ hx.2 ⟨hx.1, hxa⟩⟩
        obtain ⟨t, ⟨-, ht⟩, hta⟩ := h₃.exists
        use t
        apply h₂ ht (h₃.mono fun x hx ↦ ⟨hx.1, iff_of_false hx.2 hta⟩) (iff_of_false hta h)
  use fun a s ↦ C a s ∧ ∀ b < a, (R s b ↔ U b s)
  and_intros
  · exact hG
  · exact h₁
  · rintro a s ⟨h, -⟩
    simpa only [hC, hA] using h
  · rintro a s ⟨-, h⟩
    simpa only [hU, hA] using h

/-- Truth values `T y` realized jointly, below every bound, by unboundedly many elements of `X`. -/
private lemma exists_definablePred_frequently {X : M → Prop} (hX : ℒₒᵣ-predicate X)
    (hX' : ∃ᶠ x in atTop, X x) {R : M → M → Prop} (hR : ℒₒᵣ-relation R) :
    ∃ T : M → Prop, (ℒₒᵣ-predicate T) ∧
      ∀ a, ∃ᶠ x in atTop, X x ∧ ∀ b < a, (R x b ↔ T b) := by
  obtain ⟨G, hG, h₁, hGX, hGR⟩ := exists_branch hX hX' hR
  have h₂ {a a' s t : M} (hs : G a s) (ht : G a' t) :
      ∀ b, b < a ∧ b < a' → (R s b ↔ R t b) := by
    by_contra h
    have hP : ℒₒᵣ-predicate fun b ↦ (b < a ∧ b < a') ∧ ¬(R s b ↔ R t b) := by
      clear * - hR
      definability
    obtain ⟨b, ⟨hb, hb'⟩, hmin⟩ := Peano.least_number hP <| by
      simpa only [not_forall, exists_prop] using h
    apply hb'
    rw [hGR hs b hb.1, hGR ht b hb.2]
    apply frequently_congr
    filter_upwards with x
    have h₃ : (∀ c < b, (R x c ↔ R s c)) ↔ ∀ c < b, (R x c ↔ R t c) :=
      forall₂_congr fun c hc ↦ iff_congr Iff.rfl <| not_not.mp fun h ↦
        hmin c hc ⟨⟨hc.trans hb.1, hc.trans hb.2⟩, h⟩
    rw [h₃]
  use fun b ↦ ∃ s, G (b + 1) s ∧ R s b
  constructor
  · clear * - hG hR
    definability
  · intro a
    obtain ⟨s, hs⟩ := h₁ a
    apply (hGX hs).mono
    rintro x ⟨hx, h⟩
    use hx
    intro b hb
    rw [h b hb]
    constructor
    · intro hsb
      obtain ⟨t, ht⟩ := h₁ (b + 1)
      exact ⟨t, ht, (h₂ hs ht b ⟨hb, lt_add_one b⟩).mp hsb⟩
    · rintro ⟨t, ht, htb⟩
      exact (h₂ hs ht b ⟨hb, lt_add_one b⟩).mpr htb

/-- Every unbounded definable set has an unbounded definable subset on which each `R · y` is
eventually constant.
- [Kay91] -/
private lemma exists_deciding {X : M → Prop} (hX : ℒₒᵣ-predicate X)
    (hX' : ∃ᶠ x in atTop, X x) {R : M → M → Prop} (hR : ℒₒᵣ-relation R) :
    ∃ Y : M → Prop, (ℒₒᵣ-predicate Y) ∧ (∃ᶠ x in atTop, Y x) ∧ (∀ x, Y x → X x) ∧
      ∀ y, (∀ᶠ x in atTop, Y x → R x y) ∨ ∀ᶠ x in atTop, Y x → ¬R x y := by
  obtain ⟨T, hT, hXT⟩ := exists_definablePred_frequently hX hX' hR
  obtain ⟨A, hA⟩ : ∃ A : M → M → Prop, ∀ a x, A a x ↔ a ≤ x ∧ X x ∧ ∀ b < a, (R x b ↔ T b) :=
    ⟨_, fun _ _ ↦ Iff.rfl⟩
  have hA' : ℒₒᵣ-relation A := by
    apply Language.Definable.of_iff _ fun _ ↦ hA _ _
    simp only [le_iff_eq_or_lt]
    clear * - hX hR hT
    definability
  -- `F a x` says that `x` is the least element of `X` above `a` agreeing with `T` below `a`.
  obtain ⟨F, hF⟩ : ∃ F : M → M → Prop, ∀ a x, F a x ↔ A a x ∧ ∀ z < x, ¬A a z :=
    ⟨_, fun _ _ ↦ Iff.rfl⟩
  have hF' : ℒₒᵣ-relation F := by
    apply Language.Definable.of_iff _ fun _ ↦ hF _ _
    clear * - hA'
    definability
  have h₁ : ∀ c, ∃ B, ∀ a < c, ∀ x, F a x → x < B := by
    have hP : ℒₒᵣ-predicate fun c ↦ ∃ B, ∀ a < c, ∀ x, F a x → x < B := by
      clear * - hF'
      definability
    apply Peano.succ_induction hP (by simp)
    rintro c ⟨B, hB⟩
    by_cases h : ∃ x, F c x
    · obtain ⟨x, hx⟩ := h
      use max B (x + 1)
      intro a ha y hy
      rcases (Arithmetic.lt_succ_iff_le.mp ha).eq_or_lt with rfl | ha
      · have : y ≤ x := by
          by_contra! h
          exact ((hF _ _).mp hy).2 x h ((hF _ _).mp hx).1
        exact lt_max_of_lt_right (this.trans_lt (lt_add_one x))
      · exact lt_max_of_lt_left (hB a ha y hy)
    · use B
      intro a ha y hy
      rcases (Arithmetic.lt_succ_iff_le.mp ha).eq_or_lt with rfl | ha
      · exact (h ⟨y, hy⟩).elim
      · exact hB a ha y hy
  use fun x ↦ ∃ a, F a x
  and_intros
  · clear * - hF'
    definability
  · apply frequently_atTop.mpr
    intro a
    have hP : ℒₒᵣ-predicate A a := by
      clear * - hA'
      definability
    obtain ⟨x, hx⟩ := Peano.least_number hP <| by
      simpa only [hA] using frequently_atTop.mp (hXT a) a
    exact ⟨x, ((hA _ _).mp hx.1).1, a, (hF _ _).mpr hx⟩
  · rintro x ⟨a, ha⟩
    exact ((hA _ _).mp ((hF _ _).mp ha).1).2.1
  · intro y
    obtain ⟨B, hB⟩ := h₁ (y + 1)
    have h₂ : ∀ x ≥ B, (∃ a, F a x) → (R x y ↔ T y) := by
      rintro x hx ⟨a, ha⟩
      apply ((hA _ _).mp ((hF _ _).mp ha).1).2.2
      by_contra! h
      exact (hB a (Arithmetic.lt_succ_iff_le.mpr h) x ha).not_ge hx
    by_cases hy : T y
    · left
      filter_upwards [eventually_ge_atTop B] with x hx h
      exact (h₂ x hx h).mpr hy
    · right
      filter_upwards [eventually_ge_atTop B] with x hx h
      exact (h₂ x hx h).not.mpr hy

/-- The relation in `x` and `z = ⟪y, p⟫` given by a semisentence in `x`, `y` and the entries of
`p`. -/
private def pairRel (s : Σ n, ArithmeticSemisentence (2 + n)) (x z : M) : Prop :=
  M ⊧/(Fin.append ![x, π₁ z] fun i : Fin s.1 ↦ (π₂ z).[((i : ℕ) : M)]) s.2

private lemma pairRel_definable (s : Σ n, ArithmeticSemisentence (2 + n)) :
    ℒₒᵣ-relation (pairRel s : M → M → Prop) := by
  have h₁ : ℒₒᵣ-function₁ (pi₁ : M → M) := Defined.to_definable ⟨pi₁_defined.df⟩
  have h₂ : ℒₒᵣ-function₁ (pi₂ : M → M) := Defined.to_definable ⟨pi₂_defined.df⟩
  apply ((definable_eval_nth s.2).substitution
    (f := ![fun w ↦ π₂ (w 1), fun w ↦ w 0, fun w ↦ π₁ (w 1)]) _).of_iff
  · intro w
    have h : ![w 0, π₁ (w 1)] = fun i : Fin 2 ↦
        (![fun w ↦ π₂ (w 1), fun w ↦ w 0, fun w ↦ π₁ (w 1)] : Fin 3 → (Fin 2 → M) → M) i.succ w :=
      funext <| Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
    simp only [pairRel, h]
    rfl
  · intro i
    match i with
    | 0 => exact Language.DefinableFunction₁.comp (F := pi₂) (.projection 1)
    | 1 => exact .projection 0
    | 2 => exact Language.DefinableFunction₁.comp (F := pi₁) (.projection 1)

variable (M) in
/-- There is an ultrafilter containing the final segments of `M` for which the truth of a definable
relation at almost all elements is definable. -/
theorem exists_ultrafilter_definable_eventually :
    ∃ 𝓤 : Ultrafilter M, ↑𝓤 ≤ (atTop : Filter M) ∧
      ∀ R : M → M → Prop, (ℒₒᵣ-relation R) → ℒₒᵣ-predicate fun y ↦ ∀ᶠ x in 𝓤, R x y := by
  obtain ⟨e, he⟩ := exists_surjective_nat (Σ n, ArithmeticSemisentence (2 + n))
  let D := {X : M → Prop // (ℒₒᵣ-predicate X) ∧ ∃ᶠ x in atTop, X x}
  choose Y hY hYf hYX hYS using fun (n : ℕ) (X : D) ↦
    exists_deciding X.property.1 X.property.2 (pairRel_definable (e n))
  let X : ℕ → D := Nat.rec ⟨fun _ ↦ True, by simp, frequently_true_iff_neBot _ |>.mpr inferInstance⟩
    fun n X ↦ ⟨Y n X, hY n X, hYf n X⟩
  let F (n : ℕ) : Filter M := atTop ⊓ 𝓟 {x | (X n).val x}
  have hF : Antitone F := by
    apply antitone_nat_of_succ_le
    intro n
    exact inf_le_inf_left _ <| principal_mono.mpr <| hYX n (X n)
  have : NeBot (⨅ n, F n) :=
    iInf_neBot_of_directed' hF.directed_ge fun n ↦ frequently_mem_iff_neBot.mp (X n).property.2
  let 𝓤 : Ultrafilter M := .of (⨅ n, F n)
  have h𝓤 (n : ℕ) : ↑𝓤 ≤ F n := (Ultrafilter.of_le _).trans (iInf_le _ n)
  use 𝓤, (h𝓤 0).trans inf_le_left
  intro R hR
  obtain ⟨n, σ, p, hσ⟩ := exists_eval_nth_iff hR
  obtain ⟨m, hm⟩ := he ⟨n, σ⟩
  have h (y : M) : (∀ᶠ x in 𝓤, R x y) ↔ ¬∃ᶠ x in atTop, ¬((X (m + 1)).val x → R x y) := by
    have hRS (x : M) : R x y ↔ pairRel (e m) x ⟪y, p⟫ := by
      rw [hm]
      simpa [pairRel] using hσ ![x, y]
    have hle (P : M → Prop) (hP : ∀ᶠ x in atTop, (X (m + 1)).val x → P x) :
        ∀ᶠ x in 𝓤, P x := h𝓤 (m + 1) (eventually_inf_principal.mpr hP)
    rw [not_frequently]
    simp only [not_not, hRS]
    constructor
    · intro h
      apply (hYS m (X m) ⟪y, p⟫).resolve_right
      intro h'
      obtain ⟨x, hx, hx'⟩ := (h.and (hle _ h')).exists
      exact hx' hx
    · exact hle _
  apply Language.Definable.of_iff _ fun _ ↦ h _
  apply Language.Definable.not
  apply definable_frequently_atTop
  have := (X (m + 1)).property.1
  clear * - this hR
  definability

/-! ## The definable ultrapower -/

/-- The definable ultrapower of `M`: the elements of the ultrapower represented by a function
definable with parameters. -/
def DefinableUltrapower (𝓤 : Ultrafilter M) : Type _ :=
  {a : (𝓤 : Filter M).Germ M // ∃ f : M → M, (ℒₒᵣ-function₁ f) ∧ (f : (𝓤 : Filter M).Germ M) = a}

namespace DefinableUltrapower

variable {𝓤 : Ultrafilter M}

variable (𝓤) in
/-- The element represented by a definable function. -/
def mk (f : M → M) (hf : ℒₒᵣ-function₁ f) : DefinableUltrapower 𝓤 := ⟨f, f, hf, rfl⟩

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
lemma exists_eq_mk (a : DefinableUltrapower 𝓤) : ∃ f hf, a = mk 𝓤 f hf := by
  obtain ⟨_, f, hf, rfl⟩ := a
  exact ⟨f, hf, rfl⟩

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
lemma mk_eq_mk {f g : M → M} {hf : ℒₒᵣ-function₁ f} {hg : ℒₒᵣ-function₁ g} :
    mk 𝓤 f hf = mk 𝓤 g hg ↔ ∀ᶠ t in 𝓤, f t = g t :=
  Subtype.ext_iff.trans Germ.coe_eq

noncomputable instance : ORingStructure (DefinableUltrapower 𝓤) where
  zero := mk 𝓤 (fun _ ↦ 0) (.const 0)
  one := mk 𝓤 (fun _ ↦ 1) (.const 1)
  add a b := ⟨a.val + b.val, by
    obtain ⟨_, f, hf, rfl⟩ := a
    obtain ⟨_, g, hg, rfl⟩ := b
    exact ⟨fun t ↦ f t + g t, Language.DefinableFunction₂.comp hf hg, rfl⟩⟩
  mul a b := ⟨a.val * b.val, by
    obtain ⟨_, f, hf, rfl⟩ := a
    obtain ⟨_, g, hg, rfl⟩ := b
    exact ⟨fun t ↦ f t * g t, Language.DefinableFunction₂.comp hf hg, rfl⟩⟩
  lt a b := a.val < b.val

lemma mk_lt_mk {f g : M → M} {hf : ℒₒᵣ-function₁ f} {hg : ℒₒᵣ-function₁ g} :
    mk 𝓤 f hf < mk 𝓤 g hg ↔ ∀ᶠ t in 𝓤, f t < g t := Germ.coe_lt

lemma val_mk {n : ℕ} (t : ArithmeticSemiterm Empty n) {f : Fin n → M → M}
    (hf : ∀ i, ℒₒᵣ-function₁ (f i)) :
    ∃ h, t.val (fun i ↦ mk 𝓤 (f i) (hf i)) Empty.elim =
      mk 𝓤 (fun x ↦ t.val (f · x) Empty.elim) h := by
  induction t with
  | bvar i => exact ⟨hf i, rfl⟩
  | fvar x => exact x.elim
  | func F v ih =>
    choose hv hv' using ih
    have h : (Semiterm.val (fun i ↦ mk 𝓤 (f i) (hf i)) Empty.elim ∘ v) =
        fun i ↦ mk 𝓤 _ (hv i) := funext hv'
    rw [Semiterm.val_func, h]
    cases F with
    | zero => exact ⟨.const 0, rfl⟩
    | one => exact ⟨.const 1, rfl⟩
    | add => exact ⟨Language.DefinableFunction₂.comp (F := HAdd.hAdd) (hv 0) (hv 1), rfl⟩
    | mul => exact ⟨Language.DefinableFunction₂.comp (F := HMul.hMul) (hv 0) (hv 1), rfl⟩

/-- The existential step of Łoś's theorem. -/
private lemma exists_mk_iff {p : DefinableUltrapower 𝓤 → Prop} {q : M → M → Prop}
    (hq : ℒₒᵣ-relation q) (h : ∀ f hf, p (mk 𝓤 f hf) ↔ ∀ᶠ t in 𝓤, q t (f t)) :
    (∃ a, p a) ↔ ∀ᶠ t in 𝓤, ∃ x, q t x := by
  classical
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨f, hf, rfl⟩ := a.exists_eq_mk
    exact ((h f hf).mp ha).mono fun t ht ↦ ⟨f t, ht⟩
  · intro hex
    have h₁ (t : M) : ∃ y, ((q t y ∧ ∀ z < y, ¬q t z) ∨ (¬∃ x, q t x) ∧ y = 0) := by
      by_cases ht : ∃ x, q t x
      · have hP : ℒₒᵣ-predicate q t := by
          clear * - hq
          definability
        obtain ⟨y, hy⟩ := Peano.least_number hP ht
        exact ⟨y, .inl hy⟩
      · exact ⟨0, .inr ⟨ht, rfl⟩⟩
    choose f hf using h₁
    have h₂ (y t : M) : y = f t ↔ (q t y ∧ ∀ z < y, ¬q t z) ∨ (¬∃ x, q t x) ∧ y = 0 := by
      constructor
      · rintro rfl
        exact hf t
      · intro hy
        rcases hf t with h' | h' <;> rcases hy with hy | hy
        · apply le_antisymm
          · exact not_lt.mp fun hlt ↦ hy.2 _ hlt h'.1
          · exact not_lt.mp fun hlt ↦ h'.2 _ hlt hy.1
        · exact (hy.1 ⟨_, h'.1⟩).elim
        · exact (h'.1 ⟨_, hy.1⟩).elim
        · rw [hy.2, h'.2]
    have hf' : ℒₒᵣ-function₁ f := by
      apply Language.Definable.of_iff _ fun _ ↦ h₂ _ _
      clear * - hq
      definability
    use mk 𝓤 f hf'
    apply (h f hf').mpr
    filter_upwards [hex] with t ht
    rcases hf t with h' | h'
    · exact h'.1
    · exact (h'.1 ht).elim

/-- Łoś's theorem for the definable ultrapower. -/
theorem eval_mk {n : ℕ} (φ : ArithmeticSemisentence n) {f : Fin n → M → M}
    (hf : ∀ i, ℒₒᵣ-function₁ (f i)) :
    (DefinableUltrapower 𝓤) ⊧/(fun i ↦ mk 𝓤 (f i) (hf i)) φ ↔ ∀ᶠ t in 𝓤, M ⊧/(f · t) φ := by
  have hrel {n k : ℕ} (r : (ℒₒᵣ).Rel k) (v : Fin k → ArithmeticSemiterm Empty n) {f : Fin n → M → M}
      (hf : ∀ i, ℒₒᵣ-function₁ (f i)) :
      (DefinableUltrapower 𝓤) ⊧/(fun i ↦ mk 𝓤 (f i) (hf i)) (.rel r v) ↔
        ∀ᶠ t in 𝓤, M ⊧/(f · t) (.rel r v) := by
    choose hv hv' using fun i ↦ val_mk (𝓤 := 𝓤) (v i) hf
    have h : (Semiterm.val (fun i ↦ mk 𝓤 (f i) (hf i)) Empty.elim ∘ v) =
        fun i ↦ mk 𝓤 _ (hv i) := funext hv'
    simp only [Semiformula.eval_rel, h]
    cases r with
    | eq => exact mk_eq_mk (hf := hv 0) (hg := hv 1)
    | lt => exact mk_lt_mk (hf := hv 0) (hg := hv 1)
  have hex {n : ℕ} (φ : ArithmeticSemisentence (n + 1))
      (ih : ∀ {f : Fin (n + 1) → M → M} (hf : ∀ i, ℒₒᵣ-function₁ (f i)),
        (DefinableUltrapower 𝓤) ⊧/(fun i ↦ mk 𝓤 (f i) (hf i)) φ ↔ ∀ᶠ t in 𝓤, M ⊧/(f · t) φ)
      {f : Fin n → M → M} (hf : ∀ i, ℒₒᵣ-function₁ (f i)) :
      (∃ a, (DefinableUltrapower 𝓤) ⊧/(a :> fun i ↦ mk 𝓤 (f i) (hf i)) φ) ↔
        ∀ᶠ t in 𝓤, ∃ x, M ⊧/(x :> (f · t)) φ := by
    apply exists_mk_iff
    · have hφ : (ℒₒᵣ).Definable fun v : Fin (n + 1) → M ↦ M ⊧/v φ :=
        Defined.to_definable ⟨fun _ ↦ Iff.rfl⟩
      apply (hφ.substitution (f := (fun w : Fin 2 → M ↦ w 1) :> fun i w ↦ f i (w 0)) _).of_iff
      · intro w
        have h : (w 1 :> (f · (w 0))) =
            fun i ↦ ((fun w : Fin 2 → M ↦ w 1) :> fun i w ↦ f i (w 0)) i w := by
          ext i
          cases i using Fin.cases <;> rfl
        simp only [h]
      · intro i
        cases i using Fin.cases with
        | zero => exact .projection 1
        | succ i =>
          have := hf i
          exact Language.DefinableFunction₁.comp (.projection 0)
    · intro g hg
      have hgf : ∀ i, ℒₒᵣ-function₁ ((g :> f) i) := Fin.cases hg hf
      have h₁ : (mk 𝓤 g hg :> fun i ↦ mk 𝓤 (f i) (hf i)) =
          fun i ↦ mk 𝓤 ((g :> f) i) (hgf i) := by
        ext i
        cases i using Fin.cases <;> rfl
      have h₂ (t : M) : (g t :> (f · t)) = fun i ↦ (g :> f) i t := by
        ext i
        cases i using Fin.cases <;> rfl
      simpa only [h₁, h₂] using ih hgf
  induction φ using Semiformula.rec' with
  | hverum => simp
  | hfalsum => simpa using 𝓤.neBot.ne
  | hrel r v => exact hrel r v hf
  | hnrel r v =>
    have := (hrel r v hf).not
    rwa [← Ultrafilter.eventually_not] at this
  | hand φ ψ ihφ ihψ => simp [ihφ hf, ihψ hf]
  | hor φ ψ ihφ ihψ => simp [ihφ hf, ihψ hf, Ultrafilter.eventually_or]
  | hexs φ ih => simpa using hex φ ih hf
  | hall φ ih =>
    have hφ {f : Fin _ → M → M} (hf : ∀ i, ℒₒᵣ-function₁ (f i)) :
        (DefinableUltrapower 𝓤) ⊧/(fun i ↦ mk 𝓤 (f i) (hf i)) (∼φ) ↔
          ∀ᶠ t in 𝓤, M ⊧/(f · t) (∼φ) := by
      have := (ih hf).not
      rw [← Ultrafilter.eventually_not] at this
      simpa using this
    have := (hex (∼φ) hφ hf).not
    rw [← Ultrafilter.eventually_not] at this
    simpa using this

variable (M 𝓤) in
/-- The embedding of `M` into its definable ultrapower by constant functions. -/
def diagonalEmbedding : M ↪ₛ[ℒₒᵣ] DefinableUltrapower 𝓤 where
  toFun x := mk 𝓤 (fun _ ↦ x) (.const x)
  func' F v := by cases F <;> rfl
  rel' r v h := by
    cases r with
    | eq => exact (mk_eq_mk (hf := .const _) (hg := .const _)).mpr <| .of_forall fun _ ↦ h
    | lt => exact (mk_lt_mk (hf := .const _) (hg := .const _)).mpr <| .of_forall fun _ ↦ h
  toFun_inj x y h := by simpa using (mk_eq_mk (hf := .const _) (hg := .const _)).mp h
  rel_inv' r v h := by
    cases r with
    | eq => exact eventually_const.mp <| (mk_eq_mk (hf := .const _) (hg := .const _)).mp h
    | lt => exact eventually_const.mp <| (mk_lt_mk (hf := .const _) (hg := .const _)).mp h

variable (M 𝓤) in
/-- `M` as an elementary substructure of its definable ultrapower. -/
def diagonal : M ≼ₑ[ℒₒᵣ] DefinableUltrapower 𝓤 where
  emb := diagonalEmbedding M 𝓤
  isElementary := by
    apply IsElementary.of_rew
    intro n k φ _ ω u
    exact (eval_mk (ω ▹ φ) (f := fun i _ ↦ u i) fun i ↦ .const (u i)).trans eventually_const

lemma diagonal_apply (x : M) : diagonal M 𝓤 x = mk 𝓤 (fun _ ↦ x) (.const x) := rfl

lemma not_surjective_diagonal (h𝓤 : ↑𝓤 ≤ (atTop : Filter M)) :
    ¬Function.Surjective (diagonal M 𝓤) := by
  intro h
  obtain ⟨x, hx⟩ := h (mk 𝓤 id (.projection 0))
  have hx' : ∀ᶠ t in 𝓤, x = t := (mk_eq_mk (hf := .const x)).mp hx
  obtain ⟨t, ht, ht'⟩ := (hx'.and <| h𝓤 <| eventually_gt_atTop x).exists
  exact ht'.ne ht

lemma cardinalMk_eq : Cardinal.mk (DefinableUltrapower 𝓤) = Cardinal.mk M := by
  apply le_antisymm _ <| Cardinal.mk_le_of_injective (EmbeddingClass.map_inj (diagonal M 𝓤).emb)
  have : Infinite M := Infinite.of_injective (Nat.cast : ℕ → M) Nat.cast_injective
  have h (a : DefinableUltrapower 𝓤) :
      ∃ c : (Σ n, ArithmeticSemisentence (2 + n)) × M, ∃ f hf, a = mk 𝓤 f hf ∧
        ∀ v : Fin 2 → M, v 0 = f (v 1) ↔
          M ⊧/(Fin.append v fun i : Fin c.1.1 ↦ c.2.[((i : ℕ) : M)]) c.1.2 := by
    obtain ⟨f, hf, rfl⟩ := a.exists_eq_mk
    obtain ⟨n, σ, p, h⟩ := exists_eval_nth_iff hf
    exact ⟨⟨⟨n, σ⟩, p⟩, f, hf, rfl, h⟩
  choose c f hf hc hfc using h
  have hc' : Function.Injective c := by
    intro a b hab
    rw [hc a, hc b, mk_eq_mk]
    apply Eventually.of_forall
    intro t
    simpa using (hfc b ![f a t, t]).mpr <| hab ▸ (hfc a ![f a t, t]).mp rfl
  calc
    Cardinal.mk (DefinableUltrapower 𝓤)
      ≤ Cardinal.mk ((Σ n, ArithmeticSemisentence (2 + n)) × M) := Cardinal.mk_le_of_injective hc'
    _ = Cardinal.lift (Cardinal.mk (Σ n, ArithmeticSemisentence (2 + n))) * Cardinal.mk M := by simp
    _ ≤ Cardinal.aleph0 * Cardinal.mk M := by
      gcongr
      exact Cardinal.lift_le_aleph0.mpr Cardinal.mk_le_aleph0
    _ = Cardinal.mk M := Cardinal.aleph0_mul_eq (Cardinal.aleph0_le_mk M)

/-- The definable ultrapower is a conservative extension when the ultrafilter is definable. -/
lemma isConservativeEmbedding_diagonal
    (h𝓤 : ∀ R : M → M → Prop, (ℒₒᵣ-relation R) → ℒₒᵣ-predicate fun y ↦ ∀ᶠ x in 𝓤, R x y) :
    IsConservativeEmbedding (diagonal M 𝓤).emb := by
  intro P hP
  have : (DefinableUltrapower 𝓤)↓[ℒₒᵣ] ⊧* 𝗣𝗔 := by
    have := ElementaryEquiv.of_elementarySubstructure (diagonal M 𝓤)
    exact (ElementaryEquiv.modelsTheory (M₁ := M)).mp inferInstance
  obtain ⟨n, σ, p, hσ⟩ := exists_eval_nth_iff hP
  choose f hf hfp using fun i : Fin n ↦
    (p.[((i : ℕ) : DefinableUltrapower 𝓤)]).exists_eq_mk
  have h (x : M) : P (diagonal M 𝓤 x) ↔ ∀ᶠ t in 𝓤, M ⊧/(Fin.append ![x] (f · t)) σ := by
    let g : Fin (1 + n) → M → M := Fin.append ![fun _ ↦ x] f
    have hg : ∀ i, ℒₒᵣ-function₁ (g i) := by
      intro i
      cases i using Fin.addCases with
      | left i => simpa [g] using Language.DefinableFunction.const x
      | right i => simpa [g] using hf i
    have h₁ : (Fin.append ![diagonal M 𝓤 x] fun i : Fin n ↦
        p.[((i : ℕ) : DefinableUltrapower 𝓤)]) = fun i ↦ mk 𝓤 (g i) (hg i) := by
      ext i
      cases i using Fin.addCases <;> simp [g, hfp, diagonal_apply]
    have h₂ (t : M) : Fin.append ![x] (f · t) = (g · t) := by
      ext i
      cases i using Fin.addCases <;> simp [g]
    rw [show P (diagonal M 𝓤 x) ↔ _ from hσ ![diagonal M 𝓤 x], h₁, eval_mk]
    simp only [h₂]
  apply Language.Definable.of_iff (h𝓤 (fun t x ↦ M ⊧/(Fin.append ![x] (f · t)) σ) _) fun _ ↦ h _
  have hσ' : (ℒₒᵣ).Definable fun v : Fin (1 + n) → M ↦ M ⊧/v σ :=
    Defined.to_definable ⟨fun _ ↦ Iff.rfl⟩
  apply (hσ'.substitution
    (f := Fin.append ![fun w : Fin 2 → M ↦ w 1] fun i w ↦ f i (w 0)) _).of_iff
  · intro w
    have h₁ : Fin.append ![w 1] (f · (w 0)) =
        fun i ↦ Fin.append ![fun w : Fin 2 → M ↦ w 1] (fun i w ↦ f i (w 0)) i w := by
      ext i
      cases i using Fin.addCases <;> simp
    simp only [h₁]
  · intro i
    cases i using Fin.addCases with
    | left i => simpa using Language.DefinableFunction.projection 1
    | right i =>
      have := hf i
      simpa using Language.DefinableFunction₁.comp (F := f i) (.projection 0)

end DefinableUltrapower

/-! ## Conservative extensions -/

variable {N : Type*} [ORingStructure N]

/-- A conservative extension of a model of `𝗣𝗔` to a model of `𝗣𝗔⁻` is an end extension.
- [Kay91] -/
theorem _root_.FFL.FirstOrder.IsConservativeEmbedding.isInitial [N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {ι : M ↪ₛ[ℒₒᵣ] N}
    (hι : IsConservativeEmbedding ι) : ∀ x y, y < ι x → y ∈ Set.range ι := by
  intro x y hy
  by_contra hn
  have h : ∀ a, ι a < y := by
    apply Peano.succ_induction (P := fun a ↦ ι a < y) (hι (· < y) (by definability))
    · apply lt_of_le_of_ne (by simp)
      intro h
      exact hn ⟨0, h⟩
    · intro a ha
      apply lt_of_le_of_ne (by simpa using lt_iff_succ_le.mp ha)
      intro h
      exact hn ⟨a + 1, h⟩
  exact (h x).not_gt hy

/-- Every model of `𝗣𝗔` has a proper conservative elementary extension of the same cardinality.
- [Kay91] -/
theorem exists_proper_conservativeEmbedding (M : Type u) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] :
    ∃ (K : Type u) (_ : ORingStructure K) (e : M ≺ₑ[ℒₒᵣ] K),
      Cardinal.mk K = Cardinal.mk M ∧ IsConservativeEmbedding e.emb := by
  obtain ⟨𝓤, h𝓤, hdef⟩ := exists_ultrafilter_definable_eventually M
  exact ⟨DefinableUltrapower 𝓤, inferInstance,
    ⟨DefinableUltrapower.diagonal M 𝓤, DefinableUltrapower.not_surjective_diagonal h𝓤⟩,
    DefinableUltrapower.cardinalMk_eq, DefinableUltrapower.isConservativeEmbedding_diagonal hdef⟩

/-- Every model of `𝗣𝗔` has a proper elementary end extension.
- [Kay91] -/
theorem exists_proper_elementary_endExtension (M : Type u) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] :
    ∃ (K : Type u) (_ : ORingStructure K) (e : M ≺ₑ[ℒₒᵣ] K), ∀ x y, y < e x → y ∈ Set.range e := by
  obtain ⟨K, _, e, -, he⟩ := exists_proper_conservativeEmbedding M
  have : M ≡ₑ[ℒₒᵣ] K := .of_elementarySubstructure e.toElementarySubstructureOn
  have : K↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := (ElementaryEquiv.modelsTheory (M₁ := M)).mp inferInstance
  exact ⟨K, _, e, he.isInitial⟩

/-- The MacDowell–Specker theorem. -/
alias macDowell_specker := exists_proper_elementary_endExtension

/-- The standard model has an elementary extension which is not conservative. Like every elementary
extension of the standard model, it is an end extension.
- [Kay91, Exercise 8.8] -/
theorem exists_not_isConservativeEmbedding_nat :
    ∃ (K : Type) (_ : ORingStructure K) (e : ℕ ≺ₑ[ℒₒᵣ] K), ¬IsConservativeEmbedding e.emb := by
  obtain ⟨S, hS⟩ : ∃ S : Set ℕ, ¬ℒₒᵣ-predicate (· ∈ S) := by
    by_contra h
    rw [not_exists_not] at h
    choose φ hφ using fun S ↦ (h S).definable
    apply Function.cantor_injective (Encodable.encode ∘ φ)
    intro S T hST
    replace hST : φ S = φ T := Encodable.encode_injective hST
    ext n
    exact (hφ S ![n]).symm.trans <| hST ▸ hφ T ![n]
  obtain ⟨K, _, _, e, a, rfl⟩ := exists_elementarySubstructure_mem_standardSystem ℕ S
  have h₁ {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (b : M) : ℒₒᵣ-predicate (· ∈ b) := by
    have h : ℒₒᵣ-relation[M] (· ∈ ·) := Defined.to_definable ⟨bit_defined.df⟩
    exact h.comp (.projection 0) (.const b)
  have h₂ (n : ℕ) : e n = n := by
    induction n with
    | zero => simp
    | succ n ih => simp [ih]
  let e' : ℕ ⊆ₑ K := .ofInitial e.emb <| by
    intro n y hy
    obtain ⟨m, rfl⟩ := eq_nat_of_lt_nat (hy.trans_eq (h₂ n))
    exact ⟨m, h₂ m⟩
  use K, inferInstance, ⟨e, ?_⟩
  · intro h
    exact hS <| (h _ (h₁ a)).of_iff fun n ↦ by simp [h₂]
  · intro h
    obtain ⟨b, rfl⟩ := h a
    apply hS
    rw [show e b = e' b from rfl, e'.codedSet_emb]
    simpa using h₁ b

end FFL.FirstOrder.Arithmetic
