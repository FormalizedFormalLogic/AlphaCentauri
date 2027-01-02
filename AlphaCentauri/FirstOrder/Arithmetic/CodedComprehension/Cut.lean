module

public import AlphaCentauri.FirstOrder.Arithmetic.CodedComprehension.Basic
public import AlphaCentauri.FirstOrder.Arithmetic.Model.Basic
/-! # Bounded induction in cuts of small elements under coded comprehension -/

@[expose] public section

namespace FFL.FirstOrder.Arithmetic

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace CodedComprehension

variable {N : Type*} [ORingStructure N] {n : ℕ}

/-- The tuple `⟨x₀, ⟨x₁, …, ⟨xₙ₋₁, 0⟩⟩⟩` for the pairing `squarePair`. -/
def tuple : {n : ℕ} → (Fin n → N) → N
  | 0, _ => 0
  | _ + 1, x => squarePair (x 0) (tuple (Fin.tail x))

@[simp]
lemma tuple_cons (z : N) (x : Fin n → N) : tuple (z :> x) = squarePair z (tuple x) := rfl

variable {I : ClosedCut N} {ξ : Type*} {ε : ξ → N} {c d : N}

lemma val_mem (hε : ∀ j, ε j ∈ I.carrier) (hc : c ∈ I.carrier) (t : Semiterm ℒₒᵣ ξ n) :
    t.val (fun _ ↦ c) ε ∈ I.carrier := by
  induction t with
  | bvar => exact hc
  | fvar j => exact hε j
  | func f v ih =>
    cases f
    · exact I.zero_mem
    · exact I.one_mem
    · exact I.add_mem (ih 0) (ih 1)
    · exact I.mul_mem (ih 0) (ih 1)

lemma squarePair_add_one_mem (hd : d ∈ I.carrier) (hc : c ∈ I.carrier) :
    squarePair d c + 1 ∈ I.carrier :=
  I.add_mem (I.add_mem (I.mul_mem (I.add_mem hd hc) (I.add_mem hd hc)) hd) I.one_mem

variable [N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]

lemma le_tuple (x : Fin n → N) (i : Fin n) : x i ≤ tuple x := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact le_squarePair_left _ _
    | succ i => exact (ih (Fin.tail x) i).trans (le_squarePair_right _ _)

lemma val_le_of_tuple_lt (t : Semiterm ℒₒᵣ ξ n) {x : Fin n → N} (h : tuple x < c) :
    t.val x ε ≤ t.val (fun _ ↦ c) ε :=
  Tarski.Structure.Monotone.term_monotone t (fun i ↦ (le_tuple x i).trans h.le) fun _ ↦ le_rfl

variable [N↓[ℒₒᵣ] ⊧* codedComprehension]

lemma exists_bvar (hc : Small c) (i : Fin n) :
    ∃ u, ∀ (y : N) (x : Fin n → N), squarePair y (tuple x) < c →
      (Mem (squarePair y (tuple x)) u ↔ y = x i) := by
  induction n generalizing c with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      obtain ⟨u, hu⟩ := exists_variableZero hc
      use u
      intro y x hy
      have h₁ : y < c := (le_squarePair_left _ _).trans_lt hy
      have h₂ : tuple (Fin.tail x) < c :=
        ((le_squarePair_right _ _).trans (le_squarePair_right _ _)).trans_lt hy
      rw [hu _ hy]
      simp only [tuple, squarePair_inj]
      constructor
      · rintro ⟨z, -, r, -, h, h', -⟩
        exact h.trans h'.symm
      · intro h
        exact ⟨y, h₁, _, h₂, rfl, h.symm, rfl⟩
    | succ i =>
      obtain ⟨u', hu'⟩ := ih hc i
      obtain ⟨u, hu⟩ := exists_variableShift hc u'
      use u
      intro y x hy
      have h₁ : squarePair y (tuple (Fin.tail x)) < c :=
        (squarePair_le_squarePair le_rfl (le_squarePair_right _ _)).trans_lt hy
      have h₂ := hu' y (Fin.tail x) h₁
      rw [Fin.tail] at h₂
      rw [hu _ hy, ← h₂]
      simp only [tuple, squarePair_inj]
      constructor
      · rintro ⟨z, -, w, -, r, -, ⟨rfl, rfl, rfl⟩, h⟩
        exact h
      · intro h
        exact ⟨y, (le_squarePair_left _ _).trans_lt hy, x 0,
          ((le_squarePair_left _ _).trans (le_squarePair_right _ _)).trans_lt hy, _,
          ((le_squarePair_right _ _).trans (le_squarePair_right _ _)).trans_lt hy,
          ⟨rfl, rfl, rfl⟩, h⟩

lemma exists_constantTerm (hc : Small c) (p : N) :
    ∃ u, ∀ (y : N) (x : Fin n → N), squarePair y (tuple x) < c →
      (Mem (squarePair y (tuple x)) u ↔ y = p) := by
  obtain ⟨u, hu⟩ := exists_constant hc p
  use u
  intro y x hy
  rw [hu _ hy]
  simp only [squarePair_inj]
  constructor
  · rintro ⟨r, -, h, -⟩
    exact h
  · intro h
    use tuple x
    exact ⟨(le_squarePair_right _ _).trans_lt hy, h, rfl⟩

section

variable (hI : ∀ x ∈ I.carrier, Small x) (hε : ∀ j, ε j ∈ I.carrier)
include hI hε

omit [N↓[ℒₒᵣ] ⊧* codedComprehension] in
private lemma exists_operationTerm (f : N → N → N) (t₁ t₂ : Semiterm ℒₒᵣ ξ n)
    (hf : ∀ {c : N}, Small c → ∀ d u v : N, ∃ w, ∀ e < c, Mem e w ↔ ∃ y < c, ∃ r < c, ∃ y₁ < d,
      ∃ y₂ < d, e = squarePair y r ∧ y = f y₁ y₂ ∧ Mem (squarePair y₁ r) u ∧
        Mem (squarePair y₂ r) v)
    (ih₁ : ∀ {c : N}, c ∈ I.carrier → ∃ u, ∀ (y : N) (x : Fin n → N), squarePair y (tuple x) < c →
      (Mem (squarePair y (tuple x)) u ↔ y = t₁.val x ε))
    (ih₂ : ∀ {c : N}, c ∈ I.carrier → ∃ u, ∀ (y : N) (x : Fin n → N), squarePair y (tuple x) < c →
      (Mem (squarePair y (tuple x)) u ↔ y = t₂.val x ε))
    (hc : c ∈ I.carrier) :
    ∃ u, ∀ (y : N) (x : Fin n → N), squarePair y (tuple x) < c →
      (Mem (squarePair y (tuple x)) u ↔ y = f (t₁.val x ε) (t₂.val x ε)) := by
  set d := t₁.val (fun _ ↦ c) ε + t₂.val (fun _ ↦ c) ε + 1
  have hd : d ∈ I.carrier :=
    I.add_mem (I.add_mem (val_mem hε hc t₁) (val_mem hε hc t₂)) I.one_mem
  obtain ⟨u₁, hu₁⟩ := ih₁ (squarePair_add_one_mem hd hc)
  obtain ⟨u₂, hu₂⟩ := ih₂ (squarePair_add_one_mem hd hc)
  obtain ⟨w, hw⟩ := hf (hI c hc) d u₁ u₂
  use w
  intro y x he
  have hr : tuple x < c := (le_squarePair_right _ _).trans_lt he
  have hlt {z : N} (hz : z < d) : squarePair z (tuple x) < squarePair d c + 1 :=
    lt_succ_iff_le.mpr (squarePair_le_squarePair hz.le hr.le)
  have h₁ : t₁.val x ε < d := lt_succ_iff_le.mpr <| (val_le_of_tuple_lt t₁ hr).trans le_self_add
  have h₂ : t₂.val x ε < d := lt_succ_iff_le.mpr <| (val_le_of_tuple_lt t₂ hr).trans le_add_self
  rw [hw _ he]
  simp only [squarePair_inj]
  constructor
  · rintro ⟨y', -, r, -, y₁, hy₁, y₂, hy₂, ⟨rfl, rfl⟩, rfl, hm₁, hm₂⟩
    rw [(hu₁ _ _ (hlt hy₁)).mp hm₁, (hu₂ _ _ (hlt hy₂)).mp hm₂]
  · intro h
    exact ⟨y, (le_squarePair_left _ _).trans_lt he, tuple x, hr, _, h₁, _, h₂, ⟨rfl, rfl⟩, h,
      (hu₁ _ _ (hlt h₁)).mpr rfl, (hu₂ _ _ (hlt h₂)).mpr rfl⟩

lemma exists_term (t : Semiterm ℒₒᵣ ξ n) (hc : c ∈ I.carrier) :
    ∃ u, ∀ (y : N) (x : Fin n → N), squarePair y (tuple x) < c →
      (Mem (squarePair y (tuple x)) u ↔ y = t.val x ε) := by
  induction t generalizing c with
  | bvar i => exact exists_bvar (hI c hc) i
  | fvar j => exact exists_constantTerm (hI c hc) (ε j)
  | func f v ih =>
    cases f
    · exact exists_constantTerm (hI c hc) 0
    · exact exists_constantTerm (hI c hc) 1
    · exact exists_operationTerm hI hε (· + ·) (v 0) (v 1) exists_addition (ih 0) (ih 1) hc
    · exact exists_operationTerm hI hε (· * ·) (v 0) (v 1) exists_multiplication (ih 0) (ih 1) hc

private lemma exists_relationAtom (R : N → N → Prop) (t₁ t₂ : Semiterm ℒₒᵣ ξ n)
    (hR : ∀ d u v : N, ∃ w, ∀ e < c, Mem e w ↔
      ∃ y₁ < d, ∃ y₂ < d, R y₁ y₂ ∧ Mem (squarePair y₁ e) u ∧ Mem (squarePair y₂ e) v)
    (hc : c ∈ I.carrier) :
    ∃ u, ∀ x : Fin n → N, tuple x < c → (Mem (tuple x) u ↔ R (t₁.val x ε) (t₂.val x ε)) := by
  set d := t₁.val (fun _ ↦ c) ε + t₂.val (fun _ ↦ c) ε + 1
  have hd : d ∈ I.carrier :=
    I.add_mem (I.add_mem (val_mem hε hc t₁) (val_mem hε hc t₂)) I.one_mem
  obtain ⟨u₁, hu₁⟩ := exists_term hI hε t₁ (squarePair_add_one_mem hd hc)
  obtain ⟨u₂, hu₂⟩ := exists_term hI hε t₂ (squarePair_add_one_mem hd hc)
  obtain ⟨w, hw⟩ := hR d u₁ u₂
  use w
  intro x he
  have hlt {z : N} (hz : z < d) : squarePair z (tuple x) < squarePair d c + 1 :=
    lt_succ_iff_le.mpr (squarePair_le_squarePair hz.le he.le)
  have h₁ : t₁.val x ε < d := lt_succ_iff_le.mpr <| (val_le_of_tuple_lt t₁ he).trans le_self_add
  have h₂ : t₂.val x ε < d := lt_succ_iff_le.mpr <| (val_le_of_tuple_lt t₂ he).trans le_add_self
  rw [hw _ he]
  constructor
  · rintro ⟨y₁, hy₁, y₂, hy₂, h, hm₁, hm₂⟩
    rwa [← (hu₁ _ _ (hlt hy₁)).mp hm₁, ← (hu₂ _ _ (hlt hy₂)).mp hm₂]
  · intro h
    exact ⟨_, h₁, _, h₂, h, (hu₁ _ _ (hlt h₁)).mpr rfl, (hu₂ _ _ (hlt h₂)).mpr rfl⟩

lemma exists_rel {k : ℕ} (r : Language.Rel ℒₒᵣ k) (v : Fin k → Semiterm ℒₒᵣ ξ n)
    (hc : c ∈ I.carrier) :
    ∃ u, ∀ x : Fin n → N, tuple x < c → (Mem (tuple x) u ↔ (Semiformula.rel r v).Eval x ε) := by
  match k, r with
  | 2, Language.Eq.eq =>
    have hR (d u v : N) : ∃ w, ∀ e < c, Mem e w ↔
        ∃ y₁ < d, ∃ y₂ < d, y₁ = y₂ ∧ Mem (squarePair y₁ e) u ∧ Mem (squarePair y₂ e) v := by
      obtain ⟨w, hw⟩ := exists_equality (hI c hc) d u v
      use w
      intro e he
      rw [hw e he]
      constructor
      · rintro ⟨y, hy, h₁, h₂⟩
        exact ⟨y, hy, y, hy, rfl, h₁, h₂⟩
      · rintro ⟨y, hy, _, -, rfl, h₁, h₂⟩
        use y
    simpa using exists_relationAtom hI hε (· = ·) (v 0) (v 1) hR hc
  | 2, Language.LT.lt =>
    simpa using exists_relationAtom hI hε (· < ·) (v 0) (v 1) (exists_lessThan (hI c hc)) hc

private lemma exists_ball (t : Semiterm ℒₒᵣ ξ n) {φ : Semiformula ℒₒᵣ ξ (n + 1)}
    (ih : ∀ {c : N}, c ∈ I.carrier →
      ∃ u, ∀ x : Fin (n + 1) → N, tuple x < c → (Mem (tuple x) u ↔ φ.Eval x ε))
    (hc : c ∈ I.carrier) :
    ∃ u, ∀ x : Fin n → N, tuple x < c →
      (Mem (tuple x) u ↔ ∀ z < t.val x ε, φ.Eval (z :> x) ε) := by
  set d := t.val (fun _ ↦ c) ε + 1
  have hd : d ∈ I.carrier := I.add_mem (val_mem hε hc t) I.one_mem
  have hc' := squarePair_add_one_mem hd hc
  obtain ⟨u₁, hu₁⟩ := exists_rel hI hε Language.LT.lt ![#0, Rew.bShift t] hc'
  obtain ⟨u₂, hu₂⟩ := exists_complement (hI _ hc') u₁
  obtain ⟨u₃, hu₃⟩ := ih hc'
  obtain ⟨u₄, hu₄⟩ := exists_union (hI _ hc') u₂ u₃
  obtain ⟨u, hu⟩ := exists_boundedForall (hI c hc) d u₄
  use u
  intro x he
  have h₁ : t.val x ε < d := lt_succ_iff_le.mpr (val_le_of_tuple_lt t he)
  have h₂ {z : N} (hz : z < d) :
      Mem (squarePair z (tuple x)) u₄ ↔ (z < t.val x ε → φ.Eval (z :> x) ε) := by
    have h : tuple (z :> x) < squarePair d c + 1 :=
      lt_succ_iff_le.mpr (squarePair_le_squarePair hz.le he.le)
    rw [← tuple_cons, hu₄ _ h, hu₂ _ h, hu₁ _ h, hu₃ _ h]
    simp [imp_iff_not_or]
  rw [hu _ he]
  constructor
  · intro h z hz
    exact (h₂ (hz.trans h₁)).mp (h z (hz.trans h₁)) hz
  · intro h z hz
    exact (h₂ hz).mpr (h z)

private lemma exists_bexs (t : Semiterm ℒₒᵣ ξ n) {φ : Semiformula ℒₒᵣ ξ (n + 1)}
    (ih : ∀ {c : N}, c ∈ I.carrier →
      ∃ u, ∀ x : Fin (n + 1) → N, tuple x < c → (Mem (tuple x) u ↔ φ.Eval x ε))
    (hc : c ∈ I.carrier) :
    ∃ u, ∀ x : Fin n → N, tuple x < c →
      (Mem (tuple x) u ↔ ∃ z < t.val x ε, φ.Eval (z :> x) ε) := by
  set d := t.val (fun _ ↦ c) ε + 1
  have hd : d ∈ I.carrier := I.add_mem (val_mem hε hc t) I.one_mem
  have hc' := squarePair_add_one_mem hd hc
  obtain ⟨u₁, hu₁⟩ := exists_rel hI hε Language.LT.lt ![#0, Rew.bShift t] hc'
  obtain ⟨u₂, hu₂⟩ := ih hc'
  obtain ⟨u₃, hu₃⟩ := exists_intersection (hI _ hc') u₁ u₂
  obtain ⟨u, hu⟩ := exists_boundedExists (hI c hc) d u₃
  use u
  intro x he
  have h₁ : t.val x ε < d := lt_succ_iff_le.mpr (val_le_of_tuple_lt t he)
  have h₂ {z : N} (hz : z < d) :
      Mem (squarePair z (tuple x)) u₃ ↔ z < t.val x ε ∧ φ.Eval (z :> x) ε := by
    have h : tuple (z :> x) < squarePair d c + 1 :=
      lt_succ_iff_le.mpr (squarePair_le_squarePair hz.le he.le)
    rw [← tuple_cons, hu₃ _ h, hu₁ _ h, hu₂ _ h]
    simp
  rw [hu _ he]
  constructor
  · rintro ⟨z, hz, hm⟩
    use z
    exact (h₂ hz).mp hm
  · rintro ⟨z, hz, h⟩
    use z
    exact ⟨hz.trans h₁, (h₂ (hz.trans h₁)).mpr ⟨hz, h⟩⟩

lemma exists_formula {φ : Semiformula ℒₒᵣ ξ n} (hφ : ℬ[<, ℒₒᵣ].Closure φ) (hc : c ∈ I.carrier) :
    ∃ u, ∀ x : Fin n → N, tuple x < c → (Mem (tuple x) u ↔ φ.Eval x ε) := by
  induction hφ generalizing c with
  | verum =>
    obtain ⟨u, hu⟩ := exists_falsity (hI c hc)
    obtain ⟨w, hw⟩ := exists_complement (hI c hc) u
    use w
    intro x he
    simpa [hw _ he] using hu _ he
  | falsum =>
    obtain ⟨u, hu⟩ := exists_falsity (hI c hc)
    use u
    intro x he
    simpa using hu _ he
  | rel r v => exact exists_rel hI hε r v hc
  | nrel r v =>
    obtain ⟨u, hu⟩ := exists_rel hI hε r v hc
    obtain ⟨w, hw⟩ := exists_complement (hI c hc) u
    use w
    intro x he
    rw [hw _ he, hu _ he]
    simp [Semiformula.eval_rel, Semiformula.eval_nrel]
  | and _ _ ih₁ ih₂ =>
    obtain ⟨u₁, hu₁⟩ := ih₁ hc
    obtain ⟨u₂, hu₂⟩ := ih₂ hc
    obtain ⟨w, hw⟩ := exists_intersection (hI c hc) u₁ u₂
    use w
    intro x he
    simp [hw _ he, hu₁ _ he, hu₂ _ he]
  | or _ _ ih₁ ih₂ =>
    obtain ⟨u₁, hu₁⟩ := ih₁ hc
    obtain ⟨u₂, hu₂⟩ := ih₂ hc
    obtain ⟨w, hw⟩ := exists_union (hI c hc) u₁ u₂
    use w
    intro x he
    simp [hw _ he, hu₁ _ he, hu₂ _ he]
  | ball hR ht _ ih =>
    obtain rfl := Set.mem_singleton_iff.mp hR
    obtain ⟨t, rfl⟩ := Rew.positive_iff.mp ht
    simpa using exists_ball hI hε t ih hc
  | bexs hR ht _ ih =>
    obtain rfl := Set.mem_singleton_iff.mp hR
    obtain ⟨t, rfl⟩ := Rew.positive_iff.mp ht
    simpa using exists_bexs hI hε t ih hc

end

@[elab_as_elim]
private lemma induction_of_closure (hI : ∀ x ∈ I.carrier, Small x) {motive : I.carrier → Prop}
    (definable : ∃ (φ : ArithmeticSemiformula ℕ 1) (v : ℕ → I.carrier),
      ℬ[<, ℒₒᵣ].Closure φ ∧ ∀ x, motive x ↔ φ.Eval ![x] v)
    (zero : motive 0) (succ : ∀ x, motive x → motive (x + 1)) (a : I.carrier) : motive a := by
  obtain ⟨φ, v, hφ, hmot⟩ := definable
  have h0 : φ.Eval ![0] v := (hmot 0).mp zero
  have hs (x : I.carrier) (h : φ.Eval ![x] v) : φ.Eval ![x + 1] v :=
    (hmot (x + 1)).mp (succ x ((hmot x).mpr h))
  apply (hmot a).mpr
  have h₁ (x : I.carrier) : φ.Eval ![x] v ↔ φ.Eval ![(x : N)] (I.endExtension.emb ∘ v) := by
    simpa [Matrix.comp_vecCons'', Matrix.empty_eq] using
      Bounding.bounded_absolute I.endExtension.emb hφ ![x] v
  by_contra ha
  obtain ⟨u, hu⟩ := exists_formula (ε := I.endExtension.emb ∘ v) hI (fun j ↦ (v j).property)
    (Bounding.Closure.neg hφ) (squarePair_add_one_mem a.property I.zero_mem)
  have h₂ {y : N} (hy : y ≤ a) :
      Mem (squarePair y 0) u ↔ ¬φ.Eval ![y] (I.endExtension.emb ∘ v) := by
    simpa [tuple] using hu ![y] (lt_succ_iff_le.mpr (squarePair_le_squarePair hy le_rfl))
  have ha' := (h₂ le_rfl).mpr ((h₁ a).not.mp ha)
  obtain ⟨y, hy, hmin⟩ := exists_least ha'
  have hya : y ≤ a := not_lt.mp fun h ↦ hmin _ h ha'
  have hyI : y ∈ I.carrier :=
    hya.lt_or_eq.elim (fun h ↦ I.mem_of_lt h a.property) fun h ↦ h ▸ a.property
  rcases eq_zero_or_pos y with rfl | hpos
  · exact (h₂ hya).mp hy ((h₁ 0).mp h0)
  obtain ⟨z, rfl⟩ := eq_succ_of_pos hpos
  have hz : z < z + 1 := lt_add_one z
  have hzI : z ∈ I.carrier := I.mem_of_lt hz hyI
  have h₃ := hs ⟨z, hzI⟩ <| (h₁ _).mpr <| not_not.mp <| (h₂ (hz.le.trans hya)).not.mp (hmin z hz)
  exact (h₂ hya).mp hy ((h₁ _).mp h₃)

/-- A closed cut consisting of elements satisfying `smallDef` in a model of `𝗣𝗔⁻` and the
closure conditions of coded sets is a model of `𝗜𝚫₀`. -/
theorem models_ISigma0_of_small (hI : ∀ x ∈ I.carrier, Small x) : I.carrier↓[ℒₒᵣ] ⊧* 𝗜𝚺₀ := by
  have : I.carrier↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := I.endExtension.models_peanoMinus
  apply Semantics.ModelsSet.union_iff.mpr
  and_intros
  · exact this
  · apply Semantics.ModelsSet.setOf_iff.mpr
    rintro _ ⟨φ, hφ, rfl⟩
    suffices ∀ v : ℕ → I.carrier, φ.Eval ![0] v → (∀ x, φ.Eval ![x] v → φ.Eval ![x + 1] v) →
        ∀ a, φ.Eval ![a] v by
      simpa [models_iff, Semiformula.eval_univCl, succInd, Semiformula.eval_substs] using this
    intro v h0 hs a
    induction a using induction_of_closure hI with
    | definable =>
      exact ⟨φ, v, Bounding.PrenexHierarchy.zero_iff_bounded.mp hφ, fun x ↦ Iff.rfl⟩
    | zero => exact h0
    | succ x ih => exact hs x ih

end CodedComprehension

end FFL.FirstOrder.Arithmetic
