import BoundedPrimes.Relativized.Designs

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

set_option linter.unusedSectionVars false

section SlotFormula

attribute [local simp] Semiformula.eval_ballLTSucc Semiformula.eval_bexsLTSucc eval_embed

private theorem built {n : ℕ} (φ : 𝚺ᴬ₀.Semisentence n) :
    ℬ[<, lang].Hierarchy 𝚺 0 (Semiformula.lMap embed (Rewriting.emb φ.val : ArithmeticSemiformula ℕ n)) :=
  lift_bounded (by simp)

attribute [local simp] built

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

def dropFormula : Semiformula lang ℕ 3 :=
  “y z i. (∃ u <⁺ z, !(Semiformula.lMap embed exponentialDef.val) i u ∧ !(Semiformula.lMap embed divDef.val) y z u) ∨
    ((¬∃ u <⁺ z, !(Semiformula.lMap embed exponentialDef.val) i u) ∧ y = 0)”

def symbolFormula : Semiformula lang ℕ 5 :=
  “y k Q z i. ∃ v <⁺ z, !dropFormula v z (k*i) ∧ !(Semiformula.lMap embed remDef.val) y v Q”

def equalSymbol : Semiformula lang ℕ 5 :=
  “k Q x y i. ∃ v <⁺ x, !symbolFormula v k Q x i ∧ !symbolFormula v k Q y i”

def agreeBit : Semiformula lang ℕ 2 :=
  “i v. (v = 1 ∧ !equalSymbol &0 &1 &2 &3 i) ∨
    (v = 0 ∧ ¬!equalSymbol &0 &1 &2 &3 i)”

theorem symbol_bounded : ℬ[<, lang].Hierarchy 𝚺 0 symbolFormula := by
  simp [symbolFormula, dropFormula, Bounding.Hierarchy.pi_zero_iff_sigma_zero]

theorem agreeBit_bounded : ℬ[<, lang].Hierarchy 𝚺 0 agreeBit := by
  simp [agreeBit, equalSymbol, symbol_bounded, Bounding.Hierarchy.pi_zero_iff_sigma_zero]

lemma drop_le (z i : V) : dropBits z i ≤ z := by
  rcases (drop_graph z i _).mp rfl with ⟨_, _, _, eq⟩ | ⟨_, eq⟩ <;> simp [eq]

lemma slot_le (k Q z i : V) : slot k Q z i ≤ z :=
  (mod_le _ _).trans (drop_le z (k*i))

lemma eval_dropFormula (v : Fin 3 → V) (env : ℕ → V) :
    dropFormula.Eval v env ↔ v 0 = dropBits (v 1) (v 2) := by
  simp [dropFormula, Semiformula.eval_substs, drop_graph, ShiftValue, lt_succ_iff_le]

theorem eval_symbolFormula (v : Fin 5 → V) (env : ℕ → V) :
    symbolFormula.Eval v env ↔ v 0 = slot (v 1) (v 2) (v 3) (v 4) := by
  simp [symbolFormula, Semiformula.eval_substs, eval_dropFormula, slot, drop_le, lt_succ_iff_le]

lemma eval_equalSymbol (v : Fin 5 → V) (env : ℕ → V) :
    equalSymbol.Eval v env ↔ Agrees (v 0) (v 1) (v 2) (v 3) (v 4) := by
  simp [equalSymbol, Semiformula.eval_substs, eval_symbolFormula, Agrees, lt_succ_iff_le]
  intro h
  rw [h]
  exact slot_le _ _ _ _

theorem eval_agreeBit (k Q x y i v : V) (env : ℕ → V) :
    agreeBit.Eval ![i,v] (k :>ₙ Q :>ₙ x :>ₙ y :>ₙ env) ↔
      v = truthBit (Agrees k Q x y i) := by
  by_cases h : Agrees k Q x y i <;>
    simp [agreeBit, eval_equalSymbol, Semiformula.eval_substs, truthBit, h]

end SlotFormula

section CountFormula

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {a : ℕ} {X w : V} {P : V → Prop}

section
variable {F A : V → V → Prop} {B N m y : V}

theorem prefix_agree {A' : V → V → Prop}
    [Relativized.level.DefinableRel A] [Relativized.level.DefinableRel A']
    (p : PrefixSum F N B A) (q : PrefixSum F N B A') (rows : Entries F N B)
    (hm : m ≤ N) {y' : V} (hy : A m y) (hy' : A' m y') : y = y' := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  suffices ∃ z ≤ m * B, A m z ∧ A' m z by
    obtain ⟨z, _, h, h'⟩ := this
    exact ((p.total m hm).unique hy h).trans ((q.total m hm).unique h' hy')
  clear hy hy'
  revert hm
  induction m using Relativized.succ_induction
  · definability
  case zero => exact fun _ => ⟨0, Arithmetic.zero_le _, p.zero, q.zero⟩
  case succ m ih =>
    intro h
    have lt := succ_le_iff_lt.mp h
    obtain ⟨z, _, hit, hit'⟩ := ih lt.le
    obtain ⟨v, ⟨hv, hf⟩, _⟩ := rows m lt
    have e := p.next m lt v hv hf z hit
    exact ⟨_, prefix_bound p rows h e, e, q.next m lt v hv hf z hit'⟩

end

/-- The algorithmic sum graph for an indicator agrees with CountOf. -/
theorem counted_iff [Relativized.level.DefinablePred P]
    {φ : Semiformula lang ℕ 2} (hφ : ℬ[<, lang].Hierarchy 𝚺 0 φ)
    (env : ℕ → V) (eq : ∀ i v, φ.Eval ![i,v] env ↔ v = truthBit (P i))
    (h : CountRoom X a) (short : w ≤ (log X)^a) (u : V) :
    PolySum (fun i v => φ.Eval ![i,v] env) a 0 X w u ↔ CountOf w P u := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have input : Entries (fun i v => φ.Eval ![i,v] env) w (X^(0+1 : ℕ)) := by
    intro i _
    exact ⟨_, ⟨h.bit (P i), (eq i _).mpr rfl⟩, fun _ e => (eq i _).mp e.2⟩
  have core := (poly_correct hφ env h.pos (cutoff_step (c := 0) h.cutoff_le) short input).1
  have := poly_uniform hφ a 0 X env
  obtain ⟨_, ⟨R, hr, rfl⟩, _⟩ := count_exists (P := P) h short
  have := hr.bounded
  have := hr.formula
  have dr : Relativized.level.DefinableRel (fun i v => v = R i) := by definability
  have alt : PrefixSum (fun i v => φ.Eval ![i,v] env) w (X^(0+1 : ℕ)) (fun i v => v = R i) := by
    refine ⟨fun i _ => ⟨R i, rfl, fun _ e => e⟩, hr.zero.symm, ?_⟩
    rintro i hi x _ hit _ rfl
    rw [hr.next i hi, (eq i x).mp hit]
  have same (y : V) (hy : PolySum (fun i v => φ.Eval ![i,v] env) a 0 X w y) : y = R w :=
    prefix_agree core alt input le_rfl hy rfl
  constructor
  · intro hu
    rw [same _ hu]
    exact hr.sums
  · intro hu
    obtain ⟨y, hy⟩ := (core.total w le_rfl).exists
    rwa [Sums.unique hu hr.sums, ← same _ hy]

def agreementFormula (a : ℕ) : Semiformula lang ℕ 7 :=
  “k Q x y X w u. !(expose (expose (expose (expose (polyFormula agreeBit a 0)))))
    y x Q k X w u”

theorem agreement_bounded (a : ℕ) : ℬ[<, lang].Hierarchy 𝚺 0 (agreementFormula a) := by
  simp [agreementFormula, poly_bounded agreeBit_bounded]

theorem eval_agreementFormula (h : CountRoom X a) (short : w ≤ (log X)^a)
    (k Q x y u : V) (env : ℕ → V) :
    (agreementFormula a).Eval ![k,Q,x,y,X,w,u] env ↔ CountOf w (Agrees k Q x y) u := by
  simp only [agreementFormula, Semiformula.eval_substs]
  simpa [eval_expose, eval_polyFormula, Matrix.comp_vecCons''] using
    counted_iff (P := Agrees k Q x y) agreeBit_bounded
      (k :>ₙ Q :>ₙ x :>ₙ y :>ₙ env) (fun i v => eval_agreeBit k Q x y i v env) h short u

end CountFormula

section ListFormula

attribute [local simp] Semiformula.eval_ballLTSucc Semiformula.eval_bexsLTSucc

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {a : ℕ} {X k Q w n B e z : V}

def ListOK (k Q w n B e z : V) : Prop :=
  ∀ j < n, ∀ l < j, ∃ u < e, CountOf w
    (Agrees k Q (slot (k*w) B z l) (slot (k*w) B z j)) u

def listFormula (a : ℕ) : Semiformula lang ℕ 8 :=
  “X k Q w n B e z. ∀ j < n, ∀ l < j, ∃ u < e,
    ∃ x <⁺ z, !symbolFormula x (k*w) B z l ∧
    ∃ y <⁺ z, !symbolFormula y (k*w) B z j ∧
    !(agreementFormula a) k Q x y X w u”

theorem list_bounded (a : ℕ) : ℬ[<, lang].Hierarchy 𝚺 0 (listFormula a) := by
  simp [listFormula, symbol_bounded, agreement_bounded]

theorem eval_listFormula (h : CountRoom X a) (short : w ≤ (log X)^a)
    (k Q n B e z : V) (env : ℕ → V) :
    (listFormula a).Eval ![X,k,Q,w,n,B,e,z] env ↔ ListOK k Q w n B e z := by
  simp [listFormula, Semiformula.eval_substs, Matrix.comp_vecCons'', eval_symbolFormula, slot_le, lt_succ_iff_le,
    eval_agreementFormula h short, ListOK]

theorem list_definable (h : CountRoom X a) (short : w ≤ (log X)^a) (k Q n B e : V) :
    Relativized.level.DefinablePred (ListOK k Q w n B e) := by
  let ψ : Semiformula lang ℕ 1 := “z. !(listFormula a) &0 &1 &2 &3 &4 &5 &6 z”
  have hd : ℬ[<, lang].Hierarchy 𝚺 0 ψ := by simp [ψ, list_bounded]
  let env : ℕ → V := X :>ₙ k :>ₙ Q :>ₙ w :>ₙ n :>ₙ B :>ₙ e :>ₙ (fun _ => 0)
  apply (Bounding.definablePred_of_hierarchy hd env).of_iff
  intro v
  have E₀ : env 0 = X := rfl
  have E₁ : env 1 = k := rfl
  have E₂ : env 2 = Q := rfl
  have E₃ : env 3 = w := rfl
  have E₄ : env 4 = n := rfl
  have E₅ : env 5 = B := rfl
  have E₆ : env 6 = e := rfl
  simp [ψ, Semiformula.eval_substs, Matrix.comp_vecCons'', E₀, E₁, E₂, E₃, E₄, E₅, E₆, eval_listFormula h short]

lemma common_iff_agree (hq : Exponential k Q) (j l : V) {i : V} (hi : i < w) :
    Common (wordSets k Q w B z) w j l i ↔
      Agrees k Q (slot (k*w) B z l) (slot (k*w) B z j) i := by
  constructor
  · rintro ⟨v, _, h⟩
    unfold wordSets graphSet at h
    obtain ⟨rfl, e'⟩ := (graph_eq (slot_lt hq _ _) (slot_lt hq _ _)).mp h
    exact e'
  · intro h
    refine ⟨i, hi, ?_⟩
    exact congrArg (fun y => i*Q+y) h

theorem list_iff_design (hq : Exponential k Q) :
    ListOK k Q w n B e z ↔ Design n w (w*Q) e (wordSets k Q w B z) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  constructor
  · intro ok
    let f := fun j => slot k Q (slot (k*w) B z j)
    have d : Graph₂ f := by unfold f; definability
    have := d.1
    have := d.2
    exact graph_design (f := f) (fun _ _ _ _ => slot_lt hq _ _) ok
  · intro good j hj l hl
    obtain ⟨u, hu, count⟩ := good.small j hj l hl
    exact ⟨u, hu, Sums.congr count (fun _ hi =>
      congrArg truthBit (propext (common_iff_agree hq j l hi)))⟩

end ListFormula

section ChooseDesign

attribute [local simp] Semiformula.eval_ballLTSucc Semiformula.eval_bexsLTSucc eval_embed built

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {a : ℕ} {X k Q w n B e z : V}

def Chosen (X k Q w n e B z : V) : Prop :=
  B ≤ X ∧ Exponential (k*w) B ∧
  (∃ T ≤ X, Exponential (k*w*n) T ∧ z < T) ∧
  ListOK k Q w n B e z ∧ ∀ y < z, ¬ListOK k Q w n B e y

def chosenFormula (a : ℕ) : Semiformula lang ℕ 8 :=
  “X k Q w n e B z. B < X + 1 ∧ !(Semiformula.lMap embed exponentialDef.val) (k*w) B ∧
    (∃ T <⁺ X, !(Semiformula.lMap embed exponentialDef.val) (k*w*n) T ∧ z < T) ∧
    !(listFormula a) X k Q w n B e z ∧
    ∀ y < z, ¬!(listFormula a) X k Q w n B e y”

theorem chosen_bounded (a : ℕ) : ℬ[<, lang].Hierarchy 𝚺 0 (chosenFormula a) := by
  simp [chosenFormula, list_bounded, Bounding.Hierarchy.pi_zero_iff_sigma_zero]

theorem eval_chosenFormula (h : CountRoom X a) (short : w ≤ (log X)^a)
    (k Q n e B z : V) (env : ℕ → V) :
    (chosenFormula a).Eval ![X,k,Q,w,n,e,B,z] env ↔ Chosen X k Q w n e B z := by
  simp [chosenFormula, Semiformula.eval_substs, Matrix.comp_vecCons'',
    eval_listFormula h short, Chosen, le_iff_lt_succ]

theorem Chosen.unique {C y : V} (h : Chosen X k Q w n e B z)
    (g : Chosen X k Q w n e C y) : C = B ∧ y = z := by
  have eq := g.2.1.uniq h.2.1
  subst C
  exact ⟨rfl, le_antisymm (le_of_not_gt (fun l => g.2.2.2.2 _ l h.2.2.2.1))
    (le_of_not_gt (fun l => h.2.2.2.2 _ l g.2.2.2.1))⟩

theorem Chosen.design (h : Chosen X k Q w n e B z) (hq : Exponential k Q) :
    Design n w (w*Q) e (wordSets k Q w B z) :=
  (list_iff_design hq).mp h.2.2.2.1

theorem choose_design {p : ℕ} {L : V} (room : CountRoom X (2*p)) (kp : 0 < k)
    (hq : Exponential k Q) (sz : FirstSizes X L n w k Q e p) :
    w ≤ (log X)^(2*p) ∧
    ∃ B ≤ X, ∃ z < X, Chosen X k Q w n e B z ∧
      ∀ C ≤ X, ∀ y < X, Chosen X k Q w n e C y → C = B ∧ y = z := by
  obtain ⟨B, hb, bound, T, lt, ht, v, lv, good⟩ := sz.codes
  have short : w ≤ (log X)^(2*p) :=
    (le_mul_self_of_pos_left kp).trans (hb.lt.le.trans bound)
  have lim := (short_lt room.pos room.cutoff_le bound).le
  have d := list_definable room short k Q n B e
  obtain ⟨z, hz, least⟩ := Relativized.least_number d (x := v) ((list_iff_design hq).mpr good)
  have l : z < T := lt_of_le_of_lt (le_of_not_gt (fun h => least v h
    ((list_iff_design hq).mpr good))) lv
  have chosen : Chosen X k Q w n e B z := ⟨lim, hb, ⟨T, lt, ht, l⟩, hz, least⟩
  exact ⟨short, B, lim, z, lt_of_lt_of_le l lt, chosen, fun _ _ _ _ => chosen.unique⟩

end ChooseDesign

section PositionFormula

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [Oracle V] [V↓[lang] ⊧* scheme]

variable {a : ℕ} {X k Q w n B e z : V}

/-- Inputs of the first pass made available at one common scale. -/
structure InitialPass (X k Q n w e B z S N : V) (a : ℕ) : Prop where
  room : CountRoom X a
  chosen : Chosen X k Q w n e B z
  design : Design n w (w*Q) e (wordSets k Q w B z)
  seed : Exponential (w*Q) S
  short : S ≤ (log X)^a
  output : Exponential n N
  output_le : N ≤ X
  width : w ≤ (log X)^a
  masks : ∃ M ≤ S, Exponential w M

/-- The mask space and output space are supplied by available powers. -/
theorem initial_pass (K : ℕ) (big : (firstThreshold K : V) ≤ log X)
    (base : ceilingLog (log X) ≤ w) (wide : w ≤ (K : V)*ceilingLog (log X))
    (hn : 1 ≤ n) (size : n^3 ≤ log X) :
    ∃ B z S N, InitialPass X (firstBits K : V) (firstAlphabet K : V) n w
      (ceilingLog (log X)/4) B z S N (2*firstScale K) := by
  obtain ⟨room, sz⟩ := first_design K big base wide hn size
  have pos : 0 < (firstBits K : V) := by
    simp only [firstBits, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    exact mul_pos (lt_of_lt_of_le zero_lt_two le_add_self) (mul_pos zero_lt_four zero_lt_two)
  have hq := standard_power (V := V) (firstBits K)
  obtain ⟨short, B, _, z, _, chosen, _⟩ := choose_design room pos hq sz
  obtain ⟨S, ps, ls⟩ := sz.seeds
  obtain ⟨U, lu, pu, _⟩ := log_pos room.pos
  obtain ⟨N, ⟨ln, pn⟩, _⟩ := power_initial_segment pu (cube_lengths hn size).1
  obtain ⟨M, ⟨lm, pm⟩, _⟩ := power_initial_segment ps (le_mul_self_of_pos_right hq.range_pos)
  exact ⟨B, z, S, N, room, chosen, chosen.design hq, ps, ls, pn, ln.trans lu,
    short, M, lm, pm⟩

end PositionFormula

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized.Proof
