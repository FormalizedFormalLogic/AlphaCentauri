import BoundedPrimes.CarryLaw

/-!
The column counts and carry machine together define genuine prefix sums in
arbitrary models of bounded induction. F takes an index and the entry value.
A takes the prefix length and the sum. Both may use parameters.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

def SumGraph (F : V → V → Prop) (k S K h : V) (d : ℕ) (b B m y : V) : Prop :=
  Readout (fun j => Column F k S K h B d j m) k S K h d b B y

/-- Extensional specification used by later calculations. -/
structure PrefixSum (F : V → V → Prop) (N B : V) (A : V → V → Prop) : Prop where
  total : ∀ m ≤ N, ∃! y, A m y
  zero : A 0 0
  next : ∀ m < N, ∀ x < B, F m x → ∀ y, A m y → A (m + 1) (y + x)

variable {F A : V → V → Prop} {S k K h b B N m y : V} {d : ℕ}

theorem PrefixSum.bound [𝚺ᴬ₀.DefinableRel A] (p : PrefixSum F N B A)
    (rows : Entries F N B) (hm : m ≤ N) (hy : A m y) : y ≤ m * B := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  suffices ∃ z ≤ m * B, A m z by
    obtain ⟨z, hz, h⟩ := this
    exact ((p.total m hm).unique hy h).le.trans hz
  clear hy
  revert hm
  induction m using ISigma0.succ_induction
  · definability
  case zero => exact fun _ => ⟨0, Arithmetic.zero_le _, p.zero⟩
  case succ m ih =>
    intro h
    have lt := succ_le_iff_lt.mp h
    obtain ⟨z, hz, hit⟩ := ih lt.le
    obtain ⟨v, ⟨hv, hf⟩, _⟩ := rows m lt
    refine ⟨_, ?_, p.next m lt v hv hf z hit⟩
    rw [add_mul, one_mul]
    exact (add_le_add_left hz v).trans (add_le_add_right hv.le _)

/-- Independence of all choices of short iteration witnesses and of the
algorithm, whenever the two graphs satisfy the same summation rules. -/
theorem PrefixSum.agree {A' : V → V → Prop}
    [𝚺ᴬ₀.DefinableRel A] [𝚺ᴬ₀.DefinableRel A']
    (p : PrefixSum F N B A) (q : PrefixSum F N B A') (rows : Entries F N B)
    (hm : m ≤ N) {y' : V} (hy : A m y) (hy' : A' m y') : y = y' := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  suffices ∃ z ≤ m * B, A m z ∧ A' m z by
    obtain ⟨z, _, h, h'⟩ := this
    exact ((p.total m hm).unique hy h).trans ((q.total m hm).unique h' hy')
  clear hy hy'
  revert hm
  induction m using ISigma0.succ_induction
  · definability
  case zero => exact fun _ => ⟨0, Arithmetic.zero_le _, p.zero, q.zero⟩
  case succ m ih =>
    intro h
    have lt := succ_le_iff_lt.mp h
    obtain ⟨z, _, hit, hit'⟩ := ih lt.le
    obtain ⟨v, ⟨hv, hf⟩, _⟩ := rows m lt
    have e := p.next m lt v hv hf z hit
    exact ⟨_, p.bound rows h e, e, q.next m lt v hv hf z hit'⟩

variable [𝚺ᴬ₀.DefinableRel F]

lemma columns_small (s : Short k S K h d N) (hm : m ≤ N) :
    SmallColumns (fun j => Column F k S K h B d j m) S := by
  intro j
  obtain ⟨z, hz, uniq⟩ := column_total (F := F) (B := B) s hm j
  exact ⟨z, ⟨hz.1, hz⟩, fun x hx => uniq x hx.2⟩

instance column_at_prefix [𝚺ᴬ₀.DefinableRel₃ (Column F k S K h B d)] (m : V) :
    𝚺ᴬ₀.DefinableRel (fun j => Column F k S K h B d j m) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  definability

/-- The nonstandard recurrence for long entries using only small states.
The uniformity hypothesis on columns is proved for every bounded input
formula by column_uniform. -/
theorem short_sum [𝚺ᴬ₀.DefinableRel₃ (Column F k S K h B d)]
    (s : Short k S K h d N) (r : Width k S K h d b B) (rows : Entries F N B) :
    PrefixSum F N B (SumGraph F k S K h d b B) := by
  constructor
  · intro m hm
    have sm := columns_small (F := F) (B := B) s hm
    obtain ⟨y, _, hy⟩ := readout_exists r sm
    exact ⟨y, hy, fun z hz => readout_unique r sm hz hy⟩
  · exact readout_zero r (columns_small s (Arithmetic.zero_le N)) (fun _ => count_zero s)
  · intro m hm x hx hf y hy
    have sm := columns_small (F := F) (B := B) s hm.le
    have sn := columns_small (F := F) (B := B) s (lt_iff_succ_le.mp hm)
    obtain ⟨y', _, hy'⟩ := readout_exists r sn
    have inc : ∀ j < b, ∀ z < S, Column F k S K h B d j m z →
        z + digit j x < S ∧ Column F k S K h B d j (m + 1) (z + digit j x) := by
      intro j _ z _ hz
      have step := column_next s rows hm hx hf hz
      exact ⟨step.1, step⟩
    have eq := readout_add r sm sn hx inc hy hy'
    rw [← eq]
    exact hy'

end FFL.FirstOrder.Arithmetic.BoundedPrimes
