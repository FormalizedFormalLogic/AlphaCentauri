import BoundedPrimes.Relativized.Columns
import BoundedPrimes.Relativized.Carry
import BoundedPrimes.Sum

/-! Prefix-sum recurrence and its numerical bound. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [Oracle V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] [V↓[lang] ⊧* scheme]

variable {F A : V → V → Prop} {S k K h b B N m y : V} {d : ℕ}

theorem prefix_bound [level.DefinableRel A] (p : PrefixSum F N B A)
    (rows : Entries F N B) (hm : m ≤ N) (hy : A m y) : y ≤ m * B := by
  suffices ∃ z ≤ m * B, A m z by
    obtain ⟨z, hz, h⟩ := this
    exact ((p.total m hm).unique hy h).le.trans hz
  clear hy
  revert hm
  induction m using succ_induction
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

variable [level.DefinableRel F]

lemma columns_small (s : Short k S K h d N) (hm : m ≤ N) :
    SmallColumns (fun j => Column F k S K h B d j m) S := by
  intro j
  obtain ⟨z, hz, uniq⟩ := column_total (F := F) (B := B) s hm j
  exact ⟨z, ⟨hz.1, hz⟩, fun x hx => uniq x hx.2⟩

instance column_at_prefix [level.DefinableRel₃ (Column F k S K h B d)] (m : V) :
    level.DefinableRel (fun j => Column F k S K h B d j m) := by
  definability

/-- The nonstandard recurrence for long entries using only small states.
The uniformity hypothesis on columns is proved for every bounded input
formula by column_uniform. -/
theorem short_sum [level.DefinableRel₃ (Column F k S K h B d)]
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

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized
