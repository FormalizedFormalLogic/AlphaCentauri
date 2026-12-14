import BoundedPrimes.Relativized.SumFormula
import BoundedPrimes.Relativized.Sum
import BoundedPrimes.PolySum

/-!
The power hypotheses for summation follow from explicit size bounds.
Each fixed pair of standard exponents gives a single bounded graph for
every prefix of a list with entries given by an oracle formula.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [Oracle V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

attribute [local simp] Semiformula.eval_ballLTSucc Semiformula.eval_bexsLTSucc
  eval_embed val_embed

private theorem bounded_builtin {n : ℕ} (φ : 𝚺ᴬ₀.Semisentence n) :
    ℬ[<, lang].Hierarchy 𝚺 0 (Semiformula.lMap embed (Rewriting.emb φ.val : ArithmeticSemiformula ℕ n)) :=
  lift_bounded (by simp)

section

variable [V↓[lang] ⊧* scheme]

def SumStatement (φ : Semiformula lang ℕ 2) (d : ℕ) (M : Type*)
    [ORingStructure M] [Oracle M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] : Prop :=
  ∀ (e : ℕ → M) (k S K h B b N : M),
    0 < h → Exponential k S → Exponential (k * h) K → Exponential b B →
    N < S → N ≤ h ^ (d + 1) → b ≤ h ^ (d + 1) →
    Entries (fun t v => φ.Eval ![t,v] e) N B →
    CorrectSum (fun t v => φ.Eval ![t,v] e)
      (SumGraph (fun t v => φ.Eval ![t,v] e) k S K h d b B) N B

theorem sum_statement {φ : Semiformula lang ℕ 2}
    (hφ : ℬ[<, lang].Hierarchy 𝚺 0 φ) (d : ℕ) : SumStatement φ d V := by
  intro e k S K h B b N hh hs hK hB hN hn hb rows
  have hf : level.DefinableRel (fun t v => φ.Eval ![t,v] e) :=
    Bounding.definableRel_of_hierarchy hφ e
  have hc := column_uniform hφ d k S K h B e
  have ha := sum_uniform d k S K h B b e hφ
  have s : Short k S K h d N := ⟨hh, hs, hK, hn, hN⟩
  have w : Width k S K h d b B := ⟨hh, hs, hK, hb, hB⟩
  have p := short_sum s w rows
  exact ⟨p, fun _ hm _ hy => prefix_bound p rows hm hy⟩

end

variable {a c : ℕ} {X N : V}

/-- Restrict the input graph using the first free variable X. -/
def restrictFormula (φ : Semiformula lang ℕ 2) (c : ℕ) :
    Semiformula lang ℕ 2 :=
  “t v. v < !((powerTerm (c + 1)).lMap embed) &0 ∧ !(Rew.shift ▹ φ) t v”

def polyFormula (φ : Semiformula lang ℕ 2) (a c : ℕ) :
    Semiformula lang ℕ 3 :=
  “X m y. ∃ H <⁺ X, !(Semiformula.lMap embed logDef.val) H X ∧ ∃ q <⁺ X, !(Semiformula.lMap embed sqrtDef.val) q H ∧
    ∃ w <⁺ X, ∃ S <⁺ X, ∃ K <⁺ X,
      (!(Semiformula.lMap embed exponentialDef.val) H w ∧ !(Semiformula.lMap embed exponentialDef.val) q S ∧ !(Semiformula.lMap embed exponentialDef.val) (q * q) K) ∧
      !(expose (sumFormula (restrictFormula φ c) (rounds a)))
        X q S K q (!((powerTerm (c + 1)).lMap embed) (2 * w)) ((H + 1) * ↑(c + 1)) m y”

variable {φ : Semiformula lang ℕ 2}

lemma restrict_bounded (hφ : ℬ[<, lang].Hierarchy 𝚺 0 φ) (c : ℕ) :
    ℬ[<, lang].Hierarchy 𝚺 0 (restrictFormula φ c) := by
  simp [restrictFormula, hφ]

theorem poly_bounded (hφ : ℬ[<, lang].Hierarchy 𝚺 0 φ) (a c : ℕ) :
    ℬ[<, lang].Hierarchy 𝚺 0 (polyFormula φ a c) := by
  simp [polyFormula, bounded_builtin, sum_bounded (restrict_bounded hφ c)]

lemma restrict_eval (φ : Semiformula lang ℕ 2) (c : ℕ) (X : V) (e : ℕ → V) :
    (fun t v => (restrictFormula φ c).Eval ![t,v] (X :>ₙ e)) =
      Restrict (fun t v => φ.Eval ![t,v] e) (X ^ (c + 1)) := by
  funext t v
  simp [restrictFormula, Semiterm.val_substs, val_powerTerm, Restrict]

theorem eval_polyFormula (φ : Semiformula lang ℕ 2) (a c : ℕ)
    (X m y : V) (e : ℕ → V) :
    (polyFormula φ a c).Eval ![X,m,y] e ↔
      PolySum (fun t v => φ.Eval ![t,v] e) a c X m y := by
  have sq : √(log X) ≤ X := (sqrt_le_self _).trans (log_le_self _)
  simp [polyFormula, lt_succ_iff_le, Semiterm.val_substs, val_powerTerm, Matrix.comp_vecCons'',
    eval_expose, eval_sumFormula, restrict_eval, PolySum, Sizes, radix, wordLength, sq, numeral_eq_natCast]

theorem poly_uniform (hφ : ℬ[<, lang].Hierarchy 𝚺 0 φ) (a c : ℕ) (X : V) (e : ℕ → V) :
    level.DefinableRel (PolySum (fun t v => φ.Eval ![t,v] e) a c X) := by
  let ψ : Semiformula lang ℕ 2 := “m y. !(Rew.shift ▹ polyFormula φ a c) &0 m y”
  have hd : ℬ[<, lang].Hierarchy 𝚺 0 ψ := by simp [ψ, poly_bounded hφ]
  apply (Bounding.definableRel_of_hierarchy hd (X :>ₙ e)).of_iff
  intro v
  simp [ψ, eval_polyFormula]

theorem poly_correct [V↓[lang] ⊧* scheme] (hφ : ℬ[<, lang].Hierarchy 𝚺 0 φ) (e : ℕ → V)
    (pos : 0 < X) (big : (cutoff a c : V) ≤ log X) (hn : N ≤ (log X) ^ a)
    (rows : Entries (fun t v => φ.Eval ![t,v] e) N (X ^ (c + 1))) :
    CorrectSum (fun t v => φ.Eval ![t,v] e)
      (PolySum (fun t v => φ.Eval ![t,v] e) a c X) N (X ^ (c + 1)) := by
  obtain ⟨w, _, S, _, K, _, sz⟩ := sizes_exist pos
  obtain ⟨s, r, bound⟩ := sum_sizes big hn sz
  have ev := restrict_eval φ c X e
  have inputs := restrict_entries rows bound
  rw [← ev] at inputs
  have p := sum_statement (restrict_bounded hφ c) (rounds a) (X :>ₙ e)
    (radix X) S K (radix X) _ _ N s.positive s.states s.record r.word s.room s.steps r.steps inputs
  rw [ev] at p
  have q : PrefixSum _ _ _ (PolySum (fun t v => φ.Eval ![t,v] e) a c X) :=
    (p.1.of_restrict bound).transfer (polySum_iff sz pos)
  have := poly_uniform hφ a c X e
  exact ⟨q, fun _ hm _ hy => prefix_bound q rows hm hy⟩

def polySpec (φ : Semiformula lang ℕ 2) (ψ : Semiformula lang ℕ 3)
    (a c : ℕ) : Formula lang ℕ :=
  “∀ X, ∀ N, ∀ H, !(Semiformula.lMap embed logDef.val) H X → 0 < X → ↑(cutoff a c) < H + 1 →
    N < (!((powerTerm a).lMap embed) H) + 1 →
    (∀ t < N, ∃ v < (!((powerTerm (c + 1)).lMap embed) X), !φ t v ∧
      ∀ w < (!((powerTerm (c + 1)).lMap embed) X), !φ t w → w = v) →
    ((∀ m <⁺ N, ∃ y, !ψ X m y ∧ ∀ z, !ψ X m z → z = y) ∧
      !ψ X 0 0 ∧
      ∀ m < N, ∀ v < (!((powerTerm (c + 1)).lMap embed) X), !φ m v →
        ∀ y, !ψ X m y → !ψ X (m + 1) (y + v)) ∧
    ∀ m <⁺ N, ∀ y, !ψ X m y → y < m * (!((powerTerm (c + 1)).lMap embed) X) + 1”

def polySentence (φ : Semiformula lang ℕ 2) (a c : ℕ) : Sentence lang :=
  .univCl (polySpec φ (polyFormula φ a c) a c)

def PolyStatement (φ : Semiformula lang ℕ 2) (a c : ℕ) (M : Type*)
    [ORingStructure M] [Oracle M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₀] : Prop :=
  ∀ (e : ℕ → M) (X N : M), 0 < X → (cutoff a c : M) ≤ log X → N ≤ (log X) ^ a →
    Entries (fun t v => φ.Eval ![t,v] e) N (X ^ (c + 1)) →
    CorrectSum (fun t v => φ.Eval ![t,v] e)
      (PolySum (fun t v => φ.Eval ![t,v] e) a c X) N (X ^ (c + 1))

theorem models_polySentence_iff (φ : Semiformula lang ℕ 2) (a c : ℕ) :
    V↓[lang] ⊧ polySentence φ a c ↔ PolyStatement φ a c V := by
  simp [models_iff, Semiformula.eval_univCl, polySentence, polySpec, PolyStatement,
    Semiterm.val_substs, val_powerTerm, numeral_eq_natCast, eval_polyFormula,
    Entries, CorrectSum, prefix_iff, ExistsUnique, and_assoc, le_iff_lt_succ]

theorem poly_provable {φ : Semiformula lang ℕ 2}
    (hφ : ℬ[<, lang].Hierarchy 𝚺 0 φ) (a c : ℕ) :
    theory ⊢ polySentence φ a c := by
  simp only [provable_iff, models_polySentence_iff]
  intro V _ _ _ _ e X N pos big hn rows
  exact poly_correct hφ e pos big hn rows

end FFL.FirstOrder.Arithmetic.BoundedPrimes.Relativized
