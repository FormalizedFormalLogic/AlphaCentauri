module

public import AlphaCentauri.FirstOrder.Arithmetic.Intuitionistic.Bootstrapping.Syntax.Functions
public import AlphaCentauri.FirstOrder.Syntax.Intuitionistic.Coding
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Coding

/-!
# Gödel quotes of intuitionistic formulas

The code of an intuitionistic formula and of its terms inside a model of `𝗜𝚺₁`, its commutation with
rewritings, its agreement with the external Gödel number, and substitution of numerals into codes.
-/

@[expose] public section

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

open Encodable FFL FirstOrder Arithmetic Bootstrapping

namespace FFL.FirstOrder.Semiterm

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.Encodable] [L.LORDefinable]

@[simp, grind .]
lemma quote_isSemiterm {n : ℕ} (t : SyntacticSemiterm L n) : IsSemiterm L ↑n (⌜t⌝ : V) := by
  simp [quote_def]

@[simp, grind .]
lemma quote_isSemiterm₀ (t : SyntacticTerm L) : IsTerm L (⌜t⌝ : V) := by
  simpa using quote_isSemiterm (V := V) t

@[simp, grind .]
lemma quote_isSemiterm₁ (t : SyntacticSemiterm L 1) : IsSemiterm L 1 (⌜t⌝ : V) := by
  simpa using quote_isSemiterm (V := V) t

end FFL.FirstOrder.Semiterm

namespace FFL.FirstOrder.Semiformulaᵢ

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.Encodable] [L.LORDefinable]

variable (V) in
noncomputable def quote {n} : Semipropositionᵢ L n → V
  | rel (arity := k) R v =>
    ^rel ↑k ⌜R⌝ (SemitermVec.val fun i ↦ (⌜v i⌝ : Bootstrapping.Semiterm V L n))
  |       ⊥ => ^⊥
  |   φ ⋏ ψ => quote φ ^⋏ quote ψ
  |   φ ⋎ ψ => quote φ ^⋎ quote ψ
  |   φ 🡒 ψ => quote φ ^🡒 quote ψ
  |    ∀¹ φ => ^∀ (quote φ)
  |    ∃¹ φ => ^∃ (quote φ)

noncomputable instance {n} : GödelQuote (Semipropositionᵢ L n) V where
  quote := quote V

variable {n m : ℕ}

@[simp, grind =]
lemma quote_rel {k} (R : L.Rel k) (v : Fin k → SyntacticSemiterm L n) :
    (⌜rel R v⌝ : V) = ^rel ↑k ⌜R⌝
      (SemitermVec.val fun i ↦ (⌜v i⌝ : Bootstrapping.Semiterm V L n)) := rfl

@[simp, grind =]
lemma quote_falsum : (⌜(⊥ : Semipropositionᵢ L n)⌝ : V) = ^⊥ := rfl

@[simp, grind =]
lemma quote_and (φ ψ : Semipropositionᵢ L n) : (⌜φ ⋏ ψ⌝ : V) = ⌜φ⌝ ^⋏ ⌜ψ⌝ := rfl

@[simp, grind =]
lemma quote_or (φ ψ : Semipropositionᵢ L n) : (⌜φ ⋎ ψ⌝ : V) = ⌜φ⌝ ^⋎ ⌜ψ⌝ := rfl

@[simp, grind =]
lemma quote_imp (φ ψ : Semipropositionᵢ L n) : (⌜φ 🡒 ψ⌝ : V) = ⌜φ⌝ ^🡒 ⌜ψ⌝ := rfl

@[simp, grind =]
lemma quote_all (φ : Semipropositionᵢ L (n + 1)) : (⌜∀¹ φ⌝ : V) = ^∀ ⌜φ⌝ := rfl

@[simp, grind =]
lemma quote_exs (φ : Semipropositionᵢ L (n + 1)) : (⌜∃¹ φ⌝ : V) = ^∃ ⌜φ⌝ := rfl

@[simp, grind =]
lemma quote_verum : (⌜(⊤ : Semipropositionᵢ L n)⌝ : V) = ^⊥ ^🡒 ^⊥ := rfl

@[simp, grind =]
lemma quote_neg (φ : Semipropositionᵢ L n) : (⌜∼φ⌝ : V) = ⌜φ⌝ ^🡒 ^⊥ := rfl

@[simp, grind .]
lemma quote_isSemiformulaᵢ (φ : Semipropositionᵢ L n) : IsSemiformulaᵢ L ↑n (⌜φ⌝ : V) := by
  induction φ using rec' <;> simp_all

@[simp, grind .]
lemma quote_isSemiformulaᵢ₀ (φ : Propositionᵢ L) : IsSemiformulaᵢ L 0 (⌜φ⌝ : V) := by
  simpa using quote_isSemiformulaᵢ (V := V) φ

@[simp, grind .]
lemma quote_isSemiformulaᵢ₁ (φ : Semipropositionᵢ L 1) : IsSemiformulaᵢ L 1 (⌜φ⌝ : V) := by
  simpa using quote_isSemiformulaᵢ (V := V) φ

@[simp, grind .]
lemma quote_isUFormulaᵢ (φ : Semipropositionᵢ L n) : IsUFormulaᵢ L (⌜φ⌝ : V) :=
  (quote_isSemiformulaᵢ φ).isUFormulaᵢ

lemma quote_shift (φ : Semipropositionᵢ L n) :
    (⌜Rewriting.shift φ⌝ : V) = shiftᵢ L ⌜φ⌝ := by
  induction φ using rec'
  case hRel n k R v =>
    have h : (fun i ↦ (⌜Rew.shift (v i)⌝ : Bootstrapping.Semiterm V L n)) =
        Bootstrapping.Semiterm.shift⨟ (fun i ↦ ⌜v i⌝) := by
      funext i; exact Semiterm.typed_quote_shift (v i)
    rw [rew_rel, quote_rel, quote_rel, h, SemitermVec.val_shift,
      shiftᵢ_rel (by simp) (by simp)]
  all_goals simp [*]

lemma quote_subst (w : Fin n → SyntacticSemiterm L m) (φ : Semipropositionᵢ L n) :
    (⌜φ ⇜ w⌝ : V) =
      substᵢ L (SemitermVec.val fun i ↦ (⌜w i⌝ : Bootstrapping.Semiterm V L m)) ⌜φ⌝ := by
  induction φ using rec' generalizing m
  case hRel n k R v =>
    have h : (fun i ↦ (⌜Rew.subst w (v i)⌝ : Bootstrapping.Semiterm V L m)) =
        (Bootstrapping.Semiterm.subst fun i ↦ ⌜w i⌝)⨟ (fun i ↦ ⌜v i⌝) := by
      funext i; exact Semiterm.typed_quote_substs (v i) w
    have e : rel R v ⇜ w = rel R fun i ↦ Rew.subst w (v i) := rfl
    rw [e, quote_rel, quote_rel, h, SemitermVec.val_substs,
      substᵢ_rel (by simp) (by simp)]
  case hAll φ ih =>
    have h : (fun i ↦ (⌜(#0 :> Rew.bShift ∘ w : Fin _ → SyntacticSemiterm L (m + 1)) i⌝ :
        Bootstrapping.Semiterm V L (m + 1))) = SemitermVec.q (fun i ↦ ⌜w i⌝) := by
      funext i; cases i using Fin.cases <;> simp [Semiterm.typed_quote_bShift]
    simp [Rew.q_subst, ih, h, qVec]
  case hExs φ ih =>
    have h : (fun i ↦ (⌜(#0 :> Rew.bShift ∘ w : Fin _ → SyntacticSemiterm L (m + 1)) i⌝ :
        Bootstrapping.Semiterm V L (m + 1))) = SemitermVec.q (fun i ↦ ⌜w i⌝) := by
      funext i; cases i using Fin.cases <;> simp [Semiterm.typed_quote_bShift]
    simp [Rew.q_subst, ih, h, qVec]
  all_goals simp [*]

lemma quote_free (φ : Semipropositionᵢ L 1) : (⌜Rewriting.free φ⌝ : V) = freeᵢ L ⌜φ⌝ := by
  rw [← LawfulSyntacticRewriting.app_subst_fbar_zero_comp_shift_eq_free, quote_subst, quote_shift]
  simp [freeᵢ, substs1ᵢ, Matrix.constant_eq_singleton]

lemma quote_eq_encode (φ : Semipropositionᵢ L n) : (⌜φ⌝ : V) = ↑(encode φ) := by
  induction φ using rec'
  case hRel => simp [encode_rel, qqRel, coe_pair_eq_pair_coe, Semiterm.quote_eq_encode']; rfl
  case hFalsum => simp [encode_falsum, qqFalsum, coe_pair_eq_pair_coe]
  case hAnd => simp [encode_and, qqAnd, coe_pair_eq_pair_coe, *]; simp [encode_eq_toNat]
  case hOr => simp [encode_or, qqOr, coe_pair_eq_pair_coe, *]; simp [encode_eq_toNat]
  case hImp => simp [encode_imp, qqImp, coe_pair_eq_pair_coe, *]; simp [encode_eq_toNat]
  case hAll => simp [encode_all, qqAll, coe_pair_eq_pair_coe, *]; simp [encode_eq_toNat]
  case hExs => simp [encode_exs, qqExs, coe_pair_eq_pair_coe, *]; simp [encode_eq_toNat]

lemma coe_quote_eq_quote (φ : Semipropositionᵢ L n) : (↑(⌜φ⌝ : ℕ) : V) = ⌜φ⌝ := by
  simp [quote_eq_encode]

lemma quote_eq_encode_nat (φ : Semipropositionᵢ L n) : (⌜φ⌝ : ℕ) = encode φ := by
  simpa using quote_eq_encode (V := ℕ) φ

@[simp, grind =]
lemma quote_inj_iff {φ₁ φ₂ : Semipropositionᵢ L n} : (⌜φ₁⌝ : V) = ⌜φ₂⌝ ↔ φ₁ = φ₂ := by
  simp [quote_eq_encode]

end FFL.FirstOrder.Semiformulaᵢ

namespace FFL.FirstOrder.Sentenceᵢ

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

variable {L : Language} [L.Encodable] [L.LORDefinable]

variable {n : ℕ}

noncomputable instance : GödelQuote (Semisentenceᵢ L n) V where
  quote σ := ⌜(Rewriting.emb σ : Semipropositionᵢ L n)⌝

lemma quote_def (σ : Semisentenceᵢ L n) :
    (⌜σ⌝ : V) = ⌜(Rewriting.emb σ : Semipropositionᵢ L n)⌝ := rfl

@[simp, grind =]
lemma quote_rel {k} (R : L.Rel k) (v : Fin k → ClosedSemiterm L n) :
    (⌜Semiformulaᵢ.rel R v⌝ : V) = ^rel ↑k ⌜R⌝
      (SemitermVec.val fun i ↦ (⌜v i⌝ : Bootstrapping.Semiterm V L n)) := rfl

@[simp, grind =]
lemma quote_falsum : (⌜(⊥ : Semisentenceᵢ L n)⌝ : V) = ^⊥ := rfl

@[simp, grind =]
lemma quote_and (σ π : Semisentenceᵢ L n) : (⌜σ ⋏ π⌝ : V) = ⌜σ⌝ ^⋏ ⌜π⌝ := by
  simp [quote_def]

@[simp, grind =]
lemma quote_or (σ π : Semisentenceᵢ L n) : (⌜σ ⋎ π⌝ : V) = ⌜σ⌝ ^⋎ ⌜π⌝ := by
  simp [quote_def]

@[simp, grind =]
lemma quote_imp (σ π : Semisentenceᵢ L n) : (⌜σ 🡒 π⌝ : V) = ⌜σ⌝ ^🡒 ⌜π⌝ := by
  simp [quote_def]

@[simp, grind =]
lemma quote_all (σ : Semisentenceᵢ L (n + 1)) : (⌜∀¹ σ⌝ : V) = ^∀ ⌜σ⌝ := by
  simp [quote_def]

@[simp, grind =]
lemma quote_exs (σ : Semisentenceᵢ L (n + 1)) : (⌜∃¹ σ⌝ : V) = ^∃ ⌜σ⌝ := by
  simp [quote_def]

@[simp, grind =]
lemma quote_verum : (⌜(⊤ : Semisentenceᵢ L n)⌝ : V) = ^⊥ ^🡒 ^⊥ := by
  simp [quote_def]

@[simp, grind =]
lemma quote_neg (σ : Semisentenceᵢ L n) : (⌜∼σ⌝ : V) = ⌜σ⌝ ^🡒 ^⊥ := by
  simp [quote_def]

@[simp, grind .]
lemma quote_isSemiformulaᵢ (σ : Semisentenceᵢ L n) : IsSemiformulaᵢ L ↑n (⌜σ⌝ : V) := by
  simp [quote_def]

@[simp, grind .]
lemma quote_isSemiformulaᵢ₀ (σ : Sentenceᵢ L) : IsSemiformulaᵢ L 0 (⌜σ⌝ : V) := by
  simp [quote_def]

@[simp, grind .]
lemma quote_isSemiformulaᵢ₁ (σ : Semisentenceᵢ L 1) : IsSemiformulaᵢ L 1 (⌜σ⌝ : V) := by
  simp [quote_def]

@[simp, grind .]
lemma quote_isUFormulaᵢ (σ : Semisentenceᵢ L n) : IsUFormulaᵢ L (⌜σ⌝ : V) :=
  (quote_isSemiformulaᵢ σ).isUFormulaᵢ

@[simp, grind =]
lemma quote_equals (t u : ClosedSemiterm ℒₒᵣ n) :
    (⌜(Semiformulaᵢ.rel Language.Eq.eq ![t, u] : Semisentenceᵢ ℒₒᵣ n)⌝ : V) =
      Arithmetic.qqEQ ⌜t⌝ ⌜u⌝ := rfl

@[simp, grind =]
lemma quote_lessThan (t u : ClosedSemiterm ℒₒᵣ n) :
    (⌜(Semiformulaᵢ.rel Language.LT.lt ![t, u] : Semisentenceᵢ ℒₒᵣ n)⌝ : V) =
      Arithmetic.qqLT ⌜t⌝ ⌜u⌝ := rfl

lemma quote_eq_encode (σ : Semisentenceᵢ L n) : (⌜σ⌝ : V) = ↑(encode σ) := by
  simp [quote_def, Semiformulaᵢ.quote_eq_encode]

lemma coe_quote_eq_quote (σ : Semisentenceᵢ L n) : (↑(⌜σ⌝ : ℕ) : V) = ⌜σ⌝ := by
  simp [quote_eq_encode]

lemma quote_eq_encode_nat (σ : Semisentenceᵢ L n) : (⌜σ⌝ : ℕ) = encode σ := by
  simpa using quote_eq_encode (V := ℕ) σ

@[simp, grind =]
lemma quote_inj_iff {σ π : Semisentenceᵢ L n} : (⌜σ⌝ : V) = ⌜π⌝ ↔ σ = π := by
  simp [quote_eq_encode]

@[simp, grind =]
lemma val_quote {m ξ} {bv : Fin m → V} {fv : ξ → V} (σ : Semisentenceᵢ L n) :
    (⌜σ⌝ : ArithmeticSemiterm ξ m).val bv fv = ⌜σ⌝ := by
  simp [gödelNumber'_def, quote_eq_encode]

@[simp, grind =]
lemma coe_quote {ξ m} (σ : Semisentenceᵢ L n) :
    ↑(⌜σ⌝ : ℕ) = (⌜σ⌝ : ArithmeticSemiterm ξ m) := by
  simp [gödelNumber'_def, quote_eq_encode]

@[simp, grind =]
lemma quote_quote_eq_numeral {m} (σ : Semisentenceᵢ L n) :
    (⌜(⌜σ⌝ : ArithmeticSemiterm ℕ m)⌝ : Bootstrapping.Semiterm V ℒₒᵣ m) =
      Bootstrapping.Arithmetic.typedNumeral ⌜σ⌝ := by
  simp [←coe_quote, coe_quote_eq_quote]

end FFL.FirstOrder.Sentenceᵢ

namespace FFL.FirstOrder.Arithmetic.Bootstrapping

variable {L : Language} [L.Encodable] [L.LORDefinable]

lemma IsSemiformulaᵢ.sound {n φ : ℕ} (h : IsSemiformulaᵢ L n φ) :
    ∃ F : Semipropositionᵢ L n, ⌜F⌝ = φ := by
  induction φ using Nat.strongRec generalizing n
  case ind φ ih =>
    rcases IsSemiformulaᵢ.case_iff.mp h with
      (⟨k, r, v, hr, hv, rfl⟩ | rfl | ⟨φ, ψ, hp, hq, rfl⟩ | ⟨φ, ψ, hp, hq, rfl⟩ |
       ⟨φ, ψ, hp, hq, rfl⟩ | ⟨φ, hp, rfl⟩ | ⟨φ, hp, rfl⟩)
    · have : ∀ i : Fin k, ∃ t : SyntacticSemiterm L n, ⌜t⌝ = v.[i] :=
        fun i ↦ (hv.nth i.prop).sound
      choose v' hv' using this
      have : ∃ R, encode R = r :=
        isRel_quote_quote (V := ℕ) (L := L) (x := r) (k := k) |>.mp (by simp [hr])
      rcases this with ⟨R, rfl⟩
      use Semiformulaᵢ.rel R v'
      suffices SemitermVec.val (fun i ↦ ⌜v' i⌝) = v by
        simpa [Semiformulaᵢ.quote_rel, quote_rel_def]
      apply nth_ext' k (by simp) (by simp [hv.lh])
      intro i hik
      let j : Fin k := ⟨i, hik⟩
      calc
        (SemitermVec.val fun i ↦ ⌜v' i⌝).[i] = (SemitermVec.val fun i ↦ ⌜v' i⌝).[↑j] := rfl
        _                                    = ⌜v' j⌝ := by
          simpa [Semiterm.quote_def] using
            SemitermVec.val_nth_eq (fun i ↦ (⌜v' i⌝ : Bootstrapping.Semiterm ℕ L n)) j
        _                                    = v.[i] := hv' j
    · exact ⟨⊥, by simp⟩
    · obtain ⟨F, rfl⟩ := ih φ (by simp) hp
      obtain ⟨G, rfl⟩ := ih ψ (by simp) hq
      exact ⟨F ⋏ G, by simp⟩
    · obtain ⟨F, rfl⟩ := ih φ (by simp) hp
      obtain ⟨G, rfl⟩ := ih ψ (by simp) hq
      exact ⟨F ⋎ G, by simp⟩
    · obtain ⟨F, rfl⟩ := ih φ (by simp) hp
      obtain ⟨G, rfl⟩ := ih ψ (by simp) hq
      exact ⟨F 🡒 G, by simp⟩
    · obtain ⟨F, rfl⟩ := ih φ (by simp) hp
      exact ⟨∀¹ F, by simp⟩
    · obtain ⟨F, rfl⟩ := ih φ (by simp) hp
      exact ⟨∃¹ F, by simp⟩

/-! ### Substitution of coded terms into quotes -/

section

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {k m : ℕ} {x : V}

lemma IsSemitermVec.matrixToVec {t : Fin k → V} (ht : ∀ i, IsSemiterm L x (t i)) :
    IsSemitermVec L (k : V) x (matrixToVec t) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one]
    exact (ih (t := Matrix.vecTail t) fun i ↦ ht i.succ).adjoin (ht 0)

private lemma isUTermVec_matrixToVec {t : Fin k → V} (ht : ∀ i, IsUTerm L (t i)) :
    IsUTermVec L (k : V) (matrixToVec t) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Matrix.cons_head_tail t, Nat.cast_add, Nat.cast_one]
    exact (ih fun i ↦ ht i.succ).adjoin (ht 0)

lemma termSubstVec_matrixToVec (w : V) {t : Fin k → V} (ht : ∀ i, IsUTerm L (t i)) :
    termSubstVec L (k : V) w (matrixToVec t) = matrixToVec fun i ↦ termSubst L w (t i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := termSubstVec_cons (w := w) (ht 0) (isUTermVec_matrixToVec fun i ↦ ht i.succ)
    simpa [Matrix.vecHead, Matrix.vecTail, Function.comp_def, ih fun i ↦ ht i.succ] using h

lemma termShiftVec_matrixToVec {t : Fin k → V} (ht : ∀ i, IsUTerm L (t i)) :
    termShiftVec L (k : V) (matrixToVec t) = matrixToVec fun i ↦ termShift L (t i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := termShiftVec_cons (ht 0) (isUTermVec_matrixToVec fun i ↦ ht i.succ)
    simpa [Matrix.vecHead, Matrix.vecTail, Function.comp_def, ih fun i ↦ ht i.succ] using h

/-- Substitution of coded terms into the quote of a substitution of standard terms. -/
lemma substᵢ_matrixToVec_quote_subst (φ : Semisentenceᵢ L k) (s : Fin k → ClosedSemiterm L m)
    {t : Fin m → V} (ht : ∀ i, IsSemiterm L x (t i)) :
    substᵢ L (matrixToVec t) ⌜φ ⇜ s⌝ =
      substᵢ L (matrixToVec fun i ↦ termSubst L (matrixToVec t) ⌜s i⌝) ⌜φ⌝ := by
  have h₁ : (⌜φ ⇜ s⌝ : V) = substᵢ L (matrixToVec fun i ↦ (⌜s i⌝ : V)) ⌜φ⌝ := by
    have e : (Rewriting.emb (φ ⇜ s) : Semipropositionᵢ L m) =
        (Rewriting.emb φ : Semipropositionᵢ L k) ⇜ fun i ↦ Rew.emb (s i) := by
      simp only [← TransitiveRewriting.comp_app]
      congr 2
      ext x
      · simp [Rew.comp_app]
      · exact x.elim
    rw [Sentenceᵢ.quote_def, Sentenceᵢ.quote_def, e, Semiformulaᵢ.quote_subst]
    rfl
  have h₂ : IsSemitermVec L (k : V) (m : V) (matrixToVec fun i ↦ (⌜s i⌝ : V)) :=
    SemitermVec.isSemitermVec fun i ↦ (⌜s i⌝ : Bootstrapping.Semiterm V L m)
  rw [h₁, substᵢ_substᵢ (Sentenceᵢ.quote_isSemiformulaᵢ φ) (IsSemitermVec.matrixToVec ht) h₂,
    termSubstVec_matrixToVec _ fun i ↦ FirstOrder.Semiterm.empty_quote_isUTerm _]

lemma substᵢ_matrixToVec_quote_rename (φ : Semisentenceᵢ L k) (f : Fin k → Fin m)
    {t : Fin m → V} (ht : ∀ i, IsSemiterm L x (t i)) :
    substᵢ L (matrixToVec t) ⌜φ ⇜ fun i ↦ #(f i)⌝ =
      substᵢ L (matrixToVec fun i ↦ t (f i)) ⌜φ⌝ := by
  rw [substᵢ_matrixToVec_quote_subst _ _ ht]
  congr 2
  funext i
  have e : (⌜(#(f i) : ClosedSemiterm L m)⌝ : V) = ^#((f i : ℕ) : V) := rfl
  rw [e, termSubst_bvar, matrixToVec_nth]

end

namespace Arithmetic

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {k : ℕ}

-- As in Foundation, the namespace `Bootstrapping.Arithmetic` re-opens `Arithmetic`.
set_option linter.dupNamespace false

noncomputable def substNumeralᵢ (φ x : V) : V := substᵢ ℒₒᵣ ?[numeral x] φ

lemma substNumeralᵢ_app_quote (σ π : Semisentenceᵢ ℒₒᵣ 1) :
    substNumeralᵢ ⌜σ⌝ (⌜π⌝ : V) = ⌜(σ/[⌜π⌝] : Sentenceᵢ ℒₒᵣ)⌝ := by
  have h : (Rewriting.emb (σ/[⌜π⌝] : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) =
      (Rewriting.emb σ : Semipropositionᵢ ℒₒᵣ 1)/[(⌜π⌝ : SyntacticSemiterm ℒₒᵣ 0)] := by
    simp [Rewriting.emb_subst_eq_subst_coe₁]
  rw [Sentenceᵢ.quote_def (σ/[⌜π⌝]), h, Semiformulaᵢ.quote_subst]
  simp [substNumeralᵢ, Sentenceᵢ.quote_def]

noncomputable def substNumeralsᵢ (φ : V) (v : Fin k → V) : V :=
  substᵢ ℒₒᵣ (matrixToVec fun i ↦ numeral (v i)) φ

lemma substNumeralsᵢ_app_quote (σ : Semisentenceᵢ ℒₒᵣ k) (v : Fin k → ℕ) :
    (substNumeralsᵢ ⌜σ⌝ (v ·) : V) = ⌜(σ ⇜ fun i ↦ ↑(v i) : Sentenceᵢ ℒₒᵣ)⌝ := by
  simp [substNumeralsᵢ, Sentenceᵢ.quote_def, Rewriting.emb_subst_eq_subst_emb,
    Semiformulaᵢ.quote_subst]
  rfl

lemma substNumeralsᵢ_app_quote_quote (σ : Semisentenceᵢ ℒₒᵣ k)
    (π : Fin k → Semisentenceᵢ ℒₒᵣ k) :
    substNumeralsᵢ (⌜σ⌝ : V) (fun i ↦ ⌜π i⌝) = ⌜(σ ⇜ fun i ↦ ⌜π i⌝ : Sentenceᵢ ℒₒᵣ)⌝ := by
  simpa [Sentenceᵢ.coe_quote_eq_quote] using substNumeralsᵢ_app_quote (V := V) σ (fun i ↦ ⌜π i⌝)

noncomputable def substNumeralParamsᵢ (k : ℕ) (φ x : V) : V :=
  substᵢ ℒₒᵣ (matrixToVec (numeral x :> fun i : Fin k ↦ qqBvar i)) φ

lemma substNumeralParamsᵢ_app_quote (σ π : Semisentenceᵢ ℒₒᵣ (k + 1)) :
    (substNumeralParamsᵢ k ⌜σ⌝ ⌜π⌝ : V) =
      ⌜(σ ⇜ (⌜π⌝ :> fun i : Fin k ↦ #i) : Semisentenceᵢ ℒₒᵣ k)⌝ := by
  simp [substNumeralParamsᵢ, Sentenceᵢ.quote_def, Rewriting.emb_subst_eq_subst_emb,
    Semiformulaᵢ.quote_subst, Matrix.vecHead]
  rfl

noncomputable def ssnumᵢ : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “y φ x. ∃ n, !numeralGraph n x ∧ ∃ v, !adjoinDef v n 0 ∧ !(substᵢGraph ℒₒᵣ) y v φ”

instance substNumeralᵢ.defined : 𝚺ᴬ₁-Function₂ (substNumeralᵢ : V → V → V) via ssnumᵢ :=
  .mk fun v ↦ by simp [ssnumᵢ, substNumeralᵢ]

instance substNumeralᵢ.definable : 𝚺ᴬ₁-Function₂ (substNumeralᵢ : V → V → V) :=
  substNumeralᵢ.defined.to_definable

attribute [irreducible] ssnumᵢ

noncomputable def ssnumsᵢ : 𝚺ᴬ₁.Semisentence (k + 2) := .mkSigma
  “y φ. ∃ n, !lenDef ↑k n ∧
    (⋀ i, ∃ z, !nthDef z n ↑(i : Fin k).val ∧ !numeralGraph z #i.succ.succ.succ.succ) ∧
    !(substᵢGraph ℒₒᵣ) y n φ”

instance substNumeralsᵢ.defined :
    Bounding.HierarchySymbol.DefinedFunction
      (fun v ↦ substNumeralsᵢ (v 0) (v ·.succ) : (Fin (k + 1) → V) → V) ssnumsᵢ := .mk fun v ↦ by
  unfold ssnumsᵢ
  symm
  suffices
      v 0 = substᵢ ℒₒᵣ (matrixToVec fun i ↦ numeral (v i.succ.succ)) (v 1) ↔
      ∃ x, ↑k = len x ∧ (∀ i : Fin k, x.[↑↑i] = numeral (v i.succ.succ)) ∧
        v 0 = substᵢ ℒₒᵣ x (v 1) by
    simpa [substNumeralsᵢ]
  constructor
  · intro h
    use matrixToVec fun i ↦ numeral (v i.succ.succ)
    simpa
  · rintro ⟨x, hx, h, e⟩
    suffices (matrixToVec fun i ↦ numeral (v i.succ.succ)) = x by simpa [this]
    apply nth_ext' (k : V)
    · simp
    · simp [hx]
    · intro i hi
      obtain ⟨i, rfl⟩ := eq_fin_of_lt_nat hi
      simp [h]

attribute [irreducible] ssnumsᵢ

noncomputable def ssnumParamsᵢ (k : ℕ) : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “y φ x. ∃ v, !lenDef ↑(k + 1) v ∧
    (∃ z, !nthDef z v 0 ∧ !numeralGraph z x) ∧
    (⋀ i, ∃ z, !nthDef z v ↑(i : Fin k).val.succ ∧ !qqBvarDef z ↑i) ∧
    !(substᵢGraph ℒₒᵣ) y v φ”

instance substNumeralParamsᵢ.defined :
    𝚺ᴬ₁-Function₂[V] substNumeralParamsᵢ k via ssnumParamsᵢ k := .mk fun v ↦ by
  symm
  unfold ssnumParamsᵢ
  suffices
      v 0 = substᵢ ℒₒᵣ (numeral (v 2) ∷ matrixToVec fun i ↦ ^#↑i) (v 1) ↔
      ∃ x, ↑(k + 1) = len x ∧ x.[0] = numeral (v 2) ∧ (∀ (i : Fin k), x.[↑i + 1] = ^#↑i) ∧
        v 0 = substᵢ ℒₒᵣ x (v 1) by
    simpa [substNumeralParamsᵢ]
  constructor
  · intro h
    use numeral (v 2) ∷ matrixToVec fun i : Fin k ↦ ^#↑i
    simpa
  · rintro ⟨w, wlen, h₀, h₁, he⟩
    suffices (numeral (v 2) ∷ matrixToVec fun i : Fin k ↦ ^#↑i) = w by simp [this, he]
    apply nth_ext' ((k + 1 : ℕ) : V) (by simp) wlen.symm
    intro i hi
    obtain rfl | ⟨i, rfl⟩ := zero_or_succ i
    · simp [h₀]
    · have hi : i < ↑k := by simpa using hi
      obtain ⟨i, rfl⟩ := eq_fin_of_lt_nat hi
      simp [h₁]

attribute [irreducible] ssnumParamsᵢ

end Arithmetic

end FFL.FirstOrder.Arithmetic.Bootstrapping
