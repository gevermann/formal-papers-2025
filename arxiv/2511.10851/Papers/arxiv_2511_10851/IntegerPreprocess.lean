module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Umans, Siki Wang, "A number-theoretic
   conjecture implying faster algorithms for polynomial factorization and integer
   factorization", arXiv:2511.10851, https://arxiv.org/abs/2511.10851. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.SubproductTree
public import Papers.arxiv_2511_10851.DivisorConjectures
public import Mathlib.Data.ZMod.Basic

/-!
# Modular Preprocessing of Generalized Arithmetic Progressions

This module formalizes Section 5.2 (Lemma 5.3) and Appendix A.1 of Chris Umans and Siki Wang,
`arXiv:2511.10851`, constructing the deterministic structured integer program
`intGapPreprocessProg` for modular evaluation of generalized arithmetic progressions modulo `d`,
together with the pure-integer PHOAS complexity combinators
used in Section 5, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_10851.intEvalAndCost` and combinators (including
  `int_getD_eq_getElem`, `int_bitLen_le_self_of_pos`, `intEvalAndCost_def`,
  `intEvalAndCost_prog`): bit-length, fast integer arithmetic, and structured pure-integer PHOAS
  evaluation-and-cost composition rules.
* `Papers.arxiv_2511_10851.encodeGAP`, `Papers.arxiv_2511_10851.gapCodeExpr`,
  `Papers.arxiv_2511_10851.int_listSum_append_singleton`,
  `Papers.arxiv_2511_10851.intGapPreprocessProg`,
  `Papers.arxiv_2511_10851.intGapPreprocessProg_eval`,
  `Papers.arxiv_2511_10851.intGapPreprocessProg_bitCost_le`,
  `Papers.arxiv_2511_10851.intGapPreprocessProg_bitCost_strongDivisorPair`: modular evaluation of
  generalized arithmetic progressions modulo `d` (`\label{lem:int-preprocessing}`, Appendix A.1).

-/

public section

namespace Papers.arxiv_2511_10851

open PaperLib Papers.arxiv_2511_10851.Computability ULift
open scoped BigOperators

/-! ### Section 1: Bit-Length, Fast-Arithmetic, and PHOAS Complexity Combinators -/

/-- `List.getD` agrees with `getElem` within list bounds. -/
theorem int_getD_eq_getElem {α : Type*} (xs : List α) (d : α) {i : ℕ} (hi : i < xs.length) :
    xs.getD i d = xs[i] := by simp [List.getD, hi]
/-- `List.getD` commutes with `List.map`. -/
theorem int_getD_map {α β : Type*} (f : α → β) (xs : List α) (i : ℕ) (d : α) :
    (xs.map f).getD i (f d) = f (xs.getD i d) := by
  rcases lt_or_ge i xs.length with h | h <;> simp [List.getD, h]
/-- Ceiling base-`2` logarithm is bounded above by binary bit-length. -/
theorem int_clog_two_le_bitLen (k : ℕ) : Nat.clog 2 k ≤ bitLen k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [bitLen_def, Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le
/-- Doubling a natural number at most doubles its binary bit-length. -/
theorem int_bitLen_two_mul_le (M : ℕ) : bitLen (2 * M) ≤ 2 * bitLen M := by
  rcases eq_or_ne M 0 with rfl | hM; · simp
  have h1 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) M
  rw [Nat.succ_eq_add_one, ← bitLen_def] at h1
  have := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega)).mpr
    (by rw [pow_succ]; omega : 2 * M < 2 ^ (bitLen M + 1))
  have := bitLen_pos M; rw [bitLen_def]; omega
/-- Squaring a natural number at most doubles its binary bit-length. -/
theorem int_bitLen_mul_self_le (d : ℕ) : bitLen (d * d) ≤ 2 * bitLen d := by
  rcases eq_or_ne d 0 with rfl | hd; · simp
  have h1 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) d
  rw [Nat.succ_eq_add_one, ← bitLen_def] at h1
  have := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (Nat.mul_ne_zero hd hd)).mpr
    (by rw [two_mul, pow_add]; exact Nat.mul_lt_mul'' h1 h1 : d * d < 2 ^ (2 * bitLen d))
  rw [bitLen_def]; omega
private lemma pow_two_ge_sq_succ : ∀ r : ℕ, (r + 1) ^ 2 ≤ 4 * 2 ^ r
  | 0 | 1 | 2 => by decide
  | r + 3 => calc (r + 4) ^ 2 ≤ 2 * (r + 3) ^ 2 := by ring_nf; omega
      _ ≤ 2 * (4 * 2 ^ (r + 2)) := Nat.mul_le_mul_left 2 (pow_two_ge_sq_succ (r + 2))
      _ = 4 * 2 ^ (r + 3) := by rw [pow_succ]; ring
/-- For every `1 ≤ B`, `(bitLen B) ^ 2 ≤ 4 * B`. -/
theorem int_bitLen_sq_le_four_mul {B : ℕ} (hB : 1 ≤ B) : (bitLen B) ^ 2 ≤ 4 * B := by
  rw [bitLen_def]; exact (pow_two_ge_sq_succ (Nat.log 2 B)).trans
    (Nat.mul_le_mul_left 4 (Nat.pow_log_le_self 2 (by omega)))
/-- Coordinatewise monotonicity of `fastIntOpCost`. -/
theorem int_fastIntOpCost_mono {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    fastIntOpCost a₁ b₁ ≤ fastIntOpCost a₂ b₂ := by
  rw [fastIntOpCost_def, fastIntOpCost_def]
  have hL := max_le_max (bitLen_mono ha) (bitLen_mono hb)
  exact Nat.mul_le_mul hL (Nat.pow_le_pow_left (bitLen_mono hL) 2)
/-- Diagonal upper bound `fastIntOpCost a b ≤ fastIntOpCost a a + fastIntOpCost b b`. -/
theorem int_fastIntOpCost_le_add_diag (a b : ℕ) :
    fastIntOpCost a b ≤ fastIntOpCost a a + fastIntOpCost b b := by
  rcases le_total (bitLen a) (bitLen b) with h | h
  · have : fastIntOpCost a b = fastIntOpCost b b := by simp [fastIntOpCost_def, max_eq_right h]
    omega
  · have : fastIntOpCost a b = fastIntOpCost a a := by simp [fastIntOpCost_def, max_eq_left h]
    omega
/-- Diagonal `fastIntOpCost d d` is at most `4 * (bitLen d) ^ 2`. -/
theorem int_fastIntOpCost_diag_le_four_mul_sq (d : ℕ) :
    fastIntOpCost d d ≤ 4 * (bitLen d) ^ 2 := by
  rw [fastIntOpCost_def, max_self]
  exact (Nat.mul_le_mul_left _ (int_bitLen_sq_le_four_mul (bitLen_pos d))).trans_eq (by ring)
/-- Fast integer operations on operands `≤ max (2 * d) (d * d)` cost `≤ 16 * (bitLen d) ^ 2`. -/
theorem int_fastIntOpCost_mod_op_le {a b d : ℕ} (ha : a ≤ max (2 * d) (d * d))
    (hb : b ≤ max (2 * d) (d * d)) : fastIntOpCost a b ≤ 16 * (bitLen d) ^ 2 := by
  have hbM : bitLen (max (2 * d) (d * d)) ≤ 2 * bitLen d := by
    rcases le_total (2 * d) (d * d) with h | h
    · simpa [max_eq_right h] using int_bitLen_mul_self_le d
    · simpa [max_eq_left h] using int_bitLen_two_mul_le d
  exact (int_fastIntOpCost_mono ha hb).trans ((int_fastIntOpCost_diag_le_four_mul_sq _).trans
    ((Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hbM 2)).trans_eq (by ring)))
private lemma fastIntOpCost_add_lt_d {d x y : ℕ} (hx : x < d) (hy : y < d) :
    fastIntOpCost (x + y) d ≤ 16 * (bitLen d) ^ 2 :=
  int_fastIntOpCost_mod_op_le ((by omega : x + y ≤ 2 * d).trans (le_max_left _ _))
    ((Nat.le_mul_of_pos_left d (by decide)).trans (le_max_left _ _))
/-- For every `1 ≤ n`, `bitLen n ≤ n`. -/
theorem int_bitLen_le_self_of_pos {n : ℕ} (hn : 1 ≤ n) : bitLen n ≤ n :=
  Nat.succ_le_of_lt (Nat.log_lt_self 2 (by omega))
/-- `bitLen M` is bounded by `(bitLen M) ^ 3`. -/
theorem int_bitLen_le_cube (M : ℕ) : bitLen M ≤ (bitLen M) ^ 3 :=
  le_self_pow₀ (bitLen_pos M) (by decide)
/-- Coarse cubic bit-length bound on `fastIntOpCost a b` for `a, b ≤ M`. -/
theorem int_fastIntOpCost_le_cube {a b M : ℕ} (ha : a ≤ M) (hb : b ≤ M) :
    fastIntOpCost a b ≤ (bitLen M) ^ 3 :=
  (int_fastIntOpCost_mono ha hb).trans ((by simp [fastIntOpCost_def] :
    fastIntOpCost M M = bitLen M * (bitLen (bitLen M)) ^ 2).trans_le
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (int_bitLen_le_self_of_pos (bitLen_pos M)) 2)).trans_eq (by ring)))

section EvalAndCostRules
local notation "SemQ" => ValTy.Sem ℚ
local notation "ExprQ" => AlgExpr (ValTy.Sem ℚ)
/-- Joint evaluation-and-bit-cost specification for a pure-integer PHOAS expression over `ℚ`. -/
@[expose] def intEvalAndCost {t : ValTy} (e : ExprQ t) (v : SemQ t) (B : ℕ) : Prop :=
  evalExpr ℚ e = v ∧ bitCostExpr ℚ quasiLinearMcCost e ≤ B

local notation "EC" => intEvalAndCost

/-- Definitional expansion of `intEvalAndCost`. -/
theorem intEvalAndCost_def {t : ValTy} (e : ExprQ t) (v : SemQ t) (B : ℕ) :
    EC e v B = (evalExpr ℚ e = v ∧ bitCostExpr ℚ quasiLinearMcCost e ≤ B) := by rfl
/-- Upward monotonicity of `intEvalAndCost` in the bit-cost budget. -/
theorem intEvalAndCost.mono {t : ValTy} {e : ExprQ t} {v : SemQ t} {B₁ B₂ : ℕ}
    (h : EC e v B₁) (hle : B₁ ≤ B₂) : EC e v B₂ := ⟨h.1, h.2.trans hle⟩
/-- Composition rule for `intEvalAndCost` across `AlgExpr.letBind`. -/
theorem intEvalAndCost_letBind {a b : ValTy} {e : ExprQ a} {k : SemQ a → ExprQ b}
    {v : SemQ a} {w : SemQ b} {B₁ B₂ : ℕ} (h1 : EC e v B₁) (h2 : EC (k v) w B₂) :
    EC (.letBind e k) w (B₁ + B₂) :=
  ⟨(congrArg (fun u ↦ evalExpr ℚ (k u)) h1.1).trans h2.1, Nat.add_le_add h1.2
    ((congrArg (fun u ↦ bitCostExpr ℚ quasiLinearMcCost (k u)) h1.1).le.trans h2.2)⟩
/-- `intEvalAndCost` rules for pure expressions, pairs, lists, and bounded arithmetic. -/
theorem intEvalAndCost_var {t : ValTy} (v : SemQ t) : EC (.var v) v 0 := ⟨rfl, le_rfl⟩
theorem intEvalAndCost_natLit (n : ℕ) : EC (.natLit n) (up n) (bitLen n) := ⟨rfl, le_rfl⟩
theorem intEvalAndCost_boolLit (b : Bool) : EC (.boolLit b) (up b) 1 := ⟨rfl, le_rfl⟩
theorem intEvalAndCost_pair {a b : ValTy} (x : SemQ a) (y : SemQ b) :
    EC (.pair x y) (x, y) 1 := ⟨rfl, le_rfl⟩
theorem intEvalAndCost_fst {a b : ValTy} (x : SemQ a) (y : SemQ b) :
    EC (.fst (x, y)) x 1 := ⟨rfl, le_rfl⟩
theorem intEvalAndCost_snd {a b : ValTy} (x : SemQ a) (y : SemQ b) :
    EC (.snd (x, y)) y 1 := ⟨rfl, le_rfl⟩
theorem intEvalAndCost_nil {a : ValTy} : intEvalAndCost (t := .list a) .nil [] 1 := ⟨rfl, le_rfl⟩
theorem intEvalAndCost_cons {a : ValTy} (x : SemQ a) (xs : List (SemQ a)) :
    EC (.cons x xs) (x :: xs) 1 := ⟨rfl, le_rfl⟩
theorem intEvalAndCost_listLength {a : ValTy} (xs : List (SemQ a)) :
    EC (.listLength xs) (up xs.length) 1 := ⟨rfl, le_rfl⟩
theorem intEvalAndCost_listLength_nat (xs : List ℕ) :
    EC (.listLength (a := .nat) (xs.map up)) (up xs.length) 1 :=
  ⟨congrArg up (List.length_map up), le_rfl⟩
theorem intEvalAndCost_listGetD (xs : List ℕ) (i d : ℕ) :
    intEvalAndCost (t := .nat) (.listGetD (xs.map up) (up i) (up d)) (up (xs.getD i d)) 1 :=
  ⟨int_getD_map up xs i d, le_rfl⟩
theorem intEvalAndCost_listAppend {a : ValTy} (xs ys : List (SemQ a)) :
    EC (.listAppend xs ys) (xs ++ ys) (xs.length + ys.length + 1) := ⟨rfl, le_rfl⟩
theorem intEvalAndCost_listReverse {a : ValTy} (xs : List (SemQ a)) :
    EC (.listReverse xs) xs.reverse (xs.length + 1) := ⟨rfl, le_rfl⟩
theorem intEvalAndCost_listReverse_nat (xs : List ℕ) :
    intEvalAndCost (t := .list .nat) (.listReverse (xs.map up)) (xs.reverse.map up)
      (xs.length + 1) := ⟨(List.map_reverse).symm, by change (xs.map up).length + 1 ≤ _; simp⟩
theorem intEvalAndCost_listDrop (xs : List ℕ) (k : ℕ) :
    intEvalAndCost (t := .list .nat) (.listDrop (up k) (xs.map up)) ((xs.drop k).map up)
      (xs.length + 1) := ⟨(List.map_drop).symm, by change min k (xs.map up).length + 1 ≤ _; simp⟩
theorem intEvalAndCost_listTake (xs : List ℕ) (k : ℕ) :
    intEvalAndCost (t := .list .nat) (.listTake (up k) (xs.map up)) ((xs.take k).map up)
      (xs.length + 1) := ⟨(List.map_take).symm, by change min k (xs.map up).length + 1 ≤ _; simp⟩
theorem intEvalAndCost_natAdd (a b : ℕ) :
    EC (.natAdd (up a) (up b)) (up (a + b)) (max (bitLen a) (bitLen b)) := ⟨rfl, le_rfl⟩
theorem intEvalAndCost_natSub (a b : ℕ) :
    EC (.natSub (up a) (up b)) (up (a - b)) (max (bitLen a) (bitLen b)) := ⟨rfl, le_rfl⟩
theorem intEvalAndCost_natEq (a b : ℕ) :
    EC (.natEq (up a) (up b)) (up (decide (a = b))) (max (bitLen a) (bitLen b)) := ⟨rfl, le_rfl⟩
theorem intEvalAndCost_natLt (a b : ℕ) :
    EC (.natLt (up a) (up b)) (up (decide (a < b))) (max (bitLen a) (bitLen b)) := ⟨rfl, le_rfl⟩
theorem intEvalAndCost_natLe (a b : ℕ) :
    EC (.natLe (up a) (up b)) (up (decide (a ≤ b))) (max (bitLen a) (bitLen b)) := ⟨rfl, le_rfl⟩
theorem intEvalAndCost_natMul (a b : ℕ) :
    EC (.natMul (up a) (up b)) (up (a * b)) (fastIntOpCost a b) := ⟨rfl, le_rfl⟩
theorem intEvalAndCost_natDiv (a b : ℕ) :
    EC (.natDiv (up a) (up b)) (up (a / b)) (fastIntOpCost a b) := ⟨rfl, le_rfl⟩
theorem intEvalAndCost_natMod (a b : ℕ) :
    EC (.natMod (up a) (up b)) (up (a % b)) (fastIntOpCost a b) := ⟨rfl, le_rfl⟩
theorem intEvalAndCost_natGcd (a b : ℕ) :
    EC (.natGcd (up a) (up b)) (up (Nat.gcd a b)) (fastIntOpCost a b) := ⟨rfl, le_rfl⟩
theorem intEvalAndCost_natLog2 (a : ℕ) :
    EC (.natLog2 (up a)) (up (Nat.log 2 a)) (fastIntOpCost a a) := ⟨rfl, le_rfl⟩
theorem intEvalAndCost_natClog2 (a : ℕ) :
    EC (.natClog2 (up a)) (up (Nat.clog 2 a)) (fastIntOpCost a a) := ⟨rfl, le_rfl⟩
theorem intEvalAndCost_natSqrt (a : ℕ) :
    EC (.natSqrt (up a)) (up (Nat.sqrt a)) (fastIntOpCost a a) := ⟨rfl, le_rfl⟩
/-- `intEvalAndCost` rule for `AlgExpr.zmodBivariateDiffProd`. -/
theorem intEvalAndCost_zmodBiv (d : ℕ) (sPts tPts : List ℕ) :
    EC (.zmodBivariateDiffProd (up d) (sPts.map up) (tPts.map up))
      (up (zmodBivDiffProd d sPts tPts))
      ((sPts.length + tPts.length + 1) * (bitLen (sPts.length + tPts.length + 1)) ^ 3 *
        (bitLen d) ^ 2) :=
  ⟨by change up (zmodBivDiffProd d ((sPts.map up).map down) ((tPts.map up).map down)) = _
      simp only [List.map_map, Function.comp_def, List.map_id'],
   by change ((sPts.map up).length + (tPts.map up).length + 1) *
        (bitLen ((sPts.map up).length + (tPts.map up).length + 1)) ^ 3 * (bitLen d) ^ 2 ≤ _
      simp only [List.length_map]; exact le_rfl⟩
/-- Branch rules for `intEvalAndCost` on `AlgExpr.ite`. -/
theorem intEvalAndCost_ite_true {t : ValTy} {eT eF : ExprQ t} {v : SemQ t} {B : ℕ}
    (h : EC eT v B) : EC (.ite (up true) eT eF) v (1 + B) := ⟨h.1, Nat.add_le_add_left h.2 1⟩
theorem intEvalAndCost_ite_false {t : ValTy} {eT eF : ExprQ t} {v : SemQ t} {B : ℕ}
    (h : EC eF v B) : EC (.ite (up false) eT eF) v (1 + B) := ⟨h.1, Nat.add_le_add_left h.2 1⟩
theorem intEvalAndCost_ite_pos {P : Prop} [Decidable P] (hP : P) {t : ValTy} {eT eF : ExprQ t}
    {v : SemQ t} {B : ℕ} (h : EC eT v B) : EC (.ite (up (decide P)) eT eF) v (1 + B) :=
  decide_eq_true hP ▸ intEvalAndCost_ite_true h
theorem intEvalAndCost_ite_neg {P : Prop} [Decidable P] (hP : ¬ P) {t : ValTy} {eT eF : ExprQ t}
    {v : SemQ t} {B : ℕ} (h : EC eF v B) : EC (.ite (up (decide P)) eT eF) v (1 + B) :=
  decide_eq_false hP ▸ intEvalAndCost_ite_false h
section LetBindHelpers
variable {a b c : ValTy} {w : SemQ c} {B : ℕ}
theorem intEvalAndCost_let_natLit {n : ℕ} {k : SemQ .nat → ExprQ c} (hk : EC (k (up n)) w B) :
    EC (.letBind (.natLit n) k) w (bitLen n + B) :=
  intEvalAndCost_letBind (intEvalAndCost_natLit n) hk
theorem intEvalAndCost_let_boolLit {b : Bool} {k : SemQ .bool → ExprQ c} (hk : EC (k (up b)) w B) :
    EC (.letBind (.boolLit b) k) w (1 + B) := intEvalAndCost_letBind (intEvalAndCost_boolLit b) hk
theorem intEvalAndCost_let_pair {x : SemQ a} {y : SemQ b} {k : SemQ (.prod a b) → ExprQ c}
    (hk : EC (k (x, y)) w B) : EC (.letBind (.pair x y) k) w (1 + B) :=
  intEvalAndCost_letBind (intEvalAndCost_pair x y) hk
theorem intEvalAndCost_let_fst {x : SemQ a} {y : SemQ b} {k : SemQ a → ExprQ c}
    (hk : EC (k x) w B) : EC (.letBind (.fst (x, y)) k) w (1 + B) :=
  intEvalAndCost_letBind (intEvalAndCost_fst x y) hk
theorem intEvalAndCost_let_snd {x : SemQ a} {y : SemQ b} {k : SemQ b → ExprQ c}
    (hk : EC (k y) w B) : EC (.letBind (.snd (x, y)) k) w (1 + B) :=
  intEvalAndCost_letBind (intEvalAndCost_snd x y) hk
theorem intEvalAndCost_let_nil {k : SemQ (.list a) → ExprQ c} (hk : EC (k []) w B) :
    EC (.letBind (.nil (a := a)) k) w (1 + B) :=
  intEvalAndCost_letBind (intEvalAndCost_nil (a := a)) hk
theorem intEvalAndCost_let_cons {x : SemQ a} {xs : List (SemQ a)} {k : SemQ (.list a) → ExprQ c}
    (hk : EC (k (x :: xs)) w B) : EC (.letBind (.cons x xs) k) w (1 + B) :=
  intEvalAndCost_letBind (intEvalAndCost_cons x xs) hk
theorem intEvalAndCost_let_listLength {xs : List (SemQ a)} {k : SemQ .nat → ExprQ c}
    (hk : EC (k (up xs.length)) w B) : EC (.letBind (.listLength xs) k) w (1 + B) :=
  intEvalAndCost_letBind (intEvalAndCost_listLength xs) hk
theorem intEvalAndCost_let_listLength_nat {xs : List ℕ} {k : SemQ .nat → ExprQ c}
    (hk : EC (k (up xs.length)) w B) :
    EC (.letBind (.listLength (a := .nat) (xs.map up)) k) w (1 + B) :=
  intEvalAndCost_letBind (intEvalAndCost_listLength_nat xs) hk
theorem intEvalAndCost_let_listGetD {xs : List ℕ} {i d : ℕ} {k : SemQ .nat → ExprQ c}
    (hk : EC (k (up (xs.getD i d))) w B) :
    EC (.letBind (.listGetD (xs.map up) (up i) (up d)) k) w (1 + B) :=
  intEvalAndCost_letBind (intEvalAndCost_listGetD xs i d) hk
theorem intEvalAndCost_let_listAppend {xs ys : List (SemQ a)} {k : SemQ (.list a) → ExprQ c}
    (hk : EC (k (xs ++ ys)) w B) :
    EC (.letBind (.listAppend xs ys) k) w (xs.length + ys.length + 1 + B) :=
  intEvalAndCost_letBind (intEvalAndCost_listAppend xs ys) hk
theorem intEvalAndCost_let_listDrop {xs : List ℕ} {m : ℕ} {k : SemQ (.list .nat) → ExprQ c}
    (hk : EC (k ((xs.drop m).map up)) w B) :
    EC (.letBind (.listDrop (up m) (xs.map up)) k) w (xs.length + 1 + B) :=
  intEvalAndCost_letBind (intEvalAndCost_listDrop xs m) hk
theorem intEvalAndCost_let_listTake {xs : List ℕ} {m : ℕ} {k : SemQ (.list .nat) → ExprQ c}
    (hk : EC (k ((xs.take m).map up)) w B) :
    EC (.letBind (.listTake (up m) (xs.map up)) k) w (xs.length + 1 + B) :=
  intEvalAndCost_letBind (intEvalAndCost_listTake xs m) hk
theorem intEvalAndCost_let_listReverse_nat {xs : List ℕ} {k : SemQ (.list .nat) → ExprQ c}
    (hk : EC (k (xs.reverse.map up)) w B) :
    EC (.letBind (.listReverse (xs.map up)) k) w (xs.length + 1 + B) :=
  intEvalAndCost_letBind (intEvalAndCost_listReverse_nat xs) hk
theorem intEvalAndCost_let_natAdd {x y : ℕ} {k : SemQ .nat → ExprQ c}
    (hk : EC (k (up (x + y))) w B) :
    EC (.letBind (.natAdd (up x) (up y)) k) w (max (bitLen x) (bitLen y) + B) :=
  intEvalAndCost_letBind (intEvalAndCost_natAdd x y) hk
theorem intEvalAndCost_let_natSub {x y : ℕ} {k : SemQ .nat → ExprQ c}
    (hk : EC (k (up (x - y))) w B) :
    EC (.letBind (.natSub (up x) (up y)) k) w (max (bitLen x) (bitLen y) + B) :=
  intEvalAndCost_letBind (intEvalAndCost_natSub x y) hk
theorem intEvalAndCost_let_natEq {x y : ℕ} {k : SemQ .bool → ExprQ c}
    (hk : EC (k (up (decide (x = y)))) w B) :
    EC (.letBind (.natEq (up x) (up y)) k) w (max (bitLen x) (bitLen y) + B) :=
  intEvalAndCost_letBind (intEvalAndCost_natEq x y) hk
theorem intEvalAndCost_let_natLt {x y : ℕ} {k : SemQ .bool → ExprQ c}
    (hk : EC (k (up (decide (x < y)))) w B) :
    EC (.letBind (.natLt (up x) (up y)) k) w (max (bitLen x) (bitLen y) + B) :=
  intEvalAndCost_letBind (intEvalAndCost_natLt x y) hk
theorem intEvalAndCost_let_natLe {x y : ℕ} {k : SemQ .bool → ExprQ c}
    (hk : EC (k (up (decide (x ≤ y)))) w B) :
    EC (.letBind (.natLe (up x) (up y)) k) w (max (bitLen x) (bitLen y) + B) :=
  intEvalAndCost_letBind (intEvalAndCost_natLe x y) hk
theorem intEvalAndCost_let_natMul {x y : ℕ} {k : SemQ .nat → ExprQ c}
    (hk : EC (k (up (x * y))) w B) :
    EC (.letBind (.natMul (up x) (up y)) k) w (fastIntOpCost x y + B) :=
  intEvalAndCost_letBind (intEvalAndCost_natMul x y) hk
theorem intEvalAndCost_let_natDiv {x y : ℕ} {k : SemQ .nat → ExprQ c}
    (hk : EC (k (up (x / y))) w B) :
    EC (.letBind (.natDiv (up x) (up y)) k) w (fastIntOpCost x y + B) :=
  intEvalAndCost_letBind (intEvalAndCost_natDiv x y) hk
theorem intEvalAndCost_let_natMod {x y : ℕ} {k : SemQ .nat → ExprQ c}
    (hk : EC (k (up (x % y))) w B) :
    EC (.letBind (.natMod (up x) (up y)) k) w (fastIntOpCost x y + B) :=
  intEvalAndCost_letBind (intEvalAndCost_natMod x y) hk
theorem intEvalAndCost_let_natGcd {x y : ℕ} {k : SemQ .nat → ExprQ c}
    (hk : EC (k (up (Nat.gcd x y))) w B) :
    EC (.letBind (.natGcd (up x) (up y)) k) w (fastIntOpCost x y + B) :=
  intEvalAndCost_letBind (intEvalAndCost_natGcd x y) hk
theorem intEvalAndCost_let_natLog2 {x : ℕ} {k : SemQ .nat → ExprQ c}
    (hk : EC (k (up (Nat.log 2 x))) w B) :
    EC (.letBind (.natLog2 (up x)) k) w (fastIntOpCost x x + B) :=
  intEvalAndCost_letBind (intEvalAndCost_natLog2 x) hk
theorem intEvalAndCost_let_natClog2 {x : ℕ} {k : SemQ .nat → ExprQ c}
    (hk : EC (k (up (Nat.clog 2 x))) w B) :
    EC (.letBind (.natClog2 (up x)) k) w (fastIntOpCost x x + B) :=
  intEvalAndCost_letBind (intEvalAndCost_natClog2 x) hk
theorem intEvalAndCost_let_natSqrt {x : ℕ} {k : SemQ .nat → ExprQ c}
    (hk : EC (k (up (Nat.sqrt x))) w B) :
    EC (.letBind (.natSqrt (up x)) k) w (fastIntOpCost x x + B) :=
  intEvalAndCost_letBind (intEvalAndCost_natSqrt x) hk
end LetBindHelpers

private lemma evalInt_def_eq {s t : ValTy} (P : IntAlgProg s t) {α β : Type}
    [AlgType ℚ s α] [AlgType ℚ t β] (x : α) : P.evalInt x =
      (AlgType.toSem (R := ℚ) (t := t)).symm
        (evalExpr ℚ (P.expr (AlgType.toSem (R := ℚ) (t := s) x))) := by rfl
/-- Lifts host-level `evalInt` and `bitCostInt` hypotheses on `P` to `intEvalAndCost`. -/
theorem intEvalAndCost_prog {s t : ValTy} (P : IntAlgProg s t) {α β : Type}
    [AlgType ℚ s α] [AlgType ℚ t β] (x : α) (y : β) (B : ℕ)
    (heval : P.evalInt x = y) (hcost : P.bitCostInt x ≤ B) :
    EC (P.expr (AlgType.toSem (R := ℚ) (t := s) x)) (AlgType.toSem (R := ℚ) (t := t) y) B := by
  rw [evalInt_def_eq] at heval; exact ⟨(Equiv.symm_apply_eq _).mp heval, hcost⟩
/-- Extracts host-level `evalInt` and `bitCostInt` bounds from `intEvalAndCost`. -/
theorem int_prog_of_evalAndCost {s t : ValTy} (P : IntAlgProg s t) {α β : Type}
    [AlgType ℚ s α] [AlgType ℚ t β] (x : α) (y : β) (B : ℕ)
    (h : EC (P.expr (AlgType.toSem (R := ℚ) (t := s) x)) (AlgType.toSem (R := ℚ) (t := t) y) B) :
    P.evalInt x = y ∧ P.bitCostInt x ≤ B :=
  ⟨by rw [evalInt_def_eq, h.1, Equiv.symm_apply_apply], h.2⟩
/-- Empty-list base rule for `intEvalAndCost` on `AlgExpr.listFoldl`. -/
theorem intEvalAndCost_listFoldl_nil {a s : ValTy} (init : SemQ s)
    (step : SemQ s → SemQ a → ExprQ s) : EC (.listFoldl [] init step) init 1 := ⟨rfl, le_rfl⟩
/-- Cons step rule for `intEvalAndCost` on `AlgExpr.listFoldl`. -/
theorem intEvalAndCost_listFoldl_cons {a s : ValTy} (x : SemQ a) (xs : List (SemQ a))
    (init acc' final : SemQ s) (step : SemQ s → SemQ a → ExprQ s) {B₁ B₂ : ℕ}
    (h1 : EC (step init x) acc' B₁) (h2 : EC (.listFoldl xs acc' step) final B₂) :
    EC (.listFoldl (x :: xs) init step) final (1 + B₁ + B₂) := by
  have he : evalExpr ℚ (.listFoldl (x :: xs) init step) =
      evalExpr ℚ (.listFoldl xs (evalExpr ℚ (step init x)) step) := by rfl
  have hc : bitCostExpr ℚ quasiLinearMcCost (.listFoldl (x :: xs) init step) =
      (1 + bitCostExpr ℚ quasiLinearMcCost (step init x)) +
        bitCostExpr ℚ quasiLinearMcCost (.listFoldl xs (evalExpr ℚ (step init x)) step) := by rfl
  refine ⟨by rw [he, h1.1]; exact h2.1, ?_⟩; rw [hc, h1.1]; have := h1.2; have := h2.2; omega
/-- Prefix-invariant and weighted-sum bit-cost rule for `AlgExpr.listFoldl`. -/
theorem intEvalAndCost_listFoldl {a s : ValTy} (xs : List (SemQ a)) (w : SemQ a → ℕ)
    (init : SemQ s) (step : SemQ s → SemQ a → ExprQ s) (Inv : List (SemQ a) → SemQ s → Prop)
    (h0 : Inv [] init) (hstep : ∀ pref x suf acc, xs = pref ++ x :: suf → Inv pref acc →
      ∃ acc', Inv (pref ++ [x]) acc' ∧ EC (step acc x) acc' (w x)) :
    ∃ final, Inv xs final ∧
      EC (.listFoldl xs init step) final (1 + (xs.map fun x ↦ 1 + w x).sum) := by
  suffices h : ∀ pref suf acc, xs = pref ++ suf → Inv pref acc → ∃ final, Inv xs final ∧
      EC (.listFoldl suf acc step) final (1 + (suf.map fun x ↦ 1 + w x).sum) from
    h [] xs init rfl h0
  intro pref suf; induction suf generalizing pref with
  | nil => intro a h ha; subst h; exact ⟨a, by simpa using ha, intEvalAndCost_listFoldl_nil _ _⟩
  | cons x tl ih =>
    intro a h ha; obtain ⟨a', hi', h1⟩ := hstep pref x tl a h ha
    obtain ⟨f, hf, h2⟩ := ih (pref ++ [x]) a' (by simp [h]) hi'
    exact ⟨f, hf, (intEvalAndCost_listFoldl_cons x tl a a' f step h1 h2).mono
      (by simp only [List.map_cons, List.sum_cons]; omega)⟩
/-- Prefix-invariant and uniform-step bit-cost rule for `AlgExpr.listFoldl`. -/
theorem intEvalAndCost_listFoldl_const {a s : ValTy} (xs : List (SemQ a)) (B : ℕ)
    (init : SemQ s) (step : SemQ s → SemQ a → ExprQ s) (Inv : List (SemQ a) → SemQ s → Prop)
    (h0 : Inv [] init) (hstep : ∀ pref x suf acc, xs = pref ++ x :: suf → Inv pref acc →
      ∃ acc', Inv (pref ++ [x]) acc' ∧ EC (step acc x) acc' B) :
    ∃ final, Inv xs final ∧ EC (.listFoldl xs init step) final (1 + xs.length * (1 + B)) :=
  let ⟨final, hfin, hc⟩ := intEvalAndCost_listFoldl xs (fun _ ↦ B) init step Inv h0 hstep
  ⟨final, hfin, hc.mono (by simp [List.sum_replicate])⟩
/-- Bounded-iteration invariant and uniform-step bit-cost rule for `AlgExpr.natIter`. -/
theorem intEvalAndCost_natIter {s : ValTy} (n B : ℕ) (init : SemQ s)
    (step : SemQ .nat → SemQ s → ExprQ s) (Inv : ℕ → SemQ s → Prop) (h0 : Inv 0 init)
    (hstep : ∀ i < n, ∀ acc, Inv i acc → ∃ acc', Inv (i + 1) acc' ∧ EC (step (up i) acc) acc' B) :
    ∃ final, Inv n final ∧ EC (.natIter (up n) init step) final (1 + n * (1 + B)) :=
  have h := natIter_invariant_and_bitCost_le ℚ quasiLinearMcCost n B init step Inv h0
    fun i hi acc ha ↦ let ⟨_, hinv, hev, hco⟩ := hstep i hi acc ha; ⟨hev ▸ hinv, hco⟩
  ⟨_, h.1, rfl, h.2⟩
end EvalAndCostRules

/-- Elementary lower bound `1 / 2 ≤ log 2`. -/
theorem int_half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (2 : ℝ)⁻¹)
  rw [Real.log_inv] at h; linarith
/-- Real logarithmic upper bound `(bitLen m : ℝ) ≤ 4 * log (m + 2)` valid for all `m : ℕ`. -/
theorem int_bitLen_le_four_mul_log_add_two (m : ℕ) :
    (bitLen m : ℝ) ≤ 4 * Real.log ((m : ℝ) + 2) := by
  have hhalf := int_half_le_log_two.trans
    (Real.log_le_log (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) m] : (2 : ℝ) ≤ m + 2))
  rcases eq_or_ne m 0 with rfl | hm
  · simp only [bitLen_zero, Nat.cast_one, Nat.cast_zero, zero_add]; linarith
  · have hpow : ((2 : ℝ) ^ Nat.log 2 m) ≤ (m : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hm
    have hlog_le : (Nat.log 2 m : ℝ) * Real.log 2 ≤ Real.log ((m : ℝ) + 2) := by
      rw [← Real.log_pow 2]
      exact (Real.log_le_log (by positivity) hpow).trans
        (Real.log_le_log (by positivity) (by linarith))
    rw [bitLen_def, Nat.cast_add, Nat.cast_one]; nlinarith [int_half_le_log_two]
/-- Bit-length bound `(bitLen m : ℝ) ≤ 2 * B + 1` whenever `1 ≤ m` and `(m : ℝ) ≤ exp B`. -/
theorem int_bitLen_le_of_le_exp {m : ℕ} {B : ℝ} (hm : 1 ≤ m) (hle : (m : ℝ) ≤ Real.exp B) :
    (bitLen m : ℝ) ≤ 2 * B + 1 := by
  have hpow : ((2 : ℝ) ^ Nat.log 2 m) ≤ Real.exp B :=
    (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : m ≠ 0) :
      ((2 : ℝ) ^ Nat.log 2 m) ≤ (m : ℝ)).trans hle
  have hlog_le : (Nat.log 2 m : ℝ) * Real.log 2 ≤ B := by
    simpa [Real.log_pow, Real.log_exp] using Real.log_le_log (by positivity) hpow
  rw [bitLen_def, Nat.cast_add, Nat.cast_one]; nlinarith [int_half_le_log_two]
/-- If `1 ≤ M`, `1 ≤ B`, and `(M : ℝ) ≤ exp B`, then `fastIntOpCost M M` is bounded by
`192 * B * (log (B + 2)) ^ 2`. -/
theorem int_fastIntOpCost_le_of_le_exp {M : ℕ} {B : ℝ} (hM : 1 ≤ M) (hB : 1 ≤ B)
    (hle : (M : ℝ) ≤ Real.exp B) :
    (fastIntOpCost M M : ℝ) ≤ 192 * B * (Real.log (B + 2)) ^ 2 := by
  have hbM : (bitLen M : ℝ) ≤ 3 * B := by linarith [int_bitLen_le_of_le_exp hM hle]
  have hbbM : (bitLen (bitLen M) : ℝ) ≤ 8 * Real.log (B + 2) := by
    have := int_bitLen_le_four_mul_log_add_two (bitLen M)
    have : Real.log ((bitLen M : ℝ) + 2) ≤ 2 * Real.log (B + 2) := by
      simpa [Real.log_pow] using Real.log_le_log (by positivity)
        (by nlinarith : (bitLen M : ℝ) + 2 ≤ (B + 2) ^ 2)
    linarith
  rw [show (fastIntOpCost M M : ℝ) = (bitLen M : ℝ) * (bitLen (bitLen M) : ℝ) ^ 2 by
    simp [fastIntOpCost_def]]
  exact (mul_le_mul hbM (pow_le_pow_left₀ (Nat.cast_nonneg _) hbbM 2)
    (by positivity) (by positivity)).trans_eq (by ring)
/-- Logarithmic bound `log (X + 2) ≤ (⌈γ⌉₊ + 2) * log (n + 2)` when `0 ≤ X ≤ 3 * n ^ γ`. -/
theorem int_log_add_two_le_ceil_mul_log {n : ℕ} {X γ : ℝ} (hn : 1 ≤ n) (hX0 : 0 ≤ X)
    (hX : X ≤ 3 * (n : ℝ) ^ γ) :
    Real.log (X + 2) ≤ ((⌈γ⌉₊ + 2 : ℕ) : ℝ) * Real.log ((n : ℝ) + 2) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pow : (n : ℝ) ^ γ ≤ ((n : ℝ) + 2) ^ ⌈γ⌉₊ :=
    (Real.rpow_le_rpow_of_exponent_le hn1 (Nat.le_ceil γ)).trans
      ((Real.rpow_natCast _ _).trans_le (pow_le_pow_left₀ (by positivity) (by linarith) _))
  have hp1 : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ ⌈γ⌉₊ := one_le_pow₀ (by linarith)
  have hsq : (5 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith
  simpa [Real.log_pow] using Real.log_le_log (by positivity)
    (by rw [pow_add]; nlinarith : X + 2 ≤ ((n : ℝ) + 2) ^ (⌈γ⌉₊ + 2))
/-- Polylogarithmic-to-power domination `(log (N + 2)) ^ q ≤ C * N ^ δ` for every `δ > 0`. -/
theorem int_log_add_two_pow_le_rpow (q : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → (Real.log ((N : ℝ) + 2)) ^ q ≤ C * (N : ℝ) ^ δ := by
  rcases eq_or_ne q 0 with rfl | hq
  · exact ⟨1, le_rfl, fun N hN ↦ by simpa using Real.one_le_rpow (by exact_mod_cast hN) hδ.le⟩
  · have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    let η := δ / (q : ℝ); have hη : 0 < η := div_pos hδ hq_pos; let C₀ := (3 : ℝ) ^ η / η
    refine ⟨max 1 (C₀ ^ q), le_max_left _ _, fun N hN ↦ ?_⟩
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hx_pos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
    have hlog_single : Real.log ((N : ℝ) + 2) ≤ C₀ * (N : ℝ) ^ η := by
      have h1 : η * Real.log ((N : ℝ) + 2) ≤ ((N : ℝ) + 2) ^ η := by
        rw [← Real.log_rpow hx_pos η]
        linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos η)]
      have h2 : ((N : ℝ) + 2) ^ η ≤ (3 : ℝ) ^ η * (N : ℝ) ^ η := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        exact Real.rpow_le_rpow hx_pos.le (by linarith) hη.le
      simpa [C₀, div_mul_eq_mul_div] using (le_div_iff₀' hη).mpr (h1.trans h2)
    calc (Real.log ((N : ℝ) + 2)) ^ q ≤ (C₀ * (N : ℝ) ^ η) ^ q :=
          pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_single q
      _ = C₀ ^ q * (N : ℝ) ^ δ := by
          rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ η) q, ← Real.rpow_mul (by positivity),
            div_mul_cancel₀ δ hq_pos.ne']
      _ ≤ max 1 (C₀ ^ q) * (N : ℝ) ^ δ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-! ### Section 2: GAP Encoding and Modular Preprocessing (Lemma 5.3) -/

/-- Semantic lift of a list of `(start, (step, bound))` triples into `ValTy.Sem ℚ`. -/
@[expose] def toGapSem (xs : List (ℕ × (ℕ × ℕ))) :
    ValTy.Sem ℚ (.list (.prod .nat (.prod .nat .nat))) :=
  xs.map fun x ↦ (up x.1, (up x.2.1, up x.2.2))
/-- Definitional expansion of `toGapSem`. -/
theorem toGapSem_def (xs : List (ℕ × (ℕ × ℕ))) :
    toGapSem xs = xs.map fun x ↦ (up x.1, (up x.2.1, up x.2.2)) := by rfl
@[simp] theorem toGapSem_nil : toGapSem [] = [] := by rfl
@[simp] theorem toGapSem_cons (x : ℕ × (ℕ × ℕ)) (xs : List (ℕ × (ℕ × ℕ))) :
    toGapSem (x :: xs) = (up x.1, (up x.2.1, up x.2.2)) :: toGapSem xs := by rfl
theorem length_toGapSem (xs : List (ℕ × (ℕ × ℕ))) : (toGapSem xs).length = xs.length := by
  simp [toGapSem]
theorem reverse_toGapSem (xs : List (ℕ × (ℕ × ℕ))) :
    (toGapSem xs).reverse = toGapSem xs.reverse := by simp [toGapSem, List.map_reverse]
/-- Embeds a list of `(start, (step, bound))` triples as a constant structured PHOAS expression. -/
def gapCodeExpr {V : ValTy → Type} :
    List (ℕ × (ℕ × ℕ)) → AlgExpr V (.list (.prod .nat (.prod .nat .nat)))
  | [] => .nil
  | (a, (b, d)) :: tl =>
    .letBind (.natLit a) fun aV ↦ .letBind (.natLit b) fun bV ↦ .letBind (.natLit d) fun dV ↦
    .letBind (.pair bV dV) fun bdV ↦ .letBind (.pair aV bdV) fun itemV ↦
    .letBind (gapCodeExpr tl) fun tlV ↦ .cons itemV tlV
/-- Evaluation and bit-cost specification for `gapCodeExpr`. -/
theorem gapCodeExpr_spec {xs : List (ℕ × (ℕ × ℕ))} {K : ℕ}
    (hK : ∀ x ∈ xs, x.1 ≤ K ∧ x.2.1 ≤ K ∧ x.2.2 ≤ K) :
    intEvalAndCost (gapCodeExpr xs) (toGapSem xs) (1 + 6 * xs.length * bitLen K) := by
  induction xs with
  | nil => exact ⟨rfl, by simp [gapCodeExpr]⟩
  | cons x tl ih =>
    rcases x with ⟨a, b, d⟩; obtain ⟨ha, hb, hd⟩ := hK (a, (b, d)) List.mem_cons_self
    have hcons : intEvalAndCost (.letBind (gapCodeExpr tl) fun tlV ↦
          .cons (up a, (up b, up d)) tlV) (toGapSem ((a, (b, d)) :: tl))
        ((1 + 6 * tl.length * bitLen K) + 1) :=
      intEvalAndCost_letBind (ih fun y hy ↦ hK y (List.mem_cons_of_mem _ hy)) ⟨rfl, le_rfl⟩
    refine (intEvalAndCost_let_natLit (intEvalAndCost_let_natLit (intEvalAndCost_let_natLit
      (intEvalAndCost_let_pair (intEvalAndCost_let_pair hcons))))).mono ?_
    have h1 : bitLen a ≤ bitLen K := bitLen_mono ha
    have h2 : bitLen b ≤ bitLen K := bitLen_mono hb
    have h3 : bitLen d ≤ bitLen K := bitLen_mono hd
    have h4 : 1 ≤ bitLen K := bitLen_pos K; simp only [List.length_cons]
    rw [show 6 * (tl.length + 1) * bitLen K = 6 * tl.length * bitLen K + 6 * bitLen K by ring]
    omega
private lemma sum_bounds_le_prodSize (g : Nat.GeneralizedAP) :
    (g.components.map Nat.ArithProg.bound).sum ≤ g.prodSize := by
  rcases g with ⟨cs⟩; induction cs with
  | nil => simp
  | cons p tl ih =>
    rw [List.map_cons, List.sum_cons, Nat.GeneralizedAP.prodSize_cons]
    nlinarith [ih, Nat.GeneralizedAP.prodSize_pos ⟨tl⟩]
/-- Appending a single progression to `Nat.GeneralizedAP.listSum` expands via `List.flatMap`. -/
theorem int_listSum_append_singleton (cs : List Nat.ArithProg) (p : Nat.ArithProg) :
    Nat.GeneralizedAP.listSum (cs ++ [p]) =
      (Nat.GeneralizedAP.listSum cs).flatMap fun u ↦ p.toList.map (u + ·) := by
  induction cs with
  | nil => simp
  | cons q tl ih =>
    rw [List.cons_append, Nat.GeneralizedAP.listSum_cons, ih, Nat.GeneralizedAP.listSum_cons,
      List.flatMap_assoc]
    exact List.flatMap_congr fun x _ ↦ by
      simp [List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def, add_assoc]
private lemma toList_eq_nontrivialComponents_map_add (g : Nat.GeneralizedAP) :
    g.toList = (Nat.GeneralizedAP.mk g.nontrivialComponents).toList.map (g.singletonShift + ·) := by
  rcases g with ⟨cs⟩; induction cs with
  | nil => simp [Nat.GeneralizedAP.toList_eq_listSum,
    Nat.GeneralizedAP.singletonShift_eq_sum_filter,
      Nat.GeneralizedAP.nontrivialComponents_eq_filter]
  | cons p tl ih =>
    let g' : Nat.GeneralizedAP := ⟨tl⟩
    have hih : Nat.GeneralizedAP.listSum tl =
        (Nat.GeneralizedAP.listSum g'.nontrivialComponents).map (g'.singletonShift + ·) := by
      simpa [Nat.GeneralizedAP.toList_eq_listSum, g'] using ih
    rcases Nat.eq_zero_or_pos p.bound with hb | hb
    · have hsh : (Nat.GeneralizedAP.mk (p :: tl)).singletonShift = p.start + g'.singletonShift := by
        simp [Nat.GeneralizedAP.singletonShift_eq_sum_filter, g', hb]
      have hnt :
          (Nat.GeneralizedAP.mk (p :: tl)).nontrivialComponents = g'.nontrivialComponents := by
        simp [Nat.GeneralizedAP.nontrivialComponents_eq_filter, g', hb]
      simp [Nat.GeneralizedAP.toList_eq_listSum, Nat.ArithProg.toList_eq_map_range, hb, hsh, hnt,
        hih,
        List.map_map, Function.comp_def, add_assoc]
    · have hp0 : p.bound ≠ 0 := by omega
      have hsh : (Nat.GeneralizedAP.mk (p :: tl)).singletonShift = g'.singletonShift := by
        simp [Nat.GeneralizedAP.singletonShift_eq_sum_filter, g', hp0]
      have hnt :
          (Nat.GeneralizedAP.mk (p :: tl)).nontrivialComponents = p :: g'.nontrivialComponents := by
        simp [Nat.GeneralizedAP.nontrivialComponents_eq_filter, g', hb]
      simp only [Nat.GeneralizedAP.toList_eq_listSum, Nat.GeneralizedAP.listSum_cons, hsh, hnt, hih,
        List.map_flatMap, List.map_map, Function.comp_def]
      exact List.flatMap_congr fun x _ ↦ List.map_congr_left fun y _ ↦ by omega

private def gapPass1StepExpr {V : ValTy → Type} (d : V .nat)
    (st : V (.prod .nat (.list (.prod .nat (.prod .nat .nat)))))
    (item : V (.prod .nat (.prod .nat .nat))) :
    AlgExpr V (.prod .nat (.list (.prod .nat (.prod .nat .nat)))) :=
  .letBind (.fst st) fun shMod ↦ .letBind (.snd st) fun revNt ↦
  .letBind (.fst item) fun a ↦ .letBind (.snd item) fun bd ↦ .letBind (.snd bd) fun bnd ↦
  .letBind (.natLit 0) fun z ↦ .letBind (.natEq bnd z) fun isZero ↦
  .ite isZero (.letBind (.natMod a d) fun aMod ↦ .letBind (.natAdd shMod aMod) fun s ↦
    .letBind (.natMod s d) fun shMod' ↦ .pair shMod' revNt)
    (.letBind (.cons item revNt) fun revNt' ↦ .pair shMod revNt')

private def genProgModsExpr {V : ValTy → Type} (d bMod bnd aMod : V .nat) :
    AlgExpr V (.list .nat) :=
  .letBind .nil fun emptyL ↦ .letBind (.cons aMod emptyL) fun initL ↦
  .letBind (.pair aMod initL) fun initSt ↦
  .letBind (.natIter bnd initSt fun _ st ↦ .letBind (.fst st) fun cur ↦
    .letBind (.snd st) fun revP ↦ .letBind (.natAdd cur bMod) fun nxtSum ↦
    .letBind (.natMod nxtSum d) fun nxt ↦ .letBind (.cons nxt revP) fun revP' ↦ .pair nxt revP')
    fun st ↦ .letBind (.snd st) fun revP ↦ .listReverse revP

private def combineModsExpr {V : ValTy → Type} (d : V .nat) (acc pMods : V (.list .nat)) :
    AlgExpr V (.list .nat) :=
  .letBind .nil fun emptyOut ↦
  .letBind (.listFoldl acc emptyOut fun revOut uMod ↦ .listFoldl pMods revOut fun r vMod ↦
    .letBind (.natAdd uMod vMod) fun s ↦ .letBind (.natMod s d) fun rem ↦ .cons rem r)
    fun revOut ↦ .listReverse revOut

private def gapPass2StepExpr {V : ValTy → Type} (d : V .nat) (acc : V (.list .nat))
    (item : V (.prod .nat (.prod .nat .nat))) : AlgExpr V (.list .nat) :=
  .letBind (.fst item) fun a ↦ .letBind (.snd item) fun bd ↦
  .letBind (.fst bd) fun b ↦ .letBind (.snd bd) fun bnd ↦
  .letBind (.natMod a d) fun aMod ↦ .letBind (.natMod b d) fun bMod ↦
  .letBind (genProgModsExpr d bMod bnd aMod) (combineModsExpr d acc)

private def gapPass2FoldExpr {V : ValTy → Type} (d : V .nat)
    (pass1Out : V (.prod .nat (.list (.prod .nat (.prod .nat .nat))))) :
    AlgExpr V (.list .nat) :=
  .letBind (.fst pass1Out) fun shMod ↦ .letBind (.snd pass1Out) fun revNt ↦
  .letBind (.listReverse revNt) fun ntComps ↦ .letBind .nil fun emptyL ↦
  .letBind (.cons shMod emptyL) fun initAcc ↦ .listFoldl ntComps initAcc (gapPass2StepExpr d)

/-- Deterministic structured integer program computing `g.toList.map (· % d)` from
`(d, encodeGAP g)` (`\label{lem:int-preprocessing}`, Appendix A.1). -/
def intGapPreprocessProg :
    IntAlgProg (.prod .nat (.list (.prod .nat (.prod .nat .nat)))) (.list .nat) where
  expr dc :=
    .letBind (.fst dc) fun d ↦ .letBind (.snd dc) fun comps ↦
    .letBind (.natLit 0) fun z ↦ .letBind .nil fun emptyNt ↦
    .letBind (.pair z emptyNt) fun initP1 ↦
    .letBind (.listFoldl comps initP1 (gapPass1StepExpr d)) (gapPass2FoldExpr d)

private lemma genProgModsExpr_spec {d : ℕ} (hd : 1 ≤ d) (p : Nat.ArithProg) :
    intEvalAndCost (genProgModsExpr (up d) (up (p.step % d)) (up p.bound) (up (p.start % d)))
      ((p.toList.map (· % d)).map up) (25 * (p.bound + 1) * (bitLen d) ^ 2) := by
  have hbd_sq : bitLen d ≤ (bitLen d) ^ 2 := le_self_pow₀ (bitLen_pos d) (by decide)
  have h1_sq : 1 ≤ (bitLen d) ^ 2 := one_le_pow₀ (bitLen_pos d)
  obtain ⟨_, ⟨curF, revPF, hsemF, _, hrevF⟩, hiter_ec⟩ :=
    intEvalAndCost_natIter p.bound (21 * (bitLen d) ^ 2) (up (p.start % d), [up (p.start % d)])
      (fun _ st ↦ .letBind (.fst st) fun cur ↦ .letBind (.snd st) fun revP ↦
        .letBind (.natAdd cur (up (p.step % d))) fun nxtSum ↦
        .letBind (.natMod nxtSum (up d)) fun nxt ↦
        .letBind (.cons nxt revP) fun revP' ↦ .pair nxt revP')
      (fun t sem ↦ ∃ cur revP, sem = (up cur, revP.map up) ∧ cur = (p.start + t * p.step) % d ∧
        revP = ((List.range (t + 1)).map fun j ↦ (p.start + j * p.step) % d).reverse)
      ⟨p.start % d, [p.start % d], rfl, by simp, by simp⟩
      fun t _ _ ⟨cur, revP, hsem, hcur, hrev⟩ ↦ by
        subst hsem; have hcur_lt := hcur ▸ Nat.mod_lt _ hd; have hb_lt := Nat.mod_lt p.step hd
        set nxt := (cur + p.step % d) % d
        have hnxt : nxt = (p.start + (t + 1) * p.step) % d := by
          dsimp only [nxt]; rw [hcur, Nat.add_mod_mod, Nat.mod_add_mod,
            show p.start + (t + 1) * p.step = p.start + t * p.step + p.step by ring]
        refine ⟨(up nxt, (nxt :: revP).map up), ⟨nxt, nxt :: revP, rfl, hnxt, ?_⟩, ?_⟩
        · rw [List.range_succ, List.map_append, List.reverse_append, List.map_singleton,
            List.reverse_singleton, List.singleton_append, ← hrev, hnxt]
        · refine (intEvalAndCost_let_fst (intEvalAndCost_let_snd (intEvalAndCost_let_natAdd
            (intEvalAndCost_let_natMod (intEvalAndCost_let_cons (intEvalAndCost_pair _ _)))))).mono
            ?_
          have := max_le (bitLen_mono hcur_lt.le) (bitLen_mono hb_lt.le)
          have := fastIntOpCost_add_lt_d hcur_lt hb_lt; nlinarith
  subst hsemF; have hrev_len : revPF.length = p.bound + 1 := by simp [hrevF]
  have hrev_rev : revPF.reverse = p.toList.map (· % d) := by
    rw [hrevF, List.reverse_reverse, Nat.ArithProg.toList_eq_map_range, List.map_map]; rfl
  refine (intEvalAndCost_let_nil (intEvalAndCost_let_cons (intEvalAndCost_let_pair
    (intEvalAndCost_letBind hiter_ec
      (intEvalAndCost_let_snd (hrev_rev ▸ intEvalAndCost_listReverse_nat revPF)))))).mono ?_
  nlinarith

private lemma combineModsExpr_spec {d : ℕ} {acc pMods : List ℕ}
    (hacc : ∀ u ∈ acc, u < d) (hpM : ∀ v ∈ pMods, v < d) (hpM_pos : 1 ≤ pMods.length) :
    intEvalAndCost (combineModsExpr (up d) (acc.map up) (pMods.map up))
      ((acc.flatMap fun u ↦ pMods.map fun v ↦ (u + v) % d).map up)
      (25 * (acc.length * pMods.length + 1) * (bitLen d) ^ 2) := by
  have hbd_sq : bitLen d ≤ (bitLen d) ^ 2 := le_self_pow₀ (bitLen_pos d) (by decide)
  have h1_sq : 1 ≤ (bitLen d) ^ 2 := one_le_pow₀ (bitLen_pos d)
  let inStep : ValTy.Sem ℚ .nat → ValTy.Sem ℚ (.list .nat) → ValTy.Sem ℚ .nat →
      AlgExpr (ValTy.Sem ℚ) (.list .nat) := fun uMod r vMod ↦
    .letBind (.natAdd uMod vMod) fun s ↦ .letBind (.natMod s (up d)) fun rem ↦ .cons rem r
  have hinner : ∀ (u : ℕ) (_ : u < d) (r₀ : List ℕ),
      intEvalAndCost (.listFoldl (pMods.map up) (r₀.map up) (inStep (up u)))
        (((pMods.map fun v ↦ (u + v) % d).reverse ++ r₀).map up)
        (1 + pMods.length * (1 + 20 * (bitLen d) ^ 2)) := fun u hu r₀ ↦ by
    obtain ⟨_, ⟨rF, hsem, hrF⟩, hec⟩ :=
      intEvalAndCost_listFoldl_const (pMods.map up) (20 * (bitLen d) ^ 2) (r₀.map up)
        (inStep (up u)) (fun pref sem ↦ ∃ r : List ℕ, sem = r.map up ∧
          r = ((pref.map down).map fun v ↦ (u + v) % d).reverse ++ r₀) ⟨r₀, rfl, by simp⟩
        fun pref vU _ _ hsplit ⟨r, hsem, hr⟩ ↦ by
          subst hsem
          have hv_lt : vU.down < d := hpM _ (by
            rcases List.mem_map.mp (hsplit ▸ List.mem_append_right _ List.mem_cons_self) with
              ⟨w, hw, rfl⟩; exact hw)
          refine ⟨(((u + vU.down) % d) :: r).map up, ⟨((u + vU.down) % d) :: r, rfl,
            by simp [hr, List.map_append]⟩, ?_⟩
          have hcons_ec := intEvalAndCost_cons (a := .nat) (up ((u + vU.down) % d)) (r.map up)
          refine (intEvalAndCost_let_natAdd (k := fun s ↦
            .letBind (.natMod s (up d)) fun rem ↦ .cons rem (r.map up))
            (intEvalAndCost_let_natMod (k := fun rem ↦ .cons rem (r.map up)) hcons_ec)).mono ?_
          have := max_le (bitLen_mono hu.le) (bitLen_mono hv_lt.le)
          have := fastIntOpCost_add_lt_d hu hv_lt; omega
    subst hsem; simp only [List.map_map, Function.comp_def, List.map_id',
      List.length_map] at hrF hec
    subst hrF; exact hec
  obtain ⟨_, ⟨revAll, hsemO, hrevAll⟩, houter_ec⟩ :=
    intEvalAndCost_listFoldl_const (acc.map up) (1 + pMods.length * (1 + 20 * (bitLen d) ^ 2))
      [] (fun revOut uMod ↦ .listFoldl (pMods.map up) revOut (inStep uMod))
      (fun pref sem ↦ ∃ r : List ℕ, sem = r.map up ∧
        r = ((pref.map down).flatMap fun u ↦ pMods.map fun v ↦ (u + v) % d).reverse)
      ⟨[], rfl, by simp⟩ fun pref uU _ _ hsplit ⟨r, hsem, hr⟩ ↦ by
        subst hsem
        have hu_mem : uU.down ∈ acc := by
          rcases List.mem_map.mp (hsplit ▸ List.mem_append_right _ List.mem_cons_self) with
            ⟨w, hw, rfl⟩; exact hw
        exact ⟨_, ⟨_, rfl, by simp [hr, List.map_append, List.flatMap_append]⟩,
          hinner uU.down (hacc _ hu_mem) r⟩
  subst hsemO
  simp only [List.map_map, Function.comp_def, List.map_id', List.length_map] at hrevAll houter_ec
  have hrev_len : revAll.length = acc.length * pMods.length := by
    simp [hrevAll, List.length_flatMap, List.map_const']
  have hrev_ec := intEvalAndCost_listReverse_nat revAll
  rw [hrevAll, List.reverse_reverse, ← hrevAll, hrev_len] at hrev_ec
  refine (intEvalAndCost_let_nil (intEvalAndCost_letBind houter_ec hrev_ec)).mono ?_
  have := Nat.le_mul_of_pos_right acc.length hpM_pos; nlinarith

private lemma gapPass2Step_spec {d M : ℕ} (hd : 1 ≤ d) {pref : List Nat.ArithProg}
    (shF : ℕ) (p : Nat.ArithProg) {acc : List ℕ} (hp_a : p.start ≤ M) (hp_b : p.step ≤ M)
    (hacc : acc = ((Nat.GeneralizedAP.mk pref).toList.map (shF + ·)).map (· % d)) :
    intEvalAndCost (gapPass2StepExpr (up d) (acc.map up) (up p.start, (up p.step, up p.bound)))
      ((((Nat.GeneralizedAP.mk (pref ++ [p])).toList.map (shF + ·)).map (· % d)).map up)
      (2 * fastIntOpCost M M + 40 * (bitLen d) ^ 2 +
        50 * (Nat.GeneralizedAP.mk (pref ++ [p])).prodSize * (bitLen d) ^ 2) := by
  have hbd_sq : bitLen d ≤ (bitLen d) ^ 2 := le_self_pow₀ (bitLen_pos d) (by decide)
  have h1_sq : 1 ≤ (bitLen d) ^ 2 := one_le_pow₀ (bitLen_pos d)
  have hc_ad := (int_fastIntOpCost_le_add_diag p.start d).trans (Nat.add_le_add
    (int_fastIntOpCost_mono hp_a hp_a) (int_fastIntOpCost_diag_le_four_mul_sq d))
  have hc_bd := (int_fastIntOpCost_le_add_diag p.step d).trans (Nat.add_le_add
    (int_fastIntOpCost_mono hp_b hp_b) (int_fastIntOpCost_diag_le_four_mul_sq d))
  have hgc_ec := intEvalAndCost_letBind (genProgModsExpr_spec hd p)
    (combineModsExpr_spec (d := d) (acc := acc) (pMods := p.toList.map (· % d))
      (fun _ hu ↦ by
        rw [hacc] at hu; rcases List.mem_map.mp hu with ⟨_, _, rfl⟩; exact Nat.mod_lt _ hd)
      (fun _ hv ↦ by rcases List.mem_map.mp hv with ⟨_, _, rfl⟩; exact Nat.mod_lt _ hd) (by simp))
  have hacc'_eq : (acc.flatMap fun u ↦ (p.toList.map (· % d)).map fun v ↦ (u + v) % d) =
      ((Nat.GeneralizedAP.mk (pref ++ [p])).toList.map (shF + ·)).map (· % d) := by
    simp only [hacc, Nat.GeneralizedAP.toList_eq_listSum, int_listSum_append_singleton,
      List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def, Nat.add_mod_mod,
      Nat.mod_add_mod, add_assoc]
  have hprod_next : acc.length * (p.bound + 1) = (Nat.GeneralizedAP.mk (pref ++ [p])).prodSize := by
    rw [show acc.length = (Nat.GeneralizedAP.mk pref).prodSize by simp [hacc],
      Nat.GeneralizedAP.prodSize_append, Nat.GeneralizedAP.prodSize_cons,
      Nat.GeneralizedAP.prodSize_nil, mul_one]
  have hbp_le : p.bound + 1 ≤ (Nat.GeneralizedAP.mk (pref ++ [p])).prodSize := by
    rw [Nat.GeneralizedAP.prodSize_append, Nat.GeneralizedAP.prodSize_cons,
      Nat.GeneralizedAP.prodSize_nil, mul_one]
    exact Nat.le_mul_of_pos_left _ (Nat.GeneralizedAP.prodSize_pos _)
  rw [hacc'_eq, List.length_map, p.length_toList, hprod_next] at hgc_ec
  refine (intEvalAndCost_let_fst (intEvalAndCost_let_snd (intEvalAndCost_let_fst
    (intEvalAndCost_let_snd (intEvalAndCost_let_natMod (intEvalAndCost_let_natMod hgc_ec)))))).mono
    ?_
  nlinarith

private lemma gapPass1_step_spec {d M sh : ℕ} (hd : 1 ≤ d) (hsh_lt : sh < d)
    (revNt : List Nat.ArithProg) (p : Nat.ArithProg) (hp_a : p.start ≤ M) :
    let sh' := if p.bound = 0 then (sh + p.start % d) % d else sh
    let revNt' := if p.bound = 0 then revNt else p :: revNt
    sh' < d ∧ intEvalAndCost (gapPass1StepExpr (up d) (up sh, toGapSem (encodeGAP ⟨revNt⟩))
      (up p.start, (up p.step, up p.bound))) (up sh', toGapSem (encodeGAP ⟨revNt'⟩))
      (p.bound + fastIntOpCost M M + 32 * (bitLen d) ^ 2) := by
  have h1_sq : 1 ≤ (bitLen d) ^ 2 := one_le_pow₀ (bitLen_pos d)
  have hbd_sq : bitLen d ≤ (bitLen d) ^ 2 := le_self_pow₀ (bitLen_pos d) (by decide)
  have hcM1 := fastIntOpCost_pos M M
  have hc_ad := (int_fastIntOpCost_le_add_diag p.start d).trans (Nat.add_le_add
    (int_fastIntOpCost_mono hp_a hp_a) (int_fastIntOpCost_diag_le_four_mul_sq d))
  rcases Nat.eq_zero_or_pos p.bound with hb0 | hbpos
  · set sh' := (sh + p.start % d) % d; have ha_lt := Nat.mod_lt p.start hd
    have := (max_le (bitLen_mono hsh_lt.le) (bitLen_mono ha_lt.le)).trans hbd_sq
    have := fastIntOpCost_add_lt_d hsh_lt ha_lt; simp only [hb0, ↓reduceIte]
    refine ⟨Nat.mod_lt _ hd, ?_⟩
    have h_mod : intEvalAndCost (.letBind (.natMod (up p.start) (up d)) fun aMod ↦
        .letBind (.natAdd (up sh) aMod) fun s ↦ .letBind (.natMod s (up d)) fun shMod' ↦
        .pair shMod' (toGapSem (encodeGAP ⟨revNt⟩)))
        (up sh', toGapSem (encodeGAP ⟨revNt⟩))
        (fastIntOpCost p.start d + (max (bitLen sh) (bitLen (p.start % d)) +
          (fastIntOpCost (sh + p.start % d) d + 1))) := ⟨rfl, le_rfl⟩
    refine (intEvalAndCost_let_fst (intEvalAndCost_let_snd (intEvalAndCost_let_fst
      (intEvalAndCost_let_snd (intEvalAndCost_let_snd (intEvalAndCost_let_natLit
      (intEvalAndCost_let_natEq (intEvalAndCost_ite_pos (rfl : 0 = 0) h_mod)))))))).mono ?_
    rw [bitLen_zero, max_self]; omega
  · have hb_ne : p.bound ≠ 0 := by omega
    have hbb := max_le (int_bitLen_le_self_of_pos hbpos) hbpos
    simp only [hb_ne, ↓reduceIte]; refine ⟨hsh_lt, ?_⟩
    have h_pair_eq : ((up sh, (up p.start, (up p.step, up p.bound)) ::
        toGapSem (encodeGAP ⟨revNt⟩)) :
        ValTy.Sem ℚ (.prod .nat (.list (.prod .nat (.prod .nat .nat))))) =
        (up sh, toGapSem (encodeGAP ⟨p :: revNt⟩)) := by
      simp only [encodeGAP_def, toGapSem_def, List.map_cons]
    have h_p : intEvalAndCost (.letBind (.cons (a := .prod .nat (.prod .nat .nat))
        (up p.start, (up p.step, up p.bound)) (toGapSem (encodeGAP ⟨revNt⟩)))
        fun revNt' ↦ .pair (a := .nat) (b := .list (.prod .nat (.prod .nat .nat)))
          (up sh) revNt') (up sh, toGapSem (encodeGAP ⟨p :: revNt⟩)) (1 + 1) := by
      rw [← h_pair_eq]
      exact intEvalAndCost_let_cons (a := .prod .nat (.prod .nat .nat))
        (k := fun revNt' ↦ .pair (a := .nat) (b := .list (.prod .nat (.prod .nat .nat)))
          (up sh) revNt')
        (intEvalAndCost_pair (a := .nat) (b := .list (.prod .nat (.prod .nat .nat))) _ _)
    refine (intEvalAndCost_let_fst (intEvalAndCost_let_snd (intEvalAndCost_let_fst
      (intEvalAndCost_let_snd (intEvalAndCost_let_snd (intEvalAndCost_let_natLit
      (intEvalAndCost_let_natEq (intEvalAndCost_ite_neg hb_ne h_p)))))))).mono ?_
    rw [bitLen_zero]; omega

private lemma gapPass1_spec {d M : ℕ} (hd : 1 ≤ d) (g : Nat.GeneralizedAP)
    (hM : ∀ p ∈ g.components, p.start ≤ M ∧ p.step ≤ M) :
    ∃ (shF : ℕ) (revNtF : List Nat.ArithProg),
      shF = g.singletonShift % d ∧ revNtF = g.nontrivialComponents.reverse ∧
      intEvalAndCost (.listFoldl (toGapSem (encodeGAP g)) (up 0, []) (gapPass1StepExpr (up d)))
        (up shF, toGapSem (encodeGAP ⟨revNtF⟩))
        (1 + g.prodSize + g.dim * (fastIntOpCost M M + 33 * (bitLen d) ^ 2)) := by
  have hcM1 := fastIntOpCost_pos M M
  have h1_sq : 1 ≤ (bitLen d) ^ 2 := one_le_pow₀ (bitLen_pos d)
  have hlen_g : (toGapSem (encodeGAP g)).length = g.components.length := by
    rw [length_toGapSem, length_encodeGAP, Nat.GeneralizedAP.dim_eq_length]
  let p1W : ValTy.Sem ℚ (.prod .nat (.prod .nat .nat)) → ℕ :=
    fun it ↦ it.2.2.down + fastIntOpCost M M + 32 * (bitLen d) ^ 2
  obtain ⟨_, ⟨shF, revNtF, hsem1, _, hshF_eq, hrevNtF⟩, hp1_ec⟩ :=
    intEvalAndCost_listFoldl (toGapSem (encodeGAP g)) p1W (up 0, []) (gapPass1StepExpr (up d))
      (fun pref sem ↦ ∃ sh revNt, sem = (up sh, toGapSem (encodeGAP ⟨revNt⟩)) ∧ sh < d ∧
        sh = (Nat.GeneralizedAP.mk (g.components.take pref.length)).singletonShift % d ∧
        revNt = (Nat.GeneralizedAP.mk (g.components.take pref.length)).nontrivialComponents.reverse)
      ⟨0, [], rfl, hd, by simp [Nat.GeneralizedAP.singletonShift_eq_sum_filter],
        by simp [Nat.GeneralizedAP.nontrivialComponents_eq_filter]⟩
      fun pref it suf _ hsplit ⟨sh, revNt, hsem, hsh_lt, hsh_eq, hrev_eq⟩ ↦ by
        subst hsem
        have hlen_tot : g.components.length = pref.length + 1 + suf.length := by
          have := congrArg List.length hsplit; rw [hlen_g] at this; simp at this; omega
        set p := g.components[pref.length]'(by omega)
        have hit_eq : it = (up p.start, (up p.step, up p.bound)) := by
          have h1 : (toGapSem (encodeGAP g))[pref.length]'(by rw [hlen_g]; omega) = it := by
            simp [hsplit, List.getElem_append_right]
          simpa [encodeGAP_def, toGapSem_def, p] using h1.symm
        subst hit_eq
        have htake :=
          List.take_succ_eq_append_getElem (l := g.components) (i := pref.length) (by omega)
        obtain ⟨hsh'_lt, hec⟩ := gapPass1_step_spec hd hsh_lt revNt p (hM p (List.getElem_mem _)).1
        have hsh' : (if p.bound = 0 then (sh + p.start % d) % d else sh) =
            (Nat.GeneralizedAP.mk (g.components.take (pref.length + 1))).singletonShift % d := by
          rw [htake, Nat.GeneralizedAP.singletonShift_eq_sum_filter, List.filter_append]
          split_ifs with hb
          · have hf : [p].filter (fun q : Nat.ArithProg ↦ q.bound = 0) = [p] := by simp [hb]
            rw [hf, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
              ← Nat.GeneralizedAP.singletonShift_eq_sum_filter, Nat.add_mod_mod, hsh_eq,
                Nat.mod_add_mod]
          · have hf : [p].filter (fun q : Nat.ArithProg ↦ q.bound = 0) = [] := by simp [hb]
            rw [hf, List.append_nil, ← Nat.GeneralizedAP.singletonShift_eq_sum_filter, ← hsh_eq]
        have hrev' : (if p.bound = 0 then revNt else p :: revNt) = (Nat.GeneralizedAP.mk
            (g.components.take (pref.length + 1))).nontrivialComponents.reverse := by
          rw [htake, Nat.GeneralizedAP.nontrivialComponents_eq_filter, List.filter_append]
          split_ifs with hb
          · have hf : [p].filter (fun q : Nat.ArithProg ↦ 0 < q.bound) = [] := by simp [hb]
            rw [hf, List.append_nil, ← Nat.GeneralizedAP.nontrivialComponents_eq_filter, hrev_eq]
          · have hf : [p].filter (fun q : Nat.ArithProg ↦ 0 < q.bound) = [p] := by
              simp [Nat.pos_of_ne_zero hb]
            rw [hf, List.reverse_append, List.reverse_singleton, List.singleton_append,
              ← Nat.GeneralizedAP.nontrivialComponents_eq_filter, hrev_eq]
        exact ⟨_, ⟨_, _, rfl, hsh'_lt, by simpa using hsh', by simpa using hrev'⟩, hec⟩
  subst hsem1; rw [hlen_g, List.take_length] at hshF_eq hrevNtF
  have hp1_sum : ((toGapSem (encodeGAP g)).map fun x ↦ 1 + p1W x).sum ≤
      g.prodSize + g.dim * (fastIntOpCost M M + 33 * (bitLen d) ^ 2) := by
    have hmap : ((toGapSem (encodeGAP g)).map fun x ↦ 1 + p1W x) =
        g.components.map fun p ↦ p.bound + (fastIntOpCost M M + (32 * (bitLen d) ^ 2 + 1)) := by
      simp only [encodeGAP_def, toGapSem_def, List.map_map, Function.comp_def, p1W]
      exact List.map_congr_left fun _ _ ↦ by omega
    have hlin : ∀ cs : List Nat.ArithProg, ∀ K : ℕ,
        (cs.map fun p ↦ p.bound + K).sum = (cs.map Nat.ArithProg.bound).sum + cs.length * K := by
      intro cs K; induction cs with | nil => simp | cons _ _ ih => simp [ih]; ring
    rw [hmap, hlin, ← Nat.GeneralizedAP.dim_eq_length]
    exact Nat.add_le_add (sum_bounds_le_prodSize g) (Nat.mul_le_mul_left g.dim (by omega))
  exact ⟨shF, revNtF, hshF_eq, hrevNtF, hp1_ec.mono (by omega)⟩

private lemma gapPass2_loop_spec {d M : ℕ} (hd : 1 ≤ d) (g : Nat.GeneralizedAP)
    (hM : ∀ p ∈ g.components, p.start ≤ M ∧ p.step ≤ M) :
    ∀ (pref suf : List Nat.ArithProg) (acc : List ℕ), g.nontrivialComponents = pref ++ suf →
      acc = ((Nat.GeneralizedAP.mk pref).toList.map (g.singletonShift + ·)).map (· % d) →
      intEvalAndCost
        (.listFoldl (toGapSem (encodeGAP ⟨suf⟩)) (acc.map up) (gapPass2StepExpr (up d)))
        ((g.toList.map (· % d)).map up)
        (1 + suf.length * (2 * fastIntOpCost M M + 41 * (bitLen d) ^ 2) +
          50 * (∑ i ∈ Finset.Ico pref.length g.nontrivialComponents.length,
            (Nat.GeneralizedAP.mk (g.nontrivialComponents.take (i + 1))).prodSize) *
            (bitLen d) ^ 2) := by
  intro pref suf; induction suf generalizing pref with
  | nil =>
    intro acc hnt hacc; rw [List.append_nil] at hnt; subst hnt
    rw [show encodeGAP ⟨[]⟩ = [] from rfl, toGapSem_nil, hacc,
      ← toList_eq_nontrivialComponents_map_add g]
    exact (intEvalAndCost_listFoldl_nil _ _).mono (by omega)
  | cons p tl ih =>
    intro acc hnt hacc
    have hp_mem : p ∈ g.components := by
      have hp_nt : p ∈ g.nontrivialComponents := hnt ▸ List.mem_append_right _ List.mem_cons_self
      rw [Nat.GeneralizedAP.nontrivialComponents_eq_filter, List.mem_filter] at hp_nt; exact hp_nt.1
    obtain ⟨hp_a, hp_b⟩ := hM p hp_mem
    let acc' := ((Nat.GeneralizedAP.mk (pref ++ [p])).toList.map (g.singletonShift + ·)).map (· % d)
    have hih := ih (pref ++ [p]) acc' (by simp [hnt]) rfl
    have htake_eq : g.nontrivialComponents.take (pref.length + 1) = pref ++ [p] := by
      have hnt' : g.nontrivialComponents = (pref ++ [p]) ++ tl := by simp [hnt]
      rw [hnt', List.take_left' (by simp)]
    have hpref_lt : pref.length < g.nontrivialComponents.length := by rw [hnt]; simp
    have hsum_split : (∑ i ∈ Finset.Ico pref.length g.nontrivialComponents.length,
          (Nat.GeneralizedAP.mk (g.nontrivialComponents.take (i + 1))).prodSize) =
        (Nat.GeneralizedAP.mk (pref ++ [p])).prodSize +
          ∑ i ∈ Finset.Ico (pref.length + 1) g.nontrivialComponents.length,
            (Nat.GeneralizedAP.mk (g.nontrivialComponents.take (i + 1))).prodSize := by
      have hico : Finset.Ico pref.length g.nontrivialComponents.length =
          insert pref.length (Finset.Ico (pref.length + 1) g.nontrivialComponents.length) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hico, Finset.sum_insert (by simp), htake_eq]
    simp only [List.length_append, List.length_singleton] at hih
    refine (intEvalAndCost_listFoldl_cons (up p.start, (up p.step, up p.bound))
      (toGapSem (encodeGAP ⟨tl⟩)) (acc.map up) (acc'.map up) ((g.toList.map (· % d)).map up)
      (gapPass2StepExpr (up d))
      (gapPass2Step_spec hd g.singletonShift p hp_a hp_b hacc) hih).mono ?_
    have h1_sq : 1 ≤ (bitLen d) ^ 2 := one_le_pow₀ (bitLen_pos d)
    rw [List.length_cons, hsum_split]; nlinarith

private lemma gapPass2Fold_spec {d M : ℕ} (hd : 1 ≤ d) (g : Nat.GeneralizedAP)
    (hM : ∀ p ∈ g.components, p.start ≤ M ∧ p.step ≤ M) {shF : ℕ} {revNtF : List Nat.ArithProg}
    (hshF : shF = g.singletonShift % d) (hrevNt : revNtF = g.nontrivialComponents.reverse) :
    intEvalAndCost (gapPass2FoldExpr (up d) (up shF, toGapSem (encodeGAP ⟨revNtF⟩)))
      ((g.toList.map (· % d)).map up)
      (g.dim * (2 * fastIntOpCost M M + 43 * (bitLen d) ^ 2) +
        100 * g.prodSize * (bitLen d) ^ 2 + 10) := by
  have h1_sq : 1 ≤ (bitLen d) ^ 2 := one_le_pow₀ (bitLen_pos d)
  let nt := g.nontrivialComponents
  have hp2_ec := gapPass2_loop_spec hd g hM [] nt [shF] rfl
    (by simp [hshF, Nat.GeneralizedAP.toList_eq_listSum])
  rw [List.length_nil, show Finset.Ico 0 nt.length = Finset.range nt.length by ext; simp] at hp2_ec
  have hnt_le_dim : nt.length ≤ g.dim := by
    rw [Nat.GeneralizedAP.dim_eq_length]
    dsimp only [nt]
    rw [Nat.GeneralizedAP.nontrivialComponents_eq_filter]
    exact List.length_filter_le _ _
  have hpref_sum := Nat.GeneralizedAP.sum_prefix_nontrivialComponents_prodSize_le_two_mul g
  have hrev_nt : (toGapSem (encodeGAP ⟨revNtF⟩)).reverse = toGapSem (encodeGAP ⟨nt⟩) := by
    rw [reverse_toGapSem, encodeGAP_def, encodeGAP_def, hrevNt, ← List.map_reverse,
      List.reverse_reverse]
  refine (intEvalAndCost_let_fst (intEvalAndCost_let_snd (intEvalAndCost_letBind
    (intEvalAndCost_listReverse (toGapSem (encodeGAP ⟨revNtF⟩)))
    (intEvalAndCost_let_nil (intEvalAndCost_let_cons (hrev_nt.symm ▸ hp2_ec)))))).mono ?_
  have hrev_len : (toGapSem (encodeGAP ⟨revNtF⟩)).length ≤ g.dim := by
    rw [length_toGapSem, length_encodeGAP, Nat.GeneralizedAP.dim_mk, hrevNt, List.length_reverse]
    exact hnt_le_dim
  have hm1 := Nat.mul_le_mul_right (2 * fastIntOpCost M M + 41 * (bitLen d) ^ 2) hnt_le_dim
  have hm2 := Nat.mul_le_mul_right ((bitLen d) ^ 2) (Nat.mul_le_mul_left 50 hpref_sum)
  have hg1 : g.dim ≤ g.dim * (bitLen d) ^ 2 := Nat.le_mul_of_pos_right _ h1_sq
  dsimp only [nt] at hm1 hm2 ⊢; nlinarith

/-- Joint evaluation-and-bit-cost specification for `intGapPreprocessProg`. -/
theorem intGapPreprocessProg_evalAndCost {d M : ℕ} (hd : 1 ≤ d) (g : Nat.GeneralizedAP)
    (hM : ∀ p ∈ g.components, p.start ≤ M ∧ p.step ≤ M) :
    intEvalAndCost (intGapPreprocessProg.expr (up d, toGapSem (encodeGAP g)))
      ((g.toList.map (· % d)).map up)
      (200 * ((g.dim + 1) * fastIntOpCost M M + (g.dim + g.prodSize) * (bitLen d) ^ 2)) := by
  set A := fastIntOpCost M M; set B := (bitLen d) ^ 2; set C := g.dim; set D := g.prodSize
  have h1_sq : 1 ≤ B := one_le_pow₀ (bitLen_pos d); have hcM1 : 1 ≤ A := fastIntOpCost_pos M M
  obtain ⟨shF, revNtF, hshF_eq, hrevNtF, hp1_ec⟩ := gapPass1_spec hd g hM
  have hp1_ec' : intEvalAndCost
      (.listFoldl (toGapSem (encodeGAP g)) (up 0, []) (gapPass1StepExpr (up d)))
      (up shF, toGapSem (encodeGAP ⟨revNtF⟩)) (1 + D + C * (A + 33 * B)) := hp1_ec
  have hp2_ec' : intEvalAndCost (gapPass2FoldExpr (up d) (up shF, toGapSem (encodeGAP ⟨revNtF⟩)))
      ((g.toList.map (· % d)).map up) (C * (2 * A + 43 * B) + 100 * D * B + 10) :=
    gapPass2Fold_spec hd g hM hshF_eq hrevNtF
  have hrun := intEvalAndCost_letBind hp1_ec' hp2_ec'
  have hstep : intEvalAndCost (intGapPreprocessProg.expr (up d, toGapSem (encodeGAP g)))
      ((g.toList.map (· % d)).map up)
      (1 + (1 + (bitLen 0 + (1 + (1 + (1 + D + C * (A + 33 * B) +
        (C * (2 * A + 43 * B) + 100 * D * B + 10))))))) := by
    dsimp only [intGapPreprocessProg]
    exact intEvalAndCost_let_fst (intEvalAndCost_let_snd (intEvalAndCost_let_natLit
      (intEvalAndCost_let_nil (intEvalAndCost_let_pair hrun))))
  refine hstep.mono ?_
  have hp_le : D ≤ D * B := Nat.le_mul_of_pos_right _ h1_sq
  have h16_le : 16 ≤ 200 * A := (by decide : 16 ≤ 200 * 1).trans (Nat.mul_le_mul_left 200 hcM1)
  have h3_le : 3 * (C * A) ≤ 200 * (C * A) := Nat.mul_le_mul_right _ (by decide)
  have h76_le : 76 * (C * B) ≤ 200 * (C * B) := Nat.mul_le_mul_right _ (by decide)
  have h100_le : 100 * (D * B) + D ≤ 200 * (D * B) := by omega
  have heq1 : 1 + (1 + (bitLen 0 + (1 + (1 + (1 + D + C * (A + 33 * B) +
      (C * (2 * A + 43 * B) + 100 * D * B + 10)))))) =
      16 + (3 * (C * A) + (76 * (C * B) + (100 * (D * B) + D))) := by rw [bitLen_zero]; ring
  have heq2 : 200 * ((C + 1) * A + (C + D) * B) =
      200 * A + (200 * (C * A) + (200 * (C * B) + 200 * (D * B))) := by ring
  rw [heq1, heq2]
  exact Nat.add_le_add h16_le (Nat.add_le_add h3_le (Nat.add_le_add h76_le h100_le))

/-- Algebraic correctness of `intGapPreprocessProg`: for all
`1 ≤ d` and `g : Nat.GeneralizedAP`, evaluating `intGapPreprocessProg` on `(d, encodeGAP g)`
returns `g.toList.map (· % d)`. -/
theorem intGapPreprocessProg_eval {d : ℕ} (hd : 1 ≤ d) (g : Nat.GeneralizedAP) :
    intGapPreprocessProg.evalInt (d, encodeGAP g) = g.toList.map (· % d) :=
  (int_prog_of_evalAndCost intGapPreprocessProg (d, encodeGAP g) (g.toList.map (· % d)) _
    (intGapPreprocessProg_evalAndCost hd g fun _ hp ↦
      ⟨(le_max_left _ _).trans (List.le_sum_of_mem (List.mem_map_of_mem hp)),
       (le_max_right _ _).trans (List.le_sum_of_mem (List.mem_map_of_mem hp))⟩)).1

/-- Explicit bit-cost bound for `intGapPreprocessProg`, valid for all `1 ≤ d`. -/
theorem intGapPreprocessProg_bitCost_le {d M : ℕ} (hd : 1 ≤ d) (g : Nat.GeneralizedAP)
    (hM : ∀ p ∈ g.components, p.start ≤ M ∧ p.step ≤ M) :
    intGapPreprocessProg.bitCostInt (d, encodeGAP g) ≤
      200 * ((g.dim + 1) * fastIntOpCost M M + (g.dim + g.prodSize) * (bitLen d) ^ 2) :=
  (int_prog_of_evalAndCost intGapPreprocessProg (d, encodeGAP g) (g.toList.map (· % d)) _
    (intGapPreprocessProg_evalAndCost hd g hM)).2

/-- Lemma 5.3: under `IsStrongDivisorPair n α β δ S T` with
`1 ≤ n`, `1 ≤ d`, `0 ≤ α`, `0 ≤ β`, and `0 ≤ δ`, `intGapPreprocessProg` evaluates both `S` and `T`
modulo `d` in deterministic time `O((bitLen d)² · (n ^ (α + δ) + n ^ β) · (log (n + 2))²)`. -/
theorem intGapPreprocessProg_bitCost_strongDivisorPair {n d : ℕ} {α β δ : ℝ}
    {S T : Nat.GeneralizedAP} (hn : 1 ≤ n) (hd : 1 ≤ d) (hα : 0 ≤ α) (_hβ : 0 ≤ β)
    (_hδ : 0 ≤ δ) (hST : IsStrongDivisorPair n α β δ S T) :
    let B := 160000 * ((⌈α⌉₊ + 2 : ℕ) : ℝ) ^ 2 * (bitLen d : ℝ) ^ 2 *
      ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * (Real.log ((n : ℝ) + 2)) ^ 2
    (intGapPreprocessProg.evalInt (d, encodeGAP S) = S.toList.map (· % d) ∧
     (intGapPreprocessProg.bitCostInt (d, encodeGAP S) : ℝ) ≤ B) ∧
    (intGapPreprocessProg.evalInt (d, encodeGAP T) = T.toList.map (· % d) ∧
     (intGapPreprocessProg.bitCostInt (d, encodeGAP T) : ℝ) ≤ B) := by
  rw [isStrongDivisorPair_iff] at hST
  obtain ⟨hSc, hTc, hdS, hdT, hcS, hcT, _, _, hpS, hpT, _⟩ := hST
  have hsingle : ∀ g : Nat.GeneralizedAP, g.components ≠ [] → (g.dim : ℝ) ≤ (n : ℝ) ^ δ →
      (∀ p ∈ g.components, 0 < p.step ∧
        (p.start : ℝ) ≤ Real.exp ((n : ℝ) ^ α) ∧ (p.step : ℝ) ≤ Real.exp ((n : ℝ) ^ α)) →
      (g.prodSize : ℝ) ≤ (n : ℝ) ^ β →
      intGapPreprocessProg.evalInt (d, encodeGAP g) = g.toList.map (· % d) ∧
      (intGapPreprocessProg.bitCostInt (d, encodeGAP g) : ℝ) ≤
        160000 * ((⌈α⌉₊ + 2 : ℕ) : ℝ) ^ 2 * (bitLen d : ℝ) ^ 2 *
          ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * (Real.log ((n : ℝ) + 2)) ^ 2 := by
    intro g hgc hgd hgc_b hgp; refine ⟨intGapPreprocessProg_eval hd g, ?_⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnα1 : (1 : ℝ) ≤ (n : ℝ) ^ α := Real.one_le_rpow hn1 hα
    let M : ℕ := ⌊Real.exp ((n : ℝ) ^ α)⌋₊
    have hM1 : 1 ≤ M := Nat.le_floor (by simpa using Real.one_le_exp (by positivity))
    have hco : (intGapPreprocessProg.bitCostInt (d, encodeGAP g) : ℝ) ≤
        200 * (((g.dim : ℝ) + 1) * (fastIntOpCost M M : ℝ) +
          ((g.dim : ℝ) + (g.prodSize : ℝ)) * (bitLen d : ℝ) ^ 2) :=
      (Nat.cast_le.mpr (intGapPreprocessProg_bitCost_le hd g fun p hp ↦
        ⟨Nat.le_floor (hgc_b p hp).2.1, Nat.le_floor (hgc_b p hp).2.2⟩)).trans_eq
        (by push_cast; ring)
    have hdim1 : (g.dim : ℝ) + 1 ≤ 2 * (n : ℝ) ^ δ := by
      have : (1 : ℝ) ≤ (g.dim : ℝ) := by
        rw [Nat.GeneralizedAP.dim_eq_length]; exact_mod_cast List.length_pos_iff.mpr hgc
      linarith
    have hLN_half : (1 : ℝ) / 2 ≤ Real.log ((n : ℝ) + 2) :=
      int_half_le_log_two.trans (Real.log_le_log (by positivity) (by linarith))
    have hlog_B := int_log_add_two_le_ceil_mul_log hn (by positivity)
      (by linarith : (n : ℝ) ^ α ≤ 3 * (n : ℝ) ^ α)
    have hfast := int_fastIntOpCost_le_of_le_exp hM1 hnα1 (Nat.floor_le (Real.exp_pos _).le)
    let U := ((⌈α⌉₊ + 2 : ℕ) : ℝ) ^ 2 * (Real.log ((n : ℝ) + 2)) ^ 2
    let V := (bitLen d : ℝ) ^ 2 * ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β)
    have hU1 : 1 ≤ U := by
      have : (2 : ℝ) ≤ ((⌈α⌉₊ + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 ⌈α⌉₊
      dsimp only [U]; rw [← mul_pow]; exact one_le_pow₀ (by nlinarith)
    have hfast' : (fastIntOpCost M M : ℝ) ≤ 192 * (n : ℝ) ^ α * U :=
      (hfast.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_B 2) (by positivity))).trans_eq
        (by dsimp only [U]; ring)
    have hbd1 : (1 : ℝ) ≤ (bitLen d : ℝ) ^ 2 := by exact_mod_cast one_le_pow₀ (bitLen_pos d)
    have hδ_αδ : (n : ℝ) ^ δ ≤ (n : ℝ) ^ (α + δ) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have hV_ge : (n : ℝ) ^ (α + δ) ≤ V := by
      have hβ0 : 0 ≤ (n : ℝ) ^ β := by positivity
      dsimp only [V]; nlinarith
    have ht1 : ((g.dim : ℝ) + 1) * (fastIntOpCost M M : ℝ) ≤ 384 * (U * V) :=
      (mul_le_mul hdim1 hfast' (by positivity) (by positivity)).trans
        ((by rw [show (2 * (n : ℝ) ^ δ) * (192 * (n : ℝ) ^ α * U) =
            384 * U * ((n : ℝ) ^ δ * (n : ℝ) ^ α) by ring, ← Real.rpow_add (by positivity),
            add_comm] : (2 * (n : ℝ) ^ δ) * (192 * (n : ℝ) ^ α * U) =
              384 * U * (n : ℝ) ^ (α + δ)).trans_le
          ((mul_le_mul_of_nonneg_left hV_ge (by positivity)).trans_eq (by ring)))
    have ht2 : ((g.dim : ℝ) + (g.prodSize : ℝ)) * (bitLen d : ℝ) ^ 2 ≤ U * V := by
      have hV0 : 0 ≤ V := by positivity
      have : ((g.dim : ℝ) + (g.prodSize : ℝ)) * (bitLen d : ℝ) ^ 2 ≤ V := by
        dsimp only [V]; nlinarith
      nlinarith
    have hUV0 : 0 ≤ U * V := by positivity
    calc (intGapPreprocessProg.bitCostInt (d, encodeGAP g) : ℝ) ≤ 160000 * (U * V) := by linarith
      _ = 160000 * ((⌈α⌉₊ + 2 : ℕ) : ℝ) ^ 2 * (bitLen d : ℝ) ^ 2 *
            ((n : ℝ) ^ (α + δ) + (n : ℝ) ^ β) * (Real.log ((n : ℝ) + 2)) ^ 2 := by
          dsimp only [U, V]; ring
  exact ⟨hsingle S hSc hdS hcS hpS, hsingle T hTc hdT hcT hpT⟩

end Papers.arxiv_2511_10851
