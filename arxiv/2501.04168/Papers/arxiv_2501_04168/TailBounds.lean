module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lev Stambler, "Quantum One-Time Memories
   from Stateless Hardware, Random Access Codes, and Simple Nonconvex Optimization",
   arXiv:2501.04168, https://arxiv.org/abs/2501.04168. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Negligible.Basic
public import CslibFrontier.Probability.Azuma
public import CslibFrontier.Probability.Concentration
public import Papers.arxiv_2501_04168.Defs
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix A Tail Bounds, OTM Protocol, Correctness (Theorem 4.1), and Lemma 4.2

This module formalizes:
* **Appendix A (`sec:tailbounds`, Lemma A.1, `lemma:superTail`, `main.tex:887-932`)**:
  supermartingale probability tail bound via `Cslib.Probability.PMF.seqProcess_ge_le`.
* **Section 4 Protocol 1 & Program 2 (`prog:fuzzy`, `fig:otm`, `main.tex:639-674`)**:
  the `FuzzyLock` oracle, `n`-qubit tensor product `nTensor` of single-qubit operators and
  POVMs, and the QRAC-based one-time memory protocol `otmProtocol`.
* **Theorem 4.1 (`thm:otmCorrect`, `main.tex:677-694`)**: correctness of `otmProtocol`, together
  with a compiling disproof (`otm_correct_literal_alpha1_fails`) showing that correctness for
  `α = 1` fails under the literal `main.tex:384-387` angle table.
* **Lemma 4.2 (`lemma:accInp`, `main.tex:708-737`)**: a compiling counterexample
  (`lemma_first_accepting_input_marginal_counterexample`) showing that the literal marginal-bound
  statement fails for correlated channels (such as a 50/50 coin flip between honest measurement
  and its complement), together with the sharp repaired theorem
  (`lemma_first_accepting_input_repaired`) under the conditional supermartingale bound.

## Main definitions

* `Papers.arxiv_2501_04168.hammingDist`, `Papers.arxiv_2501_04168.matchCount`,
  `Papers.arxiv_2501_04168.fuzzyAccept`, `Papers.arxiv_2501_04168.fuzzyLock`:
  Hamming distance and Program 2 (`prog:fuzzy`).
* `Papers.arxiv_2501_04168.nTensor`, `Papers.arxiv_2501_04168.nTensorPOVM`,
  `Papers.arxiv_2501_04168.qracState`: `n`-qubit tensor product states and product POVMs.
* `Papers.arxiv_2501_04168.OTMOracles`, `Papers.arxiv_2501_04168.otmProtocol`:
  Protocol 1 (`fig:otm`).

## Main results

* `Papers.arxiv_2501_04168.supermartingale_tail_bound`: Lemma A.1 (`lemma:superTail`).
* `Papers.arxiv_2501_04168.otm_correct`: Theorem 4.1 (`thm:otmCorrect`).
* `Papers.arxiv_2501_04168.otm_correct_literal_alpha1_fails`: failure of Theorem 4.1 for
  `α = 1` under the literal `main.tex:384-387` QRAC table.
* `Papers.arxiv_2501_04168.lemma_first_accepting_input_marginal_counterexample`: counterexample
  to the literal marginal-probability statement of Lemma 4.2 (`lemma:accInp`).
* `Papers.arxiv_2501_04168.lemma_first_accepting_input_repaired`: repaired Lemma 4.2 under
  the conditional supermartingale hypothesis.
-/

public section

namespace Papers.arxiv_2501_04168

open Matrix Finset Cslib.Quantum Cslib.Probability.PMF Cslib.Crypto
open scoped ComplexOrder Kronecker NNReal

/-! ### Exponential Decay is Negligible -/

/-- For any `c > 0`, the exponential decay `n ↦ exp (-c * n)` is negligible. -/
theorem negligible_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    Negligible (fun n : ℕ ↦ Real.toNNReal (Real.exp (-(c * (n : ℝ))))) := by
  have hlt : Real.toNNReal (Real.exp (-c)) < 1 := by
    rw [← Real.toNNReal_one]
    exact (Real.toNNReal_lt_toNNReal_iff zero_lt_one).mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have heq : (fun n : ℕ ↦ Real.toNNReal (Real.exp (-(c * (n : ℝ))))) =
      fun n : ℕ ↦ (Real.toNNReal (Real.exp (-c))) ^ n := by
    funext n
    apply NNReal.coe_injective
    rw [NNReal.coe_pow, Real.coe_toNNReal _ (Real.exp_pos _).le,
      Real.coe_toNNReal _ (Real.exp_pos _).le, ← Real.exp_nat_mul]
    congr 1; ring
  rw [heq]
  exact negligible_geometric hlt

/-! ### Appendix A: Lemma A.1 (`lemma:superTail`) -/

/-- **Lemma A.1 (Supermartingale Probability Tail Bounds, `lemma:superTail`,
`main.tex:890-932`)**: let `step` generate a sequence of `{0, 1}`-valued indicators `X_0, ...,
X_{n-1}` (encoded as `Bool`, with `true` representing `1`) such that at each step `k < n` and
supported history `h`, the conditional probability `Pr[X_k = 1 | h]` is at most `p k`. Then for
every `t ≥ 0`,
`Pr[∑ X_i - ∑ p_i ≥ t] ≤ exp(-t² / (2n))`. -/
theorem supermartingale_tail_bound (n : ℕ)
    (step : ∀ t : ℕ, (Fin t → Bool) → PMF Bool) (p : Fin n → ℝ)
    (hcond : ∀ (k : ℕ) (hk : k < n), ∀ h ∈ (seqProcess step k).support,
      ((step k h) true).toReal ≤ p ⟨k, hk⟩)
    {t : ℝ} (ht : 0 ≤ t) :
    ((seqProcess step n).toOuterMeasure
      {x : Fin n → Bool |
        (∑ i : Fin n, if x i then (1 : ℝ) else 0) - (∑ i : Fin n, p i) ≥ t}).toReal ≤
      Real.exp (-(t ^ 2) / (2 * (n : ℝ))) := by
  let pExt : ℕ → ℝ := fun j ↦ if hj : j < n then p ⟨j, hj⟩ else 0
  let X : ∀ k : ℕ, (Fin k → Bool) → ℝ := fun k h ↦
    ∑ j : Fin k, ((if h j then (1 : ℝ) else 0) - pExt j.1)
  have hX0 : X 0 Fin.elim0 = 0 := by simp [X]
  have hXstep (k : ℕ) (h : Fin k → Bool) (b : Bool) :
      X (k + 1) (Fin.snoc h b) = X k h + ((if b then (1 : ℝ) else 0) - pExt k) := by
    simp only [X, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc,
      Fin.val_last]
  have hmean : ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      ∑' b : Bool, ((step k h) b).toReal * X (k + 1) (Fin.snoc h b) ≤ X k h := by
    intro k hk h hh
    have hsum1 : ((step k h) true).toReal + ((step k h) false).toReal = 1 := by
      have hts := (step k h).tsum_coe
      rw [tsum_fintype, Fintype.sum_bool] at hts
      have hne1 : step k h true ≠ ⊤ := (step k h).apply_ne_top true
      have hne2 : step k h false ≠ ⊤ := (step k h).apply_ne_top false
      have := congrArg ENNReal.toReal hts
      rw [ENNReal.toReal_add hne1 hne2, ENNReal.toReal_one] at this
      exact this
    rw [tsum_fintype, Fintype.sum_bool, hXstep, hXstep]
    simp only [↓reduceIte, Bool.false_eq_true, pExt, hk, ↓reduceDIte]
    have hc := hcond k hk h hh
    have hlin : ((step k h) true).toReal * (X k h + (1 - p ⟨k, hk⟩)) +
        ((step k h) false).toReal * (X k h + (0 - p ⟨k, hk⟩)) =
        X k h + ((step k h) true).toReal - p ⟨k, hk⟩ := by
      linear_combination (X k h - p ⟨k, hk⟩) * hsum1
    linarith
  have hrange : ∀ k, k < n → ∀ h ∈ (seqProcess step k).support,
      ∃ a b : ℝ, b - a ≤ (1 : ℝ) ∧ ∀ x ∈ (step k h).support,
        X (k + 1) (Fin.snoc h x) ∈ Set.Icc a b := by
    intro k _ h _
    refine ⟨X k h - pExt k, X k h + (1 - pExt k), by linarith, fun x _ ↦ ?_⟩
    rw [hXstep]
    cases x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      constructor <;> linarith
    · simp only [↓reduceIte]
      constructor <;> linarith
  have haz := seqProcess_ge_le step X (fun _ ↦ (1 : ℝ)) n hmean hrange ht
  have hevent : {x : Fin n → Bool |
      (∑ i : Fin n, if x i then (1 : ℝ) else 0) - (∑ i : Fin n, p i) ≥ t} =
      {x : Fin n → Bool | X 0 Fin.elim0 + t ≤ X n x} := by
    ext x
    simp only [Set.mem_ofPred_eq, ge_iff_le]
    rw [hX0, zero_add]
    simp only [X, Finset.sum_sub_distrib, pExt, Fin.is_lt, ↓reduceDIte]
  rw [hevent]
  refine haz.trans ?_
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  apply Real.exp_le_exp.mpr
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [div_le_div_iff₀ hn' (by positivity)]
    nlinarith [sq_nonneg t]

/-! ### `n`-Qubit Tensor Products and Program 2 (`prog:fuzzy`) -/

/-- Hamming distance `|x ⊕ y|` between two `n`-bit strings (`main.tex:647`). -/
def hammingDist {n : ℕ} (x y : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ x i ≠ y i).card

/-- Number of matching coordinates between two `n`-bit strings. -/
def matchCount {n : ℕ} (x y : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ x i = y i).card

/-- Hamming distance plus matching coordinates equals string length `n`. -/
theorem hammingDist_add_matchCount {n : ℕ} (x y : Fin n → Bool) :
    hammingDist x y + matchCount x y = n := by
  unfold hammingDist matchCount
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin n ↦ x i ≠ y i)
      (Finset.univ.filter fun i : Fin n ↦ x i = y i) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2
  have hunion : (Finset.univ.filter fun i : Fin n ↦ x i ≠ y i) ∪
      (Finset.univ.filter fun i : Fin n ↦ x i = y i) = Finset.univ := by
    ext i
    simp [ne_or_eq]
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

/-- Sum of match indicators equals `matchCount`. -/
theorem sum_match_indicator_eq_matchCount {n : ℕ} (x y : Fin n → Bool) :
    (∑ i : Fin n, if x i = y i then (1 : ℝ) else 0) = (matchCount x y : ℝ) := by
  unfold matchCount
  simp [Finset.sum_boole]

/-- Product of `2` on matching coordinates and `1` on mismatching coordinates equals
`2 ^ matchCount x y`. -/
theorem prod_two_ite_eq_two_pow_matchCount {n : ℕ} (x y : Fin n → Bool) :
    (∏ i : Fin n, if x i = y i then (2 : ℂ) else 1) = (2 : ℂ) ^ matchCount x y := by
  unfold matchCount
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]

/-- Acceptance predicate of `FuzzyLock` (`prog:fuzzy`, `main.tex:647`):
`|r' ⊕ r| ≤ (1 - 0.85) n = 0.15 n`, stated equivalently as `20 * |r' ⊕ r| ≤ 3 * n`. -/
def fuzzyAccept {n : ℕ} (r r' : Fin n → Bool) : Prop :=
  20 * hammingDist r' r ≤ 3 * n

/-- Integer characterization of `fuzzyAccept`. -/
theorem fuzzyAccept_iff {n : ℕ} (r r' : Fin n → Bool) :
    fuzzyAccept r r' ↔ 20 * hammingDist r' r ≤ 3 * n := by
  unfold fuzzyAccept
  rfl

/-- Computable decidability of `fuzzyAccept`. -/
instance instDecidableFuzzyAccept {n : ℕ} (r r' : Fin n → Bool) :
    Decidable (fuzzyAccept r r') :=
  decidable_of_iff (20 * hammingDist r' r ≤ 3 * n) (fuzzyAccept_iff r r').symm

/-- Real-arithmetic characterization of `fuzzyAccept`: `|r' ⊕ r| ≤ (1 - 0.85) n`. -/
theorem fuzzyAccept_iff_real {n : ℕ} (r r' : Fin n → Bool) :
    fuzzyAccept r r' ↔ (hammingDist r' r : ℝ) ≤ (15 / 100 : ℝ) * (n : ℝ) := by
  rw [fuzzyAccept_iff]
  constructor
  · intro h
    have h' : (20 : ℝ) * (hammingDist r' r : ℝ) ≤ (3 : ℝ) * (n : ℝ) := by exact_mod_cast h
    linarith
  · intro h
    have h' : (20 * hammingDist r' r : ℝ) ≤ (3 * n : ℝ) := by linarith
    exact_mod_cast h'

/-- Acceptance in `FuzzyLock` is equivalent to matching at least `0.85 n` coordinates
(`main.tex:736`). -/
theorem fuzzyAccept_iff_matchCount {n : ℕ} (r r' : Fin n → Bool) :
    fuzzyAccept r r' ↔ (85 / 100 : ℝ) * (n : ℝ) ≤ (matchCount r' r : ℝ) := by
  rw [fuzzyAccept_iff_real]
  have h : (hammingDist r' r : ℝ) + (matchCount r' r : ℝ) = (n : ℝ) := by
    exact_mod_cast hammingDist_add_matchCount r' r
  constructor <;> intro hle <;> linarith

/-- The `FuzzyLock_{r, m}(r')` function (`prog:fuzzy`, `main.tex:643-655`): outputs `some m` if
`|r' ⊕ r| ≤ (1 - 0.85) n` and `none` (`⊥`) otherwise. -/
def fuzzyLock {Msg : Type*} {n : ℕ} (r : Fin n → Bool) (m : Msg)
    (r' : Fin n → Bool) : Option Msg :=
  if fuzzyAccept r r' then some m else none

/-- `fuzzyLock r m r' = some m` iff `fuzzyAccept r r'`. -/
theorem fuzzyLock_eq_some_iff {Msg : Type*} {n : ℕ} (r : Fin n → Bool) (m : Msg)
    (r' : Fin n → Bool) : fuzzyLock r m r' = some m ↔ fuzzyAccept r r' := by
  unfold fuzzyLock
  split_ifs with h <;> simp [h]

/-- `fuzzyLock r m r' ≠ none` iff `fuzzyAccept r r'`. -/
theorem fuzzyLock_ne_none_iff {Msg : Type*} {n : ℕ} (r : Fin n → Bool) (m : Msg)
    (r' : Fin n → Bool) : fuzzyLock r m r' ≠ none ↔ fuzzyAccept r r' := by
  unfold fuzzyLock
  split_ifs with h <;> simp [h]

/-- `fuzzyLock r m r' = none` iff `¬ fuzzyAccept r r'`. -/
theorem fuzzyLock_eq_none_iff {Msg : Type*} {n : ℕ} (r : Fin n → Bool) (m : Msg)
    (r' : Fin n → Bool) : fuzzyLock r m r' = none ↔ ¬ fuzzyAccept r r' := by
  unfold fuzzyLock
  split_ifs with h <;> simp [h]

/-- `n`-fold tensor product `⨂_{i : Fin n} M i` on `ℂ^{Fin n → Bool}`. -/
def nTensor {n : ℕ} (M : Fin n → Matrix Bool Bool ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun u v ↦ ∏ i : Fin n, M i (u i) (v i)

/-- Entrywise evaluation of `nTensor`. -/
@[simp] theorem nTensor_apply {n : ℕ} (M : Fin n → Matrix Bool Bool ℂ) (u v : Fin n → Bool) :
    nTensor M u v = ∏ i : Fin n, M i (u i) (v i) := by
  unfold nTensor
  rfl

/-- Multiplication of `n`-fold tensor products acts coordinatewise. -/
theorem nTensor_mul {n : ℕ} (A B : Fin n → Matrix Bool Bool ℂ) :
    nTensor A * nTensor B = nTensor (fun i ↦ A i * B i) := by
  ext u v
  rw [Matrix.mul_apply, nTensor_apply]
  simp only [nTensor_apply, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i b ↦ A i (u i) b * B i b (v i))).symm

/-- Conjugate transpose of an `n`-fold tensor product acts coordinatewise. -/
theorem nTensor_conjTranspose {n : ℕ} (A : Fin n → Matrix Bool Bool ℂ) :
    (nTensor A)ᴴ = nTensor (fun i ↦ (A i)ᴴ) := by
  ext u v
  simp [Matrix.conjTranspose_apply, star_prod]

/-- The `n`-fold tensor product of identity matrices is the identity matrix. -/
theorem nTensor_one {n : ℕ} : nTensor (fun _ : Fin n ↦ (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext u v
  rw [nTensor_apply, Matrix.one_apply]
  by_cases h : u = v
  · subst h; simp
  · rw [ite_eq_right h]
    have hex : ∃ i : Fin n, u i ≠ v i := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Trace of an `n`-fold tensor product is the product of single-qubit traces. -/
theorem nTensor_trace {n : ℕ} (A : Fin n → Matrix Bool Bool ℂ) :
    (nTensor A).trace = ∏ i : Fin n, (A i).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, nTensor_apply]
  exact (Fintype.prod_sum (fun i b ↦ A i b b)).symm

/-- Pulling per-coordinate scalars out of `nTensor`. -/
theorem nTensor_smul {n : ℕ} (c : Fin n → ℂ) (A : Fin n → Matrix Bool Bool ℂ) :
    nTensor (fun i ↦ c i • A i) = (∏ i : Fin n, c i) • nTensor A := by
  ext u v
  simp [nTensor_apply, Finset.prod_mul_distrib]

/-- Summing `nTensor` over all bitstrings `r : Fin n → Bool` factors coordinatewise. -/
theorem sum_nTensor {n : ℕ} (A : Fin n → Bool → Matrix Bool Bool ℂ) :
    ∑ r : Fin n → Bool, nTensor (fun i ↦ A i (r i)) =
      nTensor (fun i ↦ A i false + A i true) := by
  ext u v
  rw [Matrix.sum_apply, nTensor_apply]
  have hcoord (i : Fin n) : (A i false + A i true) (u i) (v i) =
      ∑ b : Bool, A i b (u i) (v i) := by
    rw [Fintype.sum_bool, Matrix.add_apply, add_comm]
  simp_rw [hcoord, nTensor_apply]
  exact (Fintype.prod_sum (fun i b ↦ A i b (u i) (v i))).symm

/-- Split equivalence `(Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool)`. -/
private def splitFinBoolEquiv (n : ℕ) : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) where
  toFun u := (u 0, fun i ↦ u i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv u := by
    funext i
    refine Fin.cases ?_ ?_ i <;> simp
  right_inv p := by
    rcases p with ⟨b, v⟩
    ext
    · simp
    · simp

/-- `nTensor` on `n + 1` qubits is a reindexed Kronecker product. -/
private theorem nTensor_succ_eq_submatrix {n : ℕ} (A : Fin (n + 1) → Matrix Bool Bool ℂ) :
    nTensor A = ((A 0) ⊗ₖ nTensor (fun i ↦ A i.succ)).submatrix
      (splitFinBoolEquiv n) (splitFinBoolEquiv n) := by
  ext u v
  simp only [nTensor_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    splitFinBoolEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ]

/-- The `n`-fold tensor product of positive semidefinite qubit matrices is positive semidefinite. -/
theorem nTensor_posSemidef {n : ℕ} {A : Fin n → Matrix Bool Bool ℂ}
    (hA : ∀ i, (A i).PosSemidef) : (nTensor A).PosSemidef := by
  induction n with
  | zero =>
    have h1 : nTensor A = 1 := by
      ext u v
      have huv : u = v := Subsingleton.elim u v
      subst huv
      simp [nTensor_apply]
    rw [h1]
    exact Matrix.PosSemidef.one
  | succ n ih =>
    rw [nTensor_succ_eq_submatrix]
    exact ((hA 0).kronecker (ih (fun i ↦ hA i.succ))).submatrix (splitFinBoolEquiv n)

/-- Loewner monotonicity of `nTensor`: if `0 ⪯ A i ⪯ B i` coordinatewise, then
`nTensor A ⪯ nTensor B`. -/
theorem nTensor_le_nTensor {n : ℕ} {A B : Fin n → Matrix Bool Bool ℂ}
    (hA : ∀ i, (A i).PosSemidef) (hBA : ∀ i, (B i - A i).PosSemidef) :
    (nTensor B - nTensor A).PosSemidef := by
  induction n with
  | zero =>
    have h0 : nTensor B - nTensor A = 0 := by
      ext u v
      simp [nTensor_apply]
    rw [h0]
    exact Matrix.PosSemidef.zero
  | succ n ih =>
    have hB : ∀ i, (B i).PosSemidef := fun i ↦ by
      have heq : B i = (B i - A i) + A i := by abel
      rw [heq]
      exact (hBA i).add (hA i)
    have hsplit : nTensor B - nTensor A =
        (((B 0 - A 0) ⊗ₖ nTensor (fun i ↦ B i.succ)) +
          (A 0 ⊗ₖ (nTensor (fun i ↦ B i.succ) - nTensor (fun i ↦ A i.succ)))).submatrix
          (splitFinBoolEquiv n) (splitFinBoolEquiv n) := by
      rw [nTensor_succ_eq_submatrix B, nTensor_succ_eq_submatrix A]
      ext u v
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.submatrix_apply,
        Matrix.kroneckerMap_apply]
      ring
    rw [hsplit]
    exact (((hBA 0).kronecker (nTensor_posSemidef (fun i ↦ hB i.succ))).add
      ((hA 0).kronecker (ih (fun i ↦ hA i.succ) (fun i ↦ hBA i.succ)))).submatrix
        (splitFinBoolEquiv n)

/-- Tensor product of density matrices is a density matrix. -/
theorem nTensor_isDensityMatrix {n : ℕ} {ρ : Fin n → Matrix Bool Bool ℂ}
    (hρ : ∀ i, IsDensityMatrix (ρ i)) : IsDensityMatrix (nTensor ρ) :=
  ⟨nTensor_posSemidef (fun i ↦ (hρ i).posSemidef), by
    rw [nTensor_trace]
    exact Finset.prod_eq_one fun i _ ↦ (hρ i).trace_eq_one⟩

/-- Product POVM `⨂_{i : Fin n} E i` on `ℂ^{Fin n → Bool}` with outcomes `Fin n → Bool`. -/
noncomputable def nTensorPOVM {n : ℕ} (E : Fin n → POVM Bool Bool) :
    POVM (Fin n → Bool) (Fin n → Bool) where
  effect x := nTensor (fun i ↦ (E i).effect (x i))
  posSemidef x := nTensor_posSemidef (fun i ↦ (E i).posSemidef (x i))
  sum_effect := by
    have hsum : ∑ x : Fin n → Bool, nTensor (fun i ↦ (E i).effect (x i)) =
        nTensor (fun i ↦ ∑ b : Bool, (E i).effect b) := by
      ext u v
      rw [Matrix.sum_apply, nTensor_apply]
      simp only [nTensor_apply, Matrix.sum_apply]
      exact (Fintype.prod_sum (fun i b ↦ (E i).effect b (u i) (v i))).symm
    rw [hsum]
    simp_rw [POVM.sum_effect]
    exact nTensor_one

/-- Product POVM probabilities on product states factor coordinatewise. -/
theorem nTensorPOVM_densityProb_nTensor {n : ℕ} (E : Fin n → POVM Bool Bool)
    {ρ : Fin n → Matrix Bool Bool ℂ} (hρ : ∀ i, (ρ i).PosSemidef) (x : Fin n → Bool) :
    (nTensorPOVM E).densityProb (nTensor ρ) x =
      ∏ i : Fin n, (E i).densityProb (ρ i) (x i) := by
  have hre (i : Fin n) :
      (((E i).effect (x i) * ρ i).trace) = (((E i).densityProb (ρ i) (x i) : ℝ) : ℂ) := by
    have hnn := ((E i).posSemidef (x i)).trace_mul_nonneg (hρ i)
    exact Complex.ext rfl (Complex.nonneg_iff.mp hnn).2.symm
  rw [POVM.densityProb]
  change (nTensor (fun i ↦ (E i).effect (x i)) * nTensor ρ).trace.re = _
  rw [nTensor_mul, nTensor_trace]
  simp_rw [hre, ← Complex.ofReal_prod, Complex.ofReal_re]

/-- Measuring a product density matrix with a product POVM gives the independent product PMF
`Cslib.Probability.PMF.pi`. -/
theorem nTensorPOVM_measureDensity_nTensor {n : ℕ} (E : Fin n → POVM Bool Bool)
    {ρ : Fin n → Matrix Bool Bool ℂ} (hρ : ∀ i, IsDensityMatrix (ρ i)) :
    (nTensorPOVM E).measureDensity (nTensor ρ) (nTensor_isDensityMatrix hρ) =
      Cslib.Probability.PMF.pi (fun i ↦ (E i).measureDensity (ρ i) (hρ i)) := by
  ext x
  rw [POVM.measureDensity_apply, Cslib.Probability.PMF.pi_apply,
    nTensorPOVM_densityProb_nTensor E (fun i ↦ (hρ i).posSemidef) x]
  simp only [POVM.measureDensity_apply]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (E i).densityProb_nonneg (hρ i).posSemidef (x i))]

/-- The `n`-qubit QRAC product state `⨂_{i : Fin n} E(r₀[i], r₁[i])` (`main.tex:662`). -/
noncomputable def qracState {n : ℕ} (r₀ r₁ : Fin n → Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  nTensor (fun i ↦ qracEnc (r₀ i, r₁ i))

/-- The `n`-qubit QRAC product state under the literal `main.tex:384-387` encoding. -/
noncomputable def qracStateLiteral {n : ℕ} (r₀ r₁ : Fin n → Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  nTensor (fun i ↦ qracEncLiteral (r₀ i, r₁ i))

/-- Tensor-product factorization of `qracState`. -/
theorem qracState_eq_nTensor {n : ℕ} (r₀ r₁ : Fin n → Bool) :
    qracState r₀ r₁ = nTensor (fun i ↦ qracEnc (r₀ i, r₁ i)) := by
  unfold qracState
  rfl

/-- `qracState r₀ r₁` is a density matrix. -/
theorem isDensityMatrix_qracState {n : ℕ} (r₀ r₁ : Fin n → Bool) :
    IsDensityMatrix (qracState r₀ r₁) :=
  nTensor_isDensityMatrix fun i ↦ isDensityMatrix_qracEnc (r₀ i, r₁ i)

/-- `qracStateLiteral r₀ r₁` is a density matrix. -/
theorem isDensityMatrix_qracStateLiteral {n : ℕ} (r₀ r₁ : Fin n → Bool) :
    IsDensityMatrix (qracStateLiteral r₀ r₁) :=
  nTensor_isDensityMatrix fun i ↦ isDensityMatrix_qracEncLiteral (r₀ i, r₁ i)

/-- Transversal Hadamard `H^{\otimes n}` swaps `r₀` and `r₁` in `qracState r₀ r₁`. -/
theorem hadamard_nTensor_conj_qracState {n : ℕ} (r₀ r₁ : Fin n → Bool) :
    nTensor (fun _ : Fin n ↦ hadamardMat) * qracState r₀ r₁ *
      (nTensor (fun _ : Fin n ↦ hadamardMat))ᴴ = qracState r₁ r₀ := by
  unfold qracState
  rw [nTensor_conjTranspose, nTensor_mul, nTensor_mul]
  congr 1; funext i
  exact hadamardMat_conj_qracEnc (r₀ i) (r₁ i)

/-! ### Protocol 1 (`fig:otm`) and Theorem 4.1 (`thm:otmCorrect`) -/

/-- Classical-accessible stateless hardware oracle pair `(O₀, O₁)` returned by `OTMPrep`
(`fig:otm`, `main.tex:663-664`). -/
@[ext]
structure OTMOracles (Msg : Type*) (n : ℕ) where
  /-- Classical oracle `O₀` implementing `FuzzyLock_{r₀, m₀}`. -/
  o0 : (Fin n → Bool) → Option Msg
  /-- Classical oracle `O₁` implementing `FuzzyLock_{r₁, m₁}`. -/
  o1 : (Fin n → Bool) → Option Msg

/-- Select oracle `O_α` from an oracle pair. -/
def OTMOracles.select {Msg : Type*} {n : ℕ} (oracs : OTMOracles Msg n) (α : Bool) :
    (Fin n → Bool) → Option Msg :=
  if α then oracs.o1 else oracs.o0

/-- Honest QRAC measurement `μ_α^{\otimes n}` (`main.tex:668`). -/
noncomputable def honestOTMPOVM (n : ℕ) (α : Bool) : POVM (Fin n → Bool) (Fin n → Bool) :=
  nTensorPOVM fun _ ↦ if α then qracMeas1 else qracMeas0

/-- Protocol 1 (`fig:otm`, `main.tex:657-674`): QRAC-based One-Time Memory using stateless
classical-accessible `FuzzyLock` oracles (with the repaired Ambainis QRAC encoding). -/
noncomputable def otmProtocol (Msg : Type*) :
    OneTimeMemory Msg (OTMOracles Msg) (fun n ↦ Fin n → Bool) where
  prep n m₀ m₁ :=
    (uniformOfFintype ((Fin n → Bool) × (Fin n → Bool))).map fun rs ↦
      ({ o0 := fuzzyLock rs.1 m₀, o1 := fuzzyLock rs.2 m₁ }, qracState rs.1 rs.2)
  prep_isDensityMatrix n m₀ m₁ pair hpair := by
    rw [PMF.mem_support_map_iff] at hpair
    obtain ⟨rs, _, rfl⟩ := hpair
    exact isDensityMatrix_qracState rs.1 rs.2
  read n oracs ρ α := by
    classical
    exact if hρ : IsDensityMatrix ρ then
      ((honestOTMPOVM n α).measureDensity ρ hρ).map (oracs.select α)
    else PMF.pure none

/-- Explicit bind-and-map formula for `(otmProtocol Msg).eval`. -/
theorem otmProtocol_eval (Msg : Type*) (n : ℕ) (m₀ m₁ : Msg) (α : Bool) :
    (otmProtocol Msg).eval n m₀ m₁ α =
      (uniformOfFintype ((Fin n → Bool) × (Fin n → Bool))).bind fun rs ↦
        ((honestOTMPOVM n α).measureDensity (qracState rs.1 rs.2)
          (isDensityMatrix_qracState rs.1 rs.2)).map
            (fun x ↦ if α then fuzzyLock rs.2 m₁ x else fuzzyLock rs.1 m₀ x) := by
  rw [OneTimeMemory.eval_eq]
  unfold otmProtocol
  rw [PMF.bind_map]
  congr 1; funext rs
  simp only [Function.comp_apply, isDensityMatrix_qracState, ↓reduceDIte]
  congr 1; funext x
  unfold OTMOracles.select
  cases α <;> rfl

/-- Protocol 1 instantiated with the literal `main.tex:384-387` QRAC table (used to verify the
failure of correctness for `α = 1`). -/
noncomputable def otmProtocolLiteral (Msg : Type*) :
    OneTimeMemory Msg (OTMOracles Msg) (fun n ↦ Fin n → Bool) where
  prep n m₀ m₁ :=
    (uniformOfFintype ((Fin n → Bool) × (Fin n → Bool))).map fun rs ↦
      ({ o0 := fuzzyLock rs.1 m₀, o1 := fuzzyLock rs.2 m₁ }, qracStateLiteral rs.1 rs.2)
  prep_isDensityMatrix n m₀ m₁ pair hpair := by
    rw [PMF.mem_support_map_iff] at hpair
    obtain ⟨rs, _, rfl⟩ := hpair
    exact isDensityMatrix_qracStateLiteral rs.1 rs.2
  read n oracs ρ α := by
    classical
    exact if hρ : IsDensityMatrix ρ then
      ((honestOTMPOVM n α).measureDensity ρ hρ).map (oracs.select α)
    else PMF.pure none

/-- Helper: honest measurement on `qracState r₀ r₁` fails `fuzzyAccept r_α` with probability at
most `exp (-2 (cos²(π/8) - 0.85)² n)`. -/
theorem honest_qrac_fail_prob_le {n : ℕ} (r₀ r₁ : Fin n → Bool) (α : Bool) :
    let rTarget := if α then r₁ else r₀
    (((honestOTMPOVM n α).measureDensity (qracState r₀ r₁)
        (isDensityMatrix_qracState r₀ r₁)).toOuterMeasure
      {x : Fin n → Bool | ¬ fuzzyAccept rTarget x}).toReal ≤
      Real.exp (-2 * (Real.cos (Real.pi / 8) ^ 2 - 85 / 100) ^ 2 * (n : ℝ)) := by
  intro rTarget
  let E : Fin n → POVM Bool Bool := fun _ ↦ if α then qracMeas1 else qracMeas0
  let ρ : Fin n → Matrix Bool Bool ℂ := fun i ↦ qracEnc (r₀ i, r₁ i)
  have hρ : ∀ i, IsDensityMatrix (ρ i) := fun i ↦ isDensityMatrix_qracEnc (r₀ i, r₁ i)
  have hpi : (honestOTMPOVM n α).measureDensity (qracState r₀ r₁)
      (isDensityMatrix_qracState r₀ r₁) =
      Cslib.Probability.PMF.pi (fun i ↦ (E i).measureDensity (ρ i) (hρ i)) :=
    nTensorPOVM_measureDensity_nTensor E hρ
  rw [hpi]
  let score : Fin n → Bool → ℝ := fun i b ↦ if b = rTarget i then 1 else 0
  have hscore : ∀ i b, b ∈ ((E i).measureDensity (ρ i) (hρ i)).support →
      score i b ∈ Set.Icc (0 : ℝ) 1 := by
    intro i b _
    dsimp only [score]
    split_ifs <;> constructor <;> norm_num
  have hmean : ∑ i : Fin n, ∑ b : Bool,
      (((E i).measureDensity (ρ i) (hρ i)) b).toReal * score i b =
      (n : ℝ) * Real.cos (Real.pi / 8) ^ 2 := by
    have hcoord (i : Fin n) :
        ∑ b : Bool, (((E i).measureDensity (ρ i) (hρ i)) b).toReal * score i b =
          Real.cos (Real.pi / 8) ^ 2 := by
      rw [Finset.sum_eq_single (rTarget i)]
      · simp only [score, ↓reduceIte, mul_one, POVM.measureDensity_apply,
          ENNReal.toReal_ofReal ((E i).densityProb_nonneg (hρ i).posSemidef _)]
        cases α
        · simpa [E, ρ, rTarget] using optimalQRAC_prob0 (r₀ i) (r₁ i)
        · simpa [E, ρ, rTarget] using optimalQRAC_prob1 (r₀ i) (r₁ i)
      · intro b _ hb; simp [score, hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  let δ : ℝ := Real.cos (Real.pi / 8) ^ 2 - 85 / 100
  have hδ : 0 ≤ δ := le_of_lt (sub_pos.mpr pAcc_lt_cos_sq_pi_div_eight)
  have hε : 0 ≤ (n : ℝ) * δ := mul_nonneg (Nat.cast_nonneg n) hδ
  have hconc := pi_sum_le_mean_sub (fun i ↦ (E i).measureDensity (ρ i) (hρ i)) score
    zero_le_one hscore hε
  rw [hmean] at hconc
  have hsub : {x : Fin n → Bool | ¬ fuzzyAccept rTarget x} ⊆
      {x : Fin n → Bool |
        ∑ i : Fin n, score i (x i) ≤ (n : ℝ) * Real.cos (Real.pi / 8) ^ 2 - (n : ℝ) * δ} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, fuzzyAccept_iff_matchCount, not_le] at hx
    simp only [Set.mem_ofPred_eq, score, sum_match_indicator_eq_matchCount, δ]
    linarith
  refine (toOuterMeasure_toReal_mono _ hsub).trans (hconc.trans ?_)
  apply Real.exp_le_exp.mpr
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    simp only [Fintype.card_fin, one_pow, mul_one, δ]
    rw [div_le_iff₀ hn']
    ring_nf
    exact le_rfl

/-- Concrete exponential failure bound for Theorem 4.1 (`thm:otmCorrect`, `main.tex:677-694`). -/
theorem otm_correct_bound {Msg : Type*} (n : ℕ) (m₀ m₁ : Msg) (α : Bool) :
    ((otmProtocol Msg).failProb n m₀ m₁ α : ℝ) ≤
      Real.exp (-2 * (Real.cos (Real.pi / 8) ^ 2 - 85 / 100) ^ 2 * (n : ℝ)) := by
  rw [OneTimeMemory.failProb_eq, Real.coe_toNNReal']
  apply max_le _ (Real.exp_pos _).le
  set mTarget := if α then m₁ else m₀
  let P := uniformOfFintype ((Fin n → Bool) × (Fin n → Bool))
  have heval : ((otmProtocol Msg).eval n m₀ m₁ α (some mTarget)).toReal =
      ∑ rs : (Fin n → Bool) × (Fin n → Bool),
        (P rs).toReal *
          (((honestOTMPOVM n α).measureDensity (qracState rs.1 rs.2)
              (isDensityMatrix_qracState rs.1 rs.2)).toOuterMeasure
            {x | fuzzyAccept (if α then rs.2 else rs.1) x}).toReal := by
    rw [OneTimeMemory.eval_eq]
    unfold otmProtocol
    simp only [PMF.bind_map, PMF.bind_apply, tsum_fintype, Function.comp_apply]
    rw [ENNReal.toReal_sum fun rs _ ↦ ENNReal.mul_ne_top (P.apply_ne_top rs) (PMF.apply_ne_top _ _)]
    refine Finset.sum_congr rfl fun rs _ ↦ ?_
    rw [ENNReal.toReal_mul]
    congr 1
    simp only [isDensityMatrix_qracState, ↓reduceDIte, PMF.map_apply, tsum_fintype]
    rw [toOuterMeasure_apply_toReal, ENNReal.toReal_sum fun x _ ↦ by split_ifs <;> simp]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hsel : (OTMOracles.mk (fuzzyLock rs.1 m₀) (fuzzyLock rs.2 m₁)).select α x = some mTarget ↔
        fuzzyAccept (if α then rs.2 else rs.1) x := by
      cases α <;> simp [OTMOracles.select, mTarget, fuzzyLock_eq_some_iff]
    by_cases h : fuzzyAccept (if α then rs.2 else rs.1) x
    · have h' : some mTarget = (OTMOracles.mk (fuzzyLock rs.1 m₀) (fuzzyLock rs.2 m₁)).select α x :=
        (hsel.mpr h).symm
      simp only [Set.mem_ofPred_eq, h, h', ↓reduceIte]
    · have h' : ¬ (some mTarget =
          (OTMOracles.mk (fuzzyLock rs.1 m₀) (fuzzyLock rs.2 m₁)).select α x) := fun heq ↦
        h (hsel.mp heq.symm)
      simp only [Set.mem_ofPred_eq, h, h', ↓reduceIte, ENNReal.toReal_zero]
  have hsumP : ∑ rs : (Fin n → Bool) × (Fin n → Bool), (P rs).toReal = 1 := by
    have hts := P.tsum_coe
    rw [tsum_fintype] at hts
    have := congrArg ENNReal.toReal hts
    rw [ENNReal.toReal_sum fun rs _ ↦ P.apply_ne_top rs, ENNReal.toReal_one] at this
    exact this
  rw [heval]
  calc
    1 - ∑ rs : (Fin n → Bool) × (Fin n → Bool),
          (P rs).toReal *
            (((honestOTMPOVM n α).measureDensity (qracState rs.1 rs.2)
                (isDensityMatrix_qracState rs.1 rs.2)).toOuterMeasure
              {x | fuzzyAccept (if α then rs.2 else rs.1) x}).toReal
        = ∑ rs : (Fin n → Bool) × (Fin n → Bool),
            (P rs).toReal *
              (1 - (((honestOTMPOVM n α).measureDensity (qracState rs.1 rs.2)
                  (isDensityMatrix_qracState rs.1 rs.2)).toOuterMeasure
                {x | fuzzyAccept (if α then rs.2 else rs.1) x}).toReal) := by
      conv_lhs => rw [← hsumP]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun rs _ ↦ by ring
    _ = ∑ rs : (Fin n → Bool) × (Fin n → Bool),
          (P rs).toReal *
            (((honestOTMPOVM n α).measureDensity (qracState rs.1 rs.2)
                (isDensityMatrix_qracState rs.1 rs.2)).toOuterMeasure
              {x | ¬ fuzzyAccept (if α then rs.2 else rs.1) x}).toReal := by
      refine Finset.sum_congr rfl fun rs _ ↦ ?_
      have hc := toOuterMeasure_toReal_add_compl
        ((honestOTMPOVM n α).measureDensity (qracState rs.1 rs.2)
          (isDensityMatrix_qracState rs.1 rs.2))
        {x | fuzzyAccept (if α then rs.2 else rs.1) x}
      have hcompl : ({x : Fin n → Bool | fuzzyAccept (if α then rs.2 else rs.1) x})ᶜ =
          {x : Fin n → Bool | ¬ fuzzyAccept (if α then rs.2 else rs.1) x} := rfl
      rw [hcompl] at hc
      congr 1; linarith
    _ ≤ ∑ rs : (Fin n → Bool) × (Fin n → Bool),
          (P rs).toReal *
            Real.exp (-2 * (Real.cos (Real.pi / 8) ^ 2 - 85 / 100) ^ 2 * (n : ℝ)) := by
      refine Finset.sum_le_sum fun rs _ ↦ mul_le_mul_of_nonneg_left
        (honest_qrac_fail_prob_le rs.1 rs.2 α) ENNReal.toReal_nonneg
    _ = Real.exp (-2 * (Real.cos (Real.pi / 8) ^ 2 - 85 / 100) ^ 2 * (n : ℝ)) := by
      rw [← Finset.sum_mul, hsumP, one_mul]

/-- **Theorem 4.1 (Correctness, `thm:otmCorrect`, `main.tex:677-694`)**: for all messages
`m₀, m₁` and both read indices `α ∈ {0, 1}`, Protocol 1 recovers `m_α` with probability
`1 - negl(n)`. -/
theorem otm_correct (Msg : Type*) : (otmProtocol Msg).IsCorrect := by
  rw [OneTimeMemory.isCorrect_iff]
  intro m₀ m₁ α
  have hc : 0 < 2 * (Real.cos (Real.pi / 8) ^ 2 - 85 / 100) ^ 2 := by
    have hpos : 0 < Real.cos (Real.pi / 8) ^ 2 - 85 / 100 :=
      sub_pos.mpr pAcc_lt_cos_sq_pi_div_eight
    positivity
  refine negligible_of_le (negligible_exp_neg_mul hc) fun n ↦ ?_
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (Real.exp_pos _).le]
  have h := otm_correct_bound n m₀ m₁ α
  simpa only [show -(2 * (Real.cos (Real.pi / 8) ^ 2 - 85 / 100) ^ 2 * (n : ℝ)) =
    -2 * (Real.cos (Real.pi / 8) ^ 2 - 85 / 100) ^ 2 * (n : ℝ) by ring] using h

/-- **Counterexample to Theorem 4.1 under the literal `main.tex:384-387` QRAC table**: for
`α = true` (`m₁`), the honest acceptance probability is exponentially small
(`≤ exp (-2 (7/20)² n)`), so `otmProtocolLiteral` is not correct. -/
theorem otm_correct_literal_alpha1_fails {Msg : Type*} (m₀ m₁ : Msg) :
    ¬ (otmProtocolLiteral Msg).IsCorrect := by
  rw [OneTimeMemory.isCorrect_iff]
  intro hcorr
  have hneg := hcorr m₀ m₁ true
  have hacc_le (n : ℕ) :
      ((otmProtocolLiteral Msg).eval n m₀ m₁ true (some m₁)).toReal ≤
        Real.exp (-2 * (7 / 20 : ℝ) ^ 2 * (n : ℝ)) := by
    let P := uniformOfFintype ((Fin n → Bool) × (Fin n → Bool))
    -- Express the joint law of `(r₀ i, r₁ i, x i)` as an i.i.d. product over `i : Fin n`.
    let qCoord : PMF (Bool × Bool × Bool) :=
      (uniformOfFintype (Bool × Bool)).bind fun b ↦
        (qracMeas1.measureDensity (qracEncLiteral b)
          (isDensityMatrix_qracEncLiteral b)).map fun c ↦ (b.1, b.2, c)
    let Q := Cslib.Probability.PMF.pi (fun _ : Fin n ↦ qCoord)
    let score : Fin n → Bool × Bool × Bool → ℝ := fun _ t ↦ if t.2.2 = t.2.1 then 1 else 0
    have hscore : ∀ i t, t ∈ qCoord.support → score i t ∈ Set.Icc (0 : ℝ) 1 := by
      intro _ t _
      dsimp only [score]; split_ifs <;> constructor <;> norm_num
    have hmean_coord : ∑ t : Bool × Bool × Bool,
        (qCoord t).toReal * (if t.2.2 = t.2.1 then (1 : ℝ) else 0) = (1 / 2 : ℝ) := by
      have hq (b₀ b₁ c : Bool) :
          (qCoord (b₀, b₁, c)).toReal =
            (1 / 4 : ℝ) * qracMeas1.densityProb (qracEncLiteral (b₀, b₁)) c := by
        simp only [qCoord, PMF.bind_apply, PMF.map_apply, tsum_fintype]
        rw [Finset.sum_eq_single (b₀, b₁)]
        · rw [Finset.sum_eq_single c]
          · simp only [uniformOfFintype_apply, Fintype.card_prod, Fintype.card_bool,
              POVM.measureDensity_apply, ↓reduceIte, ENNReal.toReal_mul,
              ENNReal.toReal_ofReal (qracMeas1.densityProb_nonneg
                (isDensityMatrix_qracEncLiteral _).posSemidef _)]
            norm_num
          · intro c' _ hc'; simp [hc'.symm]
          · intro h; exact absurd (Finset.mem_univ c) h
        · intro b' _ hb'
          rw [Finset.sum_eq_zero]
          · simp
          · intro c' _
            have hne : ¬ ((b₀, b₁, c) = (b'.1, b'.2, c')) := fun h ↦ by
              apply hb'
              exact Prod.ext (congrArg Prod.fst h).symm (congrArg (fun z ↦ z.2.1) h).symm
            simp [hne]
        · intro h; exact absurd (Finset.mem_univ (b₀, b₁)) h
      simp only [Fintype.sum_prod_type]
      have hinner (b₀ b₁ : Bool) :
          ∑ c : Bool, (qCoord (b₀, b₁, c)).toReal * (if c = b₁ then (1 : ℝ) else 0) =
            (1 / 4 : ℝ) * qracMeas1.densityProb (qracEncLiteral (b₀, b₁)) b₁ := by
        rw [Finset.sum_eq_single b₁]
        · simp [hq]
        · intro c _ hc; simp [hc]
        · intro h; exact absurd (Finset.mem_univ b₁) h
      simp_rw [hinner, ← Finset.mul_sum]
      have havg := literalQRAC_avg_prob1
      rw [Fintype.sum_prod_type] at havg
      exact havg
    have hmean_sum : ∑ i : Fin n, ∑ t : Bool × Bool × Bool, (qCoord t).toReal * score i t =
        (n : ℝ) * (1 / 2 : ℝ) := by
      have hcoord (i : Fin n) :
          ∑ t : Bool × Bool × Bool, (qCoord t).toReal * score i t = (1 / 2 : ℝ) := by
        simpa [score] using hmean_coord
      simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hconc := pi_sum_ge_mean_add (fun _ : Fin n ↦ qCoord) score zero_le_one hscore
      (show 0 ≤ (n : ℝ) * (7 / 20 : ℝ) by positivity)
    rw [hmean_sum] at hconc
    -- Equate `eval` probability with the corresponding event under `Q`.
    let equiv : ((Fin n → Bool) × (Fin n → Bool)) × (Fin n → Bool) ≃
        (Fin n → Bool × Bool × Bool) :=
      { toFun := fun z i ↦ (z.1.1 i, z.1.2 i, z.2 i)
        invFun := fun w ↦ ((fun i ↦ (w i).1, fun i ↦ (w i).2.1), fun i ↦ (w i).2.2)
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hmass (z : ((Fin n → Bool) × (Fin n → Bool)) × (Fin n → Bool)) :
        (P z.1).toReal *
          ((honestOTMPOVM n true).measureDensity (qracStateLiteral z.1.1 z.1.2)
            (isDensityMatrix_qracStateLiteral z.1.1 z.1.2) z.2).toReal =
          (Q (equiv z)).toReal := by
      have hpi_lit : (honestOTMPOVM n true).measureDensity (qracStateLiteral z.1.1 z.1.2)
          (isDensityMatrix_qracStateLiteral z.1.1 z.1.2) =
          Cslib.Probability.PMF.pi (fun i ↦ qracMeas1.measureDensity
            (qracEncLiteral (z.1.1 i, z.1.2 i)) (isDensityMatrix_qracEncLiteral _)) :=
        nTensorPOVM_measureDensity_nTensor (fun _ ↦ qracMeas1)
          (fun i ↦ isDensityMatrix_qracEncLiteral _)
      rw [hpi_lit, Cslib.Probability.PMF.pi_apply]
      have hPval : (P z.1).toReal = ((1 / 4 : ℝ) ^ n) := by
        simp only [P, uniformOfFintype_apply, Fintype.card_prod, Fintype.card_pi,
          Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_mul, Nat.cast_pow,
          Nat.cast_ofNat, ← mul_pow, ← inv_pow]
        norm_num
      have hq_val (i : Fin n) :
          (qCoord (z.1.1 i, z.1.2 i, z.2 i)).toReal =
            (1 / 4 : ℝ) *
              (qracMeas1.measureDensity (qracEncLiteral (z.1.1 i, z.1.2 i))
                (isDensityMatrix_qracEncLiteral _) (z.2 i)).toReal := by
        simp only [qCoord, PMF.bind_apply, PMF.map_apply, tsum_fintype]
        rw [Finset.sum_eq_single (z.1.1 i, z.1.2 i)]
        · rw [Finset.sum_eq_single (z.2 i)]
          · simp only [uniformOfFintype_apply, Fintype.card_prod, Fintype.card_bool,
              ↓reduceIte, ENNReal.toReal_mul]
            norm_num
          · intro c' _ hc'; simp [hc'.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro b' _ hb'
          rw [Finset.sum_eq_zero]
          · simp
          · intro c' _
            have hne : ¬ ((z.1.1 i, z.1.2 i, z.2 i) = (b'.1, b'.2, c')) := fun h ↦ by
              apply hb'
              exact Prod.ext (congrArg Prod.fst h).symm (congrArg (fun w ↦ w.2.1) h).symm
            simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hPval, ENNReal.toReal_prod, show Q (equiv z) = ∏ i, qCoord (equiv z i) from rfl,
        ENNReal.toReal_prod]
      simp_rw [equiv, Equiv.coe_fn_mk, hq_val, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    have heval_eq : ((otmProtocolLiteral Msg).eval n m₀ m₁ true (some m₁)).toReal =
        (Q.toOuterMeasure {w | (n : ℝ) * (1 / 2 : ℝ) + (n : ℝ) * (7 / 20 : ℝ) ≤
          ∑ i : Fin n, score i (w i)}).toReal := by
      classical
      rw [OneTimeMemory.eval_eq]
      unfold otmProtocolLiteral
      simp only [PMF.bind_map, PMF.bind_apply, tsum_fintype, Function.comp_apply]
      rw [ENNReal.toReal_sum fun rs _ ↦ ENNReal.mul_ne_top (P.apply_ne_top rs)
        (PMF.apply_ne_top _ _)]
      have hlhs : ∑ rs : (Fin n → Bool) × (Fin n → Bool),
          (P rs * (if hρ : IsDensityMatrix (qracStateLiteral rs.1 rs.2) then
            ((honestOTMPOVM n true).measureDensity (qracStateLiteral rs.1 rs.2) hρ).map
              ((OTMOracles.mk (fuzzyLock rs.1 m₀) (fuzzyLock rs.2 m₁)).select true)
            else PMF.pure none) (some m₁)).toReal =
          ∑ z : ((Fin n → Bool) × (Fin n → Bool)) × (Fin n → Bool),
            if fuzzyAccept z.1.2 z.2 then
              (P z.1).toReal *
                ((honestOTMPOVM n true).measureDensity (qracStateLiteral z.1.1 z.1.2)
                  (isDensityMatrix_qracStateLiteral z.1.1 z.1.2) z.2).toReal
            else 0 := by
        conv_rhs => rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun rs _ ↦ ?_
        simp only [isDensityMatrix_qracStateLiteral, ↓reduceDIte, PMF.map_apply, tsum_fintype,
          ENNReal.toReal_mul, OTMOracles.select]
        rw [ENNReal.toReal_sum fun x _ ↦ by split_ifs <;> simp, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases h : fuzzyAccept rs.2 x
        · have h' : some m₁ = fuzzyLock rs.2 m₁ x := ((fuzzyLock_eq_some_iff rs.2 m₁ x).mpr h).symm
          simp [h, h']
        · have h' : ¬ (some m₁ = fuzzyLock rs.2 m₁ x) := fun heq ↦
            h ((fuzzyLock_eq_some_iff rs.2 m₁ x).mp heq.symm)
          simp [h, h']
      rw [hlhs, toOuterMeasure_apply_toReal, ← Equiv.sum_comp equiv]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have hcond_iff : fuzzyAccept z.1.2 z.2 ↔
          (n : ℝ) * (1 / 2 : ℝ) + (n : ℝ) * (7 / 20 : ℝ) ≤ ∑ i : Fin n, score i (equiv z i) := by
        rw [fuzzyAccept_iff_matchCount]
        simp only [score, equiv, Equiv.coe_fn_mk, sum_match_indicator_eq_matchCount]
        constructor <;> intro h <;> linarith
      by_cases h : fuzzyAccept z.1.2 z.2
      · simp only [Set.mem_ofPred_eq, h, hcond_iff.mp h, ↓reduceIte, hmass z]
      · simp only [Set.mem_ofPred_eq, h, mt hcond_iff.mpr h, ↓reduceIte]
    rw [heval_eq]
    refine hconc.trans ?_
    apply Real.exp_le_exp.mpr
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      simp only [Fintype.card_fin, one_pow, mul_one]
      rw [div_le_iff₀ hn']
      ring_nf
      exact le_rfl
  -- For `n ≥ 10`, `exp (-2 (7/20)² n) ≤ 1/2`, so `failProb ≥ 1/2`, contradicting `Negligible`.
  have hge_half : ∀ n ≥ 10, (1 / 2 : ℝ≥0) ≤ (otmProtocolLiteral Msg).failProb n m₀ m₁ true := by
    intro n hn
    rw [← NNReal.coe_le_coe, OneTimeMemory.failProb_eq, Real.coe_toNNReal']
    apply le_max_of_le_left
    have hexp : Real.exp (-2 * (7 / 20 : ℝ) ^ 2 * (n : ℝ)) ≤ 1 / 2 := by
      have h1 : Real.exp (-2 * (7 / 20 : ℝ) ^ 2 * (n : ℝ)) ≤ Real.exp (-1) := by
        apply Real.exp_le_exp.mpr
        have hn' : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith
      have h2 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
        rw [Real.exp_neg]
        have he : (2 : ℝ) ≤ Real.exp 1 := by
          linarith [Real.add_one_le_exp (1 : ℝ)]
        exact (inv_le_comm₀ (Real.exp_pos 1) (by norm_num)).mpr (by norm_num; exact he)
      exact h1.trans h2
    have hacc := hacc_le n
    norm_num
    linarith
  have hnot : ¬ Negligible (fun _ : ℕ ↦ (1 / 2 : ℝ≥0)) :=
    not_negligible_const (by norm_num)
  apply hnot
  exact negligible_of_eventually_le hneg (Filter.eventually_atTop.mpr ⟨10, hge_half⟩)

/-! ### Lemma 4.2 (`lemma:accInp`): Marginal Counterexample and Conditional Repair -/

/-- A 50/50 coin-flip POVM on `ℂ^{Fin n → Bool}`: with probability `1/2` it applies the honest
product QRAC measurement `μ_α^{\otimes n}`, and with probability `1/2` it applies `μ_α^{\otimes n}`
and negates every output bit. -/
noncomputable def coinFlipPOVM (n : ℕ) (α : Bool) : POVM (Fin n → Bool) (Fin n → Bool) where
  effect x := (2⁻¹ : ℂ) • ((honestOTMPOVM n α).effect x +
    (honestOTMPOVM n α).effect (fun i ↦ !(x i)))
  posSemidef x := by
    have hhalf : (0 : ℂ) ≤ (2⁻¹ : ℂ) := Complex.nonneg_iff.mpr ⟨by norm_num, by simp⟩
    exact (((honestOTMPOVM n α).posSemidef x).add
      ((honestOTMPOVM n α).posSemidef (fun i ↦ !(x i)))).smul hhalf
  sum_effect := by
    rw [← Finset.smul_sum, Finset.sum_add_distrib, (honestOTMPOVM n α).sum_effect]
    let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun x i ↦ !(x i)
        invFun := fun x i ↦ !(x i)
        left_inv := fun x ↦ by funext i; simp
        right_inv := fun x ↦ by funext i; simp }
    have hflip : ∑ x : Fin n → Bool, (honestOTMPOVM n α).effect (fun i ↦ !(x i)) = 1 := by
      simpa only [flip, Equiv.coe_fn_mk] using
        (Equiv.sum_comp flip (honestOTMPOVM n α).effect).trans (honestOTMPOVM n α).sum_effect
    rw [hflip, ← two_smul ℂ (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ), smul_smul]
    norm_num

/-- **Counterexample to the literal marginal-probability statement of Lemma 4.2
(`lemma:accInp`, `main.tex:697-721`)**: for the 50/50 coin-flip channel `coinFlipPOVM n α`,
(1) every coordinate `i : Fin n` has marginal recovery probability `p_i = 1 / 2 < 0.83`, so
`|{i | p_i < 0.83}| = n ≥ 2n / 5` for every `n`; yet
(2) the acceptance probability `Pr_{r₀, r₁, M}[O_α(x) ≠ ⊥]` is NOT negligible (it is at least
`1/4` for all sufficiently large `n`). -/
theorem lemma_first_accepting_input_marginal_counterexample (α : Bool) :
    (∀ (n : ℕ) (i : Fin n),
      let P := uniformOfFintype ((Fin n → Bool) × (Fin n → Bool))
      let p_i := ∑ rs : (Fin n → Bool) × (Fin n → Bool), (P rs).toReal *
        ∑ x : Fin n → Bool,
          if x i = (if α then rs.2 else rs.1) i then
            (coinFlipPOVM n α).densityProb (qracState rs.1 rs.2) x
          else 0
      p_i = 1 / 2 ∧ p_i < 83 / 100) ∧
    (∀ n : ℕ,
      let P := uniformOfFintype ((Fin n → Bool) × (Fin n → Bool))
      let pLt := Finset.univ.filter fun i : Fin n ↦
        (∑ rs : (Fin n → Bool) × (Fin n → Bool), (P rs).toReal *
          ∑ x : Fin n → Bool,
            if x i = (if α then rs.2 else rs.1) i then
              (coinFlipPOVM n α).densityProb (qracState rs.1 rs.2) x
            else 0) < 83 / 100
      (2 / 5 : ℝ) * (n : ℝ) ≤ (pLt.card : ℝ)) ∧
    ¬ Negligible (fun n : ℕ ↦
      let P := uniformOfFintype ((Fin n → Bool) × (Fin n → Bool))
      Real.toNNReal (∑ rs : (Fin n → Bool) × (Fin n → Bool), (P rs).toReal *
        ∑ x : Fin n → Bool,
          if fuzzyAccept (if α then rs.2 else rs.1) x then
            (coinFlipPOVM n α).densityProb (qracState rs.1 rs.2) x
          else 0)) := by
  have hprob_eq (n : ℕ) (rs : (Fin n → Bool) × (Fin n → Bool)) (x : Fin n → Bool) :
      (coinFlipPOVM n α).densityProb (qracState rs.1 rs.2) x =
        (1 / 2 : ℝ) * ((honestOTMPOVM n α).densityProb (qracState rs.1 rs.2) x +
          (honestOTMPOVM n α).densityProb (qracState rs.1 rs.2) (fun i ↦ !(x i))) := by
    simp only [POVM.densityProb, coinFlipPOVM, Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul,
      Matrix.trace_add, smul_eq_mul]
    have hre (z : ℂ) : ((2⁻¹ : ℂ) * z).re = (1 / 2 : ℝ) * z.re := by
      simp [Complex.mul_re]
    rw [hre, Complex.add_re]
  have hmarg : ∀ (n : ℕ) (i : Fin n),
      let P := uniformOfFintype ((Fin n → Bool) × (Fin n → Bool))
      let p_i := ∑ rs : (Fin n → Bool) × (Fin n → Bool), (P rs).toReal *
        ∑ x : Fin n → Bool,
          if x i = (if α then rs.2 else rs.1) i then
            (coinFlipPOVM n α).densityProb (qracState rs.1 rs.2) x
          else 0
      p_i = 1 / 2 ∧ p_i < 83 / 100 := by
    intro n i
    dsimp only
    let P := uniformOfFintype ((Fin n → Bool) × (Fin n → Bool))
    have hinner (rs : (Fin n → Bool) × (Fin n → Bool)) :
        ∑ x : Fin n → Bool,
          (if x i = (if α then rs.2 else rs.1) i then
            (coinFlipPOVM n α).densityProb (qracState rs.1 rs.2) x
          else 0) = 1 / 2 := by
      let b := (if α then rs.2 else rs.1) i
      let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
        { toFun := fun x j ↦ !(x j)
          invFun := fun x j ↦ !(x j)
          left_inv := fun x ↦ by funext j; simp
          right_inv := fun x ↦ by funext j; simp }
      have hsplit : ∑ x : Fin n → Bool,
          (if x i = b then (coinFlipPOVM n α).densityProb (qracState rs.1 rs.2) x else 0) =
          (1 / 2 : ℝ) *
            ((∑ x : Fin n → Bool,
                if x i = b then (honestOTMPOVM n α).densityProb (qracState rs.1 rs.2) x else 0) +
              (∑ x : Fin n → Bool,
                if x i = b then
                  (honestOTMPOVM n α).densityProb (qracState rs.1 rs.2) (flip x)
                else 0)) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hx : x i = b
        · simp only [hx, ↓reduceIte, hprob_eq]; rfl
        · simp [hx]
      have hflip_sum :
          ∑ x : Fin n → Bool,
            (if x i = b then
              (honestOTMPOVM n α).densityProb (qracState rs.1 rs.2) (flip x)
            else 0) =
          ∑ y : Fin n → Bool,
            if y i ≠ b then
              (honestOTMPOVM n α).densityProb (qracState rs.1 rs.2) y
            else 0 := by
        rw [← Equiv.sum_comp flip]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hiff : (flip x) i = b ↔ x i ≠ b := by
          simp only [flip, Equiv.coe_fn_mk]
          cases x i <;> cases b <;> decide
        have hff : flip (flip x) = x := flip.left_inv x
        rw [hff]
        by_cases hx : x i = b
        · simp [hx, mt hiff.mp (not_not.mpr hx)]
        · simp [hx, hiff.mpr hx]
      rw [hsplit, hflip_sum, ← Finset.sum_add_distrib]
      have htot : ∑ x : Fin n → Bool,
          ((if x i = b then (honestOTMPOVM n α).densityProb (qracState rs.1 rs.2) x else 0) +
            (if x i ≠ b then
              (honestOTMPOVM n α).densityProb (qracState rs.1 rs.2) x else 0)) = 1 := by
        have h1 : ∀ x : Fin n → Bool,
            (if x i = b then (honestOTMPOVM n α).densityProb (qracState rs.1 rs.2) x else 0) +
              (if x i ≠ b then (honestOTMPOVM n α).densityProb (qracState rs.1 rs.2) x else 0) =
              (honestOTMPOVM n α).densityProb (qracState rs.1 rs.2) x := by
          intro x; by_cases hx : x i = b <;> simp [hx]
        simp_rw [h1, (honestOTMPOVM n α).sum_densityProb,
          (isDensityMatrix_qracState rs.1 rs.2).trace_eq_one, Complex.one_re]
      rw [htot, mul_one]
    have hsumP : ∑ rs : (Fin n → Bool) × (Fin n → Bool), (P rs).toReal = 1 := by
      have hts := P.tsum_coe
      rw [tsum_fintype] at hts
      have := congrArg ENNReal.toReal hts
      rw [ENNReal.toReal_sum fun rs _ ↦ P.apply_ne_top rs, ENNReal.toReal_one] at this
      exact this
    have heq_half : ∑ rs : (Fin n → Bool) × (Fin n → Bool),
        (P rs).toReal *
          ∑ x : Fin n → Bool,
            (if x i = (if α then rs.2 else rs.1) i then
              (coinFlipPOVM n α).densityProb (qracState rs.1 rs.2) x
            else 0) = 1 / 2 := by
      simp_rw [hinner]
      rw [← Finset.sum_mul, hsumP, one_mul]
    exact ⟨heq_half, by rw [heq_half]; norm_num⟩
  refine ⟨hmarg, ?_, ?_⟩
  · intro n
    dsimp only
    have hfilt : (Finset.univ.filter fun i : Fin n ↦
        (∑ rs : (Fin n → Bool) × (Fin n → Bool),
          ((uniformOfFintype ((Fin n → Bool) × (Fin n → Bool))) rs).toReal *
            ∑ x : Fin n → Bool,
              if x i = (if α then rs.2 else rs.1) i then
                (coinFlipPOVM n α).densityProb (qracState rs.1 rs.2) x
              else 0) < 83 / 100) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact (hmarg n i).2
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  · intro hneg
    have hlb (n : ℕ) :
        (1 / 2 : ℝ) * (1 - Real.exp (-2 * (Real.cos (Real.pi / 8) ^ 2 - 85 / 100) ^ 2 * (n : ℝ))) ≤
          ∑ rs : (Fin n → Bool) × (Fin n → Bool),
            ((uniformOfFintype ((Fin n → Bool) × (Fin n → Bool))) rs).toReal *
              ∑ x : Fin n → Bool,
                if fuzzyAccept (if α then rs.2 else rs.1) x then
                  (coinFlipPOVM n α).densityProb (qracState rs.1 rs.2) x
                else 0 := by
      let P := uniformOfFintype ((Fin n → Bool) × (Fin n → Bool))
      have hsumP : ∑ rs : (Fin n → Bool) × (Fin n → Bool), (P rs).toReal = 1 := by
        have hts := P.tsum_coe
        rw [tsum_fintype] at hts
        have := congrArg ENNReal.toReal hts
        rw [ENNReal.toReal_sum fun rs _ ↦ P.apply_ne_top rs, ENNReal.toReal_one] at this
        exact this
      have hper (rs : (Fin n → Bool) × (Fin n → Bool)) :
          (1 / 2 : ℝ) *
            (1 - Real.exp (-2 * (Real.cos (Real.pi / 8) ^ 2 - 85 / 100) ^ 2 * (n : ℝ))) ≤
            ∑ x : Fin n → Bool,
              if fuzzyAccept (if α then rs.2 else rs.1) x then
                (coinFlipPOVM n α).densityProb (qracState rs.1 rs.2) x
              else 0 := by
        have h1 : (1 / 2 : ℝ) *
            ∑ x : Fin n → Bool,
              (if fuzzyAccept (if α then rs.2 else rs.1) x then
                (honestOTMPOVM n α).densityProb (qracState rs.1 rs.2) x
              else 0) ≤
            ∑ x : Fin n → Bool,
              if fuzzyAccept (if α then rs.2 else rs.1) x then
                (coinFlipPOVM n α).densityProb (qracState rs.1 rs.2) x
              else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun x _ ↦ ?_
          by_cases hx : fuzzyAccept (if α then rs.2 else rs.1) x
          · simp only [hx, ↓reduceIte, hprob_eq]
            have hnn := (honestOTMPOVM n α).densityProb_nonneg
              (isDensityMatrix_qracState rs.1 rs.2).posSemidef (fun i ↦ !(x i))
            linarith
          · simp [hx]
        have h2 : ∑ x : Fin n → Bool,
            (if fuzzyAccept (if α then rs.2 else rs.1) x then
              (honestOTMPOVM n α).densityProb (qracState rs.1 rs.2) x
            else 0) =
            1 - (((honestOTMPOVM n α).measureDensity (qracState rs.1 rs.2)
              (isDensityMatrix_qracState rs.1 rs.2)).toOuterMeasure
                {x | ¬ fuzzyAccept (if α then rs.2 else rs.1) x}).toReal := by
          have hc := toOuterMeasure_toReal_add_compl
            ((honestOTMPOVM n α).measureDensity (qracState rs.1 rs.2)
              (isDensityMatrix_qracState rs.1 rs.2))
            {x | fuzzyAccept (if α then rs.2 else rs.1) x}
          have hcompl : ({x : Fin n → Bool | fuzzyAccept (if α then rs.2 else rs.1) x})ᶜ =
              {x : Fin n → Bool | ¬ fuzzyAccept (if α then rs.2 else rs.1) x} := rfl
          rw [hcompl] at hc
          have hacc : (((honestOTMPOVM n α).measureDensity (qracState rs.1 rs.2)
              (isDensityMatrix_qracState rs.1 rs.2)).toOuterMeasure
                {x | fuzzyAccept (if α then rs.2 else rs.1) x}).toReal =
              ∑ x : Fin n → Bool,
                if fuzzyAccept (if α then rs.2 else rs.1) x then
                  (honestOTMPOVM n α).densityProb (qracState rs.1 rs.2) x
                else 0 := by
            rw [toOuterMeasure_apply_toReal]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            simp only [Set.mem_ofPred_eq, POVM.measureDensity_apply,
              ENNReal.toReal_ofReal ((honestOTMPOVM n α).densityProb_nonneg
                (isDensityMatrix_qracState rs.1 rs.2).posSemidef x)]
          linarith
        have hfail := honest_qrac_fail_prob_le rs.1 rs.2 α
        linarith
      calc
        (1 / 2 : ℝ) *
            (1 - Real.exp (-2 * (Real.cos (Real.pi / 8) ^ 2 - 85 / 100) ^ 2 * (n : ℝ)))
            = ∑ rs : (Fin n → Bool) × (Fin n → Bool), (P rs).toReal *
                ((1 / 2 : ℝ) *
                  (1 - Real.exp (-2 * (Real.cos (Real.pi / 8) ^ 2 - 85 / 100) ^ 2 * (n : ℝ)))) := by
          rw [← Finset.sum_mul, hsumP, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun rs _ ↦
          mul_le_mul_of_nonneg_left (hper rs) ENNReal.toReal_nonneg
    have hpos_c : 0 < 2 * (Real.cos (Real.pi / 8) ^ 2 - 85 / 100) ^ 2 := by
      have hpos : 0 < Real.cos (Real.pi / 8) ^ 2 - 85 / 100 :=
        sub_pos.mpr pAcc_lt_cos_sq_pi_div_eight
      positivity
    have hev : ∀ᶠ n : ℕ in Filter.atTop,
        Real.exp (-2 * (Real.cos (Real.pi / 8) ^ 2 - 85 / 100) ^ 2 * (n : ℝ)) ≤ 1 / 2 := by
      have htend : Filter.Tendsto
          (fun n : ℕ ↦ Real.exp (-2 * (Real.cos (Real.pi / 8) ^ 2 - 85 / 100) ^ 2 * (n : ℝ)))
          Filter.atTop (nhds 0) := by
        have hng := (negligible_iff_coe.mp (negligible_exp_neg_mul hpos_c)) 0
        simpa only [pow_zero, one_mul, Real.coe_toNNReal _ (Real.exp_pos _).le,
          show ∀ n : ℕ, -(2 * (Real.cos (Real.pi / 8) ^ 2 - 85 / 100) ^ 2 * (n : ℝ)) =
            -2 * (Real.cos (Real.pi / 8) ^ 2 - 85 / 100) ^ 2 * (n : ℝ) by intro n; ring] using hng
      exact htend.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    have hnot : ¬ Negligible (fun _ : ℕ ↦ (1 / 4 : ℝ≥0)) := not_negligible_const (by norm_num)
    apply hnot
    refine negligible_of_eventually_le hneg ?_
    filter_upwards [hev] with n hn
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal']
    apply le_max_of_le_left
    have h := hlb n
    have hq : ((1 / 4 : ℝ≥0) : ℝ) = 1 / 4 := by norm_num
    rw [hq]
    linarith

/-- **Repaired Lemma 4.2 (First Accepting Input, `lemma:accInp`, `main.tex:708-737`)**:
when the match indicators `X_i` satisfy the conditional supermartingale upper bound
`Pr[X_i = 1 | X_0, ..., X_{i-1}] ≤ p_i` with `p_i ≤ 0.854` for all `i` and
`|{i | p_i < 0.83}| ≥ 2n / 5`, the probability of reaching the `FuzzyLock` threshold
`∑ X_i ≥ 0.85 n` is at most `exp (-(1/200)² n / 2)` (negligible in `n`). -/
theorem lemma_first_accepting_input_repaired (n : ℕ)
    (step : ∀ t : ℕ, (Fin t → Bool) → PMF Bool) (p : Fin n → ℝ)
    (hp_max : ∀ i : Fin n, p i ≤ 854 / 1000)
    (hcond : ∀ (k : ℕ) (hk : k < n), ∀ h ∈ (seqProcess step k).support,
      ((step k h) true).toReal ≤ p ⟨k, hk⟩)
    (hbad : (2 / 5 : ℝ) * (n : ℝ) ≤
      ((Finset.univ.filter fun i : Fin n ↦ p i < 83 / 100).card : ℝ)) :
    ((seqProcess step n).toOuterMeasure
      {x : Fin n → Bool |
        (85 / 100 : ℝ) * (n : ℝ) ≤ ∑ i : Fin n, if x i then (1 : ℝ) else 0}).toReal ≤
      Real.exp (-((1 / 200 : ℝ) ^ 2 * (n : ℝ)) / 2) := by
  let S := Finset.univ.filter fun i : Fin n ↦ p i < 83 / 100
  have hS_le : ∑ i ∈ S, p i ≤ (83 / 100 : ℝ) * (S.card : ℝ) := by
    calc
      ∑ i ∈ S, p i ≤ ∑ _i ∈ S, (83 / 100 : ℝ) :=
        Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2.le
      _ = (83 / 100 : ℝ) * (S.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hSc_le : ∑ i ∈ Sᶜ, p i ≤ (854 / 1000 : ℝ) * (Sᶜ.card : ℝ) := by
    calc
      ∑ i ∈ Sᶜ, p i ≤ ∑ _i ∈ Sᶜ, (854 / 1000 : ℝ) := Finset.sum_le_sum fun i _ ↦ hp_max i
      _ = (854 / 1000 : ℝ) * (Sᶜ.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcard_sum : (S.card : ℝ) + (Sᶜ.card : ℝ) = (n : ℝ) := by
    exact_mod_cast (Finset.card_add_card_compl S).trans (by simp)
  have hsum_p : ∑ i : Fin n, p i ≤ (845 / 1000 : ℝ) * (n : ℝ) := by
    have hsplit : ∑ i : Fin n, p i = (∑ i ∈ S, p i) + (∑ i ∈ Sᶜ, p i) :=
      (Finset.sum_add_sum_compl S p).symm
    have hS_ge : (2 / 5 : ℝ) * (n : ℝ) ≤ (S.card : ℝ) := hbad
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hsub : {x : Fin n → Bool |
      (85 / 100 : ℝ) * (n : ℝ) ≤ ∑ i : Fin n, if x i then (1 : ℝ) else 0} ⊆
      {x : Fin n → Bool |
        (∑ i : Fin n, if x i then (1 : ℝ) else 0) - (∑ i : Fin n, p i) ≥
          (1 / 200 : ℝ) * (n : ℝ)} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, ge_iff_le] at hx ⊢
    linarith
  refine (toOuterMeasure_toReal_mono _ hsub).trans ?_
  have htail := supermartingale_tail_bound n step p hcond (t := (1 / 200 : ℝ) * (n : ℝ))
    (by positivity)
  refine htail.trans ?_
  apply Real.exp_le_exp.mpr
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    ring_nf
    exact le_rfl

end Papers.arxiv_2501_04168
