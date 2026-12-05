module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joon-Hwi Kim, "Phase Space Formulation of
   S-matrix", arXiv:2512.23100 (v1), https://arxiv.org/abs/2512.23100. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Noncommutative.MoyalDeformation.MultivarExpStar
public import PaperLib.RingTheory.WeylAlgebra.PolynomialBasis
public import Papers.arxiv_2512_23100.LaurentIntertwiners
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Quantization Orderings: McCoy's Theorem, Moyal, Wick, and Wightman Tensor

Formalizes McCoy's symmetric-ordering theorem, Moyal and Wick star products, oscillator
`(a, ā)` coordinates and Bayen–Flato equivalence, and the Kähler Wightman tensor decomposition
for Joon-Hwi Kim, *Phase Space Formulation of S-matrix* (`arXiv:2512.23100v1`), under standard
Lean axioms (`\Secs{QU, QMAP, IQMAP, NORMAL}`, `\App{WIGHTMAN}`).
-/

public section

open scoped Matrix Nat
namespace Papers.arxiv_2512_23100

/-! ### 1. Weyl Algebra CCR and McCoy's Symmetric Ordering -/

section WeylAndMcCoy
section AbstractMcCoy
variable {R A : Type*} [CommRing R] [Algebra ℚ R] [Ring A] [Algebra R A]

/-- Left McCoy symmetric-ordering polynomial `(2⁻¹)^n ∑_{k=0}^n binom(n, k) x̂^k p̂^m x̂^{n-k}`. -/
noncomputable def mccoyLeft (xhat phat : A) (n m : ℕ) : A := algebraMap ℚ R (2 : ℚ)⁻¹ ^ n •
  ∑ k : Fin (n + 1), (n.choose k : ℕ) • (xhat ^ (k : ℕ) * phat ^ m * xhat ^ (n - k))
theorem mccoyLeft_def (xhat phat : A) (n m : ℕ) : mccoyLeft (R := R) xhat phat n m =
    algebraMap ℚ R (2 : ℚ)⁻¹ ^ n • ∑ k : Fin (n + 1),
      (n.choose k : ℕ) • (xhat ^ (k : ℕ) * phat ^ m * xhat ^ (n - k)) := by rfl
@[simp, grind =] theorem mccoyLeft_zero_left (xhat phat : A) (m : ℕ) :
    mccoyLeft (R := R) xhat phat 0 m = phat ^ m := by simp [mccoyLeft_def]

/-- Right McCoy symmetric-ordering polynomial `(2⁻¹)^m ∑_{k=0}^m binom(m, k) p̂^k x̂^n p̂^{m-k}`. -/
noncomputable def mccoyRight (xhat phat : A) (n m : ℕ) : A := algebraMap ℚ R (2 : ℚ)⁻¹ ^ m •
  ∑ k : Fin (m + 1), (m.choose k : ℕ) • (phat ^ (k : ℕ) * xhat ^ n * phat ^ (m - k))
theorem mccoyRight_def (xhat phat : A) (n m : ℕ) : mccoyRight (R := R) xhat phat n m =
    algebraMap ℚ R (2 : ℚ)⁻¹ ^ m • ∑ k : Fin (m + 1),
      (m.choose k : ℕ) • (phat ^ (k : ℕ) * xhat ^ n * phat ^ (m - k)) := by rfl
@[simp, grind =] theorem mccoyRight_zero_right (xhat phat : A) (n : ℕ) :
    mccoyRight (R := R) xhat phat n 0 = xhat ^ n := by simp [mccoyRight_def]

/-- Binary words of length `n + m` with `n` occurrences of `true`. -/
def wordFinset (n m : ℕ) : Finset (Fin (n + m) → Bool) :=
  Finset.univ.filter fun w ↦ (Finset.univ.filter fun i ↦ w i = true).card = n
theorem wordFinset_def (n m : ℕ) : wordFinset n m =
    Finset.univ.filter fun w ↦ (Finset.univ.filter fun i ↦ w i = true).card = n := by rfl
@[simp, grind =] theorem mem_wordFinset {n m : ℕ} {w : Fin (n + m) → Bool} :
    w ∈ wordFinset n m ↔ (Finset.univ.filter fun i ↦ w i = true).card = n := by
  simp [wordFinset_def]
/-- Cardinality `(n + m).choose n` of `wordFinset n m`. -/
@[simp, grind =] theorem card_wordFinset (n m : ℕ) : (wordFinset n m).card = (n + m).choose n := by
  conv_rhs => rw [← Finset.card_fin (n + m), ← Finset.card_powersetCard n Finset.univ]
  refine Finset.card_bij (fun w _ ↦ Finset.univ.filter fun i ↦ w i = true)
    (fun _ hw ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, mem_wordFinset.mp hw⟩)
    (fun w₁ _ w₂ _ h ↦ funext fun i ↦ by
      have hi := Finset.ext_iff.mp h i; simp only [Finset.mem_filter, Finset.mem_univ,
        true_and] at hi; cases h1 : w₁ i <;> cases h2 : w₂ i <;> simp_all)
    (fun s hs ↦ ⟨fun i ↦ decide (i ∈ s), mem_wordFinset.mpr (by
      simpa [Finset.filter_mem_eq_inter] using (Finset.mem_powersetCard.mp hs).2), by ext i; simp⟩)

/-- Noncommutative product evaluation of `w : Fin k → Bool` (`true ↦ x̂`, `false ↦ p̂`). -/
def wordEval {M : Type*} [Monoid M] (xhat phat : M) {k : ℕ} (w : Fin k → Bool) : M :=
  (List.ofFn fun i ↦ if w i then xhat else phat).prod
theorem wordEval_def {M : Type*} [Monoid M] (xhat phat : M) {k : ℕ} (w : Fin k → Bool) :
    wordEval xhat phat w = (List.ofFn fun i ↦ if w i then xhat else phat).prod := by rfl
private def wordSum {M : Type*} [Semiring M] (xhat phat : M) (n m : ℕ) : M :=
  ∑ w ∈ wordFinset n m, wordEval xhat phat w

/-- Equal-weight average over all binary words with `n` factors of `x̂` and `m` factors of `p̂`. -/
noncomputable def wordAvg (xhat phat : A) (n m : ℕ) : A :=
  algebraMap ℚ R ((Nat.choose (n + m) n : ℚ)⁻¹) • ∑ w ∈ wordFinset n m, wordEval xhat phat w
theorem wordAvg_def (xhat phat : A) (n m : ℕ) : wordAvg (R := R) xhat phat n m =
    algebraMap ℚ R ((Nat.choose (n + m) n : ℚ)⁻¹) •
      ∑ w ∈ wordFinset n m, wordEval xhat phat w := by rfl

private theorem half_add_half_smul (a : A) : algebraMap ℚ R (2 : ℚ)⁻¹ • (a + a) = a := by
  rw [← two_smul ℕ a, ← Nat.cast_smul_eq_nsmul R 2 a, smul_smul, ← map_natCast (algebraMap ℚ R),
    ← map_mul]; norm_num

private theorem mccoyLeft_succ_left_aux (xhat phat : A) (n m : ℕ) :
    mccoyLeft (R := R) xhat phat (n + 1) m = algebraMap ℚ R (2 : ℚ)⁻¹ •
      (xhat * mccoyLeft (R := R) xhat phat n m + mccoyLeft (R := R) xhat phat n m * xhat) := by
  let f : ℕ → A := fun k ↦ xhat ^ k * phat ^ m * xhat ^ (n + 1 - k)
  rw [mccoyLeft_def, mccoyLeft_def, smul_mul_assoc, mul_smul_comm, ← smul_add, smul_smul,
    ← pow_succ', Finset.mul_sum, Finset.sum_mul]; congr 1
  have h1 : (∑ k : Fin (n + 1), xhat * (n.choose k • (xhat ^ (k : ℕ) * phat ^ m * xhat ^ (n - k))))
      = ∑ k : Fin (n + 1), n.choose k • f (k + 1) := Finset.sum_congr rfl fun k _ ↦ by
    rw [mul_smul_comm]; congr 1; simp only [f, ← mul_assoc, ← pow_succ', Nat.succ_sub_succ_eq_sub]
  have h2 : (∑ k : Fin (n + 1), n.choose k • (xhat ^ (k : ℕ) * phat ^ m * xhat ^ (n - k)) * xhat)
      = ∑ k : Fin (n + 1), n.choose k • f k := Finset.sum_congr rfl fun k _ ↦ by
    rw [smul_mul_assoc]; congr 1
    simp only [f, mul_assoc, ← pow_succ, Nat.sub_add_comm (Nat.lt_succ_iff.mp k.isLt)]
  rw [h1, h2, Fin.sum_univ_succ (fun k : Fin (n + 2) ↦ (n + 1).choose k • f k),
    Fin.sum_univ_castSucc (fun k : Fin (n + 1) ↦ (n + 1).choose k.succ • f k.succ),
    Fin.sum_univ_castSucc (fun k : Fin (n + 1) ↦ n.choose k • f (k + 1)),
    Fin.sum_univ_succ (fun k : Fin (n + 1) ↦ n.choose k • f k)]
  simp only [Fin.val_zero, Nat.choose_zero_right, one_smul, Fin.val_succ, Fin.val_last,
    Nat.choose_self, Fin.val_castSucc]
  have hmid : (∑ k : Fin n, n.choose k • f (k + 1)) + ∑ k : Fin n, n.choose (k + 1) • f (k + 1) =
      ∑ k : Fin n, (n + 1).choose (k + 1) • f (k + 1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← add_nsmul, ← Nat.choose_succ_succ n k]
  rw [show ((∑ k : Fin n, n.choose k • f (k + 1)) + f (n + 1)) + (f 0 + ∑ k : Fin n,
    n.choose (k + 1) • f (k + 1)) = f 0 + ((∑ k : Fin n, n.choose k • f (k + 1)) +
    ∑ k : Fin n, n.choose (k + 1) • f (k + 1)) + f (n + 1) by abel, hmid, add_assoc]

private theorem mul_pow_comm_aux {xhat phat z : A} (hz : Commute z xhat)
    (hccr : xhat * phat - phat * xhat = z) (k : ℕ) :
    phat * xhat ^ k = xhat ^ k * phat - k • (z * xhat ^ (k - 1)) ∧
      xhat ^ k * phat = phat * xhat ^ k + k • (z * xhat ^ (k - 1)) := by
  have h1 : phat * xhat = xhat * phat - z := by rw [← hccr]; abel
  have h : ∀ k : ℕ, phat * xhat ^ k = xhat ^ k * phat - k • (z * xhat ^ (k - 1)) := fun k ↦ by
    induction k with | zero => simp | succ k ih =>
      rcases k with _ | k; · simpa using h1
      · rw [pow_succ' xhat (k + 1), ← mul_assoc, h1, sub_mul, mul_assoc, ih, mul_sub, ← mul_assoc,
          ← pow_succ', mul_smul_comm, ← mul_assoc, hz.symm.eq, mul_assoc, ← pow_succ',
          Nat.add_sub_cancel, Nat.add_sub_cancel, sub_sub, ← succ_nsmul]
  exact ⟨h k, by rw [h k]; abel⟩

private theorem mccoyLeft_succ_right_of_commute {xhat phat z : A} (hzx : Commute z xhat)
    (hzp : Commute z phat) (hccr : xhat * phat - phat * xhat = z) (n m : ℕ) :
    mccoyLeft (R := R) xhat phat n (m + 1) = algebraMap ℚ R (2 : ℚ)⁻¹ •
      (phat * mccoyLeft (R := R) xhat phat n m + mccoyLeft (R := R) xhat phat n m * phat) := by
  rw [mccoyLeft_def, mccoyLeft_def, smul_mul_assoc, mul_smul_comm, ← smul_add,
    smul_comm (algebraMap ℚ R (2 : ℚ)⁻¹), Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  congr 1
  have hsp : ∀ k : Fin (n + 1),
      phat * (n.choose k • (xhat ^ (k : ℕ) * phat ^ m * xhat ^ (n - k))) +
        n.choose k • (xhat ^ (k : ℕ) * phat ^ m * xhat ^ (n - k)) * phat =
      (n.choose k • (xhat ^ (k : ℕ) * phat ^ (m + 1) * xhat ^ (n - k)) +
        n.choose k • (xhat ^ (k : ℕ) * phat ^ (m + 1) * xhat ^ (n - k))) +
      (((n - k) * n.choose k) • (z * xhat ^ (k : ℕ) * phat ^ m * xhat ^ (n - k - 1)) -
        (k * n.choose k) • (z * xhat ^ (k - 1 : ℕ) * phat ^ m * xhat ^ (n - k))) := fun k ↦ by
    have hzkm : xhat ^ (k : ℕ) * phat ^ m * z = z * xhat ^ (k : ℕ) * phat ^ m := by
      rw [mul_assoc, (hzp.pow_right m).symm.eq, ← mul_assoc, (hzx.pow_right k).symm.eq]
    have hL : phat * (xhat ^ (k : ℕ) * phat ^ m * xhat ^ (n - k)) = xhat ^ (k : ℕ) * phat ^ (m + 1)
        * xhat ^ (n - k) - (k : ℕ) • (z * xhat ^ (k - 1 : ℕ) * phat ^ m * xhat ^ (n - k)) := by
      rw [← mul_assoc, ← mul_assoc, (mul_pow_comm_aux hzx hccr k).1, sub_mul, sub_mul,
        smul_mul_assoc, smul_mul_assoc, mul_assoc (xhat ^ (k : ℕ)), ← pow_succ', mul_assoc,
        mul_assoc, mul_assoc z]
    have hR : (xhat ^ (k : ℕ) * phat ^ m * xhat ^ (n - k)) * phat = xhat ^ (k : ℕ) * phat ^ (m + 1)
        * xhat ^ (n - k) + (n - k) • (z * xhat ^ (k : ℕ) * phat ^ m * xhat ^ (n - k - 1)) := by
      rw [mul_assoc _ _ phat, (mul_pow_comm_aux hzx hccr (n - k)).2, mul_add, ← mul_assoc,
        mul_assoc (xhat ^ (k : ℕ)) (phat ^ m), ← pow_succ, mul_smul_comm, mul_assoc,
        ← mul_assoc (xhat ^ (k : ℕ) * phat ^ m), hzkm, mul_assoc (z * xhat ^ (k : ℕ))]
    rw [mul_smul_comm, smul_mul_assoc, hL, hR]
    simp only [smul_sub, smul_add, ← mul_nsmul', mul_comm (n.choose k)]; abel
  rw [Finset.sum_congr rfl fun k _ ↦ hsp k, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, show (∑ k : Fin (n + 1), ((n - k) * n.choose k) • (z * xhat ^ (k : ℕ) *
      phat ^ m * xhat ^ (n - k - 1))) - ∑ k : Fin (n + 1), (k * n.choose k) • (z *
      xhat ^ (k - 1 : ℕ) * phat ^ m * xhat ^ (n - k)) = 0 by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]; simp only [Fin.val_zero, zero_mul, zero_smul,
      zero_add, Fin.val_last, Nat.sub_self, add_zero, sub_eq_zero, Fin.val_castSucc, Fin.val_succ]
    exact Finset.sum_congr rfl fun k _ ↦ by
      have hk : k.1 + 1 ≤ n := k.isLt; have hch := Nat.choose_succ_right_eq n k
      rw [Nat.add_sub_cancel, Nat.sub_sub, show (n - k) * n.choose k = (k + 1) * n.choose (k + 1)
        by linarith], add_zero, half_add_half_smul]

private theorem mccoyLeft_zero_right (xhat phat : A) (n : ℕ) :
    mccoyLeft (R := R) xhat phat n 0 = xhat ^ n := by
  induction n with | zero => simp | succ n ih =>
    rw [mccoyLeft_succ_left_aux, ih, show xhat * xhat ^ n = xhat ^ n * xhat by
      rw [← pow_succ', ← pow_succ], half_add_half_smul, ← pow_succ]

private theorem mccoyLeft_swap (xhat phat : A) (n m : ℕ) :
    mccoyRight (R := R) xhat phat n m = mccoyLeft (R := R) phat xhat m n := by
  rw [mccoyRight_def, mccoyLeft_def]

/-- Left and right McCoy formulas coincide whenever `[x̂, p̂] = z` commutes with `x̂` and `p̂`. -/
theorem mccoyLeft_eq_mccoyRight_of_commute {xhat phat z : A} (hzx : Commute z xhat)
    (hzp : Commute z phat) (hccr : xhat * phat - phat * xhat = z) (n m : ℕ) :
    mccoyLeft (R := R) xhat phat n m = mccoyRight (R := R) xhat phat n m := by
  rw [mccoyLeft_swap]; induction n generalizing m with
  | zero => rw [mccoyLeft_zero_left, mccoyLeft_zero_right]
  | succ n ihn => rw [mccoyLeft_succ_left_aux, mccoyLeft_succ_right_of_commute hzp.neg_left
      hzx.neg_left (by rw [← hccr]; abel), ihn m]

/-- Left and right McCoy symmetric-ordering formulas coincide when `[x̂, p̂] = c • 1`. -/
theorem mccoyLeft_eq_mccoyRight (xhat phat : A) (c : R)
    (hccr : xhat * phat - phat * xhat = c • (1 : A)) (n m : ℕ) :
    mccoyLeft (R := R) xhat phat n m = mccoyRight (R := R) xhat phat n m :=
  mccoyLeft_eq_mccoyRight_of_commute (Algebra.commute_algebraMap_left c xhat)
    (Algebra.commute_algebraMap_left c phat) (by simpa only [Algebra.smul_def, mul_one] using hccr)
    n m

private theorem mccoyLeft_comm_x {xhat phat z : A} (hzx : Commute z xhat) (hzp : Commute z phat)
    (hccr : xhat * phat - phat * xhat = z) (n m : ℕ) :
    xhat * mccoyLeft (R := R) xhat phat n m - mccoyLeft (R := R) xhat phat n m * xhat =
      m • (z * mccoyLeft (R := R) xhat phat n (m - 1)) := by
  have hxp : xhat * phat ^ m - phat ^ m * xhat = m • (z * phat ^ (m - 1)) := by
    rw [(mul_pow_comm_aux hzp.neg_left (by rw [← hccr]; abel) m).1]; simp [smul_neg]
  rw [mccoyLeft_def, mccoyLeft_def, mul_smul_comm, smul_mul_assoc, ← smul_sub,
    mul_smul_comm (algebraMap ℚ R (2 : ℚ)⁻¹ ^ n) z, smul_comm m (algebraMap ℚ R (2 : ℚ)⁻¹ ^ n)]
  congr 1; rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum,
    Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_smul_comm, smul_mul_assoc, ← nsmul_sub, mul_smul_comm (n.choose k) z,
    smul_comm m]; congr 1
  have h1 : xhat * xhat ^ (k : ℕ) = xhat ^ (k : ℕ) * xhat := by rw [← pow_succ', ← pow_succ]
  have h2 : xhat ^ (n - k) * xhat = xhat * xhat ^ (n - k) := by rw [← pow_succ', ← pow_succ]
  calc xhat * (xhat ^ (k : ℕ) * phat ^ m * xhat ^ (n - k)) -
        xhat ^ (k : ℕ) * phat ^ m * xhat ^ (n - k) * xhat
      = xhat ^ (k : ℕ) * (xhat * phat ^ m - phat ^ m * xhat) * xhat ^ (n - k) := by
        rw [← mul_assoc, ← mul_assoc, h1, mul_assoc (xhat ^ (k : ℕ)) xhat,
          mul_assoc (xhat ^ (k : ℕ) * phat ^ m), h2, ← mul_assoc, mul_sub,
            sub_mul]; simp [mul_assoc]
    _ = m • (z * (xhat ^ (k : ℕ) * phat ^ (m - 1) * xhat ^ (n - k))) := by
        rw [hxp, mul_smul_comm m, smul_mul_assoc, ← mul_assoc, ← mul_assoc, ← (hzx.pow_right k).eq]
        simp only [mul_assoc]

private def wordCons (b : Bool) {k k' : ℕ} (h : k + 1 = k') (u : Fin k → Bool) : Fin k' → Bool :=
  fun i ↦ Fin.cons (α := fun _ ↦ Bool) b u (Fin.cast h.symm i)

private theorem wordSum_filter_head (xhat phat : A) (b : Bool) (n m n' m' : ℕ) [NeZero (n + m)]
    (hn : n' + (if b then 1 else 0) = n) (hm : m' + (if b then 0 else 1) = m) :
    ∑ w ∈ (wordFinset n m).filter (· 0 = b), wordEval xhat phat w =
      (if b then xhat else phat) * wordSum xhat phat n' m' := by
  have hk : n' + m' + 1 = n + m := by cases b <;> simp at hn hm <;> omega
  have hce : ∀ u : Fin (n' + m') → Bool,
      (Finset.univ.filter fun i ↦ wordCons b hk u i = true).card =
        (if b then 1 else 0) + (Finset.univ.filter fun i ↦ u i = true).card ∧
      wordEval xhat phat (wordCons b hk u) = (if b then xhat else phat) * wordEval xhat phat u := by
    intro u; have : ∀ {k'}, (h : n' + m' + 1 = k') →
        (Finset.univ.filter fun i ↦ wordCons b h u i = true).card =
          (if b then 1 else 0) + (Finset.univ.filter fun i ↦ u i = true).card ∧
        wordEval xhat phat (wordCons b h u) =
          (if b then xhat else phat) * wordEval xhat phat u := by
      rintro _ rfl
      refine ⟨?_, by simp [wordCons, wordEval_def, List.ofFn_succ]⟩
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]; simp [wordCons]
    exact this hk
  rw [wordSum, Finset.mul_sum]; symm
  refine Finset.sum_bij (s := wordFinset n' m') (t := (wordFinset n m).filter (· 0 = b))
    (fun u _ ↦ wordCons b hk u) (fun u hu ↦ Finset.mem_filter.mpr ⟨mem_wordFinset.mpr (by
      rw [(hce u).1, mem_wordFinset.mp hu]; omega), by simp [wordCons]⟩)
    (fun _ _ _ _ h ↦ funext fun j ↦ by simpa [wordCons] using congrFun h (Fin.cast hk j.succ))
    (fun w hw ↦ ?_) (fun u _ ↦ (hce u).2.symm)
  obtain ⟨hwm, hw0⟩ := Finset.mem_filter.mp hw
  let u : Fin (n' + m') → Bool := fun j ↦ w (Fin.cast hk j.succ)
  have hwc : wordCons b hk u = w := funext fun i ↦ by
    simp only [wordCons]; cases hi : Fin.cast hk.symm i using Fin.cases with
    | zero => rw [show i = 0 from Fin.ext (by simpa using congrArg Fin.val hi), hw0]; rfl
    | succ j => simp [u, show Fin.cast hk j.succ = i from
        Fin.ext (by simpa using (congrArg Fin.val hi).symm)]
  exact ⟨u, mem_wordFinset.mpr (by
    have hc := (hce u).1; rw [hwc, mem_wordFinset.mp hwm] at hc; omega), hwc⟩

private theorem wordSum_zero_left (xhat phat : A) (m : ℕ) : wordSum xhat phat 0 m = phat ^ m := by
  have hs : wordFinset 0 m = {fun _ ↦ false} := by
    ext w; simp [mem_wordFinset, Finset.filter_eq_empty_iff, funext_iff, Bool.not_eq_true]
  rw [wordSum, hs, Finset.sum_singleton, wordEval_def]; simp [List.ofFn_const, List.prod_replicate]

private theorem wordSum_zero_right (xhat phat : A) (n : ℕ) : wordSum xhat phat n 0 = xhat ^ n := by
  have hs : wordFinset n 0 = {fun _ ↦ true} := by
    ext w; simp only [mem_wordFinset, Finset.mem_singleton]
    refine ⟨fun hw ↦ funext fun i ↦ ?_, fun hw ↦ by simp [hw]⟩; by_contra hne
    have hlt := Finset.card_lt_card (s := Finset.univ.filter fun j ↦ w j = true)
      (t := Finset.univ) ⟨Finset.filter_subset _ _, fun hsub ↦
        hne (Finset.mem_filter.mp (hsub (Finset.mem_univ i))).2⟩
    rw [hw, Finset.card_fin] at hlt; omega
  rw [wordSum, hs, Finset.sum_singleton, wordEval_def]; simp [List.ofFn_const, List.prod_replicate]

private theorem wordSum_eq_choose_smul_mccoyLeft_of_commute {xhat phat z : A}
    (hzx : Commute z xhat) (hzp : Commute z phat) (hccr : xhat * phat - phat * xhat = z) :
    ∀ k n m : ℕ, n + m = k →
      wordSum xhat phat n m = ((n + m).choose n : ℕ) • mccoyLeft (R := R) xhat phat n m := by
  intro k; induction k with
  | zero => intro n m hnm; rcases n with _ | n <;> rcases m with _ | m <;>
      simp_all [wordSum_zero_left]
  | succ k ih =>
    intro n m hnm; rcases n with _ | n
    · rw [wordSum_zero_left, zero_add, Nat.choose_zero_right, one_smul, mccoyLeft_zero_left]
    · rcases m with _ | m
      · rw [wordSum_zero_right, add_zero, Nat.choose_self, one_smul, mccoyLeft_zero_right]
      · set L01 := mccoyLeft (R := R) xhat phat n (m + 1)
        set L10 := mccoyLeft (R := R) xhat phat (n + 1) m
        set L11 := mccoyLeft (R := R) xhat phat (n + 1) (m + 1)
        set L00 := mccoyLeft (R := R) xhat phat n m
        have ih1 := ih n (m + 1) (by omega); have ih2 := ih (n + 1) m (by omega)
        have hhead : wordSum xhat phat (n + 1) (m + 1) =
            xhat * wordSum xhat phat n (m + 1) + phat * wordSum xhat phat (n + 1) m := by
          have hu : (wordFinset (n + 1) (m + 1)).filter (· 0 = true) ∪
              (wordFinset (n + 1) (m + 1)).filter (· 0 = false) = wordFinset (n + 1) (m + 1) := by
            ext w; simp only [Finset.mem_union, Finset.mem_filter]; cases w 0 <;> simp
          rw [wordSum, ← hu, Finset.sum_union (Finset.disjoint_left.mpr fun w h1 h2 ↦ by
              have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; simp_all),
            wordSum_filter_head xhat phat true (n + 1) (m + 1) n (m + 1) rfl rfl,
            wordSum_filter_head xhat phat false (n + 1) (m + 1) (n + 1) m rfl rfl]; simp
        have hL2 : xhat * L01 + L01 * xhat = (2 : ℕ) • L11 := by
          dsimp only [L01, L11]
          rw [mccoyLeft_succ_left_aux, ← Nat.cast_smul_eq_nsmul R 2, smul_smul,
            ← map_natCast (algebraMap ℚ R), ← map_mul]; norm_num
        have hR2 : phat * L10 + L10 * phat = (2 : ℕ) • L11 := by
          dsimp only [L10, L11]
          rw [mccoyLeft_succ_right_of_commute hzx hzp hccr, ← Nat.cast_smul_eq_nsmul R 2,
            smul_smul, ← map_natCast (algebraMap ℚ R), ← map_mul]; norm_num
        have hcx := mccoyLeft_comm_x (R := R) hzx hzp hccr n (m + 1); rw [Nat.add_sub_cancel] at hcx
        have hsw : ∀ t, mccoyLeft (R := R) phat xhat m t = mccoyLeft (R := R) xhat phat t m :=
          fun t ↦ (mccoyLeft_swap xhat phat t m).symm.trans
            (mccoyLeft_eq_mccoyRight_of_commute hzx hzp hccr t m).symm
        have hcp : phat * L10 - L10 * phat = -((n + 1) • (z * L00)) := by
          have h1 := mccoyLeft_comm_x (R := R) hzp.neg_left hzx.neg_left (by rw [← hccr]; abel)
            m (n + 1); rwa [Nat.add_sub_cancel, hsw (n + 1), hsw n, neg_mul, smul_neg] at h1
        have h2a : ∀ {a b c d : A}, a + b = d → a - b = c → (2 : ℕ) • a = d + c :=
          fun h1 h2 ↦ by rw [two_smul, ← h1, ← h2]; abel
        have h2b : ∀ {a b c d : A}, a + b = d → a - b = -c → (2 : ℕ) • a + c = d :=
          fun {a b c d} h1 h2 ↦ by
            rw [two_smul, ← h1, show a + a + c = a + b + (a - b + c) by abel, h2, neg_add_cancel,
              add_zero]
        let c₁ := (n + 1 + m).choose n; let c₂ := (n + 1 + m).choose (n + 1)
        have hch : c₁ * (m + 1) = c₂ * (n + 1) := by
          have h := Nat.choose_succ_right_eq (n + 1 + m) n
          rw [show n + 1 + m - n = m + 1 by omega] at h; linarith
        have hpasc : c₁ + c₂ = (n + 1 + (m + 1)).choose (n + 1) := by
          simpa [c₁, c₂, Nat.succ_eq_add_one, add_assoc] using
            (Nat.choose_succ_succ (n + 1 + m) n).symm
        have h2L : (2 : ℕ) • wordSum xhat phat (n + 1) (m + 1) =
            ((n + 1 + (m + 1)).choose (n + 1) * 2 : ℕ) • L11 := by
          apply add_right_cancel (b := (c₁ * (m + 1)) • (z * L00))
          calc (2 : ℕ) • wordSum xhat phat (n + 1) (m + 1) + (c₁ * (m + 1)) • (z * L00)
              = c₁ • ((2 : ℕ) • (xhat * L01)) + c₂ • ((2 : ℕ) • (phat * L10) +
                  (n + 1) • (z * L00)) := by
                rw [hhead, ih1, ih2, show n + (m + 1) = n + 1 + m by omega, mul_smul_comm,
                  mul_smul_comm, nsmul_add, smul_comm (2 : ℕ) c₁, smul_comm (2 : ℕ) c₂, hch,
                  nsmul_add, ← mul_nsmul', ← mul_nsmul', ← mul_nsmul', add_assoc]
            _ = ((n + 1 + (m + 1)).choose (n + 1) * 2 : ℕ) • L11 +
                  (c₁ * (m + 1)) • (z * L00) := by
                rw [h2a hL2 hcx, h2b hR2 hcp, nsmul_add, ← mul_nsmul', ← mul_nsmul', ← mul_nsmul',
                  ← hpasc, add_mul, add_nsmul]; abel
        have h2inv := congrArg (fun y : A ↦ algebraMap ℚ R (2 : ℚ)⁻¹ • y) h2L
        rwa [← Nat.cast_smul_eq_nsmul R 2, ← Nat.cast_smul_eq_nsmul R (_ * 2), smul_smul, smul_smul,
          ← map_natCast (algebraMap ℚ R), ← map_natCast (algebraMap ℚ R), ← map_mul, ← map_mul,
          Nat.cast_mul, Nat.cast_ofNat, show (2 : ℚ)⁻¹ * 2 = 1 by norm_num,
          show (2 : ℚ)⁻¹ * (_ * (2 : ℚ)) = _ by ring, map_one, one_smul, map_natCast,
          Nat.cast_smul_eq_nsmul] at h2inv

/-- **McCoy's theorem (left form, central-commutator version)**: whenever `[x̂, p̂] = z` commutes
with `x̂` and `p̂`, `mccoyLeft x̂ p̂ n m = wordAvg x̂ p̂ n m`. -/
theorem mccoyLeft_eq_wordAvg_of_commute {xhat phat z : A} (hzx : Commute z xhat)
    (hzp : Commute z phat) (hccr : xhat * phat - phat * xhat = z) (n m : ℕ) :
    mccoyLeft (R := R) xhat phat n m = wordAvg (R := R) xhat phat n m := by
  rw [wordAvg_def, ← wordSum,
    wordSum_eq_choose_smul_mccoyLeft_of_commute (R := R) hzx hzp hccr (n + m) n m rfl,
    ← Nat.cast_smul_eq_nsmul R, smul_smul, ← map_natCast (algebraMap ℚ R), ← map_mul,
    inv_mul_cancel₀ (mod_cast (Nat.choose_pos (Nat.le_add_right n m)).ne'), map_one, one_smul]

/-- **McCoy's theorem (left form)**: under `[x̂, p̂] = c • 1`, `mccoyLeft = wordAvg`. -/
theorem mccoyLeft_eq_wordAvg (xhat phat : A) (c : R)
    (hccr : xhat * phat - phat * xhat = c • (1 : A)) (n m : ℕ) :
    mccoyLeft (R := R) xhat phat n m = wordAvg (R := R) xhat phat n m :=
  mccoyLeft_eq_wordAvg_of_commute (Algebra.commute_algebraMap_left c xhat)
    (Algebra.commute_algebraMap_left c phat) (by simpa only [Algebra.smul_def, mul_one] using hccr)
    n m

/-- **McCoy's theorem (right form)**: under `[x̂, p̂] = c • 1`, `mccoyRight = wordAvg`. -/
theorem mccoyRight_eq_wordAvg (xhat phat : A) (c : R)
    (hccr : xhat * phat - phat * xhat = c • (1 : A)) (n m : ℕ) :
    mccoyRight (R := R) xhat phat n m = wordAvg (R := R) xhat phat n m :=
  (mccoyLeft_eq_mccoyRight xhat phat c hccr n m).symm.trans
    (mccoyLeft_eq_wordAvg xhat phat c hccr n m)

/-- Concrete `x p²` example: `wordAvg x̂ p̂ 1 2 = (x̂ p̂² + p̂ x̂ p̂ + p̂² x̂) / 3`. -/
theorem wordAvg_one_two (xhat phat : A) : wordAvg (R := R) xhat phat 1 2 =
    algebraMap ℚ R (3 : ℚ)⁻¹ • (xhat * phat ^ 2 + phat * xhat * phat + phat ^ 2 * xhat) := by
  have hwf : wordFinset 1 2 =
      {![true, false, false], ![false, true, false], ![false, false, true]} := by decide
  rw [wordAvg_def, hwf, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]; simp [wordEval_def, List.ofFn_succ, sq, mul_assoc, add_assoc]

/-- Under `[x̂, p̂] = c • 1`, `mccoyLeft x̂ p̂ 1 2` equals `(x̂ p̂² + p̂² x̂) / 2` and
`(x̂ p̂² + p̂ x̂ p̂ + p̂² x̂) / 3`. -/
theorem mccoyLeft_one_two (xhat phat : A) (c : R) (hccr : xhat * phat - phat * xhat = c • (1 : A)) :
    mccoyLeft (R := R) xhat phat 1 2 =
        algebraMap ℚ R (2 : ℚ)⁻¹ • (xhat * phat ^ 2 + phat ^ 2 * xhat) ∧
      mccoyLeft (R := R) xhat phat 1 2 =
        algebraMap ℚ R (3 : ℚ)⁻¹ • (xhat * phat ^ 2 + phat * xhat * phat + phat ^ 2 * xhat) :=
  ⟨by rw [mccoyLeft_def, Fin.sum_univ_two]; simp [add_comm],
    (mccoyLeft_eq_wordAvg xhat phat c hccr 1 2).trans (wordAvg_one_two xhat phat)⟩
end AbstractMcCoy

section WeylAlgebraInstance
/-- Position operator `x̂ = MvPolynomial.weylMulX ℂ 0` in `MvPolynomial.weylAlgebra ℂ (Fin 1)`. -/
noncomputable def weylX : MvPolynomial.weylAlgebra ℂ (Fin 1) :=
  ⟨MvPolynomial.weylMulX ℂ 0, MvPolynomial.weylMulX_mem_weylAlgebra ℂ 0⟩
theorem weylX_def :
    (weylX : Module.End ℂ (MvPolynomial (Fin 1) ℂ)) = MvPolynomial.weylMulX ℂ 0 := by rfl
/-- Momentum operator `p̂ = (-i ħ) ∂_x` in `MvPolynomial.weylAlgebra ℂ (Fin 1)`. -/
noncomputable def weylP (ħ : ℂ) : MvPolynomial.weylAlgebra ℂ (Fin 1) :=
  ⟨(-Complex.I * ħ) • MvPolynomial.weylPderiv ℂ 0,
    Subalgebra.smul_mem _ (MvPolynomial.weylPderiv_mem_weylAlgebra ℂ 0) _⟩
theorem weylP_def (ħ : ℂ) : (weylP ħ : Module.End ℂ (MvPolynomial (Fin 1) ℂ)) =
    (-Complex.I * ħ) • MvPolynomial.weylPderiv ℂ 0 := by rfl

/-- Canonical commutation relation `\eqref{xp.ccr}`: `[x̂, p̂] = (i ħ) • 1`. -/
theorem weylX_comm_weylP (ħ : ℂ) : weylX * weylP ħ - weylP ħ * weylX =
    (Complex.I * ħ) • (1 : MvPolynomial.weylAlgebra ℂ (Fin 1)) := by
  apply Subtype.ext; refine LinearMap.ext fun p ↦ ?_
  have hc : MvPolynomial.weylPderiv ℂ 0 (MvPolynomial.weylMulX ℂ 0 p) =
      MvPolynomial.weylMulX ℂ 0 (MvPolynomial.weylPderiv ℂ 0 p) + p :=
    congrArg (fun f : Module.End ℂ (MvPolynomial (Fin 1) ℂ) ↦ f p)
      (MvPolynomial.weylPderiv_mul_weylMulX_self ℂ 0)
  change MvPolynomial.weylMulX ℂ 0 ((-Complex.I * ħ) • MvPolynomial.weylPderiv ℂ 0 p) -
      (-Complex.I * ħ) • MvPolynomial.weylPderiv ℂ 0 (MvPolynomial.weylMulX ℂ 0 p) =
    (Complex.I * ħ) • p
  rw [map_smul, hc, smul_add, sub_add_eq_sub_sub, sub_self, zero_sub, ← neg_smul]; congr 1; ring

/-- McCoy's theorem instantiated on `MvPolynomial.weylAlgebra ℂ (Fin 1)`. -/
theorem weyl_mccoy_eq_wordAvg (ħ : ℂ) (n m : ℕ) :
    mccoyLeft (R := ℂ) weylX (weylP ħ) n m = wordAvg (R := ℂ) weylX (weylP ħ) n m ∧
      mccoyRight (R := ℂ) weylX (weylP ħ) n m = wordAvg (R := ℂ) weylX (weylP ħ) n m :=
  ⟨mccoyLeft_eq_wordAvg weylX (weylP ħ) (Complex.I * ħ) (weylX_comm_weylP ħ) n m,
    mccoyRight_eq_wordAvg weylX (weylP ħ) (Complex.I * ħ) (weylX_comm_weylP ħ) n m⟩
end WeylAlgebraInstance
end WeylAndMcCoy

/-! ### 2. Moyal Star Product -/

section MoyalStarProduct
open MvPolynomial FormalStarSeries

/-- Antisymmetric Moyal bidifferential tensor `(i/2) [[0, 1], [-1, 0]]` on `(x, p)`. -/
noncomputable def moyalTensor : Matrix (Fin 2) (Fin 2) ℂ :=
  (Complex.I / 2) • Matrix.of ![![0, 1], ![-1, 0]]
theorem moyalTensor_def :
    moyalTensor = (Complex.I / 2) • Matrix.of ![![0, 1], ![-1, 0]] := by rfl
@[simp, grind =] theorem moyalTensor_apply (i j : Fin 2) :
    moyalTensor i j = (Complex.I / 2) * Matrix.of ![![0, 1], ![-1, 0]] i j := by rfl
/-- Antisymmetry `moyalTensorᵀ = -moyalTensor`. -/
theorem moyalTensor_transpose : moyalTensorᵀ = -moyalTensor := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [moyalTensor_apply]

/-- Moyal star-product cochains on `MvPolynomial (Fin 2) ℂ` (`0 ↦ x`, `1 ↦ p`). -/
noncomputable def moyalStarCoeffs :
    ℕ → MvPolynomial (Fin 2) ℂ →ₗ[ℂ] MvPolynomial (Fin 2) ℂ →ₗ[ℂ] MvPolynomial (Fin 2) ℂ :=
  LinearMap.multivarExpStarCoeffs (pderiv (R := ℂ) (σ := Fin 2)) moyalTensor
theorem moyalStarCoeffs_def : moyalStarCoeffs =
    LinearMap.multivarExpStarCoeffs (pderiv (R := ℂ) (σ := Fin 2)) moyalTensor := by rfl
instance instFactIsStarProductCoeffsMoyal : Fact (LinearMap.IsStarProductCoeffs moyalStarCoeffs) :=
  ⟨LinearMap.isStarProductCoeffs_multivarExpStarCoeffs _ pderiv_comm moyalTensor⟩
/-- Formal Moyal star-product algebra `FormalStarSeries moyalStarCoeffs`. -/
abbrev MoyalStarSeries : Type := FormalStarSeries moyalStarCoeffs

/-- Identification of `moyalStarCoeffs` with `LinearMap.expBidiffCoeffs` at `(i/2, -i/2)`. -/
theorem moyalStarCoeffs_eq_expBidiffCoeffs :
    moyalStarCoeffs = LinearMap.expBidiffCoeffs (pderiv (R := ℂ) (0 : Fin 2))
        (pderiv 1) (Complex.I / 2) (-Complex.I / 2) := by
  rw [moyalStarCoeffs_def, ← LinearMap.multivarExpStarCoeffs_finTwo (pderiv (0 : Fin 2))
    (pderiv 1) (pderiv_comm 0 1) (Complex.I / 2) (-Complex.I / 2)]
  congr 1; · ext i; fin_cases i <;> rfl
  · ext i j; fin_cases i <;> fin_cases j <;> simp [moyalTensor_apply]; ring

/-- Classical phase-space Poisson bracket `{f, g} = ∂_x f ∂_p g - ∂_p f ∂_x g`. -/
noncomputable def moyalPoissonBracket :
    MvPolynomial (Fin 2) ℂ →ₗ[ℂ] MvPolynomial (Fin 2) ℂ →ₗ[ℂ] MvPolynomial (Fin 2) ℂ :=
  (-Complex.I) • starPoissonBracket moyalStarCoeffs
theorem moyalPoissonBracket_def :
    moyalPoissonBracket = (-Complex.I) • starPoissonBracket moyalStarCoeffs := by rfl
@[simp, grind =] theorem moyalPoissonBracket_apply (f g : MvPolynomial (Fin 2) ℂ) :
    moyalPoissonBracket f g = pderiv 0 f * pderiv 1 g - pderiv 1 f * pderiv 0 g := by
  rw [moyalPoissonBracket_def, LinearMap.smul_apply, LinearMap.smul_apply, moyalStarCoeffs_def,
    starPoissonBracket_multivarExpStarCoeffs, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  have h01 : moyalTensor 0 1 - moyalTensor 1 0 = Complex.I := by simp [moyalTensor_apply]
  have h10 : moyalTensor 1 0 - moyalTensor 0 1 = -Complex.I := by simp [moyalTensor_apply]; ring
  simp only [sub_self, zero_smul, zero_add, add_zero, h01, h10, Fin.isValue]
  rw [smul_add, smul_smul, smul_smul, show (-Complex.I) * Complex.I = (1 : ℂ) by simp [neg_mul],
    show (-Complex.I) * (-Complex.I) = (-1 : ℂ) by simp [neg_mul], one_smul, neg_one_smul,
    ← sub_eq_add_neg]

/-- `moyalPoissonBracket` is an algebraic Poisson bracket on `MvPolynomial (Fin 2) ℂ`. -/
theorem isPoissonBracket_moyalPoissonBracket : moyalPoissonBracket.IsPoissonBracket :=
  isPoissonBracket_smul (isPoissonBracket_starPoissonBracket (c := moyalStarCoeffs)) (-Complex.I)
/-- Canonical Poisson bracket relations `\eqref{xp.pb}`: `{x, p} = 1`, `{x, x} = {p, p} = 0`. -/
theorem moyalPoissonBracket_X : moyalPoissonBracket (X 0) (X 1) = 1 ∧
    moyalPoissonBracket (X 0) (X 0) = 0 ∧ moyalPoissonBracket (X 1) (X 1) = 0 := by simp

private theorem coeff_constLinear_mul_constLinear {R P : Type*} [CommRing R] [CommRing P]
    [Algebra R P] {c : ℕ → P →ₗ[R] P →ₗ[R] P}
    (n : ℕ) (a b : P) : (constLinear c a * constLinear c b).coeff n = c n a b := by
  rw [FormalStarSeries.coeff_mul, Finset.sum_eq_single (n, 0)]; · simp [coeff_constLinear]
  · rintro ⟨i1, i2⟩ hi hne; rw [Finset.mem_antidiagonal] at hi
    refine Finset.sum_eq_zero fun ⟨j1, j2⟩ hj ↦ ?_; rw [Finset.mem_antidiagonal] at hj
    rcases j1 with _ | j1 <;> rcases j2 with _ | j2
    · exact (hne (Prod.ext (by omega) (by omega))).elim
    all_goals simp [coeff_constLinear]
  · exact fun hnot ↦ (hnot (Finset.mem_antidiagonal.mpr (add_zero n))).elim

private theorem iterDeriv_pderiv_X_of_two_le {ι : Type*} : ∀ {k : ℕ}, 2 ≤ k → ∀ (I : Fin k → ι)
    (i : ι), LinearMap.iterDeriv (pderiv (R := ℂ) (σ := ι)) I (X i) = 0
  | 0, hk, _, _ | 1, hk, _, _ => by omega
  | 2, _, I, i => by
    classical
    rw [LinearMap.iterDeriv_succ_apply, LinearMap.iterDeriv_one_apply, pderiv_X]
    by_cases h : i = I 1 <;> simp [h]
  | k + 3, _, I, i => by
    rw [LinearMap.iterDeriv_succ_apply, iterDeriv_pderiv_X_of_two_le (by omega), map_zero]

/-- Moyal star commutator `[x, p]_⋆ = i ħ 1` in `MoyalStarSeries`. -/
theorem moyal_commutator_X :
    constLinear moyalStarCoeffs (X 0) * constLinear moyalStarCoeffs (X 1) -
      constLinear moyalStarCoeffs (X 1) * constLinear moyalStarCoeffs (X 0) =
      Complex.I • formalParam moyalStarCoeffs := by
  refine ext_coeff fun n ↦ ?_; rw [FormalStarSeries.coeff_sub, coeff_constLinear_mul_constLinear,
    coeff_constLinear_mul_constLinear, FormalStarSeries.coeff_smul, coeff_formalParam,
    moyalStarCoeffs_def]
  rcases n with _ | _ | n; · simp [mul_comm]
  · rw [show (0 + 1 : ℕ) = 1 from rfl, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    simp only [LinearMap.multivarExpStarCoeffs_one_apply_apply, moyalTensor_apply, Algebra.smul_def,
      MvPolynomial.algebraMap_eq]
    rw [Fin.sum_univ_two, Fin.sum_univ_two]; norm_num [pderiv_X_of_ne]
    rw [← map_add C]; congr 1; ring
  · rw [show n + 1 + 1 = n + 2 from rfl, ite_eq_right_iff.mpr (by omega), smul_zero]
    have h0 : ∀ a b : Fin 2, LinearMap.multivarExpStarCoeffs (pderiv (R := ℂ) (σ := Fin 2))
        moyalTensor (n + 2) (X a) (X b) = 0 := fun a b ↦ by
      rw [LinearMap.multivarExpStarCoeffs_apply_apply]
      exact smul_eq_zero_of_right _ (Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        rw [iterDeriv_pderiv_X_of_two_le (by omega), zero_mul, smul_zero])
    rw [h0 0 1, h0 1 0, sub_self]

private theorem moyal_X_anticomm_half (i : Fin 2) (f : MvPolynomial (Fin 2) ℂ) :
    (2 : ℂ)⁻¹ • (constLinear moyalStarCoeffs (X i) * constLinear moyalStarCoeffs f +
      constLinear moyalStarCoeffs f * constLinear moyalStarCoeffs (X i)) =
      constLinear moyalStarCoeffs (X i * f) := by
  refine ext_coeff fun n ↦ ?_
  rw [FormalStarSeries.coeff_smul, FormalStarSeries.coeff_add, coeff_constLinear_mul_constLinear,
    coeff_constLinear_mul_constLinear, coeff_constLinear, moyalStarCoeffs_def]
  rcases n with _ | _ | n
  · simp only [LinearMap.multivarExpStarCoeffs_zero, LinearMap.mul_apply', ↓reduceIte,
      mul_comm f (X i), ← two_smul ℂ, smul_smul]; norm_num
  · rw [show (0 + 1 : ℕ) = 1 from rfl, ite_eq_right_iff.mpr (fun h ↦ (Nat.one_ne_zero h).elim),
      LinearMap.multivarExpStarCoeffs_one_apply_apply,
      LinearMap.multivarExpStarCoeffs_one_apply_apply, Finset.sum_comm (s := Finset.univ)
        (t := Finset.univ) (f := fun a b ↦ moyalTensor a b • (pderiv a f * pderiv b (X i))),
      ← Finset.sum_add_distrib, Finset.sum_eq_zero fun a _ ↦ by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun b _ ↦ by
          have htr : moyalTensor b a = -moyalTensor a b := by
            simpa using congrFun (congrFun moyalTensor_transpose a) b
          rw [htr, mul_comm (pderiv b f), neg_smul, add_neg_cancel], smul_zero]
  · rw [show n + 1 + 1 = n + 2 from rfl, ite_eq_right_iff.mpr (by omega),
      LinearMap.multivarExpStarCoeffs_apply_apply, LinearMap.multivarExpStarCoeffs_apply_apply,
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        rw [iterDeriv_pderiv_X_of_two_le (by omega), zero_mul, smul_zero],
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        rw [iterDeriv_pderiv_X_of_two_le (by omega), mul_zero, smul_zero], smul_zero, add_zero,
      smul_zero]

/-- Symmetric-ordering McCoy identity in `MoyalStarSeries`: Weyl quantization of `x^n p^m`
equals `mccoyLeft`, `mccoyRight`, and `wordAvg` of `x⋆` and `p⋆`. -/
theorem constLinear_moyal_X_pow_mul_eq_mccoy (n m : ℕ) :
    let xstar := constLinear moyalStarCoeffs (X 0); let pstar := constLinear moyalStarCoeffs (X 1)
    constLinear moyalStarCoeffs (X 0 ^ n * X 1 ^ m) = mccoyLeft (R := ℂ) xstar pstar n m ∧
      constLinear moyalStarCoeffs (X 0 ^ n * X 1 ^ m) = mccoyRight (R := ℂ) xstar pstar n m ∧
      constLinear moyalStarCoeffs (X 0 ^ n * X 1 ^ m) = wordAvg (R := ℂ) xstar pstar n m := by
  intro xstar pstar
  have hz : Commute (Complex.I • formalParam moyalStarCoeffs) xstar :=
    Commute.smul_left (formalParam_mul_comm xstar) Complex.I
  have hzp : Commute (Complex.I • formalParam moyalStarCoeffs) pstar :=
    Commute.smul_left (formalParam_mul_comm pstar) Complex.I
  have hleft : constLinear moyalStarCoeffs (X 0 ^ n * X 1 ^ m) =
      mccoyLeft (R := ℂ) xstar pstar n m := by
    induction n generalizing m with
    | zero =>
      rw [pow_zero, one_mul, mccoyLeft_zero_left]; induction m with
      | zero => exact ext_coeff fun k ↦ by rcases k with _ | k <;> simp [coeff_constLinear]
      | succ m ihm =>
        have hp : pstar ^ (m + 1) = (2 : ℂ)⁻¹ • (pstar * pstar ^ m + pstar ^ m * pstar) := by
          rw [← pow_succ', ← pow_succ pstar m, ← two_smul ℂ, smul_smul]; norm_num
        rw [hp, ← ihm, moyal_X_anticomm_half 1 (X 1 ^ m), ← pow_succ']
    | succ n ihn =>
      rw [mccoyLeft_succ_left_aux, ← ihn m, show algebraMap ℚ ℂ (2 : ℚ)⁻¹ = (2 : ℂ)⁻¹ by norm_num,
        moyal_X_anticomm_half 0 (X 0 ^ n * X 1 ^ m), ← mul_assoc, ← pow_succ']
  exact ⟨hleft, hleft.trans (mccoyLeft_eq_mccoyRight_of_commute hz hzp moyal_commutator_X n m),
    hleft.trans (mccoyLeft_eq_wordAvg_of_commute hz hzp moyal_commutator_X n m)⟩

/-- All odd `ħ`-powers vanish in the Moyal deformed Poisson bracket `\eqref{spb.moyal}`. -/
theorem coeff_odd_deformedPoissonBracket_moyal (k : ℕ) (f g : MvPolynomial (Fin 2) ℂ) :
    (deformedPoissonBracket moyalStarCoeffs (-Complex.I)
        (constLinear moyalStarCoeffs f) (constLinear moyalStarCoeffs g)).coeff (2 * k + 1) = 0 := by
  rw [← coeff_succ_formalParam_mul (2 * k + 1), formalParam_mul_deformedPoissonBracket,
    FormalStarSeries.coeff_smul, FormalStarSeries.coeff_sub, coeff_constLinear_mul_constLinear,
    coeff_constLinear_mul_constLinear, moyalStarCoeffs_def, show 2 * k + 1 + 1 =
      2 * (k + 1) by omega,
    LinearMap.multivarExpStarCoeffs_skew_even _ moyalTensor_transpose (k + 1) f g, smul_zero]

/-- Explicit even-power expansion `\eqref{spb.moyal}` of the Moyal deformed Poisson bracket. -/
theorem coeff_even_deformedPoissonBracket_moyal (k : ℕ) (f g : MvPolynomial (Fin 2) ℂ) :
    (deformedPoissonBracket moyalStarCoeffs (-Complex.I)
        (constLinear moyalStarCoeffs f) (constLinear moyalStarCoeffs g)).coeff (2 * k) =
      ((Complex.I / 2) ^ (2 * k) * algebraMap ℚ ℂ ((2 * k + 1)! : ℚ)⁻¹) •
        ∑ ij ∈ Finset.antidiagonal (2 * k + 1),
          (((2 * k + 1).choose ij.1 : ℂ) * (-1 : ℂ) ^ ij.2) •
            ((pderiv (R := ℂ) (0 : Fin 2))^[ij.1] ((pderiv (R := ℂ) (1 : Fin 2))^[ij.2] f) *
              (pderiv (R := ℂ) (1 : Fin 2))^[ij.1] ((pderiv (R := ℂ) (0 : Fin 2))^[ij.2] g)) := by
  rw [← coeff_succ_formalParam_mul (2 * k), formalParam_mul_deformedPoissonBracket,
    FormalStarSeries.coeff_smul, FormalStarSeries.coeff_sub, coeff_constLinear_mul_constLinear,
    coeff_constLinear_mul_constLinear, moyalStarCoeffs_def,
    LinearMap.multivarExpStarCoeffs_skew_odd _ moyalTensor_transpose k f g, ← moyalStarCoeffs_def,
    moyalStarCoeffs_eq_expBidiffCoeffs, LinearMap.expBidiffCoeffs_apply_apply, Finset.smul_sum,
    Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_; rw [Finset.mem_antidiagonal] at hij
  simp only [smul_smul]; congr 1
  have hfac : ((ij.1 ! * ij.2 ! : ℕ) : ℚ)⁻¹ =
      ((2 * k + 1).choose ij.1 : ℚ) * ((2 * k + 1)! : ℚ)⁻¹ := by
    have hch := Nat.choose_mul_factorial_mul_factorial (show ij.1 ≤ 2 * k + 1 by omega)
    rw [show 2 * k + 1 - ij.1 = ij.2 by omega] at hch
    have hq : (((2 * k + 1).choose ij.1 : ℚ) * (ij.1 ! * ij.2 ! : ℕ)) = ((2 * k + 1)! : ℚ) := by
      exact_mod_cast (by simpa [mul_assoc] using hch)
    have h1 : ((ij.1 ! * ij.2 ! : ℕ) : ℚ) ≠ 0 := by positivity
    have h2 : ((2 * k + 1)! : ℚ) ≠ 0 := by positivity
    field_simp at hq ⊢; linarith
  have hpow : (Complex.I / 2) ^ ij.1 * (-Complex.I / 2) ^ ij.2 =
      (-1 : ℂ) ^ ij.2 * ((Complex.I / 2) * (Complex.I / 2) ^ (2 * k)) := by
    rw [show -Complex.I / 2 = (-1 : ℂ) * (Complex.I / 2) by ring, mul_pow, ← mul_assoc,
      mul_comm ((Complex.I / 2) ^ ij.1), mul_assoc, ← pow_add, hij, pow_succ']
  rw [hfac, map_mul, map_natCast, mul_assoc (_ * _), hpow,
    show -Complex.I * (2 * (((2 * k + 1).choose ij.1 : ℂ) * algebraMap ℚ ℂ ((2 * k + 1)! : ℚ)⁻¹ *
        ((-1 : ℂ) ^ ij.2 * (Complex.I / 2 * (Complex.I / 2) ^ (2 * k))))) =
      (-(Complex.I ^ 2)) * ((Complex.I / 2) ^ (2 * k) * algebraMap ℚ ℂ ((2 * k + 1)! : ℚ)⁻¹ *
        (((2 * k + 1).choose ij.1 : ℂ) * (-1 : ℂ) ^ ij.2)) by ring, Complex.I_sq, neg_neg, one_mul]

/-- Exact Moyal deformed bracket `{x, p}^⋆ = 1` in `MoyalStarSeries`. -/
theorem deformedPoissonBracket_moyal_X :
    deformedPoissonBracket moyalStarCoeffs (-Complex.I)
        (constLinear moyalStarCoeffs (X 0)) (constLinear moyalStarCoeffs (X 1)) = 1 := by
  refine ext_coeff fun n ↦ ?_
  rw [← coeff_succ_formalParam_mul n, formalParam_mul_deformedPoissonBracket,
    FormalStarSeries.coeff_smul, moyal_commutator_X, FormalStarSeries.coeff_smul,
    coeff_formalParam, FormalStarSeries.coeff_one]
  rcases n with _ | n <;> simp [smul_smul, neg_mul]
end MoyalStarProduct

/-! ### 3. Oscillator Coordinates `(a, ā)` and Wick Normal Ordering -/

section OscillatorAndWick
open MvPolynomial

section OscillatorCoordinates
/-- Canonical phase-space Poisson bracket `∂_0 f ∂_1 g - ∂_1 f ∂_0 g` over `K`. -/
noncomputable def canonicalPB (K : Type*) [CommRing K] :
    MvPolynomial (Fin 2) K →ₗ[K] MvPolynomial (Fin 2) K →ₗ[K] MvPolynomial (Fin 2) K :=
  LinearMap.mk₂ K (fun f g ↦ pderiv 0 f * pderiv 1 g - pderiv 1 f * pderiv 0 g)
    (fun _ _ _ ↦ by simp only [map_add, add_mul]; ring)
    (fun _ _ _ ↦ by simp only [Derivation.map_smul, smul_mul_assoc, smul_sub])
    (fun _ _ _ ↦ by simp only [map_add, mul_add]; ring)
    (fun _ _ _ ↦ by simp only [Derivation.map_smul, mul_smul_comm, smul_sub])
theorem canonicalPB_def (K : Type*) [CommRing K] (f g : MvPolynomial (Fin 2) K) :
    canonicalPB K f g = pderiv 0 f * pderiv 1 g - pderiv 1 f * pderiv 0 g := by rfl
@[simp, grind =] theorem canonicalPB_apply (K : Type*) [CommRing K] (f g : MvPolynomial (Fin 2) K) :
    canonicalPB K f g = pderiv 0 f * pderiv 1 g - pderiv 1 f * pderiv 0 g := by rfl
/-- Over `ℂ`, `canonicalPB ℂ = moyalPoissonBracket`. -/
theorem canonicalPB_complex_eq_moyal : canonicalPB ℂ = moyalPoissonBracket := by ext f g; simp

variable {K : Type*} [Field K] [Algebra ℂ K]

private theorem field_char_info {m ω s : K} (hm : m ≠ 0) (hω : ω ≠ 0) (hs : s ^ 2 = m * ω) :
    (algebraMap ℂ K (Real.sqrt 2 : ℂ)) ^ 2 = 2 ∧ (algebraMap ℂ K (Real.sqrt 2 : ℂ)) ≠ 0 ∧
      (2 : K) ≠ 0 ∧ s ≠ 0 ∧ (algebraMap ℂ K (Real.sqrt 2 : ℂ) * s) ^ 2 = 2 * m * ω ∧
      (algebraMap ℂ K (Real.sqrt 2 : ℂ) * s) ≠ 0 ∧ (algebraMap ℂ K Complex.I) ^ 2 = -1 := by
  have hr2sq : (algebraMap ℂ K (Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
    rw [← map_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat,
      map_ofNat]
  have h2 : (2 : K) ≠ 0 := by
    simpa [map_ofNat] using (algebraMap ℂ K).injective.ne (by norm_num : (2 : ℂ) ≠ 0)
  have hr2 : (algebraMap ℂ K (Real.sqrt 2 : ℂ)) ≠ 0 :=
    fun h ↦ h2 (by rw [← hr2sq, h, zero_pow (by decide)])
  exact ⟨hr2sq, hr2, h2, fun h ↦ mul_ne_zero hm hω (by rw [← hs, h, zero_pow (by decide)]),
    by rw [mul_pow, hr2sq, hs]; ring,
    mul_ne_zero hr2 (fun h ↦ mul_ne_zero hm hω (by rw [← hs, h, zero_pow (by decide)])),
    by rw [← map_pow, Complex.I_sq, map_neg, map_one]⟩

/-- Lowering coordinate `a = (m ω x + i p) / √(2 m ω)` in `(x, p)` coordinates. -/
noncomputable def oscA (m ω s : K) : MvPolynomial (Fin 2) K :=
  C (algebraMap ℂ K (Real.sqrt 2 : ℂ) * s)⁻¹ *
    (C (m * ω) * X 0 + C (algebraMap ℂ K Complex.I) * X 1)
theorem oscA_def (m ω s : K) : oscA m ω s = C (algebraMap ℂ K (Real.sqrt 2 : ℂ) * s)⁻¹ *
    (C (m * ω) * X 0 + C (algebraMap ℂ K Complex.I) * X 1) := by rfl
/-- Raising coordinate `ā = (m ω x - i p) / √(2 m ω)` in `(x, p)` coordinates. -/
noncomputable def oscABar (m ω s : K) : MvPolynomial (Fin 2) K :=
  C (algebraMap ℂ K (Real.sqrt 2 : ℂ) * s)⁻¹ *
    (C (m * ω) * X 0 - C (algebraMap ℂ K Complex.I) * X 1)
theorem oscABar_def (m ω s : K) : oscABar m ω s = C (algebraMap ℂ K (Real.sqrt 2 : ℂ) * s)⁻¹ *
    (C (m * ω) * X 0 - C (algebraMap ℂ K Complex.I) * X 1) := by rfl
/-- Position coordinate `x = (a + ā) / √(2 m ω)` in `(a, ā)` coordinates. -/
noncomputable def oscX (s : K) : MvPolynomial (Fin 2) K :=
  C (algebraMap ℂ K (Real.sqrt 2 : ℂ) * s)⁻¹ * (X 0 + X 1)
theorem oscX_def (s : K) :
    oscX s = C (algebraMap ℂ K (Real.sqrt 2 : ℂ) * s)⁻¹ * (X 0 + X 1) := by rfl
/-- Momentum coordinate `p = -i √(m ω / 2) (a - ā)` in `(a, ā)` coordinates. -/
noncomputable def oscP (s : K) : MvPolynomial (Fin 2) K :=
  C (-algebraMap ℂ K Complex.I * s * (algebraMap ℂ K (Real.sqrt 2 : ℂ))⁻¹) * (X 0 - X 1)
theorem oscP_def (s : K) : oscP s =
    C (-algebraMap ℂ K Complex.I * s * (algebraMap ℂ K (Real.sqrt 2 : ℂ))⁻¹) * (X 0 - X 1) := by rfl

/-- `K`-algebra isomorphism `\eqref{ab-xp}` converting `(x, p)`-polynomials into
`(a, ā)`-polynomials. -/
noncomputable def evalXPInOscillator (m ω s : K) (hm : m ≠ 0) (hω : ω ≠ 0) (hs : s ^ 2 = m * ω) :
    MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K where
  toFun := aeval ![oscX s, oscP s]
  invFun := aeval ![oscA m ω s, oscABar m ω s]
  left_inv f := by
    obtain ⟨hr2sq, _, _, _, hσ2, hσ0, hi2⟩ := field_char_info hm hω hs
    set r2 := algebraMap ℂ K (Real.sqrt 2 : ℂ); set ci := algebraMap ℂ K Complex.I
    change (aeval ![oscA m ω s, oscABar m ω s]).comp (aeval ![oscX s, oscP s]) f = AlgHom.id K _ f
    congr 1; refine MvPolynomial.algHom_ext fun i ↦ ?_; fin_cases i
    · change (aeval ![oscA m ω s, oscABar m ω s]).comp (aeval ![oscX s, oscP s]) (X 0) =
        AlgHom.id K _ (X 0)
      have hc : (r2 * s)⁻¹ * (2 * m * ω * (r2 * s)⁻¹) = 1 := by
        rw [show (r2 * s)⁻¹ * (2 * m * ω * (r2 * s)⁻¹) = (2 * m * ω) / (r2 * s) ^ 2 by ring,
          hσ2, div_self (by rw [← hσ2]; exact pow_ne_zero 2 hσ0)]
      rw [show (aeval ![oscA m ω s, oscABar m ω s]).comp (aeval ![oscX s, oscP s]) (X 0) =
          C ((r2 * s)⁻¹ * (2 * m * ω * (r2 * s)⁻¹)) * X 0 by
        simp only [AlgHom.comp_apply, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, oscX_def,
          oscA_def, oscABar_def, map_mul, map_add, aeval_C, MvPolynomial.algebraMap_eq,
          map_ofNat]; ring, hc, map_one, one_mul, AlgHom.id_apply]
    · change (aeval ![oscA m ω s, oscABar m ω s]).comp (aeval ![oscX s, oscP s]) (X 1) =
        AlgHom.id K _ (X 1)
      have hc : (-ci * s * r2⁻¹) * (2 * ci * (r2 * s)⁻¹) = 1 := by
        calc _ = -(ci ^ 2) * 2 * (s * r2⁻¹ * (r2 * s)⁻¹) := by ring
          _ = 2 * (s * r2⁻¹ * (r2 * s)⁻¹) := by rw [hi2]; ring
          _ = 1 := by field_simp; exact hr2sq.symm
      rw [show (aeval ![oscA m ω s, oscABar m ω s]).comp (aeval ![oscX s, oscP s]) (X 1) =
          C ((-ci * s * r2⁻¹) * (2 * ci * (r2 * s)⁻¹)) * X 1 by
        simp only [AlgHom.comp_apply, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, oscP_def,
          oscA_def, oscABar_def, map_mul, map_sub, aeval_C, MvPolynomial.algebraMap_eq,
          map_ofNat]; ring, hc, map_one, one_mul, AlgHom.id_apply]
  right_inv f := by
    obtain ⟨hr2sq, _, _, _, _, _, hi2⟩ := field_char_info hm hω hs
    change (aeval ![oscX s, oscP s]).comp (aeval ![oscA m ω s, oscABar m ω s]) f = AlgHom.id K _ f
    congr 1; refine MvPolynomial.algHom_ext fun i ↦ ?_; set r2 := algebraMap ℂ K (Real.sqrt 2 : ℂ)
    have hc1 : (r2 * s)⁻¹ * (m * ω * (r2 * s)⁻¹ + s * r2⁻¹) = 1 := by
      field_simp; rw [hr2sq, hs]; ring
    have hc2 : (r2 * s)⁻¹ * (m * ω * (r2 * s)⁻¹ - s * r2⁻¹) = 0 := by field_simp; rw [hs]; ring
    have hCi : (C (algebraMap ℂ K Complex.I) : MvPolynomial (Fin 2) K) ^ 2 = -1 := by
      rw [← C_pow, hi2, map_neg, map_one]
    fin_cases i
    · change (aeval ![oscX s, oscP s]).comp (aeval ![oscA m ω s, oscABar m ω s]) (X 0) =
        AlgHom.id K _ (X 0)
      rw [show (aeval ![oscX s, oscP s]).comp (aeval ![oscA m ω s, oscABar m ω s]) (X 0) =
          C ((r2 * s)⁻¹ * (m * ω * (r2 * s)⁻¹ + s * r2⁻¹)) * X 0 +
            C ((r2 * s)⁻¹ * (m * ω * (r2 * s)⁻¹ - s * r2⁻¹)) * X 1 by
        simp only [AlgHom.comp_apply, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, oscA_def,
          oscX_def, oscP_def, map_mul, map_add, map_sub, map_neg, aeval_C, r2,
          MvPolynomial.algebraMap_eq]; ring_nf; rw [hCi]; ring, hc1, hc2]; simp
    · change (aeval ![oscX s, oscP s]).comp (aeval ![oscA m ω s, oscABar m ω s]) (X 1) =
        AlgHom.id K _ (X 1)
      rw [show (aeval ![oscX s, oscP s]).comp (aeval ![oscA m ω s, oscABar m ω s]) (X 1) =
          C ((r2 * s)⁻¹ * (m * ω * (r2 * s)⁻¹ - s * r2⁻¹)) * X 0 +
            C ((r2 * s)⁻¹ * (m * ω * (r2 * s)⁻¹ + s * r2⁻¹)) * X 1 by
        simp only [AlgHom.comp_apply, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
          oscABar_def, oscX_def, oscP_def, map_mul, map_add, map_sub, map_neg, aeval_C, r2,
          MvPolynomial.algebraMap_eq]; ring_nf; rw [hCi]; ring, hc1, hc2]; simp
  map_mul' := map_mul _; map_add' := map_add _; commutes' := aeval_C _

/-- Fundamental oscillator Poisson brackets `\eqref{omega.1d}`:
`{a, ā} = -i`, `{a, a} = {ā, ā} = 0`. -/
theorem canonicalPB_oscA_oscABar (m ω s : K) (hm : m ≠ 0) (hω : ω ≠ 0) (hs : s ^ 2 = m * ω) :
    canonicalPB K (oscA m ω s) (oscABar m ω s) = C (-algebraMap ℂ K Complex.I) ∧
      canonicalPB K (oscA m ω s) (oscA m ω s) = 0 ∧
      canonicalPB K (oscABar m ω s) (oscABar m ω s) = 0 := by
  obtain ⟨_, _, _, _, hσ2, hσ0, _⟩ := field_char_info hm hω hs
  refine ⟨?_, by simp [mul_comm], by simp [mul_comm]⟩
  simp only [canonicalPB_apply, oscA_def, oscABar_def, pderiv_mul, pderiv_C, zero_mul, zero_add,
    map_add, map_sub, pderiv_X_self, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
    pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_one, mul_zero, add_zero, sub_zero, zero_sub,
    ← map_neg C, ← C_mul]
  rw [← map_sub C]; congr 1
  set r2 := algebraMap ℂ K (Real.sqrt 2 : ℂ); set ci := algebraMap ℂ K Complex.I
  rw [show (r2 * s)⁻¹ * (m * ω) * ((r2 * s)⁻¹ * -ci) - (r2 * s)⁻¹ * ci * ((r2 * s)⁻¹ * (m * ω))
    = -ci * (2 * m * ω) * ((r2 * s) ^ 2)⁻¹ by ring, hσ2]; field_simp

/-- Harmonic oscillator Hamiltonian identity `\eqref{1d.H0}`:
`p² / (2 m) + (1 / 2) m ω² x² = ω ā a`. -/
theorem harmonicHamiltonian_eq_oscillator (m ω s : K) (hm : m ≠ 0) (hω : ω ≠ 0)
    (hs : s ^ 2 = m * ω) :
    evalXPInOscillator m ω s hm hω hs
        (C (2 * m)⁻¹ * X 1 ^ 2 + C ((2 : K)⁻¹ * m * ω ^ 2) * X 0 ^ 2) = C ω * X 1 * X 0 := by
  obtain ⟨hr2sq, _, _, _, hσ2, _, hi2⟩ := field_char_info hm hω hs
  have h4 : (4 : K) ≠ 0 := by
    simpa [map_ofNat] using (algebraMap ℂ K).injective.ne (by norm_num : (4 : ℂ) ≠ 0)
  have hcp : (2 * m)⁻¹ * (-algebraMap ℂ K Complex.I * s *
      (algebraMap ℂ K (Real.sqrt 2 : ℂ))⁻¹) ^ 2 = -(4 : K)⁻¹ * ω := by
    rw [show (2 * m)⁻¹ * (-algebraMap ℂ K Complex.I * s * (algebraMap ℂ K (Real.sqrt 2 : ℂ))⁻¹) ^ 2
      = (2 * m)⁻¹ * ((algebraMap ℂ K Complex.I) ^ 2 * s ^ 2 *
        ((algebraMap ℂ K (Real.sqrt 2 : ℂ)) ^ 2)⁻¹) by ring, hi2, hs, hr2sq]; field_simp; ring
  have hcx : (2 : K)⁻¹ * m * ω ^ 2 * (algebraMap ℂ K (Real.sqrt 2 : ℂ) * s)⁻¹ ^ 2 =
      (4 : K)⁻¹ * ω := by rw [inv_pow, hσ2]; field_simp; ring
  change aeval ![oscX s, oscP s] _ = _
  rw [map_add, map_mul, map_mul, map_pow, map_pow, aeval_C, aeval_C, aeval_X, aeval_X]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, oscX_def, oscP_def,
    MvPolynomial.algebraMap_eq]
  rw [mul_pow, mul_pow, ← C_pow, ← C_pow, ← mul_assoc (C (2 * m)⁻¹), ← C_mul, hcp,
    ← mul_assoc (C ((2 : K)⁻¹ * m * ω ^ 2)), ← C_mul, hcx,
    show (C (-(4 : K)⁻¹ * ω) : MvPolynomial (Fin 2) K) * (X 0 - X 1) ^ 2 +
        C ((4 : K)⁻¹ * ω) * (X 0 + X 1) ^ 2 = C (4 * ((4 : K)⁻¹ * ω)) * (X 1 * X 0) by
      simp only [C_mul, map_neg C, map_ofNat]; ring,
    show (4 : K) * ((4 : K)⁻¹ * ω) = ω by field_simp, mul_assoc]

private theorem ladder_ccr_of_ccr {A : Type*} [Ring A] [Algebra ℂ A] {x p : A} {m ω s ħ : ℂ}
    (hm : m ≠ 0) (hω : ω ≠ 0) (hs : s ^ 2 = m * ω)
    (hccr : x * p - p * x = (Complex.I * ħ) • (1 : A)) :
    let σ := (Real.sqrt 2 : ℂ) * s
    let ahat := σ⁻¹ • ((m * ω) • x + Complex.I • p)
    let abarhat := σ⁻¹ • ((m * ω) • x - Complex.I • p)
    ahat * abarhat - abarhat * ahat = ħ • (1 : A) := by
  intro σ ahat abarhat
  have hσ2 : σ ^ 2 = 2 * m * ω := by
    rw [show σ ^ 2 = ((Real.sqrt 2 : ℂ) ^ 2) * s ^ 2 by ring, ← Complex.ofReal_pow,
      Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat, hs]; ring
  have hσ0 : σ ≠ 0 := fun h0 ↦
    mul_ne_zero (mul_ne_zero two_ne_zero hm) hω (by rw [← hσ2, h0, zero_pow (by decide)])
  have hpm : ∀ u v : A, (u + v) * (u - v) - (u - v) * (u + v) =
      -((u * v - v * u) + (u * v - v * u)) := fun u v ↦ by
    simp only [add_mul, mul_add, sub_mul, mul_sub]; abel
  have h2c : ∀ z : A, (-2 : ℂ) • z = -(z + z) := fun z ↦ by
    rw [show (-2 : ℂ) = -((2 : ℕ) : ℂ) by norm_num, neg_smul, Nat.cast_smul_eq_nsmul, two_smul]
  dsimp only [ahat, abarhat]
  rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, ← smul_sub, ← smul_sub,
    smul_smul, hpm, ← h2c, smul_smul, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    mul_smul_comm, smul_smul, smul_smul, mul_comm (m * ω) Complex.I, ← smul_sub, smul_smul, hccr,
    smul_smul]
  congr 1; rw [show σ⁻¹ * σ⁻¹ * -2 * (Complex.I * (m * ω)) * (Complex.I * ħ) =
      (2 * m * ω / σ ^ 2) * (-(Complex.I ^ 2)) * ħ by ring, hσ2,
    div_self (by rw [← hσ2]; exact pow_ne_zero 2 hσ0), Complex.I_sq]; ring

/-- Ladder operators `â` and `ā̂` in `MvPolynomial.weylAlgebra ℂ (Fin 1)` satisfying
`\eqref{ab.ccr}`. -/
theorem weyl_ladder_ccr (m ω s ħ : ℂ) (hm : m ≠ 0) (hω : ω ≠ 0) (hs : s ^ 2 = m * ω) :
    let σ := (Real.sqrt 2 : ℂ) * s
    let ahat := σ⁻¹ • ((m * ω) • weylX + Complex.I • weylP ħ)
    let abarhat := σ⁻¹ • ((m * ω) • weylX - Complex.I • weylP ħ)
    ahat * abarhat - abarhat * ahat = ħ • (1 : MvPolynomial.weylAlgebra ℂ (Fin 1)) :=
  ladder_ccr_of_ccr hm hω hs (weylX_comm_weylP ħ)
end OscillatorCoordinates

section WickStarProduct
open FormalStarSeries

/-- Constant rank-one Wick bidifferential tensor `[[0, 1], [0, 0]]` on `(a, ā)`. -/
def wickTensor : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![0, 0]]
theorem wickTensor_def : wickTensor = Matrix.of ![![0, 1], ![0, 0]] := by rfl
@[simp, grind =] theorem wickTensor_apply (i j : Fin 2) :
    wickTensor i j = Matrix.of ![![0, 1], ![0, 0]] i j := by rfl

/-- Wick normal-ordering star-product cochains on `MvPolynomial (Fin 2) ℂ` (`0 ↦ a`, `1 ↦ ā`). -/
noncomputable def wickStarCoeffs :
    ℕ → MvPolynomial (Fin 2) ℂ →ₗ[ℂ] MvPolynomial (Fin 2) ℂ →ₗ[ℂ] MvPolynomial (Fin 2) ℂ :=
  LinearMap.multivarExpStarCoeffs (pderiv (R := ℂ) (σ := Fin 2)) wickTensor
theorem wickStarCoeffs_def : wickStarCoeffs =
    LinearMap.multivarExpStarCoeffs (pderiv (R := ℂ) (σ := Fin 2)) wickTensor := by rfl
instance instFactIsStarProductCoeffsWick : Fact (LinearMap.IsStarProductCoeffs wickStarCoeffs) :=
  ⟨LinearMap.isStarProductCoeffs_multivarExpStarCoeffs _ pderiv_comm wickTensor⟩
/-- Formal Wick star-product algebra `FormalStarSeries wickStarCoeffs`. -/
abbrev WickStarSeries : Type := FormalStarSeries wickStarCoeffs

/-- Identification of `wickStarCoeffs` with `LinearMap.expBidiffCoeffs` at `(1, 0)`. -/
theorem wickStarCoeffs_eq_expBidiffCoeffs :
    wickStarCoeffs = LinearMap.expBidiffCoeffs (pderiv (R := ℂ) (0 : Fin 2)) (pderiv 1) 1 0 := by
  rw [wickStarCoeffs_def, ← LinearMap.multivarExpStarCoeffs_finTwo (pderiv (0 : Fin 2))
    (pderiv 1) (pderiv_comm 0 1) 1 0]; congr 1; ext i; fin_cases i <;> rfl

/-- Explicit single-sum Wick cochain formula `\eqref{wick-def}`:
`c_m(f, g) = (m!)⁻¹ ∂_a^m f · ∂_ā^m g`. -/
@[simp, grind =] theorem wickStarCoeffs_apply_apply (m : ℕ) (f g : MvPolynomial (Fin 2) ℂ) :
    wickStarCoeffs m f g = algebraMap ℚ ℂ (m ! : ℚ)⁻¹ •
      (((pderiv (R := ℂ) (0 : Fin 2))^[m] f) * ((pderiv (R := ℂ) (1 : Fin 2))^[m] g)) := by
  rw [wickStarCoeffs_eq_expBidiffCoeffs, LinearMap.expBidiffCoeffs_apply_apply,
    Finset.sum_eq_single (m, 0)]; · simp
  · rintro ⟨i, j⟩ hij hne; rw [Finset.mem_antidiagonal] at hij; rcases j with _ | j
    · exact (hne (Prod.ext (by omega) rfl)).elim
    · simp [zero_pow (Nat.succ_ne_zero j)]
  · exact fun hnot ↦ (hnot (Finset.mem_antidiagonal.mpr (add_zero m))).elim

private theorem iterate_pderiv_eq_zero_of {i : Fin 2} {f : MvPolynomial (Fin 2) ℂ} {k : ℕ}
    (hk : (pderiv (R := ℂ) i)^[k] f = 0) (m : ℕ) : (pderiv (R := ℂ) i)^[m + k] f = 0 := by
  rw [Function.iterate_add_apply, hk]
  induction m with | zero => rfl | succ m ih => rw [Function.iterate_succ_apply', ih, map_zero]

/-- Normal-ordering identities `\eqref{wick-made-easy}`: `ā ⋆ a = ā a` and `a ⋆ ā = a ā + ħ`. -/
theorem wick_made_easy :
    constLinear wickStarCoeffs (X 1) * constLinear wickStarCoeffs (X 0) =
      constLinear wickStarCoeffs (X 0 * X 1) ∧
    constLinear wickStarCoeffs (X 0) * constLinear wickStarCoeffs (X 1) =
      constLinear wickStarCoeffs (X 0 * X 1) + formalParam wickStarCoeffs := by
  have hx1 : (pderiv (R := ℂ) (0 : Fin 2))^[1] (X 1) = 0 := by
    simp [pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  have hx0 : (pderiv (R := ℂ) (0 : Fin 2))^[2] (X 0) = 0 := by simp [Function.iterate_succ_apply]
  constructor <;> refine ext_coeff fun n ↦ ?_
  · rw [coeff_constLinear_mul_constLinear, wickStarCoeffs_apply_apply, coeff_constLinear]
    rcases n with _ | n; · simp [mul_comm]
    · simp [iterate_pderiv_eq_zero_of hx1 n]
  · rw [coeff_constLinear_mul_constLinear, wickStarCoeffs_apply_apply, FormalStarSeries.coeff_add,
      coeff_constLinear, coeff_formalParam]
    rcases n with _ | _ | n <;> simp [iterate_pderiv_eq_zero_of hx0]

/-- Paper exercise in normal ordering: `(ā a²) ⋆ (ā³ a) = ā⁴ a³ + 6 ħ ā³ a² + 6 ħ² ā² a`. -/
theorem wick_exercise_mul :
    constLinear wickStarCoeffs (X 1 * X 0 ^ 2) * constLinear wickStarCoeffs (X 1 ^ 3 * X 0) =
      constLinear wickStarCoeffs (X 1 ^ 4 * X 0 ^ 3) +
        (6 : ℂ) • (formalParam wickStarCoeffs * constLinear wickStarCoeffs (X 1 ^ 3 * X 0 ^ 2)) +
        (6 : ℂ) • (formalParam wickStarCoeffs ^ 2 * constLinear wickStarCoeffs (X 1 ^ 2 * X 0))
          := by
  let f : MvPolynomial (Fin 2) ℂ := X 1 * X 0 ^ 2; let g : MvPolynomial (Fin 2) ℂ := X 1 ^ 3 * X 0
  have hf1 : pderiv (R := ℂ) (0 : Fin 2) f = C 2 * X 1 * X 0 := by
    simp [f, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), map_ofNat]; ring
  have hf2 : (pderiv (R := ℂ) (0 : Fin 2))^[2] f = C 2 * X 1 := by
    simp [Function.iterate_succ_apply', hf1, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  have hf3 : (pderiv (R := ℂ) (0 : Fin 2))^[3] f = 0 := by
    rw [Function.iterate_succ_apply', hf2]; simp [pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  have hg1 : pderiv (R := ℂ) (1 : Fin 2) g = C 3 * X 1 ^ 2 * X 0 := by
    simp [g, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), map_ofNat]; ring
  have hg2 : (pderiv (R := ℂ) (1 : Fin 2))^[2] g = C 6 * X 1 * X 0 := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, hg1, pderiv_mul, pderiv_C,
      zero_mul, zero_add, pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), mul_zero, add_zero,
      show pderiv (R := ℂ) (1 : Fin 2) (X 1 ^ 2) = C 2 * X 1 by simp [sq, map_ofNat]; ring]
    rw [show C (6 : ℂ) = C 3 * C 2 by rw [← map_mul]; norm_num]; ring
  refine ext_coeff fun n ↦ ?_
  rw [coeff_constLinear_mul_constLinear, wickStarCoeffs_apply_apply, FormalStarSeries.coeff_add,
    FormalStarSeries.coeff_add, FormalStarSeries.coeff_smul, FormalStarSeries.coeff_smul,
    pow_two (formalParam wickStarCoeffs), mul_assoc]
  rcases n with _ | _ | _ | n; · simp; ring
  · rw [Function.iterate_one, Function.iterate_one, hf1, hg1]
    simp [coeff_succ_constLinear, coeff_succ_formalParam_mul, coeff_zero_constLinear,
      Algebra.smul_def, map_ofNat]; ring
  · rw [hf2, hg2]
    simp only [coeff_succ_constLinear, coeff_succ_formalParam_mul, coeff_zero_constLinear, mul_zero,
      zero_add, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    rw [show algebraMap ℚ ℂ ((2 : ℕ)! : ℚ)⁻¹ = (1 / 2 : ℂ) by norm_num,
      show (C (1 / 2 : ℂ) : MvPolynomial (Fin 2) ℂ) * (C 2 * X 1 * (C 6 * X 1 * X 0)) =
        C ((1 / 2 : ℂ) * 2 * 6) * (X 1 ^ 2 * X 0) by simp only [C_mul]; ring]; norm_num
  · rw [iterate_pderiv_eq_zero_of hf3 n, zero_mul, smul_zero]
    simp [coeff_succ_constLinear, coeff_succ_formalParam_mul]

/-- Deformed Wick Poisson bracket expansion `\eqref{spb.wick}` at every `ħ^ℓ`-order. -/
theorem coeff_deformedPoissonBracket_wick (ℓ : ℕ) (f g : MvPolynomial (Fin 2) ℂ) :
    (deformedPoissonBracket wickStarCoeffs (-Complex.I)
        (constLinear wickStarCoeffs f) (constLinear wickStarCoeffs g)).coeff ℓ =
      Complex.I⁻¹ • (algebraMap ℚ ℂ ((ℓ + 1)! : ℚ)⁻¹ •
        (((pderiv (R := ℂ) (0 : Fin 2))^[ℓ + 1] f) * ((pderiv (R := ℂ) (1 : Fin 2))^[ℓ + 1] g) -
          ((pderiv (R := ℂ) (1 : Fin 2))^[ℓ + 1] f) *
            ((pderiv (R := ℂ) (0 : Fin 2))^[ℓ + 1] g))) := by
  rw [← coeff_succ_formalParam_mul ℓ, formalParam_mul_deformedPoissonBracket,
    FormalStarSeries.coeff_smul, FormalStarSeries.coeff_sub, coeff_constLinear_mul_constLinear,
    coeff_constLinear_mul_constLinear, Complex.inv_I]
  congr 1; rw [wickStarCoeffs_apply_apply, wickStarCoeffs_apply_apply, ← smul_sub,
    mul_comm ((pderiv (0 : Fin 2))^[ℓ + 1] g)]

/-- Exact Wick deformed Poisson bracket `{a, ā}^⋆ = -i` to all orders in `ħ`. -/
theorem deformedPoissonBracket_wick_X :
    deformedPoissonBracket wickStarCoeffs (-Complex.I)
        (constLinear wickStarCoeffs (X 0)) (constLinear wickStarCoeffs (X 1)) =
      constLinear wickStarCoeffs (C (-Complex.I)) := by
  have hp0 : (pderiv (R := ℂ) (0 : Fin 2))^[2] (X 0) = 0 := by simp [Function.iterate_succ_apply]
  have hp1 : (pderiv (R := ℂ) (1 : Fin 2))^[1] (X 0) = 0 := by
    simp [pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  refine ext_coeff fun n ↦ ?_; rw [coeff_deformedPoissonBracket_wick, coeff_constLinear]
  rcases n with _ | n; · simp [Algebra.smul_def, Complex.inv_I]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero n h).elim),
      show n + 1 + 1 = n + 2 by omega, iterate_pderiv_eq_zero_of hp0 n,
      iterate_pderiv_eq_zero_of hp1 (n + 1), zero_mul, zero_mul, sub_zero, smul_zero, smul_zero]

/-- Skew-symmetric Moyal tensor `2⁻¹ • (wickTensor - wickTensorᵀ)` on `(a, ā)`. -/
noncomputable def oscillatorMoyalTensor : Matrix (Fin 2) (Fin 2) ℂ :=
  algebraMap ℚ ℂ (2 : ℚ)⁻¹ • (wickTensor - wickTensorᵀ)
theorem oscillatorMoyalTensor_def :
    oscillatorMoyalTensor = algebraMap ℚ ℂ (2 : ℚ)⁻¹ • (wickTensor - wickTensorᵀ) := by rfl
/-- Explicit matrix entries `(1 / 2) [[0, 1], [-1, 0]]` of `oscillatorMoyalTensor`. -/
theorem moyalPart_wickTensor :
    oscillatorMoyalTensor = (1 / 2 : ℂ) • Matrix.of ![![0, 1], ![-1, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [oscillatorMoyalTensor_def, wickTensor_apply]

/-- Bayen–Flato `c`-equivalence between the oscillator Moyal star product and `WickStarSeries`. -/
noncomputable def oscillatorMoyalToWickEquiv :
    FormalStarSeries (LinearMap.multivarExpStarCoeffs (pderiv (R := ℂ) (σ := Fin 2))
        (algebraMap ℚ ℂ (2 : ℚ)⁻¹ • (wickTensor - wickTensorᵀ))) ≃ₐ[ℂ]
      FormalStarSeries (LinearMap.multivarExpStarCoeffs (pderiv (R := ℂ) (σ := Fin 2))
        wickTensor) :=
  multivarMoyalToWickCEquiv (pderiv (R := ℂ) (σ := Fin 2)) pderiv_comm wickTensor

/-- Under `oscillatorMoyalToWickEquiv`, `a ā` maps to `a ā + (1 / 2) ħ`. -/
theorem oscillatorMoyalToWickEquiv_constLinear_mul :
    oscillatorMoyalToWickEquiv (constLinear _ (X 0 * X 1)) =
      constLinear _ (X 0 * X 1) + (1 / 2 : ℂ) • formalParam _ := by
  let A : Matrix (Fin 2) (Fin 2) ℂ :=
    algebraMap ℚ ℂ (2 : ℚ)⁻¹ • (algebraMap ℚ ℂ (2 : ℚ)⁻¹ • (wickTensor + wickTensorᵀ))
  let Δ : Module.End ℂ (MvPolynomial (Fin 2) ℂ) :=
    ∑ i : Fin 2, ∑ j : Fin 2, A i j • ((pderiv (R := ℂ) i).toLinearMap * (pderiv j).toLinearMap)
  have hA : ∀ i j : Fin 2, A i j = if i = j then 0 else 1 / 4 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp only [A, Matrix.smul_apply, Matrix.add_apply,
      Matrix.transpose_apply, wickTensor_apply, smul_eq_mul] <;> norm_num
  have hΔ1 : Δ (X 0 * X 1) = C (1 / 2 : ℂ) := by
    simp only [Δ, Fin.sum_univ_two, hA, ↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero,
      zero_smul, zero_add, add_zero]
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, mul_apply_eq_comp,
      mul_apply_eq_comp]
    simp only [Derivation.coeFn_coe, pderiv_mul, pderiv_X_self,
      pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
      mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add, Algebra.smul_def,
      MvPolynomial.algebraMap_eq]; rw [← map_add C]; congr 1; norm_num
  have hΔ_pow : ∀ k : ℕ, 2 ≤ k → (Δ ^ k) (X 0 * X 1) = 0 := by
    intro k hk; induction k with | zero => omega | succ k ih =>
      rcases k with _ | _ | k; · omega
      · rw [pow_succ, mul_apply_eq_comp, pow_one, hΔ1]; simp [Δ, mul_apply_eq_comp]
      · rw [pow_succ', mul_apply_eq_comp, ih (by omega), map_zero]
  refine ext_coeff fun n ↦ ?_
  rw [oscillatorMoyalToWickEquiv, multivarMoyalToWickCEquiv_apply, coeff_multivarStarTransition,
    FormalStarSeries.coeff_add, FormalStarSeries.coeff_smul]
  rcases n with _ | _ | n; · simp [coeff_constLinear]
  · rw [show Finset.antidiagonal 1 = {(1, 0), (0, 1)} by decide, Finset.sum_pair (by decide)]
    simp only [Nat.factorial_one, Nat.cast_one, inv_one, map_one, pow_one, one_smul,
      coeff_constLinear, one_ne_zero, ↓reduceIte, Nat.factorial_zero, pow_zero, map_zero,
      smul_zero, add_zero]
    change Δ (X 0 * X 1) = _
    rw [hΔ1, coeff_one_formalParam, Algebra.smul_def, mul_one, MvPolynomial.algebraMap_eq, one_div]
    simp
  · rw [coeff_succ_constLinear, coeff_formalParam, ite_eq_right_iff.mpr (by omega), smul_zero,
      add_zero]
    refine Finset.sum_eq_zero fun km hkm ↦ ?_; rw [Finset.mem_antidiagonal] at hkm
    rcases km with ⟨k, _ | m⟩
    · change algebraMap ℚ ℂ (k ! : ℚ)⁻¹ • (Δ ^ k) ((constLinear _ (X 0 * X 1)).coeff 0) = 0
      rw [coeff_zero_constLinear, hΔ_pow k (by omega), smul_zero]
    · simp [coeff_succ_constLinear]
end WickStarProduct
end OscillatorAndWick

/-! ### 4. Kähler Vector Space and Wightman Tensor -/

section KahlerWightmanTensor
open MvPolynomial FormalStarSeries

private def partnerIdx {N : ℕ} (i : Fin (2 * N)) : Fin (2 * N) :=
  ⟨if i.1 < N then i.1 + N else i.1 - N, by have := i.isLt; split_ifs <;> omega⟩
private theorem partnerIdx_spec {N : ℕ} (i j : Fin (2 * N)) :
    partnerIdx i = j ↔ i.1 + N = j.1 ∨ j.1 + N = i.1 := by
  have hi := i.isLt; have hj := j.isLt; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · subst h; dsimp [partnerIdx]; split_ifs <;> [left; right] <;> omega
  · ext; dsimp [partnerIdx]; split_ifs <;> omega

/-- Symmetric Kähler metric `A` / inverse metric `A⁻¹` on `ℂ^{2N}` (`a_α, ā_α` basis). -/
def kahlerMetricInv (N : ℕ) : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ :=
  Matrix.of fun i j ↦ if i.1 + N = j.1 ∨ j.1 + N = i.1 then 1 else 0
theorem kahlerMetricInv_def (N : ℕ) : kahlerMetricInv N =
    Matrix.of fun i j ↦ if i.1 + N = j.1 ∨ j.1 + N = i.1 then 1 else 0 := by rfl
@[simp, grind =] theorem kahlerMetricInv_apply (N : ℕ) (i j : Fin (2 * N)) :
    kahlerMetricInv N i j = if i.1 + N = j.1 ∨ j.1 + N = i.1 then 1 else 0 := by rfl
/-- Symmetry `(A⁻¹)ᵀ = A⁻¹`. -/
theorem kahlerMetricInv_transpose (N : ℕ) : (kahlerMetricInv N)ᵀ = kahlerMetricInv N := by
  ext i j; simp [or_comm]

/-- Skew-symmetric Poisson tensor `Π = -i ∂_{a_α} ⊗ ∂_{ā^α} + i ∂_{ā^α} ⊗ ∂_{a_α}`
(`\eqref{1sp}`). -/
noncomputable def poissonTensor (N : ℕ) : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ :=
  Matrix.of fun i j ↦ if i.1 + N = j.1 then -Complex.I else if j.1 + N = i.1 then Complex.I else 0
theorem poissonTensor_def (N : ℕ) : poissonTensor N = Matrix.of fun i j ↦
    if i.1 + N = j.1 then -Complex.I else if j.1 + N = i.1 then Complex.I else 0 := by rfl
@[simp, grind =] theorem poissonTensor_apply (N : ℕ) (i j : Fin (2 * N)) : poissonTensor N i j =
    if i.1 + N = j.1 then -Complex.I else if j.1 + N = i.1 then Complex.I else 0 := by rfl
/-- Skew-symmetry `Πᵀ = -Π`. -/
theorem poissonTensor_transpose (N : ℕ) : (poissonTensor N)ᵀ = -poissonTensor N := by
  ext i j; simp only [Matrix.transpose_apply, poissonTensor_apply, Matrix.neg_apply]
  split_ifs <;> first | omega | ring

/-- Complex structure `J` on `ℂ^{2N}` (`+i` on `a_α`, `-i` on `ā_α`). -/
noncomputable def kahlerJ (N : ℕ) : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ :=
  Matrix.diagonal fun i ↦ if i.1 < N then Complex.I else -Complex.I
theorem kahlerJ_def (N : ℕ) :
    kahlerJ N = Matrix.diagonal fun i ↦ if i.1 < N then Complex.I else -Complex.I := by rfl

/-- Kähler triple relations: `J² = -1`, `Jᵀ Π = A⁻¹`, `A * A⁻¹ = 1`, and `ω * Π = 1`. -/
theorem kahler_triple_identities (N : ℕ) :
    kahlerJ N * kahlerJ N = -1 ∧ (kahlerJ N)ᵀ * poissonTensor N = kahlerMetricInv N ∧
      kahlerMetricInv N * kahlerMetricInv N = 1 ∧ poissonTensor N * poissonTensor N = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [kahlerJ_def, Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.neg_apply, Matrix.one_apply_eq]
      split_ifs <;> simp [← sq]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  · ext i j; have hi := i.isLt; have hj := j.isLt
    rw [kahlerJ_def, Matrix.diagonal_transpose, Matrix.diagonal_mul, poissonTensor_apply,
      kahlerMetricInv_apply]; split_ifs <;> first | omega | simp [← sq]
  · ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single (partnerIdx i)]
    · have hp := (partnerIdx_spec i (partnerIdx i)).mp rfl; by_cases hij : i = j
      · subst hij; simp [hp, or_comm]
      · have hne : ¬ ((partnerIdx i).1 + N = j.1 ∨ j.1 + N = (partnerIdx i).1) := fun _ ↦
          hij (by have hi := i.isLt; have hj := j.isLt; exact Fin.ext (by omega))
        simp [hne, Matrix.one_apply_ne hij]
    · intro k _ hk; simp [mt (partnerIdx_spec i k).mpr hk.symm]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  · ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single (partnerIdx i)]
    · have hi := i.isLt; have hj := j.isLt; by_cases hij : i = j
      · subst hij; dsimp [partnerIdx]; simp only [poissonTensor_apply, Matrix.one_apply_eq]
        split_ifs <;> first | omega | simp [← sq]
      · have hne : ¬ ((partnerIdx i).1 + N = j.1 ∨ j.1 + N = (partnerIdx i).1) := fun _ ↦
          hij (by have := (partnerIdx_spec i (partnerIdx i)).mp rfl; exact Fin.ext (by omega))
        simp only [poissonTensor_apply, Matrix.one_apply_ne hij]; split_ifs <;> first | omega | simp
    · intro k _ hk; have hk' := mt (partnerIdx_spec i k).mpr hk.symm
      rw [poissonTensor_apply]; split_ifs <;> first | exact (hk' (by tauto)).elim | simp
    · exact fun h ↦ (h (Finset.mem_univ _)).elim

/-- Wightman tensor `W := (1 / 2) • (A⁻¹ + i Π)` on `ℂ^{2N}`. -/
noncomputable def wightmanTensor (N : ℕ) : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ :=
  (1 / 2 : ℂ) • (kahlerMetricInv N + Complex.I • poissonTensor N)
theorem wightmanTensor_def (N : ℕ) :
    wightmanTensor N = (1 / 2 : ℂ) • (kahlerMetricInv N + Complex.I • poissonTensor N) := by rfl
@[simp, grind =] theorem wightmanTensor_apply (N : ℕ) (i j : Fin (2 * N)) :
    wightmanTensor N i j = if i.1 + N = j.1 then 1 else 0 := by
  have hi := i.isLt; have hj := j.isLt
  simp only [wightmanTensor_def, Matrix.smul_apply, Matrix.add_apply, kahlerMetricInv_apply,
    poissonTensor_apply, smul_eq_mul]; split_ifs <;> try omega
  · simp [← sq]; norm_num
  · simp [Complex.I_mul_I]
  · simp

/-- Decomposition `W - Wᵀ = i Π` (`Π = i⁻¹ (W - Wᵀ)`) and `W + Wᵀ = A⁻¹`. -/
theorem wightmanTensor_decomp (N : ℕ) :
    wightmanTensor N - (wightmanTensor N)ᵀ = Complex.I • poissonTensor N ∧
      poissonTensor N = Complex.I⁻¹ • (wightmanTensor N - (wightmanTensor N)ᵀ) ∧
      wightmanTensor N + (wightmanTensor N)ᵀ = kahlerMetricInv N := by
  have ht : (wightmanTensor N)ᵀ =
      (1 / 2 : ℂ) • (kahlerMetricInv N - Complex.I • poissonTensor N) := by
    rw [wightmanTensor_def, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_smul,
      kahlerMetricInv_transpose, poissonTensor_transpose, smul_neg, sub_eq_add_neg]
  have hsub : wightmanTensor N - (wightmanTensor N)ᵀ = Complex.I • poissonTensor N := by
    rw [ht, wightmanTensor_def]; ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hadd : wightmanTensor N + (wightmanTensor N)ᵀ = kahlerMetricInv N := by
    rw [ht, wightmanTensor_def]; ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  exact ⟨hsub, by rw [hsub, smul_smul, inv_mul_cancel₀ Complex.I_ne_zero, one_smul], hadd⟩

/-- In `N = 1` mode, `wightmanTensor 1 = wickTensor`. -/
theorem wightmanTensor_one : wightmanTensor 1 = wickTensor := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [wightmanTensor_apply, wickTensor_apply]

/-- Multivariate Wick star-product cochains generated by `wightmanTensor N`. -/
noncomputable def kahlerWickStarCoeffs (N : ℕ) : ℕ → MvPolynomial (Fin (2 * N)) ℂ →ₗ[ℂ]
    MvPolynomial (Fin (2 * N)) ℂ →ₗ[ℂ] MvPolynomial (Fin (2 * N)) ℂ :=
  LinearMap.multivarExpStarCoeffs (pderiv (R := ℂ) (σ := Fin (2 * N))) (wightmanTensor N)
theorem kahlerWickStarCoeffs_def (N : ℕ) : kahlerWickStarCoeffs N =
    LinearMap.multivarExpStarCoeffs (pderiv (R := ℂ) (σ := Fin (2 * N))) (wightmanTensor N) :=
  by rfl
instance instFactIsStarProductCoeffsKahlerWick (N : ℕ) :
    Fact (LinearMap.IsStarProductCoeffs (kahlerWickStarCoeffs N)) :=
  ⟨LinearMap.isStarProductCoeffs_multivarExpStarCoeffs _ pderiv_comm (wightmanTensor N)⟩

/-- Wightman bracket `{f, g}^+` (`\eqref{xWB}`). -/
noncomputable def wightmanBracket (N : ℕ) : MvPolynomial (Fin (2 * N)) ℂ →ₗ[ℂ]
    MvPolynomial (Fin (2 * N)) ℂ →ₗ[ℂ] MvPolynomial (Fin (2 * N)) ℂ := kahlerWickStarCoeffs N 1
theorem wightmanBracket_def (N : ℕ) : wightmanBracket N = kahlerWickStarCoeffs N 1 := by rfl

/-- Transposed Wightman bracket `{f, g}^-` (`\eqref{xWBr}`). -/
noncomputable def transposedWightmanBracket (N : ℕ) : MvPolynomial (Fin (2 * N)) ℂ →ₗ[ℂ]
    MvPolynomial (Fin (2 * N)) ℂ →ₗ[ℂ] MvPolynomial (Fin (2 * N)) ℂ :=
  LinearMap.multivarExpStarCoeffs (pderiv (R := ℂ) (σ := Fin (2 * N))) (wightmanTensor N)ᵀ 1
theorem transposedWightmanBracket_def (N : ℕ) : transposedWightmanBracket N =
    LinearMap.multivarExpStarCoeffs (pderiv (R := ℂ) (σ := Fin (2 * N))) (wightmanTensor N)ᵀ 1 :=
  by rfl

/-- Kähler Poisson bracket `{f, g}` induced by `poissonTensor N` (`\eqref{xPB}`). -/
noncomputable def kahlerPoissonBracket (N : ℕ) : MvPolynomial (Fin (2 * N)) ℂ →ₗ[ℂ]
    MvPolynomial (Fin (2 * N)) ℂ →ₗ[ℂ] MvPolynomial (Fin (2 * N)) ℂ :=
  LinearMap.multivarExpStarCoeffs (pderiv (R := ℂ) (σ := Fin (2 * N))) (poissonTensor N) 1
theorem kahlerPoissonBracket_def (N : ℕ) : kahlerPoissonBracket N =
    LinearMap.multivarExpStarCoeffs (pderiv (R := ℂ) (σ := Fin (2 * N))) (poissonTensor N) 1 :=
  by rfl

/-- Symmetry `{f, g}^- = {g, f}^+` (`\eqref{xWBr}`). -/
@[simp, grind =] theorem transposedWightmanBracket_apply (N : ℕ)
    (f g : MvPolynomial (Fin (2 * N)) ℂ) :
    transposedWightmanBracket N f g = wightmanBracket N g f := by
  rw [transposedWightmanBracket_def, wightmanBracket_def, kahlerWickStarCoeffs_def,
    LinearMap.multivarExpStarCoeffs_transpose]

/-- Wightman decomposition `\eqref{xdecomp}`: `{f, g} = ({f, g}^+ - {f, g}^-) / i`. -/
theorem kahlerPoissonBracket_eq_wightman (N : ℕ) (f g : MvPolynomial (Fin (2 * N)) ℂ) :
    kahlerPoissonBracket N f g =
      Complex.I⁻¹ • (wightmanBracket N f g - transposedWightmanBracket N f g) := by
  rw [kahlerPoissonBracket_def, (wightmanTensor_decomp N).2.1, wightmanBracket_def,
    transposedWightmanBracket_def, kahlerWickStarCoeffs_def]
  simp only [LinearMap.multivarExpStarCoeffs_one_apply_apply, Matrix.smul_apply, Matrix.sub_apply,
    smul_eq_mul, mul_smul, sub_smul, smul_sub, Finset.sum_sub_distrib, ← Finset.smul_sum]

private theorem wightmanBracket_eq_mode_sum (N : ℕ) (f g : MvPolynomial (Fin (2 * N)) ℂ) :
    wightmanBracket N f g =
      ∑ α : Fin N, pderiv ⟨α.1, by omega⟩ f * pderiv ⟨α.1 + N, by omega⟩ g := by
  have heq : ∀ i : Fin (2 * N),
      (∑ j : Fin (2 * N), wightmanTensor N i j • (pderiv i f * pderiv j g)) =
        if _ : i.1 < N then pderiv i f * pderiv ⟨i.1 + N, by omega⟩ g else 0 := fun i ↦ by
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨i.1 + N, by omega⟩]
      · rw [wightmanTensor_apply]; split_ifs with h0; · exact one_smul _ _
        · exact (h0 rfl).elim
      · intro j _ hj; rw [wightmanTensor_apply]; split_ifs with h0
        · exact (hj (Fin.ext h0.symm)).elim
        · exact zero_smul _ _
      · exact fun hmem ↦ (hmem (Finset.mem_univ _)).elim
    · exact Finset.sum_eq_zero fun j _ ↦ by
        have hj := j.isLt; rw [wightmanTensor_apply]; split_ifs <;> [omega; exact zero_smul _ _]
  rw [wightmanBracket_def, kahlerWickStarCoeffs_def,
    LinearMap.multivarExpStarCoeffs_one_apply_apply]
  refine (Finset.sum_congr rfl fun i _ ↦ heq i).trans ?_
  refine (Fintype.sum_equiv (finCongr (two_mul N)) _ (fun i : Fin (N + N) ↦
      if _ : i.1 < N then pderiv ⟨i.1, by omega⟩ f * pderiv ⟨i.1 + N, by omega⟩ g else 0)
    fun _ ↦ rfl).trans ?_
  rw [Fin.sum_univ_add]; simp only [Fin.val_castAdd, Fin.isLt, ↓reduceDIte, Fin.val_natAdd,
    not_lt.mpr (Nat.le_add_right N _), Finset.sum_const_zero, add_zero]

/-- Explicit mode-sum evaluations for `{f, g}^+`, `{f, g}^-`, and `{f, g}`
(`\eqref{xPB}`, `\eqref{xWB}`, `\eqref{xWBr}`). -/
theorem wightman_and_poisson_mode_sums (N : ℕ) (f g : MvPolynomial (Fin (2 * N)) ℂ) :
    wightmanBracket N f g = ∑ α : Fin N, pderiv ⟨α.1, by omega⟩ f * pderiv ⟨α.1 + N, by omega⟩ g ∧
    transposedWightmanBracket N f g =
      ∑ α : Fin N, pderiv ⟨α.1 + N, by omega⟩ f * pderiv ⟨α.1, by omega⟩ g ∧
    kahlerPoissonBracket N f g = ∑ α : Fin N,
      ((-Complex.I) • (pderiv ⟨α.1, by omega⟩ f * pderiv ⟨α.1 + N, by omega⟩ g) +
        Complex.I • (pderiv ⟨α.1 + N, by omega⟩ f * pderiv ⟨α.1, by omega⟩ g)) := by
  have hw := wightmanBracket_eq_mode_sum N f g
  have htw : transposedWightmanBracket N f g =
      ∑ α : Fin N, pderiv ⟨α.1 + N, by omega⟩ f * pderiv ⟨α.1, by omega⟩ g := by
    rw [transposedWightmanBracket_apply, wightmanBracket_eq_mode_sum]
    exact Finset.sum_congr rfl fun α _ ↦ mul_comm _ _
  refine ⟨hw, htw, ?_⟩
  rw [kahlerPoissonBracket_eq_wightman, hw, htw, ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [smul_sub, Complex.inv_I, sub_eq_add_neg, ← neg_smul, neg_neg]

/-- `kahlerPoissonBracket N` is an algebraic Poisson bracket on `MvPolynomial (Fin (2 * N)) ℂ`. -/
theorem isPoissonBracket_kahlerPoissonBracket (N : ℕ) :
    (kahlerPoissonBracket N).IsPoissonBracket := by
  have heq : kahlerPoissonBracket N =
      Complex.I⁻¹ • starPoissonBracket (kahlerWickStarCoeffs N) := by
    refine LinearMap.ext fun f ↦ LinearMap.ext fun g ↦ ?_
    rw [kahlerPoissonBracket_eq_wightman, LinearMap.smul_apply, LinearMap.smul_apply,
      starPoissonBracket_apply, wightmanBracket_def, transposedWightmanBracket_apply,
      wightmanBracket_def]
  rw [heq]
  exact isPoissonBracket_smul (isPoissonBracket_starPoissonBracket (c := kahlerWickStarCoeffs N)) _

/-- The Wightman bracket `{f, g}^+` is the `ħ¹` coefficient of the Wick star product `f ⋆ g`. -/
theorem coeff_one_constLinear_mul_kahlerWick (N : ℕ) (f g : MvPolynomial (Fin (2 * N)) ℂ) :
    (constLinear (kahlerWickStarCoeffs N) f * constLinear (kahlerWickStarCoeffs N) g).coeff 1 =
      wightmanBracket N f g := by
  rw [coeff_constLinear_mul_constLinear, wightmanBracket_def]

end KahlerWightmanTensor
end Papers.arxiv_2512_23100
