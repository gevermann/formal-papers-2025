module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konrad Kolesko, Matthias Meiners, Ivana
   Tomic, "Convergence of complex martingales in supercritical multi-type general branching
   processes in $L^q$ for $1 < q \leq 2$", arXiv:2507.21887, https://arxiv.org/abs/2507.21887.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Notation

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Nat.Choose.Sum

/-!
# Exponential Matrices, Jordan Blocks, and Hilbert–Schmidt Decay Bounds

This module formalizes the exponential matrix family $\exp(\lambda, x)$, its Jordan block
generator $J_\lambda$, and the Hilbert–Schmidt norm and exponential-polynomial decay bounds of
Kolesko, Meiners, and Tomic (`arXiv:2507.21887v1`, Subsection 2.3, Proof of Theorem 2.3, and
Appendix B):

1. **Exponential matrices and Jordan blocks (Subsection 2.3 & Appendix B)**:
   - Upper-triangular $\mathtt{k}_\lambda \times \mathtt{k}_\lambda$ matrix
     $\exp(\lambda, x)$ (`expMatrix`), its multiplicative group law
     $\exp(\lambda, x)\,\exp(\lambda, y) = \exp(\lambda, x + y)$ (Equations (2.10)–(2.11) and
     (B.1)–(B.2)), and its relation to the Jordan block $J_\lambda$ (`jordanMatrix`) and nilpotent
     shift $N$ (`nilpotentShift`):
     $\exp(\lambda, x) = e^{\lambda x} \sum_{m=0}^{k-1} \frac{x^m}{m!} N^m$
     and $\frac{\mathrm{d}}{\mathrm{d}x} \exp(\lambda, x) = J_\lambda \exp(\lambda, x)$.
2. **Hilbert–Schmidt norm, submultiplicativity, and exponential-polynomial decay**:
   - Hilbert–Schmidt norm $\|\cdot\|_\mathsf{HS}$ (`hsNorm`, `hsNormSq`), submultiplicativity
     `hsNorm_mul_le`, bilinear form bound `norm_bilinear_le_hsNorm`, and exponential-polynomial
     decay bound $\|\exp(\lambda, -s)\|_\mathsf{HS}^q \le C_\delta e^{-q(\theta - \delta)s}$.

## Main declarations

* `Papers.«arxiv-2507.21887».expMatrix`, `Papers.«arxiv-2507.21887».expMatrix_zero`,
  `Papers.«arxiv-2507.21887».expMatrix_mul`, `Papers.«arxiv-2507.21887».jordanMatrix`,
  `Papers.«arxiv-2507.21887».nilpotentShift`,
  `Papers.«arxiv-2507.21887».expMatrix_eq_exp_smul_sum_nilpotentShift`,
  `Papers.«arxiv-2507.21887».hasDerivAt_expMatrix_apply`.
* `Papers.«arxiv-2507.21887».hsNormSq`, `Papers.«arxiv-2507.21887».hsNorm`,
  `Papers.«arxiv-2507.21887».hsNorm_mul_le`, `Papers.«arxiv-2507.21887».norm_bilinear_le_hsNorm`,
  `Papers.«arxiv-2507.21887».exists_hsNorm_expMatrix_neg_rpow_le`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2507_21887

open Complex Filter Finset Matrix
open scoped BigOperators Matrix Real Topology

/-! ### 1. Exponential matrices and Jordan blocks (Subsection 2.3 & Appendix B) -/

/-- The upper-triangular $k \times k$ exponential matrix $\exp(\lambda, x)$ from Equation (2.10)
and Appendix B, Equation (B.1), with $(i, j)$-entry $e^{\lambda x} x^{j - i} / (j - i)!$ for
$i \le j$ and $0$ for $i > j$. -/
def expMatrix (k : ℕ) (lam : ℂ) (x : ℝ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun (i j : Fin k) ↦
    if (i : ℕ) ≤ (j : ℕ) then
      Complex.exp (lam * (x : ℂ)) * ((x : ℂ) ^ ((j : ℕ) - (i : ℕ)) /
        (((j : ℕ) - (i : ℕ)).factorial : ℂ))
    else 0

theorem expMatrix_def (k : ℕ) (lam : ℂ) (x : ℝ) :
    expMatrix k lam x = Matrix.of fun (i j : Fin k) ↦
      if (i : ℕ) ≤ (j : ℕ) then
        Complex.exp (lam * (x : ℂ)) * ((x : ℂ) ^ ((j : ℕ) - (i : ℕ)) /
          (((j : ℕ) - (i : ℕ)).factorial : ℂ))
      else 0 := rfl

@[simp, grind =]
theorem expMatrix_apply (k : ℕ) (lam : ℂ) (x : ℝ) (i j : Fin k) :
    expMatrix k lam x i j =
      if (i : ℕ) ≤ (j : ℕ) then
        Complex.exp (lam * (x : ℂ)) * ((x : ℂ) ^ ((j : ℕ) - (i : ℕ)) /
          (((j : ℕ) - (i : ℕ)).factorial : ℂ))
      else 0 := rfl

theorem expMatrix_apply_of_le {k : ℕ} (lam : ℂ) (x : ℝ) {i j : Fin k} (hij : (i : ℕ) ≤ (j : ℕ)) :
    expMatrix k lam x i j =
      Complex.exp (lam * (x : ℂ)) * ((x : ℂ) ^ ((j : ℕ) - (i : ℕ)) /
        (((j : ℕ) - (i : ℕ)).factorial : ℂ)) := by
  simp [expMatrix_apply, hij]

theorem expMatrix_apply_of_gt {k : ℕ} (lam : ℂ) (x : ℝ) {i j : Fin k} (hij : (j : ℕ) < (i : ℕ)) :
    expMatrix k lam x i j = 0 := by
  have hnot : ¬ ((i : ℕ) ≤ (j : ℕ)) := not_le.mpr hij
  simp [expMatrix_apply, hnot]

/-- Evaluating $\exp(\lambda, 0)$ yields the $k \times k$ identity matrix $\mathbf{I}_k$. -/
@[simp, grind =]
theorem expMatrix_zero (k : ℕ) (lam : ℂ) :
    expMatrix k lam 0 = (1 : Matrix (Fin k) (Fin k) ℂ) := by
  ext i j
  rw [expMatrix_apply, Matrix.one_apply]
  by_cases hij : (i : ℕ) = (j : ℕ)
  · have hfeq : i = j := Fin.ext hij
    subst hfeq
    simp
  · have hfeq : i ≠ j := fun h ↦ hij (congrArg Fin.val h)
    simp only [hfeq, ↓reduceIte]
    split_ifs with hle
    · have hpos : (j : ℕ) - (i : ℕ) ≠ 0 := by omega
      simp [zero_pow hpos]
    · rfl

private lemma sum_pow_div_factorial_eq {n : ℕ} (x y : ℂ) :
    (∑ a ∈ range (n + 1),
      (x ^ a / (a.factorial : ℂ)) * (y ^ (n - a) / ((n - a).factorial : ℂ))) =
      (x + y) ^ n / (n.factorial : ℂ) := by
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [add_pow]
  calc
    (∑ a ∈ range (n + 1),
        (x ^ a / (a.factorial : ℂ)) * (y ^ (n - a) / ((n - a).factorial : ℂ)))
      = ∑ a ∈ range (n + 1),
          (x ^ a * y ^ (n - a) * (n.choose a : ℂ)) / (n.factorial : ℂ) := by
        refine sum_congr rfl fun a ha ↦ ?_
        have hle : a ≤ n := Nat.lt_succ_iff.mp (mem_range.mp ha)
        have h1 : (a.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
        have h2 : ((n - a).factorial : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - a))
        have hchoose : (n.choose a : ℂ) * (a.factorial : ℂ) * ((n - a).factorial : ℂ) =
            (n.factorial : ℂ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
        rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero h1 h2) hfac]
        calc
          x ^ a * y ^ (n - a) * (n.factorial : ℂ)
            = x ^ a * y ^ (n - a) *
                ((n.choose a : ℂ) * (a.factorial : ℂ) * ((n - a).factorial : ℂ)) := by
              rw [hchoose]
          _ = x ^ a * y ^ (n - a) * (n.choose a : ℂ) *
                ((a.factorial : ℂ) * ((n - a).factorial : ℂ)) := by ring
    _ = (∑ a ∈ range (n + 1), x ^ a * y ^ (n - a) * (n.choose a : ℂ)) / (n.factorial : ℂ) := by
        rw [← sum_div]

/-- **Multiplicative functional equation for $\exp(\lambda, x)$** (Equations (2.11) and (B.2)):
$\exp(\lambda, x) \cdot \exp(\lambda, y) = \exp(\lambda, x + y)$ for all $x, y \in \mathbb{R}$. -/
@[simp, grind =]
theorem expMatrix_mul (k : ℕ) (lam : ℂ) (x y : ℝ) :
    expMatrix k lam x * expMatrix k lam y = expMatrix k lam (x + y) := by
  ext i j
  rw [Matrix.mul_apply, expMatrix_apply]
  by_cases hij : (i : ℕ) ≤ (j : ℕ)
  · simp only [hij, ↓reduceIte]
    let n : ℕ := (j : ℕ) - (i : ℕ)
    let S : Finset (Fin k) := univ.filter fun m : Fin k ↦ (i : ℕ) ≤ (m : ℕ) ∧ (m : ℕ) ≤ (j : ℕ)
    have hfilter :
        (∑ m : Fin k, expMatrix k lam x i m * expMatrix k lam y m j) =
        ∑ m ∈ S, expMatrix k lam x i m * expMatrix k lam y m j := by
      symm
      refine sum_subset (subset_univ S) fun m _ hm ↦ ?_
      simp only [S, mem_filter, mem_univ, true_and, not_and_or] at hm
      rcases hm with h1 | h2
      · simp [expMatrix_apply, h1]
      · simp [expMatrix_apply, h2]
    have hsum :
        (∑ m ∈ S, expMatrix k lam x i m * expMatrix k lam y m j) =
        ∑ a ∈ range (n + 1),
          (Complex.exp (lam * (x : ℂ)) * ((x : ℂ) ^ a / (a.factorial : ℂ))) *
          (Complex.exp (lam * (y : ℂ)) * ((y : ℂ) ^ (n - a) / ((n - a).factorial : ℂ))) := by
      symm
      refine sum_bij'
        (fun a ha ↦ ⟨(i : ℕ) + a, by
          have : a ≤ n := Nat.lt_succ_iff.mp (mem_range.mp ha)
          omega⟩)
        (fun m _ ↦ (m : ℕ) - (i : ℕ))
        (fun a ha ↦ by
          have : a ≤ n := Nat.lt_succ_iff.mp (mem_range.mp ha)
          simp only [S, mem_filter, mem_univ, true_and]
          omega)
        (fun m hm ↦ by
          simp only [S, mem_filter, mem_univ, true_and] at hm
          rw [mem_range]
          omega)
        (fun a _ ↦ by dsimp; omega)
        (fun m hm ↦ Fin.ext (by
          simp only [S, mem_filter, mem_univ, true_and] at hm
          dsimp
          omega))
        (fun a ha ↦ by
          have ha_le : a ≤ n := Nat.lt_succ_iff.mp (mem_range.mp ha)
          have h1 : (i : ℕ) ≤ (i : ℕ) + a := Nat.le_add_right _ _
          have h2 : (i : ℕ) + a ≤ (j : ℕ) := by omega
          simp only [expMatrix_apply, h1, h2, ↓reduceIte]
          have hsub1 : (i : ℕ) + a - (i : ℕ) = a := Nat.add_sub_cancel_left _ _
          have hsub2 : (j : ℕ) - ((i : ℕ) + a) = n - a := by omega
          rw [hsub1, hsub2])
    rw [hfilter, hsum]
    have hfactor :
        (∑ a ∈ range (n + 1),
          (Complex.exp (lam * (x : ℂ)) * ((x : ℂ) ^ a / (a.factorial : ℂ))) *
          (Complex.exp (lam * (y : ℂ)) * ((y : ℂ) ^ (n - a) / ((n - a).factorial : ℂ)))) =
        (Complex.exp (lam * (x : ℂ)) * Complex.exp (lam * (y : ℂ))) *
        ∑ a ∈ range (n + 1),
          ((x : ℂ) ^ a / (a.factorial : ℂ)) *
          ((y : ℂ) ^ (n - a) / ((n - a).factorial : ℂ)) := by
      rw [mul_sum]
      refine sum_congr rfl fun a _ ↦ by ring
    rw [hfactor, ← Complex.exp_add, sum_pow_div_factorial_eq]
    push_cast
    rw [← mul_add]
  · simp only [hij, ↓reduceIte]
    refine sum_eq_zero fun m _ ↦ ?_
    simp only [expMatrix_apply]
    by_cases h1 : (i : ℕ) ≤ (m : ℕ)
    · have h2 : ¬ ((m : ℕ) ≤ (j : ℕ)) := by omega
      simp [h1, h2]
    · simp [h1]

theorem expMatrix_neg_mul (k : ℕ) (lam : ℂ) (x : ℝ) :
    expMatrix k lam (-x) * expMatrix k lam x = 1 := by
  rw [expMatrix_mul, neg_add_cancel, expMatrix_zero]

theorem mul_expMatrix_neg (k : ℕ) (lam : ℂ) (x : ℝ) :
    expMatrix k lam x * expMatrix k lam (-x) = 1 := by
  rw [expMatrix_mul, add_neg_cancel, expMatrix_zero]

/-- The superdiagonal nilpotent shift matrix $N \in \mathbb{C}^{k \times k}$ with $N_{i, j} = 1$
if $j = i + 1$ and $0$ otherwise. -/
def nilpotentShift (k : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun (i j : Fin k) ↦ if (i : ℕ) + 1 = (j : ℕ) then 1 else 0

theorem nilpotentShift_def (k : ℕ) :
    nilpotentShift k = Matrix.of fun (i j : Fin k) ↦ if (i : ℕ) + 1 = (j : ℕ) then 1 else 0 :=
  rfl

@[simp, grind =]
theorem nilpotentShift_apply (k : ℕ) (i j : Fin k) :
    nilpotentShift k i j = if (i : ℕ) + 1 = (j : ℕ) then 1 else 0 := rfl

/-- The $m$-th matrix power of `nilpotentShift k` has $(i, j)$-entry $1$ if $i + m = j$ and $0$
otherwise. -/
@[simp, grind =]
theorem nilpotentShift_pow_apply (k m : ℕ) (i j : Fin k) :
    (nilpotentShift k ^ m) i j = if (i : ℕ) + m = (j : ℕ) then 1 else 0 := by
  induction m generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply, Nat.add_zero]
    by_cases h : i = j
    · subst h; simp
    · have hval : (i : ℕ) ≠ (j : ℕ) := fun hv ↦ h (Fin.ext hv)
      simp [h, hval]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp only [ih, nilpotentShift_apply]
    by_cases hij : (i : ℕ) + (m + 1) = (j : ℕ)
    · simp only [hij, ↓reduceIte]
      have hlt : (i : ℕ) + m < k := by omega
      let mid : Fin k := ⟨(i : ℕ) + m, hlt⟩
      rw [sum_eq_single mid]
      · have h1 : (i : ℕ) + m = (mid : ℕ) := rfl
        have h2 : (mid : ℕ) + 1 = (j : ℕ) := by dsimp [mid]; omega
        simp [h1, h2]
      · intro b _ hb
        have h1 : (i : ℕ) + m ≠ (b : ℕ) := fun hv ↦ hb (Fin.ext hv.symm)
        simp [h1]
      · intro hmem; exact (hmem (mem_univ mid)).elim
    · simp only [hij, ↓reduceIte]
      refine sum_eq_zero fun b _ ↦ ?_
      by_cases h1 : (i : ℕ) + m = (b : ℕ)
      · have h2 : (b : ℕ) + 1 ≠ (j : ℕ) := by omega
        simp [h1, h2]
      · simp [h1]

/-- The $k \times k$ Jordan block $J_\lambda = \lambda \mathbf{I}_k + N$ from Appendix B. -/
def jordanMatrix (k : ℕ) (lam : ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  lam • (1 : Matrix (Fin k) (Fin k) ℂ) + nilpotentShift k

theorem jordanMatrix_def (k : ℕ) (lam : ℂ) :
    jordanMatrix k lam = lam • (1 : Matrix (Fin k) (Fin k) ℂ) + nilpotentShift k := rfl

@[simp, grind =]
theorem jordanMatrix_apply (k : ℕ) (lam : ℂ) (i j : Fin k) :
    jordanMatrix k lam i j =
      (if i = j then lam else 0) + (if (i : ℕ) + 1 = (j : ℕ) then 1 else 0) := by
  simp [jordanMatrix_def, Matrix.one_apply]

/-- Appendix B representation:
$\exp(\lambda, x) = e^{\lambda x} \sum_{m=0}^{k-1} \frac{x^m}{m!} N^m$
equals the matrix exponential $\exp(x J_\lambda)$. -/
theorem expMatrix_eq_exp_smul_sum_nilpotentShift (k : ℕ) (lam : ℂ) (x : ℝ) :
    expMatrix k lam x =
      Complex.exp (lam * (x : ℂ)) •
        ∑ m ∈ range k, ((x : ℂ) ^ m / (m.factorial : ℂ)) • (nilpotentShift k ^ m) := by
  ext i j
  simp only [expMatrix_apply, Matrix.smul_apply, Matrix.sum_apply, nilpotentShift_pow_apply,
    smul_eq_mul]
  rw [mul_sum]
  by_cases hij : (i : ℕ) ≤ (j : ℕ)
  · simp only [hij, ↓reduceIte]
    have hlt : (j : ℕ) - (i : ℕ) < k := by omega
    rw [sum_eq_single ((j : ℕ) - (i : ℕ))]
    · have hadd : (i : ℕ) + ((j : ℕ) - (i : ℕ)) = (j : ℕ) := Nat.add_sub_of_le hij
      simp [hadd]
    · intro m _ hm
      have hne : (i : ℕ) + m ≠ (j : ℕ) := by omega
      simp [hne]
    · intro hmem
      exact (hmem (mem_range.mpr hlt)).elim
  · simp only [hij, ↓reduceIte]
    symm
    refine sum_eq_zero fun m _ ↦ ?_
    have hne : (i : ℕ) + m ≠ (j : ℕ) := by omega
    simp [hne]

theorem nilpotentShift_pow_eq_zero {k m : ℕ} (hm : k ≤ m) :
    nilpotentShift k ^ m = 0 := by
  ext i j
  rw [nilpotentShift_pow_apply, Matrix.zero_apply]
  have hj : (j : ℕ) < k := j.2
  have hne : (i : ℕ) + m ≠ (j : ℕ) := by omega
  simp [hne]

/-- **Matrix exponential representation (Appendix B, line 1151)**:
$\exp(\lambda, x) = \exp(x J_\lambda)$ via `NormedSpace.exp`. -/
theorem expMatrix_eq_normedSpaceExp (k : ℕ) (lam : ℂ) (x : ℝ) :
    expMatrix k lam x = NormedSpace.exp ((x : ℂ) • jordanMatrix k lam) := by
  rw [expMatrix_eq_exp_smul_sum_nilpotentShift, jordanMatrix_def, smul_add, smul_smul,
    mul_comm (x : ℂ) lam]
  have hcomm : Commute ((lam * (x : ℂ)) • (1 : Matrix (Fin k) (Fin k) ℂ))
      ((x : ℂ) • nilpotentShift k) :=
    ((Commute.one_left _).smul_left _).smul_right _
  rw [Matrix.exp_add_of_commute _ _ hcomm]
  have h1 : NormedSpace.exp ((lam * (x : ℂ)) • (1 : Matrix (Fin k) (Fin k) ℂ)) =
      Complex.exp (lam * (x : ℂ)) • (1 : Matrix (Fin k) (Fin k) ℂ) := by
    have hdiag : (lam * (x : ℂ)) • (1 : Matrix (Fin k) (Fin k) ℂ) =
        Matrix.diagonal (fun _ : Fin k ↦ lam * (x : ℂ)) := by
      ext i j
      simp [Matrix.diagonal_apply, Matrix.one_apply]
    rw [hdiag, Matrix.exp_diagonal]
    have hexp_fn : NormedSpace.exp (fun _ : Fin k ↦ lam * (x : ℂ)) =
        fun _ : Fin k ↦ Complex.exp (lam * (x : ℂ)) := by
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℚ, NormedSpace.exp_eq_tsum ℚ]
      dsimp only
      have hpi : HasSum
          (fun n : ℕ ↦ (n.factorial : ℚ)⁻¹ • (fun _ : Fin k ↦ lam * (x : ℂ)) ^ n)
          (fun _ : Fin k ↦ ∑' n : ℕ, (n.factorial : ℚ)⁻¹ • (lam * (x : ℂ)) ^ n) :=
        Pi.hasSum.mpr fun _ ↦ by
          have hs := (NormedSpace.expSeries_summable (𝕂 := ℚ) (lam * (x : ℂ))).hasSum
          simpa only [NormedSpace.expSeries_apply_eq, Pi.smul_apply, Pi.pow_apply] using hs
      exact hpi.tsum_eq
    rw [hexp_fn]
    ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply]
  have h2 : NormedSpace.exp ((x : ℂ) • nilpotentShift k) =
      ∑ m ∈ range k, ((x : ℂ) ^ m / (m.factorial : ℂ)) • (nilpotentShift k ^ m) := by
    rw [NormedSpace.exp_eq_tsum ℚ]
    dsimp only
    rw [tsum_eq_sum (s := range k)]
    · refine sum_congr rfl fun m _ ↦ ?_
      rw [smul_pow]
      ext i j
      simp [div_eq_inv_mul, smul_eq_mul, Rat.smul_def]
    · intro m hm
      rw [mem_range, not_lt] at hm
      rw [smul_pow, nilpotentShift_pow_eq_zero hm, smul_zero, smul_zero]
  rw [h1, h2, Matrix.smul_mul, Matrix.one_mul]

/-- Entrywise differential equation $\frac{\mathrm{d}}{\mathrm{d}x} \exp(\lambda, x) =
J_\lambda \exp(\lambda, x)$ relating $\exp(\lambda, x)$ to the Jordan matrix $J_\lambda$
(Appendix B). -/
theorem hasDerivAt_expMatrix_apply (k : ℕ) (lam : ℂ) (x : ℝ) (i j : Fin k) :
    HasDerivAt (fun t : ℝ ↦ expMatrix k lam t i j)
      ((jordanMatrix k lam * expMatrix k lam x) i j) x := by
  have hcast : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (lam * (t : ℂ)))
      (Complex.exp (lam * (x : ℂ)) * lam) x := by
    simpa only [mul_one] using ((hcast.const_mul lam).cexp)
  have hjordan : (jordanMatrix k lam * expMatrix k lam x) i j =
      lam * expMatrix k lam x i j +
        if h : (i : ℕ) + 1 < k then expMatrix k lam x ⟨(i : ℕ) + 1, h⟩ j else 0 := by
    rw [jordanMatrix_def, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
    congr 1
    by_cases h : (i : ℕ) + 1 < k
    · simp only [h, ↓reduceDIte]
      rw [sum_eq_single ⟨(i : ℕ) + 1, h⟩]
      · simp [nilpotentShift_apply]
      · intro m _ hm
        have hne : (i : ℕ) + 1 ≠ (m : ℕ) := fun hv ↦ hm (Fin.ext hv.symm)
        simp [nilpotentShift_apply, hne]
      · intro hmem; exact (hmem (mem_univ _)).elim
    · simp only [h, ↓reduceDIte]
      refine sum_eq_zero fun m _ ↦ ?_
      have hne : (i : ℕ) + 1 ≠ (m : ℕ) := by omega
      simp [nilpotentShift_apply, hne]
  rw [hjordan]
  by_cases hij : (i : ℕ) ≤ (j : ℕ)
  · rcases eq_or_lt_of_le hij with heq | hlt
    · have hfeq : i = j := Fin.ext heq
      subst hfeq
      have hfn : (fun t : ℝ ↦ expMatrix k lam t i i) =
          fun t : ℝ ↦ Complex.exp (lam * (t : ℂ)) := by
        ext t
        rw [expMatrix_apply_of_le lam t le_rfl]
        simp
      rw [hfn]
      have hnext : (if h : (i : ℕ) + 1 < k then expMatrix k lam x ⟨(i : ℕ) + 1, h⟩ i else 0) =
          0 := by
        split_ifs with h
        · exact expMatrix_apply_of_gt lam x (Nat.lt_succ_self _)
        · rfl
      rw [hnext, add_zero, expMatrix_apply_of_le lam x le_rfl]
      simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      rw [mul_comm lam]
      exact hexp
    · let m : ℕ := (j : ℕ) - (i : ℕ) - 1
      have hm1 : (j : ℕ) - (i : ℕ) = m + 1 := by omega
      have hfn : (fun t : ℝ ↦ expMatrix k lam t i j) =
          fun t : ℝ ↦ Complex.exp (lam * (t : ℂ)) *
            ((t : ℂ) ^ (m + 1) / ((m + 1).factorial : ℂ)) := by
        ext t
        rw [expMatrix_apply_of_le lam t hij, hm1]
      rw [hfn]
      have hpow : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (m + 1) / ((m + 1).factorial : ℂ))
          ((x : ℂ) ^ m / (m.factorial : ℂ)) x := by
        have hp : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (m + 1))
            (((m + 1 : ℕ) : ℂ) * (x : ℂ) ^ m) x := by
          simpa using (hasDerivAt_pow (m + 1) x).ofReal_comp
        have hdiv := hp.div_const ((m + 1).factorial : ℂ)
        convert hdiv using 1
        have hfac : ((m + 1).factorial : ℂ) = ((m + 1 : ℕ) : ℂ) * (m.factorial : ℂ) := by
          exact_mod_cast Nat.factorial_succ m
        have hm0 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        rw [hfac, mul_div_mul_left _ _ hm0]
      have hprod := hexp.mul hpow
      have hlt_k : (i : ℕ) + 1 < k := by omega
      have hle_next : ((⟨(i : ℕ) + 1, hlt_k⟩ : Fin k) : ℕ) ≤ (j : ℕ) := by dsimp; omega
      have hsub_next : (j : ℕ) - ((⟨(i : ℕ) + 1, hlt_k⟩ : Fin k) : ℕ) = m := by dsimp; omega
      simp only [hlt_k, ↓reduceDIte]
      rw [expMatrix_apply_of_le lam x hij, expMatrix_apply_of_le lam x hle_next, hm1, hsub_next]
      convert hprod using 1
      ring
  · have hfn : (fun t : ℝ ↦ expMatrix k lam t i j) = fun _ ↦ 0 := by
      ext t; simp [expMatrix_apply, hij]
    rw [hfn, expMatrix_apply_of_gt lam x (not_le.mp hij), mul_zero, zero_add]
    have hnext : (if h : (i : ℕ) + 1 < k then expMatrix k lam x ⟨(i : ℕ) + 1, h⟩ j else 0) = 0 := by
      split_ifs with h
      · exact expMatrix_apply_of_gt lam x (by dsimp; omega)
      · rfl
    rw [hnext]
    exact hasDerivAt_const x 0

/-! ### 2. Hilbert–Schmidt norm, submultiplicativity, and exponential-polynomial decay -/

/-- Squared Hilbert–Schmidt (Frobenius) norm $\|A\|_\mathsf{HS}^2 = \sum_{i, j} |A_{i, j}|^2$. -/
def hsNormSq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : ℝ :=
  ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2

theorem hsNormSq_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    hsNormSq A = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 := rfl

/-- Hilbert–Schmidt norm $\|A\|_\mathsf{HS} = \left(\sum_{i, j} |A_{i, j}|^2\right)^{1/2}$. -/
def hsNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : ℝ :=
  Real.sqrt (hsNormSq A)

theorem hsNorm_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    hsNorm A = Real.sqrt (hsNormSq A) := rfl

/-- `hsNorm` coincides with Mathlib's Frobenius matrix norm `Matrix.Norms.Frobenius`. -/
theorem hsNorm_eq_frobenius_norm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    hsNorm A = @norm (Matrix m n ℂ) Matrix.frobeniusSeminormedAddCommGroup.toNorm A := by
  let _ : SeminormedAddCommGroup (Matrix m n ℂ) := Matrix.frobeniusSeminormedAddCommGroup
  rw [hsNorm_def, hsNormSq_def, Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  norm_num

theorem hsNormSq_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ hsNormSq A :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _

theorem hsNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ hsNorm A :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem hsNormSq_zero {m n : Type*} [Fintype m] [Fintype n] :
    hsNormSq (0 : Matrix m n ℂ) = 0 := by
  simp [hsNormSq_def]

@[simp, grind =]
theorem hsNorm_zero {m n : Type*} [Fintype m] [Fintype n] :
    hsNorm (0 : Matrix m n ℂ) = 0 := by
  simp [hsNorm_def]

@[simp, grind =]
theorem sq_hsNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    (hsNorm A) ^ 2 = hsNormSq A :=
  Real.sq_sqrt (hsNormSq_nonneg A)

theorem norm_entry_le_hsNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ)
    (i : m) (j : n) : ‖A i j‖ ≤ hsNorm A := by
  rw [hsNorm_def, ← Real.sqrt_sq (norm_nonneg (A i j))]
  refine Real.sqrt_le_sqrt ?_
  have h1 : ‖A i j‖ ^ 2 ≤ ∑ j' : n, ‖A i j'‖ ^ 2 :=
    single_le_sum (f := fun j' : n ↦ ‖A i j'‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ j)
  exact h1.trans
    (single_le_sum (f := fun i' : m ↦ ∑ j' : n, ‖A i' j'‖ ^ 2)
      (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (mem_univ i))

/-- Submultiplicativity of the squared Hilbert–Schmidt norm:
$\|A B\|_\mathsf{HS}^2 \le \|A\|_\mathsf{HS}^2 \|B\|_\mathsf{HS}^2$. -/
theorem hsNormSq_mul_le {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    (A : Matrix l m ℂ) (B : Matrix m n ℂ) :
    hsNormSq (A * B) ≤ hsNormSq A * hsNormSq B := by
  simp only [hsNormSq_def, Matrix.mul_apply]
  calc
    (∑ i : l, ∑ j : n, ‖∑ k : m, A i k * B k j‖ ^ 2)
      ≤ ∑ i : l, ∑ j : n, (∑ k : m, ‖A i k‖ * ‖B k j‖) ^ 2 := by
        refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
        have hle : ‖∑ k : m, A i k * B k j‖ ≤ ∑ k : m, ‖A i k‖ * ‖B k j‖ := by
          refine (norm_sum_le _ _).trans ?_
          simp_rw [norm_mul]
          exact le_rfl
        exact sq_le_sq' (by linarith [norm_nonneg (∑ k : m, A i k * B k j)]) hle
    _ ≤ ∑ i : l, ∑ j : n, (∑ k : m, ‖A i k‖ ^ 2) * (∑ k : m, ‖B k j‖ ^ 2) := by
        refine sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ ?_
        exact sum_mul_sq_le_sq_mul_sq univ (fun k ↦ ‖A i k‖) (fun k ↦ ‖B k j‖)
    _ = (∑ i : l, ∑ k : m, ‖A i k‖ ^ 2) * (∑ k : m, ∑ j : n, ‖B k j‖ ^ 2) := by
        simp_rw [← mul_sum, ← sum_mul]
        rw [sum_comm (s := univ) (t := univ) (f := fun j k ↦ ‖B k j‖ ^ 2)]

/-- Submultiplicativity of the Hilbert–Schmidt norm (Proof of Theorem 2.3, line 1027):
$\|A B\|_\mathsf{HS} \le \|A\|_\mathsf{HS} \|B\|_\mathsf{HS}$. -/
theorem hsNorm_mul_le {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    (A : Matrix l m ℂ) (B : Matrix m n ℂ) :
    hsNorm (A * B) ≤ hsNorm A * hsNorm B := by
  rw [hsNorm_def, hsNorm_def, hsNorm_def, ← Real.sqrt_mul (hsNormSq_nonneg A)]
  exact Real.sqrt_le_sqrt (hsNormSq_mul_le A B)

/-- Bilinear form bound $|x A y| \le \|x\|_2 \|y\|_2 \|A\|_\mathsf{HS}$ used in Proof of
Theorem 2.3 (lines 1046–1075). -/
theorem norm_bilinear_le_hsNorm {m n : Type*} [Fintype m] [Fintype n]
    (x : m → ℂ) (A : Matrix m n ℂ) (y : n → ℂ) :
    ‖∑ i : m, ∑ j : n, x i * A i j * y j‖ ≤
      Real.sqrt (∑ i : m, ‖x i‖ ^ 2) * Real.sqrt (∑ j : n, ‖y j‖ ^ 2) * hsNorm A := by
  have h1 : ‖∑ i : m, ∑ j : n, x i * A i j * y j‖ ^ 2 ≤
      (∑ i : m, ‖x i‖ ^ 2) * (∑ j : n, ‖y j‖ ^ 2) * hsNormSq A := by
    calc
      ‖∑ i : m, ∑ j : n, x i * A i j * y j‖ ^ 2
        ≤ (∑ i : m, ‖x i‖ * ‖∑ j : n, A i j * y j‖) ^ 2 := by
          have hle : ‖∑ i : m, ∑ j : n, x i * A i j * y j‖ ≤
              ∑ i : m, ‖x i‖ * ‖∑ j : n, A i j * y j‖ := by
            calc
              ‖∑ i : m, ∑ j : n, x i * A i j * y j‖
                ≤ ∑ i : m, ‖∑ j : n, x i * A i j * y j‖ := norm_sum_le _ _
              _ = ∑ i : m, ‖x i‖ * ‖∑ j : n, A i j * y j‖ := by
                refine sum_congr rfl fun i _ ↦ ?_
                have : (∑ j : n, x i * A i j * y j) = x i * ∑ j : n, A i j * y j := by
                  rw [mul_sum]; refine sum_congr rfl fun j _ ↦ by ring
                rw [this, norm_mul]
          exact sq_le_sq' (by linarith [norm_nonneg (∑ i : m, ∑ j : n, x i * A i j * y j)]) hle
      _ ≤ (∑ i : m, ‖x i‖ ^ 2) * ∑ i : m, ‖∑ j : n, A i j * y j‖ ^ 2 :=
          sum_mul_sq_le_sq_mul_sq univ (fun i ↦ ‖x i‖) (fun i ↦ ‖∑ j : n, A i j * y j‖)
      _ ≤ (∑ i : m, ‖x i‖ ^ 2) *
            ∑ i : m, (∑ j : n, ‖A i j‖ ^ 2) * (∑ j : n, ‖y j‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ ?_)
            (sum_nonneg fun _ _ ↦ sq_nonneg _)
          calc
            ‖∑ j : n, A i j * y j‖ ^ 2
              ≤ (∑ j : n, ‖A i j‖ * ‖y j‖) ^ 2 := by
                have hle : ‖∑ j : n, A i j * y j‖ ≤ ∑ j : n, ‖A i j‖ * ‖y j‖ := by
                  refine (norm_sum_le _ _).trans ?_
                  simp_rw [norm_mul]; exact le_rfl
                exact sq_le_sq' (by linarith [norm_nonneg (∑ j : n, A i j * y j)]) hle
            _ ≤ (∑ j : n, ‖A i j‖ ^ 2) * (∑ j : n, ‖y j‖ ^ 2) :=
                sum_mul_sq_le_sq_mul_sq univ (fun j ↦ ‖A i j‖) (fun j ↦ ‖y j‖)
      _ = (∑ i : m, ‖x i‖ ^ 2) * (∑ j : n, ‖y j‖ ^ 2) * hsNormSq A := by
          rw [← sum_mul, hsNormSq_def]; ring
  rw [← Real.sqrt_sq (norm_nonneg _), hsNorm_def,
    ← Real.sqrt_mul (sum_nonneg fun _ _ ↦ sq_nonneg _),
    ← Real.sqrt_mul (mul_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _)
      (sum_nonneg fun _ _ ↦ sq_nonneg _))]
  exact Real.sqrt_le_sqrt h1

/-- Pointwise bound on the entries of $\exp(\lambda, -s)$ for $s \ge 0$ by
$e^{-\mathrm{Re}(\lambda) s} s^{j - i} / (j - i)!$. -/
theorem norm_expMatrix_neg_apply {k : ℕ} (lam : ℂ) {s : ℝ} (hs : 0 ≤ s) (i j : Fin k) :
    ‖expMatrix k lam (-s) i j‖ =
      if (i : ℕ) ≤ (j : ℕ) then
        Real.exp (-lam.re * s) * (s ^ ((j : ℕ) - (i : ℕ)) / (((j : ℕ) - (i : ℕ)).factorial : ℝ))
      else 0 := by
  rw [expMatrix_apply]
  split_ifs with hij
  · rw [norm_mul, Complex.norm_exp, norm_div, norm_pow]
    have hre : (lam * ((-s : ℝ) : ℂ)).re = -lam.re * s := by simp [mul_comm]
    have hns : ‖((-s : ℝ) : ℂ)‖ = s := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hs]
    have hfac : ‖((((j : ℕ) - (i : ℕ)).factorial : ℕ) : ℂ)‖ =
        (((j : ℕ) - (i : ℕ)).factorial : ℝ) := Complex.norm_natCast _
    rw [hre, hns, hfac]
  · exact norm_zero

private lemma pow_div_factorial_le_exp_mul (m : ℕ) {δ s : ℝ} (hδ : 0 < δ) (hs : 0 ≤ s) :
    s ^ m / (m.factorial : ℝ) ≤ (1 / δ) ^ m * Real.exp (δ * s) := by
  have h1 : (δ * s) ^ m / (m.factorial : ℝ) ≤ Real.exp (δ * s) :=
    Real.pow_div_factorial_le_exp (δ * s) (mul_nonneg hδ.le hs) m
  have hδm : 0 < δ ^ m := pow_pos hδ m
  have h2 : s ^ m / (m.factorial : ℝ) = (1 / δ) ^ m * ((δ * s) ^ m / (m.factorial : ℝ)) := by
    rw [mul_pow, one_div, inv_pow]
    field_simp [hδm.ne']
  rw [h2]
  exact mul_le_mul_of_nonneg_left h1 (pow_nonneg (by positivity) m)

/-- **Exponential-polynomial decay bound for $\|\exp(\lambda, -s)\|_\mathsf{HS}^q$**
(Proof of Theorem 2.3, lines 1077–1080): for every $k \in \mathbb{N}$, $\lambda \in \mathbb{C}$,
$q > 0$, and $\delta > 0$, there exists $C_\delta > 0$ such that for all $s \ge 0$,
$\|\exp(\lambda, -s)\|_\mathsf{HS}^q \le C_\delta e^{-q (\mathrm{Re}(\lambda) - \delta) s}$. -/
theorem exists_hsNorm_expMatrix_neg_rpow_le (k : ℕ) (lam : ℂ) {q δ : ℝ}
    (hq : 0 < q) (hδ : 0 < δ) :
    ∃ C > 0, ∀ s : ℝ, 0 ≤ s →
      (hsNorm (expMatrix k lam (-s))) ^ q ≤ C * Real.exp (-q * (lam.re - δ) * s) := by
  let M : ℝ := 1 + ∑ i : Fin k, ∑ j : Fin k, ((1 / δ) ^ ((j : ℕ) - (i : ℕ))) ^ 2
  have hM_pos : 0 < M := by
    dsimp [M]
    positivity
  refine ⟨M ^ (q / 2), Real.rpow_pos_of_pos hM_pos _, fun s hs ↦ ?_⟩
  have hsq : hsNormSq (expMatrix k lam (-s)) ≤
      M * (Real.exp (-(lam.re - δ) * s)) ^ 2 := by
    rw [hsNormSq_def]
    have hterm :
        (∑ i : Fin k, ∑ j : Fin k, ‖expMatrix k lam (-s) i j‖ ^ 2) ≤
        (∑ i : Fin k, ∑ j : Fin k, ((1 / δ) ^ ((j : ℕ) - (i : ℕ))) ^ 2) *
          (Real.exp (-(lam.re - δ) * s)) ^ 2 := by
      rw [sum_mul]
      refine sum_le_sum fun i _ ↦ ?_
      rw [sum_mul]
      refine sum_le_sum fun j _ ↦ ?_
      rw [norm_expMatrix_neg_apply lam hs i j]
      split_ifs with hij
      · have hle := pow_div_factorial_le_exp_mul ((j : ℕ) - (i : ℕ)) hδ hs
        have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-lam.re * s)).le
        have hexp_eq : Real.exp (-lam.re * s) *
            ((1 / δ) ^ ((j : ℕ) - (i : ℕ)) * Real.exp (δ * s)) =
            (1 / δ) ^ ((j : ℕ) - (i : ℕ)) * Real.exp (-(lam.re - δ) * s) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          ring
        rw [hexp_eq] at hmul
        have hnn : 0 ≤ Real.exp (-lam.re * s) *
            (s ^ ((j : ℕ) - (i : ℕ)) / (((j : ℕ) - (i : ℕ)).factorial : ℝ)) :=
          mul_nonneg (Real.exp_pos _).le
            (div_nonneg (pow_nonneg hs _) (Nat.cast_nonneg _))
        have hsq_le : (Real.exp (-lam.re * s) *
            (s ^ ((j : ℕ) - (i : ℕ)) / (((j : ℕ) - (i : ℕ)).factorial : ℝ))) ^ 2 ≤
            ((1 / δ) ^ ((j : ℕ) - (i : ℕ)) * Real.exp (-(lam.re - δ) * s)) ^ 2 :=
          sq_le_sq' (by linarith) hmul
        exact hsq_le.trans_eq (mul_pow _ _ 2)
      · rw [zero_pow two_ne_zero]
        exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hM_le : (∑ i : Fin k, ∑ j : Fin k, ((1 / δ) ^ ((j : ℕ) - (i : ℕ))) ^ 2) ≤ M := by
      dsimp [M]; linarith
    exact hterm.trans (mul_le_mul_of_nonneg_right hM_le (sq_nonneg _))
  have hnorm_le : hsNorm (expMatrix k lam (-s)) ≤
      Real.sqrt M * Real.exp (-(lam.re - δ) * s) := by
    rw [hsNorm_def, ← Real.sqrt_sq (Real.exp_pos _).le, ← Real.sqrt_mul hM_pos.le]
    exact Real.sqrt_le_sqrt hsq
  calc
    (hsNorm (expMatrix k lam (-s))) ^ q
      ≤ (Real.sqrt M * Real.exp (-(lam.re - δ) * s)) ^ q :=
        Real.rpow_le_rpow (hsNorm_nonneg _) hnorm_le hq.le
    _ = (Real.sqrt M) ^ q * (Real.exp (-(lam.re - δ) * s)) ^ q :=
        Real.mul_rpow (Real.sqrt_nonneg _) (Real.exp_pos _).le
    _ = M ^ (q / 2) * Real.exp (-q * (lam.re - δ) * s) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hM_pos.le,
          show (1 / 2 : ℝ) * q = q / 2 by ring, ← Real.exp_mul]
        congr 2
        ring

end Papers.arxiv_2507_21887
