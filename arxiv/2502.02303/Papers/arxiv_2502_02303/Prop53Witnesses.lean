module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Onisk, Malena Sabaté Landman,
   "Iterative Refinement and Flexible Iteratively Reweighed Solvers for Linear Inverse Problems
   with Sparse Solutions", arXiv:2502.02303v1, https://arxiv.org/abs/2502.02303. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02303.ConvergenceTheory

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Proposition 5.3 Counterexamples and Joint Non-Vacuity Witnesses (`arXiv:2502.02303v1`)

Formalization under standard Lean axioms of the compiling finite-dimensional counterexamples
establishing necessity of each sharpened Proposition 5.3 hypothesis in Onisk and Sabaté Landman
(`arXiv:2502.02303v1`), together with concrete intended-domain non-vacuity witnesses:

1. **Necessity of added Proposition 5.3 hypotheses**:
   - `exists_lam_zero_nonUnique_irnTrueSmoothedObj_fin_two` ($\lambda = 0$ yields non-unique
     global minimizers of `irnTrueSmoothedObj` despite $\ker(A) \cap \ker(L) = \bot$).
   - `exists_subone_nonUnique_irnTrueSmoothedObj_fin_two` ($p = 1/2 < 1$ on an invertible
     $2 \times 2$ system yields at least two distinct global minimizers of `irnTrueSmoothedObj`).
   - `exists_irFgmres_lucky_breakdown_not_converge_to_min` (square IR-FGMRES lucky breakdown on
     $A = L = I_2, b = (1, 2)^\top$) and
     `exists_irFlsqr_underdetermined_not_converge_to_min` (underdetermined IR-FLSQR on $1 \times 2$
     $A = [1\;\; 2], L = I_2, b = [1]$): $\forall k, \mathrm{range}(Z_k) \ne \top$ and $x_k$ stays
     in a strict 1D subspace that cannot contain the global minimizer of `irnTrueSmoothedObj`.
2. **Non-vacuity (`n ≥ 2`) & Gaussian deblurring joint check**:
   `exists_irFgmres_and_irFlsqr_unrestarted_range_top_fin_two` and
   `gaussianBlur_three_joint_nonvacuity` (exercising a genuinely restarted `cirFgmresRun` using
   `cirFgmresRestartInit` and `cirFgmresStep`).

## Main declarations

- `Papers.«arxiv-2502.02303».exists_lam_zero_nonUnique_irnTrueSmoothedObj_fin_two`,
  `Papers.«arxiv-2502.02303».exists_subone_nonUnique_irnTrueSmoothedObj_fin_two`,
  `Papers.«arxiv-2502.02303».exists_irFgmres_lucky_breakdown_not_converge_to_min`,
  `Papers.«arxiv-2502.02303».exists_irFlsqr_underdetermined_not_converge_to_min`.
- `Papers.«arxiv-2502.02303».exists_irFgmres_and_irFlsqr_unrestarted_range_top_fin_two`,
  `Papers.«arxiv-2502.02303».gaussianBlur_three_joint_nonvacuity`.

## Source correspondence

- `main_final.tex`, Section `\label{sec:theory}`
  (Proposition 5.3) and Section `\label{sec:numerics}` (§6.1).

-/

@[expose] public section

open Filter Matrix Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2502_02303

/-! ### 1. Counterexamples for sharpened Proposition 5.3 hypotheses -/

section Proposition53Counterexamples

/-- **Counterexample for $\lambda = 0$ in Proposition 5.3**: on `Fin 2` with
$A = \mathrm{diag}(1, 0)$, $L = I_2$, $b = 0$, $p = 1$, $\tau = 1$, $\lambda = 0$, we have
$0 < p \le 2$, $\tau \ne 0$, and $\ker(A) \cap \ker(L) = \{0\}$, yet `irnTrueSmoothedObj` has
distinct global minimizers $0$ and $e_1 = (0, 1)^\top$ (failing uniqueness). -/
theorem exists_lam_zero_nonUnique_irnTrueSmoothedObj_fin_two :
    ∃ (A L : Matrix (Fin 2) (Fin 2) ℝ) (b x0 x1 : EuclideanSpace ℝ (Fin 2)),
      LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin = ⊥ ∧
      x0 ≠ x1 ∧
      (∀ z : EuclideanSpace ℝ (Fin 2),
        irnTrueSmoothedObj A b L 0 1 1 x0 ≤ irnTrueSmoothedObj A b L 0 1 1 z) ∧
      (∀ z : EuclideanSpace ℝ (Fin 2),
        irnTrueSmoothedObj A b L 0 1 1 x1 ≤ irnTrueSmoothedObj A b L 0 1 1 z) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  let L : Matrix (Fin 2) (Fin 2) ℝ := 1
  let x0 : EuclideanSpace ℝ (Fin 2) := 0
  let x1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin = ⊥ := by
    have hL : LinearMap.ker L.toEuclideanLin = ⊥ := by simp [L, Matrix.toEuclideanLin]
    simp [hL]
  have hx_ne : x0 ≠ x1 := fun h ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h
    norm_num [x0, x1, EuclideanSpace.single] at h1
  have hAx1 : A.toEuclideanLin x1 = 0 := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
      simp [A, x1, EuclideanSpace.single, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  refine ⟨A, L, 0, x0, x1, hker, hx_ne, fun z ↦ ?_, fun z ↦ ?_⟩ <;>
    simp [irnTrueSmoothedObj_zero_lam, x0, hAx1]

private lemma rpow_quarter_pow_four_ex {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((1 : ℝ) / 4)) ^ 4 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private lemma rpow_quarter_le_of_le_pow_four {x q : ℝ} (hx : 0 ≤ x) (hq : 0 ≤ q)
    (hle : x ≤ q ^ 4) : x ^ ((1 : ℝ) / 4) ≤ q := by
  by_contra hlt; push Not at hlt
  have h4 := pow_lt_pow_left₀ hlt hq (by norm_num : 4 ≠ 0)
  rw [rpow_quarter_pow_four_ex hx] at h4
  linarith

private lemma le_rpow_quarter_of_pow_four_le {q x : ℝ} (_hq : 0 ≤ q) (hx : 0 ≤ x)
    (hle : q ^ 4 ≤ x) : q ≤ x ^ ((1 : ℝ) / 4) := by
  by_contra hlt; push Not at hlt
  have h4 := pow_lt_pow_left₀ hlt (Real.rpow_nonneg hx _) (by norm_num : 4 ≠ 0)
  rw [rpow_quarter_pow_four_ex hx] at h4
  linarith

/-- **Counterexample for $0 < p < 1$ in Proposition 5.3**: on `Fin 2` with the invertible system
$A = \begin{bmatrix} 1 & 1 \\ 1/20 & -1/20 \end{bmatrix}$, $L = I_2$, $b = (4, 0)^\top$,
$\lambda = 1 > 0$, $p = 1/2 \in (0, 1)$, and $\tau = 1/16 \ne 0$, every standing assumption of
Proposition 5.3 holds (`ker A = ⊥`, `ker A ⊓ ker L = ⊥`), yet `irnTrueSmoothedObj` has at
least two distinct global minimizers (since $J(u, v) = J(v, u)$ is symmetric while every diagonal
point $(t, t)$ has strictly larger value than $(4, 0)$). -/
theorem exists_subone_nonUnique_irnTrueSmoothedObj_fin_two :
    ∃ (A L : Matrix (Fin 2) (Fin 2) ℝ) (b x1 x2 : EuclideanSpace ℝ (Fin 2)),
      let lam : ℝ := 1; let p : ℝ := 1 / 2; let tau : ℝ := 1 / 16
      LinearMap.ker A.toEuclideanLin = ⊥ ∧
      LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin = ⊥ ∧
      x1 ≠ x2 ∧
      (∀ z : EuclideanSpace ℝ (Fin 2),
        irnTrueSmoothedObj A b L lam p tau x1 ≤ irnTrueSmoothedObj A b L lam p tau z) ∧
      (∀ z : EuclideanSpace ℝ (Fin 2),
        irnTrueSmoothedObj A b L lam p tau x2 ≤ irnTrueSmoothedObj A b L lam p tau z) := by
  classical
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1 / 20, -1 / 20]]
  let L : Matrix (Fin 2) (Fin 2) ℝ := 1
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4, 0]
  let lam : ℝ := 1; let p : ℝ := 1 / 2; let tau : ℝ := 1 / 16
  have hA_det : A.det = -(1 / 10 : ℝ) := by
    rw [Matrix.det_fin_two]; dsimp [A]; norm_num
  have hkerA : LinearMap.ker A.toEuclideanLin = ⊥ := by
    rw [eq_bot_iff]; intro x hx
    have hA_unit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (by rw [hA_det]; norm_num)
    have hmul : (A⁻¹ * A).toEuclideanLin x = 0 := by
      calc (A⁻¹ * A).toEuclideanLin x = A⁻¹.toEuclideanLin (A.toEuclideanLin x) := by
            simp [Matrix.toEuclideanLin]
        _ = 0 := by rw [hx, map_zero]
    rw [Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA_unit)] at hmul
    simpa [Matrix.toEuclideanLin] using hmul
  have hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin = ⊥ := by
    simp [hkerA]
  have hJ_eval : ∀ x : EuclideanSpace ℝ (Fin 2),
      irnTrueSmoothedObj A b L lam p tau x =
        (x.ofLp 0 + x.ofLp 1 - 4) ^ 2 + (1 / 20 * (x.ofLp 0 - x.ofLp 1)) ^ 2 +
          4 * (((x.ofLp 0) ^ 2 + 1 / 256) ^ ((1 : ℝ) / 4) +
            ((x.ofLp 1) ^ 2 + 1 / 256) ^ ((1 : ℝ) / 4)) := fun x ↦ by
    rw [irnTrueSmoothedObj_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    have hr0 : (A.toEuclideanLin x - b).ofLp 0 = x.ofLp 0 + x.ofLp 1 - 4 := by
      change (A *ᵥ x.ofLp) 0 - b.ofLp 0 = _
      simp [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hr1 : (A.toEuclideanLin x - b).ofLp 1 = 1 / 20 * (x.ofLp 0 - x.ofLp 1) := by
      change (A *ᵥ x.ofLp) 1 - b.ofLp 1 = _
      simp [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    have hL0 : L.toEuclideanLin x 0 = x.ofLp 0 := by simp [L, Matrix.toEuclideanLin]
    have hL1 : L.toEuclideanLin x 1 = x.ofLp 1 := by simp [L, Matrix.toEuclideanLin]
    rw [hr0, hr1, hL0, hL1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    dsimp [lam, p, tau]; norm_num
  have hJ_swap : ∀ u v : ℝ,
      irnTrueSmoothedObj A b L lam p tau (WithLp.toLp 2 ![u, v]) =
        irnTrueSmoothedObj A b L lam p tau (WithLp.toLp 2 ![v, u]) := fun u v ↦ by
    rw [hJ_eval, hJ_eval]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring_nf
  have hJ_40 : irnTrueSmoothedObj A b L lam p tau (WithLp.toLp 2 ![4, 0]) ≤ 954 / 100 := by
    rw [hJ_eval]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : ((4 : ℝ) ^ 2 + 1 / 256) ^ ((1 : ℝ) / 4) ≤ 17 / 8 :=
      rpow_quarter_le_of_le_pow_four (by norm_num) (by norm_num) (by norm_num)
    have h2 : ((0 : ℝ) ^ 2 + 1 / 256) ^ ((1 : ℝ) / 4) ≤ 1 / 4 :=
      rpow_quarter_le_of_le_pow_four (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hJ_diag_gt : ∀ t : ℝ,
      (955 / 100 : ℝ) ≤ irnTrueSmoothedObj A b L lam p tau (WithLp.toLp 2 ![t, t]) := by
    intro t
    rw [hJ_eval]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have ht_eq : (1 / 20 * (t - t)) ^ 2 = 0 := by ring
    have hbase : 0 ≤ t ^ 2 + 1 / 256 := by positivity
    rw [ht_eq, add_zero]
    rcases le_or_gt t (1 / 2) with ht1 | ht1
    · have hres : 9 ≤ (t + t - 4) ^ 2 := by nlinarith
      have hreg : 1 / 4 ≤ (t ^ 2 + 1 / 256) ^ ((1 : ℝ) / 4) :=
        le_rpow_quarter_of_pow_four_le (by norm_num) hbase (by nlinarith [sq_nonneg t])
      linarith
    · rcases le_or_gt t 1 with ht2 | ht2
      · have hres : 4 ≤ (t + t - 4) ^ 2 := by nlinarith
        have hreg : 7 / 10 ≤ (t ^ 2 + 1 / 256) ^ ((1 : ℝ) / 4) :=
          le_rpow_quarter_of_pow_four_le (by norm_num) hbase (by nlinarith [sq_nonneg t])
        linarith
      · rcases le_or_gt t (5 / 4) with ht3 | ht3
        · have hres : 9 / 4 ≤ (t + t - 4) ^ 2 := by nlinarith
          have hreg : 1 ≤ (t ^ 2 + 1 / 256) ^ ((1 : ℝ) / 4) :=
            le_rpow_quarter_of_pow_four_le (by norm_num) hbase (by nlinarith [sq_nonneg t])
          linarith
        · rcases le_or_gt t (3 / 2) with ht4 | ht4
          · have hres : 1 ≤ (t + t - 4) ^ 2 := by nlinarith
            have hreg : 11 / 10 ≤ (t ^ 2 + 1 / 256) ^ ((1 : ℝ) / 4) :=
              le_rpow_quarter_of_pow_four_le (by norm_num) hbase (by nlinarith [sq_nonneg t])
            linarith
          · have hres : 0 ≤ (t + t - 4) ^ 2 := sq_nonneg _
            have hreg : 6 / 5 ≤ (t ^ 2 + 1 / 256) ^ ((1 : ℝ) / 4) :=
              le_rpow_quarter_of_pow_four_le (by norm_num) hbase (by nlinarith [sq_nonneg t])
            linarith
  have hcont : Continuous (irnTrueSmoothedObj A b L lam p tau) := by
    have hterm : ∀ i : Fin 2, Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
        ((L.toEuclideanLin x i) ^ 2 + tau ^ 2) ^ (p / 2)) := fun i ↦ by
      have hli : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ L.toEuclideanLin x i) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
          L.toEuclideanLin.toContinuousLinearMap.continuous
      exact ((hli.pow 2).add continuous_const).rpow_const fun _ ↦ Or.inr (by dsimp [p]; norm_num)
    have hobj_eq : irnTrueSmoothedObj A b L lam p tau =
        fun x : EuclideanSpace ℝ (Fin 2) ↦
          ‖A.toEuclideanLin x - b‖ ^ 2 +
            lam * ((2 / p) * ∑ i : Fin 2, ((L.toEuclideanLin x i) ^ 2 + tau ^ 2) ^ (p / 2)) :=
      funext fun x ↦ irnTrueSmoothedObj_def A b L lam p tau x
    rw [hobj_eq]; fun_prop
  have hcoerc : Tendsto (irnTrueSmoothedObj A b L lam p tau)
      (cocompact (EuclideanSpace ℝ (Fin 2))) atTop :=
    tendsto_atTop_mono (lpRegObjective_le_irnTrueSmoothedObj A b L (by dsimp [lam]; norm_num)
      (by dsimp [p]; norm_num) tau)
      (tendsto_lpRegObjective_cocompact_atTop A b L (by dsimp [lam]; positivity)
        (by dsimp [p]; norm_num) hker)
  obtain ⟨x1, hx1_min⟩ := hcont.exists_forall_le hcoerc
  let x2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x1.ofLp 1, x1.ofLp 0]
  have hx1_vec : x1 = WithLp.toLp 2 ![x1.ofLp 0, x1.ofLp 1] := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> rfl
  have hx1_ne_x2 : x1 ≠ x2 := by
    intro h0
    have hc : x1.ofLp 0 = x1.ofLp 1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
    have hle := hx1_min (WithLp.toLp 2 ![4, 0])
    have heq_diag : x1 = WithLp.toLp 2 ![x1.ofLp 0, x1.ofLp 0] := by
      apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [hc]
    have hgt := hJ_diag_gt (x1.ofLp 0)
    rw [← heq_diag] at hgt
    linarith
  have hx2_min : ∀ z : EuclideanSpace ℝ (Fin 2),
      irnTrueSmoothedObj A b L lam p tau x2 ≤ irnTrueSmoothedObj A b L lam p tau z := fun z ↦ by
    have heqJ : irnTrueSmoothedObj A b L lam p tau x2 = irnTrueSmoothedObj A b L lam p tau x1 := by
      calc irnTrueSmoothedObj A b L lam p tau x2
          = irnTrueSmoothedObj A b L lam p tau (WithLp.toLp 2 ![x1.ofLp 0, x1.ofLp 1]) :=
              hJ_swap (x1.ofLp 1) (x1.ofLp 0)
        _ = irnTrueSmoothedObj A b L lam p tau x1 := by rw [← hx1_vec]
    rw [heqJ]; exact hx1_min z
  exact ⟨A, L, b, x1, x2, hkerA, hker, hx1_ne_x2, hx1_min, hx2_min⟩

private lemma normal_eq_fin_two_not_proportional {a k0 k1 t : ℝ} (ht_pos : 0 < k0)
    (ht_pos1 : 0 < k1)
    (h1 : k0 * (a * t) + k0 * (t / Real.sqrt (t ^ 2 + 1)) = k0)
    (h2 : k1 * (a * t) + k1 * (t / Real.sqrt (4 * t ^ 2 + 1)) = k1) : False := by
  have heq1 : a * t + t / Real.sqrt (t ^ 2 + 1) = 1 :=
    mul_left_cancel₀ ht_pos.ne' (by linarith)
  have heq2 : a * t + t / Real.sqrt (4 * t ^ 2 + 1) = 1 :=
    mul_left_cancel₀ ht_pos1.ne' (by linarith)
  have hfrac : t / Real.sqrt (t ^ 2 + 1) = t / Real.sqrt (4 * t ^ 2 + 1) := by linarith
  rcases eq_or_ne t 0 with rfl | ht0
  · simp at heq1
  · have hsqrt : Real.sqrt (t ^ 2 + 1) = Real.sqrt (4 * t ^ 2 + 1) := by
      have hs1 : Real.sqrt (t ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hs2 : Real.sqrt (4 * t ^ 2 + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hmul : t * Real.sqrt (4 * t ^ 2 + 1) = t * Real.sqrt (t ^ 2 + 1) :=
        (div_eq_div_iff hs1 hs2).mp hfrac
      exact (mul_left_cancel₀ ht0 hmul).symm
    have hsq := congrArg (fun y ↦ y ^ 2) hsqrt
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
    have ht_sq : t ^ 2 = 0 := by linarith
    exact ht0 (sq_eq_zero_iff.mp ht_sq)

private lemma smooth_weight_sq_one {t : ℝ} :
    irnSmoothWeightEntry 1 1 t ^ 2 = (Real.sqrt (t ^ 2 + 1))⁻¹ := by
  rw [irnSmoothWeightEntry_sq 1 one_ne_zero, one_pow]
  have hpos : 0 < t ^ 2 + 1 := by positivity
  rw [show ((1 : ℝ) - 2) / 2 = -((1 : ℝ) / 2) by norm_num, Real.rpow_neg hpos.le,
    ← Real.sqrt_eq_rpow]

private lemma mgsFinalRes_zero_vec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {j : ℕ} (q : Fin j → E) :
    InnerProductSpace.mgsFinalRes ℝ q 0 = 0 := by
  have hres : ∀ i : Fin (j + 1), InnerProductSpace.mgsRes ℝ q 0 i = 0 := by
    intro i; induction i using Fin.induction with
    | zero => exact InnerProductSpace.mgsRes_zero ℝ q 0
    | succ i ih =>
      rw [InnerProductSpace.mgsRes_succ, ih, InnerProductSpace.mgsCoeff_def, ih,
        inner_zero_right, zero_smul, sub_zero]
  rw [InnerProductSpace.mgsFinalRes_def]; exact hres (Fin.last j)

private lemma mgsFinalRes_fin_one_eq_zero {k : ℕ}
    (g : Fin (k + 1) → EuclideanSpace ℝ (Fin 1)) (w : EuclideanSpace ℝ (Fin 1))
    (hg0 : g 0 = EuclideanSpace.single 0 1) :
    InnerProductSpace.mgsFinalRes ℝ g w = 0 := by
  have hstep1 : InnerProductSpace.mgsRes ℝ g w (0 : Fin (k + 1)).succ = 0 := by
    rw [InnerProductSpace.mgsRes_succ, InnerProductSpace.mgsCoeff_def,
      Fin.castSucc_zero, InnerProductSpace.mgsRes_zero, hg0]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i
    rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_one]
    simp [EuclideanSpace.single]
  have hall : ∀ (i : Fin (k + 2)), (1 : ℕ) ≤ i.1 →
      InnerProductSpace.mgsRes ℝ g w i = 0 := by
    intro i hi
    induction i using Fin.induction with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 hi)
    | succ j ihj =>
      rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
      · have hj' : j = 0 := Fin.ext hj0
        rw [hj']; exact hstep1
      · have ih := ihj hjpos
        rw [InnerProductSpace.mgsRes_succ, ih, InnerProductSpace.mgsCoeff_def, ih,
          inner_zero_right, zero_smul, sub_zero]
  rw [InnerProductSpace.mgsFinalRes_def]
  exact hall (Fin.last (k + 1)) (Nat.succ_pos k)

/-- **Counterexample for missing full-range condition (`IR-FGMRES` lucky breakdown)**: on `Fin 2`
with $A = L = I_2$, $b = (1, 2)^\top$, $\lambda = 1$, $p = 1$, $\tau = 1$, lucky breakdown occurs at
step 1 so `range (sts k).Z ⊆ span {b} ≠ ⊤` for all $k : \mathbb{N}$, and the unrestarted
`irFgmresUnrestartedState` iterates cannot converge to the unique global minimizer of
`irnTrueSmoothedObj` (even though all standing assumptions $\lambda > 0, p = 1, \tau \ne 0,
\ker(A) \cap \ker(L) = \bot$ hold). -/
theorem exists_irFgmres_lucky_breakdown_not_converge_to_min :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let L : Matrix (Fin 2) (Fin 2) ℝ := 1
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    let sts := irFgmresUnrestartedState A L b 0 1 1 1
    LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin = ⊥ ∧
    (∀ k : ℕ, LinearMap.range (sts k).Z.toEuclideanLin ≠ ⊤) ∧
    ∀ xStar : EuclideanSpace ℝ (Fin 2),
      (∀ z : EuclideanSpace ℝ (Fin 2),
        irnTrueSmoothedObj A b L 1 1 1 xStar ≤ irnTrueSmoothedObj A b L 1 1 1 z) →
      ¬ Tendsto (fun k ↦ (sts k).x) atTop (nhds xStar) := by
  intro A L b sts
  have hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin = ⊥ := by
    simp [A, Matrix.toEuclideanLin]
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {b}
  have hb_norm : ‖b‖ = Real.sqrt 5 := by
    have hsq : ‖b‖ ^ 2 = 5 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [b]; norm_num
    rw [← Real.sqrt_sq (norm_nonneg b), hsq]
  have hb_ne : b ≠ 0 := by
    intro h0; have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
    simp [b] at h
  have hv0 : WithLp.toLp 2 ((sts 0).V.col 0) = ‖b‖⁻¹ • b := by
    apply WithLp.ofLp_injective 2; ext i
    change ((initUnitCol (b - A.toEuclideanLin 0)) i 0) = (‖b‖⁻¹ • b).ofLp i
    rw [initUnitCol_def, Matrix.of_apply]; simp [A]
  have h_cols : ∀ k : ℕ,
      (∀ c : Fin k, WithLp.toLp 2 ((sts k).Z.col c) ∈ S) ∧
        (∀ c : Fin (k + 1), WithLp.toLp 2 ((sts k).V.col c) ∈ S) ∧
        (1 ≤ k → WithLp.toLp 2 ((sts k).V.col (Fin.last k)) = 0) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun c ↦ Fin.elim0 c, fun c ↦ ?_, fun h ↦ by omega⟩
      fin_cases c
      change WithLp.toLp 2 ((sts 0).V.col 0) ∈ S
      rw [hv0]; exact S.smul_mem _ (Submodule.subset_span rfl)
    | succ k ih =>
      rcases ih with ⟨ihZ, ihV, ihLast⟩
      have hzk : stepFAZ (sts k).V ((sts k).W * L) (Nat.succ_pos k) ∈ S := by
        rw [stepFAZ_def]
        cases k with
        | zero =>
          have hWL0 : (sts 0).W * L = 1 := by
            have hW0 : (sts 0).W = 1 := rfl
            rw [hW0, Matrix.one_mul]
          rw [hWL0, inv_one, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
          exact ihV 0
        | succ k' =>
          have hlast : WithLp.toLp 2 ((sts (k' + 1)).V.col (Fin.last (k' + 1))) = 0 :=
            ihLast (Nat.le_add_left 1 k')
          have hidx : ∀ hlt,
              (⟨k' + 1 + 1 - 1, hlt⟩ : Fin (k' + 1 + 1)) = Fin.last (k' + 1) :=
            fun _ ↦ Fin.ext rfl
          rw [hidx, hlast, map_zero]; exact S.zero_mem
      have hres_zero : stepFARes A (sts k).V ((sts k).W * L) (Nat.succ_pos k) = 0 := by
        rw [stepFARes_def]
        cases k with
        | zero =>
          have hWL0 : (sts 0).W * L = 1 := by
            have hW0 : (sts 0).W = 1 := rfl
            rw [hW0, Matrix.one_mul]
          have hAz : A.toEuclideanLin (stepFAZ (sts 0).V ((sts 0).W * L) (Nat.succ_pos 0)) =
              WithLp.toLp 2 ((sts 0).V.col 0) := by
            rw [stepFAZ_def, hWL0, inv_one]
            simp only [A, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
            rfl
          rw [hAz, InnerProductSpace.mgsFinalRes_eq_sub_sum, Fin.sum_univ_one]
          have hmgs0 : InnerProductSpace.mgsCoeff ℝ
              (fun i : Fin 1 ↦ WithLp.toLp 2 ((sts 0).V.col i))
              (WithLp.toLp 2 ((sts 0).V.col 0)) 0 = 1 := by
            have hnb : ‖‖b‖⁻¹ • b‖ = 1 := norm_smul_inv_norm hb_ne
            rw [InnerProductSpace.mgsCoeff_def, Fin.castSucc_zero, InnerProductSpace.mgsRes_zero,
              real_inner_self_eq_norm_sq, hv0, hnb, one_pow]
          rw [hmgs0, one_smul, sub_self]
        | succ k' =>
          have hlast : WithLp.toLp 2 ((sts (k' + 1)).V.col (Fin.last (k' + 1))) = 0 :=
            ihLast (Nat.le_add_left 1 k')
          have hidx : ∀ hlt,
              (⟨k' + 1 + 1 - 1, hlt⟩ : Fin (k' + 1 + 1)) = Fin.last (k' + 1) :=
            fun _ ↦ Fin.ext rfl
          have hz0 : stepFAZ (sts (k' + 1)).V ((sts (k' + 1)).W * L) (Nat.succ_pos _) = 0 := by
            rw [stepFAZ_def, hidx, hlast, map_zero]
          rw [hz0, map_zero, mgsFinalRes_zero_vec]
      have hv_next : stepFAV A (sts k).V ((sts k).W * L) (Nat.succ_pos k) = 0 := by
        rw [stepFAV_def, hres_zero, smul_zero]
      refine ⟨fun c ↦ ?_, fun c ↦ ?_, fun _ ↦ ?_⟩
      · cases c using Fin.lastCases with
        | last =>
          have hc : WithLp.toLp 2 ((sts (k + 1)).Z.col (Fin.last k)) =
              stepFAZ (sts k).V ((sts k).W * L) (Nat.succ_pos k) := by
            apply WithLp.ofLp_injective 2; ext i
            exact appendCol_apply_last (sts k).Z _ i
          rw [hc]; exact hzk
        | cast c' =>
          have hc : WithLp.toLp 2 ((sts (k + 1)).Z.col c'.castSucc) =
              WithLp.toLp 2 ((sts k).Z.col c') := by
            apply WithLp.ofLp_injective 2; ext i
            exact appendCol_apply_castSucc (sts k).Z _ i c'
          rw [hc]; exact ihZ c'
      · cases c using Fin.lastCases with
        | last =>
          have hc : WithLp.toLp 2 ((sts (k + 1)).V.col (Fin.last (k + 1))) = 0 := by
            apply WithLp.ofLp_injective 2; ext i
            change appendCol (sts k).V (stepFAV A (sts k).V ((sts k).W * L) (Nat.succ_pos k)) i
              (Fin.last (k + 1)) = 0
            rw [appendCol_apply_last, hv_next]; rfl
          rw [hc]; exact S.zero_mem
        | cast c' =>
          have hc : WithLp.toLp 2 ((sts (k + 1)).V.col c'.castSucc) =
              WithLp.toLp 2 ((sts k).V.col c') := by
            apply WithLp.ofLp_injective 2; ext i
            exact appendCol_apply_castSucc (sts k).V _ i c'
          rw [hc]; exact ihV c'
      · apply WithLp.ofLp_injective 2; ext i
        change appendCol (sts k).V (stepFAV A (sts k).V ((sts k).W * L) (Nat.succ_pos k)) i
          (Fin.last (k + 1)) = 0
        rw [appendCol_apply_last, hv_next]; rfl
  have hrange_le : ∀ k : ℕ, LinearMap.range (sts k).Z.toEuclideanLin ≤ S := by
    intro k; rintro _ ⟨c, rfl⟩
    have hsum : (sts k).Z.toEuclideanLin c =
        ∑ j : Fin k, c.ofLp j • WithLp.toLp 2 ((sts k).Z.col j) := by
      apply WithLp.ofLp_injective 2; ext i
      change ((sts k).Z *ᵥ c.ofLp) i = (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)
        (∑ j : Fin k, c.ofLp j • WithLp.toLp 2 ((sts k).Z.col j))) i
      rw [map_sum, Finset.sum_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; simp [mul_comm]
    rw [hsum]; exact S.sum_mem fun j _ ↦ S.smul_mem _ ((h_cols k).1 j)
  have hS_ne_top : S ≠ ⊤ := by
    intro htop
    have he0 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ S := htop ▸ Submodule.mem_top
    rcases Submodule.mem_span_singleton.mp he0 with ⟨t, ht⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) ht
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) ht
    simp [b, EuclideanSpace.single] at h0 h1
    linarith
  have hx_mem_S : ∀ k : ℕ, (sts k).x ∈ S := fun k ↦
    hrange_le k (irFgmresUnrestartedState_mem_range A L b 1 1 1 k)
  refine ⟨hker, fun k htop ↦ hS_ne_top (top_unique (htop ▸ hrange_le k)), ?_⟩
  intro xStar hxStar_min hlim
  have hxStar_mem : xStar ∈ S := S.isClosed_of_finiteDimensional.mem_of_tendsto hlim
    (Eventually.of_forall hx_mem_S)
  rcases Submodule.mem_span_singleton.mp hxStar_mem with ⟨t, ht⟩
  have hnorm_eq := (isMin_irnTrueSmoothedObj_iff_normal_eq A b L (by norm_num) (by norm_num)
    (by norm_num) one_ne_zero hker xStar).mp hxStar_min
  have hx0 : xStar.ofLp 0 = t := by rw [← ht]; simp [b]
  have hx1 : xStar.ofLp 1 = 2 * t := by rw [← ht]; simp [b]; ring
  have hG_apply : ∀ i : Fin 2,
      (irnWeightedGram A (irnSmoothWeightMatrix 1 1 (L.toEuclideanLin xStar)) L 1 *ᵥ
        xStar.ofLp) i = (Aᵀ *ᵥ b.ofLp) i := fun i ↦
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp i) hnorm_eq
  have heq0 := hG_apply 0
  have heq1 := hG_apply 1
  simp only [irnWeightedGram_def, Matrix.add_mulVec, one_smul, Pi.add_apply] at heq0 heq1
  have hw0 : (((irnSmoothWeightMatrix 1 1 (L.toEuclideanLin xStar) * L)ᵀ *
      (irnSmoothWeightMatrix 1 1 (L.toEuclideanLin xStar) * L)) *ᵥ xStar.ofLp) 0 =
      (Real.sqrt (t ^ 2 + 1))⁻¹ * t := by
    have hLx : L.toEuclideanLin xStar = xStar := by simp [L, Matrix.toEuclideanLin]
    rw [hLx, show L = 1 from rfl, Matrix.mul_one, irnSmoothWeightMatrix_transpose,
      irnSmoothWeightMatrix_def, Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal]
    change irnSmoothWeightEntry 1 1 (xStar.ofLp 0) * irnSmoothWeightEntry 1 1 (xStar.ofLp 0) *
      xStar.ofLp 0 = _
    rw [← sq, hx0, smooth_weight_sq_one]
  have hw1 : (((irnSmoothWeightMatrix 1 1 (L.toEuclideanLin xStar) * L)ᵀ *
      (irnSmoothWeightMatrix 1 1 (L.toEuclideanLin xStar) * L)) *ᵥ xStar.ofLp) 1 =
      (Real.sqrt (4 * t ^ 2 + 1))⁻¹ * (2 * t) := by
    have hLx : L.toEuclideanLin xStar = xStar := by simp [L, Matrix.toEuclideanLin]
    rw [hLx, show L = 1 from rfl, Matrix.mul_one, irnSmoothWeightMatrix_transpose,
      irnSmoothWeightMatrix_def, Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal]
    change irnSmoothWeightEntry 1 1 (xStar.ofLp 1) * irnSmoothWeightEntry 1 1 (xStar.ofLp 1) *
      xStar.ofLp 1 = _
    rw [← sq, hx1, smooth_weight_sq_one, show (2 * t) ^ 2 + 1 = 4 * t ^ 2 + 1 by ring]
  have hA0 : ((Aᵀ * A) *ᵥ xStar.ofLp) 0 = t := by simp [A, hx0]
  have hA1 : ((Aᵀ * A) *ᵥ xStar.ofLp) 1 = 2 * t := by simp [A, hx1]
  have hb0 : (Aᵀ *ᵥ b.ofLp) 0 = 1 := by simp [A, b]
  have hb1 : (Aᵀ *ᵥ b.ofLp) 1 = 2 := by simp [A, b]
  rw [hA0, hw0, hb0] at heq0
  rw [hA1, hw1, hb1] at heq1
  exact normal_eq_fin_two_not_proportional (a := 1) (k0 := 1) (k1 := 2) (t := t)
    zero_lt_one zero_lt_two
    (calc (1 : ℝ) * (1 * t) + 1 * (t / Real.sqrt (t ^ 2 + 1))
        = t + (Real.sqrt (t ^ 2 + 1))⁻¹ * t := by ring
      _ = 1 := heq0)
    (calc (2 : ℝ) * (1 * t) + 2 * (t / Real.sqrt (4 * t ^ 2 + 1))
        = 2 * t + (Real.sqrt (4 * t ^ 2 + 1))⁻¹ * (2 * t) := by ring
      _ = 2 := heq1)

/-- **Counterexample for missing full-range condition (underdetermined `IR-FLSQR`)**: on $m = 1$,
$n = 2$ with $A = [1\;\; 2]$, $L = I_2$, $b = [1]$, $\lambda = p = \tau = 1$, we have
$\ker(A) \cap \ker(L) = \{0\}$, yet `stepFGKQRes = 0` at every step because $U_1 = [1]$ spans
$\mathbb{R}^1$. Thus `range (sts k).Z ⊆ span {(1, 2)ᵀ} ≠ ⊤` for all $k$, and the unrestarted
`irFlsqrUnrestartedState` iterates cannot converge to the unique global minimizer of
`irnTrueSmoothedObj`. -/
theorem exists_irFlsqr_underdetermined_not_converge_to_min :
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![1, 2]]
    let L : Matrix (Fin 2) (Fin 2) ℝ := 1
    let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let sts := irFlsqrUnrestartedState A L b 0 1 1 1
    LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin = ⊥ ∧
    (∀ k : ℕ, LinearMap.range (sts k).Z.toEuclideanLin ≠ ⊤) ∧
    ∀ xStar : EuclideanSpace ℝ (Fin 2),
      (∀ z : EuclideanSpace ℝ (Fin 2),
        irnTrueSmoothedObj A b L 1 1 1 xStar ≤ irnTrueSmoothedObj A b L 1 1 1 z) →
      ¬ Tendsto (fun k ↦ (sts k).x) atTop (nhds xStar) := by
  intro A L b sts
  have hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin = ⊥ := by
    have hL : LinearMap.ker L.toEuclideanLin = ⊥ := by simp [L, Matrix.toEuclideanLin]
    simp [hL]
  let dir : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {dir}
  have hU0 : (sts 0).U = 1 := by
    ext i j; fin_cases i; fin_cases j
    have hb_norm : ‖b‖ = 1 := by
      have hsq : ‖b‖ ^ 2 = 1 := by simp [EuclideanSpace.norm_sq_eq, b]
      nlinarith [norm_nonneg b]
    change (initUnitCol (b - A.toEuclideanLin 0)) 0 0 = 1
    rw [initUnitCol_def, Matrix.of_apply]; simp [b, hb_norm]
  have h0_col_all : ∀ j : ℕ,
      WithLp.toLp 2 ((sts j).U.col 0) = EuclideanSpace.single 0 1 := by
    intro j
    induction j with
    | zero =>
      rw [hU0]; apply WithLp.ofLp_injective 2; ext i; fin_cases i
      simp [EuclideanSpace.single]
    | succ j ihj =>
      have hU1 : (sts (j + 1)).U =
          appendCol (sts j).U (stepFGKU A (sts j).U (sts j).V ((sts j).W * L)) := rfl
      have heq : (sts (j + 1)).U.col 0 = (sts j).U.col 0 := by
        ext i; rw [hU1]
        change appendCol (sts j).U (stepFGKU A (sts j).U (sts j).V ((sts j).W * L)) i
          (0 : Fin (j + 1)).castSucc = (sts j).U i 0
        exact appendCol_apply_castSucc _ _ _ _
      apply WithLp.ofLp_injective 2; ext i; rw [heq]
      exact congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp i) ihj
  have h_cols : ∀ k : ℕ,
      (∀ c : Fin k, WithLp.toLp 2 ((sts k).Z.col c) ∈ S) ∧
        (1 ≤ k → WithLp.toLp 2 ((sts k).U.col (Fin.last k)) = 0) := by
    intro k
    induction k with
    | zero => exact ⟨fun c ↦ Fin.elim0 c, fun h ↦ by omega⟩
    | succ k ih =>
      rcases ih with ⟨ihZ, ihU⟩
      have hzk : stepFGKZ A (sts k).U (sts k).V ((sts k).W * L) ∈ S := by
        cases k with
        | zero =>
          have hW0 : (sts 0).W = 1 := rfl
          have hw0 : stepFGKWRes A (sts 0).U (sts 0).V = dir := by
            rw [stepFGKWRes_def, InnerProductSpace.mgsFinalRes_zero_length, hU0]
            apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
              simp [A, dir, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
          have hv0 : stepFGKV A (sts 0).U (sts 0).V = ‖dir‖⁻¹ • dir := by
            rw [stepFGKV_def, hw0]
          have hz0 : stepFGKZ A (sts 0).U (sts 0).V ((sts 0).W * L) = ‖dir‖⁻¹ • dir := by
            rw [stepFGKZ_def, hv0, hW0, Matrix.one_mul]
            simp [L, Matrix.toEuclideanLin]
          rw [hz0]; exact S.smul_mem _ (Submodule.subset_span rfl)
        | succ k' =>
          have hlast : WithLp.toLp 2 ((sts (k' + 1)).U.col (Fin.last (k' + 1))) = 0 :=
            ihU (Nat.le_add_left 1 k')
          have hcol : (sts (k' + 1)).U.col (Fin.last (k' + 1)) = 0 := congrArg WithLp.ofLp hlast
          have hw0 : stepFGKWRes A (sts (k' + 1)).U (sts (k' + 1)).V = 0 := by
            rw [stepFGKWRes_def, hcol, WithLp.toLp_zero, map_zero, mgsFinalRes_zero_vec]
          have hz0 : stepFGKZ A (sts (k' + 1)).U (sts (k' + 1)).V
              ((sts (k' + 1)).W * L) = 0 := by
            rw [stepFGKZ_def, stepFGKV_def, hw0, smul_zero, map_zero]
          rw [hz0]; exact S.zero_mem
      have hu_last : stepFGKU A (sts k).U (sts k).V ((sts k).W * L) = 0 := by
        have hq_zero : stepFGKQRes A (sts k).U (sts k).V ((sts k).W * L) = 0 := by
          rw [stepFGKQRes_def]
          exact mgsFinalRes_fin_one_eq_zero _ _ (h0_col_all k)
        rw [stepFGKU_def, hq_zero, smul_zero]
      refine ⟨fun c ↦ ?_, fun _ ↦ ?_⟩
      · cases c using Fin.lastCases with
        | last =>
          have hc : WithLp.toLp 2 ((sts (k + 1)).Z.col (Fin.last k)) =
              stepFGKZ A (sts k).U (sts k).V ((sts k).W * L) := by
            apply WithLp.ofLp_injective 2; ext i
            exact appendCol_apply_last (sts k).Z _ i
          rw [hc]; exact hzk
        | cast c' =>
          have hc : WithLp.toLp 2 ((sts (k + 1)).Z.col c'.castSucc) =
              WithLp.toLp 2 ((sts k).Z.col c') := by
            apply WithLp.ofLp_injective 2; ext i
            exact appendCol_apply_castSucc (sts k).Z _ i c'
          rw [hc]; exact ihZ c'
      · apply WithLp.ofLp_injective 2; ext i
        change appendCol (sts k).U (stepFGKU A (sts k).U (sts k).V ((sts k).W * L)) i
          (Fin.last (k + 1)) = 0
        rw [appendCol_apply_last, hu_last]; rfl
  have hrange_le : ∀ k : ℕ, LinearMap.range (sts k).Z.toEuclideanLin ≤ S := by
    intro k; rintro _ ⟨c, rfl⟩
    have hsum : (sts k).Z.toEuclideanLin c =
        ∑ j : Fin k, c.ofLp j • WithLp.toLp 2 ((sts k).Z.col j) := by
      apply WithLp.ofLp_injective 2; ext i
      change ((sts k).Z *ᵥ c.ofLp) i = (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)
        (∑ j : Fin k, c.ofLp j • WithLp.toLp 2 ((sts k).Z.col j))) i
      rw [map_sum, Finset.sum_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; simp [mul_comm]
    rw [hsum]; exact S.sum_mem fun j _ ↦ S.smul_mem _ ((h_cols k).1 j)
  have hS_ne_top : S ≠ ⊤ := by
    intro htop
    have he0 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ S := htop ▸ Submodule.mem_top
    rcases Submodule.mem_span_singleton.mp he0 with ⟨t, ht⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) ht
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) ht
    simp [dir, EuclideanSpace.single] at h0 h1
    linarith
  have hx_mem_S : ∀ k : ℕ, (sts k).x ∈ S := fun k ↦
    hrange_le k (irFlsqrUnrestartedState_mem_range A L b 1 1 1 k)
  refine ⟨hker, fun k htop ↦ hS_ne_top (top_unique (htop ▸ hrange_le k)), ?_⟩
  intro xStar hxStar_min hlim
  have hxStar_mem : xStar ∈ S := S.isClosed_of_finiteDimensional.mem_of_tendsto hlim
    (Eventually.of_forall hx_mem_S)
  rcases Submodule.mem_span_singleton.mp hxStar_mem with ⟨t, ht⟩
  have hnorm_eq := (isMin_irnTrueSmoothedObj_iff_normal_eq A b L (by norm_num) (by norm_num)
    (by norm_num) one_ne_zero hker xStar).mp hxStar_min
  have hx0 : xStar.ofLp 0 = t := by rw [← ht]; simp [dir]
  have hx1 : xStar.ofLp 1 = 2 * t := by rw [← ht]; simp [dir]; ring
  have hG_apply : ∀ i : Fin 2,
      (irnWeightedGram A (irnSmoothWeightMatrix 1 1 (L.toEuclideanLin xStar)) L 1 *ᵥ
        xStar.ofLp) i = (Aᵀ *ᵥ b.ofLp) i := fun i ↦
    congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp i) hnorm_eq
  have heq0 := hG_apply 0
  have heq1 := hG_apply 1
  simp only [irnWeightedGram_def, Matrix.add_mulVec, one_smul, Pi.add_apply] at heq0 heq1
  have hw0 : (((irnSmoothWeightMatrix 1 1 (L.toEuclideanLin xStar) * L)ᵀ *
      (irnSmoothWeightMatrix 1 1 (L.toEuclideanLin xStar) * L)) *ᵥ xStar.ofLp) 0 =
      (Real.sqrt (t ^ 2 + 1))⁻¹ * t := by
    have hLx : L.toEuclideanLin xStar = xStar := by simp [L, Matrix.toEuclideanLin]
    rw [hLx, show L = 1 from rfl, Matrix.mul_one, irnSmoothWeightMatrix_transpose,
      irnSmoothWeightMatrix_def, Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal]
    change irnSmoothWeightEntry 1 1 (xStar.ofLp 0) * irnSmoothWeightEntry 1 1 (xStar.ofLp 0) *
      xStar.ofLp 0 = _
    rw [← sq, hx0, smooth_weight_sq_one]
  have hw1 : (((irnSmoothWeightMatrix 1 1 (L.toEuclideanLin xStar) * L)ᵀ *
      (irnSmoothWeightMatrix 1 1 (L.toEuclideanLin xStar) * L)) *ᵥ xStar.ofLp) 1 =
      (Real.sqrt (4 * t ^ 2 + 1))⁻¹ * (2 * t) := by
    have hLx : L.toEuclideanLin xStar = xStar := by simp [L, Matrix.toEuclideanLin]
    rw [hLx, show L = 1 from rfl, Matrix.mul_one, irnSmoothWeightMatrix_transpose,
      irnSmoothWeightMatrix_def, Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal]
    change irnSmoothWeightEntry 1 1 (xStar.ofLp 1) * irnSmoothWeightEntry 1 1 (xStar.ofLp 1) *
      xStar.ofLp 1 = _
    rw [← sq, hx1, smooth_weight_sq_one, show (2 * t) ^ 2 + 1 = 4 * t ^ 2 + 1 by ring]
  have hA0 : ((Aᵀ * A) *ᵥ xStar.ofLp) 0 = 5 * t := by
    simp [A, hx0, hx1, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hA1 : ((Aᵀ * A) *ᵥ xStar.ofLp) 1 = 10 * t := by
    simp [A, hx0, hx1, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hb0 : (Aᵀ *ᵥ b.ofLp) 0 = 1 := by simp [A, b, Matrix.mulVec, dotProduct]
  have hb1 : (Aᵀ *ᵥ b.ofLp) 1 = 2 := by simp [A, b, Matrix.mulVec, dotProduct]
  rw [hA0, hw0, hb0] at heq0
  rw [hA1, hw1, hb1] at heq1
  exact normal_eq_fin_two_not_proportional (a := 5) (k0 := 1) (k1 := 2) (t := t)
    zero_lt_one zero_lt_two
    (calc (1 : ℝ) * (5 * t) + 1 * (t / Real.sqrt (t ^ 2 + 1))
        = 5 * t + (Real.sqrt (t ^ 2 + 1))⁻¹ * t := by ring
      _ = 1 := heq0)
    (calc (2 : ℝ) * (5 * t) + 2 * (t / Real.sqrt (4 * t ^ 2 + 1))
        = 10 * t + (Real.sqrt (4 * t ^ 2 + 1))⁻¹ * (2 * t) := by ring
      _ = 2 := heq1)

end Proposition53Counterexamples

/-! ### 2. Non-vacuity (n ≥ 2) and restarted CIR-FGMRES Gaussian deblurring witness -/

section JointNonVacuity

private lemma range_fin_two_eq_top {Z : Matrix (Fin 2) (Fin 2) ℝ} {α : ℝ} (hα : α ≠ 0)
    (hc0 : Z 0 0 = 1) (hc10 : Z 1 0 = 0) (hc01 : Z 0 1 = 0) (hc11 : Z 1 1 = α) :
    LinearMap.range Z.toEuclideanLin = ⊤ := by
  rw [eq_top_iff]
  intro v _
  refine ⟨WithLp.toLp 2 ![v.ofLp 0, α⁻¹ * v.ofLp 1], ?_⟩
  apply WithLp.ofLp_injective 2; ext i
  change (Z *ᵥ ![v.ofLp 0, α⁻¹ * v.ofLp 1]) i = v.ofLp i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  fin_cases i
  · change Z 0 0 * v.ofLp 0 + Z 0 1 * (α⁻¹ * v.ofLp 1) = v.ofLp 0
    rw [hc0, one_mul, hc01, zero_mul, add_zero]
  · change Z 1 0 * v.ofLp 0 + Z 1 1 * (α⁻¹ * v.ofLp 1) = v.ofLp 1
    rw [hc10, zero_mul, zero_add, hc11, ← mul_assoc, mul_inv_cancel₀ hα, one_mul]

/-- **Nontrivial `n ≥ 2` non-vacuity for Proposition 5.3 (`IR-FGMRES` and `IR-FLSQR`)**:
on $A = \begin{bmatrix} 1 & 0 \\ 1 & 1 \end{bmatrix}$, $L = I_2$, $b = (1, 0)^\top$, $\lambda = 1$,
$p = 1$, $\tau = 1$, both `irFgmresUnrestartedState` and `irFlsqrUnrestartedState` reach
`LinearMap.range (sts 2).Z.toEuclideanLin = ⊤` at step `K = 2` (so both `tendsto_*_unrestarted`
theorems apply non-vacuously and converge to the unique global minimizer of
`irnTrueSmoothedObj`). -/
theorem exists_irFgmres_and_irFlsqr_unrestarted_range_top_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 1]]
    let L : Matrix (Fin 2) (Fin 2) ℝ := 1
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let stsFA := irFgmresUnrestartedState A L b 0 1 1 1
    let stsFGK := irFlsqrUnrestartedState A L b 0 1 1 1
    LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin = ⊥ ∧
      LinearMap.range (stsFA 2).Z.toEuclideanLin = ⊤ ∧
      LinearMap.range (stsFGK 2).Z.toEuclideanLin = ⊤ ∧
      (∃! xStar : EuclideanSpace ℝ (Fin 2),
        (∀ z : EuclideanSpace ℝ (Fin 2),
          irnTrueSmoothedObj A b L 1 1 1 xStar ≤ irnTrueSmoothedObj A b L 1 1 1 z) ∧
        Tendsto (fun k ↦ (stsFA k).x) atTop (nhds xStar) ∧
        Tendsto (fun k ↦ (stsFGK k).x) atTop (nhds xStar)) := by
  intro A L b stsFA stsFGK
  have hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin = ⊥ := by
    have hL : LinearMap.ker L.toEuclideanLin = ⊥ := by simp [L, Matrix.toEuclideanLin]
    simp [hL]
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hb_eq : b = e₀ := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [b, e₀, EuclideanSpace.single]
  have hb_norm : ‖b‖ = 1 := by rw [hb_eq]; simp [e₀, PiLp.norm_single]
  -- IR-FGMRES reaches range = top at step 2
  have hFA_v0 : WithLp.toLp 2 ((stsFA 0).V.col 0) = e₀ := by
    apply WithLp.ofLp_injective 2; ext i
    change ((initUnitCol (b - A.toEuclideanLin 0)) i 0) = e₀.ofLp i
    rw [initUnitCol_def, Matrix.of_apply, map_zero, sub_zero, hb_norm, inv_one, one_smul, hb_eq]
  have hFA_z1 : stepFAZ (stsFA 0).V ((stsFA 0).W * L) (Nat.succ_pos 0) = e₀ := by
    rw [stepFAZ_def]
    have hW0 : (stsFA 0).W * L = 1 := by
      have hW : (stsFA 0).W = 1 := rfl
      rw [hW, Matrix.one_mul]
    rw [hW0, inv_one, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
    exact hFA_v0
  have hFA_Az1 : A.toEuclideanLin e₀ = WithLp.toLp 2 ![1, 1] := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
      simp [A, e₀, EuclideanSpace.single, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hFA_res1 : stepFARes A (stsFA 0).V ((stsFA 0).W * L) (Nat.succ_pos 0) = e₁ := by
    rw [stepFARes_def, InnerProductSpace.mgsFinalRes_eq_sub_sum, Fin.sum_univ_one]
    have hmgs : InnerProductSpace.mgsCoeff ℝ
        (fun i : Fin 1 ↦ WithLp.toLp 2 ((stsFA 0).V.col i))
        (A.toEuclideanLin (stepFAZ (stsFA 0).V ((stsFA 0).W * L) (Nat.succ_pos 0))) 0 = 1 := by
      rw [InnerProductSpace.mgsCoeff_def, Fin.castSucc_zero, InnerProductSpace.mgsRes_zero,
        hFA_v0, hFA_z1, hFA_Az1, PiLp.inner_apply, Fin.sum_univ_two]
      simp [e₀, EuclideanSpace.single]
    change A.toEuclideanLin (stepFAZ (stsFA 0).V ((stsFA 0).W * L) (Nat.succ_pos 0)) -
      InnerProductSpace.mgsCoeff ℝ (fun i : Fin 1 ↦ WithLp.toLp 2 ((stsFA 0).V.col i))
        (A.toEuclideanLin (stepFAZ (stsFA 0).V ((stsFA 0).W * L) (Nat.succ_pos 0))) 0 •
        WithLp.toLp 2 ((stsFA 0).V.col 0) = e₁
    rw [hmgs, hFA_z1, hFA_Az1, hFA_v0]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [e₀, e₁, EuclideanSpace.single]
  have hFA_v1 : stepFAV A (stsFA 0).V ((stsFA 0).W * L) (Nat.succ_pos 0) = e₁ := by
    rw [stepFAV_def, hFA_res1]
    have hn : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
    rw [hn, inv_one, one_smul]
  have hFA_Z2 : LinearMap.range (stsFA 2).Z.toEuclideanLin = ⊤ := by
    have hα_pos : 0 < irnSmoothWeightEntry 1 1 (L.toEuclideanLin (stsFA 1).x 1) :=
      irnSmoothWeightEntry_pos 1 one_ne_zero _
    have hW1_inv : ((stsFA 1).W * L)⁻¹ = Matrix.diagonal fun i : Fin 2 ↦
        (irnSmoothWeightEntry 1 1 (L.toEuclideanLin (stsFA 1).x i))⁻¹ := by
      have hW : (stsFA 1).W = irnSmoothWeightMatrix 1 1 (L.toEuclideanLin (stsFA 1).x) := rfl
      rw [hW]; dsimp [L]; rw [Matrix.mul_one, inv_irnSmoothWeightMatrix 1 one_ne_zero]
      congr 1; ext i; exact (irnSmoothWeightEntry_inv 1 one_ne_zero _).symm
    have hFA_z2 : stepFAZ (stsFA 1).V ((stsFA 1).W * L) (Nat.succ_pos 1) =
        (irnSmoothWeightEntry 1 1 (L.toEuclideanLin (stsFA 1).x 1))⁻¹ • e₁ := by
      rw [stepFAZ_def, hW1_inv]
      apply WithLp.ofLp_injective 2; ext i
      have hcol1 : (stsFA 1).V.col ⟨1, by decide⟩ = e₁.ofLp := by
        ext j; change appendCol (stsFA 0).V
          (stepFAV A (stsFA 0).V ((stsFA 0).W * L) (Nat.succ_pos 0)) j (Fin.last 1) = _
        rw [appendCol_apply_last, hFA_v1]
      change (Matrix.diagonal (fun j : Fin 2 ↦
        (irnSmoothWeightEntry 1 1 (L.toEuclideanLin (stsFA 1).x j))⁻¹) *ᵥ
        (stsFA 1).V.col ⟨1, by decide⟩) i = _
      rw [hcol1, Matrix.mulVec_diagonal]
      fin_cases i <;> simp [e₁, EuclideanSpace.single]
    refine range_fin_two_eq_top (α := (irnSmoothWeightEntry 1 1
        (L.toEuclideanLin (stsFA 1).x 1))⁻¹) (inv_ne_zero hα_pos.ne') ?_ ?_ ?_ ?_
    · change appendCol (stsFA 1).Z _ 0 (0 : Fin 1).castSucc = 1
      rw [appendCol_apply_castSucc]
      change appendCol (stsFA 0).Z (stepFAZ (stsFA 0).V ((stsFA 0).W * L) (Nat.succ_pos 0))
        0 (Fin.last 0) = 1
      rw [appendCol_apply_last, hFA_z1]; simp [e₀, EuclideanSpace.single]
    · change appendCol (stsFA 1).Z _ 1 (0 : Fin 1).castSucc = 0
      rw [appendCol_apply_castSucc]
      change appendCol (stsFA 0).Z (stepFAZ (stsFA 0).V ((stsFA 0).W * L) (Nat.succ_pos 0))
        1 (Fin.last 0) = 0
      rw [appendCol_apply_last, hFA_z1]; simp [e₀, EuclideanSpace.single]
    · change appendCol (stsFA 1).Z (stepFAZ (stsFA 1).V ((stsFA 1).W * L) (Nat.succ_pos 1))
        0 (Fin.last 1) = 0
      rw [appendCol_apply_last, hFA_z2]; simp [e₁, EuclideanSpace.single]
    · change appendCol (stsFA 1).Z (stepFAZ (stsFA 1).V ((stsFA 1).W * L) (Nat.succ_pos 1))
        1 (Fin.last 1) = _
      rw [appendCol_apply_last, hFA_z2]; simp [e₁, EuclideanSpace.single]
  -- IR-FLSQR reaches range = top at step 2
  have hFGK_u0 : WithLp.toLp 2 ((stsFGK 0).U.col 0) = e₀ := by
    apply WithLp.ofLp_injective 2; ext i
    change ((initUnitCol (b - A.toEuclideanLin 0)) i 0) = e₀.ofLp i
    rw [initUnitCol_def, Matrix.of_apply, map_zero, sub_zero, hb_norm, inv_one, one_smul, hb_eq]
  have hFGK_w1 : stepFGKWRes A (stsFGK 0).U (stsFGK 0).V = e₀ := by
    rw [stepFGKWRes_def, InnerProductSpace.mgsFinalRes_zero_length,
      show (Fin.last 0 : Fin 1) = 0 from rfl, hFGK_u0]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
      simp [A, e₀, EuclideanSpace.single, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hFGK_v1 : stepFGKV A (stsFGK 0).U (stsFGK 0).V = e₀ := by
    rw [stepFGKV_def, hFGK_w1]
    have hn : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
    rw [hn, inv_one, one_smul]
  have hFGK_z1 : stepFGKZ A (stsFGK 0).U (stsFGK 0).V ((stsFGK 0).W * L) = e₀ := by
    rw [stepFGKZ_def, hFGK_v1]
    have hW0 : (stsFGK 0).W * L = 1 := by
      have hW : (stsFGK 0).W = 1 := rfl
      rw [hW, Matrix.one_mul]
    rw [hW0, inv_one, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
  have hFGK_qres1 : stepFGKQRes A (stsFGK 0).U (stsFGK 0).V ((stsFGK 0).W * L) = e₁ := by
    rw [stepFGKQRes_def, InnerProductSpace.mgsFinalRes_eq_sub_sum, Fin.sum_univ_one]
    have hmgs : InnerProductSpace.mgsCoeff ℝ
        (fun i : Fin 1 ↦ WithLp.toLp 2 ((stsFGK 0).U.col i))
        (A.toEuclideanLin (stepFGKZ A (stsFGK 0).U (stsFGK 0).V ((stsFGK 0).W * L))) 0 = 1 := by
      rw [InnerProductSpace.mgsCoeff_def, Fin.castSucc_zero, InnerProductSpace.mgsRes_zero,
        hFGK_u0, hFGK_z1, hFA_Az1, PiLp.inner_apply, Fin.sum_univ_two]
      simp [e₀, EuclideanSpace.single]
    change A.toEuclideanLin (stepFGKZ A (stsFGK 0).U (stsFGK 0).V ((stsFGK 0).W * L)) -
      InnerProductSpace.mgsCoeff ℝ (fun i : Fin 1 ↦ WithLp.toLp 2 ((stsFGK 0).U.col i))
        (A.toEuclideanLin (stepFGKZ A (stsFGK 0).U (stsFGK 0).V ((stsFGK 0).W * L))) 0 •
        WithLp.toLp 2 ((stsFGK 0).U.col 0) = e₁
    rw [hmgs, hFGK_z1, hFA_Az1, hFGK_u0]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [e₀, e₁, EuclideanSpace.single]
  have hFGK_u1 : stepFGKU A (stsFGK 0).U (stsFGK 0).V ((stsFGK 0).W * L) = e₁ := by
    rw [stepFGKU_def, hFGK_qres1]
    have hn : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
    rw [hn, inv_one, one_smul]
  have hFGK_w2 : stepFGKWRes A (stsFGK 1).U (stsFGK 1).V = e₁ := by
    rw [stepFGKWRes_def, InnerProductSpace.mgsFinalRes_eq_sub_sum, Fin.sum_univ_one]
    have hu1' : WithLp.toLp 2 ((stsFGK 1).U.col (Fin.last 1)) = e₁ := by
      have hU1 : (stsFGK 1).U =
          appendCol (stsFGK 0).U (stepFGKU A (stsFGK 0).U (stsFGK 0).V ((stsFGK 0).W * L)) :=
        rfl
      apply WithLp.ofLp_injective 2; ext i
      change (stsFGK 1).U i (Fin.last 1) = e₁.ofLp i
      rw [hU1, appendCol_apply_last, hFGK_u1]
    have hv1' : WithLp.toLp 2 ((stsFGK 1).V.col 0) = e₀ := by
      have hV1 : (stsFGK 1).V =
          appendCol (stsFGK 0).V (stepFGKV A (stsFGK 0).U (stsFGK 0).V) := rfl
      apply WithLp.ofLp_injective 2; ext i
      change (stsFGK 1).V i (Fin.last 0) = e₀.ofLp i
      rw [hV1, appendCol_apply_last, hFGK_v1]
    have hAte1 : Aᵀ.toEuclideanLin e₁ = WithLp.toLp 2 ![1, 1] := by
      apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
        simp [A, e₁, EuclideanSpace.single, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    have hmgs : InnerProductSpace.mgsCoeff ℝ
        (fun i : Fin 1 ↦ WithLp.toLp 2 ((stsFGK 1).V.col i))
        (Aᵀ.toEuclideanLin (WithLp.toLp 2 ((stsFGK 1).U.col (Fin.last 1)))) 0 = 1 := by
      rw [InnerProductSpace.mgsCoeff_def, Fin.castSucc_zero, InnerProductSpace.mgsRes_zero,
        hv1', hu1', hAte1, PiLp.inner_apply, Fin.sum_univ_two]
      simp [e₀, EuclideanSpace.single]
    change Aᵀ.toEuclideanLin (WithLp.toLp 2 ((stsFGK 1).U.col (Fin.last 1))) -
      InnerProductSpace.mgsCoeff ℝ (fun i : Fin 1 ↦ WithLp.toLp 2 ((stsFGK 1).V.col i))
        (Aᵀ.toEuclideanLin (WithLp.toLp 2 ((stsFGK 1).U.col (Fin.last 1)))) 0 •
        WithLp.toLp 2 ((stsFGK 1).V.col 0) = e₁
    rw [hmgs, hu1', hAte1, hv1']
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [e₀, e₁, EuclideanSpace.single]
  have hFGK_v2 : stepFGKV A (stsFGK 1).U (stsFGK 1).V = e₁ := by
    rw [stepFGKV_def, hFGK_w2]
    have hn : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
    rw [hn, inv_one, one_smul]
  have hFGK_Z2 : LinearMap.range (stsFGK 2).Z.toEuclideanLin = ⊤ := by
    have hα_pos : 0 < irnSmoothWeightEntry 1 1 (L.toEuclideanLin (stsFGK 1).x 1) :=
      irnSmoothWeightEntry_pos 1 one_ne_zero _
    have hW1_inv : ((stsFGK 1).W * L)⁻¹ = Matrix.diagonal fun i : Fin 2 ↦
        (irnSmoothWeightEntry 1 1 (L.toEuclideanLin (stsFGK 1).x i))⁻¹ := by
      have hW : (stsFGK 1).W = irnSmoothWeightMatrix 1 1 (L.toEuclideanLin (stsFGK 1).x) := rfl
      rw [hW]; dsimp [L]; rw [Matrix.mul_one, inv_irnSmoothWeightMatrix 1 one_ne_zero]
      congr 1; ext i; exact (irnSmoothWeightEntry_inv 1 one_ne_zero _).symm
    have hFGK_z2 : stepFGKZ A (stsFGK 1).U (stsFGK 1).V ((stsFGK 1).W * L) =
        (irnSmoothWeightEntry 1 1 (L.toEuclideanLin (stsFGK 1).x 1))⁻¹ • e₁ := by
      rw [stepFGKZ_def, hFGK_v2, hW1_inv]
      apply WithLp.ofLp_injective 2; ext i
      change (Matrix.diagonal (fun j : Fin 2 ↦
        (irnSmoothWeightEntry 1 1 (L.toEuclideanLin (stsFGK 1).x j))⁻¹) *ᵥ e₁.ofLp) i = _
      rw [Matrix.mulVec_diagonal]; fin_cases i <;> simp [e₁, EuclideanSpace.single]
    refine range_fin_two_eq_top (α := (irnSmoothWeightEntry 1 1
        (L.toEuclideanLin (stsFGK 1).x 1))⁻¹) (inv_ne_zero hα_pos.ne') ?_ ?_ ?_ ?_
    · change appendCol (stsFGK 1).Z _ 0 (0 : Fin 1).castSucc = 1
      rw [appendCol_apply_castSucc]
      change appendCol (stsFGK 0).Z
        (stepFGKZ A (stsFGK 0).U (stsFGK 0).V ((stsFGK 0).W * L)) 0 (Fin.last 0) = 1
      rw [appendCol_apply_last, hFGK_z1]; simp [e₀, EuclideanSpace.single]
    · change appendCol (stsFGK 1).Z _ 1 (0 : Fin 1).castSucc = 0
      rw [appendCol_apply_castSucc]
      change appendCol (stsFGK 0).Z
        (stepFGKZ A (stsFGK 0).U (stsFGK 0).V ((stsFGK 0).W * L)) 1 (Fin.last 0) = 0
      rw [appendCol_apply_last, hFGK_z1]; simp [e₀, EuclideanSpace.single]
    · change appendCol (stsFGK 1).Z (stepFGKZ A (stsFGK 1).U (stsFGK 1).V ((stsFGK 1).W * L))
        0 (Fin.last 1) = 0
      rw [appendCol_apply_last, hFGK_z2]; simp [e₁, EuclideanSpace.single]
    · change appendCol (stsFGK 1).Z (stepFGKZ A (stsFGK 1).U (stsFGK 1).V ((stsFGK 1).W * L))
        1 (Fin.last 1) = _
      rw [appendCol_apply_last, hFGK_z2]; simp [e₁, EuclideanSpace.single]
  obtain ⟨_, xStar1, ⟨hx1_min, htx1⟩, _⟩ :=
    tendsto_irnTrueSmoothedObj_minimizer_of_irFgmres_unrestarted A L b (lam := 1) (p := 1)
      (tau := 1) zero_lt_one le_rfl (by norm_num) one_ne_zero hker ⟨2, hFA_Z2⟩
  obtain ⟨_, xStar2, ⟨hx2_min, htx2⟩, _⟩ :=
    tendsto_irnTrueSmoothedObj_minimizer_of_irFlsqr_unrestarted A L b (lam := 1) (p := 1)
      (tau := 1) zero_lt_one le_rfl (by norm_num) one_ne_zero hker ⟨2, hFGK_Z2⟩
  obtain ⟨_, _, huniq⟩ := existsUnique_isMin_irnTrueSmoothedObj A b L (lam := 1) (p := 1)
    (tau := 1) le_rfl one_ne_zero zero_lt_one hker
  have hx12 : xStar2 = xStar1 := (huniq xStar2 hx2_min).trans (huniq xStar1 hx1_min).symm
  rw [hx12] at htx2
  exact ⟨hker, hFA_Z2, hFGK_Z2, xStar1, ⟨hx1_min, htx1, htx2⟩,
    fun y ⟨hy1, _, _⟩ ↦ (huniq y hy1).trans (huniq xStar1 hx1_min).symm⟩

/-- **Joint intended-domain non-vacuity on 1D Gaussian deblurring + discrete TV**:
on `Fin 3`, for `A := gaussianBlurMatrix 3`, discrete 1D finite-difference operator
`L := Matrix.of ![![1, 0, 0], ![-1, 1, 0], ![0, -1, 1]]`, `lam = 1/2`, `p = 1`, `tau = 1/10`,
`xTrue = [1, 0, 0]`, `eps = [1/100, 0, 0]`, `b = forwardMeasurement A xTrue eps`:
`0 < A.det`, `IsUnit A`, `ker A = ⊥`, `L.det = 1`, `IsUnit L`, `ker A ⊓ ker L = ⊥`, `b ≠ 0`,
both `irFgmresInit A b 0` and `irFlsqrInit A b 0` satisfy their initial solver invariants,
a genuinely restarted concrete `cirFgmresRun` trajectory `xSeq` (restarting at `k = 1`, exercising
`cirFgmresRestartInit` with verified `IsAugmentedFlexibleArnoldi` and `cirFgmresStep`) satisfies
`IsCIRFGMRESTrajectory` and `IsSquareSolverTrajectory` with monotone decrease of
`irnTrueSmoothedObj`, uniform norm bound, and convergent subsequence, and `irnTrueSmoothedObj`
has a unique global minimizer. -/
theorem gaussianBlur_three_joint_nonvacuity :
    let A : Matrix (Fin 3) (Fin 3) ℝ := gaussianBlurMatrix 3
    let L : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![1, 0, 0], ![-1, 1, 0], ![0, -1, 1]]
    let lam : ℝ := 1 / 2
    let p : ℝ := 1
    let tau : ℝ := 1 / 10
    let xTrue : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let eps : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1 / 100, 0, 0]
    let b : EuclideanSpace ℝ (Fin 3) := forwardMeasurement A xTrue eps
    let restart : ℕ → Bool := fun k ↦ decide (k = 1)
    let run := cirFgmresRun A L b 0 lam p tau restart
    let xSeq : ℕ → EuclideanSpace ℝ (Fin 3) := fun k ↦ (run (k + 1)).x
    let rst := cirFgmresRestartInit A b (run 1).x (run 1).W
    0 < A.det ∧ IsUnit A ∧ LinearMap.ker A.toEuclideanLin = ⊥ ∧
      L.det = 1 ∧ IsUnit L ∧
      LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin = ⊥ ∧
      b ≠ 0 ∧
      0 < lam ∧ (1 : ℝ) ≤ p ∧ p ≤ 2 ∧ tau ≠ 0 ∧
      A.IsFlexibleArnoldi (irFgmresInit A b 0).Z (irFgmresInit A b 0).V
        (irFgmresInit A b 0).H ∧
      IsPartialFlexibleGolubKahan A (irFlsqrInit A b 0).Z (irFlsqrInit A b 0).U
        (irFlsqrInit A b 0).M (irFlsqrInit A b 0).V (irFlsqrInit A b 0).S ∧
      IsAugmentedFlexibleArnoldi A rst.Z rst.V rst.H (run 1).x ∧
      (run 1).x ∈ LinearMap.range rst.Z.toEuclideanLin ∧
      IsCIRFGMRESTrajectory A b L lam p tau xSeq ∧
      IsSquareSolverTrajectory A b L lam p tau xSeq ∧
      (∀ k : ℕ, irnTrueSmoothedObj A b L lam p tau (xSeq (k + 1)) ≤
        irnTrueSmoothedObj A b L lam p tau (xSeq k)) ∧
      (∃ C ≥ 0, ∀ k : ℕ, ‖xSeq k‖ ≤ C) ∧
      (∃ x_inf : EuclideanSpace ℝ (Fin 3), ∃ φ : ℕ → ℕ,
        StrictMono φ ∧ Tendsto (xSeq ∘ φ) atTop (nhds x_inf)) ∧
      ∃! xStar : EuclideanSpace ℝ (Fin 3),
        ∀ y : EuclideanSpace ℝ (Fin 3),
          irnTrueSmoothedObj A b L lam p tau xStar ≤ irnTrueSmoothedObj A b L lam p tau y := by
  intro A L lam p tau xTrue eps b restart run xSeq rst
  let c : ℝ := 1 / (2 * Real.sqrt (2 * Real.pi))
  let r : ℝ := Real.exp (-1 / 8)
  have hc_pos : 0 < c := by
    have hsqrt : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity [Real.pi_pos])
    dsimp [c]; positivity
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := by
    dsimp [r]; rw [← Real.exp_zero, Real.exp_lt_exp]; norm_num
  have hr4 : Real.exp (-(4 : ℝ) / 8) = r ^ 4 := by
    have h4 : (-(4 : ℝ) / 8 : ℝ) = ((4 : ℕ) : ℝ) * (-1 / 8 : ℝ) := by norm_num
    rw [h4, Real.exp_nat_mul]
  have hA_eq : A = c • Matrix.of ![![1, r, r ^ 4], ![r, 1, r], ![r ^ 4, r, 1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [A, gaussianBlurMatrix_apply, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    · dsimp [c]; norm_num [Real.sqrt_mul]
    · congr 1; norm_num [r]
    · congr 1
      have h02 : -((0 : ℝ) - 2) ^ 2 / 8 = -(4 : ℝ) / 8 := by norm_num
      rw [h02, hr4]; rfl
    · congr 1; norm_num [r]
    · dsimp [c]; norm_num [Real.sqrt_mul]
    · congr 1; norm_num [r]
    · congr 1
      have h20 : -((2 : ℝ) - 0) ^ 2 / 8 = -(4 : ℝ) / 8 := by norm_num
      rw [h20, hr4]; rfl
    · congr 1; norm_num [r]
    · dsimp [c]; norm_num [Real.sqrt_mul]
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, r, r ^ 4], ![r, 1, r], ![r ^ 4, r, 1]]
  have hM_det : M.det = (1 - r ^ 4) * (1 - r ^ 2) ^ 2 := by
    rw [Matrix.det_fin_three]
    simp only [M, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    ring
  have hM_det_pos : 0 < M.det := by
    rw [hM_det]
    have h1 : 0 < 1 - r ^ 4 := sub_pos.mpr (pow_lt_one₀ hr_pos.le hr_lt1 (by decide))
    have h2 : 0 < 1 - r ^ 2 := sub_pos.mpr (pow_lt_one₀ hr_pos.le hr_lt1 (by decide))
    positivity
  have hA_det_pos : 0 < A.det := by
    rw [hA_eq, Matrix.det_smul, Fintype.card_fin]
    exact mul_pos (pow_pos hc_pos 3) hM_det_pos
  have hA_unit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr hA_det_pos.ne'.isUnit
  have hkerA : LinearMap.ker A.toEuclideanLin = ⊥ := by
    rw [eq_bot_iff]; intro x hx
    have hmul : (A⁻¹ * A).toEuclideanLin x = 0 := by
      calc (A⁻¹ * A).toEuclideanLin x = A⁻¹.toEuclideanLin (A.toEuclideanLin x) := by
            simp [Matrix.toEuclideanLin]
        _ = 0 := by rw [hx, map_zero]
    rw [Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA_unit)] at hmul
    simpa [Matrix.toEuclideanLin] using hmul
  have hL_det : L.det = 1 := by
    rw [Matrix.det_fin_three]; dsimp [L]; norm_num
  have hL_unit : IsUnit L := (Matrix.isUnit_iff_isUnit_det L).mpr (by rw [hL_det]; exact isUnit_one)
  have hker_inf : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin = ⊥ := by
    simp [hkerA]
  have hb0_pos : 0 < b.ofLp 0 := by
    have hb0 : b.ofLp 0 = (A.toEuclideanLin xTrue).ofLp 0 + eps.ofLp 0 := rfl
    have hAx0 : (A.toEuclideanLin xTrue).ofLp 0 = A 0 0 := by
      change (A *ᵥ xTrue.ofLp) 0 = A 0 0
      simp [xTrue, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hb0, hAx0]
    exact add_pos (gaussianBlurMatrix_pos 3 0 0) (by dsimp [eps]; norm_num)
  have hb1_pos : 0 < b.ofLp 1 := by
    have hb1 : b.ofLp 1 = (A.toEuclideanLin xTrue).ofLp 1 + eps.ofLp 1 := rfl
    have hAx1 : (A.toEuclideanLin xTrue).ofLp 1 = A 1 0 := by
      change (A *ᵥ xTrue.ofLp) 1 = A 1 0
      simp [xTrue, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hb1, hAx1]; dsimp [eps]; rw [add_zero]
    exact gaussianBlurMatrix_pos 3 1 0
  have hb2_pos : 0 < b.ofLp 2 := by
    have hb2 : b.ofLp 2 = (A.toEuclideanLin xTrue).ofLp 2 + eps.ofLp 2 := rfl
    have hAx2 : (A.toEuclideanLin xTrue).ofLp 2 = A 2 0 := by
      change (A *ᵥ xTrue.ofLp) 2 = A 2 0
      simp [xTrue, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hb2, hAx2]; dsimp [eps]; rw [add_zero]
    exact gaussianBlurMatrix_pos 3 2 0
  have hb_ne : b ≠ 0 := by
    intro h0; exact hb0_pos.ne' (congr_fun (congr_arg WithLp.ofLp h0) 0)
  have hr₀ : b - A.toEuclideanLin (0 : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
    simpa [map_zero, sub_zero] using hb_ne
  let st₁ := irFgmresStep A b L lam p tau (irFgmresInit A b 0)
  let z₁ : EuclideanSpace ℝ (Fin 3) := stepFAZ (irFgmresInit A b 0).V
    ((irFgmresInit A b 0).W * L) (Nat.succ_pos 0)
  have hZ1_apply : ∀ cVec : EuclideanSpace ℝ (Fin 1), st₁.Z.toEuclideanLin cVec =
      cVec.ofLp 0 • z₁ := fun cVec ↦ by
    apply WithLp.ofLp_injective 2; ext i
    change (appendCol (irFgmresInit A b 0).Z z₁ *ᵥ cVec.ofLp) i = _
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one]
    change appendCol (irFgmresInit A b 0).Z z₁ i (Fin.last 0) * cVec.ofLp 0 = _
    rw [appendCol_apply_last, mul_comm]; rfl
  have hz₁_def : z₁ = L⁻¹.toEuclideanLin (‖b‖⁻¹ • b) := by
    rw [show z₁ = stepFAZ (irFgmresInit A b 0).V ((irFgmresInit A b 0).W * L) (Nat.succ_pos 0)
      from rfl, stepFAZ_def]
    have hW1 : (irFgmresInit A b 0).W = 1 := rfl
    rw [hW1, Matrix.one_mul]
    congr 1; apply WithLp.ofLp_injective 2; ext i
    change ((initUnitCol (b - A.toEuclideanLin 0)) i 0) = _
    rw [initUnitCol_def, Matrix.of_apply]; simp
  have hx1_span : ∃ t₁ : ℝ, (run 1).x = t₁ • L⁻¹.toEuclideanLin b := by
    obtain ⟨y₁, hy₁⟩ :=
      (isLeast_irnWeightedObj_range_of_mem_range A b (1 : Matrix (Fin 3) (Fin 3) ℝ) L st₁.Z
        (by norm_num : (0 : ℝ) ≤ lam) (Submodule.zero_mem _)).1
    change st₁.Z.toEuclideanLin y₁ = st₁.x at hy₁
    have hrx : (run 1).x = st₁.x := rfl
    rw [hrx, ← hy₁, hZ1_apply, hz₁_def, map_smul, smul_smul]
    exact ⟨y₁.ofLp 0 * ‖b‖⁻¹, rfl⟩
  obtain ⟨t₁, ht₁⟩ := hx1_span
  have hL_inv : L⁻¹ = Matrix.of ![![1, 0, 0], ![1, 1, 0], ![1, 1, 1]] := by
    have hmul : L * Matrix.of ![![1, 0, 0], ![1, 1, 0], ![1, 1, 1]] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [L, Matrix.mul_apply, Fin.sum_univ_three]
    have hunit' := (Matrix.isUnit_iff_isUnit_det L).mp hL_unit
    calc L⁻¹ = L⁻¹ * (L * Matrix.of ![![1, 0, 0], ![1, 1, 0], ![1, 1, 1]]) := by
          rw [hmul, Matrix.mul_one]
      _ = (L⁻¹ * L) * Matrix.of ![![1, 0, 0], ![1, 1, 0], ![1, 1, 1]] := by rw [Matrix.mul_assoc]
      _ = Matrix.of ![![1, 0, 0], ![1, 1, 0], ![1, 1, 1]] := by
          rw [Matrix.nonsing_inv_mul L hunit', Matrix.one_mul]
  have ht₁_ne : t₁ ≠ 0 := by
    intro h0
    have hx1_0 : (run 1).x = 0 := by rw [ht₁, h0, zero_smul]
    have hmin1 := (isLeast_irnWeightedObj_range_of_mem_range A b (1 : Matrix (Fin 3) (Fin 3) ℝ)
      L st₁.Z (by norm_num : (0 : ℝ) ≤ lam) (Submodule.zero_mem _)).2
    have hx1_eq_st : (run 1).x = st₁.x := rfl
    have hmem_z₁ : z₁ ∈ LinearMap.range st₁.Z.toEuclideanLin := ⟨EuclideanSpace.single 0 1, by
      rw [hZ1_apply]; simp [EuclideanSpace.single]⟩
    have hobj0 : irnWeightedObj A b 1 L lam 0 = ‖b‖ ^ 2 := by
      simp [irnWeightedObj_def]
    have hAz1_ne : A.toEuclideanLin z₁ ≠ 0 := fun hA0 ↦ by
      have hz_zero : z₁ = 0 := by
        rw [← Submodule.mem_bot ℝ, ← hkerA]; exact hA0
      have hb_zero : ‖b‖⁻¹ • b = 0 := by
        rw [hz₁_def] at hz_zero
        have hLinv_inj : L.toEuclideanLin (L⁻¹.toEuclideanLin (‖b‖⁻¹ • b)) =
            ‖b‖⁻¹ • b := by
          calc L.toEuclideanLin (L⁻¹.toEuclideanLin (‖b‖⁻¹ • b))
              = (L * L⁻¹).toEuclideanLin (‖b‖⁻¹ • b) := by
                  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
            _ = ‖b‖⁻¹ • b := by
                  rw [Matrix.mul_nonsing_inv L ((Matrix.isUnit_iff_isUnit_det L).mp hL_unit)]
                  simp [Matrix.toEuclideanLin]
        rw [hz_zero, map_zero] at hLinv_inj
        exact hLinv_inj.symm
      have hn1 : ‖‖b‖⁻¹ • b‖ = 1 := norm_smul_inv_norm hb_ne
      rw [hb_zero, norm_zero] at hn1
      norm_num at hn1
    have hinner_pos : 0 < ⟪A.toEuclideanLin z₁, b⟫_ℝ := by
      have hz_pos : ∀ i : Fin 3, 0 < z₁.ofLp i := by
        have hLinv_b : ∀ i : Fin 3, 0 < (L⁻¹.toEuclideanLin b).ofLp i := by
          intro i; change 0 < (L⁻¹ *ᵥ b.ofLp) i
          rw [hL_inv, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          fin_cases i
          · change 0 < 1 * b.ofLp 0 + 0 * b.ofLp 1 + 0 * b.ofLp 2; linarith
          · change 0 < 1 * b.ofLp 0 + 1 * b.ofLp 1 + 0 * b.ofLp 2; linarith
          · change 0 < 1 * b.ofLp 0 + 1 * b.ofLp 1 + 1 * b.ofLp 2; linarith
        have hn : 0 < ‖b‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hb_ne)
        intro i; rw [hz₁_def, map_smul]; exact mul_pos hn (hLinv_b i)
      have hAz_pos : ∀ i : Fin 3, 0 < (A.toEuclideanLin z₁).ofLp i := fun i ↦ by
        change 0 < (A *ᵥ z₁.ofLp) i
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        exact add_pos (add_pos (mul_pos (gaussianBlurMatrix_pos 3 i 0) (hz_pos 0))
          (mul_pos (gaussianBlurMatrix_pos 3 i 1) (hz_pos 1)))
          (mul_pos (gaussianBlurMatrix_pos 3 i 2) (hz_pos 2))
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      exact add_pos (add_pos (mul_pos hb0_pos (hAz_pos 0)) (mul_pos hb1_pos (hAz_pos 1)))
        (mul_pos hb2_pos (hAz_pos 2))
    let Lz_sq : ℝ := ‖((1 : Matrix (Fin 3) (Fin 3) ℝ) * L).toEuclideanLin z₁‖ ^ 2
    let δ : ℝ := ⟪A.toEuclideanLin z₁, b⟫_ℝ / (‖A.toEuclideanLin z₁‖ ^ 2 + lam * Lz_sq)
    have hden_pos : 0 < ‖A.toEuclideanLin z₁‖ ^ 2 + lam * Lz_sq :=
      add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr hAz1_ne))
        (mul_nonneg (by dsimp [lam]; norm_num) (sq_nonneg _))
    have hle_d := hmin1 (δ • z₁) (Submodule.smul_mem _ _ hmem_z₁)
    change irnWeightedObj A b 1 L lam st₁.x ≤ _ at hle_d
    rw [← hx1_eq_st, hx1_0, hobj0, irnWeightedObj_def] at hle_d
    have hres_d : ‖A.toEuclideanLin (δ • z₁) - b‖ ^ 2 =
        ‖b‖ ^ 2 - 2 * δ * ⟪A.toEuclideanLin z₁, b⟫_ℝ + δ ^ 2 * ‖A.toEuclideanLin z₁‖ ^ 2 := by
      rw [map_smul, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_left]; ring
    have hreg_d : ‖((1 : Matrix (Fin 3) (Fin 3) ℝ) * L).toEuclideanLin (δ • z₁)‖ ^ 2 =
        δ ^ 2 * Lz_sq := by
      dsimp [Lz_sq]; rw [map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hres_d, hreg_d] at hle_d
    have hpos_diff : 0 <
        ⟪A.toEuclideanLin z₁, b⟫_ℝ ^ 2 / (‖A.toEuclideanLin z₁‖ ^ 2 + lam * Lz_sq) :=
      div_pos (sq_pos_of_pos hinner_pos) hden_pos
    have hle0 : ‖b‖ ^ 2 - (‖b‖ ^ 2 - 2 * δ * ⟪A.toEuclideanLin z₁, b⟫_ℝ +
        δ ^ 2 * ‖A.toEuclideanLin z₁‖ ^ 2 + lam * (δ ^ 2 * Lz_sq)) ≤ 0 :=
      sub_nonpos.mpr hle_d
    have hsub : ‖b‖ ^ 2 - (‖b‖ ^ 2 - 2 * δ * ⟪A.toEuclideanLin z₁, b⟫_ℝ +
        δ ^ 2 * ‖A.toEuclideanLin z₁‖ ^ 2 + lam * (δ ^ 2 * Lz_sq)) =
        ⟪A.toEuclideanLin z₁, b⟫_ℝ ^ 2 / (‖A.toEuclideanLin z₁‖ ^ 2 + lam * Lz_sq) := by
      dsimp [δ]; field_simp [hden_pos.ne']; ring
    rw [hsub] at hle0
    exact not_lt_of_ge hle0 hpos_diff
  have hx1_ne : (run 1).x ≠ 0 := by
    intro h0
    have hLinv_b_ne : L⁻¹.toEuclideanLin b ≠ 0 := fun hLb ↦ hb_ne <| by
      have hmul : L.toEuclideanLin (L⁻¹.toEuclideanLin b) = b := by
        calc L.toEuclideanLin (L⁻¹.toEuclideanLin b) = (L * L⁻¹).toEuclideanLin b := by
              simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
          _ = b := by
              rw [Matrix.mul_nonsing_inv L ((Matrix.isUnit_iff_isUnit_det L).mp hL_unit)]
              simp [Matrix.toEuclideanLin]
      rwa [hLb, map_zero, eq_comm] at hmul
    rw [ht₁, smul_eq_zero] at h0
    exact h0.elim ht₁_ne hLinv_b_ne
  have hq_ne : A.toEuclideanLin (‖(run 1).x‖⁻¹ • (run 1).x) ≠ 0 := by
    intro h0
    have hu : ‖(run 1).x‖⁻¹ • (run 1).x = 0 := by
      rw [← Submodule.mem_bot ℝ, ← hkerA]; exact h0
    have hn1 : ‖‖(run 1).x‖⁻¹ • (run 1).x‖ = 1 := norm_smul_inv_norm hx1_ne
    rw [hu, norm_zero] at hn1; norm_num at hn1
  have hrPerp_ne : let q := A.toEuclideanLin (‖(run 1).x‖⁻¹ • (run 1).x)
      let v1 := ‖q‖⁻¹ • q
      let r1 := b - A.toEuclideanLin (run 1).x
      r1 - ⟪v1, r1⟫_ℝ • v1 ≠ 0 := by
    intro q v1 r1 h0
    let w : EuclideanSpace ℝ (Fin 3) := A.toEuclideanLin (L⁻¹.toEuclideanLin b)
    have hq_collinear : ∃ α : ℝ, α ≠ 0 ∧ q = α • w := by
      dsimp [q]; rw [ht₁, map_smul, map_smul]
      refine ⟨‖t₁ • L⁻¹.toEuclideanLin b‖⁻¹ * t₁,
        mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (by rw [← ht₁]; exact hx1_ne))) ht₁_ne, ?_⟩
      rw [smul_smul]
    obtain ⟨α, hα_ne, hq_eq⟩ := hq_collinear
    have hb_collinear : ∃ β : ℝ, b = β • w := by
      have hr1_mem : r1 = ⟪v1, r1⟫_ℝ • v1 := sub_eq_zero.mp h0
      have hb_eq : b = A.toEuclideanLin (run 1).x + ⟪v1, r1⟫_ℝ • v1 := by
        dsimp [r1] at hr1_mem; rw [← hr1_mem]; abel
      have hAx1 : A.toEuclideanLin (run 1).x = t₁ • w := by
        rw [ht₁, map_smul]
      have hv1_eq : v1 = (‖q‖⁻¹ * α) • w := by dsimp [v1]; rw [hq_eq, smul_smul]
      have hvr : ⟪v1, r1⟫_ℝ • v1 = (⟪v1, r1⟫_ℝ * (‖q‖⁻¹ * α)) • w := by
        conv_lhs => arg 2; rw [hv1_eq]
        rw [smul_smul]
      rw [hb_eq, hAx1, hvr, ← add_smul]
      exact ⟨t₁ + ⟪v1, r1⟫_ℝ * (‖q‖⁻¹ * α), rfl⟩
    obtain ⟨β, hβ⟩ := hb_collinear
    have hLinv_b : (L⁻¹.toEuclideanLin b).ofLp = ![b.ofLp 0, b.ofLp 0 + b.ofLp 1,
        b.ofLp 0 + b.ofLp 1 + b.ofLp 2] := by
      ext i; change (L⁻¹ *ᵥ b.ofLp) i = _
      rw [hL_inv, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      fin_cases i <;> simp
    have hw_eval0 : w.ofLp 0 = c * (b.ofLp 0 + r * (b.ofLp 0 + b.ofLp 1) +
        r ^ 4 * (b.ofLp 0 + b.ofLp 1 + b.ofLp 2)) := by
      change (A *ᵥ (L⁻¹.toEuclideanLin b).ofLp) 0 = _
      rw [hLinv_b, hA_eq, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
        dotProduct, Fin.sum_univ_three]
      simp
    have hw_eval1 : w.ofLp 1 = c * (r * b.ofLp 0 + (b.ofLp 0 + b.ofLp 1) +
        r * (b.ofLp 0 + b.ofLp 1 + b.ofLp 2)) := by
      change (A *ᵥ (L⁻¹.toEuclideanLin b).ofLp) 1 = _
      rw [hLinv_b, hA_eq, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
        dotProduct, Fin.sum_univ_three]
      simp
    have hw_pos : 0 < w.ofLp 0 := by rw [hw_eval0]; positivity
    have hw_lt : w.ofLp 0 < w.ofLp 1 := by
      rw [hw_eval0, hw_eval1]
      have hd : c * (r * b.ofLp 0 + (b.ofLp 0 + b.ofLp 1) +
          r * (b.ofLp 0 + b.ofLp 1 + b.ofLp 2)) -
          c * (b.ofLp 0 + r * (b.ofLp 0 + b.ofLp 1) +
          r ^ 4 * (b.ofLp 0 + b.ofLp 1 + b.ofLp 2)) =
          c * ((1 - r) * b.ofLp 1 + (r - r ^ 4) * (b.ofLp 0 + b.ofLp 1 + b.ofLp 2)) := by ring
      have hrr4 : 0 < r - r ^ 4 := by
        have hlt : r ^ 4 < r := by
          calc r ^ 4 = r * r ^ 3 := by ring
            _ < r * 1 := mul_lt_mul_of_pos_left (pow_lt_one₀ hr_pos.le hr_lt1 (by decide)) hr_pos
            _ = r := mul_one r
        linarith
      have hpos_d : 0 < c * ((1 - r) * b.ofLp 1 + (r - r ^ 4) * (b.ofLp 0 + b.ofLp 1 + b.ofLp 2)) :=
        mul_pos hc_pos (add_pos (mul_pos (sub_pos.mpr hr_lt1) hb1_pos)
          (mul_pos hrr4 (add_pos (add_pos hb0_pos hb1_pos) hb2_pos)))
      linarith
    have hb_gt : b.ofLp 1 < b.ofLp 0 := by
      have hb0_eq : b.ofLp 0 = c + 1 / 100 := by
        have hb0 : b.ofLp 0 = (A.toEuclideanLin xTrue).ofLp 0 + eps.ofLp 0 := rfl
        have hAx0 : (A.toEuclideanLin xTrue).ofLp 0 = A 0 0 := by
          change (A *ᵥ xTrue.ofLp) 0 = A 0 0
          simp [xTrue, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        have hA00 : A 0 0 = c := by rw [hA_eq]; simp
        rw [hb0, hAx0, hA00]; rfl
      have hb1_eq : b.ofLp 1 = c * r := by
        have hb1 : b.ofLp 1 = (A.toEuclideanLin xTrue).ofLp 1 + eps.ofLp 1 := rfl
        have hAx1 : (A.toEuclideanLin xTrue).ofLp 1 = A 1 0 := by
          change (A *ᵥ xTrue.ofLp) 1 = A 1 0
          simp [xTrue, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        have hA10 : A 1 0 = c * r := by rw [hA_eq]; simp
        rw [hb1, hAx1, hA10]; dsimp [eps]; ring
      rw [hb0_eq, hb1_eq]
      have hcr_lt : c * r < c := by
        simpa only [mul_one] using mul_lt_mul_of_pos_left hr_lt1 hc_pos
      linarith
    have hb0' : b.ofLp 0 = β * w.ofLp 0 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) hβ
    have hb1' : b.ofLp 1 = β * w.ofLp 1 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 1) hβ
    have hβ_pos : 0 < β := by nlinarith
    nlinarith [mul_lt_mul_of_pos_left hw_lt hβ_pos]
  obtain ⟨hrst_aug, _, hrst_mem, _, _⟩ :=
    cirFgmresRestartInit_invariant A b (run 1).W hx1_ne hq_ne hrPerp_ne
  have htraj_cir : IsCIRFGMRESTrajectory A b L lam p tau xSeq :=
    isCIRFGMRESTrajectory_cirFgmresRun A L b 0 lam p tau restart
  have htraj_sq : IsSquareSolverTrajectory A b L lam p tau xSeq :=
    Or.inr (Or.inr (Or.inl htraj_cir))
  have hmono : ∀ k : ℕ, irnTrueSmoothedObj A b L lam p tau (xSeq (k + 1)) ≤
      irnTrueSmoothedObj A b L lam p tau (xSeq k) := fun k ↦
    (irnTrueSmoothedObj_le_of_trajectory A b L (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) htraj_sq k).2
  obtain ⟨hC, hsub⟩ := exists_subseq_tendsto_of_trajectory A b L
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hker_inf htraj_sq
  refine ⟨hA_det_pos, hA_unit, hkerA, hL_det, hL_unit, hker_inf, hb_ne,
    by norm_num, by norm_num, by norm_num, by norm_num,
    (irFgmresInit_invariant A hr₀).1, (irFlsqrInit_invariant A hr₀).1,
    hrst_aug, hrst_mem, htraj_cir, htraj_sq, hmono, hC, hsub,
    existsUnique_isMin_irnTrueSmoothedObj A b L (by norm_num) (by norm_num) (by norm_num) hker_inf⟩

end JointNonVacuity

end Papers.arxiv_2502_02303
