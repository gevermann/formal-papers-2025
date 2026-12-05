module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naiqi Li, Yuqiu Xie, Peiyuan Liu, Tao Dai,
   Yong Jiang, Shu-Tao Xia, "Efficient Differentiable Approximation of Generalized Low-rank
   Regularization", arXiv:2505.15407 (v1), https://arxiv.org/abs/2505.15407. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_15407.Convergence

import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Moments.Pi

/-!
# Counterexamples for Source Discrepancies in `arXiv:2505.15407v1`

Provides compiling counterexamples on genuine canonical matrix carriers (`Matrix (Fin 1) (Fin 1) ℝ`)
for the mathematical discrepancies documented in `README.md#formalization-notes`:

1. **`the:conv_root` (`Theorem 3`)**:
   - `erratum_the_conv_root_equality`: even for the positive-definite matrix
     `S = (1 : Matrix (Fin 1) (Fin 1) ℝ)`, `approxSqrt S k = CFC.sqrt S` for all `k : ℕ`, so the
     literal norm equality `‖X_k - S^{1/2}‖ = C * 2^{-k}` fails for every `C > 0`.
   - `erratum_the_conv_root_non_psd`: without positive semidefiniteness, for
     `S = (-1 : Matrix (Fin 1) (Fin 1) ℝ)`, every Newton–Schulz iterate satisfies
     `(approxSqrt S k) 0 0 ≤ -1` and `1 ≤ ‖approxSqrt S k - CFC.sqrt S‖`, so `approxSqrt S k`
     does not converge to `CFC.sqrt S`.
2. **`the:main_convg` (`Theorem 4`)**:
   - `erratum_the_main_convg`: on `S = (1 : Matrix (Fin 1) (Fin 1) ℝ)` with `p = 1`, `α = 1 / 2`,
     `k₁ = 0`, `k₂ = 0`, and `ε = 1 / 4`, the estimator `schattenNormEst S 1 (1 / 2) 0 0` has
     mean `1 / 2` and variance `1 / (2 * N)`, so the event probability is at most `8 / N → 0`
     while the paper's bound with denominator `(ε + E(k₁, k₂))^2` approaches `1` as `N → ∞`.
3. **`prop:taylor_convg2` (`Proposition 8`)**:
   - `erratum_prop_taylor_convg2_negative_eps`: for `h(x) = -x^2` and `T = 1` on `S = 1`,
     omitting absolute values on `R_T(σ_i)` yields `ε' = -1 < 0`, making the left-hand side `0`
     while the paper's right-hand side approaches `1` as `N → ∞`.
   - `erratum_prop_taylor_convg2_bias_sign`: even for `h(x) = x` and `T = 1` (where `R_1(1) = 0`),
     the inherited denominator `(ε + E)^2` produces a strict violation for large `N`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder MatrixOrder InnerProductSpace Topology

namespace Papers.arxiv_2505_15407

private lemma finOne_one_ne_zero : (1 : Matrix (Fin 1) (Fin 1) ℝ) ≠ 0 := by
  intro h
  have h0 := congrFun (congrFun h 0) 0
  simp at h0

private lemma finOne_one_rank : (1 : Matrix (Fin 1) (Fin 1) ℝ).rank = 1 := by
  have hpos : 0 < (1 : Matrix (Fin 1) (Fin 1) ℝ).rank := by
    by_contra h0
    have hr0 : (1 : Matrix (Fin 1) (Fin 1) ℝ).rank = 0 := by omega
    rw [(1 : Matrix (Fin 1) (Fin 1) ℝ).rank_eq_finrank_range_toEuclideanLin,
      Submodule.finrank_eq_zero] at hr0
    have hv : (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (EuclideanSpace.single 0 1) = 0 := by
      have hmem : (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (EuclideanSpace.single 0 1) ∈
          LinearMap.range (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin :=
        LinearMap.mem_range_self _ _
      rw [hr0, Submodule.mem_bot] at hmem
      exact hmem
    have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hv
    simp [Matrix.toEuclideanLin] at h00
  have hle : (1 : Matrix (Fin 1) (Fin 1) ℝ).rank ≤ 1 := by
    simpa only [Fintype.card_fin] using (1 : Matrix (Fin 1) (Fin 1) ℝ).rank_le_card_height
  omega

open scoped Matrix.Norms.L2Operator in
private lemma finOne_one_singularValue_zero :
    singularValue (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 = 1 := by
  rw [singularValue_zero_eq_l2_opNorm, norm_one]

private lemma finOne_one_schattenPowSum (p : ℕ) :
    schattenPowSum (1 : Matrix (Fin 1) (Fin 1) ℝ) p = 1 := by
  rw [schattenPowSum_def]
  have hbij := Finset.sum_bij
    (s := (Finset.univ : Finset (Fin (1 : Matrix (Fin 1) (Fin 1) ℝ).rank)))
    (t := (Finset.univ : Finset (Fin 1)))
    (f := fun i : Fin (1 : Matrix (Fin 1) (Fin 1) ℝ).rank ↦
      singularValue (1 : Matrix (Fin 1) (Fin 1) ℝ) i ^ p)
    (g := fun i : Fin 1 ↦ singularValue (1 : Matrix (Fin 1) (Fin 1) ℝ) i ^ p)
    (fun i _ ↦ Fin.cast finOne_one_rank i)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun a _ b _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun j _ ↦ ⟨Fin.cast finOne_one_rank.symm j, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)
  rw [hbij]
  simp [finOne_one_singularValue_zero]

private lemma finOne_one_schattenNorm (p : ℕ) (hp : 0 < p) :
    Matrix.schattenNorm (p : ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
  have hpow : Matrix.schattenNorm (p : ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) ^ p = 1 := by
    rw [← schattenPowSum_eq_schattenNorm_pow _ hp, finOne_one_schattenPowSum]
  have hnn : 0 ≤ Matrix.schattenNorm (p : ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    Matrix.schattenNorm_nonneg p _
  exact (pow_eq_one_iff_of_nonneg hnn hp.ne').mp hpow

private lemma finOne_one_entryFrobeniusNorm :
    (1 : Matrix (Fin 1) (Fin 1) ℝ).entryFrobeniusNorm = 1 := by
  rw [Matrix.entryFrobeniusNorm_def, ← Real.sqrt_eq_rpow]
  simp

private lemma approxSqrt_finOne_one (k : ℕ) :
    approxSqrt (1 : Matrix (Fin 1) (Fin 1) ℝ) k = 1 := by
  let S : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hpair : ∀ m : ℕ,
      Matrix.newtonSchulzSqrtY S m = 1 ∧ Matrix.newtonSchulzSqrtZ S m = 1 := by
    intro m
    induction m with
    | zero =>
      simp [S, finOne_one_entryFrobeniusNorm]
    | succ m ih =>
      rw [Matrix.newtonSchulzSqrtY_succ, Matrix.newtonSchulzSqrtZ_succ, ih.1, ih.2,
        Matrix.one_mul, Matrix.mul_one]
      have hsub : 3 • (1 : Matrix (Fin 1) (Fin 1) ℝ) - 1 = (2 : ℝ) • 1 := by
        ext i j
        fin_cases i
        fin_cases j
        rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_eq,
          nsmul_eq_mul, smul_eq_mul]
        norm_num
      rw [hsub, Matrix.mul_one, smul_smul]
      norm_num
  rw [approxSqrt_def, Matrix.newtonSchulzSqrtApprox_def, finOne_one_entryFrobeniusNorm,
    Real.sqrt_one, RCLike.ofReal_one, one_smul]
  exact (hpair k).1

open scoped Matrix.Norms.L2Operator in
/-- **Counterexample 1a (`the:conv_root`, equality vs. inequality)**:
even on the positive-definite matrix `S = (1 : Matrix (Fin 1) (Fin 1) ℝ)`,
`approxSqrt S k = CFC.sqrt S` for every `k : ℕ`, so the literal equality
`‖approxSqrt S k - CFC.sqrt S‖ = C * (1 / 2) ^ k` fails for every `C > 0`. -/
theorem erratum_the_conv_root_equality :
    let S : Matrix (Fin 1) (Fin 1) ℝ := 1
    S.PosSemidef ∧
      (∀ k : ℕ, ‖approxSqrt S k - CFC.sqrt S‖ = 0) ∧
      ¬ ∃ C > 0, ∀ k : ℕ, ‖approxSqrt S k - CFC.sqrt S‖ = C * (1 / 2 : ℝ) ^ k := by
  intro S
  have hzero : ∀ k : ℕ, ‖approxSqrt S k - CFC.sqrt S‖ = 0 := fun k ↦ by
    rw [approxSqrt_finOne_one k, CFC.sqrt_one, sub_self, norm_zero]
  refine ⟨Matrix.PosSemidef.one, hzero, ?_⟩
  rintro ⟨C, hC, hEq⟩
  have h0 := hEq 0
  rw [hzero 0, pow_zero, mul_one] at h0
  linarith

private lemma newtonSchulzSqrtPair_finOne_neg_one (k : ℕ) :
    (Matrix.newtonSchulzSqrtY (-1 : Matrix (Fin 1) (Fin 1) ℝ) k) 0 0 ≤ -1 ∧
      1 ≤ (Matrix.newtonSchulzSqrtZ (-1 : Matrix (Fin 1) (Fin 1) ℝ) k) 0 0 := by
  let S : Matrix (Fin 1) (Fin 1) ℝ := -1
  have hfrob : S.entryFrobeniusNorm = 1 := Matrix.newtonSchulzSqrtApprox_neg_one_witness.2.1
  induction k with
  | zero =>
    rw [Matrix.newtonSchulzSqrtY_zero_step, Matrix.newtonSchulzSqrtZ_zero_step, hfrob]
    simp
  | succ k ih =>
    rcases ih with ⟨hy, hz⟩
    rw [Matrix.newtonSchulzSqrtY_succ, Matrix.newtonSchulzSqrtZ_succ]
    set Yk := Matrix.newtonSchulzSqrtY S k
    set Zk := Matrix.newtonSchulzSqrtZ S k
    have hZy_le : Zk 0 0 * Yk 0 0 ≤ -1 := by nlinarith
    have h3 : (3 • (1 : Matrix (Fin 1) (Fin 1) ℝ) - Zk * Yk) 0 0 = 3 - Zk 0 0 * Yk 0 0 := by
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, nsmul_eq_mul, mul_one,
        Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      norm_num
    have hY_next :
        ((1 / 2 : ℝ) • (Yk * (3 • (1 : Matrix (Fin 1) (Fin 1) ℝ) - Zk * Yk))) 0 0 =
          (1 / 2 : ℝ) * (Yk 0 0 * (3 - Zk 0 0 * Yk 0 0)) := by
      rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, h3]
    have hZ_next :
        ((1 / 2 : ℝ) • ((3 • (1 : Matrix (Fin 1) (Fin 1) ℝ) - Zk * Yk) * Zk)) 0 0 =
          (1 / 2 : ℝ) * ((3 - Zk 0 0 * Yk 0 0) * Zk 0 0) := by
      rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, h3]
    rw [hY_next, hZ_next]
    constructor <;> nlinarith

open scoped Matrix.Norms.L2Operator in
/-- **Counterexample 1b (`the:conv_root`, missing positive-semidefiniteness hypothesis)**:
for `S = (-1 : Matrix (Fin 1) (Fin 1) ℝ)` (symmetric but not positive semidefinite),
every coupled Newton–Schulz iterate satisfies `(approxSqrt S k) 0 0 ≤ -1` and
`1 ≤ ‖approxSqrt S k - CFC.sqrt S‖`, so `approxSqrt S k` does not converge to `CFC.sqrt S`. -/
theorem erratum_the_conv_root_non_psd :
    let S : Matrix (Fin 1) (Fin 1) ℝ := -1
    S.IsHermitian ∧
      ¬ S.PosSemidef ∧
      (∀ k : ℕ, (approxSqrt S k) 0 0 ≤ -1) ∧
      (∀ k : ℕ, 1 ≤ ‖approxSqrt S k - CFC.sqrt S‖) ∧
      ¬ Tendsto (approxSqrt S) atTop (𝓝 (CFC.sqrt S)) := by
  intro S
  have hherm : S.IsHermitian := by
    ext i j
    fin_cases i
    fin_cases j
    simp [S]
  have hnpsd : ¬ S.PosSemidef := (Matrix.newtonSchulzSqrtApprox_neg_one_witness).1
  have hfrob : S.entryFrobeniusNorm = 1 := Matrix.newtonSchulzSqrtApprox_neg_one_witness.2.1
  have hle_neg1 : ∀ k : ℕ, (approxSqrt S k) 0 0 ≤ -1 := fun k ↦ by
    rw [approxSqrt_def, Matrix.newtonSchulzSqrtApprox_def, hfrob, Real.sqrt_one,
      RCLike.ofReal_one, one_smul]
    exact (newtonSchulzSqrtPair_finOne_neg_one k).1
  have hsqrt0 : CFC.sqrt S = 0 :=
    CFC.sqrt_of_not_nonneg fun hnonneg ↦ hnpsd (Matrix.nonneg_iff_posSemidef.mp hnonneg)
  have hnorm_ge : ∀ k : ℕ, 1 ≤ ‖approxSqrt S k - CFC.sqrt S‖ := fun k ↦ by
    rw [hsqrt0, sub_zero]
    have h00 := Matrix.norm_apply_le_l2_opNorm (approxSqrt S k) 0 0
    have hle := hle_neg1 k
    have habs : 1 ≤ |(approxSqrt S k) 0 0| := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    simpa only [Real.norm_eq_abs] using habs.trans h00
  refine ⟨hherm, hnpsd, hle_neg1, hnorm_ge, ?_⟩
  intro htend
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend (1 / 2) (by norm_num)
  have h1 := hnorm_ge N
  have h2 := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h2
  linarith

private lemma finOne_one_prob_le {N : ℕ} (hN : 0 < N) :
    (stdGaussianSample 1 N).real
        {g : Fin N → EuclideanSpace ℝ (Fin 1) |
          |schattenNormEst (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 (1 / 2) 0 0 g - 1| ≤ 1 / 4} ≤
      8 / (N : ℝ) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  let S : Matrix (Fin 1) (Fin 1) ℝ := 1
  let B : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
  have hB_herm : B.IsHermitian := by
    ext i j
    fin_cases i
    fin_cases j
    simp [B]
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun u ↦ ⟪u, B.toEuclideanLin u⟫_ℝ
  have hf_lp : MemLp f 2 (stdGaussian (EuclideanSpace ℝ (Fin 1))) :=
    memLp_two_inner_toEuclideanLin_stdGaussian B
  have hf_mean : (∫ u, f u ∂stdGaussian (EuclideanSpace ℝ (Fin 1))) = 1 / 2 := by
    rw [integral_inner_toEuclideanLin_stdGaussian B]
    simp [B]
  have hf_var : Var[f; stdGaussian (EuclideanSpace ℝ (Fin 1))] = 1 / 2 := by
    rw [variance_inner_toEuclideanLin_hermitian_stdGaussian hB_herm]
    have h2 : Matrix.schattenNorm 2 B ^ 2 = 1 / 4 := by
      have hpos : (0 : ℝ) < 2 := two_pos
      rw [show B = (1 / 2 : ℝ) • S from rfl, Matrix.schattenNorm_smul hpos,
        Real.norm_of_nonneg (by norm_num),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        finOne_one_schattenNorm 2 (by norm_num)]
      norm_num
    rw [h2]
    norm_num
  have hest_eq : ∀ g : Fin N → EuclideanSpace ℝ (Fin 1),
      schattenNormEst S 1 (1 / 2) 0 0 g =
        (∑ j : Fin N, f (g j)) / (Fintype.card (Fin N) : ℝ) := by
    intro g
    rw [schattenNormEst_def, Fintype.card_fin]
    have hmul : (1 / (N : ℝ)) * ∑ j : Fin N,
        ⟪approxProject S (g j) (1 / 2) 0,
          (approxRoot (S * Sᵀ) 1 0).toEuclideanLin (g j)⟫_ℝ =
        (∑ j : Fin N, f (g j)) / (N : ℝ) := by
      have hterm : ∀ j : Fin N,
          ⟪approxProject S (g j) (1 / 2) 0,
            (approxRoot (S * Sᵀ) 1 0).toEuclideanLin (g j)⟫_ℝ = f (g j) := by
        intro j
        have hproj : approxProject S (g j) (1 / 2) 0 = B.toEuclideanLin (g j) := by
          rw [approxProject_def, approxPinverse_zero]
          simp [S, B]
        have hroot : approxRoot (S * Sᵀ) 1 0 = 1 := by
          rw [approxRoot_one_exp]
          simpa [S] using approxSqrt_finOne_one 0
        have hone : (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin (g j) = g j := by
          ext i
          simp [Matrix.toEuclideanLin]
        rw [hproj, hroot, hone, real_inner_comm]
      simp_rw [hterm]
      ring
    exact hmul
  have hsub :
      {g : Fin N → EuclideanSpace ℝ (Fin 1) |
        |schattenNormEst S 1 (1 / 2) 0 0 g - 1| ≤ 1 / 4} ⊆
      {g : Fin N → EuclideanSpace ℝ (Fin 1) |
        (1 / 4 : ℝ) ≤ |(∑ j : Fin N, f (g j)) / (Fintype.card (Fin N) : ℝ) -
          ∫ u, f u ∂stdGaussian (EuclideanSpace ℝ (Fin 1))|} := by
    intro g hg
    simp only [Set.mem_ofPred_eq] at hg ⊢
    rw [← hest_eq g, hf_mean]
    rw [abs_le] at hg
    have hge : 1 / 4 ≤ schattenNormEst S 1 (1 / 2) 0 0 g - 1 / 2 := by linarith
    exact hge.trans (le_abs_self _)
  have hcheb := TauCeti.meas_ge_le_variance_div_card_mul_sq_pi (ι := Fin N) hf_lp
    (by norm_num : (0 : ℝ) < 1 / 4)
  have hmono :
      (stdGaussianSample 1 N).real
          {g | |schattenNormEst S 1 (1 / 2) 0 0 g - 1| ≤ 1 / 4} ≤
        (stdGaussianSample 1 N).real
          {g | (1 / 4 : ℝ) ≤ |(∑ j : Fin N, f (g j)) / (Fintype.card (Fin N) : ℝ) -
            ∫ u, f u ∂stdGaussian (EuclideanSpace ℝ (Fin 1))|} :=
    measureReal_mono hsub
  have hvar_nn : 0 ≤ Var[f; stdGaussian (EuclideanSpace ℝ (Fin 1))] /
      ((Fintype.card (Fin N) : ℝ) * (1 / 4 : ℝ) ^ 2) :=
    div_nonneg (variance_nonneg f _) (by positivity)
  have hreal_le :
      (stdGaussianSample 1 N).real
          {g | (1 / 4 : ℝ) ≤ |(∑ j : Fin N, f (g j)) / (Fintype.card (Fin N) : ℝ) -
            ∫ u, f u ∂stdGaussian (EuclideanSpace ℝ (Fin 1))|} ≤
        Var[f; stdGaussian (EuclideanSpace ℝ (Fin 1))] /
          ((Fintype.card (Fin N) : ℝ) * (1 / 4 : ℝ) ^ 2) :=
    ENNReal.toReal_le_of_le_ofReal hvar_nn hcheb
  refine hmono.trans (hreal_le.trans_eq ?_)
  rw [hf_var, Fintype.card_fin]
  ring

/-- **Counterexample 2 (`the:main_convg`, reversed bias sign `(ε + E(k₁, k₂))^2`)**:
for `S = (1 : Matrix (Fin 1) (Fin 1) ℝ)` (nonzero, positive definite, rank `1`), `p = 1`,
step size `α = 1 / 2` (`0 < α` and `α * σ_1(S)^2 = 1 / 2 < 2`), `k₁ = 0`, `k₂ = 0`, and
`ε = 1 / 4`, the actual concentration probability is at most `8 / N → 0`, so for any
`C₀ : ℝ` and `E₀ ≥ 0` there exists `N ≥ 1` where the probability is strictly smaller than
the paper's bound `1 - 2 * C₀^2 * ‖S‖_2^2 / (N * (‖S‖_1 * (ε + E₀))^2)`. -/
theorem erratum_the_main_convg (C₀ E₀ : ℝ) (hE₀ : 0 ≤ E₀) :
    let S : Matrix (Fin 1) (Fin 1) ℝ := 1
    let α : ℝ := 1 / 2
    let ε : ℝ := 1 / 4
    S ≠ 0 ∧ 0 < α ∧ α * singularValue S 0 ^ 2 < 2 ∧ 0 < ε ∧
      ∃ N : ℕ, 0 < N ∧
        (stdGaussianSample 1 N).real
            {g | |schattenNormEst S 1 α 0 0 g - schattenPowSum S 1| /
              schattenPowSum S 1 ≤ ε} <
          1 - 2 * C₀ ^ 2 * Matrix.schattenNorm (2 : ℝ) S ^ 2 /
            ((N : ℝ) * (schattenPowSum S 1 * (ε + E₀)) ^ 2) := by
  intro S α ε
  have hS_ne : S ≠ 0 := finOne_one_ne_zero
  have hα : 0 < α := by norm_num
  have hαS : α * singularValue S 0 ^ 2 < 2 := by
    rw [finOne_one_singularValue_zero]
    norm_num
  have hε : 0 < ε := by norm_num
  refine ⟨hS_ne, hα, hαS, hε, ?_⟩
  let K : ℝ := 2 * C₀ ^ 2 / (1 / 4 + E₀) ^ 2
  have hK_nn : 0 ≤ K := by positivity
  let N : ℕ := Nat.ceil (16 + 2 * K) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_gt : 16 + 2 * K < (N : ℝ) := by
    have h1 : 16 + 2 * K ≤ (Nat.ceil (16 + 2 * K) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (16 + 2 * K) : ℝ) < (N : ℝ) := by
      exact_mod_cast Nat.lt_succ_self (Nat.ceil (16 + 2 * K))
    linarith
  have hN_gt_16 : (16 : ℝ) < N := by linarith
  have hN_gt_2K : 2 * K < N := by linarith
  refine ⟨N, hN_pos, ?_⟩
  have hprob_le :
      (stdGaussianSample 1 N).real
          {g | |schattenNormEst S 1 α 0 0 g - schattenPowSum S 1| /
            schattenPowSum S 1 ≤ ε} ≤
        8 / (N : ℝ) := by
    have hset :
        {g : Fin N → EuclideanSpace ℝ (Fin 1) |
          |schattenNormEst S 1 α 0 0 g - schattenPowSum S 1| / schattenPowSum S 1 ≤ ε} =
        {g : Fin N → EuclideanSpace ℝ (Fin 1) |
          |schattenNormEst S 1 (1 / 2) 0 0 g - 1| ≤ 1 / 4} := by
      ext g
      simp [S, α, ε, finOne_one_schattenPowSum 1]
    rw [hset]
    exact finOne_one_prob_le hN_pos
  have hlhs_lt : 8 / (N : ℝ) < 1 / 2 := by
    rw [div_lt_iff₀ (by exact_mod_cast hN_pos)]
    linarith
  have hden_pos : 0 < 1 / 4 + E₀ := by linarith
  have hrhs_eq :
      1 - 2 * C₀ ^ 2 * Matrix.schattenNorm (2 : ℝ) S ^ 2 /
          ((N : ℝ) * (schattenPowSum S 1 * (ε + E₀)) ^ 2) =
        1 - K / (N : ℝ) := by
    have hsn2 : Matrix.schattenNorm (2 : ℝ) S = 1 := by
      simpa using finOne_one_schattenNorm 2 (by norm_num)
    rw [hsn2, finOne_one_schattenPowSum 1]
    dsimp only [K, ε]
    have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast hN_pos.ne'
    field_simp [hN_ne, hden_pos.ne']
  have hrhs_gt : 1 / 2 < 1 - K / (N : ℝ) := by
    have hk_lt : K / (N : ℝ) < 1 / 2 := by
      rw [div_lt_iff₀ (by exact_mod_cast hN_pos)]
      linarith
    linarith
  rw [hrhs_eq]
  linarith

/-- **Counterexample 3a (`prop:taylor_convg2`, negative tolerance `ε'` from unsigned remainder)**:
on `S = (1 : Matrix (Fin 1) (Fin 1) ℝ)` with `h(x) = -x^2`, `T = 1`, `α = 1 / 2`, `k₁ = 0`,
`k₂ = 0`, and `ε = 1 / 4`, we have `h(0) = 0` and `h'(0) = 0`, so `tayLRREst S h 1 α 0 0 g = 0`
identically and the paper's `ε' = ε * 0 + R_1(1) = -1 < 0`. Thus the event
`|generalizedLRR h S - tayLRREst S h 1 α 0 0 g| ≤ ε'` is empty (probability `0`), while the
paper's right-hand side exceeds `1 / 2` for large `N`. -/
theorem erratum_prop_taylor_convg2_negative_eps (C₀ E₀ : ℝ) (hE₀ : 0 ≤ E₀) :
    let S : Matrix (Fin 1) (Fin 1) ℝ := 1
    let h : ℝ → ℝ := fun x ↦ -x ^ 2
    let α : ℝ := 1 / 2
    let ε : ℝ := 1 / 4
    let ε'_paper : ℝ :=
      ε * (∑ i : Fin S.rank, ∑ p ∈ Finset.range 2,
        (iteratedDeriv p h 0 / (Nat.factorial p : ℝ)) * singularValue S i ^ p) +
      ∑ i : Fin S.rank, taylorRemainder h 1 0 (singularValue S i)
    ε'_paper = -1 ∧
      ∃ N : ℕ, 0 < N ∧
        (stdGaussianSample 1 N).real
            {g | |generalizedLRR h S - tayLRREst S h 1 α 0 0 g| ≤ ε'_paper} = 0 ∧
          (stdGaussianSample 1 N).real
              {g | |generalizedLRR h S - tayLRREst S h 1 α 0 0 g| ≤ ε'_paper} <
            1 - 2 * C₀ ^ 2 * Matrix.schattenNorm (2 : ℝ) S ^ 2 /
              ((N : ℝ) * (schattenPowSum S 1 * (ε + E₀)) ^ 2) := by
  intro S h α ε ε'_paper
  have hh0 : h 0 = 0 := by simp [h]
  have hh1 : iteratedDeriv 1 h 0 = 0 := by
    rw [iteratedDeriv_one]
    have hd : HasDerivAt h (-((2 : ℕ) * (0 : ℝ) ^ (2 - 1))) 0 :=
      (hasDerivAt_pow 2 (0 : ℝ)).neg
    rw [hd.deriv]
    norm_num
  have hbij_rank : ∀ f : ℝ → ℝ,
      ∑ i : Fin S.rank, f (singularValue S i) = f 1 := by
    intro f
    have hbij := Finset.sum_bij
      (s := (Finset.univ : Finset (Fin S.rank)))
      (t := (Finset.univ : Finset (Fin 1)))
      (f := fun i : Fin S.rank ↦ f (singularValue S i))
      (g := fun i : Fin 1 ↦ f (singularValue S i))
      (fun i _ ↦ Fin.cast finOne_one_rank i)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j _ ↦ ⟨Fin.cast finOne_one_rank.symm j, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
    rw [hbij]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Fin.val_zero]
    rw [show S = 1 from rfl, finOne_one_singularValue_zero]
  have hε'_eq : ε'_paper = -1 := by
    dsimp only [ε'_paper]
    rw [hbij_rank (fun x ↦ ∑ p ∈ Finset.range 2,
        (iteratedDeriv p h 0 / (Nat.factorial p : ℝ)) * x ^ p),
      hbij_rank (taylorRemainder h 1 0)]
    simp [Finset.sum_range_succ, taylorRemainder_def, h]
  refine ⟨hε'_eq, ?_⟩
  let K : ℝ := 2 * C₀ ^ 2 / (1 / 4 + E₀) ^ 2
  have hK_nn : 0 ≤ K := by positivity
  let N : ℕ := Nat.ceil (2 * K) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_gt : 2 * K < (N : ℝ) := by
    have h1 : 2 * K ≤ (Nat.ceil (2 * K) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 * K) : ℝ) < (N : ℝ) := by
      exact_mod_cast Nat.lt_succ_self (Nat.ceil (2 * K))
    linarith
  have hempty :
      {g : Fin N → EuclideanSpace ℝ (Fin 1) |
        |generalizedLRR h S - tayLRREst S h 1 α 0 0 g| ≤ ε'_paper} = ∅ := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    have hLRR : generalizedLRR h S = -1 := by
      rw [generalizedLRR_def, hbij_rank h]
      norm_num [h]
    have hTay : tayLRREst S h 1 α 0 0 g = 0 := by
      simp [tayLRREst_def, Finset.sum_range_succ, hh0, hh1]
    rw [hLRR, hTay, hε'_eq]
    norm_num
  refine ⟨N, hN_pos, ?_, ?_⟩
  · rw [hempty, measureReal_empty]
  · rw [hempty, measureReal_empty]
    have hden_pos : 0 < 1 / 4 + E₀ := by linarith
    have hrhs_eq :
        1 - 2 * C₀ ^ 2 * Matrix.schattenNorm (2 : ℝ) S ^ 2 /
            ((N : ℝ) * (schattenPowSum S 1 * (ε + E₀)) ^ 2) =
          1 - K / (N : ℝ) := by
      have hsn2 : Matrix.schattenNorm (2 : ℝ) S = 1 := by
        simpa using finOne_one_schattenNorm 2 (by norm_num)
      rw [hsn2, finOne_one_schattenPowSum 1]
      dsimp only [K, ε]
      have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast hN_pos.ne'
      field_simp [hN_ne, hden_pos.ne']
    have hk_lt : K / (N : ℝ) < 1 / 2 := by
      rw [div_lt_iff₀ (by exact_mod_cast hN_pos)]
      linarith
    linarith

/-- **Counterexample 3b (`prop:taylor_convg2`, inherited reversed bias denominator at `R_T = 0`)**:
even when `h = id` (all Taylor derivatives nonnegative and `R_1(σ_1) = 0`) and `T = 1` on
`S = (1 : Matrix (Fin 1) (Fin 1) ℝ)`, `tayLRREst S id 1 (1 / 2) 0 0` equals
`schattenNormEst S 1 (1 / 2) 0 0`, so the inherited `(ε + E₀)^2` denominator violates the
concentration inequality for large `N`. -/
theorem erratum_prop_taylor_convg2_bias_sign (C₀ E₀ : ℝ) (hE₀ : 0 ≤ E₀) :
    let S : Matrix (Fin 1) (Fin 1) ℝ := 1
    let α : ℝ := 1 / 2
    let ε : ℝ := 1 / 4
    ∃ N : ℕ, 0 < N ∧
      (stdGaussianSample 1 N).real
          {g | |generalizedLRR id S - tayLRREst S id 1 α 0 0 g| ≤ ε} <
        1 - 2 * C₀ ^ 2 * Matrix.schattenNorm (2 : ℝ) S ^ 2 /
          ((N : ℝ) * (schattenPowSum S 1 * (ε + E₀)) ^ 2) := by
  intro S α ε
  obtain ⟨_, _, _, _, N, hN, hlt⟩ := erratum_the_main_convg C₀ E₀ hE₀
  refine ⟨N, hN, ?_⟩
  have hid1 : iteratedDeriv 1 (id : ℝ → ℝ) 0 = 1 := by
    rw [iteratedDeriv_one]
    exact hasDerivAt_id (0 : ℝ) |>.deriv
  have hLRR : generalizedLRR id S = schattenPowSum S 1 := by
    rw [generalizedLRR_def, schattenPowSum_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  have hTay : ∀ g : Fin N → EuclideanSpace ℝ (Fin 1),
      tayLRREst S id 1 α 0 0 g = schattenNormEst S 1 α 0 0 g := by
    intro g
    simp [tayLRREst_def, Finset.sum_range_succ, hid1]
  have hset :
      {g : Fin N → EuclideanSpace ℝ (Fin 1) |
        |generalizedLRR id S - tayLRREst S id 1 α 0 0 g| ≤ ε} =
      {g : Fin N → EuclideanSpace ℝ (Fin 1) |
        |schattenNormEst S 1 α 0 0 g - schattenPowSum S 1| / schattenPowSum S 1 ≤ ε} := by
    ext g
    simp only [Set.mem_ofPred_eq, hLRR, hTay g, abs_sub_comm]
    rw [show schattenPowSum S 1 = 1 from finOne_one_schattenPowSum 1, div_one]
  rwa [hset]

end Papers.arxiv_2505_15407
