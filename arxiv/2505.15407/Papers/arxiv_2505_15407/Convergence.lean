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

public import Papers.arxiv_2505_15407.StochasticLRR
public import Mathlib.Analysis.Calculus.Taylor

import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Moments.Pi

/-!
# Convergence Analysis of Stochastic Schatten-Norm and Generalized LRR Estimators

Formalizes the finite-sample and finite-iteration convergence theorems of
Li, Xie, Liu, Dai, Jiang, and Xia (*Efficient Differentiable Approximation of Generalized
Low-rank Regularization*, `arXiv:2505.15407v1`):

1. **Exact-subroutine estimator convergence (`prop_main_convg`, `prop_main_convg_powSum`)**:
   Chebyshev concentration bound for `exactSchattenNormEst S p`
   under `N` i.i.d. standard Gaussian samples:
   `Pr(|X - ∑ σ_i^p| ≤ ε) ≥ 1 - 2 * ‖S‖_{2p}^{2p} / (N * ε^2)`.
2. **Simultaneous spectral diagonalization and full iterative convergence (`the_main_convg`,
   `the_main_convg_of_step`)**:
   Exact simultaneous spectral diagonalization of
   `(S * approxPinverse S α k₁) * approxRoot (S * Sᵀ) p k₂` in the eigenbasis of `S * Sᵀ`,
   exponential decay of the deterministic bias factor `E(k₁, k₂) → 0` and variance factor
   `C(k₁, k₂) → 1`, and the repaired Chebyshev concentration inequality
   with denominator `(ε - E(k₁, k₂))^2` for `ε > E(k₁, k₂)`.
3. **Taylor remainder and truncated Taylor LRR convergence (`prop_taylor`,
   `prop_taylor_of_contDiff`, `prop_taylor_convg2`)**:
   Lagrange mean-value remainder and repaired union-bound Chebyshev
   concentration for `tayLRREst S h T α k₁ k₂`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder MatrixOrder InnerProductSpace Topology

namespace Papers.arxiv_2505_15407

/-! ### 1. Exact-Subroutine Estimator Convergence (`prop:main_convg`) -/

section ExactConvergence

/-- Product measure of `N` independent standard Gaussian vectors in `EuclideanSpace ℝ (Fin m)`. -/
noncomputable abbrev stdGaussianSample (m N : ℕ) :
    Measure (Fin N → EuclideanSpace ℝ (Fin m)) :=
  Measure.pi fun _ : Fin N ↦ stdGaussian (EuclideanSpace ℝ (Fin m))

private lemma toEuclideanLin_mul_apply {k m n : ℕ} (A : Matrix (Fin k) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]

private lemma measurable_avg_quadForm {m N : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) :
    Measurable fun g : Fin N → EuclideanSpace ℝ (Fin m) ↦
      (1 / (N : ℝ)) * ∑ j : Fin N, ⟪g j, B.toEuclideanLin (g j)⟫_ℝ := by
  have hcont : Continuous fun u : EuclideanSpace ℝ (Fin m) ↦ ⟪u, B.toEuclideanLin u⟫_ℝ :=
    continuous_id.inner B.toEuclideanLin.toContinuousLinearMap.continuous
  refine Continuous.measurable ?_
  fun_prop

private lemma chebyshev_quadForm_fail_le {m N : ℕ} (hN : 0 < N)
    (B : Matrix (Fin m) (Fin m) ℝ) (hB : B.IsHermitian)
    {μ₀ δ v₀ ε : ℝ} (hmean : |B.trace - μ₀| ≤ δ)
    (hvar : 2 * Matrix.schattenNorm 2 B ^ 2 ≤ v₀) (hδε : δ < ε) :
    (stdGaussianSample m N).real
        {g : Fin N → EuclideanSpace ℝ (Fin m) |
          ε < |(1 / (N : ℝ)) * ∑ j : Fin N, ⟪g j, B.toEuclideanLin (g j)⟫_ℝ - μ₀|} ≤
      v₀ / ((N : ℝ) * (ε - δ) ^ 2) := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  let f : EuclideanSpace ℝ (Fin m) → ℝ := fun u ↦ ⟪u, B.toEuclideanLin u⟫_ℝ
  have hf_lp : MemLp f 2 (stdGaussian (EuclideanSpace ℝ (Fin m))) :=
    memLp_two_inner_toEuclideanLin_stdGaussian B
  have hf_mean : (∫ u, f u ∂stdGaussian (EuclideanSpace ℝ (Fin m))) = B.trace :=
    integral_inner_toEuclideanLin_stdGaussian B
  have hf_var : Var[f; stdGaussian (EuclideanSpace ℝ (Fin m))] =
      2 * Matrix.schattenNorm 2 B ^ 2 :=
    variance_inner_toEuclideanLin_hermitian_stdGaussian hB
  let X : (Fin N → EuclideanSpace ℝ (Fin m)) → ℝ :=
    fun g ↦ (1 / (N : ℝ)) * ∑ j : Fin N, f (g j)
  have hX_avg : ∀ g, X g = (∑ j : Fin N, f (g j)) / (Fintype.card (Fin N) : ℝ) := by
    intro g
    simp only [X, Fintype.card_fin]
    ring
  have hsub :
      {g : Fin N → EuclideanSpace ℝ (Fin m) | ε < |X g - μ₀|} ⊆
        {g : Fin N → EuclideanSpace ℝ (Fin m) |
          ε - δ ≤ |(∑ j : Fin N, f (g j)) / (Fintype.card (Fin N) : ℝ) -
            ∫ u, f u ∂stdGaussian (EuclideanSpace ℝ (Fin m))|} := by
    intro g hg
    simp only [Set.mem_ofPred_eq] at hg ⊢
    rw [← hX_avg g, hf_mean]
    by_contra hlt
    push Not at hlt
    have htri : |X g - μ₀| ≤ |X g - B.trace| + |B.trace - μ₀| := abs_sub_le _ _ _
    linarith
  have ht : 0 < ε - δ := sub_pos.mpr hδε
  have hcheb := TauCeti.meas_ge_le_variance_div_card_mul_sq_pi (ι := Fin N) hf_lp ht
  have hmono :
      (stdGaussianSample m N).real {g | ε < |X g - μ₀|} ≤
        (stdGaussianSample m N).real
          {g | ε - δ ≤ |(∑ j : Fin N, f (g j)) / (Fintype.card (Fin N) : ℝ) -
            ∫ u, f u ∂stdGaussian (EuclideanSpace ℝ (Fin m))|} :=
    measureReal_mono hsub
  have hv₀_nn : 0 ≤ v₀ :=
    le_trans (mul_nonneg zero_le_two (sq_nonneg _)) hvar
  have hvar_nn : 0 ≤ Var[f; stdGaussian (EuclideanSpace ℝ (Fin m))] /
      ((Fintype.card (Fin N) : ℝ) * (ε - δ) ^ 2) :=
    div_nonneg (variance_nonneg f _) (by positivity)
  have hreal_le :
      (stdGaussianSample m N).real
          {g | ε - δ ≤ |(∑ j : Fin N, f (g j)) / (Fintype.card (Fin N) : ℝ) -
            ∫ u, f u ∂stdGaussian (EuclideanSpace ℝ (Fin m))|} ≤
        Var[f; stdGaussian (EuclideanSpace ℝ (Fin m))] /
          ((Fintype.card (Fin N) : ℝ) * (ε - δ) ^ 2) :=
    ENNReal.toReal_le_of_le_ofReal hvar_nn hcheb
  refine hmono.trans (hreal_le.trans ?_)
  rw [hf_var, Fintype.card_fin]
  exact div_le_div_of_nonneg_right hvar (by positivity)

private lemma chebyshev_quadForm_prob_ge {m N : ℕ} (hN : 0 < N)
    (B : Matrix (Fin m) (Fin m) ℝ) (hB : B.IsHermitian)
    {μ₀ δ v₀ ε : ℝ} (hmean : |B.trace - μ₀| ≤ δ)
    (hvar : 2 * Matrix.schattenNorm 2 B ^ 2 ≤ v₀) (hδε : δ < ε) :
    1 - v₀ / ((N : ℝ) * (ε - δ) ^ 2) ≤
      (stdGaussianSample m N).real
        {g : Fin N → EuclideanSpace ℝ (Fin m) |
          |(1 / (N : ℝ)) * ∑ j : Fin N, ⟪g j, B.toEuclideanLin (g j)⟫_ℝ - μ₀| ≤ ε} := by
  let A : Set (Fin N → EuclideanSpace ℝ (Fin m)) :=
    {g | |(1 / (N : ℝ)) * ∑ j : Fin N, ⟪g j, B.toEuclideanLin (g j)⟫_ℝ - μ₀| ≤ ε}
  have hA_meas : MeasurableSet A :=
    measurableSet_le ((measurable_avg_quadForm B).sub measurable_const).norm measurable_const
  have hcompl : Aᶜ =
      {g : Fin N → EuclideanSpace ℝ (Fin m) |
        ε < |(1 / (N : ℝ)) * ∑ j : Fin N, ⟪g j, B.toEuclideanLin (g j)⟫_ℝ - μ₀|} := by
    ext g
    simp [A]
  have hfail := chebyshev_quadForm_fail_le hN B hB hmean hvar hδε
  have hA_compl : (stdGaussianSample m N).real A = 1 - (stdGaussianSample m N).real Aᶜ := by
    have huniv : (stdGaussianSample m N).real Set.univ = 1 := by simp
    rw [measureReal_compl hA_meas, huniv]
    ring
  change _ ≤ (stdGaussianSample m N).real A
  rw [hA_compl, hcompl]
  linarith

private lemma exactSchattenNormEst_eq_avg {m n N : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (p : ℕ) (g : Fin N → EuclideanSpace ℝ (Fin m)) :
    exactSchattenNormEst S p g =
      (1 / (N : ℝ)) * ∑ j : Fin N,
        ⟪g j, ((S * S.pinv) * (CFC.sqrt (S * Sᵀ)) ^ p).toEuclideanLin (g j)⟫_ℝ := by
  rw [exactSchattenNormEst_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hhermP : (S * S.pinv).IsHermitian := Matrix.isHermitian_mul_pinv S
  rw [rangeProj_def, ← LinearMap.adjoint_inner_right,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hhermP.eq, ← toEuclideanLin_mul_apply]

/-- **Proposition 6 (`prop:main_convg`)**, general power-sum form for every `p : ℕ`:
for `N ≥ 1` i.i.d. standard Gaussian samples and `ε > 0`,
`Pr(|exactSchattenNormEst S p g - schattenPowSum S p| ≤ ε)` is at least
`1 - 2 * schattenPowSum S (2 * p) / ((N : ℝ) * ε ^ 2)`. -/
theorem prop_main_convg_powSum {m n N : ℕ} (hN : 0 < N)
    (S : Matrix (Fin m) (Fin n) ℝ) (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    1 - 2 * schattenPowSum S (2 * p) / ((N : ℝ) * ε ^ 2) ≤
      (stdGaussianSample m N).real
        {g | |exactSchattenNormEst S p g - schattenPowSum S p| ≤ ε} := by
  obtain ⟨hherm, htr, hsq⟩ := exactSchattenOp_spec S p
  have hmean : |((S * S.pinv) * (CFC.sqrt (S * Sᵀ)) ^ p).trace - schattenPowSum S p| ≤ 0 := by
    rw [htr, sub_self, abs_zero]
  have hprob := chebyshev_quadForm_prob_ge hN ((S * S.pinv) * (CFC.sqrt (S * Sᵀ)) ^ p) hherm
    hmean (by rw [hsq]) hε
  simpa only [sub_zero, exactSchattenNormEst_eq_avg] using hprob

/-- **Proposition 6 (`prop:main_convg`)**: for `N ≥ 1` i.i.d. standard Gaussian samples,
`p ∈ ℕ⁺` (`0 < p`), and `ε > 0`,
`Pr(|X - ∑ σ_i^p| ≤ ε) ≥ 1 - 2 * ‖S‖_{2p}^{2p} / (N * ε^2)`. -/
theorem prop_main_convg {m n N : ℕ} (hN : 0 < N)
    (S : Matrix (Fin m) (Fin n) ℝ) {p : ℕ} (hp : 0 < p) {ε : ℝ} (hε : 0 < ε) :
    1 - 2 * Matrix.schattenNorm (2 * p : ℕ) S ^ (2 * p) / ((N : ℝ) * ε ^ 2) ≤
      (stdGaussianSample m N).real
        {g | |exactSchattenNormEst S p g - schattenPowSum S p| ≤ ε} := by
  have hbase := prop_main_convg_powSum hN S p hε
  rw [← schattenPowSum_eq_schattenNorm_pow S (by omega)]
  exact hbase

end ExactConvergence

/-! ### 2. Full Iterative Convergence Analysis (`the:main_convg`) -/

section IterativeConvergence

/-- Bilinear quadratic-form matrix `(S * approxPinverse S α k₁) * approxRoot (S * Sᵀ) p k₂`
associated with one Gaussian sample of Algorithm 1 (`schattenNormEst`). -/
noncomputable def approxSchattenOp {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (p : ℕ) (α : ℝ) (k₁ k₂ : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  (S * approxPinverse S α k₁) * approxRoot (S * Sᵀ) p k₂

private lemma schattenNormEst_eq_avg {m n N : ℕ} (S : Matrix (Fin m) (Fin n) ℝ)
    (p : ℕ) (α : ℝ) (k₁ k₂ : ℕ) (g : Fin N → EuclideanSpace ℝ (Fin m)) :
    schattenNormEst S p α k₁ k₂ g =
      (1 / (N : ℝ)) * ∑ j : Fin N,
        ⟪g j, (approxSchattenOp S p α k₁ k₂).toEuclideanLin (g j)⟫_ℝ := by
  rw [schattenNormEst_def, approxSchattenOp]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hhermA : (S * approxPinverse S α k₁).IsHermitian := by
    have h1sub : 1 - S * approxPinverse S α k₁ = (1 - α • (S * Sᴴ)) ^ (2 ^ k₁) := by
      rw [approxPinverse_def]
      simpa using Matrix.one_sub_mul_benIsraelIter S α k₁
    have heq : S * approxPinverse S α k₁ = 1 - (1 - α • (S * Sᴴ)) ^ (2 ^ k₁) :=
      eq_sub_of_add_eq' (by rw [← h1sub, sub_add_cancel])
    rw [heq]
    have hinner : (1 - α • (S * Sᴴ)).IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_sub,
        Matrix.transpose_one, Matrix.transpose_smul, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_mul, Matrix.transpose_transpose]
    exact (Matrix.isHermitian_one).sub (hinner.pow _)
  rw [approxProject_def, ← LinearMap.adjoint_inner_right,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hhermA.eq, ← toEuclideanLin_mul_apply]

private lemma smul_diagonal_real {m : ℕ} (r : ℝ) (d : Fin m → ℝ) :
    r • Matrix.diagonal d = Matrix.diagonal (fun i ↦ r * d i) := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

private lemma approxSchattenOp_spectral {m n : ℕ} (S : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (U : Matrix.unitaryGroup (Fin m) ℝ)
      (e : Fin m ≃ Fin (Fintype.card (Fin m)))
      (x : Fin m → ℕ → ℝ) (C₀ : ℝ),
      0 < C₀ ∧
      (∀ (p : ℕ) (α : ℝ) (k₁ k₂ : ℕ),
        approxSchattenOp S p α k₁ k₂ =
          Unitary.conjStarAlgAut ℝ _ U
            (Matrix.diagonal fun j ↦
              (1 - (1 - α * singularValue S (e j) ^ 2) ^ (2 ^ k₁)) * x j k₂ ^ p)) ∧
      (∀ (j : Fin m) (k : ℕ),
        0 ≤ x j k ∧ x j k ≤ singularValue S (e j) ∧
          singularValue S (e j) - x j k ≤ singularValue S (e j) * (C₀ * (1 / 2 : ℝ) ^ k)) := by
  let hP := Matrix.posSemidef_self_mul_conjTranspose S
  let hH := hP.isHermitian
  let U := hH.eigenvectorUnitary
  let Φ := Unitary.conjStarAlgAut ℝ (Matrix (Fin m) (Fin m) ℝ) U
  let e : Fin m ≃ Fin (Fintype.card (Fin m)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))).symm
  have heig : ∀ j : Fin m, hH.eigenvalues j = singularValue S (e j) ^ 2 := by
    intro j
    have h1 : hH.eigenvalues j = hH.eigenvalues₀ (e j) := rfl
    have hsv : hH.eigenvalues₀ (e j) = (S * Sᴴ).toEuclideanLin.singularValues (e j) :=
      (Matrix.singularValues_toEuclideanLin_of_posSemidef hP (e j)).symm
    exact h1.trans (hsv.trans (singularValue_mul_conjTranspose_self S (e j)))
  let x : Fin m → ℕ → ℝ := fun j k ↦
    Real.sqrt (S * Sᴴ).entryFrobeniusNorm *
      (Matrix.scalarNewtonSchulzPair ((S * Sᴴ).entryFrobeniusNorm⁻¹ * hH.eigenvalues j) 1 k).1
  obtain ⟨C₀, hC₀, hspec⟩ := hP.exists_spectral_newtonSchulzSqrtApprox_sub_le
  refine ⟨U, e, x, C₀, hC₀, fun p α k₁ k₂ ↦ ?_, fun j k ↦ ?_⟩
  · have hST : S * Sᵀ = S * Sᴴ := by
      simp [Matrix.conjTranspose_eq_transpose_of_trivial]
    have hSSH : S * Sᴴ = Φ (Matrix.diagonal hH.eigenvalues) := by
      conv_lhs => rw [hH.spectral_theorem]
      rfl
    have hone_diag : (1 : Matrix (Fin m) (Fin m) ℝ) = Φ (Matrix.diagonal fun _ : Fin m ↦ 1) := by
      rw [Matrix.diagonal_one, map_one]
    have h1sub : 1 - S * approxPinverse S α k₁ = (1 - α • (S * Sᴴ)) ^ (2 ^ k₁) := by
      rw [approxPinverse_def]
      simpa using Matrix.one_sub_mul_benIsraelIter S α k₁
    have hleft : S * approxPinverse S α k₁ =
        Φ (Matrix.diagonal fun j ↦ 1 - (1 - α * singularValue S (e j) ^ 2) ^ (2 ^ k₁)) := by
      have heq : S * approxPinverse S α k₁ = 1 - (1 - α • (S * Sᴴ)) ^ (2 ^ k₁) :=
        eq_sub_of_add_eq' (by rw [← h1sub, sub_add_cancel])
      rw [heq]
      nth_rw 1 [hone_diag]
      nth_rw 1 [hone_diag]
      rw [hSSH, ← map_smul Φ, smul_diagonal_real, ← map_sub Φ, Matrix.diagonal_sub, ← map_pow Φ,
        Matrix.diagonal_pow, ← map_sub Φ, Matrix.diagonal_sub]
      congr 2
      ext j
      rw [Pi.pow_apply, heig j]
    have hright : approxRoot (S * Sᵀ) p k₂ = Φ (Matrix.diagonal fun j ↦ x j k₂ ^ p) := by
      rw [approxRoot_def, approxSqrt_def, hST, hP.newtonSchulzSqrtApprox_eq_conj k₂,
        ← map_pow Φ, Matrix.diagonal_pow]
      rfl
    rw [approxSchattenOp, hleft, hright, ← map_mul Φ, Matrix.diagonal_mul_diagonal]
  · have hj := hspec j k
    have hsqrt_eq : Real.sqrt (hH.eigenvalues j) = singularValue S (e j) := by
      rw [heig j, Real.sqrt_sq (singularValue_nonneg S (e j))]
    simpa only [x, hsqrt_eq] using hj

private lemma pow_succ_sub_le_local (q : ℕ) :
    ∀ s x : ℝ, 0 ≤ x → x ≤ s →
      s ^ (q + 1) - x ^ (q + 1) ≤ ((q + 1 : ℕ) : ℝ) * s ^ q * (s - x) := by
  induction q with
  | zero =>
    intro s x _ _
    simp
  | succ q ih =>
    intro s x hx hxs
    have ih' := ih s x hx hxs
    have hs : 0 ≤ s := hx.trans hxs
    have hdecomp : s ^ (q + 2) - x ^ (q + 2) =
        s * (s ^ (q + 1) - x ^ (q + 1)) + x ^ (q + 1) * (s - x) := by ring
    have hxpow : x ^ (q + 1) ≤ s ^ (q + 1) := pow_le_pow_left₀ hx hxs (q + 1)
    have hsub : 0 ≤ s - x := sub_nonneg.mpr hxs
    calc
      s ^ (q + 2) - x ^ (q + 2)
          = s * (s ^ (q + 1) - x ^ (q + 1)) + x ^ (q + 1) * (s - x) := hdecomp
      _ ≤ s * (((q + 1 : ℕ) : ℝ) * s ^ q * (s - x)) + s ^ (q + 1) * (s - x) :=
            add_le_add (mul_le_mul_of_nonneg_left ih' hs) (mul_le_mul_of_nonneg_right hxpow hsub)
      _ = ((q + 2 : ℕ) : ℝ) * s ^ (q + 1) * (s - x) := by
            push_cast
            ring

private lemma exists_approxSchattenOp_bounds {m n : ℕ} {S : Matrix (Fin m) (Fin n) ℝ}
    (hS : S ≠ 0) (p : ℕ) {α : ℝ} (hα : 0 < α) (hαS : α * singularValue S 0 ^ 2 < 2) :
    ∃ C E : ℕ → ℕ → ℝ,
      Tendsto (fun k : ℕ × ℕ ↦ C k.1 k.2) atTop (𝓝 1) ∧
      Tendsto (fun k : ℕ × ℕ ↦ E k.1 k.2) atTop (𝓝 0) ∧
      (∀ k₁ k₂ : ℕ, 1 ≤ C k₁ k₂ ∧ 0 < E k₁ k₂) ∧
      (∃ M > 0, ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ k₁ k₂ : ℕ,
        C k₁ k₂ - 1 ≤ M * (r ^ (2 ^ k₁) + (1 / 2 : ℝ) ^ k₂) ∧
          E k₁ k₂ ≤ M * (r ^ (2 ^ k₁) + (1 / 2 : ℝ) ^ k₂)) ∧
      ∀ k₁ k₂ : ℕ,
        let B : Matrix (Fin m) (Fin m) ℝ := approxSchattenOp S p α k₁ k₂
        B.IsHermitian ∧
          |B.trace - schattenPowSum S p| ≤ E k₁ k₂ * schattenPowSum S p ∧
          Matrix.schattenNorm 2 B ^ 2 ≤ C k₁ k₂ ^ 2 * schattenPowSum S (2 * p) := by
  have hσr_pos : 0 < smallestPosSingularValue S := smallestPosSingularValue_pos_of_ne_zero hS
  have hσ0_pos : 0 < singularValue S 0 := singularValue_zero_pos_of_ne_zero hS
  have hσr_le : smallestPosSingularValue S ≤ singularValue S 0 :=
    smallestPosSingularValue_le_singularValue_zero hS
  let q₀ : ℝ := max |1 - α * singularValue S 0 ^ 2| |1 - α * smallestPosSingularValue S ^ 2|
  let q₁ : ℝ := max q₀ (1 / 2)
  have hq₁_pos : 0 < q₁ := lt_of_lt_of_le (by norm_num) (le_max_right q₀ (1 / 2))
  have hq₁_lt : q₁ < 1 := by
    have h1 : |1 - α * singularValue S 0 ^ 2| < 1 := by
      rw [abs_lt]
      constructor <;> nlinarith [sq_pos_of_pos hσ0_pos]
    have h2 : |1 - α * smallestPosSingularValue S ^ 2| < 1 := by
      rw [abs_lt]
      have hsq_le : smallestPosSingularValue S ^ 2 ≤ singularValue S 0 ^ 2 :=
        sq_le_sq₀ hσr_pos.le hσ0_pos.le |>.mpr hσr_le
      constructor <;> nlinarith [sq_pos_of_pos hσr_pos]
    exact max_lt (max_lt h1 h2) (by norm_num)
  obtain ⟨U, e, x, C₀, hC₀, hB_eq, hx_spec⟩ := approxSchattenOp_spectral S
  let C₂ : ℝ := ((max p 1 : ℕ) : ℝ) * C₀
  have hC₂_pos : 0 < C₂ := mul_pos (Nat.cast_pos.mpr (by omega)) hC₀
  let C : ℕ → ℕ → ℝ := fun k₁ k₂ ↦ (1 + q₁ ^ (2 ^ k₁)) * (1 + C₂ * (1 / 2 : ℝ) ^ k₂)
  let D : ℕ → ℕ → ℝ := fun k₁ k₂ ↦ (1 - q₁ ^ (2 ^ k₁)) * (1 - C₂ * (1 / 2 : ℝ) ^ k₂)
  let E : ℕ → ℕ → ℝ := fun k₁ k₂ ↦ max (C k₁ k₂ - 1) (1 - D k₁ k₂)
  have htend_q₁ : Tendsto (fun k₁ : ℕ ↦ q₁ ^ (2 ^ k₁)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq₁_pos.le hq₁_lt).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have htend_half : Tendsto (fun k₂ : ℕ ↦ C₂ * (1 / 2 : ℝ) ^ k₂) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul C₂
  have htend_C : Tendsto (fun k : ℕ × ℕ ↦ C k.1 k.2) atTop (𝓝 1) := by
    have h1 : Tendsto (fun k : ℕ × ℕ ↦ 1 + q₁ ^ (2 ^ k.1)) atTop (𝓝 1) := by
      rw [← Filter.prod_atTop_atTop_eq]
      have h : Tendsto (fun k : ℕ × ℕ ↦ 1 + q₁ ^ (2 ^ k.1)) (atTop ×ˢ atTop) (𝓝 (1 + 0)) :=
        (tendsto_const_nhds (x := (1 : ℝ))).add (htend_q₁.comp tendsto_fst)
      rwa [add_zero] at h
    have h2 : Tendsto (fun k : ℕ × ℕ ↦ 1 + C₂ * (1 / 2 : ℝ) ^ k.2) atTop (𝓝 1) := by
      rw [← Filter.prod_atTop_atTop_eq]
      have h : Tendsto (fun k : ℕ × ℕ ↦ 1 + C₂ * (1 / 2 : ℝ) ^ k.2)
          (atTop ×ˢ atTop) (𝓝 (1 + 0)) :=
        (tendsto_const_nhds (x := (1 : ℝ))).add (htend_half.comp tendsto_snd)
      rwa [add_zero] at h
    simpa only [mul_one] using h1.mul h2
  have htend_D : Tendsto (fun k : ℕ × ℕ ↦ D k.1 k.2) atTop (𝓝 1) := by
    have h1 : Tendsto (fun k : ℕ × ℕ ↦ 1 - q₁ ^ (2 ^ k.1)) atTop (𝓝 1) := by
      rw [← Filter.prod_atTop_atTop_eq]
      have h : Tendsto (fun k : ℕ × ℕ ↦ 1 - q₁ ^ (2 ^ k.1)) (atTop ×ˢ atTop) (𝓝 (1 - 0)) :=
        (tendsto_const_nhds (x := (1 : ℝ))).sub (htend_q₁.comp tendsto_fst)
      rwa [sub_zero] at h
    have h2 : Tendsto (fun k : ℕ × ℕ ↦ 1 - C₂ * (1 / 2 : ℝ) ^ k.2) atTop (𝓝 1) := by
      rw [← Filter.prod_atTop_atTop_eq]
      have h : Tendsto (fun k : ℕ × ℕ ↦ 1 - C₂ * (1 / 2 : ℝ) ^ k.2)
          (atTop ×ˢ atTop) (𝓝 (1 - 0)) :=
        (tendsto_const_nhds (x := (1 : ℝ))).sub (htend_half.comp tendsto_snd)
      rwa [sub_zero] at h
    simpa only [mul_one] using h1.mul h2
  have htend_E : Tendsto (fun k : ℕ × ℕ ↦ E k.1 k.2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ × ℕ ↦ C k.1 k.2 - 1) atTop (𝓝 0) := by
      simpa only [sub_self] using (htend_C.sub (tendsto_const_nhds (x := (1 : ℝ))))
    have h2 : Tendsto (fun k : ℕ × ℕ ↦ 1 - D k.1 k.2) atTop (𝓝 0) := by
      simpa only [sub_self] using ((tendsto_const_nhds (x := (1 : ℝ))).sub htend_D)
    simpa only [max_self] using h1.max h2
  have hCE_pos : ∀ k₁ k₂ : ℕ, 1 ≤ C k₁ k₂ ∧ 0 < E k₁ k₂ := by
    intro k₁ k₂
    have hq₁_nn : 0 ≤ q₁ ^ (2 ^ k₁) := pow_nonneg hq₁_pos.le _
    have hq₁_lt1 : q₁ ^ (2 ^ k₁) < 1 := pow_lt_one₀ hq₁_pos.le hq₁_lt (pow_ne_zero k₁ two_ne_zero)
    have hC₂_pos_k : 0 < C₂ * (1 / 2 : ℝ) ^ k₂ := mul_pos hC₂_pos (by positivity)
    have hC_ge : 1 ≤ C k₁ k₂ := by
      have ha : 1 ≤ 1 + q₁ ^ (2 ^ k₁) := by linarith
      have hb : 1 ≤ 1 + C₂ * (1 / 2 : ℝ) ^ k₂ := by linarith
      nlinarith
    have hD_lt : D k₁ k₂ < 1 := by
      have ha_pos : 0 < 1 - q₁ ^ (2 ^ k₁) := sub_pos.mpr hq₁_lt1
      have ha_le : 1 - q₁ ^ (2 ^ k₁) ≤ 1 := by linarith
      have hb_lt : 1 - C₂ * (1 / 2 : ℝ) ^ k₂ < 1 := by linarith
      rcases le_or_gt 0 (1 - C₂ * (1 / 2 : ℝ) ^ k₂) with hb_nn | hb_neg
      · calc
          D k₁ k₂ = (1 - q₁ ^ (2 ^ k₁)) * (1 - C₂ * (1 / 2 : ℝ) ^ k₂) := rfl
          _ ≤ 1 * (1 - C₂ * (1 / 2 : ℝ) ^ k₂) := mul_le_mul_of_nonneg_right ha_le hb_nn
          _ = 1 - C₂ * (1 / 2 : ℝ) ^ k₂ := one_mul _
          _ < 1 := hb_lt
      · have hneg : D k₁ k₂ < 0 := mul_neg_of_pos_of_neg ha_pos hb_neg
        linarith
    exact ⟨hC_ge, lt_of_lt_of_le (sub_pos.mpr hD_lt) (le_max_right _ _)⟩
  have hexp : ∃ M > 0, ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ k₁ k₂ : ℕ,
      C k₁ k₂ - 1 ≤ M * (r ^ (2 ^ k₁) + (1 / 2 : ℝ) ^ k₂) ∧
        E k₁ k₂ ≤ M * (r ^ (2 ^ k₁) + (1 / 2 : ℝ) ^ k₂) := by
    refine ⟨1 + C₂, by linarith, q₁, hq₁_pos, hq₁_lt, fun k₁ k₂ ↦ ?_⟩
    have ha0 : 0 ≤ q₁ ^ (2 ^ k₁) := pow_nonneg hq₁_pos.le _
    have hb0 : 0 ≤ (1 / 2 : ℝ) ^ k₂ := by positivity
    have hb1 : (1 / 2 : ℝ) ^ k₂ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hCsub : C k₁ k₂ - 1 ≤ (1 + C₂) * (q₁ ^ (2 ^ k₁) + (1 / 2 : ℝ) ^ k₂) := by
      have hmul : q₁ ^ (2 ^ k₁) * (C₂ * (1 / 2 : ℝ) ^ k₂) ≤ q₁ ^ (2 ^ k₁) * C₂ :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hC₂_pos.le hb1) ha0
      dsimp only [C]
      linarith
    have h1subD : 1 - D k₁ k₂ ≤ (1 + C₂) * (q₁ ^ (2 ^ k₁) + (1 / 2 : ℝ) ^ k₂) := by
      have hprod : 0 ≤ q₁ ^ (2 ^ k₁) * (C₂ * (1 / 2 : ℝ) ^ k₂) :=
        mul_nonneg ha0 (mul_nonneg hC₂_pos.le hb0)
      dsimp only [D]
      linarith
    exact ⟨hCsub, max_le hCsub h1subD⟩
  refine ⟨C, E, htend_C, htend_E, hCE_pos, hexp, fun k₁ k₂ ↦ ?_⟩
  intro B
  let d : Fin m → ℝ := fun j ↦
    (1 - (1 - α * singularValue S (e j) ^ 2) ^ (2 ^ k₁)) * x j k₂ ^ p
  have hB_diag : B = Unitary.conjStarAlgAut ℝ _ U (Matrix.diagonal d) :=
    hB_eq p α k₁ k₂
  have hstarU : (star (U : Matrix (Fin m) (Fin m) ℝ)) = (U : Matrix (Fin m) (Fin m) ℝ)ᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hherm : B.IsHermitian := by
    rw [hB_diag, Unitary.conjStarAlgAut_apply, hstarU, Matrix.isHermitian_iff_isSymm, Matrix.IsSymm,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have htr_eq : B.trace = ∑ j : Fin m, d j := by
    rw [hB_diag, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal]
  have hnorm_eq : Matrix.schattenNorm 2 B ^ 2 = ∑ j : Fin m, d j ^ 2 := by
    rw [Matrix.schattenNorm_two_sq_eq_re_trace_conjTranspose_mul, hherm.eq, hB_diag,
      Unitary.conjStarAlgAut_apply]
    have hmul :
        ((U : Matrix (Fin m) (Fin m) ℝ) * Matrix.diagonal d *
          star (U : Matrix (Fin m) (Fin m) ℝ)) *
        ((U : Matrix (Fin m) (Fin m) ℝ) * Matrix.diagonal d *
          star (U : Matrix (Fin m) (Fin m) ℝ)) =
        (U : Matrix (Fin m) (Fin m) ℝ) * Matrix.diagonal (fun i ↦ d i ^ 2) *
          star (U : Matrix (Fin m) (Fin m) ℝ) := by
      calc
        ((U : Matrix (Fin m) (Fin m) ℝ) * Matrix.diagonal d *
            star (U : Matrix (Fin m) (Fin m) ℝ)) *
          ((U : Matrix (Fin m) (Fin m) ℝ) * Matrix.diagonal d *
            star (U : Matrix (Fin m) (Fin m) ℝ))
            = (U : Matrix (Fin m) (Fin m) ℝ) *
                (Matrix.diagonal d * ((star (U : Matrix (Fin m) (Fin m) ℝ)) *
                  (U : Matrix (Fin m) (Fin m) ℝ)) * Matrix.diagonal d) *
                star (U : Matrix (Fin m) (Fin m) ℝ) := by simp only [Matrix.mul_assoc]
        _ = (U : Matrix (Fin m) (Fin m) ℝ) *
              (Matrix.diagonal d * 1 * Matrix.diagonal d) *
              star (U : Matrix (Fin m) (Fin m) ℝ) := by rw [Unitary.coe_star_mul_self]
        _ = (U : Matrix (Fin m) (Fin m) ℝ) * Matrix.diagonal (fun i ↦ d i ^ 2) *
              star (U : Matrix (Fin m) (Fin m) ℝ) := by
              rw [Matrix.mul_one, Matrix.diagonal_mul_diagonal]
              simp only [← sq]
    rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self,
      Matrix.one_mul, Matrix.trace_diagonal, RCLike.re_to_real]
  have hd_zero_of_rank : ∀ k : Fin (Fintype.card (Fin m)),
      S.rank ≤ k → d (e.symm k) = 0 := by
    intro k hk
    have h0 : singularValue S k = 0 := (singularValue_eq_zero_iff_le_rank S k).mpr hk
    simp [d, h0]
  have hd_bounds_of_lt : ∀ k : Fin (Fintype.card (Fin m)),
      (k : ℕ) < S.rank →
      0 ≤ d (e.symm k) ∧
      D k₁ k₂ * singularValue S k ^ p ≤ d (e.symm k) ∧
      d (e.symm k) ≤ C k₁ k₂ * singularValue S k ^ p := by
    intro k hk
    set s := singularValue S k
    set xv := x (e.symm k) k₂
    have hs_nn : 0 ≤ s := singularValue_nonneg S k
    have hsp_nn : 0 ≤ s ^ p := pow_nonneg hs_nn p
    have hx_all := hx_spec (e.symm k) k₂
    rw [Equiv.apply_symm_apply] at hx_all
    rcases hx_all with ⟨hx_nn, hx_le, hx_err⟩
    have hs_ge : smallestPosSingularValue S ≤ s := smallestPosSingularValue_le_singularValue S hk
    have hs_le : s ≤ singularValue S 0 := singularValue_antitone S (Nat.zero_le _)
    have habs_le : |1 - α * s ^ 2| ≤ q₁ := by
      have hsq1 : smallestPosSingularValue S ^ 2 ≤ s ^ 2 :=
        sq_le_sq₀ hσr_pos.le hs_nn |>.mpr hs_ge
      have hsq2 : s ^ 2 ≤ singularValue S 0 ^ 2 :=
        sq_le_sq₀ hs_nn hσ0_pos.le |>.mpr hs_le
      have h1 : 1 - α * singularValue S 0 ^ 2 ≤ 1 - α * s ^ 2 := by nlinarith
      have h2 : 1 - α * s ^ 2 ≤ 1 - α * smallestPosSingularValue S ^ 2 := by nlinarith
      have hq₀ : |1 - α * s ^ 2| ≤ q₀ := by
        rw [abs_le]
        constructor
        · linarith [neg_abs_le (1 - α * singularValue S 0 ^ 2),
            le_max_left |1 - α * singularValue S 0 ^ 2| |1 - α * smallestPosSingularValue S ^ 2|]
        · linarith [le_abs_self (1 - α * smallestPosSingularValue S ^ 2),
            le_max_right |1 - α * singularValue S 0 ^ 2| |1 - α * smallestPosSingularValue S ^ 2|]
      exact hq₀.trans (le_max_left q₀ (1 / 2))
    have hpow_abs : |(1 - α * s ^ 2) ^ (2 ^ k₁)| ≤ q₁ ^ (2 ^ k₁) := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) habs_le (2 ^ k₁)
    have ha_lower : 1 - q₁ ^ (2 ^ k₁) ≤ 1 - (1 - α * s ^ 2) ^ (2 ^ k₁) := by
      linarith [le_abs_self ((1 - α * s ^ 2) ^ (2 ^ k₁))]
    have ha_upper : 1 - (1 - α * s ^ 2) ^ (2 ^ k₁) ≤ 1 + q₁ ^ (2 ^ k₁) := by
      linarith [neg_abs_le ((1 - α * s ^ 2) ^ (2 ^ k₁))]
    have hq₁_lt1 : q₁ ^ (2 ^ k₁) < 1 := pow_lt_one₀ hq₁_pos.le hq₁_lt (pow_ne_zero k₁ two_ne_zero)
    have ha_pos : 0 < 1 - q₁ ^ (2 ^ k₁) := sub_pos.mpr hq₁_lt1
    have ha_nn : 0 ≤ 1 - (1 - α * s ^ 2) ^ (2 ^ k₁) := le_trans ha_pos.le ha_lower
    have hxp_nn : 0 ≤ xv ^ p := pow_nonneg hx_nn p
    have hxp_le : xv ^ p ≤ s ^ p := pow_le_pow_left₀ hx_nn hx_le p
    have hxp_lower : (1 - C₂ * (1 / 2 : ℝ) ^ k₂) * s ^ p ≤ xv ^ p := by
      rcases p with _ | q
      · simp only [pow_zero, mul_one, sub_le_self_iff]
        exact mul_nonneg hC₂_pos.le (by positivity)
      · have hsub := pow_succ_sub_le_local q s xv hx_nn hx_le
        have hq1_le : ((q + 1 : ℕ) : ℝ) ≤ ((max (q + 1) 1 : ℕ) : ℝ) := by
          exact_mod_cast le_max_left (q + 1) 1
        have herr_pow : s ^ (q + 1) - xv ^ (q + 1) ≤ C₂ * (1 / 2 : ℝ) ^ k₂ * s ^ (q + 1) := by
          calc
            s ^ (q + 1) - xv ^ (q + 1)
                ≤ ((q + 1 : ℕ) : ℝ) * s ^ q * (s - xv) := hsub
            _ ≤ ((q + 1 : ℕ) : ℝ) * s ^ q * (s * (C₀ * (1 / 2 : ℝ) ^ k₂)) :=
                  mul_le_mul_of_nonneg_left hx_err (by positivity)
            _ = (((q + 1 : ℕ) : ℝ) * C₀) * (1 / 2 : ℝ) ^ k₂ * s ^ (q + 1) := by
                  rw [pow_succ s q]
                  ring
            _ ≤ C₂ * (1 / 2 : ℝ) ^ k₂ * s ^ (q + 1) := by
                  dsimp only [C₂]
                  gcongr
        linarith
    have hd_eq : d (e.symm k) = (1 - (1 - α * s ^ 2) ^ (2 ^ k₁)) * xv ^ p := by
      simp only [d, s, xv, Equiv.apply_symm_apply]
    rw [hd_eq]
    refine ⟨mul_nonneg ha_nn hxp_nn, ?_, ?_⟩
    · rcases le_or_gt 0 (1 - C₂ * (1 / 2 : ℝ) ^ k₂) with hb_nn | hb_neg
      · dsimp only [D]
        rw [mul_assoc]
        exact mul_le_mul ha_lower hxp_lower (mul_nonneg hb_nn hsp_nn) ha_nn
      · have hneg : D k₁ k₂ * s ^ p ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ha_pos.le hb_neg.le) hsp_nn
        exact hneg.trans (mul_nonneg ha_nn hxp_nn)
    · have hb_ge : 1 ≤ 1 + C₂ * (1 / 2 : ℝ) ^ k₂ := by
        linarith [mul_nonneg hC₂_pos.le (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k₂)]
      calc
        (1 - (1 - α * s ^ 2) ^ (2 ^ k₁)) * xv ^ p
            ≤ (1 + q₁ ^ (2 ^ k₁)) * s ^ p :=
              mul_le_mul ha_upper hxp_le hxp_nn (by positivity)
        _ ≤ (1 + q₁ ^ (2 ^ k₁)) * ((1 + C₂ * (1 / 2 : ℝ) ^ k₂) * s ^ p) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              calc
                s ^ p = 1 * s ^ p := (one_mul _).symm
                _ ≤ (1 + C₂ * (1 / 2 : ℝ) ^ k₂) * s ^ p :=
                    mul_le_mul_of_nonneg_right hb_ge hsp_nn
        _ = C k₁ k₂ * s ^ p := by
              dsimp only [C]
              ring
  have hr_le : S.rank ≤ Fintype.card (Fin m) := S.rank_le_card_height
  have hbij_pow : ∀ q : ℕ,
      ∑ k ∈ Finset.univ.filter fun j : Fin (Fintype.card (Fin m)) ↦ (j : ℕ) < S.rank,
        singularValue S k ^ q = schattenPowSum S q := by
    intro q
    refine (Finset.sum_bij
      (s := Finset.univ.filter fun j : Fin (Fintype.card (Fin m)) ↦ (j : ℕ) < S.rank)
      (t := (Finset.univ : Finset (Fin S.rank)))
      (f := fun j : Fin (Fintype.card (Fin m)) ↦ singularValue S j ^ q)
      (g := fun j : Fin S.rank ↦ singularValue S j ^ q)
      (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun j _ ↦ ⟨Fin.castLE hr_le j,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)).trans (schattenPowSum_def S q).symm
  have htr_upper : B.trace ≤ C k₁ k₂ * schattenPowSum S p := by
    rw [htr_eq, ← e.symm.sum_comp d,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun k : Fin (Fintype.card (Fin m)) ↦ (k : ℕ) < S.rank)]
    have hzero : ∑ k ∈ Finset.univ.filter
        (fun k : Fin (Fintype.card (Fin m)) ↦ ¬ (k : ℕ) < S.rank), d (e.symm k) = 0 :=
      Finset.sum_eq_zero fun k hk ↦
        hd_zero_of_rank k (le_of_not_gt (Finset.mem_filter.mp hk).2)
    rw [hzero, add_zero]
    calc
      ∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card (Fin m)) ↦ (k : ℕ) < S.rank),
          d (e.symm k)
          ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card (Fin m)) ↦ (k : ℕ) < S.rank),
              C k₁ k₂ * singularValue S k ^ p :=
            Finset.sum_le_sum fun k hk ↦
              (hd_bounds_of_lt k (Finset.mem_filter.mp hk).2).2.2
      _ = C k₁ k₂ * ∑ k ∈ Finset.univ.filter
            (fun k : Fin (Fintype.card (Fin m)) ↦ (k : ℕ) < S.rank), singularValue S k ^ p :=
            (Finset.mul_sum _ _ _).symm
      _ = C k₁ k₂ * schattenPowSum S p := by rw [hbij_pow p]
  have htr_lower : D k₁ k₂ * schattenPowSum S p ≤ B.trace := by
    rw [htr_eq, ← e.symm.sum_comp d,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun k : Fin (Fintype.card (Fin m)) ↦ (k : ℕ) < S.rank)]
    have hzero : ∑ k ∈ Finset.univ.filter
        (fun k : Fin (Fintype.card (Fin m)) ↦ ¬ (k : ℕ) < S.rank), d (e.symm k) = 0 :=
      Finset.sum_eq_zero fun k hk ↦
        hd_zero_of_rank k (le_of_not_gt (Finset.mem_filter.mp hk).2)
    rw [hzero, add_zero]
    calc
      D k₁ k₂ * schattenPowSum S p
          = D k₁ k₂ * ∑ k ∈ Finset.univ.filter
              (fun k : Fin (Fintype.card (Fin m)) ↦ (k : ℕ) < S.rank), singularValue S k ^ p := by
            rw [hbij_pow p]
      _ = ∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card (Fin m)) ↦ (k : ℕ) < S.rank),
            D k₁ k₂ * singularValue S k ^ p := Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card (Fin m)) ↦ (k : ℕ) < S.rank),
            d (e.symm k) :=
          Finset.sum_le_sum fun k hk ↦
            (hd_bounds_of_lt k (Finset.mem_filter.mp hk).2).2.1
  have htr_abs : |B.trace - schattenPowSum S p| ≤ E k₁ k₂ * schattenPowSum S p := by
    have hsp_nn : 0 ≤ schattenPowSum S p := schattenPowSum_nonneg S p
    have h1 : C k₁ k₂ - 1 ≤ E k₁ k₂ := le_max_left _ _
    have h2 : 1 - D k₁ k₂ ≤ E k₁ k₂ := le_max_right _ _
    rw [abs_le]
    constructor
    · nlinarith
    · nlinarith
  have hnorm_upper : Matrix.schattenNorm 2 B ^ 2 ≤ C k₁ k₂ ^ 2 * schattenPowSum S (2 * p) := by
    rw [hnorm_eq, ← e.symm.sum_comp (fun j : Fin m ↦ d j ^ 2),
      ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun k : Fin (Fintype.card (Fin m)) ↦ (k : ℕ) < S.rank)]
    have hzero : ∑ k ∈ Finset.univ.filter
        (fun k : Fin (Fintype.card (Fin m)) ↦ ¬ (k : ℕ) < S.rank), d (e.symm k) ^ 2 = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [hd_zero_of_rank k (le_of_not_gt (Finset.mem_filter.mp hk).2), zero_pow two_ne_zero]
    rw [hzero, add_zero]
    calc
      ∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card (Fin m)) ↦ (k : ℕ) < S.rank),
          d (e.symm k) ^ 2
          ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card (Fin m)) ↦ (k : ℕ) < S.rank),
              (C k₁ k₂ * singularValue S k ^ p) ^ 2 := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hbk := hd_bounds_of_lt k (Finset.mem_filter.mp hk).2
            exact pow_le_pow_left₀ hbk.1 hbk.2.2 2
      _ = ∑ k ∈ Finset.univ.filter (fun k : Fin (Fintype.card (Fin m)) ↦ (k : ℕ) < S.rank),
            C k₁ k₂ ^ 2 * singularValue S k ^ (2 * p) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            ring
      _ = C k₁ k₂ ^ 2 * ∑ k ∈ Finset.univ.filter
            (fun k : Fin (Fintype.card (Fin m)) ↦ (k : ℕ) < S.rank),
            singularValue S k ^ (2 * p) := (Finset.mul_sum _ _ _).symm
      _ = C k₁ k₂ ^ 2 * schattenPowSum S (2 * p) := by rw [hbij_pow (2 * p)]
  exact ⟨hherm, htr_abs, hnorm_upper⟩

/-- **Theorem 4 (`the:main_convg`, step-size power-sum form)**: for any nonzero matrix `S`,
`p : ℕ`, and step size `0 < α` with `α * singularValue S 0 ^ 2 < 2`, there exist sequences
`C(k₁, k₂) → 1` and `E(k₁, k₂) → 0` (as `(k₁, k₂) → ∞`) such that for all `k₁, k₂`, sample
sizes `N ≥ 1`, and relative tolerances `ε > E(k₁, k₂)`,
`Pr(|X - ∑ σ_i^p| / ∑ σ_i^p ≤ ε) ≥ 1 - 2 * C(k₁, k₂)^2 * (∑ σ_i^{2p}) / (N * (∑ σ_i^p * (ε - E))^2)`
(where `E = E(k₁, k₂)`). -/
theorem the_main_convg_of_step {m n : ℕ} {S : Matrix (Fin m) (Fin n) ℝ} (hS : S ≠ 0)
    (p : ℕ) {α : ℝ} (hα : 0 < α) (hαS : α * singularValue S 0 ^ 2 < 2) :
    ∃ C E : ℕ → ℕ → ℝ,
      Tendsto (fun k : ℕ × ℕ ↦ C k.1 k.2) atTop (𝓝 1) ∧
      Tendsto (fun k : ℕ × ℕ ↦ E k.1 k.2) atTop (𝓝 0) ∧
      (∀ k₁ k₂ : ℕ, 1 ≤ C k₁ k₂ ∧ 0 < E k₁ k₂) ∧
      (∃ M > 0, ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ k₁ k₂ : ℕ,
        C k₁ k₂ - 1 ≤ M * (r ^ (2 ^ k₁) + (1 / 2 : ℝ) ^ k₂) ∧
          E k₁ k₂ ≤ M * (r ^ (2 ^ k₁) + (1 / 2 : ℝ) ^ k₂)) ∧
      ∀ k₁ k₂ N : ℕ, 0 < N → ∀ ε : ℝ, E k₁ k₂ < ε →
        1 - 2 * C k₁ k₂ ^ 2 * schattenPowSum S (2 * p) /
            ((N : ℝ) * (schattenPowSum S p * (ε - E k₁ k₂)) ^ 2) ≤
          (stdGaussianSample m N).real
            {g | |schattenNormEst S p α k₁ k₂ g - schattenPowSum S p| /
              schattenPowSum S p ≤ ε} := by
  obtain ⟨C, E, htend_C, htend_E, hCE_pos, hexp, hB_spec⟩ :=
    exists_approxSchattenOp_bounds hS p hα hαS
  refine ⟨C, E, htend_C, htend_E, hCE_pos, hexp, fun k₁ k₂ N hN ε hε ↦ ?_⟩
  obtain ⟨hherm, hmean, hvar⟩ := hB_spec k₁ k₂
  have hsp_pos : 0 < schattenPowSum S p := schattenPowSum_pos_of_ne_zero hS p
  have hδε : E k₁ k₂ * schattenPowSum S p < ε * schattenPowSum S p :=
    mul_lt_mul_of_pos_right hε hsp_pos
  have hvar2 : 2 * Matrix.schattenNorm 2 (approxSchattenOp S p α k₁ k₂) ^ 2 ≤
      2 * C k₁ k₂ ^ 2 * schattenPowSum S (2 * p) := by
    linarith
  have hprob := chebyshev_quadForm_prob_ge hN (approxSchattenOp S p α k₁ k₂) hherm
    hmean hvar2 hδε
  have hset :
      {g : Fin N → EuclideanSpace ℝ (Fin m) |
        |(1 / (N : ℝ)) * ∑ j : Fin N,
          ⟪g j, (approxSchattenOp S p α k₁ k₂).toEuclideanLin (g j)⟫_ℝ - schattenPowSum S p| ≤
          ε * schattenPowSum S p} =
      {g : Fin N → EuclideanSpace ℝ (Fin m) |
        |schattenNormEst S p α k₁ k₂ g - schattenPowSum S p| / schattenPowSum S p ≤ ε} := by
    ext g
    simp only [Set.mem_ofPred_eq, schattenNormEst_eq_avg, div_le_iff₀ hsp_pos]
  rw [hset] at hprob
  have hden : (ε * schattenPowSum S p - E k₁ k₂ * schattenPowSum S p) ^ 2 =
      (schattenPowSum S p * (ε - E k₁ k₂)) ^ 2 := by
    ring
  rwa [hden] at hprob

/-- **Theorem 4 (`the:main_convg`, repaired)**: for any nonzero matrix `S` and `p ∈ ℕ⁺` (`0 < p`),
there exist step size `α > 0` (`α * singularValue S 0 ^ 2 < 2`) and sequences
`C(k₁, k₂) → 1`, `E(k₁, k₂) → 0` exponentially as `(k₁, k₂) → ∞` such that for all `k₁, k₂`,
`N ≥ 1`, and `ε > E = E(k₁, k₂)`,
`Pr(|X - ∑ σ_i^p| / ∑ σ_i^p ≤ ε)` is at least
`1 - 2 * C(k₁, k₂)^2 * ‖S‖_{2p}^{2p} / (N * (∑ σ_i^p * (ε - E))^2)`.
(The original paper wrote `ε + E(k₁, k₂)` in the denominator; see `Errata.lean` for the
counterexample when `0 < ε ≤ E(k₁, k₂)`.) -/
theorem the_main_convg {m n : ℕ} {S : Matrix (Fin m) (Fin n) ℝ} (hS : S ≠ 0)
    {p : ℕ} (hp : 0 < p) :
    ∃ α > 0, α * singularValue S 0 ^ 2 < 2 ∧
      ∃ C E : ℕ → ℕ → ℝ,
        Tendsto (fun k : ℕ × ℕ ↦ C k.1 k.2) atTop (𝓝 1) ∧
        Tendsto (fun k : ℕ × ℕ ↦ E k.1 k.2) atTop (𝓝 0) ∧
        (∀ k₁ k₂ : ℕ, 1 ≤ C k₁ k₂ ∧ 0 < E k₁ k₂) ∧
        (∃ M > 0, ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ k₁ k₂ : ℕ,
          C k₁ k₂ - 1 ≤ M * (r ^ (2 ^ k₁) + (1 / 2 : ℝ) ^ k₂) ∧
            E k₁ k₂ ≤ M * (r ^ (2 ^ k₁) + (1 / 2 : ℝ) ^ k₂)) ∧
        ∀ k₁ k₂ N : ℕ, 0 < N → ∀ ε : ℝ, E k₁ k₂ < ε →
          1 - 2 * C k₁ k₂ ^ 2 * Matrix.schattenNorm (2 * p : ℕ) S ^ (2 * p) /
              ((N : ℝ) * (schattenPowSum S p * (ε - E k₁ k₂)) ^ 2) ≤
            (stdGaussianSample m N).real
              {g | |schattenNormEst S p α k₁ k₂ g - schattenPowSum S p| /
                schattenPowSum S p ≤ ε} := by
  obtain ⟨α, hα, hαS, _⟩ := the_conv_inv hS
  obtain ⟨C, E, htend_C, htend_E, hCE_pos, hexp, hbound⟩ := the_main_convg_of_step hS p hα hαS
  refine ⟨α, hα, hαS, C, E, htend_C, htend_E, hCE_pos, hexp, fun k₁ k₂ N hN ε hε ↦ ?_⟩
  have hstep := hbound k₁ k₂ N hN ε hε
  rwa [schattenPowSum_eq_schattenNorm_pow S (by omega)] at hstep

end IterativeConvergence

/-! ### 3. Taylor Remainder and Truncated Taylor LRR (`prop:taylor`, `prop:taylor_convg2`) -/

section TaylorConvergence

/-- Degree-`T` Taylor remainder `R_T(x) = h(x) - ∑_{p=0}^T (h^{(p)}(a) / p!) * (x - a)^p`. -/
noncomputable def taylorRemainder (h : ℝ → ℝ) (T : ℕ) (a x : ℝ) : ℝ :=
  h x - ∑ p ∈ Finset.range (T + 1),
    (iteratedDeriv p h a / (Nat.factorial p : ℝ)) * (x - a) ^ p

/-- Definitional expansion of `taylorRemainder`. -/
theorem taylorRemainder_def (h : ℝ → ℝ) (T : ℕ) (a x : ℝ) :
    taylorRemainder h T a x =
      h x - ∑ p ∈ Finset.range (T + 1),
        (iteratedDeriv p h a / (Nat.factorial p : ℝ)) * (x - a) ^ p :=
  rfl

/-- **Proposition 7 (`prop:taylor`)**: mean-value (Lagrange) form of Taylor's theorem:
if `a ≤ x` and `h` is `(T + 1)`-times continuously differentiable at every point of `[a, x]`,
there exists `ξ ∈ [a, x]` such that
`taylorRemainder h T a x = (iteratedDeriv (T + 1) h ξ / (T + 1)!) * (x - a) ^ (T + 1)`. -/
theorem prop_taylor (h : ℝ → ℝ) (T : ℕ) {a x : ℝ} (hax : a ≤ x)
    (hh : ∀ y ∈ Set.Icc a x, ContDiffAt ℝ (T + 1 : ℕ) h y) :
    ∃ ξ ∈ Set.Icc a x,
      taylorRemainder h T a x =
        (iteratedDeriv (T + 1) h ξ / (Nat.factorial (T + 1) : ℝ)) * (x - a) ^ (T + 1) := by
  rcases eq_or_lt_of_le hax with rfl | hlt
  · refine ⟨a, Set.left_mem_Icc.mpr le_rfl, ?_⟩
    rw [taylorRemainder_def, Finset.sum_range_succ']
    simp
  · have hf_on : ContDiffOn ℝ (T + 1 : ℕ) h (Set.Icc a x) :=
      fun y hy ↦ (hh y hy).contDiffWithinAt
    have hf_uicc : ContDiffOn ℝ (T + 1) h (Set.uIcc a x) := by
      rwa [Set.uIcc_of_le hlt.le]
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hlt.ne hf_uicc
    rw [Set.uIoo_of_lt hlt] at hξ_mem
    refine ⟨ξ, Set.Ioo_subset_Icc_self hξ_mem, ?_⟩
    have hu : UniqueDiffOn ℝ (Set.Icc a x) := uniqueDiffOn_Icc hlt
    have hpoly : taylorWithinEval h T (Set.uIcc a x) a x =
        ∑ p ∈ Finset.range (T + 1),
          (iteratedDeriv p h a / (Nat.factorial p : ℝ)) * (x - a) ^ p := by
      rw [Set.uIcc_of_le hlt.le, taylor_within_apply]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_le : (p : WithTop ℕ∞) ≤ (T + 1 : ℕ) := by
        exact_mod_cast Nat.le_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp))
      have hderiv := iteratedDerivWithin_eq_iteratedDeriv hu
        ((hh a (Set.left_mem_Icc.mpr hlt.le)).of_le hp_le)
        (Set.left_mem_Icc.mpr hlt.le)
      rw [hderiv, smul_eq_mul, inv_mul_eq_div]
      ring
    rw [taylorRemainder_def, ← hpoly, hξ_eq]
    ring

/-- Global `ContDiff` specialization of Proposition 7 (`prop:taylor`). -/
theorem prop_taylor_of_contDiff (h : ℝ → ℝ) (T : ℕ) {a x : ℝ} (hax : a ≤ x)
    (hh : ContDiff ℝ (T + 1 : ℕ) h) :
    ∃ ξ ∈ Set.Icc a x,
      taylorRemainder h T a x =
        (iteratedDeriv (T + 1) h ξ / (Nat.factorial (T + 1) : ℝ)) * (x - a) ^ (T + 1) :=
  prop_taylor h T hax fun _ _ ↦ hh.contDiffAt

/-- **Proposition 8 (`prop:taylor_convg2`, repaired)**: finite-sample and finite-iteration
concentration bound for the truncated Taylor generalized LRR estimator `tayLRREst S h T α k₁ k₂`.
For any nonzero `S`, `h : ℝ → ℝ`, `T : ℕ`, and `0 < α` with `α * singularValue S 0 ^ 2 < 2`,
there exist sequences `C_p(k₁, k₂) → 1` and `E_p(k₁, k₂) → 0` (`p ≤ T`) such that for all `k₁, k₂`,
`N ≥ 1`, and tolerances `ε > max_{p ≤ T} E_p(k₁, k₂)`,
`Pr(|generalizedLRR h S - tayLRREst S h T α k₁ k₂| ≤ ε') ≥ 1 - ∑_{p=0}^T (failure bound for p)`,
where `ε' = ε * ∑_{p=0}^T (|h^{(p)}(0)| / p!) * (∑_i σ_i^p) + ∑_i |taylorRemainder h T 0 σ_i|`.
(The original paper left `p` free without summing over `p = 0, ..., T`, wrote `ε + E` instead of
`ε - E`, and omitted absolute values on `h^{(p)}(0)` and `R_T(σ_i)`; see `Errata.lean`.) -/
theorem prop_taylor_convg2 {m n : ℕ} {S : Matrix (Fin m) (Fin n) ℝ} (hS : S ≠ 0)
    (h : ℝ → ℝ) (T : ℕ) {α : ℝ} (hα : 0 < α) (hαS : α * singularValue S 0 ^ 2 < 2) :
    ∃ C E : ℕ → ℕ → ℕ → ℝ,
      (∀ p : ℕ, Tendsto (fun k : ℕ × ℕ ↦ C p k.1 k.2) atTop (𝓝 1)) ∧
      (∀ p : ℕ, Tendsto (fun k : ℕ × ℕ ↦ E p k.1 k.2) atTop (𝓝 0)) ∧
      (∀ p k₁ k₂ : ℕ, 1 ≤ C p k₁ k₂ ∧ 0 < E p k₁ k₂) ∧
      (∀ p : ℕ, ∃ M > 0, ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ k₁ k₂ : ℕ,
        C p k₁ k₂ - 1 ≤ M * (r ^ (2 ^ k₁) + (1 / 2 : ℝ) ^ k₂) ∧
          E p k₁ k₂ ≤ M * (r ^ (2 ^ k₁) + (1 / 2 : ℝ) ^ k₂)) ∧
      ∀ k₁ k₂ N : ℕ, 0 < N → ∀ ε : ℝ,
        (∀ p ∈ Finset.range (T + 1), E p k₁ k₂ < ε) →
        let ε' : ℝ :=
          ε * (∑ p ∈ Finset.range (T + 1),
            (|iteratedDeriv p h 0| / (Nat.factorial p : ℝ)) * schattenPowSum S p) +
          ∑ i : Fin S.rank, |taylorRemainder h T 0 (singularValue S i)|
        1 - ∑ p ∈ Finset.range (T + 1),
            2 * C p k₁ k₂ ^ 2 * schattenPowSum S (2 * p) /
              ((N : ℝ) * (schattenPowSum S p * (ε - E p k₁ k₂)) ^ 2) ≤
          (stdGaussianSample m N).real
            {g | |generalizedLRR h S - tayLRREst S h T α k₁ k₂ g| ≤ ε'} := by
  have hex : ∀ p : ℕ, ∃ Cp Ep : ℕ → ℕ → ℝ,
      Tendsto (fun k : ℕ × ℕ ↦ Cp k.1 k.2) atTop (𝓝 1) ∧
      Tendsto (fun k : ℕ × ℕ ↦ Ep k.1 k.2) atTop (𝓝 0) ∧
      (∀ k₁ k₂ : ℕ, 1 ≤ Cp k₁ k₂ ∧ 0 < Ep k₁ k₂) ∧
      (∃ M > 0, ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ k₁ k₂ : ℕ,
        Cp k₁ k₂ - 1 ≤ M * (r ^ (2 ^ k₁) + (1 / 2 : ℝ) ^ k₂) ∧
          Ep k₁ k₂ ≤ M * (r ^ (2 ^ k₁) + (1 / 2 : ℝ) ^ k₂)) ∧
      ∀ k₁ k₂ : ℕ,
        let B : Matrix (Fin m) (Fin m) ℝ := approxSchattenOp S p α k₁ k₂
        B.IsHermitian ∧
          |B.trace - schattenPowSum S p| ≤ Ep k₁ k₂ * schattenPowSum S p ∧
          Matrix.schattenNorm 2 B ^ 2 ≤ Cp k₁ k₂ ^ 2 * schattenPowSum S (2 * p) :=
    fun p ↦ exists_approxSchattenOp_bounds hS p hα hαS
  choose C E htend_C htend_E hCE_pos hexp hB_spec using hex
  refine ⟨C, E, htend_C, htend_E, hCE_pos, hexp, fun k₁ k₂ N hN ε hε ↦ ?_⟩
  intro ε'
  let F : ℕ → Set (Fin N → EuclideanSpace ℝ (Fin m)) := fun p ↦
    {g | ε * schattenPowSum S p < |schattenNormEst S p α k₁ k₂ g - schattenPowSum S p|}
  have hFp_le : ∀ p ∈ Finset.range (T + 1),
      (stdGaussianSample m N).real (F p) ≤
        2 * C p k₁ k₂ ^ 2 * schattenPowSum S (2 * p) /
          ((N : ℝ) * (schattenPowSum S p * (ε - E p k₁ k₂)) ^ 2) := by
    intro p hp
    obtain ⟨hherm, hmean, hvar⟩ := hB_spec p k₁ k₂
    have hsp_pos : 0 < schattenPowSum S p := schattenPowSum_pos_of_ne_zero hS p
    have hδε : E p k₁ k₂ * schattenPowSum S p < ε * schattenPowSum S p :=
      mul_lt_mul_of_pos_right (hε p hp) hsp_pos
    have hvar2 : 2 * Matrix.schattenNorm 2 (approxSchattenOp S p α k₁ k₂) ^ 2 ≤
        2 * C p k₁ k₂ ^ 2 * schattenPowSum S (2 * p) := by
      linarith
    have hfail := chebyshev_quadForm_fail_le hN (approxSchattenOp S p α k₁ k₂) hherm
      hmean hvar2 hδε
    have hFeq : F p =
        {g : Fin N → EuclideanSpace ℝ (Fin m) |
          ε * schattenPowSum S p <
            |(1 / (N : ℝ)) * ∑ j : Fin N,
              ⟪g j, (approxSchattenOp S p α k₁ k₂).toEuclideanLin (g j)⟫_ℝ -
              schattenPowSum S p|} := by
      ext g
      simp only [F, Set.mem_ofPred_eq, schattenNormEst_eq_avg]
    have hden : (ε * schattenPowSum S p - E p k₁ k₂ * schattenPowSum S p) ^ 2 =
        (schattenPowSum S p * (ε - E p k₁ k₂)) ^ 2 := by
      ring
    rwa [← hFeq, hden] at hfail
  let A : Set (Fin N → EuclideanSpace ℝ (Fin m)) :=
    {g | |generalizedLRR h S - tayLRREst S h T α k₁ k₂ g| ≤ ε'}
  have hcont_est : Continuous (tayLRREst S h T α k₁ k₂ (N := N)) := by
    have htay : tayLRREst S h T α k₁ k₂ (N := N) = fun g ↦
        ∑ p ∈ Finset.range (T + 1),
          (iteratedDeriv p h 0 / (Nat.factorial p : ℝ)) * schattenNormEst S p α k₁ k₂ g :=
      funext (tayLRREst_def S h T α k₁ k₂)
    have havg : ∀ p : ℕ, Continuous (schattenNormEst S p α k₁ k₂ (N := N)) := by
      intro p
      have hfn : schattenNormEst S p α k₁ k₂ (N := N) = fun g ↦
          (1 / (N : ℝ)) * ∑ j : Fin N,
            ⟪g j, (approxSchattenOp S p α k₁ k₂).toEuclideanLin (g j)⟫_ℝ :=
        funext (schattenNormEst_eq_avg S p α k₁ k₂)
      have hq : Continuous fun u : EuclideanSpace ℝ (Fin m) ↦
          ⟪u, (approxSchattenOp S p α k₁ k₂).toEuclideanLin u⟫_ℝ :=
        continuous_id.inner
          (approxSchattenOp S p α k₁ k₂).toEuclideanLin.toContinuousLinearMap.continuous
      rw [hfn]
      fun_prop
    rw [htay]
    fun_prop
  have hA_meas : MeasurableSet A :=
    measurableSet_le (continuous_const.sub hcont_est).norm.measurable measurable_const
  have hsub : Aᶜ ⊆ ⋃ p ∈ Finset.range (T + 1), F p := by
    intro g hg
    simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hg
    by_contra hgF
    simp only [Set.mem_iUnion, exists_prop, F, Set.mem_ofPred_eq, not_exists, not_and,
      not_lt] at hgF
    have hdecomp :
        generalizedLRR h S - tayLRREst S h T α k₁ k₂ g =
          (∑ p ∈ Finset.range (T + 1),
            (iteratedDeriv p h 0 / (Nat.factorial p : ℝ)) *
              (schattenPowSum S p - schattenNormEst S p α k₁ k₂ g)) +
          ∑ i : Fin S.rank, taylorRemainder h T 0 (singularValue S i) := by
      have hLRR : generalizedLRR h S =
          (∑ p ∈ Finset.range (T + 1),
            (iteratedDeriv p h 0 / (Nat.factorial p : ℝ)) * schattenPowSum S p) +
          ∑ i : Fin S.rank, taylorRemainder h T 0 (singularValue S i) := by
        rw [generalizedLRR_def]
        have hpt : ∀ i : Fin S.rank,
            h (singularValue S i) =
              (∑ p ∈ Finset.range (T + 1),
                (iteratedDeriv p h 0 / (Nat.factorial p : ℝ)) * singularValue S i ^ p) +
              taylorRemainder h T 0 (singularValue S i) := by
          intro i
          rw [taylorRemainder_def]
          simp only [sub_zero]
          ring
        simp_rw [hpt, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [schattenPowSum_def, Finset.mul_sum]
      rw [hLRR, tayLRREst_def]
      have hsub_sum :
          (∑ p ∈ Finset.range (T + 1),
            (iteratedDeriv p h 0 / (Nat.factorial p : ℝ)) * schattenPowSum S p) -
          ∑ p ∈ Finset.range (T + 1),
            (iteratedDeriv p h 0 / (Nat.factorial p : ℝ)) * schattenNormEst S p α k₁ k₂ g =
          ∑ p ∈ Finset.range (T + 1),
            (iteratedDeriv p h 0 / (Nat.factorial p : ℝ)) *
              (schattenPowSum S p - schattenNormEst S p α k₁ k₂ g) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        ring
      linarith
    have hbound_g : |generalizedLRR h S - tayLRREst S h T α k₁ k₂ g| ≤ ε' := by
      rw [hdecomp]
      calc
        |(∑ p ∈ Finset.range (T + 1),
            (iteratedDeriv p h 0 / (Nat.factorial p : ℝ)) *
              (schattenPowSum S p - schattenNormEst S p α k₁ k₂ g)) +
            ∑ i : Fin S.rank, taylorRemainder h T 0 (singularValue S i)|
            ≤ |∑ p ∈ Finset.range (T + 1),
                (iteratedDeriv p h 0 / (Nat.factorial p : ℝ)) *
                  (schattenPowSum S p - schattenNormEst S p α k₁ k₂ g)| +
              |∑ i : Fin S.rank, taylorRemainder h T 0 (singularValue S i)| :=
              abs_add_le _ _
        _ ≤ (∑ p ∈ Finset.range (T + 1),
              |(iteratedDeriv p h 0 / (Nat.factorial p : ℝ)) *
                (schattenPowSum S p - schattenNormEst S p α k₁ k₂ g)|) +
            ∑ i : Fin S.rank, |taylorRemainder h T 0 (singularValue S i)| :=
            add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
        _ ≤ (∑ p ∈ Finset.range (T + 1),
              (|iteratedDeriv p h 0| / (Nat.factorial p : ℝ)) * (ε * schattenPowSum S p)) +
            ∑ i : Fin S.rank, |taylorRemainder h T 0 (singularValue S i)| := by
            refine add_le_add (Finset.sum_le_sum fun p hp ↦ ?_) le_rfl
            rw [abs_mul, abs_div, Nat.abs_cast, abs_sub_comm]
            exact mul_le_mul_of_nonneg_left (hgF p hp) (by positivity)
        _ = ε' := by
            dsimp only [ε']
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            ring
    linarith
  have hunion : (stdGaussianSample m N).real Aᶜ ≤
      ∑ p ∈ Finset.range (T + 1),
        2 * C p k₁ k₂ ^ 2 * schattenPowSum S (2 * p) /
          ((N : ℝ) * (schattenPowSum S p * (ε - E p k₁ k₂)) ^ 2) := by
    calc
      (stdGaussianSample m N).real Aᶜ
          ≤ (stdGaussianSample m N).real (⋃ p ∈ Finset.range (T + 1), F p) :=
            measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ∑ p ∈ Finset.range (T + 1), (stdGaussianSample m N).real (F p) :=
            measureReal_biUnion_finset_le (Finset.range (T + 1)) F
      _ ≤ ∑ p ∈ Finset.range (T + 1),
            2 * C p k₁ k₂ ^ 2 * schattenPowSum S (2 * p) /
              ((N : ℝ) * (schattenPowSum S p * (ε - E p k₁ k₂)) ^ 2) :=
            Finset.sum_le_sum hFp_le
  have hA_compl : (stdGaussianSample m N).real A = 1 - (stdGaussianSample m N).real Aᶜ := by
    have huniv : (stdGaussianSample m N).real Set.univ = 1 := by simp
    rw [measureReal_compl hA_meas, huniv]
    ring
  change _ ≤ (stdGaussianSample m N).real A
  rw [hA_compl]
  linarith

end TaylorConvergence

end Papers.arxiv_2505_15407
