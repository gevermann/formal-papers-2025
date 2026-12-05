module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Geadah, Juncal Arbelaiz, Harrison
   Ritz, Nathaniel D. Daw, Jonathan D. Cohen, Jonathan W. Pillow, "Inferring System and Optimal
   Control Parameters of Closed-Loop Systems from Partial Observations", arXiv:2502.15014,
   https://arxiv.org/abs/2502.15014. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15014.Defs
public import Papers.arxiv_2502_15014.EMAlgorithm

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# E-Step Expectation Bridges, Model (b) Joint Density, and Eq. (22b) Counterexample

This module bridges the probabilistic LG-SSM joint densities in `Papers.arxiv_2502_15014.Defs`
to the pooled sufficient statistics and M-step objectives `emObjA` / `emObjB` in
`Papers.arxiv_2502_15014.EMAlgorithm` (`CDC24.tex:540-583, 739-887`), all proved under standard
Lean axioms:

- **Model (a) E-step bridge (`expected_log_lgssmJointDensityReal_eq_emObjA`)**: for `1 ≤ T` and
  posterior probability measures `μ i` over latent trajectories `x_{0:T}` with means `m`,
  covariances `Sig`, and lag-one cross-covariances `Sig_lag`, proves that
  `∑ i, ∫ x, Real.log (lgssmJointDensityReal φ T x (ys i)) ∂(μ i)` equals `emObjA` evaluated at
  `(pooledM, pooledM_delta, pooledY, pooledY_tilde)`.
- **Model (b) joint density and E-step bridge (`lgssmModelBJointDensityReal`,
  `expected_log_lgssmModelBJointDensityReal_eq_emObjB`)**: defines the Gaussian joint density for
  observation Model (b) (`y_{x,t} = C_x x_t + ν_{x,t}`, `y_{u,t} = -K x_t + ν_{u,t}`, Eq. (19b))
  on canonical `TauCeti.Probability.multivariateGaussianPDFReal`, and proves its exact expected
  complete-data log-likelihood equals `emObjB` at `M_ctrl = pooledM m Sig 0 T` and the partitioned
  sufficient statistics `(pooledY_xx, pooledY_uu, pooledY_tilde_xx, pooledY_tilde_xu)`.
- **Model (b) M-step corollaries (`mstep_W0_maximizes_emObjB`, `mstep_W_maximizes_emObjB`,
  `mstep_Cx_maximizes_emObjB`, `mstep_Vx_maximizes_emObjB`)**: global optimality and uniqueness of
  the shared and state-observation updates noted at `CDC24.tex:860-861`.
- **Counterexample for Eq. (22b) (`em_eq22b_horizon_mismatch_counterexample`)**: explicit
  `1 × 1`, `N = 1`, `T = 1` positive-definite pooled sufficient-statistics counterexample showing
  that the literal Eq. (22b) update using `M_{(0,T-1)}⁻¹` fails `∂_K 𝒬_{(b)} = 0` when control
  observations span `t = 0, ..., T` (`M_ctrl = M_{(0,T)} ≠ M_{(0,T-1)}`).
-/

public section

namespace Papers.arxiv_2502_15014

open Matrix MeasureTheory
open scoped Matrix BigOperators InnerProductSpace

/-! ### Private Algebraic and Gaussian Log-Density Helpers -/

section PrivateHelpers

private lemma log_multivariateGaussianPDFReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) (z : EuclideanSpace ℝ ι) :
    Real.log (TauCeti.Probability.multivariateGaussianPDFReal μ S z) =
      -(1 / 2 : ℝ) * Real.log ((2 * Real.pi) • S).det -
        (1 / 2 : ℝ) * ⟪z - μ, S⁻¹.toEuclideanLin (z - μ)⟫_ℝ := by
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  have hpi : 0 < 2 * Real.pi := by positivity
  have hdet : 0 < S.det := hS.det_pos
  have h1 : (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) ≠ 0 := by positivity
  have h2 : S.det ^ (-(1 : ℝ) / 2) ≠ 0 := by positivity
  have h3 : Real.exp (-⟪z - μ, S⁻¹.toEuclideanLin (z - μ)⟫_ℝ / 2) ≠ 0 := Real.exp_ne_zero _
  rw [Real.log_mul (mul_ne_zero h1 h2) h3, Real.log_mul h1 h2, Real.log_exp,
    Real.log_rpow hpi, Real.log_rpow hdet, Matrix.det_smul,
    Real.log_mul (pow_ne_zero _ hpi.ne') hdet.ne', Real.log_pow]
  ring

private lemma inner_toEuclideanLin_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (u v : EuclideanSpace ℝ ι) :
    ⟪u, P.toEuclideanLin v⟫_ℝ = ∑ a : ι, ∑ b : ι, P a b * (u a * v b) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Matrix.toLpLin_apply, Matrix.mulVec, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

private lemma inner_sub_toEuclideanLin_expand {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {P : Matrix ι ι ℝ} (hP : P.IsSymm) (A : Matrix ι κ ℝ)
    (v : EuclideanSpace ℝ ι) (u : EuclideanSpace ℝ κ) :
    ⟪v - A.toEuclideanLin u, P.toEuclideanLin (v - A.toEuclideanLin u)⟫_ℝ =
      (∑ a : ι, ∑ b : ι, P a b * (v a * v b))
      - 2 * (∑ a : ι, ∑ b : ι, ∑ c : κ, P a b * A b c * (v a * u c))
      + (∑ a : ι, ∑ b : ι, ∑ c : κ, ∑ e : κ, P a b * A a c * A b e * (u c * u e)) := by
  have hsym : ⟪v, P.toEuclideanLin (A.toEuclideanLin u)⟫_ℝ =
      ⟪A.toEuclideanLin u, P.toEuclideanLin v⟫_ℝ := by
    rw [inner_toEuclideanLin_eq_sum, inner_toEuclideanLin_eq_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hPba : P b a = P a b := congr_fun (congr_fun hP.eq a) b
    rw [hPba]; ring
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsym]
  have h1 : ⟪v, P.toEuclideanLin v⟫_ℝ = ∑ a, ∑ b, P a b * (v a * v b) :=
    inner_toEuclideanLin_eq_sum P v v
  have h2 : ⟪A.toEuclideanLin u, P.toEuclideanLin v⟫_ℝ =
      ∑ a, ∑ b, ∑ c, P a b * A b c * (v a * u c) := by
    rw [← hsym, inner_toEuclideanLin_eq_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    ring
  have h3 : ⟪A.toEuclideanLin u, P.toEuclideanLin (A.toEuclideanLin u)⟫_ℝ =
      ∑ a, ∑ b, ∑ c, ∑ e, P a b * A a c * A b e * (u c * u e) := by
    rw [inner_toEuclideanLin_eq_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
    ring
  rw [h1, h2, h3]
  ring

private lemma trace_mul_quad_expand {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : Matrix ι ι ℝ} (hP : P.IsSymm) (A : Matrix ι κ ℝ)
    (Mvv : Matrix ι ι ℝ) (Muv : Matrix κ ι ℝ) (Muu : Matrix κ κ ℝ) :
    (P * (Mvv - A * Muv - Muvᵀ * Aᵀ + A * Muu * Aᵀ)).trace =
      (∑ a : ι, ∑ b : ι, P a b * Mvv b a)
      - 2 * (∑ a : ι, ∑ b : ι, ∑ c : κ, P a b * A b c * Muv c a)
      + (∑ a : ι, ∑ b : ι, ∑ c : κ, ∑ e : κ, P a b * A a c * A b e * Muu c e) := by
  have hPba : ∀ a b, P b a = P a b := fun a b ↦ congr_fun (congr_fun hP.eq a) b
  rw [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub]
  have t1 : (P * Mvv).trace = ∑ a, ∑ b, P a b * Mvv b a := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have t2 : (P * (A * Muv)).trace = ∑ a, ∑ b, ∑ c, P a b * A b c * Muv c a := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ by ring
  have t3 : (P * (Muvᵀ * Aᵀ)).trace = ∑ a, ∑ b, ∑ c, P a b * A b c * Muv c a := by
    have htr : (P * (Muvᵀ * Aᵀ)).trace = ((P * (Muvᵀ * Aᵀ))ᵀ).trace :=
      (Matrix.trace_transpose _).symm
    rw [htr, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_transpose, hP.eq, Matrix.trace_mul_comm]
    exact t2
  have t4 : (P * (A * Muu * Aᵀ)).trace =
      ∑ a, ∑ b, ∑ c, ∑ e, P a b * A a c * A b e * Muu c e := by
    calc (P * (A * Muu * Aᵀ)).trace
        = ∑ x : ι, ∑ y : ι, P x y * (A * Muu * Aᵀ) y x := by
          simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      _ = ∑ a : ι, ∑ b : ι, P a b * (A * Muu * Aᵀ) a b := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [hPba a b]
      _ = ∑ a, ∑ b, ∑ c, ∑ e, P a b * A a c * A b e * Muu c e := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun e _ ↦ by ring
  rw [t1, t2, t3, t4]
  ring

private lemma suffM_sample_zero_zero {n : Type*} {T : ℕ}
    (m : Fin (T + 1) → n → ℝ) (Sig : Fin (T + 1) → Matrix n n ℝ) :
    suffM_sample m Sig 0 0 = vecMulVec (m 0) (m 0) + Sig 0 := by
  rw [suffM_sample_def]
  have hfilt : Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 ≤ t.val ∧ t.val ≤ 0) = {0} := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
      Fin.val_zero]
    omega
  rw [hfilt, Finset.sum_singleton]

private lemma suffM_sample_zero_T {n : Type*} {T : ℕ}
    (m : Fin (T + 1) → n → ℝ) (Sig : Fin (T + 1) → Matrix n n ℝ) :
    suffM_sample m Sig 0 T = ∑ t : Fin (T + 1), (vecMulVec (m t) (m t) + Sig t) := by
  rw [suffM_sample_def]
  have hfilt : Finset.univ.filter (fun t : Fin (T + 1) ↦ 0 ≤ t.val ∧ t.val ≤ T) =
      Finset.univ := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  rw [hfilt]

private lemma suffM_sample_zero_T_sub_one {n : Type*} {T : ℕ} (hT : 1 ≤ T)
    (m : Fin (T + 1) → n → ℝ) (Sig : Fin (T + 1) → Matrix n n ℝ) :
    suffM_sample m Sig 0 (T - 1) =
      ∑ t : Fin T, (vecMulVec (m t.castSucc) (m t.castSucc) + Sig t.castSucc) := by
  rw [suffM_sample_def]
  symm
  refine Finset.sum_nbij Fin.castSucc ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro t _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc]
    omega
  · intro a _ b _ hab
    exact Fin.castSucc_injective T hab
  · intro t ht
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    exact ⟨⟨t.val, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩

private lemma suffM_sample_one_T {n : Type*} {T : ℕ}
    (m : Fin (T + 1) → n → ℝ) (Sig : Fin (T + 1) → Matrix n n ℝ) :
    suffM_sample m Sig 1 T =
      ∑ t : Fin T, (vecMulVec (m t.succ) (m t.succ) + Sig t.succ) := by
  rw [suffM_sample_def]
  symm
  refine Finset.sum_nbij Fin.succ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro t _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]
    omega
  · intro a _ b _ hab
    exact Fin.succ_injective T hab
  · intro t ht
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    exact ⟨⟨t.val - 1, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _),
      Fin.ext (by simp; omega)⟩

private lemma integrable_mul_of_memLp_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω ↦ f ω * g ω) μ :=
  hf.integrable_mul hg

private lemma integral_const_sub_mul_quad {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (c k : ℝ) {f g h : Ω → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    ∫ x, (c - k * (f x - 2 * g x + h x)) ∂μ =
      c - k * ((∫ x, f x ∂μ) - 2 * (∫ x, g x ∂μ) + (∫ x, h x ∂μ)) := by
  have h1 : Integrable (fun x ↦ f x - 2 * g x) μ := hf.sub (hg.const_mul 2)
  have h2 : Integrable (fun x ↦ f x - 2 * g x + h x) μ := h1.add hh
  rw [integral_sub (integrable_const c) (h2.const_mul k), integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_add h1 hh, integral_sub hf (hg.const_mul 2), integral_const_mul]

private lemma integral_sum_sum_const_mul {Ω ι κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype ι] [Fintype κ] (c : ι → κ → ℝ) {f : ι → κ → Ω → ℝ}
    (hf : ∀ a b, Integrable (f a b) μ) :
    ∫ x, (∑ a : ι, ∑ b : κ, c a b * f a b x) ∂μ =
      ∑ a : ι, ∑ b : κ, c a b * ∫ x, f a b x ∂μ := by
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ (hf a b).const_mul _]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_finsetSum _ fun b _ ↦ (hf a b).const_mul _]
  refine Finset.sum_congr rfl fun b _ ↦ integral_const_mul _ _

private lemma integral_add_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g h : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    ∫ x, (f x + g x + h x) ∂μ = (∫ x, f x ∂μ) + (∫ x, g x ∂μ) + (∫ x, h x ∂μ) := by
  have hfg : Integrable (fun x ↦ f x + g x) μ := hf.add hg
  rw [integral_add hfg hh, integral_add hf hg]

end PrivateHelpers

/-! ### Model (a) E-Step Expectation Bridge (`CDC24.tex:782-811`) -/

section ModelABridge

variable {n d : Type*} [Fintype n] [Fintype d] [DecidableEq n] [DecidableEq d]

/-- Exact E-step expectation bridge for Model (a) (`CDC24.tex:349, 782-811`):
for `1 ≤ T` and posterior probability measures `μ i` over latent trajectories `x_{0:T}` with
first moments `m i t`, second moments `m_t m_tᵀ + Σ_t`, and lag-one cross-moments
`m_{t-1} m_tᵀ + Σ_{t-1,t}`, the expected complete-data log-likelihood
`∑ i, ∫ x, log q_φ(x_{0:T}, y^{(i)}_{0:T}) dμ_i(x)` equals `emObjA` evaluated at the pooled
sufficient statistics `(pooledM, pooledM_delta, pooledY, pooledY_tilde)`. -/
theorem expected_log_lgssmJointDensityReal_eq_emObjA
    (φ : LGSSMParams n d) {N T : ℕ} (hT : 1 ≤ T)
    (ys : Fin N → Fin (T + 1) → EuclideanSpace ℝ d)
    (μ : Fin N → Measure (Fin (T + 1) → EuclideanSpace ℝ n))
    [∀ i, IsProbabilityMeasure (μ i)]
    (m : Fin N → Fin (T + 1) → n → ℝ)
    (Sig : Fin N → Fin (T + 1) → Matrix n n ℝ)
    (Sig_lag : Fin N → Fin T → Matrix n n ℝ)
    (hL2 : ∀ i t a, MemLp (fun x : Fin (T + 1) → EuclideanSpace ℝ n ↦ x t a) 2 (μ i))
    (hmean : ∀ i t a, ∫ x, x t a ∂(μ i) = m i t a)
    (hcov : ∀ i t a b,
      ∫ x, x t a * x t b ∂(μ i) = (vecMulVec (m i t) (m i t) + Sig i t) a b)
    (hcov_symm : ∀ i t, (Sig i t).IsSymm)
    (hlag : ∀ i (t : Fin T) a b,
      ∫ x, x t.castSucc a * x t.succ b ∂(μ i) =
        (vecMulVec (m i t.castSucc) (m i t.succ) + Sig_lag i t) a b) :
    ∑ i : Fin N, ∫ x, Real.log (lgssmJointDensityReal φ T x (ys i)) ∂(μ i) =
      emObjA N T
        (pooledM m Sig 0 0)
        (pooledM m Sig 0 (T - 1))
        (pooledM m Sig 1 T)
        (pooledM m Sig 0 T)
        (pooledM_delta m Sig_lag)
        (pooledY (fun i t ↦ (ys i t : d → ℝ)))
        (pooledY_tilde m (fun i t ↦ (ys i t : d → ℝ)))
        φ.F φ.C φ.W₀ φ.V φ.W := by
  have hW0_inv_symm : φ.W₀⁻¹.IsSymm := Matrix.isHermitian_iff_isSymm.mp φ.hW₀.inv.1
  have hV_inv_symm : φ.V⁻¹.IsSymm := Matrix.isHermitian_iff_isSymm.mp φ.hV.inv.1
  have hW_inv_symm : φ.W⁻¹.IsSymm := Matrix.isHermitian_iff_isSymm.mp φ.hW.inv.1
  have hsample : ∀ i : Fin N,
      ∫ x, Real.log (lgssmJointDensityReal φ T x (ys i)) ∂(μ i) =
        -(1 / 2 : ℝ) * Real.log ((2 * Real.pi) • φ.W₀).det
        - (((T : ℝ) + 1) / 2) * Real.log ((2 * Real.pi) • φ.V).det
        - ((T : ℝ) / 2) * Real.log ((2 * Real.pi) • φ.W).det
        - (1 / 2 : ℝ) * (φ.W₀⁻¹ * suffM_sample (m i) (Sig i) 0 0).trace
        - (1 / 2 : ℝ) * (φ.V⁻¹ * (suffY_sample (fun t ↦ (ys i t : d → ℝ)) -
            φ.C * suffY_tilde_sample (m i) (fun t ↦ (ys i t : d → ℝ)) -
            (suffY_tilde_sample (m i) (fun t ↦ (ys i t : d → ℝ)))ᵀ * φ.Cᵀ +
            φ.C * suffM_sample (m i) (Sig i) 0 T * φ.Cᵀ)).trace
        - (1 / 2 : ℝ) * (φ.W⁻¹ * (suffM_sample (m i) (Sig i) 1 T -
            (suffM_delta_sample (m i) (Sig_lag i))ᵀ * φ.Fᵀ -
            φ.F * suffM_delta_sample (m i) (Sig_lag i) +
            φ.F * suffM_sample (m i) (Sig i) 0 (T - 1) * φ.Fᵀ)).trace := by
    intro i
    have hlog_eq : ∀ x,
        Real.log (lgssmJointDensityReal φ T x (ys i)) =
          (∑ t : Fin (T + 1),
            Real.log (TauCeti.Probability.multivariateGaussianPDFReal
              (φ.C.toEuclideanLin (x t)) φ.V (ys i t)))
          + Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0 φ.W₀ (x 0))
          + (∑ t : Fin T,
            Real.log (TauCeti.Probability.multivariateGaussianPDFReal
              (φ.F.toEuclideanLin (x t.castSucc)) φ.W (x t.succ))) := by
      intro x
      rw [lgssmJointDensityReal_def, lgssmObsCondDensityReal_def, lgssmLatentDensityReal_def]
      have hobs_pos : 0 < ∏ t : Fin (T + 1),
          TauCeti.Probability.multivariateGaussianPDFReal
            (φ.C.toEuclideanLin (x t)) φ.V (ys i t) :=
        Finset.prod_pos fun t _ ↦
          TauCeti.Probability.multivariateGaussianPDFReal_pos φ.hV.det_pos _ _
      have h0_pos : 0 < TauCeti.Probability.multivariateGaussianPDFReal 0 φ.W₀ (x 0) :=
        TauCeti.Probability.multivariateGaussianPDFReal_pos φ.hW₀.det_pos _ _
      have hdyn_pos : 0 < ∏ t : Fin T,
          TauCeti.Probability.multivariateGaussianPDFReal
            (φ.F.toEuclideanLin (x t.castSucc)) φ.W (x t.succ) :=
        Finset.prod_pos fun t _ ↦
          TauCeti.Probability.multivariateGaussianPDFReal_pos φ.hW.det_pos _ _
      rw [Real.log_mul hobs_pos.ne' (mul_pos h0_pos hdyn_pos).ne',
        Real.log_mul h0_pos.ne' hdyn_pos.ne',
        Real.log_prod (fun t _ ↦
          (TauCeti.Probability.multivariateGaussianPDFReal_pos φ.hV.det_pos _ _).ne'),
        Real.log_prod (fun t _ ↦
          (TauCeti.Probability.multivariateGaussianPDFReal_pos φ.hW.det_pos _ _).ne')]
      ring
    -- Integrability of each quadratic term under `μ i`
    have hint_lin : ∀ t a, Integrable (fun x : Fin (T + 1) → EuclideanSpace ℝ n ↦ x t a) (μ i) :=
      fun t a ↦ (hL2 i t a).integrable one_le_two
    have hint_prod : ∀ t₁ t₂ a b,
        Integrable (fun x : Fin (T + 1) → EuclideanSpace ℝ n ↦ x t₁ a * x t₂ b) (μ i) :=
      fun t₁ t₂ a b ↦ integrable_mul_of_memLp_two (hL2 i t₁ a) (hL2 i t₂ b)
    -- Step 1: initial term
    have hI0_eq : ∀ x : Fin (T + 1) → EuclideanSpace ℝ n,
        Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0 φ.W₀ (x 0)) =
          -(1 / 2 : ℝ) * Real.log ((2 * Real.pi) • φ.W₀).det -
            (1 / 2 : ℝ) * ∑ a : n, ∑ b : n, φ.W₀⁻¹ a b * (x 0 a * x 0 b) := by
      intro x
      rw [log_multivariateGaussianPDFReal 0 φ.hW₀ (x 0), sub_zero, inner_toEuclideanLin_eq_sum]
    have hI0_int : Integrable
        (fun x ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0 φ.W₀ (x 0)))
        (μ i) := by
      simp_rw [hI0_eq]
      refine (integrable_const _).sub ?_
      refine Integrable.const_mul ?_ _
      refine integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ ?_
      exact (hint_prod 0 0 a b).const_mul _
    have hI0_val :
        ∫ x, Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0 φ.W₀ (x 0)) ∂(μ i) =
          -(1 / 2 : ℝ) * Real.log ((2 * Real.pi) • φ.W₀).det -
            (1 / 2 : ℝ) * (φ.W₀⁻¹ * suffM_sample (m i) (Sig i) 0 0).trace := by
      simp_rw [hI0_eq]
      have hInt : Integrable (fun x : Fin (T + 1) → EuclideanSpace ℝ n ↦
          ∑ a : n, ∑ b : n, φ.W₀⁻¹ a b * (x 0 a * x 0 b)) (μ i) :=
        integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
          (hint_prod 0 0 a b).const_mul _
      rw [integral_sub (integrable_const _) (hInt.const_mul _),
        integral_const, probReal_univ, one_smul, integral_const_mul,
        integral_sum_sum_const_mul (fun a b ↦ φ.W₀⁻¹ a b) (fun a b ↦ hint_prod 0 0 a b)]
      congr 2
      rw [suffM_sample_zero_zero]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hcov i 0 a b]
      have hsymm : (vecMulVec (m i 0) (m i 0) + Sig i 0) a b =
          (vecMulVec (m i 0) (m i 0) + Sig i 0) b a := by
        simp only [Matrix.add_apply, vecMulVec_apply]
        have hs : Sig i 0 b a = Sig i 0 a b := congr_fun (congr_fun (hcov_symm i 0).eq a) b
        linarith [mul_comm (m i 0 a) (m i 0 b)]
      rw [hsymm]
    -- Step 2: observation term at each `t : Fin (T + 1)`
    have hIobs_eq : ∀ (t : Fin (T + 1)) (x : Fin (T + 1) → EuclideanSpace ℝ n),
        Real.log (TauCeti.Probability.multivariateGaussianPDFReal
          (φ.C.toEuclideanLin (x t)) φ.V (ys i t)) =
          -(1 / 2 : ℝ) * Real.log ((2 * Real.pi) • φ.V).det -
            (1 / 2 : ℝ) *
              ((∑ a : d, ∑ b : d, φ.V⁻¹ a b * (ys i t a * ys i t b))
              - 2 * (∑ a : d, ∑ b : d, ∑ c : n, φ.V⁻¹ a b * φ.C b c * (ys i t a * x t c))
              + (∑ a : d, ∑ b : d, ∑ c : n, ∑ e : n,
                φ.V⁻¹ a b * φ.C a c * φ.C b e * (x t c * x t e))) := by
      intro t x
      rw [log_multivariateGaussianPDFReal _ φ.hV _,
        inner_sub_toEuclideanLin_expand hV_inv_symm φ.C (ys i t) (x t)]
    have hIobs_int : ∀ t : Fin (T + 1), Integrable
        (fun x ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal
          (φ.C.toEuclideanLin (x t)) φ.V (ys i t))) (μ i) := by
      intro t
      simp_rw [hIobs_eq t]
      refine (integrable_const _).sub (Integrable.const_mul ?_ _)
      refine ((integrable_const _).sub (Integrable.const_mul ?_ _)).add ?_
      · refine integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
          integrable_finsetSum _ fun c _ ↦ ?_
        have : (fun x : Fin (T + 1) → EuclideanSpace ℝ n ↦
            φ.V⁻¹ a b * φ.C b c * (ys i t a * x t c)) =
            fun x ↦ (φ.V⁻¹ a b * φ.C b c * ys i t a) * x t c := by ext x; ring
        rw [this]
        exact (hint_lin t c).const_mul _
      · refine integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
          integrable_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun e _ ↦ ?_
        exact (hint_prod t t c e).const_mul _
    have hIobs_val :
        ∫ x, (∑ t : Fin (T + 1),
            Real.log (TauCeti.Probability.multivariateGaussianPDFReal
              (φ.C.toEuclideanLin (x t)) φ.V (ys i t))) ∂(μ i) =
          -(((T : ℝ) + 1) / 2) * Real.log ((2 * Real.pi) • φ.V).det -
            (1 / 2 : ℝ) * (φ.V⁻¹ * (suffY_sample (fun t ↦ (ys i t : d → ℝ)) -
              φ.C * suffY_tilde_sample (m i) (fun t ↦ (ys i t : d → ℝ)) -
              (suffY_tilde_sample (m i) (fun t ↦ (ys i t : d → ℝ)))ᵀ * φ.Cᵀ +
              φ.C * suffM_sample (m i) (Sig i) 0 T * φ.Cᵀ)).trace := by
      rw [integral_finsetSum _ fun t _ ↦ hIobs_int t]
      have hterm : ∀ t : Fin (T + 1),
          ∫ x, Real.log (TauCeti.Probability.multivariateGaussianPDFReal
            (φ.C.toEuclideanLin (x t)) φ.V (ys i t)) ∂(μ i) =
            -(1 / 2 : ℝ) * Real.log ((2 * Real.pi) • φ.V).det -
              (1 / 2 : ℝ) *
                (φ.V⁻¹ * (vecMulVec (ys i t : d → ℝ) (ys i t : d → ℝ) -
                  φ.C * vecMulVec (m i t) (ys i t : d → ℝ) -
                  (vecMulVec (m i t) (ys i t : d → ℝ))ᵀ * φ.Cᵀ +
                  φ.C * (vecMulVec (m i t) (m i t) + Sig i t) * φ.Cᵀ)).trace := by
        intro t
        simp_rw [hIobs_eq t]
        have hInt2 : Integrable (fun x : Fin (T + 1) → EuclideanSpace ℝ n ↦
            ∑ a : d, ∑ b : d, ∑ c : n, φ.V⁻¹ a b * φ.C b c * (ys i t a * x t c)) (μ i) := by
          refine integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
            integrable_finsetSum _ fun c _ ↦ ?_
          have : (fun x : Fin (T + 1) → EuclideanSpace ℝ n ↦
              φ.V⁻¹ a b * φ.C b c * (ys i t a * x t c)) =
              fun x ↦ (φ.V⁻¹ a b * φ.C b c * ys i t a) * x t c := by ext x; ring
          rw [this]; exact (hint_lin t c).const_mul _
        have hInt3 : Integrable (fun x : Fin (T + 1) → EuclideanSpace ℝ n ↦
            ∑ a : d, ∑ b : d, ∑ c : n, ∑ e : n,
              φ.V⁻¹ a b * φ.C a c * φ.C b e * (x t c * x t e)) (μ i) :=
          integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
            integrable_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun e _ ↦
              (hint_prod t t c e).const_mul _
        rw [integral_const_sub_mul_quad _ _ (integrable_const _) hInt2 hInt3,
          integral_const, probReal_univ, one_smul]
        rw [trace_mul_quad_expand hV_inv_symm φ.C]
        congr 2
        have hS1 : ∑ a : d, ∑ b : d, φ.V⁻¹ a b * (ys i t a * ys i t b) =
            ∑ a : d, ∑ b : d, φ.V⁻¹ a b * vecMulVec (ys i t : d → ℝ) (ys i t : d → ℝ) b a := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          simp only [vecMulVec_apply]; ring
        have hS2 : ∫ x, (∑ a : d, ∑ b : d, ∑ c : n,
              φ.V⁻¹ a b * φ.C b c * (ys i t a * x t c)) ∂(μ i) =
            ∑ a : d, ∑ b : d, ∑ c : n,
              φ.V⁻¹ a b * φ.C b c * vecMulVec (m i t) (ys i t : d → ℝ) c a := by
          rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
            integrable_finsetSum _ fun c _ ↦ by
              have : (fun x : Fin (T + 1) → EuclideanSpace ℝ n ↦
                  φ.V⁻¹ a b * φ.C b c * (ys i t a * x t c)) =
                  fun x ↦ (φ.V⁻¹ a b * φ.C b c * ys i t a) * x t c := by ext x; ring
              rw [this]; exact (hint_lin t c).const_mul _]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [integral_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun c _ ↦ by
              have : (fun x : Fin (T + 1) → EuclideanSpace ℝ n ↦
                  φ.V⁻¹ a b * φ.C b c * (ys i t a * x t c)) =
                  fun x ↦ (φ.V⁻¹ a b * φ.C b c * ys i t a) * x t c := by ext x; ring
              rw [this]; exact (hint_lin t c).const_mul _]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [integral_finsetSum _ fun c _ ↦ by
              have : (fun x : Fin (T + 1) → EuclideanSpace ℝ n ↦
                  φ.V⁻¹ a b * φ.C b c * (ys i t a * x t c)) =
                  fun x ↦ (φ.V⁻¹ a b * φ.C b c * ys i t a) * x t c := by ext x; ring
              rw [this]; exact (hint_lin t c).const_mul _]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          have : (fun x : Fin (T + 1) → EuclideanSpace ℝ n ↦
              φ.V⁻¹ a b * φ.C b c * (ys i t a * x t c)) =
              fun x ↦ (φ.V⁻¹ a b * φ.C b c * ys i t a) * x t c := by ext x; ring
          rw [this, integral_const_mul, hmean i t c, vecMulVec_apply]
          ring
        have hS3 : ∫ x, (∑ a : d, ∑ b : d, ∑ c : n, ∑ e : n,
              φ.V⁻¹ a b * φ.C a c * φ.C b e * (x t c * x t e)) ∂(μ i) =
            ∑ a : d, ∑ b : d, ∑ c : n, ∑ e : n,
              φ.V⁻¹ a b * φ.C a c * φ.C b e * (vecMulVec (m i t) (m i t) + Sig i t) c e := by
          rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
            integrable_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun e _ ↦
              (hint_prod t t c e).const_mul _]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [integral_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun c _ ↦
            integrable_finsetSum _ fun e _ ↦ (hint_prod t t c e).const_mul _]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [integral_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun e _ ↦
            (hint_prod t t c e).const_mul _]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [integral_finsetSum _ fun e _ ↦ (hint_prod t t c e).const_mul _]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [integral_const_mul, hcov i t c e]
        rw [hS1, hS2, hS3]
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, ← Matrix.trace_sum, ← Matrix.mul_sum]
      have hmat :
          (∑ t : Fin (T + 1),
            (vecMulVec (ys i t : d → ℝ) (ys i t : d → ℝ) -
              φ.C * vecMulVec (m i t) (ys i t : d → ℝ) -
              (vecMulVec (m i t) (ys i t : d → ℝ))ᵀ * φ.Cᵀ +
              φ.C * (vecMulVec (m i t) (m i t) + Sig i t) * φ.Cᵀ)) =
          suffY_sample (fun t ↦ (ys i t : d → ℝ)) -
            φ.C * suffY_tilde_sample (m i) (fun t ↦ (ys i t : d → ℝ)) -
            (suffY_tilde_sample (m i) (fun t ↦ (ys i t : d → ℝ)))ᵀ * φ.Cᵀ +
            φ.C * suffM_sample (m i) (Sig i) 0 T * φ.Cᵀ := by
        rw [suffY_sample_def, suffY_tilde_sample_def, suffM_sample_zero_T,
          Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          ← Matrix.mul_sum, Matrix.transpose_sum, ← Matrix.sum_mul,
          ← Matrix.sum_mul, ← Matrix.mul_sum]
      rw [hmat, Nat.cast_add, Nat.cast_one]
      ring
    -- Step 3: transition term at each `t : Fin T`
    have hIdyn_eq : ∀ (t : Fin T) (x : Fin (T + 1) → EuclideanSpace ℝ n),
        Real.log (TauCeti.Probability.multivariateGaussianPDFReal
          (φ.F.toEuclideanLin (x t.castSucc)) φ.W (x t.succ)) =
          -(1 / 2 : ℝ) * Real.log ((2 * Real.pi) • φ.W).det -
            (1 / 2 : ℝ) *
              ((∑ a : n, ∑ b : n, φ.W⁻¹ a b * (x t.succ a * x t.succ b))
              - 2 * (∑ a : n, ∑ b : n, ∑ c : n,
                φ.W⁻¹ a b * φ.F b c * (x t.succ a * x t.castSucc c))
              + (∑ a : n, ∑ b : n, ∑ c : n, ∑ e : n,
                φ.W⁻¹ a b * φ.F a c * φ.F b e * (x t.castSucc c * x t.castSucc e))) := by
      intro t x
      rw [log_multivariateGaussianPDFReal _ φ.hW _,
        inner_sub_toEuclideanLin_expand hW_inv_symm φ.F (x t.succ) (x t.castSucc)]
    have hIdyn_int : ∀ t : Fin T, Integrable
        (fun x ↦ Real.log (TauCeti.Probability.multivariateGaussianPDFReal
          (φ.F.toEuclideanLin (x t.castSucc)) φ.W (x t.succ))) (μ i) := by
      intro t
      simp_rw [hIdyn_eq t]
      refine (integrable_const _).sub (Integrable.const_mul ?_ _)
      refine ((integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
          (hint_prod t.succ t.succ a b).const_mul _).sub
        (Integrable.const_mul (integrable_finsetSum _ fun a _ ↦
          integrable_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun c _ ↦
            (hint_prod t.succ t.castSucc a c).const_mul _) _)).add ?_
      exact integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
        integrable_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun e _ ↦
          (hint_prod t.castSucc t.castSucc c e).const_mul _
    have hIdyn_val :
        ∫ x, (∑ t : Fin T,
            Real.log (TauCeti.Probability.multivariateGaussianPDFReal
              (φ.F.toEuclideanLin (x t.castSucc)) φ.W (x t.succ))) ∂(μ i) =
          -((T : ℝ) / 2) * Real.log ((2 * Real.pi) • φ.W).det -
            (1 / 2 : ℝ) * (φ.W⁻¹ * (suffM_sample (m i) (Sig i) 1 T -
              (suffM_delta_sample (m i) (Sig_lag i))ᵀ * φ.Fᵀ -
              φ.F * suffM_delta_sample (m i) (Sig_lag i) +
              φ.F * suffM_sample (m i) (Sig i) 0 (T - 1) * φ.Fᵀ)).trace := by
      rw [integral_finsetSum _ fun t _ ↦ hIdyn_int t]
      have hterm : ∀ t : Fin T,
          ∫ x, Real.log (TauCeti.Probability.multivariateGaussianPDFReal
            (φ.F.toEuclideanLin (x t.castSucc)) φ.W (x t.succ)) ∂(μ i) =
            -(1 / 2 : ℝ) * Real.log ((2 * Real.pi) • φ.W).det -
              (1 / 2 : ℝ) *
                (φ.W⁻¹ * ((vecMulVec (m i t.succ) (m i t.succ) + Sig i t.succ) -
                  φ.F * (vecMulVec (m i t.castSucc) (m i t.succ) + Sig_lag i t) -
                  (vecMulVec (m i t.castSucc) (m i t.succ) + Sig_lag i t)ᵀ * φ.Fᵀ +
                  φ.F * (vecMulVec (m i t.castSucc) (m i t.castSucc) + Sig i t.castSucc) *
                    φ.Fᵀ)).trace := by
        intro t
        simp_rw [hIdyn_eq t]
        have hInt1 : Integrable (fun x : Fin (T + 1) → EuclideanSpace ℝ n ↦
            ∑ a : n, ∑ b : n, φ.W⁻¹ a b * (x t.succ a * x t.succ b)) (μ i) :=
          integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
            (hint_prod t.succ t.succ a b).const_mul _
        have hInt2 : Integrable (fun x : Fin (T + 1) → EuclideanSpace ℝ n ↦
            ∑ a : n, ∑ b : n, ∑ c : n,
              φ.W⁻¹ a b * φ.F b c * (x t.succ a * x t.castSucc c)) (μ i) :=
          integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
            integrable_finsetSum _ fun c _ ↦ (hint_prod t.succ t.castSucc a c).const_mul _
        have hInt3 : Integrable (fun x : Fin (T + 1) → EuclideanSpace ℝ n ↦
            ∑ a : n, ∑ b : n, ∑ c : n, ∑ e : n,
              φ.W⁻¹ a b * φ.F a c * φ.F b e * (x t.castSucc c * x t.castSucc e)) (μ i) :=
          integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
            integrable_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun e _ ↦
              (hint_prod t.castSucc t.castSucc c e).const_mul _
        rw [integral_const_sub_mul_quad _ _ hInt1 hInt2 hInt3]
        rw [trace_mul_quad_expand hW_inv_symm φ.F]
        congr 2
        have hS1 : ∫ x, (∑ a : n, ∑ b : n, φ.W⁻¹ a b * (x t.succ a * x t.succ b)) ∂(μ i) =
            ∑ a : n, ∑ b : n,
              φ.W⁻¹ a b * (vecMulVec (m i t.succ) (m i t.succ) + Sig i t.succ) b a := by
          rw [integral_sum_sum_const_mul (fun a b ↦ φ.W⁻¹ a b)
            (fun a b ↦ hint_prod t.succ t.succ a b)]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [hcov i t.succ a b]
          have hsymm : (vecMulVec (m i t.succ) (m i t.succ) + Sig i t.succ) a b =
              (vecMulVec (m i t.succ) (m i t.succ) + Sig i t.succ) b a := by
            simp only [Matrix.add_apply, vecMulVec_apply]
            have hs : Sig i t.succ b a = Sig i t.succ a b :=
              congr_fun (congr_fun (hcov_symm i t.succ).eq a) b
            linarith [mul_comm (m i t.succ a) (m i t.succ b)]
          rw [hsymm]
        have hS2 : ∫ x, (∑ a : n, ∑ b : n, ∑ c : n,
              φ.W⁻¹ a b * φ.F b c * (x t.succ a * x t.castSucc c)) ∂(μ i) =
            ∑ a : n, ∑ b : n, ∑ c : n,
              φ.W⁻¹ a b * φ.F b c *
                (vecMulVec (m i t.castSucc) (m i t.succ) + Sig_lag i t) c a := by
          rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
            integrable_finsetSum _ fun c _ ↦ (hint_prod t.succ t.castSucc a c).const_mul _]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [integral_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun c _ ↦
            (hint_prod t.succ t.castSucc a c).const_mul _]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [integral_finsetSum _ fun c _ ↦ (hint_prod t.succ t.castSucc a c).const_mul _]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [integral_const_mul]
          have hcomm : (fun x : Fin (T + 1) → EuclideanSpace ℝ n ↦ x t.succ a * x t.castSucc c) =
              fun x ↦ x t.castSucc c * x t.succ a := by ext x; ring
          rw [hcomm, hlag i t c a]
        have hS3 : ∫ x, (∑ a : n, ∑ b : n, ∑ c : n, ∑ e : n,
              φ.W⁻¹ a b * φ.F a c * φ.F b e * (x t.castSucc c * x t.castSucc e)) ∂(μ i) =
            ∑ a : n, ∑ b : n, ∑ c : n, ∑ e : n,
              φ.W⁻¹ a b * φ.F a c * φ.F b e *
                (vecMulVec (m i t.castSucc) (m i t.castSucc) + Sig i t.castSucc) c e := by
          rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
            integrable_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun e _ ↦
              (hint_prod t.castSucc t.castSucc c e).const_mul _]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [integral_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun c _ ↦
            integrable_finsetSum _ fun e _ ↦ (hint_prod t.castSucc t.castSucc c e).const_mul _]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [integral_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun e _ ↦
            (hint_prod t.castSucc t.castSucc c e).const_mul _]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [integral_finsetSum _ fun e _ ↦ (hint_prod t.castSucc t.castSucc c e).const_mul _]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [integral_const_mul, hcov i t.castSucc c e]
        rw [hS1, hS2, hS3]
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, ← Matrix.trace_sum, ← Matrix.mul_sum]
      have hmat :
          (∑ t : Fin T,
            ((vecMulVec (m i t.succ) (m i t.succ) + Sig i t.succ) -
              φ.F * (vecMulVec (m i t.castSucc) (m i t.succ) + Sig_lag i t) -
              (vecMulVec (m i t.castSucc) (m i t.succ) + Sig_lag i t)ᵀ * φ.Fᵀ +
              φ.F * (vecMulVec (m i t.castSucc) (m i t.castSucc) + Sig i t.castSucc) * φ.Fᵀ)) =
          suffM_sample (m i) (Sig i) 1 T -
            (suffM_delta_sample (m i) (Sig_lag i))ᵀ * φ.Fᵀ -
            φ.F * suffM_delta_sample (m i) (Sig_lag i) +
            φ.F * suffM_sample (m i) (Sig i) 0 (T - 1) * φ.Fᵀ := by
        rw [suffM_sample_one_T, suffM_sample_zero_T_sub_one hT, suffM_delta_sample_def,
          Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          ← Matrix.mul_sum, Matrix.transpose_sum, ← Matrix.sum_mul,
          ← Matrix.sum_mul, ← Matrix.mul_sum]
        abel
      rw [hmat]
      ring
    -- Combine the three pieces for sample `i`
    simp_rw [hlog_eq]
    rw [integral_add_add (integrable_finsetSum _ fun t _ ↦ hIobs_int t) hI0_int
        (integrable_finsetSum _ fun t _ ↦ hIdyn_int t),
      hIobs_val, hI0_val, hIdyn_val]
    ring
  -- Sum over all `i : Fin N`
  simp_rw [hsample]
  rw [emObjA_def]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, ← Matrix.trace_sum]
  have hM00 : ∑ i : Fin N, suffM_sample (m i) (Sig i) 0 0 = pooledM m Sig 0 0 :=
    (pooledM_def m Sig 0 0).symm
  have hY :
      ∑ i : Fin N,
        (suffY_sample (fun t ↦ (ys i t : d → ℝ)) -
          φ.C * suffY_tilde_sample (m i) (fun t ↦ (ys i t : d → ℝ)) -
          (suffY_tilde_sample (m i) (fun t ↦ (ys i t : d → ℝ)))ᵀ * φ.Cᵀ +
          φ.C * suffM_sample (m i) (Sig i) 0 T * φ.Cᵀ) =
      pooledY (fun i t ↦ (ys i t : d → ℝ)) -
        φ.C * pooledY_tilde m (fun i t ↦ (ys i t : d → ℝ)) -
        (pooledY_tilde m (fun i t ↦ (ys i t : d → ℝ)))ᵀ * φ.Cᵀ +
        φ.C * pooledM m Sig 0 T * φ.Cᵀ := by
    rw [pooledY_def, pooledY_tilde_def, pooledM_def,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Matrix.mul_sum, Matrix.transpose_sum, ← Matrix.sum_mul,
      ← Matrix.sum_mul, ← Matrix.mul_sum]
  have hMdyn :
      ∑ i : Fin N,
        (suffM_sample (m i) (Sig i) 1 T -
          (suffM_delta_sample (m i) (Sig_lag i))ᵀ * φ.Fᵀ -
          φ.F * suffM_delta_sample (m i) (Sig_lag i) +
          φ.F * suffM_sample (m i) (Sig i) 0 (T - 1) * φ.Fᵀ) =
      pooledM m Sig 1 T -
        (pooledM_delta m Sig_lag)ᵀ * φ.Fᵀ -
        φ.F * pooledM_delta m Sig_lag +
        φ.F * pooledM m Sig 0 (T - 1) * φ.Fᵀ := by
    rw [pooledM_def, pooledM_def, pooledM_delta_def,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Matrix.mul_sum, Matrix.transpose_sum, ← Matrix.sum_mul,
      ← Matrix.sum_mul, ← Matrix.mul_sum]
  rw [hM00, hY, hMdyn]
  ring

end ModelABridge

/-! ### Model (b) Joint Density, E-Step Bridge, Shared Updates, and Eq. (22b) Counterexample -/

section ModelBBridge

variable {n m d_x : Type*} [Fintype n] [Fintype m] [Fintype d_x]
  [DecidableEq n] [DecidableEq m] [DecidableEq d_x]

/-- Joint Gaussian density `q_{(b)}(x_{0:T}, y_{x,0:T}, y_{u,0:T})` for observation Model (b)
(`y_{x,t} = C_x x_t + ν_{x,t}`, `y_{u,t} = -K x_t + ν_{u,t}`, `x_{t+1} = (A - B K) x_t + ω_t`,
Eq. (19b), `CDC24.tex:544-577`). -/
noncomputable def lgssmModelBJointDensityReal
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ) (C_x : Matrix d_x n ℝ)
    (W₀ : Matrix n n ℝ) (V_x : Matrix d_x d_x ℝ) (V_u : Matrix m m ℝ) (W : Matrix n n ℝ)
    (T : ℕ)
    (x : Fin (T + 1) → EuclideanSpace ℝ n)
    (yx : Fin (T + 1) → EuclideanSpace ℝ d_x)
    (yu : Fin (T + 1) → EuclideanSpace ℝ m) : ℝ :=
  (∏ t : Fin (T + 1),
    TauCeti.Probability.multivariateGaussianPDFReal (C_x.toEuclideanLin (x t)) V_x (yx t)) *
  (∏ t : Fin (T + 1),
    TauCeti.Probability.multivariateGaussianPDFReal ((-K).toEuclideanLin (x t)) V_u (yu t)) *
  (TauCeti.Probability.multivariateGaussianPDFReal 0 W₀ (x 0) *
    ∏ t : Fin T,
      TauCeti.Probability.multivariateGaussianPDFReal
        ((A - B * K).toEuclideanLin (x t.castSucc)) W (x t.succ))

lemma lgssmModelBJointDensityReal_def
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ) (C_x : Matrix d_x n ℝ)
    (W₀ : Matrix n n ℝ) (V_x : Matrix d_x d_x ℝ) (V_u : Matrix m m ℝ) (W : Matrix n n ℝ)
    (T : ℕ)
    (x : Fin (T + 1) → EuclideanSpace ℝ n)
    (yx : Fin (T + 1) → EuclideanSpace ℝ d_x)
    (yu : Fin (T + 1) → EuclideanSpace ℝ m) :
    lgssmModelBJointDensityReal A B K C_x W₀ V_x V_u W T x yx yu =
      (∏ t : Fin (T + 1),
        TauCeti.Probability.multivariateGaussianPDFReal (C_x.toEuclideanLin (x t)) V_x (yx t)) *
      (∏ t : Fin (T + 1),
        TauCeti.Probability.multivariateGaussianPDFReal ((-K).toEuclideanLin (x t)) V_u (yu t)) *
      (TauCeti.Probability.multivariateGaussianPDFReal 0 W₀ (x 0) *
        ∏ t : Fin T,
          TauCeti.Probability.multivariateGaussianPDFReal
            ((A - B * K).toEuclideanLin (x t.castSucc)) W (x t.succ)) := by rfl

/-- Exact E-step expectation bridge for observation Model (b) (`CDC24.tex:544-577, 822-867`):
for `1 ≤ T`, the expected complete-data log-likelihood of `lgssmModelBJointDensityReal` under
posterior measures `μ i` equals `emObjB` evaluated at `M_ctrl = pooledM m Sig 0 T` and the
partitioned sufficient statistics `(pooledY_xx, pooledY_uu, pooledY_tilde_xx, pooledY_tilde_xu)`. -/
theorem expected_log_lgssmModelBJointDensityReal_eq_emObjB
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ) (C_x : Matrix d_x n ℝ)
    {W₀ : Matrix n n ℝ} {V_x : Matrix d_x d_x ℝ} {V_u : Matrix m m ℝ} {W : Matrix n n ℝ}
    (hW₀ : W₀.PosDef) (hVx : V_x.PosDef) (hVu : V_u.PosDef) (hW : W.PosDef)
    {N T : ℕ} (hT : 1 ≤ T)
    (yxs : Fin N → Fin (T + 1) → EuclideanSpace ℝ d_x)
    (yus : Fin N → Fin (T + 1) → EuclideanSpace ℝ m)
    (μ : Fin N → Measure (Fin (T + 1) → EuclideanSpace ℝ n))
    [∀ i, IsProbabilityMeasure (μ i)]
    (mean : Fin N → Fin (T + 1) → n → ℝ)
    (Sig : Fin N → Fin (T + 1) → Matrix n n ℝ)
    (Sig_lag : Fin N → Fin T → Matrix n n ℝ)
    (hL2 : ∀ i t a, MemLp (fun x : Fin (T + 1) → EuclideanSpace ℝ n ↦ x t a) 2 (μ i))
    (hmean : ∀ i t a, ∫ x, x t a ∂(μ i) = mean i t a)
    (hcov : ∀ i t a b,
      ∫ x, x t a * x t b ∂(μ i) = (vecMulVec (mean i t) (mean i t) + Sig i t) a b)
    (hcov_symm : ∀ i t, (Sig i t).IsSymm)
    (hlag : ∀ i (t : Fin T) a b,
      ∫ x, x t.castSucc a * x t.succ b ∂(μ i) =
        (vecMulVec (mean i t.castSucc) (mean i t.succ) + Sig_lag i t) a b) :
    ∑ i : Fin N, ∫ x,
        Real.log (lgssmModelBJointDensityReal A B K C_x W₀ V_x V_u W T x (yxs i) (yus i))
        ∂(μ i) =
      emObjB N T
        (pooledM mean Sig 0 0)
        (pooledM mean Sig 0 (T - 1))
        (pooledM mean Sig 1 T)
        (pooledM mean Sig 0 T)
        (pooledM mean Sig 0 T)
        (pooledM_delta mean Sig_lag)
        (pooledY_xx (fun i t ↦ (yxs i t : d_x → ℝ)))
        (pooledY_uu (fun i t ↦ (yus i t : m → ℝ)))
        (pooledY_tilde_xx mean (fun i t ↦ (yxs i t : d_x → ℝ)))
        (pooledY_tilde_xu mean (fun i t ↦ (yus i t : m → ℝ)))
        A B K C_x W₀ V_x V_u W := by
  let φA : LGSSMParams n d_x :=
    { F := A - B * K, C := C_x, W₀ := W₀, W := W, V := V_x, hW₀ := hW₀, hW := hW, hV := hVx }
  have hA_bridge := expected_log_lgssmJointDensityReal_eq_emObjA φA hT yxs μ mean Sig Sig_lag
    hL2 hmean hcov hcov_symm hlag
  have hVu_inv_symm : V_u⁻¹.IsSymm := Matrix.isHermitian_iff_isSymm.mp hVu.inv.1
  -- Control-observation log-density expectation for each sample `i`
  have hctrl_sample : ∀ i : Fin N,
      Integrable (fun x ↦ ∑ t : Fin (T + 1),
        Real.log (TauCeti.Probability.multivariateGaussianPDFReal
          ((-K).toEuclideanLin (x t)) V_u (yus i t))) (μ i) ∧
      ∫ x, (∑ t : Fin (T + 1),
        Real.log (TauCeti.Probability.multivariateGaussianPDFReal
          ((-K).toEuclideanLin (x t)) V_u (yus i t))) ∂(μ i) =
        -(((T : ℝ) + 1) / 2) * Real.log ((2 * Real.pi) • V_u).det -
          (1 / 2 : ℝ) * (V_u⁻¹ *
            (K * suffY_tilde_xu_sample (mean i) (fun t ↦ (yus i t : m → ℝ)) +
             (suffY_tilde_xu_sample (mean i) (fun t ↦ (yus i t : m → ℝ)))ᵀ * Kᵀ +
             K * suffM_sample (mean i) (Sig i) 0 T * Kᵀ +
             suffY_uu_sample (fun t ↦ (yus i t : m → ℝ)))).trace := by
    intro i
    have hint_lin : ∀ t a, Integrable (fun x : Fin (T + 1) → EuclideanSpace ℝ n ↦ x t a) (μ i) :=
      fun t a ↦ (hL2 i t a).integrable one_le_two
    have hint_prod : ∀ t₁ t₂ a b,
        Integrable (fun x : Fin (T + 1) → EuclideanSpace ℝ n ↦ x t₁ a * x t₂ b) (μ i) :=
      fun t₁ t₂ a b ↦ integrable_mul_of_memLp_two (hL2 i t₁ a) (hL2 i t₂ b)
    have hEq : ∀ (t : Fin (T + 1)) (x : Fin (T + 1) → EuclideanSpace ℝ n),
        Real.log (TauCeti.Probability.multivariateGaussianPDFReal
          ((-K).toEuclideanLin (x t)) V_u (yus i t)) =
          -(1 / 2 : ℝ) * Real.log ((2 * Real.pi) • V_u).det -
            (1 / 2 : ℝ) *
              ((∑ a : m, ∑ b : m, V_u⁻¹ a b * (yus i t a * yus i t b))
              - 2 * (∑ a : m, ∑ b : m, ∑ c : n, V_u⁻¹ a b * (-K) b c * (yus i t a * x t c))
              + (∑ a : m, ∑ b : m, ∑ c : n, ∑ e : n,
                V_u⁻¹ a b * (-K) a c * (-K) b e * (x t c * x t e))) := by
      intro t x
      rw [log_multivariateGaussianPDFReal _ hVu _,
        inner_sub_toEuclideanLin_expand hVu_inv_symm (-K) (yus i t) (x t)]
    have hInt_t : ∀ t : Fin (T + 1), Integrable (fun x ↦
        Real.log (TauCeti.Probability.multivariateGaussianPDFReal
          ((-K).toEuclideanLin (x t)) V_u (yus i t))) (μ i) := by
      intro t
      simp_rw [hEq t]
      refine (integrable_const _).sub (Integrable.const_mul ?_ _)
      refine ((integrable_const _).sub (Integrable.const_mul ?_ _)).add ?_
      · refine integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
          integrable_finsetSum _ fun c _ ↦ ?_
        have : (fun x : Fin (T + 1) → EuclideanSpace ℝ n ↦
            V_u⁻¹ a b * (-K) b c * (yus i t a * x t c)) =
            fun x ↦ (V_u⁻¹ a b * (-K) b c * yus i t a) * x t c := by ext x; ring
        rw [this]; exact (hint_lin t c).const_mul _
      · exact integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
          integrable_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun e _ ↦
            (hint_prod t t c e).const_mul _
    refine ⟨integrable_finsetSum _ fun t _ ↦ hInt_t t, ?_⟩
    rw [integral_finsetSum _ fun t _ ↦ hInt_t t]
    have hterm : ∀ t : Fin (T + 1),
        ∫ x, Real.log (TauCeti.Probability.multivariateGaussianPDFReal
          ((-K).toEuclideanLin (x t)) V_u (yus i t)) ∂(μ i) =
          -(1 / 2 : ℝ) * Real.log ((2 * Real.pi) • V_u).det -
            (1 / 2 : ℝ) *
              (V_u⁻¹ * (vecMulVec (yus i t : m → ℝ) (yus i t : m → ℝ) -
                (-K) * vecMulVec (mean i t) (yus i t : m → ℝ) -
                (vecMulVec (mean i t) (yus i t : m → ℝ))ᵀ * (-K)ᵀ +
                (-K) * (vecMulVec (mean i t) (mean i t) + Sig i t) * (-K)ᵀ)).trace := by
      intro t
      simp_rw [hEq t]
      have hInt2 : Integrable (fun x : Fin (T + 1) → EuclideanSpace ℝ n ↦
          ∑ a : m, ∑ b : m, ∑ c : n, V_u⁻¹ a b * (-K) b c * (yus i t a * x t c)) (μ i) := by
        refine integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
          integrable_finsetSum _ fun c _ ↦ ?_
        have : (fun x : Fin (T + 1) → EuclideanSpace ℝ n ↦
            V_u⁻¹ a b * (-K) b c * (yus i t a * x t c)) =
            fun x ↦ (V_u⁻¹ a b * (-K) b c * yus i t a) * x t c := by ext x; ring
        rw [this]; exact (hint_lin t c).const_mul _
      have hInt3 : Integrable (fun x : Fin (T + 1) → EuclideanSpace ℝ n ↦
          ∑ a : m, ∑ b : m, ∑ c : n, ∑ e : n,
            V_u⁻¹ a b * (-K) a c * (-K) b e * (x t c * x t e)) (μ i) :=
        integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
          integrable_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun e _ ↦
            (hint_prod t t c e).const_mul _
      rw [integral_const_sub_mul_quad _ _ (integrable_const _) hInt2 hInt3,
        integral_const, probReal_univ, one_smul]
      rw [trace_mul_quad_expand hVu_inv_symm (-K)]
      congr 2
      have hS1 : ∑ a : m, ∑ b : m, V_u⁻¹ a b * (yus i t a * yus i t b) =
          ∑ a : m, ∑ b : m, V_u⁻¹ a b * vecMulVec (yus i t : m → ℝ) (yus i t : m → ℝ) b a := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        simp only [vecMulVec_apply]; ring
      have hS2 : ∫ x, (∑ a : m, ∑ b : m, ∑ c : n,
            V_u⁻¹ a b * (-K) b c * (yus i t a * x t c)) ∂(μ i) =
          ∑ a : m, ∑ b : m, ∑ c : n,
            V_u⁻¹ a b * (-K) b c * vecMulVec (mean i t) (yus i t : m → ℝ) c a := by
        rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
          integrable_finsetSum _ fun c _ ↦ by
            have : (fun x : Fin (T + 1) → EuclideanSpace ℝ n ↦
                V_u⁻¹ a b * (-K) b c * (yus i t a * x t c)) =
                fun x ↦ (V_u⁻¹ a b * (-K) b c * yus i t a) * x t c := by ext x; ring
            rw [this]; exact (hint_lin t c).const_mul _]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [integral_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun c _ ↦ by
            have : (fun x : Fin (T + 1) → EuclideanSpace ℝ n ↦
                V_u⁻¹ a b * (-K) b c * (yus i t a * x t c)) =
                fun x ↦ (V_u⁻¹ a b * (-K) b c * yus i t a) * x t c := by ext x; ring
            rw [this]; exact (hint_lin t c).const_mul _]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [integral_finsetSum _ fun c _ ↦ by
            have : (fun x : Fin (T + 1) → EuclideanSpace ℝ n ↦
                V_u⁻¹ a b * (-K) b c * (yus i t a * x t c)) =
                fun x ↦ (V_u⁻¹ a b * (-K) b c * yus i t a) * x t c := by ext x; ring
            rw [this]; exact (hint_lin t c).const_mul _]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        have : (fun x : Fin (T + 1) → EuclideanSpace ℝ n ↦
            V_u⁻¹ a b * (-K) b c * (yus i t a * x t c)) =
            fun x ↦ (V_u⁻¹ a b * (-K) b c * yus i t a) * x t c := by ext x; ring
        rw [this, integral_const_mul, hmean i t c, vecMulVec_apply]; ring
      have hS3 : ∫ x, (∑ a : m, ∑ b : m, ∑ c : n, ∑ e : n,
            V_u⁻¹ a b * (-K) a c * (-K) b e * (x t c * x t e)) ∂(μ i) =
          ∑ a : m, ∑ b : m, ∑ c : n, ∑ e : n,
            V_u⁻¹ a b * (-K) a c * (-K) b e *
              (vecMulVec (mean i t) (mean i t) + Sig i t) c e := by
        rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
          integrable_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun e _ ↦
            (hint_prod t t c e).const_mul _]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [integral_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun c _ ↦
          integrable_finsetSum _ fun e _ ↦ (hint_prod t t c e).const_mul _]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [integral_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun e _ ↦
          (hint_prod t t c e).const_mul _]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [integral_finsetSum _ fun e _ ↦ (hint_prod t t c e).const_mul _]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [integral_const_mul, hcov i t c e]
      rw [hS1, hS2, hS3]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, ← Matrix.trace_sum, ← Matrix.mul_sum]
    have hmat :
        (∑ t : Fin (T + 1),
          (vecMulVec (yus i t : m → ℝ) (yus i t : m → ℝ) -
            (-K) * vecMulVec (mean i t) (yus i t : m → ℝ) -
            (vecMulVec (mean i t) (yus i t : m → ℝ))ᵀ * (-K)ᵀ +
            (-K) * (vecMulVec (mean i t) (mean i t) + Sig i t) * (-K)ᵀ)) =
        K * suffY_tilde_xu_sample (mean i) (fun t ↦ (yus i t : m → ℝ)) +
          (suffY_tilde_xu_sample (mean i) (fun t ↦ (yus i t : m → ℝ)))ᵀ * Kᵀ +
          K * suffM_sample (mean i) (Sig i) 0 T * Kᵀ +
          suffY_uu_sample (fun t ↦ (yus i t : m → ℝ)) := by
      simp only [Matrix.neg_mul, Matrix.transpose_neg, Matrix.mul_neg, neg_neg, sub_neg_eq_add]
      rw [suffY_uu_sample_def, suffY_tilde_xu_sample_def, suffM_sample_zero_T,
        Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Matrix.mul_sum, Matrix.transpose_sum, ← Matrix.sum_mul,
        ← Matrix.sum_mul, ← Matrix.mul_sum]
      abel
    rw [hmat, Nat.cast_add, Nat.cast_one]
    ring
  -- Split `log lgssmModelBJointDensityReal = log lgssmJointDensityReal φA + log control obs`
  have hlog_split : ∀ i x,
      Real.log (lgssmModelBJointDensityReal A B K C_x W₀ V_x V_u W T x (yxs i) (yus i)) =
        Real.log (lgssmJointDensityReal φA T x (yxs i)) +
          ∑ t : Fin (T + 1),
            Real.log (TauCeti.Probability.multivariateGaussianPDFReal
              ((-K).toEuclideanLin (x t)) V_u (yus i t)) := by
    intro i x
    rw [lgssmModelBJointDensityReal_def, lgssmJointDensityReal_def, lgssmObsCondDensityReal_def,
      lgssmLatentDensityReal_def]
    have h1 : 0 < ∏ t : Fin (T + 1),
        TauCeti.Probability.multivariateGaussianPDFReal (C_x.toEuclideanLin (x t)) V_x (yxs i t) :=
      Finset.prod_pos fun t _ ↦
        TauCeti.Probability.multivariateGaussianPDFReal_pos hVx.det_pos _ _
    have h2 : 0 < ∏ t : Fin (T + 1),
        TauCeti.Probability.multivariateGaussianPDFReal ((-K).toEuclideanLin (x t)) V_u (yus i t) :=
      Finset.prod_pos fun t _ ↦
        TauCeti.Probability.multivariateGaussianPDFReal_pos hVu.det_pos _ _
    have h3 : 0 < TauCeti.Probability.multivariateGaussianPDFReal 0 W₀ (x 0) *
        ∏ t : Fin T, TauCeti.Probability.multivariateGaussianPDFReal
          ((A - B * K).toEuclideanLin (x t.castSucc)) W (x t.succ) :=
      mul_pos (TauCeti.Probability.multivariateGaussianPDFReal_pos hW₀.det_pos _ _)
        (Finset.prod_pos fun t _ ↦
          TauCeti.Probability.multivariateGaussianPDFReal_pos hW.det_pos _ _)
    have hrearr :
        (∏ t : Fin (T + 1),
          TauCeti.Probability.multivariateGaussianPDFReal
            (C_x.toEuclideanLin (x t)) V_x (yxs i t)) *
        (∏ t : Fin (T + 1),
          TauCeti.Probability.multivariateGaussianPDFReal
            ((-K).toEuclideanLin (x t)) V_u (yus i t)) *
        (TauCeti.Probability.multivariateGaussianPDFReal 0 W₀ (x 0) *
          ∏ t : Fin T, TauCeti.Probability.multivariateGaussianPDFReal
            ((A - B * K).toEuclideanLin (x t.castSucc)) W (x t.succ)) =
        ((∏ t : Fin (T + 1),
          TauCeti.Probability.multivariateGaussianPDFReal
            (C_x.toEuclideanLin (x t)) V_x (yxs i t)) *
        (TauCeti.Probability.multivariateGaussianPDFReal 0 W₀ (x 0) *
          ∏ t : Fin T, TauCeti.Probability.multivariateGaussianPDFReal
            ((A - B * K).toEuclideanLin (x t.castSucc)) W (x t.succ))) *
        (∏ t : Fin (T + 1),
          TauCeti.Probability.multivariateGaussianPDFReal
            ((-K).toEuclideanLin (x t)) V_u (yus i t)) := by
      ring
    rw [hrearr, Real.log_mul (mul_pos h1 h3).ne' h2.ne',
      Real.log_prod fun t _ ↦
        (TauCeti.Probability.multivariateGaussianPDFReal_pos hVu.det_pos _ _).ne']
  -- Integrability of `log (lgssmJointDensityReal φA T x (yxs i))`
  have hA_int : ∀ i,
      Integrable (fun x ↦ Real.log (lgssmJointDensityReal φA T x (yxs i))) (μ i) := by
    intro i
    have hint_lin : ∀ t a, Integrable (fun x : Fin (T + 1) → EuclideanSpace ℝ n ↦ x t a) (μ i) :=
      fun t a ↦ (hL2 i t a).integrable one_le_two
    have hint_prod : ∀ t₁ t₂ a b,
        Integrable (fun x : Fin (T + 1) → EuclideanSpace ℝ n ↦ x t₁ a * x t₂ b) (μ i) :=
      fun t₁ t₂ a b ↦ integrable_mul_of_memLp_two (hL2 i t₁ a) (hL2 i t₂ b)
    have hlog : ∀ x,
        Real.log (lgssmJointDensityReal φA T x (yxs i)) =
          (∑ t : Fin (T + 1),
            Real.log (TauCeti.Probability.multivariateGaussianPDFReal
              (C_x.toEuclideanLin (x t)) V_x (yxs i t)))
          + Real.log (TauCeti.Probability.multivariateGaussianPDFReal 0 W₀ (x 0))
          + (∑ t : Fin T,
            Real.log (TauCeti.Probability.multivariateGaussianPDFReal
              ((A - B * K).toEuclideanLin (x t.castSucc)) W (x t.succ))) := by
      intro x
      rw [lgssmJointDensityReal_def, lgssmObsCondDensityReal_def, lgssmLatentDensityReal_def]
      have h1 := Finset.prod_pos fun (t : Fin (T + 1)) (_ : t ∈ Finset.univ) ↦
        TauCeti.Probability.multivariateGaussianPDFReal_pos hVx.det_pos
          (C_x.toEuclideanLin (x t)) (yxs i t)
      have h2 := TauCeti.Probability.multivariateGaussianPDFReal_pos hW₀.det_pos 0 (x 0)
      have h3 := Finset.prod_pos fun (t : Fin T) (_ : t ∈ Finset.univ) ↦
        TauCeti.Probability.multivariateGaussianPDFReal_pos hW.det_pos
          ((A - B * K).toEuclideanLin (x t.castSucc)) (x t.succ)
      rw [Real.log_mul h1.ne' (mul_pos h2 h3).ne', Real.log_mul h2.ne' h3.ne',
        Real.log_prod fun t _ ↦
          (TauCeti.Probability.multivariateGaussianPDFReal_pos hVx.det_pos _ _).ne',
        Real.log_prod fun t _ ↦
          (TauCeti.Probability.multivariateGaussianPDFReal_pos hW.det_pos _ _).ne']
      ring
    simp_rw [hlog]
    have hVx_symm : V_x⁻¹.IsSymm := Matrix.isHermitian_iff_isSymm.mp hVx.inv.1
    have hW_symm : W⁻¹.IsSymm := Matrix.isHermitian_iff_isSymm.mp hW.inv.1
    refine ((integrable_finsetSum _ fun t _ ↦ ?_).add ?_).add
      (integrable_finsetSum _ fun t _ ↦ ?_)
    · simp_rw [log_multivariateGaussianPDFReal _ hVx _,
        inner_sub_toEuclideanLin_expand hVx_symm C_x (yxs i t)]
      refine (integrable_const _).sub (Integrable.const_mul ?_ _)
      refine ((integrable_const _).sub (Integrable.const_mul ?_ _)).add ?_
      · refine integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
          integrable_finsetSum _ fun c _ ↦ ?_
        have : (fun x : Fin (T + 1) → EuclideanSpace ℝ n ↦
            V_x⁻¹ a b * C_x b c * (yxs i t a * x t c)) =
            fun x ↦ (V_x⁻¹ a b * C_x b c * yxs i t a) * x t c := by ext x; ring
        rw [this]; exact (hint_lin t c).const_mul _
      · exact integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
          integrable_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun e _ ↦
            (hint_prod t t c e).const_mul _
    · simp_rw [log_multivariateGaussianPDFReal 0 hW₀, sub_zero, inner_toEuclideanLin_eq_sum]
      exact (integrable_const _).sub (Integrable.const_mul
        (integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
          (hint_prod 0 0 a b).const_mul _) _)
    · simp_rw [log_multivariateGaussianPDFReal _ hW _,
        inner_sub_toEuclideanLin_expand hW_symm (A - B * K)]
      refine (integrable_const _).sub (Integrable.const_mul ?_ _)
      refine ((integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
          (hint_prod t.succ t.succ a b).const_mul _).sub
        (Integrable.const_mul (integrable_finsetSum _ fun a _ ↦
          integrable_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun c _ ↦
            (hint_prod t.succ t.castSucc a c).const_mul _) _)).add ?_
      exact integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
        integrable_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun e _ ↦
          (hint_prod t.castSucc t.castSucc c e).const_mul _
  -- Sum over `i : Fin N`
  have hsum :
      ∑ i : Fin N, ∫ x,
          Real.log (lgssmModelBJointDensityReal A B K C_x W₀ V_x V_u W T x (yxs i) (yus i))
          ∂(μ i) =
        (∑ i : Fin N, ∫ x, Real.log (lgssmJointDensityReal φA T x (yxs i)) ∂(μ i)) +
        (∑ i : Fin N, ∫ x, (∑ t : Fin (T + 1),
          Real.log (TauCeti.Probability.multivariateGaussianPDFReal
            ((-K).toEuclideanLin (x t)) V_u (yus i t))) ∂(μ i)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [hlog_split i]
    exact integral_add (hA_int i) (hctrl_sample i).1
  rw [hsum, hA_bridge]
  simp_rw [fun i ↦ (hctrl_sample i).2]
  rw [emObjA_def, emObjB_def]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, ← Matrix.trace_sum]
  have hYxx : pooledY (fun i t ↦ (yxs i t : d_x → ℝ)) =
      pooledY_xx (fun i t ↦ (yxs i t : d_x → ℝ)) := by
    rw [pooledY_def, pooledY_xx_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [suffY_sample_def, suffY_xx_sample_def]
  have hYtxx : pooledY_tilde mean (fun i t ↦ (yxs i t : d_x → ℝ)) =
      pooledY_tilde_xx mean (fun i t ↦ (yxs i t : d_x → ℝ)) := by
    rw [pooledY_tilde_def, pooledY_tilde_xx_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [suffY_tilde_sample_def, suffY_tilde_xx_sample_def]
  have hVu_mat :
      ∑ i : Fin N,
        (K * suffY_tilde_xu_sample (mean i) (fun t ↦ (yus i t : m → ℝ)) +
         (suffY_tilde_xu_sample (mean i) (fun t ↦ (yus i t : m → ℝ)))ᵀ * Kᵀ +
         K * suffM_sample (mean i) (Sig i) 0 T * Kᵀ +
         suffY_uu_sample (fun t ↦ (yus i t : m → ℝ))) =
      K * pooledY_tilde_xu mean (fun i t ↦ (yus i t : m → ℝ)) +
        (pooledY_tilde_xu mean (fun i t ↦ (yus i t : m → ℝ)))ᵀ * Kᵀ +
        K * pooledM mean Sig 0 T * Kᵀ +
        pooledY_uu (fun i t ↦ (yus i t : m → ℝ)) := by
    rw [pooledY_tilde_xu_def, pooledM_def, pooledY_uu_def,
      Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Matrix.mul_sum, Matrix.transpose_sum, ← Matrix.sum_mul,
      ← Matrix.sum_mul, ← Matrix.mul_sum]
  rw [hYxx, hYtxx, hVu_mat]
  simp only [φA]
  ring

/-! ### Model (b) Shared and State-Observation M-Step Corollaries (`CDC24.tex:860-861`) -/

/-- Under Model (b), `W₀_hat = (1 / N) • M_{(0,0)}` is the unique positive definite maximizer of
`emObjB` in `W₀`, matching `CDC24.tex:860`. -/
theorem mstep_W0_maximizes_emObjB {N : ℕ} (T : ℕ) (hN : 0 < N)
    (M00 M0Tm1 M1T M0T M_ctrl MΔ : Matrix n n ℝ)
    (Y_xx : Matrix d_x d_x ℝ) (Y_uu : Matrix m m ℝ)
    (Ytilde_xx : Matrix n d_x ℝ) (Ytilde_xu : Matrix n m ℝ)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ) (C_x : Matrix d_x n ℝ)
    (V_x : Matrix d_x d_x ℝ) (V_u : Matrix m m ℝ) (W : Matrix n n ℝ)
    (hM00 : M00.PosDef) :
    let W0_hat : Matrix n n ℝ := (1 / (N : ℝ)) • M00
    W0_hat.PosDef ∧
    (∀ W₀ : Matrix n n ℝ, W₀.PosDef →
      emObjB N T M00 M0Tm1 M1T M0T M_ctrl MΔ Y_xx Y_uu Ytilde_xx Ytilde_xu
        A B K C_x W₀ V_x V_u W ≤
      emObjB N T M00 M0Tm1 M1T M0T M_ctrl MΔ Y_xx Y_uu Ytilde_xx Ytilde_xu
        A B K C_x W0_hat V_x V_u W) ∧
    (∀ W₀ : Matrix n n ℝ, W₀.PosDef →
      (emObjB N T M00 M0Tm1 M1T M0T M_ctrl MΔ Y_xx Y_uu Ytilde_xx Ytilde_xu
        A B K C_x W₀ V_x V_u W =
      emObjB N T M00 M0Tm1 M1T M0T M_ctrl MΔ Y_xx Y_uu Ytilde_xx Ytilde_xu
        A B K C_x W0_hat V_x V_u W ↔ W₀ = W0_hat)) := by
  have hpos : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  dsimp only
  refine ⟨hM00.smul hpos, ?_, ?_⟩
  · intro W₀ hW₀
    have hle := (mstep_W0_maximizes_emObjA hN T M00 M0Tm1 M1T M0T MΔ Y_xx Ytilde_xx
      (A - B * K) C_x W₀ V_x W hW₀ hM00).1
    simp only [emObjA_def, emObjB_def] at hle ⊢
    linarith
  · intro W₀ hW₀
    have heq := (mstep_W0_maximizes_emObjA hN T M00 M0Tm1 M1T M0T MΔ Y_xx Ytilde_xx
      (A - B * K) C_x W₀ V_x W hW₀ hM00).2
    simp only [emObjA_def, emObjB_def] at heq ⊢
    constructor <;> intro h
    · exact heq.mp (by linarith)
    · rw [h]

/-- Under Model (b), `W_hat = (1 / (N T)) • (M_{(1,T)} - M_Δᵀ Fᵀ - F M_Δ + F M_{(0,T-1)} Fᵀ)`
with `F = A - B K` is the unique positive definite maximizer of `emObjB` in `W`, matching
`CDC24.tex:860`. -/
theorem mstep_W_maximizes_emObjB {N T : ℕ} (hN : 0 < N) (hT : 0 < T)
    (M00 M0Tm1 M1T M0T M_ctrl MΔ : Matrix n n ℝ)
    (Y_xx : Matrix d_x d_x ℝ) (Y_uu : Matrix m m ℝ)
    (Ytilde_xx : Matrix n d_x ℝ) (Ytilde_xu : Matrix n m ℝ)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ) (C_x : Matrix d_x n ℝ)
    (W₀ : Matrix n n ℝ) (V_x : Matrix d_x d_x ℝ) (V_u : Matrix m m ℝ)
    (hS : (M1T - MΔᵀ * (A - B * K)ᵀ - (A - B * K) * MΔ +
      (A - B * K) * M0Tm1 * (A - B * K)ᵀ).PosDef) :
    let W_hat : Matrix n n ℝ :=
      (1 / ((N : ℝ) * (T : ℝ))) •
        (M1T - MΔᵀ * (A - B * K)ᵀ - (A - B * K) * MΔ + (A - B * K) * M0Tm1 * (A - B * K)ᵀ)
    W_hat.PosDef ∧
    (∀ W : Matrix n n ℝ, W.PosDef →
      emObjB N T M00 M0Tm1 M1T M0T M_ctrl MΔ Y_xx Y_uu Ytilde_xx Ytilde_xu
        A B K C_x W₀ V_x V_u W ≤
      emObjB N T M00 M0Tm1 M1T M0T M_ctrl MΔ Y_xx Y_uu Ytilde_xx Ytilde_xu
        A B K C_x W₀ V_x V_u W_hat) ∧
    (∀ W : Matrix n n ℝ, W.PosDef →
      (emObjB N T M00 M0Tm1 M1T M0T M_ctrl MΔ Y_xx Y_uu Ytilde_xx Ytilde_xu
        A B K C_x W₀ V_x V_u W =
      emObjB N T M00 M0Tm1 M1T M0T M_ctrl MΔ Y_xx Y_uu Ytilde_xx Ytilde_xu
        A B K C_x W₀ V_x V_u W_hat ↔ W = W_hat)) := by
  have hpos : (0 : ℝ) < 1 / ((N : ℝ) * (T : ℝ)) := by positivity
  dsimp only
  refine ⟨hS.smul hpos, ?_, ?_⟩
  · intro W hW
    have hle := (mstep_W_maximizes_emObjA hN hT M00 M0Tm1 M1T M0T MΔ Y_xx Ytilde_xx
      (A - B * K) C_x W₀ V_x W hW hS).1
    simp only [emObjA_def, emObjB_def] at hle ⊢
    linarith
  · intro W hW
    have heq := (mstep_W_maximizes_emObjA hN hT M00 M0Tm1 M1T M0T MΔ Y_xx Ytilde_xx
      (A - B * K) C_x W₀ V_x W hW hS).2
    simp only [emObjA_def, emObjB_def] at heq ⊢
    constructor <;> intro h
    · exact heq.mp (by linarith)
    · rw [h]

/-- Under Model (b), `C_x_hat = Ỹ_{xx}ᵀ M_{(0,T)}⁻¹` is the unique maximizer of `emObjB` in
`C_x`, matching `CDC24.tex:860-861`. -/
theorem mstep_Cx_maximizes_emObjB (N T : ℕ)
    (M00 M0Tm1 M1T M0T M_ctrl MΔ : Matrix n n ℝ)
    (Y_xx : Matrix d_x d_x ℝ) (Y_uu : Matrix m m ℝ)
    (Ytilde_xx : Matrix n d_x ℝ) (Ytilde_xu : Matrix n m ℝ)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ)
    (W₀ : Matrix n n ℝ) (V_x : Matrix d_x d_x ℝ) (V_u : Matrix m m ℝ) (W : Matrix n n ℝ)
    (hVx : V_x.PosDef) (hM0T : M0T.PosDef) :
    (∀ C_x : Matrix d_x n ℝ,
      emObjB N T M00 M0Tm1 M1T M0T M_ctrl MΔ Y_xx Y_uu Ytilde_xx Ytilde_xu
        A B K C_x W₀ V_x V_u W ≤
      emObjB N T M00 M0Tm1 M1T M0T M_ctrl MΔ Y_xx Y_uu Ytilde_xx Ytilde_xu
        A B K (Ytilde_xxᵀ * M0T⁻¹) W₀ V_x V_u W) ∧
    (∀ C_x : Matrix d_x n ℝ,
      (emObjB N T M00 M0Tm1 M1T M0T M_ctrl MΔ Y_xx Y_uu Ytilde_xx Ytilde_xu
        A B K C_x W₀ V_x V_u W =
      emObjB N T M00 M0Tm1 M1T M0T M_ctrl MΔ Y_xx Y_uu Ytilde_xx Ytilde_xu
        A B K (Ytilde_xxᵀ * M0T⁻¹) W₀ V_x V_u W) ↔ C_x = Ytilde_xxᵀ * M0T⁻¹) := by
  refine ⟨fun C_x ↦ ?_, fun C_x ↦ ?_⟩
  · have hle := (mstep_C_maximizes_emObjA N T M00 M0Tm1 M1T M0T MΔ Y_xx Ytilde_xx
      (A - B * K) C_x W₀ V_x W hVx hM0T).1
    simp only [emObjA_def, emObjB_def] at hle ⊢
    linarith
  · have heq := (mstep_C_maximizes_emObjA N T M00 M0Tm1 M1T M0T MΔ Y_xx Ytilde_xx
      (A - B * K) C_x W₀ V_x W hVx hM0T).2
    simp only [emObjA_def, emObjB_def] at heq ⊢
    constructor <;> intro h
    · exact heq.mp (by linarith)
    · rw [h]

/-- Under Model (b),
`V_x_hat = (1 / (N(T+1))) • (Y_{xx} - C_x Ỹ_{xx} - Ỹ_{xx}ᵀ C_xᵀ + C_x M_{(0,T)} C_xᵀ)`
is the unique positive definite maximizer of `emObjB` in `V_x`, matching `CDC24.tex:861`. -/
theorem mstep_Vx_maximizes_emObjB {N : ℕ} (T : ℕ) (hN : 0 < N)
    (M00 M0Tm1 M1T M0T M_ctrl MΔ : Matrix n n ℝ)
    (Y_xx : Matrix d_x d_x ℝ) (Y_uu : Matrix m m ℝ)
    (Ytilde_xx : Matrix n d_x ℝ) (Ytilde_xu : Matrix n m ℝ)
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (K : Matrix m n ℝ) (C_x : Matrix d_x n ℝ)
    (W₀ : Matrix n n ℝ) (V_u : Matrix m m ℝ) (W : Matrix n n ℝ)
    (hS : (Y_xx - C_x * Ytilde_xx - Ytilde_xxᵀ * C_xᵀ + C_x * M0T * C_xᵀ).PosDef) :
    let Vx_hat : Matrix d_x d_x ℝ :=
      (1 / ((N : ℝ) * ((T : ℝ) + 1))) •
        (Y_xx - C_x * Ytilde_xx - Ytilde_xxᵀ * C_xᵀ + C_x * M0T * C_xᵀ)
    Vx_hat.PosDef ∧
    (∀ V_x : Matrix d_x d_x ℝ, V_x.PosDef →
      emObjB N T M00 M0Tm1 M1T M0T M_ctrl MΔ Y_xx Y_uu Ytilde_xx Ytilde_xu
        A B K C_x W₀ V_x V_u W ≤
      emObjB N T M00 M0Tm1 M1T M0T M_ctrl MΔ Y_xx Y_uu Ytilde_xx Ytilde_xu
        A B K C_x W₀ Vx_hat V_u W) ∧
    (∀ V_x : Matrix d_x d_x ℝ, V_x.PosDef →
      (emObjB N T M00 M0Tm1 M1T M0T M_ctrl MΔ Y_xx Y_uu Ytilde_xx Ytilde_xu
        A B K C_x W₀ V_x V_u W =
      emObjB N T M00 M0Tm1 M1T M0T M_ctrl MΔ Y_xx Y_uu Ytilde_xx Ytilde_xu
        A B K C_x W₀ Vx_hat V_u W ↔ V_x = Vx_hat)) := by
  have hpos : (0 : ℝ) < 1 / ((N : ℝ) * ((T : ℝ) + 1)) := by positivity
  dsimp only
  refine ⟨hS.smul hpos, ?_, ?_⟩
  · intro V_x hVx
    have hle := (mstep_V_maximizes_emObjA hN T M00 M0Tm1 M1T M0T MΔ Y_xx Ytilde_xx
      (A - B * K) C_x W₀ V_x W hVx hS).1
    simp only [emObjA_def, emObjB_def] at hle ⊢
    linarith
  · intro V_x hVx
    have heq := (mstep_V_maximizes_emObjA hN T M00 M0Tm1 M1T M0T MΔ Y_xx Ytilde_xx
      (A - B * K) C_x W₀ V_x W hVx hS).2
    simp only [emObjA_def, emObjB_def] at heq ⊢
    constructor <;> intro h
    · exact heq.mp (by linarith)
    · rw [h]

/-! ### Counterexample to Literal Eq. (22b) Under Full-Horizon `M_{(0,T)}` (`CDC24.tex:868-872`) -/

/-- Explicit `1 × 1`, `N = 1`, `T = 1` counterexample on genuine positive-definite pooled
sufficient statistics (`pooledM`, `pooledM_delta`, `pooledY_tilde_xu`) demonstrating that when
control observations span `t = 0, ..., T` (so `M_ctrl = M_{(0,T)}`, as in Eqs. (21) and (22a)),
the literal Eq. (22b) formula `K_22b = V_u Bᵀ W⁻¹ (F - M_Δᵀ M_{(0,T-1)}⁻¹) - Ỹ_{xu}ᵀ M_{(0,T-1)}⁻¹`
fails the stationarity condition `∂_K 𝒬_{(b)} = 0` (`CDC24.tex:868-872`). -/
theorem em_eq22b_horizon_mismatch_counterexample :
    let mean : Fin 1 → Fin 2 → Fin 1 → ℝ := fun _ _ _ ↦ 1
    let Sig : Fin 1 → Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1
    let Sig_lag : Fin 1 → Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 0
    let yx : Fin 1 → Fin 2 → Fin 1 → ℝ := fun _ _ _ ↦ 0
    let yu : Fin 1 → Fin 2 → Fin 1 → ℝ := fun _ _ _ ↦ 1
    let M00 := pooledM mean Sig 0 0
    let M0Tm1 := pooledM mean Sig 0 0
    let M1T := pooledM mean Sig 1 1
    let M0T := pooledM mean Sig 0 1
    let MΔ := pooledM_delta mean Sig_lag
    let Y_xx := pooledY_xx yx
    let Y_uu := pooledY_uu yu
    let Ytilde_xx := pooledY_tilde_xx mean yx
    let Ytilde_xu := pooledY_tilde_xu mean yu
    let B : Matrix (Fin 1) (Fin 1) ℝ := 1
    let C_x : Matrix (Fin 1) (Fin 1) ℝ := 1
    let W₀ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let V_x : Matrix (Fin 1) (Fin 1) ℝ := 1
    let V_u : Matrix (Fin 1) (Fin 1) ℝ := 1
    let W : Matrix (Fin 1) (Fin 1) ℝ := 1
    let F_hat : Matrix (Fin 1) (Fin 1) ℝ := MΔᵀ * M0Tm1⁻¹
    let K_22b : Matrix (Fin 1) (Fin 1) ℝ :=
      V_u * Bᵀ * W⁻¹ * (F_hat - MΔᵀ * M0Tm1⁻¹) - Ytilde_xuᵀ * M0Tm1⁻¹
    let A : Matrix (Fin 1) (Fin 1) ℝ := F_hat + B * K_22b
    M0Tm1.PosDef ∧ M0T.PosDef ∧ M0T ≠ M0Tm1 ∧
      fderiv ℝ (fun K' ↦
        emObjB 1 1 M00 M0Tm1 M1T M0T M0T MΔ Y_xx Y_uu Ytilde_xx Ytilde_xu
          A B K' C_x W₀ V_x V_u W) K_22b ≠ 0 := by
  dsimp only
  let mean : Fin 1 → Fin 2 → Fin 1 → ℝ := fun _ _ _ ↦ 1
  let Sig : Fin 1 → Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 1
  let Sig_lag : Fin 1 → Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ 0
  let yx : Fin 1 → Fin 2 → Fin 1 → ℝ := fun _ _ _ ↦ 0
  let yu : Fin 1 → Fin 2 → Fin 1 → ℝ := fun _ _ _ ↦ 1
  have hM00_eq : pooledM mean Sig 0 0 = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [pooledM_def, Fin.sum_univ_one, suffM_sample_zero_zero]
    ext i j; fin_cases i; fin_cases j
    simp [mean, Sig, vecMulVec_apply]; norm_num
  have hM0T_eq : pooledM mean Sig 0 1 = (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [pooledM_def, Fin.sum_univ_one, suffM_sample_zero_T, Fin.sum_univ_two]
    ext i j; fin_cases i; fin_cases j
    simp [mean, Sig, vecMulVec_apply]; norm_num
  have hMΔ_eq : pooledM_delta mean Sig_lag = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [pooledM_delta_def, Fin.sum_univ_one, suffM_delta_sample_def, Fin.sum_univ_one]
    ext i j; fin_cases i; fin_cases j
    simp [mean, Sig_lag, vecMulVec_apply]
  have hYtxu_eq : pooledY_tilde_xu mean yu = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [pooledY_tilde_xu_def, Fin.sum_univ_one, suffY_tilde_xu_sample_def, Fin.sum_univ_two]
    ext i j; fin_cases i; fin_cases j
    simp [mean, yu, vecMulVec_apply]; norm_num
  have hI : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have hM0Tm1_pd : (pooledM mean Sig 0 0).PosDef := by
    rw [hM00_eq]; exact hI.smul (by norm_num)
  have hM0T_pd : (pooledM mean Sig 0 1).PosDef := by
    rw [hM0T_eq]; exact hI.smul (by norm_num)
  have hM_ne : pooledM mean Sig 0 1 ≠ pooledM mean Sig 0 0 := by
    rw [hM0T_eq, hM00_eq]
    intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp at h00
  have hM00_inv : (pooledM mean Sig 0 0)⁻¹ = ((2 : ℝ)⁻¹) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hM00_eq]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul]
    norm_num
  refine ⟨hM0Tm1_pd, hM0T_pd, hM_ne, ?_⟩
  intro hfzero
  have hiff := fderiv_emObjB_K_eq_zero_iff 1 1
    (pooledM mean Sig 0 0) (pooledM mean Sig 0 0) (pooledM mean Sig 1 1)
    (pooledM mean Sig 0 1) (pooledM mean Sig 0 1) (pooledM_delta mean Sig_lag)
    (pooledY_xx yx) (pooledY_uu yu) (pooledY_tilde_xx mean yx) (pooledY_tilde_xu mean yu)
    ((pooledM_delta mean Sig_lag)ᵀ * (pooledM mean Sig 0 0)⁻¹ +
      1 * (1 * (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * 1⁻¹ *
        ((pooledM_delta mean Sig_lag)ᵀ * (pooledM mean Sig 0 0)⁻¹ -
          (pooledM_delta mean Sig_lag)ᵀ * (pooledM mean Sig 0 0)⁻¹) -
        (pooledY_tilde_xu mean yu)ᵀ * (pooledM mean Sig 0 0)⁻¹))
    1
    (1 * (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * 1⁻¹ *
      ((pooledM_delta mean Sig_lag)ᵀ * (pooledM mean Sig 0 0)⁻¹ -
        (pooledM_delta mean Sig_lag)ᵀ * (pooledM mean Sig 0 0)⁻¹) -
      (pooledY_tilde_xu mean yu)ᵀ * (pooledM mean Sig 0 0)⁻¹)
    1 1 1 1 1 hI hI hM0Tm1_pd hM0T_pd
  have hstat := hiff.mp hfzero
  rw [hM00_inv, hM00_eq, hM0T_eq, hMΔ_eq, hYtxu_eq] at hstat
  have h00 := congr_fun (congr_fun hstat 0) 0
  simp at h00

end ModelBBridge

end Papers.arxiv_2502_15014
