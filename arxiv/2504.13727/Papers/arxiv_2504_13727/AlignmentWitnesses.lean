module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Wan, Robert Rosenbaum,
   "High-dimensional dynamics in low-dimensional networks", arXiv:2504.13727,
   https://arxiv.org/abs/2504.13727. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import Papers.arxiv_2504_13727.AlignmentTheorem
public import Papers.arxiv_2504_13727.LinearDynamics
public import Papers.arxiv_2504_13727.LowRankSuppression

import Mathlib.Analysis.Normed.Lp.PiLp
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Alignment Special Cases and Proof-Step Counterexamples

Formalization of the valid `‖W₁‖ → 0` special case of the Appendix D projection
proof, the Appendix D (`L1246`) unperturbed non-suppression explanation, the `L1228`
orthogonal-projection counterexample (`W₁ = (1/2) e₂ e₀ᵀ`), and the `L1224` deterministic
perturbation illustration (`W₁ = (1/2) (e₂ e₀ᵀ + e₀ e₂ᵀ)`) in Yue Wan and Robert Rosenbaum,
*High-dimensional dynamics in low-dimensional networks* (`arXiv:2504.13727`).

## Main declarations

* **Special case `‖W₁‖ → 0`**: `orthProj_one_sub_sq_add_sq`, `orthProj_one_sub_norm_mulVec_le`,
  `tendsto_orthProj_one_sub_zero_of_tendsto_W₁`,
  `alignmentSingular_of_tendsto_W₁_zero`.
* **Uncorrected input in non-normal networks (`L1246`)**:
  `orthRankOne_unperturbed_steadyState_colU`.
* **Proof-step counterexample (`L1228`) and deterministic `L1224` witness**:
  `line1228_projection_counterexample`,
  `line1224_deterministic_perturbation_witness`.

## Source correspondence

* Appendix D (`L1228`–`L1241`): `alignmentSingular_of_tendsto_W₁_zero`,
  `line1228_projection_counterexample`.
* Appendix D (`L1224`): `line1224_deterministic_perturbation_witness`.
* Section 3 (`L316`) & Appendix D (`L1246`): `orthRankOne_unperturbed_steadyState_colU`.

## Formalization Notes

* **Appendix D (`L1228`)**: The proof step claiming `(I - W₀ - W₁) z = o(1)` implies
  `z = U Uᵀ z + o(1)` whenever `W₀` dominates `W` fails even when `‖W₁‖ = 1/2 < 1`, `W³ = 0`
  (stability margin `1`), and `Uᵀ W₁ = 0` (`line1228_projection_counterexample`). The step holds
  when `‖W₁‖ → 0` (`alignmentSingular_of_tendsto_W₁_zero`); in general for `‖W₁‖ ≤ ρ < 1`, the
  theorem is proved via `alignmentSingular_of_tendsto_last_singularValue` in
  `AlignmentTheorem.lean`.
-/

@[expose] public section

open Filter Matrix Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2504_13727

section PrivateHelpers

open scoped Matrix.Norms.L2Operator

private def basisVec (N : ℕ) (k : Fin N) : Fin N → ℝ := fun i ↦ if i = k then 1 else 0

@[simp] private lemma basisVec_apply (N : ℕ) (k i : Fin N) :
    basisVec N k i = if i = k then 1 else 0 := rfl

private lemma basisVec_dot {N : ℕ} (a b : Fin N) :
    basisVec N a ⬝ᵥ basisVec N b = if a = b then 1 else 0 := by
  by_cases hab : a = b
  · subst hab; simp [dotProduct, basisVec]
  · rw [ite_eq_right hab]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hxa : x = a <;> simp [basisVec, hxa, hab]

private lemma aeval_charpoly_eq_zero_iff_vec {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (μ : ℂ) :
    Polynomial.aeval μ A.charpoly = 0 ↔
      ∃ v : Fin N → ℂ, v ≠ 0 ∧ (A.map (algebraMap ℝ ℂ)) *ᵥ v = μ • v := by
  have ha : Polynomial.aeval μ A.charpoly = (A.map (algebraMap ℝ ℂ)).charpoly.eval μ := by
    rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
  rw [ha, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  simp [Matrix.sub_mulVec, Matrix.scalar_apply, sub_eq_zero, eq_comm]

private lemma norm_toLp_sq_eq_dot {n : ℕ} (a : Fin n → ℝ) :
    ‖WithLp.toLp 2 a‖ ^ 2 = a ⬝ᵥ a := by
  rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]

private lemma vecMulVec_mulVec_eq {m n : ℕ} (a : Fin m → ℝ) (b v : Fin n → ℝ) :
    Matrix.vecMulVec a b *ᵥ v = (b ⬝ᵥ v) • a := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma l2_opNorm_le_one_of_isOrthoCols {m n : ℕ} {U : Matrix (Fin m) (Fin n) ℝ}
    (hU : U.IsOrthonormalCols) : ‖U‖ ≤ 1 := by
  have hmul : ‖U‖ * ‖U‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self U,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.isOrthonormalCols_iff.1 hU]
    exact Matrix.l2_opNorm_one_le
  nlinarith [norm_nonneg U]

private lemma l2_opNorm_vecMulVec_le {N : ℕ} (a b : Fin N → ℝ) :
    ‖Matrix.vecMulVec a b‖ ≤ ‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 b‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  change ‖WithLp.toLp 2 (Matrix.vecMulVec a b *ᵥ x.ofLp)‖ ≤
    (‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 b‖) * ‖x‖
  have hdot : |b ⬝ᵥ x.ofLp| ≤ ‖WithLp.toLp 2 b‖ * ‖x‖ := by
    have hin : b ⬝ᵥ x.ofLp = ⟪WithLp.toLp 2 b, x⟫_ℝ := by
      simp [PiLp.inner_apply, dotProduct, mul_comm]
    rw [hin]; exact abs_real_inner_le_norm _ _
  rw [vecMulVec_mulVec_eq, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]
  calc |b ⬝ᵥ x.ofLp| * ‖WithLp.toLp 2 a‖
      ≤ (‖WithLp.toLp 2 b‖ * ‖x‖) * ‖WithLp.toLp 2 a‖ :=
        mul_le_mul_of_nonneg_right hdot (norm_nonneg _)
    _ = (‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 b‖) * ‖x‖ := by ring

private lemma norm_toLp_basisVec {N : ℕ} (k : Fin N) : ‖WithLp.toLp 2 (basisVec N k)‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.real_norm_sq_eq]
  simp [basisVec]

private lemma norm_toLp_mulVec_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    ‖WithLp.toLp 2 (A *ᵥ v)‖ ≤ ‖A‖ * ‖WithLp.toLp 2 v‖ := by
  rw [Matrix.l2_opNorm_def]
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
    ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A).le_opNorm (WithLp.toLp 2 v)

private lemma last_singularValue_mul_norm_le {r : ℕ} (hr : 1 ≤ r) (P : Matrix (Fin r) (Fin r) ℝ)
    (y : Fin r → ℝ) :
    P.toEuclideanLin.singularValues (r - 1) * ‖WithLp.toLp 2 y‖ ≤
      ‖WithLp.toLp 2 (P *ᵥ y)‖ := by
  let T := P.toEuclideanLin
  let yE : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 y
  have hS := T.isSymmetric_adjoint_comp_self
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin r)) = r := finrank_euclideanSpace_fin
  let b := hS.eigenvectorBasis hfin
  have hre := hS.re_inner_apply_self_eq_sum_eigenvalues_mul_sq hfin yE
  have hadj : RCLike.re ⟪(LinearMap.adjoint T ∘ₗ T) yE, yE⟫_ℝ = ‖T yE‖ ^ 2 := by
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]; rfl
  have hnorm_y : ‖yE‖ ^ 2 = ∑ i : Fin r, ‖b.repr yE i‖ ^ 2 := by
    rw [← b.repr.norm_map yE, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs]
  have heig_ge : ∀ i : Fin r,
      T.singularValues (r - 1) ^ 2 ≤ hS.eigenvalues hfin i := by
    intro i
    have hlt : (r - 1 : ℕ) < r := by omega
    have hsym := T.eigenvalues_adjoint_comp_self_eq_eigenvalues_self_comp_adjoint hfin hfin
      (by omega : r - 1 < r) hlt
    have hsq := T.sq_singularValues_eq_eigenvalues_self_comp_adjoint hfin hlt
    rw [hsq, ← hsym]
    exact hS.eigenvalues_antitone hfin (by omega : (i : ℕ) ≤ r - 1)
  have hsq_le : (T.singularValues (r - 1) * ‖yE‖) ^ 2 ≤ ‖T yE‖ ^ 2 := by
    rw [mul_pow, hnorm_y, Finset.mul_sum, ← hadj, hre]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (heig_ge i) (sq_nonneg _)
  have hnonneg : 0 ≤ T.singularValues (r - 1) * ‖yE‖ :=
    mul_nonneg (T.singularValues_nonneg _) (norm_nonneg _)
  exact (pow_le_pow_iff_left₀ hnonneg (norm_nonneg _) two_ne_zero).1 hsq_le

private lemma diag_mulVec_norm_le {r : ℕ} (d y : Fin r → ℝ) :
    ‖WithLp.toLp 2 (Matrix.diagonal d *ᵥ y)‖ ≤ (∑ k : Fin r, |d k|) * ‖WithLp.toLp 2 y‖ := by
  have hsq : ‖WithLp.toLp 2 (Matrix.diagonal d *ᵥ y)‖ ^ 2 ≤
      ((∑ k : Fin r, |d k|) * ‖WithLp.toLp 2 y‖) ^ 2 := by
    rw [norm_toLp_sq_eq_dot, mul_pow, norm_toLp_sq_eq_dot, dotProduct, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    simp only [Matrix.mulVec_diagonal]
    have hle : |d k| ≤ ∑ j : Fin r, |d j| :=
      Finset.single_le_sum (f := fun j : Fin r ↦ |d j|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ k)
    have hsqd : d k ^ 2 ≤ (∑ j : Fin r, |d j|) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle 2
    calc (d k * y k) * (d k * y k) = d k ^ 2 * (y k * y k) := by ring
      _ ≤ (∑ j : Fin r, |d j|) ^ 2 * (y k * y k) :=
        mul_le_mul_of_nonneg_right hsqd (mul_self_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hf' : ∀ i ∈ t, Tendsto (f i) atTop (𝓝 0) :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.sum_insert ha, add_zero] using
      (hf a (Finset.mem_insert_self a t)).add (ih hf')

private lemma tendsto_const_div_add_cast_sq (c : ℝ) (k : ℕ) :
    Tendsto (fun N : ℕ ↦ c / ((N + k : ℕ) : ℝ) ^ 2) atTop (𝓝 0) := by
  have hcast : Tendsto (fun N : ℕ ↦ ((N + k : ℕ) : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat k)
  exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hcast)

end PrivateHelpers

/-! ### 1. Valid `‖W₁‖ → 0` Special Case of the `L1228` Projection Proof -/

section ZeroPerturbationSpecialCase

open scoped Matrix.Norms.L2Operator

/-- Orthogonal complement Pythagorean identity:
`‖(1 - U Uᵀ) w‖^2 + ‖Uᵀ w‖^2 = ‖w‖^2` whenever `U.IsOrthonormalCols`. -/
theorem orthProj_one_sub_sq_add_sq {N r : ℕ} {U : Matrix (Fin N) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (w : Fin N → ℝ) :
    ‖WithLp.toLp 2 ((1 - U * Uᵀ) *ᵥ w)‖ ^ 2 +
        ‖WithLp.toLp 2 (Uᵀ *ᵥ w)‖ ^ 2 = ‖WithLp.toLp 2 w‖ ^ 2 := by
  have hUtU : Uᵀ * U = 1 := Matrix.isOrthonormalCols_iff.1 hU
  let u := Uᵀ *ᵥ w
  let p := (U * Uᵀ) *ᵥ w
  let q := (1 - U * Uᵀ) *ᵥ w
  have hw : w = q + p := by
    simp only [q, p, Matrix.sub_mulVec, Matrix.one_mulVec, sub_add_cancel]
  have hp_eq : p = U *ᵥ u := by simp [p, u, Matrix.mulVec_mulVec]
  have hUq : Uᵀ *ᵥ q = 0 := by
    rw [show q = (1 - U * Uᵀ) *ᵥ w from rfl, Matrix.mulVec_mulVec, Matrix.mul_sub,
      Matrix.mul_one, ← Matrix.mul_assoc Uᵀ U Uᵀ, hUtU, Matrix.one_mul, sub_self,
      Matrix.zero_mulVec]
  have hqp : q ⬝ᵥ p = 0 := by
    rw [hp_eq, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hUq, zero_dotProduct]
  have hpp : p ⬝ᵥ p = u ⬝ᵥ u := by
    rw [hp_eq, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
      hUtU, Matrix.one_mulVec]
  have h1w : (1 - U * Uᵀ) *ᵥ w = q := rfl
  have hUw : Uᵀ *ᵥ w = u := rfl
  rw [norm_toLp_sq_eq_dot, norm_toLp_sq_eq_dot, norm_toLp_sq_eq_dot, h1w, hUw, hw]
  simp only [add_dotProduct, dotProduct_add, hqp, dotProduct_comm p q, hpp]
  ring

/-- The orthogonal complement projection `(1 - U * Uᵀ)` is non-expansive in `ℓ²`. -/
theorem orthProj_one_sub_norm_mulVec_le {N r : ℕ} {U : Matrix (Fin N) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) (w : Fin N → ℝ) :
    ‖WithLp.toLp 2 ((1 - U * Uᵀ) *ᵥ w)‖ ≤ ‖WithLp.toLp 2 w‖ := by
  have hsq := orthProj_one_sub_sq_add_sq hU w
  have hle : ‖WithLp.toLp 2 ((1 - U * Uᵀ) *ᵥ w)‖ ^ 2 ≤ ‖WithLp.toLp 2 w‖ ^ 2 := by
    linarith [sq_nonneg ‖WithLp.toLp 2 (Uᵀ *ᵥ w)‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hle

/-- **Orthogonal-projection alignment lemma under `‖W₁‖ → 0`**: if `z n` are unit vectors with
`(1 - W (φ n)) *ᵥ z n → 0` and `‖W₁ (φ n)‖ → 0`, then `‖(1 - U Uᵀ) z n‖ → 0`, `‖Uᵀ z n‖ → 1`,
and `‖P (Uᵀ z n)‖ → 0` (so `σ_{r-1}(P (φ n)) → 0`). -/
theorem tendsto_orthProj_one_sub_zero_of_tendsto_W₁ {r : ℕ} (hr : 1 ≤ r)
    (D : (N : ℕ) → CompactSVD N N r) (W₀ W₁ W : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ)
    (hW : ∀ᶠ N in atTop, W N = W₀ N + W₁ N)
    (hD : ∀ᶠ N in atTop, (D N).IsCompactSVD (W₀ N))
    (hs : ∀ k : Fin r, Tendsto (fun N ↦ (D N).s k) atTop atTop)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hW₁ : Tendsto (fun n ↦ ‖W₁ (φ n)‖) atTop (𝓝 0))
    (z : (n : ℕ) → Fin (φ n) → ℝ)
    (hz_norm : ∀ᶠ n in atTop, ‖WithLp.toLp 2 (z n)‖ = 1)
    (hx_small : Tendsto (fun n ↦ ‖WithLp.toLp 2 ((1 - W (φ n)) *ᵥ z n)‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖WithLp.toLp 2 ((1 - (D (φ n)).U * (D (φ n)).Uᵀ) *ᵥ z n)‖) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ‖WithLp.toLp 2 ((D (φ n)).Uᵀ *ᵥ z n)‖) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ (((D (φ n)).Vᵀ * (D (φ n)).U).toEuclideanLin.singularValues (r - 1)))
        atTop (𝓝 0) := by
  let x n := (1 - W (φ n)) *ᵥ z n
  have hW_n : ∀ᶠ n in atTop, W (φ n) = W₀ (φ n) + W₁ (φ n) := hφ hW
  have hD_n : ∀ᶠ n in atTop, (D (φ n)).IsCompactSVD (W₀ (φ n)) := hφ hD
  have hs_n : ∀ k : Fin r, Tendsto (fun n ↦ (D (φ n)).s k) atTop atTop :=
    fun k ↦ (hs k).comp hφ
  have hrem_small : Tendsto (fun n ↦ ‖WithLp.toLp 2 (W₁ (φ n) *ᵥ z n + x n)‖) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [add_zero] using hW₁.add hx_small)
    filter_upwards [hz_norm] with n hzn
    have htri := norm_add_le (WithLp.toLp 2 (W₁ (φ n) *ᵥ z n)) (WithLp.toLp 2 (x n))
    have hmul : ‖WithLp.toLp 2 (W₁ (φ n) *ᵥ z n)‖ ≤ ‖W₁ (φ n)‖ := by
      simpa only [hzn, mul_one] using norm_toLp_mulVec_le (W₁ (φ n)) (z n)
    exact htri.trans (add_le_add hmul le_rfl)
  have hproj_zero :
      Tendsto (fun n ↦ ‖WithLp.toLp 2 ((1 - (D (φ n)).U * (D (φ n)).Uᵀ) *ᵥ z n)‖)
        atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrem_small
    filter_upwards [hW_n, hD_n] with n hWn hDn
    have hz_eq : (1 - (W₀ (φ n) + W₁ (φ n))) *ᵥ z n = x n := by rw [← hWn]
    rw [orthProj_one_sub_mulVec_eq hDn (W₁ (φ n)) hz_eq]
    exact orthProj_one_sub_norm_mulVec_le ((CompactSVD.isCompactSVD_def _ _).1 hDn).1 _
  have hy_one : Tendsto (fun n ↦ ‖WithLp.toLp 2 ((D (φ n)).Uᵀ *ᵥ z n)‖) atTop (𝓝 1) := by
    have hsq : Tendsto (fun n ↦ ‖WithLp.toLp 2 ((D (φ n)).Uᵀ *ᵥ z n)‖ ^ 2) atTop (𝓝 1) := by
      have h10 : Tendsto (fun n ↦ 1 -
          ‖WithLp.toLp 2 ((1 - (D (φ n)).U * (D (φ n)).Uᵀ) *ᵥ z n)‖ ^ 2) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hproj_zero.pow 2)
      refine h10.congr' ?_
      filter_upwards [hD_n, hz_norm] with n hDn hzn
      have hpyth := orthProj_one_sub_sq_add_sq ((CompactSVD.isCompactSVD_def _ _).1 hDn).1 (z n)
      rw [hzn, one_pow] at hpyth
      linarith
    have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto.comp hsq).congr fun n ↦
      Real.sqrt_sq (norm_nonneg _)
    simpa only [Real.sqrt_one] using hsqrt
  have hVt_zero : Tendsto (fun n ↦ ‖WithLp.toLp 2 ((D (φ n)).Vᵀ *ᵥ z n)‖) atTop (𝓝 0) := by
    have hinv_sum : Tendsto (fun n ↦ ∑ k : Fin r, |((D (φ n)).s k)⁻¹|) atTop (𝓝 0) :=
      tendsto_finset_sum_zero Finset.univ (fun k n ↦ |((D (φ n)).s k)⁻¹|)
        fun k _ ↦ by
          have h0 : Tendsto (fun n ↦ |((D (φ n)).s k)⁻¹|) atTop (𝓝 |0|) :=
            (tendsto_inv_atTop_zero.comp (hs_n k)).abs
          rwa [abs_zero] at h0
    have hs_ne : ∀ᶠ n in atTop, ∀ k : Fin r, (D (φ n)).s k ≠ 0 := by
      rw [eventually_all]; intro k
      exact ((tendsto_atTop.1 (hs_n k)) 1).mono fun _ h ↦ by linarith
    have hprod := hinv_sum.mul ((tendsto_const_nhds (x := (1 : ℝ))).add hrem_small)
    rw [zero_mul] at hprod
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hprod
    filter_upwards [hW_n, hD_n, hs_ne, hz_norm] with n hWn hDn hsn hzn
    have hz_eq : (1 - (W₀ (φ n) + W₁ (φ n))) *ᵥ z n = x n := by rw [← hWn]
    rw [colV_transpose_mulVec_steadyState hDn (W₁ (φ n)) hsn hz_eq]
    have hdiag := diag_mulVec_norm_le (fun k ↦ ((D (φ n)).s k)⁻¹)
      ((D (φ n)).Uᵀ *ᵥ z n - (D (φ n)).Uᵀ *ᵥ (W₁ (φ n) *ᵥ z n + x n))
    refine hdiag.trans (mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    have hUt : ‖(D (φ n)).Uᵀ‖ ≤ 1 := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
      exact l2_opNorm_le_one_of_isOrthoCols ((CompactSVD.isCompactSVD_def _ _).1 hDn).1
    have h1 := norm_toLp_mulVec_le (D (φ n)).Uᵀ (z n)
    have h2 := norm_toLp_mulVec_le (D (φ n)).Uᵀ (W₁ (φ n) *ᵥ z n + x n)
    rw [hzn, mul_one] at h1
    have hsub := norm_sub_le (WithLp.toLp 2 ((D (φ n)).Uᵀ *ᵥ z n))
      (WithLp.toLp 2 ((D (φ n)).Uᵀ *ᵥ (W₁ (φ n) *ᵥ z n + x n)))
    refine hsub.trans (add_le_add (h1.trans hUt) (h2.trans ?_))
    exact mul_le_of_le_one_left (norm_nonneg _) hUt
  have hPy_zero : Tendsto (fun n ↦ ‖WithLp.toLp 2
      (((D (φ n)).Vᵀ * (D (φ n)).U) *ᵥ ((D (φ n)).Uᵀ *ᵥ z n))‖) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [add_zero] using hVt_zero.add hproj_zero)
    filter_upwards [hD_n] with n hDn
    have hid : ((D (φ n)).Vᵀ * (D (φ n)).U) *ᵥ ((D (φ n)).Uᵀ *ᵥ z n) =
        (D (φ n)).Vᵀ *ᵥ z n - (D (φ n)).Vᵀ *ᵥ ((1 - (D (φ n)).U * (D (φ n)).Uᵀ) *ᵥ z n) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_sub,
        Matrix.sub_mulVec, Matrix.one_mulVec, sub_sub_cancel]
    have hVt : ‖(D (φ n)).Vᵀ‖ ≤ 1 := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
      exact l2_opNorm_le_one_of_isOrthoCols ((CompactSVD.isCompactSVD_def _ _).1 hDn).2.1
    rw [hid]
    refine (norm_sub_le (WithLp.toLp 2 ((D (φ n)).Vᵀ *ᵥ z n))
      (WithLp.toLp 2 ((D (φ n)).Vᵀ *ᵥ ((1 - (D (φ n)).U * (D (φ n)).Uᵀ) *ᵥ z n)))).trans
      (add_le_add le_rfl ?_)
    exact (norm_toLp_mulVec_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hVt)
  have hP_zero : Tendsto
      (fun n ↦ ((D (φ n)).Vᵀ * (D (φ n)).U).toEuclideanLin.singularValues (r - 1))
      atTop (𝓝 0) := by
    have hdiv := hPy_zero.div hy_one one_ne_zero
    rw [zero_div] at hdiv
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ LinearMap.singularValues_nonneg _ _)
      ?_ hdiv
    filter_upwards [hy_one.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hyn
    rw [Pi.div_apply, le_div_iff₀ (by linarith)]
    exact last_singularValue_mul_norm_le hr _ _
  exact ⟨hproj_zero, hy_one, hP_zero⟩

/-- **Special case `‖W₁‖ → 0` of the alignment theorem**: without any spectral-stability-margin
assumption, if `‖W₁ (φ n)‖ → 0` and `(1 - W (φ n))` has a vanishing singular value along `φ`,
then `σ_{r-1}(P (φ n)) → 0` directly via orthogonal projection onto the left singular subspace. -/
theorem alignmentSingular_of_tendsto_W₁_zero {r : ℕ} (hr : 1 ≤ r)
    (D : (N : ℕ) → CompactSVD N N r) (W₀ W₁ W : (N : ℕ) → Matrix (Fin N) (Fin N) ℝ)
    (hW : ∀ᶠ N in atTop, W N = W₀ N + W₁ N)
    (hD : ∀ᶠ N in atTop, (D N).IsCompactSVD (W₀ N))
    (hs : ∀ k : Fin r, Tendsto (fun N ↦ (D N).s k) atTop atTop)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hW₁ : Tendsto (fun n ↦ ‖W₁ (φ n)‖) atTop (𝓝 0))
    (hsmall : Tendsto (fun n ↦ (1 - W (φ n)).toEuclideanLin.singularValues (φ n - 1))
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ ((D (φ n)).Vᵀ * (D (φ n)).U).toEuclideanLin.singularValues (r - 1))
      atTop (𝓝 0) := by
  have hN1 : ∀ᶠ n in atTop, 1 ≤ φ n := hφ (eventually_ge_atTop 1)
  let z : (n : ℕ) → Fin (φ n) → ℝ := fun n ↦
    if h : 1 ≤ φ n then
      ((1 - W (φ n)).toEuclideanLin.rightSingularBasis
        (Fin.cast (finrank_euclideanSpace_fin (n := φ n)).symm ⟨φ n - 1, by omega⟩)).ofLp
    else 0
  have hz_norm : ∀ᶠ n in atTop, ‖WithLp.toLp 2 (z n)‖ = 1 := by
    filter_upwards [hN1] with n hn
    simp only [z, hn, ↓reduceDIte, WithLp.toLp_ofLp]
    exact ((1 - W (φ n)).toEuclideanLin.rightSingularBasis).orthonormal.1 _
  have hx_small : Tendsto (fun n ↦ ‖WithLp.toLp 2 ((1 - W (φ n)) *ᵥ z n)‖) atTop (𝓝 0) := by
    refine hsmall.congr' ?_
    filter_upwards [hN1] with n hn
    simp only [z, hn, ↓reduceDIte]
    let T := (1 - W (φ n)).toEuclideanLin
    let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin (φ n)))) :=
      Fin.cast (finrank_euclideanSpace_fin (n := φ n)).symm ⟨φ n - 1, by omega⟩
    have hnorm := T.norm_apply_rightSingularBasis idx
    have heq : WithLp.toLp 2 ((1 - W (φ n)) *ᵥ (T.rightSingularBasis idx).ofLp) =
        T (T.rightSingularBasis idx) := rfl
    rw [heq, hnorm]; rfl
  exact (tendsto_orthProj_one_sub_zero_of_tendsto_W₁ hr D W₀ W₁ W hW hD hs hφ hW₁ z hz_norm
    hx_small).2.2

end ZeroPerturbationSpecialCase

/-!
### 2. Uncorrected Input in Non-Normal Networks (`L1246`) and Counterexamples (`L1228`/`L1224`)
-/

section Counterexamples

open scoped Matrix.Norms.L2Operator

/-- **Necessity of the `- v / σ` correction in non-normal networks**: in the unperturbed rank-1
orthogonal model (`D.IsCompactSVD W₀`, `u ⊥ v`), the steady-state response to the uncorrected
aligned input `x = u` is `u` itself of norm `1` (unsuppressed), whereas
`alignedSuppressionInput D 0 0 = u - σ⁻¹ v` gives response `-σ⁻¹ v` of norm `|σ|⁻¹ → 0`. -/
theorem orthRankOne_unperturbed_steadyState_colU {N : ℕ} {D : CompactSVD N N 1}
    {W₀ : Matrix (Fin N) (Fin N) ℝ} (hD : D.IsCompactSVD W₀) (hs0 : D.s 0 ≠ 0)
    (horth : ⟪compactSVDColU D 0, compactSVDColV D 0⟫_ℝ = 0) :
    steadyStateResponse W₀ (compactSVDColU D 0) = compactSVDColU D 0 ∧
      ‖steadyStateResponse W₀ (compactSVDColU D 0)‖ = 1 := by
  have hu := (orthogonal_rankOne_plusSign_not_suppressed hD hs0 horth).1
  have hdot : (∑ j : Fin N, D.V j 0 * D.U j 0) = 0 := by
    simpa [PiLp.inner_apply, compactSVDColU_def, compactSVDColV_def] using horth
  have hW₀u : W₀.toEuclideanLin (compactSVDColU D 0) = 0 := by
    rw [hD.eq_sum_smul_vecMulVec]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    ext i
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, compactSVDColU_apply,
      WithLp.ofLp_toLp, PiLp.zero_apply]
    calc ∑ j : Fin N, D.s 0 * (D.U i 0 * D.V j 0) * D.U j 0
        = (D.s 0 * D.U i 0) * ∑ j : Fin N, D.V j 0 * D.U j 0 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
      _ = 0 := by rw [hdot, mul_zero]
  have hss : steadyStateResponse W₀ (compactSVDColU D 0) = compactSVDColU D 0 := by
    refine (eq_steadyStateResponse_of_toEuclideanLin_add hu ?_).symm
    rw [hW₀u, zero_add]
  have hU : D.U.IsOrthonormalCols := ((CompactSVD.isCompactSVD_def D W₀).1 hD).1
  refine ⟨hss, ?_⟩
  rw [hss]
  exact compactSVDNormColU_of_isOrthonormalCols hU 0

/-- **Orthogonal-projection counterexample at bounded nonzero perturbation**: for `M = N + 3`, let
`W₀ = M • e₀ e₁ᵀ` (`r = 1`, `s 0 = M → ∞`) and `W₁ = (1 / 2) • e₂ e₀ᵀ`. Then `‖W₁‖ = 1/2 < 1`,
`W ^ 3 = 0` (`HasSpectralStabilityMargin W 1`), `Uᵀ * W₁ = 0` (so `‖Uᵀ W₁ z‖ = 0` holds
identically), and unit vectors `z_N` satisfy `(1 - W) z_N → 0`, yet
`‖(1 - U Uᵀ) z_N‖ → 1 / √5 > 0`. -/
theorem line1228_projection_counterexample :
    ∃ (D : (N : ℕ) → CompactSVD (N + 3) (N + 3) 1)
      (W₀ W₁ W : (N : ℕ) → Matrix (Fin (N + 3)) (Fin (N + 3)) ℝ)
      (z : (N : ℕ) → Fin (N + 3) → ℝ),
      (∀ N, W N = W₀ N + W₁ N ∧ (D N).IsCompactSVD (W₀ N)) ∧
      Tendsto (fun N ↦ (D N).s 0) atTop atTop ∧
      (∀ N, ‖W₁ N‖ = 1 / 2 ∧ (D N).Uᵀ * W₁ N = 0) ∧
      (∀ N, (W N) ^ 3 = 0 ∧ HasSpectralStabilityMargin (W N) 1) ∧
      (∀ N, ‖WithLp.toLp 2 (z N)‖ = 1) ∧
      Tendsto (fun N ↦ ‖WithLp.toLp 2 ((1 - W N) *ᵥ z N)‖) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ ‖WithLp.toLp 2 ((1 - (D N).U * (D N).Uᵀ) *ᵥ z N)‖) atTop
        (𝓝 (1 / Real.sqrt 5)) := by
  let e0 (N : ℕ) := basisVec (N + 3) ⟨0, by omega⟩
  let e1 (N : ℕ) := basisVec (N + 3) ⟨1, by omega⟩
  let e2 (N : ℕ) := basisVec (N + 3) ⟨2, by omega⟩
  let D : (N : ℕ) → CompactSVD (N + 3) (N + 3) 1 := fun N ↦
    ⟨Matrix.of (fun i _ ↦ e0 N i), fun _ ↦ ((N + 3 : ℕ) : ℝ), Matrix.of (fun j _ ↦ e1 N j)⟩
  let W₀ : (N : ℕ) → Matrix (Fin (N + 3)) (Fin (N + 3)) ℝ :=
    fun N ↦ ((N + 3 : ℕ) : ℝ) • Matrix.vecMulVec (e0 N) (e1 N)
  let W₁ : (N : ℕ) → Matrix (Fin (N + 3)) (Fin (N + 3)) ℝ :=
    fun N ↦ (1 / 2 : ℝ) • Matrix.vecMulVec (e2 N) (e0 N)
  let W : (N : ℕ) → Matrix (Fin (N + 3)) (Fin (N + 3)) ℝ := fun N ↦ W₀ N + W₁ N
  let v : (N : ℕ) → Fin (N + 3) → ℝ :=
    fun N ↦ (2 : ℝ) • e0 N + (2 / ((N + 3 : ℕ) : ℝ)) • e1 N + e2 N
  let z : (N : ℕ) → Fin (N + 3) → ℝ := fun N ↦ (‖WithLp.toLp 2 (v N)‖)⁻¹ • v N
  have hdot (N : ℕ) (a b : Fin 3) :
      basisVec (N + 3) ⟨a.1, by omega⟩ ⬝ᵥ basisVec (N + 3) ⟨b.1, by omega⟩ =
        if a = b then 1 else 0 := by
    rw [basisVec_dot]; split_ifs with h1 h2 h2
    · rfl
    · exact absurd (Fin.ext (by simpa using congrArg Fin.val h1)) h2
    · exact absurd (Fin.ext (by simpa using congrArg Fin.val h2)) h1
    · rfl
  have h00 (N : ℕ) : e0 N ⬝ᵥ e0 N = 1 := hdot N 0 0
  have h01 (N : ℕ) : e0 N ⬝ᵥ e1 N = 0 := hdot N 0 1
  have h10 (N : ℕ) : e1 N ⬝ᵥ e0 N = 0 := hdot N 1 0
  have h11 (N : ℕ) : e1 N ⬝ᵥ e1 N = 1 := hdot N 1 1
  have h02 (N : ℕ) : e0 N ⬝ᵥ e2 N = 0 := hdot N 0 2
  have h20 (N : ℕ) : e2 N ⬝ᵥ e0 N = 0 := hdot N 2 0
  have h12 (N : ℕ) : e1 N ⬝ᵥ e2 N = 0 := hdot N 1 2
  have h21 (N : ℕ) : e2 N ⬝ᵥ e1 N = 0 := hdot N 2 1
  have h22 (N : ℕ) : e2 N ⬝ᵥ e2 N = 1 := hdot N 2 2
  have hD_svd : ∀ N, (D N).IsCompactSVD (W₀ N) := fun N ↦ by
    rw [CompactSVD.isCompactSVD_iff]
    refine ⟨?_, ?_, fun _ ↦ by positivity, ?_⟩
    · ext i j; fin_cases i; fin_cases j
      simpa [D, Matrix.mul_apply, Matrix.transpose_apply, dotProduct] using h00 N
    · ext i j; fin_cases i; fin_cases j
      simpa [D, Matrix.mul_apply, Matrix.transpose_apply, dotProduct] using h11 N
    · ext i j
      rw [CompactSVD.eval_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      simp [D, W₀, Matrix.vecMulVec_apply]; ring
  have hW₁_norm : ∀ N, ‖W₁ N‖ = 1 / 2 := fun N ↦ by
    refine le_antisymm ?_ ?_
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hle := l2_opNorm_vecMulVec_le (e2 N) (e0 N)
      rw [norm_toLp_basisVec, norm_toLp_basisVec, mul_one] at hle
      nlinarith
    · have hmul : W₁ N *ᵥ e0 N = (1 / 2 : ℝ) • e2 N := by
        simp [W₁, Matrix.smul_mulVec, vecMulVec_mulVec_eq, h00 N]
      have hle := norm_toLp_mulVec_le (W₁ N) (e0 N)
      rw [hmul, norm_toLp_basisVec, mul_one, WithLp.toLp_smul, norm_smul, norm_toLp_basisVec,
        mul_one, Real.norm_eq_abs] at hle
      linarith [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hUtW₁ : ∀ N, (D N).Uᵀ * W₁ N = 0 := fun N ↦ by
    ext i j; fin_cases i
    simp only [D, W₁, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul, Matrix.of_apply, Matrix.zero_apply]
    have h02' : ∑ x : Fin (N + 3), e0 N x * e2 N x = 0 := h02 N
    calc ∑ x : Fin (N + 3), e0 N x * ((1 / 2 : ℝ) * (e2 N x * e0 N j))
        = (1 / 2 * e0 N j) * ∑ x : Fin (N + 3), e0 N x * e2 N x := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_; ring
      _ = 0 := by rw [h02', mul_zero]
  have hW_mul : ∀ N (w : Fin (N + 3) → ℝ),
      W N *ᵥ w = (((N + 3 : ℕ) : ℝ) * (e1 N ⬝ᵥ w)) • e0 N +
        ((1 / 2 : ℝ) * (e0 N ⬝ᵥ w)) • e2 N := fun N w ↦ by
    simp only [W, W₀, W₁, Matrix.add_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec_eq, smul_smul]
  have hW3 : ∀ N, W N ^ 3 = 0 := fun N ↦ by
    rw [pow_three, ← Matrix.mul_assoc]
    ext i j
    have hcol : (W N * (W N * W N)) *ᵥ basisVec (N + 3) j = 0 := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have h1 : e1 N ⬝ᵥ (W N *ᵥ basisVec (N + 3) j) = 0 := by
        rw [hW_mul, dotProduct_add, dotProduct_smul, dotProduct_smul, h10 N, h12 N]; simp
      have h2 : W N *ᵥ (W N *ᵥ basisVec (N + 3) j) =
          ((1 / 2 : ℝ) * (e0 N ⬝ᵥ (W N *ᵥ basisVec (N + 3) j))) • e2 N := by
        rw [hW_mul, h1]; simp
      have he2 : W N *ᵥ e2 N = 0 := by rw [hW_mul, h12 N, h02 N]; simp
      rw [h2, Matrix.mulVec_smul, he2, smul_zero]
    have hci := congrFun hcol i
    have hlhs : ((W N * (W N * W N)) *ᵥ basisVec (N + 3) j) i = (W N * (W N * W N)) i j := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
      · simp
      · intro c _ hcj; simp [basisVec, hcj]
      · intro hm; exact absurd (Finset.mem_univ j) hm
    simpa [hlhs, Matrix.mul_assoc] using hci
  have hmargin : ∀ N, HasSpectralStabilityMargin (W N) 1 := fun N ↦ by
    rw [hasSpectralStabilityMargin_iff]
    refine ⟨one_pos, fun μ hμ ↦ ?_⟩
    obtain ⟨w, hw, hmw⟩ := (aeval_charpoly_eq_zero_iff_vec (W N) μ).1 hμ
    have hW3C : (W N).map (algebraMap ℝ ℂ) ^ 3 = 0 := by
      rw [← RingHom.mapMatrix_apply, ← map_pow, RingHom.mapMatrix_apply, hW3 N]; ext a b; simp
    have hpow : (W N).map (algebraMap ℝ ℂ) ^ 3 *ᵥ w = (μ ^ 3) • w := by
      rw [pow_three, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hmw, Matrix.mulVec_smul, hmw,
        smul_smul, Matrix.mulVec_smul, hmw, smul_smul, mul_assoc, ← pow_three]
    rw [hW3C, Matrix.zero_mulVec] at hpow
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hw
    have hμ0 : μ = 0 :=
      eq_zero_of_pow_eq_zero ((mul_eq_zero.1 (congrFun hpow.symm i₀)).resolve_right hi₀)
    rw [hμ0]; norm_num
  have hv_sq : ∀ N, ‖WithLp.toLp 2 (v N)‖ ^ 2 = 5 + 4 / ((N + 3 : ℕ) : ℝ) ^ 2 := fun N ↦ by
    have hN0 : ((N + 3 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [norm_toLp_sq_eq_dot]
    simp only [v, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      h00 N, h01 N, h10 N, h11 N, h02 N, h20 N, h12 N, h21 N, h22 N]
    field_simp [hN0]; ring
  have hv_pos : ∀ N, 0 < ‖WithLp.toLp 2 (v N)‖ := fun N ↦ by
    have hpos : 0 < ‖WithLp.toLp 2 (v N)‖ ^ 2 := by rw [hv_sq]; positivity
    exact norm_pos_iff.2 fun h0 ↦ by rw [h0, norm_zero, zero_pow (by norm_num)] at hpos; linarith
  have hv_tend : Tendsto (fun N ↦ ‖WithLp.toLp 2 (v N)‖) atTop (𝓝 (Real.sqrt 5)) := by
    have hlim : Tendsto (fun N ↦ ‖WithLp.toLp 2 (v N)‖ ^ 2) atTop (𝓝 5) := by
      have hdiv := tendsto_const_div_add_cast_sq 4 3
      simpa using ((tendsto_const_nhds (x := (5 : ℝ))).add hdiv).congr fun N ↦ (hv_sq N).symm
    exact (Real.continuous_sqrt.continuousAt.tendsto.comp hlim).congr fun N ↦
      Real.sqrt_sq (norm_nonneg _)
  have hz_norm : ∀ N, ‖WithLp.toLp 2 (z N)‖ = 1 := fun N ↦ by
    rw [show z N = (‖WithLp.toLp 2 (v N)‖)⁻¹ • v N from rfl, WithLp.toLp_smul, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hv_pos N)), inv_mul_cancel₀ (hv_pos N).ne']
  have h1Wz : ∀ N, (1 - W N) *ᵥ v N = (2 / ((N + 3 : ℕ) : ℝ)) • e1 N := fun N ↦ by
    have hN0 : ((N + 3 : ℕ) : ℝ) ≠ 0 := by positivity
    have he1v : e1 N ⬝ᵥ v N = 2 / ((N + 3 : ℕ) : ℝ) := by
      simp [v, dotProduct_add, dotProduct_smul, h10 N, h11 N, h12 N]
    have he0v : e0 N ⬝ᵥ v N = 2 := by
      simp [v, dotProduct_add, dotProduct_smul, h00 N, h01 N, h02 N]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hW_mul, he1v, he0v]
    have hcancel : ((N + 3 : ℕ) : ℝ) * (2 / ((N + 3 : ℕ) : ℝ)) = 2 := by field_simp [hN0]
    rw [hcancel]
    ext i; simp only [v, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hproj_v : ∀ N, (1 - (D N).U * (D N).Uᵀ) *ᵥ v N =
      (2 / ((N + 3 : ℕ) : ℝ)) • e1 N + e2 N := fun N ↦ by
    have hUtv : (D N).Uᵀ *ᵥ v N = fun _ ↦ 2 := by
      ext i; fin_cases i
      have he0v : e0 N ⬝ᵥ v N = 2 := by
        simp [v, dotProduct_add, dotProduct_smul, h00 N, h01 N, h02 N]
      simpa [D, Matrix.mulVec, Matrix.transpose_apply, dotProduct] using he0v
    have hUU : ((D N).U * (D N).Uᵀ) *ᵥ v N = (2 : ℝ) • e0 N := by
      rw [← Matrix.mulVec_mulVec, hUtv]
      ext i; simp [D, Matrix.mulVec, dotProduct]; ring
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hUU]
    ext i; simp only [v, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hres_tend : Tendsto (fun N ↦ ‖WithLp.toLp 2 ((1 - W N) *ᵥ z N)‖) atTop (𝓝 0) := by
    have heq : ∀ N, ‖WithLp.toLp 2 ((1 - W N) *ᵥ z N)‖ =
        (‖WithLp.toLp 2 (v N)‖)⁻¹ * (2 / ((N + 3 : ℕ) : ℝ)) := fun N ↦ by
      rw [show z N = (‖WithLp.toLp 2 (v N)‖)⁻¹ • v N from rfl, Matrix.mulVec_smul, h1Wz N,
        smul_smul, WithLp.toLp_smul, norm_smul, norm_toLp_basisVec, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
    have h0 : Tendsto (fun N ↦ (‖WithLp.toLp 2 (v N)‖)⁻¹ * (2 / ((N + 3 : ℕ) : ℝ)))
        atTop (𝓝 ((Real.sqrt 5)⁻¹ * 0)) :=
      (hv_tend.inv₀ (Real.sqrt_pos.2 (by norm_num)).ne').mul
        (tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 3)))
    rw [mul_zero] at h0
    exact h0.congr fun N ↦ (heq N).symm
  have hproj_tend : Tendsto (fun N ↦ ‖WithLp.toLp 2
      ((1 - (D N).U * (D N).Uᵀ) *ᵥ z N)‖) atTop (𝓝 (1 / Real.sqrt 5)) := by
    have hnum_sq : ∀ N, ‖WithLp.toLp 2 ((2 / ((N + 3 : ℕ) : ℝ)) • e1 N + e2 N)‖ ^ 2 =
        1 + 4 / ((N + 3 : ℕ) : ℝ) ^ 2 := fun N ↦ by
      rw [norm_toLp_sq_eq_dot]
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        h11 N, h12 N, h21 N, h22 N]
      ring
    have hnum_tend : Tendsto
        (fun N ↦ ‖WithLp.toLp 2 ((2 / ((N + 3 : ℕ) : ℝ)) • e1 N + e2 N)‖) atTop (𝓝 1) := by
      have hdiv := tendsto_const_div_add_cast_sq 4 3
      have hsq : Tendsto
          (fun N ↦ ‖WithLp.toLp 2 ((2 / ((N + 3 : ℕ) : ℝ)) • e1 N + e2 N)‖ ^ 2) atTop (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hdiv).congr fun N ↦
          (hnum_sq N).symm
      simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp hsq).congr fun N ↦
        Real.sqrt_sq (norm_nonneg _)
    have heq : ∀ N, ‖WithLp.toLp 2 ((1 - (D N).U * (D N).Uᵀ) *ᵥ z N)‖ =
        (‖WithLp.toLp 2 (v N)‖)⁻¹ *
          ‖WithLp.toLp 2 ((2 / ((N + 3 : ℕ) : ℝ)) • e1 N + e2 N)‖ := fun N ↦ by
      rw [show z N = (‖WithLp.toLp 2 (v N)‖)⁻¹ • v N from rfl, Matrix.mulVec_smul, hproj_v N,
        WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hv_pos N))]
    have hlim := (hv_tend.inv₀ (Real.sqrt_pos.2 (by norm_num)).ne').mul hnum_tend
    rw [mul_one, ← one_div] at hlim
    exact hlim.congr fun N ↦ (heq N).symm
  refine ⟨D, W₀, W₁, W, z, fun N ↦ ⟨rfl, hD_svd N⟩, ?_, fun N ↦ ⟨hW₁_norm N, hUtW₁ N⟩,
    fun N ↦ ⟨hW3 N, hmargin N⟩, hz_norm, hres_tend, hproj_tend⟩
  exact (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 3)

/-- **Deterministic non-vanishing `Uᵀ W₁ z` witness**: for `M = N + 3`, `W₀ = M • e₀ e₁ᵀ`, and
symmetric `W₁ = (1 / 2) • (e₂ e₀ᵀ + e₀ e₂ᵀ)`, we have `‖W₁‖ ≤ 1/2 < 1` and
`HasSpectralStabilityMargin W (1/2)`, and unit vectors `z_N` satisfy `(1 - W) z_N → 0`, while
`‖Uᵀ W₁ z_N‖ → 1 / (2 √5) ≠ 0`. -/
theorem line1224_deterministic_perturbation_witness :
    ∃ (D : (N : ℕ) → CompactSVD (N + 3) (N + 3) 1)
      (W₀ W₁ W : (N : ℕ) → Matrix (Fin (N + 3)) (Fin (N + 3)) ℝ)
      (z : (N : ℕ) → Fin (N + 3) → ℝ),
      (∀ N, W N = W₀ N + W₁ N ∧ (D N).IsCompactSVD (W₀ N)) ∧
      Tendsto (fun N ↦ (D N).s 0) atTop atTop ∧
      (∀ N, ‖W₁ N‖ ≤ 1 / 2 ∧ HasSpectralStabilityMargin (W N) (1 / 2)) ∧
      (∀ N, ‖WithLp.toLp 2 (z N)‖ = 1) ∧
      Tendsto (fun N ↦ ‖WithLp.toLp 2 ((1 - W N) *ᵥ z N)‖) atTop (𝓝 0) ∧
      Tendsto (fun N ↦ ‖WithLp.toLp 2 ((D N).Uᵀ *ᵥ (W₁ N *ᵥ z N))‖) atTop
        (𝓝 (1 / (2 * Real.sqrt 5))) := by
  let e0 (N : ℕ) := basisVec (N + 3) ⟨0, by omega⟩
  let e1 (N : ℕ) := basisVec (N + 3) ⟨1, by omega⟩
  let e2 (N : ℕ) := basisVec (N + 3) ⟨2, by omega⟩
  let D : (N : ℕ) → CompactSVD (N + 3) (N + 3) 1 := fun N ↦
    ⟨Matrix.of (fun i _ ↦ e0 N i), fun _ ↦ ((N + 3 : ℕ) : ℝ), Matrix.of (fun j _ ↦ e1 N j)⟩
  let W₀ : (N : ℕ) → Matrix (Fin (N + 3)) (Fin (N + 3)) ℝ :=
    fun N ↦ ((N + 3 : ℕ) : ℝ) • Matrix.vecMulVec (e0 N) (e1 N)
  let W₁ : (N : ℕ) → Matrix (Fin (N + 3)) (Fin (N + 3)) ℝ :=
    fun N ↦ (1 / 2 : ℝ) • (Matrix.vecMulVec (e2 N) (e0 N) + Matrix.vecMulVec (e0 N) (e2 N))
  let W : (N : ℕ) → Matrix (Fin (N + 3)) (Fin (N + 3)) ℝ := fun N ↦ W₀ N + W₁ N
  let v : (N : ℕ) → Fin (N + 3) → ℝ :=
    fun N ↦ (2 : ℝ) • e0 N + ((3 / 2 : ℝ) / ((N + 3 : ℕ) : ℝ)) • e1 N + e2 N
  let z : (N : ℕ) → Fin (N + 3) → ℝ := fun N ↦ (‖WithLp.toLp 2 (v N)‖)⁻¹ • v N
  have hdot (N : ℕ) (a b : Fin 3) :
      basisVec (N + 3) ⟨a.1, by omega⟩ ⬝ᵥ basisVec (N + 3) ⟨b.1, by omega⟩ =
        if a = b then 1 else 0 := by
    rw [basisVec_dot]; split_ifs with h1 h2 h2
    · rfl
    · exact absurd (Fin.ext (by simpa using congrArg Fin.val h1)) h2
    · exact absurd (Fin.ext (by simpa using congrArg Fin.val h2)) h1
    · rfl
  have h00 (N : ℕ) : e0 N ⬝ᵥ e0 N = 1 := hdot N 0 0
  have h01 (N : ℕ) : e0 N ⬝ᵥ e1 N = 0 := hdot N 0 1
  have h10 (N : ℕ) : e1 N ⬝ᵥ e0 N = 0 := hdot N 1 0
  have h11 (N : ℕ) : e1 N ⬝ᵥ e1 N = 1 := hdot N 1 1
  have h02 (N : ℕ) : e0 N ⬝ᵥ e2 N = 0 := hdot N 0 2
  have h20 (N : ℕ) : e2 N ⬝ᵥ e0 N = 0 := hdot N 2 0
  have h12 (N : ℕ) : e1 N ⬝ᵥ e2 N = 0 := hdot N 1 2
  have h21 (N : ℕ) : e2 N ⬝ᵥ e1 N = 0 := hdot N 2 1
  have h22 (N : ℕ) : e2 N ⬝ᵥ e2 N = 1 := hdot N 2 2
  have hD_svd : ∀ N, (D N).IsCompactSVD (W₀ N) := fun N ↦ by
    rw [CompactSVD.isCompactSVD_iff]
    refine ⟨?_, ?_, fun _ ↦ by positivity, ?_⟩
    · ext i j; fin_cases i; fin_cases j
      simpa [D, Matrix.mul_apply, Matrix.transpose_apply, dotProduct] using h00 N
    · ext i j; fin_cases i; fin_cases j
      simpa [D, Matrix.mul_apply, Matrix.transpose_apply, dotProduct] using h11 N
    · ext i j
      rw [CompactSVD.eval_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      simp [D, W₀, Matrix.vecMulVec_apply]; ring
  have hW₁_norm : ∀ N, ‖W₁ N‖ ≤ 1 / 2 := fun N ↦ by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w ↦ ?_
    change ‖WithLp.toLp 2 (W₁ N *ᵥ w.ofLp)‖ ≤ (1 / 2 : ℝ) * ‖w‖
    have hmul : W₁ N *ᵥ w.ofLp =
        (1 / 2 : ℝ) • ((e0 N ⬝ᵥ w.ofLp) • e2 N + (e2 N ⬝ᵥ w.ofLp) • e0 N) := by
      simp [W₁, Matrix.smul_mulVec, Matrix.add_mulVec, vecMulVec_mulVec_eq]
    have hsq : ‖WithLp.toLp 2 (W₁ N *ᵥ w.ofLp)‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖w‖) ^ 2 := by
      rw [hmul, norm_toLp_sq_eq_dot]
      simp only [smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_add, smul_eq_mul,
        h22 N, h20 N, h02 N, h00 N]
      have h0e : (e0 N ⬝ᵥ w.ofLp) = w.ofLp ⟨0, by omega⟩ := by
        simp [e0, dotProduct]
      have h2e : (e2 N ⬝ᵥ w.ofLp) = w.ofLp ⟨2, by omega⟩ := by
        simp [e2, dotProduct]
      rw [h0e, h2e, mul_pow, EuclideanSpace.real_norm_sq_eq]
      have hpair : w.ofLp ⟨0, by omega⟩ ^ 2 + w.ofLp ⟨2, by omega⟩ ^ 2 ≤
          ∑ i : Fin (N + 3), (w i) ^ 2 := by
        have hsub : ({⟨0, by omega⟩, ⟨2, by omega⟩} : Finset (Fin (N + 3))) ⊆ Finset.univ :=
          Finset.subset_univ _
        have hsum := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun i : Fin (N + 3) ↦ (w i) ^ 2) hsub fun _ _ _ ↦ sq_nonneg _
        have hne02 : (⟨0, by omega⟩ : Fin (N + 3)) ≠ ⟨2, by omega⟩ :=
          Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 2)
        rw [Finset.sum_pair hne02] at hsum
        simpa [sq] using hsum
      nlinarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
  have hmargin : ∀ N, HasSpectralStabilityMargin (W N) (1 / 2) := fun N ↦ by
    rw [hasSpectralStabilityMargin_iff]
    refine ⟨by norm_num, fun μ hμ ↦ ?_⟩
    obtain ⟨w, hw, hmw⟩ := (aeval_charpoly_eq_zero_iff_vec (W N) μ).1 hμ
    let i0 : Fin (N + 3) := ⟨0, by omega⟩
    let i1 : Fin (N + 3) := ⟨1, by omega⟩
    let i2 : Fin (N + 3) := ⟨2, by omega⟩
    have he0_eq : e0 N = basisVec (N + 3) i0 := rfl
    have he1_eq : e1 N = basisVec (N + 3) i1 := rfl
    have he2_eq : e2 N = basisVec (N + 3) i2 := rfl
    have h01_ne : i1 ≠ i0 := Fin.ne_of_val_ne (by simp [i1, i0])
    have h12_ne : i1 ≠ i2 := Fin.ne_of_val_ne (by simp [i1, i2])
    have h02_ne : i0 ≠ i2 := Fin.ne_of_val_ne (by simp [i0, i2])
    have hcol_i0 : ∀ r, W N r i0 = if r = i2 then 1 / 2 else 0 := fun r ↦ by
      simp only [W, W₀, W₁, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        smul_eq_mul, he0_eq, he1_eq, he2_eq, basisVec_apply, h01_ne.symm, h02_ne, ↓reduceIte]
      split_ifs <;> ring
    have hcol_i1 : ∀ r, W N r i1 = if r = i0 then ((N + 3 : ℕ) : ℝ) else 0 := fun r ↦ by
      simp only [W, W₀, W₁, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        smul_eq_mul, he0_eq, he1_eq, he2_eq, basisVec_apply, h01_ne, h12_ne, ↓reduceIte]
      split_ifs <;> ring
    have hcol_i2 : ∀ r, W N r i2 = if r = i0 then 1 / 2 else 0 := fun r ↦ by
      simp only [W, W₀, W₁, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        smul_eq_mul, he0_eq, he1_eq, he2_eq, basisVec_apply, h02_ne.symm, h12_ne.symm, ↓reduceIte]
      split_ifs <;> ring
    have hmap (r c : Fin (N + 3)) :
        ((W N).map (algebraMap ℝ ℂ)) r c = ((W N r c : ℝ) : ℂ) := rfl
    have heval (r : Fin (N + 3)) :
        ((W N).map (algebraMap ℝ ℂ) *ᵥ w) r =
          (if r = i0 then (((N + 3 : ℕ) : ℝ) : ℂ) * w i1 + (1 / 2 : ℂ) * w i2 else 0) +
            (if r = i2 then (1 / 2 : ℂ) * w i0 else 0) := by
      simp only [Matrix.mulVec, dotProduct, hmap]
      have hsub_zero : ∀ c : Fin (N + 3), c ≠ i0 → c ≠ i1 → c ≠ i2 → W N r c = 0 := by
        intro c hc0 hc1 hc2
        simp only [W, W₀, W₁, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
          smul_eq_mul, he0_eq, he1_eq, he2_eq, basisVec_apply]
        rw [ite_eq_right hc0, ite_eq_right hc1, ite_eq_right hc2]; ring
      have hsplit : ∑ c : Fin (N + 3), ((W N r c : ℝ) : ℂ) * w c =
          ((W N r i0 : ℝ) : ℂ) * w i0 + ((W N r i1 : ℝ) : ℂ) * w i1 +
          ((W N r i2 : ℝ) : ℂ) * w i2 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨h01_ne, Finset.mem_univ i1⟩)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨h12_ne.symm, Finset.mem_erase.2
          ⟨h02_ne.symm, Finset.mem_univ i2⟩⟩)]
        have htail : ∑ c ∈ ((Finset.univ.erase i0).erase i1).erase i2,
            ((W N r c : ℝ) : ℂ) * w c = 0 := Finset.sum_eq_zero fun c hc ↦ by
          have hc2 := (Finset.mem_erase.1 hc).1
          have hc1 := (Finset.mem_erase.1 (Finset.mem_erase.1 hc).2).1
          have hc0 := (Finset.mem_erase.1 (Finset.mem_erase.1 (Finset.mem_erase.1 hc).2).2).1
          simp [hsub_zero c hc0 hc1 hc2]
        rw [htail]; ring
      rw [hsplit, hcol_i0 r, hcol_i1 r, hcol_i2 r]
      by_cases hr0 : r = i0
      · subst hr0; simp [h02_ne]
      · by_cases hr2 : r = i2
        · subst hr2; simp [h02_ne.symm]
        · simp [hr0, hr2]
    have h0' := congrFun hmw i0
    have h1' := congrFun hmw i1
    have h2' := congrFun hmw i2
    rw [heval i0] at h0'
    rw [heval i1] at h1'
    rw [heval i2] at h2'
    simp only [↓reduceIte, h01_ne, h12_ne, h02_ne, h02_ne.symm, add_zero, zero_add,
      Pi.smul_apply, smul_eq_mul] at h0' h1' h2'
    by_cases hμ0 : μ = 0
    · rw [hμ0]; norm_num
    · have hw1 : w i1 = 0 := (mul_eq_zero.1 h1'.symm).resolve_left hμ0
      rw [hw1, mul_zero, zero_add] at h0'
      have hsq0 : (μ ^ 2 - (1 / 4 : ℂ)) * w i0 = 0 := by
        calc (μ ^ 2 - (1 / 4 : ℂ)) * w i0 = μ * (μ * w i0) - (1 / 4 : ℂ) * w i0 := by ring
          _ = μ * ((1 / 2 : ℂ) * w i2) - (1 / 4 : ℂ) * w i0 := by rw [h0']
          _ = (1 / 2 : ℂ) * (μ * w i2) - (1 / 4 : ℂ) * w i0 := by ring
          _ = (1 / 2 : ℂ) * ((1 / 2 : ℂ) * w i0) - (1 / 4 : ℂ) * w i0 := by rw [← h2']
          _ = 0 := by ring
      have hw0_ne : w i0 ≠ 0 := fun hw0 ↦ by
        rw [hw0, mul_zero] at h2'
        have hw2 : w i2 = 0 := (mul_eq_zero.1 h2'.symm).resolve_left hμ0
        apply hw; ext r
        have hrr := congrFun hmw r
        rw [heval r] at hrr
        by_cases hr0 : r = i0
        · exact hr0 ▸ hw0
        · by_cases hr2 : r = i2
          · exact hr2 ▸ hw2
          · simp only [hr0, hr2, ↓reduceIte, add_zero, Pi.smul_apply, smul_eq_mul] at hrr
            exact (mul_eq_zero.1 hrr.symm).resolve_left hμ0
      have hμsq : μ ^ 2 = (1 / 4 : ℂ) := sub_eq_zero.1 ((mul_eq_zero.1 hsq0).resolve_right hw0_ne)
      have hcases : (μ - (1 / 2 : ℂ)) * (μ + (1 / 2 : ℂ)) = 0 := by
        calc (μ - (1 / 2 : ℂ)) * (μ + (1 / 2 : ℂ)) = μ ^ 2 - (1 / 4 : ℂ) := by ring
          _ = 0 := sub_eq_zero.2 hμsq
      rcases mul_eq_zero.1 hcases with h1 | h2
      · rw [sub_eq_zero.1 h1]; norm_num
      · rw [eq_neg_of_add_eq_zero_left h2]; norm_num
  have hv_sq : ∀ N, ‖WithLp.toLp 2 (v N)‖ ^ 2 = 5 + (9 / 4 : ℝ) / ((N + 3 : ℕ) : ℝ) ^ 2 :=
    fun N ↦ by
      have hN0 : ((N + 3 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [norm_toLp_sq_eq_dot]
      simp only [v, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        h00 N, h01 N, h10 N, h11 N, h02 N, h20 N, h12 N, h21 N, h22 N]
      field_simp [hN0]; ring
  have hv_pos : ∀ N, 0 < ‖WithLp.toLp 2 (v N)‖ := fun N ↦ by
    have hpos : 0 < ‖WithLp.toLp 2 (v N)‖ ^ 2 := by rw [hv_sq]; positivity
    exact norm_pos_iff.2 fun h0 ↦ by rw [h0, norm_zero, zero_pow (by norm_num)] at hpos; linarith
  have hv_tend : Tendsto (fun N ↦ ‖WithLp.toLp 2 (v N)‖) atTop (𝓝 (Real.sqrt 5)) := by
    have hlim : Tendsto (fun N ↦ ‖WithLp.toLp 2 (v N)‖ ^ 2) atTop (𝓝 5) := by
      have hdiv := tendsto_const_div_add_cast_sq (9 / 4 : ℝ) 3
      simpa using ((tendsto_const_nhds (x := (5 : ℝ))).add hdiv).congr fun N ↦ (hv_sq N).symm
    exact (Real.continuous_sqrt.continuousAt.tendsto.comp hlim).congr fun N ↦
      Real.sqrt_sq (norm_nonneg _)
  have hz_norm : ∀ N, ‖WithLp.toLp 2 (z N)‖ = 1 := fun N ↦ by
    rw [show z N = (‖WithLp.toLp 2 (v N)‖)⁻¹ • v N from rfl, WithLp.toLp_smul, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hv_pos N)), inv_mul_cancel₀ (hv_pos N).ne']
  have h1Wv : ∀ N, (1 - W N) *ᵥ v N = ((3 / 2 : ℝ) / ((N + 3 : ℕ) : ℝ)) • e1 N := fun N ↦ by
    have hN0 : ((N + 3 : ℕ) : ℝ) ≠ 0 := by positivity
    have he1v : e1 N ⬝ᵥ v N = (3 / 2 : ℝ) / ((N + 3 : ℕ) : ℝ) := by
      simp [v, dotProduct_add, dotProduct_smul, h10 N, h11 N, h12 N]
    have he0v : e0 N ⬝ᵥ v N = 2 := by
      simp [v, dotProduct_add, dotProduct_smul, h00 N, h01 N, h02 N]
    have he2v : e2 N ⬝ᵥ v N = 1 := by
      simp [v, dotProduct_add, dotProduct_smul, h20 N, h21 N, h22 N]
    have hWv : W N *ᵥ v N = (2 : ℝ) • e0 N + e2 N := by
      simp only [W, W₀, W₁, Matrix.add_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec_eq,
        he1v, he0v, he2v]
      have hcancel : ((N + 3 : ℕ) : ℝ) * ((3 / 2 : ℝ) / ((N + 3 : ℕ) : ℝ)) = 3 / 2 := by
        field_simp [hN0]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (e0 N i) * hcancel
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hWv]
    ext i; simp only [v, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hres_tend : Tendsto (fun N ↦ ‖WithLp.toLp 2 ((1 - W N) *ᵥ z N)‖) atTop (𝓝 0) := by
    have heq : ∀ N, ‖WithLp.toLp 2 ((1 - W N) *ᵥ z N)‖ =
        (‖WithLp.toLp 2 (v N)‖)⁻¹ * ((3 / 2 : ℝ) / ((N + 3 : ℕ) : ℝ)) := fun N ↦ by
      rw [show z N = (‖WithLp.toLp 2 (v N)‖)⁻¹ • v N from rfl, Matrix.mulVec_smul, h1Wv N,
        smul_smul, WithLp.toLp_smul, norm_smul, norm_toLp_basisVec, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
    have h0 : Tendsto (fun N ↦ (‖WithLp.toLp 2 (v N)‖)⁻¹ * ((3 / 2 : ℝ) / ((N + 3 : ℕ) : ℝ)))
        atTop (𝓝 ((Real.sqrt 5)⁻¹ * 0)) :=
      (hv_tend.inv₀ (Real.sqrt_pos.2 (by norm_num)).ne').mul
        (tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 3)))
    rw [mul_zero] at h0
    exact h0.congr fun N ↦ (heq N).symm
  have hUtW₁_tend :
      Tendsto (fun N ↦ ‖WithLp.toLp 2 ((D N).Uᵀ *ᵥ (W₁ N *ᵥ z N))‖) atTop
        (𝓝 (1 / (2 * Real.sqrt 5))) := by
    have hUtW₁v : ∀ N, (D N).Uᵀ *ᵥ (W₁ N *ᵥ v N) = fun _ ↦ 1 / 2 := fun N ↦ by
      have he0v : e0 N ⬝ᵥ v N = 2 := by
        simp [v, dotProduct_add, dotProduct_smul, h00 N, h01 N, h02 N]
      have he2v : e2 N ⬝ᵥ v N = 1 := by
        simp [v, dotProduct_add, dotProduct_smul, h20 N, h21 N, h22 N]
      have hW₁v : W₁ N *ᵥ v N = e2 N + (1 / 2 : ℝ) • e0 N := by
        simp only [W₁, Matrix.smul_mulVec, Matrix.add_mulVec, vecMulVec_mulVec_eq, he0v, he2v]
        ext i; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
      rw [hW₁v]
      ext i; fin_cases i
      have he0w : e0 N ⬝ᵥ (e2 N + (1 / 2 : ℝ) • e0 N) = 1 / 2 := by
        simp [dotProduct_add, dotProduct_smul, h02 N, h00 N]
      simpa [D, Matrix.mulVec, Matrix.transpose_apply, dotProduct] using he0w
    have heq : ∀ N, ‖WithLp.toLp 2 ((D N).Uᵀ *ᵥ (W₁ N *ᵥ z N))‖ =
        (‖WithLp.toLp 2 (v N)‖)⁻¹ * (1 / 2 : ℝ) := fun N ↦ by
      rw [show z N = (‖WithLp.toLp 2 (v N)‖)⁻¹ • v N from rfl, Matrix.mulVec_smul,
        Matrix.mulVec_smul, hUtW₁v N, ← sq_eq_sq₀ (norm_nonneg _) (by positivity),
        EuclideanSpace.real_norm_sq_eq]
      simp [mul_pow]
    have h0 := (hv_tend.inv₀ (Real.sqrt_pos.2 (by norm_num)).ne').mul
      (tendsto_const_nhds (x := (1 / 2 : ℝ)))
    rw [show (Real.sqrt 5)⁻¹ * (1 / 2 : ℝ) = 1 / (2 * Real.sqrt 5) by ring] at h0
    exact h0.congr fun N ↦ (heq N).symm
  refine ⟨D, W₀, W₁, W, z, fun N ↦ ⟨rfl, hD_svd N⟩, ?_, fun N ↦ ⟨hW₁_norm N, hmargin N⟩,
    hz_norm, hres_tend, hUtW₁_tend⟩
  exact (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 3)

end Counterexamples

end Papers.arxiv_2504_13727
