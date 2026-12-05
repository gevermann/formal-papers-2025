module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandra V. Antoniouk, Anatoly N.
   Kochubei, "Non-Archimedean Neumann problem: weak and strong solutions", arXiv:2508.20548 (v1),
   https://arxiv.org/abs/2508.20548v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20548.CompactEmbedding
public import Papers.arxiv_2508_20548.WeakSolutions
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram

import TauCeti.Analysis.Fredholm.Adjoint
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.InnerProductSpace.LaxMilgram

/-!
# Existence and Uniqueness of Weak Solutions for the Non-Archimedean Neumann Problem

Formalization of Section 6 (`\label{sec6}`, Theorem 6.1 `\label{T1}`, `\eqref{6-1}`–`\eqref{6-4}`)
of Alexandra V. Antoniouk and Anatoly N. Kochubei, *Non-Archimedean Neumann problem:
weak and strong solutions* (`arXiv:2508.20548v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_20548.neumannBilinForm`,
  `Papers.arxiv_2508_20548.isCoercive_neumannBilinForm`: continuous symmetric coercive bilinear
  form on $H^\alpha_{B_N(K^n), 0}$ (`\eqref{6-2}` with the exact prefactor $c_{n, \alpha} / 2$).
* `Papers.arxiv_2508_20548.neumannRieszLift`,
  `Papers.arxiv_2508_20548.norm_neumannRieszLift_le`,
  `Papers.arxiv_2508_20548.isWeakNeumannSol_neumannRieszLift`: Lax--Milgram solution operator
  $T_0 : L^2(B_N(K^n)) \to_L H^\alpha_{B_N(K^n), 0}$ (`\eqref{6-3}`).
* `Papers.arxiv_2508_20548.neumannCompactOp`,
  `Papers.arxiv_2508_20548.isCompactOperator_neumannCompactOp`,
  `Papers.arxiv_2508_20548.isSelfAdjoint_neumannCompactOp`,
  `Papers.arxiv_2508_20548.mem_ker_one_sub_neumannCompactOp_iff`: compact self-adjoint operator
  $T : L^2(B_N(K^n)) \to_L L^2(B_N(K^n))$ and characterization of $\ker(I - T)$.
* `Papers.arxiv_2508_20548.isClosed_range_one_sub_neumannCompactOp`,
  `Papers.arxiv_2508_20548.range_one_sub_neumannCompactOp_eq_orthogonal_ker`,
  `Papers.arxiv_2508_20548.mem_range_one_sub_neumannCompactOp_iff`: Fredholm alternative and
  range characterization `\eqref{6-4}` of $\mathrm{Im}(I - T)$.
* `Papers.arxiv_2508_20548.theorem_T1_homogeneous`,
  `Papers.arxiv_2508_20548.theorem_T1_existence_iff`,
  `Papers.arxiv_2508_20548.theorem_T1_uniqueness`,
  `Papers.arxiv_2508_20548.theorem_T1`,
  `Papers.arxiv_2508_20548.theorem_T1_witness`: Theorem 6.1 compatibility
  condition `\eqref{6-1}`, uniqueness up to additive constants, and non-vacuity witness.
* `Papers.arxiv_2508_20548.errata_section6_unscaled_eq62_counterexample`: witness over every
  local field $K$ showing that dropping $c_{n, \alpha} / 2$ in `\eqref{6-2}` breaks
  $D^{\alpha, n}(T_0 h) + T_0 h = h$.

## Source correspondence

* `Neumann_AK-10.tex`:
  - `\eqref{6-2}`–`\eqref{6-3}`: `neumannBilinForm`, `isCoercive_neumannBilinForm`,
    `neumannRieszLift`, `norm_neumannRieszLift_le`, `isWeakNeumannSol_neumannRieszLift`.
  - L546–562, `\eqref{6-4}`: `neumannCompactOp`, `isCompactOperator_neumannCompactOp`,
    `isSymmetric_neumannCompactOp`, `isSelfAdjoint_neumannCompactOp`,
    `mem_ker_one_sub_neumannCompactOp_iff`, `isClosed_range_one_sub_neumannCompactOp`,
    `range_one_sub_neumannCompactOp_eq_orthogonal_ker`, `mem_range_one_sub_neumannCompactOp_iff`.
  - Theorem 6.1 (`\label{T1}`, `\eqref{6-1}`): `theorem_T1_homogeneous`,
    `theorem_T1_existence_iff`, `theorem_T1_uniqueness`, `theorem_T1`, `theorem_T1_witness`.

## Formalization Notes

* In `arXiv:2508.20548v1`, display `\eqref{6-2}` (Section 6, L531) omits the prefactor
  $c_{n, \alpha} / 2$ in front of the Gagliardo energy while lines L555--566 write
  $D^{\alpha, n}(T_0 h) + T_0 h = h$ with the weak-solution prefactor $c_{n, \alpha} / 2$ from
  Section 5 (L470); `errata_section6_unscaled_eq62_counterexample` proves $c_{1, 1} \ne 2$ and
  refutes the unscaled equation over every nonarchimedean local field $K$. On L583,
  $\bar{f} = f - D^{\alpha, n} f$ is a typographical slip for $\bar{f} = f - D^{\alpha, n} \psi$
  (matching L586).
-/

public section

open Filter MeasureTheory Measure Set TauCeti Topology ValuativeRel VladimirovTaibleson
open scoped ENNReal NNReal Pointwise InnerProductSpace

namespace Papers.arxiv_2508_20548

open FractionalSobolevSpace (rep rep_mem coe_mk_ae_eq toL2Ball toL2Ball_apply_ae_eq
  toL2BallCLM toL2BallCLM_apply norm_toL2Ball_le)

/-! ### Coercive Bilinear Form and Lax--Milgram Operator $T_0$ (`\eqref{6-2}`, `\eqref{6-3}`) -/

section LaxMilgramOperator

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-- Coercive continuous symmetric bilinear form on $H^\alpha_{B_N(K^n), 0}$:
$$B(u, v) = \int_{B_N(K^n)} u(x) v(x)\, dx
  + \frac{c_{n, \alpha}}{2}\, \mathcal{E}_{B_N(K^n)}(u, v).$$ -/
noncomputable def neumannBilinForm (n : ℕ) (α : ℝ) (N : ℤ) :
    FractionalSobolevSpace K n α N 0 →L[ℝ] FractionalSobolevSpace K n α N 0 →L[ℝ] ℝ :=
  let c : ℝ := vladimirovConst K n α / 2
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ (1 - c) * ⟪toL2BallCLM u, toL2BallCLM v⟫_ℝ + c * ⟪u, v⟫_ℝ
          map_add' := fun v₁ v₂ ↦ by simp only [map_add, inner_add_right]; ring
          map_smul' := fun r v ↦ by
            simp only [map_smul, real_inner_smul_right, RingHom.id_apply]; ring }
      map_add' := fun u₁ u₂ ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, inner_add_left]
        ring
      map_smul' := fun r u ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
          map_smul, real_inner_smul_left, RingHom.id_apply]
        ring }
    (|1 - c| + |c|)
    (fun u v ↦ by
      have h1 : ‖⟪toL2BallCLM u, toL2BallCLM v⟫_ℝ‖ ≤ ‖u‖ * ‖v‖ := by
        calc ‖⟪toL2BallCLM u, toL2BallCLM v⟫_ℝ‖
          _ ≤ ‖toL2BallCLM u‖ * ‖toL2BallCLM v‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖u‖ * ‖v‖ := by
            have hu : ‖toL2BallCLM u‖ ≤ ‖u‖ := by
              simpa [toL2BallCLM_apply] using norm_toL2Ball_le u
            have hv : ‖toL2BallCLM v‖ ≤ ‖v‖ := by
              simpa [toL2BallCLM_apply] using norm_toL2Ball_le v
            exact mul_le_mul hu hv (norm_nonneg _) (norm_nonneg u)
      have h2 : ‖⟪u, v⟫_ℝ‖ ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
      calc ‖(1 - c) * ⟪toL2BallCLM u, toL2BallCLM v⟫_ℝ + c * ⟪u, v⟫_ℝ‖
        _ ≤ ‖(1 - c) * ⟪toL2BallCLM u, toL2BallCLM v⟫_ℝ‖ + ‖c * ⟪u, v⟫_ℝ‖ := norm_add_le _ _
        _ = |1 - c| * ‖⟪toL2BallCLM u, toL2BallCLM v⟫_ℝ‖ + |c| * ‖⟪u, v⟫_ℝ‖ := by
              simp only [norm_mul, Real.norm_eq_abs]
        _ ≤ |1 - c| * (‖u‖ * ‖v‖) + |c| * (‖u‖ * ‖v‖) :=
              add_le_add (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
                (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
        _ = (|1 - c| + |c|) * ‖u‖ * ‖v‖ := by ring)

variable {K}

private lemma inner_toL2Ball_eq {n : ℕ} {α : ℝ} {N : ℤ} {ρ : (Fin n → K) → ℝ}
    (u v : FractionalSobolevSpace K n α N ρ) :
    ⟪toL2Ball u, toL2Ball v⟫_ℝ =
      ∫ x in localClosedBall K n N, rep u x * rep v x ∂(localVecAddHaar K n) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [toL2Ball_apply_ae_eq u, toL2Ball_apply_ae_eq v] with x hu hv
  simp only [RCLike.inner_apply, conj_trivial]
  rw [hu, hv, mul_comm]

private lemma inner_sobolev_zero_eq {n : ℕ} {α : ℝ} {N : ℤ}
    (u v : FractionalSobolevSpace K n α N 0) :
    ⟪u, v⟫_ℝ =
      (∫ x in localClosedBall K n N, rep u x * rep v x ∂(localVecAddHaar K n)) +
        gagliardoEnergy K n α (localClosedBall K n N) (rep u) (rep v) := by
  rw [FractionalSobolevSpace.inner_def, sobolevInner_def]
  simp only [Pi.zero_apply, abs_zero, zero_mul, integral_zero, add_zero]

/-- Explicit integral evaluation of `neumannBilinForm`. -/
theorem neumannBilinForm_apply {n : ℕ} {α : ℝ} {N : ℤ}
    (u v : FractionalSobolevSpace K n α N 0) :
    neumannBilinForm K n α N u v =
      (∫ x in localClosedBall K n N, rep u x * rep v x ∂(localVecAddHaar K n)) +
        (vladimirovConst K n α / 2) *
          gagliardoEnergy K n α (localClosedBall K n N) (rep u) (rep v) := by
  rw [neumannBilinForm, LinearMap.mkContinuous₂_apply]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, toL2BallCLM_apply, inner_toL2Ball_eq,
    inner_sobolev_zero_eq]
  ring

/-- Symmetry of `neumannBilinForm`. -/
theorem neumannBilinForm_symm {n : ℕ} {α : ℝ} {N : ℤ}
    (u v : FractionalSobolevSpace K n α N 0) :
    neumannBilinForm K n α N u v = neumannBilinForm K n α N v u := by
  have hint : ∫ x in localClosedBall K n N, rep u x * rep v x ∂(localVecAddHaar K n) =
      ∫ x in localClosedBall K n N, rep v x * rep u x ∂(localVecAddHaar K n) :=
    setIntegral_congr_fun (measurableSet_localClosedBall n N) fun _ _ ↦ mul_comm _ _
  rw [neumannBilinForm_apply, neumannBilinForm_apply, hint, gagliardoEnergy_symm]

/-- **Coercivity of `neumannBilinForm`** with coercivity constant
$\min(1, c_{n, \alpha} / 2) > 0$ for $\alpha > 0$. -/
theorem isCoercive_neumannBilinForm {n : ℕ} {α : ℝ} (hα : 0 < α) (N : ℤ) :
    IsCoercive (neumannBilinForm K n α N) := by
  set c : ℝ := vladimirovConst K n α / 2
  set c₀ : ℝ := min 1 c
  have hc_pos : 0 < c := half_pos (vladimirovConst_pos K n hα)
  have hc₀_pos : 0 < c₀ := lt_min zero_lt_one hc_pos
  refine ⟨c₀, hc₀_pos, fun u ↦ ?_⟩
  have hnorm : ‖u‖ ^ 2 =
      (∫ x in localClosedBall K n N, rep u x ^ 2 ∂(localVecAddHaar K n)) +
        gagliardoEnergy K n α (localClosedBall K n N) (rep u) (rep u) := by
    rw [FractionalSobolevSpace.norm_sq_def, sobolevNormSq_def]
    simp only [Pi.zero_apply, abs_zero, zero_mul, integral_zero, add_zero]
  have hB : neumannBilinForm K n α N u u =
      (∫ x in localClosedBall K n N, rep u x ^ 2 ∂(localVecAddHaar K n)) +
        c * gagliardoEnergy K n α (localClosedBall K n N) (rep u) (rep u) := by
    rw [neumannBilinForm_apply]; simp_rw [← sq]; rfl
  have hI_nonneg : 0 ≤ ∫ x in localClosedBall K n N, rep u x ^ 2 ∂(localVecAddHaar K n) :=
    setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
  have hE_nonneg : 0 ≤ gagliardoEnergy K n α (localClosedBall K n N) (rep u) (rep u) :=
    gagliardoEnergy_nonneg n α _ _
  calc c₀ * ‖u‖ * ‖u‖
    _ = c₀ * (‖u‖ ^ 2) := by ring
    _ = c₀ * (∫ x in localClosedBall K n N, rep u x ^ 2 ∂(localVecAddHaar K n)) +
          c₀ * gagliardoEnergy K n α (localClosedBall K n N) (rep u) (rep u) := by
          rw [hnorm, mul_add]
    _ ≤ 1 * (∫ x in localClosedBall K n N, rep u x ^ 2 ∂(localVecAddHaar K n)) +
          c * gagliardoEnergy K n α (localClosedBall K n N) (rep u) (rep u) :=
          add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hI_nonneg)
            (mul_le_mul_of_nonneg_right (min_le_right _ _) hE_nonneg)
    _ = neumannBilinForm K n α N u u := by rw [one_mul, hB]

variable (K)

/-- Lax--Milgram solution operator $T_0 : L^2(B_N(K^n)) \to_L H^\alpha_{B_N(K^n), 0}$ sending $h$
to the unique solution $u \in H^\alpha_{B_N(K^n), 0}$ of
`neumannBilinForm K n α N u φ = ⟪h, toL2BallCLM φ⟫_ℝ`. -/
noncomputable def neumannRieszLift (n : ℕ) {α : ℝ} (hα : 0 < α) (N : ℤ) :
    Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N)) →L[ℝ]
      FractionalSobolevSpace K n α N 0 :=
  (IsCoercive.solutionOfFunctional (isCoercive_neumannBilinForm (K := K) (n := n) hα N)).comp
    (LinearMap.mkContinuous₂
      ({ toFun := fun h ↦
          { toFun := fun φ ↦ ⟪h, toL2BallCLM φ⟫_ℝ
            map_add' := fun φ₁ φ₂ ↦ by simp only [map_add, inner_add_right]
            map_smul' := fun r φ ↦ by
              simp only [map_smul, real_inner_smul_right, RingHom.id_apply, smul_eq_mul] }
         map_add' := fun h₁ h₂ ↦ by
          ext φ
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, inner_add_left]
         map_smul' := fun r h ↦ by
          ext φ
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
            real_inner_smul_left, RingHom.id_apply] } :
        Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N)) →ₗ[ℝ]
          FractionalSobolevSpace K n α N 0 →ₗ[ℝ] ℝ)
      1
      (fun h φ ↦ by
        have hφ : ‖toL2BallCLM φ‖ ≤ ‖φ‖ := by
          simpa [toL2BallCLM_apply] using norm_toL2Ball_le φ
        calc ‖⟪h, toL2BallCLM φ⟫_ℝ‖
          _ ≤ ‖h‖ * ‖toL2BallCLM φ‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖h‖ * ‖φ‖ := mul_le_mul_of_nonneg_left hφ (norm_nonneg h)
          _ = 1 * ‖h‖ * ‖φ‖ := by ring))

variable {K}

/-- Defining variational identity for `neumannRieszLift`:
$B(T_0 h, \varphi) = \langle h, \varphi\rvert_{B_N} \rangle_{L^2(B_N)}$. -/
theorem neumannBilinForm_neumannRieszLift_eq {n : ℕ} {α : ℝ} (hα : 0 < α) (N : ℤ)
    (h : Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N)))
    (φ : FractionalSobolevSpace K n α N 0) :
    neumannBilinForm K n α N (neumannRieszLift K n hα N h) φ =
      ⟪h, toL2BallCLM φ⟫_ℝ := by
  rw [neumannRieszLift, ContinuousLinearMap.comp_apply,
    IsCoercive.apply_solutionOfFunctional_eq]
  simp only [LinearMap.mkContinuous₂_apply, LinearMap.coe_mk, AddHom.coe_mk]

/-- Integral form of the defining variational identity for `neumannRieszLift`. -/
theorem neumannBilinForm_neumannRieszLift_eq_integral {n : ℕ} {α : ℝ} (hα : 0 < α) (N : ℤ)
    (h : Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N)))
    (φ : FractionalSobolevSpace K n α N 0) :
    neumannBilinForm K n α N (neumannRieszLift K n hα N h) φ =
      ∫ x in localClosedBall K n N, h x * rep φ x ∂(localVecAddHaar K n) := by
  rw [neumannBilinForm_neumannRieszLift_eq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [toL2Ball_apply_ae_eq φ] with x hx
  simp only [RCLike.inner_apply, conj_trivial, toL2BallCLM_apply]
  rw [hx, mul_comm]

/-- Uniqueness characterization of `neumannRieszLift`. -/
theorem eq_neumannRieszLift_of_forall_eq {n : ℕ} {α : ℝ} (hα : 0 < α) {N : ℤ}
    {h : Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N))}
    {u : FractionalSobolevSpace K n α N 0}
    (hu : ∀ φ : FractionalSobolevSpace K n α N 0,
      neumannBilinForm K n α N u φ = ⟪h, toL2BallCLM φ⟫_ℝ) :
    u = neumannRieszLift K n hα N h := by
  rw [neumannRieszLift, ContinuousLinearMap.comp_apply]
  exact IsCoercive.eq_solutionOfFunctional (isCoercive_neumannBilinForm (K := K) hα N) fun φ ↦ by
    simpa [LinearMap.mkContinuous₂_apply] using hu φ

/-- **Energy stability estimate (`\eqref{6-3}`):**
$\lVert T_0 h \rVert_{H^\alpha_{B_N, 0}} \le
\max(1, 2 / c_{n, \alpha}) \lVert h \rVert_{L^2(B_N)}$. -/
theorem norm_neumannRieszLift_le {n : ℕ} {α : ℝ} (hα : 0 < α) (N : ℤ)
    (h : Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N))) :
    ‖neumannRieszLift K n hα N h‖ ≤
      (min 1 (vladimirovConst K n α / 2))⁻¹ * ‖h‖ := by
  set c₀ : ℝ := min 1 (vladimirovConst K n α / 2)
  have hc₀_pos : 0 < c₀ := lt_min zero_lt_one (half_pos (vladimirovConst_pos K n hα))
  set u := neumannRieszLift K n hα N h
  have hcoerc : c₀ * ‖u‖ * ‖u‖ ≤ ‖h‖ * ‖u‖ := by
    have h1 : c₀ * ‖u‖ * ‖u‖ ≤ neumannBilinForm K n α N u u := by
      have hnorm : ‖u‖ ^ 2 =
          (∫ x in localClosedBall K n N, rep u x ^ 2 ∂(localVecAddHaar K n)) +
            gagliardoEnergy K n α (localClosedBall K n N) (rep u) (rep u) := by
        rw [FractionalSobolevSpace.norm_sq_def, sobolevNormSq_def]
        simp only [Pi.zero_apply, abs_zero, zero_mul, integral_zero, add_zero]
      have hB : neumannBilinForm K n α N u u =
          (∫ x in localClosedBall K n N, rep u x ^ 2 ∂(localVecAddHaar K n)) +
            (vladimirovConst K n α / 2) *
              gagliardoEnergy K n α (localClosedBall K n N) (rep u) (rep u) := by
        rw [neumannBilinForm_apply]; simp_rw [← sq]
      have hI : 0 ≤ ∫ x in localClosedBall K n N, rep u x ^ 2 ∂(localVecAddHaar K n) :=
        setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      have hE : 0 ≤ gagliardoEnergy K n α (localClosedBall K n N) (rep u) (rep u) :=
        gagliardoEnergy_nonneg n α _ _
      calc c₀ * ‖u‖ * ‖u‖
        _ = c₀ * ‖u‖ ^ 2 := by ring
        _ = c₀ * (∫ x in localClosedBall K n N, rep u x ^ 2 ∂(localVecAddHaar K n)) +
              c₀ * gagliardoEnergy K n α (localClosedBall K n N) (rep u) (rep u) := by
              rw [hnorm, mul_add]
        _ ≤ 1 * (∫ x in localClosedBall K n N, rep u x ^ 2 ∂(localVecAddHaar K n)) +
              (vladimirovConst K n α / 2) *
                gagliardoEnergy K n α (localClosedBall K n N) (rep u) (rep u) :=
              add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hI)
                (mul_le_mul_of_nonneg_right (min_le_right _ _) hE)
        _ = neumannBilinForm K n α N u u := by rw [one_mul, hB]
    have h2 : neumannBilinForm K n α N u u = ⟪h, toL2BallCLM u⟫_ℝ :=
      neumannBilinForm_neumannRieszLift_eq hα N h u
    have h3 : ⟪h, toL2BallCLM u⟫_ℝ ≤ ‖h‖ * ‖u‖ :=
      (real_inner_le_norm h (toL2BallCLM u)).trans
        (mul_le_mul_of_nonneg_left (by simpa [toL2BallCLM_apply] using norm_toL2Ball_le u)
          (norm_nonneg h))
    exact h1.trans (h2 ▸ h3)
  by_cases hu0 : ‖u‖ = 0
  · rw [hu0]; positivity
  · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
    have hmul : c₀ * ‖u‖ ≤ ‖h‖ := by
      have : (c₀ * ‖u‖) * ‖u‖ ≤ ‖h‖ * ‖u‖ := by simpa [mul_assoc] using hcoerc
      exact le_of_mul_le_mul_right this hu_pos
    exact (le_inv_mul_iff₀ hc₀_pos).mpr hmul

private lemma setIntegral_mul_rep_congr_ae {n : ℕ} {s : Set (Fin n → K)}
    (f : (Fin n → K) → ℝ) {v w : (Fin n → K) → ℝ} (hvw : v =ᵐ[localVecAddHaar K n] w) :
    ∫ x in s, f x * v x ∂(localVecAddHaar K n) =
      ∫ x in s, f x * w x ∂(localVecAddHaar K n) :=
  integral_congr_ae ((ae_restrict_of_ae hvw).mono fun _ hx ↦ by dsimp only; rw [hx])

/-- Weak PDE characterization of `neumannRieszLift`: $u = T_0 h$ satisfies
$D^{\alpha, n} u = h - u$ on $B_N(K^n)$ and $\mathcal{N}_\alpha u = 0$ on $B_N(K^n)^c$
in the weak sense. -/
theorem isWeakNeumannSol_neumannRieszLift {n : ℕ} {α : ℝ} (hα : 0 < α) (N : ℤ)
    (h : Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N))) :
    IsWeakNeumannSol K n α N
      ((h : (Fin n → K) → ℝ) - rep (neumannRieszLift K n hα N h)) 0
      (rep (neumannRieszLift K n hα N h)) := by
  set u := neumannRieszLift K n hα N h
  rw [isWeakNeumannSol_iff]
  refine ⟨rep_mem u, fun v hv ↦ ?_⟩
  set φ := FractionalSobolevSpace.mk v hv
  have hvar := neumannBilinForm_neumannRieszLift_eq_integral hα N h φ
  rw [neumannBilinForm_apply] at hvar
  have hae := coe_mk_ae_eq hv
  rw [gagliardoEnergy_congr_ae α (localClosedBall K n N) EventuallyEq.rfl hae,
    setIntegral_mul_rep_congr_ae (rep u) hae,
    setIntegral_mul_rep_congr_ae (h : (Fin n → K) → ℝ) hae] at hvar
  have hint_sub : ∫ x in localClosedBall K n N,
      ((h : (Fin n → K) → ℝ) - rep u) x * v x ∂(localVecAddHaar K n) =
      (∫ x in localClosedBall K n N, (h : (Fin n → K) → ℝ) x * v x ∂(localVecAddHaar K n)) -
        ∫ x in localClosedBall K n N, rep u x * v x ∂(localVecAddHaar K n) := by
    have hsub_eq : (fun x ↦ ((h : (Fin n → K) → ℝ) - rep u) x * v x) =
        fun x ↦ (h : (Fin n → K) → ℝ) x * v x - rep u x * v x := by
      ext x; simp only [Pi.sub_apply]; ring
    rw [hsub_eq]
    exact integral_sub ((Lp.memLp h).integrable_mul hv.memLp_ball)
      ((rep_mem u).memLp_ball.integrable_mul hv.memLp_ball)
  simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero, hint_sub]
  linarith

/-- Any weak solution $u$ of the homogeneous Neumann problem `(f, 0)` with $f \in L^2(B_N)$
coincides with `neumannRieszLift` applied to $f + u\rvert_{B_N}$. -/
theorem eq_neumannRieszLift_of_isWeakNeumannSol {n : ℕ} {α : ℝ} (hα : 0 < α) {N : ℤ}
    {f u : (Fin n → K) → ℝ}
    (hf : MemLp f 2 ((localVecAddHaar K n).restrict (localClosedBall K n N)))
    (hsol : IsWeakNeumannSol K n α N f 0 u) :
    FractionalSobolevSpace.mk u (isWeakNeumannSol_iff.mp hsol).1 =
      neumannRieszLift K n hα N (hf.toLp f +
        toL2BallCLM (FractionalSobolevSpace.mk u (isWeakNeumannSol_iff.mp hsol).1)) := by
  have hu_mem : MemFractionalSobolev K n α N 0 u := (isWeakNeumannSol_iff.mp hsol).1
  set uS := FractionalSobolevSpace.mk u hu_mem
  set w := hf.toLp f + toL2BallCLM uS
  refine eq_neumannRieszLift_of_forall_eq hα fun φ ↦ ?_
  have hweak := (isWeakNeumannSol_iff.mp hsol).2 (rep φ) (rep_mem φ)
  simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero] at hweak
  have hae : u =ᵐ[localVecAddHaar K n] rep uS := (coe_mk_ae_eq hu_mem).symm
  rw [gagliardoEnergy_congr_ae α (localClosedBall K n N) hae EventuallyEq.rfl] at hweak
  have hinner : ⟪w, toL2BallCLM φ⟫_ℝ =
      (∫ x in localClosedBall K n N, f x * rep φ x ∂(localVecAddHaar K n)) +
        ∫ x in localClosedBall K n N, rep uS x * rep φ x ∂(localVecAddHaar K n) := by
    rw [L2.inner_def]
    have hcongr : (fun x ↦ inner ℝ (w x) (toL2BallCLM φ x)) =ᵐ[
        (localVecAddHaar K n).restrict (localClosedBall K n N)]
        fun x ↦ f x * rep φ x + rep uS x * rep φ x := by
      filter_upwards [toL2Ball_apply_ae_eq φ, Lp.coeFn_add (hf.toLp f) (toL2BallCLM uS),
        MemLp.coeFn_toLp hf, toL2Ball_apply_ae_eq uS] with x hφ hadd hf_eq huS
      simp only [RCLike.inner_apply, conj_trivial]
      dsimp only [w]
      simp_rw [toL2BallCLM_apply] at hadd ⊢
      rw [hφ, hadd, Pi.add_apply, hf_eq, huS]; ring
    rw [integral_congr_ae hcongr]
    exact integral_add (hf.integrable_mul (rep_mem φ).memLp_ball)
      ((rep_mem uS).memLp_ball.integrable_mul (rep_mem φ).memLp_ball)
  rw [neumannBilinForm_apply, hweak, hinner]; ring

variable (K)

/-- **Counterexample to the unscaled bilinear equation `\eqref{6-2}`:** over every nonarchimedean
local field $K$, $c_{1, 1} \ne 2$, and for $h_0 = \mathbf{1}_{B_{-1}(K^1)} \in L^2(B_0(K^1))$
the unique solution $v \in H^1_{B_0(K^1), 0}$ of the unscaled variational equation
$\int_{B_0} v \varphi + \mathcal{E}_{B_0}(v, \varphi) = \int_{B_0} h_0 \varphi$ fails the weak
equation $D^{1, 1} v + v = h_0$ on $B_0(K^1)$. -/
theorem errata_section6_unscaled_eq62_counterexample :
    vladimirovConst K 1 1 ≠ 2 ∧
      let h₀ : (Fin 1 → K) → ℝ := (localClosedBall K 1 (-1)).indicator fun _ ↦ (1 : ℝ)
      MemLp h₀ 2 ((localVecAddHaar K 1).restrict (localClosedBall K 1 0)) ∧
        ∃ v : FractionalSobolevSpace K 1 1 0 0,
          (∀ φ : FractionalSobolevSpace K 1 1 0 0,
            (∫ x in localClosedBall K 1 0, rep v x * rep φ x ∂(localVecAddHaar K 1)) +
              gagliardoEnergy K 1 1 (localClosedBall K 1 0) (rep v) (rep φ) =
              ∫ x in localClosedBall K 1 0, h₀ x * rep φ x ∂(localVecAddHaar K 1)) ∧
          ¬ IsWeakNeumannSol K 1 1 0 (h₀ - rep v) 0 (rep v) := by
  have hc_ne : vladimirovConst K 1 1 ≠ 2 := by
    have hq1 : 1 < Nat.card 𝓀[K] := Finite.one_lt_card
    have hq_real : (1 : ℝ) < Nat.card 𝓀[K] := by exact_mod_cast hq1
    have hq0 : (0 : ℝ) < Nat.card 𝓀[K] := zero_lt_one.trans hq_real
    have hqp1_ne : (Nat.card 𝓀[K] : ℝ) + 1 ≠ 0 := by positivity
    have hq_sq_sub : (Nat.card 𝓀[K] : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    have hc_eq : vladimirovConst K 1 1 =
        (Nat.card 𝓀[K] : ℝ) ^ 2 / ((Nat.card 𝓀[K] : ℝ) + 1) := by
      rw [vladimirovConst_def]
      simp only [Nat.cast_one, Real.rpow_one]
      have hpow : (Nat.card 𝓀[K] : ℝ) ^ (-(1 : ℝ) - 1) = ((Nat.card 𝓀[K] : ℝ) ^ 2)⁻¹ := by
        rw [show (-(1 : ℝ) - 1 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hq0.le,
          Real.rpow_natCast]
      rw [hpow]
      have hden : 1 - ((Nat.card 𝓀[K] : ℝ) ^ 2)⁻¹ ≠ 0 := by
        rw [ne_eq, sub_eq_zero, eq_comm, inv_eq_one]
        nlinarith
      field_simp [hq0.ne', hqp1_ne, hq_sq_sub, hden]; ring
    intro hc2
    rw [hc_eq, div_eq_iff hqp1_ne] at hc2
    have hnat : Nat.card 𝓀[K] ^ 2 = 2 * (Nat.card 𝓀[K] + 1) := by exact_mod_cast hc2
    rcases le_or_gt (Nat.card 𝓀[K]) 3 with hle | hgt
    · interval_cases (Nat.card 𝓀[K]) <;> omega
    · have : 2 * (Nat.card 𝓀[K] + 1) < Nat.card 𝓀[K] * Nat.card 𝓀[K] := by nlinarith
      nlinarith
  set B₀ := localClosedBall K 1 0; set B₁ := localClosedBall K 1 (-1)
  set μ := localVecAddHaar K 1
  let h₀ : (Fin 1 → K) → ℝ := B₁.indicator fun _ ↦ (1 : ℝ)
  have hh₀_loc : IsLocallyConstant h₀ := by
    rw [IsLocallyConstant.iff_eventually_eq]; intro x
    by_cases hx : x ∈ B₁
    · exact Eventually.mono ((isOpen_localClosedBall 1 (-1)).mem_nhds hx) fun _ hy ↦ by
        dsimp only [h₀]; rw [Set.indicator_of_mem hy, Set.indicator_of_mem hx]
    · exact Eventually.mono ((isClosed_localClosedBall 1 (-1)).isOpen_compl.mem_nhds hx)
        fun _ hy ↦ by dsimp only [h₀]; rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hx]
  have hh₀_bdd : ∃ C : ℝ, ∀ x : Fin 1 → K, |h₀ x| ≤ C := ⟨1, fun x ↦ by
    dsimp only [h₀]; by_cases hx : x ∈ B₁ <;> simp [hx]⟩
  have hh₀_mem := memFractionalSobolev_zero_of_isLocallyConstant_bounded
    (K := K) zero_lt_one 0 hh₀_loc hh₀_bdd
  have hh₀_L2 : MemLp h₀ 2 (μ.restrict B₀) := hh₀_mem.memLp_ball
  let ℓ : StrongDual ℝ (FractionalSobolevSpace K 1 1 0 0) :=
    LinearMap.mkContinuous
      { toFun := fun φ ↦ ⟪hh₀_L2.toLp h₀, toL2BallCLM φ⟫_ℝ
        map_add' := fun φ₁ φ₂ ↦ by simp only [map_add, inner_add_right]
        map_smul' := fun r φ ↦ by
          simp only [map_smul, real_inner_smul_right, RingHom.id_apply, smul_eq_mul] }
      ‖hh₀_L2.toLp h₀‖
      (fun φ ↦ by
        have hφ : ‖toL2BallCLM φ‖ ≤ ‖φ‖ := by
          simpa [toL2BallCLM_apply] using norm_toL2Ball_le φ
        calc ‖⟪hh₀_L2.toLp h₀, toL2BallCLM φ⟫_ℝ‖
          _ ≤ ‖hh₀_L2.toLp h₀‖ * ‖toL2BallCLM φ‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖hh₀_L2.toLp h₀‖ * ‖φ‖ := mul_le_mul_of_nonneg_left hφ (norm_nonneg _))
  let v : FractionalSobolevSpace K 1 1 0 0 := (InnerProductSpace.toDual ℝ _).symm ℓ
  have hv_eq : ∀ φ : FractionalSobolevSpace K 1 1 0 0,
      (∫ x in B₀, rep v x * rep φ x ∂μ) + gagliardoEnergy K 1 1 B₀ (rep v) (rep φ) =
        ∫ x in B₀, h₀ x * rep φ x ∂μ := by
    intro φ
    have hin : ⟪v, φ⟫_ℝ = ℓ φ := InnerProductSpace.toDual_symm_apply
    rw [inner_sobolev_zero_eq] at hin
    have hℓ : ℓ φ = ∫ x in B₀, h₀ x * rep φ x ∂μ := by
      dsimp only [ℓ, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [toL2Ball_apply_ae_eq φ, MemLp.coeFn_toLp hh₀_L2] with x hx1 hx2
      simp only [RCLike.inner_apply, conj_trivial]
      rw [toL2BallCLM_apply, hx1, hx2, mul_comm]
    exact hin.trans hℓ
  refine ⟨hc_ne, hh₀_L2, v, hv_eq, fun hweak ↦ ?_⟩
  have h1 := hv_eq v
  have h2 := (isWeakNeumannSol_iff.mp hweak).2 (rep v) (rep_mem v)
  simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero] at h2
  have hsub_int : ∫ x in B₀, (h₀ - rep v) x * rep v x ∂μ =
      (∫ x in B₀, h₀ x * rep v x ∂μ) - ∫ x in B₀, rep v x * rep v x ∂μ := by
    have hpt : (fun x ↦ (h₀ - rep v) x * rep v x) = fun x ↦ h₀ x * rep v x - rep v x * rep v x :=
      funext fun _ ↦ by simp only [Pi.sub_apply]; ring
    rw [hpt]
    exact integral_sub (hh₀_L2.integrable_mul (rep_mem v).memLp_ball)
      ((rep_mem v).memLp_ball.integrable_mul (rep_mem v).memLp_ball)
  rw [hsub_int] at h2
  have hE0 : gagliardoEnergy K 1 1 B₀ (rep v) (rep v) = 0 := by
    have hmul : (vladimirovConst K 1 1 / 2 - 1) * gagliardoEnergy K 1 1 B₀ (rep v) (rep v) = 0 :=
      by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (fun h0 ↦ hc_ne (by linarith))
  obtain ⟨c, hc⟩ := prop3_eqOn_const_of_gagliardoEnergy_eq_zero (rep_mem v) hE0
  have hconst_test : ∀ φ : (Fin 1 → K) → ℝ, MemFractionalSobolev K 1 1 0 0 φ →
      ∫ x in B₀, c * φ x ∂μ = ∫ x in B₀, h₀ x * φ x ∂μ := by
    intro φ hφ
    have hEq := hv_eq (FractionalSobolevSpace.mk φ hφ)
    have hae := coe_mk_ae_eq hφ
    rw [gagliardoEnergy_congr_ae 1 B₀ hc EventuallyEq.rfl, gagliardoEnergy_const_left, add_zero,
      setIntegral_mul_rep_congr_ae h₀ hae] at hEq
    have hleft : ∫ x in B₀, rep v x * rep (FractionalSobolevSpace.mk φ hφ) x ∂μ =
        ∫ x in B₀, c * φ x ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hc, ae_restrict_of_ae hae] with x hxc hxφ
      rw [hxc, hxφ]
    exact hleft.symm.trans hEq
  have hB1_sub : B₁ ⊆ B₀ := localClosedBall_monotone 1 (by omega)
  let φ₁ : (Fin 1 → K) → ℝ := B₁.indicator fun _ ↦ (1 : ℝ)
  have ht1 := hconst_test φ₁ hh₀_mem
  have hL1 : ∫ x in B₀, c * φ₁ x ∂μ = c * μ.real B₁ := by
    rw [integral_const_mul, setIntegral_indicator (measurableSet_localClosedBall 1 (-1)),
      Set.inter_eq_right.mpr hB1_sub, setIntegral_const, smul_eq_mul, mul_one, mul_comm]
  have hR1 : ∫ x in B₀, h₀ x * φ₁ x ∂μ = μ.real B₁ := by
    have hpt : (fun x ↦ h₀ x * φ₁ x) = B₁.indicator fun _ ↦ (1 : ℝ) := by
      ext x; by_cases hx : x ∈ B₁ <;> simp [h₀, φ₁, hx]
    rw [hpt, setIntegral_indicator (measurableSet_localClosedBall 1 (-1)),
      Set.inter_eq_right.mpr hB1_sub, setIntegral_const, smul_eq_mul, mul_one]
  have hB1_pos : 0 < μ.real B₁ := by
    rw [measureReal_localVecAddHaar_localClosedBall]
    exact zpow_pos (Nat.cast_pos.mpr Nat.card_pos) _
  have hc1 : c = 1 := mul_right_cancel₀ hB1_pos.ne' (by linarith)
  set S₀ := localSphere K 1 0
  have hS0_sub : S₀ ⊆ B₀ := by
    dsimp only [S₀]; rw [localSphere_eq_diff]; exact Set.sdiff_subset
  have hS0_disj : Disjoint S₀ B₁ := by
    dsimp only [S₀]; rw [localSphere_eq_diff]; exact disjoint_sdiff_self_left
  let φ₂ : (Fin 1 → K) → ℝ := S₀.indicator fun _ ↦ (1 : ℝ)
  have hφ₂_loc : IsLocallyConstant φ₂ := by
    rw [IsLocallyConstant.iff_eventually_eq]; intro x
    by_cases hx : x ∈ S₀
    · exact Eventually.mono ((isOpen_localSphere 1 0).mem_nhds hx) fun _ hy ↦ by
        dsimp only [φ₂]; rw [Set.indicator_of_mem hy, Set.indicator_of_mem hx]
    · have hisC : IsClosed S₀ := (isCompact_localSphere 1 0).isClosed
      exact Eventually.mono (hisC.isOpen_compl.mem_nhds hx) fun _ hy ↦ by
        dsimp only [φ₂]; rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hx]
  have hφ₂_mem := memFractionalSobolev_zero_of_isLocallyConstant_bounded
    (K := K) zero_lt_one 0 hφ₂_loc ⟨1, fun x ↦ by
      dsimp only [φ₂]; by_cases hx : x ∈ S₀ <;> simp [hx]⟩
  have ht2 := hconst_test φ₂ hφ₂_mem
  have hL2 : ∫ x in B₀, c * φ₂ x ∂μ = c * μ.real S₀ := by
    rw [integral_const_mul, setIntegral_indicator (measurableSet_localSphere 1 0),
      Set.inter_eq_right.mpr hS0_sub, setIntegral_const, smul_eq_mul, mul_one, mul_comm]
  have hR2 : ∫ x in B₀, h₀ x * φ₂ x ∂μ = 0 := by
    have h0 : (fun x ↦ h₀ x * φ₂ x) = 0 := by
      ext x
      by_cases hx : x ∈ S₀
      · simp [h₀, φ₂, Set.disjoint_left.mp hS0_disj hx]
      · simp [φ₂, hx]
    rw [h0]; simp
  have hS0_pos : 0 < μ.real S₀ := measureReal_localVecAddHaar_localSphere_pos (by decide) 0
  have hc0 : c = 0 := mul_right_cancel₀ hS0_pos.ne' (by linarith)
  linarith

end LaxMilgramOperator

/-! ### Compact Self-Adjoint Operator $T$ and $\mathrm{Ker}(I - T)$ -/

section CompactSelfAdjointOperator

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-- Restriction of the Lax--Milgram lift to $B_N(K^n)$:
$T = \iota \circ T_0 : L^2(B_N(K^n)) \to_L L^2(B_N(K^n))$. -/
noncomputable def neumannCompactOp (n : ℕ) {α : ℝ} (hα : 0 < α) (N : ℤ) :
    Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N)) →L[ℝ]
      Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N)) :=
  toL2BallCLM.comp (neumannRieszLift K n hα N)

/-- Unfolding equation for `neumannCompactOp`. -/
theorem neumannCompactOp_def (n : ℕ) {α : ℝ} (hα : 0 < α) (N : ℤ) :
    neumannCompactOp K n hα N = toL2BallCLM.comp (neumannRieszLift K n hα N) := by
  rfl

variable {K}

/-- Evaluation lemma for `neumannCompactOp`. -/
@[simp] theorem neumannCompactOp_apply {n : ℕ} {α : ℝ} (hα : 0 < α) (N : ℤ)
    (h : Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N))) :
    neumannCompactOp K n hα N h = toL2BallCLM (neumannRieszLift K n hα N h) := by
  rfl

/-- **Compactness of `neumannCompactOp`:** for $\alpha > 0$, $T = \iota \circ T_0$ is a compact
linear operator on $L^2(B_N(K^n))$. -/
theorem isCompactOperator_neumannCompactOp {n : ℕ} {α : ℝ} (hα : 0 < α) (N : ℤ) :
    IsCompactOperator (neumannCompactOp K n hα N) :=
  (isCompactOperator_toL2BallCLM (K := K) (n := n) (N := N) hα 0).comp_clm
    (neumannRieszLift K n hα N)

/-- Symmetry of `neumannCompactOp` with respect to the $L^2(B_N(K^n))$ inner product. -/
theorem isSymmetric_neumannCompactOp {n : ℕ} {α : ℝ} (hα : 0 < α) (N : ℤ) :
    (neumannCompactOp K n hα N :
      Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N)) →ₗ[ℝ]
        Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N))).IsSymmetric := by
  intro h₁ h₂
  change ⟪neumannCompactOp K n hα N h₁, h₂⟫_ℝ = ⟪h₁, neumannCompactOp K n hα N h₂⟫_ℝ
  rw [neumannCompactOp_apply, neumannCompactOp_apply, real_inner_comm,
    ← neumannBilinForm_neumannRieszLift_eq hα N h₂ (neumannRieszLift K n hα N h₁),
    neumannBilinForm_symm, neumannBilinForm_neumannRieszLift_eq]

/-- Self-adjointness of `neumannCompactOp` on $L^2(B_N(K^n))$. -/
theorem isSelfAdjoint_neumannCompactOp {n : ℕ} {α : ℝ} (hα : 0 < α) (N : ℤ) :
    IsSelfAdjoint (neumannCompactOp K n hα N) :=
  (isSymmetric_neumannCompactOp hα N).isSelfAdjoint

/-- **Kernel of $I - T$:** an element $v \in L^2(B_N(K^n))$ lies in $\ker(I - T)$ if and only if
$v$ is almost everywhere constant on $B_N(K^n)$. -/
theorem mem_ker_one_sub_neumannCompactOp_iff {n : ℕ} {α : ℝ} (hα : 0 < α) (N : ℤ)
    (v : Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N))) :
    v ∈ LinearMap.ker ((1 - neumannCompactOp K n hα N :
      Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N)) →L[ℝ]
        Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N))) :
      Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N)) →ₗ[ℝ]
        Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N))) ↔
      ∃ c : ℝ, (v : (Fin n → K) → ℝ) =ᵐ[
        (localVecAddHaar K n).restrict (localClosedBall K n N)] fun _ ↦ c := by
  rw [LinearMap.mem_ker]
  change (1 - neumannCompactOp K n hα N) v = 0 ↔ _
  rw [sub_apply, one_apply_eq_self, sub_eq_zero]
  refine ⟨fun hv ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · set u := neumannRieszLift K n hα N v
    have hTu : toL2BallCLM u = v := hv.symm
    have hvar := neumannBilinForm_neumannRieszLift_eq hα N v u
    have hinner : ⟪v, toL2BallCLM u⟫_ℝ =
        ∫ x in localClosedBall K n N, rep u x * rep u x ∂(localVecAddHaar K n) := by
      conv_lhs => rw [← hTu]
      rw [toL2BallCLM_apply, inner_toL2Ball_eq]
    rw [neumannBilinForm_apply, hinner] at hvar
    have hE0 : gagliardoEnergy K n α (localClosedBall K n N) (rep u) (rep u) = 0 := by
      have hmul : (vladimirovConst K n α / 2) *
          gagliardoEnergy K n α (localClosedBall K n N) (rep u) (rep u) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left (half_pos (vladimirovConst_pos K n hα)).ne'
    obtain ⟨c, hc_ae⟩ := prop3_eqOn_const_of_gagliardoEnergy_eq_zero (rep_mem u) hE0
    refine ⟨c, ?_⟩
    have hto : (v : (Fin n → K) → ℝ) =ᵐ[
        (localVecAddHaar K n).restrict (localClosedBall K n N)] rep u := by
      rw [← hTu, toL2BallCLM_apply]
      exact toL2Ball_apply_ae_eq u
    filter_upwards [hto, ae_restrict_of_ae hc_ae] with x hx1 hx2
    exact hx1.trans hx2
  · let u : FractionalSobolevSpace K n α N 0 :=
      FractionalSobolevSpace.mk (fun _ ↦ c) (memFractionalSobolev_zero_const α N c)
    have hae_u : rep u =ᵐ[localVecAddHaar K n] fun _ ↦ c := coe_mk_ae_eq _
    have hto : toL2BallCLM u = v := by
      refine Lp.ext ?_
      filter_upwards [toL2Ball_apply_ae_eq u, ae_restrict_of_ae hae_u, hc] with x h1 h2 h3
      rw [toL2BallCLM_apply, h1, h2, h3]
    have hu_lift : u = neumannRieszLift K n hα N v := by
      refine eq_neumannRieszLift_of_forall_eq hα fun φ ↦ ?_
      rw [neumannBilinForm_apply, gagliardoEnergy_congr_ae α _ hae_u EventuallyEq.rfl,
        gagliardoEnergy_const_left, mul_zero, add_zero, ← inner_toL2Ball_eq u φ,
        ← toL2BallCLM_apply, ← toL2BallCLM_apply, hto, real_inner_comm]
    rw [neumannCompactOp_apply, ← hu_lift, hto]

end CompactSelfAdjointOperator

/-! ### Fredholm Alternative and Range Characterization (`\eqref{6-4}`) -/

section FredholmAlternative

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-- Closedness of the range of $I - T$ via compact perturbation
(`TauCeti.Analysis.Fredholm.CompactPerturbation`). -/
theorem isClosed_range_one_sub_neumannCompactOp {n : ℕ} {α : ℝ} (hα : 0 < α) (N : ℤ) :
    IsClosed (LinearMap.range ((1 - neumannCompactOp K n hα N :
      Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N)) →L[ℝ]
        Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N))) :
      Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N)) →ₗ[ℝ]
        Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N))) :
      Set (Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N)))) := by
  let L2B : Type _ := Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N))
  let T : L2B →L[ℝ] L2B := neumannCompactOp K n hα N
  have hST : IsCompactOperator
      ((1 : L2B →L[ℝ] L2B).comp ((1 : L2B →L[ℝ] L2B) - T) - (1 : L2B →L[ℝ] L2B)) := by
    have hcomp :
        (1 : L2B →L[ℝ] L2B).comp ((1 : L2B →L[ℝ] L2B) - T) - (1 : L2B →L[ℝ] L2B) = -T := by
      ext x; simp
    rw [hcomp]
    simpa only [FunLike.coe_neg] using (isCompactOperator_neumannCompactOp hα N).neg
  exact (1 - T).isClosed_range_of_isCompactOperator_comp_sub_one hST

/-- Fredholm range-kernel orthogonality: $\mathrm{Im}(I - T) = \ker(I - T)^\perp$. -/
theorem range_one_sub_neumannCompactOp_eq_orthogonal_ker {n : ℕ} {α : ℝ} (hα : 0 < α) (N : ℤ) :
    LinearMap.range ((1 - neumannCompactOp K n hα N :
      Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N)) →L[ℝ]
        Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N))) :
      Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N)) →ₗ[ℝ]
        Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N))) =
      (LinearMap.ker ((1 - neumannCompactOp K n hα N :
        Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N)) →L[ℝ]
          Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N))) :
        Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N)) →ₗ[ℝ]
          Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N))))ᗮ := by
  let T := neumannCompactOp K n hα N
  have hsa : IsSelfAdjoint (1 - T) :=
    (ContinuousLinearMap.isSelfAdjoint_iff'.mpr ContinuousLinearMap.adjoint_one).sub
      (isSelfAdjoint_neumannCompactOp hα N)
  have hadj := ContinuousLinearMap.range_adjoint_eq_orthogonal_ker_of_isClosed_range (1 - T)
    (isClosed_range_one_sub_neumannCompactOp hα N)
  rwa [hsa.adjoint_eq] at hadj

/-- **Fredholm range characterization (`\eqref{6-4}`):** $f \in L^2(B_N(K^n))$ belongs to
$\mathrm{Im}(I - T)$ if and only if $\int_{B_N(K^n)} f(x)\, dx = 0$. -/
theorem mem_range_one_sub_neumannCompactOp_iff {n : ℕ} {α : ℝ} (hα : 0 < α) (N : ℤ)
    (f : Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N))) :
    f ∈ LinearMap.range ((1 - neumannCompactOp K n hα N :
      Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N)) →L[ℝ]
        Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N))) :
      Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N)) →ₗ[ℝ]
        Lp ℝ 2 ((localVecAddHaar K n).restrict (localClosedBall K n N))) ↔
      ∫ x in localClosedBall K n N, f x ∂(localVecAddHaar K n) = 0 := by
  rw [range_one_sub_neumannCompactOp_eq_orthogonal_ker, Submodule.mem_orthogonal]
  let B := localClosedBall K n N; let μ := localVecAddHaar K n
  have : IsFiniteMeasure (μ.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_localClosedBall n N).measure_lt_top⟩
  refine ⟨fun h ↦ ?_, fun h0 v hv ↦ ?_⟩
  · let oneL2 : Lp ℝ 2 (μ.restrict B) := (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))
    have hone_ker : oneL2 ∈ LinearMap.ker ((1 - neumannCompactOp K n hα N :
        Lp ℝ 2 (μ.restrict B) →L[ℝ] Lp ℝ 2 (μ.restrict B)) :
        Lp ℝ 2 (μ.restrict B) →ₗ[ℝ] Lp ℝ 2 (μ.restrict B)) :=
      (mem_ker_one_sub_neumannCompactOp_iff hα N oneL2).mpr ⟨1, MemLp.coeFn_toLp _⟩
    have hzero := h oneL2 hone_ker
    rw [L2.inner_def] at hzero
    have hcongr : (fun x ↦ inner ℝ (oneL2 x) (f x)) =ᵐ[μ.restrict B] fun x ↦ f x := by
      filter_upwards [MemLp.coeFn_toLp (memLp_const (1 : ℝ))] with x hx
      simp only [RCLike.inner_apply, conj_trivial]; rw [hx, mul_one]
    rwa [integral_congr_ae hcongr] at hzero
  · obtain ⟨c, hc⟩ := (mem_ker_one_sub_neumannCompactOp_iff hα N v).mp hv
    rw [L2.inner_def]
    have hcongr : (fun x ↦ inner ℝ (v x) (f x)) =ᵐ[μ.restrict B] fun x ↦ c * f x := by
      filter_upwards [hc] with x hx
      simp only [RCLike.inner_apply, conj_trivial]; rw [hx, mul_comm]
    rw [integral_congr_ae hcongr, integral_const_mul, h0, mul_zero]

end FredholmAlternative

/-! ### Theorem 6.1: Existence and Uniqueness of Weak Solutions -/

section TheoremT1

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

private lemma isWeakNeumannSol_congr_interior_ae {n : ℕ} {α : ℝ} {N : ℤ}
    {f₁ f₂ g u : (Fin n → K) → ℝ}
    (hf : f₁ =ᵐ[(localVecAddHaar K n).restrict (localClosedBall K n N)] f₂)
    (hsol : IsWeakNeumannSol K n α N f₁ g u) :
    IsWeakNeumannSol K n α N f₂ g u := by
  rw [isWeakNeumannSol_iff] at hsol ⊢
  refine ⟨hsol.1, fun v hv ↦ ?_⟩
  have h1 := hsol.2 v hv
  have hcongr : ∫ x in localClosedBall K n N, f₁ x * v x ∂(localVecAddHaar K n) =
      ∫ x in localClosedBall K n N, f₂ x * v x ∂(localVecAddHaar K n) :=
    integral_congr_ae (hf.mono fun _ hx ↦ by dsimp only; rw [hx])
  rwa [hcongr] at h1

/-- **Theorem 6.1, homogeneous case ($g = 0$):** for $\alpha > 0$ and
$f \in L^2(B_N(K^n))$, the homogeneous Neumann problem has a weak solution iff
$\int_{B_N(K^n)} f(x)\, dx = 0$, and any two weak solutions differ a.e. on $K^n$ by a constant. -/
theorem theorem_T1_homogeneous {n : ℕ} {α : ℝ} (hα : 0 < α) {N : ℤ}
    {f : (Fin n → K) → ℝ}
    (hf : MemLp f 2 ((localVecAddHaar K n).restrict (localClosedBall K n N))) :
    ((∃ u : (Fin n → K) → ℝ, IsWeakNeumannSol K n α N f 0 u) ↔
      ∫ x in localClosedBall K n N, f x ∂(localVecAddHaar K n) = 0) ∧
      (∀ u₁ u₂ : (Fin n → K) → ℝ,
        IsWeakNeumannSol K n α N f 0 u₁ → IsWeakNeumannSol K n α N f 0 u₂ →
        ∃ c : ℝ, u₁ - u₂ =ᵐ[localVecAddHaar K n] fun _ ↦ c) := by
  let B := localClosedBall K n N; let μ := localVecAddHaar K n
  have hex : (∃ u : (Fin n → K) → ℝ, IsWeakNeumannSol K n α N f 0 u) ↔
      ∫ x in B, f x ∂μ = 0 := by
    refine ⟨fun ⟨u, hsol⟩ ↦ ?_, fun h0 ↦ ?_⟩
    · set uS := FractionalSobolevSpace.mk u (isWeakNeumannSol_iff.mp hsol).1
      set w := hf.toLp f + toL2BallCLM uS
      have hlift := eq_neumannRieszLift_of_isWeakNeumannSol hα hf hsol
      have himg : (1 - neumannCompactOp K n hα N) w = hf.toLp f := by
        rw [sub_apply, one_apply_eq_self, neumannCompactOp_apply, ← hlift]
        dsimp only [w]
        abel
      have hmem : hf.toLp f ∈ LinearMap.range ((1 - neumannCompactOp K n hα N :
          Lp ℝ 2 (μ.restrict B) →L[ℝ] Lp ℝ 2 (μ.restrict B)) :
          Lp ℝ 2 (μ.restrict B) →ₗ[ℝ] Lp ℝ 2 (μ.restrict B)) := ⟨w, himg⟩
      have hint0 := (mem_range_one_sub_neumannCompactOp_iff hα N (hf.toLp f)).mp hmem
      rwa [integral_congr_ae (MemLp.coeFn_toLp hf)] at hint0
    · have hint0 : ∫ x in B, (hf.toLp f : (Fin n → K) → ℝ) x ∂μ = 0 := by
        rwa [integral_congr_ae (MemLp.coeFn_toLp hf)]
      obtain ⟨w, hw⟩ := (mem_range_one_sub_neumannCompactOp_iff hα N (hf.toLp f)).mpr hint0
      change (1 - neumannCompactOp K n hα N) w = hf.toLp f at hw
      rw [sub_apply, one_apply_eq_self, neumannCompactOp_apply] at hw
      set uS := neumannRieszLift K n hα N w
      refine ⟨rep uS, isWeakNeumannSol_congr_interior_ae ?_
        (isWeakNeumannSol_neumannRieszLift hα N w)⟩
      filter_upwards [Lp.coeFn_sub w (toL2BallCLM uS),
        toL2Ball_apply_ae_eq uS, MemLp.coeFn_toLp hf] with x hsub hto hfx
      rw [Pi.sub_apply]
      calc (w : (Fin n → K) → ℝ) x - rep uS x
        _ = (w : (Fin n → K) → ℝ) x - (toL2BallCLM uS : (Fin n → K) → ℝ) x := by
              rw [toL2BallCLM_apply, hto]
        _ = (w - toL2BallCLM uS : Lp ℝ 2 (μ.restrict B)) x := by rw [hsub]; rfl
        _ = (hf.toLp f : (Fin n → K) → ℝ) x := by rw [hw]
        _ = f x := hfx
  exact ⟨hex, fun _ _ h₁ h₂ ↦ sub_const_ae_of_isWeakNeumannSol_mem hα
    (isWeakNeumannSol_iff.mp h₁).1 (isWeakNeumannSol_iff.mp h₂).1 h₁ h₂⟩

private lemma isWeakNeumannSol_iff_sub_locallyConstant {n : ℕ} {α : ℝ} (hα : 0 < α) {N : ℤ}
    {f g ψ u : (Fin n → K) → ℝ}
    (hf : MemLp f 2 ((localVecAddHaar K n).restrict (localClosedBall K n N)))
    (hψ : IsLocallyConstant ψ) (hψ_bdd : ∃ C : ℝ, ∀ x : Fin n → K, |ψ x| ≤ C)
    (hg_eq : EqOn (neumannNormalOp K n α (localClosedBall K n N) ψ) g
      (localClosedBall K n N)ᶜ) :
    IsWeakNeumannSol K n α N f g u ↔
      IsWeakNeumannSol K n α N (f - vladimirovOp K n α ψ) 0 (u - ψ) := by
  let B := localClosedBall K n N; let μ := localVecAddHaar K n
  have hψ_mem := memFractionalSobolev_zero_of_isLocallyConstant_bounded (K := K) hα N hψ hψ_bdd
  have hiff := (integrableOn_and_memFractionalSobolev_iff_of_eqOn_neumannNormalOp
    hα hψ hψ_bdd hg_eq.symm).2
  have hbridge : ∀ v : (Fin n → K) → ℝ, MemFractionalSobolev K n α N 0 v →
      (vladimirovConst K n α / 2) * gagliardoEnergy K n α B ψ v =
        (∫ x in B, v x * vladimirovOp K n α ψ x ∂μ) + ∫ y in Bᶜ, g y * v y ∂μ ∧
      ∫ x in B, (f - vladimirovOp K n α ψ) x * v x ∂μ =
        (∫ x in B, f x * v x ∂μ) - ∫ x in B, v x * vladimirovOp K n α ψ x ∂μ := by
    intro v hv
    have hgreen := section4_green_identity_memFractionalSobolev hα hψ hψ_bdd hv
    have hg_compl : ∫ y in Bᶜ, v y * neumannNormalOp K n α B ψ y ∂μ =
        ∫ y in Bᶜ, g y * v y ∂μ :=
      setIntegral_congr_fun (measurableSet_localClosedBall n N).compl fun y hy ↦ by
        rw [hg_eq hy, mul_comm]
    have hsub_int : ∫ x in B, (f - vladimirovOp K n α ψ) x * v x ∂μ =
        (∫ x in B, f x * v x ∂μ) - ∫ x in B, v x * vladimirovOp K n α ψ x ∂μ := by
      have hpt : (fun x ↦ (f - vladimirovOp K n α ψ) x * v x) =
          fun x ↦ f x * v x - v x * vladimirovOp K n α ψ x := by
        ext x; simp only [Pi.sub_apply]; ring
      have hvD_int : IntegrableOn (fun x ↦ v x * vladimirovOp K n α ψ x) B μ :=
        integrableOn_mul_vladimirovOp_ball hα hψ hψ_bdd hv
      rw [hpt]
      exact integral_sub (hf.integrable_mul hv.memLp_ball) hvD_int
    exact ⟨by rw [hgreen, hg_compl], hsub_int⟩
  rw [isWeakNeumannSol_iff, isWeakNeumannSol_iff]
  refine ⟨fun ⟨hu, hvar⟩ ↦ ⟨hu.sub hψ_mem, fun v hv ↦ ?_⟩, fun ⟨huψ, hvar⟩ ↦ ⟨?_, fun v hvg ↦ ?_⟩⟩
  · obtain ⟨hgreen, hsub_int⟩ := hbridge v hv
    have hvar' := hvar v ((hiff v).mpr hv)
    rw [gagliardoEnergy_sub_left hu hψ_mem hv, mul_sub]
    simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero]
    rw [hsub_int]; linarith
  · have hu' : MemFractionalSobolev K n α N 0 ((u - ψ) + ψ) := huψ.add hψ_mem
    simpa [sub_add_cancel] using hu'
  · have hv0 : MemFractionalSobolev K n α N 0 v := (hiff v).mp hvg
    have hu : MemFractionalSobolev K n α N 0 u := by
      simpa [sub_add_cancel] using huψ.add hψ_mem
    obtain ⟨hgreen, hsub_int⟩ := hbridge v hv0
    have hvar' := hvar v hv0
    rw [gagliardoEnergy_sub_left hu hψ_mem hv0, mul_sub] at hvar'
    simp only [Pi.zero_apply, zero_mul, integral_zero, add_zero] at hvar'
    rw [hsub_int] at hvar'; linarith

/-- **Theorem 6.1, existence equivalence (`\eqref{6-1}`):**
given $\alpha > 0$, $f \in L^2(B_N(K^n))$, and a bounded locally constant function $\psi$ with
$\mathcal{N}_\alpha \psi = g$ on $B_N(K^n)^c$ (which automatically implies
$g \in L^1(B_N(K^n)^c)$ by `integrableOn_and_memFractionalSobolev_iff_of_eqOn_neumannNormalOp`),
the Neumann problem has a weak solution iff
$\int_{B_N(K^n)} f(x)\, dx = -\int_{B_N(K^n)^c} g(y)\, dy$. -/
theorem theorem_T1_existence_iff {n : ℕ} {α : ℝ} (hα : 0 < α) {N : ℤ}
    {f g ψ : (Fin n → K) → ℝ}
    (hf : MemLp f 2 ((localVecAddHaar K n).restrict (localClosedBall K n N)))
    (hψ : IsLocallyConstant ψ) (hψ_bdd : ∃ C : ℝ, ∀ x : Fin n → K, |ψ x| ≤ C)
    (hg_eq : EqOn (neumannNormalOp K n α (localClosedBall K n N) ψ) g
      (localClosedBall K n N)ᶜ) :
    (∃ u : (Fin n → K) → ℝ, IsWeakNeumannSol K n α N f g u) ↔
      ∫ x in localClosedBall K n N, f x ∂(localVecAddHaar K n) =
        -∫ y in (localClosedBall K n N)ᶜ, g y ∂(localVecAddHaar K n) := by
  let B := localClosedBall K n N; let μ := localVecAddHaar K n
  let fBar : (Fin n → K) → ℝ := f - vladimirovOp K n α ψ
  have hfBar : MemLp fBar 2 (μ.restrict B) :=
    hf.sub (memLp_vladimirovOp_ball_of_isLocallyConstant_bounded hα N hψ hψ_bdd)
  have heq_sol : (∃ u : (Fin n → K) → ℝ, IsWeakNeumannSol K n α N f g u) ↔
      ∃ uBar : (Fin n → K) → ℝ, IsWeakNeumannSol K n α N fBar 0 uBar := by
    refine ⟨fun ⟨u, hu⟩ ↦ ⟨u - ψ,
        (isWeakNeumannSol_iff_sub_locallyConstant hα hf hψ hψ_bdd hg_eq).mp hu⟩,
      fun ⟨uBar, huBar⟩ ↦ ⟨uBar + ψ,
        (isWeakNeumannSol_iff_sub_locallyConstant hα hf hψ hψ_bdd hg_eq).mpr
          (by rw [add_sub_cancel_right]; exact huBar)⟩⟩
  rw [heq_sol, (theorem_T1_homogeneous hα hfBar).1]
  have : IsFiniteMeasure (μ.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_localClosedBall n N).measure_lt_top⟩
  have hf_int : IntegrableOn f B μ := hf.integrable one_le_two
  have hDψ_int : IntegrableOn (vladimirovOp K n α ψ) B μ :=
    integrableOn_vladimirovOp_ball_of_isLocallyConstant_bounded hα N hψ hψ_bdd
  have hsub : ∫ x in B, fBar x ∂μ =
      (∫ x in B, f x ∂μ) - ∫ x in B, vladimirovOp K n α ψ x ∂μ := by
    change ∫ x in B, f x - vladimirovOp K n α ψ x ∂μ = _
    exact integral_sub hf_int hDψ_int
  have hdiv := section4_divergence_identity hα N hψ hψ_bdd
  have hg_compl : ∫ y in Bᶜ, neumannNormalOp K n α B ψ y ∂μ = ∫ y in Bᶜ, g y ∂μ :=
    setIntegral_congr_fun (measurableSet_localClosedBall n N).compl hg_eq
  rw [hsub, hdiv, hg_compl]
  constructor <;> intro h <;> linarith

/-- **Theorem 6.1, uniqueness up to an additive constant:**
if $\alpha > 0$ and $g = \mathcal{N}_\alpha \psi$ on $B_N(K^n)^c$ for a bounded locally constant
$\psi$, any two weak solutions of `(f, g)` differ $\mu_{K^n}$-a.e. by a constant. -/
theorem theorem_T1_uniqueness {n : ℕ} {α : ℝ} (hα : 0 < α) {N : ℤ}
    {f g ψ u₁ u₂ : (Fin n → K) → ℝ}
    (hψ : IsLocallyConstant ψ) (hψ_bdd : ∃ C : ℝ, ∀ x : Fin n → K, |ψ x| ≤ C)
    (hg_eq : EqOn (neumannNormalOp K n α (localClosedBall K n N) ψ) g
      (localClosedBall K n N)ᶜ)
    (h₁ : IsWeakNeumannSol K n α N f g u₁) (h₂ : IsWeakNeumannSol K n α N f g u₂) :
    ∃ c : ℝ, u₁ - u₂ =ᵐ[localVecAddHaar K n] fun _ ↦ c := by
  have hiff := (integrableOn_and_memFractionalSobolev_iff_of_eqOn_neumannNormalOp
    hα hψ hψ_bdd hg_eq.symm).2
  exact sub_const_ae_of_isWeakNeumannSol_mem hα
    ((hiff u₁).mpr (isWeakNeumannSol_iff.mp h₁).1)
    ((hiff u₂).mpr (isWeakNeumannSol_iff.mp h₂).1) h₁ h₂

/-- **Theorem 6.1, existence and uniqueness of weak solutions:**
under $f \in L^2(B_N(K^n))$ and $g = \mathcal{N}_\alpha \psi$ on $B_N(K^n)^c$ for some bounded
locally constant $\psi$ (automatically implying $g \in L^1(B_N(K^n)^c)$), a weak solution exists
iff `\eqref{6-1}` holds, and it is unique up to an additive constant. -/
theorem theorem_T1 {n : ℕ} {α : ℝ} (hα : 0 < α) {N : ℤ}
    {f g ψ : (Fin n → K) → ℝ}
    (hf : MemLp f 2 ((localVecAddHaar K n).restrict (localClosedBall K n N)))
    (hψ : IsLocallyConstant ψ) (hψ_bdd : ∃ C : ℝ, ∀ x : Fin n → K, |ψ x| ≤ C)
    (hg_eq : EqOn (neumannNormalOp K n α (localClosedBall K n N) ψ) g
      (localClosedBall K n N)ᶜ) :
    ((∃ u : (Fin n → K) → ℝ, IsWeakNeumannSol K n α N f g u) ↔
      ∫ x in localClosedBall K n N, f x ∂(localVecAddHaar K n) =
        -∫ y in (localClosedBall K n N)ᶜ, g y ∂(localVecAddHaar K n)) ∧
      (∀ u₁ u₂ : (Fin n → K) → ℝ,
        IsWeakNeumannSol K n α N f g u₁ → IsWeakNeumannSol K n α N f g u₂ →
        ∃ c : ℝ, u₁ - u₂ =ᵐ[localVecAddHaar K n] fun _ ↦ c) :=
  ⟨theorem_T1_existence_iff hα hf hψ hψ_bdd hg_eq,
    fun _ _ h₁ h₂ ↦ theorem_T1_uniqueness hα hψ hψ_bdd hg_eq h₁ h₂⟩

variable (K)

/-- **Non-vacuity and non-triviality witness for Theorem 6.1:** over every nonarchimedean local
field $K$, with $n = 1$, $N = 0$, $\alpha = 1$, $\psi = \mathbf{1}_{B_0(K^1)}$,
$g = \mathcal{N}_1 \psi$, and $f = D^{1, 1} \psi$, all hypotheses of `theorem_T1` hold jointly,
$\int_{B_0} f = -\int_{B_0^c} g \ne 0$, and there exists a non-constant weak solution. -/
theorem theorem_T1_witness :
    let ψ : (Fin 1 → K) → ℝ := (localClosedBall K 1 0).indicator fun _ ↦ (1 : ℝ)
    let g : (Fin 1 → K) → ℝ := neumannNormalOp K 1 1 (localClosedBall K 1 0) ψ
    let f : (Fin 1 → K) → ℝ := vladimirovOp K 1 1 ψ
    MemLp f 2 ((localVecAddHaar K 1).restrict (localClosedBall K 1 0)) ∧
      IntegrableOn g (localClosedBall K 1 0)ᶜ (localVecAddHaar K 1) ∧
      IsLocallyConstant ψ ∧ (∃ C : ℝ, ∀ x : Fin 1 → K, |ψ x| ≤ C) ∧
      EqOn (neumannNormalOp K 1 1 (localClosedBall K 1 0) ψ) g
        (localClosedBall K 1 0)ᶜ ∧
      ∫ x in localClosedBall K 1 0, f x ∂(localVecAddHaar K 1) =
        -∫ y in (localClosedBall K 1 0)ᶜ, g y ∂(localVecAddHaar K 1) ∧
      ∫ x in localClosedBall K 1 0, f x ∂(localVecAddHaar K 1) ≠ 0 ∧
      ∃ u : (Fin 1 → K) → ℝ,
        IsWeakNeumannSol K 1 1 0 f g u ∧
          ¬ ∃ c : ℝ, u =ᵐ[localVecAddHaar K 1] fun _ ↦ c := by
  intro ψ g f
  set B₀ := localClosedBall K 1 0; set μ := localVecAddHaar K 1
  have hψ_loc : IsLocallyConstant ψ := by
    rw [IsLocallyConstant.iff_eventually_eq]; intro x
    by_cases hx : x ∈ B₀
    · exact Eventually.mono ((isOpen_localClosedBall 1 0).mem_nhds hx) fun _ hy ↦ by
        dsimp only [ψ]; rw [Set.indicator_of_mem hy, Set.indicator_of_mem hx]
    · exact Eventually.mono ((isClosed_localClosedBall 1 0).isOpen_compl.mem_nhds hx)
        fun _ hy ↦ by dsimp only [ψ]; rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hx]
  have hψ_bdd : ∃ C : ℝ, ∀ x : Fin 1 → K, |ψ x| ≤ C := ⟨1, fun x ↦ by
    dsimp only [ψ]; by_cases hx : x ∈ B₀ <;> simp [B₀, hx]⟩
  have hf_L2 : MemLp f 2 (μ.restrict B₀) :=
    memLp_vladimirovOp_ball_of_isLocallyConstant_bounded zero_lt_one 0 hψ_loc hψ_bdd
  have hg_L1 : IntegrableOn g B₀ᶜ μ :=
    (integrableOn_and_memFractionalSobolev_iff_of_eqOn_neumannNormalOp
      (K := K) zero_lt_one hψ_loc hψ_bdd (fun _ _ ↦ rfl)).1
  have hcompat : ∫ x in B₀, f x ∂μ = -∫ y in B₀ᶜ, g y ∂μ :=
    section4_divergence_identity zero_lt_one 0 hψ_loc hψ_bdd
  have hf_ne : ∫ x in B₀, f x ∂μ ≠ 0 := by
    let C₀ : ℝ := (1 - (Nat.card 𝓀[K] : ℝ) ^ (-(1 : ℕ) : ℤ)) /
      (1 - (Nat.card 𝓀[K] : ℝ) ^ (-(1 : ℝ) - ((1 : ℕ) : ℝ))) *
      (Nat.card 𝓀[K] : ℝ) ^ (-((0 : ℤ) : ℝ) * 1)
    have heq : EqOn f (fun _ ↦ C₀) B₀ := fun x hx ↦
      vladimirovOp_indicator_localClosedBall_of_mem zero_lt_one hx
    have hval : ∫ x in B₀, f x ∂μ = C₀ := by
      rw [setIntegral_congr_fun (measurableSet_localClosedBall 1 0) heq, setIntegral_const,
        measureReal_localVecAddHaar_localClosedBall, smul_eq_mul]
      simp [C₀]
    have hq1 : (1 : ℝ) < Nat.card 𝓀[K] := by
      exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
    have hC₀_pos : 0 < C₀ := by
      dsimp only [C₀]
      exact mul_pos
        (div_pos (sub_pos.mpr (zpow_lt_one_of_neg₀ hq1 (by omega)))
          (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hq1 (by norm_num))))
        (Real.rpow_pos_of_pos (zero_lt_one.trans hq1) _)
    rw [hval]; exact hC₀_pos.ne'
  have hsol : IsWeakNeumannSol K 1 1 0 f g ψ :=
    IsWeakNeumannSol.of_isStrongNeumannSol zero_lt_one hψ_loc hψ_bdd
      (isStrongNeumannSol_iff.mpr ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩)
  have hnonconst : ¬ ∃ c : ℝ, ψ =ᵐ[μ] fun _ ↦ c := by
    rintro ⟨c, hc⟩
    have hB_ne : μ.restrict B₀ ≠ 0 := fun h0 ↦ by
      have hreal : μ.real B₀ = 0 := by
        simpa [measureReal_def, Measure.restrict_apply_univ] using
          congrArg (fun ν : Measure (Fin 1 → K) ↦ ν.real univ) h0
      rw [measureReal_localVecAddHaar_localClosedBall] at hreal
      exact (zpow_pos (Nat.cast_pos.mpr Nat.card_pos) ((1 : ℤ) * 0)).ne' hreal
    have : NeBot (ae (μ.restrict B₀)) := ae_neBot.mpr hB_ne
    obtain ⟨x, hxB, hxc⟩ := ((ae_restrict_mem (measurableSet_localClosedBall 1 0)).and
      (ae_restrict_of_ae hc)).exists
    have hc1 : c = 1 := by
      dsimp only [ψ] at hxc; rw [Set.indicator_of_mem hxB] at hxc; exact hxc.symm
    have hS_ne : μ.restrict (localSphere K 1 1) ≠ 0 := fun h0s ↦ by
      have hreal : μ.real (localSphere K 1 1) = 0 := by
        simpa [measureReal_def, Measure.restrict_apply_univ] using
          congrArg (fun ν : Measure (Fin 1 → K) ↦ ν.real univ) h0s
      exact (measureReal_localVecAddHaar_localSphere_pos (K := K) (by decide) 1).ne' hreal
    have : NeBot (ae (μ.restrict (localSphere K 1 1))) := ae_neBot.mpr hS_ne
    obtain ⟨y, hyS, hyc⟩ := ((ae_restrict_mem (measurableSet_localSphere 1 1)).and
      (ae_restrict_of_ae hc)).exists
    have hyB : y ∉ B₀ := by
      rw [mem_localClosedBall_iff, mem_localSphere_iff.mp hyS]; push Not
      simpa using zpow_lt_zpow_right₀
        ((Nat.one_lt_cast (α := ℝ)).mpr (Finite.one_lt_card : 1 < Nat.card 𝓀[K]))
        (show (0 : ℤ) < 1 by omega)
    have hc0 : c = 0 := by
      dsimp only [ψ] at hyc; rw [Set.indicator_of_notMem hyB] at hyc; exact hyc.symm
    linarith
  exact ⟨hf_L2, hg_L1, hψ_loc, hψ_bdd, fun _ _ ↦ rfl, hcompat, hf_ne, ψ, hsol, hnonconst⟩

end TheoremT1

end Papers.arxiv_2508_20548
