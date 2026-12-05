module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Elamvazhuthi, "Quantitative Flow
   Approximation Properties of Narrow Neural ODEs", arXiv:2503.04068,
   https://arxiv.org/abs/2503.04068. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.OperatorNormSchur
public import PaperLib.Analysis.ODE.Caratheodory
public import Mathlib.Analysis.Normed.Lp.Matrix
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.Floor

/-!
# Neural ODE Definitions, L1 Norms, and Vector Field Bounds

This module formalizes the foundational state space, matrix operator norms, scalar and vector
activation maps, narrow and wide neural ODE vector fields, the oscillatory switching field, and
the sharp linear growth and uniform Lipschitz bounds.

## Main declarations

- **State space and induced $\ell^1$ operator norm**: `L1Vec`, `toL1CLM`, `toL1CLM_def`,
  `toL1CLM_apply`, `norm_toL1CLM_mul_le`, `norm_toL1CLM_eq`.
- **Coordinatewise activation and scalar activations**: `vecAct`, `vecAct_def`, `vecAct_apply`,
  `continuous_vecAct`, `lipschitzWith_vecAct`, `relu`, `relu_def`, `lipschitzWith_relu`,
  `lipschitzWith_sigmoid`.
- **Narrow, wide, and switching neural ODE vector fields**: `narrowField`, `narrowField_def`,
  `wideField`, `wideField_def`, `switchIndex`, `switchingWeightsA`, `switchingWeightsW`,
  `switchingWeightsb`, `switchingField`, `switchingField_eq_smul`, `switchingField_periodic`,
  `measurable_switchingField_time`, `integral_switchingField_period`.
- **Linear growth and uniform Lipschitz bounds**: `wideGrowthConst`, `wideLipConst`,
  `wideGrowthConst_nonneg`, `wideLipConst_nonneg`, `norm_wideField_le`, `norm_switchingField_le`,
  `lipschitzWith_wideField`, `lipschitzWith_switchingField`,
  `isCaratheodoryLipschitzOn_switchingField`.

## Source correspondence

- `main.tex`:
  - Eqs. (1)–(3): `L1Vec`,
    `vecAct`, `narrowField`, `wideField`.
  - Assumption 1 and examples: `lipschitzWith_relu`,
    `lipschitzWith_sigmoid`.
  - Eq. (6): `switchIndex`, `switchingWeightsA`, `switchingWeightsW`,
    `switchingWeightsb`, `switchingField`, `switchingField_eq_smul`, `switchingField_periodic`,
    `integral_switchingField_period`.
  - Proposition 3: `wideGrowthConst`, `wideLipConst`, `norm_wideField_le`,
    `norm_switchingField_le`, `lipschitzWith_wideField`, `lipschitzWith_switchingField`,
    `isCaratheodoryLipschitzOn_switchingField`.

## Formalization Notes

The paper's stated bounds in Proposition 3 Eqs. (10)–(11) write `‖A_i‖₂` instead of `‖A_i‖₁`,
omit the factor `m` on the linear term, and write `sup_{i ∈ {1,..,N}}` instead of `{1,..,m}`.
Here we formalize the repaired bounds using `Matrix.maxColL1Norm` and the full factor `m` over
`i : Fin m`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators NNReal

namespace Papers.arxiv_2503_04068

/-! ### State space and induced $\ell^1$ matrix operator norm -/

/-- The finite-dimensional real vector space $\mathbb{R}^d$ equipped with the $\ell^1$ norm. -/
abbrev L1Vec (d : ℕ) := PiLp 1 (fun _ : Fin d ↦ ℝ)

/-- Continuous linear map on `L1Vec d` induced by a `d × d` real matrix via `Matrix.toLpLin 1 1`,
bounded by `Matrix.maxColL1Norm A`. -/
noncomputable def toL1CLM {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : L1Vec d →L[ℝ] L1Vec d :=
  (Matrix.toLpLin 1 1 A).mkContinuous (Matrix.maxColL1Norm A) fun x ↦ by
    rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1]
    simpa [Matrix.toLpLin_apply, WithLp.ofLp] using
      Matrix.sum_norm_mulVec_le_maxColL1Norm_mul A (WithLp.ofLp x)

/-- Definitional expansion of `toL1CLM`. -/
theorem toL1CLM_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    toL1CLM A = (Matrix.toLpLin 1 1 A).mkContinuous (Matrix.maxColL1Norm A) (fun x ↦ by
      rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1]
      simpa [Matrix.toLpLin_apply, WithLp.ofLp] using
        Matrix.sum_norm_mulVec_le_maxColL1Norm_mul A (WithLp.ofLp x)) := rfl

/-- Action of `toL1CLM A` on a vector `x : L1Vec d`. -/
@[simp, grind =]
theorem toL1CLM_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (x : L1Vec d) :
    toL1CLM A x = WithLp.toLp 1 (Matrix.mulVec A (WithLp.ofLp x)) := rfl

/-- Induced $\ell^1$ vector bound for `toL1CLM A`. -/
theorem norm_toL1CLM_mul_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (x : L1Vec d) :
    ‖toL1CLM A x‖ ≤ Matrix.maxColL1Norm A * ‖x‖ :=
  (toL1CLM A).le_of_opNorm_le
    (LinearMap.mkContinuous_norm_le _ (Matrix.maxColL1Norm_nonneg A) _) x

/-- The operator norm of `toL1CLM A` on `L1Vec d` equals `Matrix.maxColL1Norm A`. -/
theorem norm_toL1CLM_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    ‖toL1CLM A‖ = Matrix.maxColL1Norm A := by
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (Matrix.maxColL1Norm_nonneg A)
      (norm_toL1CLM_mul_le A))
    ((Matrix.maxColL1Norm_le_iff A).mpr ⟨norm_nonneg _, fun j ↦ ?_⟩)
  let e : L1Vec d := PiLp.single 1 j (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have hcol : Matrix.colL1Norm A j = ‖toL1CLM A e‖ := by
    rw [Matrix.colL1Norm_def, PiLp.norm_eq_of_L1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [toL1CLM_apply, e]
  rw [hcol]
  simpa [he] using (toL1CLM A).le_opNorm e

/-- Scaling compatibility for `toL1CLM`. -/
theorem toL1CLM_smul {d : ℕ} (c : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) (x : L1Vec d) :
    toL1CLM (c • A) x = c • toL1CLM A x := by
  ext i
  simp [Matrix.smul_mulVec]

/-! ### Coordinatewise activation and scalar activation examples -/

/-- Coordinatewise application of a scalar activation function `σ : ℝ → ℝ` on `L1Vec d`. -/
def vecAct {d : ℕ} (σ : ℝ → ℝ) (x : L1Vec d) : L1Vec d :=
  WithLp.toLp 1 (fun i ↦ σ (x i))

/-- Definitional expansion of `vecAct`. -/
theorem vecAct_def {d : ℕ} (σ : ℝ → ℝ) (x : L1Vec d) :
    vecAct σ x = WithLp.toLp 1 (fun i ↦ σ (x i)) := rfl

/-- Coordinate evaluation of `vecAct σ x`. -/
@[simp, grind =]
theorem vecAct_apply {d : ℕ} (σ : ℝ → ℝ) (x : L1Vec d) (i : Fin d) :
    vecAct σ x i = σ (x i) := rfl

/-- Continuity of `vecAct σ` on `L1Vec d` when `σ` is continuous. -/
theorem continuous_vecAct {d : ℕ} {σ : ℝ → ℝ} (hσ : Continuous σ) :
    Continuous (vecAct (d := d) σ) :=
  (PiLp.continuous_toLp 1 (fun _ : Fin d ↦ ℝ)).comp
    (continuous_pi fun i ↦ hσ.comp (PiLp.continuous_apply 1 (fun _ : Fin d ↦ ℝ) i))

/-- Global Lipschitz continuity of `vecAct σ` in the $\ell^1$ norm with the same constant as `σ`. -/
theorem lipschitzWith_vecAct {d : ℕ} {σ : ℝ → ℝ} {K : ℝ≥0} (hσ : LipschitzWith K σ) :
    LipschitzWith K (vecAct (d := d) σ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [PiLp.dist_eq_of_L1, PiLp.dist_eq_of_L1, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ hσ.dist_le_mul (x i) (y i)

/-- The Rectified Linear Unit (ReLU) activation function `x ↦ max 0 x`. -/
def relu (x : ℝ) : ℝ := max 0 x

/-- Definitional expansion of `relu`. -/
theorem relu_def (x : ℝ) : relu x = max 0 x := rfl

/-- Continuity of `relu`. -/
theorem continuous_relu : Continuous relu :=
  continuous_const.max continuous_id

/-- The ReLU activation function is globally `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_relu : LipschitzWith 1 relu := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, relu_def, relu_def]
  have h := abs_max_sub_max_le_max (0 : ℝ) x 0 y
  simpa [sub_self, abs_zero] using h

/-- The standard logistic sigmoid function is globally `(1 / 4)`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_sigmoid : LipschitzWith (1 / 4 : ℝ≥0) Real.sigmoid := by
  refine lipschitzWith_of_nnNorm_deriv_le differentiable_sigmoid fun x ↦ ?_
  rw [(Real.hasDerivAt_sigmoid x).deriv]
  have hs0 : 0 ≤ Real.sigmoid x := Real.sigmoid_nonneg x
  have hs1 : 0 ≤ 1 - Real.sigmoid x := sub_nonneg.mpr (Real.sigmoid_le_one x)
  have hbound : Real.sigmoid x * (1 - Real.sigmoid x) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (Real.sigmoid x - 1 / 2)]
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_of_nonneg (mul_nonneg hs0 hs1)]
  simpa using hbound

/-! ### Narrow, wide, and switching neural ODE vector fields -/

/-- The narrow neural ODE vector field $A(t) \Sigma(W(t) x + b(t))$ on `L1Vec d`. -/
noncomputable def narrowField {d : ℕ} (σ : ℝ → ℝ) (A W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (b : ℝ → L1Vec d) (t : ℝ) (x : L1Vec d) : L1Vec d :=
  toL1CLM (A t) (vecAct σ (toL1CLM (W t) x + b t))

/-- Definitional expansion of `narrowField`. -/
theorem narrowField_def {d : ℕ} (σ : ℝ → ℝ) (A W : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (b : ℝ → L1Vec d) (t : ℝ) (x : L1Vec d) :
    narrowField σ A W b t x = toL1CLM (A t) (vecAct σ (toL1CLM (W t) x + b t)) := rfl

/-- The shallow wide neural ODE vector field $\sum_{i=1}^m A_i \Sigma(W_i x + b_i)$ on
`L1Vec d`. -/
noncomputable def wideField {m d : ℕ} (σ : ℝ → ℝ) (A W : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin m → L1Vec d) (x : L1Vec d) : L1Vec d :=
  ∑ i : Fin m, toL1CLM (A i) (vecAct σ (toL1CLM (W i) x + b i))

/-- Definitional expansion of `wideField`. -/
theorem wideField_def {m d : ℕ} (σ : ℝ → ℝ) (A W : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin m → L1Vec d) (x : L1Vec d) :
    wideField σ A W b x = ∑ i : Fin m, toL1CLM (A i) (vecAct σ (toL1CLM (W i) x + b i)) := rfl

/-- Periodic subinterval index in `Fin m` for `(T / N)`-periodic switching over `m` pieces. -/
noncomputable def switchIndex (m N : ℕ) [NeZero m] (T t : ℝ) : Fin m :=
  ⟨(Int.floor (t * ((m : ℝ) * (N : ℝ)) / T) % (m : ℤ)).toNat, by
    have hm : (0 : ℤ) < m := Int.natCast_pos.mpr (NeZero.pos m)
    have hnonneg : 0 ≤ Int.floor (t * ((m : ℝ) * (N : ℝ)) / T) % (m : ℤ) :=
      Int.emod_nonneg _ hm.ne'
    have hlt : Int.floor (t * ((m : ℝ) * (N : ℝ)) / T) % (m : ℤ) < m :=
      Int.emod_lt_of_pos _ hm
    omega⟩

/-- Definitional expansion of `switchIndex`. -/
theorem switchIndex_def (m N : ℕ) [NeZero m] (T t : ℝ) :
    (switchIndex m N T t : ℕ) = (Int.floor (t * ((m : ℝ) * (N : ℝ)) / T) % (m : ℤ)).toNat := rfl

/-- Piecewise-constant outer weight matrix `t ↦ m • A (switchIndex m N T t)`. -/
noncomputable def switchingWeightsA {m d : ℕ} [NeZero m]
    (A : Fin m → Matrix (Fin d) (Fin d) ℝ) (N : ℕ) (T t : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (m : ℝ) • A (switchIndex m N T t)

/-- Definitional expansion of `switchingWeightsA`. -/
theorem switchingWeightsA_def {m d : ℕ} [NeZero m]
    (A : Fin m → Matrix (Fin d) (Fin d) ℝ) (N : ℕ) (T t : ℝ) :
    switchingWeightsA A N T t = (m : ℝ) • A (switchIndex m N T t) := rfl

/-- Piecewise-constant inner weight matrix `t ↦ W (switchIndex m N T t)`. -/
noncomputable def switchingWeightsW {m d : ℕ} [NeZero m]
    (W : Fin m → Matrix (Fin d) (Fin d) ℝ) (N : ℕ) (T t : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  W (switchIndex m N T t)

/-- Definitional expansion of `switchingWeightsW`. -/
theorem switchingWeightsW_def {m d : ℕ} [NeZero m]
    (W : Fin m → Matrix (Fin d) (Fin d) ℝ) (N : ℕ) (T t : ℝ) :
    switchingWeightsW W N T t = W (switchIndex m N T t) := rfl

/-- Piecewise-constant bias vector `t ↦ b (switchIndex m N T t)`. -/
noncomputable def switchingWeightsb {m d : ℕ} [NeZero m] (b : Fin m → L1Vec d)
    (N : ℕ) (T t : ℝ) : L1Vec d :=
  b (switchIndex m N T t)

/-- Definitional expansion of `switchingWeightsb`. -/
theorem switchingWeightsb_def {m d : ℕ} [NeZero m] (b : Fin m → L1Vec d)
    (N : ℕ) (T t : ℝ) :
    switchingWeightsb b N T t = b (switchIndex m N T t) := rfl

/-- The `(T / N)`-periodic oscillatory switching vector field `Q^N_t(x)`, realized as a narrow
neural ODE vector field with piecewise-constant weights. -/
noncomputable def switchingField {m d : ℕ} [NeZero m] (σ : ℝ → ℝ)
    (A W : Fin m → Matrix (Fin d) (Fin d) ℝ) (b : Fin m → L1Vec d)
    (N : ℕ) (T t : ℝ) (x : L1Vec d) : L1Vec d :=
  narrowField σ (switchingWeightsA A N T) (switchingWeightsW W N T) (switchingWeightsb b N T) t x

/-- Definitional expansion of `switchingField`. -/
theorem switchingField_def {m d : ℕ} [NeZero m] (σ : ℝ → ℝ)
    (A W : Fin m → Matrix (Fin d) (Fin d) ℝ) (b : Fin m → L1Vec d)
    (N : ℕ) (T t : ℝ) (x : L1Vec d) :
    switchingField σ A W b N T t x =
      (m : ℝ) • toL1CLM (A (switchIndex m N T t))
        (vecAct σ (toL1CLM (W (switchIndex m N T t)) x + b (switchIndex m N T t))) := by
  rw [switchingField, narrowField, switchingWeightsA, switchingWeightsW, switchingWeightsb,
    toL1CLM_smul]

private lemma switchIndex_eq_of_mem_Ico {m N : ℕ} [NeZero m] (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (n : ℤ) (i : Fin m) {t : ℝ}
    (ht : t ∈ Ico ((n : ℝ) * (T / N) + (i : ℝ) * (T / (m * N)))
      ((n : ℝ) * (T / N) + ((i : ℝ) + 1) * (T / (m * N)))) :
    switchIndex m N T t = i := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hT0 : T ≠ 0 := hT.ne'
  have hlo : ((n * (m : ℤ) + (i : ℤ) : ℤ) : ℝ) ≤ t * ((m : ℝ) * (N : ℝ)) / T := by
    have h1 := mul_le_mul_of_nonneg_right ht.1 (by positivity : 0 ≤ ((m : ℝ) * (N : ℝ)) / T)
    have h2 : t * ((m : ℝ) * (N : ℝ) / T) = t * ((m : ℝ) * (N : ℝ)) / T := by ring
    rw [h2] at h1
    refine le_trans ?_ h1
    push_cast
    field_simp [hT0, hN0.ne', hm0.ne']
    rfl
  have hhi : t * ((m : ℝ) * (N : ℝ)) / T < ((n * (m : ℤ) + (i : ℤ) : ℤ) : ℝ) + 1 := by
    have h1 := mul_lt_mul_of_pos_right ht.2 (by positivity : 0 < ((m : ℝ) * (N : ℝ)) / T)
    have h2 : t * ((m : ℝ) * (N : ℝ) / T) = t * ((m : ℝ) * (N : ℝ)) / T := by ring
    rw [h2] at h1
    refine h1.trans_eq ?_
    push_cast
    field_simp [hT0, hN0.ne', hm0.ne']
    ring
  have hfl : Int.floor (t * ((m : ℝ) * (N : ℝ)) / T) = n * (m : ℤ) + (i : ℤ) :=
    Int.floor_eq_iff.mpr ⟨hlo, hhi⟩
  ext
  simp only [switchIndex, hfl]
  rw [add_comm (n * (m : ℤ)) (i : ℤ), Int.add_mul_emod_self_right,
    Int.emod_eq_of_lt (Int.natCast_nonneg i) (Int.ofNat_lt.mpr i.isLt)]
  simp

/-- On the `i`-th subinterval of the `n`-th period of length `T / N`, `switchingField` evaluates to
`m` times the `i`-th summand of `wideField`. -/
theorem switchingField_eq_smul {m d : ℕ} [NeZero m] (σ : ℝ → ℝ)
    (A W : Fin m → Matrix (Fin d) (Fin d) ℝ) (b : Fin m → L1Vec d)
    {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) (n : ℤ) (i : Fin m) {t : ℝ}
    (ht : t ∈ Ico ((n : ℝ) * (T / N) + (i : ℝ) * (T / (m * N)))
      ((n : ℝ) * (T / N) + ((i : ℝ) + 1) * (T / (m * N))))
    (x : L1Vec d) :
    switchingField σ A W b N T t x =
      (m : ℝ) • toL1CLM (A i) (vecAct σ (toL1CLM (W i) x + b i)) := by
  rw [switchingField_def, switchIndex_eq_of_mem_Ico hN hT n i ht]

private lemma switchIndex_add_period {m N : ℕ} [NeZero m] (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    (t : ℝ) : switchIndex m N T (t + T / N) = switchIndex m N T t := by
  have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hT0 : T ≠ 0 := hT.ne'
  have harg : (t + T / N) * ((m : ℝ) * (N : ℝ)) / T =
      t * ((m : ℝ) * (N : ℝ)) / T + ((m : ℤ) : ℝ) := by
    field_simp [hT0, hN0]
    push_cast
    ring
  ext
  simp only [switchIndex, harg, Int.floor_add_intCast]
  rw [show Int.floor (t * ((m : ℝ) * (N : ℝ)) / T) + (m : ℤ) =
      Int.floor (t * ((m : ℝ) * (N : ℝ)) / T) + 1 * (m : ℤ) by ring,
    Int.add_mul_emod_self_right]

/-- The switching vector field `switchingField` is `(T / N)`-periodic in time. -/
theorem switchingField_periodic {m d : ℕ} [NeZero m] (σ : ℝ → ℝ)
    (A W : Fin m → Matrix (Fin d) (Fin d) ℝ) (b : Fin m → L1Vec d)
    {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) (t : ℝ) (x : L1Vec d) :
    switchingField σ A W b N T (t + T / N) x = switchingField σ A W b N T t x := by
  simp only [switchingField_def, switchIndex_add_period hN hT]

/-- Measurability of `switchIndex m N T` in time. -/
theorem measurable_switchIndex (m N : ℕ) [NeZero m] (T : ℝ) :
    Measurable (switchIndex m N T) := by
  have hm : (0 : ℤ) < m := Int.natCast_pos.mpr (NeZero.pos m)
  let f : ℤ → Fin m := fun k ↦
    ⟨(k % (m : ℤ)).toNat, by
      have h1 : 0 ≤ k % (m : ℤ) := Int.emod_nonneg _ hm.ne'
      have h2 : k % (m : ℤ) < m := Int.emod_lt_of_pos _ hm
      omega⟩
  have hfl : Measurable fun t : ℝ ↦ Int.floor (t * ((m : ℝ) * (N : ℝ)) / T) :=
    Int.measurable_floor.comp ((measurable_id.mul_const _).div_const _)
  exact (measurable_of_countable f).comp hfl

/-- For every fixed state `x : L1Vec d`, `t ↦ switchingField σ A W b N T t x` is measurable. -/
theorem measurable_switchingField_time {m d : ℕ} [NeZero m] (σ : ℝ → ℝ)
    (A W : Fin m → Matrix (Fin d) (Fin d) ℝ) (b : Fin m → L1Vec d)
    (N : ℕ) (T : ℝ) (x : L1Vec d) :
    Measurable (fun t ↦ switchingField σ A W b N T t x) := by
  let g : Fin m → L1Vec d := fun i ↦
    (m : ℝ) • toL1CLM (A i) (vecAct σ (toL1CLM (W i) x + b i))
  have heq : (fun t ↦ switchingField σ A W b N T t x) = g ∘ switchIndex m N T := by
    ext t
    exact congrArg (fun v : L1Vec d ↦ v _) (switchingField_def σ A W b N T t x)
  rw [heq]
  exact (measurable_of_countable g).comp (measurable_switchIndex m N T)

/-- Over any full period `[n * (T / N), (n + 1) * (T / N)]`, the time integral of
`switchingField` equals `(T / N)` times `wideField`. -/
theorem integral_switchingField_period {m d : ℕ} [NeZero m] (σ : ℝ → ℝ)
    (A W : Fin m → Matrix (Fin d) (Fin d) ℝ) (b : Fin m → L1Vec d)
    {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) (n : ℤ) (x : L1Vec d) :
    (∫ t in ((n : ℝ) * (T / N))..(((n : ℝ) + 1) * (T / N)),
      switchingField σ A W b N T t x) = (T / N) • wideField σ A W b x := by
  have hm0 : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (NeZero.pos m)).ne'
  have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  let a : ℕ → ℝ := fun k ↦ (n : ℝ) * (T / N) + (k : ℝ) * (T / (m * N))
  have ha0 : a 0 = (n : ℝ) * (T / N) := by simp [a]
  have ham : a m = ((n : ℝ) + 1) * (T / N) := by
    simp only [a]
    field_simp [hm0, hN0]
  have ha_le : ∀ k : ℕ, a k ≤ a (k + 1) := fun k ↦ by
    simp only [a, Nat.cast_add, Nat.cast_one]
    have hstep : 0 ≤ T / ((m : ℝ) * (N : ℝ)) := by positivity
    nlinarith
  let piece : Fin m → L1Vec d := fun i ↦
    (m : ℝ) • toL1CLM (A i) (vecAct σ (toL1CLM (W i) x + b i))
  have hpiece_ae : ∀ i : Fin m, ∀ᵐ t, t ∈ uIoc (a i) (a (i + 1)) →
      switchingField σ A W b N T t x = piece i := fun i ↦ by
    have hne : ∀ᵐ t : ℝ, t ≠ a (i + 1) := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with t htne htmem
    rw [uIoc_of_le (ha_le i)] at htmem
    have htlt : t < a (i + 1) := lt_of_le_of_ne htmem.2 htne
    have htico : t ∈ Ico ((n : ℝ) * (T / N) + (i : ℝ) * (T / (m * N)))
        ((n : ℝ) * (T / N) + ((i : ℝ) + 1) * (T / (m * N))) :=
      ⟨htmem.1.le, by simpa [a, Nat.cast_add, Nat.cast_one] using htlt⟩
    exact switchingField_eq_smul σ A W b hN hT n i htico x
  have hint_piece : ∀ i : Fin m,
      IntervalIntegrable (fun t ↦ switchingField σ A W b N T t x) volume (a i) (a (i + 1)) :=
    fun i ↦ intervalIntegrable_const.congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr
        ((hpiece_ae i).mono fun t ht hmem ↦ (ht hmem).symm))
  have hint_nat : ∀ k < m,
      IntervalIntegrable (fun t ↦ switchingField σ A W b N T t x) volume (a k) (a (k + 1)) :=
    fun k hk ↦ hint_piece ⟨k, hk⟩
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (f := fun t ↦ switchingField σ A W b N T t x) (a := a) hint_nat
  rw [ha0, ham] at hsplit
  rw [← hsplit, ← Fin.sum_univ_eq_sum_range]
  have heval : ∀ i : Fin m,
      (∫ t in (a i)..(a (i + 1)), switchingField σ A W b N T t x) =
        (T / N) • toL1CLM (A i) (vecAct σ (toL1CLM (W i) x + b i)) := fun i ↦ by
    rw [intervalIntegral.integral_congr_ae (hpiece_ae i), intervalIntegral.integral_const]
    have hdiff : a (i + 1) - a i = T / ((m : ℝ) * (N : ℝ)) := by
      simp only [a, Nat.cast_add, Nat.cast_one]
      ring
    rw [hdiff, smul_smul]
    congr 1
    field_simp [hm0, hN0]
  simp_rw [heval, wideField_def, Finset.smul_sum]

/-! ### Linear growth and uniform Lipschitz bounds -/

/-- Repaired linear-growth constant `c` for `wideField` and `switchingField`. -/
noncomputable def wideGrowthConst {m d : ℕ} (σ : ℝ → ℝ)
    (A : Fin m → Matrix (Fin d) (Fin d) ℝ) (b : Fin m → L1Vec d) : ℝ :=
  (m : ℝ) * ↑(Finset.univ.sup fun i : Fin m ↦
    (Matrix.maxColL1Norm (A i) * ‖vecAct σ (b i)‖).toNNReal)

/-- Repaired uniform Lipschitz constant `K̃` for `wideField` and `switchingField`. -/
noncomputable def wideLipConst {m d : ℕ} (K : ℝ)
    (A W : Fin m → Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (m : ℝ) * ↑(Finset.univ.sup fun i : Fin m ↦
    (K * Matrix.maxColL1Norm (A i) * Matrix.maxColL1Norm (W i)).toNNReal)

/-- Definitional expansion of `wideGrowthConst`. -/
theorem wideGrowthConst_def {m d : ℕ} (σ : ℝ → ℝ)
    (A : Fin m → Matrix (Fin d) (Fin d) ℝ) (b : Fin m → L1Vec d) :
    wideGrowthConst σ A b =
      (m : ℝ) * ↑(Finset.univ.sup fun i : Fin m ↦
        (Matrix.maxColL1Norm (A i) * ‖vecAct σ (b i)‖).toNNReal) := rfl

/-- Definitional expansion of `wideLipConst`. -/
theorem wideLipConst_def {m d : ℕ} (K : ℝ)
    (A W : Fin m → Matrix (Fin d) (Fin d) ℝ) :
    wideLipConst K A W =
      (m : ℝ) * ↑(Finset.univ.sup fun i : Fin m ↦
        (K * Matrix.maxColL1Norm (A i) * Matrix.maxColL1Norm (W i)).toNNReal) := rfl

/-- Nonnegativity of `wideGrowthConst`. -/
theorem wideGrowthConst_nonneg {m d : ℕ} (σ : ℝ → ℝ)
    (A : Fin m → Matrix (Fin d) (Fin d) ℝ) (b : Fin m → L1Vec d) :
    0 ≤ wideGrowthConst σ A b := by
  rw [wideGrowthConst_def]
  exact mul_nonneg (Nat.cast_nonneg m) (NNReal.coe_nonneg _)

/-- Nonnegativity of `wideLipConst`. -/
theorem wideLipConst_nonneg {m d : ℕ} (K : ℝ)
    (A W : Fin m → Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ wideLipConst K A W := by
  rw [wideLipConst_def]
  exact mul_nonneg (Nat.cast_nonneg m) (NNReal.coe_nonneg _)

private lemma norm_vecAct_sub_vecAct_le {d : ℕ} {σ : ℝ → ℝ} {K : ℝ}
    (hσ : ∀ x y : ℝ, |σ x - σ y| ≤ K * |x - y|) (u v : L1Vec d) :
    ‖vecAct σ u - vecAct σ v‖ ≤ K * ‖u - v‖ := by
  rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa [vecAct_apply, Real.norm_eq_abs] using hσ (u i) (v i)

private lemma norm_piece_le {m d : ℕ} {σ : ℝ → ℝ} {K : ℝ}
    (hσ : ∀ x y : ℝ, |σ x - σ y| ≤ K * |x - y|)
    (A W : Fin m → Matrix (Fin d) (Fin d) ℝ) (b : Fin m → L1Vec d)
    (i : Fin m) (x : L1Vec d) :
    ‖toL1CLM (A i) (vecAct σ (toL1CLM (W i) x + b i))‖ ≤
      Matrix.maxColL1Norm (A i) * ‖vecAct σ (b i)‖ +
        (K * Matrix.maxColL1Norm (A i) * Matrix.maxColL1Norm (W i)) * ‖x‖ := by
  have hK : 0 ≤ K := by
    have h0 : (0 : ℝ) ≤ K * |1 - 0| := (abs_nonneg _).trans (hσ 1 0)
    simpa using h0
  have h1 : ‖toL1CLM (A i) (vecAct σ (toL1CLM (W i) x + b i))‖ ≤
      Matrix.maxColL1Norm (A i) * ‖vecAct σ (toL1CLM (W i) x + b i)‖ :=
    norm_toL1CLM_mul_le _ _
  have h2 : ‖vecAct σ (toL1CLM (W i) x + b i)‖ ≤
      ‖vecAct σ (b i)‖ + ‖vecAct σ (toL1CLM (W i) x + b i) - vecAct σ (b i)‖ := by
    calc ‖vecAct σ (toL1CLM (W i) x + b i)‖
        = ‖vecAct σ (b i) + (vecAct σ (toL1CLM (W i) x + b i) - vecAct σ (b i))‖ := by
            congr 1; abel
      _ ≤ ‖vecAct σ (b i)‖ + ‖vecAct σ (toL1CLM (W i) x + b i) - vecAct σ (b i)‖ :=
          norm_add_le _ _
  have h3 : ‖vecAct σ (toL1CLM (W i) x + b i) - vecAct σ (b i)‖ ≤
      K * (Matrix.maxColL1Norm (W i) * ‖x‖) := by
    calc ‖vecAct σ (toL1CLM (W i) x + b i) - vecAct σ (b i)‖
        ≤ K * ‖(toL1CLM (W i) x + b i) - b i‖ := norm_vecAct_sub_vecAct_le hσ _ _
      _ = K * ‖toL1CLM (W i) x‖ := by rw [add_sub_cancel_right]
      _ ≤ K * (Matrix.maxColL1Norm (W i) * ‖x‖) :=
          mul_le_mul_of_nonneg_left (norm_toL1CLM_mul_le _ _) hK
  have hA := Matrix.maxColL1Norm_nonneg (A i)
  calc ‖toL1CLM (A i) (vecAct σ (toL1CLM (W i) x + b i))‖
      ≤ Matrix.maxColL1Norm (A i) * (‖vecAct σ (b i)‖ + K * (Matrix.maxColL1Norm (W i) * ‖x‖)) :=
        h1.trans (mul_le_mul_of_nonneg_left (h2.trans (add_le_add_right h3 _)) hA)
    _ = Matrix.maxColL1Norm (A i) * ‖vecAct σ (b i)‖ +
          (K * Matrix.maxColL1Norm (A i) * Matrix.maxColL1Norm (W i)) * ‖x‖ := by ring

private lemma norm_piece_sub_le {m d : ℕ} {σ : ℝ → ℝ} {K : ℝ}
    (hσ : ∀ x y : ℝ, |σ x - σ y| ≤ K * |x - y|)
    (A W : Fin m → Matrix (Fin d) (Fin d) ℝ) (b : Fin m → L1Vec d)
    (i : Fin m) (x y : L1Vec d) :
    ‖toL1CLM (A i) (vecAct σ (toL1CLM (W i) x + b i)) -
        toL1CLM (A i) (vecAct σ (toL1CLM (W i) y + b i))‖ ≤
      (K * Matrix.maxColL1Norm (A i) * Matrix.maxColL1Norm (W i)) * ‖x - y‖ := by
  have hK : 0 ≤ K := by
    have h0 : (0 : ℝ) ≤ K * |1 - 0| := (abs_nonneg _).trans (hσ 1 0)
    simpa using h0
  rw [← map_sub]
  calc ‖toL1CLM (A i) (vecAct σ (toL1CLM (W i) x + b i) - vecAct σ (toL1CLM (W i) y + b i))‖
      ≤ Matrix.maxColL1Norm (A i) *
          ‖vecAct σ (toL1CLM (W i) x + b i) - vecAct σ (toL1CLM (W i) y + b i)‖ :=
        norm_toL1CLM_mul_le _ _
    _ ≤ Matrix.maxColL1Norm (A i) * (K * ‖(toL1CLM (W i) x + b i) - (toL1CLM (W i) y + b i)‖) :=
        mul_le_mul_of_nonneg_left (norm_vecAct_sub_vecAct_le hσ _ _)
          (Matrix.maxColL1Norm_nonneg (A i))
    _ = Matrix.maxColL1Norm (A i) * (K * ‖toL1CLM (W i) (x - y)‖) := by
        rw [add_sub_add_right_eq_sub, map_sub]
    _ ≤ Matrix.maxColL1Norm (A i) * (K * (Matrix.maxColL1Norm (W i) * ‖x - y‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (norm_toL1CLM_mul_le _ _) hK)
          (Matrix.maxColL1Norm_nonneg (A i))
    _ = (K * Matrix.maxColL1Norm (A i) * Matrix.maxColL1Norm (W i)) * ‖x - y‖ := by ring

private lemma piece_const_le_sup {m d : ℕ} (σ : ℝ → ℝ)
    (A : Fin m → Matrix (Fin d) (Fin d) ℝ) (b : Fin m → L1Vec d) (i : Fin m) :
    Matrix.maxColL1Norm (A i) * ‖vecAct σ (b i)‖ ≤
      ↑(Finset.univ.sup fun j : Fin m ↦
        (Matrix.maxColL1Norm (A j) * ‖vecAct σ (b j)‖).toNNReal) := by
  let f : Fin m → ℝ≥0 := fun j ↦ (Matrix.maxColL1Norm (A j) * ‖vecAct σ (b j)‖).toNNReal
  have hcoe := NNReal.coe_le_coe.mpr (Finset.le_sup (f := f) (Finset.mem_univ i))
  simpa [f, Real.coe_toNNReal _ (mul_nonneg (Matrix.maxColL1Norm_nonneg _) (norm_nonneg _))]
    using hcoe

private lemma piece_lip_le_sup {m d : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (A W : Fin m → Matrix (Fin d) (Fin d) ℝ) (i : Fin m) :
    K * Matrix.maxColL1Norm (A i) * Matrix.maxColL1Norm (W i) ≤
      ↑(Finset.univ.sup fun j : Fin m ↦
        (K * Matrix.maxColL1Norm (A j) * Matrix.maxColL1Norm (W j)).toNNReal) := by
  let f : Fin m → ℝ≥0 := fun j ↦
    (K * Matrix.maxColL1Norm (A j) * Matrix.maxColL1Norm (W j)).toNNReal
  have hcoe := NNReal.coe_le_coe.mpr (Finset.le_sup (f := f) (Finset.mem_univ i))
  have hnn : 0 ≤ K * Matrix.maxColL1Norm (A i) * Matrix.maxColL1Norm (W i) :=
    mul_nonneg (mul_nonneg hK (Matrix.maxColL1Norm_nonneg _)) (Matrix.maxColL1Norm_nonneg _)
  simpa [f, Real.coe_toNNReal _ hnn] using hcoe

/-- Linear growth bound for `wideField`:
`‖wideField σ A W b x‖ ≤ wideGrowthConst σ A b + wideLipConst K A W * ‖x‖`. -/
theorem norm_wideField_le {m d : ℕ} {σ : ℝ → ℝ} {K : ℝ}
    (hσ : ∀ x y : ℝ, |σ x - σ y| ≤ K * |x - y|)
    (A W : Fin m → Matrix (Fin d) (Fin d) ℝ) (b : Fin m → L1Vec d) (x : L1Vec d) :
    ‖wideField σ A W b x‖ ≤ wideGrowthConst σ A b + wideLipConst K A W * ‖x‖ := by
  have hK : 0 ≤ K := by
    have h0 : (0 : ℝ) ≤ K * |1 - 0| := (abs_nonneg _).trans (hσ 1 0)
    simpa using h0
  rw [wideField_def]
  calc ‖∑ i : Fin m, toL1CLM (A i) (vecAct σ (toL1CLM (W i) x + b i))‖
      ≤ ∑ i : Fin m, ‖toL1CLM (A i) (vecAct σ (toL1CLM (W i) x + b i))‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin m,
          (↑(Finset.univ.sup fun j : Fin m ↦
              (Matrix.maxColL1Norm (A j) * ‖vecAct σ (b j)‖).toNNReal) +
            ↑(Finset.univ.sup fun j : Fin m ↦
              (K * Matrix.maxColL1Norm (A j) * Matrix.maxColL1Norm (W j)).toNNReal) * ‖x‖) := by
        refine Finset.sum_le_sum fun i _ ↦ (norm_piece_le hσ A W b i x).trans ?_
        exact add_le_add (piece_const_le_sup σ A b i)
          (mul_le_mul_of_nonneg_right (piece_lip_le_sup hK A W i) (norm_nonneg x))
    _ = wideGrowthConst σ A b + wideLipConst K A W * ‖x‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          wideGrowthConst_def, wideLipConst_def]
        ring

/-- Linear growth bound for `switchingField`, uniform in `t : ℝ`:
`‖switchingField σ A W b N T t x‖ ≤ wideGrowthConst σ A b + wideLipConst K A W * ‖x‖`. -/
theorem norm_switchingField_le {m d : ℕ} [NeZero m] {σ : ℝ → ℝ} {K : ℝ}
    (hσ : ∀ x y : ℝ, |σ x - σ y| ≤ K * |x - y|)
    (A W : Fin m → Matrix (Fin d) (Fin d) ℝ) (b : Fin m → L1Vec d)
    (N : ℕ) (T t : ℝ) (x : L1Vec d) :
    ‖switchingField σ A W b N T t x‖ ≤ wideGrowthConst σ A b + wideLipConst K A W * ‖x‖ := by
  have hK : 0 ≤ K := by
    have h0 : (0 : ℝ) ≤ K * |1 - 0| := (abs_nonneg _).trans (hσ 1 0)
    simpa using h0
  rw [switchingField_def, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg m)]
  have hpiece := norm_piece_le hσ A W b (switchIndex m N T t) x
  have h1 := piece_const_le_sup σ A b (switchIndex m N T t)
  have h2 := piece_lip_le_sup hK A W (switchIndex m N T t)
  calc (m : ℝ) * ‖toL1CLM (A (switchIndex m N T t))
          (vecAct σ (toL1CLM (W (switchIndex m N T t)) x + b (switchIndex m N T t)))‖
      ≤ (m : ℝ) *
          (↑(Finset.univ.sup fun j : Fin m ↦
              (Matrix.maxColL1Norm (A j) * ‖vecAct σ (b j)‖).toNNReal) +
            ↑(Finset.univ.sup fun j : Fin m ↦
              (K * Matrix.maxColL1Norm (A j) * Matrix.maxColL1Norm (W j)).toNNReal) * ‖x‖) := by
        refine mul_le_mul_of_nonneg_left (hpiece.trans ?_) (Nat.cast_nonneg m)
        exact add_le_add h1 (mul_le_mul_of_nonneg_right h2 (norm_nonneg x))
    _ = wideGrowthConst σ A b + wideLipConst K A W * ‖x‖ := by
        rw [wideGrowthConst_def, wideLipConst_def]; ring

/-- Uniform spatial Lipschitz norm bound for `wideField`. -/
theorem norm_wideField_sub_le {m d : ℕ} {σ : ℝ → ℝ} {K : ℝ}
    (hσ : ∀ x y : ℝ, |σ x - σ y| ≤ K * |x - y|)
    (A W : Fin m → Matrix (Fin d) (Fin d) ℝ) (b : Fin m → L1Vec d) (x y : L1Vec d) :
    ‖wideField σ A W b x - wideField σ A W b y‖ ≤ wideLipConst K A W * ‖x - y‖ := by
  have hK : 0 ≤ K := by
    have h0 : (0 : ℝ) ≤ K * |1 - 0| := (abs_nonneg _).trans (hσ 1 0)
    simpa using h0
  rw [wideField_def, wideField_def, ← Finset.sum_sub_distrib]
  calc ‖∑ i : Fin m,
          (toL1CLM (A i) (vecAct σ (toL1CLM (W i) x + b i)) -
            toL1CLM (A i) (vecAct σ (toL1CLM (W i) y + b i)))‖
      ≤ ∑ i : Fin m,
          ‖toL1CLM (A i) (vecAct σ (toL1CLM (W i) x + b i)) -
            toL1CLM (A i) (vecAct σ (toL1CLM (W i) y + b i))‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin m,
          ↑(Finset.univ.sup fun j : Fin m ↦
            (K * Matrix.maxColL1Norm (A j) * Matrix.maxColL1Norm (W j)).toNNReal) * ‖x - y‖ := by
        refine Finset.sum_le_sum fun i _ ↦ (norm_piece_sub_le hσ A W b i x y).trans ?_
        exact mul_le_mul_of_nonneg_right (piece_lip_le_sup hK A W i) (norm_nonneg _)
    _ = wideLipConst K A W * ‖x - y‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, wideLipConst_def]
        ring

/-- Uniform spatial Lipschitz norm bound for `switchingField`. -/
theorem norm_switchingField_sub_le {m d : ℕ} [NeZero m] {σ : ℝ → ℝ} {K : ℝ}
    (hσ : ∀ x y : ℝ, |σ x - σ y| ≤ K * |x - y|)
    (A W : Fin m → Matrix (Fin d) (Fin d) ℝ) (b : Fin m → L1Vec d)
    (N : ℕ) (T t : ℝ) (x y : L1Vec d) :
    ‖switchingField σ A W b N T t x - switchingField σ A W b N T t y‖ ≤
      wideLipConst K A W * ‖x - y‖ := by
  have hK : 0 ≤ K := by
    have h0 : (0 : ℝ) ≤ K * |1 - 0| := (abs_nonneg _).trans (hσ 1 0)
    simpa using h0
  rw [switchingField_def, switchingField_def, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (Nat.cast_nonneg m)]
  calc (m : ℝ) * ‖toL1CLM (A (switchIndex m N T t))
            (vecAct σ (toL1CLM (W (switchIndex m N T t)) x + b (switchIndex m N T t))) -
          toL1CLM (A (switchIndex m N T t))
            (vecAct σ (toL1CLM (W (switchIndex m N T t)) y + b (switchIndex m N T t)))‖
      ≤ (m : ℝ) *
          (↑(Finset.univ.sup fun j : Fin m ↦
              (K * Matrix.maxColL1Norm (A j) * Matrix.maxColL1Norm (W j)).toNNReal) *
            ‖x - y‖) :=
        mul_le_mul_of_nonneg_left
          ((norm_piece_sub_le hσ A W b (switchIndex m N T t) x y).trans
            (mul_le_mul_of_nonneg_right (piece_lip_le_sup hK A W (switchIndex m N T t))
              (norm_nonneg _)))
          (Nat.cast_nonneg m)
    _ = wideLipConst K A W * ‖x - y‖ := by rw [wideLipConst_def]; ring

private lemma real_lipschitz_of_lipschitzWith {σ : ℝ → ℝ} {K : ℝ≥0} (hσ : LipschitzWith K σ) :
    ∀ x y : ℝ, |σ x - σ y| ≤ (K : ℝ) * |x - y| := fun x y ↦ by
  simpa [Real.dist_eq] using hσ.dist_le_mul x y

/-- Global Lipschitz continuity of `wideField` with constant `(wideLipConst (K : ℝ) A W).toNNReal`.
-/
theorem lipschitzWith_wideField {m d : ℕ} {σ : ℝ → ℝ} {K : ℝ≥0} (hσ : LipschitzWith K σ)
    (A W : Fin m → Matrix (Fin d) (Fin d) ℝ) (b : Fin m → L1Vec d) :
    LipschitzWith (wideLipConst (K : ℝ) A W).toNNReal (wideField σ A W b) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal _ (wideLipConst_nonneg _ _ _), dist_eq_norm, dist_eq_norm]
  exact norm_wideField_sub_le (real_lipschitz_of_lipschitzWith hσ) A W b x y

/-- Uniform-in-time global Lipschitz continuity of `switchingField` with constant
`(wideLipConst (K : ℝ) A W).toNNReal`. -/
theorem lipschitzWith_switchingField {m d : ℕ} [NeZero m] {σ : ℝ → ℝ} {K : ℝ≥0}
    (hσ : LipschitzWith K σ) (A W : Fin m → Matrix (Fin d) (Fin d) ℝ) (b : Fin m → L1Vec d)
    (N : ℕ) (T t : ℝ) :
    LipschitzWith (wideLipConst (K : ℝ) A W).toNNReal (switchingField σ A W b N T t) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal _ (wideLipConst_nonneg _ _ _), dist_eq_norm, dist_eq_norm]
  exact norm_switchingField_sub_le (real_lipschitz_of_lipschitzWith hσ) A W b N T t x y

/-- Linear growth bound for `wideField` from `LipschitzWith K σ`. -/
theorem norm_wideField_le_of_lipschitzWith {m d : ℕ} {σ : ℝ → ℝ} {K : ℝ≥0}
    (hσ : LipschitzWith K σ) (A W : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin m → L1Vec d) (x : L1Vec d) :
    ‖wideField σ A W b x‖ ≤ wideGrowthConst σ A b + wideLipConst (K : ℝ) A W * ‖x‖ :=
  norm_wideField_le (real_lipschitz_of_lipschitzWith hσ) A W b x

/-- Linear growth bound for `switchingField` from `LipschitzWith K σ`. -/
theorem norm_switchingField_le_of_lipschitzWith {m d : ℕ} [NeZero m] {σ : ℝ → ℝ} {K : ℝ≥0}
    (hσ : LipschitzWith K σ) (A W : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (b : Fin m → L1Vec d) (N : ℕ) (T t : ℝ) (x : L1Vec d) :
    ‖switchingField σ A W b N T t x‖ ≤
      wideGrowthConst σ A b + wideLipConst (K : ℝ) A W * ‖x‖ :=
  norm_switchingField_le (real_lipschitz_of_lipschitzWith hσ) A W b N T t x

/-- The oscillatory switching vector field `switchingField` is $L^1$-Carathéodory-Lipschitz on
`[0, T]` with constant Lipschitz weight `wideLipConst (K : ℝ) A W`. -/
theorem isCaratheodoryLipschitzOn_switchingField {m d : ℕ} [NeZero m] {σ : ℝ → ℝ} {K : ℝ≥0}
    (hσ : LipschitzWith K σ) (A W : Fin m → Matrix (Fin d) (Fin d) ℝ) (b : Fin m → L1Vec d)
    (N : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    ODE.IsCaratheodoryLipschitzOn (switchingField σ A W b N T) 0 T
      (fun _ ↦ wideLipConst (K : ℝ) A W) := by
  refine ⟨hT, integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne),
    Eventually.of_forall fun _ ↦ wideLipConst_nonneg _ _ _,
    fun x ↦ (measurable_switchingField_time σ A W b N T x).aestronglyMeasurable.restrict,
    ?_,
    Eventually.of_forall fun t x y ↦
      norm_switchingField_sub_le (real_lipschitz_of_lipschitzWith hσ) A W b N T t x y⟩
  have hbdd : ∀ t ∈ Icc (0 : ℝ) T, ‖switchingField σ A W b N T t 0‖ ≤ wideGrowthConst σ A b := by
    intro t _
    simpa using norm_switchingField_le (real_lipschitz_of_lipschitzWith hσ) A W b N T t 0
  exact IntegrableOn.of_bound isCompact_Icc.measure_lt_top
    (measurable_switchingField_time σ A W b N T 0).aestronglyMeasurable.restrict
    (wideGrowthConst σ A b)
    ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hbdd))

end Papers.arxiv_2503_04068
