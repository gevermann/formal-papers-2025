module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mukul Chauhan, Waseem Z. Lone, Amit K.
   Verma, "A Novel Two-Dimensional Wigner Distribution Framework via the Quadratic Phase Fourier
   Transform with a Non-Separable Kernel", arXiv:2509.19310 (v1),
   https://arxiv.org/abs/2509.19310. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_19310.Defs

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Symmetry, Shift, STFT Association, and Dilation Properties of the 2D-NSQPWD

Formalizes Section 3 Properties 1, 2, 5
(`\label{S3E9}`–`\label{S3E13}`), 6, 7 (`\label{S3E16}`–`\label{S3E19}`),
and 8 of `arXiv:2509.19310v1` inside `Papers.arxiv_2509_19310`.
-/

public section

namespace Papers.arxiv_2509_19310

open MeasureTheory Complex

/-! ### Lebesgue Change-of-Variables and Bilinear Helpers on `Vec2` -/

/-- Linear change of variables for Bochner integrals on `Vec2`. -/
theorem integral_linearMap_vec2 (L : Vec2 →ₗ[ℝ] Vec2) (hL : LinearMap.det L ≠ 0)
    (F : Vec2 → ℂ) :
    ∫ ξ : Vec2, F (L ξ) = |(LinearMap.det L)⁻¹| • ∫ ζ : Vec2, F ζ := by
  let e : Vec2 ≃ᵐ Vec2 :=
    (L.equivOfDetNeZero hL).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have he : (e : Vec2 → Vec2) = L := rfl
  calc
    ∫ ξ : Vec2, F (L ξ) = ∫ ξ : Vec2, F (e ξ) := by simp [he]
    _ = ∫ ζ : Vec2, F ζ ∂(Measure.map e volume) := (e.measurableEmbedding.integral_map F).symm
    _ = ∫ ζ : Vec2, F ζ ∂(Measure.map L volume) := by rw [he]
    _ = ∫ ζ : Vec2, F ζ ∂(ENNReal.ofReal |(LinearMap.det L)⁻¹| • volume) := by
        rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hL]
    _ = |(LinearMap.det L)⁻¹| • ∫ ζ : Vec2, F ζ := by
        rw [integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _)]

/-- Negation invariance of the 2D Lebesgue integral on `Vec2`. -/
theorem integral_neg_vec2 (F : Vec2 → ℂ) : ∫ ξ : Vec2, F (-ξ) = ∫ ξ : Vec2, F ξ := by
  let L : Vec2 →ₗ[ℝ] Vec2 := (-1 : ℝ) • LinearMap.id
  have hdet : LinearMap.det L = 1 := by
    change LinearMap.det ((-1 : ℝ) • (LinearMap.id : Vec2 →ₗ[ℝ] Vec2)) = 1
    rw [LinearMap.det_smul, LinearMap.det_id]
    have hfin : Module.finrank ℝ Vec2 = 2 := by simp
    rw [hfin]; norm_num
  have hL : (fun ξ : Vec2 ↦ L ξ) = fun ξ ↦ -ξ := by funext ξ; simp [L]
  simpa [hdet, hL] using integral_linearMap_vec2 L (by rw [hdet]; norm_num) F

/-- Positive scalar dilation change of variables on `Vec2`. -/
theorem integral_smul_vec2 {r : ℝ} (hr : 0 < r) (F : Vec2 → ℂ) :
    ∫ ξ : Vec2, F (r • ξ) = ((r ^ 2)⁻¹ : ℂ) • ∫ ζ : Vec2, F ζ := by
  let L : Vec2 →ₗ[ℝ] Vec2 := r • LinearMap.id
  have hdet : LinearMap.det L = r ^ 2 := by
    change LinearMap.det (r • (LinearMap.id : Vec2 →ₗ[ℝ] Vec2)) = r ^ 2
    rw [LinearMap.det_smul, LinearMap.det_id]
    have hfin : Module.finrank ℝ Vec2 = 2 := by simp
    rw [hfin, mul_one]
  have hL : LinearMap.det L ≠ 0 := by rw [hdet]; exact pow_ne_zero 2 hr.ne'
  have habs : |(LinearMap.det L)⁻¹| = (r ^ 2)⁻¹ := by
    rw [hdet, abs_of_pos (inv_pos.mpr (pow_pos hr 2))]
  simpa [L, habs, Complex.real_smul] using integral_linearMap_vec2 L hL F

/-- Right-translation invariance of the 2D Lebesgue integral on `Vec2`. -/
theorem integral_sub_right_vec2 (c : Vec2) (F : Vec2 → ℂ) :
    ∫ ξ : Vec2, F (ξ - c) = ∫ ξ : Vec2, F ξ := by
  let e : Vec2 ≃ᵐ Vec2 := (Homeomorph.subRight c).toMeasurableEquiv
  have hmp : MeasurePreserving (fun ξ : Vec2 ↦ ξ - c) volume volume :=
    measurePreserving_sub_right volume c
  calc
    ∫ ξ : Vec2, F (ξ - c) = ∫ ξ : Vec2, F (e ξ) := rfl
    _ = ∫ ζ : Vec2, F ζ ∂(Measure.map e volume) := (e.measurableEmbedding.integral_map F).symm
    _ = ∫ ζ : Vec2, F ζ := by
        have he : (e : Vec2 → Vec2) = fun ξ ↦ ξ - c := rfl
        rw [he, hmp.map_eq]

private theorem B_symm_entry (Ω : KernelMatrices) : Ω.B 1 0 = Ω.B 0 1 := by
  have := congr_fun (congr_fun Ω.B_symm 0) 1; simpa using this

private theorem bilinForm_add_left (B : Matrix (Fin 2) (Fin 2) ℝ) (u v w : Vec2) :
    bilinForm B (u + v) w = bilinForm B u w + bilinForm B v w := by
  simp only [bilinForm_def, PiLp.add_apply]; ring

/-! ### Property 1: Conjugate-Covariance -/

/-- Parameter swap $\Omega' = (C, B, A, E, D)$ exchanging spatial and frequency chirp matrices. -/
@[expose] def conjSwapMatrices (Ω : KernelMatrices) : KernelMatrices where
  A := Ω.C; B := Ω.B; C := Ω.A; D := Ω.E; E := Ω.D
  B_symm := Ω.B_symm; B_det_ne_zero := Ω.B_det_ne_zero

@[simp] theorem conjSwapMatrices_B (Ω : KernelMatrices) : (conjSwapMatrices Ω).B = Ω.B := rfl

@[simp]
theorem conjSwapMatrices_chirpK (Ω : KernelMatrices) :
    (conjSwapMatrices Ω).chirpK = Ω.chirpM := rfl

@[simp]
theorem conjSwapMatrices_chirpM (Ω : KernelMatrices) :
    (conjSwapMatrices Ω).chirpM = Ω.chirpK := rfl

/-- Complex conjugation of the 2D-NSQPWD swaps the parameter pairs $(A, D) \leftrightarrow (C, E)$:
$\overline{\mathcal{W}_f^\Omega(\mathbf{x}, \boldsymbol{\omega})} =
\mathcal{W}_f^{\Omega'}(\mathbf{x}, \boldsymbol{\omega})$. -/
theorem star_nsqpwd (Ω : KernelMatrices) (f : Vec2 → ℂ) (x ω : Vec2) :
    star (nsqpwd Ω f x ω) = nsqpwd (conjSwapMatrices Ω) f x ω := by
  rw [nsqpwd_def, nsqpwd_def, star_mul', star_div₀, star_mul']
  change _ * starRingEnd ℂ (∫ ξ : Vec2, _) = _
  rw [← integral_conj]
  have hdet : star ((|Ω.B.det| : ℝ) : ℂ) = ((|Ω.B.det| : ℝ) : ℂ) := by simp [RCLike.star_def]
  have h2pi : star ((2 * Real.pi : ℂ) ^ 2) = (2 * Real.pi : ℂ) ^ 2 := by simp [RCLike.star_def]
  have hchirp : star (chirpC (Ω.chirpK - Ω.chirpM) ω) =
      chirpC ((conjSwapMatrices Ω).chirpK - (conjSwapMatrices Ω).chirpM) ω := by
    rw [star_chirpC, conjSwapMatrices_chirpK, conjSwapMatrices_chirpM, neg_sub]
  rw [hdet, h2pi, hchirp, conjSwapMatrices_B]
  congr 1
  rw [← integral_neg_vec2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  have h1 : x + (1 / 2 : ℝ) • (-ξ) = x - (1 / 2 : ℝ) • ξ := by module
  have h2 : x - (1 / 2 : ℝ) • (-ξ) = x + (1 / 2 : ℝ) • ξ := by module
  have hexp :
      star (Complex.exp (Complex.I * (bilinForm Ω.B ω (-ξ) : ℂ))) =
        Complex.exp (Complex.I * (bilinForm Ω.B ω ξ : ℂ)) := by
    have hb : bilinForm Ω.B ω (-ξ) = -bilinForm Ω.B ω ξ := by
      simp only [bilinForm_def, PiLp.neg_apply]; ring
    rw [RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, hb, Complex.ofReal_neg,
      map_neg, Complex.conj_ofReal]
    congr 1; ring
  dsimp only
  rw [← RCLike.star_def, h1, h2]
  simp only [chirpModM_apply, chirpModK_apply, conjSwapMatrices_chirpM, conjSwapMatrices_chirpK,
    star_mul', star_star, hexp]
  ring

/-! ### Property 2: Symmetry-Conjugation / Time-Reversal -/

/-- Parameter tuple $\Omega'' = (A, -B, C, D, E)$ with negated bilinear coupling matrix. -/
@[expose] def negCouplingMatrices (Ω : KernelMatrices) : KernelMatrices where
  A := Ω.A; B := -Ω.B; C := Ω.C; D := Ω.D; E := Ω.E
  B_symm := Ω.B_symm.neg
  B_det_ne_zero := by rw [Matrix.det_neg, Fintype.card_fin]; norm_num [Ω.B_det_ne_zero]

@[simp] theorem negCouplingMatrices_B (Ω : KernelMatrices) : (negCouplingMatrices Ω).B = -Ω.B := rfl

@[simp]
theorem negCouplingMatrices_chirpK (Ω : KernelMatrices) :
    (negCouplingMatrices Ω).chirpK = Ω.chirpK := rfl

@[simp]
theorem negCouplingMatrices_chirpM (Ω : KernelMatrices) :
    (negCouplingMatrices Ω).chirpM = Ω.chirpM := rfl

private theorem chirpC_neg_of_zero_linear {p : Fin 5 → ℝ} (hp3 : p 3 = 0) (hp4 : p 4 = 0)
    (v : Vec2) : chirpC p (-v) = chirpC p v := by
  simp only [chirpC_apply, quadPhase_def, PiLp.neg_apply, hp3, hp4]; congr 2; ring_nf

/-- Time-reversal identity $\mathcal{W}_{\check{f}}^\Omega(\mathbf{x}, \boldsymbol{\omega}) =
\mathcal{W}_f^{\Omega''}(-\mathbf{x}, \boldsymbol{\omega})$ under vanishing linear chirp
parameters $k_4 = k_5 = m_4 = m_5 = 0$. -/
theorem nsqpwd_timeReverse (Ω : KernelMatrices) (hk3 : Ω.chirpK 3 = 0) (hk4 : Ω.chirpK 4 = 0)
    (hm3 : Ω.chirpM 3 = 0) (hm4 : Ω.chirpM 4 = 0) (f : Vec2 → ℂ) (x ω : Vec2) :
    nsqpwd Ω (fun t ↦ f (-t)) x ω = nsqpwd (negCouplingMatrices Ω) f (-x) ω := by
  rw [nsqpwd_def, nsqpwd_def]
  have hdet : |(negCouplingMatrices Ω).B.det| = |Ω.B.det| := by
    rw [negCouplingMatrices_B, Matrix.det_neg, Fintype.card_fin]; norm_num
  rw [hdet, negCouplingMatrices_chirpK, negCouplingMatrices_chirpM]
  congr 1
  rw [← integral_neg_vec2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  have h1 : -(x + (1 / 2 : ℝ) • (-ξ)) = -x + (1 / 2 : ℝ) • ξ := by module
  have h2 : -(x - (1 / 2 : ℝ) • (-ξ)) = -x - (1 / 2 : ℝ) • ξ := by module
  have hcm : chirpC Ω.chirpM (x + (1 / 2 : ℝ) • (-ξ)) =
      chirpC Ω.chirpM (-x + (1 / 2 : ℝ) • ξ) := by
    rw [← chirpC_neg_of_zero_linear hm3 hm4 (-x + (1 / 2 : ℝ) • ξ), ← h1, neg_neg]
  have hck : chirpC Ω.chirpK (x - (1 / 2 : ℝ) • (-ξ)) =
      chirpC Ω.chirpK (-x - (1 / 2 : ℝ) • ξ) := by
    rw [← chirpC_neg_of_zero_linear hk3 hk4 (-x - (1 / 2 : ℝ) • ξ), ← h2, neg_neg]
  have hbilin : bilinForm Ω.B ω (-ξ) = bilinForm (negCouplingMatrices Ω).B ω ξ := by
    rw [negCouplingMatrices_B]; simp only [bilinForm_def, Matrix.neg_apply, PiLp.neg_apply]; ring
  simp only [chirpModM_apply, chirpModK_apply, negCouplingMatrices_chirpM,
    negCouplingMatrices_chirpK, h1, h2, hcm, hck, hbilin]

/-! ### Property 5: Time-Shift Covariance -/

/-- Inverse coupling entry $\tilde{b}_{11} = b_{11} / (b_{11} b_{22} - b_{12}^2)$. -/
noncomputable def invB11 (Ω : KernelMatrices) : ℝ :=
  Ω.B 0 0 / (Ω.B 0 0 * Ω.B 1 1 - Ω.B 0 1 ^ 2)

/-- Inverse coupling entry $\tilde{b}_{12} = b_{12} / (b_{11} b_{22} - b_{12}^2)$. -/
noncomputable def invB12 (Ω : KernelMatrices) : ℝ :=
  Ω.B 0 1 / (Ω.B 0 0 * Ω.B 1 1 - Ω.B 0 1 ^ 2)

/-- Inverse coupling entry $\tilde{b}_{22} = b_{22} / (b_{11} b_{22} - b_{12}^2)$. -/
noncomputable def invB22 (Ω : KernelMatrices) : ℝ :=
  Ω.B 1 1 / (Ω.B 0 0 * Ω.B 1 1 - Ω.B 0 1 ^ 2)

private theorem b_delta_ne_zero (Ω : KernelMatrices) :
    Ω.B 0 0 * Ω.B 1 1 - Ω.B 0 1 ^ 2 ≠ 0 := by
  have hdet : Ω.B.det = Ω.B 0 0 * Ω.B 1 1 - Ω.B 0 1 ^ 2 := by
    rw [Matrix.det_fin_two, B_symm_entry Ω, sq]
  rw [← hdet]; exact Ω.B_det_ne_zero

private theorem bilinForm_invB (Ω : KernelMatrices) (u₀ u₁ : ℝ) (ξ : Vec2) :
    bilinForm Ω.B
      (mkVec2 (invB22 Ω * u₀ - invB12 Ω * u₁) (-invB12 Ω * u₀ + invB11 Ω * u₁)) ξ =
      u₀ * ξ 0 + u₁ * ξ 1 := by
  have h10 := B_symm_entry Ω
  have hΔ := b_delta_ne_zero Ω
  simp only [bilinForm_def, h10, invB11, invB12, invB22, mkVec2_zero_coord, mkVec2_one_coord,
    div_eq_mul_inv]
  have hfactor :
      (Ω.B 1 1 * (Ω.B 0 0 * Ω.B 1 1 - Ω.B 0 1 ^ 2)⁻¹ * u₀ -
          Ω.B 0 1 * (Ω.B 0 0 * Ω.B 1 1 - Ω.B 0 1 ^ 2)⁻¹ * u₁) *
          (Ω.B 0 0 * ξ 0 + Ω.B 0 1 * ξ 1) +
        (-(Ω.B 0 1 * (Ω.B 0 0 * Ω.B 1 1 - Ω.B 0 1 ^ 2)⁻¹) * u₀ +
          Ω.B 0 0 * (Ω.B 0 0 * Ω.B 1 1 - Ω.B 0 1 ^ 2)⁻¹ * u₁) *
          (Ω.B 0 1 * ξ 0 + Ω.B 1 1 * ξ 1) =
      ((Ω.B 0 0 * Ω.B 1 1 - Ω.B 0 1 ^ 2) * (Ω.B 0 0 * Ω.B 1 1 - Ω.B 0 1 ^ 2)⁻¹) *
        (u₀ * ξ 0 + u₁ * ξ 1) := by ring
  rw [hfactor, mul_inv_cancel₀ hΔ, one_mul]

/-- Time-shift frequency-coupling matrix $P$ mapping a spatial shift $\mathbf{x}_0$ to its induced
frequency shift $\boldsymbol{\rho} = P\mathbf{x}_0$. -/
noncomputable def timeShiftFreqMatrix (Ω : KernelMatrices) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of
    ![![invB22 Ω * (Ω.chirpM 0 + Ω.chirpK 0) - invB12 Ω * ((Ω.chirpM 1 + Ω.chirpK 1) / 2),
        invB22 Ω * ((Ω.chirpM 1 + Ω.chirpK 1) / 2) - invB12 Ω * (Ω.chirpM 2 + Ω.chirpK 2)],
      ![-invB12 Ω * (Ω.chirpM 0 + Ω.chirpK 0) + invB11 Ω * ((Ω.chirpM 1 + Ω.chirpK 1) / 2),
        -invB12 Ω * ((Ω.chirpM 1 + Ω.chirpK 1) / 2) + invB11 Ω * (Ω.chirpM 2 + Ω.chirpK 2)]]

/-- Frequency offset $\boldsymbol{\rho} = P\,\mathbf{x}_0$ induced by a spatial translation
$\mathbf{x}_0$. -/
noncomputable def timeShiftFreqOffset (Ω : KernelMatrices) (x₀ : Vec2) : Vec2 :=
  mkVec2
    (timeShiftFreqMatrix Ω 0 0 * x₀ 0 + timeShiftFreqMatrix Ω 0 1 * x₀ 1)
    (timeShiftFreqMatrix Ω 1 0 * x₀ 0 + timeShiftFreqMatrix Ω 1 1 * x₀ 1)

/-- Symmetric quadratic-phase difference matrix $Q$ associated with $\mathbf{k} - \mathbf{m}$. -/
def phaseQuadMatrix (Ω : KernelMatrices) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of
    ![![2 * (Ω.chirpK 0 - Ω.chirpM 0), Ω.chirpK 1 - Ω.chirpM 1],
      ![Ω.chirpK 1 - Ω.chirpM 1, 2 * (Ω.chirpK 2 - Ω.chirpM 2)]]

/-- Linear-phase difference vector $\lambda = (k_4 - m_4, k_5 - m_5)^T$. -/
noncomputable def phaseLinVec (Ω : KernelMatrices) : Vec2 :=
  mkVec2 (Ω.chirpK 3 - Ω.chirpM 3) (Ω.chirpK 4 - Ω.chirpM 4)

/-- Phase prefactor $\nabla_1(\mathbf{x}, \boldsymbol{\omega})$ for spatial translation by
$\mathbf{x}_0$ (`\eqref{S3E9}`). -/
noncomputable def timeShiftPhaseFactor (Ω : KernelMatrices) (x ω x₀ : Vec2) : ℂ :=
  let ρ := timeShiftFreqOffset Ω x₀
  let Q := phaseQuadMatrix Ω
  let lam := phaseLinVec Ω
  chirpC (Ω.chirpM - Ω.chirpK) ρ * chirpC (Ω.chirpK - Ω.chirpM) x₀ *
    Complex.exp (-Complex.I * (bilinForm Q ω ρ : ℂ)) *
    Complex.exp (-Complex.I * ((bilinForm Q x x₀ + 2 * (lam 0 * x₀ 0 + lam 1 * x₀ 1) : ℝ) : ℂ))

private theorem chirpC_diff_shift (Ω : KernelMatrices) (ω t : Vec2) :
    chirpC (Ω.chirpM - Ω.chirpK) t *
      Complex.exp (-Complex.I * (bilinForm (phaseQuadMatrix Ω) ω t : ℂ)) *
      chirpC (Ω.chirpK - Ω.chirpM) (ω + t) =
    chirpC (Ω.chirpK - Ω.chirpM) ω := by
  simp only [chirpC_apply, ← Complex.exp_add]
  congr 1
  simp only [quadPhase_def, Pi.sub_apply, PiLp.add_apply, bilinForm_def, phaseQuadMatrix,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast; ring_nf

private theorem bilinForm_timeShiftFreqOffset (Ω : KernelMatrices) (x₀ ξ : Vec2) :
    bilinForm Ω.B (timeShiftFreqOffset Ω x₀) ξ =
      ((Ω.chirpM 0 + Ω.chirpK 0) * x₀ 0 + ((Ω.chirpM 1 + Ω.chirpK 1) / 2) * x₀ 1) * ξ 0 +
      (((Ω.chirpM 1 + Ω.chirpK 1) / 2) * x₀ 0 + (Ω.chirpM 2 + Ω.chirpK 2) * x₀ 1) * ξ 1 := by
  have hts : timeShiftFreqOffset Ω x₀ =
      mkVec2
        (invB22 Ω * ((Ω.chirpM 0 + Ω.chirpK 0) * x₀ 0 +
          ((Ω.chirpM 1 + Ω.chirpK 1) / 2) * x₀ 1) -
          invB12 Ω * (((Ω.chirpM 1 + Ω.chirpK 1) / 2) * x₀ 0 +
          (Ω.chirpM 2 + Ω.chirpK 2) * x₀ 1))
        (-invB12 Ω * ((Ω.chirpM 0 + Ω.chirpK 0) * x₀ 0 +
          ((Ω.chirpM 1 + Ω.chirpK 1) / 2) * x₀ 1) +
          invB11 Ω * (((Ω.chirpM 1 + Ω.chirpK 1) / 2) * x₀ 0 +
          (Ω.chirpM 2 + Ω.chirpK 2) * x₀ 1)) := by
    apply vec2_ext <;>
    · simp only [timeShiftFreqOffset, timeShiftFreqMatrix, mkVec2_zero_coord, mkVec2_one_coord,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
  rw [hts]; exact bilinForm_invB Ω _ _ ξ

/-- Spatial-shift covariance of the 2D-NSQPWD:
$\mathcal{W}_{f(\cdot - \mathbf{x}_0)}^\Omega(\mathbf{x}, \boldsymbol{\omega}) =
\nabla_1(\mathbf{x}, \boldsymbol{\omega})\,\mathcal{W}_f^\Omega(\mathbf{x} - \mathbf{x}_0,
\boldsymbol{\omega} + P\mathbf{x}_0)$. -/
theorem nsqpwd_timeShift (Ω : KernelMatrices) (f : Vec2 → ℂ) (x ω x₀ : Vec2) :
    nsqpwd Ω (fun t ↦ f (t - x₀)) x ω =
      timeShiftPhaseFactor Ω x ω x₀ * nsqpwd Ω f (x - x₀) (ω + timeShiftFreqOffset Ω x₀) := by
  rw [nsqpwd_def, nsqpwd_def, timeShiftPhaseFactor]
  dsimp only
  let ρ := timeShiftFreqOffset Ω x₀
  let φ : ℝ := bilinForm (phaseQuadMatrix Ω) x x₀ +
    2 * (phaseLinVec Ω 0 * x₀ 0 + phaseLinVec Ω 1 * x₀ 1)
  have hpref :
      (((|Ω.B.det| : ℝ) : ℂ) * chirpC (Ω.chirpK - Ω.chirpM) ω / ((2 * Real.pi : ℂ) ^ 2)) =
        (chirpC (Ω.chirpM - Ω.chirpK) ρ *
          Complex.exp (-Complex.I * (bilinForm (phaseQuadMatrix Ω) ω ρ : ℂ))) *
        (((|Ω.B.det| : ℝ) : ℂ) * chirpC (Ω.chirpK - Ω.chirpM) (ω + ρ) /
          ((2 * Real.pi : ℂ) ^ 2)) := by
    rw [← chirpC_diff_shift Ω ω ρ]; ring
  have hconst :
      ∫ ξ : Vec2, chirpModM Ω (fun t ↦ f (t - x₀)) (x + (1 / 2 : ℝ) • ξ) *
        star (chirpModK Ω (fun t ↦ f (t - x₀)) (x - (1 / 2 : ℝ) • ξ)) *
        Complex.exp (Complex.I * (bilinForm Ω.B ω ξ : ℂ)) =
      (chirpC (Ω.chirpK - Ω.chirpM) x₀ * Complex.exp (-Complex.I * (φ : ℂ))) *
      ∫ ξ : Vec2, chirpModM Ω f ((x - x₀) + (1 / 2 : ℝ) • ξ) *
        star (chirpModK Ω f ((x - x₀) - (1 / 2 : ℝ) • ξ)) *
        Complex.exp (Complex.I * (bilinForm Ω.B (ω + ρ) ξ : ℂ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    have hs1 : (x + (1 / 2 : ℝ) • ξ) - x₀ = (x - x₀) + (1 / 2 : ℝ) • ξ := by module
    have hs2 : (x - (1 / 2 : ℝ) • ξ) - x₀ = (x - x₀) - (1 / 2 : ℝ) • ξ := by module
    have hreal :
        quadPhase Ω.chirpM (x + (1 / 2 : ℝ) • ξ) - quadPhase Ω.chirpK (x - (1 / 2 : ℝ) • ξ) +
          bilinForm Ω.B ω ξ =
        (quadPhase (Ω.chirpK - Ω.chirpM) x₀ - φ) +
        (quadPhase Ω.chirpM ((x - x₀) + (1 / 2 : ℝ) • ξ) -
          quadPhase Ω.chirpK ((x - x₀) - (1 / 2 : ℝ) • ξ) + bilinForm Ω.B (ω + ρ) ξ) := by
      rw [bilinForm_add_left, bilinForm_timeShiftFreqOffset]
      simp only [φ, quadPhase_def, Pi.sub_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
        smul_eq_mul, bilinForm_def, phaseQuadMatrix, phaseLinVec, mkVec2_zero_coord,
        mkVec2_one_coord, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hinner :
        chirpC Ω.chirpM (x + (1 / 2 : ℝ) • ξ) * chirpC (-Ω.chirpK) (x - (1 / 2 : ℝ) • ξ) *
          Complex.exp (Complex.I * (bilinForm Ω.B ω ξ : ℂ)) =
        (chirpC (Ω.chirpK - Ω.chirpM) x₀ * Complex.exp (-Complex.I * (φ : ℂ))) *
        (chirpC Ω.chirpM ((x - x₀) + (1 / 2 : ℝ) • ξ) *
          chirpC (-Ω.chirpK) ((x - x₀) - (1 / 2 : ℝ) • ξ) *
          Complex.exp (Complex.I * (bilinForm Ω.B (ω + ρ) ξ : ℂ))) := by
      simp only [chirpC_apply, quadPhase_neg_param, ← Complex.exp_add]
      congr 1
      have hcast :
          ((quadPhase Ω.chirpM (x + (1 / 2 : ℝ) • ξ) -
              quadPhase Ω.chirpK (x - (1 / 2 : ℝ) • ξ) + bilinForm Ω.B ω ξ : ℝ) : ℂ) =
            (((quadPhase (Ω.chirpK - Ω.chirpM) x₀ - φ) +
              (quadPhase Ω.chirpM ((x - x₀) + (1 / 2 : ℝ) • ξ) -
                quadPhase Ω.chirpK ((x - x₀) - (1 / 2 : ℝ) • ξ) +
                bilinForm Ω.B (ω + ρ) ξ) : ℝ) : ℂ) := congrArg Complex.ofReal hreal
      push_cast at hcast; push_cast
      linear_combination Complex.I * hcast
    simp only [chirpModM_apply, chirpModK_apply, hs1, hs2, star_mul', star_chirpC]
    linear_combination
      (f ((x - x₀) + (1 / 2 : ℝ) • ξ) * star (f ((x - x₀) - (1 / 2 : ℝ) • ξ))) * hinner
  rw [hpref, hconst]; ring

/-! ### Property 6: Frequency-Shift Covariance -/

/-- Frequency shift offset $\mathbf{t} = B^{-1}\boldsymbol{\omega}_0$ induced by modulation
$\exp(i\boldsymbol{\omega}_0^T \mathbf{x})$. -/
noncomputable def freqShiftOffset (Ω : KernelMatrices) (ω₀ : Vec2) : Vec2 :=
  mkVec2 (invB22 Ω * ω₀ 0 - invB12 Ω * ω₀ 1) (-invB12 Ω * ω₀ 0 + invB11 Ω * ω₀ 1)

/-- Phase prefactor $\mathcal{C}_{\mathbf{m}-\mathbf{k}}(\mathbf{t})
\exp(-i\boldsymbol{\omega}^T Q \mathbf{t})$ for frequency modulation. -/
noncomputable def freqShiftPhaseFactor (Ω : KernelMatrices) (ω t : Vec2) : ℂ :=
  chirpC (Ω.chirpM - Ω.chirpK) t *
    Complex.exp (-Complex.I * (bilinForm (phaseQuadMatrix Ω) ω t : ℂ))

/-- Frequency-shift covariance of the 2D-NSQPWD:
$\mathcal{W}_{f(\cdot)e^{i\boldsymbol{\omega}_0^T \cdot}}^\Omega(\mathbf{x}, \boldsymbol{\omega})
= \mathcal{C}_{\mathbf{m}-\mathbf{k}}(\mathbf{t})\,e^{-i\boldsymbol{\omega}^T Q \mathbf{t}}\,
\mathcal{W}_f^\Omega(\mathbf{x}, \boldsymbol{\omega} + \mathbf{t})$ where
$\mathbf{t} = B^{-1}\boldsymbol{\omega}_0$. -/
theorem nsqpwd_freqShift (Ω : KernelMatrices) (f : Vec2 → ℂ) (x ω ω₀ : Vec2) :
    nsqpwd Ω (fun t ↦ f t * Complex.exp (Complex.I * ((ω₀ 0 * t 0 + ω₀ 1 * t 1 : ℝ) : ℂ))) x ω =
      freqShiftPhaseFactor Ω ω (freqShiftOffset Ω ω₀) *
        nsqpwd Ω f x (ω + freqShiftOffset Ω ω₀) := by
  rw [nsqpwd_def, nsqpwd_def, freqShiftPhaseFactor]
  have hpref :
      (((|Ω.B.det| : ℝ) : ℂ) * chirpC (Ω.chirpK - Ω.chirpM) ω / ((2 * Real.pi : ℂ) ^ 2)) =
        (chirpC (Ω.chirpM - Ω.chirpK) (freqShiftOffset Ω ω₀) *
          Complex.exp (-Complex.I * (bilinForm (phaseQuadMatrix Ω) ω
            (freqShiftOffset Ω ω₀) : ℂ))) *
        (((|Ω.B.det| : ℝ) : ℂ) * chirpC (Ω.chirpK - Ω.chirpM) (ω + freqShiftOffset Ω ω₀) /
          ((2 * Real.pi : ℂ) ^ 2)) := by
    rw [← chirpC_diff_shift Ω ω (freqShiftOffset Ω ω₀)]; ring
  rw [hpref, mul_assoc]
  congr 1; congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  simp only [chirpModM_apply, chirpModK_apply, star_mul', RCLike.star_def, ← Complex.exp_conj]
  have hreal :
      (ω₀ 0 * (x + (1 / 2 : ℝ) • ξ) 0 + ω₀ 1 * (x + (1 / 2 : ℝ) • ξ) 1) -
        (ω₀ 0 * (x - (1 / 2 : ℝ) • ξ) 0 + ω₀ 1 * (x - (1 / 2 : ℝ) • ξ) 1) +
        bilinForm Ω.B ω ξ =
      bilinForm Ω.B (ω + freqShiftOffset Ω ω₀) ξ := by
    rw [bilinForm_add_left, freqShiftOffset, bilinForm_invB Ω (ω₀ 0) (ω₀ 1) ξ]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hexp :
      Complex.exp (Complex.I * ((ω₀ 0 * (x + (1 / 2 : ℝ) • ξ) 0 +
          ω₀ 1 * (x + (1 / 2 : ℝ) • ξ) 1 : ℝ) : ℂ)) *
        Complex.exp ((starRingEnd ℂ) (Complex.I * ((ω₀ 0 * (x - (1 / 2 : ℝ) • ξ) 0 +
          ω₀ 1 * (x - (1 / 2 : ℝ) • ξ) 1 : ℝ) : ℂ))) *
        Complex.exp (Complex.I * (bilinForm Ω.B ω ξ : ℂ)) =
      Complex.exp (Complex.I * (bilinForm Ω.B (ω + freqShiftOffset Ω ω₀) ξ : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    have hcast :
        (((ω₀ 0 * (x + (1 / 2 : ℝ) • ξ) 0 + ω₀ 1 * (x + (1 / 2 : ℝ) • ξ) 1) -
            (ω₀ 0 * (x - (1 / 2 : ℝ) • ξ) 0 + ω₀ 1 * (x - (1 / 2 : ℝ) • ξ) 1) +
            bilinForm Ω.B ω ξ : ℝ) : ℂ) =
          (bilinForm Ω.B (ω + freqShiftOffset Ω ω₀) ξ : ℂ) := congrArg Complex.ofReal hreal
    push_cast at hcast; push_cast
    linear_combination Complex.I * hcast
  linear_combination (f (x + (1 / 2 : ℝ) • ξ) * chirpC Ω.chirpM (x + (1 / 2 : ℝ) • ξ) *
    ((starRingEnd ℂ) (f (x - (1 / 2 : ℝ) • ξ)) *
      (starRingEnd ℂ) (chirpC Ω.chirpK (x - (1 / 2 : ℝ) • ξ)))) * hexp

/-! ### Property 7: Association with the 2D-STFT -/

/-- Inverse negated coupling vector $\tilde{B}\boldsymbol{\omega} = -B^{-1}\boldsymbol{\omega}$. -/
noncomputable def invNegCouplingVec (Ω : KernelMatrices) (ω : Vec2) : Vec2 :=
  mkVec2 (-invB22 Ω * ω 0 + invB12 Ω * ω 1) (invB12 Ω * ω 0 - invB11 Ω * ω 1)

private theorem bilinForm_invNegCouplingVec (Ω : KernelMatrices) (ω v : Vec2) :
    bilinForm Ω.B (invNegCouplingVec Ω ω) v = -(ω 0 * v 0 + ω 1 * v 1) := by
  have hneg : invNegCouplingVec Ω ω =
      mkVec2 (invB22 Ω * (-ω 0) - invB12 Ω * (-ω 1))
        (-invB12 Ω * (-ω 0) + invB11 Ω * (-ω 1)) := by
    apply vec2_ext <;>
      · simp only [invNegCouplingVec, mkVec2_zero_coord, mkVec2_one_coord]; ring
  rw [hneg, bilinForm_invB]; ring

/-- Prefactor $4\,\nabla_2(\mathbf{x}, \boldsymbol{\omega})$ relating the 2D-NSQPWD at
$(\tfrac{1}{2}\mathbf{x}, \tilde{B}\boldsymbol{\omega})$ to the 2D-STFT (incorporating the
two-dimensional Jacobian factor $2^2 = 4$ from $\boldsymbol{\xi} = 2(\tilde{\mathbf{x}} -
\mathbf{x}_c)$). -/
noncomputable def stftPrefactor (Ω : KernelMatrices) (x ω : Vec2) : ℂ :=
  4 * (((|Ω.B.det| : ℝ) : ℂ) * chirpC Ω.chirpM x *
    chirpC (Ω.chirpK - Ω.chirpM) (invNegCouplingVec Ω ω) / ((2 * Real.pi : ℂ) ^ 2))

/-- Signal-dependent STFT window $g_{\mathbf{x}, \boldsymbol{\omega}}(\mathbf{y})$ evaluated at
spatial center $\mathbf{x}_c = \tfrac{1}{2}\mathbf{x}$ and transformed frequency
$\tilde{B}\boldsymbol{\omega}$. -/
noncomputable def stftWindow (Ω : KernelMatrices) (f : Vec2 → ℂ) (x ω y : Vec2) : ℂ :=
  star (chirpModK Ω f (-y)) * chirpC Ω.chirpM y *
    Complex.exp (-Complex.I * (((-4 * Ω.chirpM 0 * ((1 / 2 : ℝ) * x 0) -
        2 * Ω.chirpM 1 * ((1 / 2 : ℝ) * x 1)) * y 0 +
      (-2 * Ω.chirpM 1 * ((1 / 2 : ℝ) * x 0) -
        4 * Ω.chirpM 2 * ((1 / 2 : ℝ) * x 1)) * y 1 : ℝ) : ℂ)) *
    Complex.exp (Complex.I * (bilinForm Ω.B (invNegCouplingVec Ω ω) y : ℂ))

/-- Representation of $\mathcal{W}_f^\Omega(\tfrac{1}{2}\mathbf{x}, -B^{-1}\boldsymbol{\omega})$
as a 2D-STFT $S_{f, g_{\mathbf{x},\boldsymbol{\omega}}}(\mathbf{x}, \boldsymbol{\omega})$ with
prefactor $4\,\nabla_2(\mathbf{x}, \boldsymbol{\omega})$. -/
theorem nsqpwd_eq_stft2D (Ω : KernelMatrices) (f : Vec2 → ℂ) (x ω : Vec2) :
    nsqpwd Ω f ((1 / 2 : ℝ) • x) (invNegCouplingVec Ω ω) =
      stftPrefactor Ω x ω * stft2D f (stftWindow Ω f x ω) x ω := by
  rw [nsqpwd_def, stft2D_def, stftPrefactor]
  have hsmul := integral_smul_vec2 (by norm_num : (0 : ℝ) < 2)
    (fun ξ : Vec2 ↦ chirpModM Ω f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • ξ) *
      star (chirpModK Ω f ((1 / 2 : ℝ) • x - (1 / 2 : ℝ) • ξ)) *
      Complex.exp (Complex.I * (bilinForm Ω.B (invNegCouplingVec Ω ω) ξ : ℂ)))
  have hscale :
      (∫ ξ : Vec2, chirpModM Ω f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • ξ) *
        star (chirpModK Ω f ((1 / 2 : ℝ) • x - (1 / 2 : ℝ) • ξ)) *
        Complex.exp (Complex.I * (bilinForm Ω.B (invNegCouplingVec Ω ω) ξ : ℂ))) =
      4 * ∫ ζ : Vec2, chirpModM Ω f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • ((2 : ℝ) • ζ)) *
        star (chirpModK Ω f ((1 / 2 : ℝ) • x - (1 / 2 : ℝ) • ((2 : ℝ) • ζ))) *
        Complex.exp (Complex.I * (bilinForm Ω.B (invNegCouplingVec Ω ω) ((2 : ℝ) • ζ) : ℂ)) := by
    rw [hsmul, smul_eq_mul, ← mul_assoc]; norm_num
  have hshift :
      ∫ ζ : Vec2, chirpModM Ω f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • ((2 : ℝ) • ζ)) *
        star (chirpModK Ω f ((1 / 2 : ℝ) • x - (1 / 2 : ℝ) • ((2 : ℝ) • ζ))) *
        Complex.exp (Complex.I * (bilinForm Ω.B (invNegCouplingVec Ω ω) ((2 : ℝ) • ζ) : ℂ)) =
      chirpC Ω.chirpM x * ∫ ξ : Vec2, f ξ * stftWindow Ω f x ω (ξ - x) *
        Complex.exp (-Complex.I * ((ω 0 * ξ 0 + ω 1 * ξ 1 : ℝ) : ℂ)) := by
    rw [← integral_sub_right_vec2 ((1 / 2 : ℝ) • x), ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    have ha1 : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • ((2 : ℝ) • (ξ - (1 / 2 : ℝ) • x)) = ξ := by module
    have ha2 : (1 / 2 : ℝ) • x - (1 / 2 : ℝ) • ((2 : ℝ) • (ξ - (1 / 2 : ℝ) • x)) = -(ξ - x) := by
      module
    let ψ : ℝ := (-4 * Ω.chirpM 0 * ((1 / 2 : ℝ) * x 0) -
        2 * Ω.chirpM 1 * ((1 / 2 : ℝ) * x 1)) * (ξ - x) 0 +
      (-2 * Ω.chirpM 1 * ((1 / 2 : ℝ) * x 0) -
        4 * Ω.chirpM 2 * ((1 / 2 : ℝ) * x 1)) * (ξ - x) 1
    simp only [chirpModM_apply, chirpModK_apply, stftWindow, ha1, ha2]
    have hreal :
        quadPhase Ω.chirpM ξ +
          bilinForm Ω.B (invNegCouplingVec Ω ω) ((2 : ℝ) • (ξ - (1 / 2 : ℝ) • x)) =
        quadPhase Ω.chirpM x + quadPhase Ω.chirpM (ξ - x) - ψ +
          bilinForm Ω.B (invNegCouplingVec Ω ω) (ξ - x) - (ω 0 * ξ 0 + ω 1 * ξ 1) := by
      rw [bilinForm_invNegCouplingVec, bilinForm_invNegCouplingVec]
      simp only [ψ, quadPhase_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hphase :
        chirpC Ω.chirpM ξ * Complex.exp (Complex.I *
            (bilinForm Ω.B (invNegCouplingVec Ω ω) ((2 : ℝ) • (ξ - (1 / 2 : ℝ) • x)) : ℂ)) =
        chirpC Ω.chirpM x * (chirpC Ω.chirpM (ξ - x) *
          Complex.exp (-Complex.I * (ψ : ℂ)) *
          Complex.exp (Complex.I * (bilinForm Ω.B (invNegCouplingVec Ω ω) (ξ - x) : ℂ)) *
          Complex.exp (-Complex.I * ((ω 0 * ξ 0 + ω 1 * ξ 1 : ℝ) : ℂ))) := by
      simp only [chirpC_apply, ← Complex.exp_add]
      congr 1
      have hcast :
          ((quadPhase Ω.chirpM ξ + bilinForm Ω.B (invNegCouplingVec Ω ω)
              ((2 : ℝ) • (ξ - (1 / 2 : ℝ) • x)) : ℝ) : ℂ) =
            ((quadPhase Ω.chirpM x + quadPhase Ω.chirpM (ξ - x) - ψ +
              bilinForm Ω.B (invNegCouplingVec Ω ω) (ξ - x) -
              (ω 0 * ξ 0 + ω 1 * ξ 1) : ℝ) : ℂ) := congrArg Complex.ofReal hreal
      push_cast at hcast; push_cast
      linear_combination Complex.I * hcast
    linear_combination (f ξ * star (f (-(ξ - x)) * chirpC Ω.chirpK (-(ξ - x)))) * hphase
  rw [hscale, hshift]; ring

/-! ### Property 8: Dilation Property -/

/-- $L^2$-normalized 2D dilation operator $(D_r f)(\mathbf{x}) = \sqrt{r}\,f(r\mathbf{x})$. -/
@[expose] noncomputable def dilate2D (r : ℝ) (f : Vec2 → ℂ) (x : Vec2) : ℂ :=
  (Real.sqrt r : ℂ) * f (r • x)

theorem dilate2D_def (r : ℝ) (f : Vec2 → ℂ) (x : Vec2) :
    dilate2D r f x = (Real.sqrt r : ℂ) * f (r • x) := rfl

/-- Parameter rescaling $\Omega_r = (r^2 A, B, r^2 C, r D, r E)$. -/
@[expose] def dilateKernelMatrices (Ω : KernelMatrices) (r : ℝ) : KernelMatrices where
  A := (r ^ 2) • Ω.A; B := Ω.B; C := (r ^ 2) • Ω.C; D := r • Ω.D; E := r • Ω.E
  B_symm := Ω.B_symm; B_det_ne_zero := Ω.B_det_ne_zero

@[simp]
theorem dilateKernelMatrices_B (Ω : KernelMatrices) (r : ℝ) :
    (dilateKernelMatrices Ω r).B = Ω.B := rfl

private theorem quadPhase_dilate_chirpK (Ω : KernelMatrices) (r : ℝ) (v : Vec2) :
    quadPhase (dilateKernelMatrices Ω r).chirpK v = quadPhase Ω.chirpK (r • v) := by
  simp only [quadPhase_def, KernelMatrices.chirpK_def, dilateKernelMatrices, Matrix.smul_apply,
    smul_eq_mul, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring_nf

private theorem quadPhase_dilate_chirpM (Ω : KernelMatrices) (r : ℝ) (v : Vec2) :
    quadPhase (dilateKernelMatrices Ω r).chirpM v = quadPhase Ω.chirpM (r • v) := by
  simp only [quadPhase_def, KernelMatrices.chirpM_def, dilateKernelMatrices, Matrix.smul_apply,
    smul_eq_mul, PiLp.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring_nf

/-- Parameter-rescaled dilation identity: for arbitrary $\Omega$ and $r > 0$,
$\mathcal{W}_{D_r f}^{\Omega_r}(\mathbf{x}, \boldsymbol{\omega})\,
\mathcal{C}_{\mathbf{k}-\mathbf{m}}(r^{-1}\boldsymbol{\omega}) =
r^{-1}\,\mathcal{C}_{\mathbf{k}-\mathbf{m}}(r\boldsymbol{\omega})\,
\mathcal{W}_f^\Omega(r\mathbf{x}, r^{-1}\boldsymbol{\omega})$. -/
theorem nsqpwd_dilation_rescaled (Ω : KernelMatrices) (f : Vec2 → ℂ) {r : ℝ} (hr : 0 < r)
    (x ω : Vec2) :
    nsqpwd (dilateKernelMatrices Ω r) (dilate2D r f) x ω *
        chirpC (Ω.chirpK - Ω.chirpM) (r⁻¹ • ω) =
      (r : ℂ)⁻¹ * chirpC (Ω.chirpK - Ω.chirpM) (r • ω) *
        nsqpwd Ω f (r • x) (r⁻¹ • ω) := by
  rw [nsqpwd_def, nsqpwd_def, dilateKernelMatrices_B]
  have houter :
      chirpC ((dilateKernelMatrices Ω r).chirpK - (dilateKernelMatrices Ω r).chirpM) ω =
        chirpC (Ω.chirpK - Ω.chirpM) (r • ω) := by
    simp only [chirpC_apply, quadPhase_sub_param, quadPhase_dilate_chirpK, quadPhase_dilate_chirpM]
  rw [houter]
  have hsmul := integral_smul_vec2 (inv_pos.mpr hr)
    (fun ξ : Vec2 ↦ chirpModM (dilateKernelMatrices Ω r) (dilate2D r f) (x + (1 / 2 : ℝ) • ξ) *
      star (chirpModK (dilateKernelMatrices Ω r) (dilate2D r f) (x - (1 / 2 : ℝ) • ξ)) *
      Complex.exp (Complex.I * (bilinForm Ω.B ω ξ : ℂ)))
  have hpow : (((r⁻¹ : ℝ) ^ 2)⁻¹ : ℂ) = (r ^ 2 : ℂ) := by
    push_cast; rw [inv_pow, inv_inv]
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hsmul_inv :
      (∫ ζ : Vec2, chirpModM (dilateKernelMatrices Ω r) (dilate2D r f) (x + (1 / 2 : ℝ) • ζ) *
        star (chirpModK (dilateKernelMatrices Ω r) (dilate2D r f) (x - (1 / 2 : ℝ) • ζ)) *
        Complex.exp (Complex.I * (bilinForm Ω.B ω ζ : ℂ))) =
      ((r ^ 2)⁻¹ : ℂ) *
        ∫ ξ : Vec2, chirpModM (dilateKernelMatrices Ω r) (dilate2D r f)
          (x + (1 / 2 : ℝ) • (r⁻¹ • ξ)) *
          star (chirpModK (dilateKernelMatrices Ω r) (dilate2D r f)
            (x - (1 / 2 : ℝ) • (r⁻¹ • ξ))) *
          Complex.exp (Complex.I * (bilinForm Ω.B ω (r⁻¹ • ξ) : ℂ)) := by
    rw [hsmul, smul_eq_mul, hpow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hr0), one_mul]
  have hscale :
      (∫ ξ : Vec2, chirpModM (dilateKernelMatrices Ω r) (dilate2D r f) (x + (1 / 2 : ℝ) • ξ) *
        star (chirpModK (dilateKernelMatrices Ω r) (dilate2D r f) (x - (1 / 2 : ℝ) • ξ)) *
        Complex.exp (Complex.I * (bilinForm Ω.B ω ξ : ℂ))) =
      ((r ^ 2)⁻¹ : ℂ) *
        ∫ ζ : Vec2,
          (r : ℂ) * (chirpModM Ω f (r • x + (1 / 2 : ℝ) • ζ) *
            star (chirpModK Ω f (r • x - (1 / 2 : ℝ) • ζ)) *
            Complex.exp (Complex.I * (bilinForm Ω.B (r⁻¹ • ω) ζ : ℂ))) := by
    rw [hsmul_inv]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
    have ha1 : r • (x + (1 / 2 : ℝ) • (r⁻¹ • ζ)) = r • x + (1 / 2 : ℝ) • ζ := by
      rw [smul_add, smul_comm, smul_smul, smul_smul, mul_assoc, mul_inv_cancel₀ hr.ne', mul_one]
    have ha2 : r • (x - (1 / 2 : ℝ) • (r⁻¹ • ζ)) = r • x - (1 / 2 : ℝ) • ζ := by
      rw [smul_sub, smul_comm, smul_smul, smul_smul, mul_assoc, mul_inv_cancel₀ hr.ne', mul_one]
    have hsqrt : (Real.sqrt r : ℂ) * star (Real.sqrt r : ℂ) = (r : ℂ) := by
      rw [RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hr.le]
    have hbilin : bilinForm Ω.B ω (r⁻¹ • ζ) = bilinForm Ω.B (r⁻¹ • ω) ζ := by
      simp only [bilinForm_def, PiLp.smul_apply, smul_eq_mul]; ring
    simp only [chirpModM_apply, chirpModK_apply, dilate2D_def, chirpC_apply,
      quadPhase_dilate_chirpM, quadPhase_dilate_chirpK, ha1, ha2, hbilin, star_mul']
    linear_combination (f (r • x + (1 / 2 : ℝ) • ζ) *
      Complex.exp (Complex.I * (quadPhase Ω.chirpM (r • x + (1 / 2 : ℝ) • ζ) : ℂ)) *
      (star (f (r • x - (1 / 2 : ℝ) • ζ)) *
        star (Complex.exp (Complex.I * (quadPhase Ω.chirpK (r • x - (1 / 2 : ℝ) • ζ) : ℂ)))) *
      Complex.exp (Complex.I * (bilinForm Ω.B (r⁻¹ • ω) ζ : ℂ))) * hsqrt
  rw [hscale, integral_const_mul]
  field_simp [hr0]

/-- Dilation identity under vanishing chirp parameters $\mathbf{k} = \mathbf{m} = 0$: for
$D_r f(\mathbf{x}) = \sqrt{r}\,f(r\mathbf{x})$ with $r > 0$,
$\mathcal{W}_{D_r f}^\Omega(\mathbf{x}, \boldsymbol{\omega}) =
r^{-1}\,\mathcal{W}_f^\Omega(r\mathbf{x}, r^{-1}\boldsymbol{\omega})$. -/
theorem nsqpwd_dilation_zero_chirp (Ω : KernelMatrices) (hk : Ω.chirpK = 0) (hm : Ω.chirpM = 0)
    (f : Vec2 → ℂ) {r : ℝ} (hr : 0 < r) (x ω : Vec2) :
    nsqpwd Ω (dilate2D r f) x ω = (r : ℂ)⁻¹ * nsqpwd Ω f (r • x) (r⁻¹ • ω) := by
  have hnsq : nsqpwd (dilateKernelMatrices Ω r) = nsqpwd Ω := by
    ext g u v
    simp only [nsqpwd_def, chirpModM_apply, chirpModK_apply, chirpC_apply, quadPhase_sub_param,
      quadPhase_dilate_chirpK, quadPhase_dilate_chirpM, hk, hm, quadPhase_zero_param,
      dilateKernelMatrices_B]
  have h := nsqpwd_dilation_rescaled Ω f hr x ω
  rw [hnsq, hk, hm, sub_zero, chirpC_zero_param, chirpC_zero_param, mul_one, mul_one] at h
  exact h

end Papers.arxiv_2509_19310
