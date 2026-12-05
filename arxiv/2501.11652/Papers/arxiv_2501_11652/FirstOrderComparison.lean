module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Alberto Cabada and Paula Cambeses-Franco, "Reflection equation with piecewise constant
   arguments", arXiv:2501.11652 (v2), https://arxiv.org/abs/2501.11652. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2501_11652.Comparison

/-!
# First-Order (`n = 1`) Specializations of Sections 4.1–4.2

This module defines `IsParamBVPSystem`, embeds it into the general `n`-th order framework
`IsGeneralParamBVPSystem 1` (`IsParamBVPSystem.toGeneral`), and records the first-order (`n = 1`)
specializations of all parameter-variation, monotonicity, sign-separation, and fixed-point boundary
theorems from `Comparison.lean`.

## Main declarations

- `Papers.arxiv_2501_11652.IsParamBVPSystem`, `IsParamBVPSystem.toGeneral`: first-order (`n = 1`)
  parameter-dependent reflection-piecewise BVP system and its coercion into
  `IsGeneralParamBVPSystem 1`.
- `Papers.arxiv_2501_11652.greenKernel_firstOrder_param_variation_ae`,
  `greenKernel_firstOrder_param_variation_of_continuousAt`,
  `greenKernel_firstOrder_param_variation_of_tendsto_right`,
  `greenKernel_firstOrder_strictAnti_in_M_of_pos`, `greenKernel_firstOrder_strictAnti_in_M_of_neg`,
  `param_lt_of_firstOrder_greenKernel_neg_pos_M`,
  `greenKernel_firstOrder_strictAnti_in_m_of_pos`, `greenKernel_firstOrder_strictAnti_in_m_of_neg`,
  `param_lt_of_firstOrder_greenKernel_neg_pos_m`: first-order specializations of Section 4.1.
- `Papers.arxiv_2501_11652.param_eq_of_isParamBVPSystem`, `fixedPointOp_firstOrder_eq_of_zero`,
  `fixedPointOp_firstOrder_indep_of_zero`, `param_eq_firstOrder_fixedPointOpZero_sub`,
  `hasDerivAt_firstOrder_fixedPointOpZero_fst_zero`,
  `hasDerivAt_firstOrder_fixedPointOpZero_snd_zero`, `isGLB_firstOrder_fixedPoint_guarded`,
  `isGLB_firstOrder_fixedPoint_guarded_inf`: first-order specializations of Section 4.2.

## Source correspondence

Formalized from `arXiv:2501.11652v2` (`Artigo-reflection-piecewise-periodico-v2.tex`), Sections
4.1–4.2 (compiled lines 489–805), specialized at `n = 1` via `Comparison.lean`.
-/

open MeasureTheory Set Filter Topology
open scoped Function

namespace Papers.arxiv_2501_11652

public section

/-- First-order (`n = 1`) specialization of a parameter-dependent reflection-piecewise BVP
`v'(t) + a₀(t) v(t) + m v(-t) + M v([t]) = σ(t)` a.e. on `[-T, T]`, `V_0(v) = 0`, represented by
Green's kernel `H` on `[-T, T]`. -/
structure IsParamBVPSystem (a₀ : ℝ → ℝ) (α₀ β₀ : ℝ) (T m M : ℝ)
    (H : ℝ → ℝ → ℝ) : Prop where
  /-- Half-interval positivity `0 < T`. -/
  hT : 0 < T
  /-- Boundedness of `H` on `[-T, T] × [-T, T]`. -/
  bdd : ∃ C : ℝ, ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, |H t s| ≤ C
  /-- Product measurability of `H` on `[-T, T] × [-T, T]`. -/
  meas : AEStronglyMeasurable (Function.uncurry H)
    ((volume.restrict (Icc (-T) T)).prod (volume.restrict (Icc (-T) T)))
  /-- Slicewise measurability of `H(t, ·)` on `[-T, T]`. -/
  slice_meas : ∀ t ∈ Icc (-T) T, AEStronglyMeasurable (H t) (volume.restrict (Icc (-T) T))
  /-- Slicewise measurability of `r ↦ H([r], s)` on `[-T, T]`. -/
  tr_slice_meas : ∀ s ∈ Icc (-T) T,
    AEStronglyMeasurable (fun r ↦ H (truncZero r) s) (volume.restrict (Icc (-T) T))
  /-- Slicewise measurability of `r ↦ H(-r, s)` on `[-T, T]`. -/
  neg_slice_meas : ∀ s ∈ Icc (-T) T,
    AEStronglyMeasurable (fun r ↦ H (-r) s) (volume.restrict (Icc (-T) T))
  /-- Product measurability of `(r, s) ↦ H(-r, s)` on `[-T, T]^2`. -/
  neg_meas : AEStronglyMeasurable (Function.uncurry fun r s ↦ H (-r) s)
    ((volume.restrict (Icc (-T) T)).prod (volume.restrict (Icc (-T) T)))
  /-- Product measurability of `(r, s) ↦ H([r], s)` on `[-T, T]^2`. -/
  tr_meas : AEStronglyMeasurable (Function.uncurry fun r s ↦ H (truncZero r) s)
    ((volume.restrict (Icc (-T) T)).prod (volume.restrict (Icc (-T) T)))
  /-- Existence of the integral solution for every `σ ∈ L¹([-T, T])`. -/
  sol : ∀ σ : ℝ → ℝ, IntegrableOn σ (Icc (-T) T) →
    IsGeneralNonlocalBVPSol 1 (fun _ ↦ a₀) (fun _ _ ↦ α₀) (fun _ _ ↦ β₀) T
      (fun _ ↦ m) (fun _ ↦ M) σ (fun t ↦ ∫ s in (-T)..T, H t s * σ s)
  /-- Uniqueness of solutions on `[-T, T]` for every `σ ∈ L¹([-T, T])`. -/
  uniq : ∀ σ : ℝ → ℝ, IntegrableOn σ (Icc (-T) T) → ∀ v w : ℝ → ℝ,
    IsGeneralNonlocalBVPSol 1 (fun _ ↦ a₀) (fun _ _ ↦ α₀) (fun _ _ ↦ β₀) T
      (fun _ ↦ m) (fun _ ↦ M) σ v →
    IsGeneralNonlocalBVPSol 1 (fun _ ↦ a₀) (fun _ _ ↦ α₀) (fun _ _ ↦ β₀) T
      (fun _ ↦ m) (fun _ ↦ M) σ w → EqOn v w (Icc (-T) T)

/-- Conversion from a first-order `IsParamBVPSystem` to `IsGeneralParamBVPSystem 1`. -/
theorem IsParamBVPSystem.toGeneral {a₀ : ℝ → ℝ} {α₀ β₀ T m M : ℝ} {H : ℝ → ℝ → ℝ}
    (sys : IsParamBVPSystem a₀ α₀ β₀ T m M H) :
    IsGeneralParamBVPSystem 1 (fun _ ↦ a₀) (fun _ _ ↦ α₀) (fun _ _ ↦ β₀) T
      (fun _ ↦ m) (fun _ ↦ M) H where
  hT := sys.hT.le
  bdd := sys.bdd
  meas := sys.meas
  slice_meas := sys.slice_meas
  deriv_bdd := fun _ ↦ by simpa [iteratedDerivWithin_zero] using sys.bdd
  deriv_neg_slice_meas := fun s hs _ ↦ by
    simpa [iteratedDerivWithin_zero] using sys.neg_slice_meas s hs
  deriv_tr_slice_meas := fun s hs _ ↦ by
    simpa [iteratedDerivWithin_zero] using sys.tr_slice_meas s hs
  deriv_neg_meas := fun _ ↦ by simpa [iteratedDerivWithin_zero] using sys.neg_meas
  deriv_tr_meas := fun _ ↦ by simpa [iteratedDerivWithin_zero] using sys.tr_meas
  sol := sys.sol
  uniq := sys.uniq
  deriv_integral := fun _ _ _ _ _ ↦ by simp [iteratedDerivWithin_zero]

private lemma fin1_tail_vacuous (f g : Fin 1 → ℝ) : ∀ i : Fin 1, i.1 ≠ 0 → f i = g i :=
  fun i hi ↦ (hi (by rw [Fin.eq_zero i]; rfl)).elim

private lemma fin1_update_const (c : ℝ) :
    Function.update (0 : Fin 1 → ℝ) ⟨0, one_pos⟩ c = fun _ ↦ c := by
  ext i; simp [Fin.eq_zero i]

/-- First-order (`n = 1`) specialization of `greenKernel_param_variation_ae`. -/
theorem greenKernel_firstOrder_param_variation_ae {a₀ : ℝ → ℝ} {α₀ β₀ T m₀ m₁ M₀ M₁ : ℝ}
    {H₀ H₁ : ℝ → ℝ → ℝ}
    (sys₀ : IsParamBVPSystem a₀ α₀ β₀ T m₀ M₀ H₀)
    (sys₁ : IsParamBVPSystem a₀ α₀ β₀ T m₁ M₁ H₁) {t : ℝ} (ht : t ∈ Icc (-T) T) :
    (fun s ↦ H₀ t s) =ᵐ[volume.restrict (Icc (-T) T)] fun s ↦
      H₁ t s +
      ((m₁ - m₀) * ∫ r in (-T)..T, H₁ t r * H₀ (-r) s) +
      (M₁ - M₀) * ∫ r in (-T)..T, H₁ t r * H₀ (truncZero r) s :=
  greenKernel_param_variation_ae one_pos sys₀.toGeneral sys₁.toGeneral
    (fin1_tail_vacuous _ _) (fin1_tail_vacuous _ _) ht

/-- First-order (`n = 1`) specialization of `greenKernel_param_variation_of_continuousAt`. -/
theorem greenKernel_firstOrder_param_variation_of_continuousAt {a₀ : ℝ → ℝ}
    {α₀ β₀ T m₀ m₁ M₀ M₁ : ℝ} {H₀ H₁ : ℝ → ℝ → ℝ}
    (sys₀ : IsParamBVPSystem a₀ α₀ β₀ T m₀ M₀ H₀)
    (sys₁ : IsParamBVPSystem a₀ α₀ β₀ T m₁ M₁ H₁) {t s : ℝ}
    (ht : t ∈ Icc (-T) T) (hs : s ∈ Ioo (-T) T)
    (hcL : ContinuousAt (fun u ↦ H₀ t u) s)
    (hcR : ContinuousAt (fun u ↦
      H₁ t u +
      ((m₁ - m₀) * ∫ r in (-T)..T, H₁ t r * H₀ (-r) u) +
      (M₁ - M₀) * ∫ r in (-T)..T, H₁ t r * H₀ (truncZero r) u) s) :
    H₀ t s =
      H₁ t s +
      ((m₁ - m₀) * ∫ r in (-T)..T, H₁ t r * H₀ (-r) s) +
      (M₁ - M₀) * ∫ r in (-T)..T, H₁ t r * H₀ (truncZero r) s :=
  greenKernel_param_variation_of_continuousAt one_pos sys₀.toGeneral sys₁.toGeneral
    (fin1_tail_vacuous _ _) (fin1_tail_vacuous _ _) ht hs hcL hcR

/-- First-order (`n = 1`) specialization of `greenKernel_param_variation_of_tendsto_right`. -/
theorem greenKernel_firstOrder_param_variation_of_tendsto_right {a₀ : ℝ → ℝ}
    {α₀ β₀ T m₀ m₁ M₀ M₁ : ℝ} {H₀ H₁ : ℝ → ℝ → ℝ}
    (sys₀ : IsParamBVPSystem a₀ α₀ β₀ T m₀ M₀ H₀)
    (sys₁ : IsParamBVPSystem a₀ α₀ β₀ T m₁ M₁ H₁) {t s : ℝ}
    (ht : t ∈ Icc (-T) T) (hs : s ∈ Ioo (-T) T)
    (hcL : Tendsto (fun u ↦ H₀ t u) (𝓝[>] s) (𝓝 (H₀ t s)))
    (hcR : Tendsto (fun u ↦
      H₁ t u +
      ((m₁ - m₀) * ∫ r in (-T)..T, H₁ t r * H₀ (-r) u) +
      (M₁ - M₀) * ∫ r in (-T)..T, H₁ t r * H₀ (truncZero r) u) (𝓝[>] s)
      (𝓝 (H₁ t s +
        ((m₁ - m₀) * ∫ r in (-T)..T, H₁ t r * H₀ (-r) s) +
        (M₁ - M₀) * ∫ r in (-T)..T, H₁ t r * H₀ (truncZero r) s))) :
    H₀ t s =
      H₁ t s +
      ((m₁ - m₀) * ∫ r in (-T)..T, H₁ t r * H₀ (-r) s) +
      (M₁ - M₀) * ∫ r in (-T)..T, H₁ t r * H₀ (truncZero r) s :=
  greenKernel_param_variation_of_tendsto_right one_pos sys₀.toGeneral sys₁.toGeneral
    (fin1_tail_vacuous _ _) (fin1_tail_vacuous _ _) ht hs hcL hcR

/-- First-order (`n = 1`) specialization of `greenKernel_strictAnti_in_M_of_pos`. -/
theorem greenKernel_firstOrder_strictAnti_in_M_of_pos {a₀ : ℝ → ℝ} {α₀ β₀ T m M₀ M₁ : ℝ}
    {H₀ H₁ : ℝ → ℝ → ℝ}
    (sys₀ : IsParamBVPSystem a₀ α₀ β₀ T m M₀ H₀)
    (sys₁ : IsParamBVPSystem a₀ α₀ β₀ T m M₁ H₁) (hM : M₀ < M₁) {t s : ℝ}
    (ht : t ∈ Icc (-T) T) (hs : s ∈ Ioo (-T) T)
    (hcL : ContinuousAt (fun u ↦ H₀ t u) s)
    (hcR : ContinuousAt (fun u ↦
      H₁ t u + (M₁ - M₀) * ∫ r in (-T)..T, H₁ t r * H₀ (truncZero r) u) s)
    (hH₁_pos : ∀ᵐ r ∂volume.restrict (Ioo (-T) T), 0 < H₁ t r)
    (hH₀_pos : ∀ᵐ r ∂volume.restrict (Ioo (-T) T), 0 < H₀ (truncZero r) s) :
    H₁ t s < H₀ t s :=
  greenKernel_strictAnti_in_M_of_pos one_pos sys₀.toGeneral sys₁.toGeneral
    (fin1_tail_vacuous _ _) hM ht hs hcL hcR hH₁_pos hH₀_pos

/-- First-order (`n = 1`) specialization of `greenKernel_strictAnti_in_M_of_neg`. -/
theorem greenKernel_firstOrder_strictAnti_in_M_of_neg {a₀ : ℝ → ℝ} {α₀ β₀ T m M₀ M₁ : ℝ}
    {H₀ H₁ : ℝ → ℝ → ℝ}
    (sys₀ : IsParamBVPSystem a₀ α₀ β₀ T m M₀ H₀)
    (sys₁ : IsParamBVPSystem a₀ α₀ β₀ T m M₁ H₁) (hM : M₀ < M₁) {t s : ℝ}
    (ht : t ∈ Icc (-T) T) (hs : s ∈ Ioo (-T) T)
    (hcL : ContinuousAt (fun u ↦ H₀ t u) s)
    (hcR : ContinuousAt (fun u ↦
      H₁ t u + (M₁ - M₀) * ∫ r in (-T)..T, H₁ t r * H₀ (truncZero r) u) s)
    (hH₁_neg : ∀ᵐ r ∂volume.restrict (Ioo (-T) T), H₁ t r < 0)
    (hH₀_neg : ∀ᵐ r ∂volume.restrict (Ioo (-T) T), H₀ (truncZero r) s < 0) :
    H₁ t s < H₀ t s :=
  greenKernel_strictAnti_in_M_of_neg one_pos sys₀.toGeneral sys₁.toGeneral
    (fin1_tail_vacuous _ _) hM ht hs hcL hcR hH₁_neg hH₀_neg

/-- First-order (`n = 1`) specialization of `param_lt_of_greenKernel_neg_pos_M`. -/
theorem param_lt_of_firstOrder_greenKernel_neg_pos_M {a₀ : ℝ → ℝ} {α₀ β₀ T m M₀ M₁ : ℝ}
    {H₀ H₁ : ℝ → ℝ → ℝ}
    (sys₀ : IsParamBVPSystem a₀ α₀ β₀ T m M₀ H₀)
    (sys₁ : IsParamBVPSystem a₀ α₀ β₀ T m M₁ H₁) {t s : ℝ}
    (ht : t ∈ Icc (-T) T) (hs : s ∈ Ioo (-T) T)
    (hcL : ContinuousAt (fun u ↦ H₀ t u) s)
    (hcR : ContinuousAt (fun u ↦
      H₁ t u + (M₁ - M₀) * ∫ r in (-T)..T, H₁ t r * H₀ (truncZero r) u) s)
    (hH₀_pt : H₀ t s < 0) (hH₁_pt : 0 < H₁ t s)
    (hH₁_pos : ∀ᵐ r ∂volume.restrict (Ioo (-T) T), 0 < H₁ t r)
    (hH₀_neg : ∀ᵐ r ∂volume.restrict (Ioo (-T) T), H₀ (truncZero r) s < 0) :
    M₀ < M₁ :=
  param_lt_of_greenKernel_neg_pos_M one_pos sys₀.toGeneral sys₁.toGeneral
    (fin1_tail_vacuous _ _) ht hs hcL hcR hH₀_pt hH₁_pt hH₁_pos hH₀_neg

/-- First-order (`n = 1`) specialization of `greenKernel_strictAnti_in_m_of_pos`. -/
theorem greenKernel_firstOrder_strictAnti_in_m_of_pos {a₀ : ℝ → ℝ} {α₀ β₀ T m₀ m₁ M : ℝ}
    {H₀ H₁ : ℝ → ℝ → ℝ}
    (sys₀ : IsParamBVPSystem a₀ α₀ β₀ T m₀ M H₀)
    (sys₁ : IsParamBVPSystem a₀ α₀ β₀ T m₁ M H₁) (hm : m₀ < m₁) {t s : ℝ}
    (ht : t ∈ Icc (-T) T) (hs : s ∈ Ioo (-T) T)
    (hcL : ContinuousAt (fun u ↦ H₀ t u) s)
    (hcR : ContinuousAt (fun u ↦
      H₁ t u + (m₁ - m₀) * ∫ r in (-T)..T, H₁ t r * H₀ (-r) u) s)
    (hH₁_pos : ∀ᵐ r ∂volume.restrict (Ioo (-T) T), 0 < H₁ t r)
    (hH₀_pos : ∀ᵐ r ∂volume.restrict (Ioo (-T) T), 0 < H₀ (-r) s) :
    H₁ t s < H₀ t s :=
  greenKernel_strictAnti_in_m_of_pos one_pos sys₀.toGeneral sys₁.toGeneral
    (fin1_tail_vacuous _ _) hm ht hs hcL hcR hH₁_pos hH₀_pos

/-- First-order (`n = 1`) specialization of `greenKernel_strictAnti_in_m_of_neg`. -/
theorem greenKernel_firstOrder_strictAnti_in_m_of_neg {a₀ : ℝ → ℝ} {α₀ β₀ T m₀ m₁ M : ℝ}
    {H₀ H₁ : ℝ → ℝ → ℝ}
    (sys₀ : IsParamBVPSystem a₀ α₀ β₀ T m₀ M H₀)
    (sys₁ : IsParamBVPSystem a₀ α₀ β₀ T m₁ M H₁) (hm : m₀ < m₁) {t s : ℝ}
    (ht : t ∈ Icc (-T) T) (hs : s ∈ Ioo (-T) T)
    (hcL : ContinuousAt (fun u ↦ H₀ t u) s)
    (hcR : ContinuousAt (fun u ↦
      H₁ t u + (m₁ - m₀) * ∫ r in (-T)..T, H₁ t r * H₀ (-r) u) s)
    (hH₁_neg : ∀ᵐ r ∂volume.restrict (Ioo (-T) T), H₁ t r < 0)
    (hH₀_neg : ∀ᵐ r ∂volume.restrict (Ioo (-T) T), H₀ (-r) s < 0) :
    H₁ t s < H₀ t s :=
  greenKernel_strictAnti_in_m_of_neg one_pos sys₀.toGeneral sys₁.toGeneral
    (fin1_tail_vacuous _ _) hm ht hs hcL hcR hH₁_neg hH₀_neg

/-- First-order (`n = 1`) specialization of `param_lt_of_greenKernel_neg_pos_m`. -/
theorem param_lt_of_firstOrder_greenKernel_neg_pos_m {a₀ : ℝ → ℝ} {α₀ β₀ T m₀ m₁ M : ℝ}
    {H₀ H₁ : ℝ → ℝ → ℝ}
    (sys₀ : IsParamBVPSystem a₀ α₀ β₀ T m₀ M H₀)
    (sys₁ : IsParamBVPSystem a₀ α₀ β₀ T m₁ M H₁) {t s : ℝ}
    (ht : t ∈ Icc (-T) T) (hs : s ∈ Ioo (-T) T)
    (hcL : ContinuousAt (fun u ↦ H₀ t u) s)
    (hcR : ContinuousAt (fun u ↦
      H₁ t u + (m₁ - m₀) * ∫ r in (-T)..T, H₁ t r * H₀ (-r) u) s)
    (hH₀_pt : H₀ t s < 0) (hH₁_pt : 0 < H₁ t s)
    (hH₁_pos : ∀ᵐ r ∂volume.restrict (Ioo (-T) T), 0 < H₁ t r)
    (hH₀_neg : ∀ᵐ r ∂volume.restrict (Ioo (-T) T), H₀ (-r) s < 0) :
    m₀ < m₁ :=
  param_lt_of_greenKernel_neg_pos_m one_pos sys₀.toGeneral sys₁.toGeneral
    (fin1_tail_vacuous _ _) ht hs hcL hcR hH₀_pt hH₁_pt hH₁_pos hH₀_neg

/-- First-order (`n = 1`) specialization of `param_eq_of_isGeneralParamBVPSystem`. -/
theorem param_eq_of_isParamBVPSystem {a₀ : ℝ → ℝ} {α₀ β₀ T m M₀ M₁ : ℝ} {H₀ H₁ : ℝ → ℝ → ℝ}
    (sys₀ : IsParamBVPSystem a₀ α₀ β₀ T m M₀ H₀)
    (sys₁ : IsParamBVPSystem a₀ α₀ β₀ T m M₁ H₁) {t s : ℝ}
    (ht : t ∈ Icc (-T) T) (hs : s ∈ Ioo (-T) T)
    (hcL : ContinuousAt (fun u ↦ H₀ t u) s)
    (hcR : ContinuousAt (fun u ↦
      H₁ t u + (M₁ - M₀) * ∫ r in (-T)..T, H₁ t r * H₀ (truncZero r) u) s)
    (hI : ∫ r in (-T)..T, H₁ t r * H₀ (truncZero r) s ≠ 0) :
    M₀ = (-H₀ t s + H₁ t s) / (∫ r in (-T)..T, H₁ t r * H₀ (truncZero r) s) + M₁ :=
  param_eq_of_isGeneralParamBVPSystem one_pos sys₀.toGeneral sys₁.toGeneral
    (fin1_tail_vacuous _ _) ht hs hcL hcR hI

/-- First-order (`n = 1`) specialization of `fixedPointOp_eq_of_zero`. -/
theorem fixedPointOp_firstOrder_eq_of_zero {a₀ : ℝ → ℝ} {α₀ β₀ T m M₀ M₁ : ℝ}
    {H₀ H₁ : ℝ → ℝ → ℝ}
    (sys₀ : IsParamBVPSystem a₀ α₀ β₀ T m M₀ H₀)
    (sys₁ : IsParamBVPSystem a₀ α₀ β₀ T m M₁ H₁) {t s : ℝ}
    (ht : t ∈ Icc (-T) T) (hs : s ∈ Ioo (-T) T)
    (hcL : ContinuousAt (fun u ↦ H₀ t u) s)
    (hcR : ContinuousAt (fun u ↦
      H₁ t u + (M₁ - M₀) * ∫ r in (-T)..T, H₁ t r * H₀ (truncZero r) u) s)
    (hI : ∫ r in (-T)..T, H₁ t r * H₀ (truncZero r) s ≠ 0) (hzero : H₀ t s = 0) :
    M₀ = fixedPointOp T M₁ H₁ H₀ t s :=
  fixedPointOp_eq_of_zero one_pos sys₀.toGeneral sys₁.toGeneral
    (fin1_tail_vacuous _ _) ht hs hcL hcR hI hzero

/-- First-order (`n = 1`) specialization of `fixedPointOp_indep_of_zero`. -/
theorem fixedPointOp_firstOrder_indep_of_zero {a₀ : ℝ → ℝ} {α₀ β₀ T m M₀ M₁ M₂ : ℝ}
    {H₀ H₁ H₂ : ℝ → ℝ → ℝ}
    (sys₀ : IsParamBVPSystem a₀ α₀ β₀ T m M₀ H₀)
    (sys₁ : IsParamBVPSystem a₀ α₀ β₀ T m M₁ H₁)
    (sys₂ : IsParamBVPSystem a₀ α₀ β₀ T m M₂ H₂) {t s : ℝ}
    (ht : t ∈ Icc (-T) T) (hs : s ∈ Ioo (-T) T)
    (hcL : ContinuousAt (fun u ↦ H₀ t u) s)
    (hcR₁ : ContinuousAt (fun u ↦
      H₁ t u + (M₁ - M₀) * ∫ r in (-T)..T, H₁ t r * H₀ (truncZero r) u) s)
    (hcR₂ : ContinuousAt (fun u ↦
      H₂ t u + (M₂ - M₀) * ∫ r in (-T)..T, H₂ t r * H₀ (truncZero r) u) s)
    (hI₁ : ∫ r in (-T)..T, H₁ t r * H₀ (truncZero r) s ≠ 0)
    (hI₂ : ∫ r in (-T)..T, H₂ t r * H₀ (truncZero r) s ≠ 0) (hzero : H₀ t s = 0) :
    fixedPointOp T M₁ H₁ H₀ t s = fixedPointOp T M₂ H₂ H₀ t s :=
  fixedPointOp_indep_of_zero one_pos sys₀.toGeneral sys₁.toGeneral sys₂.toGeneral
    (fin1_tail_vacuous _ _) (fin1_tail_vacuous _ _) ht hs hcL hcR₁ hcR₂ hI₁ hI₂ hzero

/-- First-order (`n = 1`) specialization of `param_eq_fixedPointOpZero_sub`. -/
theorem param_eq_firstOrder_fixedPointOpZero_sub {a₀ : ℝ → ℝ} {α₀ β₀ T m M₀ : ℝ}
    {G H₀ : ℝ → ℝ → ℝ}
    (sys₀ : IsParamBVPSystem a₀ α₀ β₀ T m M₀ H₀)
    (sysG : IsParamBVPSystem a₀ α₀ β₀ T m 0 G) {t s : ℝ}
    (ht : t ∈ Icc (-T) T) (hs : s ∈ Ioo (-T) T)
    (hcL : ContinuousAt (fun u ↦ H₀ t u) s)
    (hcR : ContinuousAt (fun u ↦
      G t u + (0 - M₀) * ∫ r in (-T)..T, G t r * H₀ (truncZero r) u) s)
    (hI : ∫ r in (-T)..T, G t r * H₀ (truncZero r) s ≠ 0) (hG : G t s ≠ 0) :
    M₀ = fixedPointOpZero T G H₀ t s - (H₀ t s / G t s) * fixedPointOpZero T G H₀ t s :=
  param_eq_fixedPointOpZero_sub one_pos sys₀.toGeneral sysG.toGeneral
    (fin1_tail_vacuous _ _) rfl ht hs hcL hcR hI hG

/-- First-order (`n = 1`) specialization of `hasDerivAt_fixedPointOpZero_fst_zero`. -/
theorem hasDerivAt_firstOrder_fixedPointOpZero_fst_zero {a₀ : ℝ → ℝ} {α₀ β₀ T m M₀ : ℝ}
    {G H₀ : ℝ → ℝ → ℝ}
    (sys₀ : IsParamBVPSystem a₀ α₀ β₀ T m M₀ H₀)
    (sysG : IsParamBVPSystem a₀ α₀ β₀ T m 0 G) {t s : ℝ}
    (ht : t ∈ Ioo (-T) T) (hs : s ∈ Ioo (-T) T)
    (hcont_t : ∀ᶠ τ in 𝓝 t,
      ContinuousAt (fun u ↦ H₀ τ u) s ∧
      ContinuousAt (fun u ↦ G τ u + (0 - M₀) * ∫ r in (-T)..T, G τ r * H₀ (truncZero r) u) s ∧
      ∫ r in (-T)..T, G τ r * H₀ (truncZero r) s ≠ 0 ∧ G τ s ≠ 0)
    (hH_zero : H₀ t s = 0) (hdH : HasDerivAt (fun τ ↦ H₀ τ s) 0 t)
    {dG : ℝ} (hdG : HasDerivAt (fun τ ↦ G τ s) dG t) :
    HasDerivAt (fun τ ↦ fixedPointOpZero T G H₀ τ s) 0 t :=
  hasDerivAt_fixedPointOpZero_fst_zero one_pos sys₀.toGeneral sysG.toGeneral
    (fin1_tail_vacuous _ _) rfl ht hs hcont_t hH_zero hdH hdG

/-- First-order (`n = 1`) specialization of `hasDerivAt_fixedPointOpZero_snd_zero`. -/
theorem hasDerivAt_firstOrder_fixedPointOpZero_snd_zero {a₀ : ℝ → ℝ} {α₀ β₀ T m M₀ : ℝ}
    {G H₀ : ℝ → ℝ → ℝ}
    (sys₀ : IsParamBVPSystem a₀ α₀ β₀ T m M₀ H₀)
    (sysG : IsParamBVPSystem a₀ α₀ β₀ T m 0 G) {t s : ℝ}
    (ht : t ∈ Icc (-T) T) (hs : s ∈ Ioo (-T) T)
    (hcont_s : ∀ᶠ σ in 𝓝 s,
      ContinuousAt (fun u ↦ H₀ t u) σ ∧
      ContinuousAt (fun u ↦ G t u + (0 - M₀) * ∫ r in (-T)..T, G t r * H₀ (truncZero r) u) σ ∧
      ∫ r in (-T)..T, G t r * H₀ (truncZero r) σ ≠ 0 ∧ G t σ ≠ 0)
    (hH_zero : H₀ t s = 0) (hdH : HasDerivAt (fun σ ↦ H₀ t σ) 0 s)
    {dG : ℝ} (hdG : HasDerivAt (fun σ ↦ G t σ) dG s) :
    HasDerivAt (fun σ ↦ fixedPointOpZero T G H₀ t σ) 0 s :=
  hasDerivAt_fixedPointOpZero_snd_zero one_pos sys₀.toGeneral sysG.toGeneral
    (fin1_tail_vacuous _ _) rfl ht hs hcont_s hH_zero hdH hdG

/-- First-order (`n = 1`) specialization of `isGLB_fixedPoint_guarded`. -/
theorem isGLB_firstOrder_fixedPoint_guarded {a₀ : ℝ → ℝ} {α₀ β₀ T m M_bar M₀ : ℝ}
    {G : ℝ → ℝ → ℝ} {H : ℝ → ℝ → ℝ → ℝ}
    (sysG : IsParamBVPSystem a₀ α₀ β₀ T m 0 G)
    (sysH : ∀ M, M_bar < M → IsParamBVPSystem a₀ α₀ β₀ T m M (H M))
    (hM_bar : M_bar < M₀)
    (hG_pos : ∀ t ∈ Ioo (-T) T, ∀ s ∈ Ioo (-T) T, 0 < G t s)
    (hH_pos_Ioo : ∀ M, M_bar < M → M < M₀ → ∀ t ∈ Ioo (-T) T, ∀ s ∈ Ioo (-T) T, 0 < H M t s)
    (hH_cont : ∀ M, M_bar < M → ∀ t ∈ Icc (-T) T, ∀ s ∈ Ioo (-T) T,
      Tendsto (fun u ↦ H M t u) (𝓝[>] s) (𝓝 (H M t s)) ∧
      Tendsto (fun u ↦ G t u + (0 - M) * ∫ r in (-T)..T, G t r * H M (truncZero r) u)
        (𝓝[>] s) (𝓝 (G t s + (0 - M) * ∫ r in (-T)..T, G t r * H M (truncZero r) s)))
    (ht₀ : ℝ) (hs₀ : ℝ) (ht₀_mem : ht₀ ∈ Ioo (-T) T) (hs₀_mem : hs₀ ∈ Ioo (-T) T)
    (hzero : H M₀ ht₀ hs₀ = 0)
    (hI₀ : ∫ r in (-T)..T, G ht₀ r * H M₀ (truncZero r) hs₀ ≠ 0) :
    let S := { M : ℝ | M_bar < M ∧ ∃ t ∈ Ioo (-T) T, ∃ s ∈ Ioo (-T) T,
      M = fixedPointOpZero T G (H M) t s }
    IsGLB S M₀ ∧ M₀ ∈ S :=
  isGLB_fixedPoint_guarded one_pos
    (by rw [fin1_update_const]; exact sysG.toGeneral)
    (fun M hM ↦ by rw [fin1_update_const]; exact (sysH M hM).toGeneral)
    hM_bar hG_pos hH_pos_Ioo hH_cont ht₀ hs₀ ht₀_mem hs₀_mem hzero hI₀

/-- First-order (`n = 1`) specialization of `isGLB_fixedPoint_guarded_inf`. -/
theorem isGLB_firstOrder_fixedPoint_guarded_inf {a₀ : ℝ → ℝ} {α₀ β₀ T m M_bar M₀ : ℝ}
    {G : ℝ → ℝ → ℝ} {H : ℝ → ℝ → ℝ → ℝ}
    (sysG : IsParamBVPSystem a₀ α₀ β₀ T m 0 G)
    (sysH : ∀ M, M_bar < M → IsParamBVPSystem a₀ α₀ β₀ T m M (H M))
    (hM_bar : M_bar < M₀)
    (hG_pos : ∀ t ∈ Ioo (-T) T, ∀ s ∈ Ioo (-T) T, 0 < G t s)
    (hH_pos_le : ∀ M, M_bar < M → M ≤ M₀ → ∀ t ∈ Ioo (-T) T, ∀ s ∈ Ioo (-T) T, 0 < H M t s)
    (hH_cont : ∀ M, M_bar < M → ∀ t ∈ Icc (-T) T, ∀ s ∈ Ioo (-T) T,
      Tendsto (fun u ↦ H M t u) (𝓝[>] s) (𝓝 (H M t s)) ∧
      Tendsto (fun u ↦ G t u + (0 - M) * ∫ r in (-T)..T, G t r * H M (truncZero r) u)
        (𝓝[>] s) (𝓝 (G t s + (0 - M) * ∫ r in (-T)..T, G t r * H M (truncZero r) s)))
    (h_above : ∀ ε > 0, ∃ M ∈ Ioo M₀ (M₀ + ε), ∃ t ∈ Ioo (-T) T, ∃ s ∈ Ioo (-T) T,
      H M t s = 0 ∧ ∫ r in (-T)..T, G t r * H M (truncZero r) s ≠ 0) :
    let S := { M : ℝ | M_bar < M ∧ ∃ t ∈ Ioo (-T) T, ∃ s ∈ Ioo (-T) T,
      M = fixedPointOpZero T G (H M) t s }
    IsGLB S M₀ ∧ M₀ ∉ S :=
  isGLB_fixedPoint_guarded_inf one_pos
    (by rw [fin1_update_const]; exact sysG.toGeneral)
    (fun M hM ↦ by rw [fin1_update_const]; exact (sysH M hM).toGeneral)
    hM_bar hG_pos hH_pos_le hH_cont h_above

end

end Papers.arxiv_2501_11652
