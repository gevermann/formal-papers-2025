module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julieta Bollati, Ernesto A. Borrego
   Rodriguez, Adriana C. Briozzo, Colin Rogers, "A class of moving boundary problems with an
   exponential source term", arXiv:2501.08746v1, https://arxiv.org/abs/2501.08746v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08746.CalculusHelpers
public import Papers.arxiv_2501_08746.InverseReciprocal
public import Papers.arxiv_2501_08746.StarDefs
import Papers.arxiv_2501_08746.DirichletColeHopf
import Papers.arxiv_2501_08746.ReciprocalTransform
import Papers.arxiv_2501_08746.ExpSourceTransform
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 2.2 (Part 1): Robin-Neumann Equivalences `(P_1^*)`–`(P_4^*)` (`arXiv:2501.08746`)

Formalizes Section 2.2 (`main.tex:572-600`) under standard Lean axioms without smuggled
assumptions:
1. Convective equivalences: `convective_neumann_iff`, `convective_robin_iff`,
   `convective_P1Star_to_P2Star_cond`, `convective_P2Star_to_P1Star_cond`,
   `convective_P2Star_iff_P3Star_cond`, `convective_P2Star_to_P3Star_cond`,
   `convective_P3Star_to_P2Star_cond`, `convective_P3Star_iff_P4Star_cond`,
   `convective_P3Star_to_P4Star_cond`, `convective_P4Star_to_P3Star_cond`.
2. Full transitions: `problemP1Star_to_problemP2Star`, `problemP2Star_to_problemP1Star`,
   `problemP2Star_to_problemP3Star`, `problemP3Star_to_problemP2Star`,
   `problemP3Star_to_problemP4Star`, `problemP4Star_to_problemP3Star`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Real intervalIntegral
open scoped Topology Interval

namespace Papers.arxiv_2501_08746

/-! ### 1. Robin-Neumann Convective Boundary Conditions (`main.tex:572-600`) -/

/-- For `ε = 0`, `(1d)^*` (`\label{convectiva}`, `main.tex:575`) is `w_z(0, t) = -h(t) * v(t)`. -/
theorem convective_neumann_iff (w : ℝ → ℝ → ℝ) (h v : ℝ → ℝ) (t : ℝ) :
    partialSpace w 0 t = h t * (0 * w 0 t - v t) ↔ partialSpace w 0 t = -h t * v t := by
  constructor <;> intro H <;> linarith

/-- For `ε = 1`, `(1d)^*` (`\label{convectiva}`, `main.tex:575`) is `w_z = h(t) * (w - v)`. -/
theorem convective_robin_iff (w : ℝ → ℝ → ℝ) (h v : ℝ → ℝ) (t : ℝ) :
    partialSpace w 0 t = h t * (1 * w 0 t - v t) ↔ partialSpace w 0 t = h t * (w 0 t - v t) := by
  constructor <;> intro H <;> linarith

/-- Under Cole-Hopf (2) and (4) at `z = 0`, `(1d)^*` implies `(2d)^*` (`main.tex:581-584`). -/
theorem convective_P1Star_to_P2Star_cond {ε σ : ℝ} {h v w_m : ℝ → ℝ} {w x : ℝ → ℝ → ℝ}
    {s : ℝ → ℝ} {t : ℝ} (hconv : partialSpace w 0 t = h t * (ε * w 0 t - v t))
    (hx : x 0 t = coleHopfTransform σ w 0 t)
    (hw0 : w 0 t = w_m t * Real.exp ((σ / 2) * ∫ ξ in (0 : ℝ)..(s t), x ξ t))
    (hw0_ne : w 0 t ≠ 0) (hσ : σ ≠ 0) :
    h t * v t = (h t * ε + (σ / 2) * x 0 t) * w_m t *
      Real.exp ((σ / 2) * ∫ ξ in (0 : ℝ)..(s t), x ξ t) := by
  rw [coleHopfTransform_apply] at hx
  have hwx : (σ / 2) * x 0 t * w 0 t = -partialSpace w 0 t := by rw [hx]; field_simp [hσ, hw0_ne]
  have hhv : h t * v t = (h t * ε + (σ / 2) * x 0 t) * w 0 t := by linarith [hconv, hwx]
  rw [hhv, hw0]; ring

/-- Converse from `(2d)^*` to `(1d)^*` when `w_z(0, t) = -(σ / 2) * x(0, t) * w(0, t)`. -/
theorem convective_P2Star_to_P1Star_cond {ε σ : ℝ} {h v w_m : ℝ → ℝ} {w x : ℝ → ℝ → ℝ}
    {s : ℝ → ℝ} {t : ℝ} (hP2 : h t * v t = (h t * ε + (σ / 2) * x 0 t) * w_m t *
      Real.exp ((σ / 2) * ∫ ξ in (0 : ℝ)..(s t), x ξ t))
    (hw : w = inverseColeHopfTransform σ w_m x s)
    (hwz0 : partialSpace w 0 t = -(σ / 2) * x 0 t * w 0 t) :
    partialSpace w 0 t = h t * (ε * w 0 t - v t) := by
  have hw0 : w 0 t = w_m t * Real.exp ((σ / 2) * ∫ ξ in (0 : ℝ)..(s t), x ξ t) := by
    rw [hw, inverseColeHopfTransform_apply]
  linarith [show h t * v t = (h t * ε + (σ / 2) * x 0 t) * w 0 t by rw [hw0]; linarith [hP2], hwz0]

/-- Equivalence between `(2d)^*` and `(8d)^*` (`main.tex:581-589`) under (9). -/
theorem convective_P2Star_iff_P3Star_cond {ε σ : ℝ} {h v w_m : ℝ → ℝ} {x Ψ : ℝ → ℝ → ℝ}
    {s X₀ : ℝ → ℝ} {t : ℝ} (hwm0 : 0 < w_m 0) (hwmt : 0 < w_m t) (hX₀ : X₀ t = x 0 t)
    (hint : (σ / 2) * (∫ ξ in (0 : ℝ)..(s t), x ξ t) = Real.log (w_m 0 / w_m t) +
      ∫ τ in (0 : ℝ)..t, ((σ ^ 2 / 4) * (X₀ τ) ^ 2 - (σ / 2) * (1 / Ψ (X₀ τ) τ))) :
    (h t * v t = (h t * ε + (σ / 2) * x 0 t) * w_m t *
      Real.exp ((σ / 2) * ∫ ξ in (0 : ℝ)..(s t), x ξ t)) ↔
    (h t * v t = (h t * ε + (σ / 2) * X₀ t) * w_m 0 * Real.exp
      (∫ τ in (0 : ℝ)..t, ((σ ^ 2 / 4) * (X₀ τ) ^ 2 - (σ / 2) * (1 / Ψ (X₀ τ) τ)))) := by
  have hexp : w_m t * Real.exp ((σ / 2) * ∫ ξ in (0 : ℝ)..(s t), x ξ t) = w_m 0 * Real.exp
      (∫ τ in (0 : ℝ)..t, ((σ ^ 2 / 4) * (X₀ τ) ^ 2 - (σ / 2) * (1 / Ψ (X₀ τ) τ))) := by
    rw [hint, Real.exp_add, Real.exp_log (div_pos hwm0 hwmt), ← mul_assoc,
      mul_div_cancel₀ _ hwmt.ne']
  rw [← hX₀, mul_assoc, hexp, ← mul_assoc]

/-- Forward implication from `(2d)^*` to `(8d)^*` (`\label{convectiva_P3}`). -/
theorem convective_P2Star_to_P3Star_cond {ε σ : ℝ} {h v w_m : ℝ → ℝ} {x Ψ : ℝ → ℝ → ℝ}
    {s X₀ : ℝ → ℝ} {t : ℝ} (hwm0 : 0 < w_m 0) (hwmt : 0 < w_m t) (hX₀ : X₀ t = x 0 t)
    (hint : (σ / 2) * (∫ ξ in (0 : ℝ)..(s t), x ξ t) = Real.log (w_m 0 / w_m t) +
      ∫ τ in (0 : ℝ)..t, ((σ ^ 2 / 4) * (X₀ τ) ^ 2 - (σ / 2) * (1 / Ψ (X₀ τ) τ)))
    (hP2 : h t * v t = (h t * ε + (σ / 2) * x 0 t) * w_m t *
      Real.exp ((σ / 2) * ∫ ξ in (0 : ℝ)..(s t), x ξ t)) :
    h t * v t = (h t * ε + (σ / 2) * X₀ t) * w_m 0 * Real.exp
      (∫ τ in (0 : ℝ)..t, ((σ ^ 2 / 4) * (X₀ τ) ^ 2 - (σ / 2) * (1 / Ψ (X₀ τ) τ))) :=
  (convective_P2Star_iff_P3Star_cond hwm0 hwmt hX₀ hint).mp hP2

/-- Converse implication from `(8d)^*` to `(2d)^*` (`\label{convectiva_P2}`). -/
theorem convective_P3Star_to_P2Star_cond {ε σ : ℝ} {h v w_m : ℝ → ℝ} {x Ψ : ℝ → ℝ → ℝ}
    {s X₀ : ℝ → ℝ} {t : ℝ} (hwm0 : 0 < w_m 0) (hwmt : 0 < w_m t) (hX₀ : X₀ t = x 0 t)
    (hint : (σ / 2) * (∫ ξ in (0 : ℝ)..(s t), x ξ t) = Real.log (w_m 0 / w_m t) +
      ∫ τ in (0 : ℝ)..t, ((σ ^ 2 / 4) * (X₀ τ) ^ 2 - (σ / 2) * (1 / Ψ (X₀ τ) τ)))
    (hP3 : h t * v t = (h t * ε + (σ / 2) * X₀ t) * w_m 0 * Real.exp
      (∫ τ in (0 : ℝ)..t, ((σ ^ 2 / 4) * (X₀ τ) ^ 2 - (σ / 2) * (1 / Ψ (X₀ τ) τ)))) :
    h t * v t = (h t * ε + (σ / 2) * x 0 t) * w_m t *
      Real.exp ((σ / 2) * ∫ ξ in (0 : ℝ)..(s t), x ξ t) :=
  (convective_P2Star_iff_P3Star_cond hwm0 hwmt hX₀ hint).mpr hP3

private theorem exp_mul_bdryY_rn {m : ℝ} {X : ℝ → ℝ} {τ : ℝ} (hm : m ≠ 0)
    (hpos : 0 < 1 + m * X τ) : Real.exp (m * expSourceBoundaryY m X τ) = 1 + m * X τ := by
  rw [expSourceBoundaryY_apply, mul_div_cancel₀ _ hm, Real.exp_log hpos]

/-- Equivalence between `(8d)^*` and `(13d)^*` (`main.tex:586-594`) under (11)–(12). -/
theorem convective_P3Star_iff_P4Star_cond {ε σ m : ℝ} {h v w_m : ℝ → ℝ} {Ψ θ : ℝ → ℝ → ℝ}
    {X₀ Y₀ : ℝ → ℝ} {t : ℝ} (hm : m ≠ 0) (hY₀ : Y₀ = expSourceBoundaryY m X₀)
    (hθ : θ = expSourceTransformTheta m Ψ) (hpos_t : 0 < 1 + m * X₀ t)
    (hpos_int : ∀ τ ∈ Ι (0 : ℝ) t, 0 < 1 + m * X₀ τ) :
    (h t * v t = (h t * ε + (σ / 2) * X₀ t) * w_m 0 * Real.exp
      (∫ τ in (0 : ℝ)..t, ((σ ^ 2 / 4) * (X₀ τ) ^ 2 - (σ / 2) * (1 / Ψ (X₀ τ) τ)))) ↔
    (h t * v t = (h t * ε + σ * (Real.exp (m * Y₀ t) - 1) / (2 * m)) * w_m 0 *
      Real.exp (∫ τ in (0 : ℝ)..t, (σ ^ 2 * (Real.exp (m * Y₀ τ) - 1) ^ 2 / (4 * m ^ 2) -
        σ * Real.exp (m * Y₀ τ) / (2 * θ (Y₀ τ) τ)))) := by
  have hpre : σ * (Real.exp (m * Y₀ t) - 1) / (2 * m) = (σ / 2) * X₀ t := by
    rw [hY₀, exp_mul_bdryY_rn hm hpos_t]; field_simp [hm]; ring
  have hint : (∫ τ in (0 : ℝ)..t, (σ ^ 2 * (Real.exp (m * Y₀ τ) - 1) ^ 2 / (4 * m ^ 2) -
      σ * Real.exp (m * Y₀ τ) / (2 * θ (Y₀ τ) τ))) =
      ∫ τ in (0 : ℝ)..t, ((σ ^ 2 / 4) * (X₀ τ) ^ 2 - (σ / 2) * (1 / Ψ (X₀ τ) τ)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ hτ ↦ ?_)
    have hpos_τ := hpos_int τ hτ
    have hexp_τ : Real.exp (m * Y₀ τ) = 1 + m * X₀ τ := hY₀ ▸ exp_mul_bdryY_rn hm hpos_τ
    have hcX : expSourceCoordX m (expSourceBoundaryY m X₀ τ) = X₀ τ := by
      rw [expSourceCoordX_apply, exp_mul_bdryY_rn hm hpos_τ]; field_simp [hm]; ring
    have hθ_τ : θ (Y₀ τ) τ = Real.exp (m * Y₀ τ) * Ψ (X₀ τ) τ := by
      rw [hθ, hY₀, expSourceTransformTheta_apply, hcX, ← exp_mul_bdryY_rn hm hpos_τ]
    rw [hθ_τ, show σ ^ 2 * (Real.exp (m * Y₀ τ) - 1) ^ 2 / (4 * m ^ 2) =
        (σ ^ 2 / 4) * (X₀ τ) ^ 2 from by rw [hexp_τ]; field_simp [hm]; ring,
      show 2 * (Real.exp (m * Y₀ τ) * Ψ (X₀ τ) τ) = (2 * Ψ (X₀ τ) τ) * Real.exp (m * Y₀ τ) by
        ring, mul_div_mul_right σ _ (Real.exp_ne_zero _)]; ring
  rw [hpre, hint]

/-- Forward implication from `(8d)^*` to `(13d)^*` (`\label{convectiva_P4}`). -/
theorem convective_P3Star_to_P4Star_cond {ε σ m : ℝ} {h v w_m : ℝ → ℝ} {Ψ θ : ℝ → ℝ → ℝ}
    {X₀ Y₀ : ℝ → ℝ} {t : ℝ} (hm : m ≠ 0) (hY₀ : Y₀ = expSourceBoundaryY m X₀)
    (hθ : θ = expSourceTransformTheta m Ψ) (hpos_t : 0 < 1 + m * X₀ t)
    (hpos_int : ∀ τ ∈ Ι (0 : ℝ) t, 0 < 1 + m * X₀ τ)
    (hP3 : h t * v t = (h t * ε + (σ / 2) * X₀ t) * w_m 0 * Real.exp
      (∫ τ in (0 : ℝ)..t, ((σ ^ 2 / 4) * (X₀ τ) ^ 2 - (σ / 2) * (1 / Ψ (X₀ τ) τ)))) :
    h t * v t = (h t * ε + σ * (Real.exp (m * Y₀ t) - 1) / (2 * m)) * w_m 0 *
      Real.exp (∫ τ in (0 : ℝ)..t, (σ ^ 2 * (Real.exp (m * Y₀ τ) - 1) ^ 2 / (4 * m ^ 2) -
        σ * Real.exp (m * Y₀ τ) / (2 * θ (Y₀ τ) τ))) :=
  (convective_P3Star_iff_P4Star_cond hm hY₀ hθ hpos_t hpos_int).mp hP3

/-- Converse implication from `(13d)^*` to `(8d)^*` (`\label{convectiva_P3}`). -/
theorem convective_P4Star_to_P3Star_cond {ε σ m : ℝ} {h v w_m : ℝ → ℝ} {Ψ θ : ℝ → ℝ → ℝ}
    {X₀ Y₀ : ℝ → ℝ} {t : ℝ} (hm : m ≠ 0) (hY₀ : Y₀ = expSourceBoundaryY m X₀)
    (hθ : θ = expSourceTransformTheta m Ψ) (hpos_t : 0 < 1 + m * X₀ t)
    (hpos_int : ∀ τ ∈ Ι (0 : ℝ) t, 0 < 1 + m * X₀ τ)
    (hP4 : h t * v t = (h t * ε + σ * (Real.exp (m * Y₀ t) - 1) / (2 * m)) * w_m 0 *
      Real.exp (∫ τ in (0 : ℝ)..t, (σ ^ 2 * (Real.exp (m * Y₀ τ) - 1) ^ 2 / (4 * m ^ 2) -
        σ * Real.exp (m * Y₀ τ) / (2 * θ (Y₀ τ) τ)))) :
    h t * v t = (h t * ε + (σ / 2) * X₀ t) * w_m 0 * Real.exp
      (∫ τ in (0 : ℝ)..t, ((σ ^ 2 / 4) * (X₀ τ) ^ 2 - (σ / 2) * (1 / Ψ (X₀ τ) τ))) :=
  (convective_P3Star_iff_P4Star_cond hm hY₀ hθ hpos_t hpos_int).mpr hP4

/-! ### 2. Full Problem Equivalences `(P_1^*) ↔ (P_2^*) ↔ (P_3^*) ↔ (P_4^*)` -/

private theorem isOpen_movingDomain_rn {s : ℝ → ℝ}
    (hs : ∀ t, 0 < t → DifferentiableAt ℝ s t) : IsOpen (movingDomain s) :=
  isOpen_iff_mem_nhds.mpr fun ⟨z, t⟩ hp ↦ by
    rw [mem_movingDomain_iff] at hp
    exact ((continuousAt_snd.eventually (lt_mem_nhds hp.1)).and ((continuousAt_fst.eventually
      (lt_mem_nhds hp.2.1)).and ((((hs t hp.1).continuousAt.comp continuousAt_snd).sub
      continuousAt_fst).eventually (lt_mem_nhds (sub_pos.mpr hp.2.2))))).mono fun _ hq ↦
      mem_movingDomain_iff.mpr ⟨hq.1, hq.2.1, sub_pos.mp hq.2.2⟩

private theorem hasDerivAt_partialSpace_time_c2 {w : ℝ → ℝ → ℝ} {z t : ℝ}
    (hw : ContDiffAt ℝ 2 (Function.uncurry w) (z, t)) :
    HasDerivAt (fun τ ↦ partialSpace w z τ)
      (fderiv ℝ (fderiv ℝ (Function.uncurry w)) (z, t) (0, 1) (1, 0)) t := by
  have hev := (hw.eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt (by simp)
  have hps : (fun τ ↦ partialSpace w z τ) =ᶠ[𝓝 t]
      fun τ ↦ fderiv ℝ (Function.uncurry w) (z, τ) (1, 0) :=
    ((continuousAt_const.prodMk continuous_id.continuousAt).tendsto.eventually hev).mono
      fun τ hτ ↦ by
        dsimp only; rw [partialSpace_apply]
        exact (hτ.hasFDerivAt.comp_hasDerivAt z ((hasDerivAt_id' z).prodMk
          (hasDerivAt_const z τ))).deriv
  exact (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp (z, t)
    ((hw.fderiv_right (m :=
      1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt
    t ((hasDerivAt_const t z).prodMk (hasDerivAt_id' t))).congr_of_eventuallyEq hps

/-- Full Cole-Hopf transition `(P_1^*) → (P_2^*)` (`main.tex:580-595`), deriving all 8
conjuncts of `IsProblemP2StarSolution` without smuggled PDE, boundary, or integral assumptions. -/
theorem problemP1Star_to_problemP2Star {ε σ : ℝ} {h L v w_m : ℝ → ℝ} {w : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hσ : σ ≠ 0) (hAdm : IsAdmissibleStefanCoeffs L v w_m)
    (hP1 : IsProblemP1StarSolution ε h L v w_m w s)
    (hw_ne : ∀ z t, 0 < t → 0 ≤ z → z ≤ s t → w z t ≠ 0)
    (hw_c2 : ∀ p ∈ movingDomain s, ContDiffAt ℝ 2 (Function.uncurry w) p)
    (hd_wzz : ∀ p ∈ movingDomain s, DifferentiableAt ℝ (fun ξ ↦ partialSpace2 w ξ p.2) p.1)
    (hwzzz_cont : ContinuousOn (Function.uncurry (partialSpace3 w)) (movingDomain s))
    (hw_cont_slice : ContinuousOn (Function.uncurry w) (closedMovingSlice s))
    (hwz_cont_slice : ContinuousOn (Function.uncurry (partialSpace w)) (closedMovingSlice s))
    (hw_diff_s : ∀ t, 0 < t → DifferentiableAt ℝ (Function.uncurry w) (s t, t))
    (hd_wzs : ∀ t, 0 < t → DifferentiableAt ℝ (fun ξ ↦ partialSpace w ξ t) (s t))
    (hwzz_cont_s : ∀ t, 0 < t →
      ContinuousWithinAt (Function.uncurry (partialSpace2 w)) (movingDomain s) (s t, t))
    (hwt_cont_s : ∀ t, 0 < t →
      ContinuousWithinAt (Function.uncurry (partialTime w)) (movingDomain s) (s t, t)) :
    IsProblemP2StarSolution ε σ h L v w_m (coleHopfTransform σ w) s := by
  rcases isProblemP1StarSolution_iff.mp hP1 with
    ⟨hs_pos, hs_diff, hw_reg, h_heat, h_stefan, hws, hconv, hs_zero⟩
  rcases isClassicalHeatRegOn_iff.mp hw_reg with ⟨hw_cD, hwz_cD, hwt_cD, hwzz_cD, hw_diff⟩
  have h_open := isOpen_movingDomain_rn hs_diff
  have hw_nhds (z t : ℝ) (ht : 0 < t) (hz0 : 0 < z) (hzs : z < s t) : ∀ᶠ ξ in 𝓝 z,
      w ξ t ≠ 0 ∧ DifferentiableAt ℝ (fun η ↦ w η t) ξ ∧
      DifferentiableAt ℝ (fun η ↦ partialSpace w η t) ξ :=
    ((continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually
      (h_open.mem_nhds (mem_movingDomain_iff.mpr ⟨ht, hz0, hzs⟩))).mono fun ξ hξ ↦
      have hM := mem_movingDomain_iff.mp hξ
      ⟨hw_ne ξ t hM.1 hM.2.1.le hM.2.2.le, (hw_diff (ξ, t) hξ).1, (hw_diff (ξ, t) hξ).2.2⟩
  have h_heat_z (z t : ℝ) (ht : 0 < t) (hz0 : 0 < z) (hzs : z < s t) :
      partialSpace3 w z t = partialTime (partialSpace w) z t := by
    have h_eq : (fun ξ ↦ partialSpace2 w ξ t) =ᶠ[𝓝 z] fun ξ ↦ partialTime w ξ t :=
      ((continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually
        (h_open.mem_nhds (mem_movingDomain_iff.mpr ⟨ht, hz0, hzs⟩))).mono fun ξ hξ ↦
        have hM := mem_movingDomain_iff.mp hξ; h_heat ξ t hM.1 hM.2.1 hM.2.2
    rw [partialSpace3_apply, show deriv (deriv (fun ξ ↦ w ξ t)) = fun ξ ↦ partialSpace2 w ξ t from
      funext fun ξ ↦ (partialSpace2_apply w ξ t).symm, h_eq.deriv_eq, ← partialSpace_apply]
    exact partialSpace_partialTime_eq (hw_c2 (z, t) (mem_movingDomain_iff.mpr ⟨ht, hz0, hzs⟩))
  have hd_wzt (p) (hp : p ∈ movingDomain s) :=
    (hasDerivAt_partialSpace_time_c2 (hw_c2 p hp)).differentiableAt
  have hwzt_cont : ContinuousOn (Function.uncurry (partialTime (partialSpace w))) (movingDomain s)
    :=
    fun p hp ↦ ((((hw_c2 p hp).fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv
      (by simp)).clm_apply continuousAt_const |>.clm_apply
      continuousAt_const).continuousWithinAt.congr
      (fun q hq ↦ by rw [Function.uncurry_apply_pair, partialTime_apply,
        (hasDerivAt_partialSpace_time_c2 (hw_c2 q hq)).deriv])
      (by rw [Function.uncurry_apply_pair, partialTime_apply,
        (hasDerivAt_partialSpace_time_c2 (hw_c2 p hp)).deriv])
  have hx_reg : IsClassicalHeatRegOn (coleHopfTransform σ w) (movingDomain s) := by
    have hne (p) (hp : p ∈ movingDomain s) : w p.1 p.2 ≠ 0 :=
      let h := mem_movingDomain_iff.mp hp; hw_ne p.1 p.2 h.1 h.2.1.le h.2.2.le
    have hne_k (k : ℕ) (p) (hp : p ∈ movingDomain s) : Function.uncurry w p ^ k ≠ 0 :=
      pow_ne_zero k (hne p hp)
    have hxc : ContinuousOn (Function.uncurry (coleHopfTransform σ w)) (movingDomain s) := by
      rw [show Function.uncurry (coleHopfTransform σ w) = fun p : ℝ × ℝ ↦ -(2 / σ) *
          (Function.uncurry (partialSpace w) p / Function.uncurry w p) from
        funext fun ⟨z, t⟩ ↦ coleHopfTransform_apply σ w z t]
      exact continuousOn_const.mul (hwz_cD.div hw_cD hne)
    refine isClassicalHeatRegOn_iff.mpr ⟨hxc,
      ((continuousOn_const (c := -(2 / σ))).mul ((hwzz_cD.div hw_cD hne).sub
        ((hwz_cD.pow 2).div (hw_cD.pow 2) (hne_k 2)))).congr (fun p hp ↦ by
          simpa [Function.uncurry] using coleHopfTransform_partialSpace σ w p.1 p.2
            (hne p hp) (hw_diff p hp).1 (hw_diff p hp).2.2),
      ((continuousOn_const (c := -(2 / σ))).mul ((hwzt_cont.div hw_cD hne).sub
        ((hwz_cD.mul hwt_cD).div (hw_cD.pow 2) (hne_k 2)))).congr (fun p hp ↦ by
          simpa [Function.uncurry] using coleHopfTransform_partialTime σ w p.1 p.2
            (hne p hp) (hw_diff p hp).2.1 (hd_wzt p hp)),
      ((continuousOn_const (c := -(2 / σ))).mul (((hwzzz_cont.div hw_cD hne).sub
        (((continuousOn_const (c := (3 : ℝ)).mul hwz_cD).mul hwzz_cD).div (hw_cD.pow 2)
          (hne_k 2))).add ((continuousOn_const (c := (2 : ℝ)).mul (hwz_cD.pow 3)).div
          (hw_cD.pow 3) (hne_k 3)))).congr (fun p hp ↦ by
          have hM := mem_movingDomain_iff.mp hp
          simpa [Function.uncurry] using coleHopfTransform_partialSpace2 σ w p.1 p.2
            (hw_nhds p.1 p.2 hM.1 hM.2.1 hM.2.2) (hd_wzz p hp)),
      fun p hp ↦ by
        have hM := mem_movingDomain_iff.mp hp; have hne' := hne p hp
        have hf1 : (fun ξ ↦ coleHopfTransform σ w ξ p.2) = fun ξ ↦ -(2 / σ) *
            (partialSpace w ξ p.2 / w ξ p.2) := funext (coleHopfTransform_apply σ w · p.2)
        have hf2 : (fun τ ↦ coleHopfTransform σ w p.1 τ) = fun τ ↦ -(2 / σ) *
            (partialSpace w p.1 τ / w p.1 τ) := funext (coleHopfTransform_apply σ w p.1 ·)
        exact ⟨hf1 ▸ ((hw_diff p hp).2.2.div (hw_diff p hp).1 hne').const_mul _,
          hf2 ▸ ((hd_wzt p hp).div (hw_diff p hp).2.1 hne').const_mul _,
          ((((hd_wzz p hp).div (hw_diff p hp).1 hne').sub (((hw_diff p hp).2.2.pow 2).div
            ((hw_diff p hp).1.pow 2) (pow_ne_zero 2 hne'))).const_mul _).congr_of_eventuallyEq
            ((hw_nhds p.1 p.2 hM.1 hM.2.1 hM.2.2).mono fun ξ ⟨h1, h2, h3⟩ ↦
              coleHopfTransform_partialSpace σ w ξ p.2 h1 h2 h3)⟩⟩
  refine isProblemP2StarSolution_iff.mpr ⟨hs_pos, hs_diff, hx_reg, fun z t ht hz0 hzs ↦
      have hp : (z, t) ∈ movingDomain s := mem_movingDomain_iff.mpr ⟨ht, hz0, hzs⟩
      coleHopfTransform_burgers_eq σ w z t hσ (hw_nhds z t ht hz0 hzs) (hd_wzz (z, t) hp)
        (hw_diff (z, t) hp).2.1 (hd_wzt (z,
          t) hp) (h_heat z t ht hz0 hzs) (h_heat_z z t ht hz0 hzs),
    fun t ht ↦ coleHopfTransform_boundary_s σ L w_m w s t hσ (hAdm.wm_ne_zero ht)
      (h_stefan t ht).2 (hws t ht),
    fun t ht ↦ ?_, fun t ht ↦ ?_, hs_zero⟩
  · have h_ch : partialSpace w (s t) t * deriv s t + partialTime w (s t) t = deriv w_m t :=
      ((hasDerivAt_comp_curve (hw_diff_s t ht) (hs_diff t ht)).congr_of_eventuallyEq
        (Filter.EventuallyEq.symm ((isOpen_Ioi.eventually_mem ht).mono fun τ hτ ↦
          hws τ hτ))).unique (hAdm.differentiableAt_wm ht).hasDerivAt
    have hγ : Tendsto (fun ξ : ℝ ↦ (ξ, t)) (𝓝[<] (s t)) (𝓝[movingDomain s] (s t, t)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(continuous_id.prodMk continuous_const).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds, Filter.Eventually.mono (Ioo_mem_nhdsLT (hs_pos t ht)) fun ξ hξ ↦
          mem_movingDomain_iff.mpr ⟨ht, hξ.1, hξ.2⟩⟩
    have heq_s := tendsto_nhds_unique_of_eventuallyEq ((hwzz_cont_s t ht).tendsto.comp hγ)
      ((hwt_cont_s t ht).tendsto.comp hγ)
      (Filter.Eventually.mono (Ioo_mem_nhdsLT (hs_pos t ht)) fun ξ hξ ↦ h_heat ξ t ht hξ.1 hξ.2)
    refine ⟨?_, coleHopfTransform_partialSpace_boundary_s σ L w_m w s t hσ (hAdm.wm_ne_zero ht)
      (hAdm.L_ne_zero ht) (h_stefan t ht).1 (hd_wzs t ht) (h_stefan t ht).2 (hws t ht) heq_s h_ch⟩
    rw [show (fun ξ ↦ coleHopfTransform σ w ξ t) = fun ξ ↦ -(2 / σ) *
        (partialSpace w ξ t / w ξ t) from funext (coleHopfTransform_apply σ w · t)]
    exact ((hd_wzs t ht).div (h_stefan t ht).1 ((hws t ht).symm ▸ hAdm.wm_ne_zero ht)).const_mul _
  · have hw_Icc : ContinuousOn (fun η ↦ w η t) (Icc 0 (s t)) := hw_cont_slice.comp
      (continuousOn_id.prodMk continuousOn_const) fun _ hξ ↦ mem_closedMovingSlice_iff.mpr ⟨ht,
        hξ.1, hξ.2⟩
    have hw_ne_Icc : ∀ ξ ∈ Icc 0 (s t), w ξ t ≠ 0 := fun ξ hξ ↦ hw_ne ξ t ht hξ.1 hξ.2
    have hwz_Icc : ContinuousOn (fun η ↦ partialSpace w η t) (Icc 0 (s t)) := hwz_cont_slice.comp
      (continuousOn_id.prodMk continuousOn_const) fun _ hξ ↦ mem_closedMovingSlice_iff.mpr ⟨ht,
        hξ.1, hξ.2⟩
    have hint_x : IntervalIntegrable (fun ξ ↦ coleHopfTransform σ w ξ t) volume 0 (s t) := by
      rw [show (fun η ↦ coleHopfTransform σ w η t) = fun η ↦ -(2 / σ) *
          (partialSpace w η t / w η t) from funext (coleHopfTransform_apply σ w · t)]
      exact ((continuousOn_const.mul (hwz_Icc.div hw_Icc hw_ne_Icc)).mono
        (uIcc_of_le (hs_pos t ht).le ▸ subset_rfl)).intervalIntegrable
    have hw0_pos : 0 < w 0 t := by
      by_contra hle; push Not at hle
      obtain ⟨ξ, hξm, hξ0⟩ := intermediate_value_Icc (hs_pos t ht).le hw_Icc
        ⟨hle, hws t ht ▸ (hAdm.wm_pos ht).le⟩
      exact hw_ne_Icc ξ hξm hξ0
    have hint_eq := coleHopfTransform_integral_eq_Ioo σ (fun τ ↦ w 0 τ) w_m w s t (hs_pos t ht)
      hw0_pos.ne' (hAdm.wm_ne_zero ht) hw_Icc hw_ne_Icc
      (fun ξ hξ ↦ (hw_diff (ξ, t) (mem_movingDomain_iff.mpr ⟨ht, hξ.1,
        hξ.2⟩)).1) hint_x (hws t ht) rfl
    have hw0_repr : w 0 t =
      w_m t * Real.exp ((σ / 2) * ∫ ξ in (0 : ℝ)..(s t), coleHopfTransform σ w ξ t) := by
      rw [hint_eq, show (σ / 2) * ((2 / σ) * Real.log (w 0 t / w_m t)) = Real.log (w 0 t / w_m t) by
        field_simp [hσ], Real.exp_log (div_pos hw0_pos (hAdm.wm_pos ht)),
          mul_div_cancel₀ _ (hAdm.wm_ne_zero ht)]
    exact ⟨hint_x, convective_P1Star_to_P2Star_cond (hconv t ht).2 rfl hw0_repr hw0_pos.ne' hσ⟩

private theorem hasDerivAt_invCH_space_rn (σ : ℝ) (w_m : ℝ → ℝ) (x : ℝ → ℝ → ℝ) (s : ℝ → ℝ)
    (z t : ℝ) (hx_int : IntervalIntegrable (fun η ↦ x η t) volume (s t) z)
    (hx_nhds : ∃ V, IsOpen V ∧ z ∈ V ∧ ContinuousOn (fun η ↦ x η t) V) :
    HasDerivAt (fun ξ ↦ inverseColeHopfTransform σ w_m x s ξ t)
      (-(σ / 2) * inverseColeHopfTransform σ w_m x s z t * x z t) z := by
  rcases hx_nhds with ⟨V, hV_open, hzV, hx_V⟩
  have hu : HasDerivAt (fun ξ ↦ ∫ η in (s t)..ξ, x η t) (x z t) z :=
    (intervalIntegral.integral_hasStrictDerivAt_right hx_int
      (hx_V.stronglyMeasurableAtFilter hV_open z hzV)
      (hx_V.continuousAt (hV_open.mem_nhds hzV))).hasDerivAt
  have hl : HasDerivAt (fun ξ ↦ ∫ η in ξ..(s t), x η t) (-x z t) z := by
    convert hu.neg using 1; ext ξ; exact integral_symm (s t) ξ
  convert ((hl.const_mul (σ / 2)).exp).const_mul (w_m t) using 1
  · ext ξ; rw [inverseColeHopfTransform_apply]
  · rw [inverseColeHopfTransform_apply]; ring

/-- Full inverse Cole-Hopf transition `(P_2^*) → (P_1^*)` (`main.tex:580-595`), deriving all 8
conjuncts of `IsProblemP1StarSolution` including `DifferentiableAt` at `z = 0` and `(1d)^*`. -/
theorem problemP2Star_to_problemP1Star {ε σ : ℝ} {h L v w_m : ℝ → ℝ} {x : ℝ → ℝ → ℝ} {s : ℝ → ℝ}
    (hσ : σ ≠ 0) (hAdm : IsAdmissibleStefanCoeffs L v w_m)
    (hP2 : IsProblemP2StarSolution ε σ h L v w_m x s)
    (hxz_cont_slice : ContinuousOn (Function.uncurry (partialSpace x)) (closedMovingSlice s))
    (hx_open : ∀ t, 0 < t → ∃ U : Set (ℝ × ℝ), IsOpen U ∧ (Icc 0 (s t) ×ˢ {t}) ⊆ U ∧
      ContinuousOn (Function.uncurry x) U ∧ ContinuousOn (Function.uncurry (partialTime x)) U ∧
      ∀ q ∈ U, DifferentiableAt ℝ (fun τ ↦ x q.1 τ) q.2) :
    IsProblemP1StarSolution ε h L v w_m (inverseColeHopfTransform σ w_m x s) s := by
  rcases isProblemP2StarSolution_iff.mp hP2 with ⟨hs_pos, hs_diff, hx_reg, h3a, h3b, h3c, h3d,
    hs_zero⟩
  rcases isClassicalHeatRegOn_iff.mp hx_reg with ⟨hx_cD, hxz_cD, _, _, hx_diff_D⟩
  have hx_cont_slice : ContinuousOn (Function.uncurry x) (closedMovingSlice s) := fun p hp ↦ by
    obtain ⟨U, hU_open, hU_sub, hx_U, _, _⟩ := hx_open p.2 (mem_closedMovingSlice_iff.mp hp).1
    have hpS := mem_closedMovingSlice_iff.mp hp
    exact (hx_U.continuousAt (hU_open.mem_nhds (hU_sub ⟨⟨hpS.2.1, hpS.2.2⟩,
      rfl⟩))).continuousWithinAt
  have hx_slice_data (z t : ℝ) (ht : 0 < t) (hz0 : 0 ≤ z) (hzs : z ≤ s t) :
      IntervalIntegrable (fun η ↦ x η t) volume (s t) z ∧
      ∃ V, IsOpen V ∧ z ∈ V ∧ ContinuousOn (fun η ↦ x η t) V := by
    obtain ⟨U, hU_open, hU_sub, hx_U, _, _⟩ := hx_open t ht
    have hx_V : ContinuousOn (fun η ↦ x η t) {η | (η, t) ∈ U} :=
      hx_U.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hη ↦ hη
    exact ⟨(hx_V.mono fun η hη ↦ hU_sub ⟨uIcc_subset_Icc ⟨(hs_pos t ht).le, le_rfl⟩
      ⟨hz0, hzs⟩ hη, rfl⟩).intervalIntegrable, _,
      hU_open.preimage (continuous_id.prodMk continuous_const), hU_sub ⟨⟨hz0, hzs⟩, rfl⟩, hx_V⟩
  have h_leibniz (z t : ℝ) (ht : 0 < t) (hz0 : 0 ≤ z) (hzs : z ≤ s t) :
      HasDerivAt (fun τ ↦ ∫ ξ in z..(s τ), x ξ τ)
        ((∫ ξ in z..(s t), partialTime x ξ t) + x (s t) t * deriv s t) t := by
    obtain ⟨U, hU_open, hU_sub, hx_U, hxt_U, hxt_diff_U⟩ := hx_open t ht
    refine (hasDerivAt_intervalIntegral_moving_right hU_open
      (fun q hq ↦ hU_sub ⟨uIcc_subset_Icc ⟨hz0, hzs⟩ ⟨(hs_pos t ht).le, le_rfl⟩ hq.1, hq.2⟩)
      (hs_diff t ht).hasDerivAt hx_U hxt_U
      fun q hq ↦ hasDerivAt_partialTime (hxt_diff_U q hq)).congr_deriv ?_; ring
  have hd_time (z t : ℝ) (ht : 0 < t) (hz0 : 0 < z) (hzs : z < s t) :
      DifferentiableAt ℝ (fun τ ↦ inverseColeHopfTransform σ w_m x s z τ) t :=
    (((hAdm.differentiableAt_wm ht).hasDerivAt.mul ((h_leibniz z t ht hz0.le hzs.le).const_mul
      (σ / 2)).exp).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (inverseColeHopfTransform_apply σ w_m x s z ·))).differentiableAt
  have hd_space2 (z t : ℝ) (ht : 0 < t) (hz0 : 0 < z) (hzs : z < s t) :
      DifferentiableAt ℝ (fun ξ ↦ partialSpace (inverseColeHopfTransform σ w_m x s) ξ t) z := by
    obtain ⟨V, hV_open, hzV, hx_V⟩ := (hx_slice_data z t ht hz0.le hzs.le).2
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp hV_open z hzV
    have h_ev : (fun ξ ↦ partialSpace (inverseColeHopfTransform σ w_m x s) ξ t) =ᶠ[𝓝 z]
        fun ξ ↦ -(σ / 2) * inverseColeHopfTransform σ w_m x s ξ t * x ξ t := by
      filter_upwards [Metric.ball_mem_nhds z hδ_pos] with ξ hξ
      have hint_zξ : IntervalIntegrable (fun η ↦ x η t) volume z ξ :=
        (hx_V.mono fun η hη ↦ hδ <| by
          rw [Metric.mem_ball, Real.dist_eq] at hξ ⊢
          rcases mem_uIcc.mp hη with ⟨h1, _⟩ | ⟨_, h2⟩
          · rw [abs_of_nonneg (sub_nonneg.mpr h1)]; linarith [le_abs_self (ξ - z)]
          · rw [abs_of_nonpos (sub_nonpos.mpr h2)]; linarith [neg_le_abs (ξ -
            z)]).intervalIntegrable
      exact inverseColeHopfTransform_partialSpace σ w_m x s ξ t
        ((hx_slice_data z t ht hz0.le hzs.le).1.trans hint_zξ)
        ⟨Metric.ball z δ, Metric.isOpen_ball, hξ, hx_V.mono hδ⟩
    exact ((((hasDerivAt_invCH_space_rn σ w_m x s z t (hx_slice_data z t ht hz0.le hzs.le).1
      ⟨V, hV_open, hzV, hx_V⟩).const_mul (-(σ / 2))).fun_mul
      (hasDerivAt_partialSpace (hx_diff_D (z, t)
        (mem_movingDomain_iff.mpr ⟨ht, hz0, hzs⟩)).1)).congr_of_eventuallyEq h_ev).differentiableAt
  have hw_heat (z t : ℝ) (ht : 0 < t) (hz0 : 0 < z) (hzs : z < s t) :
      partialSpace2 (inverseColeHopfTransform σ w_m x s) z t =
        partialTime (inverseColeHopfTransform σ w_m x s) z t := by
    have ⟨hint_z, hnhds_z⟩ := hx_slice_data z t ht hz0.le hzs.le
    obtain ⟨U, _, hU_sub, _, hxt_U, _⟩ := hx_open t ht
    have h_int := burgers_integral_identity_aux22_Ioo σ x s z t hzs
      (hx_cont_slice.comp (continuousOn_id.prodMk continuousOn_const) fun _ hη ↦
        mem_closedMovingSlice_iff.mpr ⟨ht, le_trans hz0.le hη.1, hη.2⟩)
      (hxz_cont_slice.comp (continuousOn_id.prodMk continuousOn_const) fun _ hη ↦
        mem_closedMovingSlice_iff.mpr ⟨ht, le_trans hz0.le hη.1, hη.2⟩)
      (fun ξ hξ ↦ h3a ξ t ht (lt_trans hz0 hξ.1) hξ.2)
      (fun ξ hξ ↦ (hx_diff_D (ξ, t) (mem_movingDomain_iff.mpr ⟨ht, lt_trans hz0 hξ.1, hξ.2⟩)).1)
      (fun ξ hξ ↦ (hx_diff_D (ξ, t) (mem_movingDomain_iff.mpr ⟨ht, lt_trans hz0 hξ.1, hξ.2⟩)).2.2)
      (hxt_U.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hη ↦
        hU_sub ⟨uIcc_subset_Icc ⟨hz0.le, hzs.le⟩ ⟨(hs_pos t ht).le, le_rfl⟩ hη,
          rfl⟩).intervalIntegrable
    rw [inverseColeHopfTransform_partialSpace2 σ w_m x s z t hint_z hnhds_z
        (hx_diff_D (z, t) (mem_movingDomain_iff.mpr ⟨ht, hz0, hzs⟩)).1,
      inverseColeHopfTransform_partialTime σ w_m x s z t (hAdm.wm_ne_zero ht)
        (hAdm.differentiableAt_wm ht) (h_leibniz z t ht hz0.le hzs.le), h_int, (h3c t ht).2,
          h3b t ht]
    field_simp [hσ, hAdm.wm_ne_zero ht, hAdm.L_ne_zero ht]; ring
  have hw_reg : IsClassicalHeatRegOn (inverseColeHopfTransform σ w_m x s) (movingDomain s) := by
    let w := inverseColeHopfTransform σ w_m x s
    have hw_cont : ContinuousOn (Function.uncurry w) (movingDomain s) := by
      have hint_cont := (continuousOn_intervalIntegral_moving_left continuousOn_const
        (fun t ht ↦ (hs_diff t ht).continuousAt.continuousWithinAt) (fun t ht ↦ (hs_pos t ht).le)
        (hx_cont_slice.mono fun _ hq ↦ mem_closedMovingSlice_iff.mpr hq)).mono fun _ hp ↦
        have hM := mem_movingDomain_iff.mp hp; ⟨hM.1, hM.2.1.le, hM.2.2.le⟩
      rw [show Function.uncurry w = fun p : ℝ × ℝ ↦ w_m p.2 *
          Real.exp ((σ / 2) * ∫ ξ in p.1..(s p.2), x ξ p.2) from
        funext fun ⟨z, t⟩ ↦ inverseColeHopfTransform_apply σ w_m x s z t]
      exact (hAdm.continuousOn_wm.comp continuous_snd.continuousOn fun _ hp ↦
        (mem_movingDomain_iff.mp hp).1).mul
        (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hint_cont))
    have hwzz_cont : ContinuousOn (Function.uncurry (partialSpace2 w)) (movingDomain s) :=
      (hw_cont.mul (((continuousOn_const (c := σ ^ 2 / 4)).mul (hx_cD.pow 2)).sub
        ((continuousOn_const (c := σ / 2)).mul hxz_cD))).congr fun p hp ↦ by
        have hM := mem_movingDomain_iff.mp hp
        have ⟨hz, hnz⟩ := hx_slice_data p.1 p.2 hM.1 hM.2.1.le hM.2.2.le
        simpa [Function.uncurry] using inverseColeHopfTransform_partialSpace2 σ w_m x s p.1 p.2 hz
          hnz (hx_diff_D p hp).1
    refine isClassicalHeatRegOn_iff.mpr ⟨hw_cont,
      (((continuousOn_const (c := -(σ / 2))).mul hw_cont).mul hx_cD).congr (fun p hp ↦ by
        have hM := mem_movingDomain_iff.mp hp
        have ⟨hz, hnz⟩ := hx_slice_data p.1 p.2 hM.1 hM.2.1.le hM.2.2.le
        simpa [Function.uncurry] using
          inverseColeHopfTransform_partialSpace σ w_m x s p.1 p.2 hz hnz),
      hwzz_cont.congr (fun p hp ↦ have hM := mem_movingDomain_iff.mp hp
        (hw_heat p.1 p.2 hM.1 hM.2.1 hM.2.2).symm),
      hwzz_cont, fun p hp ↦ by
        have hM := mem_movingDomain_iff.mp hp
        have ⟨hz, hnz⟩ := hx_slice_data p.1 p.2 hM.1 hM.2.1.le hM.2.2.le
        exact ⟨(hasDerivAt_invCH_space_rn σ w_m x s p.1 p.2 hz hnz).differentiableAt,
          hd_time p.1 p.2 hM.1 hM.2.1 hM.2.2, hd_space2 p.1 p.2 hM.1 hM.2.1 hM.2.2⟩⟩
  refine isProblemP1StarSolution_iff.mpr ⟨hs_pos, hs_diff, hw_reg, hw_heat, fun t ht ↦ ?_,
    fun _ _ ↦ inverseColeHopfTransform_eval_s σ w_m x s _, fun t ht ↦ ?_, hs_zero⟩
  · have ⟨hs, hns⟩ := hx_slice_data (s t) t ht (hs_pos t ht).le le_rfl
    refine ⟨(hasDerivAt_invCH_space_rn σ w_m x s (s t) t hs hns).differentiableAt, ?_⟩
    rw [inverseColeHopfTransform_partialSpace σ w_m x s (s t) t hs hns,
      inverseColeHopfTransform_eval_s, h3b t ht]; field_simp [hσ, hAdm.wm_ne_zero ht]
  · have ⟨h0, hn0⟩ := hx_slice_data 0 t ht le_rfl (hs_pos t ht).le
    have hps0 : partialSpace (inverseColeHopfTransform σ w_m x s) 0 t =
        -(σ / 2) * x 0 t * inverseColeHopfTransform σ w_m x s 0 t := by
      rw [inverseColeHopfTransform_partialSpace σ w_m x s 0 t h0 hn0]; ring
    exact ⟨(hasDerivAt_invCH_space_rn σ w_m x s 0 t h0 hn0).differentiableAt,
      convective_P2Star_to_P1Star_cond (h3d t ht).2 rfl hps0⟩

/-- Full Bäcklund reciprocal transition `(P_2^*) → (P_3^*)` (`main.tex:580-595`), reusing
`reciprocal_P2_to_P3_core` to derive all 9 conjuncts of `IsProblemP3StarSolution`. -/
theorem problemP2Star_to_problemP3Star {ε σ : ℝ} {h L v w_m : ℝ → ℝ} {x : ℝ → ℝ → ℝ}
    {s : ℝ → ℝ} {Ψ : ℝ → ℝ → ℝ} (hσ : σ ≠ 0) (hadm : IsAdmissibleStefanCoeffs L v w_m)
    (hwm0 : 0 < w_m 0) (hwm_cont0 : ContinuousWithinAt w_m (Ici 0) 0)
    (hp2 : IsProblemP2StarSolution ε σ h L v w_m x s)
    (hs_cont0 : ContinuousWithinAt s (Ici 0) 0)
    (hx00 : x 0 0 = 0) (hback : IsReciprocalBacklundOn σ x s Ψ)
    (hΨ_pos : ∀ z t, 0 < t → 0 ≤ z → z ≤ s t → 0 < Ψ (x z t) t)
    (hx_c2 : ∀ p ∈ movingDomain s, ContDiffAt ℝ 2 (Function.uncurry x) p)
    (hx_cont_slice : ContinuousOn (Function.uncurry x) (closedMovingSlice s))
    (hxz_cont_slice : ContinuousOn (Function.uncurry (partialSpace x)) (closedMovingSlice s))
    (hx_open : ∀ t, 0 < t → ∃ U : Set (ℝ × ℝ), IsOpen U ∧ (Icc 0 (s t) ×ˢ {t}) ⊆ U ∧
      ContinuousOn (Function.uncurry x) U ∧ ContinuousOn (Function.uncurry (partialTime x)) U ∧
      ∀ q ∈ U, DifferentiableAt ℝ (fun τ ↦ x q.1 τ) q.2)
    (hx_diff_s : ∀ t, 0 < t → DifferentiableAt ℝ (Function.uncurry x) (s t, t))
    (hx_cont0 : ContinuousWithinAt (fun τ ↦ x 0 τ) (Ici 0) 0)
    (hx_s_cont0 : ContinuousWithinAt (fun τ ↦ x (s τ) τ) (Ici 0) 0)
    (hx_bound0 : ∃ δ C, 0 < δ ∧
      (∀ ξ τ, 0 < τ → τ < δ → ξ ∈ uIcc 0 (s τ) → ‖x ξ τ‖ ≤ C) ∧
      (∀ τ, 0 < τ → τ < δ → ‖partialSpace x 0 τ‖ ≤ C ∧ ‖partialTime x 0 τ‖ ≤ C ∧
        ‖partialSpace x (s τ) τ‖ ≤ C ∧ ‖partialTime x (s τ) τ‖ ≤ C ∧ ‖deriv s τ‖ ≤ C))
    (hΨ_diff_at : ∀ p ∈ reciprocalDomain (reciprocalBoundaryX0 x) (reciprocalBoundaryX1 x s),
      DifferentiableAt ℝ (Function.uncurry Ψ) p)
    (hΨx_cont : ContinuousOn (Function.uncurry (partialSpace Ψ))
      (reciprocalDomain (reciprocalBoundaryX0 x) (reciprocalBoundaryX1 x s)))
    (hΨt_cont : ContinuousOn (Function.uncurry (partialTime Ψ))
      (reciprocalDomain (reciprocalBoundaryX0 x) (reciprocalBoundaryX1 x s)))
    (hΨxx_diff : ∀ p ∈ reciprocalDomain (reciprocalBoundaryX0 x) (reciprocalBoundaryX1 x s),
      DifferentiableAt ℝ (fun ξ ↦ partialSpace Ψ ξ p.2) p.1)
    (hΨ_diff_bdry : ∀ t, 0 < t → DifferentiableAt ℝ (fun ξ ↦ Ψ ξ t) (reciprocalBoundaryX0 x t) ∧
      DifferentiableAt ℝ (fun ξ ↦ Ψ ξ t) (reciprocalBoundaryX1 x s t)) :
    IsProblemP3StarSolution ε σ h L v w_m Ψ
      (reciprocalBoundaryX0 x) (reciprocalBoundaryX1 x s) := by
  rcases isProblemP2StarSolution_iff.mp hp2 with ⟨hs_pos, hs_diff, hx_reg, h3a, h3b, h3c, h3d, hs0⟩
  rcases reciprocal_P2_to_P3_core σ L v w_m x s Ψ hσ hadm hwm0 hwm_cont0 hs_pos hs_diff
    hs_cont0 hs0 hx_reg h3a h3b (fun t ht ↦ (h3c t ht).2) hback hΨ_pos hx_c2 hx_cont_slice
    hxz_cont_slice hx_open hx_diff_s hx_cont0 hx_s_cont0 hx_bound0 hΨ_diff_at hΨx_cont
    hΨt_cont hΨxx_diff hΨ_diff_bdry with
    ⟨hX_lt, hΨ_ne, hreg, hbdry, h8a, h8b, h8c, h8d, h8e⟩
  exact isProblemP3StarSolution_iff.mpr <| isProblemP3StarSolutionWithInit_iff.mpr
    ⟨hX_lt, hΨ_ne, hreg, hbdry, h8a, fun t ht ↦ by simpa [hx00] using h8b t ht, h8c,
      fun t ht ↦ ⟨(h8d t ht).1, convective_P2Star_to_P3Star_cond hwm0 (hadm.wm_pos ht)
        (reciprocalBoundaryX0_apply x t) (h8d t ht).2 (h3d t ht).2⟩,
      fun t ht ↦ by simpa [hx00] using h8e t ht⟩

/-- Full inverse reciprocal transition `(P_3^*) → (P_2^*)` (`main.tex:580-595`), reusing
`inverseReciprocal_P3_to_P2_core` to derive all 8 conjuncts of `IsProblemP2StarSolution`. -/
theorem problemP3Star_to_problemP2Star {ε σ : ℝ} {h L v w_m : ℝ → ℝ} {Ψ : ℝ → ℝ → ℝ}
    {X₀ X₁ : ℝ → ℝ} (hσ : σ ≠ 0) (hadm : IsAdmissibleStefanCoeffs L v w_m)
    (hwm0 : 0 < w_m 0) (hwm_cont0 : ContinuousWithinAt w_m (Ici 0) 0)
    (hp3 : IsProblemP3StarSolution ε σ h L v w_m Ψ X₀ X₁)
    (hX0_zero : X₀ 0 = 0) (hX1_zero : X₁ 0 = 0)
    (hΨ_pos : ∀ x t, 0 < t → X₀ t ≤ x → x ≤ X₁ t → 0 < Ψ x t)
    (hΨ_open : ∀ t, 0 < t → ∃ U : Set (ℝ × ℝ), IsOpen U ∧ (Icc (X₀ t) (X₁ t) ×ˢ {t}) ⊆ U ∧
      ContinuousOn (Function.uncurry Ψ) U ∧ ContinuousOn (Function.uncurry (partialSpace Ψ)) U ∧
      ContinuousOn (Function.uncurry (partialTime Ψ)) U ∧
      ∀ q ∈ U, DifferentiableAt ℝ (fun ξ ↦ Ψ ξ q.2) q.1 ∧ DifferentiableAt ℝ (fun τ ↦ Ψ q.1 τ) q.2)
    (hΨ_bound0 : ∃ δ C, 0 < δ ∧ ∀ ξ τ, 0 < τ → τ < δ → ξ ∈ uIcc (X₀ τ) (X₁ τ) → ‖Ψ ξ τ‖ ≤ C) :
    IsProblemP2StarSolution ε σ h L v w_m (inverseReciprocalFieldU Ψ X₀ X₁)
      (inverseReciprocalBoundaryS Ψ X₀ X₁) := by
  rcases isProblemP3StarSolutionWithInit_iff.mp (isProblemP3StarSolution_iff.mp hp3) with
    ⟨hX_lt, _, hΨ_reg, _, h8a, h8b, h8c, h8d, h8e⟩
  rcases inverseReciprocal_P3_to_P2_core σ L w_m Ψ X₀ X₁ hσ hwm0 hwm_cont0
    (fun _ ht ↦ hadm.L_pos ht) hadm.continuousOn_L (fun _ ht ↦ hadm.wm_pos ht)
    (fun _ ht ↦ hadm.differentiableAt_wm ht) hX_lt hΨ_reg h8a
    (fun t ht ↦ ⟨(h8b t ht).1, by simpa [zero_add] using (h8b t ht).2⟩) h8c
    (fun t ht ↦ (h8d t ht).1) (fun t ht ↦ ⟨(h8e t ht).1, by simpa [zero_add] using (h8e t ht).2⟩)
    hX0_zero hX1_zero hΨ_pos hΨ_open hΨ_bound0 with
    ⟨hs_pos, hs_diff, hu_reg, h3a, h3b, h3c, hu_bdry, huz, hlogV, hs0⟩
  refine isProblemP2StarSolution_iff.mpr ⟨hs_pos, hs_diff, hu_reg, h3a, h3b, h3c,
    fun t ht ↦ ⟨(hlogV t ht).1, ?_⟩, hs0⟩
  have hint_eq : (∫ τ in (0 : ℝ)..t, ((σ ^ 2 / 4) * (inverseReciprocalFieldU Ψ X₀ X₁ 0 τ) ^ 2 -
      (σ / 2) * partialSpace (inverseReciprocalFieldU Ψ X₀ X₁) 0 τ)) =
      ∫ τ in (0 : ℝ)..t, ((σ ^ 2 / 4) * (X₀ τ) ^ 2 - (σ / 2) * (1 / Ψ (X₀ τ) τ)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun τ hτ ↦ by
      rw [uIoc_of_le ht.le] at hτ
      rw [huz 0 τ hτ.1 le_rfl (hs_pos τ hτ.1).le, (hu_bdry τ hτ.1).1])
  exact convective_P3Star_to_P2Star_cond hwm0 (hadm.wm_pos ht) (hu_bdry t ht).1.symm
    (hint_eq ▸ (hlogV t ht).2) (h8d t ht).2

private theorem congr_Ioc_deriv_rn {w₁ w₂ : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (heq : ∀ τ, 0 < τ → w₁ τ = w₂ τ) : deriv w₁ t = deriv w₂ t :=
  Filter.EventuallyEq.deriv_eq ((isOpen_Ioi.eventually_mem ht).mono fun τ hτ ↦ heq τ hτ)

private theorem p3_b_c_congr_Ioi {σ : ℝ} {L w₁ w₂ : ℝ → ℝ} {Ψ : ℝ → ℝ → ℝ} {X₁ : ℝ → ℝ}
    {c₁ : ℝ} {t : ℝ} (ht : 0 < t) (heq : ∀ τ, 0 < τ → w₁ τ = w₂ τ)
    (h8b : IntervalIntegrable (fun τ ↦ (σ * X₁ τ / Ψ (X₁ τ) τ) * (w₁ τ / (2 * L τ) - 1) -
      partialSpace Ψ (X₁ τ) τ / (Ψ (X₁ τ) τ) ^ 3) volume 0 t ∧
      X₁ t = c₁ + ∫ τ in (0 : ℝ)..t, ((σ * X₁ τ / Ψ (X₁ τ) τ) * (w₁ τ / (2 * L τ) - 1) -
        partialSpace Ψ (X₁ τ) τ / (Ψ (X₁ τ) τ) ^ 3))
    (h8c : Ψ (X₁ t) t = (-(2 / σ) * (deriv w₁ t / w₁ t) +
      (σ * (X₁ t) ^ 2 / 2) * (1 - w₁ t / L t))⁻¹) :
    (IntervalIntegrable (fun τ ↦ (σ * X₁ τ / Ψ (X₁ τ) τ) * (w₂ τ / (2 * L τ) - 1) -
      partialSpace Ψ (X₁ τ) τ / (Ψ (X₁ τ) τ) ^ 3) volume 0 t ∧
      X₁ t = c₁ + ∫ τ in (0 : ℝ)..t, ((σ * X₁ τ / Ψ (X₁ τ) τ) * (w₂ τ / (2 * L τ) - 1) -
        partialSpace Ψ (X₁ τ) τ / (Ψ (X₁ τ) τ) ^ 3)) ∧
    Ψ (X₁ t) t = (-(2 / σ) * (deriv w₂ t / w₂ t) +
      (σ * (X₁ t) ^ 2 / 2) * (1 - w₂ t / L t))⁻¹ := by
  have hae : ∀ τ ∈ Ι (0 : ℝ) t, (σ * X₁ τ / Ψ (X₁ τ) τ) * (w₂ τ / (2 * L τ) - 1) -
      partialSpace Ψ (X₁ τ) τ / (Ψ (X₁ τ) τ) ^ 3 = (σ * X₁ τ / Ψ (X₁ τ) τ) *
      (w₁ τ / (2 * L τ) - 1) - partialSpace Ψ (X₁ τ) τ / (Ψ (X₁ τ) τ) ^ 3 :=
    fun τ hτ ↦ by rw [heq τ (uIoc_of_le ht.le ▸ hτ).1]
  refine ⟨⟨h8b.1.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr (Filter.Eventually.of_forall
      fun τ hτ ↦ (hae τ hτ).symm)),
    by rw [integral_congr_ae (Filter.Eventually.of_forall hae)]; exact h8b.2⟩, ?_⟩
  rw [h8c, congr_Ioc_deriv_rn ht heq, heq t ht]

private theorem p4_b_c_congr_Ioi {σ m : ℝ} {L w₁ w₂ : ℝ → ℝ} {θ : ℝ → ℝ → ℝ} {Y₁ : ℝ → ℝ}
    {c₁ : ℝ} {t : ℝ} (ht : 0 < t) (heq : ∀ τ, 0 < τ → w₁ τ = w₂ τ)
    (h13b : IntervalIntegrable (fun τ ↦ Real.exp (m * Y₁ τ) *
      ((σ * (Real.exp (m * Y₁ τ) - 1) / (m * θ (Y₁ τ) τ)) * (w₁ τ / (2 * L τ) - 1) -
        (partialSpace θ (Y₁ τ) τ - m * θ (Y₁ τ) τ) / (θ (Y₁ τ) τ) ^ 3)) volume 0 t ∧
      0 < 1 + m * (c₁ + expSourceIntegralI1 σ m L w₁ θ Y₁ t) ∧
      Y₁ t = Real.log (1 + m * (c₁ + expSourceIntegralI1 σ m L w₁ θ Y₁ t)) / m)
    (h13c : θ (Y₁ t) t = Real.exp (m * Y₁ t) * (-(2 / σ) * (deriv w₁ t / w₁ t) +
      (σ * (Real.exp (m * Y₁ t) - 1) ^ 2 / (2 * m ^ 2)) * (1 - w₁ t / L t))⁻¹) :
    (IntervalIntegrable (fun τ ↦ Real.exp (m * Y₁ τ) *
      ((σ * (Real.exp (m * Y₁ τ) - 1) / (m * θ (Y₁ τ) τ)) * (w₂ τ / (2 * L τ) - 1) -
        (partialSpace θ (Y₁ τ) τ - m * θ (Y₁ τ) τ) / (θ (Y₁ τ) τ) ^ 3)) volume 0 t ∧
      0 < 1 + m * (c₁ + expSourceIntegralI1 σ m L w₂ θ Y₁ t) ∧
      Y₁ t = Real.log (1 + m * (c₁ + expSourceIntegralI1 σ m L w₂ θ Y₁ t)) / m) ∧
    θ (Y₁ t) t = Real.exp (m * Y₁ t) * (-(2 / σ) * (deriv w₂ t / w₂ t) +
      (σ * (Real.exp (m * Y₁ t) - 1) ^ 2 / (2 * m ^ 2)) * (1 - w₂ t / L t))⁻¹ := by
  have hae : ∀ τ ∈ Ι (0 : ℝ) t, Real.exp (m * Y₁ τ) * ((σ * (Real.exp (m * Y₁ τ) - 1) /
      (m * θ (Y₁ τ) τ)) * (w₂ τ / (2 * L τ) - 1) - (partialSpace θ (Y₁ τ) τ - m * θ (Y₁ τ) τ) /
      (θ (Y₁ τ) τ) ^ 3) = Real.exp (m * Y₁ τ) * ((σ * (Real.exp (m * Y₁ τ) - 1) /
      (m * θ (Y₁ τ) τ)) * (w₁ τ / (2 * L τ) - 1) - (partialSpace θ (Y₁ τ) τ - m * θ (Y₁ τ) τ) /
      (θ (Y₁ τ) τ) ^ 3) := fun τ hτ ↦ by rw [heq τ (uIoc_of_le ht.le ▸ hτ).1]
  have hint_eq : expSourceIntegralI1 σ m L w₂ θ Y₁ t = expSourceIntegralI1 σ m L w₁ θ Y₁ t := by
    rw [expSourceIntegralI1_apply, expSourceIntegralI1_apply]
    exact integral_congr_ae (Filter.Eventually.of_forall hae)
  refine ⟨⟨h13b.1.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr (Filter.Eventually.of_forall
      fun τ hτ ↦ (hae τ hτ).symm)), hint_eq ▸ h13b.2.1, hint_eq ▸ h13b.2.2⟩, ?_⟩
  rw [h13c, congr_Ioc_deriv_rn ht heq, heq t ht]

/-- Full exponential-source transition `(P_3^*) → (P_4^*)` (`main.tex:580-595`), reusing
`theorem_2_9_theo_3_4` and `convective_P3Star_to_P4Star_cond`. -/
theorem problemP3Star_to_problemP4Star {ε σ m : ℝ} {h L v w_m : ℝ → ℝ} {Ψ : ℝ → ℝ → ℝ}
    {X₀ X₁ : ℝ → ℝ} (hm : 0 < m) (hP3 : IsProblemP3StarSolution ε σ h L v w_m Ψ X₀ X₁)
    (hX0_dom : ∀ t, 0 < t → 0 < 1 + m * X₀ t) :
    IsProblemP4StarSolution ε σ m h L v w_m (expSourceTransformTheta m Ψ)
      (expSourceBoundaryY m X₀) (expSourceBoundaryY m X₁) := by
  rcases isProblemP3StarSolutionWithInit_iff.mp (isProblemP3StarSolution_iff.mp hP3) with
    ⟨hX_lt, hΨ_ne, hΨ_reg, hΨ_bdry, h8a, h8b, h8c, h8d, h8e⟩
  let w_m' : ℝ → ℝ := fun τ ↦ if τ = 0 then 1 else w_m τ
  have heq : ∀ τ, 0 < τ → w_m τ = w_m' τ := fun τ hτ ↦
    (ite_eq_right_iff.mpr fun h ↦ absurd h hτ.ne').symm
  let v' : ℝ → ℝ := fun t ↦ Real.exp (∫ τ in (0 : ℝ)..t,
    ((σ ^ 2 / 4) * (X₀ τ) ^ 2 - (σ / 2) * (1 / Ψ (X₀ τ) τ)))
  have hp3' : IsProblemP3Solution σ L v' w_m' Ψ X₀ X₁ :=
    isProblemP3Solution_iff.mpr (isProblemP3Core_iff.mpr ⟨hX_lt, hΨ_ne, hΨ_reg, hΨ_bdry, h8a,
      fun t ht ↦ (p3_b_c_congr_Ioi ht heq (h8b t ht) (h8c t ht)).1,
      fun t ht ↦ (p3_b_c_congr_Ioi ht heq (h8b t ht) (h8c t ht)).2,
      fun t ht ↦ ⟨(h8d t ht).1, by simp [v', w_m']⟩, h8e⟩)
  rcases isProblemP4Core_iff.mp (isProblemP4Solution_iff.mp
    (theorem_2_9_theo_3_4 hm hp3' hX0_dom)) with
    ⟨hY_lt, hθ_ne, hθ_reg, hθ_bdry, h13a, h13b, h13c, h13d, h13e⟩
  exact isProblemP4StarSolution_iff.mpr <| isProblemP4StarCore_iff.mpr
    ⟨hY_lt, hθ_ne, hθ_reg, hθ_bdry, h13a,
      fun t ht ↦ (p4_b_c_congr_Ioi ht (fun τ hτ ↦ (heq τ hτ).symm) (h13b t ht) (h13c t ht)).1,
      fun t ht ↦ (p4_b_c_congr_Ioi ht (fun τ hτ ↦ (heq τ hτ).symm) (h13b t ht) (h13c t ht)).2,
      fun t ht ↦ ⟨(h13d t ht).1, convective_P3Star_to_P4Star_cond hm.ne' rfl rfl (hX0_dom t ht)
        (fun τ hτ ↦ hX0_dom τ (uIoc_of_le ht.le ▸ hτ).1) (h8d t ht).2⟩, h13e⟩

/-- Full inverse exponential-source transition `(P_4^*) → (P_3^*)` (`main.tex:580-595`), reusing
`theorem_2_10_P4_to_P3` and `convective_P4Star_to_P3Star_cond`. -/
theorem problemP4Star_to_problemP3Star {ε σ m : ℝ} {h L v w_m : ℝ → ℝ} {θ : ℝ → ℝ → ℝ}
    {Y₀ Y₁ : ℝ → ℝ} (hm : 0 < m) (hP4 : IsProblemP4StarSolution ε σ m h L v w_m θ Y₀ Y₁) :
    IsProblemP3StarSolution ε σ h L v w_m (inverseExpSourcePsi m θ)
      (inverseExpSourceBoundaryX m Y₀) (inverseExpSourceBoundaryX m Y₁) := by
  rcases isProblemP4StarCore_iff.mp (isProblemP4StarSolution_iff.mp hP4) with
    ⟨hY_lt, hθ_ne, hθ_reg, hθ_bdry, h13a, h13b, h13c, h13d, h13e⟩
  let w_m' : ℝ → ℝ := fun τ ↦ if τ = 0 then 1 else w_m τ
  have heq : ∀ τ, 0 < τ → w_m τ = w_m' τ := fun τ hτ ↦
    (ite_eq_right_iff.mpr fun h ↦ absurd h hτ.ne').symm
  let v' : ℝ → ℝ := fun t ↦ Real.exp (∫ τ in (0 : ℝ)..t,
    (σ ^ 2 * (Real.exp (m * Y₀ τ) - 1) ^ 2 / (4 * m ^ 2) -
      σ * Real.exp (m * Y₀ τ) / (2 * θ (Y₀ τ) τ)))
  have hp4' : IsProblemP4Solution σ m L v' w_m' θ Y₀ Y₁ :=
    isProblemP4Solution_iff.mpr (isProblemP4Core_iff.mpr ⟨hY_lt, hθ_ne, hθ_reg, hθ_bdry, h13a,
      fun t ht ↦ (p4_b_c_congr_Ioi ht heq (h13b t ht) (h13c t ht)).1,
      fun t ht ↦ (p4_b_c_congr_Ioi ht heq (h13b t ht) (h13c t ht)).2,
      fun t ht ↦ ⟨(h13d t ht).1, by simp [v', w_m']⟩, h13e⟩)
  rcases isProblemP3Core_iff.mp (isProblemP3Solution_iff.mp (theorem_2_10_P4_to_P3 hm hp4')) with
    ⟨hX_lt, hΨ_ne, hΨ_reg, hΨ_bdry, h8a, h8b, h8c, h8d, h8e⟩
  have hX0_dom (τ : ℝ) : 0 < 1 + m * inverseExpSourceBoundaryX m Y₀ τ := by
    rw [inverseExpSourceBoundaryX_apply,
      mul_div_cancel₀ _ hm.ne']; linarith [Real.exp_pos (m * Y₀ τ)]
  have hθ_eq : θ = expSourceTransformTheta m (inverseExpSourcePsi m θ) := by
    ext y t; rw [expSourceTransformTheta_apply, inverseExpSourcePsi_apply,
      one_add_mul_expSourceCoordX hm.ne', expSourceCoordY_expSourceCoordX hm.ne', ← mul_assoc,
      ← Real.exp_add]; simp
  exact isProblemP3StarSolution_iff.mpr <| isProblemP3StarSolutionWithInit_iff.mpr
    ⟨hX_lt, hΨ_ne, hΨ_reg, hΨ_bdry, h8a,
      fun t ht ↦ (p3_b_c_congr_Ioi ht (fun τ hτ ↦ (heq τ hτ).symm) (h8b t ht) (h8c t ht)).1,
      fun t ht ↦ (p3_b_c_congr_Ioi ht (fun τ hτ ↦ (heq τ hτ).symm) (h8b t ht) (h8c t ht)).2,
      fun t ht ↦ ⟨(h8d t ht).1, convective_P4Star_to_P3Star_cond hm.ne'
        (funext fun τ ↦ (expSourceBoundaryY_inverseExpSourceBoundaryX hm.ne').symm)
        hθ_eq (hX0_dom t) (fun τ _ ↦ hX0_dom τ) (h13d t ht).2⟩, h8e⟩


end Papers.arxiv_2501_08746

end
