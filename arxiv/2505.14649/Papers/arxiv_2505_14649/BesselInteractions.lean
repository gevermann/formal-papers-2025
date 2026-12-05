module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. J. Dubicki, V. V. Slastikov, A.
   Bernand-Mantel, C. B. Muratov, "Skyrmion stacking in stray field-coupled ultrathin
   ferromagnetic multilayers", arXiv:2505.14649, https://arxiv.org/abs/2505.14649, DOI:
   https://doi.org/10.1007/s00332-025-10223-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.RadonTransform.BesselZero
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import PaperLib.Analysis.SpecialFunctions.Bessel
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Bessel Interaction Functions for Multilayer Skyrmion Stacking

Formalization of the dimensionless stray-field Bessel interaction integrals `Fvv`, `Fss`, and
`Fvs` from N. J. Dubicki, V. V. Slastikov, A. Bernand-Mantel, and C. B. Muratov, *Skyrmion
stacking in stray field-coupled ultrathin ferromagnetic multilayers* (`arXiv:2505.14649`),
together with pointwise bounds on `K_0`, `K_1`, and `J_0`, integrability, symmetries, positivity
and strict dominance at `λ = 0`, joint continuity on `(0, ∞) × ℝ`, and small-`α` upper bounds.
All results are proved under standard Lean axioms.

## Main declarations

* `Fvv`, `Fss`, `Fvs` (with `Fvv_def`, `Fss_def`, `Fvs_def`): dimensionless volume-volume,
  surface-surface, and volume-surface Bessel interaction functions.
* `besselK_zero_lt_max_neg_log_add_one`, `besselK_zero_le_log_add_one`,
  `mul_besselK_one_le_one`, `besselK_one_mul_le_const`, `abs_besselJ_zero_lt_one`: pointwise
  bounds for `Real.besselK 0`, `Real.besselK 1`, and `Real.besselJ 0`.
* `integrableOn_Fvv_integrand`, `integrableOn_Fss_integrand`, `integrableOn_Fvs_integrand`:
  integrability of the defining improper integrals on `(0, ∞)`.
* `Fvv_inv`, `Fss_inv`, `Fvv_neg_right`, `Fss_neg_right`, `Fvs_neg_right`, `Fvv_zero_pos`,
  `Fss_zero_pos`, `Fvs_zero_pos`, `abs_Fvv_le_zero`, `abs_Fss_le_zero`, `abs_Fvs_le_zero`,
  `abs_Fvv_lt_zero`, `abs_Fss_lt_zero`, `abs_Fvs_lt_zero`: symmetries, positivity at zero shift,
  and strict dominance of the aligned (`λ = 0`) configuration.
* `continuousOn_Fvv`, `continuousOn_Fss`, `continuousOn_Fvs`: joint continuity on `(0, ∞) × ℝ`.
* `exists_Fss_zero_le_mul_cube_log`, `exists_Fvs_zero_le_mul_cube_log`: small-`α` upper bounds
  `O(α^3 (|log α| + 1))` on `(0, 1]`.

## Source correspondence

* `multilayers.tex` (`arXiv:2505.14649`):
  - `\label{eq:Fvvdef}`, `\label{eq:Fvsdef}`: `Fvv`, `Fss`, `Fvs`,
    `integrableOn_Fvv_integrand`, `integrableOn_Fss_integrand`, `integrableOn_Fvs_integrand`,
    `Fvv_inv`, `Fss_inv`, `Fvv_zero_pos`, `Fss_zero_pos`, `Fvs_zero_pos`, `abs_Fvv_le_zero`,
    `abs_Fss_le_zero`, `abs_Fvs_le_zero`, `abs_Fvv_lt_zero`, `abs_Fss_lt_zero`,
    `abs_Fvs_lt_zero`, `continuousOn_Fvv`, `continuousOn_Fss`, `continuousOn_Fvs`.
  - `\label{s:landscape}` (Step 3 $K_0$ bound and small-$\alpha$ estimates):
    `besselK_zero_lt_max_neg_log_add_one`, `exists_Fss_zero_le_mul_cube_log`,
    `exists_Fvs_zero_le_mul_cube_log`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2505_14649

/-! ### Definitions of the Bessel interaction functions -/

/-- Dimensionless volume-volume Bessel interaction function between two skyrmion layers. -/
def Fvv (α lam : ℝ) : ℝ :=
  (32 / (3 * Real.pi ^ 2)) *
    ∫ ξ in Set.Ioi (0 : ℝ), ξ ^ 2 * Real.besselJ 0 (lam * ξ) *
      Real.besselK 1 (α * ξ) * Real.besselK 1 (ξ / α)

/-- Unfolds `Fvv` to its defining improper Bessel integral. -/
theorem Fvv_def (α lam : ℝ) :
    Fvv α lam = (32 / (3 * Real.pi ^ 2)) *
      ∫ ξ in Set.Ioi (0 : ℝ), ξ ^ 2 * Real.besselJ 0 (lam * ξ) *
        Real.besselK 1 (α * ξ) * Real.besselK 1 (ξ / α) := by rfl

/-- Dimensionless surface-surface Bessel interaction function between two skyrmion layers. -/
def Fss (α lam : ℝ) : ℝ :=
  (32 / Real.pi ^ 2) *
    ∫ ξ in Set.Ioi (0 : ℝ), ξ ^ 2 * Real.besselJ 0 (lam * ξ) *
      Real.besselK 0 (α * ξ) * Real.besselK 0 (ξ / α)

/-- Unfolds `Fss` to its defining improper Bessel integral. -/
theorem Fss_def (α lam : ℝ) :
    Fss α lam = (32 / Real.pi ^ 2) *
      ∫ ξ in Set.Ioi (0 : ℝ), ξ ^ 2 * Real.besselJ 0 (lam * ξ) *
        Real.besselK 0 (α * ξ) * Real.besselK 0 (ξ / α) := by rfl

/-- Dimensionless volume-surface Bessel interaction function between two skyrmion layers. -/
def Fvs (α lam : ℝ) : ℝ :=
  2 * ∫ ξ in Set.Ioi (0 : ℝ), ξ ^ 2 * Real.besselJ 0 (lam * ξ) *
    Real.besselK 0 (α * ξ) * Real.besselK 1 (ξ / α)

/-- Unfolds `Fvs` to its defining improper Bessel integral. -/
theorem Fvs_def (α lam : ℝ) :
    Fvs α lam = 2 * ∫ ξ in Set.Ioi (0 : ℝ), ξ ^ 2 * Real.besselJ 0 (lam * ξ) *
      Real.besselK 0 (α * ξ) * Real.besselK 1 (ξ / α) := by rfl

/-! ### Pointwise bounds for `K_0`, `K_1`, and `J_0` -/

/-- Strict logarithmic-constant upper bound for Macdonald's function of order zero:
`K_0(t) < max (-log t + 1) 1` for all `t > 0`. -/
theorem besselK_zero_lt_max_neg_log_add_one {t : ℝ} (ht : 0 < t) :
    Real.besselK 0 t < max (-Real.log t + 1) 1 := by
  rcases le_or_gt 1 t with ht1 | ht1
  · calc Real.besselK 0 t ≤ Real.besselK 0 1 := Real.besselK_anti_right 0 zero_lt_one ht1
      _ < 1 := Real.besselK_zero_one_lt_one
      _ ≤ max (-Real.log t + 1) 1 := le_max_right _ _
  · refine lt_of_lt_of_le ?_ (le_max_left _ _)
    set T₁ : ℝ := -Real.log t
    set T₂ : ℝ := Real.log (2 / t)
    have hT₁_nonneg : 0 ≤ T₁ := by dsimp only [T₁]; linarith [Real.log_neg ht ht1]
    have hT₂_eq : T₂ = T₁ + Real.log 2 := by
      dsimp only [T₁, T₂]; rw [Real.log_div (by norm_num) ht.ne']; ring
    have hT₁_le_T₂ : T₁ ≤ T₂ := by
      rw [hT₂_eq]; linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    have hT₂_nonneg : 0 ≤ T₂ := hT₁_nonneg.trans hT₁_le_T₂
    have hint := Real.integrableOn_exp_neg_mul_cosh_mul_cosh 0 ht
    have hint1 := hint.mono_set (Ioc_subset_Ioi_self : Ioc (0 : ℝ) T₁ ⊆ Ioi 0)
    have hint2 := hint.mono_set (fun _ (hs : _ ∈ Ioc T₁ T₂) ↦ lt_of_le_of_lt hT₁_nonneg hs.1)
    have hint3 := hint.mono_set (Ioi_subset_Ioi hT₂_nonneg)
    have hint23 := hint.mono_set (Ioi_subset_Ioi hT₁_nonneg)
    have hsplit : Real.besselK 0 t =
        (∫ s in Ioc (0 : ℝ) T₁, Real.exp (-t * Real.cosh s) * Real.cosh (0 * s)) +
          ((∫ s in Ioc T₁ T₂, Real.exp (-t * Real.cosh s) * Real.cosh (0 * s)) +
            ∫ s in Ioi T₂, Real.exp (-t * Real.cosh s) * Real.cosh (0 * s)) := by
      rw [Real.besselK_def, ← Ioc_union_Ioi_eq_Ioi hT₁_nonneg,
        setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint1 hint23,
        ← Ioc_union_Ioi_eq_Ioi hT₁_le_T₂,
        setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hint2 hint3]
    have hb1 : ∫ s in Ioc (0 : ℝ) T₁, Real.exp (-t * Real.cosh s) * Real.cosh (0 * s) ≤ T₁ := by
      have hconst : ∫ _ in Ioc (0 : ℝ) T₁, (1 : ℝ) = T₁ := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le hT₁_nonneg, sub_zero, smul_eq_mul,
          mul_one]
      refine (setIntegral_mono_on hint1 (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        measurableSet_Ioc fun s _ ↦ ?_).trans_eq hconst
      simp only [zero_mul, Real.cosh_zero, mul_one, Real.exp_le_one_iff]
      nlinarith [Real.cosh_pos s]
    have hb2 : ∫ s in Ioc T₁ T₂, Real.exp (-t * Real.cosh s) * Real.cosh (0 * s) ≤
        Real.exp (-1 / 2) * Real.log 2 := by
      have hconst : ∫ _ in Ioc T₁ T₂, Real.exp (-1 / 2) = Real.exp (-1 / 2) * Real.log 2 := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le hT₁_le_T₂, hT₂_eq, add_sub_cancel_left,
          smul_eq_mul, mul_comm]
      refine (setIntegral_mono_on hint2 (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        measurableSet_Ioc fun s hs ↦ ?_).trans_eq hconst
      simp only [zero_mul, Real.cosh_zero, mul_one]
      refine Real.exp_le_exp.mpr ?_
      have hexpT₁ : Real.exp T₁ = t⁻¹ := by
        rw [show T₁ = -Real.log t from rfl, Real.exp_neg, Real.exp_log ht]
      have hexp_le : t⁻¹ ≤ Real.exp s := hexpT₁ ▸ Real.exp_le_exp.mpr hs.1.le
      have hcosh : Real.exp s / 2 ≤ Real.cosh s := by
        rw [Real.cosh_eq]; linarith [Real.exp_pos (-s)]
      have h1 : t * (t⁻¹ / 2) ≤ t * (Real.exp s / 2) := by gcongr
      have h2 : t * (t⁻¹ / 2) = 1 / 2 := by field_simp [ht.ne']
      nlinarith
    have hb3 : ∫ s in Ioi T₂, Real.exp (-t * Real.cosh s) * Real.cosh (0 * s) ≤ Real.exp (-1) := by
      have hrhs_int : IntegrableOn (fun s : ℝ ↦ Real.exp (T₂ - 1) * Real.exp (-s)) (Ioi T₂) :=
        (integrableOn_exp_neg_Ioi T₂).const_mul (Real.exp (T₂ - 1))
      have hmono :
          ∫ s in Ioi T₂, Real.exp (-t * Real.cosh s) * Real.cosh (0 * s) ≤
            ∫ s in Ioi T₂, Real.exp (T₂ - 1) * Real.exp (-s) := by
        refine setIntegral_mono_on hint3 hrhs_int measurableSet_Ioi fun s _ ↦ ?_
        simp only [zero_mul, Real.cosh_zero, mul_one, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hexpT₂ : Real.exp T₂ = 2 / t := Real.exp_log (by positivity)
        have hcosh : Real.exp s / 2 ≤ Real.cosh s := by
          rw [Real.cosh_eq]; linarith [Real.exp_pos (-s)]
        have hexp_sT₂ : 1 + (s - T₂) ≤ Real.exp (s - T₂) := by
          linarith [Real.add_one_le_exp (s - T₂)]
        have hts : t * (Real.exp s / 2) = Real.exp (s - T₂) := by
          rw [Real.exp_sub, hexpT₂]; field_simp [ht.ne']
        nlinarith
      have heval : ∫ s in Ioi T₂, Real.exp (T₂ - 1) * Real.exp (-s) = Real.exp (-1) := by
        rw [integral_const_mul, integral_exp_neg_Ioi T₂, ← Real.exp_add]; ring_nf
      exact hmono.trans_eq heval
    have hexp_half : Real.exp (-1 / 2) ≤ 2 / 3 := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg]
      have hinv := inv_anti₀ (by positivity : (0 : ℝ) < 3 / 2)
        (by linarith [Real.add_one_le_exp (1 / 2 : ℝ)] : (3 / 2 : ℝ) ≤ Real.exp (1 / 2))
      linarith
    have hexp_neg_one : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg]
      have hinv := inv_strictAnti₀ (by positivity : (0 : ℝ) < 2)
        (by linarith [Real.add_one_lt_exp one_ne_zero] : (2 : ℝ) < Real.exp 1)
      linarith
    have hlog2 : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hprod : Real.exp (-1 / 2) * Real.log 2 < (2 / 3) * (7 / 10) :=
      (mul_le_mul_of_nonneg_right hexp_half hlog2_pos.le).trans_lt (by gcongr)
    rw [hsplit]
    linarith

/-- Symmetric logarithmic upper bound `K_0(t) ≤ |log t| + 1` for all `t > 0`. -/
theorem besselK_zero_le_log_add_one {t : ℝ} (ht : 0 < t) :
    Real.besselK 0 t ≤ |Real.log t| + 1 := by
  refine (besselK_zero_lt_max_neg_log_add_one ht).le.trans (max_le ?_ ?_)
  · linarith [neg_le_abs (Real.log t)]
  · linarith [abs_nonneg (Real.log t)]

/-- Uniform sharp upper bound `t * K_1(t) ≤ 1` for all `t > 0`. -/
theorem mul_besselK_one_le_one {t : ℝ} (ht : 0 < t) : t * Real.besselK 1 t ≤ 1 := by
  rw [Real.besselK_eq_basset_integral 1 ht]
  have hint_lhs := Real.integrableOn_bassetMacdonald 1 ht
  have hint_rhs : IntegrableOn (fun u : ℝ ↦ Real.exp (-(t / 2) * u)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hmono :
      (∫ u in Ioi (0 : ℝ), u ^ ((1 : ℝ) - 1) * Real.exp (-(t / 2) * (u + u⁻¹))) ≤
        ∫ u in Ioi (0 : ℝ), Real.exp (-(t / 2) * u) := by
    refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    simp only [sub_self, Real.rpow_zero, one_mul]
    exact Real.exp_le_exp.mpr (by nlinarith [inv_nonneg.mpr hu.le])
  have heval : ∫ u in Ioi (0 : ℝ), Real.exp (-(t / 2) * u) = (t / 2)⁻¹ := by
    rw [integral_exp_mul_Ioi (by linarith) 0]; simp [div_eq_mul_inv]
  have hbound : (1 / 2) * ∫ u in Ioi (0 : ℝ),
      u ^ ((1 : ℝ) - 1) * Real.exp (-(t / 2) * (u + u⁻¹)) ≤ 1 / t := by
    calc (1 / 2) * ∫ u in Ioi (0 : ℝ),
            u ^ ((1 : ℝ) - 1) * Real.exp (-(t / 2) * (u + u⁻¹))
        ≤ (1 / 2) * (t / 2)⁻¹ := by gcongr; exact hmono.trans_eq heval
      _ = 1 / t := by field_simp [ht.ne']
  calc t * ((1 / 2) * ∫ u in Ioi (0 : ℝ),
          u ^ ((1 : ℝ) - 1) * Real.exp (-(t / 2) * (u + u⁻¹)))
      ≤ t * (1 / t) := mul_le_mul_of_nonneg_left hbound ht.le
    _ = 1 := by field_simp [ht.ne']

/-- Uniform boundedness of `t ↦ t * K_1(t)` on `(0, ∞)`. -/
theorem besselK_one_mul_le_const : ∃ C > 0, ∀ t > 0, t * Real.besselK 1 t ≤ C :=
  ⟨1, zero_lt_one, fun _ ht ↦ mul_besselK_one_le_one ht⟩

/-- Strict unit bound `|J_0(x)| < 1` for every nonzero real argument `x ≠ 0`. -/
theorem abs_besselJ_zero_lt_one {x : ℝ} (hx : x ≠ 0) : |Real.besselJ 0 x| < 1 := by
  have hrepr : Real.besselJ 0 x =
      Real.pi⁻¹ * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) := by
    simpa only [Int.cast_zero, zero_mul, sub_zero] using Real.besselJ_int_eq_integral 0 x
  have hcont : ContinuousOn (fun θ : ℝ ↦ Real.cos (x * Real.sin θ)) (Icc 0 Real.pi) :=
    (by fun_prop : Continuous fun θ : ℝ ↦ Real.cos (x * Real.sin θ)).continuousOn
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlower : -Real.pi < ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) := by
    refine (by simp : (-Real.pi : ℝ) = ∫ _ in (0 : ℝ)..Real.pi, (-1 : ℝ)).trans_lt ?_
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hpi
      continuousOn_const hcont (fun θ _ ↦ Real.neg_one_le_cos _) ⟨0, ⟨le_rfl, hpi.le⟩, ?_⟩
    simp
  have hupper : ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) < Real.pi := by
    have habs : 0 < |x| := abs_pos.mpr hx
    set y₀ : ℝ := min (1 / 2) (1 / |x|)
    have hy₀_pos : 0 < y₀ := lt_min (by norm_num) (by positivity)
    have hy₀_le_half : y₀ ≤ 1 / 2 := min_le_left _ _
    have hy₀_le_inv : y₀ ≤ 1 / |x| := min_le_right _ _
    set θ₀ : ℝ := Real.arcsin y₀
    have hθ₀_nonneg : 0 ≤ θ₀ := Real.arcsin_nonneg.mpr hy₀_pos.le
    have hθ₀_le_pi : θ₀ ≤ Real.pi := (Real.arcsin_le_pi_div_two y₀).trans (by linarith)
    have hsinθ₀ : Real.sin θ₀ = y₀ := Real.sin_arcsin (by linarith) (by linarith)
    have harg_pos : 0 < |x| * y₀ := mul_pos habs hy₀_pos
    have harg_lt_pi : |x| * y₀ < Real.pi := by
      have h1 : |x| * y₀ ≤ 1 := by
        calc |x| * y₀ ≤ |x| * (1 / |x|) := by gcongr
          _ = 1 := by field_simp [habs.ne']
      linarith [Real.pi_gt_three]
    have hcos_lt : Real.cos (x * Real.sin θ₀) < 1 := by
      rw [hsinθ₀]
      have hcos_abs : Real.cos (x * y₀) = Real.cos (|x| * y₀) := by
        rcases le_or_gt 0 x with hx0 | hx0
        · rw [abs_of_nonneg hx0]
        · rw [abs_of_neg hx0, neg_mul, Real.cos_neg]
      rw [hcos_abs, ← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, hpi.le⟩ ⟨harg_pos.le, harg_lt_pi.le⟩ harg_pos
    refine (intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hpi
      hcont continuousOn_const (fun θ _ ↦ Real.cos_le_one _)
      ⟨θ₀, ⟨hθ₀_nonneg, hθ₀_le_pi⟩, hcos_lt⟩).trans_eq (by simp)
  rw [hrepr, abs_lt]
  constructor
  · have := mul_lt_mul_of_pos_left hlower (inv_pos.mpr hpi)
    rwa [mul_neg, inv_mul_cancel₀ hpi.ne'] at this
  · have := mul_lt_mul_of_pos_left hupper (inv_pos.mpr hpi)
    rwa [inv_mul_cancel₀ hpi.ne'] at this

/-! ### Integrability of the interaction integrands -/

private lemma continuous_besselJ_zero : Continuous (Real.besselJ 0) := by
  simpa using Real.continuous_besselJ_natCast 0

private lemma abs_besselJ_zero_le_one (x : ℝ) : |Real.besselJ 0 x| ≤ 1 := by
  simpa using Real.abs_besselJ_natCast_le_one 0 x

private lemma besselK_le_inv_of_le_one {μ t : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (ht : 0 < t) :
    Real.besselK μ t ≤ t⁻¹ := by
  refine (Real.besselK_mono_left ht hμ0 hμ1).trans ?_
  rw [inv_eq_one_div, le_div_iff₀' ht]
  exact mul_besselK_one_le_one ht

private lemma integrableOn_mul_besselK_one_scaled {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun ξ : ℝ ↦ ξ * Real.besselK 1 (b * ξ)) (Ioi 0) := by
  have hbase : IntegrableOn (fun x : ℝ ↦ x * Real.besselK 1 x) (Ioi 0) := by
    have h := Real.integrableOn_rpow_mul_besselK (ν := (1 : ℝ)) (s := (2 : ℝ)) (by norm_num)
    refine h.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
  have hind : Integrable ((Ioi (0 : ℝ)).indicator (fun x ↦ x * Real.besselK 1 x)) volume :=
    hbase.integrable_indicator measurableSet_Ioi
  have hcomp_ind : Integrable
      ((Ioi (0 : ℝ)).indicator (fun ξ : ℝ ↦ (b * ξ) * Real.besselK 1 (b * ξ))) volume := by
    refine (hind.comp_mul_left' hb.ne').congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
    simp only [Set.indicator, Set.mem_Ioi, mul_pos_iff_of_pos_left hb]
  have hcomp : IntegrableOn (fun ξ : ℝ ↦ (b * ξ) * Real.besselK 1 (b * ξ)) (Ioi 0) :=
    (integrable_indicator_iff measurableSet_Ioi).mp hcomp_ind
  refine IntegrableOn.congr_fun (hcomp.const_mul b⁻¹) (fun ξ _ ↦ ?_) measurableSet_Ioi
  field_simp [hb.ne']

private lemma continuousOn_besselK_scaled (ν a : ℝ) (ha : 0 < a) :
    ContinuousOn (fun ξ : ℝ ↦ Real.besselK ν (a * ξ)) (Ioi 0) :=
  (Real.contDiffOn_besselK_Ioi ν).continuousOn.comp
    (continuous_const_mul a).continuousOn fun _ hξ ↦ mul_pos ha hξ

private lemma integrableOn_sq_mul_besselJ_mul_besselK_mul_besselK
    {μ ν a b : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (ha : 0 < a) (hb : 0 < b) (lam : ℝ) :
    IntegrableOn
      (fun ξ : ℝ ↦ ξ ^ 2 * Real.besselJ 0 (lam * ξ) *
        Real.besselK μ (a * ξ) * Real.besselK ν (b * ξ)) (Ioi 0) := by
  have hdom : IntegrableOn (fun ξ : ℝ ↦ a⁻¹ * (ξ * Real.besselK 1 (b * ξ))) (Ioi 0) :=
    (integrableOn_mul_besselK_one_scaled hb).const_mul a⁻¹
  have hcont : ContinuousOn
      (fun ξ : ℝ ↦ ξ ^ 2 * Real.besselJ 0 (lam * ξ) *
        Real.besselK μ (a * ξ) * Real.besselK ν (b * ξ)) (Ioi 0) := by
    have hJ : Continuous (fun ξ : ℝ ↦ Real.besselJ 0 (lam * ξ)) :=
      continuous_besselJ_zero.comp (continuous_const_mul lam)
    exact (((continuous_pow 2).continuousOn.mul hJ.continuousOn).mul
      (continuousOn_besselK_scaled μ a ha)).mul (continuousOn_besselK_scaled ν b hb)
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ (hξ : 0 < ξ)
  have hKμ_pos := Real.besselK_pos μ (mul_pos ha hξ)
  have hKν_pos := Real.besselK_pos ν (mul_pos hb hξ)
  have hKμ_le := besselK_le_inv_of_le_one hμ0 hμ1 (mul_pos ha hξ)
  have hKν_le := Real.besselK_mono_left (mul_pos hb hξ) hν0 hν1
  have hJ_le := abs_besselJ_zero_le_one (lam * ξ)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ξ),
    abs_of_pos hKμ_pos, abs_of_pos hKν_pos]
  have hKμ_nonneg : 0 ≤ Real.besselK μ (a * ξ) := hKμ_pos.le
  have hKν_nonneg : 0 ≤ Real.besselK ν (b * ξ) := hKν_pos.le
  calc ξ ^ 2 * |Real.besselJ 0 (lam * ξ)| * Real.besselK μ (a * ξ) * Real.besselK ν (b * ξ)
      ≤ ξ ^ 2 * 1 * (a * ξ)⁻¹ * Real.besselK 1 (b * ξ) := by gcongr
    _ = a⁻¹ * (ξ * Real.besselK 1 (b * ξ)) := by field_simp [ha.ne', hξ.ne']

private lemma integrableOn_bessel_div {μ ν α : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hα : 0 < α) (lam : ℝ) :
    IntegrableOn
      (fun ξ : ℝ ↦ ξ ^ 2 * Real.besselJ 0 (lam * ξ) *
        Real.besselK μ (α * ξ) * Real.besselK ν (ξ / α)) (Ioi 0) := by
  refine (integrableOn_sq_mul_besselJ_mul_besselK_mul_besselK
    hμ0 hμ1 hν0 hν1 hα (inv_pos.mpr hα) lam).congr_fun (fun ξ _ ↦ ?_) measurableSet_Ioi
  rw [div_eq_inv_mul]

/-- Integrability of the `Fvv` integrand on `(0, ∞)` for all `α > 0` and `lam : ℝ`. -/
theorem integrableOn_Fvv_integrand {α : ℝ} (hα : 0 < α) (lam : ℝ) :
    IntegrableOn
      (fun ξ ↦ ξ ^ 2 * Real.besselJ 0 (lam * ξ) *
        Real.besselK 1 (α * ξ) * Real.besselK 1 (ξ / α)) (Set.Ioi 0) :=
  integrableOn_bessel_div zero_le_one le_rfl zero_le_one le_rfl hα lam

/-- Integrability of the `Fss` integrand on `(0, ∞)` for all `α > 0` and `lam : ℝ`. -/
theorem integrableOn_Fss_integrand {α : ℝ} (hα : 0 < α) (lam : ℝ) :
    IntegrableOn
      (fun ξ ↦ ξ ^ 2 * Real.besselJ 0 (lam * ξ) *
        Real.besselK 0 (α * ξ) * Real.besselK 0 (ξ / α)) (Set.Ioi 0) :=
  integrableOn_bessel_div le_rfl zero_le_one le_rfl zero_le_one hα lam

/-- Integrability of the `Fvs` integrand on `(0, ∞)` for all `α > 0` and `lam : ℝ`. -/
theorem integrableOn_Fvs_integrand {α : ℝ} (hα : 0 < α) (lam : ℝ) :
    IntegrableOn
      (fun ξ ↦ ξ ^ 2 * Real.besselJ 0 (lam * ξ) *
        Real.besselK 0 (α * ξ) * Real.besselK 1 (ξ / α)) (Set.Ioi 0) :=
  integrableOn_bessel_div le_rfl zero_le_one zero_le_one le_rfl hα lam

/-! ### Symmetries, positivity at `λ = 0`, and dominance -/

/-- Inversion symmetry `Fvv (α⁻¹) lam = Fvv α lam`. -/
theorem Fvv_inv (α lam : ℝ) : Fvv α⁻¹ lam = Fvv α lam := by
  rw [Fvv_def, Fvv_def]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun ξ _ ↦ ?_
  rw [div_inv_eq_mul, mul_comm ξ α, ← div_eq_inv_mul]
  ring

/-- Inversion symmetry `Fss (α⁻¹) lam = Fss α lam`. -/
theorem Fss_inv (α lam : ℝ) : Fss α⁻¹ lam = Fss α lam := by
  rw [Fss_def, Fss_def]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun ξ _ ↦ ?_
  rw [div_inv_eq_mul, mul_comm ξ α, ← div_eq_inv_mul]
  ring

/-- Evenness of `Fvv` in the shift parameter: `Fvv α (-lam) = Fvv α lam`. -/
theorem Fvv_neg_right (α lam : ℝ) : Fvv α (-lam) = Fvv α lam := by
  rw [Fvv_def, Fvv_def]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun ξ _ ↦ ?_
  rw [neg_mul, Real.even_besselJ_zero (lam * ξ)]

/-- Evenness of `Fss` in the shift parameter: `Fss α (-lam) = Fss α lam`. -/
theorem Fss_neg_right (α lam : ℝ) : Fss α (-lam) = Fss α lam := by
  rw [Fss_def, Fss_def]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun ξ _ ↦ ?_
  rw [neg_mul, Real.even_besselJ_zero (lam * ξ)]

/-- Evenness of `Fvs` in the shift parameter: `Fvs α (-lam) = Fvs α lam`. -/
theorem Fvs_neg_right (α lam : ℝ) : Fvs α (-lam) = Fvs α lam := by
  rw [Fvs_def, Fvs_def]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun ξ _ ↦ ?_
  rw [neg_mul, Real.even_besselJ_zero (lam * ξ)]

private lemma setIntegral_Ioi_pos_of_pos {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (hpos : ∀ ξ ∈ Ioi (0 : ℝ), 0 < f ξ) :
    0 < ∫ ξ in Ioi (0 : ℝ), f ξ := by
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi 0)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
    exact (hpos ξ hξ).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnonneg hf]
  have hsub : Ioi (0 : ℝ) ⊆ Function.support f ∩ Ioi 0 := fun ξ hξ ↦ ⟨ne_of_gt (hpos ξ hξ), hξ⟩
  have hmeas : (0 : ENNReal) < volume (Ioi (0 : ℝ)) := by
    rw [Real.volume_Ioi]; exact ENNReal.zero_lt_top
  exact lt_of_lt_of_le hmeas (measure_mono hsub)

private lemma integral_bessel_zero_pos {μ ν α : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hα : 0 < α) :
    0 < ∫ ξ in Ioi (0 : ℝ), ξ ^ 2 * Real.besselJ 0 (0 * ξ) *
      Real.besselK μ (α * ξ) * Real.besselK ν (ξ / α) := by
  refine setIntegral_Ioi_pos_of_pos (integrableOn_bessel_div hμ0 hμ1 hν0 hν1 hα 0)
    fun ξ (hξ : 0 < ξ) ↦ ?_
  rw [zero_mul, Real.besselJ_zero_zero, mul_one]
  exact mul_pos (mul_pos (sq_pos_of_pos hξ) (Real.besselK_pos μ (mul_pos hα hξ)))
    (Real.besselK_pos ν (div_pos hξ hα))

/-- Strict positivity of `Fvv α 0` for all `α > 0`. -/
theorem Fvv_zero_pos {α : ℝ} (hα : 0 < α) : 0 < Fvv α 0 := by
  rw [Fvv_def]
  exact mul_pos (by positivity) (integral_bessel_zero_pos zero_le_one le_rfl zero_le_one le_rfl hα)

/-- Strict positivity of `Fss α 0` for all `α > 0`. -/
theorem Fss_zero_pos {α : ℝ} (hα : 0 < α) : 0 < Fss α 0 := by
  rw [Fss_def]
  exact mul_pos (by positivity) (integral_bessel_zero_pos le_rfl zero_le_one le_rfl zero_le_one hα)

/-- Strict positivity of `Fvs α 0` for all `α > 0`. -/
theorem Fvs_zero_pos {α : ℝ} (hα : 0 < α) : 0 < Fvs α 0 := by
  rw [Fvs_def]
  exact mul_pos (by positivity) (integral_bessel_zero_pos le_rfl zero_le_one zero_le_one le_rfl hα)

private lemma abs_integral_bessel_le_zero {μ ν α : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hα : 0 < α) (lam : ℝ) :
    |∫ ξ in Ioi (0 : ℝ), ξ ^ 2 * Real.besselJ 0 (lam * ξ) *
        Real.besselK μ (α * ξ) * Real.besselK ν (ξ / α)| ≤
      ∫ ξ in Ioi (0 : ℝ), ξ ^ 2 * Real.besselJ 0 (0 * ξ) *
        Real.besselK μ (α * ξ) * Real.besselK ν (ξ / α) := by
  have hint_lam := integrableOn_bessel_div hμ0 hμ1 hν0 hν1 hα lam
  have hint_zero := integrableOn_bessel_div hμ0 hμ1 hν0 hν1 hα 0
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine setIntegral_mono_on hint_lam.norm hint_zero measurableSet_Ioi fun ξ (hξ : 0 < ξ) ↦ ?_
  have hKμ_pos := Real.besselK_pos μ (mul_pos hα hξ)
  have hKν_pos := Real.besselK_pos ν (div_pos hξ hα)
  have hKμ_nonneg : 0 ≤ Real.besselK μ (α * ξ) := hKμ_pos.le
  have hKν_nonneg : 0 ≤ Real.besselK ν (ξ / α) := hKν_pos.le
  have hJ := abs_besselJ_zero_le_one (lam * ξ)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ξ),
    abs_of_pos hKμ_pos, abs_of_pos hKν_pos, zero_mul, Real.besselJ_zero_zero]
  gcongr

private lemma abs_integral_bessel_lt_zero {μ ν α lam : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (hα : 0 < α) (hlam : lam ≠ 0) :
    |∫ ξ in Ioi (0 : ℝ), ξ ^ 2 * Real.besselJ 0 (lam * ξ) *
        Real.besselK μ (α * ξ) * Real.besselK ν (ξ / α)| <
      ∫ ξ in Ioi (0 : ℝ), ξ ^ 2 * Real.besselJ 0 (0 * ξ) *
        Real.besselK μ (α * ξ) * Real.besselK ν (ξ / α) := by
  have hint_lam := integrableOn_bessel_div hμ0 hμ1 hν0 hν1 hα lam
  have hint_zero := integrableOn_bessel_div hμ0 hμ1 hν0 hν1 hα 0
  rw [abs_lt]
  constructor
  · have hpos : 0 < ∫ ξ in Ioi (0 : ℝ),
        (ξ ^ 2 * Real.besselJ 0 (0 * ξ) * Real.besselK μ (α * ξ) * Real.besselK ν (ξ / α) +
          ξ ^ 2 * Real.besselJ 0 (lam * ξ) * Real.besselK μ (α * ξ) * Real.besselK ν (ξ / α)) := by
      refine setIntegral_Ioi_pos_of_pos (hint_zero.add hint_lam) fun ξ (hξ : 0 < ξ) ↦ ?_
      rw [zero_mul, Real.besselJ_zero_zero, mul_one]
      have h1 : 0 < 1 + Real.besselJ 0 (lam * ξ) := by
        linarith [(abs_lt.mp (abs_besselJ_zero_lt_one (mul_ne_zero hlam hξ.ne'))).1]
      have hfac : ξ ^ 2 * Real.besselK μ (α * ξ) * Real.besselK ν (ξ / α) +
          ξ ^ 2 * Real.besselJ 0 (lam * ξ) * Real.besselK μ (α * ξ) * Real.besselK ν (ξ / α) =
          (1 + Real.besselJ 0 (lam * ξ)) *
            (ξ ^ 2 * Real.besselK μ (α * ξ) * Real.besselK ν (ξ / α)) := by ring
      rw [hfac]
      exact mul_pos h1 (mul_pos (mul_pos (sq_pos_of_pos hξ)
        (Real.besselK_pos μ (mul_pos hα hξ))) (Real.besselK_pos ν (div_pos hξ hα)))
    rw [integral_add hint_zero hint_lam] at hpos
    linarith
  · have hpos : 0 < ∫ ξ in Ioi (0 : ℝ),
        (ξ ^ 2 * Real.besselJ 0 (0 * ξ) * Real.besselK μ (α * ξ) * Real.besselK ν (ξ / α) -
          ξ ^ 2 * Real.besselJ 0 (lam * ξ) * Real.besselK μ (α * ξ) * Real.besselK ν (ξ / α)) := by
      refine setIntegral_Ioi_pos_of_pos (hint_zero.sub hint_lam) fun ξ (hξ : 0 < ξ) ↦ ?_
      rw [zero_mul, Real.besselJ_zero_zero, mul_one]
      have h1 : 0 < 1 - Real.besselJ 0 (lam * ξ) := by
        linarith [(abs_lt.mp (abs_besselJ_zero_lt_one (mul_ne_zero hlam hξ.ne'))).2]
      have hfac : ξ ^ 2 * Real.besselK μ (α * ξ) * Real.besselK ν (ξ / α) -
          ξ ^ 2 * Real.besselJ 0 (lam * ξ) * Real.besselK μ (α * ξ) * Real.besselK ν (ξ / α) =
          (1 - Real.besselJ 0 (lam * ξ)) *
            (ξ ^ 2 * Real.besselK μ (α * ξ) * Real.besselK ν (ξ / α)) := by ring
      rw [hfac]
      exact mul_pos h1 (mul_pos (mul_pos (sq_pos_of_pos hξ)
        (Real.besselK_pos μ (mul_pos hα hξ))) (Real.besselK_pos ν (div_pos hξ hα)))
    rw [integral_sub hint_zero hint_lam] at hpos
    linarith

/-- Non-strict dominance `|Fvv α lam| ≤ Fvv α 0` for all `α > 0` and `lam : ℝ`. -/
theorem abs_Fvv_le_zero {α : ℝ} (hα : 0 < α) (lam : ℝ) : |Fvv α lam| ≤ Fvv α 0 := by
  rw [Fvv_def, Fvv_def, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 32 / (3 * Real.pi ^ 2))]
  exact mul_le_mul_of_nonneg_left
    (abs_integral_bessel_le_zero zero_le_one le_rfl zero_le_one le_rfl hα lam) (by positivity)

/-- Non-strict dominance `|Fss α lam| ≤ Fss α 0` for all `α > 0` and `lam : ℝ`. -/
theorem abs_Fss_le_zero {α : ℝ} (hα : 0 < α) (lam : ℝ) : |Fss α lam| ≤ Fss α 0 := by
  rw [Fss_def, Fss_def, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 32 / Real.pi ^ 2)]
  exact mul_le_mul_of_nonneg_left
    (abs_integral_bessel_le_zero le_rfl zero_le_one le_rfl zero_le_one hα lam) (by positivity)

/-- Non-strict dominance `|Fvs α lam| ≤ Fvs α 0` for all `α > 0` and `lam : ℝ`. -/
theorem abs_Fvs_le_zero {α : ℝ} (hα : 0 < α) (lam : ℝ) : |Fvs α lam| ≤ Fvs α 0 := by
  rw [Fvs_def, Fvs_def, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left
    (abs_integral_bessel_le_zero le_rfl zero_le_one zero_le_one le_rfl hα lam) (by positivity)

/-- Strict dominance `|Fvv α lam| < Fvv α 0` for all `α > 0` and `lam ≠ 0`. -/
theorem abs_Fvv_lt_zero {α lam : ℝ} (hα : 0 < α) (hlam : lam ≠ 0) : |Fvv α lam| < Fvv α 0 := by
  rw [Fvv_def, Fvv_def, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 32 / (3 * Real.pi ^ 2))]
  exact mul_lt_mul_of_pos_left
    (abs_integral_bessel_lt_zero zero_le_one le_rfl zero_le_one le_rfl hα hlam) (by positivity)

/-- Strict dominance `|Fss α lam| < Fss α 0` for all `α > 0` and `lam ≠ 0`. -/
theorem abs_Fss_lt_zero {α lam : ℝ} (hα : 0 < α) (hlam : lam ≠ 0) : |Fss α lam| < Fss α 0 := by
  rw [Fss_def, Fss_def, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 32 / Real.pi ^ 2)]
  exact mul_lt_mul_of_pos_left
    (abs_integral_bessel_lt_zero le_rfl zero_le_one le_rfl zero_le_one hα hlam) (by positivity)

/-- Strict dominance `|Fvs α lam| < Fvs α 0` for all `α > 0` and `lam ≠ 0`. -/
theorem abs_Fvs_lt_zero {α lam : ℝ} (hα : 0 < α) (hlam : lam ≠ 0) : |Fvs α lam| < Fvs α 0 := by
  rw [Fvs_def, Fvs_def, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
  exact mul_lt_mul_of_pos_left
    (abs_integral_bessel_lt_zero le_rfl zero_le_one zero_le_one le_rfl hα hlam) (by positivity)

/-! ### Joint continuity on `(0, ∞) × ℝ` -/

private lemma continuousOn_integral_bessel {μ ν : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) :
    ContinuousOn
      (fun p : ℝ × ℝ ↦ ∫ ξ in Ioi (0 : ℝ), ξ ^ 2 * Real.besselJ 0 (p.2 * ξ) *
        Real.besselK μ (p.1 * ξ) * Real.besselK ν (ξ / p.1))
      (Ioi 0 ×ˢ univ) := by
  intro p₀ hp₀
  have hα₀ : 0 < p₀.1 := hp₀.1
  set a : ℝ := p₀.1 / 2
  set b : ℝ := (2 * p₀.1)⁻¹
  have ha : 0 < a := half_pos hα₀
  have hb : 0 < b := inv_pos.mpr (by positivity)
  have hbound_int : IntegrableOn (fun ξ : ℝ ↦ a⁻¹ * (ξ * Real.besselK 1 (b * ξ))) (Ioi 0) :=
    (integrableOn_mul_besselK_one_scaled hb).const_mul a⁻¹
  have hnbhd : Ioo a (2 * p₀.1) ×ˢ (univ : Set ℝ) ∈ 𝓝 p₀ :=
    (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨half_lt_self hα₀, by linarith⟩, trivial⟩
  have hcontAt : ContinuousAt
      (fun p : ℝ × ℝ ↦ ∫ ξ in Ioi (0 : ℝ), ξ ^ 2 * Real.besselJ 0 (p.2 * ξ) *
        Real.besselK μ (p.1 * ξ) * Real.besselK ν (ξ / p.1)) p₀ := by
    refine continuousAt_of_dominated (μ := volume.restrict (Ioi 0))
      (bound := fun ξ : ℝ ↦ a⁻¹ * (ξ * Real.besselK 1 (b * ξ))) ?_ ?_ hbound_int ?_
    · refine Filter.Eventually.mono hnbhd fun p hp ↦ ?_
      have hp1 : 0 < p.1 := ha.trans hp.1.1
      have hcont_ξ : ContinuousOn
          (fun ξ : ℝ ↦ ξ ^ 2 * Real.besselJ 0 (p.2 * ξ) *
            Real.besselK μ (p.1 * ξ) * Real.besselK ν (ξ / p.1)) (Ioi 0) := by
        have hJ : Continuous (fun ξ : ℝ ↦ Real.besselJ 0 (p.2 * ξ)) :=
          continuous_besselJ_zero.comp (continuous_const_mul p.2)
        have hK2 : ContinuousOn (fun ξ : ℝ ↦ Real.besselK ν (ξ / p.1)) (Ioi 0) :=
          (continuousOn_besselK_scaled ν p.1⁻¹ (inv_pos.mpr hp1)).congr
            fun _ _ ↦ congrArg (Real.besselK ν) (div_eq_inv_mul _ _)
        exact (((continuous_pow 2).continuousOn.mul hJ.continuousOn).mul
          (continuousOn_besselK_scaled μ p.1 hp1)).mul hK2
      exact hcont_ξ.aestronglyMeasurable measurableSet_Ioi
    · refine Filter.Eventually.mono hnbhd fun p hp ↦ ?_
      have hp1_low : a < p.1 := hp.1.1
      have hp1_high : p.1 < 2 * p₀.1 := hp.1.2
      have hp1 : 0 < p.1 := ha.trans hp1_low
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ (hξ : 0 < ξ)
      have hKμ_pos := Real.besselK_pos μ (mul_pos hp1 hξ)
      have hKν_pos := Real.besselK_pos ν (div_pos hξ hp1)
      have hKμ_nonneg : 0 ≤ Real.besselK μ (p.1 * ξ) := hKμ_pos.le
      have hKν_nonneg : 0 ≤ Real.besselK ν (ξ / p.1) := hKν_pos.le
      have hJ := abs_besselJ_zero_le_one (p.2 * ξ)
      have hKμ : Real.besselK μ (p.1 * ξ) ≤ (a * ξ)⁻¹ :=
        (Real.besselK_anti_right μ (mul_pos ha hξ)
          (mul_le_mul_of_nonneg_right hp1_low.le hξ.le)).trans
            (besselK_le_inv_of_le_one hμ0 hμ1 (mul_pos ha hξ))
      have hKν : Real.besselK ν (ξ / p.1) ≤ Real.besselK 1 (b * ξ) := by
        have hb_le : b * ξ ≤ ξ / p.1 := by
          rw [div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_right (inv_anti₀ hp1 hp1_high.le) hξ.le
        exact (Real.besselK_anti_right ν (mul_pos hb hξ) hb_le).trans
          (Real.besselK_mono_left (mul_pos hb hξ) hν0 hν1)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ξ),
        abs_of_pos hKμ_pos, abs_of_pos hKν_pos]
      calc ξ ^ 2 * |Real.besselJ 0 (p.2 * ξ)| * Real.besselK μ (p.1 * ξ) * Real.besselK ν (ξ / p.1)
          ≤ ξ ^ 2 * 1 * (a * ξ)⁻¹ * Real.besselK 1 (b * ξ) := by gcongr
        _ = a⁻¹ * (ξ * Real.besselK 1 (b * ξ)) := by field_simp [ha.ne', hξ.ne']
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ (hξ : 0 < ξ)
      have hJ : ContinuousAt (fun p : ℝ × ℝ ↦ Real.besselJ 0 (p.2 * ξ)) p₀ :=
        (continuous_besselJ_zero.comp ((continuous_mul_const ξ).comp continuous_snd)).continuousAt
      have hKμ : ContinuousAt (fun p : ℝ × ℝ ↦ Real.besselK μ (p.1 * ξ)) p₀ := by
        have h1 : ContinuousAt (Real.besselK μ) (p₀.1 * ξ) :=
          (Real.contDiffOn_besselK_Ioi μ).continuousOn.continuousAt
            (isOpen_Ioi.mem_nhds (mul_pos hα₀ hξ))
        exact h1.comp (f := fun p : ℝ × ℝ ↦ p.1 * ξ)
          ((continuous_mul_const ξ).comp continuous_fst).continuousAt
      have hKν : ContinuousAt (fun p : ℝ × ℝ ↦ Real.besselK ν (ξ / p.1)) p₀ := by
        have h1 : ContinuousAt (Real.besselK ν) (ξ / p₀.1) :=
          (Real.contDiffOn_besselK_Ioi ν).continuousOn.continuousAt
            (isOpen_Ioi.mem_nhds (div_pos hξ hα₀))
        exact h1.comp (f := fun p : ℝ × ℝ ↦ ξ / p.1)
          (continuousAt_const.div continuousAt_fst hα₀.ne')
      exact ((continuousAt_const.mul hJ).mul hKμ).mul hKν
  exact hcontAt.continuousWithinAt

/-- Joint continuity of `Fvv` on `(0, ∞) × ℝ`. -/
theorem continuousOn_Fvv :
    ContinuousOn (fun p : ℝ × ℝ ↦ Fvv p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ) :=
  ((continuousOn_integral_bessel zero_le_one le_rfl zero_le_one le_rfl).const_mul
    (32 / (3 * Real.pi ^ 2))).congr fun p _ ↦ (Fvv_def p.1 p.2).symm

/-- Joint continuity of `Fss` on `(0, ∞) × ℝ`. -/
theorem continuousOn_Fss :
    ContinuousOn (fun p : ℝ × ℝ ↦ Fss p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ) :=
  ((continuousOn_integral_bessel le_rfl zero_le_one le_rfl zero_le_one).const_mul
    (32 / Real.pi ^ 2)).congr fun p _ ↦ (Fss_def p.1 p.2).symm

/-- Joint continuity of `Fvs` on `(0, ∞) × ℝ`. -/
theorem continuousOn_Fvs :
    ContinuousOn (fun p : ℝ × ℝ ↦ Fvs p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ) :=
  ((continuousOn_integral_bessel le_rfl zero_le_one zero_le_one le_rfl).const_mul 2).congr
    fun p _ ↦ (Fvs_def p.1 p.2).symm

/-! ### Small-`α` upper bounds at `λ = 0` -/

private lemma abs_log_le_inv_add_self {u : ℝ} (hu : 0 < u) : |Real.log u| ≤ u⁻¹ + u := by
  rcases le_or_gt 1 u with hu1 | hu1
  · rw [abs_of_nonneg (Real.log_nonneg hu1)]
    linarith [Real.log_le_sub_one_of_pos hu, inv_nonneg.mpr hu.le]
  · rw [abs_of_neg (Real.log_neg hu hu1), ← Real.log_inv]
    linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr hu)]

private lemma integrableOn_pow_mul_besselK {ν : ℝ} {k : ℕ} (hν : |ν| < (k : ℝ) + 1) :
    IntegrableOn (fun u : ℝ ↦ u ^ k * Real.besselK ν u) (Ioi 0) := by
  have h := Real.integrableOn_rpow_mul_besselK (ν := ν) (s := (k : ℝ) + 1) hν
  refine h.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [add_sub_cancel_right, Real.rpow_natCast]

private lemma exists_integral_besselK_zero_mul_le_cube_log {ν : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) :
    ∃ C > 0, ∀ α ∈ Ioc (0 : ℝ) 1,
      ∫ ξ in Ioi (0 : ℝ), ξ ^ 2 * Real.besselJ 0 (0 * ξ) *
        Real.besselK 0 (α * ξ) * Real.besselK ν (ξ / α) ≤
      C * α ^ 3 * (|Real.log α| + 1) := by
  have hν_abs : |ν| ≤ 1 := by rwa [abs_of_nonneg hν0]
  have hint1 : IntegrableOn (fun u : ℝ ↦ u ^ 1 * Real.besselK ν u) (Ioi 0) :=
    integrableOn_pow_mul_besselK (by norm_num; linarith)
  have hint2 : IntegrableOn (fun u : ℝ ↦ u ^ 2 * Real.besselK ν u) (Ioi 0) :=
    integrableOn_pow_mul_besselK (by norm_num; linarith)
  have hint3 : IntegrableOn (fun u : ℝ ↦ u ^ 3 * Real.besselK ν u) (Ioi 0) :=
    integrableOn_pow_mul_besselK (by norm_num; linarith)
  set I₁ : ℝ := ∫ u in Ioi (0 : ℝ), u ^ 1 * Real.besselK ν u
  set I₂ : ℝ := ∫ u in Ioi (0 : ℝ), u ^ 2 * Real.besselK ν u
  set I₃ : ℝ := ∫ u in Ioi (0 : ℝ), u ^ 3 * Real.besselK ν u
  have hI₁ : 0 ≤ I₁ := setIntegral_nonneg measurableSet_Ioi fun u (hu : 0 < u) ↦
    mul_nonneg (pow_nonneg hu.le 1) (Real.besselK_pos ν hu).le
  have hI₂ : 0 ≤ I₂ := setIntegral_nonneg measurableSet_Ioi fun u (hu : 0 < u) ↦
    mul_nonneg (pow_nonneg hu.le 2) (Real.besselK_pos ν hu).le
  have hI₃ : 0 ≤ I₃ := setIntegral_nonneg measurableSet_Ioi fun u (hu : 0 < u) ↦
    mul_nonneg (pow_nonneg hu.le 3) (Real.besselK_pos ν hu).le
  refine ⟨2 * I₂ + I₁ + I₃ + 1, by linarith, fun α hα ↦ ?_⟩
  have hα_pos : 0 < α := hα.1
  have hsub :
      (∫ ξ in Ioi (0 : ℝ), ξ ^ 2 * Real.besselJ 0 (0 * ξ) *
        Real.besselK 0 (α * ξ) * Real.besselK ν (ξ / α)) =
      α ^ 3 * ∫ u in Ioi (0 : ℝ), u ^ 2 * Real.besselK 0 (α ^ 2 * u) * Real.besselK ν u := by
    let f : ℝ → ℝ := fun ξ ↦ ξ ^ 2 * Real.besselJ 0 (0 * ξ) *
      Real.besselK 0 (α * ξ) * Real.besselK ν (ξ / α)
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi f 0 hα_pos
    simp only [mul_zero] at hcomp
    have h1 : ∫ ξ in Ioi (0 : ℝ), f ξ = α * ∫ u in Ioi (0 : ℝ), f (α * u) := by
      have := congr_arg (α * ·) hcomp
      simp only [smul_eq_mul] at this
      rw [← mul_assoc, mul_inv_cancel₀ hα_pos.ne', one_mul] at this
      exact this.symm
    have h2 : ∫ u in Ioi (0 : ℝ), f (α * u) =
        α ^ 2 * ∫ u in Ioi (0 : ℝ), u ^ 2 * Real.besselK 0 (α ^ 2 * u) * Real.besselK ν u := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      dsimp only [f]
      rw [zero_mul, Real.besselJ_zero_zero, mul_one, mul_div_cancel_left₀ u hα_pos.ne',
        show α * (α * u) = α ^ 2 * u by ring]
      ring
    rw [h1, h2]
    ring
  rw [hsub]
  have hint_lhs : IntegrableOn
      (fun u : ℝ ↦ u ^ 2 * Real.besselK 0 (α ^ 2 * u) * Real.besselK ν u) (Ioi 0) := by
    have h := integrableOn_sq_mul_besselJ_mul_besselK_mul_besselK
      le_rfl zero_le_one hν0 hν1 (sq_pos_of_pos hα_pos) zero_lt_one 0
    refine h.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    simp
  set M : ℝ := |Real.log α| + 1
  have hM_ge : 1 ≤ M := by dsimp only [M]; linarith [abs_nonneg (Real.log α)]
  have hint12 : IntegrableOn
      (fun u : ℝ ↦ 2 * (u ^ 2 * Real.besselK ν u) + u ^ 1 * Real.besselK ν u) (Ioi 0) :=
    (hint2.const_mul 2).add hint1
  have hint123 : IntegrableOn
      (fun u : ℝ ↦ 2 * (u ^ 2 * Real.besselK ν u) + u ^ 1 * Real.besselK ν u +
        u ^ 3 * Real.besselK ν u) (Ioi 0) :=
    hint12.add hint3
  have hint_rhs : IntegrableOn
      (fun u : ℝ ↦ M * (2 * (u ^ 2 * Real.besselK ν u) +
        u ^ 1 * Real.besselK ν u + u ^ 3 * Real.besselK ν u)) (Ioi 0) :=
    hint123.const_mul M
  have hmono :
      (∫ u in Ioi (0 : ℝ), u ^ 2 * Real.besselK 0 (α ^ 2 * u) * Real.besselK ν u) ≤
      ∫ u in Ioi (0 : ℝ), M * (2 * (u ^ 2 * Real.besselK ν u) +
        u ^ 1 * Real.besselK ν u + u ^ 3 * Real.besselK ν u) := by
    refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    have hK0 : Real.besselK 0 (α ^ 2 * u) ≤ M * (2 + u⁻¹ + u) := by
      have h1 := besselK_zero_le_log_add_one (mul_pos (sq_pos_of_pos hα_pos) hu)
      have hlog : Real.log (α ^ 2 * u) = 2 * Real.log α + Real.log u := by
        rw [Real.log_mul (sq_pos_of_pos hα_pos).ne' hu.ne', Real.log_pow]; push_cast; ring
      have habs : |Real.log (α ^ 2 * u)| ≤ 2 * |Real.log α| + |Real.log u| := by
        rw [hlog]
        calc |2 * Real.log α + Real.log u| ≤ |2 * Real.log α| + |Real.log u| := abs_add_le _ _
          _ = 2 * |Real.log α| + |Real.log u| := by rw [abs_mul, abs_of_pos zero_lt_two]
      have hlu := abs_log_le_inv_add_self hu
      have hpos_u : 0 ≤ u⁻¹ + u := by positivity
      dsimp only [M]
      nlinarith
    have hKν : 0 ≤ Real.besselK ν u := (Real.besselK_pos ν hu).le
    have hstep : u ^ 2 * Real.besselK 0 (α ^ 2 * u) * Real.besselK ν u ≤
        u ^ 2 * (M * (2 + u⁻¹ + u)) * Real.besselK ν u := by gcongr
    refine hstep.trans_eq ?_
    field_simp [hu.ne']
  have heval :
      (∫ u in Ioi (0 : ℝ), M * (2 * (u ^ 2 * Real.besselK ν u) +
        u ^ 1 * Real.besselK ν u + u ^ 3 * Real.besselK ν u)) =
      M * (2 * I₂ + I₁ + I₃) := by
    rw [integral_const_mul, integral_add hint12 hint3,
      integral_add (hint2.const_mul 2) hint1, integral_const_mul]
  have hle : (∫ u in Ioi (0 : ℝ), u ^ 2 * Real.besselK 0 (α ^ 2 * u) * Real.besselK ν u) ≤
      (2 * I₂ + I₁ + I₃ + 1) * M := by
    have h1 := hmono.trans_eq heval
    nlinarith
  calc α ^ 3 * ∫ u in Ioi (0 : ℝ), u ^ 2 * Real.besselK 0 (α ^ 2 * u) * Real.besselK ν u
      ≤ α ^ 3 * ((2 * I₂ + I₁ + I₃ + 1) * M) := by gcongr
    _ = (2 * I₂ + I₁ + I₃ + 1) * α ^ 3 * (|Real.log α| + 1) := by dsimp only [M]; ring

/-- Small-`α` upper bound `Fss α 0 ≤ C * α^3 * (|log α| + 1)` on `(0, 1]`. -/
theorem exists_Fss_zero_le_mul_cube_log :
    ∃ C > 0, ∀ α ∈ Set.Ioc (0 : ℝ) 1, Fss α 0 ≤ C * α ^ 3 * (|Real.log α| + 1) := by
  obtain ⟨C₀, hC₀, hbound⟩ :=
    exists_integral_besselK_zero_mul_le_cube_log (ν := 0) le_rfl zero_le_one
  refine ⟨(32 / Real.pi ^ 2) * C₀, by positivity, fun α hα ↦ ?_⟩
  rw [Fss_def]
  calc (32 / Real.pi ^ 2) * ∫ ξ in Ioi (0 : ℝ), ξ ^ 2 * Real.besselJ 0 (0 * ξ) *
          Real.besselK 0 (α * ξ) * Real.besselK 0 (ξ / α)
      ≤ (32 / Real.pi ^ 2) * (C₀ * α ^ 3 * (|Real.log α| + 1)) := by
        gcongr
        exact hbound α hα
    _ = (32 / Real.pi ^ 2) * C₀ * α ^ 3 * (|Real.log α| + 1) := by ring

/-- Small-`α` upper bound `Fvs α 0 ≤ C * α^3 * (|log α| + 1)` on `(0, 1]`. -/
theorem exists_Fvs_zero_le_mul_cube_log :
    ∃ C > 0, ∀ α ∈ Set.Ioc (0 : ℝ) 1, Fvs α 0 ≤ C * α ^ 3 * (|Real.log α| + 1) := by
  obtain ⟨C₀, hC₀, hbound⟩ :=
    exists_integral_besselK_zero_mul_le_cube_log (ν := 1) zero_le_one le_rfl
  refine ⟨2 * C₀, by positivity, fun α hα ↦ ?_⟩
  rw [Fvs_def]
  calc 2 * ∫ ξ in Ioi (0 : ℝ), ξ ^ 2 * Real.besselJ 0 (0 * ξ) *
          Real.besselK 0 (α * ξ) * Real.besselK 1 (ξ / α)
      ≤ 2 * (C₀ * α ^ 3 * (|Real.log α| + 1)) := by
        gcongr
        exact hbound α hα
    _ = 2 * C₀ * α ^ 3 * (|Real.log α| + 1) := by ring

end Papers.arxiv_2505_14649
