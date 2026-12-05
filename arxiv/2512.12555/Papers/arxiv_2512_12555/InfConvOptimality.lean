module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedemann Krannich, "A Benamou-Brenier
   formulation for the multi-marginal optimal transport problem with infimal convolution cost",
   arXiv:2512.12555, https://arxiv.org/abs/2512.12555. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12555.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.StrictCombination
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.StrictConvexSpace

/-!
# Convexity, Continuity, Coercivity, Optimality, and Invariance of Infimal Convolution Cost

This module establishes the convex-analytic properties (`1 ≤ q` on general real normed spaces),
first-order optimality (`1 < p` on real Hilbert spaces), and diagonal translation invariance of the
`p`-th power infimal convolution cost `c(x₁, ..., x_N) = inf_{z ∈ E} ∑_{i=1}^N ‖x_i - z‖^p`
(Section 3 of `arXiv:2512.12555`):

* `hasGradientAt_norm_rpow`: for `1 < p`, the map `u ↦ ‖u‖^p` on a real Hilbert space `E` is
  everywhere Fréchet differentiable with gradient `(p * ‖u‖^(p - 2)) • u` (equal to `0` at `u = 0`).
* `strictConvexOn_norm_rpow`: for `1 < p`, `u ↦ ‖u‖^p` is strictly convex on `E`.
* `isMinOn_sum_norm_rpow_iff_sum_gradient_eq_zero`: Equation `(9)`,
  characterizing minimizers `z̄` of `z ↦ ∑_{i=1}^N ‖x_i - z‖^p` by
  `∑_{i=1}^N ∇ c_p(x_i - z̄) = 0`, together with uniqueness (`unique_min_sum_norm_rpow`).
* `infConvCost_eq_sum_of_sum_gradient_eq_zero`: when `∑_{i=1}^N ∇ c_p(x_i) = 0`, `z̄ = 0` attains
  the infimum and `infConvCost p x = ∑_{i=1}^N ‖x_i‖ₑ^p`.
* `isTranslationInvariantCost_infConvCost_diagonal`: `infConvCost p` is `ω`-translation-invariant
  for the diagonal coupling `ω = (y ↦ (y, ..., y))_# ν̄`.
* `infConvCostReal_zero`, `infConvCostReal_neg`, `convexOn_infConvCostReal`,
  `continuous_infConvCostReal`, `sum_norm_rpow_le_infConvCostReal_of_sum_eq_zero`, and
  `norm_rpow_le_infConvCostReal_of_sum_eq_zero`: symmetry, convexity, continuity, and coercivity on
  the sum-zero hyperplane for all `1 ≤ q` on general real normed spaces.

## Source correspondence

* Section 3, Equation (9):
  `isMinOn_sum_norm_rpow_iff_sum_gradient_eq_zero`, `unique_min_sum_norm_rpow`,
  `infConvCost_eq_sum_of_sum_gradient_eq_zero`
* Section 3, `ω`-translation-invariance and convex-analytic properties of `c`:
  `isTranslationInvariantCost_infConvCost_diagonal`, `convexOn_infConvCostReal`,
  `continuous_infConvCostReal`
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2512_12555

section GradientNormRpow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- For `1 < p`, the function `u ↦ ‖u‖ ^ p` on a real Hilbert space has gradient
`(p * ‖u‖ ^ (p - 2)) • u` at every point `u` (including `u = 0`, where the gradient is `0`). -/
theorem hasGradientAt_norm_rpow {p : ℝ} (hp : 1 < p) (u : E) :
    HasGradientAt (fun y : E ↦ ‖y‖ ^ p) ((p * ‖u‖ ^ (p - 2)) • u) u := by
  by_cases hu : u = 0
  · subst hu
    simp only [norm_zero, smul_zero]
    rw [hasGradientAt_iff_tendsto]
    have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
    have hp1 : 0 < p - 1 := sub_pos.2 hp
    have hlim : Tendsto (fun y : E ↦ ‖y‖ ^ (p - 1)) (𝓝 0) (𝓝 0) := by
      have hcont : ContinuousAt (fun y : E ↦ ‖y‖ ^ (p - 1)) 0 :=
        (continuous_norm.rpow_const fun _ ↦ Or.inr hp1.le).continuousAt
      simpa [Real.zero_rpow hp1.ne'] using hcont.tendsto
    have hquot : (fun y : E ↦ ‖y - (0 : E)‖⁻¹ *
        ‖‖y‖ ^ p - ‖(0 : E)‖ ^ p - inner ℝ (0 : E) (y - (0 : E))‖) =
        (fun y : E ↦ ‖y‖ ^ (p - 1)) := by
      ext y
      simp only [sub_zero, norm_zero, Real.zero_rpow hp0, inner_zero_left,
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg y) p)]
      by_cases hy : y = 0
      · subst hy
        simp [Real.zero_rpow hp0, Real.zero_rpow hp1.ne']
      · have hyn : 0 < ‖y‖ := norm_pos_iff.2 hy
        rw [Real.rpow_sub hyn, Real.rpow_one, div_eq_inv_mul, mul_comm]
    rw [hquot]
    exact hlim
  · have hunorm : 0 < ‖u‖ := norm_pos_iff.2 hu
    have hsqpos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos hunorm
    have hsq : HasGradientAt (fun y : E ↦ ‖y‖ ^ 2) ((2 : ℝ) • u) u := by
      simpa using TauCeti.hasGradientAt_norm_sq_sub (0 : E) u
    have hrpow : HasDerivAt (fun r : ℝ ↦ r ^ (p / 2))
        ((p / 2) * (‖u‖ ^ 2) ^ (p / 2 - 1)) (‖u‖ ^ 2) :=
      Real.hasDerivAt_rpow_const (Or.inl hsqpos.ne')
    have hcomp : HasFDerivAt ((fun r : ℝ ↦ r ^ (p / 2)) ∘ (fun y : E ↦ ‖y‖ ^ 2))
        (((p / 2) * (‖u‖ ^ 2) ^ (p / 2 - 1)) • InnerProductSpace.toDual ℝ E ((2 : ℝ) • u)) u :=
      hrpow.comp_hasFDerivAt u (hasGradientAt_iff_hasFDerivAt.1 hsq)
    have hfn : ((fun r : ℝ ↦ r ^ (p / 2)) ∘ (fun y : E ↦ ‖y‖ ^ 2)) = (fun y : E ↦ ‖y‖ ^ p) := by
      ext y
      simp only [Function.comp_apply]
      rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul (norm_nonneg y)]
      congr 1
      ring
    rw [hfn, ← map_smul] at hcomp
    refine hasGradientAt_iff_hasFDerivAt.2 (hcomp.congr_fderiv ?_)
    congr 1
    rw [smul_smul]
    congr 1
    have hpow : (‖u‖ ^ 2) ^ (p / 2 - 1) = ‖u‖ ^ (p - 2) := by
      rw [← Real.rpow_natCast ‖u‖ 2, ← Real.rpow_mul (norm_nonneg u)]
      congr 1
      ring
    rw [hpow]
    ring

theorem differentiableAt_norm_rpow {p : ℝ} (hp : 1 < p) (u : E) :
    DifferentiableAt ℝ (fun y : E ↦ ‖y‖ ^ p) u :=
  (hasGradientAt_norm_rpow hp u).differentiableAt

theorem gradient_norm_rpow {p : ℝ} (hp : 1 < p) (u : E) :
    gradient (fun y : E ↦ ‖y‖ ^ p) u = (p * ‖u‖ ^ (p - 2)) • u :=
  (hasGradientAt_norm_rpow hp u).gradient

/-- Gradient of `z ↦ ‖x - z‖ ^ p` at `u` for `1 < p`. -/
theorem hasGradientAt_norm_sub_rpow {p : ℝ} (hp : 1 < p) (x u : E) :
    HasGradientAt (fun z : E ↦ ‖x - z‖ ^ p) (-((p * ‖x - u‖ ^ (p - 2)) • (x - u))) u := by
  have hsub : HasFDerivAt (fun z : E ↦ x - z) (-(ContinuousLinearMap.id ℝ E)) u :=
    (hasFDerivAt_id u).const_sub x
  have hcomp : HasFDerivAt ((fun y : E ↦ ‖y‖ ^ p) ∘ (fun z : E ↦ x - z))
      ((InnerProductSpace.toDual ℝ E ((p * ‖x - u‖ ^ (p - 2)) • (x - u))).comp
        (-(ContinuousLinearMap.id ℝ E))) u :=
    (hasGradientAt_iff_hasFDerivAt.1 (hasGradientAt_norm_rpow hp (x - u))).comp u hsub
  have hfn : ((fun y : E ↦ ‖y‖ ^ p) ∘ (fun z : E ↦ x - z)) = (fun z : E ↦ ‖x - z‖ ^ p) := rfl
  rw [hfn] at hcomp
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hcomp.congr_fderiv ?_
  ext v
  simp [map_neg]

end GradientNormRpow

section StrictConvexityAndOptimality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [StrictConvexSpace ℝ E]

/-- For `1 < p`, the power norm `u ↦ ‖u‖ ^ p` on a real inner product space is strictly convex. -/
theorem strictConvexOn_norm_rpow {p : ℝ} (hp : 1 < p) :
    StrictConvexOn ℝ univ (fun u : E ↦ ‖u‖ ^ p) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hrpow := strictConvexOn_rpow hp
  by_cases hnorm : ‖x‖ = ‖y‖
  · have hlt : ‖a • x + b • y‖ < ‖x‖ := by
      have hsum := norm_sum_lt_of_strictConvexSpace (t := (Finset.univ : Finset (Fin 2)))
        (w := ![a, b]) (z := ![x, y]) (r := ‖x‖)
        (fun i _ ↦ by fin_cases i <;> simp [ha.le, hb.le])
        (by simp [Fin.sum_univ_two, hab])
        (Finset.mem_univ (0 : Fin 2)) (Finset.mem_univ (1 : Fin 2))
        (by simpa using hxy) (by simpa using ha.ne') (by simpa using hb.ne')
        (fun i _ ↦ by fin_cases i <;> simp [hnorm])
      simpa [Fin.sum_univ_two] using hsum
    calc ‖a • x + b • y‖ ^ p
        < ‖x‖ ^ p := Real.rpow_lt_rpow (norm_nonneg _) hlt hp0
      _ = (a + b) * ‖x‖ ^ p := by rw [hab, one_mul]
      _ = a * ‖x‖ ^ p + b * ‖y‖ ^ p := by rw [add_mul, hnorm]
  · have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
      calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
        _ = a * ‖x‖ + b * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le]
    calc ‖a • x + b • y‖ ^ p
        ≤ (a * ‖x‖ + b * ‖y‖) ^ p := Real.rpow_le_rpow (norm_nonneg _) htri hp0.le
      _ < a * ‖x‖ ^ p + b * ‖y‖ ^ p :=
          hrpow.2 (mem_Ici.2 (norm_nonneg x)) (mem_Ici.2 (norm_nonneg y)) hnorm ha hb hab

/-- A convex function on `ℝ` with zero derivative at `0` attains its global minimum at `0`. -/
private lemma le_of_convexOn_hasDerivAt_zero {φ : ℝ → ℝ} (hconv : ConvexOn ℝ univ φ)
    (hderiv : HasDerivAt φ 0 0) (t : ℝ) :
    φ 0 ≤ φ t := by
  have hpos {g : ℝ → ℝ} (hg : ConvexOn ℝ univ g) (hd : HasDerivAt g 0 0) {u : ℝ} (hu : 0 < u) :
      g 0 ≤ g u := by
    have hslope : ∀ s ∈ Ioo (0 : ℝ) u, (g s - g 0) / s ≤ (g u - g 0) / u := by
      intro s hs
      have h1 := hg.slope_mono_adjacent (mem_univ (0 : ℝ)) (mem_univ u) hs.1 hs.2
      rw [sub_zero] at h1
      have hs0 : 0 < s := hs.1
      have hus : 0 < u - s := sub_pos.2 hs.2
      rw [div_le_div_iff₀ hs0 hus] at h1
      rw [div_le_div_iff₀ hs0 hu]
      nlinarith
    have hlim : Tendsto (fun s : ℝ ↦ (g s - g 0) / s) (𝓝[>] 0) (𝓝 0) := by
      have h0 := (hasDerivAt_iff_tendsto_slope_zero.1 hd).mono_left
        (nhdsWithin_mono 0 fun s (hs : s ∈ Ioi (0 : ℝ)) ↦ hs.ne')
      simpa [div_eq_inv_mul] using h0
    have hge : 0 ≤ (g u - g 0) / u :=
      le_of_tendsto hlim (by
        filter_upwards [Ioo_mem_nhdsGT hu] with s hs
        exact hslope s hs)
    have hu0 : ¬u ≤ 0 := not_le.2 hu
    exact sub_nonneg.1 ((div_nonneg_iff.1 hge).resolve_right fun h ↦ hu0 h.2).1
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hconv' : ConvexOn ℝ univ (fun s : ℝ ↦ φ (-s)) :=
      hconv.comp_linearMap (-LinearMap.id)
    have hderiv' : HasDerivAt (fun s : ℝ ↦ φ (-s)) 0 0 := by
      have hneg : (-0 : ℝ) = 0 := neg_zero
      have hd0 : HasDerivAt φ 0 (-0) := hneg.symm ▸ hderiv
      have h1 : HasDerivAt (fun s : ℝ ↦ φ (-s)) (0 * -1) 0 :=
        hd0.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
      simpa using h1
    simpa using hpos hconv' hderiv' (neg_pos.2 ht)
  · exact le_rfl
  · exact hpos hconv hderiv ht

/-- Uniqueness of the minimizer in `c(x₁, ..., x_N)` for `N ≥ 1` and `1 < p` (Section 3,
Equation `(9)`). -/
theorem unique_min_sum_norm_rpow {N : ℕ} [NeZero N] {p : ℝ} (hp : 1 < p)
    (x : Fin N → E) {z₁ z₂ : E}
    (hz₁ : IsMinOn (fun z : E ↦ ∑ i : Fin N, ‖x i - z‖ ^ p) univ z₁)
    (hz₂ : IsMinOn (fun z : E ↦ ∑ i : Fin N, ‖x i - z‖ ^ p) univ z₂) :
    z₁ = z₂ := by
  by_contra hne
  have heq : ∑ i : Fin N, ‖x i - z₁‖ ^ p = ∑ i : Fin N, ‖x i - z₂‖ ^ p :=
    le_antisymm (hz₁ (mem_univ z₂)) (hz₂ (mem_univ z₁))
  have hsc := strictConvexOn_norm_rpow (E := E) hp
  have hmid : ∑ i : Fin N, ‖x i - ((1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₂)‖ ^ p <
      (1 / 2 : ℝ) * ∑ i : Fin N, ‖x i - z₁‖ ^ p + (1 / 2 : ℝ) * ∑ i : Fin N, ‖x i - z₂‖ ^ p := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
    have hsplit : x i - ((1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₂) =
        (1 / 2 : ℝ) • (x i - z₁) + (1 / 2 : ℝ) • (x i - z₂) := by
      calc x i - ((1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₂)
          = ((1 / 2 : ℝ) + (1 / 2 : ℝ)) • x i - ((1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₂) := by
            norm_num
        _ = (1 / 2 : ℝ) • (x i - z₁) + (1 / 2 : ℝ) • (x i - z₂) := by
            simp only [add_smul, smul_sub]
            abel
    rw [hsplit]
    have hdiff_i : x i - z₁ ≠ x i - z₂ := fun h ↦ hne (sub_right_injective h)
    exact hsc.2 (mem_univ (x i - z₁)) (mem_univ (x i - z₂)) hdiff_i
      (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  have hle : ∑ i : Fin N, ‖x i - z₁‖ ^ p ≤
      ∑ i : Fin N, ‖x i - ((1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₂)‖ ^ p :=
    hz₁ (mem_univ _)
  linarith

variable [CompleteSpace E]

/-- **First-order optimality characterization of the infimal convolution minimizer**
(Section 3, Equation `(9)` / `\label{metbaroptcond}`): for `1 < p`, `z̄` minimizes
`z ↦ ∑_{i=1}^N ‖x_i - z‖^p` if and only if `∑_{i=1}^N ∇ c_p(x_i - z̄) = 0`. -/
theorem isMinOn_sum_norm_rpow_iff_sum_gradient_eq_zero {N : ℕ} {p : ℝ} (hp : 1 < p)
    (x : Fin N → E) (z₀ : E) :
    IsMinOn (fun z : E ↦ ∑ i : Fin N, ‖x i - z‖ ^ p) univ z₀ ↔
      ∑ i : Fin N, gradient (fun u : E ↦ ‖u‖ ^ p) (x i - z₀) = 0 := by
  have hsum_fderiv : HasFDerivAt (fun z : E ↦ ∑ i : Fin N, ‖x i - z‖ ^ p)
      (∑ i : Fin N, InnerProductSpace.toDual ℝ E
        (-gradient (fun u : E ↦ ‖u‖ ^ p) (x i - z₀))) z₀ := by
    have hs := HasFDerivAt.sum (u := Finset.univ) (𝕜 := ℝ)
      (A := fun i (z : E) ↦ ‖x i - z‖ ^ p) fun i _ ↦ by
        have hi := hasGradientAt_norm_sub_rpow hp (x i) z₀
        rw [← gradient_norm_rpow hp (x i - z₀), hasGradientAt_iff_hasFDerivAt] at hi
        exact hi
    have hfun_eq : (∑ i : Fin N, fun z : E ↦ ‖x i - z‖ ^ p) =
        (fun z : E ↦ ∑ i : Fin N, ‖x i - z‖ ^ p) := by
      ext z
      simp
    rwa [hfun_eq] at hs
  have hgrad : HasGradientAt (fun z : E ↦ ∑ i : Fin N, ‖x i - z‖ ^ p)
      (-∑ i : Fin N, gradient (fun u : E ↦ ‖u‖ ^ p) (x i - z₀)) z₀ := by
    rw [hasGradientAt_iff_hasFDerivAt, ← Finset.sum_neg_distrib]
    simp only [map_sum]
    exact hsum_fderiv
  constructor
  · intro hmin
    have hloc : IsLocalMin (fun z : E ↦ ∑ i : Fin N, ‖x i - z‖ ^ p) z₀ :=
      hmin.isLocalMin Filter.univ_mem
    have hf0 := hloc.hasFDerivAt_eq_zero (hasGradientAt_iff_hasFDerivAt.1 hgrad)
    have hg0 : -∑ i : Fin N, gradient (fun u : E ↦ ‖u‖ ^ p) (x i - z₀) = 0 :=
      (InnerProductSpace.toDual ℝ E).injective (by simpa using hf0)
    exact neg_eq_zero.1 hg0
  · intro hsum z _
    set φ : ℝ → ℝ := fun t ↦ ∑ i : Fin N, ‖x i - (z₀ + t • (z - z₀))‖ ^ p
    have hconv_term (i : Fin N) :
        ConvexOn ℝ univ (fun t : ℝ ↦ ‖x i - (z₀ + t • (z - z₀))‖ ^ p) := by
      have hconv_i : ConvexOn ℝ univ (fun u : E ↦ ‖u‖ ^ p) :=
        (strictConvexOn_norm_rpow hp).convexOn
      refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
      dsimp only
      have hlin : x i - (z₀ + (a * t₁ + b * t₂) • (z - z₀)) =
          a • (x i - (z₀ + t₁ • (z - z₀))) + b • (x i - (z₀ + t₂ • (z - z₀))) := by
        calc x i - (z₀ + (a * t₁ + b * t₂) • (z - z₀))
            = (1 : ℝ) • (x i - z₀) - (a * t₁ + b * t₂) • (z - z₀) := by module
          _ = (a + b) • (x i - z₀) - (a * t₁ + b * t₂) • (z - z₀) := by rw [hab]
          _ = a • (x i - (z₀ + t₁ • (z - z₀))) + b • (x i - (z₀ + t₂ • (z - z₀))) := by module
      rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, hlin]
      exact hconv_i.2 (mem_univ _) (mem_univ _) ha hb hab
    have hconv : ConvexOn ℝ univ φ := by
      have hsum_conv : ∀ s : Finset (Fin N),
          ConvexOn ℝ univ (fun t : ℝ ↦ ∑ i ∈ s, ‖x i - (z₀ + t • (z - z₀))‖ ^ p) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          simpa using (convexOn_const (0 : ℝ) convex_univ)
        | @insert a s ha ih =>
          have heq : (fun t : ℝ ↦ ∑ i ∈ insert a s, ‖x i - (z₀ + t • (z - z₀))‖ ^ p) =
              (fun t : ℝ ↦ ‖x a - (z₀ + t • (z - z₀))‖ ^ p +
                ∑ i ∈ s, ‖x i - (z₀ + t • (z - z₀))‖ ^ p) := by
            ext t
            exact Finset.sum_insert ha
          rw [heq]
          exact (hconv_term a).add ih
      exact hsum_conv Finset.univ
    have hline : HasDerivAt (fun t : ℝ ↦ z₀ + t • (z - z₀)) (z - z₀) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (z - z₀)).const_add z₀
    have hderiv0 : HasDerivAt φ 0 0 := by
      have hz0 : z₀ + (0 : ℝ) • (z - z₀) = z₀ := by simp
      have hgrad0 : HasFDerivAt (fun w : E ↦ ∑ i : Fin N, ‖x i - w‖ ^ p)
          (InnerProductSpace.toDual ℝ E
            (-∑ i : Fin N, gradient (fun u : E ↦ ‖u‖ ^ p) (x i - z₀)))
          (z₀ + (0 : ℝ) • (z - z₀)) := hz0.symm ▸ (hasGradientAt_iff_hasFDerivAt.1 hgrad)
      have hc := hgrad0.comp_hasDerivAt (0 : ℝ) hline
      simp only [Function.comp_def, hsum, neg_zero, map_zero, zero_apply] at hc
      exact hc
    have h01 := le_of_convexOn_hasDerivAt_zero hconv hderiv0 1
    simpa [φ] using h01

/-- When `∑_{i=1}^N ∇ c_p(x_i) = 0` and `1 < p`, `z̄ = 0` attains the infimum in `infConvCost`,
so `infConvCost p x = ∑_{i=1}^N ‖x_i‖ₑ^p` (Section 3, Equation `(10)`). -/
theorem infConvCost_eq_sum_of_sum_gradient_eq_zero {N : ℕ} {p : ℝ} (hp : 1 < p)
    {x : Fin N → E} (hsum : ∑ i : Fin N, gradient (fun u : E ↦ ‖u‖ ^ p) (x i) = 0) :
    infConvCost p x = ∑ i : Fin N, ‖x i‖ₑ ^ p := by
  have hsum0 : ∑ i : Fin N, gradient (fun u : E ↦ ‖u‖ ^ p) (x i - 0) = 0 := by
    simpa using hsum
  have hmin : IsMinOn (fun z : E ↦ ∑ i : Fin N, ‖x i - z‖ ^ p) univ 0 :=
    (isMinOn_sum_norm_rpow_iff_sum_gradient_eq_zero hp x 0).2 hsum0
  have hreal : infConvCostReal p x = ∑ i : Fin N, ‖x i‖ ^ p := by
    rw [infConvCostReal_def]
    refine le_antisymm ?_ (le_ciInf fun z ↦ by simpa using hmin (mem_univ z))
    simpa using ciInf_le (infConvCostReal_bddBelow p x) (0 : E)
  rw [infConvCost_eq_ofReal_infConvCostReal (zero_lt_one.trans hp), hreal,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (zero_lt_one.trans hp).le]

end StrictConvexityAndOptimality

section TranslationInvariance

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-- Any pushforward `ν.map (fun y _ ↦ y)` is almost surely supported on the diagonal
`{ξ : Fin N → E | ∀ i j, ξ i = ξ j}`. -/
lemma ae_diagonal_map_diagonal {N : ℕ} (ν : Measure E) :
    ∀ᵐ ξ ∂(ν.map fun y (_ : Fin N) ↦ y), ∀ i j : Fin N, ξ i = ξ j := by
  let diag : Set (Fin N → E) := {ξ | ∀ i j, ξ i = ξ j}
  have hdiag_closed : IsClosed diag := by
    have heq : diag = ⋂ i : Fin N, ⋂ j : Fin N, {ξ : Fin N → E | ξ i = ξ j} := by
      ext ξ
      simp [diag]
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_eq (continuous_apply i) (continuous_apply j)
  have hmap_meas : Measurable (fun y : E ↦ fun _ : Fin N ↦ y) :=
    Measurable.of_eval fun _ ↦ measurable_id
  rw [ae_iff]
  change (ν.map fun y (_ : Fin N) ↦ y) diagᶜ = 0
  rw [Measure.map_apply hmap_meas hdiag_closed.measurableSet.compl]
  have hempty : ((fun y : E ↦ fun _ : Fin N ↦ y) ⁻¹' diagᶜ) = ∅ := by
    ext y
    simp [diag]
  simp [hempty]

/-- **Diagonal `ω`-translation invariance of the infimal convolution cost** (Section 3,
illustrating Pass–Shenfeld Example 1.4): for `ω = (y ↦ (y, ..., y))_# ν̄`,
`infConvCost p (x - ξ) = infConvCost p x` holds for `ω`-almost every `ξ`. -/
theorem isTranslationInvariantCost_infConvCost_diagonal {N : ℕ} (p : ℝ) (ν : Measure E) :
    IsTranslationInvariantCost (infConvCost p) (ν.map fun y (_ : Fin N) ↦ y) := by
  rw [isTranslationInvariantCost_iff]
  intro x
  filter_upwards [ae_diagonal_map_diagonal (N := N) ν] with ξ hξ
  cases N with
  | zero =>
    have hsub : x - ξ = x := Subsingleton.elim _ _
    rw [hsub]
  | succ n =>
    have hξ0 : x - ξ = fun i ↦ x i - ξ 0 := by
      ext i
      simp [Pi.sub_apply, hξ i 0]
    rw [hξ0]
    exact infConvCost_sub_const p x (ξ 0)

end TranslationInvariance

section InfConvCostProperties

section NormedGroup

variable {E : Type*} [NormedAddCommGroup E]

lemma infConvCostReal_le_sum {N : ℕ} (q : ℝ) (x : Fin N → E) (z : E) :
    infConvCostReal q x ≤ ∑ i : Fin N, ‖x i - z‖ ^ q := by
  rw [infConvCostReal_def]
  exact ciInf_le (infConvCostReal_bddBelow q x) z

lemma le_infConvCostReal {N : ℕ} {q : ℝ} {x : Fin N → E} {a : ℝ}
    (h : ∀ z : E, a ≤ ∑ i : Fin N, ‖x i - z‖ ^ q) :
    a ≤ infConvCostReal q x := by
  rw [infConvCostReal_def]
  exact le_ciInf h

lemma infConvCostReal_zero {N : ℕ} {q : ℝ} (hq : q ≠ 0) :
    infConvCostReal q (0 : Fin N → E) = 0 := by
  refine le_antisymm ?_ (infConvCostReal_nonneg q 0)
  simpa [Real.zero_rpow hq] using infConvCostReal_le_sum q (0 : Fin N → E) 0

lemma infConvCostReal_neg {N : ℕ} (q : ℝ) (x : Fin N → E) :
    infConvCostReal q (-x) = infConvCostReal q x := by
  simp only [infConvCostReal_def]
  have hfn : (fun z : E ↦ ∑ i : Fin N, ‖(-x) i - z‖ ^ q) =
      fun z : E ↦ ∑ i : Fin N, ‖x i - (-z)‖ ^ q := by
    ext z
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heq : (-x) i - z = -(x i - (-z)) := by
      simp only [Pi.neg_apply]
      abel
    rw [heq, norm_neg]
  rw [hfn]
  exact (Equiv.neg E).iInf_comp (g := fun z : E ↦ ∑ i : Fin N, ‖x i - z‖ ^ q)

end NormedGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Convexity of the real-valued infimal convolution cost `infConvCostReal q` for all `1 ≤ q`
on a general real normed space. -/
theorem convexOn_infConvCostReal {N : ℕ} {q : ℝ} (hq : 1 ≤ q) :
    ConvexOn ℝ univ (fun x : Fin N → E ↦ infConvCostReal q x) := by
  refine convexOn_iff_forall_pos.2 ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hconv : ConvexOn ℝ univ (fun u : E ↦ ‖u‖ ^ q) := TauCeti.convexOn_norm_rpow hq
  set F : (Fin N → E) → E → ℝ := fun u z ↦ ∑ i : Fin N, ‖u i - z‖ ^ q
  have hF_le (z₁ z₂ : E) :
      infConvCostReal q (a • x + b • y) ≤ a * F x z₁ + b * F y z₂ := by
    calc infConvCostReal q (a • x + b • y)
        ≤ F (a • x + b • y) (a • z₁ + b • z₂) :=
          infConvCostReal_le_sum q (a • x + b • y) (a • z₁ + b • z₂)
      _ ≤ ∑ i : Fin N, (a * ‖x i - z₁‖ ^ q + b * ‖y i - z₂‖ ^ q) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hlin : (a • x + b • y) i - (a • z₁ + b • z₂) =
              a • (x i - z₁) + b • (y i - z₂) := by
            simp only [Pi.add_apply, Pi.smul_apply, smul_sub]
            abel
          rw [hlin]
          simpa only [smul_eq_mul] using
            hconv.2 (mem_univ (x i - z₁)) (mem_univ (y i - z₂)) ha.le hb.le hab
      _ = a * F x z₁ + b * F y z₂ := by
          simp only [F, Finset.sum_add_distrib, Finset.mul_sum]
  have h1 (z₁ : E) :
      (infConvCostReal q (a • x + b • y) - a * F x z₁) / b ≤ infConvCostReal q y := by
    refine le_infConvCostReal fun z₂ ↦ ?_
    rw [div_le_iff₀ hb]
    linarith [hF_le z₁ z₂]
  have h2 :
      (infConvCostReal q (a • x + b • y) - b * infConvCostReal q y) / a ≤ infConvCostReal q x := by
    refine le_infConvCostReal fun z₁ ↦ ?_
    rw [div_le_iff₀ ha]
    have hz₁ := (div_le_iff₀ hb).1 (h1 z₁)
    linarith
  have h3 := (div_le_iff₀ ha).1 h2
  simp only [smul_eq_mul]
  linarith

/-- Continuity of the real-valued infimal convolution cost `infConvCostReal q` for all `1 ≤ q`
on a general real normed space. -/
theorem continuous_infConvCostReal {N : ℕ} {q : ℝ} (hq : 1 ≤ q) :
    Continuous (fun x : Fin N → E ↦ infConvCostReal q x) := by
  have hconv := convexOn_infConvCostReal (E := E) (N := N) hq
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hbdd : (𝓝 (0 : Fin N → E)).IsBoundedUnder (· ≤ ·) (infConvCostReal q) := by
    refine ⟨(N : ℝ), eventually_nhds_iff.2 ⟨Metric.ball 0 1, ?_, Metric.isOpen_ball,
      Metric.mem_ball_self zero_lt_one⟩⟩
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    calc infConvCostReal q x
        ≤ ∑ i : Fin N, ‖x i - 0‖ ^ q := infConvCostReal_le_sum q x 0
      _ ≤ ∑ _i : Fin N, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [sub_zero]
          exact Real.rpow_le_one (norm_nonneg _) ((norm_le_pi_norm x i).trans hx.le) hq0
      _ = (N : ℝ) := by simp
  rw [← continuousOn_univ]
  refine ((hconv.continuousOn_tfae isOpen_univ ⟨0, mem_univ 0⟩).out 2 4).2 ?_
  exact ⟨0, mem_univ 0, hbdd⟩

/-- Coercivity of the coordinate power sum against `infConvCostReal q` on the sum-zero hyperplane
for `N > 0` and `1 ≤ q`. -/
theorem sum_norm_rpow_le_infConvCostReal_of_sum_eq_zero {N : ℕ} (hN : 0 < N) {q : ℝ} (hq : 1 ≤ q)
    {y : Fin N → E} (hy : ∑ i : Fin N, y i = 0) :
    ∑ i : Fin N, ‖y i‖ ^ q ≤ (2 : ℝ) ^ (q + 1) * infConvCostReal q y := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hconv : ConvexOn ℝ univ (fun u : E ↦ ‖u‖ ^ q) := TauCeti.convexOn_norm_rpow hq
  have hz_bound (z : E) : (N : ℝ) * ‖z‖ ^ q ≤ ∑ i : Fin N, ‖y i - z‖ ^ q := by
    let w : Fin N → ℝ := fun _ ↦ (N : ℝ)⁻¹
    have hw_nonneg : ∀ i ∈ Finset.univ, 0 ≤ w i := fun _ _ ↦ by positivity
    have hw_sum : ∑ i ∈ Finset.univ, w i = 1 := by
      simp [w, mul_inv_cancel₀ hNpos.ne']
    have hj := hconv.map_sum_le hw_nonneg hw_sum (p := fun i ↦ z - y i) fun _ _ ↦ mem_univ _
    have hcenter : ∑ i : Fin N, w i • (z - y i) = z := by
      simp only [w, smul_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ← Finset.smul_sum, hy, smul_zero, sub_zero]
      rw [← Nat.cast_smul_eq_nsmul ℝ N, smul_smul, mul_inv_cancel₀ hNpos.ne', one_smul]
    rw [hcenter] at hj
    simp only [w, smul_eq_mul, ← Finset.mul_sum] at hj
    have hrev : ∑ i : Fin N, ‖z - y i‖ ^ q = ∑ i : Fin N, ‖y i - z‖ ^ q :=
      Finset.sum_congr rfl fun i _ ↦ by rw [norm_sub_rev]
    rw [hrev] at hj
    exact (le_inv_mul_iff₀ hNpos).1 hj
  have hsum_bound (z : E) : ∑ i : Fin N, ‖y i‖ ^ q ≤
    (2 : ℝ) ^ (q + 1) * ∑ i : Fin N, ‖y i - z‖ ^ q := by
    have hterm (i : Fin N) : ‖y i‖ ^ q ≤ (2 : ℝ) ^ q * (‖y i - z‖ ^ q + ‖z‖ ^ q) := by
      have hnorm : ‖y i‖ ≤ 2 * max ‖y i - z‖ ‖z‖ := by
        calc ‖y i‖ = ‖(y i - z) + z‖ := by rw [sub_add_cancel]
          _ ≤ ‖y i - z‖ + ‖z‖ := norm_add_le _ _
          _ ≤ max ‖y i - z‖ ‖z‖ + max ‖y i - z‖ ‖z‖ :=
              add_le_add (le_max_left _ _) (le_max_right _ _)
          _ = 2 * max ‖y i - z‖ ‖z‖ := (two_mul _).symm
      have hmax_nonneg : 0 ≤ max ‖y i - z‖ ‖z‖ := le_max_of_le_left (norm_nonneg _)
      calc ‖y i‖ ^ q
          ≤ (2 * max ‖y i - z‖ ‖z‖) ^ q := Real.rpow_le_rpow (norm_nonneg _) hnorm hq0
        _ = (2 : ℝ) ^ q * (max ‖y i - z‖ ‖z‖) ^ q :=
            Real.mul_rpow (by norm_num) hmax_nonneg
        _ ≤ (2 : ℝ) ^ q * (‖y i - z‖ ^ q + ‖z‖ ^ q) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) q)
            rcases le_total ‖y i - z‖ ‖z‖ with hle | hle
            · rw [max_eq_right hle]
              exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) q)
            · rw [max_eq_left hle]
              exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) q)
    calc ∑ i : Fin N, ‖y i‖ ^ q
        ≤ ∑ i : Fin N, (2 : ℝ) ^ q * (‖y i - z‖ ^ q + ‖z‖ ^ q) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (2 : ℝ) ^ q * ((∑ i : Fin N, ‖y i - z‖ ^ q) + (N : ℝ) * ‖z‖ ^ q) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ q * ((∑ i : Fin N, ‖y i - z‖ ^ q) + ∑ i : Fin N, ‖y i - z‖ ^ q) := by
          gcongr
          exact hz_bound z
      _ = (2 : ℝ) ^ (q + 1) * ∑ i : Fin N, ‖y i - z‖ ^ q := by
          rw [← two_mul, ← mul_assoc, mul_comm ((2 : ℝ) ^ q) 2, Real.rpow_add two_pos,
            Real.rpow_one, mul_comm 2 ((2 : ℝ) ^ q)]
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (q + 1) := Real.rpow_pos_of_pos two_pos _
  have hinf : ((2 : ℝ) ^ (q + 1))⁻¹ * ∑ i : Fin N, ‖y i‖ ^ q ≤ infConvCostReal q y :=
    le_infConvCostReal fun z ↦ by
      rw [inv_mul_le_iff₀ hpow_pos]
      exact hsum_bound z
  exact (inv_mul_le_iff₀ hpow_pos).1 hinf

/-- Coercivity of the product norm `‖y‖ ^ q` against `infConvCostReal q y` on the sum-zero
hyperplane for `N > 0` and `1 ≤ q`. -/
theorem norm_rpow_le_infConvCostReal_of_sum_eq_zero {N : ℕ} (hN : 0 < N) {q : ℝ} (hq : 1 ≤ q)
    {y : Fin N → E} (hy : ∑ i : Fin N, y i = 0) :
    ‖y‖ ^ q ≤ (2 : ℝ) ^ (q + 1) * infConvCostReal q y := by
  have hqpos : 0 < q := zero_lt_one.trans_le hq
  have hS : 0 ≤ ∑ i : Fin N, ‖y i‖ ^ q :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) q
  have hnorm : ‖y‖ ≤ (∑ i : Fin N, ‖y i‖ ^ q) ^ q⁻¹ := by
    rw [pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hS q⁻¹)]
    intro i
    calc ‖y i‖ = (‖y i‖ ^ q) ^ q⁻¹ := (Real.rpow_rpow_inv (norm_nonneg _) hqpos.ne').symm
      _ ≤ (∑ j : Fin N, ‖y j‖ ^ q) ^ q⁻¹ :=
          Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) q)
            (Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) q)
              (Finset.mem_univ i)) (inv_nonneg.2 hqpos.le)
  calc ‖y‖ ^ q
      ≤ ((∑ i : Fin N, ‖y i‖ ^ q) ^ q⁻¹) ^ q :=
        Real.rpow_le_rpow (norm_nonneg _) hnorm hqpos.le
    _ = ∑ i : Fin N, ‖y i‖ ^ q := Real.rpow_inv_rpow hS hqpos.ne'
    _ ≤ (2 : ℝ) ^ (q + 1) * infConvCostReal q y :=
        sum_norm_rpow_le_infConvCostReal_of_sum_eq_zero hN hq hy

end InfConvCostProperties

end Papers.arxiv_2512_12555
