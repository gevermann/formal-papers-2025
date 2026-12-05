module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaja Gruntkowska, Hanmin Li, Aadi Rane,
   Peter Richtárik, "The Ball-Proximal (="Broximal") Point Method: a New Algorithm, Convergence
   Theory, and Applications", arXiv:2502.02002 (arXiv:2502.02002v2),
   https://arxiv.org/abs/2502.02002. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2502_02002/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2502_02002.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.RCLike.Real
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.Subdifferential

/-!
# Appendix J: Bregman Broximal Point Method

Appendix J of `arXiv:2502.02002v2` (`arXiv:2502.02002`) on `EuclideanSpace ℝ (Fin d)` under
standard Lean axioms: Bregman broximal operators, `BregBPM`, smooth convex sublevel normal cones,
subdifferential optimality and multiplier bounds, and $O(1 / K)$ convergence.

## Main declarations

- `bregmanSublevel`, `bregBrox`, `realBregBrox`, `IsBregBPMSeq`, `IsRealBregBPMSeq`.
- `strictConvexOn_bregmanDivergence_left`, `isCompact_bregmanSublevel`, `bregBrox_nonempty`,
  `existsUnique_mem_bregBrox_and_mem_frontier`, `convexNormalCone_sublevel_eq`.
- `not_corollary_j6_subdifferential_at_xk`, `subdifferential_charIndicator_bregmanSublevel_at_next`,
  `exists_nonneg_gradient_eq_smul_gradient_sub`,
  `exists_nonneg_smul_gradient_sub_mem_subdifferential`.
- `bregBPM_suboptimality_le`, `realBregBPM_suboptimality_le`, `bregBPM_norm_sq_suboptimality_le`,
  `asymmetric_exp_bregBPM_witness`.

## Source correspondence

- `main.tex` (`arXiv:2502.02002v2`):
  - `\label{def:bregman}`, `\label{eq:alg:bregmanbppm}`: `bregmanDivergence_eq_sub_inner_gradient`,
    `bregmanDivergence_norm_sq`, `bregmanSublevel`, `bregBrox`, `realBregBrox`, `IsBregBPMSeq`,
    `IsRealBregBPMSeq`.
  - `\label{lemma:strict-convexity-breg}`: `strictConvexOn_bregmanDivergence_left`,
    `strictConvexOn_bregmanDivergence_left_of_contDiff`, `isCompact_bregmanSublevel`,
    `bregBrox_nonempty`.
  - `\label{lemma:breg-singleton}`: `interior_bregmanSublevel_eq`, `frontier_bregmanSublevel_eq`,
    `not_bregBrox_subset_minimizers_iff`, `existsUnique_mem_bregBrox_and_mem_frontier`,
    `bregmanDivergence_eq_sq_of_mem_bregBrox`, `existsUnique_mem_realBregBrox_and_mem_frontier`.
  - `\label{lemma:normal-cone-convex}`: `convexNormalCone_sublevel_eq`,
    `convexNormalCone_sublevel_eq_of_sInf_lt`.
  - `\label{cor:gradient-k+1}`, `\label{eq:upperbound-c-1}`:
    `not_corollary_j6_subdifferential_at_xk`,
    `subdifferential_charIndicator_bregmanSublevel_at_next`,
    `exists_nonneg_gradient_eq_smul_gradient_sub`,
    `exists_nonneg_gradient_eq_smul_gradient_sub_of_isRealBregBPMSeq`,
    `exists_nonneg_smul_gradient_sub_mem_subdifferential`.
  - `\label{thm:bregbppm}`: `bregBPM_suboptimality_le`, `realBregBPM_suboptimality_le`,
    `bregBPM_norm_sq_suboptimality_le`, `asymmetric_exp_bregBPM_witness`.

## Formalization Notes

- **Corollary J.6 (`arXiv:2502.02002v2`, `main.tex:2324–2335` and `2359`)**: Lines `2328` and `2359`
  evaluate `∂ δ_{ℋ_k}` at `x_k` instead of `x_{k+1}`. For `t > 0`, `x_k ∈ interior ℋ_k` so
  `∂ δ_{ℋ_k}(x_k) = {0}`, whereas `∇h(x_{k+1}) - ∇h(x_k) ≠ 0` when `x_{k+1} ≠ x_k`
  (`not_corollary_j6_subdifferential_at_xk`). Evaluating at `x_{k+1} ∉ 𝒳_f` yields
  `∂ δ_{ℋ_k}(x_{k+1}) = {λ (∇h(x_{k+1}) - ∇h(x_k)) : λ ≥ 0}`
  (`subdifferential_charIndicator_bregmanSublevel_at_next`), while
  `∇f(x_{k+1}) = c (∇h(x_k) - ∇h(x_{k+1}))` (`c ≥ 0`) holds unconditionally for `t > 0`
  (`exists_nonneg_gradient_eq_smul_gradient_sub`), and Remark J.7 (`main.tex:2339`) gives
  `c (∇h(x_k) - ∇h(x_{k+1})) ∈ ∂f(x_{k+1})` (`exists_nonneg_smul_gradient_sub_mem_subdifferential`).
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2502_02002

open Filter Metric Set TauCeti Topology VariationalAnalysis
open scoped Pointwise RealInnerProductSpace
local notation "ℝ^[" d "]" => EuclideanSpace ℝ (Fin d)
variable {d : ℕ}

/-! ### Bregman divergence gradient formula, Bregman broximal operator, and `BregBPM` -/

/-- When `h : ℝ^d → ℝ` is differentiable at `y`, `D_h(x, y) = h x - h y - ⟪∇h(y), x - y⟫`. -/
theorem bregmanDivergence_eq_sub_inner_gradient {h : ℝ^[d] → ℝ} {y : ℝ^[d]}
    (hy : DifferentiableAt ℝ h y) (x : ℝ^[d]) :
    bregmanDivergence h x y = h x - h y - ⟪gradient h y, x - y⟫ := by
  rw [bregmanDivergence_def, hy.hasGradientAt.hasFDerivAt.fderiv]; simp
/-- For the squared Euclidean norm `h(z) = ‖z‖ ^ 2`, `D_h(x, y) = ‖x - y‖ ^ 2`. -/
theorem bregmanDivergence_norm_sq (x y : ℝ^[d]) :
    bregmanDivergence (fun z : ℝ^[d] ↦ ‖z‖ ^ 2) x y = ‖x - y‖ ^ 2 := by
  have h2 : (fun z : ℝ^[d] ↦ ‖z‖ ^ 2) = fun z ↦ 2 * ((1 / 2 : ℝ) * ‖z‖ ^ 2) := by ext z; ring
  rw [h2, bregmanDivergence_const_mul, bregmanDivergence_half_norm_sq]; ring
/-- The Bregman sublevel constraint region `ℋ = {z ∈ ℝ^d | D_h(z, x) ≤ t ^ 2}` centered at `x`. -/
def bregmanSublevel (h : ℝ^[d] → ℝ) (t : ℝ) (x : ℝ^[d]) : Set ℝ^[d] :=
  {z | bregmanDivergence h z x ≤ t ^ 2}
theorem bregmanSublevel_def (h : ℝ^[d] → ℝ) (t : ℝ) (x : ℝ^[d]) :
    bregmanSublevel h t x = {z | bregmanDivergence h z x ≤ t ^ 2} := rfl
@[simp, grind =] theorem mem_bregmanSublevel_iff {h : ℝ^[d] → ℝ} {t : ℝ} {x z : ℝ^[d]} :
    z ∈ bregmanSublevel h t x ↔ bregmanDivergence h z x ≤ t ^ 2 := Iff.rfl
/-- The anchor point `x` always belongs to `bregmanSublevel h t x`. -/
theorem self_mem_bregmanSublevel (h : ℝ^[d] → ℝ) (t : ℝ) (x : ℝ^[d]) :
    x ∈ bregmanSublevel h t x := by simp [sq_nonneg t]
/-- The extended-real Bregman broximal operator minimizing `f` over `bregmanSublevel h t x`. -/
def bregBrox (f : ℝ^[d] → EReal) (h : ℝ^[d] → ℝ) (t : ℝ) (x : ℝ^[d]) : Set ℝ^[d] :=
  {z ∈ bregmanSublevel h t x | IsMinOn f (bregmanSublevel h t x) z}
theorem bregBrox_def (f : ℝ^[d] → EReal) (h : ℝ^[d] → ℝ) (t : ℝ) (x : ℝ^[d]) :
    bregBrox f h t x = {z ∈ bregmanSublevel h t x | IsMinOn f (bregmanSublevel h t x) z} := rfl
@[simp, grind =] theorem mem_bregBrox_iff {f : ℝ^[d] → EReal} {h : ℝ^[d] → ℝ} {t : ℝ}
    {x u : ℝ^[d]} :
    u ∈ bregBrox f h t x ↔ u ∈ bregmanSublevel h t x ∧ ∀ z ∈ bregmanSublevel h t x, f u ≤ f z :=
  and_congr_right fun _ ↦ isMinOn_iff
/-- The real-valued Bregman broximal operator minimizing `f` over `bregmanSublevel h t x`. -/
def realBregBrox (f : ℝ^[d] → ℝ) (h : ℝ^[d] → ℝ) (t : ℝ) (x : ℝ^[d]) : Set ℝ^[d] :=
  {z ∈ bregmanSublevel h t x | IsMinOn f (bregmanSublevel h t x) z}
theorem realBregBrox_def (f : ℝ^[d] → ℝ) (h : ℝ^[d] → ℝ) (t : ℝ) (x : ℝ^[d]) :
    realBregBrox f h t x = {z ∈ bregmanSublevel h t x | IsMinOn f (bregmanSublevel h t x) z} := rfl
@[simp, grind =] theorem mem_realBregBrox_iff {f : ℝ^[d] → ℝ} {h : ℝ^[d] → ℝ} {t : ℝ}
    {x u : ℝ^[d]} :
    u ∈ realBregBrox f h t x ↔
      u ∈ bregmanSublevel h t x ∧ ∀ z ∈ bregmanSublevel h t x, f u ≤ f z :=
  and_congr_right fun _ ↦ isMinOn_iff
@[simp, grind =] theorem bregBrox_erealOfReal (f : ℝ^[d] → ℝ) (h : ℝ^[d] → ℝ) (t : ℝ)
    (x : ℝ^[d]) : bregBrox (erealOfReal f) h t x = realBregBrox f h t x := by
  ext u; simp [mem_bregBrox_iff, mem_realBregBrox_iff]
private lemma mem_effDom_of_mem_bregBrox {f : ℝ^[d] → EReal} {h : ℝ^[d] → ℝ} {t : ℝ} {x u : ℝ^[d]}
    (hx : x ∈ effDom f) (hu : u ∈ bregBrox f h t x) : u ∈ effDom f :=
  ne_top_of_le_ne_top hx ((mem_bregBrox_iff.1 hu).2 x (self_mem_bregmanSublevel h t x))
/-- Predicate characterizing a `BregBPM` iterate sequence `x : ℕ → ℝ^d` for `f : ℝ^d → EReal`. -/
def IsBregBPMSeq (f : ℝ^[d] → EReal) (h : ℝ^[d] → ℝ) (t : ℕ → ℝ) (x : ℕ → ℝ^[d]) : Prop :=
  ∀ k : ℕ, x (k + 1) ∈ bregBrox f h (t k) (x k)
theorem isBregBPMSeq_def (f : ℝ^[d] → EReal) (h : ℝ^[d] → ℝ) (t : ℕ → ℝ) (x : ℕ → ℝ^[d]) :
    IsBregBPMSeq f h t x = ∀ k : ℕ, x (k + 1) ∈ bregBrox f h (t k) (x k) := rfl
@[simp, grind =] theorem isBregBPMSeq_iff {f : ℝ^[d] → EReal} {h : ℝ^[d] → ℝ} {t : ℕ → ℝ}
    {x : ℕ → ℝ^[d]} : IsBregBPMSeq f h t x ↔ ∀ k : ℕ, x (k + 1) ∈ bregBrox f h (t k) (x k) :=
  Iff.rfl
/-- Predicate characterizing a `BregBPM` iterate sequence `x : ℕ → ℝ^d` for `f : ℝ^d → ℝ`. -/
def IsRealBregBPMSeq (f : ℝ^[d] → ℝ) (h : ℝ^[d] → ℝ) (t : ℕ → ℝ) (x : ℕ → ℝ^[d]) : Prop :=
  ∀ k : ℕ, x (k + 1) ∈ realBregBrox f h (t k) (x k)
theorem isRealBregBPMSeq_def (f : ℝ^[d] → ℝ) (h : ℝ^[d] → ℝ) (t : ℕ → ℝ) (x : ℕ → ℝ^[d]) :
    IsRealBregBPMSeq f h t x = ∀ k : ℕ, x (k + 1) ∈ realBregBrox f h (t k) (x k) := rfl
@[simp, grind =] theorem isRealBregBPMSeq_iff {f : ℝ^[d] → ℝ} {h : ℝ^[d] → ℝ} {t : ℕ → ℝ}
    {x : ℕ → ℝ^[d]} :
    IsRealBregBPMSeq f h t x ↔ ∀ k : ℕ, x (k + 1) ∈ realBregBrox f h (t k) (x k) := Iff.rfl
@[grind =] theorem isBregBPMSeq_erealOfReal_iff {f : ℝ^[d] → ℝ} {h : ℝ^[d] → ℝ} {t : ℕ → ℝ}
    {x : ℕ → ℝ^[d]} : IsBregBPMSeq (erealOfReal f) h t x ↔ IsRealBregBPMSeq f h t x := by
  simp [isBregBPMSeq_iff, isRealBregBPMSeq_iff]
/-- Domain invariance and objective monotonicity along `IsBregBPMSeq` from `x 0 ∈ effDom f`. -/
theorem mem_effDom_and_antitone_of_isBregBPMSeq {f : ℝ^[d] → EReal} {h : ℝ^[d] → ℝ} {t : ℕ → ℝ}
    {x : ℕ → ℝ^[d]} (hseq : IsBregBPMSeq f h t x) (hx₀ : x 0 ∈ effDom f) :
    (∀ k, x k ∈ effDom f) ∧ Antitone (fun k ↦ f (x k)) := by
  have hanti : Antitone (fun k ↦ f (x k)) := antitone_nat_of_succ_le fun k ↦
    (mem_bregBrox_iff.1 (hseq k)).2 (x k) (self_mem_bregmanSublevel h (t k) (x k))
  exact ⟨fun k ↦ ne_top_of_le_ne_top hx₀ (hanti (Nat.zero_le k)), hanti⟩

/-! ### Strict convexity, differentiability, compactness, and nonemptiness -/

/-- Strict convexity of `x ↦ bregmanDivergence h x y` for differentiable strictly convex `h`. -/
theorem strictConvexOn_bregmanDivergence_left {h : ℝ^[d] → ℝ} {y : ℝ^[d]}
    (hy : DifferentiableAt ℝ h y) (hh : StrictConvexOn ℝ univ h) :
    StrictConvexOn ℝ univ (fun x ↦ bregmanDivergence h x y) := by
  refine ⟨convex_univ, fun x₁ hx₁ x₂ hx₂ hne a b ha hb hab ↦ ?_⟩
  have hstrict := hh.2 hx₁ hx₂ hne ha hb hab
  simp only [bregmanDivergence_eq_sub_inner_gradient hy, smul_eq_mul] at hstrict ⊢
  rw [show a • x₁ + b • x₂ - y = a • (x₁ - y) + b • (x₂ - y) by
    calc a • x₁ + b • x₂ - y = a • x₁ + b • x₂ - (a + b) • y := by rw [hab, one_smul]
      _ = a • (x₁ - y) + b • (x₂ - y) := by module,
    inner_add_right, inner_smul_right, inner_smul_right]
  linarith [show h y = a * h y + b * h y by linear_combination -h y * hab]
/-- Continuously differentiable specialization of `strictConvexOn_bregmanDivergence_left`. -/
theorem strictConvexOn_bregmanDivergence_left_of_contDiff {h : ℝ^[d] → ℝ}
    (hh_diff : ContDiff ℝ 1 h) (hh : StrictConvexOn ℝ univ h) (y : ℝ^[d]) :
    StrictConvexOn ℝ univ (fun x ↦ bregmanDivergence h x y) :=
  strictConvexOn_bregmanDivergence_left (hh_diff.differentiable_one y) hh
/-- Nonnegativity of `bregmanDivergence h z x` for differentiable convex `h`. -/
theorem bregmanDivergence_nonneg {h : ℝ^[d] → ℝ} (hh_diff : Differentiable ℝ h)
    (hh_conv : ConvexOn ℝ univ h) (z x : ℝ^[d]) : 0 ≤ bregmanDivergence h z x :=
  (convexOn_univ_iff_bregmanDivergence_nonneg hh_diff).mp hh_conv z x
/-- Identity of indiscernibles `D_h(z, x) = 0 ↔ z = x` for differentiable strictly convex `h`. -/
theorem bregmanDivergence_eq_zero_iff {h : ℝ^[d] → ℝ} (hh_diff : Differentiable ℝ h)
    (hh : StrictConvexOn ℝ univ h) {z x : ℝ^[d]} : bregmanDivergence h z x = 0 ↔ z = x :=
  ⟨fun h0 ↦ by_contra fun hne ↦
    ((strictConvexOn_univ_iff_bregmanDivergence_pos hh_diff).mp hh z x hne).ne' h0,
    fun hzx ↦ hzx ▸ bregmanDivergence_self h x⟩
private lemma hasGradientAt_bregmanDivergence_left {h : ℝ^[d] → ℝ} (hh_diff : Differentiable ℝ h)
    (z x : ℝ^[d]) :
    HasGradientAt (fun w ↦ bregmanDivergence h w x) (gradient h z - gradient h x) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hz := hasGradientAt_iff_hasFDerivAt.1 (hh_diff z).hasGradientAt
  have hx := hasGradientAt_iff_hasFDerivAt.1 (hh_diff x).hasGradientAt
  let ℓ : ℝ^[d] →L[ℝ] ℝ := InnerProductSpace.toDual ℝ _ (gradient h x)
  rw [show (fun w ↦ bregmanDivergence h w x) = fun w ↦ h w - h x - ℓ (w - x) from
    funext fun w ↦ by rw [bregmanDivergence_def, hx.fderiv], map_sub]
  exact (hz.sub_const (h x)).sub ((funext fun w ↦ (ℓ.map_sub w x).symm) ▸
    ℓ.hasFDerivAt.sub_const (ℓ x))
/-- Differentiability of `z ↦ bregmanDivergence h z x` for differentiable `h`. -/
theorem differentiable_bregmanDivergence_left {h : ℝ^[d] → ℝ} (hh_diff : Differentiable ℝ h)
    (x : ℝ^[d]) : Differentiable ℝ (fun z ↦ bregmanDivergence h z x) :=
  fun z ↦ (hasGradientAt_bregmanDivergence_left hh_diff z x).differentiableAt
/-- Gradient formula `∇_z D_h(z, x) = ∇h(z) - ∇h(x)` for differentiable `h`. -/
theorem gradient_bregmanDivergence_left {h : ℝ^[d] → ℝ} (hh_diff : Differentiable ℝ h)
    (z x : ℝ^[d]) : gradient (fun w ↦ bregmanDivergence h w x) z = gradient h z - gradient h x :=
  (hasGradientAt_bregmanDivergence_left hh_diff z x).gradient
/-- For differentiable strictly convex `h : ℝ^d → ℝ`, `bregmanSublevel h t x` is compact. -/
theorem isCompact_bregmanSublevel {h : ℝ^[d] → ℝ} (hh_diff : Differentiable ℝ h)
    (hh : StrictConvexOn ℝ univ h) (t : ℝ) (x : ℝ^[d]) : IsCompact (bregmanSublevel h t x) := by
  have hcont := (differentiable_bregmanDivergence_left hh_diff x).continuous
  refine isCompact_iff_isClosed_bounded.2 ⟨isClosed_Iic.preimage hcont, ?_⟩
  by_cases hnt : Nontrivial ℝ^[d]
  · let φ : ℝ^[d] → ℝ := fun u ↦ bregmanDivergence h (x + u) x
    obtain ⟨u₀, hu₀_sph, hu₀_min⟩ := (isCompact_sphere (0 : ℝ^[d]) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.2 zero_le_one)
      (show Continuous φ from hcont.comp (continuous_const.add continuous_id)).continuousOn
    have hm_pos : 0 < φ u₀ := (strictConvexOn_univ_iff_bregmanDivergence_pos hh_diff).mp hh
      (x + u₀) x fun heq ↦ by simp [add_eq_left.1 heq] at hu₀_sph
    refine (isBounded_closedBall (x := x) (r := max 1 (t ^ 2 / φ u₀ + 1))).subset fun z hz ↦ ?_
    rw [mem_closedBall, dist_eq_norm]; set u := z - x; by_contra hgt; push Not at hgt
    have hu_gt : 1 < ‖u‖ := (le_max_left 1 (t ^ 2 / φ u₀ + 1)).trans_lt hgt
    have hu_pos : 0 < ‖u‖ := zero_lt_one.trans hu_gt
    have hw_sph : ‖u‖⁻¹ • u ∈ sphere (0 : ℝ^[d]) 1 := by
      rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_pos.2 hu_pos).le,
        inv_mul_cancel₀ hu_pos.ne']
    have hcs := (strictConvexOn_bregmanDivergence_left (hh_diff x) hh).convexOn.2 (mem_univ x)
      (mem_univ z) (sub_nonneg.2 (inv_lt_one_of_one_lt₀ hu_gt).le) (inv_pos.2 hu_pos).le
      (sub_add_cancel 1 ‖u‖⁻¹)
    dsimp only at hcs; rw [← show x + ‖u‖⁻¹ • u = (1 - ‖u‖⁻¹) • x + ‖u‖⁻¹ • z by
      dsimp [u]; rw [smul_sub]; module, bregmanDivergence_self] at hcs
    simp only [smul_eq_mul, mul_zero, zero_add] at hcs
    have h3 := (mul_le_mul_of_nonneg_left ((isMinOn_iff.1 hu₀_min _ hw_sph).trans hcs)
      hu_pos.le).trans_eq (mul_inv_cancel_left₀ hu_pos.ne' _)
    linarith [show bregmanDivergence h z x ≤ t ^ 2 from hz, le_max_right 1 (t ^ 2 / φ u₀ + 1),
      (le_div_iff₀ hm_pos).2 (h3.trans hz)]
  · have : Subsingleton ℝ^[d] := not_nontrivial_iff_subsingleton.1 hnt
    exact isBounded_iff.2 ⟨0, fun a _ b _ ↦ by rw [Subsingleton.elim a b, dist_self]⟩
/-- Nonemptiness of `bregBrox f h t x` for lower semicontinuous `f` and strictly convex `h`. -/
theorem bregBrox_nonempty {f : ℝ^[d] → EReal} (hlsc : LowerSemicontinuous f) {h : ℝ^[d] → ℝ}
    (hh_diff : Differentiable ℝ h) (hh : StrictConvexOn ℝ univ h) (t : ℝ) (x : ℝ^[d]) :
    (bregBrox f h t x).Nonempty :=
  (hlsc.lowerSemicontinuousOn _).exists_isMinOn ⟨x, self_mem_bregmanSublevel h t x⟩
    (isCompact_bregmanSublevel hh_diff hh t x)
/-- Real-valued specialization of `bregBrox_nonempty`. -/
theorem realBregBrox_nonempty {f : ℝ^[d] → ℝ} (hlsc : LowerSemicontinuous f) {h : ℝ^[d] → ℝ}
    (hh_diff : Differentiable ℝ h) (hh : StrictConvexOn ℝ univ h) (t : ℝ) (x : ℝ^[d]) :
    (realBregBrox f h t x).Nonempty :=
  bregBrox_erealOfReal f h t x ▸
    bregBrox_nonempty (lowerSemicontinuous_erealOfReal hlsc) hh_diff hh t x

/-! ### Smooth convex sublevel geometry, boundary singleton property, and normal cone -/

private lemma exists_Ioo_add_smul_mem_of_isOpen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U) (v : E) :
    ∃ θ ∈ Ioo (0 : ℝ) 1, x + θ • v ∈ U := by
  have hcont : Continuous (fun θ : ℝ ↦ x + θ • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hevU : ∀ᶠ θ : ℝ in 𝓝[>] 0, x + θ • v ∈ U :=
    ((hcont.tendsto' 0 x (by simp)).mono_left nhdsWithin_le_nhds).eventually (hU.mem_nhds hx)
  obtain ⟨θ, ⟨hθU, hθ1⟩, hθ0⟩ := ((hevU.and (mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds zero_lt_one))).and self_mem_nhdsWithin).exists
  exact ⟨θ, ⟨hθ0, hθ1⟩, hθU⟩
private lemma convex_tangent_inner_le {φ : ℝ^[d] → ℝ} (hφ_diff : Differentiable ℝ φ)
    (hφ_conv : ConvexOn ℝ univ φ) (x z : ℝ^[d]) : φ x + ⟪gradient φ x, z - x⟫ ≤ φ z := by
  have htan := (convexOn_iff_tangent_le_of_hasFDerivWithinAt convex_univ
    (fun w _ ↦ (hφ_diff w).hasFDerivAt.hasFDerivWithinAt)).1 hφ_conv z (mem_univ z) x (mem_univ x)
  rwa [(hφ_diff x).hasGradientAt.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply] at htan
private lemma gradient_ne_zero_of_level_of_exists_lt {φ : ℝ^[d] → ℝ} (hφ_diff : Differentiable ℝ φ)
    (hφ_conv : ConvexOn ℝ univ φ) {c : ℝ} (hslater : ∃ x₀, φ x₀ < c) {x : ℝ^[d]} (hx : φ x = c) :
    gradient φ x ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ := hslater; intro hg0
  have hle := convex_tangent_inner_le hφ_diff hφ_conv x x₀
  rw [hg0, inner_zero_left, add_zero, hx] at hle; linarith
private lemma interior_sublevel_eq {φ : ℝ^[d] → ℝ} (hφ_diff : Differentiable ℝ φ)
    (hφ_conv : ConvexOn ℝ univ φ) {c : ℝ} (hslater : ∃ x₀, φ x₀ < c) :
    interior {z | φ z ≤ c} = {z | φ z < c} := by
  refine Subset.antisymm (fun z hz ↦ show φ z < c from
    lt_of_le_of_ne (interior_subset hz : φ z ≤ c) fun hzc ↦ ?_)
    (interior_maximal (fun _ (hlt : φ _ < c) ↦ hlt.le) (isOpen_Iio.preimage hφ_diff.continuous))
  have hg_ne := gradient_ne_zero_of_level_of_exists_lt hφ_diff hφ_conv hslater hzc
  obtain ⟨θ, ⟨hθ0, _⟩, hmem⟩ := exists_Ioo_add_smul_mem_of_isOpen isOpen_interior hz (gradient φ z)
  have htan := convex_tangent_inner_le hφ_diff hφ_conv z (z + θ • gradient φ z)
  rw [add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq, hzc] at htan
  linarith [show φ (z + θ • gradient φ z) ≤ c from interior_subset hmem,
    mul_pos hθ0 (sq_pos_of_pos (norm_pos_iff.2 hg_ne))]
private lemma frontier_sublevel_eq {φ : ℝ^[d] → ℝ} (hφ_diff : Differentiable ℝ φ)
    (hφ_conv : ConvexOn ℝ univ φ) {c : ℝ} (hslater : ∃ x₀, φ x₀ < c) :
    frontier {z | φ z ≤ c} = {z | φ z = c} := by
  have hcl : IsClosed {z | φ z ≤ c} := isClosed_Iic.preimage hφ_diff.continuous
  rw [frontier, hcl.closure_eq, interior_sublevel_eq hφ_diff hφ_conv hslater]
  ext z; simp only [Set.mem_sdiff, mem_ofPred, not_lt]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩
/-- Strict-sublevel characterization of `interior (bregmanSublevel h t x)` for `t > 0`. -/
theorem interior_bregmanSublevel_eq {h : ℝ^[d] → ℝ} (hh_diff : Differentiable ℝ h)
    (hh : StrictConvexOn ℝ univ h) {t : ℝ} (ht : 0 < t) (x : ℝ^[d]) :
    interior (bregmanSublevel h t x) = {z | bregmanDivergence h z x < t ^ 2} :=
  interior_sublevel_eq (differentiable_bregmanDivergence_left hh_diff x)
    (strictConvexOn_bregmanDivergence_left (hh_diff x) hh).convexOn ⟨x, by simp [sq_pos_of_pos ht]⟩
/-- Level-set characterization of `frontier (bregmanSublevel h t x)` for `t > 0`. -/
theorem frontier_bregmanSublevel_eq {h : ℝ^[d] → ℝ} (hh_diff : Differentiable ℝ h)
    (hh : StrictConvexOn ℝ univ h) {t : ℝ} (ht : 0 < t) (x : ℝ^[d]) :
    frontier (bregmanSublevel h t x) = {z | bregmanDivergence h z x = t ^ 2} :=
  frontier_sublevel_eq (differentiable_bregmanDivergence_left hh_diff x)
    (strictConvexOn_bregmanDivergence_left (hh_diff x) hh).convexOn ⟨x, by simp [sq_pos_of_pos ht]⟩
/-- Equivalence of `¬ (bregBrox f h t x ⊆ minimizers f)` and disjointness from `minimizers f`. -/
theorem not_bregBrox_subset_minimizers_iff {f : ℝ^[d] → EReal} (hlsc : LowerSemicontinuous f)
    {h : ℝ^[d] → ℝ} (hh_diff : Differentiable ℝ h) (hh : StrictConvexOn ℝ univ h) (t : ℝ)
    (x : ℝ^[d]) :
    ¬ (bregBrox f h t x ⊆ minimizers f) ↔ bregmanSublevel h t x ∩ minimizers f = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  refine ⟨fun hnot z ⟨hz_sub, hz_min⟩ ↦ hnot fun u hu ↦ mem_minimizers_iff.2 fun y ↦
    ((mem_bregBrox_iff.1 hu).2 z hz_sub).trans (mem_minimizers_iff.1 hz_min y), fun hdisj hsub ↦ ?_⟩
  obtain ⟨u, hu⟩ := bregBrox_nonempty hlsc hh_diff hh t x; exact hdisj u ⟨hu.1, hsub hu⟩
/-- Single-valuedness and boundary attainment of `bregBrox` away from `minimizers f`. -/
theorem existsUnique_mem_bregBrox_and_mem_frontier {f : ℝ^[d] → EReal}
    (hf_prop : IsProperPotential f) (hf_lsc : LowerSemicontinuous f)
    (hf_conv : Convex ℝ {p : ℝ^[d] × ℝ | f p.1 ≤ p.2}) {h : ℝ^[d] → ℝ}
    (hh_diff : Differentiable ℝ h) (hh : StrictConvexOn ℝ univ h) {t : ℝ} (ht : 0 < t)
    {x : ℝ^[d]} (hx : x ∈ effDom f) (hnot : ¬ (bregBrox f h t x ⊆ minimizers f)) :
    (∃! u, u ∈ bregBrox f h t x) ∧
      ∀ u ∈ bregBrox f h t x, u ∈ frontier (bregmanSublevel h t x) := by
  have hdisj := eq_empty_iff_forall_notMem.1
    ((not_bregBrox_subset_minimizers_iff hf_lsc hh_diff hh t x).1 hnot)
  obtain ⟨u₀, hu₀⟩ := bregBrox_nonempty hf_lsc hh_diff hh t x
  have hfront : ∀ u ∈ bregBrox f h t x, u ∈ frontier (bregmanSublevel h t x) := fun u hu ↦ by
    have hu_not_min : u ∉ minimizers f := fun hm ↦ hdisj u ⟨hu.1, hm⟩
    rw [mem_minimizers_iff] at hu_not_min; push Not at hu_not_min; obtain ⟨y, hfy_lt⟩ := hu_not_min
    have hu_top := mem_effDom_of_mem_bregBrox hx hu; have hy_top := ne_top_of_lt hfy_lt
    refine ⟨subset_closure hu.1, fun hu_int ↦ ?_⟩
    obtain ⟨θ, ⟨hθ0, hθ1⟩, hw_int⟩ :=
      exists_Ioo_add_smul_mem_of_isOpen isOpen_interior hu_int (y - u)
    have hconv_w := le_coe_of_convex_epigraph hf_conv hu_top hy_top
      (sub_nonneg.2 hθ1.le) hθ0.le (sub_add_cancel 1 θ)
    have hfy_real : (f y).toReal < (f u).toReal := EReal.coe_lt_coe_iff.1 <| by
      rwa [EReal.coe_toReal hy_top (hf_prop.ne_bot y), EReal.coe_toReal hu_top (hf_prop.ne_bot u)]
    exact not_le_of_gt (hconv_w.trans_lt <| (EReal.coe_lt_coe_iff.2 (by nlinarith)).trans_eq
      (EReal.coe_toReal hu_top (hf_prop.ne_bot u))) ((mem_bregBrox_iff.1 hu).2 _
      ((show u + θ • (y - u) = (1 - θ) • u + θ • y by module) ▸ interior_subset hw_int))
  refine ⟨⟨u₀, hu₀, fun u hu ↦ by_contra fun hne ↦ ?_⟩, hfront⟩
  let m : ℝ^[d] := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • u₀
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hm_int : m ∈ interior (bregmanSublevel h t x) := by
    rw [interior_bregmanSublevel_eq hh_diff hh ht x, mem_ofPred]
    have hsc := (strictConvexOn_bregmanDivergence_left (hh_diff x) hh).2
      (mem_univ u) (mem_univ u₀) hne hhalf hhalf hsum
    simp only [smul_eq_mul] at hsc; dsimp only [m]
    linarith [show bregmanDivergence h u x ≤ t ^ 2 from hu.1,
      show bregmanDivergence h u₀ x ≤ t ^ 2 from hu₀.1]
  have hu_top := mem_effDom_of_mem_bregBrox hx hu
  have hfu_eq : f u = f u₀ :=
    le_antisymm ((mem_bregBrox_iff.1 hu).2 u₀ hu₀.1) ((mem_bregBrox_iff.1 hu₀).2 u hu.1)
  have hcm := le_coe_of_convex_epigraph hf_conv hu_top
    (mem_effDom_of_mem_bregBrox hx hu₀) hhalf.le hhalf.le hsum
  rw [← hfu_eq, show (1 / 2 : ℝ) * (f u).toReal + (1 / 2 : ℝ) * (f u).toReal = (f u).toReal
    by ring, EReal.coe_toReal hu_top (hf_prop.ne_bot u)] at hcm
  exact (hfront m (mem_bregBrox_iff.2 ⟨interior_subset hm_int,
    fun z hz ↦ hcm.trans ((mem_bregBrox_iff.1 hu).2 z hz)⟩)).2 hm_int
/-- Boundary identity `D_h(u, x) = t ^ 2` for `u ∈ bregBrox f h t x` away from `minimizers f`. -/
theorem bregmanDivergence_eq_sq_of_mem_bregBrox {f : ℝ^[d] → EReal}
    (hf_prop : IsProperPotential f) (hf_lsc : LowerSemicontinuous f)
    (hf_conv : Convex ℝ {p : ℝ^[d] × ℝ | f p.1 ≤ p.2}) {h : ℝ^[d] → ℝ}
    (hh_diff : Differentiable ℝ h) (hh : StrictConvexOn ℝ univ h) {t : ℝ} (ht : 0 < t)
    {x u : ℝ^[d]} (hx : x ∈ effDom f) (hnot : ¬ (bregBrox f h t x ⊆ minimizers f))
    (hu : u ∈ bregBrox f h t x) : bregmanDivergence h u x = t ^ 2 := by
  have hmem := (existsUnique_mem_bregBrox_and_mem_frontier hf_prop hf_lsc hf_conv hh_diff hh ht
    hx hnot).2 u hu
  rwa [frontier_bregmanSublevel_eq hh_diff hh ht x] at hmem
/-- Real-valued specialization of `existsUnique_mem_bregBrox_and_mem_frontier`. -/
theorem existsUnique_mem_realBregBrox_and_mem_frontier {f : ℝ^[d] → ℝ}
    (hf_lsc : LowerSemicontinuous f) (hf_conv : ConvexOn ℝ univ f) {h : ℝ^[d] → ℝ}
    (hh_diff : ContDiff ℝ 1 h) (hh : StrictConvexOn ℝ univ h) {t : ℝ} (ht : 0 < t)
    {x : ℝ^[d]} (hnot : ¬ (realBregBrox f h t x ⊆ realMinimizers f)) :
    (∃! u, u ∈ realBregBrox f h t x) ∧
      ∀ u ∈ realBregBrox f h t x, u ∈ frontier (bregmanSublevel h t x) := by
  simpa using existsUnique_mem_bregBrox_and_mem_frontier (isProperPotential_erealOfReal f)
    (lowerSemicontinuous_erealOfReal hf_lsc) (convex_epigraph_erealOfReal_iff.2 hf_conv)
    hh_diff.differentiable_one hh ht (by simp) (by simpa using hnot)
/-- Normal cone of a smooth convex sublevel set `C = {z ∈ ℝ^d | φ z ≤ c}` under `∃ x₀, φ x₀ < c`. -/
theorem convexNormalCone_sublevel_eq {φ : ℝ^[d] → ℝ} (hφ_diff : Differentiable ℝ φ)
    (hφ_conv : ConvexOn ℝ univ φ) {c : ℝ} (hslater : ∃ x₀, φ x₀ < c) {x : ℝ^[d]}
    (hx : x ∈ frontier {z | φ z ≤ c}) :
    convexNormalCone {z | φ z ≤ c} x = {v | ∃ lam : ℝ, 0 ≤ lam ∧ v = lam • gradient φ x} := by
  have hxc : φ x = c := by rwa [frontier_sublevel_eq hφ_diff hφ_conv hslater] at hx
  let g : ℝ^[d] := gradient φ x
  have hg_ne : g ≠ 0 := gradient_ne_zero_of_level_of_exists_lt hφ_diff hφ_conv hslater hxc
  ext v; rw [mem_convexNormalCone_iff]
  constructor
  · rintro ⟨_, hv⟩
    have hdir : ∀ u : ℝ^[d], ⟪g, u⟫ < 0 → ⟪v, u⟫ ≤ 0 := fun u hgu ↦ by
      have hunorm_pos : 0 < ‖u‖ := norm_pos_iff.2 fun hu0 ↦ by simp [hu0] at hgu
      have hray : Tendsto (fun ε : ℝ ↦ x + ε • u) (𝓝[>] 0) (𝓝 x) :=
        ((continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 x
          (by simp)).mono_left nhdsWithin_le_nhds
      obtain ⟨ε, hε_lt, hε_pos⟩ := (((hasGradientAt_iff_tendsto.1 (hφ_diff x).hasGradientAt).comp
        hray).eventually (Iio_mem_nhds (div_pos (neg_pos.2 hgu)
          (by positivity : (0 : ℝ) < 2 * ‖u‖)))).and self_mem_nhdsWithin |>.exists
      simp only [Function.comp_apply, add_sub_cancel_left, inner_smul_right,
        Real.norm_eq_abs] at hε_lt
      rw [norm_smul, Real.norm_of_nonneg hε_pos.le,
        inv_mul_lt_iff₀ (mul_pos hε_pos hunorm_pos)] at hε_lt
      have h2 : ε * ‖u‖ * (-⟪g, u⟫ / (2 * ‖u‖)) = -(ε / 2) * ⟪g, u⟫ := by
        field_simp [hunorm_pos.ne']
      have hvu := hv (x + ε • u) (show φ (x + ε • u) ≤ c by
        linarith [le_abs_self (φ (x + ε • u) - φ x - ε * ⟪g, u⟫), mul_neg_of_pos_of_neg hε_pos hgu])
      rw [add_sub_cancel_left, inner_smul_right] at hvu; exact nonpos_of_mul_nonpos_right hvu hε_pos
    have hgsq_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hg_ne)
    let lam : ℝ := ⟪v, g⟫ / ‖g‖ ^ 2; let w : ℝ^[d] := v - lam • g
    have hgw : ⟪g, w⟫ = 0 := by
      dsimp [w, lam]
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm g v]
      field_simp [hgsq_pos.ne']; ring
    have hvg_nn : 0 ≤ ⟪v, g⟫ := by
      have hneg := hdir (-g) (by rw [inner_neg_right, real_inner_self_eq_norm_sq]; linarith)
      rw [inner_neg_right] at hneg; linarith
    have hw_zero : w = 0 := by_contra fun hw_ne ↦ by
      have hwsq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hw_ne)
      have hvu_le := hdir (-g + ((|⟪v, g⟫| + 1) / ‖w‖ ^ 2) • w) (by
        rw [inner_add_right, inner_neg_right, inner_smul_right, hgw, mul_zero, add_zero,
          real_inner_self_eq_norm_sq]; linarith)
      have hvw : ⟪v, w⟫ = ‖w‖ ^ 2 := by
        conv_lhs => rw [show v = lam • g + w by simp [w]]
        rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hgw]; simp
      rw [inner_add_right, inner_neg_right, inner_smul_right, hvw,
        div_mul_cancel₀ _ hwsq_pos.ne'] at hvu_le
      linarith [le_abs_self ⟪v, g⟫]
    exact ⟨lam, div_nonneg hvg_nn hgsq_pos.le, sub_eq_zero.1 hw_zero⟩
  · rintro ⟨lam, hlam, rfl⟩; refine ⟨hxc.le, fun z hz ↦ ?_⟩
    rw [inner_smul_left]; simp only [RCLike.conj_to_real]
    exact mul_nonpos_of_nonneg_of_nonpos hlam
      (by linarith [show φ z ≤ c from hz, convex_tangent_inner_le hφ_diff hφ_conv x z])
/-- `sInf` formulation of `convexNormalCone_sublevel_eq` under `sInf (range φ) < c`. -/
theorem convexNormalCone_sublevel_eq_of_sInf_lt {φ : ℝ^[d] → ℝ} (hφ_diff : Differentiable ℝ φ)
    (hφ_conv : ConvexOn ℝ univ φ) (hbdd : BddBelow (range φ)) {c : ℝ}
    (hc : sInf (range φ) < c) {x : ℝ^[d]} (hx : x ∈ frontier {z | φ z ≤ c}) :
    convexNormalCone {z | φ z ≤ c} x = {v | ∃ lam : ℝ, 0 ≤ lam ∧ v = lam • gradient φ x} := by
  obtain ⟨_, ⟨x₀, rfl⟩, hx₀⟩ := (csInf_lt_iff hbdd (range_nonempty φ)).1 hc
  exact convexNormalCone_sublevel_eq hφ_diff hφ_conv ⟨x₀, hx₀⟩ hx
/-! ### Indicator subdifferential erratum, repaired normal cone, and multiplier bounds -/
private lemma strictConvexOn_norm_sq : StrictConvexOn ℝ univ (fun z : ℝ^[d] ↦ ‖z‖ ^ 2) := by
  rw [strictConvexOn_univ_iff_bregmanDivergence_pos
    (contDiff_norm_sq ℝ (n := 1)).differentiable_one]
  intro a b hab; rw [bregmanDivergence_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hab))
private lemma intrinsicInterior_effDom_inter_charIndicator_nonempty
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → EReal} (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    {S : Set E} {x : E} (hx_dom : x ∈ {z | f z ≠ ⊤}) (hx_int : x ∈ interior S) :
    (intrinsicInterior ℝ {z | f z ≠ ⊤} ∩
      intrinsicInterior ℝ {z | charIndicator S z ≠ ⊤}).Nonempty := by
  have hdom_conv : Convex ℝ {z | f z ≠ ⊤} := convex_setOf_ne_top hf_conv
  obtain ⟨y₀, hy₀⟩ := Set.Nonempty.intrinsicInterior hdom_conv ⟨x, hx_dom⟩
  obtain ⟨θ, ⟨hθ0, hθ1⟩, hw_int⟩ :=
    exists_Ioo_add_smul_mem_of_isOpen isOpen_interior hx_int (y₀ - x)
  have hw_dom_ri :=
    hdom_conv.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
      hy₀ (subset_intrinsicClosure hx_dom)
      (by rw [openSegment_symm, openSegment_eq_image']; exact ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩)
  rw [show {z : E | charIndicator S z ≠ ⊤} = S from
    Set.ext fun z ↦ by simp [charIndicator_eq_top_iff]]
  exact ⟨x + θ • (y₀ - x), hw_dom_ri, interior_subset_intrinsicInterior hw_int⟩
/-- Smooth 1D counterexample showing that evaluating `∂ δ_{ℋ_k}` at `x_k` instead of `x_{k+1}`
fails on `BregBPM` iterates (`f(z) = z_0^2 / 2`, `h(z) = z_0^2`, `t = 1`, `x_0 = 2`, `x_1 = 1`). -/
theorem not_corollary_j6_subdifferential_at_xk :
    let f : ℝ^[1] → ℝ := fun z ↦ (z 0) ^ 2 / 2
    let h : ℝ^[1] → ℝ := fun z ↦ (z 0) ^ 2
    let x : ℕ → ℝ^[1] := fun
      | 0 => (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ 2)
      | 1 => (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ 1)
      | _ + 2 => 0
    Differentiable ℝ f ∧ ConvexOn ℝ univ f ∧ ContDiff ℝ 1 h ∧ StrictConvexOn ℝ univ h ∧
      x 1 ∈ realBregBrox f h 1 (x 0) ∧ IsRealBregBPMSeq f h (fun _ ↦ 1) x ∧
      subdifferential (innerₗ ℝ^[1]) (charIndicator (bregmanSublevel h 1 (x 0))) (x 0) ≠
        {v | ∃ lam : ℝ, 0 ≤ lam ∧ v = lam • (gradient h (x 1) - gradient h (x 0))} := by
  intro f h x
  have hnorm_eq : ∀ z : ℝ^[1], ‖z‖ ^ 2 = (z 0) ^ 2 := fun z ↦ by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]; simp [Real.norm_eq_abs, sq_abs]
  have hh_eq : h = fun z : ℝ^[1] ↦ ‖z‖ ^ 2 := funext fun z ↦ (hnorm_eq z).symm
  have hf_eq : f = fun z : ℝ^[1] ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 := by ext z; rw [hnorm_eq]; ring
  have hh_cd : ContDiff ℝ 1 h := hh_eq ▸ contDiff_norm_sq ℝ; have hh_d := hh_cd.differentiable_one
  have hh_strict : StrictConvexOn ℝ univ h := hh_eq ▸ strictConvexOn_norm_sq
  have hf_diff : Differentiable ℝ f :=
    hf_eq ▸ (contDiff_norm_sq ℝ (n := 1)).differentiable_one.const_mul (1 / 2)
  have hbreg_apply : ∀ a b : ℝ^[1], bregmanDivergence h a b = (a 0 - b 0) ^ 2 := fun a b ↦ by
    rw [hh_eq, bregmanDivergence_norm_sq, hnorm_eq]; rfl
  have hx0_val : (x 0) 0 = 2 := rfl; have hx1_val : (x 1) 0 = 1 := rfl
  have hf0_min : ∀ z : ℝ^[1], f 0 ≤ f z := fun z ↦ by
    change (0 : ℝ) ^ 2 / 2 ≤ (z 0) ^ 2 / 2; nlinarith [sq_nonneg (z 0)]
  have hx1_brox : x 1 ∈ realBregBrox f h 1 (x 0) := mem_realBregBrox_iff.2
    ⟨by rw [mem_bregmanSublevel_iff, hbreg_apply, hx1_val, hx0_val]; norm_num, fun z hz ↦ by
      rw [mem_bregmanSublevel_iff, hbreg_apply, hx0_val] at hz
      change (x 1 0) ^ 2 / 2 ≤ (z 0) ^ 2 / 2; rw [hx1_val]; nlinarith [sq_abs (z 0 - 2)]⟩
  refine ⟨hf_diff, (convexOn_univ_iff_bregmanDivergence_nonneg hf_diff).2 fun a b ↦ by
      rw [hf_eq, bregmanDivergence_half_norm_sq]; positivity, hh_cd, hh_strict, hx1_brox,
    fun | 0 => hx1_brox
        | 1 => mem_realBregBrox_iff.2 ⟨by
            rw [mem_bregmanSublevel_iff, hbreg_apply, hx1_val]
            change (0 - 1 : ℝ) ^ 2 ≤ 1 ^ 2; norm_num, fun z _ ↦ hf0_min z⟩
        | _ + 2 => mem_realBregBrox_iff.2 ⟨self_mem_bregmanSublevel h 1 0, fun z _ ↦ hf0_min z⟩,
    fun heq ↦ ?_⟩
  let v : ℝ^[1] := gradient h (x 1) - gradient h (x 0)
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have hs := inner_gradient_sub_eq_bregmanDivergence (hh_d (x 1)) (hh_d (x 0)) (x 1) (x 0)
    rw [sub_eq_zero.1 hv0, sub_self, inner_zero_left, bregmanDivergence_self,
      bregmanDivergence_self, hbreg_apply, hbreg_apply, hx1_val, hx0_val] at hs; norm_num at hs
  have hv_rhs : v ∈ {w | ∃ lam : ℝ, 0 ≤ lam ∧ w = lam • v} := ⟨1, zero_le_one, (one_smul ℝ v).symm⟩
  rw [← heq, subdifferential_charIndicator_eq_convexNormalCone, mem_convexNormalCone_iff] at hv_rhs
  have hx0_int : x 0 ∈ interior (bregmanSublevel h 1 (x 0)) := by
    rw [interior_bregmanSublevel_eq hh_d hh_strict zero_lt_one]; simp
  obtain ⟨θ, ⟨hθ0, _⟩, hz_int⟩ := exists_Ioo_add_smul_mem_of_isOpen isOpen_interior hx0_int v
  have hle := hv_rhs.2 (x 0 + θ • v) (interior_subset hz_int)
  rw [add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq] at hle
  linarith [mul_pos hθ0 (sq_pos_of_pos (norm_pos_iff.2 hv_ne))]
/-- Normal-cone identity `∂ δ_{ℋ}(u) = {λ (∇h(u) - ∇h(x)) : λ ≥ 0}` off `realMinimizers f`. -/
theorem subdifferential_charIndicator_bregmanSublevel_at_next {f : ℝ^[d] → ℝ}
    (hf_diff : Differentiable ℝ f) (hf_conv : ConvexOn ℝ univ f) {h : ℝ^[d] → ℝ}
    (hh_diff : ContDiff ℝ 1 h) (hh : StrictConvexOn ℝ univ h) {t : ℝ} (ht : 0 < t)
    {x u : ℝ^[d]} (hu : u ∈ realBregBrox f h t x) (hu_not_min : u ∉ realMinimizers f) :
    subdifferential (innerₗ ℝ^[d]) (charIndicator (bregmanSublevel h t x)) u =
      {v | ∃ lam : ℝ, 0 ≤ lam ∧ v = lam • (gradient h u - gradient h x)} := by
  have hu_front := (existsUnique_mem_realBregBrox_and_mem_frontier
    hf_diff.continuous.lowerSemicontinuous hf_conv hh_diff hh ht
    (fun hsub ↦ hu_not_min (hsub hu))).2 u hu
  have hh_d := hh_diff.differentiable_one
  rw [subdifferential_charIndicator_eq_convexNormalCone, bregmanSublevel_def,
    convexNormalCone_sublevel_eq (differentiable_bregmanDivergence_left hh_d x)
      (strictConvexOn_bregmanDivergence_left (hh_d x) hh).convexOn
      ⟨x, by simp [sq_pos_of_pos ht]⟩ hu_front, gradient_bregmanDivergence_left hh_d u x]
/-- Extended-real optimality and multiplier bounds for `u ∈ bregBrox f h t x` off `minimizers f`. -/
theorem exists_nonneg_smul_gradient_sub_mem_subdifferential {f : ℝ^[d] → EReal}
    (hf_prop : IsProperPotential f) (hf_lsc : LowerSemicontinuous f)
    (hf_conv : Convex ℝ {p : ℝ^[d] × ℝ | f p.1 ≤ p.2}) {h : ℝ^[d] → ℝ}
    (hh_diff : ContDiff ℝ 1 h) (hh : StrictConvexOn ℝ univ h) {t : ℝ} (ht : 0 < t)
    {x u : ℝ^[d]} (hx : x ∈ effDom f) (hu : u ∈ bregBrox f h t x) (hu_not_min : u ∉ minimizers f) :
    ∃ c : ℝ, 0 ≤ c ∧ c • (gradient h x - gradient h u) ∈ subdifferential (innerₗ ℝ^[d]) f u ∧
      c * (bregmanDivergence h x u + bregmanDivergence h u x) ≤ (f x).toReal - (f u).toReal ∧
      c * t ^ 2 ≤ (f x).toReal - (f u).toReal := by
  have hh_d := hh_diff.differentiable_one; have hu_dom := mem_effDom_of_mem_bregBrox hx hu
  have hzero_mem := (isMinOn_iff_zero_mem_subdifferential_add_charIndicator
    (innerₗ ℝ^[d]) hu.1 (fun z _ ↦ hf_prop.ne_bot z) (hf_prop.ne_bot u) hu_dom).1 hu.2
  have hH_prop : IsProperPotential (charIndicator (bregmanSublevel h t x)) :=
    ⟨charIndicator_ne_bot _, x, by simp [self_mem_bregmanSublevel h t x]⟩
  have hH_conv := convex_epigraph_charIndicator_iff.2 (by
    simpa [bregmanSublevel_def] using
      (strictConvexOn_bregmanDivergence_left (hh_d x) hh).convexOn.convex_le (t ^ 2))
  rw [subdifferential_add_eq_of_intrinsicInterior_inter hf_prop hH_prop hf_conv hH_conv
    (intrinsicInterior_effDom_inter_charIndicator_nonempty hf_conv hx
      (by rw [interior_bregmanSublevel_eq hh_d hh ht x]; simp [sq_pos_of_pos ht])) u] at hzero_mem
  obtain ⟨g, hg_f, w, hw_H, hgw_zero⟩ := Set.mem_add.1 hzero_mem
  have hnot_sub : ¬ (bregBrox f h t x ⊆ minimizers f) := fun hsub ↦ hu_not_min (hsub hu)
  have hu_front := (existsUnique_mem_bregBrox_and_mem_frontier hf_prop hf_lsc hf_conv hh_d hh ht
    hx hnot_sub).2 u hu
  rw [subdifferential_charIndicator_eq_convexNormalCone, bregmanSublevel_def,
    convexNormalCone_sublevel_eq (differentiable_bregmanDivergence_left hh_d x)
      (strictConvexOn_bregmanDivergence_left (hh_d x) hh).convexOn
      ⟨x, by simp [sq_pos_of_pos ht]⟩ hu_front, gradient_bregmanDivergence_left hh_d u x] at hw_H
  obtain ⟨c, hc_nonneg, rfl⟩ := hw_H
  have hg_f' : c • (gradient h x - gradient h u) ∈ subdifferential (innerₗ ℝ^[d]) f u := by
    rwa [eq_neg_of_add_eq_zero_left hgw_zero, ← smul_neg, neg_sub] at hg_f
  have hsub_ineq := (mem_subdifferential_iff_forall_toReal_add_le
    (innerₗ ℝ^[d]) hf_prop.ne_bot hu_dom).1 hg_f' x hx
  rw [innerₗ_apply_apply, inner_smul_right, real_inner_comm (gradient h x - gradient h u) (x - u),
    inner_gradient_sub_eq_bregmanDivergence (hh_d x) (hh_d u) x u,
    bregmanDivergence_self, bregmanDivergence_self, sub_zero, sub_zero] at hsub_ineq
  refine ⟨c, hc_nonneg, hg_f', by linarith, ?_⟩
  rw [← bregmanDivergence_eq_sq_of_mem_bregBrox hf_prop hf_lsc hf_conv hh_d hh ht hx hnot_sub hu]
  linarith [mul_add c (bregmanDivergence h x u) (bregmanDivergence h u x),
    mul_nonneg hc_nonneg (bregmanDivergence_nonneg hh_d hh.convexOn x u)]
/-- Unconditional smooth multiplier relation `∇f(u) = c • (∇h(x) - ∇h(u))` (`c ≥ 0`) for `t > 0`. -/
theorem exists_nonneg_gradient_eq_smul_gradient_sub {f : ℝ^[d] → ℝ} (hf_diff : Differentiable ℝ f)
    (hf_conv : ConvexOn ℝ univ f) {h : ℝ^[d] → ℝ} (hh_diff : ContDiff ℝ 1 h)
    (hh : StrictConvexOn ℝ univ h) {t : ℝ} (ht : 0 < t) {x u : ℝ^[d]}
    (hu : u ∈ realBregBrox f h t x) :
    ∃ c : ℝ, 0 ≤ c ∧ gradient f u = c • (gradient h x - gradient h u) := by
  by_cases hu_min : u ∈ realMinimizers f
  · refine ⟨0, le_rfl, ?_⟩; rw [zero_smul]
    exact (InnerProductSpace.toDual ℝ ℝ^[d]).map_eq_zero_iff.1 <|
      (hu_min.isLocalMin univ_mem).hasFDerivAt_eq_zero
        (hasGradientAt_iff_hasFDerivAt.1 (hf_diff u).hasGradientAt)
  · obtain ⟨c, hc_nonneg, hc_sub, -, -⟩ := exists_nonneg_smul_gradient_sub_mem_subdifferential
      (isProperPotential_erealOfReal f)
      (lowerSemicontinuous_erealOfReal hf_diff.continuous.lowerSemicontinuous)
      (convex_epigraph_erealOfReal_iff.2 hf_conv) hh_diff hh ht (by simp)
      (by simpa using hu) (by simpa using hu_min)
    exact ⟨c, hc_nonneg, (hasGradientAt_toReal_of_mem_subdifferential hc_sub
      (Eventually.of_forall fun z ↦ EReal.coe_ne_top (f z)) (hf_diff u)).gradient⟩
/-- Trajectory specialization of `exists_nonneg_gradient_eq_smul_gradient_sub` on `BregBPM`. -/
theorem exists_nonneg_gradient_eq_smul_gradient_sub_of_isRealBregBPMSeq {f : ℝ^[d] → ℝ}
    (hf_diff : Differentiable ℝ f) (hf_conv : ConvexOn ℝ univ f) {h : ℝ^[d] → ℝ}
    (hh_diff : ContDiff ℝ 1 h) (hh : StrictConvexOn ℝ univ h) {t : ℝ} (ht : 0 < t)
    {x : ℕ → ℝ^[d]} (hseq : IsRealBregBPMSeq f h (fun _ ↦ t) x) (k : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ gradient f (x (k + 1)) = c • (gradient h (x k) - gradient h (x (k + 1))) :=
  exists_nonneg_gradient_eq_smul_gradient_sub hf_diff hf_conv hh_diff hh ht (hseq k)

/-! ### $O(1 / K)$ sublinear convergence of `BregBPM` and non-Euclidean witness -/
private lemma sum_range_sub_left (g : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Finset.range K, (g k - g (k + 1)) = g 0 - g K := by
  induction K with | zero => simp | succ n ih => rw [Finset.sum_range_succ, ih]; ring
private lemma bregBPM_suboptimality_le_of_step_scale {f : ℝ^[d] → EReal}
    (hf_prop : IsProperPotential f) {h : ℝ^[d] → ℝ} (hh_d : Differentiable ℝ h)
    (hh_conv : ConvexOn ℝ univ h) {t α : ℝ} (hα : 0 < α) {x : ℕ → ℝ^[d]} (hx₀ : x 0 ∈ effDom f)
    (hseq : IsBregBPMSeq f h (fun _ ↦ t) x) {x_star : ℝ^[d]} (hx_star : x_star ∈ minimizers f)
    {K : ℕ} (hK : 1 ≤ K)
    (hmult : ∀ k < K, x k ∈ effDom f → x (k + 1) ∉ minimizers f →
      ∃ c : ℝ, 0 ≤ c ∧ c * α ≤ (f (x k)).toReal - (f (x (k + 1))).toReal ∧
        c • (gradient h (x k) - gradient h (x (k + 1))) ∈
          subdifferential (innerₗ ℝ^[d]) f (x (k + 1))) :
    (f (x K)).toReal - (f x_star).toReal ≤
      ((f (x 0)).toReal - (f x_star).toReal) * bregmanDivergence h x_star (x 0) /
        ((K : ℝ) * α) := by
  obtain ⟨hdom_all, hanti⟩ := mem_effDom_and_antitone_of_isBregBPMSeq hseq hx₀
  have hx_star_dom := mem_effDom_of_mem_minimizers hf_prop hx_star
  have hstar_le : ∀ k, (f x_star).toReal ≤ (f (x k)).toReal := fun k ↦
    EReal.toReal_le_toReal (mem_minimizers_iff.1 hx_star (x k)) (hf_prop.ne_bot x_star) (hdom_all k)
  have hanti_real : Antitone (fun k ↦ (f (x k)).toReal) := fun m n hmn ↦
    EReal.toReal_le_toReal (hanti hmn) (hf_prop.ne_bot (x n)) (hdom_all m)
  let M : ℝ := ((f (x 0)).toReal - (f x_star).toReal) / α
  have hM : 0 ≤ M := div_nonneg (sub_nonneg.2 (hstar_le 0)) hα.le
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.1 hK))
  by_cases hopt : x K ∈ minimizers f
  · rw [(apply_eq_optVal_of_mem_minimizers hopt).trans
      (apply_eq_optVal_of_mem_minimizers hx_star).symm, sub_self]
    have hb0 := bregmanDivergence_nonneg hh_d hh_conv x_star (x 0)
    have hgap0 : 0 ≤ (f (x 0)).toReal - (f x_star).toReal := sub_nonneg.2 (hstar_le 0); positivity
  · have hstep_bound : ∀ k ∈ Finset.range K, (f (x (k + 1))).toReal - (f x_star).toReal ≤
        M * (bregmanDivergence h x_star (x k) - bregmanDivergence h x_star (x (k + 1))) := by
      intro k hk; have hk_lt := Finset.mem_range.1 hk
      have hk1_not_min : x (k + 1) ∉ minimizers f := fun hm ↦ hopt (mem_minimizers_iff.2 fun z ↦
        (hanti (Nat.succ_le_of_lt hk_lt)).trans (mem_minimizers_iff.1 hm z))
      obtain ⟨c, hc_nn, hc_α, hc_sub⟩ := hmult k hk_lt (hdom_all k) hk1_not_min
      have hc_le_M : c ≤ M := (le_div_iff₀ hα).2
        (by linarith [hanti_real (Nat.zero_le k), hstar_le (k + 1)])
      have hsub_star := (mem_subdifferential_iff_forall_toReal_add_le (innerₗ ℝ^[d])
        hf_prop.ne_bot (hdom_all (k + 1))).1 hc_sub x_star hx_star_dom
      rw [innerₗ_apply_apply, inner_smul_right,
        real_inner_comm (gradient h (x k) - gradient h (x (k + 1))) (x_star - x (k + 1)),
        show ⟪gradient h (x k) - gradient h (x (k + 1)), x_star - x (k + 1)⟫ =
          -⟪gradient h (x k) - gradient h (x (k + 1)), x (k + 1) - x_star⟫ by
          rw [← inner_neg_right, neg_sub],
        inner_gradient_sub_eq_bregmanDivergence (hh_d (x k)) (hh_d (x (k + 1)))
          (x (k + 1)) x_star, bregmanDivergence_self, zero_add] at hsub_star
      have hstep_c : (f (x (k + 1))).toReal - (f x_star).toReal ≤
          c * (bregmanDivergence h x_star (x k) - bregmanDivergence h x_star (x (k + 1))) := by
        linarith [mul_nonneg hc_nn (bregmanDivergence_nonneg hh_d hh_conv (x (k + 1)) (x k))]
      have hgap_pos : 0 < (f (x (k + 1))).toReal - (f x_star).toReal :=
        lt_of_le_of_ne (sub_nonneg.2 (hstar_le (k + 1))) fun h0 ↦ hk1_not_min <|
          mem_minimizers_iff.2 fun z ↦ by
            rw [← EReal.coe_toReal (hdom_all (k + 1)) (hf_prop.ne_bot _), sub_eq_zero.1 h0.symm,
              EReal.coe_toReal hx_star_dom (hf_prop.ne_bot _)]
            exact mem_minimizers_iff.1 hx_star z
      have hprod_pos := hgap_pos.trans_le hstep_c
      have hc_pos : 0 < c := lt_of_le_of_ne hc_nn fun hc0 ↦
        lt_irrefl (0 : ℝ) (by rwa [← hc0, zero_mul] at hprod_pos)
      exact hstep_c.trans (mul_le_mul_of_nonneg_right hc_le_M
        (pos_of_mul_pos_right hprod_pos hc_pos.le).le)
    have hdiv : (f (x K)).toReal - (f x_star).toReal ≤
        M * bregmanDivergence h x_star (x 0) / (K : ℝ) := by
      rw [le_div_iff₀ hK_pos, mul_comm, show (K : ℝ) * ((f (x K)).toReal - (f x_star).toReal) =
        ∑ _k ∈ Finset.range K, ((f (x K)).toReal - (f x_star).toReal) by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]]
      exact (Finset.sum_le_sum fun k hk ↦
        by linarith [hanti_real (Nat.succ_le_of_lt (Finset.mem_range.1 hk))]).trans <|
        (Finset.sum_le_sum hstep_bound).trans <| by
          rw [← Finset.mul_sum, sum_range_sub_left]
          exact mul_le_mul_of_nonneg_left
            (by linarith [bregmanDivergence_nonneg hh_d hh_conv x_star (x K)]) hM
    exact (show M * bregmanDivergence h x_star (x 0) / (K : ℝ) =
      ((f (x 0)).toReal - (f x_star).toReal) * bregmanDivergence h x_star (x 0) / ((K : ℝ) * α)
      by dsimp [M]; ring) ▸ hdiv
/-- Sublinear $O(1 / K)$ convergence of `BregBPM` for proper closed convex `f : ℝ^d → EReal`. -/
theorem bregBPM_suboptimality_le {f : ℝ^[d] → EReal}
    (hf_prop : IsProperPotential f) (hf_lsc : LowerSemicontinuous f)
    (hf_conv : Convex ℝ {p : ℝ^[d] × ℝ | f p.1 ≤ p.2}) {h : ℝ^[d] → ℝ}
    (hh_diff : ContDiff ℝ 1 h) (hh : StrictConvexOn ℝ univ h) {t : ℝ} (ht : 0 < t)
    {x : ℕ → ℝ^[d]} (hx₀ : x 0 ∈ effDom f) (hseq : IsBregBPMSeq f h (fun _ ↦ t) x)
    {x_star : ℝ^[d]} (hx_star : x_star ∈ minimizers f) {K : ℕ} (hK : 1 ≤ K) :
    (f (x K)).toReal - (f x_star).toReal ≤
      ((f (x 0)).toReal - (f x_star).toReal) * bregmanDivergence h x_star (x 0) /
        ((K : ℝ) * t ^ 2) :=
  bregBPM_suboptimality_le_of_step_scale hf_prop hh_diff.differentiable_one hh.convexOn
    (sq_pos_of_pos ht) hx₀ hseq hx_star hK fun k _ hxk hk1_not_min ↦ by
      obtain ⟨c, hc_nn, hc_sub, -, hc_tsq⟩ := exists_nonneg_smul_gradient_sub_mem_subdifferential
        hf_prop hf_lsc hf_conv hh_diff hh ht hxk (hseq k) hk1_not_min
      exact ⟨c, hc_nn, hc_tsq, hc_sub⟩
/-- Real-valued specialization of `bregBPM_suboptimality_le`. -/
theorem realBregBPM_suboptimality_le {f : ℝ^[d] → ℝ} (hf_lsc : LowerSemicontinuous f)
    (hf_conv : ConvexOn ℝ univ f) {h : ℝ^[d] → ℝ} (hh_diff : ContDiff ℝ 1 h)
    (hh : StrictConvexOn ℝ univ h) {t : ℝ} (ht : 0 < t) {x : ℕ → ℝ^[d]}
    (hseq : IsRealBregBPMSeq f h (fun _ ↦ t) x) {x_star : ℝ^[d]}
    (hx_star : x_star ∈ realMinimizers f) {K : ℕ} (hK : 1 ≤ K) :
    f (x K) - f x_star ≤
      (f (x 0) - f x_star) * bregmanDivergence h x_star (x 0) / ((K : ℝ) * t ^ 2) := by
  simpa using bregBPM_suboptimality_le (isProperPotential_erealOfReal f)
    (lowerSemicontinuous_erealOfReal hf_lsc) (convex_epigraph_erealOfReal_iff.2 hf_conv)
    hh_diff hh ht (by simp) (isBregBPMSeq_erealOfReal_iff.2 hseq) (by simpa using hx_star) hK
/-- Squared-norm specialization of `BregBPM` (`h(z) = ‖z‖ ^ 2`) with factor `2` from symmetry. -/
theorem bregBPM_norm_sq_suboptimality_le {f : ℝ^[d] → EReal}
    (hf_prop : IsProperPotential f) (hf_lsc : LowerSemicontinuous f)
    (hf_conv : Convex ℝ {p : ℝ^[d] × ℝ | f p.1 ≤ p.2}) {t : ℝ} (ht : 0 < t) {x : ℕ → ℝ^[d]}
    (hx₀ : x 0 ∈ effDom f) (hseq : IsBregBPMSeq f (fun z ↦ ‖z‖ ^ 2) (fun _ ↦ t) x)
    {x_star : ℝ^[d]} (hx_star : x_star ∈ minimizers f) {K : ℕ} (hK : 1 ≤ K) :
    (f (x K)).toReal - (f x_star).toReal ≤
      ((f (x 0)).toReal - (f x_star).toReal) * ‖x 0 - x_star‖ ^ 2 / (2 * (K : ℝ) * t ^ 2) := by
  let h : ℝ^[d] → ℝ := fun z ↦ ‖z‖ ^ 2
  have hh_diff : ContDiff ℝ 1 h := contDiff_norm_sq ℝ; have hh_d := hh_diff.differentiable_one
  have hh_strict : StrictConvexOn ℝ univ h := strictConvexOn_norm_sq
  have hbound := bregBPM_suboptimality_le_of_step_scale hf_prop hh_d hh_strict.convexOn
    (by positivity : 0 < 2 * t ^ 2) hx₀ hseq hx_star hK fun k _ hxk hk1_not_min ↦ by
      obtain ⟨c, hc_nn, hc_sub, hc_symm, -⟩ := exists_nonneg_smul_gradient_sub_mem_subdifferential
        hf_prop hf_lsc hf_conv hh_diff hh_strict ht hxk (hseq k) hk1_not_min
      have hbk_eq := bregmanDivergence_eq_sq_of_mem_bregBrox hf_prop hf_lsc hf_conv hh_d
        hh_strict ht hxk (fun hs ↦ hk1_not_min (hs (hseq k))) (hseq k)
      have hbk_symm : bregmanDivergence h (x k) (x (k + 1)) = t ^ 2 := by
        rw [bregmanDivergence_norm_sq, norm_sub_rev, ← bregmanDivergence_norm_sq]; exact hbk_eq
      rw [hbk_symm, hbk_eq] at hc_symm; exact ⟨c, hc_nn, by linarith, hc_sub⟩
  rw [bregmanDivergence_norm_sq, norm_sub_rev] at hbound
  exact (show ((f (x 0)).toReal - (f x_star).toReal) * ‖x 0 - x_star‖ ^ 2 / ((K : ℝ) * (2 * t ^ 2))
      = ((f (x 0)).toReal - (f x_star).toReal) * ‖x 0 - x_star‖ ^ 2 / (2 * (K : ℝ) * t ^ 2)
    by ring) ▸ hbound
/-- Non-Euclidean asymmetric Bregman witness on `EuclideanSpace ℝ (Fin 2)` generated by
`h(z) = exp(z_0) + exp(z_1)` and `f(z) = ‖z‖^2`, jointly inhabiting `BregBPM` convergence. -/
theorem asymmetric_exp_bregBPM_witness :
    let h : ℝ^[2] → ℝ := fun z ↦ Real.exp (z 0) + Real.exp (z 1)
    let f : ℝ^[2] → EReal := fun z ↦ ((‖z‖ ^ 2 : ℝ) : EReal)
    ContDiff ℝ 1 h ∧ StrictConvexOn ℝ univ h ∧
      (∃ a b : ℝ^[2], bregmanDivergence h a b ≠ bregmanDivergence h b a) ∧
      ∃ (x : ℕ → ℝ^[2]) (x_star : ℝ^[2]), IsProperPotential f ∧ LowerSemicontinuous f ∧
        Convex ℝ {p : ℝ^[2] × ℝ | f p.1 ≤ p.2} ∧ x 0 ∈ effDom f ∧ x_star ∈ minimizers f ∧
        x 1 ∉ minimizers f ∧ IsBregBPMSeq f h (fun _ ↦ (1 / 2 : ℝ)) x ∧
        ∀ K : ℕ, 1 ≤ K → (f (x K)).toReal - (f x_star).toReal ≤
          ((f (x 0)).toReal - (f x_star).toReal) * bregmanDivergence h x_star (x 0) /
            ((K : ℝ) * (1 / 2 : ℝ) ^ 2) := by
  intro h f
  let p₀ : ℝ^[2] →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p₁ : ℝ^[2] →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hh_contDiff : ContDiff ℝ 1 h :=
    (Real.contDiff_exp.comp p₀.contDiff).add (Real.contDiff_exp.comp p₁.contDiff)
  have hh_d := hh_contDiff.differentiable_one
  have hh_fderiv : ∀ y : ℝ^[2], HasFDerivAt h (Real.exp (y 0) • p₀ + Real.exp (y 1) • p₁) y :=
    fun y ↦ ((Real.hasDerivAt_exp (p₀ y)).comp_hasFDerivAt y p₀.hasFDerivAt).add
      ((Real.hasDerivAt_exp (p₁ y)).comp_hasFDerivAt y p₁.hasFDerivAt)
  have hbreg_formula : ∀ a b : ℝ^[2], bregmanDivergence h a b =
      Real.exp (b 0) * (Real.exp (a 0 - b 0) - (a 0 - b 0 + 1)) +
        Real.exp (b 1) * (Real.exp (a 1 - b 1) - (a 1 - b 1 + 1)) := fun a b ↦ by
    rw [(hh_fderiv b).bregmanDivergence_eq]
    have hp0 : p₀ (a - b) = a 0 - b 0 := p₀.map_sub a b
    have hp1 : p₁ (a - b) = a 1 - b 1 := p₁.map_sub a b
    simp only [h, add_apply, smul_apply, hp0, hp1, smul_eq_mul, Real.exp_sub]
    field_simp [(Real.exp_pos (b 0)).ne', (Real.exp_pos (b 1)).ne']; ring
  have hh_strict : StrictConvexOn ℝ univ h := by
    rw [strictConvexOn_univ_iff_bregmanDivergence_pos hh_d]; intro a b hab; rw [hbreg_formula]
    have h0 := mul_nonneg (Real.exp_pos (b 0)).le (sub_nonneg.2 (Real.add_one_le_exp (a 0 - b 0)))
    have h1 := mul_nonneg (Real.exp_pos (b 1)).le (sub_nonneg.2 (Real.add_one_le_exp (a 1 - b 1)))
    by_cases hc0 : a 0 = b 0
    · have hc1 : a 1 ≠ b 1 := fun h1' ↦ hab <| by ext i; fin_cases i <;> assumption
      linarith [mul_pos (Real.exp_pos (b 1)) (sub_pos.2 (Real.add_one_lt_exp (sub_ne_zero.2 hc1)))]
    · linarith [mul_pos (Real.exp_pos (b 0)) (sub_pos.2 (Real.add_one_lt_exp (sub_ne_zero.2 hc0)))]
  let e₀ : ℝ^[2] := (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i ↦ if i = 0 then 1 else 0)
  have he0 : e₀ 0 = 1 := rfl; have he1 : e₀ 1 = 0 := rfl
  have hbreg_0_e0 : bregmanDivergence h 0 e₀ = 1 := by
    rw [hbreg_formula, PiLp.zero_apply, PiLp.zero_apply, he0, he1]
    have hexp : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    norm_num; linarith
  have hasymm : ∃ a b, bregmanDivergence h a b ≠ bregmanDivergence h b a := ⟨0, e₀, by
    rw [hbreg_0_e0, hbreg_formula, PiLp.zero_apply, PiLp.zero_apply, he0, he1]
    norm_num; linarith [Real.exp_one_lt_three]⟩
  have hf_ereal : f = erealOfReal (fun z : ℝ^[2] ↦ ‖z‖ ^ 2) := rfl
  have hf_prop := hf_ereal ▸ isProperPotential_erealOfReal _
  have hf_lsc := hf_ereal ▸
    lowerSemicontinuous_erealOfReal (contDiff_norm_sq ℝ (n := 1)).continuous.lowerSemicontinuous
  have hf_conv : Convex ℝ {p : ℝ^[2] × ℝ | f p.1 ≤ p.2} :=
    hf_ereal ▸ convex_epigraph_erealOfReal_iff.2 strictConvexOn_norm_sq.convexOn
  let x : ℕ → ℝ^[2] :=
    Nat.rec e₀ fun _ xk ↦ (bregBrox_nonempty hf_lsc hh_d hh_strict (1 / 2) xk).some
  have hseq : IsBregBPMSeq f h (fun _ ↦ (1 / 2 : ℝ)) x := fun k ↦
    (bregBrox_nonempty hf_lsc hh_d hh_strict (1 / 2) (x k)).some_mem
  have h0_min : (0 : ℝ^[2]) ∈ minimizers f := by
    rw [hf_ereal, minimizers_erealOfReal, mem_realMinimizers_iff]; intro z; simp
  have hx1_not_min : x 1 ∉ minimizers f := fun hx1_min ↦ by
    rw [hf_ereal, minimizers_erealOfReal, mem_realMinimizers_iff] at hx1_min
    have h0 := hx1_min 0; simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sq_nonpos_iff, norm_eq_zero] at h0
    have hx1_sub : x 1 ∈ bregmanSublevel h (1 / 2) e₀ := (hseq 0).1
    rw [h0, mem_bregmanSublevel_iff, hbreg_0_e0] at hx1_sub; norm_num at hx1_sub
  exact ⟨hh_contDiff, hh_strict, hasymm, x, 0, hf_prop, hf_lsc, hf_conv, EReal.coe_ne_top _, h0_min,
    hx1_not_min, hseq, fun K hK ↦ bregBPM_suboptimality_le hf_prop hf_lsc hf_conv hh_contDiff
      hh_strict (by norm_num) (EReal.coe_ne_top _) hseq h0_min hK⟩

end Papers.arxiv_2502_02002
