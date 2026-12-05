module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Emelyanov, "Automatic boundedness of
   some operators between ordered and topological vector spaces", arXiv:2505.02200,
   https://arxiv.org/abs/2505.02200. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.BanachLattice.OrderedCone
public import Mathlib.Algebra.Group.Subsemigroup.Defs
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Papers.arxiv_2505_02200.RuToTopContinuity

import Mathlib.Analysis.PSeries
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Automatic Boundedness and Uniform Boundedness in Ordered Banach Spaces

Formalization of Theorem 1, its corollaries (`cor 1`–`cor 5 to theorem 1`), Proposition 2.12,
and its corollaries (`cor 1`–`cor 2 to theorem 3`) from Emelyanov
(`arXiv:2505.02200`, Section 2):

- Collectively order-to-topology bounded sets of linear operators from an ordered Banach space
  `X` with a closed generating cone to a topological vector space `Y` are collectively bounded
  (`isCollBounded_of_isCollOrderToTopBounded`).
- Uniform boundedness of collectively order-to-norm bounded sets of operators
  (`exists_uniform_norm_bound_of_isCollOrderToTopBounded`), single-operator automatic norm
  boundedness (`exists_norm_apply_le_of_isOrderToTopBounded`,
  `continuous_of_isOrderToTopBounded`), automatic continuity of order-bounded operators into
  ordered seminormed spaces with normal cones (`continuous_of_isOrderBounded`), and automatic
  continuity of order-to-weak compact operators into Banach spaces
  (`continuous_of_isOrderToWeakCompact`, `continuous_of_isOrderToWeakCompact_set`).
- Power order-to-norm bounded operators (`IsPowerOrderToTopBounded`,
  `exists_power_norm_bound_of_isPowerOrderToTopBounded`) and order-to-norm bounded operator
  semigroups (`uniformEquicontinuous_of_isOrderToTopBounded_subsemigroup`,
  `exists_uniform_norm_bound_of_isOrderToTopBounded_subsemigroup`).
- Coincidence of collectively `ru`-to-norm continuous, collectively order-to-norm bounded, and
  collectively bounded operator sets when `X` has a closed generating normal cone
  (`isCollOrderToTopBounded_iff_isCollBounded`, `isCollRuToTopContinuous_iff_isCollBounded`,
  `isOrderToTopBounded_iff_isNormBounded`, `isRuToTopContinuous_iff_isNormBounded`), and automatic
  boundedness of `ru`-continuous operators (`LinearMap.isOrderBounded_of_isRuContinuous`,
  `exists_norm_apply_le_of_isRuContinuous`, `continuous_of_isRuContinuous`).

## Main declarations

- `isCollBounded_of_isCollOrderToTopBounded`
- `exists_uniform_norm_bound_of_isCollOrderToTopBounded`,
  `exists_norm_apply_le_of_isOrderToTopBounded`, `continuous_of_isOrderToTopBounded`
- `continuous_of_isOrderBounded`, `continuous_of_isOrderToWeakCompact`,
  `continuous_of_isOrderToWeakCompact_set`
- `IsPowerOrderToTopBounded`, `exists_power_norm_bound_of_isPowerOrderToTopBounded`,
  `uniformEquicontinuous_of_isOrderToTopBounded_subsemigroup`,
  `exists_uniform_norm_bound_of_isOrderToTopBounded_subsemigroup`
- `isCollOrderToTopBounded_iff_isCollBounded`, `isCollRuToTopContinuous_iff_isCollBounded`,
  `isOrderToTopBounded_iff_isNormBounded`, `isRuToTopContinuous_iff_isNormBounded`,
  `LinearMap.isOrderBounded_of_isRuContinuous`, `exists_norm_apply_le_of_isRuContinuous`,
  `continuous_of_isRuContinuous`

## Source correspondence

- Theorem 1 (`\label{theorem 1}`, `autho-cont-in-OBS-arXiv-11-03-2026.tex`, lines 246–261).
- Corollary 1 to Theorem 1 (`\label{cor 1 to theorem 1}`, lines 271–273).
- Corollary 1a to Theorem 1 (`\label{cor 1a to theorem 1}`, lines 275–277).
- Corollary 3 to Theorem 1 (`\label{cor 3 to theorem 1}`, lines 284–286).
- Corollary 2 to Theorem 1 (`\label{cor 2 to theorem 1}`, lines 292–294).
- Corollary 4 to Theorem 1 (`\label{cor 4 to theorem 1}`, lines 303–305).
- Corollary 5 to Theorem 1 (`\label{cor 5 to theorem 1}`, lines 307–309).
- Proposition 2.12 (`\label{theorem 3}`, lines 314–317).
- Corollary 1 to Proposition 2.12 (`\label{cor 1 to theorem 3}`, lines 319–322).
- Corollary 2 to Proposition 2.12 (`\label{cor 2 to theorem 3}`, lines 329–332).

## Formalization Notes

None.
-/

public section

namespace LinearMap
export PaperLib.LinearMap (IsOrderBounded)
end LinearMap

namespace Papers.arxiv_2505_02200

open Bornology Filter Metric Set Topology
open scoped Pointwise

/-! ### Collective Boundedness of Collectively Order-to-Topology Bounded Sets -/

section Theorem1

universe u v

variable {X : Type u} {Y : Type v}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [ContinuousSMul ℝ Y]

private lemma isVonNBounded_iUnion_nonneg_closedBall
    (hclosed : IsClosed {x : X | 0 ≤ x})
    {𝒯 : Set (X →ₗ[ℝ] Y)} (h𝒯 : IsCollOrderToTopBounded 𝒯) :
    IsVonNBounded ℝ (⋃ T ∈ 𝒯, T '' (closedBall (0 : X) 1 ∩ {x : X | 0 ≤ x})) := by
  intro U hU
  obtain ⟨V, ⟨hV₀, hVbal⟩, hVU⟩ := (nhds_basis_balanced ℝ Y).mem_iff.mp hU
  by_contra hnotabs
  have hnot_sub : ∀ n : ℕ, ¬ ((⋃ T ∈ 𝒯, T '' (closedBall (0 : X) 1 ∩ {x : X | 0 ≤ x})) ⊆
      (((n : ℝ) + 1) ^ 3) • V) := by
    intro n hsub
    apply hnotabs
    have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ 3 := by positivity
    refine absorbs_iff_norm.mpr ⟨((n : ℝ) + 1) ^ 3, fun c hc ↦ ?_⟩
    have hcpos : 0 < ‖c‖ := hpos.trans_le hc
    have hdiv : ‖(((n : ℝ) + 1) ^ 3) / c‖ ≤ 1 := by
      rw [norm_div, Real.norm_eq_abs, abs_of_pos hpos, div_le_one hcpos]
      exact hc
    refine hsub.trans fun y hy ↦ ?_
    obtain ⟨v, hvV, rfl⟩ := mem_smul_set.mp hy
    refine mem_smul_set.mpr ⟨((((n : ℝ) + 1) ^ 3) / c) • v, hVU (hVbal.smul_mem hdiv hvV), ?_⟩
    rw [smul_smul, mul_div_cancel₀ _ (norm_ne_zero_iff.mp hcpos.ne')]
  have hex : ∀ n : ℕ, ∃ x ∈ closedBall (0 : X) 1 ∩ {x : X | 0 ≤ x},
      ∃ T ∈ 𝒯, T x ∉ (((n : ℝ) + 1) ^ 3) • V := fun n ↦ by
    by_contra! hall
    apply hnot_sub n
    rintro y hy
    obtain ⟨T, hT, x, hx, rfl⟩ := mem_iUnion₂.mp hy
    exact hall x hx T hT
  choose x hx_mem T hT hTx using hex
  let term : ℕ → X := fun n ↦ ((1 : ℝ) / ((n : ℝ) + 1) ^ 2) • x n
  have hcoeff_nonneg : ∀ n : ℕ, 0 ≤ (1 : ℝ) / ((n : ℝ) + 1) ^ 2 := fun _ ↦ by positivity
  have hterm_nonneg : ∀ n : ℕ, 0 ≤ term n := fun n ↦
    smul_nonneg (hcoeff_nonneg n) (hx_mem n).2
  have hterm_norm : ∀ n : ℕ, ‖term n‖ ≤ (1 : ℝ) / ((n : ℝ) + 1) ^ 2 := fun n ↦ by
    dsimp only [term]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hcoeff_nonneg n)]
    have hxn : ‖x n‖ ≤ 1 := by simpa [dist_zero_right] using (hx_mem n).1
    exact mul_le_of_le_one_right (hcoeff_nonneg n) hxn
  have hsummable_coeff : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
    have h : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    exact (h.comp_injective Nat.succ_injective).congr fun n ↦ by
      simp [Nat.cast_succ]
  have hsummable : Summable term := Summable.of_norm_bounded hsummable_coeff hterm_norm
  let s : X := ∑' n, term n
  have hs_nonneg : 0 ≤ s :=
    hclosed.mem_of_tendsto hsummable.hasSum.tendsto_sum_nat
      (Eventually.of_forall fun N ↦ Finset.sum_nonneg fun k _ ↦ hterm_nonneg k)
  have hterm_le_s : ∀ n : ℕ, term n ≤ s := fun n ↦ by
    have hlim : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + n + 1), term k - term n)
        atTop (𝓝 (s - term n)) :=
      (hsummable.hasSum.tendsto_sum_nat.comp
        (tendsto_add_atTop_nat (n + 1))).sub tendsto_const_nhds
    have hmem : ∀ N : ℕ,
        ∑ k ∈ Finset.range (N + n + 1), term k - term n ∈ {z : X | 0 ≤ z} := fun N ↦ by
      change 0 ≤ _
      have hmem_n : n ∈ Finset.range (N + n + 1) := Finset.mem_range.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ hmem_n, add_sub_cancel_left]
      exact Finset.sum_nonneg fun k _ ↦ hterm_nonneg k
    exact sub_nonneg.mp (hclosed.mem_of_tendsto hlim (Eventually.of_forall hmem))
  have hbdd_s : IsVonNBounded ℝ (⋃ S ∈ 𝒯, S '' Icc (0 : X) s) :=
    isCollOrderToTopBounded_iff.mp h𝒯 hs_nonneg
  obtain ⟨r, hr⟩ := absorbs_iff_norm.mp (hbdd_s hV₀)
  obtain ⟨N, hN⟩ := exists_nat_gt (max r 0)
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hNge : r ≤ ‖(N : ℝ) + 1‖ := by
    rw [Real.norm_eq_abs, abs_of_pos hNpos]
    linarith [le_max_left r 0]
  have hsub_s : (⋃ S ∈ 𝒯, S '' Icc (0 : X) s) ⊆ ((N : ℝ) + 1) • V := hr ((N : ℝ) + 1) hNge
  have hmem_icc : term N ∈ Icc (0 : X) s := ⟨hterm_nonneg N, hterm_le_s N⟩
  have hTN_mem : T N (term N) ∈ ((N : ℝ) + 1) • V :=
    hsub_s (mem_iUnion₂.mpr ⟨T N, hT N, term N, hmem_icc, rfl⟩)
  obtain ⟨v, hvV, hveq⟩ := mem_smul_set.mp hTN_mem
  apply hTx N
  have hscale : T N (x N) = (((N : ℝ) + 1) ^ 3) • v := by
    have h1 : T N (term N) = ((1 : ℝ) / ((N : ℝ) + 1) ^ 2) • T N (x N) := by
      dsimp only [term]
      rw [map_smul]
    rw [h1] at hveq
    have h2 := congr_arg (fun z : Y ↦ (((N : ℝ) + 1) ^ 2) • z) hveq.symm
    rw [smul_smul, mul_one_div_cancel (by positivity), one_smul, smul_smul] at h2
    have hpow : ((N : ℝ) + 1) ^ 2 * ((N : ℝ) + 1) = ((N : ℝ) + 1) ^ 3 := by ring
    rwa [hpow] at h2
  rw [hscale]
  exact smul_mem_smul_set hvV

/-- Every collectively order-to-topology bounded set of `ℝ`-linear operators from an ordered Banach
space `X` with a closed generating cone to a topological vector space `Y` is collectively
bounded (`L_{oτb}(X, Y) ⊆ L_{nτb}(X, Y)`). -/
theorem isCollBounded_of_isCollOrderToTopBounded
    [IsTopologicalAddGroup Y]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X)
    {𝒯 : Set (X →ₗ[ℝ] Y)} (h𝒯 : IsCollOrderToTopBounded 𝒯) :
    IsCollBounded 𝒯 := by
  obtain ⟨c, hc, hdecomp⟩ := exists_decomp_norm_le_of_isGeneratingCone hclosed hgen
  have hpos_ball : IsVonNBounded ℝ
      (⋃ T ∈ 𝒯, T '' (closedBall (0 : X) 1 ∩ {x : X | 0 ≤ x})) :=
    isVonNBounded_iUnion_nonneg_closedBall hclosed h𝒯
  have hdiff_bdd : IsVonNBounded ℝ
      ((⋃ T ∈ 𝒯, T '' (closedBall (0 : X) 1 ∩ {x : X | 0 ≤ x})) -
        (⋃ T ∈ 𝒯, T '' (closedBall (0 : X) 1 ∩ {x : X | 0 ≤ x}))) :=
    hpos_ball.sub hpos_ball
  have hball_sub : (⋃ T ∈ 𝒯, T '' closedBall (0 : X) 1) ⊆
      (c • ContinuousLinearMap.id ℝ Y) ''
        ((⋃ T ∈ 𝒯, T '' (closedBall (0 : X) 1 ∩ {x : X | 0 ≤ x})) -
          (⋃ T ∈ 𝒯, T '' (closedBall (0 : X) 1 ∩ {x : X | 0 ≤ x}))) := by
    rintro w hw
    obtain ⟨T, hT, x, hx, rfl⟩ := mem_iUnion₂.mp hw
    have hxnorm : ‖x‖ ≤ 1 := by simpa [dist_zero_right] using hx
    obtain ⟨y, z, hy0, hz0, rfl, hyz⟩ := hdecomp x
    have hy_norm : ‖y‖ ≤ c :=
      (le_add_of_nonneg_right (norm_nonneg z)).trans
        (hyz.trans (mul_le_of_le_one_right hc.le hxnorm))
    have hz_norm : ‖z‖ ≤ c :=
      (le_add_of_nonneg_left (norm_nonneg y)).trans
        (hyz.trans (mul_le_of_le_one_right hc.le hxnorm))
    have hy'_mem : c⁻¹ • y ∈ closedBall (0 : X) 1 ∩ {u : X | 0 ≤ u} := by
      refine ⟨?_, smul_nonneg (inv_nonneg.mpr hc.le) hy0⟩
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc)]
      exact (inv_mul_le_iff₀ hc).mpr (by simpa [mul_one] using hy_norm)
    have hz'_mem : c⁻¹ • z ∈ closedBall (0 : X) 1 ∩ {u : X | 0 ≤ u} := by
      refine ⟨?_, smul_nonneg (inv_nonneg.mpr hc.le) hz0⟩
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc)]
      exact (inv_mul_le_iff₀ hc).mpr (by simpa [mul_one] using hz_norm)
    refine ⟨T (c⁻¹ • y) - T (c⁻¹ • z), ?_, ?_⟩
    · exact sub_mem_sub (mem_iUnion₂.mpr ⟨T, hT, c⁻¹ • y, hy'_mem, rfl⟩)
        (mem_iUnion₂.mpr ⟨T, hT, c⁻¹ • z, hz'_mem, rfl⟩)
    · change c • (T (c⁻¹ • y) - T (c⁻¹ • z)) = T (y - z)
      rw [map_sub, map_smul, map_smul, ← smul_sub, smul_inv_smul₀ hc.ne']
  have hball_bdd : IsVonNBounded ℝ (⋃ T ∈ 𝒯, T '' closedBall (0 : X) 1) :=
    (hdiff_bdd.image (c • ContinuousLinearMap.id ℝ Y)).subset hball_sub
  refine isCollBounded_iff.mpr fun U hU ↦ ?_
  obtain ⟨r, hrU⟩ := (NormedSpace.isBounded_iff_subset_smul_closedBall ℝ).mp
    ((NormedSpace.isVonNBounded_iff ℝ).mp hU)
  have hsubU : (⋃ T ∈ 𝒯, T '' U) ⊆
      (r • ContinuousLinearMap.id ℝ Y) '' (⋃ T ∈ 𝒯, T '' closedBall (0 : X) 1) := by
    rintro w hw
    obtain ⟨T, hT, x, hxU, rfl⟩ := mem_iUnion₂.mp hw
    obtain ⟨v, hv, rfl⟩ := mem_smul_set.mp (hrU hxU)
    refine ⟨T v, mem_iUnion₂.mpr ⟨T, hT, v, hv, rfl⟩, ?_⟩
    change r • T v = T (r • v)
    exact (map_smul T r v).symm
  exact (hball_bdd.image (r • ContinuousLinearMap.id ℝ Y)).subset hsubU

end Theorem1

/-! ### Corollaries on Uniform Boundedness, Automatic Continuity, and Semigroups -/

section CorollariesTheorem1

universe u v

variable {X : Type u} {Y : Type v}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]

/-- Uniform boundedness principle for collectively order-to-norm bounded sets of linear operators
from an ordered Banach space with a closed generating cone into a seminormed space. -/
theorem exists_uniform_norm_bound_of_isCollOrderToTopBounded
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X)
    {𝒯 : Set (X →ₗ[ℝ] Y)} (h𝒯 : IsCollOrderToTopBounded 𝒯) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T ∈ 𝒯, ∀ x : X, ‖T x‖ ≤ C * ‖x‖ := by
  have hbdd : IsVonNBounded ℝ (⋃ T ∈ 𝒯, T '' closedBall (0 : X) 1) :=
    isCollBounded_iff.mp (isCollBounded_of_isCollOrderToTopBounded hclosed hgen h𝒯)
      (closedBall (0 : X) 1) (NormedSpace.isVonNBounded_closedBall ℝ X 1)
  obtain ⟨R, hR⟩ := (NormedSpace.isVonNBounded_iff' ℝ).mp hbdd
  let C : ℝ := max R 0
  refine ⟨C, le_max_right R 0, fun T hT x ↦ ?_⟩
  by_cases hx : ‖x‖ = 0
  · rw [hx, mul_zero]
    have hzero : T x = 0 := by
      rw [norm_eq_zero.mp hx, map_zero]
    rw [hzero, norm_zero]
  · have hxpos : 0 < ‖x‖ := (norm_nonneg x).lt_of_ne' hx
    have hunit : ‖‖x‖⁻¹ • x‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos), inv_mul_cancel₀ hx]
    have hmem : T (‖x‖⁻¹ • x) ∈ ⋃ S ∈ 𝒯, S '' closedBall (0 : X) 1 :=
      mem_iUnion₂.mpr ⟨T, hT, ‖x‖⁻¹ • x, by simpa [dist_zero_right] using hunit, rfl⟩
    have hle : ‖T (‖x‖⁻¹ • x)‖ ≤ C := (hR _ hmem).trans (le_max_left R 0)
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos),
      inv_mul_le_iff₀ hxpos, mul_comm] at hle
    exact hle

/-- Every order-to-norm bounded linear operator from an ordered Banach space with a closed
generating cone into a seminormed space is norm-bounded. -/
theorem exists_norm_apply_le_of_isOrderToTopBounded
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X)
    {T : X →ₗ[ℝ] Y} (hT : IsOrderToTopBounded T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X, ‖T x‖ ≤ C * ‖x‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_uniform_norm_bound_of_isCollOrderToTopBounded hclosed hgen
    ((isCollOrderToTopBounded_singleton_iff T).mpr hT)
  exact ⟨C, hC0, fun x ↦ hC T rfl x⟩

/-- Every order-to-norm bounded linear operator from an ordered Banach space with a closed
generating cone into a seminormed space is continuous. -/
theorem continuous_of_isOrderToTopBounded
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X)
    {T : X →ₗ[ℝ] Y} (hT : IsOrderToTopBounded T) : Continuous T := by
  obtain ⟨C, _, hC⟩ := exists_norm_apply_le_of_isOrderToTopBounded hclosed hgen hT
  exact (T.mkContinuous C hC).continuous

/-- Every order-bounded linear operator from an ordered Banach space with a closed generating cone
into an ordered seminormed space with a normal cone is continuous. -/
theorem continuous_of_isOrderBounded
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    [PartialOrder Y] [IsOrderedAddMonoid Y]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X) (hnorm : IsNormalCone Y)
    {T : X →ₗ[ℝ] Y} (hT : T.IsOrderBounded) : Continuous T := by
  obtain ⟨M, _, hYnorm⟩ := hnorm.norm_le_of_le_of_le
  refine continuous_of_isOrderToTopBounded hclosed hgen
    (isOrderToTopBounded_iff.mpr fun a b hab ↦ ?_)
  obtain ⟨l, hl⟩ := hT.bddBelow_image_Icc hab
  obtain ⟨u, hu⟩ := hT.bddAbove_image_Icc hab
  refine (NormedSpace.isVonNBounded_iff' ℝ).mpr ⟨M * (‖l‖ + ‖u‖), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hYnorm l (T x) u (hl ⟨x, hx, rfl⟩) (hu ⟨x, hx, rfl⟩)

private lemma isVonNBounded_of_subset_compact_weakSpace
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {s : Set Y} {K : Set (WeakSpace ℝ Y)}
    (hsub : toWeakSpace ℝ Y '' s ⊆ K) (hK : IsCompact K) :
    IsVonNBounded ℝ s := by
  have hcomp_bidual :
      IsCompact (NormedSpace.inclusionInDoubleDualWeak ℝ Y '' K) :=
    hK.image (NormedSpace.inclusionInDoubleDualWeak ℝ Y).continuous
  have hvb_bidual : IsVonNBounded ℝ
      (NormedSpace.inclusionInDoubleDualWeak ℝ Y '' K) :=
    hcomp_bidual.isVonNBounded ℝ
  have hbdd_bidual : IsBounded
      (NormedSpace.inclusionInDoubleDualWeak ℝ Y '' K) :=
    (WeakDual.isBounded_iff_isVonNBounded (𝕜 := ℝ) (E := StrongDual ℝ Y)).mpr hvb_bidual
  have hbdd_strong : IsBounded
      (StrongDual.toWeakDual ⁻¹' (NormedSpace.inclusionInDoubleDualWeak ℝ Y '' K)) :=
    (WeakDual.isBounded_toWeakDual_preimage_iff_isBounded (𝕜 := ℝ) (E := StrongDual ℝ Y)).mpr
      hbdd_bidual
  have hsub_pre : NormedSpace.inclusionInDoubleDualLi ℝ (E := Y) '' s ⊆
      StrongDual.toWeakDual ⁻¹' (NormedSpace.inclusionInDoubleDualWeak ℝ Y '' K) := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨toWeakSpace ℝ Y y, hsub ⟨y, hy, rfl⟩, rfl⟩
  have hbdd_img : IsBounded (NormedSpace.inclusionInDoubleDualLi ℝ (E := Y) '' s) :=
    hbdd_strong.subset hsub_pre
  have hbdd_Y : IsBounded s := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd_img
    refine isBounded_iff_forall_norm_le.mpr ⟨C, fun y hy ↦ ?_⟩
    rw [← (NormedSpace.inclusionInDoubleDualLi ℝ (E := Y)).norm_map y]
    exact hC _ ⟨y, hy, rfl⟩
  exact NormedSpace.isVonNBounded_of_isBounded ℝ hbdd_Y

/-- Every order-to-weak compact linear operator (taking each order interval to a relatively weakly
compact set) from an ordered Banach space with a closed generating cone into a normed space (in
particular, a Banach space) is continuous. -/
theorem continuous_of_isOrderToWeakCompact
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X)
    {T : X →ₗ[ℝ] Y}
    (hwc : ∀ ⦃a b : X⦄, a ≤ b → IsCompact (closure (toWeakSpace ℝ Y '' (T '' Icc a b)))) :
    Continuous T :=
  continuous_of_isOrderToTopBounded hclosed hgen
    (isOrderToTopBounded_iff.mpr fun _ _ hab ↦
      isVonNBounded_of_subset_compact_weakSpace subset_closure (hwc hab))

/-- Every linear operator taking each order interval to a weakly compact subset from an ordered
Banach space with a closed generating cone into a normed space (in particular, a Banach space) is
continuous. -/
theorem continuous_of_isOrderToWeakCompact_set
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X)
    {T : X →ₗ[ℝ] Y}
    (hwc : ∀ ⦃a b : X⦄, a ≤ b → IsCompact (toWeakSpace ℝ Y '' (T '' Icc a b))) :
    Continuous T :=
  continuous_of_isOrderToTopBounded hclosed hgen
    (isOrderToTopBounded_iff.mpr fun _ _ hab ↦
      isVonNBounded_of_subset_compact_weakSpace Subset.rfl (hwc hab))

/-- An `ℝ`-linear endomorphism `T : Z →ₗ[ℝ] Z` on an ordered topological vector space is
*power order-to-topology bounded* if `⋃_{n ≥ 1} T^n[a, b]` is von Neumann bounded for every
order interval `[a, b] ⊆ Z`. -/
def IsPowerOrderToTopBounded {Z : Type u} [AddCommGroup Z] [PartialOrder Z] [Module ℝ Z]
    [TopologicalSpace Z] (T : Z →ₗ[ℝ] Z) : Prop :=
  IsCollOrderToTopBounded {S : Z →ₗ[ℝ] Z | ∃ n : ℕ, 1 ≤ n ∧ S = T ^ n}

theorem isPowerOrderToTopBounded_def {Z : Type u} [AddCommGroup Z] [PartialOrder Z] [Module ℝ Z]
    [TopologicalSpace Z] (T : Z →ₗ[ℝ] Z) :
    IsPowerOrderToTopBounded T =
      IsCollOrderToTopBounded {S : Z →ₗ[ℝ] Z | ∃ n : ℕ, 1 ≤ n ∧ S = T ^ n} := by
  unfold IsPowerOrderToTopBounded; rfl

@[simp, grind =]
theorem isPowerOrderToTopBounded_iff {Z : Type u} [AddCommGroup Z] [PartialOrder Z] [Module ℝ Z]
    [TopologicalSpace Z] {T : Z →ₗ[ℝ] Z} :
    IsPowerOrderToTopBounded T ↔
      IsCollOrderToTopBounded {S : Z →ₗ[ℝ] Z | ∃ n : ℕ, 1 ≤ n ∧ S = T ^ n} := by
  unfold IsPowerOrderToTopBounded; exact Iff.rfl

/-- Every power order-to-norm bounded linear operator on an ordered Banach space with a closed
generating cone is power bounded (`∃ C ≥ 0, ∀ n ≥ 1, ∀ x, ‖T^n x‖ ≤ C ‖x‖`). -/
theorem exists_power_norm_bound_of_isPowerOrderToTopBounded
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X)
    {T : X →ₗ[ℝ] X} (hT : IsPowerOrderToTopBounded T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ x : X, ‖(T ^ n) x‖ ≤ C * ‖x‖ := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_uniform_norm_bound_of_isCollOrderToTopBounded hclosed hgen
      (isPowerOrderToTopBounded_iff.mp hT)
  exact ⟨C, hC0, fun n hn x ↦ hC (T ^ n) ⟨n, hn, rfl⟩ x⟩

/-- Every order-to-norm bounded subsemigroup of linear operators on an ordered Banach space with a
closed generating cone admits a uniform operator-norm bound. -/
theorem exists_uniform_norm_bound_of_isOrderToTopBounded_subsemigroup
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X)
    (𝒮 : Subsemigroup (X →ₗ[ℝ] X))
    (h𝒮 : IsCollOrderToTopBounded (𝒮 : Set (X →ₗ[ℝ] X))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T ∈ 𝒮, ∀ x : X, ‖T x‖ ≤ C * ‖x‖ :=
  exists_uniform_norm_bound_of_isCollOrderToTopBounded hclosed hgen h𝒮

/-- Every order-to-norm bounded subsemigroup of linear operators on an ordered Banach space with a
closed generating cone is uniformly equicontinuous (uniformly continuous). -/
theorem uniformEquicontinuous_of_isOrderToTopBounded_subsemigroup
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X)
    (𝒮 : Subsemigroup (X →ₗ[ℝ] X))
    (h𝒮 : IsCollOrderToTopBounded (𝒮 : Set (X →ₗ[ℝ] X))) :
    UniformEquicontinuous (fun T : 𝒮 ↦ (T.1 : X → X)) := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_uniform_norm_bound_of_isOrderToTopBounded_subsemigroup hclosed hgen 𝒮 h𝒮
  refine LipschitzWith.uniformEquicontinuous (fun T : 𝒮 ↦ (T.1 : X → X)) ⟨C, hC0⟩ fun T ↦ ?_
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact hC T.1 T.2 (x - y)

end CorollariesTheorem1

/-! ### Coincidence of Operator Classes on Ordered Banach Spaces with Normal Cones -/

section Theorem3

universe u v

variable {X : Type u} {Y : Type v}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]

/-- In a seminormed ordered space with a normal cone, every order interval `Set.Icc a b` is von
Neumann bounded. -/
theorem isVonNBounded_Icc_of_isNormalCone
    {Z : Type u} [SeminormedAddCommGroup Z] [NormedSpace ℝ Z]
    [PartialOrder Z] [IsOrderedAddMonoid Z]
    (hnorm : IsNormalCone Z) (a b : Z) :
    IsVonNBounded ℝ (Icc a b) := by
  obtain ⟨M, _, hZnorm⟩ := hnorm.norm_le_of_le_of_le
  refine (NormedSpace.isVonNBounded_iff' ℝ).mpr ⟨M * (‖a‖ + ‖b‖), fun x hx ↦ ?_⟩
  exact hZnorm a x b hx.1 hx.2

/-- When `X` is an ordered Banach space with a closed generating normal cone and `Y` is a normed
space, collectively order-to-norm bounded sets coincide with collectively bounded sets
(`L_{onb}(X, Y) = L_b(X, Y)`). -/
theorem isCollOrderToTopBounded_iff_isCollBounded
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X) (hnorm : IsNormalCone X)
    (𝒯 : Set (X →ₗ[ℝ] Y)) :
    IsCollOrderToTopBounded 𝒯 ↔ IsCollBounded 𝒯 :=
  ⟨isCollBounded_of_isCollOrderToTopBounded hclosed hgen,
    fun hbdd ↦ isCollOrderToTopBounded_iff.mpr fun a b _ ↦
      isCollBounded_iff.mp hbdd (Icc a b) (isVonNBounded_Icc_of_isNormalCone hnorm a b)⟩

/-- When `X` is an ordered Banach space with a closed generating normal cone and `Y` is a normed
space, collectively `ru`-to-norm continuous, collectively order-to-norm bounded, and collectively
bounded sets of operators coincide (`L_{rnc}(X, Y) = L_{onb}(X, Y) = L_b(X, Y)`). -/
theorem isCollRuToTopContinuous_iff_isCollBounded
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X) (hnorm : IsNormalCone X)
    (𝒯 : Set (X →ₗ[ℝ] Y)) :
    IsCollRuToTopContinuous 𝒯 ↔ IsCollBounded 𝒯 :=
  (isCollOrderToTopBounded_iff_isCollRuToTopContinuous hgen 𝒯).symm.trans
    (isCollOrderToTopBounded_iff_isCollBounded hclosed hgen hnorm 𝒯)

/-- Single-operator equivalence `ℒ_{onb}(X, Y) = ℒ_b(X, Y)` for an ordered Banach space `X`
with a closed generating normal cone and a seminormed space `Y`. -/
theorem isOrderToTopBounded_iff_isNormBounded
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X) (hnorm : IsNormalCone X)
    (T : X →ₗ[ℝ] Y) :
    IsOrderToTopBounded T ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X, ‖T x‖ ≤ C * ‖x‖ := by
  constructor
  · exact exists_norm_apply_le_of_isOrderToTopBounded hclosed hgen
  · rintro ⟨C, hC0, hC⟩
    refine isOrderToTopBounded_iff.mpr fun a b _ ↦ ?_
    obtain ⟨R, hR⟩ := (NormedSpace.isVonNBounded_iff' ℝ).mp
      (isVonNBounded_Icc_of_isNormalCone hnorm a b)
    refine (NormedSpace.isVonNBounded_iff' ℝ).mpr ⟨C * R, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (hC x).trans (mul_le_mul_of_nonneg_left (hR x hx) hC0)

/-- Single-operator equivalence `ℒ_{rnc}(X, Y) = ℒ_{onb}(X, Y) = ℒ_b(X, Y)` for an ordered Banach
space `X` with a closed generating normal cone and a seminormed space `Y`. -/
theorem isRuToTopContinuous_iff_isNormBounded
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgen : IsGeneratingCone X) (hnorm : IsNormalCone X)
    (T : X →ₗ[ℝ] Y) :
    IsRuToTopContinuous T ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X, ‖T x‖ ≤ C * ‖x‖ :=
  (isOrderToTopBounded_iff_isRuToTopContinuous hgen T).symm.trans
    (isOrderToTopBounded_iff_isNormBounded hclosed hgen hnorm T)

/-- Every `ru`-continuous linear operator between ordered vector spaces is order-bounded. -/
theorem LinearMap.isOrderBounded_of_isRuContinuous
    {E : Type u} {F : Type v}
    [AddCommGroup E] [PartialOrder E] [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E]
    [AddCommGroup F] [PartialOrder F] [IsOrderedAddMonoid F] [Module ℝ F] [PosSMulMono ℝ F]
    {T : E →ₗ[ℝ] F} (hT : IsRuContinuous T) :
    T.IsOrderBounded := by
  rw [PaperLib.LinearMap.isOrderBounded_iff_bddAbove_Icc_zero]
  intro u hu
  by_contra hnotbdd
  let Λ : Type v := {v : F // 0 ≤ v}
  have hex : ∀ p : Λ × ℕ, ∃ x ∈ Icc (0 : E) u, ¬ (T x ≤ (((p.2 : ℝ) + 1)) • p.1.1) := by
    rintro ⟨v, n⟩
    by_contra! hall
    exact hnotbdd ⟨(((n : ℝ) + 1)) • v, by rintro _ ⟨x, hx, rfl⟩; exact hall x hx⟩
  choose x hx hTx using hex
  let z : Λ × ℕ → E := fun p ↦ ((1 : ℝ) / ((p.2 : ℝ) + 1)) • x p
  have : Nonempty Λ := ⟨⟨0, le_rfl⟩⟩
  have : IsDirected Λ (· ≤ ·) := ⟨fun v₁ v₂ ↦
    ⟨⟨v₁.1 + v₂.1, add_nonneg v₁.2 v₂.2⟩, le_add_of_nonneg_right v₂.2, le_add_of_nonneg_left v₁.2⟩⟩
  have : IsDirected (Λ × ℕ) (· ≤ ·) := ⟨fun p q ↦ by
    obtain ⟨w, hwp, hwq⟩ := exists_ge_ge p.1 q.1
    exact ⟨(w, max p.2 q.2), ⟨hwp, le_max_left _ _⟩, ⟨hwq, le_max_right _ _⟩⟩⟩
  have hz_ru : RuTendsto z 0 := by
    refine ruTendsto_iff.mpr ⟨u, hu, fun k ↦ (⟨0, le_rfl⟩, k), fun _ _ hmn ↦ ⟨le_rfl, hmn⟩,
      fun k p hp ↦ ?_⟩
    have hk : k ≤ p.2 := hp.2
    have hpos : (0 : ℝ) < (p.2 : ℝ) + 1 := by positivity
    have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hcast : (k : ℝ) + 1 ≤ (p.2 : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hk 1
    have hinv : (1 : ℝ) / ((p.2 : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le hkpos hcast
    have hz_nonneg : 0 ≤ z p := smul_nonneg (by positivity) (hx p).1
    rw [sub_zero]
    refine ⟨(neg_nonpos.mpr (smul_nonneg (by positivity) hu)).trans hz_nonneg, ?_⟩
    calc z p ≤ ((1 : ℝ) / ((p.2 : ℝ) + 1)) • u :=
          smul_le_smul_of_nonneg_left (hx p).2 (by positivity)
      _ ≤ ((1 : ℝ) / ((k : ℝ) + 1)) • u :=
          smul_le_smul_of_nonneg_right hinv hu
  obtain ⟨v₀, hv₀, α, _, hbound⟩ := ruTendsto_iff.mp (hT.ruTendsto hz_ru)
  let p₀ : Λ × ℕ := (⟨(α 0).1.1 + v₀, add_nonneg (α 0).1.2 hv₀⟩, (α 0).2)
  have hp₀_ge : α 0 ≤ p₀ := ⟨le_add_of_nonneg_right hv₀, le_rfl⟩
  have hstep := (hbound 0 p₀ hp₀_ge).2
  rw [sub_zero, Nat.cast_zero, zero_add, div_one, one_smul] at hstep
  have hle_v : T (z p₀) ≤ p₀.1.1 := hstep.trans (le_add_of_nonneg_left (α 0).1.2)
  have hpos : (0 : ℝ) < (p₀.2 : ℝ) + 1 := by positivity
  have hmul := smul_le_smul_of_nonneg_left hle_v hpos.le
  dsimp only [z] at hmul
  rw [map_smul, smul_smul, mul_one_div_cancel hpos.ne', one_smul] at hmul
  exact hTx p₀ hmul

/-- Every `ru`-continuous linear operator from an ordered Banach space `X` with a closed
generating cone into an ordered seminormed space `Y` with a normal cone is continuous. -/
theorem continuous_of_isRuContinuous
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    [PartialOrder Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgenX : IsGeneratingCone X) (hnormY : IsNormalCone Y)
    {T : X →ₗ[ℝ] Y} (hT : IsRuContinuous T) : Continuous T :=
  continuous_of_isOrderBounded hclosed hgenX hnormY (LinearMap.isOrderBounded_of_isRuContinuous hT)

/-- Every `ru`-continuous linear operator from an ordered Banach space `X` with a closed
generating cone into an ordered seminormed space `Y` with a normal cone is norm-bounded. -/
theorem exists_norm_apply_le_of_isRuContinuous
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    [PartialOrder Y] [IsOrderedAddMonoid Y] [PosSMulMono ℝ Y]
    (hclosed : IsClosed {x : X | 0 ≤ x}) (hgenX : IsGeneratingCone X) (hnormY : IsNormalCone Y)
    {T : X →ₗ[ℝ] Y} (hT : IsRuContinuous T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X, ‖T x‖ ≤ C * ‖x‖ := by
  let clm : X →L[ℝ] Y :=
    { T with cont := continuous_of_isRuContinuous hclosed hgenX hnormY hT }
  obtain ⟨C, hC0, hC⟩ := clm.bound
  exact ⟨C, hC0.le, hC⟩

end Theorem3

end Papers.arxiv_2505_02200
