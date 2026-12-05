module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Ding, Xiang Wei, Shuai Ma, "Asymptotic
   Critical Radii in Random Geometric Graphs over Higher-dimensional Regions", arXiv:2507.11879,
   https://arxiv.org/abs/2507.11879. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2507_11879.Defs
public import TauCeti.Analysis.Convex.SimplyConnected
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Papers.arxiv_2507_11879.SphericalSegmentAsymptotics
import Papers.arxiv_2507_11879.SphericalSegmentIntegral

/-!
# Geometric Region Properties, Claim 1, and Graph-Theoretic Critical Radii

This module formalizes the geometric regularity properties, Claim 1 (`\label{pro:Omega(0)}`),
and graph-theoretic critical radius equivalences from Jie Ding, Xiang Wei, and Shuai Ma,
*Asymptotic Critical Radii in Random Geometric Graphs over Higher-dimensional Regions*
(`arXiv:2507.11879v1`):

- `assumptionIRatio`, `SatisfiesAssumptionILiminf`, and
  `satisfiesAssumptionILiminf_iff_satisfiesAssumptionI`: equivalence between the literal
  $\liminf_{r \to 0^+} \inf_{x \in \Omega} |B(x, r) \cap \Omega| / |B(x, r)| > 0$ formulation of
  Assumption I (`RGGHD.tex`, line 165) and the uniform lower bound `SatisfiesAssumptionI`.
- `satisfiesAssumptionI_of_convex_ball` and
  `exists_compact_unitVolume_not_satisfiesAssumptionI_three`: the Section 1 remark (`RGGHD.tex`,
  lines 189–190) that bounded convex regions with nonempty interior satisfy Assumption I, whereas
  not all compact, simply connected, unit-volume regions in $\mathbb{R}^3$ do (witnessed by a
  rescaled 3-dimensional cusp solid of revolution).
- `interiorMarginRegion`, `ball_subset_of_mem_interiorMarginRegion`, and `claim_omega_zero`:
  Claim 1 (`\label{pro:Omega(0)}`, `RGGHD.tex`, lines 533, 546–548), showing that the interior
  region $\Omega(0) = \{x \in \Omega : \mathrm{dist}(x, \partial\Omega) \ge r_n\}$ contributes
  $o(1)$ to $n \int_\Omega \psi^k_{n, r_n}(x) \, \mathrm{d}x$ for every $d \ge 3$.
- `le_minDegree_of_isVertexConnected`, `minDegreeCriticalRadius_le_iff`,
  `vertexConnectivityCriticalRadius_le_iff`,
  `minDegreeCriticalRadius_le_vertexConnectivityCriticalRadius`,
  `measurableSet_minDegreeCriticalRadius_le`,
  `measurableSet_vertexConnectivityCriticalRadius_le`,
  `exists_isolated_implies_not_minDegreeCriticalRadius_le`, and
  `exists_isolated_implies_not_vertexConnectivityCriticalRadius_le`: exact threshold
  characterizations, monotonicity, and measurability of the critical radii
  $\rho(\chi_n; \delta \ge m)$ and $\rho(\chi_n; \kappa \ge m)$ (`RGGHD.tex`, lines 120–126, 738).
-/

public section

namespace Papers.arxiv_2507_11879

open MeasureTheory Metric Filter Topology Real
open scoped ENNReal NNReal Nat Topology Pointwise

/-! ### Part 1: Literal `liminf`/`iInf` Formulation of Assumption I -/

/-- The worst-case ball-intersection volume ratio
$\inf_{x \in \Omega} \frac{|B(x, r) \cap \Omega|}{|B(x, r)|}$ in Assumption I (`RGGHD.tex`,
line 165). -/
noncomputable def assumptionIRatio (d : ℕ) (Ω : Set (EuclideanSpaceDim d)) (r : ℝ) : ℝ :=
  ⨅ x : Ω, ballRegionVolume d Ω x.1 r / ballVolume d r

theorem assumptionIRatio_def (d : ℕ) (Ω : Set (EuclideanSpaceDim d)) (r : ℝ) :
    assumptionIRatio d Ω r = ⨅ x : Ω, ballRegionVolume d Ω x.1 r / ballVolume d r := by
  rfl

/-- Literal $\liminf$ formulation of **Assumption I** (`RGGHD.tex`, line 165):
$\liminf_{r \to 0^+} \inf_{x \in \Omega} \frac{|B(x, r) \cap \Omega|}{|B(x, r)|} > 0$. -/
def SatisfiesAssumptionILiminf (d : ℕ) (Ω : Set (EuclideanSpaceDim d)) : Prop :=
  0 < Filter.liminf (assumptionIRatio d Ω) (𝓝[>] 0)

theorem satisfiesAssumptionILiminf_iff (d : ℕ) (Ω : Set (EuclideanSpaceDim d)) :
    SatisfiesAssumptionILiminf d Ω ↔
      0 < Filter.liminf (assumptionIRatio d Ω) (𝓝[>] 0) :=
  Iff.rfl

private theorem assumptionIRatio_nonneg_and_le_one {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpaceDim d)} (hne : Ω.Nonempty) {r : ℝ} (hr : 0 < r) :
    0 ≤ assumptionIRatio d Ω r ∧ assumptionIRatio d Ω r ≤ 1 := by
  have : Nonempty Ω := hne.to_subtype
  have hvol_pos : 0 < ballVolume d r := ballVolume_pos hr
  have hbdd : BddBelow (Set.range fun x : Ω ↦ ballRegionVolume d Ω x.1 r / ballVolume d r) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact div_nonneg (ballRegionVolume_nonneg d Ω x.1 r) hvol_pos.le
  constructor
  · rw [assumptionIRatio_def]
    refine le_ciInf fun x ↦ div_nonneg (ballRegionVolume_nonneg d Ω x.1 r) hvol_pos.le
  · rw [assumptionIRatio_def]
    rcases hne with ⟨x₀, hx₀⟩
    refine (ciInf_le hbdd ⟨x₀, hx₀⟩).trans ?_
    exact (div_le_one hvol_pos).mpr (ballRegionVolume_le_ballVolume (by omega) Ω x₀ hr.le)

/-- For $d \ge 1$ and nonempty $\Omega \subset \mathbb{R}^d$, the literal $\liminf/\inf$
formulation of **Assumption I** (`RGGHD.tex`, line 165) is equivalent to the uniform lower bound
`SatisfiesAssumptionI`. -/
theorem satisfiesAssumptionILiminf_iff_satisfiesAssumptionI {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpaceDim d)} (hne : Ω.Nonempty) :
    SatisfiesAssumptionILiminf d Ω ↔ SatisfiesAssumptionI d Ω := by
  have : Nonempty Ω := hne.to_subtype
  have hge0 : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 ≤ assumptionIRatio d Ω r := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (assumptionIRatio_nonneg_and_le_one hd hne hr).1
  have hle1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), assumptionIRatio d Ω r ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (assumptionIRatio_nonneg_and_le_one hd hne hr).2
  have hbdd_ge : Filter.IsBoundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ)) (assumptionIRatio d Ω) :=
    ⟨0, hge0⟩
  have hbdd_le : Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) (assumptionIRatio d Ω) :=
    ⟨1, hle1⟩
  rw [satisfiesAssumptionILiminf_iff, satisfiesAssumptionI_iff]
  constructor
  · intro hlim
    set C : ℝ := Filter.liminf (assumptionIRatio d Ω) (𝓝[>] 0) / 2
    have hC_pos : 0 < C := half_pos hlim
    have hC_lt : C < Filter.liminf (assumptionIRatio d Ω) (𝓝[>] 0) := half_lt_self hlim
    have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), C < assumptionIRatio d Ω r :=
      Filter.eventually_lt_of_lt_liminf hC_lt hbdd_ge
    rw [Filter.eventually_iff, Metric.mem_nhdsWithin_iff] at hev
    rcases hev with ⟨r₀, hr₀, hr_sub⟩
    refine ⟨C, hC_pos, r₀, hr₀, fun r hr_pos hr_lt x hx ↦ ?_⟩
    have hmem : r ∈ Metric.ball (0 : ℝ) r₀ ∩ Set.Ioi 0 := by
      refine ⟨?_, hr_pos⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr_pos]
      exact hr_lt
    have hlt : C < assumptionIRatio d Ω r := hr_sub hmem
    have hvol_pos : 0 < ballVolume d r := ballVolume_pos hr_pos
    have hbdd_x :
        BddBelow (Set.range fun y : Ω ↦ ballRegionVolume d Ω y.1 r / ballVolume d r) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨y, rfl⟩
      exact div_nonneg (ballRegionVolume_nonneg d Ω y.1 r) hvol_pos.le
    have hle_ratio : C ≤ ballRegionVolume d Ω x r / ballVolume d r :=
      hlt.le.trans (ciInf_le hbdd_x ⟨x, hx⟩)
    exact (le_div_iff₀ hvol_pos).mp hle_ratio
  · rintro ⟨C, hC_pos, r₀, hr₀, hbound⟩
    have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), C ≤ assumptionIRatio d Ω r := by
      filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
      rw [assumptionIRatio_def]
      refine le_ciInf fun x ↦ ?_
      exact (le_div_iff₀ (ballVolume_pos hr.1)).mpr (hbound hr.1 hr.2 x.1 x.2)
    have hle : C ≤ Filter.liminf (assumptionIRatio d Ω) (𝓝[>] 0) :=
      Filter.le_liminf_of_le hbdd_le.isCoboundedUnder_ge hev
    exact hC_pos.trans_le hle

/-! ### Part 2: Remark on Assumption I (`RGGHD.tex`, lines 189–190) -/

/-- **Remark on Assumption I (Convex Regions)** (`RGGHD.tex`, lines 189–190): every bounded convex
region $\Omega \subset \mathbb{R}^d$ ($d \ge 1$) containing an open ball $B(p_0, \rho)$ and
contained in $B(p_0, R)$ satisfies **Assumption I**, with explicit uniform volume-ratio lower bound
$(\rho / (R + \rho))^d$ for all $0 < r < R + \rho$. -/
theorem satisfiesAssumptionI_of_convex_ball {d : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpaceDim d)} (hconv : Convex ℝ Ω) {p₀ : EuclideanSpaceDim d}
    {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) (hball : Metric.ball p₀ ρ ⊆ Ω)
    (hsub : Ω ⊆ Metric.ball p₀ R) :
    SatisfiesAssumptionI d Ω := by
  rw [satisfiesAssumptionI_iff]
  have hRp_pos : 0 < R + ρ := add_pos hR hρ
  refine ⟨(ρ / (R + ρ)) ^ d, pow_pos (div_pos hρ hRp_pos) d, R + ρ, hRp_pos, ?_⟩
  intro r hr_pos hr_lt x hx
  set lam : ℝ := r / (R + ρ)
  have hlam_pos : 0 < lam := div_pos hr_pos hRp_pos
  have hlam_lt : lam < 1 := (div_lt_one hRp_pos).mpr hr_lt
  set c : EuclideanSpaceDim d := (1 - lam) • x + lam • p₀
  have hsub_ball : Metric.ball c (lam * ρ) ⊆ Metric.ball x r ∩ Ω := by
    intro z hz
    rw [Metric.mem_ball] at hz
    let y : EuclideanSpaceDim d := p₀ + lam⁻¹ • (z - c)
    have hy_ball : y ∈ Metric.ball p₀ ρ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : y - p₀ = lam⁻¹ • (z - c) := by
        dsimp [y]
        abel
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam_pos), ← dist_eq_norm]
      have hmul : lam⁻¹ * dist z c < lam⁻¹ * (lam * ρ) :=
        mul_lt_mul_of_pos_left hz (inv_pos.mpr hlam_pos)
      rwa [← mul_assoc, inv_mul_cancel₀ hlam_pos.ne', one_mul] at hmul
    have hz_eq : z = (1 - lam) • x + lam • y := by
      dsimp [y, c]
      rw [smul_add, smul_smul, mul_inv_cancel₀ hlam_pos.ne', one_smul]
      abel
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_ball, hz_eq, dist_eq_norm]
      have hdiff : (1 - lam) • x + lam • y - x = lam • (y - x) := by
        rw [sub_smul, one_smul, smul_sub]
        abel
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hlam_pos, ← dist_eq_norm]
      have hx_ball : dist x p₀ < R := Metric.mem_ball.mp (hsub hx)
      have hy_dist : dist y p₀ < ρ := Metric.mem_ball.mp hy_ball
      have htri : dist y x < R + ρ := by
        have h1 : dist y x ≤ dist y p₀ + dist p₀ x := dist_triangle y p₀ x
        rw [dist_comm p₀ x] at h1
        linarith
      have hmul := mul_lt_mul_of_pos_left htri hlam_pos
      have hcancel : lam * (R + ρ) = r := div_mul_cancel₀ r hRp_pos.ne'
      linarith
    · rw [hz_eq]
      exact hconv hx (hball hy_ball) (sub_nonneg.mpr hlam_lt.le) hlam_pos.le (by ring)
  have hvol_le :
      (volume : Measure (EuclideanSpaceDim d)).real (Metric.ball c (lam * ρ)) ≤
        ballRegionVolume d Ω x r := by
    rw [ballRegionVolume_def]
    exact measureReal_mono hsub_ball
      ((measure_mono Set.inter_subset_left).trans_lt measure_ball_lt_top).ne
  rw [volume_real_ball_eq_ballVolume (by omega) c (mul_pos hlam_pos hρ).le] at hvol_le
  refine le_trans ?_ hvol_le
  rw [ballVolume_eq_unitBallVolume_mul_pow, ballVolume_eq_unitBallVolume_mul_pow]
  have hprod : lam * ρ = (ρ / (R + ρ)) * r := by
    dsimp [lam]
    ring
  rw [hprod, mul_pow]
  ring_nf
  rfl

/-- Unnormalized 3-dimensional cusp solid of revolution
$\{(x, y, z) \in \mathbb{R}^3 : 0 \le x \le 1,\; y^2 + z^2 \le x^4\}$. -/
private def cuspSolid3D : Set (EuclideanSpaceDim 3) :=
  {p | 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ p 1 ^ 2 + p 2 ^ 2 ≤ p 0 ^ 4}

private theorem isCompact_cuspSolid3D : IsCompact cuspSolid3D := by
  have hclosed : IsClosed cuspSolid3D := by
    have hc0 : Continuous fun p : EuclideanSpaceDim 3 ↦ p 0 :=
      EuclideanSpace.proj (0 : Fin 3) |>.continuous
    have hc1 : Continuous fun p : EuclideanSpaceDim 3 ↦ p 1 :=
      EuclideanSpace.proj (1 : Fin 3) |>.continuous
    have hc2 : Continuous fun p : EuclideanSpaceDim 3 ↦ p 2 :=
      EuclideanSpace.proj (2 : Fin 3) |>.continuous
    have h1 : IsClosed {p : EuclideanSpaceDim 3 | 0 ≤ p 0} :=
      isClosed_le continuous_const hc0
    have h2 : IsClosed {p : EuclideanSpaceDim 3 | p 0 ≤ 1} :=
      isClosed_le hc0 continuous_const
    have h3 : IsClosed {p : EuclideanSpaceDim 3 | p 1 ^ 2 + p 2 ^ 2 ≤ p 0 ^ 4} :=
      isClosed_le ((hc1.pow 2).add (hc2.pow 2)) (hc0.pow 4)
    exact h1.inter (h2.inter h3)
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : EuclideanSpaceDim 3) 2)
    hclosed fun p hp ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have hnorm_sq : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  have hp0_sq : p 0 ^ 2 ≤ 1 := by nlinarith [hp.1, hp.2.1]
  have hp0_4 : p 0 ^ 4 ≤ 1 := by nlinarith [hp.1, hp.2.1, hp0_sq]
  have hle4 : ‖p‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by nlinarith [hp.2.2, hp0_sq, hp0_4]
  nlinarith [norm_nonneg p]

private theorem starConvex_cuspSolid3D :
    StarConvex ℝ ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 0, 0]) cuspSolid3D := by
  set q : EuclideanSpaceDim 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 0, 0]
  intro p hp a b ha hb hab
  have hq0 : q 0 = 1 := rfl
  have hq1 : q 1 = 0 := rfl
  have hq2 : q 2 = 0 := rfl
  have hx0 : (a • q + b • p) 0 = a + b * p 0 := by
    simp [hq0]
  have hx1 : (a • q + b • p) 1 = b * p 1 := by
    simp [hq1]
  have hx2 : (a • q + b • p) 2 = b * p 2 := by
    simp [hq2]
  refine ⟨?_, ?_, ?_⟩
  · rw [hx0]
    nlinarith [hp.1]
  · rw [hx0]
    nlinarith [hp.2.1]
  · rw [hx0, hx1, hx2]
    have hge : p 0 ≤ a + b * p 0 := by nlinarith [hp.2.1]
    have hpow4 : p 0 ^ 4 ≤ (a + b * p 0) ^ 4 :=
      pow_le_pow_left₀ hp.1 hge 4
    have hb2 : b ^ 2 ≤ 1 := by nlinarith
    have hsum_nonneg : 0 ≤ p 1 ^ 2 + p 2 ^ 2 := by positivity
    calc
      (b * p 1) ^ 2 + (b * p 2) ^ 2 = b ^ 2 * (p 1 ^ 2 + p 2 ^ 2) := by ring
      _ ≤ 1 * (p 1 ^ 2 + p 2 ^ 2) := mul_le_mul_of_nonneg_right hb2 hsum_nonneg
      _ = p 1 ^ 2 + p 2 ^ 2 := one_mul _
      _ ≤ p 0 ^ 4 := hp.2.2
      _ ≤ (a + b * p 0) ^ 4 := hpow4

private theorem volume_real_cuspSolid3D_pos :
    0 < (volume : Measure (EuclideanSpaceDim 3)).real cuspSolid3D := by
  set c : EuclideanSpaceDim 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![3 / 4, 0, 0]
  have hsub : Metric.ball c (1 / 8) ⊆ cuspSolid3D := by
    intro p hp
    rw [Metric.mem_ball, dist_eq_norm] at hp
    have hc0 : c 0 = 3 / 4 := rfl
    have hc1 : c 1 = 0 := rfl
    have hc2 : c 2 = 0 := rfl
    have hnorm_sq : (p 0 - 3 / 4) ^ 2 + p 1 ^ 2 + p 2 ^ 2 < (1 / 8 : ℝ) ^ 2 := by
      have h1 : ‖p - c‖ ^ 2 < (1 / 8 : ℝ) ^ 2 :=
        sq_lt_sq' (by linarith [norm_nonneg (p - c)]) hp
      rw [EuclideanSpace.norm_sq_eq] at h1
      simpa [Fin.sum_univ_three, hc0, hc1, hc2, Real.norm_eq_abs, sq_abs, add_assoc] using h1
    have hp0_lo : 5 / 8 < p 0 := by nlinarith
    have hp0_hi : p 0 < 7 / 8 := by nlinarith
    refine ⟨by linarith, by linarith, ?_⟩
    have hrad : p 1 ^ 2 + p 2 ^ 2 < (1 / 8 : ℝ) ^ 2 := by nlinarith
    have hp4 : (5 / 8 : ℝ) ^ 4 < p 0 ^ 4 := by
      have h2 : (5 / 8 : ℝ) ^ 2 < p 0 ^ 2 := by nlinarith
      nlinarith
    linarith [show (1 / 8 : ℝ) ^ 2 < (5 / 8 : ℝ) ^ 4 by norm_num]
  have hpos_ball : 0 < (volume : Measure (EuclideanSpaceDim 3)).real (Metric.ball c (1 / 8)) := by
    rw [volume_real_ball_eq_ballVolume (by omega) c (by norm_num)]
    exact ballVolume_pos (by norm_num)
  exact hpos_ball.trans_le (measureReal_mono hsub isCompact_cuspSolid3D.measure_lt_top.ne)

/-- **Remark on Assumption I (Counterexample in $\mathbb{R}^3$)** (`RGGHD.tex`, lines 189–190):
there exists a compact, simply connected, unit-volume region $\Omega \subset \mathbb{R}^3$
(a rescaled cusp solid of revolution) that does not satisfy **Assumption I**. -/
theorem exists_compact_unitVolume_not_satisfiesAssumptionI_three :
    ∃ Ω : Set (EuclideanSpaceDim 3),
      IsCompact Ω ∧ IsSimplyConnected Ω ∧
        (volume : Measure (EuclideanSpaceDim 3)).real Ω = 1 ∧
        ¬ SatisfiesAssumptionI 3 Ω := by
  set V₀ : ℝ := (volume : Measure (EuclideanSpaceDim 3)).real cuspSolid3D
  have hV₀_pos : 0 < V₀ := volume_real_cuspSolid3D_pos
  set α : ℝ := V₀ ^ (-(1 / 3 : ℝ))
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hV₀_pos _
  set Ω : Set (EuclideanSpaceDim 3) := α • cuspSolid3D
  refine ⟨Ω, ?_, ?_, ?_, ?_⟩
  · simpa [Ω, ← Set.image_smul] using
      isCompact_cuspSolid3D.image (continuous_const_smul α)
  · set q : EuclideanSpaceDim 3 := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 0, 0]
    have hq_mem : q ∈ cuspSolid3D := by
      change 0 ≤ q 0 ∧ q 0 ≤ 1 ∧ q 1 ^ 2 + q 2 ^ 2 ≤ q 0 ^ 4
      have hq0 : q 0 = 1 := rfl
      have hq1 : q 1 = 0 := rfl
      have hq2 : q 2 = 0 := rfl
      norm_num [hq0, hq1, hq2]
    have hstar : StarConvex ℝ (α • q) Ω := by
      intro x hx a b ha hb hab
      rcases Set.mem_smul_set.mp hx with ⟨p, hp, rfl⟩
      refine Set.mem_smul_set.mpr ⟨a • q + b • p, starConvex_cuspSolid3D hp ha hb hab, ?_⟩
      rw [smul_add, smul_comm α a q, smul_comm α b p]
    have hne : Ω.Nonempty := ⟨α • q, Set.smul_mem_smul_set hq_mem⟩
    exact hstar.isSimplyConnected hne
  · rw [Measure.real, Measure.addHaar_smul, finrank_euclideanSpace_fin]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg (α ^ 3)),
      abs_of_pos (pow_pos hα_pos 3)]
    change α ^ 3 * V₀ = 1
    dsimp [α]
    rw [← Real.rpow_natCast (V₀ ^ (-(1 / 3 : ℝ))) 3, ← Real.rpow_mul hV₀_pos.le]
    have hexp : -(1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one, inv_mul_cancel₀ hV₀_pos.ne']
  · rw [satisfiesAssumptionI_iff]
    rintro ⟨C, hC_pos, r₀, hr₀, hbound⟩
    have h0_mem : (0 : EuclideanSpaceDim 3) ∈ Ω := by
      refine Set.mem_smul_set.mpr ⟨0, ?_, smul_zero α⟩
      change (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 ≤ (0 : ℝ) ^ 4
      norm_num
    have hbox_bound : ∀ r : ℝ, 0 < r → ballRegionVolume 3 Ω 0 r ≤ 4 * r ^ 5 / α ^ 2 := by
      intro r hr
      let e := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
      let B : Set (Fin 3 → ℝ) :=
        Set.univ.pi ![Set.Icc 0 r, Set.Icc (-(r ^ 2 / α)) (r ^ 2 / α),
          Set.Icc (-(r ^ 2 / α)) (r ^ 2 / α)]
      have hsub_box : Metric.ball (0 : EuclideanSpaceDim 3) r ∩ Ω ⊆ e ⁻¹' B := by
        rintro p ⟨hp_ball, hp_Ω⟩
        rw [Metric.mem_ball, dist_zero_right] at hp_ball
        rcases Set.mem_smul_set.mp hp_Ω with ⟨w, hw, rfl⟩
        have hw_norm : ‖w‖ < r / α := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos] at hp_ball
          exact (lt_div_iff₀' hα_pos).mpr hp_ball
        have hw0_le : w 0 ≤ r / α := by
          have h0 : |w 0| ≤ ‖w‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w (0 : Fin 3)
          linarith [le_abs_self (w 0)]
        have hrad_le : w 1 ^ 2 + w 2 ^ 2 ≤ (r / α) ^ 4 :=
          hw.2.2.trans (pow_le_pow_left₀ hw.1 hw0_le 4)
        have hw1_abs : |w 1| ≤ (r / α) ^ 2 := by
          have hsq : w 1 ^ 2 ≤ ((r / α) ^ 2) ^ 2 := by nlinarith
          exact abs_le_of_sq_le_sq hsq (sq_nonneg _)
        have hw2_abs : |w 2| ≤ (r / α) ^ 2 := by
          have hsq : w 2 ^ 2 ≤ ((r / α) ^ 2) ^ 2 := by nlinarith
          exact abs_le_of_sq_le_sq hsq (sq_nonneg _)
        intro i _
        fin_cases i
        · change α * w 0 ∈ Set.Icc 0 r
          refine ⟨mul_nonneg hα_pos.le hw.1, ?_⟩
          have := mul_le_mul_of_nonneg_left hw0_le hα_pos.le
          rwa [mul_div_cancel₀ _ hα_pos.ne'] at this
        · change α * w 1 ∈ Set.Icc (-(r ^ 2 / α)) (r ^ 2 / α)
          have h1 := abs_le.mp hw1_abs
          have hmul_eq : α * (r / α) ^ 2 = r ^ 2 / α := by
            field_simp [hα_pos.ne']
          constructor
          · have := mul_le_mul_of_nonneg_left h1.1 hα_pos.le
            linarith
          · have := mul_le_mul_of_nonneg_left h1.2 hα_pos.le
            linarith
        · change α * w 2 ∈ Set.Icc (-(r ^ 2 / α)) (r ^ 2 / α)
          have h2 := abs_le.mp hw2_abs
          have hmul_eq : α * (r / α) ^ 2 = r ^ 2 / α := by
            field_simp [hα_pos.ne']
          constructor
          · have := mul_le_mul_of_nonneg_left h2.1 hα_pos.le
            linarith
          · have := mul_le_mul_of_nonneg_left h2.2 hα_pos.le
            linarith
      have hmeas_B : MeasurableSet B := by
        refine MeasurableSet.univ_pi fun i ↦ ?_
        fin_cases i <;> exact measurableSet_Icc
      have hvol_pre :
          (volume : Measure (EuclideanSpaceDim 3)) (e ⁻¹' B) =
            (volume : Measure (Fin 3 → ℝ)) B := by
        have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 3)
        rw [← hmp.map_eq, Measure.map_apply e.measurable hmeas_B]
      have hvol_B :
          (volume : Measure (Fin 3 → ℝ)) B = ENNReal.ofReal (4 * r ^ 5 / α ^ 2) := by
        change (Measure.pi fun _ : Fin 3 ↦ (volume : Measure ℝ)) B = _
        rw [Measure.pi_pi, Fin.prod_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Real.volume_Icc, sub_zero]
        have h2r : r ^ 2 / α - -(r ^ 2 / α) = 2 * r ^ 2 / α := by ring
        rw [h2r, ← ENNReal.ofReal_mul hr.le,
          ← ENNReal.ofReal_mul (mul_nonneg hr.le (by positivity))]
        congr 1
        ring
      have hfin_pre : (volume : Measure (EuclideanSpaceDim 3)) (e ⁻¹' B) ≠ ⊤ := by
        rw [hvol_pre, hvol_B]
        exact ENNReal.ofReal_ne_top
      rw [ballRegionVolume_def]
      refine (measureReal_mono hsub_box hfin_pre).trans_eq ?_
      rw [Measure.real, hvol_pre, hvol_B, ENNReal.toReal_ofReal (by positivity)]
    set r : ℝ := min (r₀ / 2) (Real.sqrt (C * Real.pi * α ^ 2 / 6))
    have hCpi_pos : 0 < C * Real.pi * α ^ 2 / 6 := by positivity
    have hr_pos : 0 < r := lt_min (half_pos hr₀) (Real.sqrt_pos.mpr hCpi_pos)
    have hr_lt : r < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀)
    have hr_sq : r ^ 2 ≤ C * Real.pi * α ^ 2 / 6 := by
      have hle : r ≤ Real.sqrt (C * Real.pi * α ^ 2 / 6) := min_le_right _ _
      have hsq := pow_le_pow_left₀ hr_pos.le hle 2
      rwa [Real.sq_sqrt hCpi_pos.le] at hsq
    have hlow := hbound hr_pos hr_lt 0 h0_mem
    have hup := hbox_bound r hr_pos
    have hcomb : C * ballVolume 3 r ≤ 4 * r ^ 5 / α ^ 2 := hlow.trans hup
    rw [ballVolume_eq_unitBallVolume_mul_pow, unitBallVolume_three] at hcomb
    have hr3_pos : 0 < r ^ 3 := pow_pos hr_pos 3
    have hα2_pos : 0 < α ^ 2 := sq_pos_of_pos hα_pos
    have hdiv : C * (4 / 3 * Real.pi) ≤ 4 * r ^ 2 / α ^ 2 := by
      have h1 : C * (4 / 3 * Real.pi) * r ^ 3 ≤ (4 * r ^ 2 / α ^ 2) * r ^ 3 := by
        calc
          C * (4 / 3 * Real.pi) * r ^ 3 = C * (4 / 3 * Real.pi * r ^ 3) := by ring
          _ ≤ 4 * r ^ 5 / α ^ 2 := hcomb
          _ = (4 * r ^ 2 / α ^ 2) * r ^ 3 := by ring
      exact le_of_mul_le_mul_right h1 hr3_pos
    have hmul := (le_div_iff₀ hα2_pos).mp hdiv
    nlinarith [Real.pi_pos]

/-! ### Part 3: Claim 1 (`\label{pro:Omega(0)}`, `RGGHD.tex`, lines 533, 546–548) -/

/-- The interior margin region
$\Omega(0) = \{x \in \Omega : \mathrm{dist}(x, \partial\Omega) \ge r\}$ from Section 3.2
(`RGGHD.tex`, line 533). -/
def interiorMarginRegion (d : ℕ) (Ω : Set (EuclideanSpaceDim d)) (r : ℝ) :
    Set (EuclideanSpaceDim d) :=
  {x ∈ Ω | r ≤ Metric.infDist x (frontier Ω)}

theorem interiorMarginRegion_def (d : ℕ) (Ω : Set (EuclideanSpaceDim d)) (r : ℝ) :
    interiorMarginRegion d Ω r = {x ∈ Ω | r ≤ Metric.infDist x (frontier Ω)} := by
  rfl

@[simp]
theorem mem_interiorMarginRegion (d : ℕ) (Ω : Set (EuclideanSpaceDim d)) (r : ℝ)
    (x : EuclideanSpaceDim d) :
    x ∈ interiorMarginRegion d Ω r ↔ x ∈ Ω ∧ r ≤ Metric.infDist x (frontier Ω) :=
  Iff.rfl

/-- If $x \in \Omega(0) = \{x \in \Omega : \mathrm{dist}(x, \partial\Omega) \ge r\}$ for a closed
region $\Omega$ and $r > 0$, then the entire open ball $B(x, r)$ lies inside $\Omega$. -/
theorem ball_subset_of_mem_interiorMarginRegion {d : ℕ} {Ω : Set (EuclideanSpaceDim d)}
    {r : ℝ} {x : EuclideanSpaceDim d} (hx : x ∈ interiorMarginRegion d Ω r)
    (hr : 0 < r) (hclosed : IsClosed Ω) :
    Metric.ball x r ⊆ Ω := by
  intro y hy
  by_contra hy_not
  have hdisj_fr : ∀ z ∈ Metric.ball x r, z ∉ frontier Ω := by
    intro z hz hfr
    have hle : Metric.infDist x (frontier Ω) ≤ dist x z := Metric.infDist_le_dist_of_mem hfr
    have hlt : dist x z < r := by
      rw [dist_comm]
      exact Metric.mem_ball.mp hz
    linarith [hx.2]
  have hcover : Metric.ball x r ⊆ interior Ω ∪ Ωᶜ := by
    intro z hz
    by_cases hzΩ : z ∈ Ω
    · left
      have hnot_fr := hdisj_fr z hz
      rw [frontier, Set.mem_sdiff, hclosed.closure_eq] at hnot_fr
      push Not at hnot_fr
      exact hnot_fr hzΩ
    · exact Or.inr hzΩ
  have hx_int : x ∈ Metric.ball x r ∩ interior Ω := by
    refine ⟨Metric.mem_ball_self hr, ?_⟩
    have hnot_fr := hdisj_fr x (Metric.mem_ball_self hr)
    rw [frontier, Set.mem_sdiff, hclosed.closure_eq] at hnot_fr
    push Not at hnot_fr
    exact hnot_fr hx.1
  have hy_compl : y ∈ Metric.ball x r ∩ Ωᶜ := ⟨hy, hy_not⟩
  have hconn : IsPreconnected (Metric.ball x r) := (convex_ball x r).isPreconnected
  rcases hconn (interior Ω) Ωᶜ isOpen_interior hclosed.isOpen_compl hcover
    ⟨x, hx_int⟩ ⟨y, hy_compl⟩ with ⟨z, _, hz_int, hz_compl⟩
  exact hz_compl (interior_subset hz_int)

/-- **Claim 1** (`\label{pro:Omega(0)}`, `RGGHD.tex`, lines 546–548):
for $d \ge 3$, any $k \in \mathbb{N}$, $\xi \in \mathbb{R}$, and any compact unit-volume region
$\Omega \subset \mathbb{R}^d$, the interior contribution
$n \int_{\Omega(0)} \psi^k_{n, r_n}(x) \, \mathrm{d}x$ vanishes as $n \to \infty$. -/
theorem claim_omega_zero {d : ℕ} (hd : 3 ≤ d) (k : ℕ) (ξ : ℝ)
    {Ω : Set (EuclideanSpaceDim d)} (hΩ : IsUnitVolumeCompactRegion d Ω) :
    Tendsto (fun n : ℕ ↦
      (n : ℝ) *
        ∫ x in interiorMarginRegion d Ω (criticalRadiusSeq d k ξ n),
          psiNodeDegree d Ω k n (criticalRadiusSeq d k ξ n) x)
      atTop (𝓝 0) := by
  have hd2 : 2 ≤ d := by omega
  have hd1 : 0 < d := by omega
  set α : ℝ := 2 * ((d : ℝ) - 1) / (d : ℝ)
  have hd_ge3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hα_gt1 : 1 < α := by
    dsimp [α]
    rw [one_lt_div (by linarith)]
    linarith
  set γ : ℝ := (α + 1) / 2
  have hγ_gt1 : 1 < γ := by dsimp [γ]; linarith
  have hγ_lt_α : γ < α := by dsimp [γ]; linarith
  have hα_pos : 0 < α := by linarith
  have hγ_sub_pos : 0 < γ - 1 := by linarith
  let M : ℝ := (2 * α) ^ k / (k ! : ℝ)
  have hlog_div_rpow :
      Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ k / (n : ℝ) ^ (γ - 1)) atTop (𝓝 0) := by
    have hreal : Tendsto (fun x : ℝ ↦ Real.log x ^ k / x ^ (γ - 1)) atTop (𝓝 0) := by
      by_cases hk : k = 0
      · subst hk
        have h0 : Tendsto (fun x : ℝ ↦ (1 : ℝ) / x ^ (γ - 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hγ_sub_pos)
        exact h0.congr fun x ↦ by simp
      · have h1 := isLittleO_log_rpow_atTop
          (show (0 : ℝ) < (γ - 1) / ((k + 1 : ℕ) : ℝ) by positivity)
        have hbase :
            Tendsto (fun x : ℝ ↦ Real.log x / x ^ ((γ - 1) / ((k + 1 : ℕ) : ℝ))) atTop (𝓝 0) :=
          h1.tendsto_div_nhds_zero
        have hle_zero :
            Tendsto (fun x : ℝ ↦ (Real.log x / x ^ ((γ - 1) / ((k + 1 : ℕ) : ℝ))) ^ k)
              atTop (𝓝 0) := by
          simpa [zero_pow hk] using hbase.pow k
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hle_zero ?_ ?_
        · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
          exact div_nonneg (pow_nonneg (Real.log_nonneg hx) k)
            (Real.rpow_nonneg (by linarith) _)
        · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
          have hx_pos : 0 < x := by linarith
          rw [div_pow, ← Real.rpow_natCast (x ^ ((γ - 1) / ((k + 1 : ℕ) : ℝ))) k,
            ← Real.rpow_mul hx_pos.le]
          refine div_le_div_of_nonneg_left (pow_nonneg (Real.log_nonneg hx) k)
            (Real.rpow_pos_of_pos hx_pos _) ?_
          refine Real.rpow_le_rpow_of_exponent_le hx ?_
          have hk_lt : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
          have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          calc
            (γ - 1) / ((k + 1 : ℕ) : ℝ) * (k : ℝ)
              ≤ (γ - 1) / ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_left hk_lt (div_nonneg hγ_sub_pos.le hk1_pos.le)
            _ = γ - 1 := div_mul_cancel₀ _ hk1_pos.ne'
    exact hreal.comp tendsto_natCast_atTop_atTop
  have hupper_zero :
      Tendsto (fun n : ℕ ↦ M * ((Real.log (n : ℝ)) ^ k / (n : ℝ) ^ (γ - 1))) atTop (𝓝 0) := by
    simpa using hlog_div_rpow.const_mul M
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_zero ?_ ?_
  · refine Eventually.of_forall fun n ↦ mul_nonneg (Nat.cast_nonneg n) ?_
    exact setIntegral_nonneg_of_ae (Eventually.of_forall fun x ↦ psiNodeDegree_nonneg d Ω k n _ x)
  · have hratio := tendsto_criticalRadiusLogNum_div_log d k ξ
    have hlo_ev : ∀ᶠ n : ℕ in atTop, γ / α < criticalRadiusLogNum d k ξ n / Real.log (n : ℝ) :=
      hratio.eventually (lt_mem_nhds ((div_lt_one hα_pos).mpr hγ_lt_α))
    have hhi_ev : ∀ᶠ n : ℕ in atTop, criticalRadiusLogNum d k ξ n / Real.log (n : ℝ) < 2 :=
      hratio.eventually (gt_mem_nhds (by norm_num))
    filter_upwards [eventually_gt_atTop 1, hlo_ev, hhi_ev] with n hn hlo hhi
    have hn_pos : 0 < n := by omega
    have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
    have hL_ge : γ / α * Real.log (n : ℝ) < criticalRadiusLogNum d k ξ n :=
      (lt_div_iff₀ hlog_pos).mp hlo
    have hL_le : criticalRadiusLogNum d k ξ n < 2 * Real.log (n : ℝ) :=
      (div_lt_iff₀ hlog_pos).mp hhi
    have hL_pos : 0 < criticalRadiusLogNum d k ξ n :=
      (mul_pos (div_pos (by linarith) hα_pos) hlog_pos).trans hL_ge
    set r : ℝ := criticalRadiusSeq d k ξ n
    have hr_pos : 0 < r := criticalRadiusSeq_pos hd2 hn_pos hL_pos
    have hmeas_S : MeasurableSet (interiorMarginRegion d Ω r) := by
      have hclosed_S : IsClosed (interiorMarginRegion d Ω r) :=
        hΩ.isCompact.isClosed.inter
          (isClosed_le continuous_const (Metric.continuous_infDist_pt (frontier Ω)))
      exact hclosed_S.measurableSet
    have hnV : (n : ℝ) * ballVolume d r = α * criticalRadiusLogNum d k ξ n := by
      rw [ballVolume_eq_unitBallVolume_mul_pow, criticalRadiusSeq_pow_d hd2 hn_pos hL_pos,
        criticalRadiusDenomCoeff_def]
      dsimp [α]
      have hd0 : (d : ℝ) ≠ 0 := by linarith
      have hdm1 : (d : ℝ) - 1 ≠ 0 := by linarith
      have hv_ne : unitBallVolume d ≠ 0 := unitBallVolume_ne_zero d
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
      field_simp [hd0, hdm1, hv_ne, hn_ne]
    set c_val : ℝ :=
      (α * criticalRadiusLogNum d k ξ n) ^ k *
        Real.exp (-(α * criticalRadiusLogNum d k ξ n)) / (k ! : ℝ)
    have hcongr :
        (∫ x in interiorMarginRegion d Ω r, psiNodeDegree d Ω k n r x) =
          ∫ _x in interiorMarginRegion d Ω r, c_val := by
      refine setIntegral_congr_fun hmeas_S fun x hx ↦ ?_
      have hsub := ball_subset_of_mem_interiorMarginRegion hx hr_pos hΩ.isCompact.isClosed
      have hvol_eq : ballRegionVolume d Ω x r = ballVolume d r := by
        rw [ballRegionVolume_def, Set.inter_eq_left.mpr hsub,
          volume_real_ball_eq_ballVolume hd1 x hr_pos.le]
      rw [psiNodeDegree_def, hvol_eq, hnV]
    rw [hcongr, setIntegral_const, smul_eq_mul]
    have hvol_le_one :
        (volume : Measure (EuclideanSpaceDim d)).real (interiorMarginRegion d Ω r) ≤ 1 := by
      rw [← hΩ.volume_eq_one]
      exact measureReal_mono (fun _ hx ↦ hx.1) hΩ.isCompact.measure_lt_top.ne
    have hc_nonneg : 0 ≤ c_val := by
      dsimp [c_val]
      positivity
    have hstep1 :
        (n : ℝ) *
            ((volume : Measure (EuclideanSpaceDim d)).real (interiorMarginRegion d Ω r) * c_val) ≤
          (n : ℝ) * c_val := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
      calc
        (volume : Measure (EuclideanSpaceDim d)).real (interiorMarginRegion d Ω r) * c_val
          ≤ 1 * c_val := mul_le_mul_of_nonneg_right hvol_le_one hc_nonneg
        _ = c_val := one_mul c_val
    refine hstep1.trans ?_
    have hαL_ge : γ * Real.log (n : ℝ) ≤ α * criticalRadiusLogNum d k ξ n := by
      have := mul_le_mul_of_nonneg_left hL_ge.le hα_pos.le
      rwa [← mul_assoc, mul_div_cancel₀ _ hα_pos.ne'] at this
    have hαL_le : α * criticalRadiusLogNum d k ξ n ≤ 2 * α * Real.log (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hL_le.le hα_pos.le
      linarith
    have hexp_le :
        Real.exp (-(α * criticalRadiusLogNum d k ξ n)) ≤ (n : ℝ) ^ (-γ) := by
      have h1 : Real.exp (-(α * criticalRadiusLogNum d k ξ n)) ≤
          Real.exp (-(γ * Real.log (n : ℝ))) :=
        Real.exp_le_exp.mpr (neg_le_neg hαL_ge)
      refine h1.trans_eq ?_
      rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < (n : ℝ))]
      ring_nf
    have hpow_le :
        (α * criticalRadiusLogNum d k ξ n) ^ k ≤ (2 * α) ^ k * (Real.log (n : ℝ)) ^ k := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg hα_pos.le hL_pos.le) hαL_le k
    have hprod_le :
        c_val ≤ M * ((Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-γ)) := by
      dsimp [c_val, M]
      have hnum :=
        mul_le_mul hpow_le hexp_le (Real.exp_pos _).le (by positivity)
      have hdiv := div_le_div_of_nonneg_right hnum (Nat.cast_nonneg (k !))
      refine hdiv.trans_eq ?_
      ring
    have hmul_n := mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg n)
    refine hmul_n.trans_eq ?_
    have hn_rpow : (n : ℝ) * (n : ℝ) ^ (-γ) = ((n : ℝ) ^ (γ - 1))⁻¹ := by
      have hn_rpos : (0 : ℝ) < (n : ℝ) := by linarith
      calc
        (n : ℝ) * (n : ℝ) ^ (-γ) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-γ) := by
          rw [Real.rpow_one]
        _ = (n : ℝ) ^ (1 + -γ) := (Real.rpow_add hn_rpos 1 (-γ)).symm
        _ = (n : ℝ) ^ (-(γ - 1)) := by ring_nf
        _ = ((n : ℝ) ^ (γ - 1))⁻¹ := Real.rpow_neg hn_rpos.le (γ - 1)
    calc
      (n : ℝ) * (M * ((Real.log (n : ℝ)) ^ k * (n : ℝ) ^ (-γ)))
        = M * ((Real.log (n : ℝ)) ^ k * ((n : ℝ) * (n : ℝ) ^ (-γ))) := by ring
      _ = M * ((Real.log (n : ℝ)) ^ k / (n : ℝ) ^ (γ - 1)) := by
        rw [hn_rpow, div_eq_mul_inv]

/-! ### Part 4: Graph-Theoretic Critical Radii and Measurability -/

/-- Any $m$-vertex-connected finite graph has minimum vertex degree at least $m$
(`RGGHD.tex`, lines 120–126). -/
theorem le_minDegree_of_isVertexConnected {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} (h : G.IsVertexConnected m) :
    m ≤ G.minDegree := by
  by_cases hm : m = 0
  · subst hm
    exact Nat.zero_le _
  · have hcard : 1 < Fintype.card V := by
      have h1 := h.add_one_le_natCard
      rw [Nat.card_eq_fintype_card] at h1
      omega
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hcard
    have hle : (m : ℕ∞) ≤ (G.minDegree : ℕ∞) := h.isEdgeConnected.le_minDegree
    exact Nat.cast_le.mp hle

private theorem exists_nonneg_geometricGraph_eq_top {V X : Type*} [Finite V]
    [PseudoMetricSpace X] (Ψ : V → X) :
    ∃ R : ℝ, 0 ≤ R ∧ SimpleGraph.geometricGraph Ψ R = ⊤ := by
  have := Fintype.ofFinite V
  refine ⟨∑ p : V × V, dist (Ψ p.1) (Ψ p.2),
    Finset.sum_nonneg fun _ _ ↦ dist_nonneg, ?_⟩
  ext u v
  rw [SimpleGraph.geometricGraph_adj, SimpleGraph.top_adj]
  refine ⟨fun h ↦ h.1, fun huv ↦ ⟨huv, ?_⟩⟩
  exact Finset.single_le_sum (f := fun p : V × V ↦ dist (Ψ p.1) (Ψ p.2))
    (fun _ _ ↦ dist_nonneg) (Finset.mem_univ (u, v))

private theorem exists_gt_geometricGraph_eq {V X : Type*} [Finite V]
    [PseudoMetricSpace X] (Ψ : V → X) (r : ℝ) :
    ∃ s₀ > r, ∀ s, r ≤ s → s < s₀ →
      SimpleGraph.geometricGraph Ψ s = SimpleGraph.geometricGraph Ψ r := by
  classical
  have := Fintype.ofFinite V
  let S : Finset ℝ :=
    ((Finset.univ : Finset (V × V)).image (fun p ↦ dist (Ψ p.1) (Ψ p.2))).filter (r < ·)
  by_cases hS : S.Nonempty
  · refine ⟨S.min' hS, (Finset.mem_filter.mp (S.min'_mem hS)).2, fun s hrs hss₀ ↦ ?_⟩
    ext u v
    rw [SimpleGraph.geometricGraph_adj, SimpleGraph.geometricGraph_adj]
    refine and_congr_right fun _ ↦ ⟨fun hle ↦ ?_, fun hle ↦ hle.trans hrs⟩
    by_contra hgt
    push Not at hgt
    have hmem : dist (Ψ u) (Ψ v) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(u, v), Finset.mem_univ _, rfl⟩, hgt⟩
    have hmin := S.min'_le _ hmem
    linarith
  · refine ⟨r + 1, by linarith, fun s hrs _ ↦ ?_⟩
    ext u v
    rw [SimpleGraph.geometricGraph_adj, SimpleGraph.geometricGraph_adj]
    refine and_congr_right fun _ ↦ ⟨fun _ ↦ ?_, fun hle ↦ hle.trans hrs⟩
    by_contra hgt
    push Not at hgt
    have hmem : dist (Ψ u) (Ψ v) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(u, v), Finset.mem_univ _, rfl⟩, hgt⟩
    exact hS ⟨_, hmem⟩

private theorem minDegree_mono {V : Type*} [Fintype V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hGH : G ≤ H) :
    G.minDegree ≤ H.minDegree := by
  by_cases hV : Nonempty V
  · rcases H.exists_minimal_degree_vertex with ⟨v, hv⟩
    rw [hv]
    refine (G.minDegree_le_degree v).trans ?_
    rw [SimpleGraph.degree, SimpleGraph.degree]
    exact Finset.card_le_card fun w hw ↦
      (SimpleGraph.mem_neighborFinset H v w).mpr
        (hGH ((SimpleGraph.mem_neighborFinset G v w).mp hw))
  · have : IsEmpty V := not_nonempty_iff.mp hV
    simp [SimpleGraph.minDegree]

private theorem isVertexConnected_top_of_le_card {V : Type*} [Fintype V] {m : ℕ}
    (hm : m + 1 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).IsVertexConnected m := by
  rw [SimpleGraph.isVertexConnected_def]
  refine ⟨?_, fun u v ↦ ?_⟩
  · rw [ENat.card_eq_coe_fintype_card]
    exact_mod_cast hm
  · by_cases huv : u = v
    · subst huv
      exact SimpleGraph.IsVertexReachable.rfl
    · have hadj : (⊤ : SimpleGraph V).Adj u v := by simp [huv]
      exact hadj.isVertexReachable

private theorem isVertexConnected_mono {V : Type*} {G H : SimpleGraph V} {k : ℕ∞}
    (hGH : G ≤ H) (h : G.IsVertexConnected k) : H.IsVertexConnected k := by
  rw [SimpleGraph.isVertexConnected_def] at h ⊢
  exact ⟨h.1, fun u v ↦ (h.2 u v).mono hGH⟩

/-- Exact threshold characterization for the minimum-degree critical radius
$\rho(\Psi; \delta \ge m)$ (`RGGHD.tex`, lines 125–126): for $r \ge 0$ and $m < |V|$,
$\rho(\Psi; \delta \ge m) \le r \iff \delta(G(\Psi, r)) \ge m$. -/
theorem minDegreeCriticalRadius_le_iff {V X : Type*} [Fintype V]
    [PseudoMetricSpace X] (Ψ : V → X) {m : ℕ} {r : ℝ} (hr : 0 ≤ r) (hm : m < Fintype.card V) :
    minDegreeCriticalRadius Ψ m ≤ r ↔ m ≤ (SimpleGraph.geometricGraph Ψ r).minDegree := by
  classical
  set A : Set ℝ := {s : ℝ | 0 ≤ s ∧ m ≤ (SimpleGraph.geometricGraph Ψ s).minDegree}
  have hbdd : BddBelow A := ⟨0, fun _ hs ↦ hs.1⟩
  have hne : A.Nonempty := by
    rcases exists_nonneg_geometricGraph_eq_top Ψ with ⟨R, hR0, hRtop⟩
    refine ⟨R, hR0, ?_⟩
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    rcases (SimpleGraph.geometricGraph Ψ R).exists_minimal_degree_vertex with ⟨v, hv⟩
    have hdeg_eq : (SimpleGraph.geometricGraph Ψ R).degree v = Fintype.card V - 1 := by
      have hcard :
          (SimpleGraph.geometricGraph Ψ R).neighborFinset v = Finset.univ.erase v := by
        ext w
        simp [SimpleGraph.mem_neighborFinset, hRtop, ne_comm]
      rw [SimpleGraph.degree, hcard, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    rw [hv, hdeg_eq]
    omega
  rw [minDegreeCriticalRadius_def]
  constructor
  · intro hsInf
    rcases exists_gt_geometricGraph_eq Ψ r with ⟨s₀, hs₀, heq⟩
    rcases exists_lt_of_csInf_lt hne (hsInf.trans_lt hs₀) with ⟨s, hsA, hss₀⟩
    have hmax_ge : r ≤ max s r := le_max_right s r
    have hmax_lt : max s r < s₀ := max_lt hss₀ hs₀
    have hle_G : SimpleGraph.geometricGraph Ψ s ≤ SimpleGraph.geometricGraph Ψ r := by
      rw [← heq (max s r) hmax_ge hmax_lt]
      exact SimpleGraph.geometricGraph_mono Ψ (le_max_left s r)
    exact hsA.2.trans (minDegree_mono hle_G)
  · intro hdeg
    exact csInf_le hbdd ⟨hr, hdeg⟩

/-- Exact threshold characterization for the $m$-connectivity critical radius
$\rho(\Psi; \kappa \ge m)$ (`RGGHD.tex`, lines 124–125): for $r \ge 0$ and $m + 1 \le |V|$,
$\rho(\Psi; \kappa \ge m) \le r \iff G(\Psi, r)$ is $m$-vertex-connected. -/
theorem vertexConnectivityCriticalRadius_le_iff {V X : Type*} [Fintype V]
    [PseudoMetricSpace X] (Ψ : V → X) {m : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (hm : m + 1 ≤ Fintype.card V) :
    vertexConnectivityCriticalRadius Ψ m ≤ r ↔
      (SimpleGraph.geometricGraph Ψ r).IsVertexConnected m := by
  set B : Set ℝ := {s : ℝ | 0 ≤ s ∧ (SimpleGraph.geometricGraph Ψ s).IsVertexConnected m}
  have hbdd : BddBelow B := ⟨0, fun _ hs ↦ hs.1⟩
  have hne : B.Nonempty := by
    rcases exists_nonneg_geometricGraph_eq_top Ψ with ⟨R, hR0, hRtop⟩
    refine ⟨R, hR0, ?_⟩
    rw [hRtop]
    exact isVertexConnected_top_of_le_card hm
  rw [vertexConnectivityCriticalRadius_def]
  constructor
  · intro hsInf
    rcases exists_gt_geometricGraph_eq Ψ r with ⟨s₀, hs₀, heq⟩
    rcases exists_lt_of_csInf_lt hne (hsInf.trans_lt hs₀) with ⟨s, hsB, hss₀⟩
    have hmax_ge : r ≤ max s r := le_max_right s r
    have hmax_lt : max s r < s₀ := max_lt hss₀ hs₀
    have hle_G : SimpleGraph.geometricGraph Ψ s ≤ SimpleGraph.geometricGraph Ψ r := by
      rw [← heq (max s r) hmax_ge hmax_lt]
      exact SimpleGraph.geometricGraph_mono Ψ (le_max_left s r)
    exact isVertexConnected_mono hle_G hsB.2
  · intro hconn
    exact csInf_le hbdd ⟨hr, hconn⟩

/-- Monotonicity between the two critical radii (`RGGHD.tex`, line 738): for $m + 1 \le |V|$,
$\rho(\Psi; \delta \ge m) \le \rho(\Psi; \kappa \ge m)$. -/
theorem minDegreeCriticalRadius_le_vertexConnectivityCriticalRadius {V X : Type*} [Fintype V]
    [PseudoMetricSpace X] (Ψ : V → X) {m : ℕ} (hm : m + 1 ≤ Fintype.card V) :
    minDegreeCriticalRadius Ψ m ≤ vertexConnectivityCriticalRadius Ψ m := by
  rw [minDegreeCriticalRadius_def, vertexConnectivityCriticalRadius_def]
  refine csInf_le_csInf ⟨0, fun _ hs ↦ hs.1⟩ ?_ ?_
  · rcases exists_nonneg_geometricGraph_eq_top Ψ with ⟨R, hR0, hRtop⟩
    exact ⟨R, hR0, hRtop ▸ isVertexConnected_top_of_le_card hm⟩
  · rintro r ⟨hr0, hconn⟩
    exact ⟨hr0, le_minDegree_of_isVertexConnected hconn⟩

private theorem measurableSet_geometricGraph_prop (d n : ℕ) (r : ℝ)
    (P : SimpleGraph (Fin n) → Prop) :
    MeasurableSet {Ψ : Fin n → EuclideanSpaceDim d | P (SimpleGraph.geometricGraph Ψ r)} := by
  classical
  have : Finite (SimpleGraph (Fin n)) :=
    Finite.of_injective (fun G : SimpleGraph (Fin n) ↦ G.Adj) fun _ _ h ↦ SimpleGraph.ext h
  have : Countable (SimpleGraph (Fin n)) := Finite.to_countable
  have heq :
      {Ψ : Fin n → EuclideanSpaceDim d | P (SimpleGraph.geometricGraph Ψ r)} =
        ⋃ (G : SimpleGraph (Fin n)) (_ : P G),
          {Ψ : Fin n → EuclideanSpaceDim d | SimpleGraph.geometricGraph Ψ r = G} := by
    ext Ψ
    simp
  rw [heq]
  refine MeasurableSet.iUnion fun G ↦ MeasurableSet.iUnion fun _ ↦ ?_
  have hfib :
      {Ψ : Fin n → EuclideanSpaceDim d | SimpleGraph.geometricGraph Ψ r = G} =
        ⋂ (u : Fin n) (v : Fin n),
          {Ψ : Fin n → EuclideanSpaceDim d |
            (u ≠ v ∧ dist (Ψ u) (Ψ v) ≤ r) ↔ G.Adj u v} := by
    ext Ψ
    simp [SimpleGraph.ext_iff, funext_iff, SimpleGraph.geometricGraph_adj]
  rw [hfib]
  refine MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun v ↦ ?_
  have hdist_closed :
      IsClosed {Ψ : Fin n → EuclideanSpaceDim d | dist (Ψ u) (Ψ v) ≤ r} :=
    isClosed_le ((continuous_apply u).dist (continuous_apply v)) continuous_const
  by_cases huv : u = v
  · subst huv
    have hset :
        {Ψ : Fin n → EuclideanSpaceDim d | (u ≠ u ∧ dist (Ψ u) (Ψ u) ≤ r) ↔ G.Adj u u} =
          Set.univ := by
      ext Ψ
      simp
    rw [hset]
    exact MeasurableSet.univ
  · by_cases hadj : G.Adj u v
    · have hset :
          {Ψ : Fin n → EuclideanSpaceDim d | (u ≠ v ∧ dist (Ψ u) (Ψ v) ≤ r) ↔ G.Adj u v} =
            {Ψ : Fin n → EuclideanSpaceDim d | dist (Ψ u) (Ψ v) ≤ r} := by
        ext Ψ
        simp [huv, hadj]
      rw [hset]
      exact hdist_closed.measurableSet
    · have hset :
          {Ψ : Fin n → EuclideanSpaceDim d | (u ≠ v ∧ dist (Ψ u) (Ψ v) ≤ r) ↔ G.Adj u v} =
            {Ψ : Fin n → EuclideanSpaceDim d | dist (Ψ u) (Ψ v) ≤ r}ᶜ := by
        ext Ψ
        simp [huv, hadj]
      rw [hset]
      exact hdist_closed.measurableSet.compl

/-- Measurability of the event $\{\rho(\Psi; \delta \ge m) \le r\}$ for $m < n$ and $r \ge 0$. -/
theorem measurableSet_minDegreeCriticalRadius_le (d n m : ℕ) (hm : m < n) {r : ℝ}
    (hr : 0 ≤ r) :
    MeasurableSet {Ψ : Fin n → EuclideanSpaceDim d | minDegreeCriticalRadius Ψ m ≤ r} := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have heq :
      {Ψ : Fin n → EuclideanSpaceDim d | minDegreeCriticalRadius Ψ m ≤ r} =
        {Ψ : Fin n → EuclideanSpaceDim d |
          ∀ v : Fin n, m ≤ Nat.card ((SimpleGraph.geometricGraph Ψ r).neighborSet v)} := by
    ext Ψ
    simp only [Set.mem_ofPred_eq]
    rw [minDegreeCriticalRadius_le_iff Ψ hr (by simpa using hm)]
    constructor
    · intro hmin v
      rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
      exact hmin.trans ((SimpleGraph.geometricGraph Ψ r).minDegree_le_degree v)
    · intro hdeg
      rcases (SimpleGraph.geometricGraph Ψ r).exists_minimal_degree_vertex with ⟨v, hv⟩
      rw [hv]
      have hcard := hdeg v
      rwa [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree] at hcard
  rw [heq]
  exact measurableSet_geometricGraph_prop d n r
    (fun G ↦ ∀ v : Fin n, m ≤ Nat.card (G.neighborSet v))

/-- Measurability of the event $\{\rho(\Psi; \kappa \ge m) \le r\}$ for $m < n$ and $r \ge 0$. -/
theorem measurableSet_vertexConnectivityCriticalRadius_le (d n m : ℕ) (hm : m < n) {r : ℝ}
    (hr : 0 ≤ r) :
    MeasurableSet
      {Ψ : Fin n → EuclideanSpaceDim d | vertexConnectivityCriticalRadius Ψ m ≤ r} := by
  have heq :
      {Ψ : Fin n → EuclideanSpaceDim d | vertexConnectivityCriticalRadius Ψ m ≤ r} =
        {Ψ : Fin n → EuclideanSpaceDim d |
          (SimpleGraph.geometricGraph Ψ r).IsVertexConnected m} := by
    ext Ψ
    exact vertexConnectivityCriticalRadius_le_iff Ψ hr (by simpa using hm)
  rw [heq]
  exact measurableSet_geometricGraph_prop d n r (fun G ↦ G.IsVertexConnected m)

/-- If a configuration $\Psi$ on $n$ points ($k + 1 < n$) contains an isolated vertex at radius
$r \ge 0$, then $\rho(\Psi; \delta \ge k + 1) > r$. -/
theorem exists_isolated_implies_not_minDegreeCriticalRadius_le {d n k : ℕ} (hkn : k + 1 < n)
    {r : ℝ} (hr : 0 ≤ r) (Ψ : Fin n → EuclideanSpaceDim d)
    (hiso : ∃ i : Fin n, ∀ j : Fin n, j ≠ i → r < dist (Ψ i) (Ψ j)) :
    ¬ minDegreeCriticalRadius Ψ (k + 1) ≤ r := by
  rw [minDegreeCriticalRadius_le_iff Ψ hr (by simpa using hkn)]
  rcases hiso with ⟨i, hi⟩
  have hdeg0 : (SimpleGraph.geometricGraph Ψ r).degree i = 0 := by
    rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro j hj
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.geometricGraph_adj] at hj
    linarith [hi j hj.1.symm]
  have hmin0 : (SimpleGraph.geometricGraph Ψ r).minDegree = 0 :=
    Nat.eq_zero_of_le_zero (hdeg0 ▸ (SimpleGraph.geometricGraph Ψ r).minDegree_le_degree i)
  omega

/-- If a configuration $\Psi$ on $n$ points ($k + 1 < n$) contains an isolated vertex at radius
$r \ge 0$, then $\rho(\Psi; \kappa \ge k + 1) > r$. -/
theorem exists_isolated_implies_not_vertexConnectivityCriticalRadius_le {d n k : ℕ}
    (hkn : k + 1 < n) {r : ℝ} (hr : 0 ≤ r) (Ψ : Fin n → EuclideanSpaceDim d)
    (hiso : ∃ i : Fin n, ∀ j : Fin n, j ≠ i → r < dist (Ψ i) (Ψ j)) :
    ¬ vertexConnectivityCriticalRadius Ψ (k + 1) ≤ r := by
  intro hle
  have hmono := minDegreeCriticalRadius_le_vertexConnectivityCriticalRadius Ψ (m := k + 1)
    (by simpa using hkn)
  exact exists_isolated_implies_not_minDegreeCriticalRadius_le hkn hr Ψ hiso (hmono.trans hle)

end Papers.arxiv_2507_11879
