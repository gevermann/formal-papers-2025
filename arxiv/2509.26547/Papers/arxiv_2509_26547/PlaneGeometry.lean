module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xavier Tolsa, "Riesz transforms and the
   BAUPP and BWGL criteria for uniform rectifiability", arXiv:2509.26547v1,
   https://arxiv.org/abs/2509.26547v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_26547.PlaneCounting

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Two-Cylinder Geometric Pair for arXiv:2509.26547

Orthogonal horizontal alignment, pigeonhole-separated inner cylinder faces, thin-boundary radius
selection, and two-sided Ahlfors–David regular measure bounds for the top and bottom cylinders
$P_t, P_b$ in Xavier Tolsa's paper *Riesz transforms and the BAUPP and BWGL criteria for uniform
rectifiability* (`arXiv:2509.26547`, Section 2).

## Main declarations

* `Papers.«arxiv-2509.26547».CylinderPair`: bundled geometric and measure-theoretic data for
  the thin-boundary top and bottom cylinders $(P_t, P_b)$ at a plateau ancestor cube $Q^{(j)}$.
* `Papers.«arxiv-2509.26547».CylinderPair.r_pos` and
  `Papers.«arxiv-2509.26547».CylinderPair.four_ball_ancestor_j_subset_ball_ancestor_add`:
  positivity of the thin-boundary cylinder radius and geometric ball containment
  $2B_{Q^{(j)}} \subseteq B_{Q^{(j+N)}}$.
* `Papers.«arxiv-2509.26547».exists_cylinderPair`: existence of $(P_t, P_b)$ for every
  filtered bad cube $Q \in \mathcal{B}_m^*(\delta)$ when $m \ge (C_1(n, C) + 1)(N + 1)$ and
  $\varepsilon_0 > 0$ is sufficiently small.

## Source correspondence

* `BAUP-BWGL.tex` (`arXiv:2509.26547`, Section 2 lines 401–433).

## Formalization notes

See `README.md#formalization-notes` (Items 2 and 4): `exists_cylinderPair` uses the
single-plane `IsBWGLAt` condition and translates $L_t, L_b$ by $2 \varepsilon_1 \ell(Q^{(j+N)})$
(replacing $\varepsilon \ell(Q^{(j)})$ at line 406).
-/

public section

open Set Filter Metric MeasureTheory Measure
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_26547

private lemma cube_ball_eq {m : ℕ} {E : Set (EuclideanSpace ℝ (Fin m))}
    {D : DavidSemmesLattice m E} (Q : D.Cube) :
    Q.ball = Metric.ball Q.center (2 * Q.sideLength) := rfl

/-! ### 1. Pigeonhole Inner-Face Heights and Cylinder Measure Bounds -/

section CylinderHelpers

private lemma exists_pigeonhole_gap_height {H : Finset ℝ} {K : ℕ} (hH : H.card ≤ K)
    (z_top : ℝ) {h_step : ℝ} (hh : 0 < h_step) :
    ∃ z' ∈ Set.Icc (z_top - 6 * h_step) (z_top - 3 * h_step),
      ∀ z ∈ H, (3 / (2 * (K + 1 : ℝ))) * h_step ≤ |z - z'| := by
  classical
  let M : ℕ := K + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos K)
  let w : ℝ := 3 * h_step / (2 * (M : ℝ))
  have hw_pos : 0 < w := by positivity
  let c : Fin M → ℝ := fun i ↦ z_top - 6 * h_step + (2 * (i : ℝ) + 1) * w
  let bad : Finset (Fin M) := Finset.univ.filter fun i ↦ ∃ z ∈ H, |z - c i| < w
  have hex_g : ∀ i : Fin M, ∃ z : ℝ, i ∈ bad → z ∈ H ∧ |z - c i| < w := fun i ↦
    if hi : i ∈ bad then let ⟨z, hzH, hzc⟩ := (Finset.mem_filter.mp hi).2; ⟨z, fun _ ↦ ⟨hzH, hzc⟩⟩
    else ⟨0, fun h ↦ (hi h).elim⟩
  choose g hg using hex_g
  have hg_inj : Set.InjOn g (↑bad : Set (Fin M)) := by
    intro i₁ hi₁ i₂ hi₂ hgeq
    by_contra hne
    have hi_ne : (i₁ : ℕ) ≠ (i₂ : ℕ) := fun h ↦ hne (Fin.ext h)
    have hdiff_ge : 1 ≤ |(i₁ : ℝ) - (i₂ : ℝ)| := by
      rcases lt_or_gt_of_ne hi_ne with hlt | hgt
      · have h1 : (i₁ : ℝ) + 1 ≤ (i₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have h1 : (i₂ : ℝ) + 1 ≤ (i₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        rw [abs_of_pos (by linarith)]; linarith
    have hc_sep : 2 * w ≤ |c i₁ - c i₂| := by
      have heq : c i₁ - c i₂ = 2 * ((i₁ : ℝ) - (i₂ : ℝ)) * w := by dsimp [c]; ring
      rw [heq, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hw_pos]
      nlinarith
    have h1 : |g i₂ - c i₁| < w := by rw [← hgeq]; exact (hg i₁ (Finset.mem_coe.mp hi₁)).2
    have h2 : |g i₂ - c i₂| < w := (hg i₂ (Finset.mem_coe.mp hi₂)).2
    have htri : |c i₁ - c i₂| ≤ |g i₂ - c i₁| + |g i₂ - c i₂| := by
      have : c i₁ - c i₂ = (g i₂ - c i₂) - (g i₂ - c i₁) := by ring
      rw [this]; exact (abs_sub (g i₂ - c i₂) (g i₂ - c i₁)).trans_eq (add_comm _ _)
    linarith only [hc_sep, htri, h1, h2]
  have hbad_lt : bad.card < M := by
    calc bad.card = (bad.image g).card := (Finset.card_image_of_injOn hg_inj).symm
      _ ≤ H.card := Finset.card_le_card fun x hx ↦ by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
          exact (hg i hi).1
      _ ≤ K := hH
      _ < M := Nat.lt_succ_self K
  have hnot_univ : bad ≠ Finset.univ := fun h ↦ by
    rw [h, Finset.card_univ, Fintype.card_fin] at hbad_lt; exact lt_irrefl M hbad_lt
  obtain ⟨i₀, hi₀_not⟩ :=
    Finset.exists_of_ssubset (Finset.ssubset_univ_iff.mpr hnot_univ)
  have hi₀_good : ∀ z ∈ H, w ≤ |z - c i₀| := fun z hzH ↦ by
    by_contra! hlt
    exact hi₀_not.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, z, hzH, hlt⟩)
  have hi₀_ge : (0 : ℝ) ≤ (i₀ : ℝ) := Nat.cast_nonneg _
  have hi₀_le : (i₀ : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast i₀.isLt
  have hMw : 2 * (M : ℝ) * w = 3 * h_step := by dsimp [w]; field_simp [hM_pos.ne']
  refine ⟨c i₀, ⟨by dsimp [c]; nlinarith, by dsimp [c]; nlinarith⟩,
    fun z hzH ↦ (hi₀_good z hzH).trans_eq' (by dsimp [w, M]; push_cast; ring)⟩

private lemma measure_map_linearIsometryEquiv_hasUpperGrowth {n : ℕ} {A : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))} (hμ : HasUpperGrowth n A μ)
    (Φ : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    HasUpperGrowth n A (Measure.map Φ μ) := by
  refine ⟨hμ.1, fun x r hr ↦ ?_⟩
  rw [Measure.map_apply Φ.continuous.measurable measurableSet_ball]
  have hpre : Φ ⁻¹' Metric.ball x r = Metric.ball (Φ.symm x) r := by
    ext y; simp only [mem_preimage, Metric.mem_ball]
    rw [← Φ.dist_map y (Φ.symm x), Φ.apply_symm_apply]
  rw [hpre]; exact hμ.2 (Φ.symm x) r hr

private lemma cylinder_measure_real_bounds {n : ℕ} {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (hμ : IsADRegularMeasureWith n C μ)
    (Φ : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)))
    {x_j : EuclideanSpace ℝ (Fin (n + 1))} {s_j r h_step z₀ : ℝ}
    (hs_j : 0 < s_j) (hr_lo : (5 / 8 : ℝ) * s_j ≤ r)
    (hh_pos : 0 < h_step) (hh_le : 2 * h_step ≤ r / 2)
    (hr_diam : ENNReal.ofReal r ≤ Metric.ediam μ.support)
    {P : ClosedCylinder n}
    (hP_center : P.axisCenter = (Φ x_j).initCoords)
    (hP_radius : P.radius = r)
    (hP_z : P.zMin + h_step ≤ z₀ ∧ z₀ ≤ P.zMax - h_step)
    (hP_ball : P.carrier ⊆ Metric.ball (Φ x_j) (4 * s_j))
    (hwit : ∀ u : EuclideanSpace ℝ (Fin n),
      dist u (Φ x_j).initCoords ≤ r / 2 →
      ∃ y ∈ Φ '' μ.support, dist y (u.snocCoords z₀) ≤ h_step / 2) :
    C⁻¹ * (1 / 16 : ℝ) ^ n * r ^ n ≤ (Measure.map Φ μ).real P.carrier ∧
      (Measure.map Φ μ).real P.carrier ≤ (8 : ℝ) ^ (n + 1) * C * (8 * r) ^ n ∧
      0 < (Measure.map Φ μ).real P.carrier ∧ (Measure.map Φ μ) P.carrier ≠ ⊤ := by
  classical
  have hC := hμ.pos_constant
  have hr_pos : 0 < r := by linarith
  have hdiam_pos : 0 < Metric.ediam μ.support := (ENNReal.ofReal_pos.mpr hr_pos).trans_le hr_diam
  have hug : HasUpperGrowth n ((8 : ℝ) ^ (n + 1) * C) (Measure.map Φ μ) :=
    measure_map_linearIsometryEquiv_hasUpperGrowth (hμ.hasUpperGrowth hdiam_pos) Φ
  have hupper_enn : (Measure.map Φ μ) P.carrier ≤
      ENNReal.ofReal ((8 : ℝ) ^ (n + 1) * C * (8 * r) ^ n) := by
    refine (measure_mono hP_ball).trans ((hug.2 (Φ x_j) (4 * s_j) (by positivity)).trans ?_)
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) n) (by positivity))
  have hfin : (Measure.map Φ μ) P.carrier ≠ ⊤ := (hupper_enn.trans_lt ENNReal.ofReal_lt_top).ne
  obtain ⟨U_disk, hU_sub, hU_sep, hU_cov⟩ :=
    exists_finset_maximal_separated (isCompact_closedBall (Φ x_j).initCoords (r / 2))
      (by positivity : 0 < 4 * h_step)
  have hU_card : (r / 2) ^ n ≤ (U_disk.card : ℝ) * (4 * h_step) ^ n :=
    card_maximal_separated_disk_ge (half_pos hr_pos) (by positivity) hU_cov
  have hex_y : ∀ u : EuclideanSpace ℝ (Fin n),
      ∃ y : EuclideanSpace ℝ (Fin (n + 1)),
        u ∈ U_disk → y ∈ Φ '' μ.support ∧ dist y (u.snocCoords z₀) ≤ h_step / 2 := fun u ↦
    if hu : u ∈ U_disk then
      let ⟨y, hyS, hyd⟩ := hwit u (Metric.mem_closedBall.mp (hU_sub hu)); ⟨y, fun _ ↦ ⟨hyS, hyd⟩⟩
    else ⟨Φ x_j, fun h ↦ (hu h).elim⟩
  choose y hy_spec using hex_y
  have hball_sub : ∀ u ∈ U_disk, Metric.ball (y u) (h_step / 2) ⊆ P.carrier := by
    intro u hu w hw
    rw [ClosedCylinder.mem_carrier_iff, hP_center, hP_radius]
    have hwu : dist w (u.snocCoords z₀) < h_step :=
      (dist_triangle w (y u) (u.snocCoords z₀)).trans_lt
        (by linarith [Metric.mem_ball.mp hw, (hy_spec u hu).2])
    have hw_init : dist w.initCoords (Φ x_j).initCoords ≤ r := by
      have h1 : dist w.initCoords u ≤ dist w (u.snocCoords z₀) := by
        simpa [EuclideanSpace.initCoords_snocCoords] using
          EuclideanSpace.lipschitzWith_initCoords.dist_le_mul w (u.snocCoords z₀)
      linarith [dist_triangle w.initCoords u (Φ x_j).initCoords,
        Metric.mem_closedBall.mp (hU_sub hu)]
    have hw_last : |w (Fin.last n) - z₀| ≤ h_step := by
      have h1 : |w (Fin.last n) - z₀| ≤ dist w (u.snocCoords z₀) := by
        rw [dist_eq_norm]
        simpa [Real.norm_eq_abs, EuclideanSpace.snocCoords_last] using
          PiLp.norm_apply_le (w - u.snocCoords z₀) (Fin.last n)
      exact h1.trans hwu.le
    exact ⟨hw_init, by linarith [(abs_le.mp hw_last).1, hP_z.1],
      by linarith [(abs_le.mp hw_last).2, hP_z.2]⟩
  have hdisj : (↑U_disk : Set (EuclideanSpace ℝ (Fin n))).PairwiseDisjoint
      (fun u ↦ Metric.ball (y u) (h_step / 2)) := by
    intro u₁ hu₁ u₂ hu₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro w hw₁ hw₂
    have hu_sep : 4 * h_step ≤ dist (u₁.snocCoords z₀) (u₂.snocCoords z₀) := by
      rw [(EuclideanSpace.isometry_snocCoords_const n z₀).dist_eq]
      exact hU_sep u₁ hu₁ u₂ hu₂ hne
    have hy_sep : 3 * h_step ≤ dist (y u₁) (y u₂) := by
      have htri1 := dist_triangle (u₁.snocCoords z₀) (y u₁) (u₂.snocCoords z₀)
      have htri2 := dist_triangle (y u₁) (y u₂) (u₂.snocCoords z₀)
      rw [dist_comm (u₁.snocCoords z₀) (y u₁)] at htri1
      linarith only [hu_sep, htri1, htri2, (hy_spec u₁ hu₁).2, (hy_spec u₂ hu₂).2]
    rw [Metric.mem_ball, dist_comm] at hw₁
    rw [Metric.mem_ball] at hw₂
    linarith only [hy_sep, dist_triangle (y u₁) w (y u₂), hw₁, hw₂, hh_pos]
  have hlower_enn : ENNReal.ofReal ((U_disk.card : ℝ) * (C⁻¹ * (h_step / 2) ^ n)) ≤
      (Measure.map Φ μ) P.carrier := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← nsmul_eq_mul,
      ← Finset.sum_const]
    refine (Finset.sum_le_sum fun u hu ↦ ?_).trans
      ((measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_ball).symm.trans_le
        (measure_mono (iUnion₂_subset hball_sub)))
    obtain ⟨z_u, hz_uS, hyu_eq⟩ := (hy_spec u hu).1
    rw [← hyu_eq, Measure.map_apply Φ.continuous.measurable measurableSet_ball]
    have hpre : Φ ⁻¹' Metric.ball (Φ z_u) (h_step / 2) = Metric.ball z_u (h_step / 2) := by
      ext v; simp only [mem_preimage, Metric.mem_ball, Φ.dist_map]
    rw [hpre]
    exact hμ.lower_bound hz_uS (half_pos hh_pos)
      ((ENNReal.ofReal_le_ofReal (by linarith)).trans hr_diam)
  have hlower_real : C⁻¹ * (1 / 16 : ℝ) ^ n * r ^ n ≤ (Measure.map Φ μ).real P.carrier := by
    have h1 : (U_disk.card : ℝ) * (C⁻¹ * (h_step / 2) ^ n) ≤ (Measure.map Φ μ).real P.carrier := by
      rw [Measure.real,
        ← ENNReal.toReal_ofReal (by positivity : 0 ≤ (U_disk.card : ℝ) * (C⁻¹ * (h_step / 2) ^ n))]
      exact ENNReal.toReal_mono hfin hlower_enn
    have hpow1 : C⁻¹ * (1 / 16 : ℝ) ^ n * r ^ n = C⁻¹ * (1 / 8 : ℝ) ^ n * (r / 2) ^ n := by
      have h : (1 / 16 : ℝ) ^ n * r ^ n = (1 / 8 : ℝ) ^ n * (r / 2) ^ n := by
        rw [← mul_pow, ← mul_pow]; congr 1; ring
      calc C⁻¹ * (1 / 16 : ℝ) ^ n * r ^ n = C⁻¹ * ((1 / 16 : ℝ) ^ n * r ^ n) := by ring
        _ = C⁻¹ * ((1 / 8 : ℝ) ^ n * (r / 2) ^ n) := by rw [h]
        _ = C⁻¹ * (1 / 8 : ℝ) ^ n * (r / 2) ^ n := by ring
    have hpow2 : (1 / 8 : ℝ) ^ n * (4 * h_step) ^ n = (h_step / 2) ^ n := by
      rw [← mul_pow]; congr 1; ring
    calc C⁻¹ * (1 / 16 : ℝ) ^ n * r ^ n
        = C⁻¹ * (1 / 8 : ℝ) ^ n * (r / 2) ^ n := hpow1
      _ ≤ C⁻¹ * (1 / 8 : ℝ) ^ n * ((U_disk.card : ℝ) * (4 * h_step) ^ n) :=
          mul_le_mul_of_nonneg_left hU_card (by positivity)
      _ = (U_disk.card : ℝ) * (C⁻¹ * ((1 / 8 : ℝ) ^ n * (4 * h_step) ^ n)) := by ring
      _ = (U_disk.card : ℝ) * (C⁻¹ * (h_step / 2) ^ n) := by rw [hpow2]
      _ ≤ (Measure.map Φ μ).real P.carrier := h1
  have hupper_real : (Measure.map Φ μ).real P.carrier ≤ (8 : ℝ) ^ (n + 1) * C * (8 * r) ^ n := by
    rw [Measure.real,
      ← ENNReal.toReal_ofReal (by positivity : 0 ≤ (8 : ℝ) ^ (n + 1) * C * (8 * r) ^ n)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hupper_enn
  exact ⟨hlower_real, hupper_real, lt_of_lt_of_le (by positivity) hlower_real, hfin⟩

end CylinderHelpers

/-! ### 2. Two-Cylinder Pair Bundle and Existence Theorem -/

section TwoCylinder

/-- Bundled thin-boundary top and bottom cylinder pair $(P_t, P_b)$ at a plateau
ancestor cube $Q^{(j)}$ ($j + N < m$), obtained after orthogonally aligning the plateau planes
horizontally via $\Phi \in O(n+1)$. -/
@[ext]
structure CylinderPair (n : ℕ) (C : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin (n + 1))))
    (D : DavidSemmesLattice (n + 1) μ.support) (Q : D.Cube)
    (m N : ℕ) (δ ε₁ : ℝ) where
  /-- Orthogonal transformation aligning the plateau planes horizontally. -/
  Φ : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))
  /-- Ancestor plateau index $j$ with $j + N < m$. -/
  j : ℕ
  /-- Strict upper bound $j + N < m$ keeping the plateau below the top scale $m$. -/
  hj : j + N < m
  /-- Thin-boundary horizontal radius
  $r \in [\frac{5}{8}\ell(Q^{(j)}), \frac{7}{8}\ell(Q^{(j)})]$. -/
  r : ℝ
  /-- Outer bottom cylinder height $z_b$. -/
  z_b : ℝ
  /-- Inner bottom cylinder height $z_b'$. -/
  z_b' : ℝ
  /-- Inner top cylinder height $z_t'$. -/
  z_t' : ℝ
  /-- Outer top cylinder height $z_t$. -/
  z_t : ℝ
  /-- Bottom thin-boundary cylinder $P_b$. -/
  P_b : ClosedCylinder n
  /-- Top thin-boundary cylinder $P_t$. -/
  P_t : ClosedCylinder n
  /-- Horizontal axis center of $P_b$ equals $\pi(\Phi(x_{Q^{(j)}}))$. -/
  hP_b_center : P_b.axisCenter = (Φ (Q.ancestor j).center).initCoords
  /-- Horizontal radius of $P_b$ equals $r$. -/
  hP_b_radius : P_b.radius = r
  /-- Vertical height interval of $P_b$ is $[z_b, z_b']$. -/
  hP_b_z : P_b.zMin = z_b ∧ P_b.zMax = z_b'
  /-- Horizontal axis center of $P_t$ equals $\pi(\Phi(x_{Q^{(j)}}))$. -/
  hP_t_center : P_t.axisCenter = (Φ (Q.ancestor j).center).initCoords
  /-- Horizontal radius of $P_t$ equals $r$. -/
  hP_t_radius : P_t.radius = r
  /-- Vertical height interval of $P_t$ is $[z_t', z_t]$. -/
  hP_t_z : P_t.zMin = z_t' ∧ P_t.zMax = z_t
  /-- Lower radius bound $r \ge \frac{5}{8}\ell(Q^{(j)})$. -/
  hr_lo : (5 / 8 : ℝ) * (Q.ancestor j).sideLength ≤ r
  /-- Upper radius bound $r \le \frac{7}{8}\ell(Q^{(j)})$. -/
  hr_hi : r ≤ (7 / 8 : ℝ) * (Q.ancestor j).sideLength
  /-- Strict vertical ordering $z_b < z_b' < z_t' < z_t$. -/
  hz_order : z_b < z_b' ∧ z_b' < z_t' ∧ z_t' < z_t
  /-- Macroscopic vertical separation $z_t - z_b \ge \frac{\delta}{4}\ell(Q)$. -/
  hsep_tb : (δ / 4) * Q.sideLength ≤ z_t - z_b
  /-- Top cylinder thickness bounds
  $3\varepsilon_1 \ell(Q^{(j+N)}) \le z_t - z_t' \le 6\varepsilon_1 \ell(Q^{(j+N)})$. -/
  hz_t_gap : 3 * ε₁ * (Q.ancestor (j + N)).sideLength ≤ z_t - z_t' ∧
    z_t - z_t' ≤ 6 * ε₁ * (Q.ancestor (j + N)).sideLength
  /-- Bottom cylinder thickness bounds
  $3\varepsilon_1 \ell(Q^{(j+N)}) \le z_b' - z_b \le 6\varepsilon_1 \ell(Q^{(j+N)})$. -/
  hz_b_gap : 3 * ε₁ * (Q.ancestor (j + N)).sideLength ≤ z_b' - z_b ∧
    z_b' - z_b ≤ 6 * ε₁ * (Q.ancestor (j + N)).sideLength
  /-- Containment of $\Phi(\mathrm{supp}\,\mu \cap B_{Q^{(j+N)}})$
  in the horizontal slab $[z_b, z_t]$. -/
  hslab_supp : Φ '' (μ.support ∩ (Q.ancestor (j + N)).ball) ⊆ horizontalSlab n z_b z_t
  /-- Containment of $P_t$ in $B(\Phi(x_{Q^{(j)}}), 4\ell(Q^{(j)})) = 2B_{Q^{(j)}}$. -/
  hP_t_ball : P_t.carrier ⊆ Metric.ball (Φ (Q.ancestor j).center) (4 * (Q.ancestor j).sideLength)
  /-- Containment of $P_b$ in $B(\Phi(x_{Q^{(j)}}), 4\ell(Q^{(j)})) = 2B_{Q^{(j)}}$. -/
  hP_b_ball : P_b.carrier ⊆ Metric.ball (Φ (Q.ancestor j).center) (4 * (Q.ancestor j).sideLength)
  /-- Lateral thin-boundary measure bound on $B(\Phi(x_{Q^{(j)}}), 5\ell(Q^{(j)}))$. -/
  hthin : ∀ s : ℝ, 0 < s →
    Measure.map Φ μ (Metric.closedBall (Φ (Q.ancestor j).center) (5 * (Q.ancestor j).sideLength) ∩
      {y | |dist y.initCoords (Φ (Q.ancestor j).center).initCoords - r| ≤ s}) ≤
      ENNReal.ofReal (200 * ((8 : ℝ) ^ (n + 1) * C) *
        (6 * (Q.ancestor j).sideLength) ^ n / (Q.ancestor j).sideLength * s)
  /-- Uniform vertical clearance of $\Phi(\mathrm{supp}\,\mu \cap B_{Q^{(j+N)}})$
  from the inner faces $z_t'$ and $z_b'$. -/
  hface_gap : ∀ y ∈ Φ '' (μ.support ∩ (Q.ancestor (j + N)).ball),
    (5 / (6 * (bauppPlaneCountBound n C + 1 : ℝ))) * ε₁ * (Q.ancestor (j + N)).sideLength ≤
      |y (Fin.last n) - z_t'| ∧
    (5 / (6 * (bauppPlaneCountBound n C + 1 : ℝ))) * ε₁ * (Q.ancestor (j + N)).sideLength ≤
      |y (Fin.last n) - z_b'|
  /-- Top horizontal $\mathrm{BAUPP}$ support witness
  at height $z_t - 2\varepsilon_1 \ell(Q^{(j+N)})$. -/
  hplane_t_witness : ∀ u : EuclideanSpace ℝ (Fin n),
    u.snocCoords (z_t - 2 * ε₁ * (Q.ancestor (j + N)).sideLength) ∈
      Metric.ball (Φ (Q.ancestor (j + N)).center) (2 * (Q.ancestor (j + N)).sideLength) →
    ∃ y ∈ Φ '' μ.support,
      dist y (u.snocCoords (z_t - 2 * ε₁ * (Q.ancestor (j + N)).sideLength)) ≤
        (1 / 2) * ε₁ * (Q.ancestor (j + N)).sideLength
  /-- Bottom horizontal $\mathrm{BAUPP}$ support witness
  at height $z_b + 2\varepsilon_1 \ell(Q^{(j+N)})$. -/
  hplane_b_witness : ∀ u : EuclideanSpace ℝ (Fin n),
    u.snocCoords (z_b + 2 * ε₁ * (Q.ancestor (j + N)).sideLength) ∈
      Metric.ball (Φ (Q.ancestor (j + N)).center) (2 * (Q.ancestor (j + N)).sideLength) →
    ∃ y ∈ Φ '' μ.support,
      dist y (u.snocCoords (z_b + 2 * ε₁ * (Q.ancestor (j + N)).sideLength)) ≤
        (1 / 2) * ε₁ * (Q.ancestor (j + N)).sideLength
  /-- Two-sided ADR measure bounds for $P_t$ under $\Phi_*\mu$. -/
  hmeas_P_t : C⁻¹ * (1 / 16 : ℝ) ^ n * r ^ n ≤ (Measure.map Φ μ).real P_t.carrier ∧
    (Measure.map Φ μ).real P_t.carrier ≤ (8 : ℝ) ^ (n + 1) * C * (8 * r) ^ n ∧
    0 < (Measure.map Φ μ).real P_t.carrier ∧ (Measure.map Φ μ) P_t.carrier ≠ ⊤
  /-- Two-sided ADR measure bounds for $P_b$ under $\Phi_*\mu$. -/
  hmeas_P_b : C⁻¹ * (1 / 16 : ℝ) ^ n * r ^ n ≤ (Measure.map Φ μ).real P_b.carrier ∧
    (Measure.map Φ μ).real P_b.carrier ≤ (8 : ℝ) ^ (n + 1) * C * (8 * r) ^ n ∧
    0 < (Measure.map Φ μ).real P_b.carrier ∧ (Measure.map Φ μ) P_b.carrier ≠ ⊤

namespace CylinderPair

/-- Positivity of the thin-boundary cylinder radius `cfg.r`. -/
theorem r_pos {n : ℕ} {C : ℝ} {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {D : DavidSemmesLattice (n + 1) μ.support} {Q : D.Cube} {m N : ℕ} {δ ε₁ : ℝ}
    (cfg : CylinderPair n C μ D Q m N δ ε₁) : 0 < cfg.r :=
  lt_of_lt_of_le (mul_pos (by norm_num) (Q.ancestor cfg.j).sideLength_pos) cfg.hr_lo

/-- Containment of $2B_{Q^{(j)}}$ inside $B_{Q^{(j+N)}}$ whenever $N \ge 3$. -/
theorem four_ball_ancestor_j_subset_ball_ancestor_add {n : ℕ} {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {D : DavidSemmesLattice (n + 1) μ.support} {Q : D.Cube} {m N : ℕ} {δ ε₁ : ℝ}
    (cfg : CylinderPair n C μ D Q m N δ ε₁) (hN : 3 ≤ N) :
    Metric.ball (Q.ancestor cfg.j).center (4 * (Q.ancestor cfg.j).sideLength) ⊆
      (Q.ancestor (cfg.j + N)).ball := by
  intro y hy
  have hsub : (Q.ancestor cfg.j).carrier ⊆ (Q.ancestor (cfg.j + N)).carrier := by
    simpa [DavidSemmesLattice.Cube.ancestor_add] using
      (Q.ancestor cfg.j).carrier_subset_ancestor N
  have hc := (Q.ancestor (cfg.j + N)).carrier_subset_ball_div_sixteen
    (hsub (Q.ancestor cfg.j).center_mem_carrier)
  have hs : (Q.ancestor (cfg.j + N)).sideLength =
      (Q.ancestor cfg.j).sideLength * (2 : ℝ) ^ N := by
    rw [ancestor_sideLength_sub Q (Nat.le_add_right cfg.j N), Nat.add_sub_cancel_left]
  have h2N : (8 : ℝ) ≤ (2 : ℝ) ^ N :=
    (by norm_num : (8 : ℝ) ≤ (2 : ℝ) ^ 3).trans (pow_le_pow_right₀ one_le_two hN)
  simp only [cube_ball_eq, Metric.mem_ball] at hy hc ⊢
  nlinarith [dist_triangle y (Q.ancestor cfg.j).center (Q.ancestor (cfg.j + N)).center,
    (Q.ancestor cfg.j).sideLength_pos]

end CylinderPair

private lemma exists_dyadic_baupp_plateau_sep {n K m j : ℕ} {δ ε₀ : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {D : DavidSemmesLattice (n + 1) μ.support} {Q : D.Cube}
    (hK_pos : 1 ≤ K) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) (hε₀_pos : 0 < ε₀)
    (hε₀_small : 1024 * (K + 1 : ℝ) * (2 : ℝ) ^ (2 * m) * ε₀ ≤ δ)
    (hnot_bwgl : ¬ isDyadicBWGL n μ Q δ) (hj_le : j ≤ m)
    {I_plat : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin (n + 1))))}
    (hI_ne : I_plat.Nonempty)
    {Φ : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))}
    {h : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (n + 1))) → ℝ}
    (halign : ∀ L ∈ (↑I_plat : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin (n + 1))))),
      Φ '' (L : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
        (EuclideanSpace.hyperplane n (h L) : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (happrox_j : IsBilateralPlaneFamilyApprox n μ.support (Q.ancestor j).center
      (2 * (Q.ancestor j).sideLength) (21 * (2 : ℝ) ^ (m - j) * ε₀) ↑I_plat) :
    (δ / 2) * Q.sideLength ≤
      (I_plat.image h).max' (hI_ne.image h) - (I_plat.image h).min' (hI_ne.image h) := by
  let H_plat : Finset ℝ := I_plat.image h
  have hH_ne : H_plat.Nonempty := hI_ne.image h
  have hI_union_ne :
      (planeFamilyUnion
        (↑I_plat : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin (n + 1)))))).Nonempty := by
    obtain ⟨L₀, hL₀⟩ := hI_ne
    obtain ⟨w₀, hw₀⟩ := (happrox_j.2.1 L₀ hL₀).1
    exact ⟨w₀, mem_planeFamilyUnion_iff.mpr ⟨L₀, Finset.mem_coe.mpr hL₀, hw₀⟩⟩
  let z_b0 : ℝ := H_plat.min' hH_ne
  let z_t0 : ℝ := H_plat.max' hH_ne
  set s_Q : ℝ := Q.sideLength
  set s_j : ℝ := (Q.ancestor j).sideLength
  have hs_Q : 0 < s_Q := Q.sideLength_pos
  have hs_j : 0 < s_j := (Q.ancestor j).sideLength_pos
  have hsj_eq : s_j = s_Q * (2 : ℝ) ^ j := by
    simpa [s_j, s_Q] using ancestor_sideLength_sub Q (Nat.zero_le j)
  have hpow_tot : (2 : ℝ) ^ (m - j) * (2 : ℝ) ^ j = (2 : ℝ) ^ m := by
    rw [← pow_add]; congr 1; omega
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h44 : 44 * (2 : ℝ) ^ m * ε₀ ≤ δ / 2 := by
    have hK_real : (2 : ℝ) ≤ (K + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hK_pos
    have h2_2m : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (2 * m) := pow_le_pow_right₀ one_le_two (by omega)
    have hpos_m : 0 ≤ (2 : ℝ) ^ m * ε₀ := by positivity
    calc 44 * (2 : ℝ) ^ m * ε₀ ≤ 512 * (2 * ((2 : ℝ) ^ m * ε₀)) := by linarith only [hpos_m]
      _ ≤ 512 * ((K + 1 : ℝ) * ((2 : ℝ) ^ m * ε₀)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK_real hpos_m) (by norm_num)
      _ ≤ 512 * ((K + 1 : ℝ) * ((2 : ℝ) ^ (2 * m) * ε₀)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h2_2m hε₀_pos.le) (by positivity)) (by norm_num)
      _ = 512 * ((K + 1 : ℝ) * (2 : ℝ) ^ (2 * m) * ε₀) := by ring
      _ ≤ δ / 2 := by linarith only [hε₀_small]
  by_contra hlt
  push Not at hlt
  have hlt' : z_t0 - z_b0 < (δ / 2) * s_Q := hlt
  let H_top := EuclideanSpace.hyperplane n z_t0
  obtain ⟨L_max, hL_max_I, hL_max_h⟩ := Finset.mem_image.mp (Finset.max'_mem H_plat hH_ne)
  let L_top : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (n + 1))) := L_max
  have hL_top_eq : L_top = L_max := rfl
  have hΦ_L_top : Φ '' (L_top : Set (EuclideanSpace ℝ (Fin (n + 1)))) = (H_top : Set _) := by
    rw [hL_top_eq, halign L_max hL_max_I]
    dsimp [H_top, z_t0]
    rw [hL_max_h]
  have hw_Ltop_bound : ∀ {w : EuclideanSpace ℝ (Fin (n + 1))},
      w ∈ planeFamilyUnion (↑I_plat) → Metric.infDist w (L_top : Set _) ≤ z_t0 - z_b0 := by
    intro w hwI
    obtain ⟨L, hLI, hwL⟩ := mem_planeFamilyUnion_iff.mp hwI
    have hΦw : (Φ w) (Fin.last n) = h L := by
      have h1 : Φ w ∈ (EuclideanSpace.hyperplane n (h L) : Set _) := by
        rw [← halign L hLI]; exact mem_image_of_mem Φ hwL
      exact EuclideanSpace.mem_hyperplane_iff.mp h1
    have hh_mem : h L ∈ H_plat := Finset.mem_image_of_mem h hLI
    rw [← Metric.infDist_image Φ.isometry, hΦ_L_top]
    dsimp [H_top]
    rw [EuclideanSpace.infDist_hyperplane,
      hΦw, abs_of_nonpos (sub_nonpos.mpr (Finset.le_max' H_plat _ hh_mem)), neg_sub]
    linarith only [Finset.min'_le H_plat _ hh_mem]
  have hbwgl : isDyadicBWGL n μ Q δ := by
    rw [isDyadicBWGL_iff]
    refine ⟨L_top, Set.singleton_nonempty L_top, fun L hL ↦ ?_, ?_, ?_⟩
    · rw [Set.mem_singleton_iff.mp hL, hL_top_eq]; exact happrox_j.2.1 L_max hL_max_I
    · rw [planeFamilyUnion_singleton]
      have hc_inf : Metric.infDist Q.center (L_top : Set _) < 2 * s_Q := by
        have h42 : 21 * (2 : ℝ) ^ (m - j) * ε₀ * (2 * s_j) =
            42 * (2 : ℝ) ^ (m - j) * ε₀ * s_j := by ring
        have hpos_ms : 0 < (2 : ℝ) ^ (m - j) * ε₀ * s_j := by positivity
        have hQ_c_B0 : Q.center ∈ (Q.ancestor 0).ball := by
          rw [Q.ancestor_zero, cube_ball_eq]
          exact Metric.mem_ball_self (by positivity : 0 < 2 * s_Q)
        have hQ_c_Bj : Q.center ∈ (Q.ancestor j).ball := by
          simpa only [Nat.zero_add] using ancestor_ball_subset_add Q 0 j hQ_c_B0
        have h1 : Metric.infDist Q.center (planeFamilyUnion (↑I_plat)) <
            43 * (2 : ℝ) ^ (m - j) * ε₀ * s_j :=
          (infDist_target_le_of_bilateral hI_union_ne (by positivity) happrox_j.2.2.2
            Q.center_mem_set hQ_c_Bj).trans_lt (by linarith only [h42, hpos_ms])
        obtain ⟨w, hwI, hcw⟩ := (Metric.infDist_lt_iff hI_union_ne).mp h1
        have hterm : 43 * (2 : ℝ) ^ (m - j) * ε₀ * s_j ≤ 2 * s_Q - (z_t0 - z_b0) := by
          calc 43 * (2 : ℝ) ^ (m - j) * ε₀ * s_j
              = 43 * ((2 : ℝ) ^ (m - j) * (2 : ℝ) ^ j) * ε₀ * s_Q := by rw [hsj_eq]; ring
            _ = (43 * (2 : ℝ) ^ m * ε₀) * s_Q := by rw [hpow_tot]
            _ ≤ (44 * (2 : ℝ) ^ m * ε₀) * s_Q := by
                have : 0 ≤ (2 : ℝ) ^ m * ε₀ * s_Q := by positivity
                linarith only [this]
            _ ≤ (δ / 2) * s_Q := mul_le_mul_of_nonneg_right h44 hs_Q.le
            _ ≤ 2 * s_Q - (z_t0 - z_b0) := by
                have hδs : δ * s_Q ≤ s_Q := by nlinarith only [hδ_le, hs_Q]
                linarith only [hlt', hδs, hs_Q]
        exact (Metric.infDist_le_infDist_add_dist (x := Q.center) (y := w)).trans_lt
          (by linarith only [hcw, hw_Ltop_bound hwI, hterm])
      obtain ⟨w, hwL, hcw⟩ :=
        (Metric.infDist_lt_iff (happrox_j.2.1 L_max hL_max_I).1).mp hc_inf
      exact ⟨w, hwL, Metric.mem_ball.mpr (by rw [dist_comm]; exact hcw)⟩
    · rw [planeFamilyUnion_singleton, bilateralApproxError_def]
      have hsup1 : (⨆ y ∈ μ.support ∩ Q.ball,
          Metric.infDist y (L_top : Set _) / (2 * s_Q)) ≤ 22 * (2 : ℝ) ^ m * ε₀ + δ / 4 := by
        refine Real.iSup_le (fun y ↦ Real.iSup_le (fun hy ↦ ?_) (by positivity))
          (by positivity)
        rcases hy with ⟨hyS, hyB⟩
        have hyB0 : y ∈ (Q.ancestor 0).ball := by rw [Q.ancestor_zero]; exact hyB
        have hyBj : y ∈ (Q.ancestor j).ball := by
          simpa only [Nat.zero_add] using ancestor_ball_subset_add Q 0 j hyB0
        have h42 : 21 * (2 : ℝ) ^ (m - j) * ε₀ * (2 * s_j) =
            42 * (2 : ℝ) ^ (m - j) * ε₀ * s_j := by ring
        have hpos_ms : 0 < (2 : ℝ) ^ (m - j) * ε₀ * s_j := by positivity
        have hinf_y : Metric.infDist y (planeFamilyUnion (↑I_plat)) <
            22 * (2 : ℝ) ^ (m - j) * ε₀ * (2 * s_j) :=
          (infDist_target_le_of_bilateral hI_union_ne (by positivity)
            happrox_j.2.2.2 hyS hyBj).trans_lt (by linarith only [h42, hpos_ms])
        obtain ⟨w, hwI, hyw⟩ := (Metric.infDist_lt_iff hI_union_ne).mp hinf_y
        rw [div_le_iff₀ (by positivity)]
        calc Metric.infDist y (L_top : Set _)
            ≤ Metric.infDist w (L_top : Set _) + dist y w := Metric.infDist_le_infDist_add_dist
          _ ≤ (δ / 2) * s_Q + 22 * (2 : ℝ) ^ (m - j) * ε₀ * (2 * s_j) := by
              linarith only [hyw, hw_Ltop_bound hwI, hlt']
          _ = (22 * (2 : ℝ) ^ m * ε₀ + δ / 4) * (2 * s_Q) := by
              rw [hsj_eq]; linear_combination 44 * ε₀ * s_Q * hpow_tot
      have hsup2 : (⨆ z ∈ (L_top : Set _) ∩ Q.ball,
          Metric.infDist z μ.support / (2 * s_Q)) ≤ 21 * (2 : ℝ) ^ m * ε₀ := by
        refine Real.iSup_le (fun z ↦ Real.iSup_le (fun hz ↦ ?_) (by positivity))
          (by positivity)
        rcases hz with ⟨hzL, hzB⟩
        have hz_plat : z ∈ planeFamilyUnion (↑I_plat) :=
          mem_planeFamilyUnion_iff.mpr ⟨L_max, hL_max_I, hL_top_eq ▸ hzL⟩
        have hzB0 : z ∈ (Q.ancestor 0).ball := by rw [Q.ancestor_zero]; exact hzB
        have hzBj : z ∈ (Q.ancestor j).ball := by
          simpa only [Nat.zero_add] using ancestor_ball_subset_add Q 0 j hzB0
        have hinf_z := infDist_source_le_of_bilateral (Q.ancestor j).center_mem_set
          (by positivity) happrox_j.2.2.2 hz_plat hzBj
        rw [div_le_iff₀ (by positivity)]
        calc Metric.infDist z μ.support
            ≤ 21 * (2 : ℝ) ^ (m - j) * ε₀ * (2 * s_j) := hinf_z
          _ = 21 * (2 : ℝ) ^ m * ε₀ * (2 * s_Q) := by
              rw [hsj_eq]; linear_combination 42 * ε₀ * s_Q * hpow_tot
      have hpos_m : 0 ≤ (2 : ℝ) ^ m * ε₀ := by positivity
      exact (add_le_add hsup1 hsup2).trans (by linarith only [h44, hpos_m, hδ_pos])
  exact hnot_bwgl hbwgl

/-- Existence of a two-cylinder pair $(P_t, P_b)$ for any filtered bad cube
$Q \in \mathcal{B}_m^*(\delta)$ when $n \ge 1$, $N \ge 3$,
$m \ge (C_1(n, C) + 1)(N + 1)$, and $\varepsilon_0 > 0$ is sufficiently small. -/
theorem exists_cylinderPair {n : ℕ} {C : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (hn : 1 ≤ n) (hμ : IsADRegularMeasureWith n C μ)
    {D : DavidSemmesLattice (n + 1) μ.support} {Q : D.Cube}
    {m N : ℕ} {δ ε₀ : ℝ}
    (hN : 3 ≤ N) (hm : (bauppPlaneCountBound n C + 1) * (N + 1) ≤ m)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    (hε₀_pos : 0 < ε₀)
    (hε₀_small : 1024 * (bauppPlaneCountBound n C + 1 : ℝ) * (2 : ℝ) ^ (2 * m) * ε₀ ≤ δ)
    (hscale : ENNReal.ofReal (2 * (Q.ancestor m).sideLength) ≤ Metric.ediam μ.support)
    (hQ : Q ∈ dyadicFilteredBad n μ D m δ ε₀) :
    ∃ ε₁ : ℝ, 60 * (bauppPlaneCountBound n C + 1 : ℝ) * ε₀ ≤ ε₁ ∧
      ε₁ ≤ 64 * (bauppPlaneCountBound n C + 1 : ℝ) * (2 : ℝ) ^ m * ε₀ ∧
      ε₁ ≤ δ / (16 * (2 : ℝ) ^ m) ∧
      Nonempty (CylinderPair n C μ D Q m N δ ε₁) := by
  classical
  have hC := hμ.pos_constant
  let K : ℕ := bauppPlaneCountBound n C
  have hK_pos : 1 ≤ K := bauppPlaneCountBound_pos n hC
  have h2m_ge_1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ one_le_two
  have hε₀_le32 : 32 * (2 : ℝ) ^ m * ε₀ ≤ 1 := by
    have hK_real : (2 : ℝ) ≤ (K + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hK_pos
    have h2_2m : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (2 * m) := pow_le_pow_right₀ one_le_two (by omega)
    have hmul1 : 2 * (2 : ℝ) ^ m * ε₀ ≤ (K + 1 : ℝ) * (2 : ℝ) ^ (2 * m) * ε₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul hK_real h2_2m (by positivity) (by positivity))
        hε₀_pos.le
    linarith only [hmul1, hε₀_small, hδ_le]
  obtain ⟨j, I_plat, hj, hI_ne, hI_card, hI_par, hI_dim, hI_ball, happrox_j, happrox_jN⟩ :=
    exists_dyadic_baupp_plateau hμ Q hm hε₀_pos hε₀_le32 hscale
      ((mem_dyadicFilteredBad_iff.mp hQ).2 m le_rfl)
  obtain ⟨Φ, h, halign⟩ := exists_linearIsometryEquiv_parallel_hyperplanes hI_ne hI_dim hI_par
  let H_plat : Finset ℝ := I_plat.image h
  have hH_ne : H_plat.Nonempty := hI_ne.image h
  have hH_card : H_plat.card ≤ K := Finset.card_image_le.trans hI_card
  have hI_union_ne :
      (planeFamilyUnion
        (↑I_plat : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin (n + 1)))))).Nonempty := by
    obtain ⟨L₀, hL₀⟩ := hI_ne
    obtain ⟨w₀, hw₀⟩ := (happrox_j.2.1 L₀ hL₀).1
    exact ⟨w₀, mem_planeFamilyUnion_iff.mpr ⟨L₀, Finset.mem_coe.mpr hL₀, hw₀⟩⟩
  let z_b0 : ℝ := H_plat.min' hH_ne
  let z_t0 : ℝ := H_plat.max' hH_ne
  set s_Q : ℝ := Q.sideLength
  set s_j : ℝ := (Q.ancestor j).sideLength
  set s_jN : ℝ := (Q.ancestor (j + N)).sideLength
  have hs_Q : 0 < s_Q := Q.sideLength_pos
  have hs_j : 0 < s_j := (Q.ancestor j).sideLength_pos
  have hs_jN : 0 < s_jN := (Q.ancestor (j + N)).sideLength_pos
  have hsj_eq : s_j = s_Q * (2 : ℝ) ^ j := by
    simpa [s_j, s_Q] using ancestor_sideLength_sub Q (Nat.zero_le j)
  have hsjN_eq_Q : s_jN = s_Q * (2 : ℝ) ^ (j + N) := by
    simpa [s_jN, s_Q] using ancestor_sideLength_sub Q (Nat.zero_le (j + N))
  have hsjN_eq_j : s_jN = s_j * (2 : ℝ) ^ N := by rw [hsjN_eq_Q, hsj_eq, pow_add, mul_assoc]
  have h2jN_half : 2 * (2 : ℝ) ^ (j + N) ≤ (2 : ℝ) ^ m := by
    calc 2 * (2 : ℝ) ^ (j + N) = (2 : ℝ) ^ (j + N + 1) := by rw [pow_succ']
      _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ one_le_two (by omega)
  let ε₁ : ℝ := (K + 1 : ℝ) * (64 * (2 : ℝ) ^ (m - j) * ε₀)
  have hK1_pos : (0 : ℝ) < (K + 1 : ℝ) := by positivity
  have hε₁_pos : 0 < ε₁ := by positivity
  have hε₁_lo : 60 * (bauppPlaneCountBound n C + 1 : ℝ) * ε₀ ≤ ε₁ := by
    have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ (m - j) := one_le_pow₀ one_le_two
    calc 60 * (bauppPlaneCountBound n C + 1 : ℝ) * ε₀
        = (K + 1 : ℝ) * (60 * 1 * ε₀) := by dsimp [K]; ring
      _ ≤ (K + 1 : ℝ) * (64 * (2 : ℝ) ^ (m - j) * ε₀) := by gcongr; norm_num
  have hε₁_hi : ε₁ ≤ 64 * (bauppPlaneCountBound n C + 1 : ℝ) * (2 : ℝ) ^ m * ε₀ := by
    have hpow : (2 : ℝ) ^ (m - j) ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ one_le_two (Nat.sub_le m j)
    dsimp [ε₁, K]
    calc (↑(bauppPlaneCountBound n C) + 1) * (64 * (2 : ℝ) ^ (m - j) * ε₀)
        ≤ (↑(bauppPlaneCountBound n C) + 1) * (64 * (2 : ℝ) ^ m * ε₀) := by gcongr
      _ = 64 * (bauppPlaneCountBound n C + 1 : ℝ) * (2 : ℝ) ^ m * ε₀ := by ring
  have hε₁_le : ε₁ ≤ δ / (16 * (2 : ℝ) ^ m) := by
    rw [le_div_iff₀ (by positivity)]
    have hpow : (2 : ℝ) ^ m * (2 : ℝ) ^ (m - j) ≤ (2 : ℝ) ^ (2 * m) := by
      rw [← pow_add]; exact pow_le_pow_right₀ one_le_two (by omega)
    calc ε₁ * (16 * (2 : ℝ) ^ m)
        = 1024 * (K + 1 : ℝ) * ((2 : ℝ) ^ m * (2 : ℝ) ^ (m - j)) * ε₀ := by
          dsimp [ε₁]; ring
      _ ≤ 1024 * (K + 1 : ℝ) * (2 : ℝ) ^ (2 * m) * ε₀ := by gcongr
      _ ≤ δ := hε₀_small
  have hsep0 : (δ / 2) * s_Q ≤ z_t0 - z_b0 :=
    exists_dyadic_baupp_plateau_sep hK_pos hδ_pos hδ_le hε₀_pos hε₀_small
      (mem_dyadicFilteredBad_iff.mp hQ).1 (by omega : j ≤ m) hI_ne halign happrox_j
  let h_step : ℝ := ε₁ * s_jN
  have hh_pos : 0 < h_step := mul_pos hε₁_pos hs_jN
  let z_b : ℝ := z_b0 - 2 * h_step
  let z_t : ℝ := z_t0 + 2 * h_step
  have hsep_tb : (δ / 4) * s_Q ≤ z_t - z_b := by
    have hpos_δQ : 0 < δ * s_Q := mul_pos hδ_pos hs_Q
    dsimp [z_t, z_b]; linarith only [hsep0, hh_pos, hpos_δQ]
  have h12_hstep : 12 * h_step < z_t - z_b := by
    have hdiv : (2 : ℝ) ^ (j + N) / (2 : ℝ) ^ m ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]; linarith only [h2jN_half]
    have h1 : 12 * h_step ≤ (6 / 16 : ℝ) * δ * s_Q := by
      calc 12 * h_step = 12 * (ε₁ * (s_Q * (2 : ℝ) ^ (j + N))) := by
            dsimp [h_step]; rw [hsjN_eq_Q]
        _ ≤ 12 * ((δ / (16 * (2 : ℝ) ^ m)) * (s_Q * (2 : ℝ) ^ (j + N))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hε₁_le (by positivity)) (by positivity)
        _ = (12 / 16 : ℝ) * δ * s_Q * ((2 : ℝ) ^ (j + N) / (2 : ℝ) ^ m) := by ring
        _ ≤ (12 / 16 : ℝ) * δ * s_Q * (1 / 2) := mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = (6 / 16 : ℝ) * δ * s_Q := by ring
    have hpos_δQ : 0 < δ * s_Q := mul_pos hδ_pos hs_Q
    dsimp [z_t, z_b]; linarith only [h1, hsep0, hh_pos, hpos_δQ]
  obtain ⟨z_t', hz_t'_Icc, hz_t'_gap⟩ := exists_pigeonhole_gap_height hH_card z_t hh_pos
  obtain ⟨z_b'_neg, hz_b'_Icc, hz_b'_gap⟩ := exists_pigeonhole_gap_height
    (Finset.card_image_le.trans hH_card : (H_plat.image Neg.neg).card ≤ K) (-z_b) hh_pos
  let z_b' : ℝ := -z_b'_neg
  have hz_t_gap : 3 * h_step ≤ z_t - z_t' ∧ z_t - z_t' ≤ 6 * h_step :=
    ⟨by linarith only [hz_t'_Icc.2], by linarith only [hz_t'_Icc.1]⟩
  have hz_b_gap : 3 * h_step ≤ z_b' - z_b ∧ z_b' - z_b ≤ 6 * h_step :=
    ⟨by dsimp [z_b']; linarith only [hz_b'_Icc.2], by dsimp [z_b']; linarith only [hz_b'_Icc.1]⟩
  have hz_order : z_b < z_b' ∧ z_b' < z_t' ∧ z_t' < z_t :=
    ⟨by linarith only [hz_b_gap.1, hh_pos],
     by linarith only [hz_b_gap.2, hz_t_gap.2, h12_hstep],
     by linarith only [hz_t_gap.1, hh_pos]⟩
  have hε_app_lt : 42 * (2 : ℝ) ^ (m - (j + N)) * ε₀ * s_jN <
      (2 / (3 * (K + 1 : ℝ))) * h_step := by
    have hpow_le : (2 : ℝ) ^ (m - (j + N)) ≤ (2 : ℝ) ^ (m - j) :=
      pow_le_pow_right₀ one_le_two (by omega)
    dsimp [h_step, ε₁]
    have hcancel : (2 / (3 * (K + 1 : ℝ))) * ((K + 1 : ℝ) * (64 * (2 : ℝ) ^ (m - j) * ε₀) * s_jN) =
        (128 / 3 : ℝ) * (2 : ℝ) ^ (m - j) * ε₀ * s_jN := by field_simp [hK1_pos.ne']; ring
    rw [hcancel]
    have hpos_base : 0 < (2 : ℝ) ^ (m - j) * ε₀ * s_jN := by positivity
    have hle_base : 42 * (2 : ℝ) ^ (m - (j + N)) * ε₀ * s_jN ≤
        42 * (2 : ℝ) ^ (m - j) * ε₀ * s_jN := by gcongr
    linarith only [hle_base, hpos_base]
  have hfrac_le : (2 / (3 * (K + 1 : ℝ))) * h_step ≤ h_step := by
    refine mul_le_of_le_one_left hh_pos.le ?_
    rw [div_le_one (by positivity)]
    have hK1_ge2 : (2 : ℝ) ≤ (K + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hK_pos
    linarith only [hK1_ge2]
  have hslab_and_gap : ∀ y ∈ Φ '' (μ.support ∩ (Q.ancestor (j + N)).ball),
      y ∈ horizontalSlab n z_b z_t ∧
      (5 / (6 * (K + 1 : ℝ))) * h_step ≤ |y (Fin.last n) - z_t'| ∧
      (5 / (6 * (K + 1 : ℝ))) * h_step ≤ |y (Fin.last n) - z_b'| := by
    rintro _ ⟨x, ⟨hxS, hxB⟩, rfl⟩
    have hinf_x : Metric.infDist x (planeFamilyUnion (↑I_plat)) <
        (2 / (3 * (K + 1 : ℝ))) * h_step := by
      have h0 := infDist_target_le_of_bilateral hI_union_ne (by positivity)
        happrox_jN.2.2.2 hxS hxB
      have h34 : 21 * (2 : ℝ) ^ (m - (j + N)) * ε₀ * (2 * s_jN) =
          42 * (2 : ℝ) ^ (m - (j + N)) * ε₀ * s_jN := by ring
      linarith only [h0, h34, hε_app_lt]
    obtain ⟨w, hwI, hxw⟩ := (Metric.infDist_lt_iff hI_union_ne).mp hinf_x
    obtain ⟨L, hLI, hwL⟩ := mem_planeFamilyUnion_iff.mp hwI
    have hΦw : (Φ w) (Fin.last n) = h L := by
      have h1 : Φ w ∈ (EuclideanSpace.hyperplane n (h L) : Set _) := by
        rw [← halign L hLI]; exact mem_image_of_mem Φ hwL
      exact EuclideanSpace.mem_hyperplane_iff.mp h1
    have hh_mem : h L ∈ H_plat := Finset.mem_image_of_mem h hLI
    have hy_diff : |(Φ x) (Fin.last n) - h L| ≤ (2 / (3 * (K + 1 : ℝ))) * h_step := by
      rw [← hΦw]
      have h1 : |(Φ x) (Fin.last n) - (Φ w) (Fin.last n)| ≤ dist (Φ x) (Φ w) := by
        rw [dist_eq_norm]
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Φ x - Φ w) (Fin.last n)
      rw [Φ.dist_map] at h1; exact h1.trans hxw.le
    have hz_lo : z_b0 ≤ h L := Finset.min'_le H_plat _ hh_mem
    have hz_hi : h L ≤ z_t0 := Finset.le_max' H_plat _ hh_mem
    have hgap_t : (3 / (2 * (K + 1 : ℝ))) * h_step ≤ |h L - z_t'| := hz_t'_gap (h L) hh_mem
    have hgap_b : (3 / (2 * (K + 1 : ℝ))) * h_step ≤ |h L - z_b'| := by
      have h1 := hz_b'_gap (-h L) (Finset.mem_image_of_mem Neg.neg hh_mem)
      rwa [show -h L - z_b'_neg = -(h L - z_b') by dsimp [z_b']; ring, abs_neg] at h1
    have htri_t : |h L - z_t'| ≤ |(Φ x) (Fin.last n) - h L| + |(Φ x) (Fin.last n) - z_t'| := by
      rw [abs_sub_comm ((Φ x) (Fin.last n)) (h L)]
      exact abs_sub_le (h L) ((Φ x) (Fin.last n)) z_t'
    have htri_b : |h L - z_b'| ≤ |(Φ x) (Fin.last n) - h L| + |(Φ x) (Fin.last n) - z_b'| := by
      rw [abs_sub_comm ((Φ x) (Fin.last n)) (h L)]
      exact abs_sub_le (h L) ((Φ x) (Fin.last n)) z_b'
    have hfrac : (3 / (2 * (K + 1 : ℝ))) * h_step - (2 / (3 * (K + 1 : ℝ))) * h_step =
        (5 / (6 * (K + 1 : ℝ))) * h_step := by field_simp [hK1_pos.ne']; ring
    exact ⟨mem_horizontalSlab_iff.mpr
      ⟨by dsimp [z_b]; linarith only [(abs_le.mp hy_diff).1, hz_lo, hh_pos, hfrac_le],
       by dsimp [z_t]; linarith only [(abs_le.mp hy_diff).2, hz_hi, hh_pos, hfrac_le]⟩,
      by linarith only [hgap_t, htri_t, hy_diff, hfrac],
      by linarith only [hgap_b, htri_b, hy_diff, hfrac]⟩
  have hug : HasUpperGrowth n ((8 : ℝ) ^ (n + 1) * C) (Measure.map Φ μ) :=
    measure_map_linearIsometryEquiv_hasUpperGrowth
      (hμ.hasUpperGrowth (hμ.ediam_support_pos hn)) Φ
  have hμ_restrict5 : ((Measure.map Φ μ).restrict
      (Metric.closedBall (Φ (Q.ancestor j).center) (5 * s_j))) Set.univ ≤
      ENNReal.ofReal ((8 : ℝ) ^ (n + 1) * C * (6 * s_j) ^ n) := by
    rw [Measure.restrict_apply_univ]
    refine (measure_mono (Metric.closedBall_subset_ball (by linarith only [hs_j]))).trans
      ((hug.2 (Φ (Q.ancestor j).center) (6 * s_j) (by positivity)).trans le_rfl)
  obtain ⟨r, hr_Icc, hr_thin_raw⟩ :=
    MeasureTheory.exists_thinBoundaryCylinderRadius hμ_restrict5 (Φ (Q.ancestor j).center) hs_j
  have hthin : ∀ s : ℝ, 0 < s →
      Measure.map Φ μ (Metric.closedBall (Φ (Q.ancestor j).center) (5 * s_j) ∩
        {y | |dist y.initCoords (Φ (Q.ancestor j).center).initCoords - r| ≤ s}) ≤
        ENNReal.ofReal (200 * ((8 : ℝ) ^ (n + 1) * C) * (6 * s_j) ^ n / s_j * s) := by
    intro s hs
    have hmeas : MeasurableSet {y : EuclideanSpace ℝ (Fin (n + 1)) |
        |dist y.initCoords (Φ (Q.ancestor j).center).initCoords - r| ≤ s} :=
      measurableSet_le (continuous_abs.comp
        ((EuclideanSpace.lipschitzWith_initCoords.continuous.dist continuous_const).sub
          continuous_const)).measurable measurable_const
    have h1 := hr_thin_raw s hs
    rw [Measure.restrict_apply hmeas, inter_comm] at h1
    simpa only [mul_assoc] using h1
  let P_b : ClosedCylinder n :=
    { axisCenter := (Φ (Q.ancestor j).center).initCoords, radius := r, zMin := z_b, zMax := z_b' }
  let P_t : ClosedCylinder n :=
    { axisCenter := (Φ (Q.ancestor j).center).initCoords, radius := r, zMin := z_t', zMax := z_t }
  have h2h_le_sj : 2 * h_step ≤ (1 / 4 : ℝ) * s_j := by
    have h2N_le : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ one_le_two (by omega)
    have h1 : ε₁ * (2 : ℝ) ^ N ≤ δ / 16 := by
      calc ε₁ * (2 : ℝ) ^ N ≤ (δ / (16 * (2 : ℝ) ^ m)) * (2 : ℝ) ^ m :=
            mul_le_mul hε₁_le h2N_le (by positivity) (by positivity)
        _ = δ / 16 := by field_simp [(by positivity : (2 : ℝ) ^ m ≠ 0)]
    calc 2 * h_step = 2 * (ε₁ * (2 : ℝ) ^ N) * s_j := by dsimp [h_step]; rw [hsjN_eq_j]; ring
      _ ≤ 2 * (δ / 16) * s_j := mul_le_mul_of_nonneg_right (by linarith only [h1]) hs_j.le
      _ ≤ (1 / 4 : ℝ) * s_j := by nlinarith only [hδ_le, hs_j]
  have hz_vert_bound : ∀ ζ ∈ Set.Icc z_b z_t,
      |ζ - (Φ (Q.ancestor j).center) (Fin.last n)| ≤ (13 / 4 : ℝ) * s_j := by
    intro ζ hζ
    obtain ⟨L_min, hL_min_I, hL_min_h⟩ := Finset.mem_image.mp (Finset.min'_mem H_plat hH_ne)
    obtain ⟨L_max, hL_max_I, hL_max_h⟩ := Finset.mem_image.mp (Finset.max'_mem H_plat hH_ne)
    have hmin_b : |z_b0 - (Φ (Q.ancestor j).center) (Fin.last n)| ≤ 3 * s_j := by
      dsimp [z_b0]; rw [← hL_min_h]
      exact height_diff_le_of_mem_ball halign hL_min_I (hI_ball L_min hL_min_I)
    have hmax_b : |z_t0 - (Φ (Q.ancestor j).center) (Fin.last n)| ≤ 3 * s_j := by
      dsimp [z_t0]; rw [← hL_max_h]
      exact height_diff_le_of_mem_ball halign hL_max_I (hI_ball L_max hL_max_I)
    rw [abs_le] at hmin_b hmax_b ⊢; dsimp [z_b, z_t] at hζ
    constructor <;> linarith only [hζ.1, hζ.2, hmin_b.1, hmax_b.2, h2h_le_sj]
  have hP_ball_of_Icc : ∀ {P : ClosedCylinder n},
      P.axisCenter = (Φ (Q.ancestor j).center).initCoords → P.radius = r →
      P.zMin ∈ Set.Icc z_b z_t → P.zMax ∈ Set.Icc z_b z_t →
      P.carrier ⊆ Metric.ball (Φ (Q.ancestor j).center) (4 * s_j) := by
    intro P hPc hPr hmin hmax
    have hsub1 : P.carrier ⊆ Metric.closedBall (Φ (Q.ancestor j).center) ((7 / 2 : ℝ) * s_j) :=
      P.carrier_subset_closedBall (R_horiz := (7 / 8 : ℝ) * s_j) (R_vert := (13 / 4 : ℝ) * s_j)
        (R_tot := (7 / 2 : ℝ) * s_j) hPc.symm (hPr ▸ hr_Icc.2)
        (hz_vert_bound P.zMin hmin) (hz_vert_bound P.zMax hmax)
        (by nlinarith only [sq_nonneg s_j]) (by positivity)
    exact hsub1.trans (Metric.closedBall_subset_ball (by linarith only [hs_j]))
  have hP_t_ball := hP_ball_of_Icc (P := P_t) rfl rfl
    ⟨by linarith only [hz_order.1, hz_order.2.1], hz_order.2.2.le⟩
    ⟨by linarith only [hz_order.1, hz_order.2.1, hz_order.2.2], le_rfl⟩
  have hP_b_ball := hP_ball_of_Icc (P := P_b) rfl rfl
    ⟨le_rfl, by linarith only [hz_order.1, hz_order.2.1, hz_order.2.2]⟩
    ⟨hz_order.1.le, by linarith only [hz_order.2.1, hz_order.2.2]⟩
  have hplane_witness_of_mem : ∀ {z₀ : ℝ}, z₀ ∈ H_plat →
      ∀ u : EuclideanSpace ℝ (Fin n),
        u.snocCoords z₀ ∈ Metric.ball (Φ (Q.ancestor (j + N)).center) (2 * s_jN) →
        ∃ y ∈ Φ '' μ.support, dist y (u.snocCoords z₀) ≤ (1 / 2) * h_step := by
    intro z₀ hz₀ u huB
    obtain ⟨L₀, hL₀_I, hL₀_h⟩ := Finset.mem_image.mp hz₀
    have hp_hyp : u.snocCoords z₀ ∈ Φ '' (L₀ : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
      rw [halign L₀ hL₀_I, SetLike.mem_coe, EuclideanSpace.mem_hyperplane_iff]; simp [hL₀_h]
    obtain ⟨w, hwL, hwp⟩ := hp_hyp
    have hwB : w ∈ (Q.ancestor (j + N)).ball := by
      rw [cube_ball_eq, Metric.mem_ball, ← Φ.dist_map, hwp]; exact huB
    have h42 : 21 * (2 : ℝ) ^ (m - (j + N)) * ε₀ * (2 * s_jN) =
        42 * (2 : ℝ) ^ (m - (j + N)) * ε₀ * s_jN := by ring
    have h13 : (2 / (3 * (K + 1 : ℝ))) * h_step ≤ (1 / 3 : ℝ) * h_step := by
      refine mul_le_mul_of_nonneg_right ?_ hh_pos.le
      have : (2 : ℝ) ≤ (K + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hK_pos
      calc 2 / (3 * (K + 1 : ℝ)) ≤ 2 / (3 * 2 : ℝ) := by gcongr
        _ = 1 / 3 := by norm_num
    have hinf_w : Metric.infDist w μ.support < (1 / 2) * h_step :=
      (infDist_source_le_of_bilateral (Q.ancestor (j + N)).center_mem_set (by positivity)
        happrox_jN.2.2.2 (mem_planeFamilyUnion_iff.mpr ⟨L₀, hL₀_I, hwL⟩) hwB).trans_lt
        (by linarith only [h42, hε_app_lt, h13, hh_pos])
    obtain ⟨x, hxS, hwx⟩ := (Metric.infDist_lt_iff ⟨Q.center, Q.center_mem_set⟩).mp hinf_w
    refine ⟨Φ x, mem_image_of_mem Φ hxS, ?_⟩
    rw [← hwp, Φ.dist_map, dist_comm]; exact hwx.le
  have hplane_t_witness : ∀ u : EuclideanSpace ℝ (Fin n),
      u.snocCoords (z_t - 2 * h_step) ∈
        Metric.ball (Φ (Q.ancestor (j + N)).center) (2 * s_jN) →
      ∃ y ∈ Φ '' μ.support, dist y (u.snocCoords (z_t - 2 * h_step)) ≤ (1 / 2) * h_step :=
    hplane_witness_of_mem (by convert Finset.max'_mem H_plat hH_ne using 1; dsimp [z_t, z_t0]; ring)
  have hplane_b_witness : ∀ u : EuclideanSpace ℝ (Fin n),
      u.snocCoords (z_b + 2 * h_step) ∈
        Metric.ball (Φ (Q.ancestor (j + N)).center) (2 * s_jN) →
      ∃ y ∈ Φ '' μ.support, dist y (u.snocCoords (z_b + 2 * h_step)) ≤ (1 / 2) * h_step :=
    hplane_witness_of_mem (by convert Finset.min'_mem H_plat hH_ne using 1; dsimp [z_b, z_b0]; ring)
  have hr_diam : ENNReal.ofReal r ≤ Metric.ediam μ.support := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans hscale
    have hsj_le_sm : s_j ≤ (Q.ancestor m).sideLength := by
      dsimp only [s_j]
      rw [ancestor_sideLength_sub Q (by omega : j ≤ m)]
      exact le_mul_of_one_le_right (Q.ancestor j).sideLength_nonneg (one_le_pow₀ one_le_two)
    linarith only [hr_Icc.2, hsj_le_sm, hs_j]
  have hwit_ball_jN : ∀ (z₀ : ℝ) (u : EuclideanSpace ℝ (Fin n)),
      z₀ ∈ Set.Icc z_b z_t → dist u (Φ (Q.ancestor j).center).initCoords ≤ r / 2 →
      u.snocCoords z₀ ∈ Metric.ball (Φ (Q.ancestor (j + N)).center) (2 * s_jN) := by
    intro z₀ u hz₀ hu
    have hsub : (Q.ancestor j).carrier ⊆ (Q.ancestor (j + N)).carrier := by
      simpa [DavidSemmesLattice.Cube.ancestor_add] using (Q.ancestor j).carrier_subset_ancestor N
    have hc := (Q.ancestor (j + N)).carrier_subset_ball_div_sixteen
      (hsub (Q.ancestor j).center_mem_carrier)
    have h8 : 8 * s_j ≤ s_jN := by
      rw [hsjN_eq_j]
      have h2N : (8 : ℝ) ≤ (2 : ℝ) ^ N :=
        (by norm_num : (8 : ℝ) ≤ (2 : ℝ) ^ 3).trans (pow_le_pow_right₀ one_le_two hN)
      exact (mul_le_mul_of_nonneg_right h2N hs_j.le).trans_eq (mul_comm _ _)
    have hp_xj : dist (u.snocCoords z₀) (Φ (Q.ancestor j).center) ≤ 4 * s_j := by
      have h1 : dist (u.snocCoords z₀)
          ((Φ (Q.ancestor j).center).initCoords.snocCoords z₀) ≤ r / 2 := by
        rw [(EuclideanSpace.isometry_snocCoords_const n z₀).dist_eq]; exact hu
      have h2 : dist ((Φ (Q.ancestor j).center).initCoords.snocCoords z₀)
          (Φ (Q.ancestor j).center) = |z₀ - (Φ (Q.ancestor j).center) (Fin.last n)| := by
        conv_lhs =>
          arg 2; rw [← EuclideanSpace.snocCoords_initCoords_last (Φ (Q.ancestor j).center)]
        rw [dist_eq_norm, ← EuclideanSpace.snocCoords_sub, sub_self,
          ← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.norm_sq_snocCoords, sq_abs]
        simp
      have h3 := hz_vert_bound z₀ hz₀
      linarith only [dist_triangle (u.snocCoords z₀)
        ((Φ (Q.ancestor j).center).initCoords.snocCoords z₀) (Φ (Q.ancestor j).center),
        h1, h2, h3, hr_Icc.2, hs_j]
    rw [Metric.mem_ball, ← Φ.dist_map] at hc; rw [Metric.mem_ball]
    linarith only [dist_triangle (u.snocCoords z₀)
      (Φ (Q.ancestor j).center) (Φ (Q.ancestor (j + N)).center), hp_xj, hc, h8, hs_j]
  have hmeas_P_t := cylinder_measure_real_bounds (z₀ := z_t - 2 * h_step) (P := P_t) hμ Φ hs_j
    hr_Icc.1 hh_pos (by linarith only [h2h_le_sj, hr_Icc.1, hs_j]) hr_diam rfl rfl
    ⟨by dsimp [P_t]; linarith only [hz_t_gap.1, hh_pos], by dsimp [P_t]; linarith only [hh_pos]⟩
    hP_t_ball fun u hu ↦
      (hplane_t_witness u (hwit_ball_jN (z_t - 2 * h_step) u
        ⟨by linarith only [hz_order.1, hz_order.2.1, hz_t_gap.1, hz_t_gap.2, hh_pos],
         by linarith only [hh_pos]⟩ hu)).imp fun _ h ↦ ⟨h.1, by linarith only [h.2]⟩
  have hmeas_P_b := cylinder_measure_real_bounds (z₀ := z_b + 2 * h_step) (P := P_b) hμ Φ hs_j
    hr_Icc.1 hh_pos (by linarith only [h2h_le_sj, hr_Icc.1, hs_j]) hr_diam rfl rfl
    ⟨by dsimp [P_b]; linarith only [hh_pos], by dsimp [P_b]; linarith only [hz_b_gap.1, hh_pos]⟩
    hP_b_ball fun u hu ↦
      (hplane_b_witness u (hwit_ball_jN (z_b + 2 * h_step) u
        ⟨by linarith only [hh_pos],
         by linarith only [hz_b_gap.1, hz_b_gap.2, hz_order.2.1, hz_order.2.2, hh_pos]⟩ hu)).imp
        fun _ h ↦ ⟨h.1, by linarith only [h.2]⟩
  refine ⟨ε₁, hε₁_lo, hε₁_hi, hε₁_le, ⟨{
    Φ := Φ, j := j, hj := hj, r := r, z_b := z_b, z_b' := z_b', z_t' := z_t', z_t := z_t
    P_b := P_b, P_t := P_t, hP_b_center := rfl, hP_b_radius := rfl, hP_b_z := ⟨rfl, rfl⟩
    hP_t_center := rfl, hP_t_radius := rfl, hP_t_z := ⟨rfl, rfl⟩
    hr_lo := hr_Icc.1, hr_hi := hr_Icc.2, hz_order := hz_order, hsep_tb := hsep_tb
    hz_t_gap := by simpa only [h_step, s_jN, mul_assoc] using hz_t_gap
    hz_b_gap := by simpa only [h_step, s_jN, mul_assoc] using hz_b_gap
    hslab_supp := fun y hy ↦ (hslab_and_gap y hy).1
    hP_t_ball := hP_t_ball, hP_b_ball := hP_b_ball, hthin := hthin
    hface_gap := fun y hy ↦ by simpa only [K, h_step, s_jN, mul_assoc] using (hslab_and_gap y hy).2
    hplane_t_witness := by simpa only [h_step, s_jN, mul_assoc] using hplane_t_witness
    hplane_b_witness := by simpa only [h_step, s_jN, mul_assoc] using hplane_b_witness
    hmeas_P_t := hmeas_P_t, hmeas_P_b := hmeas_P_b
  }⟩⟩

end TwoCylinder

end Papers.arxiv_2509_26547
