module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Abedi, Alexis A. Dowhuszko, Mehdi
   Sookhak, Risto Wichman, "Guaranteeing Line-of-Sight Wireless Connectivity in Stochastic
   Environments with Random Obstacles", arXiv:2507.21676, https://arxiv.org/abs/2507.21676.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2507_21676/README.md.
-/

public import Papers.arxiv_2507_21676.Visibility
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Hyper-Triangulation Visibility Bounds and Domain Structures

This module formalizes Lemmas 1, 2, and the obstacle-free case of Lemma 3 of Section III.A of
Abedi et al., *Guaranteeing Line-of-Sight Wireless Connectivity in Stochastic Environments with
Random Obstacles* (`arXiv:2507.21676`), together with the geometric domain structures and
algebraic inradius inequalities used for obstacle-perforated layouts.

## Main declarations

* `nonempty_triangleVisibility_of_le_sqrt_three_mul`: Lemma 1, proving $\mathcal{V}_r(p) \neq
  \emptyset$ whenever
  $p \in \mathcal{HT}(R, L)$ with $0 < r$ and $R \le \sqrt{3}\,r$.
* `subset_triangleVisibility_of_le`: Lemma 2, proving
  $X \in \mathcal{V}_r(p)$ for every $X \in p$ whenever $p \in \mathcal{HT}(R, L)$ with $R \le r$.
* `ObstacleFreeDomain`, `ObstacleInradiusDomain`: geometric models of a convex layout without
  obstacles and a polygonal layout perforated by open connected obstacles whose convex hulls
  have inradius at least $\delta_{\min}$.
* `visibility_to_inside_triangle_no_obstacle`: Lemma 3, proving that for an obstacle-free
  convex layout, $X \in \mathcal{V}_r(p)$ implies $X \in \mathcal{V}_r(Q)$ for all $Q \in p$
  regardless of $R$.
* `goldenConjugate`, `goldenConjugate_pow_five_bound`, `cubic_root_inradius_poly_bound`:
  exact polynomial bounds governing the obstacle inradius thresholds of Lemmas 3 and 4.

## Source correspondence

* `nonempty_triangleVisibility_of_le_sqrt_three_mul`: Lemma 1
  (`\label{lemma:non-empty-visibility}`, `main.tex:431-435`).
* `subset_triangleVisibility_of_le`: Lemma 2 (`\label{lemma:Covering-visibility}`,
  `main.tex:437-441`).
* `visibility_to_inside_triangle_no_obstacle`: Lemma 3
  (`\label{Lemma:visibility_to_inside_triangle_no_obstacle}`, `main.tex:449-453`, obstacle-free
  case).

## Formalization Notes

* None in the obstacle-free statements proved in this module. The large-obstacle threshold
  discrepancy in Lemma 3 (`main.tex:450`) is formalized with a counterexample and sharp bound in
  `Papers.arxiv-2507.21676.ObstacleVisibility`.
-/

public section

namespace Papers.arxiv_2507_21676

noncomputable section

/-- Distance from any vertex of a triangle to any point inside the triangle is bounded by the
maximum side length of the triangle. -/
theorem dist_vertex_le_maxSideLength_of_mem {p : Triangle2D} {X : Point2D} (hX : X ∈ p.toSet) :
    dist p.v₀ X ≤ p.maxSideLength ∧
    dist p.v₁ X ≤ p.maxSideLength ∧
    dist p.v₂ X ≤ p.maxSideLength := by
  rcases (p.mem_toSet_iff X).mp hX with ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
  have hbound : ∀ v : Point2D,
      dist v p.v₀ ≤ p.maxSideLength →
      dist v p.v₁ ≤ p.maxSideLength →
      dist v p.v₂ ≤ p.maxSideLength →
      dist v (w₀ • p.v₀ + w₁ • p.v₁ + w₂ • p.v₂) ≤ p.maxSideLength := by
    intro v hv₀ hv₁ hv₂
    have hv : v = w₀ • v + w₁ • v + w₂ • v := by
      rw [← add_smul, ← add_smul, hsum, one_smul]
    rw [dist_eq_norm, hv]
    have hdiff : (w₀ • v + w₁ • v + w₂ • v) - (w₀ • p.v₀ + w₁ • p.v₁ + w₂ • p.v₂) =
        w₀ • (v - p.v₀) + w₁ • (v - p.v₁) + w₂ • (v - p.v₂) := by module
    rw [hdiff]
    calc
      ‖w₀ • (v - p.v₀) + w₁ • (v - p.v₁) + w₂ • (v - p.v₂)‖
        ≤ ‖w₀ • (v - p.v₀) + w₁ • (v - p.v₁)‖ + ‖w₂ • (v - p.v₂)‖ := norm_add_le _ _
      _ ≤ ‖w₀ • (v - p.v₀)‖ + ‖w₁ • (v - p.v₁)‖ + ‖w₂ • (v - p.v₂)‖ := by
        gcongr; exact norm_add_le _ _
      _ = w₀ * dist v p.v₀ + w₁ * dist v p.v₁ + w₂ * dist v p.v₂ := by
        simp [norm_smul, Real.norm_of_nonneg hw₀, Real.norm_of_nonneg hw₁,
          Real.norm_of_nonneg hw₂, dist_eq_norm]
      _ ≤ w₀ * p.maxSideLength + w₁ * p.maxSideLength + w₂ * p.maxSideLength := by
        gcongr
      _ = p.maxSideLength := by linear_combination p.maxSideLength * hsum
  refine ⟨?_, ?_, ?_⟩
  · exact hbound p.v₀ (by simp [p.maxSideLength_nonneg])
      p.dist_v₀_v₁_le_maxSideLength (by rw [dist_comm]; exact p.dist_v₂_v₀_le_maxSideLength)
  · exact hbound p.v₁ (by rw [dist_comm]; exact p.dist_v₀_v₁_le_maxSideLength)
      (by simp [p.maxSideLength_nonneg]) p.dist_v₁_v₂_le_maxSideLength
  · exact hbound p.v₂ p.dist_v₂_v₀_le_maxSideLength
      (by rw [dist_comm]; exact p.dist_v₁_v₂_le_maxSideLength) (by simp [p.maxSideLength_nonneg])

/-- Lemma 2: if $p$ is a triangle in a hyper-triangulation
$\mathcal{HT}(R, L)$ with $R \le r$, then every point $X \in p$ lies in $\mathcal{V}_r(p)$. -/
theorem subset_triangleVisibility_of_le {L : Set Point2D} {R r : ℝ} (hRr : R ≤ r)
    (ht : HyperTriangulation L R) (i : Fin ht.M) {X : Point2D} (hX : X ∈ (ht.tri i).toSet) :
    X ∈ triangleVisibility L r (ht.tri i) := by
  have hsub := ht.subset_layout i
  have hXL : X ∈ L := hsub hX
  have hd := dist_vertex_le_maxSideLength_of_mem hX
  have hmax : (ht.tri i).maxSideLength ≤ r := (ht.side_le i).trans hRr
  simp only [mem_triangleVisibility_iff, mem_pointVisibility_iff]
  refine ⟨⟨hXL, ?_, hd.1.trans hmax⟩, ⟨hXL, ?_, hd.2.1.trans hmax⟩,
    ⟨hXL, ?_, hd.2.2.trans hmax⟩⟩
  · exact ((ht.tri i).convex_toSet.segment_subset (ht.tri i).v₀_mem_toSet hX).trans hsub
  · exact ((ht.tri i).convex_toSet.segment_subset (ht.tri i).v₁_mem_toSet hX).trans hsub
  · exact ((ht.tri i).convex_toSet.segment_subset (ht.tri i).v₂_mem_toSet hX).trans hsub

private lemma jung_circumcenter_algebra {c xw ysq : ℝ} (hc : 0 < c) (hysq : 0 < ysq)
    (hu₀_pos : 0 < xw ^ 2 + ysq - c ^ 2 / 4)
    (h12 : (xw + c / 2) ^ 2 + ysq ≤ c ^ 2)
    (h20 : (xw - c / 2) ^ 2 + ysq ≤ c ^ 2) :
    let u₀ := xw ^ 2 + ysq - c ^ 2 / 4
    let w₂ := u₀ / (2 * ysq)
    let w₀ := (1 - w₂) / 2 - w₂ * xw / c
    let w₁ := (1 - w₂) / 2 + w₂ * xw / c
    0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
      w₀ * (c / 2) - w₁ * (c / 2) + w₂ * xw = 0 ∧
      (c / 2) ^ 2 + w₂ ^ 2 * ysq ≤ c ^ 2 / 3 ∧
      xw ^ 2 + (w₂ - 1) ^ 2 * ysq ≤ c ^ 2 / 3 := by
  dsimp only
  set u₀ := xw ^ 2 + ysq - c ^ 2 / 4
  set w₂ := u₀ / (2 * ysq)
  set w₀ := (1 - w₂) / 2 - w₂ * xw / c
  set w₁ := (1 - w₂) / 2 + w₂ * xw / c
  have hu₀_le_plus : u₀ ≤ c * (c / 2 - xw) := by
    have hdiff : u₀ - c * (c / 2 - xw) = ((xw + c / 2) ^ 2 + ysq) - c ^ 2 := by
      dsimp [u₀]; ring
    linarith
  have hu₀_le_minus : u₀ ≤ c * (c / 2 + xw) := by
    have hdiff : u₀ - c * (c / 2 + xw) = ((xw - c / 2) ^ 2 + ysq) - c ^ 2 := by
      dsimp [u₀]; ring
    linarith
  have hw₂_nonneg : 0 ≤ w₂ := by dsimp [w₂]; positivity
  have hw₀_nonneg : 0 ≤ w₀ := by
    have hw₀_eq : w₀ = ((c - 2 * xw) * (c * (c / 2 + xw) + u₀)) / (4 * ysq * c) := by
      dsimp [w₀, w₂, u₀]; field_simp; ring
    rw [hw₀_eq]
    exact div_nonneg (mul_nonneg (by nlinarith) (by nlinarith)) (by positivity)
  have hw₁_nonneg : 0 ≤ w₁ := by
    have hw₁_eq : w₁ = ((c + 2 * xw) * (c * (c / 2 - xw) + u₀)) / (4 * ysq * c) := by
      dsimp [w₁, w₂, u₀]; field_simp; ring
    rw [hw₁_eq]
    exact div_nonneg (mul_nonneg (by nlinarith) (by nlinarith)) (by positivity)
  have hsum : w₀ + w₁ + w₂ = 1 := by dsimp [w₀, w₁]; ring
  have hlin : w₀ * (c / 2) - w₁ * (c / 2) + w₂ * xw = 0 := by
    dsimp [w₀, w₁]; field_simp; ring
  have hrad1 : (c / 2) ^ 2 + w₂ ^ 2 * ysq = c ^ 2 / 4 + u₀ ^ 2 / (4 * ysq) := by
    dsimp [w₂]; field_simp; ring
  have hrad2 : xw ^ 2 + (w₂ - 1) ^ 2 * ysq = c ^ 2 / 4 + u₀ ^ 2 / (4 * ysq) := by
    dsimp [w₂, u₀]; field_simp; ring
  have hub : c ^ 2 / 4 + u₀ ^ 2 / (4 * ysq) ≤ c ^ 2 / 3 := by
    rw [_root_.div_add_div _ _ (by norm_num) (by positivity),
      div_le_div_iff₀ (by positivity) (by norm_num)]
    have hx_abs : |xw| ≤ c / 2 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hu₀_abs : u₀ ≤ c * (c / 2 - |xw|) := by
      rcases le_total 0 xw with hxp | hxn
      · rw [abs_of_nonneg hxp]; exact hu₀_le_plus
      · rw [abs_of_nonpos hxn]; linarith
    have hysq_eq : ysq = u₀ + c ^ 2 / 4 - xw ^ 2 := by dsimp [u₀]; ring
    have hsqa : |xw| ^ 2 = xw ^ 2 := sq_abs xw
    have hstep2 : 3 * (c * (c / 2 - |xw|)) ^ 2 - c ^ 2 * (c * (c / 2 - |xw|)) -
        c ^ 2 * (c ^ 2 / 4 - xw ^ 2) = 2 * c ^ 2 * |xw| * (2 * |xw| - c) := by
      rw [← hsqa]; ring
    have hstep3 : 2 * c ^ 2 * |xw| * (2 * |xw| - c) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have hpoly : 3 * u₀ ^ 2 - c ^ 2 * u₀ - c ^ 2 * (c ^ 2 / 4 - xw ^ 2) ≤ 0 := by
      by_cases hu_small : 3 * u₀ ≤ c ^ 2
      · have hxw_sq_le : xw ^ 2 ≤ c ^ 2 / 4 := by nlinarith
        nlinarith
      · push Not at hu_small
        have hd : 0 ≤ c * (c / 2 - |xw|) - u₀ := by linarith
        have hfac : (3 * (c * (c / 2 - |xw|)) ^ 2 - c ^ 2 * (c * (c / 2 - |xw|))) -
            (3 * u₀ ^ 2 - c ^ 2 * u₀) =
            (c * (c / 2 - |xw|) - u₀) * (3 * (c * (c / 2 - |xw|) + u₀) - c ^ 2) := by ring
        have hnn : 0 ≤ (c * (c / 2 - |xw|) - u₀) * (3 * (c * (c / 2 - |xw|) + u₀) - c ^ 2) :=
          mul_nonneg hd (by linarith)
        linarith
    rw [hysq_eq]
    linarith
  exact ⟨hw₀_nonneg, hw₁_nonneg, hw₂_nonneg, hsum, hlin,
    hrad1.trans_le hub, hrad2.trans_le hub⟩

private lemma triangle_jung_bound_longest_v₀_v₁ (v₀ v₁ v₂ : Point2D)
    (h12 : dist v₁ v₂ ≤ dist v₀ v₁) (h20 : dist v₂ v₀ ≤ dist v₀ v₁) :
    ∃ X ∈ (⟨v₀, v₁, v₂⟩ : Triangle2D).toSet,
      dist X v₀ ≤ dist v₀ v₁ / Real.sqrt 3 ∧
      dist X v₁ ≤ dist v₀ v₁ / Real.sqrt 3 ∧
      dist X v₂ ≤ dist v₀ v₁ / Real.sqrt 3 := by
  set c := dist v₀ v₁
  have hc_nonneg : 0 ≤ c := dist_nonneg
  have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  by_cases hc0 : c = 0
  · have hv01 : v₀ = v₁ := dist_eq_zero.mp hc0
    have hd20 : dist v₂ v₀ = 0 := le_antisymm (hc0 ▸ h20) dist_nonneg
    have hv20 : v₂ = v₀ := dist_eq_zero.mp hd20
    refine ⟨v₀, (⟨v₀, v₁, v₂⟩ : Triangle2D).v₀_mem_toSet, ?_, ?_, ?_⟩
    · simp [hc0]
    · rw [hv01]; simp [hc0]
    · rw [hv20]; simp [hc0]
  · have hc_pos : 0 < c := lt_of_le_of_ne hc_nonneg (Ne.symm hc0)
    let M : Point2D := (1 / 2 : ℝ) • v₀ + (1 / 2 : ℝ) • v₁
    have hM_mem : M ∈ (⟨v₀, v₁, v₂⟩ : Triangle2D).toSet := by
      rw [Triangle2D.mem_toSet_iff]
      exact ⟨1 / 2, 1 / 2, 0, by norm_num, by norm_num, le_rfl, by norm_num, by simp [M]⟩
    let u : Point2D := v₀ - M
    let w : Point2D := v₂ - M
    have hv₀M : v₀ = M + u := by dsimp [u]; abel
    have hv₁M : v₁ = M - u := by dsimp [u, M]; ext i; simp; ring
    have hv₂M : v₂ = M + w := by dsimp [w]; abel
    have hu_norm : ‖u‖ = c / 2 := by
      have hu_eq : u = (1 / 2 : ℝ) • (v₀ - v₁) := by dsimp [u, M]; ext i; simp; ring
      rw [hu_eq, norm_smul, Real.norm_of_nonneg (by norm_num), ← dist_eq_norm]
      ring
    have hu_sq : ‖u‖ ^ 2 = c ^ 2 / 4 := by rw [hu_norm]; ring
    have h12_sq : ‖w + u‖ ^ 2 ≤ c ^ 2 := by
      have hdiff : v₂ - v₁ = w + u := by rw [hv₁M, hv₂M]; abel
      rw [← hdiff, ← dist_eq_norm, dist_comm]
      exact pow_le_pow_left₀ dist_nonneg h12 2
    have h20_sq : ‖w - u‖ ^ 2 ≤ c ^ 2 := by
      have hdiff : v₂ - v₀ = w - u := by rw [hv₀M, hv₂M]; abel
      rw [← hdiff, ← dist_eq_norm]
      exact pow_le_pow_left₀ dist_nonneg h20 2
    have hpar : ‖w + u‖ ^ 2 + ‖w - u‖ ^ 2 = 2 * (‖w‖ ^ 2 + ‖u‖ ^ 2) :=
      parallelogram_law_with_norm ℝ w u
    have hw_sq_le : ‖w‖ ^ 2 ≤ 3 * c ^ 2 / 4 := by linarith
    by_cases hw_le : ‖w‖ ^ 2 ≤ ‖u‖ ^ 2
    · have hsq3 : Real.sqrt 3 ≤ 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by norm_num)
      refine ⟨M, hM_mem, ?_, ?_, ?_⟩
      · have hdist0 : dist M v₀ = c / 2 := by rw [dist_eq_norm, hv₀M]; simp [hu_norm]
        rw [hdist0, div_le_div_iff₀ (by norm_num) hsqrt3_pos]; nlinarith
      · have hdist1 : dist M v₁ = c / 2 := by rw [dist_eq_norm, hv₁M]; simp [hu_norm]
        rw [hdist1, div_le_div_iff₀ (by norm_num) hsqrt3_pos]; nlinarith
      · have hw_le_u : ‖w‖ ≤ c / 2 := by
          rw [← hu_norm]; exact (sq_le_sq₀ (norm_nonneg w) (norm_nonneg u)).mp hw_le
        have hdist2 : dist M v₂ = ‖w‖ := by rw [dist_eq_norm, hv₂M]; simp
        rw [hdist2, le_div_iff₀ hsqrt3_pos]; nlinarith
    · push Not at hw_le
      let e₁ : Point2D := (2 / c) • u
      have he₁_norm : ‖e₁‖ = 1 := by
        dsimp [e₁]; rw [norm_smul, Real.norm_of_nonneg (by positivity), hu_norm]; field_simp
      let xw : ℝ := inner ℝ w e₁
      let vperp : Point2D := w - xw • e₁
      have hxw_eq : u = (c / 2) • e₁ := by dsimp [e₁]; rw [smul_smul]; field_simp; simp
      have hvperp_inner : inner ℝ vperp e₁ = 0 := by
        dsimp [vperp, xw]
        rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, he₁_norm]
        simp
      have hw_decomp : w = xw • e₁ + vperp := by dsimp [vperp]; abel
      have horth : ∀ α β : ℝ, ‖α • e₁ + β • vperp‖ ^ 2 = α ^ 2 + β ^ 2 * ‖vperp‖ ^ 2 := by
        intro α β
        rw [norm_add_sq_real]
        have h0 : inner ℝ (α • e₁) (β • vperp) = 0 := by
          rw [inner_smul_left, inner_smul_right, real_inner_comm, hvperp_inner]; ring
        have hn1 : ‖α • e₁‖ ^ 2 = α ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, he₁_norm, mul_one, sq_abs]
        have hn2 : ‖β • vperp‖ ^ 2 = β ^ 2 * ‖vperp‖ ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        linarith
      have hw_pyth : ‖w‖ ^ 2 = xw ^ 2 + ‖vperp‖ ^ 2 := by
        calc ‖w‖ ^ 2 = ‖xw • e₁ + vperp‖ ^ 2 := by rw [← hw_decomp]
          _ = ‖xw • e₁ + (1 : ℝ) • vperp‖ ^ 2 := by simp
          _ = xw ^ 2 + ‖vperp‖ ^ 2 := by rw [horth]; ring
      have hw_add_u_sq : ‖w + u‖ ^ 2 = (xw + c / 2) ^ 2 + ‖vperp‖ ^ 2 := by
        have hwu : w + u = (xw + c / 2) • e₁ + (1 : ℝ) • vperp := by
          rw [hw_decomp, hxw_eq]; module
        rw [hwu, horth]; ring
      have hw_sub_u_sq : ‖w - u‖ ^ 2 = (xw - c / 2) ^ 2 + ‖vperp‖ ^ 2 := by
        have hwu : w - u = (xw - c / 2) • e₁ + (1 : ℝ) • vperp := by
          rw [hw_decomp, hxw_eq]; module
        rw [hwu, horth]; ring
      have hy_pos : 0 < ‖vperp‖ ^ 2 := by
        by_contra hle0
        push Not at hle0
        have hy0 : ‖vperp‖ ^ 2 = 0 := le_antisymm hle0 (sq_nonneg _)
        have hxw_gt : c ^ 2 / 4 < xw ^ 2 := by linarith
        have h1 : (xw + c / 2) ^ 2 ≤ c ^ 2 := by linarith
        have h2 : (xw - c / 2) ^ 2 ≤ c ^ 2 := by linarith
        nlinarith
      rcases jung_circumcenter_algebra (c := c) (xw := xw) (ysq := ‖vperp‖ ^ 2)
        hc_pos hy_pos (by linarith) (by linarith) (by linarith) with
        ⟨hw₀_nn, hw₁_nn, hw₂_nn, hsum, hlin, hrad1, hrad2⟩
      set u₀ := xw ^ 2 + ‖vperp‖ ^ 2 - c ^ 2 / 4
      set w₂ := u₀ / (2 * ‖vperp‖ ^ 2)
      set w₀ := (1 - w₂) / 2 - w₂ * xw / c
      set w₁ := (1 - w₂) / 2 + w₂ * xw / c
      let X : Point2D := w₀ • v₀ + w₁ • v₁ + w₂ • v₂
      have hX_mem : X ∈ (⟨v₀, v₁, v₂⟩ : Triangle2D).toSet := by
        rw [Triangle2D.mem_toSet_iff]
        exact ⟨w₀, w₁, w₂, hw₀_nn, hw₁_nn, hw₂_nn, hsum, rfl⟩
      have hX_eq : X = M + w₂ • vperp := by
        dsimp [X]
        rw [hv₀M, hv₁M, hv₂M, hxw_eq, hw_decomp]
        calc
          w₀ • (M + (c / 2) • e₁) + w₁ • (M - (c / 2) • e₁) +
              w₂ • (M + (xw • e₁ + vperp))
            = (w₀ + w₁ + w₂) • M +
                (w₀ * (c / 2) - w₁ * (c / 2) + w₂ * xw) • e₁ + w₂ • vperp := by module
          _ = M + w₂ • vperp := by rw [hsum, hlin, one_smul, zero_smul, add_zero]
      have hub_sq : c ^ 2 / 3 = (c / Real.sqrt 3) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]
      refine ⟨X, hX_mem, ?_, ?_, ?_⟩
      · have hXv₀ : X - v₀ = -(c / 2) • e₁ + w₂ • vperp := by rw [hX_eq, hv₀M, hxw_eq]; module
        have hd0 : dist X v₀ ^ 2 ≤ (c / Real.sqrt 3) ^ 2 := by
          rw [dist_eq_norm, hXv₀, horth, ← hub_sq]; linarith
        exact (sq_le_sq₀ dist_nonneg (by positivity)).mp hd0
      · have hXv₁ : X - v₁ = (c / 2) • e₁ + w₂ • vperp := by rw [hX_eq, hv₁M, hxw_eq]; module
        have hd1 : dist X v₁ ^ 2 ≤ (c / Real.sqrt 3) ^ 2 := by
          rw [dist_eq_norm, hXv₁, horth, ← hub_sq]; linarith
        exact (sq_le_sq₀ dist_nonneg (by positivity)).mp hd1
      · have hXv₂ : X - v₂ = (-xw) • e₁ + (w₂ - 1) • vperp := by
          rw [hX_eq, hv₂M, hw_decomp]; module
        have hd2 : dist X v₂ ^ 2 ≤ (c / Real.sqrt 3) ^ 2 := by
          rw [dist_eq_norm, hXv₂, horth, ← hub_sq]; linarith
        exact (sq_le_sq₀ dist_nonneg (by positivity)).mp hd2

/-- Lemma 1: if $p$ is a triangle in a hyper-triangulation
$\mathcal{HT}(R, L)$ with $R \le \sqrt{3}\,r$, then $\mathcal{V}_r(p) \neq \emptyset$. -/
theorem nonempty_triangleVisibility_of_le_sqrt_three_mul {L : Set Point2D} {R r : ℝ}
    (hRr : R ≤ Real.sqrt 3 * r)
    (ht : HyperTriangulation L R) (i : Fin ht.M) :
    (triangleVisibility L r (ht.tri i)).Nonempty := by
  let p := ht.tri i
  have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hbound : ∃ X ∈ p.toSet,
      dist X p.v₀ ≤ r ∧ dist X p.v₁ ≤ r ∧ dist X p.v₂ ≤ r := by
    by_cases h1 : dist p.v₁ p.v₂ ≤ dist p.v₀ p.v₁ ∧ dist p.v₂ p.v₀ ≤ dist p.v₀ p.v₁
    · rcases triangle_jung_bound_longest_v₀_v₁ p.v₀ p.v₁ p.v₂ h1.1 h1.2 with
        ⟨X, hX, d0, d1, d2⟩
      have hd : dist p.v₀ p.v₁ / Real.sqrt 3 ≤ r := by
        rw [div_le_iff₀ hsqrt3_pos, mul_comm]
        exact (p.dist_v₀_v₁_le_maxSideLength.trans (ht.side_le i)).trans hRr
      exact ⟨X, hX, d0.trans hd, d1.trans hd, d2.trans hd⟩
    · by_cases h2 : dist p.v₂ p.v₀ ≤ dist p.v₁ p.v₂
      · have h01 : dist p.v₀ p.v₁ ≤ dist p.v₁ p.v₂ := by
          by_contra hlt; push Not at hlt; exact h1 ⟨hlt.le, h2.trans hlt.le⟩
        rcases triangle_jung_bound_longest_v₀_v₁ p.v₁ p.v₂ p.v₀ h2 h01 with
          ⟨X, hX, d1, d2, d0⟩
        have hX' : X ∈ p.toSet := by
          rw [Triangle2D.toSet_def] at hX ⊢
          convert hX using 2; ext x; simp [or_left_comm, or_comm]
        have hd : dist p.v₁ p.v₂ / Real.sqrt 3 ≤ r := by
          rw [div_le_iff₀ hsqrt3_pos, mul_comm]
          exact (p.dist_v₁_v₂_le_maxSideLength.trans (ht.side_le i)).trans hRr
        exact ⟨X, hX', d0.trans hd, d1.trans hd, d2.trans hd⟩
      · push Not at h2
        have h02 : dist p.v₀ p.v₁ ≤ dist p.v₂ p.v₀ := by
          by_contra hlt; push Not at hlt
          exact h1 ⟨(lt_trans h2 hlt).le, hlt.le⟩
        rcases triangle_jung_bound_longest_v₀_v₁ p.v₂ p.v₀ p.v₁ h02 h2.le with
          ⟨X, hX, d2, d0, d1⟩
        have hX' : X ∈ p.toSet := by
          rw [Triangle2D.toSet_def] at hX ⊢
          convert hX using 2; ext x; simp [or_left_comm, or_comm]
        have hd : dist p.v₂ p.v₀ / Real.sqrt 3 ≤ r := by
          rw [div_le_iff₀ hsqrt3_pos, mul_comm]
          exact (p.dist_v₂_v₀_le_maxSideLength.trans (ht.side_le i)).trans hRr
        exact ⟨X, hX', d0.trans hd, d1.trans hd, d2.trans hd⟩
  rcases hbound with ⟨X, hX, d0, d1, d2⟩
  have hsub := ht.subset_layout i
  refine ⟨X, ?_⟩
  simp only [mem_triangleVisibility_iff, mem_pointVisibility_iff]
  refine ⟨⟨hsub hX, ?_, by rw [dist_comm]; exact d0⟩,
    ⟨hsub hX, ?_, by rw [dist_comm]; exact d1⟩,
    ⟨hsub hX, ?_, by rw [dist_comm]; exact d2⟩⟩
  · exact (p.convex_toSet.segment_subset p.v₀_mem_toSet hX).trans hsub
  · exact (p.convex_toSet.segment_subset p.v₁_mem_toSet hX).trans hsub
  · exact (p.convex_toSet.segment_subset p.v₂_mem_toSet hX).trans hsub

private lemma subset_four_tri_union_of_subset_three (p : Triangle2D) (X Z : Point2D)
    {s : Set Point2D} (hs : s ⊆ {X, p.v₀, p.v₁} ∨ s ⊆ {X, p.v₁, p.v₂} ∨
      s ⊆ {X, p.v₂, p.v₀} ∨ s ⊆ {p.v₀, p.v₁, p.v₂})
    (hZ : Z ∈ convexHull ℝ s) :
    Z ∈ p.toSet ∪
      (⟨X, p.v₀, p.v₁⟩ : Triangle2D).toSet ∪
      (⟨X, p.v₁, p.v₂⟩ : Triangle2D).toSet ∪
      (⟨X, p.v₂, p.v₀⟩ : Triangle2D).toSet := by
  rcases hs with h1 | h2 | h3 | h4
  · left; left; right; rw [Triangle2D.toSet_def]; exact convexHull_mono h1 hZ
  · left; right; rw [Triangle2D.toSet_def]; exact convexHull_mono h2 hZ
  · right; rw [Triangle2D.toSet_def]; exact convexHull_mono h3 hZ
  · left; left; left; rw [Triangle2D.toSet_def]; exact convexHull_mono h4 hZ

/-- Every segment from `X` to a point `Q` of triangle `p` is contained in the union of `p` and
the three vertex-apex triangles `△ X p.v₀ p.v₁`, `△ X p.v₁ p.v₂`, and `△ X p.v₂ p.v₀`. -/
theorem segment_subset_four_triangles {p : Triangle2D} {X Q : Point2D} (hQ : Q ∈ p.toSet) :
    segment ℝ X Q ⊆
      p.toSet ∪
      (⟨X, p.v₀, p.v₁⟩ : Triangle2D).toSet ∪
      (⟨X, p.v₁, p.v₂⟩ : Triangle2D).toSet ∪
      (⟨X, p.v₂, p.v₀⟩ : Triangle2D).toSet := by
  classical
  have hQ4 : Q ∈ convexHull ℝ ({X, p.v₀, p.v₁, p.v₂} : Set Point2D) := by
    rw [Triangle2D.toSet_def] at hQ
    refine convexHull_mono ?_ hQ
    rintro y (rfl | rfl | rfl) <;> simp
  have hX4 : X ∈ convexHull ℝ ({X, p.v₀, p.v₁, p.v₂} : Set Point2D) :=
    subset_convexHull ℝ _ (by simp)
  intro Z hZ
  have hZ4 : Z ∈ convexHull ℝ ({X, p.v₀, p.v₁, p.v₂} : Set Point2D) :=
    (convex_convexHull ℝ _).segment_subset hX4 hQ4 hZ
  let t : Finset Point2D := {X, p.v₀, p.v₁, p.v₂}
  have ht_coe : (t : Set Point2D) = {X, p.v₀, p.v₁, p.v₂} := by simp [t]
  have hZt : Z ∈ convexHull ℝ (t : Set Point2D) := by rwa [ht_coe]
  by_cases hcard : t.card ≤ 3
  · refine subset_four_tri_union_of_subset_three p X Z ?_ hZt
    by_cases hX0 : X = p.v₀
    · right; right; right; rw [ht_coe, hX0]; rintro y (rfl | rfl | rfl | rfl) <;> simp
    by_cases hX1 : X = p.v₁
    · right; right; right; rw [ht_coe, hX1]; rintro y (rfl | rfl | rfl | rfl) <;> simp
    by_cases hX2 : X = p.v₂
    · right; right; right; rw [ht_coe, hX2]; rintro y (rfl | rfl | rfl | rfl) <;> simp
    by_cases h01 : p.v₀ = p.v₁
    · right; left; rw [ht_coe, h01]; rintro y (rfl | rfl | rfl | rfl) <;> simp
    by_cases h12 : p.v₁ = p.v₂
    · left; rw [ht_coe, h12]; rintro y (rfl | rfl | rfl | rfl) <;> simp
    by_cases h20 : p.v₂ = p.v₀
    · left; rw [ht_coe, h20]; rintro y (rfl | rfl | rfl | rfl) <;> simp
    exfalso
    have hc4 : t.card = 4 := by
      dsimp [t]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h12]
      · simp [h01, Ne.symm h20]
      · simp [hX0, hX1, hX2]
    omega
  · push Not at hcard
    have hnot_indep : ¬ AffineIndependent ℝ ((↑) : t → Point2D) := by
      intro hind
      have hle := hind.card_le_finrank_succ
      rw [Fintype.card_coe] at hle
      have hfr : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : t → Point2D))) ≤ 2 := by
        simpa using Submodule.finrank_le (vectorSpan ℝ (Set.range ((↑) : t → Point2D)))
      omega
    rcases Caratheodory.mem_convexHull_erase hnot_indep hZt with ⟨y, hy⟩
    have hy_cases : y.1 = X ∨ y.1 = p.v₀ ∨ y.1 = p.v₁ ∨ y.1 = p.v₂ := by
      have hy_mem : y.1 ∈ t := y.2
      simp only [t, Finset.mem_insert, Finset.mem_singleton] at hy_mem
      exact hy_mem
    refine subset_four_tri_union_of_subset_three p X Z ?_ hy
    rcases hy_cases with hyX | hyv₀ | hyv₁ | hyv₂
    · right; right; right
      intro z hz
      simp only [Finset.mem_coe, Finset.mem_erase, t, Finset.mem_insert,
        Finset.mem_singleton] at hz
      rw [hyX] at hz
      rcases hz.2 with rfl | rfl | rfl | rfl
      · exact absurd rfl hz.1
      · simp
      · simp
      · simp
    · right; left
      intro z hz
      simp only [Finset.mem_coe, Finset.mem_erase, t, Finset.mem_insert,
        Finset.mem_singleton] at hz
      rw [hyv₀] at hz
      rcases hz.2 with rfl | rfl | rfl | rfl
      · simp
      · exact absurd rfl hz.1
      · simp
      · simp
    · right; right; left
      intro z hz
      simp only [Finset.mem_coe, Finset.mem_erase, t, Finset.mem_insert,
        Finset.mem_singleton] at hz
      rw [hyv₁] at hz
      rcases hz.2 with rfl | rfl | rfl | rfl
      · simp
      · simp
      · exact absurd rfl hz.1
      · simp
    · left
      intro z hz
      simp only [Finset.mem_coe, Finset.mem_erase, t, Finset.mem_insert,
        Finset.mem_singleton] at hz
      rw [hyv₂] at hz
      rcases hz.2 with rfl | rfl | rfl | rfl
      · simp
      · simp
      · simp
      · exact absurd rfl hz.1

/-- Distance from `X` to any point `Q` in triangle `p` is bounded by the maximum of the
distances from `X` to the three vertices of `p`. -/
theorem dist_le_max_vertex_of_mem {p : Triangle2D} {X Q : Point2D} (hQ : Q ∈ p.toSet)
    {r : ℝ} (h₀ : dist X p.v₀ ≤ r) (h₁ : dist X p.v₁ ≤ r) (h₂ : dist X p.v₂ ≤ r) :
    dist X Q ≤ r := by
  rcases (p.mem_toSet_iff Q).mp hQ with ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
  have hX : X = w₀ • X + w₁ • X + w₂ • X := by
    rw [← add_smul, ← add_smul, hsum, one_smul]
  rw [dist_eq_norm, hX]
  have hdiff : (w₀ • X + w₁ • X + w₂ • X) - (w₀ • p.v₀ + w₁ • p.v₁ + w₂ • p.v₂) =
      w₀ • (X - p.v₀) + w₁ • (X - p.v₁) + w₂ • (X - p.v₂) := by module
  rw [hdiff]
  calc
    ‖w₀ • (X - p.v₀) + w₁ • (X - p.v₁) + w₂ • (X - p.v₂)‖
      ≤ ‖w₀ • (X - p.v₀) + w₁ • (X - p.v₁)‖ + ‖w₂ • (X - p.v₂)‖ := norm_add_le _ _
    _ ≤ ‖w₀ • (X - p.v₀)‖ + ‖w₁ • (X - p.v₁)‖ + ‖w₂ • (X - p.v₂)‖ := by
      gcongr; exact norm_add_le _ _
    _ = w₀ * dist X p.v₀ + w₁ * dist X p.v₁ + w₂ * dist X p.v₂ := by
      simp [norm_smul, Real.norm_of_nonneg hw₀, Real.norm_of_nonneg hw₁,
        Real.norm_of_nonneg hw₂, dist_eq_norm]
    _ ≤ w₀ * r + w₁ * r + w₂ * r := by gcongr
    _ = r := by linear_combination r * hsum

/-- An obstacle-free environment is modeled as a convex planar domain `L`. -/
abbrev ObstacleFreeDomain (L : Set Point2D) : Prop :=
  Convex ℝ L

/-- Lemma 3 (`\label{Lemma:visibility_to_inside_triangle_no_obstacle}`, obstacle-free case):
in an obstacle-free convex layout $L$, for any $R$ and any triangle $p \in \mathcal{HT}(R, L)$,
if $X \in \mathcal{V}_r(p)$ then $X \in \mathcal{V}_r(Q)$ for every $Q \in p$. -/
theorem visibility_to_inside_triangle_no_obstacle {L : Set Point2D}
    (hL : ObstacleFreeDomain L) {R r : ℝ} (ht : HyperTriangulation L R) (i : Fin ht.M)
    {X : Point2D} (hX : X ∈ triangleVisibility L r (ht.tri i))
    {Q : Point2D} (hQ : Q ∈ (ht.tri i).toSet) :
    X ∈ pointVisibility L r Q := by
  rw [mem_triangleVisibility_iff] at hX
  rcases hX with ⟨hv₀, hv₁, hv₂⟩
  rw [mem_pointVisibility_iff] at hv₀ hv₁ hv₂ ⊢
  have hXL : X ∈ L := hv₀.2.1 (right_mem_segment ℝ (ht.tri i).v₀ X)
  have hQL : Q ∈ L := ht.subset_layout i hQ
  have hconv : Convex ℝ L := hL
  refine ⟨hXL, Convex.segment_subset hconv hQL hXL, ?_⟩
  rw [dist_comm]
  exact dist_le_max_vertex_of_mem hQ
    (by rw [dist_comm]; exact hv₀.2.2)
    (by rw [dist_comm]; exact hv₁.2.2)
    (by rw [dist_comm]; exact hv₂.2.2)

/-- A stochastic environment realization `L` with `b` open connected obstacle interiors `obs k`
inside a convex outer boundary `outer`, where each obstacle's convex hull contains a closed disk
of radius `δ_min` (so its convex hull has inradius at least `δ_min`). -/
structure ObstacleInradiusDomain (L : Set Point2D) (δ_min : ℝ) where
  /-- Convex outer layout boundary. -/
  outer : Set Point2D
  /-- The outer layout is convex. -/
  convex_outer : Convex ℝ outer
  /-- Number of obstacles in the layout. -/
  b : ℕ
  /-- Open connected obstacle interiors. -/
  obs : Fin b → Set Point2D
  /-- Each obstacle interior is open. -/
  isOpen_obs : ∀ k, IsOpen (obs k)
  /-- Each obstacle interior is connected. -/
  isConnected_obs : ∀ k, IsConnected (obs k)
  /-- Each obstacle is disjoint from the obstacle-free layout `L`. -/
  disjoint_obs : ∀ k, Disjoint (obs k) L
  /-- The layout `L` is the outer domain minus the obstacles. -/
  layout_eq : L = outer \ ⋃ k, obs k
  /-- Center of an inscribed disk of radius `δ_min` inside each obstacle's convex hull. -/
  center : Fin b → Point2D
  /-- Each obstacle's convex hull has inradius at least `δ_min`. -/
  ball_subset_hull : ∀ k, Metric.closedBall (center k) δ_min ⊆ convexHull ℝ (obs k)

/-- Golden-ratio conjugate $\psi = (\sqrt{5} - 1) / 2 \approx 0.618034$. -/
def goldenConjugate : ℝ := (Real.sqrt 5 - 1) / 2

lemma goldenConjugate_pos : 0 < goldenConjugate := by
  dsimp [goldenConjugate]
  have h1 : (1 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

lemma goldenConjugate_sq : goldenConjugate ^ 2 = 1 - goldenConjugate := by
  dsimp [goldenConjugate]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

lemma goldenConjugate_pow_five_bound {r x : ℝ} (_hr : 0 ≤ r) (hx0 : 0 ≤ x) :
    x ^ 2 * (r - x) ≤ goldenConjugate ^ 5 * r ^ 2 * (r + x) := by
  set ψ := goldenConjugate
  have hψ_pos : 0 < ψ := goldenConjugate_pos
  have hψ2 : ψ ^ 2 = 1 - ψ := goldenConjugate_sq
  have hψ3 : ψ ^ 3 = 2 * ψ - 1 := by
    calc ψ ^ 3 = ψ * ψ ^ 2 := by ring
      _ = ψ * (1 - ψ) := by rw [hψ2]
      _ = ψ - ψ ^ 2 := by ring
      _ = ψ - (1 - ψ) := by rw [hψ2]
      _ = 2 * ψ - 1 := by ring
  have hψ5 : ψ ^ 5 = 5 * ψ - 3 := by
    calc ψ ^ 5 = ψ ^ 2 * ψ ^ 3 := by ring
      _ = (1 - ψ) * (2 * ψ - 1) := by rw [hψ2, hψ3]
      _ = -2 * ψ ^ 2 + 3 * ψ - 1 := by ring
      _ = -2 * (1 - ψ) + 3 * ψ - 1 := by rw [hψ2]
      _ = 5 * ψ - 3 := by ring
  have hfactor : ψ ^ 5 * r ^ 2 * (r + x) - x ^ 2 * (r - x) =
      (x - ψ * r) ^ 2 * (x + ψ ^ 3 * r) := by
    rw [hψ5, hψ3]
    ring_nf
    rw [hψ3, hψ2]
    ring
  have hnonneg : 0 ≤ (x - ψ * r) ^ 2 * (x + ψ ^ 3 * r) := by
    have h1 : 0 ≤ (x - ψ * r) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ x + ψ ^ 3 * r := by positivity
    exact mul_nonneg h1 h2
  linarith

/-- Polynomial monotonicity bound for Lemma 4: for $0 \le x \le x^* \le r / 2$,
$x^2 (r - x)(r + x^*) \le (x^*)^2 (r - x^*)(r + x)$. -/
lemma cubic_root_inradius_poly_bound {r x_star x : ℝ}
    (hx0 : 0 ≤ x) (hxx : x ≤ x_star) (hxr : x_star ≤ r / 2) :
    x ^ 2 * (r - x) * (r + x_star) ≤ x_star ^ 2 * (r - x_star) * (r + x) := by
  have hr : 0 ≤ r := by linarith
  have hx_star : 0 ≤ x_star := hx0.trans hxx
  have hdiff : x_star ^ 2 * (r - x_star) * (r + x) - x ^ 2 * (r - x) * (r + x_star) =
      (x_star - x) * ((r - x_star - x) * (r * (x_star + x) + x_star * x) +
        r * x_star * x) := by
    ring
  have hnonneg : 0 ≤ (x_star - x) * ((r - x_star - x) * (r * (x_star + x) + x_star * x) +
      r * x_star * x) := by
    have h1 : 0 ≤ x_star - x := by linarith
    have h2 : 0 ≤ r - x_star - x := by linarith
    positivity
  linarith

end

end Papers.arxiv_2507_21676
