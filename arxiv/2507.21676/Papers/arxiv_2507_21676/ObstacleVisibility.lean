module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Abedi, Alexis A. Dowhuszko, Mehdi
   Sookhak, Risto Wichman, "Guaranteeing Line-of-Sight Wireless Connectivity in Stochastic
   Environments with Random Obstacles", arXiv:2507.21676, https://arxiv.org/abs/2507.21676.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21676.TriangulationBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.IntermediateValue

/-!
# Obstacle-Perforated Visibility Bounds (Lemmas 3 and 4)

This module formalizes the obstacle-perforated hyper-triangulation visibility bounds of Section
III.A and Appendices A–B of Abedi et al., *Guaranteeing Line-of-Sight Wireless Connectivity in
Stochastic Environments with Random Obstacles* (`arXiv:2507.21676`), including the sharp
threshold $\psi^{5/2} r \le \delta_{\min}$ ($\psi = (\sqrt{5}-1)/2$) for Lemma 3, a counterexample
at the paper's stated threshold $\frac{\sqrt{3}}{6} r$, and the cubic-root bound $R \le 2 x^*$
for Lemma 4.

## Main declarations

* `ball_subset_triangle_radius_sq_bound`: sharp inradius inequality
  $\rho^2 (r + u) \le u^2 (r - u)$ for any closed disk of radius $\rho$ contained in a
  triangle $\triangle X v_0 v_1$ with $\mathrm{dist}(X, v_0), \mathrm{dist}(X, v_1) \le r$ and
  half-base $u = \mathrm{dist}(v_0, v_1) / 2$.
* `obs_disjoint_triangle_of_edges_subset`: topological exclusion showing that a connected open
  obstacle whose convex hull has inradius $\ge \delta_{\min}$ cannot meet a triangle whose three
  edges lie in $L$ and whose inradius is strictly less than $\delta_{\min}$.
* `visibility_to_inside_triangle_large_obstacle`: repaired Lemma 3 (large-obstacle case) under
  the sharp threshold $\psi^{5/2} r \le \delta_{\min}$.
* `visibility_to_inside_triangle_with_obstacle`: Lemma 4 for small obstacles with
  $\delta_{\min} \le \frac{\sqrt{3}}{6} r$ and $R \le 2 x^*$.
* `counterexample_lemma3_sqrt_three_div_six`: explicit planar counterexample demonstrating that
  Lemma 3 fails at $\delta_{\min} = \frac{\sqrt{3}}{6} r$.

## Source correspondence

* `visibility_to_inside_triangle_large_obstacle`: Lemma 3 (Section III.A, `main.tex:449-453`,
  large-obstacle case with repaired constant $\psi^{5/2} r$; see `README.md`
  `## Formalization Notes`).
* `visibility_to_inside_triangle_with_obstacle`: Lemma 4 (Section III.A, `main.tex:458-461`).
-/

public section

namespace Papers.arxiv_2507_21676

noncomputable section

private def mkPt (a b : ℝ) : Point2D :=
  WithLp.toLp 2 ![a, b]

@[simp]
private lemma mkPt_zero (a b : ℝ) : (mkPt a b) 0 = a := rfl

@[simp]
private lemma mkPt_one (a b : ℝ) : (mkPt a b) 1 = b := rfl

private lemma inner_pt (x y : Point2D) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma norm_sq_pt (x : Point2D) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private def rot90 (e : Point2D) : Point2D :=
  mkPt (-e 1) (e 0)

private lemma inner_rot90 (e : Point2D) : inner ℝ e (rot90 e) = 0 := by
  rw [inner_pt]
  simp [rot90]
  ring

private lemma norm_rot90_eq_one {e : Point2D} (he : ‖e‖ = 1) : ‖rot90 e‖ = 1 := by
  have hsq : ‖rot90 e‖ ^ 2 = 1 := by
    rw [norm_sq_pt]
    simp only [rot90, mkPt_zero, mkPt_one]
    have he2 : e 0 ^ 2 + e 1 ^ 2 = 1 := by rw [← norm_sq_pt, he]; norm_num
    linarith
  nlinarith [norm_nonneg (rot90 e)]

private lemma pyth_frame {e : Point2D} (he : ‖e‖ = 1) (z : Point2D) :
    ‖z‖ ^ 2 = (inner ℝ z e) ^ 2 + (inner ℝ z (rot90 e)) ^ 2 := by
  rw [norm_sq_pt, inner_pt, inner_pt]
  simp only [rot90, mkPt_zero, mkPt_one]
  have he2 : e 0 ^ 2 + e 1 ^ 2 = 1 := by rw [← norm_sq_pt, he]; norm_num
  linear_combination -(z 0 ^ 2 + z 1 ^ 2) * he2

private lemma inner_lincomb_frame {e₁ e₂ : Point2D} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (horth : inner ℝ e₁ e₂ = 0) (a₁ a₂ b₁ b₂ : ℝ) :
    inner ℝ (a₁ • e₁ + a₂ • e₂) (b₁ • e₁ + b₂ • e₂) = a₁ * b₁ + a₂ * b₂ := by
  rw [inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm e₁ e₂, horth, he₁, he₂]
  simp

private lemma inradius_pure_real_bound {c L₀ L₁ xX yX r ρ : ℝ}
    (hc : 0 < c) (hy : 0 < yX) (hρ : 0 < ρ)
    (hL₀_nn : 0 ≤ L₀) (hL₁_nn : 0 ≤ L₁)
    (hL₀_le : L₀ ≤ r) (hL₁_le : L₁ ≤ r)
    (hL₀_sq : L₀ ^ 2 = (xX + c / 2) ^ 2 + yX ^ 2)
    (hL₁_sq : L₁ ^ 2 = (xX - c / 2) ^ 2 + yX ^ 2)
    (hinc : ρ * (c + L₀ + L₁) ≤ c * yX) :
    ρ ^ 2 * (r + c / 2) ≤ (c / 2) ^ 2 * (r - c / 2) := by
  have hL₀_pos : 0 < L₀ := by nlinarith
  have hL₁_pos : 0 < L₁ := by nlinarith
  set s := L₀ + L₁
  have hs_pos : 0 < s := by linarith
  have hs_le : s ≤ 2 * r := by linarith
  have hs_sq : c ^ 2 + 4 * yX ^ 2 ≤ s ^ 2 := by
    have hprod_sq : (2 * L₀ * L₁) ^ 2 - (c ^ 2 / 2 + 2 * yX ^ 2 - 2 * xX ^ 2) ^ 2 =
        16 * xX ^ 2 * yX ^ 2 := by
      calc (2 * L₀ * L₁) ^ 2 - (c ^ 2 / 2 + 2 * yX ^ 2 - 2 * xX ^ 2) ^ 2
          = 4 * L₀ ^ 2 * L₁ ^ 2 - (c ^ 2 / 2 + 2 * yX ^ 2 - 2 * xX ^ 2) ^ 2 := by ring
        _ = 4 * ((xX + c / 2) ^ 2 + yX ^ 2) * ((xX - c / 2) ^ 2 + yX ^ 2) -
              (c ^ 2 / 2 + 2 * yX ^ 2 - 2 * xX ^ 2) ^ 2 := by rw [hL₀_sq, hL₁_sq]
        _ = 16 * xX ^ 2 * yX ^ 2 := by ring
    have hprod_nn : 0 ≤ 2 * L₀ * L₁ := by positivity
    have hcross : c ^ 2 / 2 + 2 * yX ^ 2 - 2 * xX ^ 2 ≤ 2 * L₀ * L₁ := by nlinarith
    have hsum_sq : s ^ 2 = L₀ ^ 2 + L₁ ^ 2 + 2 * L₀ * L₁ := by dsimp [s]; ring
    rw [hsum_sq, hL₀_sq, hL₁_sq]
    linarith
  have h1 : 4 * ρ ^ 2 * (s + c) ^ 2 ≤ c ^ 2 * (s - c) * (s + c) := by
    have hsq : (ρ * (c + s)) ^ 2 ≤ (c * yX) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith
  have h2 : 4 * ρ ^ 2 * (s + c) ≤ c ^ 2 * (s - c) := by
    have hsc_pos : 0 < s + c := by linarith
    nlinarith
  have hc_gt : 4 * ρ ^ 2 < c ^ 2 := by
    by_contra hle
    push Not at hle
    have hdiff : c ^ 2 * (s - c) - 4 * ρ ^ 2 * (s + c) =
        (c ^ 2 - 4 * ρ ^ 2) * s - (c ^ 2 + 4 * ρ ^ 2) * c := by ring
    have h1' : (c ^ 2 - 4 * ρ ^ 2) * s ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hs_pos.le
    have h2' : 0 < (c ^ 2 + 4 * ρ ^ 2) * c := by positivity
    linarith
  have h3 : c * (c ^ 2 + 4 * ρ ^ 2) ≤ (c ^ 2 - 4 * ρ ^ 2) * (2 * r) := by
    have h3a : c * (c ^ 2 + 4 * ρ ^ 2) ≤ (c ^ 2 - 4 * ρ ^ 2) * s := by linarith
    have h3b : (c ^ 2 - 4 * ρ ^ 2) * s ≤ (c ^ 2 - 4 * ρ ^ 2) * (2 * r) :=
      mul_le_mul_of_nonneg_left hs_le (by linarith)
    linarith
  linarith

private lemma ball_subset_triangle_radius_sq_bound_pos_y {X v₀ v₁ O : Point2D} {r ρ : ℝ}
    (hρ : 0 < ρ) (hv₀ : dist X v₀ ≤ r) (hv₁ : dist X v₁ ≤ r)
    (hball : Metric.closedBall O ρ ⊆ (⟨X, v₀, v₁⟩ : Triangle2D).toSet)
    {c : ℝ} (hc : 0 < c)
    (e₁ e₂ : Point2D) (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (horth12 : inner ℝ e₁ e₂ = 0)
    (hpyth : ∀ z : Point2D, ‖z‖ ^ 2 = (inner ℝ z e₁) ^ 2 + (inner ℝ z e₂) ^ 2)
    (hv₀_sub : v₀ - ((1 / 2 : ℝ) • v₀ + (1 / 2 : ℝ) • v₁) = -(c / 2) • e₁)
    (hv₁_sub : v₁ - ((1 / 2 : ℝ) • v₀ + (1 / 2 : ℝ) • v₁) = (c / 2) • e₁)
    (hy_pos : 0 < inner ℝ (X - ((1 / 2 : ℝ) • v₀ + (1 / 2 : ℝ) • v₁)) e₂) :
    ρ ^ 2 * (r + c / 2) ≤ (c / 2) ^ 2 * (r - c / 2) := by
  let M : Point2D := (1 / 2 : ℝ) • v₀ + (1 / 2 : ℝ) • v₁
  let T : Triangle2D := ⟨X, v₀, v₁⟩
  set xX := inner ℝ (X - M) e₁
  set yX := inner ℝ (X - M) e₂
  set xO := inner ℝ (O - M) e₁
  set yO := inner ℝ (O - M) e₂
  have hinner_tri : ∀ n : Point2D, ∀ Z ∈ T.toSet,
      ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
        inner ℝ (Z - M) n =
          w₀ * inner ℝ (X - M) n + w₁ * inner ℝ (v₀ - M) n + w₂ * inner ℝ (v₁ - M) n := by
    intro n Z hZ
    rcases (T.mem_toSet_iff Z).mp hZ with ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
    refine ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, ?_⟩
    have hM_eq : M = w₀ • M + w₁ • M + w₂ • M := by
      rw [← add_smul, ← add_smul, hsum, one_smul]
    have hdiff : (w₀ • X + w₁ • v₀ + w₂ • v₁) - M =
        w₀ • (X - M) + w₁ • (v₀ - M) + w₂ • (v₁ - M) := by
      conv_lhs => rw [hM_eq]
      module
    rw [hdiff, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
      inner_smul_left]
    simp
  have hstep_ball : ∀ n : Point2D, ‖n‖ = 1 → O + ρ • n ∈ T.toSet := by
    intro n hn
    apply hball
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : (O + ρ • n) - O = ρ • n := by abel
    rw [hsub, norm_smul, Real.norm_of_nonneg hρ.le, hn, mul_one]
  have hyO_ge : ρ ≤ yO := by
    rcases hinner_tri (-e₂) (O + ρ • (-e₂))
      (hstep_ball (-e₂) (by rw [norm_neg, he₂])) with
      ⟨w₀, _, _, hw₀, _, _, _, hval⟩
    have hL : inner ℝ (O + ρ • (-e₂) - M) (-e₂) = -yO + ρ := by
      have hsub : O + ρ • (-e₂) - M = (O - M) - ρ • e₂ := by module
      rw [hsub, inner_neg_right, inner_sub_left, inner_smul_left,
        real_inner_self_eq_norm_sq, he₂]
      simp only [starRingEnd_apply, star_trivial, one_pow, mul_one]
      dsimp [yO]
      ring
    have hR : inner ℝ (O + ρ • (-e₂) - M) (-e₂) ≤ 0 := by
      rw [hval, inner_neg_right, inner_neg_right, inner_neg_right, hv₀_sub, hv₁_sub,
        inner_smul_left, inner_smul_left, horth12]
      simp only [starRingEnd_apply, star_trivial, mul_zero, neg_zero]
      have : 0 ≤ w₀ * yX := mul_nonneg hw₀ hy_pos.le
      dsimp [yX] at this
      linarith
    linarith
  set L₀ := dist X v₀
  set L₁ := dist X v₁
  have hL₀_sq : L₀ ^ 2 = (xX + c / 2) ^ 2 + yX ^ 2 := by
    have hdiff : X - v₀ = (X - M) - (v₀ - M) := by abel
    rw [show L₀ = dist X v₀ from rfl, dist_eq_norm, hdiff, hpyth, inner_sub_left,
      inner_sub_left, hv₀_sub]
    have hi1 : inner ℝ (-(c / 2) • e₁) e₁ = -(c / 2) := by
      rw [inner_smul_left, real_inner_self_eq_norm_sq, he₁]; simp
    have hi2 : inner ℝ (-(c / 2) • e₁) e₂ = 0 := by
      rw [inner_smul_left, horth12]; simp
    rw [inner_sub_left, hi1, hi2]
    dsimp [xX, yX]
    rw [inner_sub_left, inner_sub_left]
    ring
  have hL₁_sq : L₁ ^ 2 = (xX - c / 2) ^ 2 + yX ^ 2 := by
    have hdiff : X - v₁ = (X - M) - (v₁ - M) := by abel
    rw [show L₁ = dist X v₁ from rfl, dist_eq_norm, hdiff, hpyth, inner_sub_left,
      inner_sub_left, hv₁_sub]
    have hi1 : inner ℝ ((c / 2) • e₁) e₁ = c / 2 := by
      rw [inner_smul_left, real_inner_self_eq_norm_sq, he₁]; simp
    have hi2 : inner ℝ ((c / 2) • e₁) e₂ = 0 := by
      rw [inner_smul_left, horth12]; simp
    rw [inner_sub_left, hi1, hi2]
    dsimp [xX, yX]
    rw [inner_sub_left, inner_sub_left]
    ring
  have hL₀_pos : 0 < L₀ := by nlinarith [dist_nonneg (x := X) (y := v₀)]
  have hL₁_pos : 0 < L₁ := by nlinarith [dist_nonneg (x := X) (y := v₁)]
  have hinner_lc : ∀ a₁ a₂ b₁ b₂ : ℝ,
      inner ℝ (a₁ • e₁ + a₂ • e₂) (b₁ • e₁ + b₂ • e₂) = a₁ * b₁ + a₂ * b₂ :=
    inner_lincomb_frame he₁ he₂ horth12
  have hinner_vec_lc : ∀ (Z : Point2D) (b₁ b₂ : ℝ),
      inner ℝ Z (b₁ • e₁ + b₂ • e₂) = inner ℝ Z e₁ * b₁ + inner ℝ Z e₂ * b₂ := by
    intro Z b₁ b₂
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    ring
  let n₀ : Point2D := (-yX / L₀) • e₁ + ((xX + c / 2) / L₀) • e₂
  have hn₀_norm : ‖n₀‖ = 1 := by
    have hsq : ‖n₀‖ ^ 2 = 1 := by
      rw [hpyth]
      dsimp [n₀]
      have h1 : inner ℝ ((-yX / L₀) • e₁ + ((xX + c / 2) / L₀) • e₂) e₁ = -yX / L₀ := by
        simpa using hinner_lc (-yX / L₀) ((xX + c / 2) / L₀) 1 0
      have h2 : inner ℝ ((-yX / L₀) • e₁ + ((xX + c / 2) / L₀) • e₂) e₂ =
          (xX + c / 2) / L₀ := by
        simpa using hinner_lc (-yX / L₀) ((xX + c / 2) / L₀) 0 1
      rw [h1, h2]
      have hnum : (-yX / L₀) ^ 2 + ((xX + c / 2) / L₀) ^ 2 =
          ((xX + c / 2) ^ 2 + yX ^ 2) / L₀ ^ 2 := by ring
      rw [hnum, ← hL₀_sq]
      field_simp
    nlinarith [norm_nonneg n₀]
  have h_edge₀ : -yX * xO + (xX + c / 2) * yO + ρ * L₀ ≤ c * yX / 2 := by
    rcases hinner_tri n₀ (O + ρ • n₀) (hstep_ball n₀ hn₀_norm) with
      ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, hval⟩
    have hX_n₀ : inner ℝ (X - M) n₀ = c * yX / (2 * L₀) := by
      dsimp [n₀]; rw [hinner_vec_lc]; change xX * (-yX / L₀) + yX * ((xX + c / 2) / L₀) = _
      ring
    have hv₀_n₀ : inner ℝ (v₀ - M) n₀ = c * yX / (2 * L₀) := by
      have hv₀' : v₀ - M = (-(c / 2)) • e₁ + (0 : ℝ) • e₂ := by rw [hv₀_sub]; simp
      dsimp [n₀]; rw [hv₀', hinner_lc]; ring
    have hv₁_n₀ : inner ℝ (v₁ - M) n₀ = -(c * yX / (2 * L₀)) := by
      have hv₁' : v₁ - M = (c / 2) • e₁ + (0 : ℝ) • e₂ := by rw [hv₁_sub]; simp
      dsimp [n₀]; rw [hv₁', hinner_lc]; ring
    have hO_n₀ : inner ℝ (O - M) n₀ = (-yX * xO + (xX + c / 2) * yO) / L₀ := by
      dsimp [n₀]; rw [hinner_vec_lc]
      change xO * (-yX / L₀) + yO * ((xX + c / 2) / L₀) = _
      ring
    have hLHS : inner ℝ (O + ρ • n₀ - M) n₀ =
        (-yX * xO + (xX + c / 2) * yO + ρ * L₀) / L₀ := by
      have hsub : O + ρ • n₀ - M = (O - M) + ρ • n₀ := by module
      rw [hsub, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hn₀_norm, hO_n₀]
      simp only [starRingEnd_apply, star_trivial, one_pow, mul_one]
      field_simp
    have hRHS : inner ℝ (O + ρ • n₀ - M) n₀ ≤ c * yX / (2 * L₀) := by
      rw [hval, hX_n₀, hv₀_n₀, hv₁_n₀]
      have hcoeff : w₀ + w₁ - w₂ ≤ 1 := by linarith
      have hpos : 0 ≤ c * yX / (2 * L₀) := by positivity
      calc w₀ * (c * yX / (2 * L₀)) + w₁ * (c * yX / (2 * L₀)) +
            w₂ * -(c * yX / (2 * L₀))
          = (w₀ + w₁ - w₂) * (c * yX / (2 * L₀)) := by ring
        _ ≤ 1 * (c * yX / (2 * L₀)) := mul_le_mul_of_nonneg_right hcoeff hpos
        _ = c * yX / (2 * L₀) := one_mul _
    rw [hLHS, div_le_div_iff₀ hL₀_pos (by positivity)] at hRHS
    nlinarith
  let n₁ : Point2D := (yX / L₁) • e₁ + ((c / 2 - xX) / L₁) • e₂
  have hn₁_norm : ‖n₁‖ = 1 := by
    have hsq : ‖n₁‖ ^ 2 = 1 := by
      rw [hpyth]
      dsimp [n₁]
      have h1 : inner ℝ ((yX / L₁) • e₁ + ((c / 2 - xX) / L₁) • e₂) e₁ = yX / L₁ := by
        simpa using hinner_lc (yX / L₁) ((c / 2 - xX) / L₁) 1 0
      have h2 : inner ℝ ((yX / L₁) • e₁ + ((c / 2 - xX) / L₁) • e₂) e₂ =
          (c / 2 - xX) / L₁ := by
        simpa using hinner_lc (yX / L₁) ((c / 2 - xX) / L₁) 0 1
      rw [h1, h2]
      have hnum : (yX / L₁) ^ 2 + ((c / 2 - xX) / L₁) ^ 2 =
          ((xX - c / 2) ^ 2 + yX ^ 2) / L₁ ^ 2 := by ring
      rw [hnum, ← hL₁_sq]
      field_simp
    nlinarith [norm_nonneg n₁]
  have h_edge₁ : yX * xO + (c / 2 - xX) * yO + ρ * L₁ ≤ c * yX / 2 := by
    rcases hinner_tri n₁ (O + ρ • n₁) (hstep_ball n₁ hn₁_norm) with
      ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, hval⟩
    have hX_n₁ : inner ℝ (X - M) n₁ = c * yX / (2 * L₁) := by
      dsimp [n₁]; rw [hinner_vec_lc]; change xX * (yX / L₁) + yX * ((c / 2 - xX) / L₁) = _
      ring
    have hv₀_n₁ : inner ℝ (v₀ - M) n₁ = -(c * yX / (2 * L₁)) := by
      have hv₀' : v₀ - M = (-(c / 2)) • e₁ + (0 : ℝ) • e₂ := by rw [hv₀_sub]; simp
      dsimp [n₁]; rw [hv₀', hinner_lc]; ring
    have hv₁_n₁ : inner ℝ (v₁ - M) n₁ = c * yX / (2 * L₁) := by
      have hv₁' : v₁ - M = (c / 2) • e₁ + (0 : ℝ) • e₂ := by rw [hv₁_sub]; simp
      dsimp [n₁]; rw [hv₁', hinner_lc]; ring
    have hO_n₁ : inner ℝ (O - M) n₁ = (yX * xO + (c / 2 - xX) * yO) / L₁ := by
      dsimp [n₁]; rw [hinner_vec_lc]
      change xO * (yX / L₁) + yO * ((c / 2 - xX) / L₁) = _
      ring
    have hLHS : inner ℝ (O + ρ • n₁ - M) n₁ =
        (yX * xO + (c / 2 - xX) * yO + ρ * L₁) / L₁ := by
      have hsub : O + ρ • n₁ - M = (O - M) + ρ • n₁ := by module
      rw [hsub, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hn₁_norm, hO_n₁]
      simp only [starRingEnd_apply, star_trivial, one_pow, mul_one]
      field_simp
    have hRHS : inner ℝ (O + ρ • n₁ - M) n₁ ≤ c * yX / (2 * L₁) := by
      rw [hval, hX_n₁, hv₀_n₁, hv₁_n₁]
      have hcoeff : w₀ - w₁ + w₂ ≤ 1 := by linarith
      have hpos : 0 ≤ c * yX / (2 * L₁) := by positivity
      calc w₀ * (c * yX / (2 * L₁)) + w₁ * -(c * yX / (2 * L₁)) +
            w₂ * (c * yX / (2 * L₁))
          = (w₀ - w₁ + w₂) * (c * yX / (2 * L₁)) := by ring
        _ ≤ 1 * (c * yX / (2 * L₁)) := mul_le_mul_of_nonneg_right hcoeff hpos
        _ = c * yX / (2 * L₁) := one_mul _
    rw [hLHS, div_le_div_iff₀ hL₁_pos (by positivity)] at hRHS
    nlinarith
  have hcyO : c * ρ ≤ c * yO := mul_le_mul_of_nonneg_left hyO_ge hc.le
  have hinc : ρ * (c + L₀ + L₁) ≤ c * yX := by linarith
  exact inradius_pure_real_bound hc hy_pos hρ dist_nonneg dist_nonneg hv₀ hv₁
    hL₀_sq hL₁_sq hinc

/-- Sharp inradius bound for a triangle $\triangle X v_0 v_1$ with $\mathrm{dist}(X, v_0) \le r$,
$\mathrm{dist}(X, v_1) \le r$, and half-base $u = \mathrm{dist}(v_0, v_1) / 2$: any closed disk
of radius $\rho \ge 0$ contained in $\triangle X v_0 v_1$ satisfies
$\rho^2 (r + u) \le u^2 (r - u)$. -/
theorem ball_subset_triangle_radius_sq_bound {X v₀ v₁ O : Point2D} {r ρ : ℝ}
    (_hr : 0 < r) (hρ : 0 ≤ ρ)
    (hv₀ : dist X v₀ ≤ r) (hv₁ : dist X v₁ ≤ r)
    (hball : Metric.closedBall O ρ ⊆ (⟨X, v₀, v₁⟩ : Triangle2D).toSet) :
    let u := dist v₀ v₁ / 2
    ρ ^ 2 * (r + u) ≤ u ^ 2 * (r - u) := by
  dsimp only
  by_cases hρ0 : ρ = 0
  · rw [hρ0]
    have htri : dist v₀ v₁ ≤ 2 * r := by
      calc dist v₀ v₁ ≤ dist v₀ X + dist X v₁ := dist_triangle v₀ X v₁
        _ = dist X v₀ + dist X v₁ := by rw [dist_comm v₀ X]
        _ ≤ r + r := add_le_add hv₀ hv₁
        _ = 2 * r := by ring
    have hu_le : dist v₀ v₁ / 2 ≤ r := by linarith
    have hsub : 0 ≤ r - dist v₀ v₁ / 2 := by linarith
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    exact mul_nonneg (sq_nonneg _) hsub
  · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ (Ne.symm hρ0)
    set c := dist v₀ v₁
    have hc_nonneg : 0 ≤ c := dist_nonneg
    let T : Triangle2D := ⟨X, v₀, v₁⟩
    by_cases hc0 : c = 0
    · exfalso
      have hv01 : v₀ = v₁ := dist_eq_zero.mp hc0
      let d := v₀ - X
      let e : Point2D := if hd : ‖d‖ = 0 then mkPt 1 0 else (1 / ‖d‖) • d
      have he_norm : ‖e‖ = 1 := by
        dsimp [e]
        split_ifs with hd
        · have hsq : ‖mkPt 1 0‖ ^ 2 = 1 := by rw [norm_sq_pt]; simp
          nlinarith [norm_nonneg (mkPt 1 0)]
        · rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div_mul_cancel hd]
      let n := rot90 e
      have hn_norm : ‖n‖ = 1 := norm_rot90_eq_one he_norm
      have hd_perp : inner ℝ d n = 0 := by
        dsimp [e, n]
        split_ifs with hd
        · have hd0 : d = 0 := norm_eq_zero.mp hd
          simp [hd0]
        · have hstep : inner ℝ (‖d‖ • ((1 / ‖d‖) • d)) (rot90 ((1 / ‖d‖) • d)) = 0 := by
            rw [inner_smul_left, inner_rot90, mul_zero]
          rwa [smul_smul, mul_one_div_cancel hd, one_smul] at hstep
      have hzero : ∀ Z ∈ T.toSet, inner ℝ (Z - X) n = 0 := by
        intro Z hZ
        rcases (T.mem_toSet_iff Z).mp hZ with ⟨w₀, w₁, w₂, _, _, _, hsum, rfl⟩
        have hX_eq : X = w₀ • X + w₁ • X + w₂ • X := by
          rw [← add_smul, ← add_smul, hsum, one_smul]
        have hdiff : (w₀ • X + w₁ • v₀ + w₂ • v₁) - X = (w₁ + w₂) • d := by
          rw [← hv01, show (w₀ • X + w₁ • v₀ + w₂ • v₀) - X =
            (w₀ • X + w₁ • v₀ + w₂ • v₀) - (w₀ • X + w₁ • X + w₂ • X) from
              congrArg _ hX_eq]
          ext i; fin_cases i <;> simp [d] <;> ring
        rw [hdiff, inner_smul_left, hd_perp, mul_zero]
      have hp1 : O + ρ • n ∈ T.toSet := by
        apply hball
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hsub : (O + ρ • n) - O = ρ • n := by abel
        rw [hsub, norm_smul, Real.norm_of_nonneg hρ_pos.le, hn_norm, mul_one]
      have hp2 : O + ρ • (-n) ∈ T.toSet := by
        apply hball
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hsub : (O + ρ • (-n)) - O = ρ • (-n) := by abel
        rw [hsub, norm_smul, Real.norm_of_nonneg hρ_pos.le, norm_neg, hn_norm, mul_one]
      have h1 := hzero _ hp1
      have h2 := hzero _ hp2
      have hdiff_in : inner ℝ ((O + ρ • n - X) - (O + ρ • (-n) - X)) n = 0 := by
        rw [inner_sub_left, h1, h2, sub_zero]
      have hvec : (O + ρ • n - X) - (O + ρ • (-n) - X) = (2 * ρ) • n := by module
      rw [hvec, inner_smul_left, real_inner_self_eq_norm_sq, hn_norm] at hdiff_in
      simp at hdiff_in
      linarith
    · have hc_pos : 0 < c := lt_of_le_of_ne hc_nonneg (Ne.symm hc0)
      let M : Point2D := (1 / 2 : ℝ) • v₀ + (1 / 2 : ℝ) • v₁
      let e₁ : Point2D := (1 / c) • (v₁ - v₀)
      have he₁_norm : ‖e₁‖ = 1 := by
        have hc_norm : ‖v₁ - v₀‖ = c := by rw [← dist_eq_norm, dist_comm]
        dsimp [e₁]
        rw [norm_smul, Real.norm_of_nonneg (by positivity), hc_norm]
        exact one_div_mul_cancel hc_pos.ne'
      let e₂ : Point2D := rot90 e₁
      have he₂_norm : ‖e₂‖ = 1 := norm_rot90_eq_one he₁_norm
      have horth12 : inner ℝ e₁ e₂ = 0 := inner_rot90 e₁
      have hv₀_sub : v₀ - M = -(c / 2) • e₁ := by
        dsimp [M, e₁]
        rw [smul_smul]
        have hcoeff : -(c / 2) * (1 / c) = -(1 / 2 : ℝ) := by field_simp
        rw [hcoeff]
        module
      have hv₁_sub : v₁ - M = (c / 2) • e₁ := by
        dsimp [M, e₁]
        rw [smul_smul]
        have hcoeff : (c / 2) * (1 / c) = (1 / 2 : ℝ) := by field_simp
        rw [hcoeff]
        module
      set yX := inner ℝ (X - M) e₂
      by_cases hy0 : yX = 0
      · exfalso
        have hzero : ∀ Z ∈ T.toSet, inner ℝ (Z - M) e₂ = 0 := by
          intro Z hZ
          rcases (T.mem_toSet_iff Z).mp hZ with ⟨w₀, w₁, w₂, _, _, _, hsum, rfl⟩
          have hM_eq : M = w₀ • M + w₁ • M + w₂ • M := by
            rw [← add_smul, ← add_smul, hsum, one_smul]
          have hdiff : (w₀ • X + w₁ • v₀ + w₂ • v₁) - M =
              w₀ • (X - M) + w₁ • (v₀ - M) + w₂ • (v₁ - M) := by
            conv_lhs => rw [hM_eq]
            module
          rw [hdiff, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
            inner_smul_left, hv₀_sub, hv₁_sub]
          simp only [inner_smul_left, horth12, mul_zero, add_zero]
          dsimp [yX] at hy0
          simp [hy0]
        have hp1 : O + ρ • e₂ ∈ T.toSet := by
          apply hball
          rw [Metric.mem_closedBall, dist_eq_norm]
          have hsub : (O + ρ • e₂) - O = ρ • e₂ := by abel
          rw [hsub, norm_smul, Real.norm_of_nonneg hρ_pos.le, he₂_norm, mul_one]
        have hp2 : O + ρ • (-e₂) ∈ T.toSet := by
          apply hball
          rw [Metric.mem_closedBall, dist_eq_norm]
          have hsub : (O + ρ • (-e₂)) - O = ρ • (-e₂) := by abel
          rw [hsub, norm_smul, Real.norm_of_nonneg hρ_pos.le, norm_neg, he₂_norm, mul_one]
        have h1 := hzero _ hp1
        have h2 := hzero _ hp2
        have hdiff_in : inner ℝ ((O + ρ • e₂ - M) - (O + ρ • (-e₂) - M)) e₂ = 0 := by
          rw [inner_sub_left, h1, h2, sub_zero]
        have hvec : (O + ρ • e₂ - M) - (O + ρ • (-e₂) - M) = (2 * ρ) • e₂ := by module
        rw [hvec, inner_smul_left, real_inner_self_eq_norm_sq, he₂_norm] at hdiff_in
        simp at hdiff_in
        linarith
      · rcases lt_or_gt_of_ne hy0 with hy_neg | hy_pos
        · exact ball_subset_triangle_radius_sq_bound_pos_y hρ_pos hv₀ hv₁ hball hc_pos
            e₁ (-e₂) he₁_norm (by rw [norm_neg, he₂_norm])
            (by rw [inner_neg_right, horth12, neg_zero])
            (fun z ↦ by rw [inner_neg_right, neg_sq]; exact pyth_frame he₁_norm z)
            hv₀_sub hv₁_sub (by rw [inner_neg_right]; linarith)
        · exact ball_subset_triangle_radius_sq_bound_pos_y hρ_pos hv₀ hv₁ hball hc_pos
            e₁ e₂ he₁_norm he₂_norm horth12 (pyth_frame he₁_norm)
            hv₀_sub hv₁_sub hy_pos

private lemma mem_segment_of_two_weights {a b : Point2D} {w₀ w₁ : ℝ}
    (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hsum : w₀ + w₁ = 1) :
    w₀ • a + w₁ • b ∈ segment ℝ a b :=
  ⟨w₀, w₁, hw₀, hw₁, hsum, rfl⟩

private lemma collinear_triangle_subset_edges (T : Triangle2D)
    (hdet : (T.v₁ 0 - T.v₀ 0) * (T.v₂ 1 - T.v₀ 1) -
      (T.v₁ 1 - T.v₀ 1) * (T.v₂ 0 - T.v₀ 0) = 0) :
    T.toSet ⊆ segment ℝ T.v₀ T.v₁ ∪ segment ℝ T.v₁ T.v₂ ∪ segment ℝ T.v₂ T.v₀ := by
  intro x hx
  rcases (T.mem_toSet_iff x).mp hx with ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
  let u₀ := T.v₁ 0 - T.v₀ 0
  let u₁ := T.v₁ 1 - T.v₀ 1
  let v₀c := T.v₂ 0 - T.v₀ 0
  let v₁c := T.v₂ 1 - T.v₀ 1
  by_cases hu : u₀ ^ 2 + u₁ ^ 2 = 0
  · have hu0 : u₀ = 0 := by nlinarith
    have hu1 : u₁ = 0 := by nlinarith
    have hv10 : T.v₁ = T.v₀ := by
      ext i
      fin_cases i
      · exact sub_eq_zero.mp hu0
      · exact sub_eq_zero.mp hu1
    right
    rw [segment_symm]
    have hpt : w₀ • T.v₀ + w₁ • T.v₁ + w₂ • T.v₂ = (w₀ + w₁) • T.v₀ + w₂ • T.v₂ := by
      rw [hv10]; module
    rw [hpt]
    exact mem_segment_of_two_weights (by linarith) hw₂ (by linarith)
  · have hu_pos : 0 < u₀ ^ 2 + u₁ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hu)
    let t : ℝ := (u₀ * v₀c + u₁ * v₁c) / (u₀ ^ 2 + u₁ ^ 2)
    have hv2_eq : T.v₂ - T.v₀ = t • (T.v₁ - T.v₀) := by
      ext i; fin_cases i
      · change v₀c = t * u₀
        dsimp [t]; field_simp
        linear_combination -u₁ * hdet
      · change v₁c = t * u₁
        dsimp [t]; field_simp
        linear_combination u₀ * hdet
    have hx_eq : w₀ • T.v₀ + w₁ • T.v₁ + w₂ • T.v₂ =
        (1 - (w₁ + t * w₂)) • T.v₀ + (w₁ + t * w₂) • T.v₁ := by
      have hv1_eq : T.v₁ = T.v₀ + (T.v₁ - T.v₀) := by abel
      have hv2_eq' : T.v₂ = T.v₀ + t • (T.v₁ - T.v₀) := by rw [← hv2_eq]; abel
      have hw0_eq : w₀ = 1 - w₁ - w₂ := by linarith
      rw [hw0_eq, hv1_eq, hv2_eq']
      module
    set s := w₁ + t * w₂
    by_cases hs0 : s < 0
    · have ht_neg : t < 0 := by nlinarith
      have h_alpha_nn : 0 ≤ w₁ / t + w₂ := by
        have hdiv : s / t = w₁ / t + w₂ := by
          dsimp [s]; rw [add_div, mul_div_cancel_left₀ w₂ ht_neg.ne]
        have hnn : 0 ≤ (-s) / (-t) := div_nonneg (by linarith) (by linarith)
        rw [neg_div_neg_eq, hdiv] at hnn
        exact hnn
      have h_alpha_le : w₁ / t + w₂ ≤ 1 := by
        have hw1_nonpos : w₁ / t ≤ 0 := div_nonpos_of_nonneg_of_nonpos hw₁ ht_neg.le
        linarith
      right
      rw [segment_symm]
      have hx_seg : w₀ • T.v₀ + w₁ • T.v₁ + w₂ • T.v₂ =
          (1 - (w₁ / t + w₂)) • T.v₀ + (w₁ / t + w₂) • T.v₂ := by
        rw [hx_eq]
        have hv2_eq' : T.v₂ = T.v₀ + t • (T.v₁ - T.v₀) := by rw [← hv2_eq]; abel
        rw [hv2_eq']
        ext i; fin_cases i
        · simp [s]; field_simp [ht_neg.ne]; ring
        · simp [s]; field_simp [ht_neg.ne]; ring
      rw [hx_seg]
      exact mem_segment_of_two_weights (by linarith) h_alpha_nn (by ring)
    · push Not at hs0
      by_cases hs1 : s ≤ 1
      · left; left
        rw [hx_eq]
        exact mem_segment_of_two_weights (by linarith) hs0 (by ring)
      · push Not at hs1
        have ht_gt1 : 1 < t := by
          by_contra hle1; push Not at hle1
          have : s ≤ w₁ + 1 * w₂ := by dsimp [s]; nlinarith
          linarith
        let β := (s - 1) / (t - 1)
        have hβ0 : 0 ≤ β := div_nonneg (by linarith) (by linarith)
        have hβ1 : β ≤ 1 := by
          rw [div_le_one (by linarith)]
          have : s ≤ t * (w₁ + w₂) := by dsimp [s]; nlinarith
          nlinarith
        left; right
        have hx_seg : w₀ • T.v₀ + w₁ • T.v₁ + w₂ • T.v₂ = (1 - β) • T.v₁ + β • T.v₂ := by
          rw [hx_eq]
          have hv1_eq : T.v₁ = T.v₀ + (T.v₁ - T.v₀) := by abel
          have hv2_eq' : T.v₂ = T.v₀ + t • (T.v₁ - T.v₀) := by rw [← hv2_eq]; abel
          rw [hv1_eq, hv2_eq']
          ext i; fin_cases i
          · simp [β, s]; field_simp; ring
          · simp [β, s]; field_simp; ring
        rw [hx_seg]
        exact mem_segment_of_two_weights (by linarith) hβ0 (by ring)

private lemma frontier_triangle_subset_edges (T : Triangle2D) :
    frontier T.toSet ⊆
      segment ℝ T.v₀ T.v₁ ∪ segment ℝ T.v₁ T.v₂ ∪ segment ℝ T.v₂ T.v₀ := by
  let S := segment ℝ T.v₀ T.v₁ ∪ segment ℝ T.v₁ T.v₂ ∪ segment ℝ T.v₂ T.v₀
  have hclosed : IsClosed T.toSet := by
    rw [Triangle2D.toSet_def]
    exact ((Set.toFinite ({T.v₀, T.v₁, T.v₂} : Set Point2D)).isCompact_convexHull
      (𝕜 := ℝ)).isClosed
  have hopen_diff : IsOpen (T.toSet \ S) := by
    let d := (T.v₁ 0 - T.v₀ 0) * (T.v₂ 1 - T.v₀ 1) -
      (T.v₁ 1 - T.v₀ 1) * (T.v₂ 0 - T.v₀ 0)
    by_cases hd0 : d = 0
    · have hempty : T.toSet \ S = ∅ :=
        Set.sdiff_eq_empty.mpr (collinear_triangle_subset_edges T hd0)
      rw [hempty]
      exact isOpen_empty
    · let w₁ : Point2D → ℝ := fun x ↦
        ((x 0 - T.v₀ 0) * (T.v₂ 1 - T.v₀ 1) -
          (x 1 - T.v₀ 1) * (T.v₂ 0 - T.v₀ 0)) / d
      let w₂ : Point2D → ℝ := fun x ↦
        ((T.v₁ 0 - T.v₀ 0) * (x 1 - T.v₀ 1) -
          (T.v₁ 1 - T.v₀ 1) * (x 0 - T.v₀ 0)) / d
      let w₀ : Point2D → ℝ := fun x ↦ 1 - w₁ x - w₂ x
      have hrecon : ∀ x : Point2D, w₀ x • T.v₀ + w₁ x • T.v₁ + w₂ x • T.v₂ = x := by
        intro x
        ext i; fin_cases i
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, w₀, w₁, w₂]
          field_simp; dsimp [d]; ring
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, w₀, w₁, w₂]
          field_simp; dsimp [d]; ring
      have hw₁_v₀ : w₁ T.v₀ = 0 := by dsimp [w₁]; simp
      have hw₁_v₁ : w₁ T.v₁ = 1 := by dsimp [w₁]; exact div_self hd0
      have hw₁_v₂ : w₁ T.v₂ = 0 := by
        dsimp [w₁]; simp only [Fin.isValue, div_eq_zero_iff]; left; ring
      have hw₂_v₀ : w₂ T.v₀ = 0 := by dsimp [w₂]; simp
      have hw₂_v₁ : w₂ T.v₁ = 0 := by
        dsimp [w₂]; simp only [Fin.isValue, div_eq_zero_iff]; left; ring
      have hw₂_v₂ : w₂ T.v₂ = 1 := by dsimp [w₂]; exact div_self hd0
      have hw₀_v₀ : w₀ T.v₀ = 1 := by simp [w₀, hw₁_v₀, hw₂_v₀]
      have hw₀_v₁ : w₀ T.v₁ = 0 := by simp [w₀, hw₁_v₁, hw₂_v₁]
      have hw₀_v₂ : w₀ T.v₂ = 0 := by simp [w₀, hw₁_v₂, hw₂_v₂]
      have hw₁_aff : ∀ a b : ℝ, ∀ y z : Point2D, a + b = 1 →
          w₁ (a • y + b • z) = a * w₁ y + b * w₁ z := by
        intro a b y z hab
        dsimp [w₁]; field_simp
        linear_combination ((T.v₀ 0 * (T.v₂ 1 - T.v₀ 1) -
          T.v₀ 1 * (T.v₂ 0 - T.v₀ 0))) * hab
      have hw₂_aff : ∀ a b : ℝ, ∀ y z : Point2D, a + b = 1 →
          w₂ (a • y + b • z) = a * w₂ y + b * w₂ z := by
        intro a b y z hab
        dsimp [w₂]; field_simp
        linear_combination (((T.v₁ 0 - T.v₀ 0) * T.v₀ 1 -
          (T.v₁ 1 - T.v₀ 1) * T.v₀ 0)) * hab
      have hw₀_aff : ∀ a b : ℝ, ∀ y z : Point2D, a + b = 1 →
          w₀ (a • y + b • z) = a * w₀ y + b * w₀ z := by
        intro a b y z hab
        dsimp [w₀]
        rw [hw₁_aff a b y z hab, hw₂_aff a b y z hab]
        linear_combination -hab
      have heq : T.toSet \ S = {x | 0 < w₀ x ∧ 0 < w₁ x ∧ 0 < w₂ x} := by
        ext x
        simp only [Set.mem_sdiff, Set.mem_ofPred_eq, S, Set.mem_union]
        constructor
        · rintro ⟨hxT, hxS⟩
          rcases (T.mem_toSet_iff x).mp hxT with ⟨a₀, a₁, a₂, ha₀, ha₁, ha₂, hasum, rfl⟩
          have hw₁_eq : w₁ (a₀ • T.v₀ + a₁ • T.v₁ + a₂ • T.v₂) = a₁ := by
            by_cases h01 : a₀ + a₁ = 0
            · have ha₀0 : a₀ = 0 := by linarith
              have ha₁0 : a₁ = 0 := by linarith
              have ha₂1 : a₂ = 1 := by linarith
              simp [ha₀0, ha₁0, ha₂1, hw₁_v₂]
            · have hrew : a₀ • T.v₀ + a₁ • T.v₁ + a₂ • T.v₂ =
                  (a₀ + a₁) • ((a₀ / (a₀ + a₁)) • T.v₀ + (a₁ / (a₀ + a₁)) • T.v₁) +
                    a₂ • T.v₂ := by
                rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h01,
                  mul_div_cancel₀ _ h01]
              rw [hrew, hw₁_aff _ _ _ _ hasum, hw₁_aff _ _ _ _ (by field_simp),
                hw₁_v₀, hw₁_v₁, hw₁_v₂]
              field_simp; ring
          have hw₂_eq : w₂ (a₀ • T.v₀ + a₁ • T.v₁ + a₂ • T.v₂) = a₂ := by
            by_cases h01 : a₀ + a₁ = 0
            · have ha₀0 : a₀ = 0 := by linarith
              have ha₁0 : a₁ = 0 := by linarith
              have ha₂1 : a₂ = 1 := by linarith
              simp [ha₀0, ha₁0, ha₂1, hw₂_v₂]
            · have hrew : a₀ • T.v₀ + a₁ • T.v₁ + a₂ • T.v₂ =
                  (a₀ + a₁) • ((a₀ / (a₀ + a₁)) • T.v₀ + (a₁ / (a₀ + a₁)) • T.v₁) +
                    a₂ • T.v₂ := by
                rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h01,
                  mul_div_cancel₀ _ h01]
              rw [hrew, hw₂_aff _ _ _ _ hasum, hw₂_aff _ _ _ _ (by field_simp),
                hw₂_v₀, hw₂_v₁, hw₂_v₂]
              field_simp; ring
          have hw₀_eq : w₀ (a₀ • T.v₀ + a₁ • T.v₁ + a₂ • T.v₂) = a₀ := by
            dsimp [w₀]; rw [hw₁_eq, hw₂_eq]; linarith
          rw [hw₀_eq, hw₁_eq, hw₂_eq]
          refine ⟨lt_of_le_of_ne ha₀ ?_, lt_of_le_of_ne ha₁ ?_, lt_of_le_of_ne ha₂ ?_⟩
          · intro ha₀0; apply hxS; left; right
            have hpt : a₀ • T.v₀ + a₁ • T.v₁ + a₂ • T.v₂ = a₁ • T.v₁ + a₂ • T.v₂ := by
              rw [← ha₀0]; module
            rw [hpt]; exact mem_segment_of_two_weights ha₁ ha₂ (by linarith)
          · intro ha₁0; apply hxS; right; rw [segment_symm]
            have hpt : a₀ • T.v₀ + a₁ • T.v₁ + a₂ • T.v₂ = a₀ • T.v₀ + a₂ • T.v₂ := by
              rw [← ha₁0]; module
            rw [hpt]; exact mem_segment_of_two_weights ha₀ ha₂ (by linarith)
          · intro ha₂0; apply hxS; left; left
            have hpt : a₀ • T.v₀ + a₁ • T.v₁ + a₂ • T.v₂ = a₀ • T.v₀ + a₁ • T.v₁ := by
              rw [← ha₂0]; module
            rw [hpt]; exact mem_segment_of_two_weights ha₀ ha₁ (by linarith)
        · rintro ⟨h0, h1, h2⟩
          refine ⟨?_, ?_⟩
          · rw [T.mem_toSet_iff]
            exact ⟨w₀ x, w₁ x, w₂ x, h0.le, h1.le, h2.le, by dsimp [w₀]; ring, hrecon x⟩
          · rintro ((⟨a, b, _, _, hab, rfl⟩ | ⟨a, b, _, _, hab, rfl⟩) |
              ⟨a, b, _, _, hab, rfl⟩)
            · rw [hw₂_aff a b _ _ hab, hw₂_v₀, hw₂_v₁] at h2; linarith
            · rw [hw₀_aff a b _ _ hab, hw₀_v₁, hw₀_v₂] at h0; linarith
            · rw [hw₁_aff a b _ _ hab, hw₁_v₂, hw₁_v₀] at h1; linarith
      rw [heq]
      have hc0 : Continuous fun x : Point2D ↦ x 0 := (PiLp.continuous_apply 2 _ 0)
      have hc1 : Continuous fun x : Point2D ↦ x 1 := (PiLp.continuous_apply 2 _ 1)
      have hw₁_cont : Continuous w₁ := by dsimp [w₁]; fun_prop
      have hw₂_cont : Continuous w₂ := by dsimp [w₂]; fun_prop
      have hw₀_cont : Continuous w₀ := by dsimp [w₀]; fun_prop
      exact (isOpen_lt continuous_const hw₀_cont).inter
        ((isOpen_lt continuous_const hw₁_cont).inter (isOpen_lt continuous_const hw₂_cont))
  have hsub_int : T.toSet \ S ⊆ interior T.toSet :=
    hopen_diff.subset_interior_iff.mpr Set.sdiff_subset
  rw [frontier, hclosed.closure_eq]
  intro x ⟨hxT, hx_not_int⟩
  by_contra hxS
  exact hx_not_int (hsub_int ⟨hxT, hxS⟩)

/-- If all three edges of triangle `T` lie in `L` and no closed disk of radius `δ_min + ε`
(`ε > 0`) fits inside `T`, then every connected obstacle in `dom` is disjoint from `T`. -/
theorem obs_disjoint_triangle_of_edges_subset {L : Set Point2D} {δ_min : ℝ}
    (hδ_nn : 0 ≤ δ_min) (dom : ObstacleInradiusDomain L δ_min) (T : Triangle2D)
    (he₀ : segment ℝ T.v₀ T.v₁ ⊆ L)
    (he₁ : segment ℝ T.v₁ T.v₂ ⊆ L)
    (he₂ : segment ℝ T.v₂ T.v₀ ⊆ L)
    (hnoball : ∀ (O : Point2D) (ε : ℝ), 0 < ε →
      ¬ (Metric.closedBall O (δ_min + ε) ⊆ T.toSet))
    (k : Fin dom.b) :
    Disjoint (dom.obs k) T.toSet := by
  rw [Set.disjoint_left]
  intro z hz_obs hzT
  have hfr_sub : frontier T.toSet ⊆ L := by
    refine (frontier_triangle_subset_edges T).trans ?_
    exact Set.union_subset (Set.union_subset he₀ he₁) he₂
  have hdisj_fr : Disjoint (dom.obs k) (frontier T.toSet) :=
    (dom.disjoint_obs k).mono_right hfr_sub
  have hobs_sub_int : dom.obs k ⊆ interior T.toSet := by
    have hsplit := (dom.isConnected_obs k).isPreconnected.subset_or_subset
      isOpen_interior isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left (interior_subset.trans subset_closure))
      (fun x hx ↦ by
        by_cases hx_int : x ∈ interior T.toSet
        · exact Or.inl hx_int
        · right
          intro hcl
          exact Set.disjoint_left.mp hdisj_fr hx ⟨hcl, hx_int⟩)
    rcases hsplit with h_in | h_out
    · exact h_in
    · exfalso
      have hz_compl : z ∈ (closure T.toSet)ᶜ := h_out hz_obs
      exact hz_compl (subset_closure hzT)
  have hhull_sub_int : convexHull ℝ (dom.obs k) ⊆ interior T.toSet :=
    convexHull_min hobs_sub_int T.convex_toSet.interior
  have hball_int : Metric.closedBall (dom.center k) δ_min ⊆ interior T.toSet :=
    (dom.ball_subset_hull k).trans hhull_sub_int
  rcases (isCompact_closedBall (dom.center k) δ_min).exists_thickening_subset_open
    isOpen_interior hball_int with ⟨ε, hε, hthick⟩
  have hbig : Metric.closedBall (dom.center k) (δ_min + ε / 2) ⊆ T.toSet := by
    intro w hw
    apply interior_subset
    apply hthick
    rw [Metric.mem_thickening_iff]
    by_cases hw0 : dist w (dom.center k) ≤ δ_min
    · exact ⟨w, hw0, by simp [hε]⟩
    · push Not at hw0
      have hdist_nn : 0 ≤ dist w (dom.center k) := dist_nonneg
      have hd_pos : 0 < dist w (dom.center k) := by linarith
      let y := dom.center k +
        (δ_min / dist w (dom.center k)) • (w - dom.center k)
      have hy_dist : dist y (dom.center k) = δ_min := by
        rw [dist_eq_norm]
        have hsub : y - dom.center k =
            (δ_min / dist w (dom.center k)) • (w - dom.center k) := by dsimp [y]; abel
        rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm,
          div_mul_cancel₀ _ hd_pos.ne']
      have hwy : dist w y < ε := by
        rw [dist_eq_norm]
        have hsub : w - y =
            (1 - δ_min / dist w (dom.center k)) • (w - dom.center k) := by
          dsimp [y]; module
        have hnonneg : 0 ≤ 1 - δ_min / dist w (dom.center k) := by
          rw [sub_nonneg, div_le_one hd_pos]; exact hw0.le
        rw [hsub, norm_smul, Real.norm_of_nonneg hnonneg, ← dist_eq_norm,
          sub_mul, one_mul, div_mul_cancel₀ _ hd_pos.ne']
        rw [Metric.mem_closedBall] at hw
        linarith
      exact ⟨y, hy_dist.le, hwy⟩
  exact hnoball (dom.center k) (ε / 2) (by linarith) hbig

private lemma seg_subset_layout_of_four_triangles {L : Set Point2D} {δ_min R r : ℝ}
    (hδ_nn : 0 ≤ δ_min) (dom : ObstacleInradiusDomain L δ_min) (ht : HyperTriangulation L R)
    (i : Fin ht.M) {X Q : Point2D} (hX : X ∈ triangleVisibility L r (ht.tri i))
    (hQ : Q ∈ (ht.tri i).toSet)
    (hnoball0 : ∀ (O : Point2D) (ε : ℝ), 0 < ε →
      ¬ (Metric.closedBall O (δ_min + ε) ⊆
        (⟨X, (ht.tri i).v₀, (ht.tri i).v₁⟩ : Triangle2D).toSet))
    (hnoball1 : ∀ (O : Point2D) (ε : ℝ), 0 < ε →
      ¬ (Metric.closedBall O (δ_min + ε) ⊆
        (⟨X, (ht.tri i).v₁, (ht.tri i).v₂⟩ : Triangle2D).toSet))
    (hnoball2 : ∀ (O : Point2D) (ε : ℝ), 0 < ε →
      ¬ (Metric.closedBall O (δ_min + ε) ⊆
        (⟨X, (ht.tri i).v₂, (ht.tri i).v₀⟩ : Triangle2D).toSet)) :
    X ∈ pointVisibility L r Q := by
  rw [mem_triangleVisibility_iff] at hX
  rcases hX with ⟨hv₀, hv₁, hv₂⟩
  rw [mem_pointVisibility_iff] at hv₀ hv₁ hv₂ ⊢
  have hXL : X ∈ L := hv₀.2.1 (right_mem_segment ℝ (ht.tri i).v₀ X)
  have hQL : Q ∈ L := ht.subset_layout i hQ
  have hX_out : X ∈ dom.outer := by
    have hXL' := hXL; rw [dom.layout_eq] at hXL'; exact hXL'.1
  have hQ_out : Q ∈ dom.outer := by
    have hQL' := hQL; rw [dom.layout_eq] at hQL'; exact hQL'.1
  have hseg_out : segment ℝ Q X ⊆ dom.outer :=
    Convex.segment_subset dom.convex_outer hQ_out hX_out
  have hsub_p : (ht.tri i).toSet ⊆ L := ht.subset_layout i
  have hdisj0 : ∀ k, Disjoint (dom.obs k) (⟨X, (ht.tri i).v₀, (ht.tri i).v₁⟩ : Triangle2D).toSet :=
    obs_disjoint_triangle_of_edges_subset hδ_nn dom ⟨X, (ht.tri i).v₀, (ht.tri i).v₁⟩
      (by rw [segment_symm]; exact hv₀.2.1)
      ((ht.tri i).segment_v₀_v₁_subset.trans hsub_p)
      hv₁.2.1
      hnoball0
  have hdisj1 : ∀ k, Disjoint (dom.obs k) (⟨X, (ht.tri i).v₁, (ht.tri i).v₂⟩ : Triangle2D).toSet :=
    obs_disjoint_triangle_of_edges_subset hδ_nn dom ⟨X, (ht.tri i).v₁, (ht.tri i).v₂⟩
      (by rw [segment_symm]; exact hv₁.2.1)
      ((ht.tri i).segment_v₁_v₂_subset.trans hsub_p)
      hv₂.2.1
      hnoball1
  have hdisj2 : ∀ k, Disjoint (dom.obs k) (⟨X, (ht.tri i).v₂, (ht.tri i).v₀⟩ : Triangle2D).toSet :=
    obs_disjoint_triangle_of_edges_subset hδ_nn dom ⟨X, (ht.tri i).v₂, (ht.tri i).v₀⟩
      (by rw [segment_symm]; exact hv₂.2.1)
      ((ht.tri i).segment_v₂_v₀_subset.trans hsub_p)
      hv₀.2.1
      hnoball2
  refine ⟨hXL, ?_, ?_⟩
  · intro Z hZ
    rw [dom.layout_eq]
    refine ⟨hseg_out hZ, ?_⟩
    rw [Set.mem_iUnion]
    rintro ⟨k, hk⟩
    rw [segment_symm] at hZ
    rcases segment_subset_four_triangles hQ hZ with ((hZp | hZ0) | hZ1) | hZ2
    · exact Set.disjoint_left.mp (dom.disjoint_obs k) hk (hsub_p hZp)
    · exact Set.disjoint_left.mp (hdisj0 k) hk hZ0
    · exact Set.disjoint_left.mp (hdisj1 k) hk hZ1
    · exact Set.disjoint_left.mp (hdisj2 k) hk hZ2
  · rw [dist_comm]
    exact dist_le_max_vertex_of_mem hQ
      (by rw [dist_comm]; exact hv₀.2.2)
      (by rw [dist_comm]; exact hv₁.2.2)
      (by rw [dist_comm]; exact hv₂.2.2)

/-- Repaired Lemma 3 (`\label{Lemma:visibility_to_inside_triangle_no_obstacle}`, large-obstacle
case): in an obstacle-perforated layout $L$ whose obstacles have convex hulls of inradius at
least $\delta_{\min} \ge \psi^{5/2} r$ ($\psi = (\sqrt{5}-1)/2$), for any $R$ and any triangle
$p \in \mathcal{HT}(R, L)$, $X \in \mathcal{V}_r(p)$ implies $X \in \mathcal{V}_r(Q)$ for every
$Q \in p$. -/
theorem visibility_to_inside_triangle_large_obstacle {L : Set Point2D} {δ_min R r : ℝ}
    (hr : 0 < r) (hδ : goldenConjugate ^ (5 / 2 : ℝ) * r ≤ δ_min)
    (dom : ObstacleInradiusDomain L δ_min)
    (ht : HyperTriangulation L R) (i : Fin ht.M)
    {X : Point2D} (hX : X ∈ triangleVisibility L r (ht.tri i))
    {Q : Point2D} (hQ : Q ∈ (ht.tri i).toSet) :
    X ∈ pointVisibility L r Q := by
  have hψ_pos : 0 < goldenConjugate := goldenConjugate_pos
  have hpow_pos : 0 < goldenConjugate ^ (5 / 2 : ℝ) :=
    Real.rpow_pos_of_pos hψ_pos _
  have hδ_pos : 0 < δ_min := lt_of_lt_of_le (by positivity) hδ
  have hδ_sq : goldenConjugate ^ 5 * r ^ 2 ≤ δ_min ^ 2 := by
    have hpow : (goldenConjugate ^ (5 / 2 : ℝ) * r) ^ 2 ≤ δ_min ^ 2 :=
      pow_le_pow_left₀ (by positivity) hδ 2
    have h1 : (goldenConjugate ^ (5 / 2 : ℝ) * r) ^ 2 =
        (goldenConjugate ^ (5 / 2 : ℝ)) ^ 2 * r ^ 2 := by ring
    have h2 : (goldenConjugate ^ (5 / 2 : ℝ)) ^ 2 = goldenConjugate ^ 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hψ_pos.le]
      norm_num
    rw [h1, h2] at hpow
    exact hpow
  have hX' := hX
  rw [mem_triangleVisibility_iff] at hX'
  rcases hX' with ⟨hv₀, hv₁, hv₂⟩
  rw [mem_pointVisibility_iff] at hv₀ hv₁ hv₂
  have hnoball : ∀ {a b : Point2D}, dist X a ≤ r → dist X b ≤ r →
      ∀ (O : Point2D) (ε : ℝ), 0 < ε →
        ¬ (Metric.closedBall O (δ_min + ε) ⊆ (⟨X, a, b⟩ : Triangle2D).toSet) := by
    intro a b ha hb O ε hε hsub
    have hbnd := ball_subset_triangle_radius_sq_bound hr (by linarith) ha hb hsub
    dsimp only at hbnd
    set u := dist a b / 2
    have hu_nn : 0 ≤ u := by positivity
    have h5 := goldenConjugate_pow_five_bound hr.le hu_nn
    have hru_pos : 0 < r + u := by linarith
    have hlt : δ_min ^ 2 * (r + u) < (δ_min + ε) ^ 2 * (r + u) := by
      have : δ_min ^ 2 < (δ_min + ε) ^ 2 := by nlinarith
      exact mul_lt_mul_of_pos_right this hru_pos
    have hle : goldenConjugate ^ 5 * r ^ 2 * (r + u) ≤ δ_min ^ 2 * (r + u) :=
      mul_le_mul_of_nonneg_right hδ_sq hru_pos.le
    linarith
  exact seg_subset_layout_of_four_triangles hδ_pos.le dom ht i hX hQ
    (hnoball (by rw [dist_comm]; exact hv₀.2.2) (by rw [dist_comm]; exact hv₁.2.2))
    (hnoball (by rw [dist_comm]; exact hv₁.2.2) (by rw [dist_comm]; exact hv₂.2.2))
    (hnoball (by rw [dist_comm]; exact hv₂.2.2) (by rw [dist_comm]; exact hv₀.2.2))

/-- Smallest positive root of $x^3 - r x^2 + \delta_{\min}^2 x + \delta_{\min}^2 r = 0$ is
bounded above by $r / 2$ whenever $0 < \delta_{\min} \le \frac{\sqrt{3}}{6} r$. -/
theorem smallest_cubic_root_le_half_radius {r δ_min x_star : ℝ}
    (hr : 0 < r) (hδ_pos : 0 < δ_min) (hδ_le : δ_min ≤ Real.sqrt 3 / 6 * r)
    (hx_star_min : ∀ x : ℝ, 0 < x →
      x ^ 3 - r * x ^ 2 + δ_min ^ 2 * x + δ_min ^ 2 * r = 0 → x_star ≤ x) :
    x_star ≤ r / 2 := by
  let g : ℝ → ℝ := fun x ↦ x ^ 3 - r * x ^ 2 + δ_min ^ 2 * x + δ_min ^ 2 * r
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  have hg0 : 0 ≤ g 0 := by
    have h0 : g 0 = δ_min ^ 2 * r := by dsimp [g]; ring
    rw [h0]
    positivity
  have hgr2 : g (r / 2) ≤ 0 := by
    have hδ_sq : δ_min ^ 2 ≤ r ^ 2 / 12 := by
      have hsq : δ_min ^ 2 ≤ (Real.sqrt 3 / 6 * r) ^ 2 :=
        pow_le_pow_left₀ hδ_pos.le hδ_le 2
      have h3 : (Real.sqrt 3 / 6 * r) ^ 2 = r ^ 2 / 12 := by
        rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]
        ring
      linarith
    have hge : g (r / 2) = (3 * r / 2) * (δ_min ^ 2 - r ^ 2 / 12) := by
      dsimp [g]; ring
    rw [hge]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (g (r / 2)) (g 0) := ⟨hgr2, hg0⟩
  rcases intermediate_value_Icc' (by linarith : (0 : ℝ) ≤ r / 2) hg_cont.continuousOn h0_mem with
    ⟨x₀, hx₀_mem, hx₀_root⟩
  have hx₀_pos : 0 < x₀ := by
    refine lt_of_le_of_ne hx₀_mem.1 ?_
    intro h0
    rw [← h0] at hx₀_root
    dsimp [g] at hx₀_root
    have : 0 < δ_min ^ 2 * r := by positivity
    linarith
  exact (hx_star_min x₀ hx₀_pos hx₀_root).trans hx₀_mem.2

/-- Lemma 4: in an
obstacle-perforated layout $L$ where $0 < \delta_{\min} \le \frac{\sqrt{3}}{6} r$, if $x^*$ is
the smallest real positive root of $x^3 - r x^2 + \delta_{\min}^2 x + \delta_{\min}^2 r = 0$ and
$p \in \mathcal{HT}(R, L)$ with $R \le 2 x^*$, then $X \in \mathcal{V}_r(p)$ implies
$X \in \mathcal{V}_r(Q)$ for every $Q \in p$. -/
theorem visibility_to_inside_triangle_with_obstacle {L : Set Point2D} {δ_min R r x_star : ℝ}
    (hr : 0 < r) (hδ_pos : 0 < δ_min) (hδ_le : δ_min ≤ Real.sqrt 3 / 6 * r)
    (hx_star_root : x_star ^ 3 - r * x_star ^ 2 + δ_min ^ 2 * x_star + δ_min ^ 2 * r = 0)
    (hx_star_min : ∀ x : ℝ, 0 < x →
      x ^ 3 - r * x ^ 2 + δ_min ^ 2 * x + δ_min ^ 2 * r = 0 → x_star ≤ x)
    (hR : R ≤ 2 * x_star)
    (dom : ObstacleInradiusDomain L δ_min)
    (ht : HyperTriangulation L R) (i : Fin ht.M)
    {X : Point2D} (hX : X ∈ triangleVisibility L r (ht.tri i))
    {Q : Point2D} (hQ : Q ∈ (ht.tri i).toSet) :
    X ∈ pointVisibility L r Q := by
  have hx_star_le : x_star ≤ r / 2 :=
    smallest_cubic_root_le_half_radius hr hδ_pos hδ_le hx_star_min
  have hroot_eq : δ_min ^ 2 * (r + x_star) = x_star ^ 2 * (r - x_star) := by linarith
  have hX' := hX
  rw [mem_triangleVisibility_iff] at hX'
  rcases hX' with ⟨hv₀, hv₁, hv₂⟩
  rw [mem_pointVisibility_iff] at hv₀ hv₁ hv₂
  have hnoball : ∀ {a b : Point2D}, dist X a ≤ r → dist X b ≤ r → dist a b ≤ R →
      ∀ (O : Point2D) (ε : ℝ), 0 < ε →
        ¬ (Metric.closedBall O (δ_min + ε) ⊆ (⟨X, a, b⟩ : Triangle2D).toSet) := by
    intro a b ha hb hab O ε hε hsub
    have hbnd := ball_subset_triangle_radius_sq_bound hr (by linarith) ha hb hsub
    dsimp only at hbnd
    set u := dist a b / 2
    have hu_nn : 0 ≤ u := by positivity
    have hu_le : u ≤ x_star := by dsimp [u]; linarith
    have hpoly := cubic_root_inradius_poly_bound hu_nn hu_le hx_star_le
    have hru_pos : 0 < r + u := by linarith
    have hrx_pos : 0 < r + x_star := by linarith
    have hlt : δ_min ^ 2 * (r + u) * (r + x_star) <
        (δ_min + ε) ^ 2 * (r + u) * (r + x_star) := by
      have : δ_min ^ 2 < (δ_min + ε) ^ 2 := by nlinarith
      exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right this hru_pos) hrx_pos
    have h1 : (δ_min + ε) ^ 2 * (r + u) * (r + x_star) ≤
        u ^ 2 * (r - u) * (r + x_star) :=
      mul_le_mul_of_nonneg_right hbnd hrx_pos.le
    have h2 : x_star ^ 2 * (r - x_star) * (r + u) =
        δ_min ^ 2 * (r + u) * (r + x_star) := by
      calc x_star ^ 2 * (r - x_star) * (r + u)
          = (δ_min ^ 2 * (r + x_star)) * (r + u) := by rw [hroot_eq]
        _ = δ_min ^ 2 * (r + u) * (r + x_star) := by ring
    linarith
  exact seg_subset_layout_of_four_triangles hδ_pos.le dom ht i hX hQ
    (hnoball (by rw [dist_comm]; exact hv₀.2.2) (by rw [dist_comm]; exact hv₁.2.2)
      ((ht.tri i).dist_v₀_v₁_le_maxSideLength.trans (ht.side_le i)))
    (hnoball (by rw [dist_comm]; exact hv₁.2.2) (by rw [dist_comm]; exact hv₂.2.2)
      ((ht.tri i).dist_v₁_v₂_le_maxSideLength.trans (ht.side_le i)))
    (hnoball (by rw [dist_comm]; exact hv₂.2.2) (by rw [dist_comm]; exact hv₀.2.2)
      ((ht.tri i).dist_v₂_v₀_le_maxSideLength.trans (ht.side_le i)))

end

end Papers.arxiv_2507_21676
