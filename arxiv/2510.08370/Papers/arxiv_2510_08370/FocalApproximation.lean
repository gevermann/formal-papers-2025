module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Albers, Lael Edwards-Costa, Serge
   Tabachnikov, "Outer length billiards on a large scale", arXiv:2510.08370,
   https://arxiv.org/abs/2510.08370. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_08370.OvalEstimates

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Tangential Distance Bounds and Two-Step Focal-Segment Approximation

This module formalizes Lemmas `lm:est1`, `lm:est2`, `lm:pts`, and `lm:zw` of Section 4 of Albers,
Edwards-Costa, and Tabachnikov (`arXiv:2510.08370`), establishing tangential distance stability, the
uniform two-step displacement bound, the $O(1/\|F(x)\|)$ merging of consecutive focal points
$(a, b)$ and $(c, d)$, and the $O(1/\|F(x)\|)$ approximation of $F^2(x)$ by the second iterate of
the outer length billiard map on the focal segment $bd$:

- `SupportOval.abs_dist_posTangentPt_sub_dist_billiard_le` (Lemma `lm:est1`) and
  `SupportOval.dist_outerLengthBilliard_two_le` (Lemma `lm:est2`): tangential distance stability
  $||xq| - |yq|| \le \frac{3}{2} D$ and uniform two-step bound $|x F^2(x)| \le 5 D$.
- `SupportOval.supportLineInter`: intersection point of two supporting lines of $\gamma$ with
  outward normal angles $\theta_1, \theta_2$.
- `SupportOval.focusB` and `SupportOval.focusC`: the two-step focal points $b(x)$ and
  $c(x) = b(F(x))$.
- `SupportOval.norm_preimage_ge_half_norm`: lower bound $\|x\| \ge \|F(x)\|/2$ for
  $\|F(x)\| \ge 7 D$.
- `SupportOval.dist_focus_le` (Lemma `lm:pts`): focal merging bounds $|ab| \le 12 C_3 D \varepsilon$
  and $|cd| \le 12 C_3 D \varepsilon$ with $\varepsilon = \|F(x)\|^{-1}$.
- `SupportOval.segmentOuterLengthBilliard_focus_eq`: exact coincidence $G(x) = F(x)$ of the first
  segment reflection on $(b(x), x'(x))$.
- `SupportOval.dist_billiard_two_segmentBilliard_two_le` (Lemma `lm:zw`): two-step focal-segment
  approximation $\mathrm{dist}(F^2(x), G^2(x)) \le 48 C_3 D \varepsilon$.

## Main declarations

- `SupportOval.abs_dist_posTangentPt_sub_dist_billiard_le`: Lemma `lm:est1`.
- `SupportOval.dist_outerLengthBilliard_two_le`: Lemma `lm:est2`.
- `SupportOval.supportLineInter`: supporting-line intersection point.
- `SupportOval.focusB`: first two-step focal point $b(x)$.
- `SupportOval.focusC`: second two-step focal point $c(x)$.
- `SupportOval.dist_focus_le`: Lemma `lm:pts`.
- `SupportOval.dist_billiard_two_segmentBilliard_two_le`: Lemma `lm:zw`.

## Source correspondence

- `Fourth_v3.tex` (`arXiv:2510.08370`, Section 4 lines 594–707).

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology ConvexBody

namespace Papers.arxiv_2510_08370

namespace SupportOval

variable (γ : SupportOval)

private lemma norm_smul_unit {u : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hu : ‖u‖ = 1) (ht : 0 ≤ t) :
    ‖t • u‖ = t := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, hu, mul_one]

private lemma ray_eq_dist_smul {P Q u : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hu : ‖u‖ = 1) (ht : 0 < t) (h : Q - P = t • u) :
    Q - P = dist P Q • u ∧ dist P Q = t := by
  have hd : dist P Q = t := by
    rw [dist_comm, dist_eq_norm, h]; exact norm_smul_unit hu ht.le
  exact ⟨hd ▸ h, hd⟩

private lemma exists_shift_mem_Ico_two_pi (a θ : ℝ) :
    ∃ k : ℤ, θ - k * (2 * Real.pi) ∈ Ico a (a + 2 * Real.pi) := by
  have hpi := Real.two_pi_pos
  refine ⟨⌊(θ - a) / (2 * Real.pi)⌋, ?_, ?_⟩
  · have h1 := Int.floor_le ((θ - a) / (2 * Real.pi)); rw [le_div_iff₀ hpi] at h1; linarith
  · have h2 := Int.lt_floor_add_one ((θ - a) / (2 * Real.pi)); rw [div_lt_iff₀ hpi] at h2; linarith

private lemma planarSupportCurve_mem_body (θ : ℝ) :
    planarSupportCurve γ.support θ ∈
      (planarSupportBody γ.support γ.isPlanarSupportFun : Set (EuclideanSpace ℝ (Fin 2))) :=
  planarSupportCurve_mem_planarSupportBody γ.isPlanarSupportFun θ

private lemma mem_body_norm_le_diam {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ planarSupportBody γ.support γ.isPlanarSupportFun) : ‖x‖ ≤ γ.diam := by
  have h0 := interior_subset (zero_mem_interior_planarSupportBody γ.support γ.isPlanarSupportFun)
  rw [γ.diam_def]
  simpa [dist_zero_right] using Metric.dist_le_diam_of_mem
    (planarSupportBody γ.support γ.isPlanarSupportFun).isCompact.isBounded hx h0

private lemma dist_planarSupportCurve_le_diam (θ₁ θ₂ : ℝ) :
    dist (planarSupportCurve γ.support θ₁) (planarSupportCurve γ.support θ₂) ≤ γ.diam := by
  rw [γ.diam_def]
  exact Metric.dist_le_diam_of_mem
    (planarSupportBody γ.support γ.isPlanarSupportFun).isCompact.isBounded
    (γ.planarSupportCurve_mem_body θ₁) (γ.planarSupportCurve_mem_body θ₂)

private lemma ray_contact_vec {P Q : EuclideanSpace ℝ (Fin 2)} {θ : ℝ}
    (hdir : inner ℝ (Q - P) (planarUnitVec θ) = 0)
    (hpos : 0 < inner ℝ (Q - P) (planarTangentVec θ)) :
    Q - P = dist P Q • planarTangentVec θ := by
  have hb := decom_basis θ (Q - P)
  rw [hdir, zero_smul, zero_add] at hb
  exact (ray_eq_dist_smul (norm_planarTangentVec θ) hpos hb).1

private lemma auxCircle_contact_ray {P Q R : EuclideanSpace ℝ (Fin 2)} {θ : ℝ}
    (hdir : inner ℝ (Q - P) (planarUnitVec θ) = 0)
    (hR : R - P = dist P R • planarTangentVec θ)
    (hsum : dist Q P = dist R Q + dist P R)
    (hPR_pos : 0 < dist P R) :
    Q - P = dist P Q • planarTangentVec θ := by
  refine ray_contact_vec hdir ?_
  by_contra hle; push Not at hle
  have hb := decom_basis θ (Q - P); rw [hdir, zero_smul, zero_add] at hb
  have hdQP : dist Q P = -inner ℝ (Q - P) (planarTangentVec θ) := by
    conv_lhs => rw [dist_eq_norm, hb]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos hle, norm_planarTangentVec, mul_one]
  have hQP_vec : Q - P = (-dist P Q) • planarTangentVec θ := by
    rw [hb, dist_comm P Q, hdQP, neg_neg]
  have hRQ_vec : R - Q = (dist P R + dist P Q) • planarTangentVec θ := by
    calc R - Q = (R - P) - (Q - P) := by abel
      _ = dist P R • planarTangentVec θ - (-dist P Q) • planarTangentVec θ := by rw [hR, hQP_vec]
      _ = (dist P R + dist P Q) • planarTangentVec θ := by module
  have hdRQ : dist R Q = dist P R + dist P Q := by
    rw [dist_eq_norm, hRQ_vec, norm_smul_unit (norm_planarTangentVec θ)
      (add_nonneg dist_nonneg dist_nonneg)]
  linarith [dist_comm Q P]

private lemma auxCircle_contact_ray_opp {P Q R : EuclideanSpace ℝ (Fin 2)} {θ : ℝ}
    (hdir : inner ℝ (P - Q) (planarUnitVec θ) = 0)
    (hR : P - R = dist R P • planarTangentVec θ)
    (hsum : dist Q P = dist R Q + dist R P)
    (hRP_pos : 0 < dist R P) :
    P - Q = dist Q P • planarTangentVec θ := by
  refine ray_contact_vec hdir ?_
  by_contra hle; push Not at hle
  have hb := decom_basis θ (P - Q); rw [hdir, zero_smul, zero_add] at hb
  have hdPQ : dist Q P = -inner ℝ (P - Q) (planarTangentVec θ) := by
    conv_lhs => rw [dist_comm, dist_eq_norm, hb]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos hle, norm_planarTangentVec, mul_one]
  have hPQ_vec : P - Q = (-dist Q P) • planarTangentVec θ := by
    rw [hb, hdPQ, neg_neg]
  have hRQ_vec : R - Q = (-(dist Q P + dist R P)) • planarTangentVec θ := by
    calc R - Q = (P - Q) - (P - R) := by abel
      _ = (-dist Q P) • planarTangentVec θ - dist R P • planarTangentVec θ := by rw [hPQ_vec, hR]
      _ = (-(dist Q P + dist R P)) • planarTangentVec θ := by module
  have hdRQ : dist R Q = dist Q P + dist R P := by
    rw [dist_eq_norm, hRQ_vec, norm_smul, Real.norm_eq_abs,
      abs_of_nonpos (by linarith [dist_nonneg (x := Q) (y := P), hRP_pos]),
      norm_planarTangentVec, mul_one]; ring
  linarith

/-! ### Tangential Distance Stability and Two-Step Bound (Lemmas `lm:est1`, `lm:est2`) -/

private lemma posTangentAngle_outerLengthBilliard_eq {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ planarSupportBody γ.support γ.isPlanarSupportFun) :
    ∃ k : ℤ, γ.posTangentAngle (γ.outerLengthBilliard x) =
      γ.outTangentAngle x + k * (2 * Real.pi) := by
  obtain ⟨_, _, _, hy_out, _, hsupp_α'', _, hperp_α''⟩ := γ.outerLengthBilliard_ray_param hx
  obtain ⟨k, hk⟩ := γ.negTangentAngle_outerLengthBilliard_mod hx
  refine ⟨k, (γ.posTangentAngle_unique hy_out ?_ ?_ ?_).symm⟩
  · obtain ⟨hgt'', hlt''⟩ := (γ.outTangentAngle_spec hx).1
    rw [hk]; exact ⟨by linarith, by linarith⟩
  · rw [Function.Periodic.int_mul planarUnitVec_add_two_pi k _,
      γ.periodic_support.int_mul k _]; exact hsupp_α''
  · rw [γ.periodic_planarSupportCurve.int_mul k _,
      Function.Periodic.int_mul planarTangentVec_add_two_pi k _]; exact hperp_α''

/-- Lemma `lm:est1`: for any $x \notin \gamma.\mathrm{body}$ and $y = F(x)$, the tangential
distances from $x$ and $y$ to the shared tangency point $q = x'(x) = x(y)$ satisfy
$||xq| - |yq|| \le \frac{3}{2} D$. -/
theorem abs_dist_posTangentPt_sub_dist_billiard_le {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ planarSupportBody γ.support γ.isPlanarSupportFun) :
    |dist x (γ.posTangentPt x) -
      dist (γ.outerLengthBilliard x) (γ.posTangentPt x)| ≤ (3 / 2 : ℝ) * γ.diam := by
  set y := γ.outerLengthBilliard x; set α := γ.negTangentAngle x
  set α' := γ.posTangentAngle x; set α'' := γ.outTangentAngle x
  set p := γ.negTangentPt x; set q := γ.posTangentPt x
  set r := planarSupportCurve γ.support α''
  set C := γ.auxCircleCenter x; set R := γ.auxCircleRadius x
  set u := C + R • planarUnitVec α; set v := C + R • planarUnitVec α''
  have hR : 0 < R := γ.auxCircleRadius_pos hx
  obtain ⟨t, ht_pos, hy_eq, hy_out, _, _, _, _⟩ := γ.outerLengthBilliard_ray_param hx
  obtain ⟨_, hinner_u, hxu_eq, hup_eq⟩ := γ.auxCircle_negTangent_contact hx
  obtain ⟨_, hinner_v, hyv_eq, hvr_eq⟩ := γ.auxCircle_outTangent_contact hx
  change dist x u = dist x q at hxu_eq
  change dist u p = dist x q + dist x p at hup_eq
  change dist y v = dist y q at hyv_eq
  change dist v r = dist y q + dist y r at hvr_eq
  have hxp_vec : x - p = dist p x • planarTangentVec α := by
    rw [dist_comm]; exact (γ.sub_negTangentPt_eq hx).1
  have hxp_pos : 0 < dist p x := by rw [dist_comm]; exact (γ.sub_negTangentPt_eq hx).2
  have hxq_pos : 0 < dist x q := (γ.posTangentPt_sub_eq hx).2
  have hyq_pos : 0 < dist y q := by
    have hyq : y - q = t • planarTangentVec α' := by
      dsimp only [y, q, α']; rw [hy_eq, add_sub_cancel_left]
    rw [dist_comm]
    exact (ray_eq_dist_smul (norm_planarTangentVec α') ht_pos hyq).2 ▸ ht_pos
  have hyr_pos : 0 < dist y r := by
    have h1 := (γ.posTangentPt_sub_eq hy_out).2; rwa [γ.posTangentPt_outerLengthBilliard hx] at h1
  have hup_vec : u - p = dist p u • planarTangentVec α := by
    have hpx : dist p x = dist x p := dist_comm p x
    refine auxCircle_contact_ray (Q := u) ?_ hxp_vec
      (by linarith only [hup_eq, hxu_eq, hpx]) hxp_pos
    dsimp only [u, p]; rw [inner_sub_left, hinner_u, negTangentPt_def,
      inner_planarSupportCurve_planarUnitVec, sub_self]
  have hrv_vec : r - v = dist v r • planarTangentVec α'' := by
    have hry_vec : r - y = dist y r • planarTangentVec α'' := by
      have h1 := (γ.posTangentPt_sub_eq hy_out).1; rw [γ.posTangentPt_outerLengthBilliard hx] at h1
      obtain ⟨k, hk⟩ := γ.posTangentAngle_outerLengthBilliard_eq hx
      rwa [hk, Function.Periodic.int_mul planarTangentVec_add_two_pi k α''] at h1
    refine auxCircle_contact_ray_opp (Q := v) ?_ hry_vec
      (by linarith only [hvr_eq, hyv_eq]) hyr_pos
    dsimp only [v, r]
    rw [inner_sub_left, inner_planarSupportCurve_planarUnitVec, hinner_v, sub_self]
  have hpr_diam : dist p r ≤ γ.diam := by
    dsimp only [p, r]; rw [negTangentPt_def]; exact γ.dist_planarSupportCurve_le_diam _ _
  have huv_diff : |dist u p - dist v r| ≤ γ.diam := by
    obtain ⟨hgt', hlt'⟩ := (γ.posTangentAngle_spec hx).1
    obtain ⟨hgt'', hlt''⟩ := (γ.outTangentAngle_spec hx).1
    by_cases hpi : α'' - α = Real.pi
    · have hα''_eq : α'' = α + Real.pi := by linarith
      have hpr_exp : p - r =
          (dist v r - dist p u) • planarTangentVec α + (2 * R) • planarUnitVec α := by
        calc p - r = -(u - p) + (u - v) - (r - v) := by abel
          _ = (-dist p u) • planarTangentVec α +
                (R • planarUnitVec α - R • planarUnitVec α'') -
                dist v r • planarTangentVec α'' := by
              rw [hup_vec, hrv_vec]; dsimp only [u, v]; module
          _ = _ := by rw [hα''_eq, planarUnitVec_add_pi, planarTangentVec_add_pi]; module
      have hin : inner ℝ (p - r) (planarTangentVec α) = dist v r - dist p u := by
        rw [hpr_exp, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          inner_planarTangentVec_self, real_inner_comm (planarTangentVec α) (planarUnitVec α),
          inner_planarTangentVec_planarUnitVec, sub_self, Real.sin_zero]; ring
      rw [dist_comm u p]
      calc |dist p u - dist v r| = |inner ℝ (p - r) (planarTangentVec α)| := by
            rw [hin, abs_sub_comm]
        _ ≤ ‖p - r‖ * ‖planarTangentVec α‖ := abs_real_inner_le_norm _ _
        _ = dist p r := by rw [norm_planarTangentVec, mul_one, dist_eq_norm]
        _ ≤ γ.diam := hpr_diam
    · set δ := (α'' - α) / 2; set β := (α + α'') / 2
      have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
      have hδ_lt_pi : δ < Real.pi := by dsimp only [δ]; linarith
      have hcos_ne : Real.cos δ ≠ 0 := by
        rcases lt_or_gt_of_ne (fun h ↦ hpi (by dsimp only [δ] at h; linarith) : δ ≠ Real.pi / 2)
          with hlt | hgt
        · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩).ne'
        · exact (Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith [Real.pi_pos])).ne
      set z := C + (R / Real.cos δ) • planarUnitVec β
      have hzu : z - u = (R * Real.tan δ) • planarTangentVec α := by
        have hdiff : z - u = (R / Real.cos δ) • planarUnitVec β - R • planarUnitVec α := by
          dsimp only [z, u]; abel
        have hb := decom_basis α (z - u)
        have h1 : inner ℝ (z - u) (planarUnitVec α) = 0 := by
          rw [hdiff, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
            inner_planarUnitVec_planarUnitVec, inner_planarUnitVec_self,
            show β - α = δ by dsimp only [β, δ]; ring]
          field_simp [hcos_ne]; ring
        have h2 : inner ℝ (z - u) (planarTangentVec α) = R * Real.tan δ := by
          rw [hdiff, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
            real_inner_comm (planarTangentVec α) (planarUnitVec β),
            inner_planarTangentVec_planarUnitVec,
            real_inner_comm (planarTangentVec α) (planarUnitVec α),
            inner_planarTangentVec_planarUnitVec, sub_self, Real.sin_zero,
            show β - α = δ by dsimp only [β, δ]; ring, Real.tan_eq_sin_div_cos]; ring
        rwa [h1, h2, zero_smul, zero_add] at hb
      have hzv : z - v = (-(R * Real.tan δ)) • planarTangentVec α'' := by
        have hdiff : z - v = (R / Real.cos δ) • planarUnitVec β - R • planarUnitVec α'' := by
          dsimp only [z, v]; abel
        have hb := decom_basis α'' (z - v)
        have h1 : inner ℝ (z - v) (planarUnitVec α'') = 0 := by
          rw [hdiff, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
            inner_planarUnitVec_planarUnitVec, inner_planarUnitVec_self,
            show β - α'' = -δ by dsimp only [β, δ]; ring, Real.cos_neg]
          field_simp [hcos_ne]; ring
        have h2 : inner ℝ (z - v) (planarTangentVec α'') = -(R * Real.tan δ) := by
          rw [hdiff, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
            real_inner_comm (planarTangentVec α'') (planarUnitVec β),
            inner_planarTangentVec_planarUnitVec,
            real_inner_comm (planarTangentVec α'') (planarUnitVec α''),
            inner_planarTangentVec_planarUnitVec, sub_self, Real.sin_zero,
            show β - α'' = -δ by dsimp only [β, δ]; ring, Real.sin_neg, Real.tan_eq_sin_div_cos]
          ring
        rwa [h1, h2, zero_smul, zero_add] at hb
      rcases lt_or_gt_of_ne hpi with hlt_pi | hgt_pi
      · have htan_pos := Real.tan_pos_of_pos_of_lt_pi_div_two hδ_pos (by dsimp only [δ]; linarith)
        have hzp : dist z p = R * Real.tan δ + dist u p := by
          rw [dist_comm u p]
          have hv : z - p = (R * Real.tan δ + dist p u) • planarTangentVec α := by
            calc z - p = (z - u) + (u - p) := by abel
              _ = _ := by rw [hzu, hup_vec]; module
          rw [dist_eq_norm, hv]; exact norm_smul_unit (norm_planarTangentVec α) (by positivity)
        have hzr : dist z r = R * Real.tan δ + dist v r := by
          have hv : z - r = (-(R * Real.tan δ + dist v r)) • planarTangentVec α'' := by
            calc z - r = (z - v) - (r - v) := by abel
              _ = _ := by rw [hzv, hrv_vec]; module
          rw [dist_eq_norm, hv, norm_smul, Real.norm_eq_abs, abs_neg,
            abs_of_pos (by positivity), norm_planarTangentVec, mul_one]
        rw [show dist u p - dist v r = dist z p - dist z r by linarith]
        have htri_pr : |dist z p - dist z r| ≤ dist p r := by
          rw [dist_comm z p, dist_comm z r]; exact abs_dist_sub_le p r z
        exact htri_pr.trans hpr_diam
      · have hδ_gt : Real.pi / 2 < δ := by dsimp only [δ]; linarith
        have hcos_neg := Real.cos_neg_of_pi_div_two_lt_of_lt hδ_gt (by linarith [Real.pi_pos])
        have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hδ_pos hδ_lt_pi
        have htan_neg : Real.tan δ < 0 := by
          rw [Real.tan_eq_sin_div_cos]; exact div_neg_of_pos_of_neg hsin_pos hcos_neg
        set L := -(R * Real.tan δ)
        have hsin_2δ_neg : Real.sin (α'' - α) < 0 := by
          rw [show α'' - α = 2 * δ by dsimp only [δ]; ring, Real.sin_two_mul]
          exact mul_neg_of_pos_of_neg (mul_pos (by norm_num) hsin_pos) hcos_neg
        have hzp_vec : z - p = (dist p u - L) • planarTangentVec α := by
          calc z - p = (z - u) + (u - p) := by abel
            _ = _ := by rw [hzu, hup_vec]; dsimp only [L]; module
        have hzr_vec : z - r = (L - dist v r) • planarTangentVec α'' := by
          calc z - r = (z - v) - (r - v) := by abel
            _ = _ := by rw [hzv, hrv_vec]; dsimp only [L]; module
        have hvr_le : dist v r ≤ L := by
          have hle0 : inner ℝ (r - p) (planarUnitVec α) ≤ 0 := by
            rw [inner_sub_left]; have h1 := inner_planarSupportCurve_le γ.isPlanarSupportFun α'' α
            have h2 : inner ℝ p (planarUnitVec α) = γ.support α := by
              dsimp only [p]; rw [negTangentPt_def, inner_planarSupportCurve_planarUnitVec]
            dsimp only [r]; linarith
          have hrep : r - p =
              (dist p u - L) • planarTangentVec α - (L - dist v r) • planarTangentVec α'' := by
            calc r - p = (z - p) - (z - r) := by abel
              _ = _ := by rw [hzp_vec, hzr_vec]
          rw [hrep, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
            inner_planarTangentVec_planarUnitVec, sub_self, Real.sin_zero,
            inner_planarTangentVec_planarUnitVec,
            show α - α'' = -(α'' - α) by ring, Real.sin_neg] at hle0
          nlinarith
        have hup_le : dist p u ≤ L := by
          have hle0 : inner ℝ (p - r) (planarUnitVec α'') ≤ 0 := by
            rw [inner_sub_left]; have h1 := inner_planarSupportCurve_le γ.isPlanarSupportFun α α''
            have h2 : inner ℝ r (planarUnitVec α'') = γ.support α'' := by
              dsimp only [r]; rw [inner_planarSupportCurve_planarUnitVec]
            dsimp only [p]; rw [negTangentPt_def]; linarith
          have hrep : p - r =
              (L - dist v r) • planarTangentVec α'' - (dist p u - L) • planarTangentVec α := by
            calc p - r = (z - r) - (z - p) := by abel
              _ = _ := by rw [hzr_vec, hzp_vec]
          rw [hrep, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
            inner_planarTangentVec_planarUnitVec, sub_self, Real.sin_zero,
            inner_planarTangentVec_planarUnitVec] at hle0
          nlinarith
        have hzp : dist z p = L - dist p u := by
          rw [dist_eq_norm, hzp_vec, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith),
            norm_planarTangentVec, mul_one]; ring
        have hzr : dist z r = L - dist v r := by
          rw [dist_eq_norm, hzr_vec]; exact norm_smul_unit (norm_planarTangentVec α'') (by linarith)
        rw [dist_comm u p, show dist p u - dist v r = dist z r - dist z p by linarith]
        have htri_rp : |dist z r - dist z p| ≤ dist r p := by
          rw [dist_comm z r, dist_comm z p]; exact abs_dist_sub_le r p z
        exact htri_rp.trans (by rw [dist_comm r p]; exact hpr_diam)
  have h1 : |dist x q - dist x p| ≤ γ.diam := by
    have htri : |dist x q - dist x p| ≤ dist q p := by
      rw [dist_comm x q, dist_comm x p]; exact abs_dist_sub_le q p x
    refine htri.trans ?_
    dsimp only [p, q]; rw [negTangentPt_def, posTangentPt_def]
    exact γ.dist_planarSupportCurve_le_diam _ _
  have h2 : |dist y r - dist y q| ≤ γ.diam := by
    have htri : |dist y r - dist y q| ≤ dist r q := by
      rw [dist_comm y r, dist_comm y q]; exact abs_dist_sub_le r q y
    refine htri.trans ?_
    dsimp only [r, q]; rw [posTangentPt_def]; exact γ.dist_planarSupportCurve_le_diam _ _
  have hcomb : 2 * (dist x q - dist y q) =
      (dist u p - dist v r) + (dist x q - dist x p) + (dist y r - dist y q) := by
    linarith [hup_eq, hvr_eq]
  have habs2 : 2 * |dist x q - dist y q| ≤ 3 * γ.diam := by
    calc 2 * |dist x q - dist y q| = |2 * (dist x q - dist y q)| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ = |(dist u p - dist v r) + (dist x q - dist x p) + (dist y r - dist y q)| := by rw [hcomb]
      _ ≤ |(dist u p - dist v r) + (dist x q - dist x p)| + |dist y r - dist y q| := abs_add_le _ _
      _ ≤ |dist u p - dist v r| + |dist x q - dist x p| + |dist y r - dist y q| := by
          linarith [abs_add_le (dist u p - dist v r) (dist x q - dist x p)]
      _ ≤ 3 * γ.diam := by
          linarith [huv_diff, h1, h2, show γ.diam + γ.diam + γ.diam = 3 * γ.diam by ring]
  linarith

/-- Lemma `lm:est2`: for every point $x \notin \gamma.\mathrm{body}$, the second iterate of the
outer length billiard map satisfies $\mathrm{dist}(x, F^2(x)) \le 5 D$. -/
theorem dist_outerLengthBilliard_two_le {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ planarSupportBody γ.support γ.isPlanarSupportFun) :
    dist x (γ.outerLengthBilliard (γ.outerLengthBilliard x)) ≤ 5 * γ.diam := by
  set y := γ.outerLengthBilliard x; set z := γ.outerLengthBilliard y
  set p := γ.posTangentPt x; set q := γ.posTangentPt y
  set y' := (2 : ℝ) • p - y; set y'' := (2 : ℝ) • q - y
  obtain ⟨t₁, ht₁, hy_eq, hy_out, _, _, _, _⟩ := γ.outerLengthBilliard_ray_param hx
  obtain ⟨t₂, ht₂, hz_eq, _, _, _, _, _⟩ := γ.outerLengthBilliard_ray_param hy_out
  have hyp_vec : y - p = dist p y • planarTangentVec (γ.posTangentAngle x) :=
    (ray_eq_dist_smul (norm_planarTangentVec (γ.posTangentAngle x)) ht₁
      (by dsimp only [y, p]; rw [hy_eq, add_sub_cancel_left])).1
  have hzq_vec : z - q = dist q z • planarTangentVec (γ.posTangentAngle y) :=
    (ray_eq_dist_smul (norm_planarTangentVec (γ.posTangentAngle y)) ht₂
      (by dsimp only [z, q]; rw [hz_eq, add_sub_cancel_left])).1
  have hd1 : dist x y' ≤ (3 / 2 : ℝ) * γ.diam := by
    have h1 : x - y' = (dist y p - dist x p) • planarTangentVec (γ.posTangentAngle x) := by
      calc x - y' = (y - p) - (p - x) := by dsimp only [y']; module
        _ = (dist p y - dist x p) • planarTangentVec (γ.posTangentAngle x) := by
          dsimp only [y, p]; rw [hyp_vec, (γ.posTangentPt_sub_eq hx).1]; module
        _ = _ := by rw [dist_comm p y]
    rw [dist_eq_norm, h1, norm_smul, Real.norm_eq_abs, norm_planarTangentVec, mul_one, abs_sub_comm]
    exact γ.abs_dist_posTangentPt_sub_dist_billiard_le hx
  have hd2 : dist y'' z ≤ (3 / 2 : ℝ) * γ.diam := by
    have h1 : y'' - z = (dist y q - dist z q) • planarTangentVec (γ.posTangentAngle y) := by
      calc y'' - z = (q - y) - (z - q) := by dsimp only [y'']; module
        _ = (dist y q - dist q z) • planarTangentVec (γ.posTangentAngle y) := by
          dsimp only [z, q]; rw [(γ.posTangentPt_sub_eq hy_out).1, hzq_vec]; module
        _ = _ := by rw [dist_comm q z]
    rw [dist_eq_norm, h1, norm_smul, Real.norm_eq_abs, norm_planarTangentVec, mul_one]
    exact γ.abs_dist_posTangentPt_sub_dist_billiard_le hy_out
  have hd3 : dist y' y'' ≤ 2 * γ.diam := by
    have h1 : y' - y'' = (2 : ℝ) • (p - q) := by dsimp only [y', y'']; module
    rw [dist_eq_norm, h1, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      ← dist_eq_norm]
    have hpq : dist p q ≤ γ.diam := by
      dsimp only [p, q]; rw [posTangentPt_def, posTangentPt_def]
      exact γ.dist_planarSupportCurve_le_diam _ _
    linarith
  have htri : dist x z ≤ dist x y' + dist y' y'' + dist y'' z :=
    (dist_triangle_left _ _ _).trans (by rw [dist_comm x y']; linarith [dist_triangle y' y'' z])
  linarith

/-! ### Two-Step Focal Points and Focal-Segment Approximation (Lemmas `lm:pts`, `lm:zw`) -/

/-- Intersection point of the supporting lines of $\gamma$ with outward normal angles $\theta_1$
and $\theta_2$ (well-defined whenever $\sin(\theta_2 - \theta_1) \neq 0$). -/
noncomputable def supportLineInter (θ₁ θ₂ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planarSupportCurve γ.support θ₁ +
    ((γ.support θ₂ - inner ℝ (planarSupportCurve γ.support θ₁) (planarUnitVec θ₂)) /
      Real.sin (θ₂ - θ₁)) • planarTangentVec θ₁

/-- Definitional unfolding of `SupportOval.supportLineInter`. -/
theorem supportLineInter_def (θ₁ θ₂ : ℝ) :
    γ.supportLineInter θ₁ θ₂ =
      planarSupportCurve γ.support θ₁ +
        ((γ.support θ₂ - inner ℝ (planarSupportCurve γ.support θ₁) (planarUnitVec θ₂)) /
          Real.sin (θ₂ - θ₁)) • planarTangentVec θ₁ := (rfl)

private lemma inner_supportLineInter_first (θ₁ θ₂ : ℝ) :
    inner ℝ (γ.supportLineInter θ₁ θ₂) (planarUnitVec θ₁) = γ.support θ₁ := by
  rw [supportLineInter_def, inner_add_left, real_inner_smul_left,
    inner_planarSupportCurve_planarUnitVec, inner_planarTangentVec_planarUnitVec_self,
    mul_zero, add_zero]

private lemma inner_supportLineInter_second {θ₁ θ₂ : ℝ} (hsin : Real.sin (θ₂ - θ₁) ≠ 0) :
    inner ℝ (γ.supportLineInter θ₁ θ₂) (planarUnitVec θ₂) = γ.support θ₂ := by
  rw [supportLineInter_def, inner_add_left, real_inner_smul_left,
    inner_planarTangentVec_planarUnitVec, div_mul_cancel₀ _ hsin]; ring

/-- The two-step focal point $b(x)$: the intersection of the incoming tangent line $x\,x(x)$ and
the outgoing tangent line $F(x)\,x'(F(x))$. -/
noncomputable def focusB (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  γ.supportLineInter (γ.negTangentAngle x) (γ.posTangentAngle (γ.outerLengthBilliard x))

/-- Definitional unfolding of `SupportOval.focusB`. -/
theorem focusB_def (x : EuclideanSpace ℝ (Fin 2)) :
    γ.focusB x =
      γ.supportLineInter (γ.negTangentAngle x)
        (γ.posTangentAngle (γ.outerLengthBilliard x)) := (rfl)

/-- The two-step focal point $c(x) = b(F(x))$: the intersection of the tangent line $F(x)\,x(F(x))$
and the outgoing tangent line $F^2(x)\,x'(F^2(x))$. -/
noncomputable def focusC (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  γ.focusB (γ.outerLengthBilliard x)

/-- Definitional unfolding of `SupportOval.focusC`. -/
theorem focusC_def (x : EuclideanSpace ℝ (Fin 2)) :
    γ.focusC x = γ.focusB (γ.outerLengthBilliard x) := (rfl)

/-- Lower bound $\|x\| \ge \|F(x)\| / 2$ whenever $\|F(x)\| \ge 7 D$ (`Fourth_v3.tex` eq.
`(eq:xy)`). -/
theorem norm_preimage_ge_half_norm {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ planarSupportBody γ.support γ.isPlanarSupportFun)
    (hy : 7 * γ.diam ≤ ‖γ.outerLengthBilliard x‖) :
    ‖γ.outerLengthBilliard x‖ / 2 ≤ ‖x‖ := by
  set y := γ.outerLengthBilliard x; set d := γ.posTangentPt x
  have hd_norm : ‖d‖ ≤ γ.diam := by
    dsimp only [d]; rw [posTangentPt_def]
    exact γ.mem_body_norm_le_diam (γ.planarSupportCurve_mem_body _)
  have h1 : ‖y‖ - ‖d‖ ≤ dist y d := by rw [dist_eq_norm]; exact norm_sub_norm_le y d
  have h2 : dist y d - dist x d ≤ (3 / 2 : ℝ) * γ.diam :=
    (abs_le.mp (by rw [abs_sub_comm]; exact γ.abs_dist_posTangentPt_sub_dist_billiard_le hx)).2
  have h3 : dist x d ≤ ‖x‖ + ‖d‖ := by rw [dist_eq_norm]; exact norm_sub_le x d
  have hD := γ.diam_pos
  linarith [hD, hd_norm, h1, h2, h3, hy]

private lemma not_mem_body_of_deriv_supportGap_pos {P : EuclideanSpace ℝ (Fin 2)} {β : ℝ}
    (hgap0 : γ.supportGap P β = 0) (hderiv : 0 < deriv (γ.supportGap P) β) :
    P ∉ planarSupportBody γ.support γ.isPlanarSupportFun := by
  intro hmem
  have hlim := (γ.hasDerivAt_supportGap P β).tendsto_slope_zero
  rw [hgap0] at hlim
  have hev := hlim.eventually_const_lt (by rwa [← γ.deriv_supportGap P β])
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  have hsl := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
    (Set.mem_compl_singleton_iff.mpr (by linarith : δ / 2 ≠ 0))
  rw [smul_eq_mul, sub_zero, ← div_eq_inv_mul] at hsl
  have hgap_pos : 0 < γ.supportGap P (β + δ / 2) := (div_pos_iff_of_pos_right (by linarith)).mp hsl
  have hle0 : γ.supportGap P (β + δ / 2) ≤ 0 := by
    rw [supportGap_def, sub_nonpos]; exact (mem_planarSupportBody.mp hmem) _
  linarith

private lemma eq_of_on_two_supportLines {P Q : EuclideanSpace ℝ (Fin 2)} {θ₁ θ₂ : ℝ}
    (hsin : Real.sin (θ₂ - θ₁) ≠ 0)
    (h1 : inner ℝ (P - Q) (planarUnitVec θ₁) = 0)
    (h2 : inner ℝ (P - Q) (planarUnitVec θ₂) = 0) : P = Q := by
  have hb := decom_basis θ₁ (P - Q)
  have hd := decom_basis θ₁ (planarUnitVec θ₂)
  rw [hd, inner_add_right, inner_smul_right, inner_smul_right, h1,
    real_inner_comm (planarTangentVec θ₁) (planarUnitVec θ₂),
    inner_planarTangentVec_planarUnitVec, mul_zero, zero_add] at h2
  have hperp : inner ℝ (P - Q) (planarTangentVec θ₁) = 0 :=
    (mul_eq_zero.mp h2).resolve_left hsin
  rwa [h1, hperp, zero_smul, zero_smul, add_zero, sub_eq_zero] at hb

private lemma focusB_properties {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ planarSupportBody γ.support γ.isPlanarSupportFun)
    (hang : γ.tangentAngle x + γ.tangentAngle (γ.outerLengthBilliard x) < Real.pi / 2) :
    let y := γ.outerLengthBilliard x
    let b := γ.focusB x
    b ∉ planarSupportBody γ.support γ.isPlanarSupportFun ∧
    γ.negTangentPt b = γ.posTangentPt y ∧
    γ.posTangentPt b = γ.negTangentPt x ∧
    γ.tangentAngle b = Real.pi - (γ.tangentAngle x + γ.tangentAngle y) ∧
    dist (γ.posTangentPt y) b ≤
      γ.maxRadiusOfCurvature * (γ.tangentAngle x + γ.tangentAngle y) ∧
    dist (γ.negTangentPt x) b ≤
      γ.maxRadiusOfCurvature * (γ.tangentAngle x + γ.tangentAngle y) ∧
    Real.sin (γ.posTangentAngle y - γ.negTangentAngle x) ≠ 0 := by
  intro y b
  obtain ⟨_, _, _, hy_out, _, _, _, _⟩ := γ.outerLengthBilliard_ray_param hx
  set α₁ := γ.negTangentAngle x; set α₂ := γ.posTangentAngle x; set α₃ := γ.posTangentAngle y
  have hφx_pos := (γ.tangentAngle_mem_Ioo hx).1
  have hφy_pos := (γ.tangentAngle_mem_Ioo hy_out).1
  obtain ⟨k, hk⟩ := γ.negTangentAngle_outerLengthBilliard_mod hx
  have hα₂_α₁ : α₂ - α₁ = Real.pi - γ.tangentAngle x := by
    dsimp only [α₁, α₂]; rw [tangentAngle_def]; ring
  have hα₃_α₂ : α₃ - (α₂ + k * (2 * Real.pi)) = Real.pi - γ.tangentAngle y := by
    have h1 := γ.tangentAngle_def y; dsimp only [α₃]; rw [hk] at h1; linarith
  set θ₃ := α₃ - k * (2 * Real.pi)
  have hθ₃_α₁ : θ₃ - α₁ = 2 * Real.pi - (γ.tangentAngle x + γ.tangentAngle y) := by
    dsimp only [θ₃]; linarith
  have hsin_neg : Real.sin (α₃ - α₁) < 0 := by
    have hper : Real.sin (α₃ - α₁) = Real.sin (θ₃ - α₁) := by
      rw [show α₃ - α₁ = (θ₃ - α₁) + k * (2 * Real.pi) by dsimp only [θ₃]; ring]
      exact Function.Periodic.int_mul Real.sin_add_two_pi k (θ₃ - α₁)
    rw [hper, hθ₃_α₁, show 2 * Real.pi - (γ.tangentAngle x + γ.tangentAngle y) =
      -(γ.tangentAngle x + γ.tangentAngle y) + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_neg]
    exact neg_lt_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos]))
  have hb_supp₁ : inner ℝ b (planarUnitVec α₁) = γ.support α₁ := by
    dsimp only [b, α₁, α₃]; exact γ.inner_supportLineInter_first _ _
  have hb_supp₃ : inner ℝ b (planarUnitVec α₃) = γ.support α₃ := by
    dsimp only [b, α₁, α₃]; exact γ.inner_supportLineInter_second hsin_neg.ne
  set β₁ := θ₃ - 2 * Real.pi
  have hgap_β₁ : γ.supportGap b β₁ = 0 := by
    have h1 : β₁ = α₃ + ↑(-(k + 1)) * (2 * Real.pi) := by dsimp only [β₁, θ₃]; push_cast; ring
    rw [supportGap_def, h1, Function.Periodic.int_mul planarUnitVec_add_two_pi (-(k + 1)) α₃,
      γ.periodic_support.int_mul (-(k + 1)) α₃, hb_supp₃, sub_self]
  have hgap_α₁ : γ.supportGap b α₁ = 0 := by rw [supportGap_def, hb_supp₁, sub_self]
  have hb_out := γ.not_mem_body_of_deriv_supportGap_pos hgap_β₁
    (γ.sturm_comparison_deriv_pos b (by dsimp only [β₁]; linarith)
      (by dsimp only [β₁]; linarith) hgap_β₁ hgap_α₁)
  obtain ⟨m, hm⟩ := exists_shift_mem_Ico_two_pi 0 β₁
  set β₁' := β₁ - m * (2 * Real.pi)
  have hneg_b : γ.negTangentAngle b = β₁' := by
    refine (γ.negTangentAngle_unique hb_out ⟨hm.1, by linarith [hm.2]⟩ ?_ ?_).symm
    · have h1 : β₁' = α₃ + ↑(-(k + 1 + m)) * (2 * Real.pi) := by
        dsimp only [β₁', β₁, θ₃]; push_cast; ring
      rw [h1, Function.Periodic.int_mul planarUnitVec_add_two_pi (-(k + 1 + m)) α₃,
        γ.periodic_support.int_mul (-(k + 1 + m)) α₃]; exact hb_supp₃
    · rw [← γ.deriv_supportGap b β₁']
      calc 0 < deriv (γ.supportGap b) β₁ :=
            γ.sturm_comparison_deriv_pos b (by dsimp only [β₁]; linarith)
              (by dsimp only [β₁]; linarith) hgap_β₁ hgap_α₁
        _ = deriv (γ.supportGap b) (β₁ + ↑(-m) * (2 * Real.pi)) :=
            ((γ.periodic_deriv_supportGap b).int_mul (-m) β₁).symm
        _ = deriv (γ.supportGap b) β₁' := by
            congr 1; dsimp only [β₁']; push_cast; ring
  have hpos_b : γ.posTangentAngle b = α₁ - m * (2 * Real.pi) := by
    refine (γ.posTangentAngle_unique hb_out ?_ ?_ ?_).symm
    · rw [hneg_b]; dsimp only [β₁', β₁]; exact ⟨by linarith, by linarith⟩
    · have h1 : α₁ - m * (2 * Real.pi) = α₁ + ↑(-m) * (2 * Real.pi) := by push_cast; ring
      rw [h1, Function.Periodic.int_mul planarUnitVec_add_two_pi (-m) α₁,
        γ.periodic_support.int_mul (-m) α₁]; exact hb_supp₁
    · rw [← γ.deriv_supportGap b]
      have hper_d : deriv (γ.supportGap b) (α₁ - m * (2 * Real.pi)) =
          deriv (γ.supportGap b) α₁ := by
        rw [show α₁ - m * (2 * Real.pi) = α₁ + ↑(-m) * (2 * Real.pi) by push_cast; ring]
        exact (γ.periodic_deriv_supportGap b).int_mul (-m) α₁
      rw [hper_d]
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with h0 | hpos
      · have hzero : b - planarSupportCurve γ.support α₁ = 0 := by
          have hb_dec := decom_basis α₁ (b - planarSupportCurve γ.support α₁)
          have h1 : inner ℝ (b - planarSupportCurve γ.support α₁) (planarUnitVec α₁) = 0 := by
            rw [inner_sub_left, hb_supp₁, inner_planarSupportCurve_planarUnitVec, sub_self]
          rw [← γ.deriv_supportGap b α₁] at hb_dec
          rw [h1, ← h0, zero_smul, zero_smul, add_zero] at hb_dec; exact hb_dec
        have hbeq : b = planarSupportCurve γ.support α₁ := sub_eq_zero.mp hzero
        exact hb_out (hbeq ▸ γ.planarSupportCurve_mem_body α₁)
      · obtain ⟨m', hm'⟩ := exists_shift_mem_Ico_two_pi 0 α₁
        have heq_neg := γ.negTangentAngle_unique (α := α₁ - m' * (2 * Real.pi)) hb_out
          ⟨hm'.1, by linarith [hm'.2]⟩
          (by
            have h1 : α₁ - m' * (2 * Real.pi) = α₁ + ↑(-m') * (2 * Real.pi) := by push_cast; ring
            rw [h1, Function.Periodic.int_mul planarUnitVec_add_two_pi (-m') α₁,
              γ.periodic_support.int_mul (-m') α₁]; exact hb_supp₁)
          (by
            rw [← γ.deriv_supportGap b,
              show α₁ - m' * (2 * Real.pi) = α₁ + ↑(-m') * (2 * Real.pi) by push_cast; ring,
              (γ.periodic_deriv_supportGap b).int_mul (-m') α₁]; exact hpos)
        rw [hneg_b] at heq_neg
        have hdiff_int : (↑(m' - m) : ℝ) * (2 * Real.pi) =
            γ.tangentAngle x + γ.tangentAngle y := by
          dsimp only [β₁', β₁] at heq_neg; push_cast; linarith
        rcases le_or_gt (m' - m) 0 with hle0 | hgt0
        · have : (↑(m' - m) : ℝ) ≤ 0 := Int.cast_nonpos.mpr hle0
          nlinarith [Real.pi_pos]
        · have : (1 : ℝ) ≤ (↑(m' - m) : ℝ) := by exact_mod_cast hgt0
          nlinarith [Real.pi_pos]
  have hnegPt_b : γ.negTangentPt b = γ.posTangentPt y := by
    rw [negTangentPt_def, hneg_b, posTangentPt_def]
    have h1 : γ.posTangentAngle y = β₁' + ↑(k + 1 + m) * (2 * Real.pi) := by
      dsimp only [β₁', β₁, θ₃, α₃]; push_cast; ring
    rw [h1]; exact (γ.periodic_planarSupportCurve.int_mul (k + 1 + m) β₁').symm
  have hposPt_b : γ.posTangentPt b = γ.negTangentPt x := by
    rw [posTangentPt_def, hpos_b, negTangentPt_def]
    have h1 : γ.negTangentAngle x = (α₁ - m * (2 * Real.pi)) + ↑m * (2 * Real.pi) := by
      dsimp only [α₁]; ring
    conv_rhs => rw [h1]
    exact (γ.periodic_planarSupportCurve.int_mul m (α₁ - m * (2 * Real.pi))).symm
  have hang_b : γ.tangentAngle b = Real.pi - (γ.tangentAngle x + γ.tangentAngle y) := by
    rw [tangentAngle_def, hneg_b, hpos_b]; dsimp only [β₁', β₁]; linarith
  have hdist_ab : dist (γ.posTangentPt y) b ≤
      γ.maxRadiusOfCurvature * (γ.tangentAngle x + γ.tangentAngle y) := by
    rw [← hnegPt_b]
    have h1 := γ.dist_negTangentPt_le_maxRadiusOfCurvature_mul_pi_sub_angle hb_out (by linarith)
    rw [hang_b] at h1; convert h1 using 2; ring
  have hdist_pb : dist (γ.negTangentPt x) b ≤
      γ.maxRadiusOfCurvature * (γ.tangentAngle x + γ.tangentAngle y) := by
    rw [← hposPt_b]
    have h1 := γ.dist_posTangentPt_le_maxRadiusOfCurvature_mul_pi_sub_angle hb_out (by linarith)
    rw [hang_b] at h1; convert h1 using 2; ring
  exact ⟨hb_out, hnegPt_b, hposPt_b, hang_b, hdist_ab, hdist_pb, hsin_neg.ne⟩

private lemma tangentAngle_bounds_of_seven_diam {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ planarSupportBody γ.support γ.isPlanarSupportFun)
    (hy : 7 * γ.diam ≤ ‖γ.outerLengthBilliard x‖) :
    let y := γ.outerLengthBilliard x
    let z := γ.outerLengthBilliard y
    γ.tangentAngle x + γ.tangentAngle y < Real.pi / 2 ∧
    γ.tangentAngle y + γ.tangentAngle z < Real.pi / 2 ∧
    γ.tangentAngle x ≤ 8 * γ.diam * ‖y‖⁻¹ ∧
    γ.tangentAngle y ≤ 4 * γ.diam * ‖y‖⁻¹ ∧
    γ.tangentAngle z ≤ 8 * γ.diam * ‖y‖⁻¹ := by
  intro y z
  have hD := γ.diam_pos; have hyn : 0 < ‖y‖ := by linarith
  obtain ⟨_, _, _, hy_out, _, _, _, _⟩ := γ.outerLengthBilliard_ray_param hx
  have hx_ge : ‖y‖ / 2 ≤ ‖x‖ := γ.norm_preimage_ge_half_norm hx hy
  have hz_ge : ‖y‖ / 2 ≤ ‖z‖ := by
    set a := γ.posTangentPt y
    have ha_norm : ‖a‖ ≤ γ.diam := by
      dsimp only [a]; rw [posTangentPt_def]
      exact γ.mem_body_norm_le_diam (γ.planarSupportCurve_mem_body _)
    have h1 : ‖y‖ - ‖a‖ ≤ dist y a := by rw [dist_eq_norm]; exact norm_sub_norm_le y a
    have h2 : dist y a - dist z a ≤ (3 / 2 : ℝ) * γ.diam :=
      (abs_le.mp (γ.abs_dist_posTangentPt_sub_dist_billiard_le hy_out)).2
    have h3 : dist z a ≤ ‖z‖ + ‖a‖ := by rw [dist_eq_norm]; exact norm_sub_le z a
    dsimp only [y, z] at hy h1 h2 h3 ⊢; linarith
  have hang_y : γ.tangentAngle y ≤ 4 * γ.diam * ‖y‖⁻¹ := by
    simpa [div_eq_mul_inv] using γ.tangentAngle_le_four_diam_div_norm (by linarith)
  have hang_x : γ.tangentAngle x ≤ 8 * γ.diam * ‖y‖⁻¹ := by
    calc γ.tangentAngle x ≤ 4 * γ.diam / ‖x‖ := γ.tangentAngle_le_four_diam_div_norm (by linarith)
      _ ≤ 4 * γ.diam / (‖y‖ / 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hx_ge
      _ = 8 * γ.diam * ‖y‖⁻¹ := by field_simp [hyn.ne']; ring
  have hang_z : γ.tangentAngle z ≤ 8 * γ.diam * ‖y‖⁻¹ := by
    calc γ.tangentAngle z ≤ 4 * γ.diam / ‖z‖ := γ.tangentAngle_le_four_diam_div_norm (by linarith)
      _ ≤ 4 * γ.diam / (‖y‖ / 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hz_ge
      _ = 8 * γ.diam * ‖y‖⁻¹ := by field_simp [hyn.ne']; ring
  have hpi_y : γ.tangentAngle y ≤ Real.pi * γ.diam * ‖y‖⁻¹ := by
    simpa [div_eq_mul_inv] using γ.tangentAngle_le_pi_diam_div_norm (by linarith)
  have hpi_x : γ.tangentAngle x ≤ 2 * Real.pi * γ.diam * ‖y‖⁻¹ := by
    calc γ.tangentAngle x ≤ Real.pi * γ.diam / ‖x‖ :=
          γ.tangentAngle_le_pi_diam_div_norm (by linarith)
      _ ≤ Real.pi * γ.diam / (‖y‖ / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hx_ge
      _ = 2 * Real.pi * γ.diam * ‖y‖⁻¹ := by field_simp [hyn.ne']
  have hpi_z : γ.tangentAngle z ≤ 2 * Real.pi * γ.diam * ‖y‖⁻¹ := by
    calc γ.tangentAngle z ≤ Real.pi * γ.diam / ‖z‖ :=
          γ.tangentAngle_le_pi_diam_div_norm (by linarith)
      _ ≤ Real.pi * γ.diam / (‖y‖ / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hz_ge
      _ = 2 * Real.pi * γ.diam * ‖y‖⁻¹ := by field_simp [hyn.ne']
  have h3pi_lt : 3 * Real.pi * γ.diam * ‖y‖⁻¹ < Real.pi / 2 := by
    have h1 : 3 * Real.pi * γ.diam * ‖y‖⁻¹ ≤ 3 * Real.pi / 7 := by
      rw [show 3 * Real.pi * γ.diam * ‖y‖⁻¹ = (3 * Real.pi * γ.diam) / ‖y‖ by ring,
        div_le_div_iff₀ hyn (by norm_num)]
      nlinarith [Real.pi_pos]
    linarith [Real.pi_pos]
  exact ⟨by linarith, by linarith, hang_x, hang_y, hang_z⟩

/-- Lemma `lm:pts`: when $\|y\| \ge 7 D$ for $y = F(x)$, the two-step focal pairs $(a, b)$ and
$(c, d)$ satisfy $|ab| \le 12 C_3 D \varepsilon$ and $|cd| \le 12 C_3 D \varepsilon$ with
$\varepsilon = \|y\|^{-1}$ and $C_3 = \max \rho$. -/
theorem dist_focus_le {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ planarSupportBody γ.support γ.isPlanarSupportFun)
    (hy : 7 * γ.diam ≤ ‖γ.outerLengthBilliard x‖) :
    dist (γ.posTangentPt (γ.outerLengthBilliard x)) (γ.focusB x) ≤
      12 * γ.maxRadiusOfCurvature * γ.diam * ‖γ.outerLengthBilliard x‖⁻¹ ∧
    dist (γ.focusC x) (γ.posTangentPt x) ≤
      12 * γ.maxRadiusOfCurvature * γ.diam * ‖γ.outerLengthBilliard x‖⁻¹ := by
  set y := γ.outerLengthBilliard x
  obtain ⟨_, _, _, hy_out, _, _, _, _⟩ := γ.outerLengthBilliard_ray_param hx
  obtain ⟨hxy, hyz, hang_x, hang_y, hang_z⟩ := γ.tangentAngle_bounds_of_seven_diam hx hy
  have hab := (γ.focusB_properties hx hxy).2.2.2.2.1
  have hcd := (γ.focusB_properties hy_out hyz).2.2.2.2.2.1
  dsimp only [y] at hab hcd ⊢
  rw [γ.negTangentPt_outerLengthBilliard hx, ← focusC_def,
    dist_comm (γ.posTangentPt x) (γ.focusC x)] at hcd
  have hC3 : 0 ≤ γ.maxRadiusOfCurvature := γ.maxRadiusOfCurvature_pos.le
  refine ⟨hab.trans ?_, hcd.trans ?_⟩
  · calc γ.maxRadiusOfCurvature * (γ.tangentAngle x + γ.tangentAngle (γ.outerLengthBilliard x))
        ≤ γ.maxRadiusOfCurvature * (8 * γ.diam * ‖γ.outerLengthBilliard x‖⁻¹ +
            4 * γ.diam * ‖γ.outerLengthBilliard x‖⁻¹) :=
          mul_le_mul_of_nonneg_left (by linarith) hC3
      _ = 12 * γ.maxRadiusOfCurvature * γ.diam * ‖γ.outerLengthBilliard x‖⁻¹ := by ring
  · calc γ.maxRadiusOfCurvature * (γ.tangentAngle (γ.outerLengthBilliard x) +
          γ.tangentAngle (γ.outerLengthBilliard (γ.outerLengthBilliard x)))
        ≤ γ.maxRadiusOfCurvature * (4 * γ.diam * ‖γ.outerLengthBilliard x‖⁻¹ +
            8 * γ.diam * ‖γ.outerLengthBilliard x‖⁻¹) :=
          mul_le_mul_of_nonneg_left (by linarith) hC3
      _ = 12 * γ.maxRadiusOfCurvature * γ.diam * ‖γ.outerLengthBilliard x‖⁻¹ := by ring

private lemma focal_sum_eq_of_focusB {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ planarSupportBody γ.support γ.isPlanarSupportFun)
    (hang : γ.tangentAngle x + γ.tangentAngle (γ.outerLengthBilliard x) < Real.pi / 2) :
    dist x (γ.focusB x) + dist x (γ.posTangentPt x) =
      dist (γ.outerLengthBilliard x) (γ.focusB x) +
        dist (γ.outerLengthBilliard x) (γ.posTangentPt x) ∧
    γ.focusB x - γ.posTangentPt (γ.outerLengthBilliard x) =
      dist (γ.focusB x) (γ.posTangentPt (γ.outerLengthBilliard x)) •
        planarTangentVec (γ.posTangentAngle (γ.outerLengthBilliard x)) ∧
    0 < dist (γ.focusB x) (γ.posTangentPt (γ.outerLengthBilliard x)) := by
  obtain ⟨y, hy⟩ : ∃ y, y = γ.outerLengthBilliard x := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = γ.focusB x := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = γ.negTangentPt x := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = γ.posTangentPt x := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = γ.posTangentPt y := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = γ.auxCircleCenter x := ⟨_, rfl⟩
  obtain ⟨R, hRdef⟩ : ∃ R, R = γ.auxCircleRadius x := ⟨_, rfl⟩
  rw [← hy, ← hb, ← hd, ← ha]
  obtain ⟨hb_out, hneg_b, hpos_b, _, _, _, hsin_ne⟩ := γ.focusB_properties hx hang
  rw [← hy] at hneg_b hsin_ne
  rw [← hb] at hb_out hneg_b hpos_b
  rw [← ha] at hneg_b
  rw [← hp] at hpos_b
  obtain ⟨_, _, _, hy_out, _, hsupp_α'', _, hperp_α''⟩ := γ.outerLengthBilliard_ray_param hx
  rw [← hy] at hy_out hsupp_α'' hperp_α''
  set α := γ.negTangentAngle x; set α'' := γ.outTangentAngle x
  obtain ⟨u, hu⟩ : ∃ u, u = C + R • planarUnitVec α := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = C + R • planarUnitVec α'' := ⟨_, rfl⟩
  have hR : 0 < R := hRdef ▸ γ.auxCircleRadius_pos hx
  obtain ⟨_, hinner_u, hxu_eq, hup_eq⟩ := γ.auxCircle_negTangent_contact hx
  obtain ⟨_, hinner_v, hyv_eq, hvr_eq⟩ := γ.auxCircle_outTangent_contact hx
  rw [← hC, ← hRdef, ← hu] at hinner_u
  rw [← hC, ← hRdef, ← hu, ← hd] at hxu_eq hup_eq
  rw [← hp] at hup_eq
  rw [← hC, ← hRdef, ← hv] at hinner_v hyv_eq hvr_eq
  rw [← hy, ← hd] at hyv_eq hvr_eq
  obtain ⟨k, hk⟩ := γ.posTangentAngle_outerLengthBilliard_eq hx
  rw [← hy] at hk
  have ha_eq_r : a = planarSupportCurve γ.support α'' := by
    rw [ha, hy, γ.posTangentPt_outerLengthBilliard hx]
  have hb_supp₁ : inner ℝ b (planarUnitVec α) = γ.support α := by
    rw [hb]; exact γ.inner_supportLineInter_first α (γ.posTangentAngle (γ.outerLengthBilliard x))
  have hb_supp₃ : inner ℝ b (planarUnitVec α'') = γ.support α'' := by
    have h1 : inner ℝ b (planarUnitVec (γ.posTangentAngle y)) =
        γ.support (γ.posTangentAngle y) := by
      rw [hb, focusB_def, ← hy]; exact γ.inner_supportLineInter_second hsin_ne
    rw [hk, Function.Periodic.int_mul planarUnitVec_add_two_pi k α'',
      γ.periodic_support.int_mul k α''] at h1; exact h1
  have hbu_eq_bv : dist b u = dist b v := by
    have hbu_sq : dist b u ^ 2 = dist b C ^ 2 - R ^ 2 := by
      have hcu : u - C = R • planarUnitVec α := by rw [hu]; abel
      have hdir : inner ℝ (b - u) (planarUnitVec α) = 0 := by
        rw [inner_sub_left, hinner_u, hb_supp₁, sub_self]
      have horth : inner ℝ (b - u) (u - C) = 0 := by rw [hcu, inner_smul_right, hdir, mul_zero]
      rw [dist_eq_norm, dist_eq_norm, show b - C = (b - u) + (u - C) by abel,
        norm_add_sq_real, horth, hcu, norm_smul_unit (norm_planarUnitVec α) hR.le]; ring
    have hbv_sq : dist b v ^ 2 = dist b C ^ 2 - R ^ 2 := by
      have hcv : v - C = R • planarUnitVec α'' := by rw [hv]; abel
      have hdir : inner ℝ (b - v) (planarUnitVec α'') = 0 := by
        rw [inner_sub_left, hinner_v, hb_supp₃, sub_self]
      have horth : inner ℝ (b - v) (v - C) = 0 := by rw [hcv, inner_smul_right, hdir, mul_zero]
      rw [dist_eq_norm, dist_eq_norm, show b - C = (b - v) + (v - C) by abel,
        norm_add_sq_real, horth, hcv, norm_smul_unit (norm_planarUnitVec α'') hR.le]; ring
    nlinarith only [hbu_sq, hbv_sq, dist_nonneg (x := b) (y := u), dist_nonneg (x := b) (y := v)]
  have hsin_2_neg : Real.sin (α'' - α) < 0 := by
    obtain ⟨m, hm⟩ := γ.negTangentAngle_outerLengthBilliard_mod hx; rw [← hy] at hm
    have h3 : α'' - α =
        -(γ.tangentAngle x + γ.tangentAngle y) + (m - k + 1) * (2 * Real.pi) := by
      have h5 := γ.tangentAngle_def y; rw [hk, hm] at h5
      have h7 := γ.tangentAngle_def x; dsimp only [α, α''] at h5 h7 ⊢; linarith
    rw [h3, ← Int.cast_sub, ← Int.cast_one, ← Int.cast_add,
      Function.Periodic.int_mul Real.sin_add_two_pi (m - k + 1), Real.sin_neg]
    rw [← hy] at hang
    exact neg_lt_zero.mpr (Real.sin_pos_of_pos_of_lt_pi
      (add_pos (γ.tangentAngle_mem_Ioo hx).1 (γ.tangentAngle_mem_Ioo hy_out).1)
      (by linarith [Real.pi_pos]))
  have hpb_vec : p - b = dist b p • planarTangentVec α := by
    have hdir0 : inner ℝ (p - b) (planarUnitVec α) = 0 := by
      rw [inner_sub_left, hb_supp₁, hp, negTangentPt_def,
        inner_planarSupportCurve_planarUnitVec, sub_self]
    refine ray_contact_vec hdir0 ?_
    have hsin_lt0 : Real.sin (γ.posTangentAngle y - α) < 0 := by
      rw [hk, show α'' + k * (2 * Real.pi) - α = (α'' - α) + k * (2 * Real.pi) by ring,
        Function.Periodic.int_mul Real.sin_add_two_pi k (α'' - α)]; exact hsin_2_neg
    have hnum_nonneg : 0 ≤ γ.support (γ.posTangentAngle y) -
        inner ℝ (planarSupportCurve γ.support α) (planarUnitVec (γ.posTangentAngle y)) := by
      linarith [inner_planarSupportCurve_le γ.isPlanarSupportFun α (γ.posTangentAngle y)]
    have hb_exp : b - p = ((γ.support (γ.posTangentAngle y) -
        inner ℝ (planarSupportCurve γ.support α) (planarUnitVec (γ.posTangentAngle y))) /
        Real.sin (γ.posTangentAngle y - α)) • planarTangentVec α := by
      rw [hb, focusB_def, supportLineInter_def, ← hy, hp, negTangentPt_def]; abel
    have hbp_neg : inner ℝ (b - p) (planarTangentVec α) ≤ 0 := by
      rw [hb_exp, inner_smul_left, inner_planarTangentVec_self, mul_one]
      exact div_nonpos_of_nonneg_of_nonpos hnum_nonneg hsin_lt0.le
    have hpos_d := (γ.posTangentPt_sub_eq hb_out).2; rw [hpos_b] at hpos_d
    rw [show p - b = -(b - p) by abel, inner_neg_left]
    by_contra hle; push Not at hle
    have hzero : inner ℝ (p - b) (planarTangentVec α) = 0 := by
      rw [show p - b = -(b - p) by abel, inner_neg_left]; linarith
    have hpb0 : p - b = 0 := by
      have hbd := decom_basis α (p - b); rwa [hdir0, hzero, zero_smul, zero_smul, add_zero] at hbd
    rw [sub_eq_zero] at hpb0; rw [hpb0, dist_self] at hpos_d; exact lt_irrefl 0 hpos_d
  have hay_vec : a - y = dist y a • planarTangentVec α'' := by
    have h1 := (γ.posTangentPt_sub_eq hy_out).1
    rw [← ha, hk, Function.Periodic.int_mul planarTangentVec_add_two_pi k α''] at h1; exact h1
  have hba_vec : b - a = dist b a • planarTangentVec α'' := by
    have hdir0 : inner ℝ (b - a) (planarUnitVec α'') = 0 := by
      rw [inner_sub_left, hb_supp₃, ha_eq_r, inner_planarSupportCurve_planarUnitVec, sub_self]
    rw [dist_comm b a]
    refine ray_contact_vec hdir0 ?_
    have hb_col := decom_basis α'' (b - a); rw [hdir0, zero_smul, zero_add] at hb_col
    set s := inner ℝ (b - a) (planarTangentVec α'')
    by_contra hle; push Not at hle
    have h0 : inner ℝ (b - p) (planarUnitVec α) = 0 := by
      rw [inner_sub_left, hb_supp₁, hp, negTangentPt_def,
        inner_planarSupportCurve_planarUnitVec, sub_self]
    rw [show b - p = (b - a) + (a - p) by abel, hb_col, inner_add_left,
      real_inner_smul_left, inner_planarTangentVec_planarUnitVec,
      show α - α'' = -(α'' - α) by ring, Real.sin_neg] at h0
    have hap_le : inner ℝ (a - p) (planarUnitVec α) ≤ 0 := by
      rw [inner_sub_left, ha_eq_r, hp, negTangentPt_def, inner_planarSupportCurve_planarUnitVec]
      linarith [inner_planarSupportCurve_le γ.isPlanarSupportFun α'' α]
    have hs_zero : s = 0 := by nlinarith only [h0, hsin_2_neg, hap_le, hle]
    rw [hs_zero, zero_smul, sub_eq_zero] at hb_col
    exact hb_out (hb_col ▸ ha_eq_r ▸ γ.planarSupportCurve_mem_body α'')
  have hxp_v : x - p = dist p x • planarTangentVec α := by
    have h1 := (γ.sub_negTangentPt_eq hx).1; rw [← hp, dist_comm] at h1; exact h1
  have hxp_pos : 0 < dist p x := by
    have h1 := (γ.sub_negTangentPt_eq hx).2; rw [← hp, dist_comm] at h1; exact h1
  have hya_pos : 0 < dist y a := by
    have h1 := (γ.posTangentPt_sub_eq hy_out).2; rw [← ha] at h1; exact h1
  have hup_vec : u - p = dist u p • planarTangentVec α := by
    have hpx : dist p x = dist x p := dist_comm p x
    rw [dist_comm u p]
    refine auxCircle_contact_ray (Q := u) (by rw [inner_sub_left, hinner_u, hp, negTangentPt_def,
      inner_planarSupportCurve_planarUnitVec, sub_self])
      hxp_v (by linarith only [hup_eq, hxu_eq, hpx]) hxp_pos
  have hav_vec : a - v = dist v a • planarTangentVec α'' := by
    refine auxCircle_contact_ray_opp (Q := v) (by rw [inner_sub_left, ha_eq_r,
      inner_planarSupportCurve_planarUnitVec, hinner_v, sub_self]) hay_vec ?_ hya_pos
    dsimp only [α''] at ha_eq_r; rw [← ha_eq_r] at hvr_eq; linarith only [hvr_eq, hyv_eq]
  have hbp_pos : 0 < dist b p := by
    have h1 := (γ.posTangentPt_sub_eq hb_out).2; rwa [hpos_b] at h1
  have hba_pos : 0 < dist b a := by
    have h1 := (γ.sub_negTangentPt_eq hb_out).2; rwa [hneg_b] at h1
  have hxb_eq : dist x b = dist x p + dist b p := by
    rw [dist_comm x b]
    exact (ray_eq_dist_smul (norm_planarTangentVec α) (add_pos (dist_comm p x ▸ hxp_pos) hbp_pos)
      (by calc x - b = (x - p) + (p - b) := by abel
            _ = _ := by rw [hxp_v, hpb_vec, dist_comm p x]; module)).2
  have hbu_eq : dist b u = dist x d + dist x b := by
    have hxd_pos : 0 < dist x d := by rw [hd]; exact (γ.posTangentPt_sub_eq hx).2
    exact (ray_eq_dist_smul (norm_planarTangentVec α)
      (by linarith [hxd_pos, hxb_eq, dist_nonneg (x := x) (y := p), dist_nonneg (x := b) (y := p)])
      (by calc u - b = (u - p) - (x - p) + (x - p) + (p - b) := by abel
            _ = _ := by rw [hup_vec, hxp_v, hpb_vec, hup_eq, hxb_eq]; module)).2
  have hyb_eq : dist y b = dist b a + dist y a :=
    (ray_eq_dist_smul (norm_planarTangentVec α'') (add_pos hba_pos hya_pos)
      (by calc b - y = (b - a) + (a - y) := by abel
            _ = _ := by rw [hba_vec, hay_vec]; module)).2
  have hbv_eq : dist b v = dist y d + dist y b := by
    have hvr_a : dist v a = dist y d + dist y a := by
      have h1 := hvr_eq; dsimp only [α''] at ha_eq_r; rwa [← ha_eq_r] at h1
    rw [dist_comm b v]
    exact (ray_eq_dist_smul (norm_planarTangentVec α'')
      (by linarith [hya_pos, hyb_eq, dist_nonneg (x := y) (y := d)])
      (by calc b - v = (b - a) + (a - v) := by abel
            _ = _ := by rw [hba_vec, hav_vec, hvr_a, hyb_eq]; module)).2
  have hba_out : b - a = dist b a • planarTangentVec (γ.posTangentAngle y) := by
    rw [hk, Function.Periodic.int_mul planarTangentVec_add_two_pi k α'']; exact hba_vec
  exact ⟨by linarith [hbu_eq_bv, hbu_eq, hbv_eq], hba_out, hba_pos⟩

private lemma strict_triangle_of_ray_off_supportLine
    {P Q R : EuclideanSpace ℝ (Fin 2)} {θ_P : ℝ}
    (hP_supp : inner ℝ P (planarUnitVec θ_P) = γ.support θ_P)
    (hR_not_P : inner ℝ R (planarUnitVec θ_P) ≠ γ.support θ_P)
    {c : ℝ} (hc : c ≠ 0) (hQP_ray : Q - P = c • planarTangentVec θ_P) :
    dist P R < dist Q R + dist Q P := by
  refine lt_of_le_of_ne (by linarith [dist_triangle P Q R, dist_comm P Q]) ?_
  intro heq
  have hQP_ne : Q ≠ P := fun h ↦ by
    rw [h, sub_self] at hQP_ray
    have h0 := congrArg norm hQP_ray
    rw [norm_zero, norm_smul, norm_planarTangentVec, mul_one, Real.norm_eq_abs] at h0
    exact hc (abs_eq_zero.mp h0.symm)
  have hQR_ne : Q ≠ R := fun h ↦ by
    rw [h] at hQP_ray
    have h1 := congrArg (fun w ↦ inner ℝ w (planarUnitVec θ_P)) hQP_ray
    rw [inner_sub_left, inner_smul_left, inner_planarTangentVec_planarUnitVec_self, mul_zero,
      hP_supp, sub_eq_zero] at h1
    exact hR_not_P h1
  have hQP_pos : 0 < dist Q P := dist_pos.mpr hQP_ne
  have hQR_pos : 0 < dist Q R := dist_pos.mpr hQR_ne
  have hsq1 : dist P R ^ 2 = (dist Q R + dist Q P) ^ 2 := by rw [heq]
  have hsq2 : dist P R ^ 2 = dist Q R ^ 2 + dist Q P ^ 2 - 2 * inner ℝ (R - Q) (P - Q) := by
    rw [dist_eq_norm, show P - R = (P - Q) - (R - Q) by abel, norm_sub_sq_real,
      real_inner_comm (P - Q) (R - Q), dist_comm Q R, ← dist_eq_norm, dist_comm Q P,
      ← dist_eq_norm]; ring
  have hin : inner ℝ (R - Q) (P - Q) = -(dist Q R * dist Q P) := by linarith
  have hnorm_eq : ‖(dist Q P) • (R - Q) + (dist Q R) • (P - Q)‖ ^ 2 = 0 := by
    rw [norm_add_sq_real, inner_smul_left, inner_smul_right, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hQR_pos, abs_of_pos hQP_pos,
      ← dist_eq_norm R Q, dist_comm R Q, ← dist_eq_norm P Q, dist_comm P Q]
    simp only [conj_trivial]; rw [hin]; ring
  have hv0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_eq)
  have hpar : (dist Q P) • (R - Q) = (-dist Q R) • (P - Q) := by
    calc (dist Q P) • (R - Q) =
        ((dist Q P) • (R - Q) + (dist Q R) • (P - Q)) - (dist Q R) • (P - Q) := by module
      _ = _ := by rw [hv0]; module
  have h1 := congrArg (fun w ↦ inner ℝ w (planarUnitVec θ_P)) hpar
  have horth_P : inner ℝ (P - Q) (planarUnitVec θ_P) = 0 := by
    rw [show P - Q = -(Q - P) by abel, hQP_ray, inner_neg_left, inner_smul_left,
      inner_planarTangentVec_planarUnitVec_self, mul_zero, neg_zero]
  rw [inner_smul_left, inner_smul_left, horth_P] at h1
  simp only [conj_trivial, mul_zero] at h1
  have hRQ_P : inner ℝ (R - Q) (planarUnitVec θ_P) = 0 :=
    (mul_eq_zero.mp h1).resolve_left hQP_pos.ne'
  have hRP_P : inner ℝ (R - P) (planarUnitVec θ_P) = 0 := by
    rw [show R - P = (R - Q) - (P - Q) by abel, inner_sub_left, hRQ_P, horth_P, sub_self]
  have hR_on_P : inner ℝ R (planarUnitVec θ_P) = γ.support θ_P := by
    rw [inner_sub_left, hP_supp, sub_eq_zero] at hRP_P; exact hRP_P
  exact hR_not_P hR_on_P

/-- For $\|F(x)\| \ge 7 D$, the first step of the segment outer length billiard on foci
$(b(x), x'(x))$ starting at $x$ coincides with $F(x)$. -/
theorem segmentOuterLengthBilliard_focus_eq {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ planarSupportBody γ.support γ.isPlanarSupportFun)
    (hy : 7 * γ.diam ≤ ‖γ.outerLengthBilliard x‖) :
    segmentOuterLengthBilliard (γ.focusB x) (γ.posTangentPt x) x =
      γ.outerLengthBilliard x := by
  set y := γ.outerLengthBilliard x; set b := γ.focusB x
  set d := γ.posTangentPt x; set α' := γ.posTangentAngle x
  obtain ⟨t, ht_pos, hy_eq, hy_out, _, _, _, _⟩ := γ.outerLengthBilliard_ray_param hx
  obtain ⟨hxy, _, _, _, _⟩ := γ.tangentAngle_bounds_of_seven_diam hx hy
  obtain ⟨hfocal_eq, _, _⟩ := γ.focal_sum_eq_of_focusB hx hxy
  have hb_out := (γ.focusB_properties hx hxy).1
  have hang_b := (γ.focusB_properties hx hxy).2.2.2.1
  have hdb_ne : d ≠ b := fun h ↦
    hb_out (by have h' : γ.focusB x = d := h.symm; rw [h']; dsimp only [d]
               rw [posTangentPt_def]; exact γ.planarSupportCurve_mem_body _)
  have hdx_vec : d - x = dist d x • planarTangentVec α' := by
    rw [dist_comm]; exact (γ.posTangentPt_sub_eq hx).1
  have hdx_pos : 0 < dist d x := by rw [dist_comm]; exact (γ.posTangentPt_sub_eq hx).2
  have hu_eq : (dist d x)⁻¹ • (d - x) = planarTangentVec α' := by
    rw [hdx_vec, smul_smul, inv_mul_cancel₀ hdx_pos.ne', one_smul]
  set s := dist x b + dist x d; set u := (dist d x)⁻¹ • (d - x)
  have hdy : dist y d = t := by
    rw [dist_comm y d]
    exact (ray_eq_dist_smul (P := d) (Q := y) (norm_planarTangentVec α') ht_pos
      (by dsimp only [y, d, α']; rw [hy_eq, add_sub_cancel_left])).2
  have hyb_eq : dist y b = s - t := by dsimp only [y, b, d, s] at hfocal_eq hdy ⊢; linarith
  have hinner_ge : -dist d b ≤ inner ℝ (d - b) u := by
    have h1 := abs_real_inner_le_norm (d - b) u
    rw [hu_eq, norm_planarTangentVec, mul_one, ← dist_eq_norm] at h1
    rw [hu_eq]; linarith [(abs_le.mp h1).1]
  obtain ⟨hgt', hlt'⟩ := (γ.posTangentAngle_spec hx).1
  have hb_supp₁ : inner ℝ b (planarUnitVec (γ.negTangentAngle x)) =
      γ.support (γ.negTangentAngle x) := γ.inner_supportLineInter_first _ _
  have hb_not_α' : inner ℝ b (planarUnitVec α') ≠ γ.support α' := by
    intro hb_α'
    have hbx : b = x := eq_of_on_two_supportLines (θ₁ := γ.negTangentAngle x) (θ₂ := α')
      (Real.sin_pos_of_pos_of_lt_pi (by dsimp only [α']; linarith)
        (by dsimp only [α']; linarith)).ne'
      (by rw [inner_sub_left, hb_supp₁, (γ.negTangentAngle_spec hx).2.1, sub_self])
      (by rw [inner_sub_left, hb_α', (γ.posTangentAngle_spec hx).2.1, sub_self])
    have hang_eq : γ.tangentAngle b = γ.tangentAngle x := by rw [hbx]
    linarith [(γ.tangentAngle_mem_Ioo hx).1, (γ.tangentAngle_mem_Ioo hy_out).1, Real.pi_pos]
  have hstrict : dist d b < s :=
    γ.strict_triangle_of_ray_off_supportLine
      (by dsimp only [d, α']; rw [posTangentPt_def]
          exact inner_planarSupportCurve_planarUnitVec _ _)
      hb_not_α' (neg_ne_zero.mpr hdx_pos.ne')
      (by rw [show x - d = -(d - x) by abel, hdx_vec]; module)
  have hden_pos : 0 < s + inner ℝ (d - b) u := by linarith
  have hyb_sq : (s - t) ^ 2 = dist d b ^ 2 + 2 * t * inner ℝ (d - b) u + t ^ 2 := by
    rw [← hyb_eq, dist_eq_norm, show y - b = (d - b) + t • u by
      dsimp only [y, d, α']; rw [hy_eq, hu_eq]; abel, norm_add_sq_real,
      inner_smul_right, norm_smul_unit (by rw [hu_eq]; exact norm_planarTangentVec α') ht_pos.le,
      ← dist_eq_norm]; ring
  have ht_eq : (s ^ 2 - dist d b ^ 2) / (2 * (s + inner ℝ (d - b) u)) = t := by
    rw [div_eq_iff (by positivity)]; linarith
  rw [segmentOuterLengthBilliard_def]; dsimp only
  change d + ((s ^ 2 - dist d b ^ 2) / (2 * (s + inner ℝ (d - b) u))) • u = y
  rw [ht_eq, hu_eq]; exact hy_eq.symm

/-- Lemma `lm:zw`: when $\|y\| \ge 7 D$ for $y = F(x)$, the second iterate $z = F^2(x)$ and the
second iterate $w = G^2(x) = G(y)$ of the outer length billiard map $G$ on the focal segment
$b(x)\,x'(x)$ satisfy $\mathrm{dist}(z, w) \le 48 C_3 D \varepsilon$. -/
theorem dist_billiard_two_segmentBilliard_two_le {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ planarSupportBody γ.support γ.isPlanarSupportFun)
    (hy : 7 * γ.diam ≤ ‖γ.outerLengthBilliard x‖) :
    dist (γ.outerLengthBilliard (γ.outerLengthBilliard x))
      (segmentOuterLengthBilliard (γ.posTangentPt x) (γ.focusB x)
        (γ.outerLengthBilliard x)) ≤
      48 * γ.maxRadiusOfCurvature * γ.diam * ‖γ.outerLengthBilliard x‖⁻¹ := by
  set y := γ.outerLengthBilliard x; set z := γ.outerLengthBilliard y
  set a := γ.posTangentPt y; set b := γ.focusB x
  set c := γ.focusC x; set d := γ.posTangentPt x
  set w := segmentOuterLengthBilliard d b y
  set Ctilde := 12 * γ.maxRadiusOfCurvature * γ.diam * ‖y‖⁻¹
  have hD := γ.diam_pos; have hyn : 0 < ‖y‖ := by linarith
  have hC3 := γ.maxRadiusOfCurvature_pos; have hCtilde_pos : 0 < Ctilde := by positivity
  obtain ⟨_, _, _, hy_out, _, _, _, _⟩ := γ.outerLengthBilliard_ray_param hx
  obtain ⟨t_z, ht_z, hz_eq, _, _, _, _, _⟩ := γ.outerLengthBilliard_ray_param hy_out
  obtain ⟨hab, hcd⟩ := γ.dist_focus_le hx hy
  change dist a b ≤ Ctilde at hab
  change dist c d ≤ Ctilde at hcd
  obtain ⟨hxy, hyz, _, _, _⟩ := γ.tangentAngle_bounds_of_seven_diam hx hy
  obtain ⟨_, hba_vec, hba_pos⟩ := γ.focal_sum_eq_of_focusB hx hxy
  obtain ⟨hfocal_yz, _, _⟩ := γ.focal_sum_eq_of_focusB hy_out hyz
  have hb_out := (γ.focusB_properties hx hxy).1
  have hbd_ne : b ≠ d := fun h ↦
    hb_out (by have h' : γ.focusB x = d := h; rw [h']; dsimp only [d]
               rw [posTangentPt_def]; exact γ.planarSupportCurve_mem_body _)
  set e := planarTangentVec (γ.posTangentAngle y)
  have he_norm : ‖e‖ = 1 := norm_planarTangentVec _
  have hay_vec : a - y = dist y a • e := (γ.posTangentPt_sub_eq hy_out).1
  have hya_pos : 0 < dist y a := (γ.posTangentPt_sub_eq hy_out).2
  have hby_vec : b - y = (dist b a + dist y a) • e := by
    calc b - y = (b - a) + (a - y) := by abel
      _ = _ := by rw [hba_vec, hay_vec]; module
  obtain ⟨_, hby_dist⟩ := ray_eq_dist_smul he_norm (add_pos hba_pos hya_pos) hby_vec
  have hby_pos : 0 < dist b y := by rw [dist_comm, hby_dist]; exact add_pos hba_pos hya_pos
  have hby_ne : b ≠ y := dist_pos.mp hby_pos
  have hu_w : (dist b y)⁻¹ • (b - y) = e := by
    rw [dist_comm b y, hby_dist, hby_vec, smul_smul,
      inv_mul_cancel₀ (add_pos hba_pos hya_pos).ne', one_smul]
  have hd_neg_supp : inner ℝ d (planarUnitVec (γ.negTangentAngle y)) =
      γ.support (γ.negTangentAngle y) := by
    dsimp only [y, d]; rw [← γ.negTangentPt_outerLengthBilliard hx, negTangentPt_def]
    exact inner_planarSupportCurve_planarUnitVec _ _
  obtain ⟨hgt', hlt'⟩ := (γ.posTangentAngle_spec hy_out).1
  have hd_not_α₃ : inner ℝ d (planarUnitVec (γ.posTangentAngle y)) ≠
      γ.support (γ.posTangentAngle y) := by
    intro hd_α₃
    have hdy : d = y := eq_of_on_two_supportLines
      (θ₁ := γ.negTangentAngle y) (θ₂ := γ.posTangentAngle y)
      (Real.sin_pos_of_pos_of_lt_pi (by dsimp only [y]; linarith)
        (by dsimp only [y]; linarith)).ne'
      (by rw [inner_sub_left, hd_neg_supp, (γ.negTangentAngle_spec hy_out).2.1, sub_self])
      (by rw [inner_sub_left, hd_α₃, (γ.posTangentAngle_spec hy_out).2.1, sub_self])
    exact hy_out (by have h' : γ.outerLengthBilliard x = d := hdy.symm; rw [h']; dsimp only [d]
                     rw [posTangentPt_def]; exact γ.planarSupportCurve_mem_body _)
  have hstrict_w : dist b d < dist y d + dist y b :=
    γ.strict_triangle_of_ray_off_supportLine
      (γ.inner_supportLineInter_second (γ.focusB_properties hx hxy).2.2.2.2.2.2)
      hd_not_α₃ (neg_ne_zero.mpr (add_pos hba_pos hya_pos).ne')
      (by rw [show y - b = -(b - y) by abel, hby_vec]; module)
  have hfocal_yw : dist w d + dist w b = dist y d + dist y b :=
    dist_add_dist_segmentOuterLengthBilliard hby_ne hstrict_w
  have hz_ray : z - a = dist z a • e := by
    have hz_sub : z - a = t_z • e := by
      dsimp only [z, a, e]; rw [hz_eq, add_sub_cancel_left]
    have h1 := (ray_eq_dist_smul he_norm ht_z hz_sub).1
    rwa [dist_comm a z] at h1
  have hw_ray : w - a = dist w a • e := by
    set s_w := dist y d + dist y b
    set t_w := (s_w ^ 2 - dist b d ^ 2) / (2 * (s_w + inner ℝ (b - d) e))
    have hinner_ge : -dist b d ≤ inner ℝ (b - d) e := by
      have h1 := abs_real_inner_le_norm (b - d) e
      rw [he_norm, mul_one, ← dist_eq_norm] at h1; linarith [(abs_le.mp h1).1]
    have htw_pos : 0 < t_w := div_pos (by have : 0 ≤ dist b d := dist_nonneg; nlinarith)
      (by linarith)
    have hw_eq : w = b + t_w • e := by
      dsimp only [w]; rw [segmentOuterLengthBilliard_def]; dsimp only; rw [hu_w]
    have h1 := (ray_eq_dist_smul he_norm (add_pos hba_pos htw_pos)
      (by calc w - a = (w - b) + (b - a) := by abel
            _ = _ := by rw [hw_eq, add_sub_cancel_left, hba_vec]; module)).1
    rwa [dist_comm a w] at h1
  have hzw_diff : dist z w = |dist w a - dist z a| := by
    have hv : z - w = (dist z a - dist w a) • e := by
      calc z - w = (z - a) - (w - a) := by abel
        _ = _ := by rw [hz_ray, hw_ray]; module
    rw [dist_eq_norm, hv, norm_smul, Real.norm_eq_abs, he_norm, mul_one, abs_sub_comm]
  have hwb_ge : dist w a - Ctilde ≤ dist w b := by
    linarith [dist_triangle w b a, dist_comm a b, hab]
  have hwb_le : dist w b ≤ dist w a + Ctilde := by linarith [dist_triangle w a b, hab]
  have hwd_ge : dist w c - Ctilde ≤ dist w d := by
    linarith [dist_triangle w d c, dist_comm c d, hcd]
  have hwd_le : dist w d ≤ dist w c + Ctilde := by
    linarith [dist_triangle w c d, dist_comm c d, hcd]
  have hyd_le : dist y d ≤ dist y c + Ctilde := by linarith [dist_triangle y c d, hcd]
  have hyd_ge : dist y c - Ctilde ≤ dist y d := by
    linarith [dist_triangle y d c, dist_comm c d, hcd]
  have hyb_le : dist y b ≤ dist y a + Ctilde := by linarith [dist_triangle y a b, hab]
  have hyb_ge : dist y a - Ctilde ≤ dist y b := by
    linarith [dist_triangle y b a, dist_comm a b, hab]
  have hzb_ge : dist z a - Ctilde ≤ dist z b := by
    linarith [dist_triangle z b a, dist_comm a b, hab]
  have hzd_ge : dist z c - Ctilde ≤ dist z d := by
    linarith [dist_triangle z d c, dist_comm c d, hcd]
  have had_diam : dist a d ≤ γ.diam := by
    dsimp only [a, d]; rw [posTangentPt_def, posTangentPt_def]
    exact γ.dist_planarSupportCurve_le_diam _ _
  have hyz_eq : dist z c + dist z a = dist y c + dist y a := by
    have := hfocal_yz; dsimp only [y, z, c, a] at this ⊢; rw [focusC_def]; linarith
  have h4C : 4 * Ctilde = 48 * γ.maxRadiusOfCurvature * γ.diam * ‖y‖⁻¹ := by
    dsimp only [Ctilde]; ring
  by_cases hC_huge : γ.diam ≤ Ctilde
  · have hzc_le : dist z c ≤ dist z a + γ.diam + Ctilde := by
      linarith [dist_triangle z a d, dist_triangle z d c, had_diam, dist_comm d c, hcd]
    have hzc_ge : dist z a - γ.diam - Ctilde ≤ dist z c := by
      linarith [dist_triangle z c d, dist_triangle z d a, dist_comm d a, had_diam, hcd]
    have hwc_le : dist w c ≤ dist w a + γ.diam + Ctilde := by
      linarith [dist_triangle w a d, dist_triangle w d c, had_diam, dist_comm d c, hcd]
    have hwc_ge : dist w a - γ.diam - Ctilde ≤ dist w c := by
      linarith [dist_triangle w c d, dist_triangle w d a, dist_comm d a, had_diam, hcd]
    rw [hzw_diff, abs_le, ← h4C]; exact ⟨by linarith, by linarith⟩
  · push Not at hC_huge
    have hza_ge : 2 * γ.diam ≤ dist z a := by
      have ha_norm : ‖a‖ ≤ γ.diam := by
        dsimp only [a]; rw [posTangentPt_def]
        exact γ.mem_body_norm_le_diam (γ.planarSupportCurve_mem_body _)
      have h1 : ‖y‖ - ‖a‖ ≤ dist y a := by rw [dist_eq_norm]; exact norm_sub_norm_le y a
      have h2 : dist y a - dist z a ≤ (3 / 2 : ℝ) * γ.diam :=
        (abs_le.mp (γ.abs_dist_posTangentPt_sub_dist_billiard_le hy_out)).2
      dsimp only [y, z] at hy h1 h2 ⊢
      linarith
    have hwa_ge : 2 * γ.diam ≤ dist w a := by
      have hy_norm_d : ‖y‖ - γ.diam ≤ dist y d := by
        have hd_norm : ‖d‖ ≤ γ.diam := by
          dsimp only [d]; rw [posTangentPt_def]
          exact γ.mem_body_norm_le_diam (γ.planarSupportCurve_mem_body _)
        have h1 : ‖y‖ - ‖d‖ ≤ dist y d := by rw [dist_eq_norm]; exact norm_sub_norm_le y d
        linarith
      linarith [dist_triangle w a d, dist_triangle w a b, hfocal_yw,
        dist_nonneg (x := y) (y := b), had_diam, hab, hC_huge, hy,
        dist_comm a d, dist_comm a b]
    have h_inner_pos : ∀ P : EuclideanSpace ℝ (Fin 2),
        2 * γ.diam ≤ dist P a → P - a = dist P a • e → 0 ≤ inner ℝ (P - c) e := by
      intro P hPa hPray
      have h1 : inner ℝ (P - c) e = dist P a + inner ℝ (a - d) e + inner ℝ (d - c) e := by
        rw [show P - c = (P - a) + (a - d) + (d - c) by abel, inner_add_left, inner_add_left,
          hPray, inner_smul_left, inner_planarTangentVec_self, mul_one]
        simp only [conj_trivial]
      have h2 : |inner ℝ (a - d) e| ≤ γ.diam := by
        calc |inner ℝ (a - d) e| ≤ ‖a - d‖ * ‖e‖ := abs_real_inner_le_norm _ _
          _ = dist a d := by rw [he_norm, mul_one, dist_eq_norm]
          _ ≤ γ.diam := had_diam
      have h3 : |inner ℝ (d - c) e| ≤ Ctilde := by
        calc |inner ℝ (d - c) e| ≤ ‖d - c‖ * ‖e‖ := abs_real_inner_le_norm _ _
          _ = dist c d := by rw [he_norm, mul_one, dist_comm, dist_eq_norm]
          _ ≤ Ctilde := hcd
      linarith [(abs_le.mp h2).1, (abs_le.mp h3).1]
    have h_dist_mono : ∀ P Q : EuclideanSpace ℝ (Fin 2),
        2 * γ.diam ≤ dist P a → P - a = dist P a • e → Q - a = dist Q a • e →
        dist P a ≤ dist Q a → dist P c ≤ dist Q c := by
      intro P Q hPa hPray hQray hPQ
      have hin := h_inner_pos P hPa hPray
      have hsq : dist Q c ^ 2 = dist P c ^ 2 +
          2 * (dist Q a - dist P a) * inner ℝ (P - c) e + (dist Q a - dist P a) ^ 2 := by
        rw [dist_eq_norm, dist_eq_norm, show Q - c = (P - c) + (dist Q a - dist P a) • e by
          calc Q - c = (Q - a) - (P - a) + (P - c) := by abel
            _ = (dist Q a - dist P a) • e + (P - c) := by rw [hQray, hPray]; module
            _ = _ := add_comm _ _,
          norm_add_sq_real, inner_smul_right, norm_smul_unit he_norm (by linarith)]; ring
      have hnonneg : 0 ≤ 2 * (dist Q a - dist P a) * inner ℝ (P - c) e +
          (dist Q a - dist P a) ^ 2 :=
        add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hin) (sq_nonneg _)
      have hsq_le : dist P c ^ 2 ≤ dist Q c ^ 2 := by linarith only [hsq, hnonneg]
      have habs_le : |dist P c| ≤ |dist Q c| := sq_le_sq.mp hsq_le
      rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg] at habs_le
    rcases le_total (dist z a) (dist w a) with hzw_le | hwz_le
    · have hzc_le_wc := h_dist_mono z w hza_ge hz_ray hw_ray hzw_le
      rw [hzw_diff, abs_of_nonneg (by linarith), ← h4C]; linarith
    · have hwc_le_zc := h_dist_mono w z hwa_ge hw_ray hz_ray hwz_le
      rw [hzw_diff, abs_of_nonpos (by linarith), neg_sub, ← h4C]; linarith

end SupportOval

end Papers.arxiv_2510_08370
