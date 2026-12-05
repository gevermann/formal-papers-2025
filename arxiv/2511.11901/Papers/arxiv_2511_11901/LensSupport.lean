module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kostiantyn Drach, Kateryna Tatarko, "A
   solution to Bezdek’s conjecture", arXiv:2511.11901v2, https://arxiv.org/abs/2511.11901v2, DOI:
   https://doi.org/10.1090/proc/17860. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11901.Basic

/-!
# Lens Support Profile Monotonicity and Tangent-Ball Domination

Support function formula for origin-centered $1$-convex lenses, continuity and strict monotonicity
of `lensSupportProfile` on $[0, \pi / 2]$, and hemisphere domination for intersections of unit
balls tangent to the inscribed ball for K. Drach and K. Tatarko, *A solution to Bezdek's conjecture*
(`BezdekConjecture.tex`, Section 3.1).

## Main declarations

- `innerSupportFun_lensBody_zero`, `continuousOn_lensSupportProfile`,
  `strictMonoOn_lensSupportProfile`, `monotoneOn_lensSupportProfile`.
- `subset_tangentBall_of_mem_frontier`, `norm_le_sqrt_of_subset_iInter_tangentBalls`,
  `innerSupportFun_le_lensSupportProfile`, `innerSupportFun_le_lensSupportProfile_of_subset_iInter`,
  `lensSupportProfile_finTwo_witness`.

## Source correspondence

Source paper: `BezdekConjecture.tex` (`\label{ThmAProof}`,
`\label{Claim:M}`).

-/
public section
noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2511_11901

section WithDim

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "S₁" => Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1


/-! ### Private Euclidean Helpers -/

private lemma parallelogram_sq (a b : E) :
    ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real]; ring
private lemma norm_smul_add_orth_sq {e w : E} (he : ‖e‖ = 1) (hwe : ⟪w, e⟫ = 0) (a : ℝ) :
    ‖a • e + w‖ ^ 2 = a ^ 2 + ‖w‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_comm w e, hwe, mul_zero, mul_zero,
    add_zero, norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs]
private lemma norm_single_zero (hn : 1 ≤ n) :
    ‖EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)‖ = 1 := by rw [PiLp.norm_single, norm_one]
private lemma radius_le_of_closedBall_subset_closedBall (hn : 1 ≤ n) {o c : E} {r R : ℝ}
    (hr : 0 ≤ r) (hsub : Metric.closedBall o r ⊆ Metric.closedBall c R) : r ≤ R := by
  let e : E := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ); have he : ‖e‖ = 1 := norm_single_zero hn
  have h1 : dist (o + r • e) c ≤ R := hsub (by rw [Metric.mem_closedBall, dist_eq_norm,
    add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr, he, mul_one])
  have h2 : dist (o - r • e) c ≤ R := hsub (by rw [Metric.mem_closedBall, dist_eq_norm,
    sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hr, he, mul_one])
  have htri := dist_triangle (o + r • e) c (o - r • e)
  rw [dist_comm c, dist_eq_norm, show o + r • e - (o - r • e) = (2 * r) • e by module,
    norm_smul, Real.norm_of_nonneg (by positivity), he, mul_one] at htri; linarith


/-! ### Section 7: Lens Support Profile and Tangent-Ball Domination -/

private lemma orthPart_norm_eq_sin {e u : S₁} (hue : 0 ≤ ⟪u.1, e.1⟫) :
    0 ≤ Real.sin (Metric.sphericalDist u e) ∧ ⟪u.1 - ⟪u.1, e.1⟫ • e.1, e.1⟫ = 0 ∧
      ‖u.1 - ⟪u.1, e.1⟫ • e.1‖ = Real.sin (Metric.sphericalDist u e) := by
  have hsin : 0 ≤ Real.sin (Metric.sphericalDist u e) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (Metric.sphericalDist_nonneg u e)
      (((Metric.sphericalDist_le_pi_div_two_iff u e).mpr hue).trans (by linarith [Real.pi_pos]))
  have hve : ⟪u.1 - ⟪u.1, e.1⟫ • e.1, e.1⟫ = 0 := by
    simp [inner_sub_left, real_inner_smul_left, norm_eq_of_mem_sphere e]
  refine ⟨hsin, hve, (sq_eq_sq₀ (norm_nonneg _) hsin).mp ?_⟩
  have h1 := norm_smul_add_orth_sq (norm_eq_of_mem_sphere e) hve ⟪u.1, e.1⟫
  rw [add_sub_cancel, norm_eq_of_mem_sphere u, one_pow] at h1
  have h2 := Real.sin_sq_add_cos_sq (Metric.sphericalDist u e)
  rw [Metric.cos_sphericalDist] at h2; linarith

private lemma inner_le_lensSupportProfile_of_mem_ball_of_norm_le {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1)
    {e u : S₁} (hue : 0 ≤ ⟪u.1, e.1⟫) {x : E} (hball : x ∈ Metric.closedBall (-(1 - r) • e.1) 1)
    (hnorm : ‖x‖ ≤ Real.sqrt (2 * r - r ^ 2)) :
    ⟪x, u.1⟫ ≤ lensSupportProfile r (Metric.sphericalDist u e) := by
  set d : ℝ := 1 - r; have hd0 : 0 ≤ d := sub_nonneg.mpr hr; set c : ℝ := ⟪u.1, e.1⟫
  have hcos : Real.cos (Metric.sphericalDist u e) = c := Metric.cos_sphericalDist u e
  obtain ⟨hsin_nn, hve, hv_norm⟩ := orthPart_norm_eq_sin hue
  have hball' : ‖x + d • e.1‖ ≤ 1 := by
    rw [Metric.mem_closedBall, dist_eq_norm, neg_smul, sub_neg_eq_add] at hball; exact hball
  by_cases hcd : d ≤ c
  · rw [lensSupportProfile_of_le_cos (hcos.symm ▸ hcd), hcos]
    have hcs := real_inner_le_norm (x + d • e.1) u.1
    rw [norm_eq_of_mem_sphere u, mul_one, inner_add_left, real_inner_smul_left,
      real_inner_comm u.1 e.1] at hcs; linarith
  · push Not at hcd; rw [lensSupportProfile_of_cos_lt (hcos.symm ▸ hcd)]
    set s : ℝ := Real.sin (Metric.sphericalDist u e); set Req : ℝ := Real.sqrt (2 * r - r ^ 2)
    have h2r_pos : 0 < 2 * r - r ^ 2 := by nlinarith
    have hReq_pos : 0 < Req := Real.sqrt_pos.mpr h2r_pos
    have hReq_sq : Req ^ 2 = 1 - d ^ 2 := by dsimp only [Req, d]; rw [Real.sq_sqrt h2r_pos.le]; ring
    have hs_sq : s ^ 2 = 1 - c ^ 2 := by
      have := Real.sin_sq_add_cos_sq (Metric.sphericalDist u e); rw [hcos] at this; linarith
    let α : ℝ := ⟪x, e.1⟫; let w : E := x - α • e.1; let v : E := u.1 - c • e.1
    have hwe : ⟪w, e.1⟫ = 0 := by
      simp [w, α, inner_sub_left, real_inner_smul_left, norm_eq_of_mem_sphere e]
    have hx_sq : ‖x‖ ^ 2 = α ^ 2 + ‖w‖ ^ 2 := by
      rw [show x = α • e.1 + w by simp [w], norm_smul_add_orth_sq (norm_eq_of_mem_sphere e) hwe]
    have hxu : ⟪x, u.1⟫ ≤ α * c + ‖w‖ * s := by
      have hdecomp : ⟪x, u.1⟫ = α * c + ⟪w, v⟫ := by
        rw [show x = α • e.1 + w by simp [w], show u.1 = c • e.1 + v by simp [v],
          inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere e, one_pow,
          mul_one, real_inner_smul_left, real_inner_comm v e.1, hve, mul_zero,
          real_inner_smul_right, hwe, mul_zero]; ring
      rw [hdecomp]; linarith [hv_norm ▸ real_inner_le_norm w v]
    rcases le_or_gt α 0 with hα | hα
    · have hw_le : ‖w‖ ≤ Req := (sq_le_sq₀ (norm_nonneg w) hReq_pos.le).mp (by
        have hnsq : ‖x‖ ^ 2 ≤ Req ^ 2 := by nlinarith only [hnorm, norm_nonneg x, hReq_pos]
        nlinarith only [hx_sq, hnsq, sq_nonneg α])
      linarith [mul_nonpos_of_nonpos_of_nonneg hα hue, mul_le_mul_of_nonneg_right hw_le hsin_nn]
    · have hball_sq : (α + d) ^ 2 + ‖w‖ ^ 2 ≤ 1 := by
        have h1 : ‖x + d • e.1‖ ^ 2 ≤ 1 := by nlinarith only [hball', norm_nonneg (x + d • e.1)]
        have h2 : ‖x + d • e.1‖ ^ 2 = (α + d) ^ 2 + ‖w‖ ^ 2 := by
          rw [show x + d • e.1 = (α + d) • e.1 + w by simp only [w]; module,
            norm_smul_add_orth_sq (norm_eq_of_mem_sphere e) hwe]
        linarith
      have hcs_alg : d * (α + d) + Req * ‖w‖ ≤ 1 := by
        have hid : (d * (α + d) + Req * ‖w‖) ^ 2 + (Req * (α + d) - d * ‖w‖) ^ 2 =
            (d ^ 2 + Req ^ 2) * ((α + d) ^ 2 + ‖w‖ ^ 2) := by ring
        have hsq : (d * (α + d) + Req * ‖w‖) ^ 2 ≤ 1 := by
          nlinarith only [hid, hReq_sq, hball_sq, sq_nonneg (Req * (α + d) - d * ‖w‖)]
        nlinarith only [hsq, mul_nonneg hd0 (by linarith : 0 ≤ α + d),
          mul_nonneg hReq_pos.le (norm_nonneg w)]
      have hcd_rel : c * Req ≤ d * s := (sq_le_sq₀ (mul_nonneg hue hReq_pos.le)
        (mul_nonneg hd0 hsin_nn)).mp (by
          rw [mul_pow, mul_pow, hReq_sq, hs_sq]
          have hc2 : c ^ 2 ≤ d ^ 2 := by nlinarith only [hue, hcd]
          nlinarith only [hc2])
      have hmul : Req * (α * c + ‖w‖ * s) ≤ Req * (Req * s) := by
        calc Req * (α * c + ‖w‖ * s) = α * (c * Req) + (Req * ‖w‖) * s := by ring
          _ ≤ α * (d * s) + (Req ^ 2 - d * α) * s :=
              add_le_add (mul_le_mul_of_nonneg_left hcd_rel hα.le)
                (mul_le_mul_of_nonneg_right (by nlinarith only [hcs_alg, hReq_sq]) hsin_nn)
          _ = Req * (Req * s) := by ring
      exact hxu.trans (le_of_mul_le_mul_left hmul hReq_pos)

/-- Exact support function of the origin-centered $1$-convex lens `lensBody 1 0 e r`:
$h_L(u) = \mathrm{lensSupportProfile}(r, d_{\pm e}(u))$. -/
theorem innerSupportFun_lensBody_zero {r : ℝ} (hlam : (0 : ℝ) < 1) (hr0 : 0 < r)
    (hr : r ≤ 1 / 1) (e u : S₁) :
    (lensBody 1 0 e r hlam hr0 hr).innerSupportFun u.1 =
      lensSupportProfile r (Metric.antipodalDist e u) := by
  have hr1 : r ≤ 1 := by simpa using hr
  suffices hpos : ∀ e' : S₁, 0 ≤ ⟪u.1, e'.1⟫ →
      (lensBody 1 0 e' r hlam hr0 hr).innerSupportFun u.1 =
        lensSupportProfile r (Metric.sphericalDist u e') by
    rcases le_total 0 ⟪u.1, e.1⟫ with h | h
    · rw [Metric.antipodalDist_eq_arccos_abs_inner, abs_of_nonneg h, ← Metric.sphericalDist_def]
      exact hpos e h
    · have hsym : lensBody 1 0 (-e) r hlam hr0 hr = lensBody 1 0 e r hlam hr0 hr := by
        apply SetLike.coe_injective
        simp only [coe_lensBody, coe_neg_sphere, smul_neg, zero_add, zero_sub, neg_neg, inter_comm]
      rw [Metric.antipodalDist_eq_arccos_abs_inner, abs_of_nonpos h, ← hsym,
        show Real.arccos (-⟪u.1, e.1⟫) = Metric.sphericalDist u (-e) by
          rw [Metric.sphericalDist_def, coe_neg_sphere, inner_neg_right]]
      exact hpos (-e) (by rw [coe_neg_sphere, inner_neg_right]; linarith)
  intro e' hue'
  set L' := lensBody 1 0 e' r hlam hr0 hr; set d : ℝ := 1 - r
  have hd0 : 0 ≤ d := sub_nonneg.mpr hr1; have h2r_pos : 0 < 2 * r - r ^ 2 := by nlinarith
  have hde_norm : ‖d • e'.1‖ = d := by
    rw [norm_smul, Real.norm_of_nonneg hd0, norm_eq_of_mem_sphere e', mul_one]
  refine le_antisymm ?_ ?_
  · refine L'.innerSupportFun_le_iff.mpr fun x hx ↦ ?_
    dsimp only [L'] at hx; rw [mem_lensBody] at hx
    have h1 : ‖x - d • e'.1‖ ≤ 1 := by
      have h := hx.1; rw [dist_eq_norm, zero_add, div_one] at h; exact h
    have h2 : ‖x + d • e'.1‖ ≤ 1 := by
      have h := hx.2; rw [dist_eq_norm, zero_sub, div_one, sub_neg_eq_add] at h; exact h
    have hball2 : x ∈ Metric.closedBall (-d • e'.1) 1 := by
      rw [Metric.mem_closedBall, dist_eq_norm, neg_smul, sub_neg_eq_add]; exact h2
    have hnorm : ‖x‖ ≤ Real.sqrt (2 * r - r ^ 2) := by
      have hpara := parallelogram_sq x (d • e'.1); rw [hde_norm] at hpara
      exact Real.le_sqrt_of_sq_le (by
        have hd2 : d ^ 2 = 1 - (2 * r - r ^ 2) := by dsimp only [d]; ring
        nlinarith only [hpara, hd2, h1, h2, norm_nonneg (x + d • e'.1), norm_nonneg (x - d • e'.1)])
    exact inner_le_lensSupportProfile_of_mem_ball_of_norm_le hr0 hr1 hue' hball2 hnorm
  · set c : ℝ := ⟪u.1, e'.1⟫
    have hcos : Real.cos (Metric.sphericalDist u e') = c := Metric.cos_sphericalDist u e'
    obtain ⟨hsin_nn, hve, hv_norm⟩ := orthPart_norm_eq_sin hue'
    by_cases hcd : d ≤ c
    · rw [lensSupportProfile_of_le_cos (hcos.symm ▸ hcd), hcos]
      let x : E := u.1 - d • e'.1
      have hxL' : x ∈ L' := by
        rw [mem_lensBody, zero_add, zero_sub, div_one, dist_eq_norm, dist_eq_norm]
        refine ⟨(sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_, ?_⟩
        · rw [show x - d • e'.1 = u.1 - (2 * d) • e'.1 by simp only [x]; module, norm_sub_sq_real,
            norm_eq_of_mem_sphere u, norm_smul, Real.norm_of_nonneg (by positivity),
            norm_eq_of_mem_sphere e', mul_one, real_inner_smul_right]; nlinarith only [hd0, hcd]
        · rw [show x - -(d • e'.1) = u.1 by simp only [x]; abel, norm_eq_of_mem_sphere u]
      have hval : ⟪x, u.1⟫ = 1 - d * c := by
        simp only [x, inner_sub_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u,
          one_pow, real_inner_smul_left, real_inner_comm u.1 e'.1, c]
      exact hval ▸ L'.inner_le_innerSupportFun u.1 hxL'
    · push Not at hcd; rw [lensSupportProfile_of_cos_lt (hcos.symm ▸ hcd)]
      set s : ℝ := Real.sin (Metric.sphericalDist u e'); set Req : ℝ := Real.sqrt (2 * r - r ^ 2)
      have hs_sq : s ^ 2 = 1 - c ^ 2 := by
        have := Real.sin_sq_add_cos_sq (Metric.sphericalDist u e'); rw [hcos] at this; linarith
      have hs_pos : 0 < s := lt_of_le_of_ne hsin_nn fun h0 ↦ by
        have : 0 < s ^ 2 := by rw [hs_sq]; nlinarith only [hue', hcd, hr0]
        rw [← h0, zero_pow two_ne_zero] at this; linarith
      let v : E := u.1 - c • e'.1; let x : E := (Req / s) • v
      have hv_norm' : ‖v‖ = s := hv_norm
      have hxe : ⟪x, e'.1⟫ = 0 := by rw [inner_smul_left, hve, mul_zero]
      have hx_norm : ‖x‖ = Req := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hs_pos.le), hv_norm',
          div_mul_cancel₀ _ hs_pos.ne']
      have hx_sq : ‖x‖ ^ 2 + d ^ 2 = 1 := by
        rw [hx_norm, Real.sq_sqrt h2r_pos.le]; dsimp only [d]; ring
      have hxL' : x ∈ L' := by
        rw [mem_lensBody, zero_add, zero_sub, div_one, dist_eq_norm, dist_eq_norm]
        refine ⟨(sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_,
          (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_⟩
        · rw [norm_sub_sq_real, real_inner_smul_right, hxe, mul_zero, mul_zero, sub_zero,
            hde_norm, hx_sq, one_pow]
        · rw [sub_neg_eq_add, norm_add_sq_real, real_inner_smul_right, hxe, mul_zero, mul_zero,
            add_zero, hde_norm, hx_sq, one_pow]
      have hval : ⟪x, u.1⟫ = Req * s := by
        rw [show u.1 = c • e'.1 + v by simp [v], inner_add_right, real_inner_smul_right, hxe,
          mul_zero, zero_add, show x = (Req / s) • v from rfl, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hv_norm']; field_simp [hs_pos.ne']
      exact hval ▸ L'.inner_le_innerSupportFun u.1 hxL'

/-- Continuity of `lensSupportProfile r` on `[0, π / 2]` for `0 ≤ r ≤ 1`. -/
theorem continuousOn_lensSupportProfile {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1) :
    ContinuousOn (lensSupportProfile r) (Icc 0 (Real.pi / 2)) := by
  rw [show lensSupportProfile r = fun t ↦ if 1 - r ≤ Real.cos t then 1 - (1 - r) * Real.cos t
    else Real.sqrt (2 * r - r ^ 2) * Real.sin t from funext (lensSupportProfile_def r)]
  refine ContinuousOn.if (fun t ht ↦ ?_) (by fun_prop) (by fun_prop)
  have hcos_eq : Real.cos t = 1 - r :=
    (frontier_le_subset_eq continuous_const Real.continuous_cos ht.2).symm
  have hsin_eq : Real.sin t = Real.sqrt (2 * r - r ^ 2) := by
    rw [← Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.1
      (ht.1.2.trans (by linarith [Real.pi_pos])))]
    congr 1; have := Real.sin_sq_add_cos_sq t; rw [hcos_eq] at this; linarith
  rw [hcos_eq, hsin_eq, Real.mul_self_sqrt (by nlinarith)]; ring
/-- Strict monotonicity of `lensSupportProfile r` on `[0, π / 2]` for `0 < r < 1`. -/
theorem strictMonoOn_lensSupportProfile {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    StrictMonoOn (lensSupportProfile r) (Icc 0 (Real.pi / 2)) := by
  set d : ℝ := 1 - r; have hd_pos : 0 < d := sub_pos.mpr hr1
  have h2r_pos : 0 < 2 * r - r ^ 2 := by nlinarith
  have hReq_pos : 0 < Real.sqrt (2 * r - r ^ 2) := Real.sqrt_pos.mpr h2r_pos
  set t₀ : ℝ := Real.arccos d
  have ht₀_mem : t₀ ∈ Icc 0 (Real.pi / 2) := ⟨Real.arccos_nonneg d,
    Real.arccos_zero ▸ Real.strictAntiOn_arccos.antitoneOn ⟨by norm_num, by norm_num⟩
      ⟨by linarith, by linarith⟩ hd_pos.le⟩
  have hcos_t₀ : Real.cos t₀ = d := Real.cos_arccos (by linarith) (by linarith)
  have hval_t₀ : lensSupportProfile r t₀ = Real.sqrt (2 * r - r ^ 2) * Real.sin t₀ := by
    rw [lensSupportProfile_of_le_cos hcos_t₀.ge, hcos_t₀, Real.sin_arccos,
      show 1 - d ^ 2 = 2 * r - r ^ 2 by dsimp only [d]; ring, Real.mul_self_sqrt h2r_pos.le]
    dsimp only [d]; ring
  have hcos_iff (t : ℝ) (ht : t ∈ Icc 0 (Real.pi / 2)) : d ≤ Real.cos t ↔ t ≤ t₀ := by
    rw [← hcos_t₀]
    exact Real.strictAntiOn_cos.le_iff_ge ⟨ht₀_mem.1, ht₀_mem.2.trans (by linarith [Real.pi_pos])⟩
      ⟨ht.1, ht.2.trans (by linarith [Real.pi_pos])⟩
  have hleft {a b : ℝ} (ha : a ∈ Icc 0 (Real.pi / 2)) (hb : b ∈ Icc 0 (Real.pi / 2))
      (hab : a < b) (hbt : b ≤ t₀) : lensSupportProfile r a < lensSupportProfile r b := by
    rw [lensSupportProfile_of_le_cos ((hcos_iff a ha).mpr (hab.le.trans hbt)),
      lensSupportProfile_of_le_cos ((hcos_iff b hb).mpr hbt)]
    nlinarith [Real.strictAntiOn_cos ⟨ha.1, ha.2.trans (by linarith [Real.pi_pos])⟩
      ⟨hb.1, hb.2.trans (by linarith [Real.pi_pos])⟩ hab]
  have hright {a b : ℝ} (ha : a ∈ Icc 0 (Real.pi / 2)) (hb : b ∈ Icc 0 (Real.pi / 2))
      (hab : a < b) (hta : t₀ ≤ a) : lensSupportProfile r a < lensSupportProfile r b := by
    have hsin_lt := Real.strictMonoOn_sin ⟨by linarith [ha.1, Real.pi_pos], ha.2⟩
      ⟨by linarith [hb.1, Real.pi_pos], hb.2⟩ hab
    rw [lensSupportProfile_of_cos_lt
      (not_le.mp (mt (hcos_iff b hb).mp (not_le.mpr (hta.trans_lt hab))))]
    rcases hta.eq_or_lt with rfl | hta_lt
    · rw [hval_t₀]; exact mul_lt_mul_of_pos_left hsin_lt hReq_pos
    · rw [lensSupportProfile_of_cos_lt (not_le.mp (mt (hcos_iff a ha).mp (not_le.mpr hta_lt)))]
      exact mul_lt_mul_of_pos_left hsin_lt hReq_pos
  intro a ha b hb hab
  rcases le_total b t₀ with hbt | htb; · exact hleft ha hb hab hbt
  rcases le_total t₀ a with hta | hat; · exact hright ha hb hab hta
  rcases hat.eq_or_lt with h1 | hat_lt; · exact hright ha hb hab h1.ge
  rcases htb.eq_or_lt with h2 | htb_lt; · exact hleft ha hb hab h2.ge
  exact (hleft ha ht₀_mem hat_lt le_rfl).trans (hright ht₀_mem hb htb_lt le_rfl)

/-- Monotonicity of `lensSupportProfile r` on `[0, π / 2]` for `0 < r ≤ 1`. -/
theorem monotoneOn_lensSupportProfile {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1) :
    MonotoneOn (lensSupportProfile r) (Icc 0 (Real.pi / 2)) := by
  rcases hr.eq_or_lt with rfl | hr1
  · intro a ha b hb _
    have hca := Real.cos_nonneg_of_mem_Icc ⟨by linarith [ha.1, Real.pi_pos], ha.2⟩
    have hcb := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hb.1, Real.pi_pos], hb.2⟩
    rw [lensSupportProfile_of_le_cos (by linarith), lensSupportProfile_of_le_cos (by linarith)]
    ring_nf; exact le_rfl
  · exact (strictMonoOn_lensSupportProfile hr0 hr1).monotoneOn

/-- If `K` is a $1$-convex body (`2 ≤ n`) containing `Metric.closedBall 0 r` (`0 < r ≤ 1`) and
`r • q.1 ∈ frontier K`, then `K ⊆ Metric.closedBall (-(1 - r) • q.1) 1`. -/
theorem subset_tangentBall_of_mem_frontier (hn : 2 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1)
    {K : ConvexBody E} (hK : IsLambdaConvexBody 1 K)
    (hball : Metric.closedBall (0 : E) r ⊆ (K : Set E)) {q : S₁}
    (hq : r • q.1 ∈ frontier (K : Set E)) :
    (K : Set E) ⊆ Metric.closedBall (-(1 - r) • q.1) 1 := by
  obtain ⟨z, hqz, hKz⟩ := hK.isGloballyLambdaConvex hn zero_lt_one (r • q.1) hq
  rw [div_one] at hqz hKz
  have hnorm_p : ‖r • q.1‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr0.le, norm_eq_of_mem_sphere q, mul_one]
  have hnorm_pz : ‖r • q.1 - z‖ = 1 := by simpa [Metric.mem_sphere, dist_eq_norm] using hqz
  have hz_eq : z = -(1 - r) • q.1 := by
    by_cases hz0 : z = 0; · subst hz0; rw [sub_zero, hnorm_p] at hnorm_pz; rw [hnorm_pz]; simp
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0; let w := -(r / ‖z‖) • z
    have hwz : ‖w - z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hKz (hball (by
      rw [Metric.mem_closedBall, dist_zero_right, show w = -(r / ‖z‖) • z from rfl, norm_smul,
        Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos hr0 hz_pos), div_mul_cancel₀ _ hz_pos.ne']))
    rw [show w - z = -((r / ‖z‖ + 1) • z) by simp only [w]; module, norm_neg, norm_smul,
      Real.norm_of_nonneg (by positivity), add_mul, div_mul_cancel₀ _ hz_pos.ne', one_mul] at hwz
    have hz_norm : ‖z‖ = 1 - r := by
      have htri : 1 ≤ r + ‖z‖ := hnorm_pz.symm ▸ (norm_sub_le _ _).trans_eq (by rw [hnorm_p])
      linarith
    have hinner : ⟪r • q.1, z⟫ = -r * (1 - r) := by
      have hsq : ‖r • q.1 - z‖ ^ 2 = 1 := by rw [hnorm_pz, one_pow]
      rw [norm_sub_sq_real, hnorm_p, hz_norm] at hsq; nlinarith
    have hdiff_sq : ‖z + (1 - r) • q.1‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, hz_norm, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hr),
        norm_eq_of_mem_sphere q, mul_one, real_inner_smul_right]
      have hq_in : ⟪z, q.1⟫ = -(1 - r) := by
        rw [real_inner_smul_left, real_inner_comm] at hinner
        exact mul_left_cancel₀ hr0.ne' (by linarith)
      rw [hq_in]; ring
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))
  rwa [← hz_eq]

/-- **Norm bound from tangent balls**: if `T ⊆ S^{n-1}` is not contained in any open hemisphere and
`K ⊆ ⋂ q ∈ T, Metric.closedBall (-(1 - r) • q.1) 1` (`r ≤ 1`), then `∀ x ∈ K, ‖x‖ ≤ √(2r - r²)`. -/
theorem norm_le_sqrt_of_subset_iInter_tangentBalls {r : ℝ} (hr : r ≤ 1) {T : Finset S₁}
    (hT : ∀ v : S₁, ¬ (T : Set S₁) ⊆ Metric.openHemisphere v.1) {K : ConvexBody E}
    (hK : (K : Set E) ⊆ ⋂ q ∈ T, Metric.closedBall (-(1 - r) • q.1) 1) {x : E} (hx : x ∈ K) :
    ‖x‖ ≤ Real.sqrt (2 * r - r ^ 2) := by
  by_cases hx0 : x = 0; · rw [hx0, norm_zero]; exact Real.sqrt_nonneg _
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  let v : S₁ := ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
      inv_mul_cancel₀ hx_pos.ne']⟩
  obtain ⟨q, hqT, hq_not⟩ := Set.not_subset.mp (hT (-v))
  rw [Metric.mem_openHemisphere, coe_neg_sphere, inner_neg_right, not_lt, neg_nonpos] at hq_not
  have hxq : 0 ≤ ⟪x, q.1⟫ := by
    have h1 : 0 ≤ ⟪q.1, ‖x‖⁻¹ • x⟫ := hq_not
    rw [real_inner_smul_right, real_inner_comm] at h1
    exact (mul_nonneg_iff_of_pos_left (inv_pos.mpr hx_pos)).mp h1
  have hxB : x ∈ Metric.closedBall (-(1 - r) • q.1) 1 := by
    have := hK hx; simp only [mem_iInter] at this; exact this q (Finset.mem_coe.mp hqT)
  have h1 : ‖x + (1 - r) • q.1‖ ≤ 1 := by
    rw [Metric.mem_closedBall, dist_eq_norm, neg_smul, sub_neg_eq_add] at hxB; exact hxB
  have hsq : ‖x + (1 - r) • q.1‖ ^ 2 ≤ 1 := by nlinarith only [h1, norm_nonneg (x + (1 - r) • q.1)]
  rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hr),
    norm_eq_of_mem_sphere q, mul_one, real_inner_smul_right] at hsq
  exact Real.le_sqrt_of_sq_le (by nlinarith [mul_nonneg (sub_nonneg.mpr hr) hxq])

/-- **Hemisphere lens-profile domination**: if `K ⊆ Metric.closedBall (-(1 - r) • e.1) 1` and
`∀ x ∈ K, ‖x‖ ≤ √(2r - r²)` (`0 < r ≤ 1`), then on the closed hemisphere `0 ≤ ⟪u.1, e.1⟫`,
`K.innerSupportFun u.1 ≤ lensSupportProfile r (Metric.sphericalDist u e)`. -/
theorem innerSupportFun_le_lensSupportProfile {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1)
    {K : ConvexBody E} {e u : S₁} (hue : 0 ≤ ⟪u.1, e.1⟫)
    (hball : (K : Set E) ⊆ Metric.closedBall (-(1 - r) • e.1) 1)
    (hnorm : ∀ x ∈ K, ‖x‖ ≤ Real.sqrt (2 * r - r ^ 2)) :
    K.innerSupportFun u.1 ≤ lensSupportProfile r (Metric.sphericalDist u e) :=
  K.innerSupportFun_le_iff.mpr fun x hx ↦
    inner_le_lensSupportProfile_of_mem_ball_of_norm_le hr0 hr hue (hball hx) (hnorm x hx)
/-- Hemisphere lens-profile domination from an intersection of tangent unit balls over a
hemisphere-blocking finite set `T`. -/
theorem innerSupportFun_le_lensSupportProfile_of_subset_iInter {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1)
    {T : Finset S₁} (hT : ∀ v : S₁, ¬ (T : Set S₁) ⊆ Metric.openHemisphere v.1) {K : ConvexBody E}
    (hK : (K : Set E) ⊆ ⋂ q ∈ T, Metric.closedBall (-(1 - r) • q.1) 1) {e u : S₁} (he : e ∈ T)
    (hue : 0 ≤ ⟪u.1, e.1⟫) :
    K.innerSupportFun u.1 ≤ lensSupportProfile r (Metric.sphericalDist u e) :=
  innerSupportFun_le_lensSupportProfile hr0 hr hue
    (fun _ hx ↦ by have := hK hx; simp only [mem_iInter] at this; exact this e he)
    (fun _ hx ↦ norm_le_sqrt_of_subset_iInter_tangentBalls hr hT hK hx)

end WithDim


/-! ### Section 8: Non-Vacuity Witness in $\mathbb{R}^2$ -/

section Witnesses

/-- Non-vacuity witness: strict increase of `lensSupportProfile (1 / 2)` from `0` to `π / 2` and
exact support evaluation on `lensBody 1 0 e (1 / 2)` in `ℝ²`. -/
theorem lensSupportProfile_finTwo_witness :
    let e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩
    let L := lensBody 1 0 e (1 / 2) zero_lt_one (by norm_num) (by norm_num)
    lensSupportProfile (1 / 2) 0 < lensSupportProfile (1 / 2) (Real.pi / 2) ∧
      L.innerSupportFun e.1 = 1 / 2 := by
  intro e L
  refine ⟨strictMonoOn_lensSupportProfile (by norm_num) (by norm_num)
    ⟨le_rfl, by positivity⟩ ⟨by positivity, le_rfl⟩ (by positivity), ?_⟩
  rw [innerSupportFun_lensBody_zero zero_lt_one (by norm_num) (by norm_num) e e,
    Metric.antipodalDist_eq_arccos_abs_inner, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere e, one_pow, abs_one, Real.arccos_one,
    lensSupportProfile_of_le_cos (by rw [Real.cos_zero]; norm_num), Real.cos_zero]
  norm_num

end Witnesses
end Papers.arxiv_2511_11901
end
