module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Ivanov, M. Konstantinov, N. Zlateva,
   "Subdifferential determination of a primal lower regular function on a Banach space",
   arXiv:2502.13466v1, https://arxiv.org/abs/2502.13466v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_13466.OneSidedDetermination

/-!
# Subdifferential Determination of Primal Lower Regular Functions
(`arXiv:2502.13466v1`, Sections 1 & 4)

Formalization of the main Banach-space subdifferential determination theorem
from M. Ivanov, M. Konstantinov, and N. Zlateva, *"Subdifferential determination of a primal lower
regular function on a Banach space"* (`arXiv:2502.13466v1`), together with an explicit
non-degenerate Banach-space witness `intended_domain_plr_determination_witness` verifying joint
satisfiability of its hypotheses.

## Main declarations

- `Papers.arxiv_2502_13466.subdifferential_determination_plr`,
  `Papers.arxiv_2502_13466.intended_domain_plr_determination_witness`.

## Source correspondence

- Theorem 2:
  `subdifferential_determination_plr`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology VariationalAnalysis PaperLib.VariationalAnalysis
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2502_13466

/-! ### Main Determination Theorem (`thm:main`) and Witness -/

section DeterminationTheorem

private lemma ereal_sub_coe_ne_bot' {a : EReal} (ha : a ≠ ⊥) (r : ℝ) :
    a - (r : EReal) ≠ ⊥ := by
  cases a with
  | bot => exact False.elim (ha rfl)
  | top => simp
  | coe x => rw [← EReal.coe_sub]; exact EReal.coe_ne_bot _

private lemma lowerSemicontinuous_sub_coe' {X : Type*} [TopologicalSpace X] {f : X → EReal}
    (hf : LowerSemicontinuous f) (a : ℝ) :
    LowerSemicontinuous (fun y ↦ f y - (a : EReal)) := by
  intro x t ht
  have heq : ∀ y : X, t < f y - (a : EReal) ↔ t + (a : EReal) < f y := fun y ↦ by
    cases t <;> cases hy : f y <;> simp [← EReal.coe_add, ← EReal.coe_sub, lt_sub_iff_add_lt]
  simp_rw [heq]
  exact hf x (t + (a : EReal)) ((heq x).1 ht)

/-- Main Theorem:
let $E$ be a real Banach space and $f, g : E \to \overline{\mathbb{R}}$ be proper and lower
semicontinuous. If
$\bar{x} \in \mathrm{plr}_{c,\delta} f \cap \mathrm{plr}_{c,\delta} g \cap \mathrm{dom}(f)$
for some $c, \delta > 0$, and $\partial f(x) = \partial g(x)$ for all
$x \in B^\circ(\bar{x}; \delta)$, then there exists a constant $a \in \mathbb{R}$ such that
$f(x) = g(x) + a$ for all $x \in B^\circ(\bar{x}; \hat{\delta})$, where
$\hat{\delta} := \min\{\delta / 2, 1 / (18c)\}$. -/
theorem subdifferential_determination_plr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f g : E → EReal} {c δ : ℝ} {xBar : E}
    (hf_prop : IsProperPotential f) (hf_lsc : LowerSemicontinuous f)
    (hg_prop : IsProperPotential g) (hg_lsc : LowerSemicontinuous g)
    (hfx : xBar ∈ plrBall f c δ) (hgx : xBar ∈ plrBall g c δ)
    (hxBar_dom : xBar ∈ effDom f)
    (heq : ∀ x ∈ Metric.ball xBar δ, clarkeRockafellarSubdiff f x = clarkeRockafellarSubdiff g x) :
    ∃ a : ℝ, ∀ x ∈ Metric.ball xBar (determRadius c δ), f x = g x + (a : EReal) := by
  have hc_pos : 0 < c := hfx.1
  have hδ_pos : 0 < δ := hfx.2.1
  have hhat_pos : 0 < determRadius c δ := determRadius_pos hc_pos hδ_pos
  have hhat_le_half : determRadius c δ ≤ δ / 2 := min_le_left _ _
  have hhat_tilt : tiltRadius c (determRadius c δ) = determRadius c δ := by
    rw [tiltRadius_def, min_eq_left]
    exact (min_le_right _ _).trans (by
      have : 0 < c := hc_pos
      rw [one_div, one_div]; exact inv_anti₀ (by positivity) (by linarith))
  have hlocal_const : ∀ x ∈ Metric.ball xBar (determRadius c δ) ∩ effDomSlope f,
      ∀ y ∈ Metric.ball x (determRadius c δ),
        (f x - g x) + g y ≤ f y ∧ (g x - f x) + f y ≤ g y := by
    intro x ⟨hx_ball, hx_sdom⟩ y hy_ball
    have hball_sub : Metric.ball x (determRadius c δ) ⊆ Metric.ball xBar δ := fun z hz ↦ by
      rw [Metric.mem_ball, dist_eq_norm] at hx_ball hz ⊢
      calc ‖z - xBar‖ = ‖(z - x) + (x - xBar)‖ := by congr 1; abel
        _ ≤ ‖z - x‖ + ‖x - xBar‖ := norm_add_le _ _
        _ < determRadius c δ + determRadius c δ := add_lt_add hz hx_ball
        _ ≤ δ := by linarith
    have hx_plr_f : x ∈ plrBall f c (determRadius c δ) :=
      plrBall_mono_ball hfx le_rfl hhat_pos hball_sub
    have hx_plr_g : x ∈ plrBall g c (determRadius c δ) :=
      plrBall_mono_ball hgx le_rfl hhat_pos hball_sub
    have hf_reg : IsFrechetRegularAt f x :=
      isFrechetRegularAt_of_mem_plrBall hfx (hball_sub (Metric.mem_ball_self hhat_pos))
    have hx_sub_f : x ∈ effDomSubdiff f :=
      (IsFrechetRegularAt.mem_effDomSlope_iff_mem_effDomSubdiff hf_prop
        (hf_lsc.lowerSemicontinuousAt x) hf_reg).1 hx_sdom
    have hx_sub_g : x ∈ effDomSubdiff g := by
      obtain ⟨p, hp⟩ := hx_sub_f
      exact ⟨p, (heq x (hball_sub (Metric.mem_ball_self hhat_pos))) ▸ hp⟩
    have hy_tilt : y ∈ Metric.ball x (tiltRadius c (determRadius c δ)) := by
      rwa [hhat_tilt]
    refine ⟨le_sub_of_clarkeRockafellarSubdiff_subset_plrBall hf_prop hf_lsc hg_prop hg_lsc
        hx_plr_f hx_plr_g hx_sub_f (fun z hz ↦ (heq z (hball_sub hz)).subset) y hy_tilt,
      le_sub_of_clarkeRockafellarSubdiff_subset_plrBall hg_prop hg_lsc hf_prop hf_lsc
        hx_plr_g hx_plr_f hx_sub_g (fun z hz ↦ (heq z (hball_sub hz)).symm.subset) y hy_tilt⟩
  obtain ⟨x₀, hx₀_sdom, hx₀_dist, _⟩ :=
    exists_near_mem_effDomSlope_of_mem_effDom hf_prop hf_lsc hxBar_dom hhat_pos
  have hx₀_ball : x₀ ∈ Metric.ball xBar (determRadius c δ) := by
    simpa [Metric.mem_ball, dist_comm] using hx₀_dist
  have hxBar_mem_x₀ : xBar ∈ Metric.ball x₀ (determRadius c δ) := by
    rw [Metric.mem_ball, dist_comm]
    exact hx₀_dist
  obtain ⟨hle₀, hge₀⟩ := hlocal_const x₀ ⟨hx₀_ball, hx₀_sdom⟩ xBar hxBar_mem_x₀
  have hx₀_fdom : x₀ ∈ effDom f := effDomSlope_subset_effDom f hx₀_sdom
  have hx₀_fbot : f x₀ ≠ ⊥ := hf_prop.ne_bot x₀
  have hx₀_gsub : x₀ ∈ effDomSubdiff g := by
    have hf_reg : IsFrechetRegularAt f x₀ := isFrechetRegularAt_of_mem_plrBall hfx
      (Metric.ball_subset_ball (hhat_le_half.trans (half_le_self hδ_pos.le)) hx₀_ball)
    obtain ⟨p, hp⟩ := (IsFrechetRegularAt.mem_effDomSlope_iff_mem_effDomSubdiff hf_prop
      (hf_lsc.lowerSemicontinuousAt x₀) hf_reg).1 hx₀_sdom
    exact ⟨p, (heq x₀ (Metric.ball_subset_ball (hhat_le_half.trans (half_le_self hδ_pos.le))
      hx₀_ball)) ▸ hp⟩
  have hx₀_gdom : x₀ ∈ effDom g := effDomSubdiff_subset_effDom g hx₀_gsub
  have hx₀_gbot : g x₀ ≠ ⊥ := hg_prop.ne_bot x₀
  have hxBar_gdom : xBar ∈ effDom g := fun htop ↦ by
    rw [htop, EReal.add_top_of_ne_bot] at hle₀
    · exact hxBar_dom (top_le_iff.1 hle₀)
    · rw [← EReal.coe_toReal hx₀_fdom hx₀_fbot, ← EReal.coe_toReal hx₀_gdom hx₀_gbot,
        ← EReal.coe_sub]
      exact EReal.coe_ne_bot _
  have hxBar_fbot : f xBar ≠ ⊥ := hf_prop.ne_bot xBar
  have hxBar_gbot : g xBar ≠ ⊥ := hg_prop.ne_bot xBar
  set a : ℝ := (f xBar).toReal - (g xBar).toReal
  have ha_eq : f xBar - g xBar = (a : EReal) := by
    rw [← EReal.coe_toReal hxBar_dom hxBar_fbot, ← EReal.coe_toReal hxBar_gdom hxBar_gbot,
      ← EReal.coe_sub]
  have hconst_sdom : ∀ x ∈ Metric.ball xBar (determRadius c δ) ∩ effDomSlope f,
      f x - g x = (a : EReal) := by
    intro x hx
    have hx_fdom : x ∈ effDom f := effDomSlope_subset_effDom f hx.2
    have hx_fbot : f x ≠ ⊥ := hf_prop.ne_bot x
    have hf_reg : IsFrechetRegularAt f x := isFrechetRegularAt_of_mem_plrBall hfx
      (Metric.ball_subset_ball (hhat_le_half.trans (half_le_self hδ_pos.le)) hx.1)
    obtain ⟨p, hp⟩ := (IsFrechetRegularAt.mem_effDomSlope_iff_mem_effDomSubdiff hf_prop
      (hf_lsc.lowerSemicontinuousAt x) hf_reg).1 hx.2
    have hp_g : p ∈ clarkeRockafellarSubdiff g x :=
      (heq x (Metric.ball_subset_ball (hhat_le_half.trans (half_le_self hδ_pos.le))
        hx.1)) ▸ hp
    have hx_gdom : x ∈ effDom g := hp_g.2.1
    have hx_gbot : g x ≠ ⊥ := hg_prop.ne_bot x
    have hxBar_x : xBar ∈ Metric.ball x (determRadius c δ) := by
      simpa [Metric.mem_ball, dist_comm] using hx.1
    obtain ⟨h1, h2⟩ := hlocal_const x hx xBar hxBar_x
    rw [← EReal.coe_toReal hx_fdom hx_fbot, ← EReal.coe_toReal hx_gdom hx_gbot,
      ← EReal.coe_toReal hxBar_dom hxBar_fbot, ← EReal.coe_toReal hxBar_gdom hxBar_gbot,
      ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    rw [← EReal.coe_toReal hx_fdom hx_fbot, ← EReal.coe_toReal hx_gdom hx_gbot,
      ← EReal.coe_toReal hxBar_dom hxBar_fbot, ← EReal.coe_toReal hxBar_gdom hxBar_gbot,
      ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff] at h2
    rw [← EReal.coe_toReal hx_fdom hx_fbot, ← EReal.coe_toReal hx_gdom hx_gbot,
      ← EReal.coe_sub, EReal.coe_eq_coe_iff]
    dsimp only [a]; linarith
  have hball_eq_on_sdom : ∀ x ∈ Metric.ball xBar (determRadius c δ) ∩ effDomSlope f,
      ∀ y ∈ Metric.ball x (determRadius c δ), f y = g y + (a : EReal) := by
    intro x hx y hy
    have hconst := hconst_sdom x hx
    obtain ⟨h1, h2⟩ := hlocal_const x hx y hy
    rw [hconst] at h1
    have hsym : g x - f x = ((-a : ℝ) : EReal) := by
      have hx_fdom : x ∈ effDom f := effDomSlope_subset_effDom f hx.2
      have hx_fbot : f x ≠ ⊥ := hf_prop.ne_bot x
      have hf_reg : IsFrechetRegularAt f x := isFrechetRegularAt_of_mem_plrBall hfx
        (Metric.ball_subset_ball (hhat_le_half.trans (half_le_self hδ_pos.le)) hx.1)
      obtain ⟨p, hp⟩ := (IsFrechetRegularAt.mem_effDomSlope_iff_mem_effDomSubdiff hf_prop
        (hf_lsc.lowerSemicontinuousAt x) hf_reg).1 hx.2
      have hp_g : p ∈ clarkeRockafellarSubdiff g x :=
        (heq x (Metric.ball_subset_ball (hhat_le_half.trans (half_le_self hδ_pos.le))
          hx.1)) ▸ hp
      have hx_gdom : x ∈ effDom g := hp_g.2.1
      have hx_gbot : g x ≠ ⊥ := hg_prop.ne_bot x
      rw [← EReal.coe_toReal hx_fdom hx_fbot, ← EReal.coe_toReal hx_gdom hx_gbot,
        ← EReal.coe_sub, EReal.coe_eq_coe_iff] at hconst
      rw [← EReal.coe_toReal hx_fdom hx_fbot, ← EReal.coe_toReal hx_gdom hx_gbot,
        ← EReal.coe_sub, EReal.coe_eq_coe_iff]
      linarith
    rw [hsym] at h2
    rcases eq_or_ne (f y) ⊤ with hfy_top | hfy_top
    · rw [hfy_top] at h2
      rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at h2
      rw [hfy_top, top_le_iff.1 h2, EReal.top_add_coe]
    · have hfy_bot : f y ≠ ⊥ := hf_prop.ne_bot y
      rcases eq_or_ne (g y) ⊤ with hgy_top | hgy_top
      · rw [hgy_top, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at h1
        exact False.elim (hfy_top (top_le_iff.1 h1))
      · have hgy_bot : g y ≠ ⊥ := hg_prop.ne_bot y
        rw [← EReal.coe_toReal hfy_top hfy_bot, ← EReal.coe_toReal hgy_top hgy_bot,
          ← EReal.coe_add, EReal.coe_le_coe_iff] at h1 h2
        rw [← EReal.coe_toReal hfy_top hfy_bot, ← EReal.coe_toReal hgy_top hgy_bot,
          ← EReal.coe_add, EReal.coe_eq_coe_iff]
        linarith
  have hcover_f : ∀ y ∈ Metric.ball xBar (determRadius c δ), y ∈ effDom f →
      f y = g y + (a : EReal) := by
    intro y hy hy_fdom
    set r : ℝ := determRadius c δ - dist y xBar
    have hr_pos : 0 < r := sub_pos.2 hy
    obtain ⟨x, hx_sdom, hx_dist, _⟩ :=
      exists_near_mem_effDomSlope_of_mem_effDom hf_prop hf_lsc hy_fdom (lt_min hr_pos hhat_pos)
    have hx_ball : x ∈ Metric.ball xBar (determRadius c δ) := by
      rw [Metric.mem_ball]
      calc dist x xBar ≤ dist x y + dist y xBar := dist_triangle _ _ _
        _ < r + dist y xBar := add_lt_add_left (hx_dist.trans_le (min_le_left _ _)) _
        _ = determRadius c δ := sub_add_cancel _ _
    have hy_x : y ∈ Metric.ball x (determRadius c δ) := by
      rw [Metric.mem_ball, dist_comm]; exact hx_dist.trans_le (min_le_right _ _)
    exact hball_eq_on_sdom x ⟨hx_ball, hx_sdom⟩ y hy_x
  have hcover_g : ∀ y ∈ Metric.ball xBar (determRadius c δ), y ∈ effDom g →
      f y = g y + (a : EReal) := by
    intro y hy hy_gdom
    set r : ℝ := determRadius c δ - dist y xBar
    have hr_pos : 0 < r := sub_pos.2 hy
    obtain ⟨x, hx_sdom_g, hx_dist, _⟩ :=
      exists_near_mem_effDomSlope_of_mem_effDom hg_prop hg_lsc hy_gdom (lt_min hr_pos hhat_pos)
    have hx_ball : x ∈ Metric.ball xBar (determRadius c δ) := by
      rw [Metric.mem_ball]
      calc dist x xBar ≤ dist x y + dist y xBar := dist_triangle _ _ _
        _ < r + dist y xBar := add_lt_add_left (hx_dist.trans_le (min_le_left _ _)) _
        _ = determRadius c δ := sub_add_cancel _ _
    have hx_ball_δ : x ∈ Metric.ball xBar δ :=
      Metric.ball_subset_ball (hhat_le_half.trans (half_le_self hδ_pos.le)) hx_ball
    have hf_reg : IsFrechetRegularAt f x := isFrechetRegularAt_of_mem_plrBall hfx hx_ball_δ
    have hg_reg : IsFrechetRegularAt g x := isFrechetRegularAt_of_mem_plrBall hgx hx_ball_δ
    have hx_gsub : x ∈ effDomSubdiff g :=
      (IsFrechetRegularAt.mem_effDomSlope_iff_mem_effDomSubdiff hg_prop
        (hg_lsc.lowerSemicontinuousAt x) hg_reg).1 hx_sdom_g
    have hx_fsub : x ∈ effDomSubdiff f := by
      obtain ⟨p, hp⟩ := hx_gsub; exact ⟨p, (heq x hx_ball_δ) ▸ hp⟩
    have hx_sdom_f : x ∈ effDomSlope f :=
      (IsFrechetRegularAt.mem_effDomSlope_iff_mem_effDomSubdiff hf_prop
        (hf_lsc.lowerSemicontinuousAt x) hf_reg).2 hx_fsub
    have hy_x : y ∈ Metric.ball x (determRadius c δ) := by
      rw [Metric.mem_ball, dist_comm]; exact hx_dist.trans_le (min_le_right _ _)
    exact hball_eq_on_sdom x ⟨hx_ball, hx_sdom_f⟩ y hy_x
  refine ⟨a, fun y hy ↦ ?_⟩
  by_cases hy_f : y ∈ effDom f
  · exact hcover_f y hy hy_f
  · by_cases hy_g : y ∈ effDom g
    · exact hcover_g y hy hy_g
    · have hfy : f y = ⊤ := not_not.1 hy_f
      have hgy : g y = ⊤ := not_not.1 hy_g
      rw [hfy, hgy, EReal.top_add_coe]

/-- Intended-domain joint-satisfiability and non-vacuity witness for
`subdifferential_determination_plr`: on any nontrivial real normed space $E$ (and in
particular any nontrivial real Banach space), the non-quadratic, non-smooth $C^{1,1}$/convex
composite functionals $f(x) := \|x\| + \frac{1}{2}\|x\|^2$ and
$g(x) := \|x\| + \frac{1}{2}\|x\|^2 - 3$ satisfy all hypotheses of
`subdifferential_determination_plr` jointly at $\bar{x} = 0$, are non-constant, and admit the
determination shift $a = 3$. -/
theorem intended_domain_plr_determination_witness (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ∃ (f g : E → EReal) (c δ : ℝ) (xBar y : E) (a : ℝ),
      y ≠ xBar ∧ f y ≠ f xBar ∧
      IsProperPotential f ∧ LowerSemicontinuous f ∧
      IsProperPotential g ∧ LowerSemicontinuous g ∧
      xBar ∈ plrBall f c δ ∧ xBar ∈ plrBall g c δ ∧ xBar ∈ effDom f ∧
      (∀ x ∈ Metric.ball xBar δ, clarkeRockafellarSubdiff f x = clarkeRockafellarSubdiff g x) ∧
      (∀ x ∈ Metric.ball xBar (determRadius c δ), f x = g x + (a : EReal)) ∧
      a = 3 := by
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  let h : E → ℝ := fun x ↦ ‖x‖ + (1 / 2) * ‖x‖ ^ 2
  have hconv : ConvexOn ℝ Set.univ h := by
    refine ⟨convex_univ, fun u _ v _ r s hr hs hrs ↦ ?_⟩
    simp only [h, smul_eq_mul]
    have hnorm : ‖r • u + s • v‖ ≤ r * ‖u‖ + s * ‖v‖ :=
      (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_of_nonneg hr,
        Real.norm_of_nonneg hs])
    have hsq : ‖r • u + s • v‖ ^ 2 ≤ (r * ‖u‖ + s * ‖v‖) ^ 2 := by
      have hnonneg : 0 ≤ ‖r • u + s • v‖ := norm_nonneg _
      nlinarith
    have hcvx : (r * ‖u‖ + s * ‖v‖) ^ 2 ≤ r * ‖u‖ ^ 2 + s * ‖v‖ ^ 2 := by
      have hrs' : s = 1 - r := by linarith
      rw [hrs']
      have : r * (1 - r) * (‖u‖ - ‖v‖) ^ 2 ≥ 0 :=
        mul_nonneg (mul_nonneg hr (by linarith)) (sq_nonneg _)
      nlinarith
    linarith
  have hcont : Continuous h :=
    continuous_norm.add (continuous_const.mul (continuous_norm.pow 2))
  let f : E → EReal := fun x ↦ (h x : EReal)
  let g : E → EReal := fun x ↦ (h x : EReal) - ((3 : ℝ) : EReal)
  have hf_prop : IsProperPotential f :=
    ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hf_lsc : LowerSemicontinuous f :=
    (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous
  have hg_prop : IsProperPotential g :=
    ⟨fun x ↦ ereal_sub_coe_ne_bot' (EReal.coe_ne_bot _) 3,
      0, by dsimp only [g]; rw [← EReal.coe_sub]; exact EReal.coe_ne_top _⟩
  have hg_lsc : LowerSemicontinuous g := lowerSemicontinuous_sub_coe' hf_lsc 3
  have hfx : (0 : E) ∈ plrBall f 1 1 := by
    refine ⟨zero_lt_one, zero_lt_one, fun x _ y _ p hp ↦ ?_⟩
    rw [clarkeRockafellarSubdiff_coe_eq_subdifferential_of_convexOn hconv hcont.continuousAt,
      TauCeti.mem_subdifferential_coe_iff] at hp
    have hsub : h x + p (y - x) ≤ h y := by simpa [evalPairing_apply] using hp y
    dsimp only [f]
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    have hq : 0 ≤ 1 * (1 + ‖p‖) * ‖y - x‖ ^ 2 := by positivity
    linarith
  have hgx : (0 : E) ∈ plrBall g 1 1 := by
    change (0 : E) ∈ plrBall (fun x ↦ f x - ((3 : ℝ) : EReal)) 1 1
    exact mem_plrBall_sub_real_const (3 : ℝ) hfx
  have heq : ∀ x ∈ Metric.ball (0 : E) 1,
      clarkeRockafellarSubdiff f x = clarkeRockafellarSubdiff g x := fun x _ ↦
    (clarkeRockafellarSubdiff_sub_real_const f 3 x).symm
  have hne : f e ≠ f 0 := by
    intro h_eq
    dsimp only [f, h] at h_eq
    rw [norm_zero, zero_pow (by norm_num), mul_zero, add_zero, EReal.coe_eq_coe_iff] at h_eq
    have he_pos : 0 < ‖e‖ := norm_pos_iff.2 he
    nlinarith [sq_nonneg ‖e‖]
  have hdeterm : ∀ x ∈ Metric.ball (0 : E) (determRadius 1 1), f x = g x + ((3 : ℝ) : EReal) := by
    intro x _
    dsimp only [f, g]
    rw [← EReal.coe_sub, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    ring
  exact ⟨f, g, 1, 1, 0, e, 3, he, hne, hf_prop, hf_lsc, hg_prop, hg_lsc, hfx, hgx,
    EReal.coe_ne_top _, heq, hdeterm, rfl⟩

end DeterminationTheorem

end Papers.arxiv_2502_13466
