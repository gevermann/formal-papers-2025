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

public import Papers.arxiv_2502_13466.SharpTilt

/-!
# One-Sided Subdifferential Inclusion Determination (`arXiv:2502.13466v1`, Section 4)

Formalization of Lemma 24 from M. Ivanov, M. Konstantinov, and N. Zlateva,
*"Subdifferential determination of a primal lower regular function on a Banach space"*
(`arXiv:2502.13466v1`): if $\bar{x} \in \mathrm{plr}_{c,\delta} f \cap \mathrm{plr}_{c,\delta} g$
with $\bar{x} \in \mathrm{dom}\,\partial f$ and $\partial f(x) \subseteq \partial g(x)$ on
$B^\circ(\bar{x}; \delta)$, then $f(x) \ge g(x) + (f(\bar{x}) - g(\bar{x}))$ for all
$x \in B^\circ(\bar{x}; \delta')$, where $\delta' := \min\{\delta, 1 / (9c)\}$.

## Main declarations

- `Papers.arxiv_2502_13466.le_sub_of_clarkeRockafellarSubdiff_subset_plrBall`.

## Source correspondence

- Lemma 24:
  `le_sub_of_clarkeRockafellarSubdiff_subset_plrBall`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology VariationalAnalysis PaperLib.VariationalAnalysis
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2502_13466

section OneSidedDetermination

private lemma ereal_sub_coe_ne_bot_det {a : EReal} (ha : a ≠ ⊥) (r : ℝ) :
    a - (r : EReal) ≠ ⊥ := by
  cases a with
  | bot => exact False.elim (ha rfl)
  | top => simp
  | coe x => rw [← EReal.coe_sub]; exact EReal.coe_ne_bot _

private lemma ereal_add_coe_ne_bot_det {a : EReal} (ha : a ≠ ⊥) (r : ℝ) :
    a + (r : EReal) ≠ ⊥ := by
  cases a with
  | bot => exact False.elim (ha rfl)
  | top => simp
  | coe x => rw [← EReal.coe_add]; exact EReal.coe_ne_bot _

private lemma lowerSemicontinuous_sub_coe_det {X : Type*} [TopologicalSpace X] {f : X → EReal}
    (hf : LowerSemicontinuous f) (a : ℝ) :
    LowerSemicontinuous (fun y ↦ f y - (a : EReal)) := by
  intro x t ht
  have heq : ∀ y : X, t < f y - (a : EReal) ↔ t + (a : EReal) < f y := fun y ↦ by
    cases t <;> cases hy : f y <;> simp [← EReal.coe_add, ← EReal.coe_sub, lt_sub_iff_add_lt]
  simp_rw [heq]
  exact hf x (t + (a : EReal)) ((heq x).1 ht)

private lemma lowerSemicontinuous_add_coe_det {X : Type*} [TopologicalSpace X] {f : X → EReal}
    {g : X → ℝ} (hf_bot : ∀ y, f y ≠ ⊥) (hf : LowerSemicontinuous f) (hg : Continuous g) :
    LowerSemicontinuous (fun x ↦ f x + (g x : EReal)) := by
  intro x a ha
  induction a with
  | bot =>
    exact Eventually.of_forall fun y ↦
      bot_lt_iff_ne_bot.2 (ereal_add_coe_ne_bot_det (hf_bot y) (g y))
  | coe r =>
    change (r : EReal) < f x + (g x : EReal) at ha
    obtain ⟨s, hs1, hs2⟩ : ∃ s : ℝ, (s : EReal) < f x ∧ r - s < g x := by
      rcases eq_or_ne (f x) ⊤ with htop | htop
      · exact ⟨r - g x + 1, htop ▸ EReal.coe_lt_top _, by linarith⟩
      · have hlt : r - g x < (f x).toReal := by
          rw [← EReal.coe_toReal htop (hf_bot x), ← EReal.coe_add, EReal.coe_lt_coe_iff] at ha
          linarith
        let s : ℝ := (r - g x + (f x).toReal) / 2
        refine ⟨s, ?_, by dsimp only [s]; linarith⟩
        rw [← EReal.coe_toReal htop (hf_bot x), EReal.coe_lt_coe_iff]
        dsimp only [s]; linarith
    have hg_ev : ∀ᶠ y in 𝓝 x, r - s < g y :=
      continuousAt_const.eventually_lt hg.continuousAt hs2
    filter_upwards [hf x s hs1, hg_ev] with y hfy hgy
    have hgy' : ((r - s : ℝ) : EReal) < (g y : EReal) := EReal.coe_lt_coe_iff.2 hgy
    calc (r : EReal) = ((s + (r - s) : ℝ) : EReal) := by ring_nf
      _ = (s : EReal) + ((r - s : ℝ) : EReal) := EReal.coe_add s (r - s)
      _ < f y + (g y : EReal) := EReal.add_lt_add hfy hgy'
  | top => exact False.elim (not_top_lt ha)

private lemma isProperPotential_pos_mul_det {X : Type*} {f : X → EReal}
    (hf : IsProperPotential f) {α : ℝ} (hα : 0 < α) :
    IsProperPotential (fun y ↦ (α : EReal) * f y) := by
  refine ⟨fun y ↦ ?_, ?_⟩
  · dsimp only
    cases hy : f y with
    | bot => exact absurd hy (hf.ne_bot y)
    | coe u => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
    | top => rw [EReal.coe_mul_top_of_pos hα]; exact top_ne_bot
  · obtain ⟨z₀, hz₀⟩ := hf.exists_ne_top
    refine ⟨z₀, ?_⟩
    dsimp only
    rw [← EReal.coe_toReal hz₀ (hf.ne_bot z₀), ← EReal.coe_mul]
    exact EReal.coe_ne_top _

private lemma lowerSemicontinuous_pos_mul_det {X : Type*} [TopologicalSpace X] {f : X → EReal}
    (hf : LowerSemicontinuous f) {α : ℝ} (hα : 0 < α) :
    LowerSemicontinuous (fun y ↦ (α : EReal) * f y) := by
  intro x t ht
  have hiff : ∀ y : X, t < (α : EReal) * f y ↔
      (if t = ⊤ then ⊤ else if t = ⊥ then ⊥ else ((t.toReal / α : ℝ) : EReal)) < f y := by
    intro y
    cases t with
    | bot =>
      simp only [↓reduceIte, bot_lt_iff_ne_bot]
      cases hy : f y <;>
        simp [EReal.coe_mul_bot_of_pos hα, EReal.coe_mul_top_of_pos hα, ← EReal.coe_mul]
    | top => simp
    | coe u =>
      simp only [EReal.coe_ne_top, ↓reduceIte, EReal.coe_ne_bot, EReal.toReal_coe]
      cases hy : f y with
      | bot => simp [EReal.coe_mul_bot_of_pos hα]
      | top => simp [EReal.coe_mul_top_of_pos hα]
      | coe v =>
        rw [← EReal.coe_mul, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff, div_lt_iff₀ hα,
          mul_comm]
  simp_rw [hiff]
  exact hf x _ ((hiff x).1 ht)

/-- One-sided determination under subdifferential inclusion:
if $\bar{x} \in \mathrm{plr}_{c,\delta} f \cap \mathrm{plr}_{c,\delta} g$ with
$\bar{x} \in \mathrm{dom}\,\partial f$ and $\partial f(x) \subseteq \partial g(x)$ for all
$x \in B^\circ(\bar{x}; \delta)$, then $f(x) \ge g(x) + (f(\bar{x}) - g(\bar{x}))$ for all
$x \in B^\circ(\bar{x}; \delta')$, where $\delta' := \min\{\delta, 1/(9c)\}$. -/
theorem le_sub_of_clarkeRockafellarSubdiff_subset_plrBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f g : E → EReal} {c δ : ℝ} {xBar : E}
    (hf_prop : IsProperPotential f) (hf_lsc : LowerSemicontinuous f)
    (hg_prop : IsProperPotential g) (hg_lsc : LowerSemicontinuous g)
    (hfx : xBar ∈ plrBall f c δ) (hgx : xBar ∈ plrBall g c δ)
    (hxBar_sub : xBar ∈ effDomSubdiff f)
    (hsub : ∀ x ∈ Metric.ball xBar δ, clarkeRockafellarSubdiff f x ⊆ clarkeRockafellarSubdiff g x) :
    ∀ x ∈ Metric.ball xBar (tiltRadius c δ), (f xBar - g xBar) + g x ≤ f x := by
  classical
  have hc_pos : 0 < c := hfx.1
  have hδ_pos : 0 < δ := hfx.2.1
  have hδ'_pos : 0 < tiltRadius c δ := tiltRadius_pos hc_pos hδ_pos
  have hfx_bot : f xBar ≠ ⊥ := hf_prop.ne_bot xBar
  have hfx_top : f xBar ≠ ⊤ := effDomSubdiff_subset_effDom f hxBar_sub
  obtain ⟨p₀, hp₀⟩ := hxBar_sub
  have hp₀_g : p₀ ∈ clarkeRockafellarSubdiff g xBar :=
    hsub xBar (Metric.mem_ball_self hδ_pos) hp₀
  have hgx_bot : g xBar ≠ ⊥ := hg_prop.ne_bot xBar
  have hgx_top : g xBar ≠ ⊤ := hp₀_g.2.1
  set a₀ : ℝ := (f xBar).toReal
  set b₀ : ℝ := (g xBar).toReal
  have ha₀ : (a₀ : EReal) = f xBar := EReal.coe_toReal hfx_top hfx_bot
  have hb₀ : (b₀ : EReal) = g xBar := EReal.coe_toReal hgx_top hgx_bot
  have hsub_eq : f xBar - g xBar = ((a₀ - b₀ : ℝ) : EReal) := by
    rw [← ha₀, ← hb₀, ← EReal.coe_sub]
  let f₀ : E → EReal := fun y ↦ f (xBar + y) - (a₀ : EReal)
  let g₀ : E → EReal := fun y ↦ g (xBar + y) - (b₀ : EReal)
  have hf₀_prop : IsProperPotential f₀ :=
    ⟨fun y ↦ ereal_sub_coe_ne_bot_det (hf_prop.ne_bot _) a₀,
      0, by simp [f₀, add_zero, ← ha₀]⟩
  have hf₀_lsc : LowerSemicontinuous f₀ :=
    lowerSemicontinuous_sub_coe_det (hf_lsc.comp (continuous_const.add continuous_id)) a₀
  have hg₀_prop : IsProperPotential g₀ :=
    ⟨fun y ↦ ereal_sub_coe_ne_bot_det (hg_prop.ne_bot _) b₀,
      0, by simp [g₀, add_zero, ← hb₀]⟩
  have hg₀_lsc : LowerSemicontinuous g₀ :=
    lowerSemicontinuous_sub_coe_det (hg_lsc.comp (continuous_const.add continuous_id)) b₀
  have hf₀_plr : (0 : E) ∈ plrBall f₀ c δ :=
    zero_mem_plrBall_shift_iff.2 (mem_plrBall_sub_real_const a₀ hfx)
  have hg₀_plr : (0 : E) ∈ plrBall g₀ c δ :=
    zero_mem_plrBall_shift_iff.2 (mem_plrBall_sub_real_const b₀ hgx)
  have hf₀_zero : f₀ 0 = 0 := by simp [f₀, add_zero, ← ha₀]
  have hg₀_zero : g₀ 0 = 0 := by simp [g₀, add_zero, ← hb₀]
  have hp₀_f₀ : p₀ ∈ clarkeRockafellarSubdiff f₀ 0 := by
    change p₀ ∈ clarkeRockafellarSubdiff (fun y ↦ f (xBar + y) - (a₀ : EReal)) 0
    rw [clarkeRockafellarSubdiff_sub_real_const, mem_clarkeRockafellarSubdiff_shift, add_zero]
    exact hp₀
  have hsub₀ : ∀ z ∈ Metric.ball (0 : E) δ,
      clarkeRockafellarSubdiff f₀ z ⊆ clarkeRockafellarSubdiff g₀ z := by
    intro z hz p hp
    have hz' : xBar + z ∈ Metric.ball xBar δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    change p ∈ clarkeRockafellarSubdiff (fun y ↦ f (xBar + y) - (a₀ : EReal)) z at hp
    rw [clarkeRockafellarSubdiff_sub_real_const, mem_clarkeRockafellarSubdiff_shift] at hp
    change p ∈ clarkeRockafellarSubdiff (fun y ↦ g (xBar + y) - (b₀ : EReal)) z
    rw [clarkeRockafellarSubdiff_sub_real_const, mem_clarkeRockafellarSubdiff_shift]
    exact hsub (xBar + z) hz' hp
  suffices hgoal : ∀ z ∈ Metric.ball (0 : E) (tiltRadius c δ), g₀ z ≤ f₀ z by
    intro x hx
    have hx' : x - xBar ∈ Metric.ball (0 : E) (tiltRadius c δ) := by
      simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hz := hgoal (x - xBar) hx'
    simp only [f₀, g₀, add_sub_cancel] at hz
    rw [hsub_eq]
    rcases eq_or_ne (f x) ⊤ with hfx' | hfx'
    · rw [hfx']; exact le_top
    · have hfx'_bot : f x ≠ ⊥ := hf_prop.ne_bot x
      rcases eq_or_ne (g x) ⊤ with hgx' | hgx'
      · rw [hgx', EReal.top_sub_coe] at hz
        exact False.elim (not_le_of_gt (EReal.coe_lt_top _) (hz.trans_eq (by
          rw [← EReal.coe_toReal hfx' hfx'_bot, ← EReal.coe_sub])))
      · have hgx'_bot : g x ≠ ⊥ := hg_prop.ne_bot x
        rw [← EReal.coe_toReal hgx' hgx'_bot, ← EReal.coe_sub, ← EReal.coe_toReal hfx' hfx'_bot,
          ← EReal.coe_sub, EReal.coe_le_coe_iff] at hz
        rw [← EReal.coe_toReal hgx' hgx'_bot, ← EReal.coe_add, ← EReal.coe_toReal hfx' hfx'_bot,
          EReal.coe_le_coe_iff]
        linarith
  intro x₀ hx₀
  rcases eq_or_ne (f₀ x₀) ⊤ with hx₀_top | hx₀_top
  · rw [hx₀_top]; exact le_top
  have hx₀_bot : f₀ x₀ ≠ ⊥ := hf₀_prop.ne_bot x₀
  have hx₀_norm : ‖x₀‖ < tiltRadius c δ := by simpa [Metric.mem_ball, dist_eq_norm] using hx₀
  obtain ⟨ν, hν_pos, hν_lt1, hν_sum⟩ : ∃ ν : ℝ, 0 < ν ∧ ν < 1 ∧ ν + ‖x₀‖ < tiltRadius c δ :=
    ⟨min (1 / 2) ((tiltRadius c δ - ‖x₀‖) / 2),
      lt_min (by norm_num) (half_pos (sub_pos.2 hx₀_norm)),
      (min_le_left _ _).trans_lt (by norm_num),
      by linarith [min_le_right (1 / 2) ((tiltRadius c δ - ‖x₀‖) / 2)]⟩
  have hslope0 : (0 : E) ∈ effDomSlope f₀ :=
    (IsFrechetRegularAt.mem_effDomSlope_iff_mem_effDomSubdiff hf₀_prop
      (hf₀_lsc.lowerSemicontinuousAt 0)
      (isFrechetRegularAt_of_mem_plrBall hf₀_plr (Metric.mem_ball_self hδ_pos))).2 ⟨p₀, hp₀_f₀⟩
  have hbound_f₀ : ∀ y ∈ Metric.ball (0 : E) (tiltRadius c δ),
      -(‖p₀‖ * tiltRadius c δ + c * (1 + ‖p₀‖) * (tiltRadius c δ) ^ 2) ≤ (f₀ y).toReal ∨
        f₀ y = ⊤ := by
    intro y hy
    rcases eq_or_ne (f₀ y) ⊤ with hy_top | hy_top
    · exact .inr hy_top
    · refine .inl ?_
      have h1 := toReal_add_sub_le_of_mem_plrBall hf₀_plr (Metric.mem_ball_self hδ_pos)
        (Metric.ball_subset_ball (tiltRadius_le_left c δ) hy) hp₀_f₀ hy_top
      rw [hf₀_zero, EReal.toReal_zero, zero_add, sub_zero] at h1
      have hy_n : ‖y‖ ≤ tiltRadius c δ :=
        (by simpa [Metric.mem_ball, dist_eq_norm] using hy : ‖y‖ < tiltRadius c δ).le
      have hp_l : -(‖p₀‖ * tiltRadius c δ) ≤ p₀ y := by
        have h := (neg_le_abs _).trans (p₀.le_opNorm y)
        nlinarith [norm_nonneg p₀]
      have hq_l : c * (1 + ‖p₀‖) * ‖y‖ ^ 2 ≤ c * (1 + ‖p₀‖) * (tiltRadius c δ) ^ 2 := by
        have : ‖y‖ ^ 2 ≤ (tiltRadius c δ) ^ 2 := by nlinarith [norm_nonneg y]
        nlinarith [mul_nonneg hc_pos.le (by positivity : 0 ≤ 1 + ‖p₀‖)]
      linarith
  set M₀ : ℝ := max 1 (‖p₀‖ * tiltRadius c δ + c * (1 + ‖p₀‖) * (tiltRadius c δ) ^ 2)
  set m₁ : ℝ := min (1 : ℝ) (ν / tiltRadius c δ)
  have hm₁_pos : 0 < m₁ := lt_min zero_lt_one (div_pos hν_pos hδ'_pos)
  set α : ℝ := min (1 / 2)
    (min (m₁ / (2 * ((localSlope f₀ 0).toReal + 1)))
      (min (ν / (2 * M₀)) (ν / (2 * (|(f₀ x₀).toReal| + 1)))))
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hα_pos : 0 < α :=
    lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hα_lt1 : α < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hα_slope : α * (localSlope f₀ 0).toReal < m₁ := by
    have h1 : α ≤ m₁ / (2 * ((localSlope f₀ 0).toReal + 1)) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have h2 : (localSlope f₀ 0).toReal < (localSlope f₀ 0).toReal + 1 := lt_add_one _
    calc α * (localSlope f₀ 0).toReal
        ≤ (m₁ / (2 * ((localSlope f₀ 0).toReal + 1))) * (localSlope f₀ 0).toReal :=
          mul_le_mul_of_nonneg_right h1 ENNReal.toReal_nonneg
      _ < (m₁ / (2 * ((localSlope f₀ 0).toReal + 1))) * ((localSlope f₀ 0).toReal + 1) :=
          mul_lt_mul_of_pos_left h2 (by positivity)
      _ = m₁ / 2 := by field_simp
      _ < m₁ := half_lt_self hm₁_pos
  have hα_low : ∀ y ∈ Metric.ball (0 : E) (tiltRadius c δ),
      ((-ν : ℝ) : EReal) < (α : EReal) * f₀ y := by
    intro y hy
    rcases hbound_f₀ y hy with _ | hy_top
    · rcases eq_or_ne (f₀ y) ⊤ with hy_top | hy_top
      · rw [hy_top, EReal.coe_mul_top_of_pos hα_pos]; exact EReal.coe_lt_top _
      have hy_bot : f₀ y ≠ ⊥ := hf₀_prop.ne_bot y
      rw [← EReal.coe_toReal hy_top hy_bot, ← EReal.coe_mul, EReal.coe_lt_coe_iff]
      have hα_M : α ≤ ν / (2 * M₀) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have hM_le : ‖p₀‖ * tiltRadius c δ + c * (1 + ‖p₀‖) * (tiltRadius c δ) ^ 2 ≤ M₀ :=
        le_max_right _ _
      have hα_prod : α * M₀ ≤ ν / 2 := by
        calc α * M₀ ≤ (ν / (2 * M₀)) * M₀ := mul_le_mul_of_nonneg_right hα_M hM₀_pos.le
          _ = ν / 2 := by field_simp [hM₀_pos.ne']
      nlinarith [half_lt_self hν_pos]
    · rw [hy_top, EReal.coe_mul_top_of_pos hα_pos]; exact EReal.coe_lt_top _
  have hα_x₀ : (α : EReal) * f₀ x₀ < (ν : EReal) := by
    rw [← EReal.coe_toReal hx₀_top hx₀_bot, ← EReal.coe_mul, EReal.coe_lt_coe_iff]
    have hα_x : α ≤ ν / (2 * (|(f₀ x₀).toReal| + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hprod : α * (|(f₀ x₀).toReal| + 1) ≤ ν / 2 := by
      calc α * (|(f₀ x₀).toReal| + 1)
          ≤ (ν / (2 * (|(f₀ x₀).toReal| + 1))) * (|(f₀ x₀).toReal| + 1) :=
            mul_le_mul_of_nonneg_right hα_x (by positivity)
        _ = ν / 2 := by field_simp
    have hle_abs : (f₀ x₀).toReal ≤ |(f₀ x₀).toReal| := le_abs_self _
    nlinarith [half_lt_self hν_pos]
  let fₐ : E → EReal := fun y ↦ (α : EReal) * f₀ y
  let gₐ : E → EReal := fun y ↦ (α : EReal) * g₀ y
  have hfₐ_prop : IsProperPotential fₐ := isProperPotential_pos_mul_det hf₀_prop hα_pos
  have hfₐ_lsc : LowerSemicontinuous fₐ := lowerSemicontinuous_pos_mul_det hf₀_lsc hα_pos
  have hgₐ_prop : IsProperPotential gₐ := isProperPotential_pos_mul_det hg₀_prop hα_pos
  have hgₐ_lsc : LowerSemicontinuous gₐ := lowerSemicontinuous_pos_mul_det hg₀_lsc hα_pos
  have hfₐ_plr : (0 : E) ∈ plrBall fₐ c δ := mem_plrBall_const_mul hf₀_plr hα_pos hα_lt1.le
  have hgₐ_plr : (0 : E) ∈ plrBall gₐ c δ := mem_plrBall_const_mul hg₀_plr hα_pos hα_lt1.le
  have hslope_fₐ_0 : localSlope fₐ 0 < ENNReal.ofReal m₁ := by
    have hloc := localSlope_const_mul hα_pos.le f₀ 0
    have hlt_real : (localSlope fₐ 0).toReal < m₁ := by
      rw [hloc, ENNReal.toReal_mul, ENNReal.toReal_ofReal hα_pos.le]; exact hα_slope
    have htop_fₐ : localSlope fₐ 0 ≠ ⊤ := by
      rw [hloc]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hslope0
    conv_lhs => rw [← ENNReal.ofReal_toReal htop_fₐ]
    exact (ENNReal.ofReal_lt_ofReal_iff hm₁_pos).2 hlt_real
  have hreg_fₐ_0 : IsFrechetRegularAt fₐ 0 :=
    isFrechetRegularAt_of_mem_plrBall hfₐ_plr (Metric.mem_ball_self hδ_pos)
  obtain ⟨p, hp_sub, hp_eq, _⟩ :=
    IsFrechetRegularAt.exists_isLeast_norm_eq_localSlope hfₐ_prop
      (hfₐ_lsc.lowerSemicontinuousAt 0) hreg_fₐ_0
      (ne_top_of_lt (hslope_fₐ_0.trans ENNReal.ofReal_lt_top))
  have hp_norm_m₁ : ‖p‖ < m₁ := by
    rw [← hp_eq]
    have htop_fₐ : localSlope fₐ 0 ≠ ⊤ := ne_top_of_lt (hslope_fₐ_0.trans ENNReal.ofReal_lt_top)
    rw [← ENNReal.ofReal_toReal htop_fₐ] at hslope_fₐ_0
    exact (ENNReal.ofReal_lt_ofReal_iff hm₁_pos).1 hslope_fₐ_0
  have hp_norm_lt1 : ‖p‖ < 1 := hp_norm_m₁.trans_le (min_le_left _ _)
  have hp_norm_div : ‖p‖ < ν / tiltRadius c δ := hp_norm_m₁.trans_le (min_le_right _ _)
  have htilt_f := plrBall_quadratic_linear_tilt hfₐ_prop hfₐ_lsc hfₐ_plr hp_sub hp_norm_lt1
  let f₁ : E → EReal := fun y ↦ fₐ y + ((-p y + 4 * ‖y‖ : ℝ) : EReal)
  let g₁ : E → EReal := fun y ↦ gₐ y + ((-p y + 4 * ‖y‖ : ℝ) : EReal)
  have hf₁_eq : f₁ = fun y ↦ fₐ y + ((-p y + 4 * ‖y - 0‖ : ℝ) : EReal) := by
    ext y; simp only [f₁, sub_zero]
  have hp_gₐ : p ∈ clarkeRockafellarSubdiff gₐ 0 := by
    change p ∈ clarkeRockafellarSubdiff (fun y ↦ (α : EReal) * g₀ y) 0
    rw [clarkeRockafellarSubdiff_const_mul hα_pos]
    change p ∈ clarkeRockafellarSubdiff (fun y ↦ (α : EReal) * f₀ y) 0 at hp_sub
    rw [clarkeRockafellarSubdiff_const_mul hα_pos] at hp_sub
    obtain ⟨q, hq, rfl⟩ := hp_sub
    exact ⟨q, hsub₀ 0 (Metric.mem_ball_self hδ_pos) hq, rfl⟩
  have htilt_g := plrBall_quadratic_linear_tilt hgₐ_prop hgₐ_lsc hgₐ_plr hp_gₐ hp_norm_lt1
  have hf₁_plr : (0 : E) ∈ plrBall f₁ (6 * c) (tiltRadius c δ) := hf₁_eq ▸ htilt_f.1
  have hf₁_min : ∀ y ∈ Metric.ball (0 : E) (tiltRadius c δ), f₁ 0 ≤ f₁ y := by
    intro y hy; simpa only [hf₁_eq] using htilt_f.2.1 y hy
  have hf₁_sharp : ∀ y ∈ Metric.ball (0 : E) (tiltRadius c δ), y ≠ 0 → 1 ≤ localSlope f₁ y := by
    intro y hy hne; simpa only [hf₁_eq] using htilt_f.2.2 y hy hne
  have hg₁_plr : (0 : E) ∈ plrBall g₁ (6 * c) (tiltRadius c δ) := by
    simpa only [show g₁ = fun y ↦ gₐ y + ((-p y + 4 * ‖y - 0‖ : ℝ) : EReal) from
      funext fun y ↦ by simp only [g₁, sub_zero]] using htilt_g.1
  have hsub_fg₁ : ∀ y ∈ Metric.ball (0 : E) δ,
      clarkeRockafellarSubdiff f₁ y ⊆ clarkeRockafellarSubdiff g₁ y := by
    intro y hy
    let h : E → ℝ := fun z ↦ -p z + 4 * ‖z‖
    have hconv : ConvexOn ℝ Set.univ h := by
      refine ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ ?_⟩
      simp only [h, smul_eq_mul, p.map_add, p.map_smul]
      have htri : ‖a • u + b • v‖ ≤ a * ‖u‖ + b * ‖v‖ :=
        (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha,
          Real.norm_of_nonneg hb])
      linarith
    have hcont : Continuous h := p.continuous.neg.add (continuous_const.mul continuous_norm)
    have hh_lip : IsLocallyLipschitzAt h y :=
      isLocallyLipschitzAt_of_convexOn_of_continuousAt hconv hcont.continuousAt
    have hh_reg : IsFrechetRegularAt (fun z ↦ (h z : EReal)) y :=
      IsFrechetRegularAt.of_convexOn hconv hcont.continuousAt
    have hf_reg : IsFrechetRegularAt fₐ y := isFrechetRegularAt_of_mem_plrBall hfₐ_plr hy
    have hg_reg : IsFrechetRegularAt gₐ y := isFrechetRegularAt_of_mem_plrBall hgₐ_plr hy
    rw [show f₁ = fun z ↦ fₐ z + (h z : EReal) from rfl,
      show g₁ = fun z ↦ gₐ z + (h z : EReal) from rfl,
      clarkeRockafellarSubdiff_add_coe_of_isFrechetRegularAt hfₐ_prop
        (hfₐ_lsc.lowerSemicontinuousAt y) hh_lip hf_reg hh_reg,
      clarkeRockafellarSubdiff_add_coe_of_isFrechetRegularAt hgₐ_prop
        (hgₐ_lsc.lowerSemicontinuousAt y) hh_lip hg_reg hh_reg]
    rintro _ ⟨q, hq, s, hs, rfl⟩
    have hq_g : q ∈ clarkeRockafellarSubdiff gₐ y := by
      change q ∈ clarkeRockafellarSubdiff (fun z ↦ (α : EReal) * g₀ z) y
      rw [clarkeRockafellarSubdiff_const_mul hα_pos]
      change q ∈ clarkeRockafellarSubdiff (fun z ↦ (α : EReal) * f₀ z) y at hq
      rw [clarkeRockafellarSubdiff_const_mul hα_pos] at hq
      obtain ⟨q₀, hq₀, rfl⟩ := hq
      exact ⟨q₀, hsub₀ y hy hq₀, rfl⟩
    exact ⟨q, hq_g, s, hs, rfl⟩
  have hslope_le₁ :
      ∀ y ∈ Metric.ball (0 : E) (tiltRadius c δ), localSlope g₁ y ≤ localSlope f₁ y := by
    intro y hy
    rcases eq_or_ne (localSlope f₁ y) ⊤ with htop | htop
    · rw [htop]; exact le_top
    · have hf₁_prop : IsProperPotential f₁ :=
        ⟨fun z ↦ ereal_add_coe_ne_bot_det (hfₐ_prop.ne_bot z) _,
          0, by simp [f₁, fₐ, hf₀_zero]⟩
      have hf₁_lsc : LowerSemicontinuous f₁ :=
        lowerSemicontinuous_add_coe_det hfₐ_prop.ne_bot hfₐ_lsc
          (p.continuous.neg.add (continuous_const.mul continuous_norm))
      have hg₁_prop : IsProperPotential g₁ :=
        ⟨fun z ↦ ereal_add_coe_ne_bot_det (hgₐ_prop.ne_bot z) _,
          0, by simp [g₁, gₐ, hg₀_zero]⟩
      have hg₁_lsc : LowerSemicontinuous g₁ :=
        lowerSemicontinuous_add_coe_det hgₐ_prop.ne_bot hgₐ_lsc
          (p.continuous.neg.add (continuous_const.mul continuous_norm))
      have hf₁_reg := isFrechetRegularAt_of_mem_plrBall hf₁_plr hy
      have hg₁_reg := isFrechetRegularAt_of_mem_plrBall hg₁_plr hy
      obtain ⟨q₀, hq₀, hq₀_eq, _⟩ :=
        IsFrechetRegularAt.exists_isLeast_norm_eq_localSlope hf₁_prop
          (hf₁_lsc.lowerSemicontinuousAt y) hf₁_reg htop
      have hq₀_g : q₀ ∈ clarkeRockafellarSubdiff g₁ y :=
        hsub_fg₁ y (Metric.ball_subset_ball (tiltRadius_le_left c δ) hy) hq₀
      have hy_gdom : y ∈ effDomSlope g₁ :=
        (IsFrechetRegularAt.mem_effDomSlope_iff_mem_effDomSubdiff hg₁_prop
          (hg₁_lsc.lowerSemicontinuousAt y) hg₁_reg).2 ⟨q₀, hq₀_g⟩
      obtain ⟨r₀, hr₀, hr₀_eq, hr₀_min⟩ :=
        IsFrechetRegularAt.exists_isLeast_norm_eq_localSlope hg₁_prop
          (hg₁_lsc.lowerSemicontinuousAt y) hg₁_reg hy_gdom
      have hreal_le : (localSlope g₁ y).toReal ≤ (localSlope f₁ y).toReal := by
        rw [hr₀_eq, hq₀_eq]; exact hr₀_min q₀ hq₀_g
      rw [← ENNReal.ofReal_toReal hy_gdom, ← ENNReal.ofReal_toReal htop]
      exact ENNReal.ofReal_le_ofReal hreal_le
  let Y : Set E := {y : E | y ∈ Metric.ball (0 : E) (tiltRadius c δ) ∧ f₁ y ≤ f₁ x₀}
  have hY_sub : Y ⊆ Metric.closedBall (0 : E) (ν + ‖x₀‖) := by
    intro y ⟨hy_ball, hy_le⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! hy_gt
    have hf₁_y_gt : (((-ν - (ν / tiltRadius c δ) * tiltRadius c δ + 4 * (ν + ‖x₀‖) : ℝ) : EReal)) <
        f₁ y := by
      have hp_y : -((ν / tiltRadius c δ) * tiltRadius c δ) < -p y := by
        have h1 : p y ≤ ‖p‖ * ‖y‖ := (Real.le_norm_self _).trans (p.le_opNorm y)
        have hy_n : ‖y‖ < tiltRadius c δ := by simpa [Metric.mem_ball, dist_eq_norm] using hy_ball
        have h2 : ‖p‖ * ‖y‖ < (ν / tiltRadius c δ) * tiltRadius c δ :=
          mul_lt_mul_of_nonneg hp_norm_div hy_n (norm_nonneg _) (norm_nonneg _)
        linarith
      have h4_y : 4 * (ν + ‖x₀‖) < 4 * ‖y‖ := by linarith
      have hfa_y : ((-ν : ℝ) : EReal) < fₐ y := hα_low y hy_ball
      dsimp only [f₁]
      rcases eq_or_ne (fₐ y) ⊤ with htop | htop
      · rw [htop, EReal.top_add_coe]; exact EReal.coe_lt_top _
      · have hbot : fₐ y ≠ ⊥ := hfₐ_prop.ne_bot y
        rw [← EReal.coe_toReal htop hbot, EReal.coe_lt_coe_iff] at hfa_y
        rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add, EReal.coe_lt_coe_iff]
        linarith
    have hf₁_x₀_lt : f₁ x₀ <
        ((ν + (ν / tiltRadius c δ) * tiltRadius c δ + 4 * ‖x₀‖ : ℝ) : EReal) := by
      have hp_x₀ : -p x₀ ≤ (ν / tiltRadius c δ) * tiltRadius c δ := by
        have h1 : -p x₀ ≤ ‖p‖ * ‖x₀‖ := (neg_le_abs _).trans (p.le_opNorm x₀)
        have h2 : ‖p‖ * ‖x₀‖ ≤ (ν / tiltRadius c δ) * tiltRadius c δ :=
          mul_le_mul hp_norm_div.le hx₀_norm.le (norm_nonneg _) (by positivity)
        linarith
      have hfx₀_bot : fₐ x₀ ≠ ⊥ := hfₐ_prop.ne_bot x₀
      have hfx₀_top : fₐ x₀ ≠ ⊤ := by
        dsimp only [fₐ]
        rw [← EReal.coe_toReal hx₀_top hx₀_bot, ← EReal.coe_mul]; exact EReal.coe_ne_top _
      have hα_x₀' : fₐ x₀ < (ν : EReal) := hα_x₀
      rw [← EReal.coe_toReal hfx₀_top hfx₀_bot, EReal.coe_lt_coe_iff] at hα_x₀'
      dsimp only [f₁]
      rw [← EReal.coe_toReal hfx₀_top hfx₀_bot, ← EReal.coe_add, EReal.coe_lt_coe_iff]
      linarith
    have hcomb := (hf₁_y_gt.trans_le hy_le).trans hf₁_x₀_lt
    rw [EReal.coe_lt_coe_iff] at hcomb
    have hdiv_eq : (ν / tiltRadius c δ) * tiltRadius c δ = ν := div_mul_cancel₀ ν hδ'_pos.ne'
    rw [hdiv_eq] at hcomb
    linarith
  have hY_closed : IsClosed Y := by
    have hsublevel : IsClosed {y : E | f₁ y ≤ f₁ x₀} :=
      (lowerSemicontinuous_add_coe_det hfₐ_prop.ne_bot hfₐ_lsc
        (p.continuous.neg.add (continuous_const.mul continuous_norm))).isClosed_preimage (f₁ x₀)
    have hinter : Y = Metric.closedBall (0 : E) (ν + ‖x₀‖) ∩ {y : E | f₁ y ≤ f₁ x₀} := by
      ext y; refine ⟨fun hy ↦ ⟨hY_sub hy, hy.2⟩, fun ⟨hy_c, hy_l⟩ ↦ ⟨?_, hy_l⟩⟩
      rw [Metric.mem_ball, dist_zero_right]
      have hy_n : ‖y‖ ≤ ν + ‖x₀‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hy_c
      exact hy_n.trans_lt hν_sum
    rw [hinter]; exact Metric.isClosed_closedBall.inter hsublevel
  have : CompleteSpace Y := hY_closed.isComplete.completeSpace_coe
  have h0_Y : (0 : E) ∈ Y := ⟨Metric.mem_ball_self hδ'_pos, hf₁_min x₀ hx₀⟩
  have hx₀_Y : x₀ ∈ Y := ⟨hx₀, le_rfl⟩
  let y₀ : Y := ⟨0, h0_Y⟩
  let fY : Y → EReal := f₁ ∘ Subtype.val
  let gY : Y → EReal := g₁ ∘ Subtype.val
  have hfY_prop : IsProperPotential fY :=
    ⟨fun y ↦ ereal_add_coe_ne_bot_det (hfₐ_prop.ne_bot y.1) _,
      y₀, by simp [fY, y₀, f₁, fₐ, hf₀_zero]⟩
  have hfY_lsc : LowerSemicontinuous fY :=
    (lowerSemicontinuous_add_coe_det hfₐ_prop.ne_bot hfₐ_lsc
      (p.continuous.neg.add (continuous_const.mul continuous_norm))).comp continuous_subtype_val
  have hgY_prop : IsProperPotential gY :=
    ⟨fun y ↦ ereal_add_coe_ne_bot_det (hgₐ_prop.ne_bot y.1) _,
      y₀, by simp [gY, y₀, g₁, gₐ, hg₀_zero]⟩
  have hgY_lsc : LowerSemicontinuous gY :=
    (lowerSemicontinuous_add_coe_det hgₐ_prop.ne_bot hgₐ_lsc
      (p.continuous.neg.add (continuous_const.mul continuous_norm))).comp continuous_subtype_val
  have hfY_slope_eq : ∀ y : Y, localSlope fY y = localSlope f₁ y.1 := fun y ↦
    localSlope_restrict_inter_sublevel_eq Metric.isOpen_ball y
  have hfY_reg : IsRegularlySloped fY (6 * c) := by
    refine ⟨by positivity, fun y hy z ↦ ?_⟩
    have hf₁_prop : IsProperPotential f₁ :=
      ⟨fun w ↦ ereal_add_coe_ne_bot_det (hfₐ_prop.ne_bot w) _,
        0, by simp [f₁, fₐ, hf₀_zero]⟩
    have hf₁_lsc : LowerSemicontinuous f₁ :=
      lowerSemicontinuous_add_coe_det hfₐ_prop.ne_bot hfₐ_lsc
        (p.continuous.neg.add (continuous_const.mul continuous_norm))
    have hy_sdom : y.1 ∈ effDomSlope f₁ := by
      change localSlope f₁ y.1 ≠ ⊤
      rw [← hfY_slope_eq y]; exact hy
    have hf₁_reg := isFrechetRegularAt_of_mem_plrBall hf₁_plr y.2.1
    obtain ⟨q₀, hq₀, hq₀_eq, _⟩ :=
      IsFrechetRegularAt.exists_isLeast_norm_eq_localSlope hf₁_prop
        (hf₁_lsc.lowerSemicontinuousAt y.1) hf₁_reg hy_sdom
    have hplr_y := hf₁_plr.2.2 y.1 y.2.1 z.1 z.2.1 q₀ hq₀
    have hneg_q : -(‖q₀‖ * dist z.1 y.1) ≤ q₀ (z.1 - y.1) := by
      rw [dist_eq_norm]
      exact neg_le.1 ((neg_le_abs (q₀ (z.1 - y.1))).trans (q₀.le_opNorm (z.1 - y.1)))
    have hy_bot : f₁ y.1 ≠ ⊥ := hq₀.1
    have hy_top : f₁ y.1 ≠ ⊤ := hq₀.2.1
    have hsub_le : f₁ y.1 + ((-(localSlope fY y).toReal * dist z y -
        6 * c * (1 + (localSlope fY y).toReal) * dist z y ^ 2 : ℝ) : EReal) ≤
        f₁ y.1 + ((q₀ (z.1 - y.1) - 6 * c * (1 + ‖q₀‖) * ‖z.1 - y.1‖ ^ 2 : ℝ) : EReal) := by
      rw [← EReal.coe_toReal hy_top hy_bot, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      rw [hfY_slope_eq y, hq₀_eq, Subtype.dist_eq, dist_eq_norm]
      rw [dist_eq_norm] at hneg_q
      linarith
    have hfinal := hsub_le.trans hplr_y
    change f₁ y.1 ≤ f₁ z.1 + (((localSlope fY y).toReal * dist z y +
      6 * c * (1 + (localSlope fY y).toReal) * dist z y ^ 2 : ℝ) : EReal)
    rcases eq_or_ne (f₁ z.1) ⊤ with hz_top | hz_top
    · rw [hz_top, EReal.top_add_coe]; exact le_top
    · have hz_bot : f₁ z.1 ≠ ⊥ := hf₁_prop.ne_bot z.1
      rw [← EReal.coe_toReal hy_top hy_bot, ← EReal.coe_toReal hz_top hz_bot,
        ← EReal.coe_add, EReal.coe_le_coe_iff] at hfinal
      rw [← EReal.coe_toReal hy_top hy_bot, ← EReal.coe_toReal hz_top hz_bot,
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
  have hfY_sharp : IsSharpMinAt fY y₀ := by
    refine ⟨fun y _ ↦ hf₁_min y.1 y.2.1, 1, zero_lt_one, fun y hy_ne ↦ ?_⟩
    rw [hfY_slope_eq y, ENNReal.ofReal_one]
    exact hf₁_sharp y.1 y.2.1 (fun h ↦ hy_ne (Subtype.ext h))
  have hle_Y : ∀ y : Y, localSlope gY y ≤ localSlope fY y := fun y ↦ by
    rw [hfY_slope_eq y]
    exact (localSlope_restrict_le g₁ Y y).trans (hslope_le₁ y.1 y.2.1)
  have hquad_Y : ∀ y ∈ effDomSlope fY, ∀ z : Y,
      gY y ≤ gY z + (((localSlope fY y).toReal * dist z y +
        6 * c * ((localSlope fY y).toReal + 1) * dist z y ^ 2 : ℝ) : EReal) := by
    intro y hy z
    have hy_fdom : y.1 ∈ effDomSlope f₁ := by
      change localSlope f₁ y.1 ≠ ⊤
      rw [← hfY_slope_eq y]; exact hy
    have hg₁_prop : IsProperPotential g₁ :=
      ⟨fun w ↦ ereal_add_coe_ne_bot_det (hgₐ_prop.ne_bot w) _,
        0, by simp [g₁, gₐ, hg₀_zero]⟩
    have hg₁_lsc : LowerSemicontinuous g₁ :=
      lowerSemicontinuous_add_coe_det hgₐ_prop.ne_bot hgₐ_lsc
        (p.continuous.neg.add (continuous_const.mul continuous_norm))
    have hf₁_prop : IsProperPotential f₁ :=
      ⟨fun w ↦ ereal_add_coe_ne_bot_det (hfₐ_prop.ne_bot w) _,
        0, by simp [f₁, fₐ, hf₀_zero]⟩
    have hf₁_lsc : LowerSemicontinuous f₁ :=
      lowerSemicontinuous_add_coe_det hfₐ_prop.ne_bot hfₐ_lsc
        (p.continuous.neg.add (continuous_const.mul continuous_norm))
    have hf₁_reg := isFrechetRegularAt_of_mem_plrBall hf₁_plr y.2.1
    have hg₁_reg := isFrechetRegularAt_of_mem_plrBall hg₁_plr y.2.1
    obtain ⟨q₀, hq₀, hq₀_eq, _⟩ :=
      IsFrechetRegularAt.exists_isLeast_norm_eq_localSlope hf₁_prop
        (hf₁_lsc.lowerSemicontinuousAt y.1) hf₁_reg hy_fdom
    have hq₀_g : q₀ ∈ clarkeRockafellarSubdiff g₁ y.1 :=
      hsub_fg₁ y.1 (Metric.ball_subset_ball (tiltRadius_le_left c δ) y.2.1) hq₀
    have hy_gdom : y.1 ∈ effDomSlope g₁ :=
      (IsFrechetRegularAt.mem_effDomSlope_iff_mem_effDomSubdiff hg₁_prop
        (hg₁_lsc.lowerSemicontinuousAt y.1) hg₁_reg).2 ⟨q₀, hq₀_g⟩
    obtain ⟨r₀, hr₀, hr₀_eq, hr₀_min⟩ :=
      IsFrechetRegularAt.exists_isLeast_norm_eq_localSlope hg₁_prop
        (hg₁_lsc.lowerSemicontinuousAt y.1) hg₁_reg hy_gdom
    have hr₀_le_f : ‖r₀‖ ≤ (localSlope fY y).toReal := by
      rw [hfY_slope_eq y, hq₀_eq]; exact hr₀_min q₀ hq₀_g
    have hplr_y := hg₁_plr.2.2 y.1 y.2.1 z.1 z.2.1 r₀ hr₀
    have hneg_r : -(‖r₀‖ * ‖z.1 - y.1‖) ≤ r₀ (z.1 - y.1) :=
      neg_le.1 ((neg_le_abs (r₀ (z.1 - y.1))).trans (r₀.le_opNorm (z.1 - y.1)))
    have hy_bot : g₁ y.1 ≠ ⊥ := hr₀.1
    have hy_top : g₁ y.1 ≠ ⊤ := hr₀.2.1
    have hsub_le : g₁ y.1 + ((-(localSlope fY y).toReal * dist z y -
        6 * c * ((localSlope fY y).toReal + 1) * dist z y ^ 2 : ℝ) : EReal) ≤
        g₁ y.1 + ((r₀ (z.1 - y.1) - 6 * c * (1 + ‖r₀‖) * ‖z.1 - y.1‖ ^ 2 : ℝ) : EReal) := by
      rw [← EReal.coe_toReal hy_top hy_bot, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      rw [Subtype.dist_eq, dist_eq_norm]
      have h1 : ‖r₀‖ * ‖z.1 - y.1‖ ≤ (localSlope fY y).toReal * ‖z.1 - y.1‖ :=
        mul_le_mul_of_nonneg_right hr₀_le_f (norm_nonneg _)
      have h2 : 6 * c * (1 + ‖r₀‖) * ‖z.1 - y.1‖ ^ 2 ≤
          6 * c * ((localSlope fY y).toReal + 1) * ‖z.1 - y.1‖ ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) (by linarith : 0 ≤ 6 * c)) (sq_nonneg _)
      linarith
    have hfinal := hsub_le.trans hplr_y
    change g₁ y.1 ≤ g₁ z.1 + (((localSlope fY y).toReal * dist z y +
      6 * c * ((localSlope fY y).toReal + 1) * dist z y ^ 2 : ℝ) : EReal)
    rcases eq_or_ne (g₁ z.1) ⊤ with hz_top | hz_top
    · rw [hz_top, EReal.top_add_coe]; exact le_top
    · have hz_bot : g₁ z.1 ≠ ⊥ := hg₁_prop.ne_bot z.1
      rw [← EReal.coe_toReal hy_top hy_bot, ← EReal.coe_toReal hz_top hz_bot,
        ← EReal.coe_add, EReal.coe_le_coe_iff] at hfinal
      rw [← EReal.coe_toReal hy_top hy_bot, ← EReal.coe_toReal hz_top hz_bot,
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
  have hmain := weak_slope_determination hfY_prop hfY_lsc hgY_prop hgY_lsc hfY_reg hfY_sharp hle_Y
    hquad_Y ⟨x₀, hx₀_Y⟩
  have hfY_y₀ : fY y₀ = 0 := by simp [fY, y₀, f₁, fₐ, hf₀_zero]
  have hgY_y₀ : gY y₀ = 0 := by simp [gY, y₀, g₁, gₐ, hg₀_zero]
  rw [hfY_y₀, hgY_y₀, sub_zero, zero_add] at hmain
  change g₁ x₀ ≤ f₁ x₀ at hmain
  rcases eq_or_ne (g₀ x₀) ⊤ with hgx₀_top | hgx₀_top
  · have hfa_top : fₐ x₀ ≠ ⊤ := by
      dsimp only [fₐ]
      rw [← EReal.coe_toReal hx₀_top hx₀_bot, ← EReal.coe_mul]; exact EReal.coe_ne_top _
    have hga_top : gₐ x₀ = ⊤ := by
      dsimp only [gₐ]; rw [hgx₀_top, EReal.coe_mul_top_of_pos hα_pos]
    simp only [g₁, hga_top, EReal.top_add_coe] at hmain
    have hfx₁_top : f₁ x₀ = ⊤ := top_le_iff.1 hmain
    simp only [f₁] at hfx₁_top
    exact False.elim (EReal.add_ne_top hfa_top (EReal.coe_ne_top _) hfx₁_top)
  · have hgx₀_bot : g₀ x₀ ≠ ⊥ := hg₀_prop.ne_bot x₀
    dsimp only [f₁, g₁, fₐ, gₐ] at hmain
    rw [← EReal.coe_toReal hx₀_top hx₀_bot, ← EReal.coe_toReal hgx₀_top hgx₀_bot,
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hmain
    rw [← EReal.coe_toReal hx₀_top hx₀_bot, ← EReal.coe_toReal hgx₀_top hgx₀_bot,
      EReal.coe_le_coe_iff]
    exact le_of_mul_le_mul_left (by linarith : α * (g₀ x₀).toReal ≤ α * (f₀ x₀).toReal) hα_pos

end OneSidedDetermination

end Papers.arxiv_2502_13466
