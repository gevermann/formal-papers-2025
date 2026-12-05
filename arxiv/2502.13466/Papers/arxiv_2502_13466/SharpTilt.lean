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

public import Papers.arxiv_2502_13466.LongOrbitDetermination
public import Papers.arxiv_2502_13466.PrimalLowerRegular

/-!
# Quantitative Radii and Sharp Quadratic-Linear Tilt (`arXiv:2502.13466v1`, Sections 1 & 4)

Radii definitions, shifted-norm subgradient identities, and the sharp quadratic-linear tilt lemma
from M. Ivanov, M. Konstantinov, and N. Zlateva, *"Subdifferential determination of a primal lower
regular function on a Banach space"* (`arXiv:2502.13466v1`):

1. **Quantitative radii**: `tiltRadius` ($\delta' := \min\{\delta, 1 / (9c)\}$) and
   `determRadius` ($\hat{\delta} := \min\{\delta / 2, 1 / (18c)\} = \delta' / 2$).
2. **Shifted-norm subgradients & sharp linear-norm tilt**:
   `plrBall_quadratic_linear_tilt` proving that for $\bar{x} \in \mathrm{plr}_{c,\delta} f$ and
   $p \in \partial f(\bar{x})$ with $\|p\| < 1$, the tilted functional
   $f_1(x) := f(x) - p(x) + 4\|x - \bar{x}\|$ belongs to
   $\mathrm{plr}_{6c, \min\{\delta, 1/(9c)\}}$, attains a minimum on
   $B^\circ(\bar{x}; \delta')$ at $\bar{x}$, and satisfies $|\nabla f_1|(x) \ge 1$ on
   $B^\circ(\bar{x}; \delta') \setminus \{\bar{x}\}$.

## Main declarations

- `Papers.arxiv_2502_13466.tiltRadius`,
  `Papers.arxiv_2502_13466.determRadius`,
  `Papers.arxiv_2502_13466.determRadius_eq_half_tiltRadius`,
  `Papers.arxiv_2502_13466.plrBall_quadratic_linear_tilt`.

## Source correspondence

- Equation: `determRadius`, `determRadius_eq_half_tiltRadius`.
- Lemma 23:
  `tiltRadius`, `plrBall_quadratic_linear_tilt`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology VariationalAnalysis PaperLib.VariationalAnalysis
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2502_13466

/-! ### Quantitative Radii and Norm Subgradients -/

section RadiiAndNormSubgradients

/-- The sharp-tilt radius $\delta' := \min\{\delta, 1 / (9c)\}$. -/
noncomputable def tiltRadius (c δ : ℝ) : ℝ := min δ (1 / (9 * c))

/-- Definitional unfolding of `tiltRadius`. -/
theorem tiltRadius_def (c δ : ℝ) : tiltRadius c δ = min δ (1 / (9 * c)) := rfl

/-- The sharp-tilt radius $\delta' := \min\{\delta, 1 / (9c)\}$ is at most $\delta$. -/
theorem tiltRadius_le_left (c δ : ℝ) : tiltRadius c δ ≤ δ := min_le_left _ _

/-- The sharp-tilt radius $\delta' := \min\{\delta, 1 / (9c)\}$ is at most $1 / (9c)$. -/
theorem tiltRadius_le_right (c δ : ℝ) : tiltRadius c δ ≤ 1 / (9 * c) := min_le_right _ _

/-- Positivity of `tiltRadius` when $c, \delta > 0$. -/
theorem tiltRadius_pos {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) : 0 < tiltRadius c δ :=
  lt_min hδ (by positivity)

/-- The main determination radius $\hat{\delta} := \min\{\delta / 2, 1 / (18c)\}$. -/
noncomputable def determRadius (c δ : ℝ) : ℝ := min (δ / 2) (1 / (18 * c))

/-- Definitional unfolding of `determRadius`. -/
theorem determRadius_def (c δ : ℝ) : determRadius c δ = min (δ / 2) (1 / (18 * c)) := rfl

/-- Relationship $\hat{\delta} = \delta' / 2$ between `determRadius` and `tiltRadius`. -/
theorem determRadius_eq_half_tiltRadius (c δ : ℝ) :
    determRadius c δ = tiltRadius c δ / 2 := by
  dsimp only [determRadius, tiltRadius]
  rw [show (1 : ℝ) / (18 * c) = (1 / (9 * c)) / 2 by ring,
    min_div_div_right (by norm_num : (0 : ℝ) ≤ 2) δ (1 / (9 * c))]

/-- Positivity of `determRadius` when $c, \delta > 0$. -/
theorem determRadius_pos {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) : 0 < determRadius c δ :=
  lt_min (half_pos hδ) (by positivity)

/-- Subdifferential identity for the shifted-norm penalty $x \mapsto 4\|x - \bar{x}\|$ away from
$\bar{x}$: every $r \in \partial(4\|\cdot - \bar{x}\|)(x)$ ($x \neq \bar{x}$) satisfies
$\|r\| = 4$ and $r(\bar{x} - x) = -4\|\bar{x} - x\|$. -/
private lemma four_norm_sub_subdiff_props {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {xBar x : E} (hx : x ≠ xBar) {r : E →L[ℝ] ℝ}
    (hr : r ∈ clarkeRockafellarSubdiff (fun z ↦ ((4 * ‖z - xBar‖ : ℝ) : EReal)) x) :
    ‖r‖ = 4 ∧ r (xBar - x) = -4 * ‖xBar - x‖ := by
  have hconv : ConvexOn ℝ Set.univ (fun z : E ↦ 4 * ‖z - xBar‖) := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hvec : a • u + b • v - xBar = a • (u - xBar) + b • (v - xBar) := by
      have hsum : a • xBar + b • xBar = xBar := by rw [← add_smul, hab, one_smul]
      calc a • u + b • v - xBar = a • u + b • v - (a • xBar + b • xBar) := by rw [hsum]
        _ = a • (u - xBar) + b • (v - xBar) := by rw [smul_sub, smul_sub]; abel
    rw [hvec]
    calc 4 * ‖a • (u - xBar) + b • (v - xBar)‖
        ≤ 4 * (‖a • (u - xBar)‖ + ‖b • (v - xBar)‖) := by gcongr; exact norm_add_le _ _
      _ = a * (4 * ‖u - xBar‖) + b * (4 * ‖v - xBar‖) := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]; ring
  have hcont : Continuous (fun z : E ↦ 4 * ‖z - xBar‖) :=
    continuous_const.mul (continuous_norm.comp (continuous_id.sub continuous_const))
  rw [clarkeRockafellarSubdiff_coe_eq_subdifferential_of_convexOn hconv hcont.continuousAt,
    TauCeti.mem_subdifferential_coe_iff] at hr
  have hx_diff_pos : 0 < ‖x - xBar‖ := norm_pos_iff.2 (sub_ne_zero.2 hx)
  have h_upper : r (x - xBar) ≤ 4 * ‖x - xBar‖ := by
    have h2 := hr ((2 : ℝ) • x - xBar)
    simp only [evalPairing_apply] at h2
    have h2_vec : (2 : ℝ) • x - xBar - x = x - xBar := by
      rw [two_smul]; abel
    have h2_norm : ‖(2 : ℝ) • x - xBar - xBar‖ = 2 * ‖x - xBar‖ := by
      rw [show (2 : ℝ) • x - xBar - xBar = (2 : ℝ) • (x - xBar) by module,
        norm_smul, Real.norm_of_nonneg (by norm_num)]
    rw [h2_vec, h2_norm] at h2
    linarith
  have h_lower : 4 * ‖x - xBar‖ ≤ r (x - xBar) := by
    have h1 := hr xBar
    simp only [evalPairing_apply, sub_self, norm_zero, mul_zero] at h1
    have h1_vec : r (xBar - x) = -r (x - xBar) := by rw [← neg_sub x xBar, r.map_neg]
    linarith
  have hr_eq : r (x - xBar) = 4 * ‖x - xBar‖ := le_antisymm h_upper h_lower
  have hr_neg : r (xBar - x) = -4 * ‖xBar - x‖ := by
    rw [← neg_sub x xBar, r.map_neg, hr_eq, norm_neg]; ring
  have hr_le : ‖r‖ ≤ 4 := by
    refine ContinuousLinearMap.opNorm_le_bound r (by norm_num) fun w ↦ ?_
    have hw : r w ≤ 4 * ‖w‖ := by
      have h := hr (x + w)
      simp only [evalPairing_apply, add_sub_cancel_left, add_sub_right_comm] at h
      have htri : ‖(x - xBar) + w‖ - ‖x - xBar‖ ≤ ‖w‖ := by
        linarith [norm_add_le (x - xBar) w]
      linarith
    have hw_neg : -r w ≤ 4 * ‖w‖ := by
      have hneg := hr (x - w)
      simp only [evalPairing_apply, sub_sub_cancel_left, r.map_neg] at hneg
      have htri : ‖(x - w) - xBar‖ - ‖x - xBar‖ ≤ ‖w‖ := by
        rw [show (x - w) - xBar = (x - xBar) + (-w) by abel]
        linarith [norm_add_le (x - xBar) (-w), norm_neg w]
      linarith
    rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, hw⟩
  have hr_ge : 4 ≤ ‖r‖ := by
    have hnorm := (Real.le_norm_self (r (x - xBar))).trans (r.le_opNorm (x - xBar))
    rw [hr_eq] at hnorm
    exact le_of_mul_le_mul_right hnorm hx_diff_pos
  exact ⟨le_antisymm hr_le hr_ge, hr_neg⟩

end RadiiAndNormSubgradients

/-! ### Sharp Quadratic-Linear Tilt (`lem:plr-to-sharp`) -/

section SharpTilt

private lemma ereal_add_coe_ne_bot_tilt {a : EReal} (ha : a ≠ ⊥) (r : ℝ) :
    a + (r : EReal) ≠ ⊥ := by
  cases a with
  | bot => exact False.elim (ha rfl)
  | top => simp
  | coe x => rw [← EReal.coe_add]; exact EReal.coe_ne_bot _

private lemma lowerSemicontinuous_add_coe_tilt {X : Type*} [TopologicalSpace X] {f : X → EReal}
    {g : X → ℝ} (hf_bot : ∀ y, f y ≠ ⊥) (hf : LowerSemicontinuous f) (hg : Continuous g) :
    LowerSemicontinuous (fun x ↦ f x + (g x : EReal)) := by
  intro x a ha
  induction a with
  | bot =>
    exact Eventually.of_forall fun y ↦
      bot_lt_iff_ne_bot.2 (ereal_add_coe_ne_bot_tilt (hf_bot y) (g y))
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

/-- Sharp quadratic-linear tilt: if
$\bar{x} \in \mathrm{plr}_{c,\delta} f$ and $p \in \partial f(\bar{x})$ with $\|p\| < 1$, then
$f_1(x) := f(x) - p(x) + 4\|x - \bar{x}\|$ satisfies:
1. $\bar{x} \in \mathrm{plr}_{6c, \delta'} f_1$ with $\delta' := \min\{\delta, 1/(9c)\}$;
2. $f_1(\bar{x}) \le f_1(x)$ for all $x \in B^\circ(\bar{x}; \delta')$;
3. $|\nabla f_1|(x) \ge 1$ for all $x \in B^\circ(\bar{x}; \delta') \setminus \{\bar{x}\}$. -/
theorem plrBall_quadratic_linear_tilt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EReal} {c δ : ℝ} {xBar : E} {p : E →L[ℝ] ℝ}
    (hf_prop : IsProperPotential f) (hf_lsc : LowerSemicontinuous f)
    (hxBar : xBar ∈ plrBall f c δ) (hp : p ∈ clarkeRockafellarSubdiff f xBar)
    (hp_norm : ‖p‖ < 1) :
    let f₁ : E → EReal := fun x ↦ f x + ((-p x + 4 * ‖x - xBar‖ : ℝ) : EReal)
    xBar ∈ plrBall f₁ (6 * c) (tiltRadius c δ) ∧
      (∀ x ∈ Metric.ball xBar (tiltRadius c δ), f₁ xBar ≤ f₁ x) ∧
      (∀ x ∈ Metric.ball xBar (tiltRadius c δ), x ≠ xBar → 1 ≤ localSlope f₁ x) := by
  intro f₁
  set h : E → ℝ := fun x ↦ -p x + 4 * ‖x - xBar‖
  have hconv : ConvexOn ℝ Set.univ h := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    simp only [h, smul_eq_mul, p.map_add, p.map_smul]
    have hvec : a • u + b • v - xBar = a • (u - xBar) + b • (v - xBar) := by
      have hsum : a • xBar + b • xBar = xBar := by rw [← add_smul, hab, one_smul]
      calc a • u + b • v - xBar = a • u + b • v - (a • xBar + b • xBar) := by rw [hsum]
        _ = a • (u - xBar) + b • (v - xBar) := by rw [smul_sub, smul_sub]; abel
    rw [hvec]
    have htri : ‖a • (u - xBar) + b • (v - xBar)‖ ≤ a * ‖u - xBar‖ + b * ‖v - xBar‖ := by
      calc ‖a • (u - xBar) + b • (v - xBar)‖ ≤ ‖a • (u - xBar)‖ + ‖b • (v - xBar)‖ :=
            norm_add_le _ _
        _ = a * ‖u - xBar‖ + b * ‖v - xBar‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    linarith
  have hcont : Continuous h :=
    p.continuous.neg.add
      (continuous_const.mul (continuous_norm.comp (continuous_id.sub continuous_const)))
  have hlip_h : setLip h (Metric.ball xBar δ) ≤ ENNReal.ofReal 5 := by
    refine setLip_le_of_forall_dist_le (by norm_num) fun y _ z _ ↦ ?_
    rw [Real.dist_eq, dist_eq_norm]
    have hdiff : h z - h y = -p (z - y) + 4 * (‖z - xBar‖ - ‖y - xBar‖) := by
      dsimp only [h]; rw [p.map_sub]; ring
    rw [hdiff]
    have h1 : |-p (z - y)| ≤ ‖p‖ * ‖z - y‖ := by
      rw [abs_neg, ← Real.norm_eq_abs]; exact p.le_opNorm (z - y)
    have h2 : |4 * (‖z - xBar‖ - ‖y - xBar‖)| ≤ 4 * ‖z - y‖ := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (z - xBar) (y - xBar)
    calc |-p (z - y) + 4 * (‖z - xBar‖ - ‖y - xBar‖)|
        ≤ |-p (z - y)| + |4 * (‖z - xBar‖ - ‖y - xBar‖)| := abs_add_le _ _
      _ ≤ (‖p‖ + 4) * ‖z - y‖ := by linarith
      _ ≤ 5 * ‖z - y‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hf₁_plr_δ : xBar ∈ plrBall f₁ (6 * c) δ := by
    have hres := mem_plrBall_add_convex hf_prop hf_lsc hconv hcont hxBar (by norm_num : (0 : ℝ) ≤ 5)
      hlip_h
    simpa only [show c * (5 + 1) = 6 * c by ring] using hres
  have hδ'_pos : 0 < tiltRadius c δ := tiltRadius_pos hxBar.1 hxBar.2.1
  have hf₁_plr : xBar ∈ plrBall f₁ (6 * c) (tiltRadius c δ) :=
    plrBall_mono hf₁_plr_δ le_rfl hδ'_pos (tiltRadius_le_left c δ)
  have hf₁_min : ∀ x ∈ Metric.ball xBar (tiltRadius c δ), f₁ xBar ≤ f₁ x := by
    intro x hx
    have hx_δ : x ∈ Metric.ball xBar δ := Metric.ball_subset_ball (tiltRadius_le_left c δ) hx
    have hxBar_δ : xBar ∈ Metric.ball xBar δ := Metric.mem_ball_self hxBar.2.1
    have hx_bot : f xBar ≠ ⊥ := hp.1
    have hx_top : f xBar ≠ ⊤ := hp.2.1
    have hplr := hxBar.2.2 xBar hxBar_δ x hx_δ p hp
    rcases eq_or_ne (f x) ⊤ with hfx_top | hfx_top
    · simp only [f₁, hfx_top, EReal.top_add_coe]; exact le_top
    · have hfx_bot : f x ≠ ⊥ := hf_prop.ne_bot x
      rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_toReal hfx_top hfx_bot, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hplr
      have hdist : ‖x - xBar‖ < tiltRadius c δ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hx
      have hcd : c * ‖x - xBar‖ < 1 / 9 := by
        have h1 : ‖x - xBar‖ < 1 / (9 * c) := hdist.trans_le (tiltRadius_le_right c δ)
        have h2 := mul_lt_mul_of_pos_left h1 hxBar.1
        rwa [show c * (1 / (9 * c)) = 1 / 9 by field_simp [hxBar.1.ne']] at h2
      have h_quad : c * (1 + ‖p‖) * ‖x - xBar‖ ^ 2 ≤ 2 * c * ‖x - xBar‖ ^ 2 := by
        have h1 : 1 + ‖p‖ ≤ 2 := by linarith
        have hn : 0 ≤ c * ‖x - xBar‖ ^ 2 := mul_nonneg hxBar.1.le (sq_nonneg _)
        nlinarith
      have h_rem : 0 ≤ 2 * ‖x - xBar‖ * (2 - c * ‖x - xBar‖) := by
        have h2 : 0 ≤ 2 - c * ‖x - xBar‖ := by linarith
        positivity
      dsimp only [f₁]
      conv_lhs => rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_add]
      conv_rhs => rw [← EReal.coe_toReal hfx_top hfx_bot, ← EReal.coe_add]
      rw [EReal.coe_le_coe_iff, sub_self, norm_zero, mul_zero, add_zero]
      have hp_sub : p (x - xBar) = p x - p xBar := p.map_sub x xBar
      linarith
  have hf₁_slope : ∀ x ∈ Metric.ball xBar (tiltRadius c δ), x ≠ xBar → 1 ≤ localSlope f₁ x := by
    intro x hx hx_ne
    by_contra! hlt
    have hf₁_prop : IsProperPotential f₁ :=
      ⟨fun z ↦ ereal_add_coe_ne_bot_tilt (hf_prop.ne_bot z) _,
        xBar, EReal.add_ne_top hp.2.1 (EReal.coe_ne_top _)⟩
    have hf₁_lsc : LowerSemicontinuous f₁ :=
      lowerSemicontinuous_add_coe_tilt hf_prop.ne_bot hf_lsc hcont
    have hx_sdom : x ∈ effDomSlope f₁ := ne_top_of_lt (hlt.trans ENNReal.one_lt_top)
    have hf₁_reg : IsFrechetRegularAt f₁ x := isFrechetRegularAt_of_mem_plrBall hf₁_plr hx
    obtain ⟨ξ, hξ, hξ_eq, _⟩ :=
      IsFrechetRegularAt.exists_isLeast_norm_eq_localSlope hf₁_prop
        (hf₁_lsc.lowerSemicontinuousAt x) hf₁_reg hx_sdom
    have hξ_norm : ‖ξ‖ < 1 := by
      rw [← hξ_eq]
      exact (ENNReal.toReal_strict_mono ENNReal.one_ne_top hlt).trans_eq ENNReal.toReal_one
    have hf_reg : IsFrechetRegularAt f x :=
      isFrechetRegularAt_of_mem_plrBall hxBar (Metric.ball_subset_ball (tiltRadius_le_left c δ) hx)
    have hh_lip : IsLocallyLipschitzAt h x :=
      isLocallyLipschitzAt_of_convexOn_of_continuousAt hconv hcont.continuousAt
    have hh_reg : IsFrechetRegularAt (fun z ↦ (h z : EReal)) x :=
      IsFrechetRegularAt.of_convexOn hconv hcont.continuousAt
    rw [show f₁ = fun z ↦ f z + (h z : EReal) from rfl,
      clarkeRockafellarSubdiff_add_coe_of_isFrechetRegularAt hf_prop
        (hf_lsc.lowerSemicontinuousAt x) hh_lip hf_reg hh_reg] at hξ
    obtain ⟨q, hq, s, hs, hξ_sum⟩ := hξ
    have hconv1 : ConvexOn ℝ Set.univ (fun z : E ↦ -p z) :=
      ((-p).toLinearMap).convexOn convex_univ
    have hcont1 : Continuous (fun z : E ↦ -p z) := p.continuous.neg
    have hconv2 : ConvexOn ℝ Set.univ (fun z : E ↦ 4 * ‖z - xBar‖) := by
      refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul]
      have hvec : a • u + b • v - xBar = a • (u - xBar) + b • (v - xBar) := by
        have hsum : a • xBar + b • xBar = xBar := by rw [← add_smul, hab, one_smul]
        calc a • u + b • v - xBar = a • u + b • v - (a • xBar + b • xBar) := by rw [hsum]
          _ = a • (u - xBar) + b • (v - xBar) := by rw [smul_sub, smul_sub]; abel
      rw [hvec]
      calc 4 * ‖a • (u - xBar) + b • (v - xBar)‖
          ≤ 4 * (‖a • (u - xBar)‖ + ‖b • (v - xBar)‖) := by gcongr; exact norm_add_le _ _
        _ = a * (4 * ‖u - xBar‖) + b * (4 * ‖v - xBar‖) := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]; ring
    have hcont2 : Continuous (fun z : E ↦ 4 * ‖z - xBar‖) :=
      continuous_const.mul (continuous_norm.comp (continuous_id.sub continuous_const))
    have hs' : s ∈ clarkeRockafellarSubdiff
        (fun z ↦ ((-p z : ℝ) : EReal) + ((4 * ‖z - xBar‖ : ℝ) : EReal)) x := by
      simpa only [← EReal.coe_add] using hs
    rw [clarkeRockafellarSubdiff_add_coe_of_isFrechetRegularAt
      ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
      ((continuous_coe_real_ereal.comp hcont1).continuousAt.lowerSemicontinuousAt)
      (isLocallyLipschitzAt_of_convexOn_of_continuousAt hconv2 hcont2.continuousAt)
      (IsFrechetRegularAt.of_convexOn hconv1 hcont1.continuousAt)
      (IsFrechetRegularAt.of_convexOn hconv2 hcont2.continuousAt)] at hs'
    obtain ⟨s₁, hs₁, r, hr, hs_sum⟩ := hs'
    have hs₁_eq : s₁ = -p := by
      rw [clarkeRockafellarSubdiff_coe_eq_subdifferential_of_convexOn hconv1 hcont1.continuousAt,
        TauCeti.mem_subdifferential_coe_iff] at hs₁
      ext w
      have hpos := hs₁ (x + w)
      have hneg := hs₁ (x - w)
      simp only [evalPairing_apply, add_sub_cancel_left, sub_sub_cancel_left, map_add, map_sub,
        neg_add_rev, neg_sub] at hpos hneg
      have h1 : s₁ w ≤ -p w := by linarith
      have h2 : -s₁ w ≤ p w := by
        have := hneg; rw [s₁.map_neg] at this; linarith
      simp only [neg_apply]; linarith
    obtain ⟨hr_norm, hr_val⟩ := four_norm_sub_subdiff_props hx_ne hr
    have hq_eq : q = ξ + p - r := by
      have h1 : s₁ + r = s := hs_sum
      have h2 : q + s = ξ := hξ_sum
      rw [hs₁_eq] at h1
      rw [← h2, ← h1]
      abel
    have hq_norm : ‖q‖ ≤ 6 := by
      rw [hq_eq]
      calc ‖ξ + p - r‖ ≤ ‖ξ + p‖ + ‖r‖ := norm_sub_le _ _
        _ ≤ (‖ξ‖ + ‖p‖) + ‖r‖ := add_le_add (norm_add_le _ _) le_rfl
        _ ≤ 6 := by linarith
    have hq_val : 2 * ‖xBar - x‖ ≤ q (xBar - x) := by
      have hξ_sub : -(‖ξ‖ * ‖xBar - x‖) ≤ ξ (xBar - x) :=
        neg_le.1 ((neg_le_abs (ξ (xBar - x))).trans (ξ.le_opNorm (xBar - x)))
      have hp_sub : -(‖p‖ * ‖xBar - x‖) ≤ p (xBar - x) :=
        neg_le.1 ((neg_le_abs (p (xBar - x))).trans (p.le_opNorm (xBar - x)))
      have hq_apply : q (xBar - x) = ξ (xBar - x) + p (xBar - x) - r (xBar - x) := by
        rw [hq_eq]; simp
      have h1 : 2 * ‖xBar - x‖ ≤ (4 - ‖ξ‖ - ‖p‖) * ‖xBar - x‖ := by
        have : 2 ≤ 4 - ‖ξ‖ - ‖p‖ := by linarith
        exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
      nlinarith
    have hx_δ : x ∈ Metric.ball xBar δ := Metric.ball_subset_ball (tiltRadius_le_left c δ) hx
    have hxBar_δ : xBar ∈ Metric.ball xBar δ := Metric.mem_ball_self hxBar.2.1
    have hf_1 := hxBar.2.2 x hx_δ xBar hxBar_δ q hq
    have hf_2 := hxBar.2.2 xBar hxBar_δ x hx_δ p hp
    have hx_bot : f x ≠ ⊥ := hq.1
    have hx_top : f x ≠ ⊤ := hq.2.1
    have hxBar_bot : f xBar ≠ ⊥ := hp.1
    have hxBar_top : f xBar ≠ ⊤ := hp.2.1
    rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_toReal hxBar_top hxBar_bot, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hf_1
    rw [← EReal.coe_toReal hxBar_top hxBar_bot, ← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at hf_2
    have hp_x : -‖x - xBar‖ < p (x - xBar) := by
      have habs : |p (x - xBar)| ≤ ‖p‖ * ‖x - xBar‖ := p.le_opNorm _
      have hlt_mul : ‖p‖ * ‖x - xBar‖ < 1 * ‖x - xBar‖ :=
        mul_lt_mul_of_pos_right hp_norm (norm_pos_iff.2 (sub_ne_zero.2 hx_ne))
      linarith [(abs_le.1 habs).1]
    have hc_quad1 : c * (1 + ‖q‖) * ‖xBar - x‖ ^ 2 ≤ 7 * c * ‖x - xBar‖ ^ 2 := by
      rw [norm_sub_rev]
      have : c * (1 + ‖q‖) ≤ 7 * c := by nlinarith [hxBar.1]
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    have hc_quad2 : c * (1 + ‖p‖) * ‖x - xBar‖ ^ 2 ≤ 2 * c * ‖x - xBar‖ ^ 2 := by
      have : c * (1 + ‖p‖) ≤ 2 * c := by nlinarith [hxBar.1]
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    have h2norm_eq : ‖xBar - x‖ = ‖x - xBar‖ := norm_sub_rev _ _
    have hnorm_strict : ‖x - xBar‖ - 9 * c * ‖x - xBar‖ ^ 2 < 0 := by
      linarith
    have hpos_d : 0 < ‖x - xBar‖ := norm_pos_iff.2 (sub_ne_zero.2 hx_ne)
    have h1_lt : 1 < 9 * c * ‖x - xBar‖ := by nlinarith
    have hdist_lt : ‖x - xBar‖ < 1 / (9 * c) := by
      have hx' : ‖x - xBar‖ < tiltRadius c δ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      exact hx'.trans_le (tiltRadius_le_right c δ)
    have h9c_pos : 0 < 9 * c := by linarith [hxBar.1]
    have hcontr : 9 * c * ‖x - xBar‖ < 1 := (lt_div_iff₀' h9c_pos).1 hdist_lt
    linarith
  exact ⟨hf₁_plr, hf₁_min, hf₁_slope⟩

end SharpTilt

end Papers.arxiv_2502_13466
