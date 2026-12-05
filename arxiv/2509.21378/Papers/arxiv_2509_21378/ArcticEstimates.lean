module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Puntini, "Instability of the
   halocline at the North Pole", arXiv:2509.21378 (v3), https://arxiv.org/abs/2509.21378.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_21378.Instability

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantitative Arctic Ocean Estimates (Section 4)

Formalizes Section 4 (`new2.tex:706–780`) of Christian Puntini,
*"Instability of the halocline at the North Pole"* (`arXiv:2509.21378v3`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
* `paperThreshold_mono_c₀`, `paperThreshold_antimono_g`, `sharpThreshold_mono_c₀`,
  `sharpThreshold_antimono_g`, `paperLinearThreshold_mono_c₀`, `paperLinearThreshold_antimono_g`,
  `sharpLinearThreshold_mono_c₀`, `sharpLinearThreshold_antimono_g` — strict monotonicity in
  $|\csf_0|$ and anti-monotonicity in $\mathfrak{g}$ on $f^2 \csf_0^2 \le \mathfrak{g}^2 / 16$
  (`new2.tex:707–711`).
* `arctic_v3_fig_domain_regime`, `arctic_v3_fig_threshold_bounds` — Figure 4(a) and Figure 4(b)
  (`new2.tex:689–711`, `\ref{fig:threshold}`, `\ref{fig:threshold2}`) regime verification:
  $f^2 \csf_0^2 \le \mathfrak{g}^2 / 16$ holds throughout $\mathfrak{g} \ge 5 \cdot 10^{-4}$,
  $|\csf_0| \le 0.15$ at $f = 1.46 \cdot 10^{-4}\,\mathrm{s^{-1}}$, and quantitative threshold
  bounds
  at $\mathfrak{g} \in \{0.005, 0.02\}$ and $|\csf_0| \in \{0.001, 0.005, 0.15\}$.
* `HaloclineWaveParams.m_sq_eq_of_dispersion`, `HaloclineWaveParams.m_eq_dispersionVerticalDecay`,
  `approxVerticalDecay`, `approxSteepness`, `dispersionVerticalDecay`, `dispersionSteepness`,
  `dispersionVerticalDecay_sq_eq`, `dispersionVerticalDecay_le_of_ratio`,
  `approxSteepness_mono_c₀`, `approxSteepness_antimono_g`, `dispersionSteepness_mono_c₀`,
  `dispersionSteepness_antimono_g` — vertical decay rate identities (`\eqref{m2}`–`\eqref{m app}`)
  and qualitative steepness monotonicity (`\eqref{approx steep}`, `new2.tex:714–726`).
* `steepness_observational_bounds`, `steepness_haloclineBase_observational_bounds` —
  observational internal-wave steepness range $\pi \cdot 10^{-3} \lesssim k a e^{-ms} \lesssim
  \pi / 2$ (`\eqref{steep approx}`, `new2.tex:727–730`).
* `relativeDensityVar`, `HaloclineWaveParams.reducedGravity_eq_eos_form`, `reducedGravityEOS`,
  `arcticReducedGravityEstimate`, `arcticReducedGravityEstimate_eq_eos`,
  `arctic_reducedGravity_bounds`, `table1_col1_54`–`table1_col9_42_jul`,
  `arctic_table1_sharpThreshold_below_steepness` — linear equation of state
  (`\eqref{densityvariation}`), reduced-gravity formula (`new2.tex:739`), all nine columns of
  Table 1 (`new2.tex:743–768`), explicitly refuting the printed Table 1 Column 2 (`[57]`)
  threshold entry $3.1 \cdot 10^{-3}$ (actual value $\approx 3.1 \cdot 10^{-4}$), and comparison
  against the observational steepness range (`new2.tex:769`).
* `arctic_v3_verticalDecay_bounds`, `steepness_depth_ratio`, `exp_neg_decay_lt_of_ge` — vertical
  decay rate range $0.3 < m < 100$ (`new2.tex:770–773`) and shallow-depth attenuation
  $e^{-m \delta} < 0.05$ for $\delta \ge 10\,\mathrm{m}$ (`new2.tex:774–778`).

## Source correspondence
* `new2.tex` (`arXiv:2509.21378v3`), Section 4:
  - `new2.tex:707–711`: `paperThreshold_*`, `sharpThreshold_*`, `paperLinearThreshold_*`,
    `sharpLinearThreshold_*`, `arctic_v3_fig_domain_regime`, `arctic_v3_fig_threshold_bounds`.
  - `\eqref{m2}`–`\eqref{steep approx}` (`new2.tex:714–730`): `m_sq_eq_of_dispersion`,
    `m_eq_dispersionVerticalDecay`, `approxVerticalDecay`, `approxSteepness`,
    `dispersionVerticalDecay`, `dispersionSteepness`, `dispersionVerticalDecay_sq_eq`,
    `dispersionVerticalDecay_le_of_ratio`, `approxSteepness_*`, `dispersionSteepness_*`,
    `steepness_observational_bounds`, `steepness_haloclineBase_observational_bounds`.
  - `\eqref{densityvariation}`, `new2.tex:739`, Table 1 (`new2.tex:743–769`):
    `relativeDensityVar`, `reducedGravity_eq_eos_form`, `reducedGravityEOS`,
    `arcticReducedGravityEstimate`, `arcticReducedGravityEstimate_eq_eos`,
    `arctic_reducedGravity_bounds`, `table1_col1_54`–`table1_col9_42_jul`,
    `arctic_table1_sharpThreshold_below_steepness`.
  - `new2.tex:770–778`: `arctic_v3_verticalDecay_bounds`, `steepness_depth_ratio`,
    `exp_neg_decay_lt_of_ge`.

## Source notes
* **Table 1 Column 2 (`[57]`) printed threshold (`new2.tex:764`)**:
  At $\mathfrak{T}_0 = -1.7$, $\mathfrak{S}_0 = 32$, $\mathfrak{T}_1 = 0.6$, $\mathfrak{S}_1 =
  34.85$,
  $\mathfrak{T}_2 = -0.5$, $\mathfrak{S}_2 = 34.9$, the EOS gives $\mathfrak{g} \approx
  2.075 \cdot 10^{-2}\,\mathrm{m\,s^{-2}}$ (rounded to $2.1 \cdot 10^{-2}$ in Table 1).
  Evaluating `\eqref{relation3}` at $f = 1.46 \cdot 10^{-4}\,\mathrm{s^{-1}}$ and
  $|\csf_0| = 0.1\,\mathrm{m\,s^{-1}}$ yields $\mathscr{T} \approx 3.15 \cdot 10^{-4}$ (or
  $3.11 \cdot 10^{-4}$ at $\mathfrak{g} = 0.021$), whereas Table 1 prints $3.1 \cdot 10^{-3}$,
  off by a factor of $10$ (`table1_col2_57_and_refutes_printed`).
-/

public noncomputable section
namespace Papers.arxiv_2509_21378

/-! ### 1. Threshold monotonicity and Figures 5–6 regime checks (`new2.tex:706–711`) -/

private lemma paperThreshold_eq_ratio {f g_red c₀ : ℝ} (hg : g_red ≠ 0) :
    paperThreshold f g_red c₀ =
      let r := f ^ 2 * c₀ ^ 2 / g_red ^ 2
      r * (r - 1) ^ 2 / ((1 + r) * (5 * r ^ 2 + 6 * r + 5)) := by
  rw [paperThreshold_def]; dsimp only
  have hg4 : 0 < g_red ^ 4 := by positivity
  have hd1 : 1 + f ^ 2 * c₀ ^ 2 / g_red ^ 2 ≠ 0 := by positivity
  have hd2 : 5 * (f ^ 2 * c₀ ^ 2 / g_red ^ 2) ^ 2 +
      6 * (f ^ 2 * c₀ ^ 2 / g_red ^ 2) + 5 ≠ 0 := by positivity
  have hd3 : g_red ^ 2 + f ^ 2 * c₀ ^ 2 ≠ 0 := by
    nlinarith [sq_pos_of_ne_zero hg, sq_nonneg (f * c₀)]
  have hd4 : 5 * f ^ 4 * c₀ ^ 4 + 5 * g_red ^ 4 + 6 * f ^ 2 * c₀ ^ 2 * g_red ^ 2 ≠ 0 := by
    positivity
  field_simp [hg, hd1, hd2, hd3, hd4]; ring

private lemma sharpThreshold_eq_ratio {f g_red c₀ : ℝ} (hg : g_red ≠ 0) :
    sharpThreshold f g_red c₀ =
      let r := f ^ 2 * c₀ ^ 2 / g_red ^ 2
      r * (r - 1) ^ 2 / ((1 + r) * (9 * r ^ 2 + 6 * r + 1)) := by
  rw [sharpThreshold_def]; dsimp only
  have hg4 : 0 < g_red ^ 4 := by positivity
  have hd1 : 1 + f ^ 2 * c₀ ^ 2 / g_red ^ 2 ≠ 0 := by positivity
  have hd2 : 9 * (f ^ 2 * c₀ ^ 2 / g_red ^ 2) ^ 2 +
      6 * (f ^ 2 * c₀ ^ 2 / g_red ^ 2) + 1 ≠ 0 := by positivity
  have hd3 : g_red ^ 2 + f ^ 2 * c₀ ^ 2 ≠ 0 := by
    nlinarith [sq_pos_of_ne_zero hg, sq_nonneg (f * c₀)]
  have hd4 : 9 * f ^ 4 * c₀ ^ 4 + 6 * f ^ 2 * c₀ ^ 2 * g_red ^ 2 + g_red ^ 4 ≠ 0 := by
    positivity
  field_simp [hg, hd1, hd2, hd3, hd4]

private lemma paperThreshold_ratio_strictMonoOn :
    StrictMonoOn (fun r : ℝ ↦ r * (r - 1) ^ 2 / ((1 + r) * (5 * r ^ 2 + 6 * r + 5)))
      (Set.Ioc 0 (1 / 16)) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hd1 : 0 < (1 + r₁) * (5 * r₁ ^ 2 + 6 * r₁ + 5) := by have := hr₁.1; positivity
  have hd2 : 0 < (1 + r₂) * (5 * r₂ ^ 2 + 6 * r₂ + 5) := by have := hr₂.1; positivity
  rw [div_lt_div_iff₀ hd1 hd2]
  set q : ℝ := 5 - 10 * (r₁ + r₂) - 33 * (r₁ * r₂) +
    5 * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2) + 6 * r₁ * r₂ * (r₁ + r₂) + 21 * r₁ ^ 2 * r₂ ^ 2
  have hprod_le : r₁ * r₂ ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith [hr₁.1, hr₁.2, hr₂.2]
  have hsum_le : r₁ + r₂ ≤ 1 / 8 := by linarith [hr₁.2, hr₂.2]
  have h1pos : 0 ≤ 5 * (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2) +
      6 * r₁ * r₂ * (r₁ + r₂) + 21 * r₁ ^ 2 * r₂ ^ 2 := by
    have := hr₁.1; have := hr₂.1; positivity
  have hq : 0 < q := by dsimp [q]; linarith
  have hid : r₂ * (r₂ - 1) ^ 2 * ((1 + r₁) * (5 * r₁ ^ 2 + 6 * r₁ + 5)) -
      r₁ * (r₁ - 1) ^ 2 * ((1 + r₂) * (5 * r₂ ^ 2 + 6 * r₂ + 5)) = (r₂ - r₁) * q := by
    dsimp [q]; ring
  linarith [mul_pos (sub_pos.mpr hlt) hq]

private lemma sharpThreshold_ratio_strictMonoOn :
    StrictMonoOn (fun r : ℝ ↦ r * (r - 1) ^ 2 / ((1 + r) * (9 * r ^ 2 + 6 * r + 1)))
      (Set.Ioc 0 (1 / 16)) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  have hd1 : 0 < (1 + r₁) * (9 * r₁ ^ 2 + 6 * r₁ + 1) := by have := hr₁.1; positivity
  have hd2 : 0 < (1 + r₂) * (9 * r₂ ^ 2 + 6 * r₂ + 1) := by have := hr₂.1; positivity
  rw [div_lt_div_iff₀ hd1 hd2]
  set q : ℝ := 1 - 2 * (r₁ + r₂) - 29 * (r₁ * r₂) +
    (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2) - 2 * r₁ * r₂ * (r₁ + r₂) + 33 * r₁ ^ 2 * r₂ ^ 2
  have hprod_le : r₁ * r₂ ≤ (1 / 16 : ℝ) ^ 2 := by nlinarith [hr₁.1, hr₁.2, hr₂.2]
  have hsum_le : r₁ + r₂ ≤ 1 / 8 := by linarith [hr₁.2, hr₂.2]
  have hprods_le : r₁ * r₂ * (r₁ + r₂) ≤ (1 / 16 : ℝ) ^ 2 * (1 / 8) := by
    nlinarith [hr₁.1, hr₁.2, hr₂.1, hr₂.2]
  have h1pos : 0 ≤ (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2) + 33 * r₁ ^ 2 * r₂ ^ 2 := by
    have := hr₁.1; have := hr₂.1; positivity
  have hq : 0 < q := by dsimp [q]; linarith
  have hid : r₂ * (r₂ - 1) ^ 2 * ((1 + r₁) * (9 * r₁ ^ 2 + 6 * r₁ + 1)) -
      r₁ * (r₁ - 1) ^ 2 * ((1 + r₂) * (9 * r₂ ^ 2 + 6 * r₂ + 1)) = (r₂ - r₁) * q := by
    dsimp [q]; ring
  linarith [mul_pos (sub_pos.mpr hlt) hq]

private lemma ratio_mem_Ioc {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b / 16) :
    a / b ∈ Set.Ioc 0 (1 / 16) :=
  ⟨div_pos ha hb, (div_le_iff₀ hb).mpr (by linarith)⟩

/-- Monotonicity of `paperThreshold` in $|\csf_0|$ (`new2.tex:707–711`): in the Arctic regime
$f^2 \csf_2^2 \le \mathfrak{g}^2 / 16$, `paperThreshold` increases strictly with $|\csf_0|$. -/
theorem paperThreshold_mono_c₀ {f g_red c₁ c₂ : ℝ}
    (hf : 0 < f) (hg : 0 < g_red) (hc₁ : 0 < |c₁|) (hc₁₂ : |c₁| < |c₂|)
    (hr₂ : f ^ 2 * c₂ ^ 2 ≤ g_red ^ 2 / 16) :
    paperThreshold f g_red c₁ < paperThreshold f g_red c₂ := by
  rw [paperThreshold_eq_ratio (ne_of_gt hg), paperThreshold_eq_ratio (ne_of_gt hg)]
  have hg2 : 0 < g_red ^ 2 := sq_pos_of_pos hg
  have hsq₁ : 0 < c₁ ^ 2 := by nlinarith [sq_abs c₁]
  have hsq₁₂ : c₁ ^ 2 < c₂ ^ 2 := by nlinarith [sq_abs c₁, sq_abs c₂]
  have hfc₁ : 0 < f ^ 2 * c₁ ^ 2 := mul_pos (sq_pos_of_pos hf) hsq₁
  have hfc₂ : 0 < f ^ 2 * c₂ ^ 2 := mul_pos (sq_pos_of_pos hf) (lt_trans hsq₁ hsq₁₂)
  exact paperThreshold_ratio_strictMonoOn
    (ratio_mem_Ioc hfc₁ hg2 (by nlinarith [sq_pos_of_pos hf]))
    (ratio_mem_Ioc hfc₂ hg2 hr₂)
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hsq₁₂ (sq_pos_of_pos hf)) hg2)

/-- Anti-monotonicity of `paperThreshold` in $\mathfrak{g}$ (`new2.tex:707–711`): in the Arctic
regime $f^2 \csf_0^2 \le \mathfrak{g}_1^2 / 16$, `paperThreshold` decreases strictly as
$\mathfrak{g}$ increases. -/
theorem paperThreshold_antimono_g {f g₁ g₂ c₀ : ℝ}
    (hf : 0 < f) (hg₁ : 0 < g₁) (hg₁₂ : g₁ < g₂) (hc₀ : c₀ ≠ 0)
    (hr₁ : f ^ 2 * c₀ ^ 2 ≤ g₁ ^ 2 / 16) :
    paperThreshold f g₂ c₀ < paperThreshold f g₁ c₀ := by
  have hg₂ : 0 < g₂ := lt_trans hg₁ hg₁₂
  rw [paperThreshold_eq_ratio (ne_of_gt hg₂), paperThreshold_eq_ratio (ne_of_gt hg₁)]
  have hfc : 0 < f ^ 2 * c₀ ^ 2 := mul_pos (sq_pos_of_pos hf) (sq_pos_of_ne_zero hc₀)
  have hg₁_sq : 0 < g₁ ^ 2 := sq_pos_of_pos hg₁
  have hg₂_sq : 0 < g₂ ^ 2 := sq_pos_of_pos hg₂
  have hgsq : g₁ ^ 2 < g₂ ^ 2 := by nlinarith
  exact paperThreshold_ratio_strictMonoOn
    (ratio_mem_Ioc hfc hg₂_sq (by linarith)) (ratio_mem_Ioc hfc hg₁_sq hr₁)
    (div_lt_div_of_pos_left hfc hg₁_sq hgsq)

/-- Monotonicity of `sharpThreshold` in $|\csf_0|$ in the Arctic regime
$f^2 \csf_2^2 \le \mathfrak{g}^2 / 16$. -/
theorem sharpThreshold_mono_c₀ {f g_red c₁ c₂ : ℝ}
    (hf : 0 < f) (hg : 0 < g_red) (hc₁ : 0 < |c₁|) (hc₁₂ : |c₁| < |c₂|)
    (hr₂ : f ^ 2 * c₂ ^ 2 ≤ g_red ^ 2 / 16) :
    sharpThreshold f g_red c₁ < sharpThreshold f g_red c₂ := by
  rw [sharpThreshold_eq_ratio (ne_of_gt hg), sharpThreshold_eq_ratio (ne_of_gt hg)]
  have hg2 : 0 < g_red ^ 2 := sq_pos_of_pos hg
  have hsq₁ : 0 < c₁ ^ 2 := by nlinarith [sq_abs c₁]
  have hsq₁₂ : c₁ ^ 2 < c₂ ^ 2 := by nlinarith [sq_abs c₁, sq_abs c₂]
  have hfc₁ : 0 < f ^ 2 * c₁ ^ 2 := mul_pos (sq_pos_of_pos hf) hsq₁
  have hfc₂ : 0 < f ^ 2 * c₂ ^ 2 := mul_pos (sq_pos_of_pos hf) (lt_trans hsq₁ hsq₁₂)
  exact sharpThreshold_ratio_strictMonoOn
    (ratio_mem_Ioc hfc₁ hg2 (by nlinarith [sq_pos_of_pos hf]))
    (ratio_mem_Ioc hfc₂ hg2 hr₂)
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hsq₁₂ (sq_pos_of_pos hf)) hg2)

/-- Anti-monotonicity of `sharpThreshold` in $\mathfrak{g}$ in the Arctic regime
$f^2 \csf_0^2 \le \mathfrak{g}_1^2 / 16$. -/
theorem sharpThreshold_antimono_g {f g₁ g₂ c₀ : ℝ}
    (hf : 0 < f) (hg₁ : 0 < g₁) (hg₁₂ : g₁ < g₂) (hc₀ : c₀ ≠ 0)
    (hr₁ : f ^ 2 * c₀ ^ 2 ≤ g₁ ^ 2 / 16) :
    sharpThreshold f g₂ c₀ < sharpThreshold f g₁ c₀ := by
  have hg₂ : 0 < g₂ := lt_trans hg₁ hg₁₂
  rw [sharpThreshold_eq_ratio (ne_of_gt hg₂), sharpThreshold_eq_ratio (ne_of_gt hg₁)]
  have hfc : 0 < f ^ 2 * c₀ ^ 2 := mul_pos (sq_pos_of_pos hf) (sq_pos_of_ne_zero hc₀)
  have hg₁_sq : 0 < g₁ ^ 2 := sq_pos_of_pos hg₁
  have hg₂_sq : 0 < g₂ ^ 2 := sq_pos_of_pos hg₂
  have hgsq : g₁ ^ 2 < g₂ ^ 2 := by nlinarith
  exact sharpThreshold_ratio_strictMonoOn
    (ratio_mem_Ioc hfc hg₂_sq (by linarith)) (ratio_mem_Ioc hfc hg₁_sq hr₁)
    (div_lt_div_of_pos_left hfc hg₁_sq hgsq)

/-- Monotonicity of `paperLinearThreshold` in $|\csf_0|$ (`new2.tex:711`) on the Arctic regime
$f^2 \csf_2^2 \le \mathfrak{g}^2 / 16$. -/
theorem paperLinearThreshold_mono_c₀ {f g_red c₁ c₂ : ℝ}
    (hf : 0 < f) (hg : 0 < g_red) (hc₁ : 0 < |c₁|) (hc₁₂ : |c₁| < |c₂|)
    (hr₂ : f ^ 2 * c₂ ^ 2 ≤ g_red ^ 2 / 16) :
    paperLinearThreshold f g_red c₁ < paperLinearThreshold f g_red c₂ := by
  rw [paperLinearThreshold_eq_sqrt_paperThreshold (le_of_lt hf),
    paperLinearThreshold_eq_sqrt_paperThreshold (le_of_lt hf)]
  exact Real.sqrt_lt_sqrt (paperLinearThreshold_sq f g_red c₁ ▸ sq_nonneg _)
    (paperThreshold_mono_c₀ hf hg hc₁ hc₁₂ hr₂)

/-- Anti-monotonicity of `paperLinearThreshold` in $\mathfrak{g}$ (`new2.tex:711`) on the Arctic
regime $f^2 \csf_0^2 \le \mathfrak{g}_1^2 / 16$. -/
theorem paperLinearThreshold_antimono_g {f g₁ g₂ c₀ : ℝ}
    (hf : 0 < f) (hg₁ : 0 < g₁) (hg₁₂ : g₁ < g₂) (hc₀ : c₀ ≠ 0)
    (hr₁ : f ^ 2 * c₀ ^ 2 ≤ g₁ ^ 2 / 16) :
    paperLinearThreshold f g₂ c₀ < paperLinearThreshold f g₁ c₀ := by
  rw [paperLinearThreshold_eq_sqrt_paperThreshold (le_of_lt hf),
    paperLinearThreshold_eq_sqrt_paperThreshold (le_of_lt hf)]
  exact Real.sqrt_lt_sqrt (paperLinearThreshold_sq f g₂ c₀ ▸ sq_nonneg _)
    (paperThreshold_antimono_g hf hg₁ hg₁₂ hc₀ hr₁)

/-- Monotonicity of `sharpLinearThreshold` in $|\csf_0|$ on the Arctic regime
$f^2 \csf_2^2 \le \mathfrak{g}^2 / 16$. -/
theorem sharpLinearThreshold_mono_c₀ {f g_red c₁ c₂ : ℝ}
    (hf : 0 < f) (hg : 0 < g_red) (hc₁ : 0 < |c₁|) (hc₁₂ : |c₁| < |c₂|)
    (hr₂ : f ^ 2 * c₂ ^ 2 ≤ g_red ^ 2 / 16) :
    sharpLinearThreshold f g_red c₁ < sharpLinearThreshold f g_red c₂ := by
  rw [sharpLinearThreshold_eq_sqrt_sharpThreshold (le_of_lt hf),
    sharpLinearThreshold_eq_sqrt_sharpThreshold (le_of_lt hf)]
  exact Real.sqrt_lt_sqrt (sharpLinearThreshold_sq f g_red c₁ ▸ sq_nonneg _)
    (sharpThreshold_mono_c₀ hf hg hc₁ hc₁₂ hr₂)

/-- Anti-monotonicity of `sharpLinearThreshold` in $\mathfrak{g}$ on the Arctic regime
$f^2 \csf_0^2 \le \mathfrak{g}_1^2 / 16$. -/
theorem sharpLinearThreshold_antimono_g {f g₁ g₂ c₀ : ℝ}
    (hf : 0 < f) (hg₁ : 0 < g₁) (hg₁₂ : g₁ < g₂) (hc₀ : c₀ ≠ 0)
    (hr₁ : f ^ 2 * c₀ ^ 2 ≤ g₁ ^ 2 / 16) :
    sharpLinearThreshold f g₂ c₀ < sharpLinearThreshold f g₁ c₀ := by
  rw [sharpLinearThreshold_eq_sqrt_sharpThreshold (le_of_lt hf),
    sharpLinearThreshold_eq_sqrt_sharpThreshold (le_of_lt hf)]
  exact Real.sqrt_lt_sqrt (sharpLinearThreshold_sq f g₂ c₀ ▸ sq_nonneg _)
    (sharpThreshold_antimono_g hf hg₁ hg₁₂ hc₀ hr₁)

private lemma paperLinearThreshold_lt {f g_red c₀ hi : ℝ} (hf : 0 ≤ f) (hhi_nn : 0 ≤ hi)
    (hhi : paperThreshold f g_red c₀ < hi ^ 2) : paperLinearThreshold f g_red c₀ < hi :=
  (sq_lt_sq₀ (paperLinearThreshold_nonneg hf) hhi_nn).mp
    (paperLinearThreshold_sq f g_red c₀ ▸ hhi)

private lemma paperLinearThreshold_gt {f g_red c₀ lo : ℝ} (hf : 0 ≤ f) (hlo_nn : 0 ≤ lo)
    (hlo : lo ^ 2 < paperThreshold f g_red c₀) : lo < paperLinearThreshold f g_red c₀ :=
  (sq_lt_sq₀ hlo_nn (paperLinearThreshold_nonneg hf)).mp
    ((paperLinearThreshold_sq f g_red c₀).symm ▸ hlo)

private lemma paperLinearThreshold_bounds {f g_red c₀ lo hi : ℝ} (hf : 0 ≤ f) (hlo_nn : 0 ≤ lo)
    (hhi_nn : 0 ≤ hi) (hlo : lo ^ 2 < paperThreshold f g_red c₀)
    (hhi : paperThreshold f g_red c₀ < hi ^ 2) :
    lo < paperLinearThreshold f g_red c₀ ∧ paperLinearThreshold f g_red c₀ < hi :=
  ⟨paperLinearThreshold_gt hf hlo_nn hlo, paperLinearThreshold_lt hf hhi_nn hhi⟩

private lemma sharpLinearThreshold_lt {f g_red c₀ hi : ℝ} (hf : 0 ≤ f) (hhi_nn : 0 ≤ hi)
    (hhi : sharpThreshold f g_red c₀ < hi ^ 2) : sharpLinearThreshold f g_red c₀ < hi :=
  (sq_lt_sq₀ (sharpLinearThreshold_nonneg hf) hhi_nn).mp
    (sharpLinearThreshold_sq f g_red c₀ ▸ hhi)

private lemma sharpLinearThreshold_gt {f g_red c₀ lo : ℝ} (hf : 0 ≤ f) (hlo_nn : 0 ≤ lo)
    (hlo : lo ^ 2 < sharpThreshold f g_red c₀) : lo < sharpLinearThreshold f g_red c₀ :=
  (sq_lt_sq₀ hlo_nn (sharpLinearThreshold_nonneg hf)).mp
    ((sharpLinearThreshold_sq f g_red c₀).symm ▸ hlo)

private lemma sharpLinearThreshold_bounds {f g_red c₀ lo hi : ℝ} (hf : 0 ≤ f) (hlo_nn : 0 ≤ lo)
    (hhi_nn : 0 ≤ hi) (hlo : lo ^ 2 < sharpThreshold f g_red c₀)
    (hhi : sharpThreshold f g_red c₀ < hi ^ 2) :
    lo < sharpLinearThreshold f g_red c₀ ∧ sharpLinearThreshold f g_red c₀ < hi :=
  ⟨sharpLinearThreshold_gt hf hlo_nn hlo, sharpLinearThreshold_lt hf hhi_nn hhi⟩

/-- Every $(\mathfrak{g}, \csf_0)$ in the Figure 4(a) and Figure 4(b) domain
($\mathfrak{g} \ge 5 \cdot 10^{-4}\,\mathrm{m\,s^{-2}}$, $|\csf_0| \le 0.15\,\mathrm{m\,s^{-1}}$)
at $f = 1.46 \cdot 10^{-4}\,\mathrm{s^{-1}}$ lies strictly inside the Arctic monotonicity regime
$f^2 \csf_0^2 \le \mathfrak{g}^2 / 16$ (`new2.tex:689–711`). -/
theorem arctic_v3_fig_domain_regime {f g_red c₀ : ℝ}
    (hf : f = 146 / 1000000) (hg : 5 / 10000 ≤ g_red) (hc₀ : |c₀| ≤ 15 / 100) :
    f ^ 2 * c₀ ^ 2 ≤ g_red ^ 2 / 16 := by
  subst hf
  have hc₀_sq : c₀ ^ 2 ≤ (15 / 100 : ℝ) ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg c₀]
  have hg_sq : (5 / 10000 : ℝ) ^ 2 ≤ g_red ^ 2 := by nlinarith
  have hnum : (146 / 1000000 : ℝ) ^ 2 * (15 / 100 : ℝ) ^ 2 ≤ (5 / 10000 : ℝ) ^ 2 / 16 := by
    norm_num
  nlinarith

/-- Figure 4(a) and Figure 4(b) (`\ref{fig:threshold}`, `\ref{fig:threshold2}`, `new2.tex:711`)
quantitative threshold regime verification at $f = 1.46 \cdot 10^{-4}\,\mathrm{s^{-1}}$,
$|\csf_0| \in \{0.001, 0.005, 0.15\}\,\mathrm{m\,s^{-1}}$, and $\mathfrak{g} \in \{0.005,
  0.02\}$. -/
theorem arctic_v3_fig_threshold_bounds :
    let f : ℝ := 146 / 1000000
    let c₀_tiny : ℝ := 1 / 1000
    let c₀_lo : ℝ := 5 / 1000
    let c₀_hi : ℝ := 15 / 100
    ((1 / 100000 < paperLinearThreshold f (5 / 1000) c₀_tiny ∧
        paperLinearThreshold f (5 / 1000) c₀_tiny < 2 / 100000) ∧
      paperLinearThreshold f (5 / 1000) c₀_lo < 1 / 10000 ∧
      (1 / 1000 < paperLinearThreshold f (5 / 1000) c₀_hi ∧
        paperLinearThreshold f (5 / 1000) c₀_hi < 3 / 1000) ∧
      (4 / 1000 < sharpLinearThreshold f (5 / 1000) c₀_hi ∧
        sharpLinearThreshold f (5 / 1000) c₀_hi < 5 / 1000)) ∧
    ((1 / 100000 < paperLinearThreshold f (2 / 100) c₀_lo ∧
        paperLinearThreshold f (2 / 100) c₀_lo < 2 / 100000) ∧
      (1 / 10000 < paperLinearThreshold f (2 / 100) c₀_hi ∧
        paperLinearThreshold f (2 / 100) c₀_hi < 1 / 1000) ∧
      (1 / 1000 < sharpLinearThreshold f (2 / 100) c₀_hi ∧
        sharpLinearThreshold f (2 / 100) c₀_hi < 12 / 10000)) := by
  dsimp only
  have hf : (0 : ℝ) ≤ 146 / 1000000 := by norm_num
  have hp : ∀ {g c₀ hi : ℝ}, paperThreshold (146 / 1000000) g c₀ < hi ^ 2 → 0 ≤ hi →
      paperLinearThreshold (146 / 1000000) g c₀ < hi := fun h hnn ↦
    paperLinearThreshold_lt hf hnn h
  refine ⟨⟨paperLinearThreshold_bounds hf (by norm_num) (by norm_num)
        (by rw [paperThreshold_def]; norm_num) (by rw [paperThreshold_def]; norm_num),
      hp (by rw [paperThreshold_def]; norm_num) (by norm_num),
      paperLinearThreshold_bounds hf (by norm_num) (by norm_num)
        (by rw [paperThreshold_def]; norm_num) (by rw [paperThreshold_def]; norm_num),
      sharpLinearThreshold_bounds hf (by norm_num) (by norm_num)
        (by rw [sharpThreshold_def]; norm_num) (by rw [sharpThreshold_def]; norm_num)⟩,
    ⟨paperLinearThreshold_bounds hf (by norm_num) (by norm_num)
        (by rw [paperThreshold_def]; norm_num) (by rw [paperThreshold_def]; norm_num),
      paperLinearThreshold_bounds hf (by norm_num) (by norm_num)
        (by rw [paperThreshold_def]; norm_num) (by rw [paperThreshold_def]; norm_num),
      sharpLinearThreshold_bounds hf (by norm_num) (by norm_num)
        (by rw [sharpThreshold_def]; norm_num) (by rw [sharpThreshold_def]; norm_num)⟩⟩

/-! ### 2. Vertical decay rate and wave steepness monotonicity (`new2.tex:714–730`) -/

namespace HaloclineWaveParams

/-- Exact vertical decay rate identities $m^2 = \frac{\mathfrak{g}^2 k^4 \csf^2}{f^4 \csf_0^2} =
\frac{\mathfrak{g}^2 k^2}{f^2 \csf_0^2}\left(1 + \frac{f^2 \csf_0^2}{\mathfrak{g}^2}\right)$
under the dispersion relation (`\eqref{m2}`, `new2.tex:716`). -/
theorem m_sq_eq_of_dispersion (p : HaloclineWaveParams) (hc₀ : p.c₀ ≠ 0)
    (hdisp : p.c ^ 2 = (p.f ^ 2 / p.k ^ 2) *
      (1 + p.f ^ 2 * p.c₀ ^ 2 / p.reducedGravity ^ 2)) :
    p.m ^ 2 = p.reducedGravity ^ 2 * p.k ^ 4 * p.c ^ 2 / (p.f ^ 4 * p.c₀ ^ 2) ∧
    p.m ^ 2 = (p.reducedGravity ^ 2 * p.k ^ 2 / (p.f ^ 2 * p.c₀ ^ 2)) *
      (1 + p.f ^ 2 * p.c₀ ^ 2 / p.reducedGravity ^ 2) := by
  have hk : p.k ≠ 0 := ne_of_gt p.hk
  have hf : p.f ≠ 0 := ne_of_gt p.hf
  have hg : p.reducedGravity ≠ 0 := ne_of_gt p.reducedGravity_pos
  have h1 : p.m ^ 2 = p.reducedGravity ^ 2 * p.k ^ 4 * p.c ^ 2 / (p.f ^ 4 * p.c₀ ^ 2) := by
    rw [p.hm_sq, hdisp]
    field_simp [hk, hf, hg, hc₀]
    ring
  refine ⟨h1, ?_⟩
  rw [h1, hdisp]
  field_simp [hk, hf, hg, hc₀]

end HaloclineWaveParams

/-- Leading-order vertical decay approximation $m_{\mathrm{app}} = \frac{\mathfrak{g}}{f|\csf_0|} k$
(`\eqref{m app}`, `new2.tex:720`). -/
def approxVerticalDecay (f g_red c₀ k : ℝ) : ℝ :=
  (g_red / (f * |c₀|)) * k

lemma approxVerticalDecay_def (f g_red c₀ k : ℝ) :
    approxVerticalDecay f g_red c₀ k = (g_red / (f * |c₀|)) * k := by rfl

/-- Leading-order wave steepness approximation
$k a e^{-m_{\mathrm{app}} s}$ (`\eqref{approx steep}`, `new2.tex:724`). -/
def approxSteepness (f g_red c₀ k a s : ℝ) : ℝ :=
  k * a * Real.exp (-approxVerticalDecay f g_red c₀ k * s)

lemma approxSteepness_def (f g_red c₀ k a s : ℝ) :
    approxSteepness f g_red c₀ k a s =
      k * a * Real.exp (-approxVerticalDecay f g_red c₀ k * s) := by rfl

/-- Exact dispersion-consistent vertical decay rate
$m = k \sqrt{\left(\frac{\mathfrak{g}}{f|\csf_0|}\right)^2 + 1}$ (`\eqref{m2}`, `new2.tex:716`). -/
def dispersionVerticalDecay (f g_red c₀ k : ℝ) : ℝ :=
  k * Real.sqrt ((g_red / (f * |c₀|)) ^ 2 + 1)

lemma dispersionVerticalDecay_def (f g_red c₀ k : ℝ) :
    dispersionVerticalDecay f g_red c₀ k = k * Real.sqrt ((g_red / (f * |c₀|)) ^ 2 + 1) := by rfl

/-- Exact dispersion-consistent wave steepness $k a e^{-m s}$ (`new2.tex:724`). -/
def dispersionSteepness (f g_red c₀ k a s : ℝ) : ℝ :=
  k * a * Real.exp (-dispersionVerticalDecay f g_red c₀ k * s)

lemma dispersionSteepness_def (f g_red c₀ k a s : ℝ) :
    dispersionSteepness f g_red c₀ k a s =
      k * a * Real.exp (-dispersionVerticalDecay f g_red c₀ k * s) := by rfl

/-- Under the dispersion relation, `p.m` equals `dispersionVerticalDecay`. -/
theorem HaloclineWaveParams.m_eq_dispersionVerticalDecay (p : HaloclineWaveParams)
    (hc₀ : p.c₀ ≠ 0)
    (hdisp : p.c ^ 2 = (p.f ^ 2 / p.k ^ 2) *
      (1 + p.f ^ 2 * p.c₀ ^ 2 / p.reducedGravity ^ 2)) :
    p.m = dispersionVerticalDecay p.f p.reducedGravity p.c₀ p.k := by
  have hm_sq := (p.m_sq_eq_of_dispersion hc₀ hdisp).2
  have hf : p.f ≠ 0 := ne_of_gt p.hf
  have hg : p.reducedGravity ≠ 0 := ne_of_gt p.reducedGravity_pos
  have habs : |p.c₀| ≠ 0 := abs_ne_zero.mpr hc₀
  have hsq : p.m ^ 2 = (dispersionVerticalDecay p.f p.reducedGravity p.c₀ p.k) ^ 2 := by
    rw [hm_sq, dispersionVerticalDecay_def, mul_pow, Real.sq_sqrt (by positivity)]
    have hc₀_sq : |p.c₀| ^ 2 = p.c₀ ^ 2 := sq_abs p.c₀
    field_simp [hf, hg, hc₀, habs]
    rw [hc₀_sq]
    ring
  have hnn : 0 ≤ dispersionVerticalDecay p.f p.reducedGravity p.c₀ p.k := by
    rw [dispersionVerticalDecay_def]; exact mul_nonneg (le_of_lt p.hk) (Real.sqrt_nonneg _)
  rw [← Real.sqrt_sq (le_of_lt p.hm), hsq, Real.sqrt_sq hnn]

/-- Exact Pythagorean identity $m^2 = m_{\mathrm{app}}^2 + k^2$ (`\eqref{m2}`–`\eqref{m app}`,
`new2.tex:716–720`). -/
theorem dispersionVerticalDecay_sq_eq (f g_red c₀ k : ℝ) :
    (dispersionVerticalDecay f g_red c₀ k) ^ 2 =
      (approxVerticalDecay f g_red c₀ k) ^ 2 + k ^ 2 := by
  rw [dispersionVerticalDecay_def, approxVerticalDecay_def, mul_pow,
    Real.sq_sqrt (by positivity)]
  ring

/-- Quantitative comparison $m_{\mathrm{app}} \le m \le \sqrt{1 + \delta}\, m_{\mathrm{app}}$
whenever $f^2 \csf_0^2 \le \delta \mathfrak{g}^2$ (`new2.tex:716–720`). -/
theorem dispersionVerticalDecay_le_of_ratio {f g_red c₀ k δ : ℝ}
    (hf : 0 < f) (hg : 0 < g_red) (hc₀ : c₀ ≠ 0) (hk : 0 ≤ k)
    (hreg : f ^ 2 * c₀ ^ 2 ≤ δ * g_red ^ 2) :
    approxVerticalDecay f g_red c₀ k ≤ dispersionVerticalDecay f g_red c₀ k ∧
    dispersionVerticalDecay f g_red c₀ k ≤
      approxVerticalDecay f g_red c₀ k * Real.sqrt (1 + δ) := by
  rw [approxVerticalDecay_def, dispersionVerticalDecay_def]
  have habs : 0 < |c₀| := abs_pos.mpr hc₀
  have hr_pos : 0 < g_red / (f * |c₀|) := div_pos hg (mul_pos hf habs)
  refine ⟨?_, ?_⟩
  · have h1 : Real.sqrt ((g_red / (f * |c₀|)) ^ 2) ≤
        Real.sqrt ((g_red / (f * |c₀|)) ^ 2 + 1) := Real.sqrt_le_sqrt (by linarith)
    rw [Real.sqrt_sq (le_of_lt hr_pos)] at h1
    rw [mul_comm _ k]; exact mul_le_mul_of_nonneg_left h1 hk
  · have hfc_pos : 0 < f ^ 2 * c₀ ^ 2 := mul_pos (sq_pos_of_pos hf) (sq_pos_of_ne_zero hc₀)
    have hinv : 1 ≤ δ * (g_red / (f * |c₀|)) ^ 2 := by
      have hsq_eq : (g_red / (f * |c₀|)) ^ 2 = g_red ^ 2 / (f ^ 2 * c₀ ^ 2) := by
        rw [div_pow, mul_pow, sq_abs]
      rw [hsq_eq]
      calc (1 : ℝ) = (f ^ 2 * c₀ ^ 2) / (f ^ 2 * c₀ ^ 2) := (div_self (ne_of_gt hfc_pos)).symm
        _ ≤ (δ * g_red ^ 2) / (f ^ 2 * c₀ ^ 2) :=
            div_le_div_of_nonneg_right hreg (le_of_lt hfc_pos)
        _ = δ * (g_red ^ 2 / (f ^ 2 * c₀ ^ 2)) := by ring
    have hrad : (g_red / (f * |c₀|)) ^ 2 + 1 ≤ (g_red / (f * |c₀|)) ^ 2 * (1 + δ) := by
      linarith
    have hsqrt : Real.sqrt ((g_red / (f * |c₀|)) ^ 2 + 1) ≤
        (g_red / (f * |c₀|)) * Real.sqrt (1 + δ) := by
      calc Real.sqrt ((g_red / (f * |c₀|)) ^ 2 + 1)
          ≤ Real.sqrt ((g_red / (f * |c₀|)) ^ 2 * (1 + δ)) := Real.sqrt_le_sqrt hrad
        _ = Real.sqrt ((g_red / (f * |c₀|)) ^ 2) * Real.sqrt (1 + δ) :=
            Real.sqrt_mul (sq_nonneg _) _
        _ = (g_red / (f * |c₀|)) * Real.sqrt (1 + δ) := by
            rw [Real.sqrt_sq (le_of_lt hr_pos)]
    calc k * Real.sqrt ((g_red / (f * |c₀|)) ^ 2 + 1)
        ≤ k * ((g_red / (f * |c₀|)) * Real.sqrt (1 + δ)) :=
          mul_le_mul_of_nonneg_left hsqrt hk
      _ = (g_red / (f * |c₀|) * k) * Real.sqrt (1 + δ) := by ring

private lemma exp_neg_decay_strictAnti {k a s m₁ m₂ : ℝ}
    (hk : 0 < k) (ha : 0 < a) (hs : 0 < s) (hm : m₁ < m₂) :
    k * a * Real.exp (-m₂ * s) < k * a * Real.exp (-m₁ * s) :=
  mul_lt_mul_of_pos_left
    (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (neg_lt_neg hm) hs)) (mul_pos hk ha)

private lemma ratio_lt_of_abs_lt {f g_red c₁ c₂ : ℝ}
    (hf : 0 < f) (hg : 0 < g_red) (hc₁ : c₁ ≠ 0) (hc₁₂ : |c₁| < |c₂|) :
    g_red / (f * |c₂|) < g_red / (f * |c₁|) :=
  div_lt_div_of_pos_left hg (mul_pos hf (abs_pos.mpr hc₁)) (mul_lt_mul_of_pos_left hc₁₂ hf)

private lemma ratio_lt_of_g_lt {f g₁ g₂ c₀ : ℝ}
    (hf : 0 < f) (hg₁₂ : g₁ < g₂) (hc₀ : c₀ ≠ 0) :
    g₁ / (f * |c₀|) < g₂ / (f * |c₀|) :=
  div_lt_div_of_pos_right hg₁₂ (mul_pos hf (abs_pos.mpr hc₀))

/-- Monotonicity of `approxSteepness` in $|\csf_0|$ (`new2.tex:724–726`): increasing $|\csf_0|$
strictly increases the approximate wave steepness. -/
theorem approxSteepness_mono_c₀ {f g_red c₁ c₂ k a s : ℝ}
    (hf : 0 < f) (hg : 0 < g_red) (hc₁ : c₁ ≠ 0) (hc₁₂ : |c₁| < |c₂|)
    (hk : 0 < k) (ha : 0 < a) (hs : 0 < s) :
    approxSteepness f g_red c₁ k a s < approxSteepness f g_red c₂ k a s := by
  rw [approxSteepness_def, approxSteepness_def, approxVerticalDecay_def, approxVerticalDecay_def]
  exact exp_neg_decay_strictAnti hk ha hs
    (mul_lt_mul_of_pos_right (ratio_lt_of_abs_lt hf hg hc₁ hc₁₂) hk)

/-- Anti-monotonicity of `approxSteepness` in $\mathfrak{g}$ (`new2.tex:724–726`): increasing
$\mathfrak{g}$ strictly decreases the approximate wave steepness. -/
theorem approxSteepness_antimono_g {f g₁ g₂ c₀ k a s : ℝ}
    (hf : 0 < f) (hg₁₂ : g₁ < g₂) (hc₀ : c₀ ≠ 0) (hk : 0 < k) (ha : 0 < a) (hs : 0 < s) :
    approxSteepness f g₂ c₀ k a s < approxSteepness f g₁ c₀ k a s := by
  rw [approxSteepness_def, approxSteepness_def, approxVerticalDecay_def, approxVerticalDecay_def]
  exact exp_neg_decay_strictAnti hk ha hs
    (mul_lt_mul_of_pos_right (ratio_lt_of_g_lt hf hg₁₂ hc₀) hk)

/-- Monotonicity of `dispersionSteepness` in $|\csf_0|$ (`new2.tex:724–726`): increasing $|\csf_0|$
strictly increases the exact dispersion-consistent wave steepness. -/
theorem dispersionSteepness_mono_c₀ {f g_red c₁ c₂ k a s : ℝ}
    (hf : 0 < f) (hg : 0 < g_red) (hc₁ : c₁ ≠ 0) (hc₁₂ : |c₁| < |c₂|)
    (hk : 0 < k) (ha : 0 < a) (hs : 0 < s) :
    dispersionSteepness f g_red c₁ k a s < dispersionSteepness f g_red c₂ k a s := by
  rw [dispersionSteepness_def, dispersionSteepness_def, dispersionVerticalDecay_def,
    dispersionVerticalDecay_def]
  have hr := ratio_lt_of_abs_lt hf hg hc₁ hc₁₂
  have hr2_nn : 0 ≤ g_red / (f * |c₂|) := by positivity
  have hsq : (g_red / (f * |c₂|)) ^ 2 + 1 < (g_red / (f * |c₁|)) ^ 2 + 1 := by
    have := sq_lt_sq₀ hr2_nn (le_of_lt (lt_of_le_of_lt hr2_nn hr))
    linarith [this.mpr hr]
  exact exp_neg_decay_strictAnti hk ha hs
    (mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by positivity) hsq) hk)

/-- Anti-monotonicity of `dispersionSteepness` in $\mathfrak{g}$ (`new2.tex:724–726`): increasing
$\mathfrak{g}$ strictly decreases the exact dispersion-consistent wave steepness. -/
theorem dispersionSteepness_antimono_g {f g₁ g₂ c₀ k a s : ℝ}
    (hf : 0 < f) (hg₁ : 0 < g₁) (hg₁₂ : g₁ < g₂) (hc₀ : c₀ ≠ 0)
    (hk : 0 < k) (ha : 0 < a) (hs : 0 < s) :
    dispersionSteepness f g₂ c₀ k a s < dispersionSteepness f g₁ c₀ k a s := by
  rw [dispersionSteepness_def, dispersionSteepness_def, dispersionVerticalDecay_def,
    dispersionVerticalDecay_def]
  have hr := ratio_lt_of_g_lt hf hg₁₂ hc₀
  have hr1_nn : 0 ≤ g₁ / (f * |c₀|) :=
    div_nonneg (le_of_lt hg₁) (mul_nonneg (le_of_lt hf) (abs_nonneg _))
  have hsq : (g₁ / (f * |c₀|)) ^ 2 + 1 < (g₂ / (f * |c₀|)) ^ 2 + 1 := by
    have := sq_lt_sq₀ hr1_nn (le_of_lt (lt_of_le_of_lt hr1_nn hr))
    linarith [this.mpr hr]
  exact exp_neg_decay_strictAnti hk ha hs
    (mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by positivity) hsq) hk)

/-- Observational internal-wave steepness range (`\eqref{steep approx}`, `new2.tex:727–730`):
for $2\pi \cdot 10^{-3} \le k \le 2\pi \cdot 10^{-1}\,\mathrm{m^{-1}}$,
$0.5 \le a \le 2.5\,\mathrm{m}$, $m > 0$, and $s \ge 0$, we have $\pi \cdot 10^{-3} \le k a$ and
$k a e^{-ms} \le \pi / 2$. -/
theorem steepness_observational_bounds {k a m s : ℝ}
    (hk_lo : 2 * Real.pi / 1000 ≤ k) (hk_hi : k ≤ 2 * Real.pi / 10)
    (ha_lo : 1 / 2 ≤ a) (ha_hi : a ≤ 5 / 2) (hm : 0 < m) (hs : 0 ≤ s) :
    Real.pi / 1000 ≤ k * a ∧
    k * a * Real.exp (-m * s) ≤ Real.pi / 2 ∧
    (2 * Real.pi / 1000) * (1 / 2 : ℝ) = Real.pi / 1000 ∧
    (2 * Real.pi / 10) * (5 / 2 : ℝ) = Real.pi / 2 := by
  have hpi : 0 ≤ Real.pi := le_of_lt Real.pi_pos
  have hk_nn : 0 ≤ k := le_trans (by positivity) hk_lo
  have ha_nn : 0 ≤ a := le_trans (by norm_num) ha_lo
  have hlo : Real.pi / 1000 ≤ k * a := by
    calc Real.pi / 1000 = (2 * Real.pi / 1000) * (1 / 2) := by ring
      _ ≤ k * a := mul_le_mul hk_lo ha_lo (by norm_num) hk_nn
  have hhi_ka : k * a ≤ Real.pi / 2 := by
    calc k * a ≤ (2 * Real.pi / 10) * (5 / 2) := mul_le_mul hk_hi ha_hi ha_nn (by positivity)
      _ = Real.pi / 2 := by ring
  have hexp : Real.exp (-m * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hhi : k * a * Real.exp (-m * s) ≤ Real.pi / 2 :=
    le_trans (mul_le_of_le_one_right (mul_nonneg hk_nn ha_nn) hexp) hhi_ka
  exact ⟨hlo, hhi, by ring, by ring⟩

/-- Observational internal-wave steepness range at the halocline base (`\eqref{steep approx}`,
`new2.tex:727–730`): when the wave amplitude at the halocline base $s = \mathrm{s}_-$ satisfies
$0.5 \le a e^{-ms} \le 2.5\,\mathrm{m}$ and $2\pi \cdot 10^{-3} \le k \le 2\pi \cdot 10^{-1}$,
we have $\pi \cdot 10^{-3} \le k a e^{-ms} \le \pi / 2$. -/
theorem steepness_haloclineBase_observational_bounds {k a m s : ℝ}
    (hk_lo : 2 * Real.pi / 1000 ≤ k) (hk_hi : k ≤ 2 * Real.pi / 10)
    (ha_lo : 1 / 2 ≤ a * Real.exp (-m * s)) (ha_hi : a * Real.exp (-m * s) ≤ 5 / 2) :
    Real.pi / 1000 ≤ k * a * Real.exp (-m * s) ∧
    k * a * Real.exp (-m * s) ≤ Real.pi / 2 := by
  have hk_nn : 0 ≤ k := le_trans (by positivity) hk_lo
  have hamp_nn : 0 ≤ a * Real.exp (-m * s) := le_trans (by norm_num) ha_lo
  rw [mul_assoc]
  refine ⟨?_, ?_⟩
  · calc Real.pi / 1000 = (2 * Real.pi / 1000) * (1 / 2) := by ring
      _ ≤ k * (a * Real.exp (-m * s)) := mul_le_mul hk_lo ha_lo (by norm_num) hk_nn
  · calc k * (a * Real.exp (-m * s)) ≤ (2 * Real.pi / 10) * (5 / 2) :=
          mul_le_mul hk_hi ha_hi hamp_nn (by positivity)
      _ = Real.pi / 2 := by ring

/-! ### 3. Equation of state, reduced gravity, and Table 1 (`new2.tex:732–769`) -/

/-- Exact reformulation $\mathfrak{g} = g \left(\frac{\rho_1 - \rho_0}{\rho_0}\right)
\left(1 + \frac{\rho_2 - \rho_1}{\rho_1}\right)$ bridging `\eqref{redg}` to the EOS formula
(`new2.tex:739`). -/
theorem HaloclineWaveParams.reducedGravity_eq_eos_form (p : HaloclineWaveParams) :
    p.reducedGravity =
      p.g * ((p.ρ₁ - p.ρ₀) / p.ρ₀) * (1 + (p.ρ₂ - p.ρ₁) / p.ρ₁) := by
  have hρ₁ : p.ρ₁ ≠ 0 := ne_of_gt p.hρ₁
  rw [HaloclineWaveParams.reducedGravity_def]
  have h1 : p.ρ₂ / p.ρ₁ = 1 + (p.ρ₂ - p.ρ₁) / p.ρ₁ := by
    field_simp [hρ₁]
    ring
  rw [h1]
  ring

/-- Linear equation-of-state relative density variation
$\frac{d\rho}{\rho} = -\alpha\, d\mathfrak{T} + \beta\, d\mathfrak{S}$
(`\eqref{densityvariation}`, `new2.tex:734`). -/
def relativeDensityVar (α β dT dS : ℝ) : ℝ :=
  -α * dT + β * dS

lemma relativeDensityVar_def (α β dT dS : ℝ) :
    relativeDensityVar α β dT dS = -α * dT + β * dS := by rfl

/-- EOS-based reduced gravity estimate (`new2.tex:739`):
$\mathfrak{g} = g [-\alpha(\mathfrak{T}_1 - \mathfrak{T}_0) + \beta(\mathfrak{S}_1 -
\mathfrak{S}_0)]
\{1 + [-\alpha(\mathfrak{T}_2 - \mathfrak{T}_1) + \beta(\mathfrak{S}_2 - \mathfrak{S}_1)]\}$. -/
def reducedGravityEOS (α β g T₀ S₀ T₁ S₁ T₂ S₂ : ℝ) : ℝ :=
  g * relativeDensityVar α β (T₁ - T₀) (S₁ - S₀) *
    (1 + relativeDensityVar α β (T₂ - T₁) (S₂ - S₁))

lemma reducedGravityEOS_def (α β g T₀ S₀ T₁ S₁ T₂ S₂ : ℝ) :
    reducedGravityEOS α β g T₀ S₀ T₁ S₁ T₂ S₂ =
      g * relativeDensityVar α β (T₁ - T₀) (S₁ - S₀) *
        (1 + relativeDensityVar α β (T₂ - T₁) (S₂ - S₁)) := by rfl

/-- Reduced gravity $\mathfrak{g}$ for Table 1 Column 1 (`[54]`, `new2.tex:757–763`). -/
def arcticReducedGravityEstimate : ℝ :=
  let α : ℝ := 53 / 1000000
  let β : ℝ := 785 / 1000000
  let drho10 : ℝ := relativeDensityVar α β (0 - (-3 / 2)) (342 / 10 - 34)
  let drho21 : ℝ := relativeDensityVar α β (2 - 0) (349 / 10 - 342 / 10)
  drho10 * (1 + drho21) * (981 / 100)

lemma arcticReducedGravityEstimate_eq_eos :
    arcticReducedGravityEstimate =
      reducedGravityEOS (53 / 1000000) (785 / 1000000) (981 / 100)
        (-3 / 2) 34 0 (342 / 10) 2 (349 / 10) := by
  unfold arcticReducedGravityEstimate reducedGravityEOS
  ring

/-- The Table 1 Column 1 (`[54]`) reduced gravity estimate lies in
$(7.5 \cdot 10^{-4}, 8.5 \cdot 10^{-4})$. -/
theorem arctic_reducedGravity_bounds :
    75 / 100000 < arcticReducedGravityEstimate ∧
    arcticReducedGravityEstimate < 85 / 100000 := by
  unfold arcticReducedGravityEstimate relativeDensityVar
  norm_num

private lemma table1_column_check
    {T₀ S₀ T₁ S₁ T₂ S₂ g_lo0 g_hi0 g_lo g_hi p_lo p_hi s_lo s_hi : ℝ}
    (hpre : 0 < g_lo ∧ (146 / 1000000 : ℝ) ^ 2 * (-1 / 10 : ℝ) ^ 2 ≤ g_lo ^ 2 / 16 ∧
      g_lo0 ≤ g_lo ∧ g_hi ≤ g_hi0 ∧ 0 ≤ p_lo ∧ 0 ≤ p_hi ∧ 0 ≤ s_lo ∧ 0 ≤ s_hi := by norm_num)
    (hg : g_lo <
        reducedGravityEOS (53 / 1000000) (785 / 1000000) (981 / 100) T₀ S₀ T₁ S₁ T₂ S₂ ∧
      reducedGravityEOS (53 / 1000000) (785 / 1000000) (981 / 100)
        T₀ S₀ T₁ S₁ T₂ S₂ < g_hi := by
      unfold reducedGravityEOS relativeDensityVar; constructor <;> norm_num)
    (hp : p_lo ^ 2 < paperThreshold (146 / 1000000) g_hi (-1 / 10) ∧
      paperThreshold (146 / 1000000) g_lo (-1 / 10) < p_hi ^ 2 := by
      simp only [paperThreshold_def]; constructor <;> norm_num)
    (hs : s_lo ^ 2 < sharpThreshold (146 / 1000000) g_hi (-1 / 10) ∧
      sharpThreshold (146 / 1000000) g_lo (-1 / 10) < s_hi ^ 2 := by
      simp only [sharpThreshold_def]; constructor <;> norm_num) :
    let g_est :=
      reducedGravityEOS (53 / 1000000) (785 / 1000000) (981 / 100) T₀ S₀ T₁ S₁ T₂ S₂
    (g_lo0 < g_est ∧ g_est < g_hi0) ∧
    (p_lo < paperLinearThreshold (146 / 1000000) g_est (-1 / 10) ∧
      paperLinearThreshold (146 / 1000000) g_est (-1 / 10) < p_hi) ∧
    (s_lo < sharpLinearThreshold (146 / 1000000) g_est (-1 / 10) ∧
      sharpLinearThreshold (146 / 1000000) g_est (-1 / 10) < s_hi) := by
  rcases hpre with ⟨hg_lo_pos, hregime, hg_lo0, hg_hi0, hp_lo_nn, hp_hi_nn, hs_lo_nn, hs_hi_nn⟩
  rcases hg with ⟨hg_lo, hg_hi⟩
  rcases hp with ⟨hp_lo, hp_hi⟩
  rcases hs with ⟨hs_lo, hs_hi⟩
  have hf_pos : (0 : ℝ) < 146 / 1000000 := by norm_num
  have hf_nn : (0 : ℝ) ≤ 146 / 1000000 := by norm_num
  have hc₀ : (-1 / 10 : ℝ) ≠ 0 := by norm_num
  have hg_est_pos : 0 <
      reducedGravityEOS (53 / 1000000) (785 / 1000000) (981 / 100) T₀ S₀ T₁ S₁ T₂ S₂ :=
    lt_trans hg_lo_pos hg_lo
  have hregime_est : (146 / 1000000 : ℝ) ^ 2 * (-1 / 10 : ℝ) ^ 2 ≤
      reducedGravityEOS (53 / 1000000) (785 / 1000000) (981 / 100) T₀ S₀ T₁ S₁ T₂ S₂ ^ 2 / 16 :=
    le_trans hregime (by nlinarith)
  exact ⟨⟨lt_of_le_of_lt hg_lo0 hg_lo, lt_of_lt_of_le hg_hi hg_hi0⟩,
    ⟨lt_trans (paperLinearThreshold_gt hf_nn hp_lo_nn hp_lo)
        (paperLinearThreshold_antimono_g hf_pos hg_est_pos hg_hi hc₀ hregime_est),
      lt_trans (paperLinearThreshold_antimono_g hf_pos hg_lo_pos hg_lo hc₀ hregime)
        (paperLinearThreshold_lt hf_nn hp_hi_nn hp_hi)⟩,
    ⟨lt_trans (sharpLinearThreshold_gt hf_nn hs_lo_nn hs_lo)
        (sharpLinearThreshold_antimono_g hf_pos hg_est_pos hg_hi hc₀ hregime_est),
      lt_trans (sharpLinearThreshold_antimono_g hf_pos hg_lo_pos hg_lo hc₀ hregime)
        (sharpLinearThreshold_lt hf_nn hs_hi_nn hs_hi)⟩⟩

/-- Table 1 Column 1 (`[54]`, `new2.tex:757–765`):
$\mathfrak{g} \approx 7.6 \cdot 10^{-4}\,\mathrm{m\,s^{-2}}$ and
$\mathscr{T} \approx 8.6 \cdot 10^{-3}$ at $|\csf_0| = 0.1\,\mathrm{m\,s^{-1}}$. -/
theorem table1_col1_54 :
    let α : ℝ := 53 / 1000000; let β : ℝ := 785 / 1000000
    let f : ℝ := 146 / 1000000; let c₀ : ℝ := -1 / 10
    let g_est : ℝ := reducedGravityEOS α β (981 / 100) (-3 / 2) 34 0 (342 / 10) 2 (349 / 10)
    (755 / 1000000 < g_est ∧ g_est < 765 / 1000000) ∧
    (85 / 10000 < paperLinearThreshold f g_est c₀ ∧
      paperLinearThreshold f g_est c₀ < 87 / 10000) ∧
    (190 / 10000 < sharpLinearThreshold f g_est c₀ ∧
      sharpLinearThreshold f g_est c₀ < 193 / 10000) := by
  dsimp only; exact table1_column_check (g_lo := 760 / 1000000) (g_hi := 761 / 1000000)

/-- Table 1 Column 2 (`[57]`, `new2.tex:757–765`):
$\mathfrak{g} \approx 2.1 \cdot 10^{-2}\,\mathrm{m\,s^{-2}}$, while the threshold satisfies
$\mathscr{T}(\mathfrak{g}, |\csf_0| = 0.1) \in (3.0 \cdot 10^{-4}, 3.3 \cdot 10^{-4})$ (and
$\in (3.0 \cdot 10^{-4}, 3.2 \cdot 10^{-4})$ at $\mathfrak{g} = 0.021$), explicitly refuting the
Table 1 printed value $3.1 \cdot 10^{-3}$ which is larger by a factor of $10$. -/
theorem table1_col2_57_and_refutes_printed :
    let α : ℝ := 53 / 1000000; let β : ℝ := 785 / 1000000
    let f : ℝ := 146 / 1000000; let c₀ : ℝ := -1 / 10
    let g_est : ℝ :=
      reducedGravityEOS α β (981 / 100) (-17 / 10) 32 (6 / 10) (3485 / 100) (-5 / 10) (349 / 10)
    (206 / 10000 < g_est ∧ g_est < 211 / 10000) ∧
    (30 / 100000 < paperLinearThreshold f g_est c₀ ∧
      paperLinearThreshold f g_est c₀ < 33 / 100000) ∧
    (30 / 100000 < paperLinearThreshold f (21 / 1000) c₀ ∧
      paperLinearThreshold f (21 / 1000) c₀ < 32 / 100000) ∧
    (paperLinearThreshold f g_est c₀ < 35 / 100000 ∧ (35 / 100000 : ℝ) < 31 / 10000) ∧
    (paperLinearThreshold f (21 / 1000) c₀ < 35 / 100000 ∧ (35 / 100000 : ℝ) < 31 / 10000) ∧
    (69 / 100000 < sharpLinearThreshold f g_est c₀ ∧
      sharpLinearThreshold f g_est c₀ < 72 / 100000) := by
  dsimp only
  have hcol := table1_column_check
    (T₀ := -17 / 10) (S₀ := 32) (T₁ := 6 / 10) (S₁ := 3485 / 100)
    (T₂ := -5 / 10) (S₂ := 349 / 10) (g_lo0 := 206 / 10000) (g_hi0 := 211 / 10000)
    (g_lo := 207 / 10000) (g_hi := 208 / 10000) (p_lo := 30 / 100000) (p_hi := 33 / 100000)
    (s_lo := 69 / 100000) (s_hi := 72 / 100000)
  have h21 := paperLinearThreshold_bounds (f := 146 / 1000000) (g_red := 21 / 1000)
    (c₀ := -1 / 10) (lo := 30 / 100000) (hi := 32 / 100000)
    (by norm_num) (by norm_num) (by norm_num)
    (by rw [paperThreshold_def]; norm_num) (by rw [paperThreshold_def]; norm_num)
  exact ⟨hcol.1, hcol.2.1, h21,
    ⟨by linarith [hcol.2.1.2], by norm_num⟩, ⟨by linarith [h21.2], by norm_num⟩, hcol.2.2⟩

/-- Table 1 Column 3 (Steele et al., `new2.tex:757–765`):
$\mathfrak{g} \approx 2.3 \cdot 10^{-2}\,\mathrm{m\,s^{-2}}$ and
$\mathscr{T} \approx 2.9 \cdot 10^{-4}$ at $|\csf_0| = 0.1\,\mathrm{m\,s^{-1}}$. -/
theorem table1_col3_steele :
    let α : ℝ := 53 / 1000000; let β : ℝ := 785 / 1000000
    let f : ℝ := 146 / 1000000; let c₀ : ℝ := -1 / 10
    let g_est : ℝ := reducedGravityEOS α β (981 / 100) (-15 / 10) 29 (-11 / 10) 32 (-8 / 10) 34
    (228 / 10000 < g_est ∧ g_est < 231 / 10000) ∧
    (27 / 100000 < paperLinearThreshold f g_est c₀ ∧
      paperLinearThreshold f g_est c₀ < 30 / 100000) ∧
    (62 / 100000 < sharpLinearThreshold f g_est c₀ ∧
      sharpLinearThreshold f g_est c₀ < 65 / 100000) := by
  dsimp only; exact table1_column_check (g_lo := 229 / 10000) (g_hi := 230 / 10000)

/-- Table 1 Column 4 (`[58]`, `new2.tex:757–765`):
$\mathfrak{g} \approx 1.5 \cdot 10^{-2}\,\mathrm{m\,s^{-2}}$ and
$\mathscr{T} \approx 4.3 \cdot 10^{-4}$ at $|\csf_0| = 0.1\,\mathrm{m\,s^{-1}}$. -/
theorem table1_col4_58 :
    let α : ℝ := 53 / 1000000; let β : ℝ := 785 / 1000000
    let f : ℝ := 146 / 1000000; let c₀ : ℝ := -1 / 10
    let g_est : ℝ := reducedGravityEOS α β (981 / 100) (-15 / 10) 31 (-1) 33 (-5 / 10) 35
    (149 / 10000 < g_est ∧ g_est < 153 / 10000) ∧
    (42 / 100000 < paperLinearThreshold f g_est c₀ ∧
      paperLinearThreshold f g_est c₀ < 45 / 100000) ∧
    (95 / 100000 < sharpLinearThreshold f g_est c₀ ∧
      sharpLinearThreshold f g_est c₀ < 98 / 100000) := by
  dsimp only; exact table1_column_check (g_lo := 151 / 10000) (g_hi := 152 / 10000)

/-- Table 1 Column 5 (Coachman & Aagaard, `new2.tex:757–765`):
$\mathfrak{g} \approx 2.2 \cdot 10^{-3}\,\mathrm{m\,s^{-2}}$ and
$\mathscr{T} \approx 3.0 \cdot 10^{-3}$ at $|\csf_0| = 0.1\,\mathrm{m\,s^{-1}}$. -/
theorem table1_col5_coachman :
    let α : ℝ := 53 / 1000000; let β : ℝ := 785 / 1000000
    let f : ℝ := 146 / 1000000; let c₀ : ℝ := -1 / 10
    let g_est : ℝ :=
      reducedGravityEOS α β (981 / 100) (-17 / 10) 34 0 (344 / 10) 1 (345 / 10)
    (218 / 100000 < g_est ∧ g_est < 222 / 100000) ∧
    (29 / 10000 < paperLinearThreshold f g_est c₀ ∧
      paperLinearThreshold f g_est c₀ < 31 / 10000) ∧
    (65 / 10000 < sharpLinearThreshold f g_est c₀ ∧
      sharpLinearThreshold f g_est c₀ < 68 / 10000) := by
  dsimp only; exact table1_column_check (g_lo := 219 / 100000) (g_hi := 220 / 100000)

/-- Table 1 Column 6 (Arctic Climate Change, `new2.tex:757–765`):
$\mathfrak{g} \approx 7.7 \cdot 10^{-3}\,\mathrm{m\,s^{-2}}$ and
$\mathscr{T} \approx 8.5 \cdot 10^{-4}$ at $|\csf_0| = 0.1\,\mathrm{m\,s^{-1}}$. -/
theorem table1_col6_acc :
    let α : ℝ := 53 / 1000000; let β : ℝ := 785 / 1000000
    let f : ℝ := 146 / 1000000; let c₀ : ℝ := -1 / 10
    let g_est : ℝ :=
      reducedGravityEOS α β (981 / 100) (-2) (335 / 10) (-2) (345 / 10) (7 / 10) (345 / 10)
    (76 / 10000 < g_est ∧ g_est < 78 / 10000) ∧
    (83 / 100000 < paperLinearThreshold f g_est c₀ ∧
      paperLinearThreshold f g_est c₀ < 86 / 100000) ∧
    (185 / 100000 < sharpLinearThreshold f g_est c₀ ∧
      sharpLinearThreshold f g_est c₀ < 195 / 100000) := by
  dsimp only; exact table1_column_check (g_lo := 769 / 100000) (g_hi := 770 / 100000)

/-- Table 1 Column 7 (Western/Central Arctic Survey, `new2.tex:757–765`):
$\mathfrak{g} \approx 1.5 \cdot 10^{-2}\,\mathrm{m\,s^{-2}}$ and
$\mathscr{T} \approx 4.4 \cdot 10^{-4}$ at $|\csf_0| = 0.1\,\mathrm{m\,s^{-1}}$. -/
theorem table1_col7_wcas :
    let α : ℝ := 53 / 1000000; let β : ℝ := 785 / 1000000
    let f : ℝ := 146 / 1000000; let c₀ : ℝ := -1 / 10
    let g_est : ℝ :=
      reducedGravityEOS α β (981 / 100) (-15 / 10) 31 (-1) 33 (-5 / 10) (345 / 10)
    (149 / 10000 < g_est ∧ g_est < 153 / 10000) ∧
    (42 / 100000 < paperLinearThreshold f g_est c₀ ∧
      paperLinearThreshold f g_est c₀ < 45 / 100000) ∧
    (95 / 100000 < sharpLinearThreshold f g_est c₀ ∧
      sharpLinearThreshold f g_est c₀ < 98 / 100000) := by
  dsimp only; exact table1_column_check (g_lo := 151 / 10000) (g_hi := 152 / 10000)

/-- Table 1 Column 8 (`[42]` January 2014, `new2.tex:757–765`):
$\mathfrak{g} \approx 1.1 \cdot 10^{-2}\,\mathrm{m\,s^{-2}}$ and
$\mathscr{T} \approx 5.9 \cdot 10^{-4}$ at $|\csf_0| = 0.1\,\mathrm{m\,s^{-1}}$. -/
theorem table1_col8_42_jan :
    let α : ℝ := 53 / 1000000; let β : ℝ := 785 / 1000000
    let f : ℝ := 146 / 1000000; let c₀ : ℝ := -1 / 10
    let g_est : ℝ :=
      reducedGravityEOS α β (981 / 100) (-2) (325 / 10) (-5 / 10) 34 (15 / 10) (345 / 10)
    (106 / 10000 < g_est ∧ g_est < 111 / 10000) ∧
    (58 / 100000 < paperLinearThreshold f g_est c₀ ∧
      paperLinearThreshold f g_est c₀ < 62 / 100000) ∧
    (13 / 10000 < sharpLinearThreshold f g_est c₀ ∧
      sharpLinearThreshold f g_est c₀ < 14 / 10000) := by
  dsimp only; exact table1_column_check (g_lo := 107 / 10000) (g_hi := 108 / 10000)

/-- Table 1 Column 9 (`[42]` July 2014, `new2.tex:757–765`):
$\mathfrak{g} \approx 5 \cdot 10^{-4}\,\mathrm{m\,s^{-2}}$ and
$\mathscr{T} \approx 1.3 \cdot 10^{-2}$ at $|\csf_0| = 0.1\,\mathrm{m\,s^{-1}}$. -/
theorem table1_col9_42_jul :
    let α : ℝ := 53 / 1000000; let β : ℝ := 785 / 1000000
    let f : ℝ := 146 / 1000000; let c₀ : ℝ := -1 / 10
    let g_est : ℝ :=
      reducedGravityEOS α β (981 / 100) (-2) 34 0 (342 / 10) 2 (345 / 10)
    (49 / 100000 < g_est ∧ g_est < 51 / 100000) ∧
    (128 / 10000 < paperLinearThreshold f g_est c₀ ∧
      paperLinearThreshold f g_est c₀ < 132 / 10000) ∧
    (285 / 10000 < sharpLinearThreshold f g_est c₀ ∧
      sharpLinearThreshold f g_est c₀ < 295 / 10000) := by
  dsimp only; exact table1_column_check (g_lo := 500 / 1000000) (g_hi := 501 / 1000000)

/-- Comparison of all nine Table 1 datasets against the observational internal-wave steepness
range `\eqref{steep approx}` (`new2.tex:769`): for all nine columns, even the sharp threshold
`sharpLinearThreshold` lies well below $\pi / 2$ (specifically $< 0.03 < \pi / 2$), and for six of
the nine columns (`[57]`, Steele et al., `[58]`, ACC, WCAS, `[42]` Jan 2014) it lies below the
lower steepness bound $\pi \cdot 10^{-3}$. -/
theorem arctic_table1_sharpThreshold_below_steepness :
    let α : ℝ := 53 / 1000000; let β : ℝ := 785 / 1000000
    let f : ℝ := 146 / 1000000; let c₀ : ℝ := -1 / 10; let g : ℝ := 981 / 100
    sharpLinearThreshold f (reducedGravityEOS α β g (-3 / 2) 34 0 (342 / 10) 2 (349 / 10)) c₀ <
      Real.pi / 2 ∧
    sharpLinearThreshold f
      (reducedGravityEOS α β g (-17 / 10) 32 (6 / 10) (3485 / 100) (-5 / 10) (349 / 10)) c₀ <
      Real.pi / 1000 ∧
    sharpLinearThreshold f (reducedGravityEOS α β g (-15 / 10) 29 (-11 / 10) 32 (-8 / 10) 34) c₀ <
      Real.pi / 1000 ∧
    sharpLinearThreshold f (reducedGravityEOS α β g (-15 / 10) 31 (-1) 33 (-5 / 10) 35) c₀ <
      Real.pi / 1000 ∧
    sharpLinearThreshold f
      (reducedGravityEOS α β g (-17 / 10) 34 0 (344 / 10) 1 (345 / 10)) c₀ <
      Real.pi / 2 ∧
    sharpLinearThreshold f
      (reducedGravityEOS α β g (-2) (335 / 10) (-2) (345 / 10) (7 / 10) (345 / 10)) c₀ <
      Real.pi / 1000 ∧
    sharpLinearThreshold f
      (reducedGravityEOS α β g (-15 / 10) 31 (-1) 33 (-5 / 10) (345 / 10)) c₀ <
      Real.pi / 1000 ∧
    sharpLinearThreshold f
      (reducedGravityEOS α β g (-2) (325 / 10) (-5 / 10) 34 (15 / 10) (345 / 10)) c₀ <
      Real.pi / 1000 ∧
    sharpLinearThreshold f (reducedGravityEOS α β g (-2) 34 0 (342 / 10) 2 (345 / 10)) c₀ <
      Real.pi / 2 := by
  dsimp only
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have h1 := table1_col1_54.2.2.2
  have h2 := table1_col2_57_and_refutes_printed.2.2.2.2.2.2
  have h3 := table1_col3_steele.2.2.2
  have h4 := table1_col4_58.2.2.2
  have h5 := table1_col5_coachman.2.2.2
  have h6 := table1_col6_acc.2.2.2
  have h7 := table1_col7_wcas.2.2.2
  have h8 := table1_col8_42_jan.2.2.2
  have h9 := table1_col9_42_jul.2.2.2
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

/-! ### 4. Vertical decay rate range and shallow-depth attenuation (`new2.tex:770–778`) -/

/-- Vertical decay rate range (`new2.tex:770–773`): for $f = 1.46 \cdot 10^{-4}\,\mathrm{s^{-1}}$,
$\csf_0 = -0.1\,\mathrm{m\,s^{-1}}$, $\mathfrak{g} \in [7.5 \cdot 10^{-4}, 2.3 \cdot 10^{-2}]$,
and $k \in [2\pi \cdot 10^{-3}, 2\pi \cdot 10^{-2}]$, both the approximate and dispersion-consistent
decay rates satisfy $0.3 < m_{\mathrm{app}} \le m < 100\,\mathrm{m^{-1}}$. -/
theorem arctic_v3_verticalDecay_bounds {g_red k : ℝ}
    (hg_lo : 75 / 100000 ≤ g_red) (hg_hi : g_red ≤ 23 / 1000)
    (hk_lo : 2 * Real.pi / 1000 ≤ k) (hk_hi : k ≤ 2 * Real.pi / 100) :
    let f : ℝ := 146 / 1000000
    let c₀ : ℝ := -1 / 10
    3 / 10 < approxVerticalDecay f g_red c₀ k ∧
    approxVerticalDecay f g_red c₀ k ≤ dispersionVerticalDecay f g_red c₀ k ∧
    dispersionVerticalDecay f g_red c₀ k < 100 := by
  dsimp only
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hfc : (146 / 1000000 : ℝ) * |(-1 / 10 : ℝ)| = 146 / 10000000 := by norm_num
  have hk_gt : (2 * 3.14 / 1000 : ℝ) < k := by linarith
  have hk_lt : k < (2 * 3.1416 / 100 : ℝ) := by linarith
  have hk_pos : 0 < k := by linarith
  set r : ℝ := g_red / ((146 / 1000000 : ℝ) * |(-1 / 10 : ℝ)|)
  have hr_lo : (75 / 100000 : ℝ) / (146 / 10000000) ≤ r := by
    dsimp [r]; rw [hfc]; exact div_le_div_of_nonneg_right hg_lo (by norm_num)
  have hr_hi : r ≤ (23 / 1000 : ℝ) / (146 / 10000000) := by
    dsimp [r]; rw [hfc]; exact div_le_div_of_nonneg_right hg_hi (by norm_num)
  have hr_nn : 0 ≤ r := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [approxVerticalDecay_def]
    change 3 / 10 < r * k
    have hmul : ((75 / 100000 : ℝ) / (146 / 10000000)) * (2 * 3.14 / 1000) < r * k :=
      mul_lt_mul' hr_lo hk_gt (by norm_num) (by positivity)
    linarith [show (3 / 10 : ℝ) < ((75 / 100000 : ℝ) / (146 / 10000000)) * (2 * 3.14 / 1000) by
      norm_num]
  · rw [approxVerticalDecay_def, dispersionVerticalDecay_def]
    change r * k ≤ k * Real.sqrt (r ^ 2 + 1)
    have hsqrt : Real.sqrt (r ^ 2) ≤ Real.sqrt (r ^ 2 + 1) := Real.sqrt_le_sqrt (by linarith)
    rw [Real.sqrt_sq hr_nn] at hsqrt
    nlinarith
  · rw [dispersionVerticalDecay_def]
    change k * Real.sqrt (r ^ 2 + 1) < 100
    have hsqrt_le : Real.sqrt (r ^ 2 + 1) ≤
        Real.sqrt (((23 / 1000 : ℝ) / (146 / 10000000)) ^ 2 + 1) :=
      Real.sqrt_le_sqrt (by nlinarith)
    have hprod_lt : k * Real.sqrt (r ^ 2 + 1) <
        (2 * 3.1416 / 100 : ℝ) * Real.sqrt (((23 / 1000 : ℝ) / (146 / 10000000)) ^ 2 + 1) :=
      calc k * Real.sqrt (r ^ 2 + 1)
          ≤ k * Real.sqrt (((23 / 1000 : ℝ) / (146 / 10000000)) ^ 2 + 1) :=
            mul_le_mul_of_nonneg_left hsqrt_le (le_of_lt hk_pos)
        _ < (2 * 3.1416 / 100 : ℝ) *
              Real.sqrt (((23 / 1000 : ℝ) / (146 / 10000000)) ^ 2 + 1) :=
            mul_lt_mul_of_pos_right hk_lt (Real.sqrt_pos.mpr (by positivity))
    have hupper_sq : ((2 * 3.1416 / 100 : ℝ) *
        Real.sqrt (((23 / 1000 : ℝ) / (146 / 10000000)) ^ 2 + 1)) ^ 2 < 100 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
    exact lt_trans hprod_lt
      ((sq_lt_sq₀ (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) (by norm_num)).mp hupper_sq)

/-- Ratio between shallow wave steepness at depth $\mathrm{s}_- + \delta$ and halocline-base
steepness at $\mathrm{s}_-$ (`new2.tex:775–777`). -/
theorem steepness_depth_ratio (k a m s_minus δ : ℝ) (hk : k ≠ 0) (ha : a ≠ 0) :
    (k * a * Real.exp (-m * (s_minus + δ))) / (k * a * Real.exp (-m * s_minus)) =
      Real.exp (-m * δ) := by
  have hexp : Real.exp (-m * (s_minus + δ)) = Real.exp (-m * s_minus) * Real.exp (-m * δ) := by
    rw [← Real.exp_add]; congr 1; ring
  have hne : Real.exp (-m * s_minus) ≠ 0 := Real.exp_ne_zero _
  rw [hexp]; field_simp [hk, ha, hne]

/-- Vertical attenuation bound (`new2.tex:778`): for $m \ge 0.3\,\mathrm{m^{-1}}$ and
$\delta \ge 10\,\mathrm{m}$, the steepness attenuation factor satisfies $e^{-m\delta} < 0.05$. -/
theorem exp_neg_decay_lt_of_ge {m δ : ℝ} (hm : 3 / 10 ≤ m) (hδ : 10 ≤ δ) :
    Real.exp (-m * δ) < 5 / 100 := by
  have hmul : (3 : ℝ) ≤ m * δ := by nlinarith
  have hexp_le : Real.exp (-m * δ) ≤ Real.exp (-3) := Real.exp_le_exp.mpr (by linarith)
  have h3 : Real.exp (-3 : ℝ) = (Real.exp 1 ^ 3)⁻¹ := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.exp_neg, ← Real.exp_nat_mul, mul_one]
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hpow : (20 : ℝ) < Real.exp 1 ^ 3 := by
    have h1 : (20 : ℝ) < (2.7182818283 : ℝ) ^ 3 := by norm_num
    have h2 : (2.7182818283 : ℝ) ^ 3 < Real.exp 1 ^ 3 := by gcongr
    linarith
  have hinv : (Real.exp 1 ^ 3)⁻¹ < 5 / 100 := by
    rw [show (5 / 100 : ℝ) = (20 : ℝ)⁻¹ by norm_num, inv_lt_inv₀ (by positivity) (by norm_num)]
    exact hpow
  linarith

end Papers.arxiv_2509_21378
