module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanisław M. S. Halkiewicz, "Compatibility
   and Exclusivity of Loss Functions under Statistical Optimality", arXiv:2507.12447v5,
   https://arxiv.org/abs/2507.12447. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Convex.Function
public import PaperLib.Statistics.Estimation.QuantileRegression.Basic
public import Papers.arxiv_2507_12447.Setup
public import TauCeti.Probability.Quantile

/-!
# Quantile Scores, Asymmetry Levels, and Pinball Optimality

Formalization of the generalized piecewise linear quantile score family and deterministic
quantile-optimality machinery of Section 3.1 (lines 171--236) of
Halkiewicz (`arXiv:2507.12447v5`, `metrika-manuscript.tex`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2507_12447.gplScoreVal`, `Papers.arxiv_2507_12447.gplQuantileScore`,
  `Papers.arxiv_2507_12447.quantileCheckLoss`, `Papers.arxiv_2507_12447.GPLQuantileSpace`:
  generalized piecewise linear quantile scores
  $L_{\tau,g,h}(\theta,a) = (\mathbf{1}\{\theta < a\} - \tau)(g(a) - g(\theta)) + h(\theta)$.
- `Papers.arxiv_2507_12447.gplQuantileScore_eq_imp_h_eq`,
  `Papers.arxiv_2507_12447.gplQuantileScore_eq_imp_tau_eq`,
  `Papers.arxiv_2507_12447.GPLQuantileClass`,
  `Papers.arxiv_2507_12447.disjoint_gplQuantileClass`,
  `Papers.arxiv_2507_12447.existsUnique_gplQuantileClass`,
  `Papers.arxiv_2507_12447.gplLevel`: identifiability of $h$ and $\tau(L)$ and the partition
  $\mathscr{L}_{\mathrm{q}} = \bigsqcup_{\tau \in (0,1)} \mathcal{L}_\tau$.
- `Papers.arxiv_2507_12447.affine_of_convexOn_gplQuantileScore`,
  `Papers.arxiv_2507_12447.convexComb_gplQuantileScore`: convexity rigidity on
  $\Theta = \mathbb{R}$ and convex mixtures across quantile levels.
- `Papers.arxiv_2507_12447.checkLoss_sub_checkLoss_eq`,
  `Papers.arxiv_2507_12447.integral_checkLoss_quantile_le`,
  `Papers.arxiv_2507_12447.cdf_eq_tau_of_isMinimizer_checkLoss`: Knight's pinball identity,
  pinball bounds, and check-loss quantile minimization.
- `Papers.arxiv_2507_12447.IsRegularQuantileLaw`,
  `Papers.arxiv_2507_12447.IsRegularQuantileLaw.integral_gplQuantileScore_lt`:
  Assumption 1 regularity and strict deterministic minimality of
  `MeasureTheory.Measure.quantile` for all generalized piecewise linear quantile scores.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2507_12447

/-! ### Generalized piecewise linear quantile scores (`\label{eq:gpl}`) -/

/-- Pointwise generalized piecewise linear quantile score value
$(\mathbf{1}\{\theta < a\} - \tau)(g(a) - g(\theta))$ (`\label{eq:gpl}`). -/
noncomputable def gplScoreVal (τ : ℝ) (g : ℝ → ℝ) (θ a : ℝ) : ℝ :=
  ((if θ < a then (1 : ℝ) else 0) - τ) * (g a - g θ)

theorem gplScoreVal_def (τ : ℝ) (g : ℝ → ℝ) (θ a : ℝ) :
    gplScoreVal τ g θ a = ((if θ < a then (1 : ℝ) else 0) - τ) * (g a - g θ) := by
  unfold gplScoreVal; rfl

@[simp]
theorem gplScoreVal_diag (τ : ℝ) (g : ℝ → ℝ) (θ : ℝ) : gplScoreVal τ g θ θ = 0 := by
  simp [gplScoreVal_def]

/-- Koenker's pinball (check) loss $\rho_\tau(u) = (\tau - \mathbf{1}\{u < 0\}) u$. -/
noncomputable def checkLoss (τ u : ℝ) : ℝ :=
  (τ - if u < 0 then 1 else 0) * u

@[simp]
theorem checkLoss_zero (τ : ℝ) : checkLoss τ 0 = 0 := by
  unfold checkLoss; simp

theorem checkLoss_of_nonneg {τ u : ℝ} (hu : 0 ≤ u) : checkLoss τ u = τ * u := by
  unfold checkLoss
  split_ifs with h
  · exact absurd h (not_lt.mpr hu)
  · ring

theorem checkLoss_of_nonpos {τ u : ℝ} (hu : u ≤ 0) : checkLoss τ u = (τ - 1) * u := by
  unfold checkLoss
  rcases eq_or_lt_of_le hu with rfl | hlt
  · simp
  · split_ifs with h
    · rfl
    · exact absurd hlt h

theorem checkLoss_nonneg {τ : ℝ} (hτ : 0 ≤ τ ∧ τ ≤ 1) (u : ℝ) : 0 ≤ checkLoss τ u := by
  rcases le_total u 0 with hu | hu
  · rw [checkLoss_of_nonpos hu]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hτ.2) hu
  · rw [checkLoss_of_nonneg hu]
    exact mul_nonneg hτ.1 hu

theorem continuous_checkLoss (τ : ℝ) : Continuous (checkLoss τ) := by
  have hfun : checkLoss τ = fun u : ℝ ↦ if u ≤ 0 then (τ - 1) * u else τ * u := by
    ext u
    split_ifs with hu
    · exact checkLoss_of_nonpos hu
    · exact checkLoss_of_nonneg (not_le.mp hu).le
  rw [hfun]
  exact continuous_if_le continuous_id continuous_const
    (continuous_const.mul continuous_id).continuousOn
    (continuous_const.mul continuous_id).continuousOn
    fun x hx ↦ by rw [hx]; ring

theorem abs_checkLoss_sub_checkLoss_le {τ : ℝ} (hτ : 0 ≤ τ ∧ τ ≤ 1) (u v : ℝ) :
    |checkLoss τ u - checkLoss τ v| ≤ |u - v| := by
  have hτ_abs : |τ| ≤ 1 := abs_le.mpr ⟨by linarith [hτ.1], hτ.2⟩
  have h1τ_abs : |τ - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  rcases le_total u 0 with hu | hu <;> rcases le_total v 0 with hv | hv
  · rw [checkLoss_of_nonpos hu, checkLoss_of_nonpos hv, ← mul_sub, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) h1τ_abs
  · rw [checkLoss_of_nonpos hu, checkLoss_of_nonneg hv, abs_of_nonpos (by linarith : u - v ≤ 0)]
    refine abs_le.mpr ⟨?_, ?_⟩
    · have h1 : 0 ≤ (τ - 2) * u := mul_nonneg_of_nonpos_of_nonpos (by linarith [hτ.2]) hu
      have h2 : 0 ≤ (1 - τ) * v := mul_nonneg (by linarith [hτ.2]) hv
      linarith
    · have h1 : 0 ≤ (1 + τ) * v := mul_nonneg (by linarith [hτ.1]) hv
      have h2 : 0 ≤ τ * (-u) := mul_nonneg hτ.1 (neg_nonneg.mpr hu)
      linarith
  · rw [checkLoss_of_nonneg hu, checkLoss_of_nonpos hv, abs_of_nonneg (by linarith : 0 ≤ u - v)]
    refine abs_le.mpr ⟨?_, ?_⟩
    · have h1 : 0 ≤ (1 + τ) * u := mul_nonneg (by linarith [hτ.1]) hu
      have h2 : 0 ≤ τ * (-v) := mul_nonneg hτ.1 (neg_nonneg.mpr hv)
      linarith
    · have h1 : 0 ≤ (τ - 2) * v := mul_nonneg_of_nonpos_of_nonpos (by linarith [hτ.2]) hv
      have h2 : 0 ≤ (1 - τ) * u := mul_nonneg (by linarith [hτ.2]) hu
      linarith
  · rw [checkLoss_of_nonneg hu, checkLoss_of_nonneg hv, ← mul_sub, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hτ_abs

/-- For strictly increasing $g$, the score $(\mathbf{1}\{\theta < a\} - \tau)(g(a) - g(\theta))$
equals Koenker's check loss $\rho_\tau(g(\theta) - g(a))$. -/
theorem gplScoreVal_eq_checkLoss {τ : ℝ} {g : ℝ → ℝ} (hg : StrictMono g) (θ a : ℝ) :
    gplScoreVal τ g θ a = checkLoss τ (g θ - g a) := by
  rw [gplScoreVal_def]
  split_ifs with h
  · have hle : g θ - g a ≤ 0 := sub_nonpos.mpr (hg h).le
    rw [checkLoss_of_nonpos hle]
    ring
  · have hge : 0 ≤ g θ - g a := sub_nonneg.mpr (hg.monotone (not_lt.mp h))
    rw [checkLoss_of_nonneg hge]
    ring

theorem gplScoreVal_nonneg {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) {g : ℝ → ℝ} (hg : StrictMono g)
    (θ a : ℝ) : 0 ≤ gplScoreVal τ g θ a := by
  rw [gplScoreVal_eq_checkLoss hg]
  exact checkLoss_nonneg ⟨hτ0, hτ1⟩ _

/-- Generalized piecewise linear quantile score
$L_{\tau,g,h}(\theta, a) = (\mathbf{1}\{\theta < a\} - \tau)(g(a) - g(\theta)) + h(\theta)$
packaged as a `Loss Θ ℝ` (`\label{eq:gpl}`). -/
noncomputable def gplQuantileScore (Θ : Set ℝ) (τ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ < 1) (g : ℝ → ℝ)
    (hg_cont : Continuous g) (hg_mono : StrictMono g) (h : Θ → ℝ) (hh_meas : Measurable h)
    (hh_nn : ∀ θ, 0 ≤ h θ) : Loss Θ ℝ where
  toFun θ a := gplScoreVal τ g θ.1 a + h θ
  measurable_toFun := by
    have heq : Function.uncurry (fun θ : Θ ↦ fun a : ℝ ↦ gplScoreVal τ g θ.1 a + h θ) =
        fun p : Θ × ℝ ↦ checkLoss τ (g p.1.1 - g p.2) + h p.1 := by
      ext ⟨θ, a⟩; simp [gplScoreVal_eq_checkLoss hg_mono]
    rw [heq]
    have hm1 : Measurable (fun p : Θ × ℝ ↦ g p.1.1) :=
      hg_cont.measurable.comp (measurable_subtype_coe.comp measurable_fst)
    have hm2 : Measurable (fun p : Θ × ℝ ↦ g p.2) :=
      hg_cont.measurable.comp measurable_snd
    exact ((continuous_checkLoss τ).measurable.comp (hm1.sub hm2)).add
      (hh_meas.comp measurable_fst)
  nonneg θ a := add_nonneg (gplScoreVal_nonneg hτ0.le hτ1.le hg_mono θ.1 a) (hh_nn θ)
  continuous_snd θ := by
    have heq : (fun a : ℝ ↦ gplScoreVal τ g θ.1 a + h θ) =
        fun a : ℝ ↦ checkLoss τ (g θ.1 - g a) + h θ := by
      ext a; exact congrArg (· + h θ) (gplScoreVal_eq_checkLoss hg_mono θ.1 a)
    rw [heq]
    exact ((continuous_checkLoss τ).comp (continuous_const.sub hg_cont)).add
      continuous_const

@[simp]
theorem gplQuantileScore_apply (Θ : Set ℝ) (τ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ < 1) (g : ℝ → ℝ)
    (hg_cont : Continuous g) (hg_mono : StrictMono g) (h : Θ → ℝ) (hh_meas : Measurable h)
    (hh_nn : ∀ θ, 0 ≤ h θ) (θ : Θ) (a : ℝ) :
    gplQuantileScore Θ τ hτ0 hτ1 g hg_cont hg_mono h hh_meas hh_nn θ a =
      gplScoreVal τ g θ.1 a + h θ := by
  unfold gplQuantileScore; rfl

/-- The canonical check loss $L_{\tau,\mathrm{id},0}(\theta, a) = \rho_\tau(\theta - a)$
(`line 183`). -/
noncomputable def quantileCheckLoss (Θ : Set ℝ) (τ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    Loss Θ ℝ :=
  gplQuantileScore Θ τ hτ0 hτ1 id continuous_id strictMono_id (fun _ ↦ 0) measurable_const
    (fun _ ↦ le_rfl)

theorem quantileCheckLoss_def (Θ : Set ℝ) (τ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    quantileCheckLoss Θ τ hτ0 hτ1 = gplQuantileScore Θ τ hτ0 hτ1 id continuous_id strictMono_id
      (fun _ ↦ 0) measurable_const (fun _ ↦ le_rfl) := by
  unfold quantileCheckLoss; rfl

@[simp]
theorem quantileCheckLoss_apply (Θ : Set ℝ) (τ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ < 1) (θ : Θ)
    (a : ℝ) :
    quantileCheckLoss Θ τ hτ0 hτ1 θ a = checkLoss τ ((θ : ℝ) - a) := by
  rw [quantileCheckLoss_def, gplQuantileScore_apply, gplScoreVal_eq_checkLoss strictMono_id]
  simp

/-- The family $\mathscr{L}_{\mathrm{q}}$ of all generalized piecewise linear quantile scores on
parameter space $\Theta$ (`\label{eq:gpl}`). -/
def GPLQuantileSpace (Θ : Set ℝ) : Set (Loss Θ ℝ) :=
  {L | ∃ (τ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ < 1) (g : ℝ → ℝ) (hg_cont : Continuous g)
    (hg_mono : StrictMono g) (h : Θ → ℝ) (hh_meas : Measurable h) (hh_nn : ∀ θ, 0 ≤ h θ),
    L = gplQuantileScore Θ τ hτ0 hτ1 g hg_cont hg_mono h hh_meas hh_nn}

theorem mem_gplQuantileSpace_iff {Θ : Set ℝ} {L : Loss Θ ℝ} :
    L ∈ GPLQuantileSpace Θ ↔
      ∃ (τ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ < 1) (g : ℝ → ℝ) (hg_cont : Continuous g)
        (hg_mono : StrictMono g) (h : Θ → ℝ) (hh_meas : Measurable h) (hh_nn : ∀ θ, 0 ≤ h θ),
        L = gplQuantileScore Θ τ hτ0 hτ1 g hg_cont hg_mono h hh_meas hh_nn := by
  unfold GPLQuantileSpace; rfl

theorem gplQuantileScore_mem_gplQuantileSpace (Θ : Set ℝ) (τ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (g : ℝ → ℝ) (hg_cont : Continuous g) (hg_mono : StrictMono g) (h : Θ → ℝ)
    (hh_meas : Measurable h) (hh_nn : ∀ θ, 0 ≤ h θ) :
    gplQuantileScore Θ τ hτ0 hτ1 g hg_cont hg_mono h hh_meas hh_nn ∈ GPLQuantileSpace Θ :=
  ⟨τ, hτ0, hτ1, g, hg_cont, hg_mono, h, hh_meas, hh_nn, rfl⟩

theorem quantileCheckLoss_mem_gplQuantileSpace (Θ : Set ℝ) (τ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    quantileCheckLoss Θ τ hτ0 hτ1 ∈ GPLQuantileSpace Θ :=
  ⟨τ, hτ0, hτ1, id, continuous_id, strictMono_id, fun _ ↦ 0, measurable_const, fun _ ↦ le_rfl,
    quantileCheckLoss_def Θ τ hτ0 hτ1⟩

/-! ### Identifiability of $h$ and $\tau(L)$ and asymmetry classes $\mathcal{L}_\tau$ -/

/-- Equality of two generalized piecewise linear quantile scores forces $h = h'$ (evaluating at
$a = \theta$). -/
theorem gplQuantileScore_eq_imp_h_eq {Θ : Set ℝ} {τ τ' : ℝ} {hτ0 : 0 < τ} {hτ1 : τ < 1}
    {hτ'0 : 0 < τ'} {hτ'1 : τ' < 1} {g g' : ℝ → ℝ} {hg_cont : Continuous g}
    {hg_mono : StrictMono g} {hg'_cont : Continuous g'} {hg'_mono : StrictMono g'}
    {h h' : Θ → ℝ} {hh_meas : Measurable h} {hh_nn : ∀ θ, 0 ≤ h θ}
    {hh'_meas : Measurable h'} {hh'_nn : ∀ θ, 0 ≤ h' θ}
    (heq : gplQuantileScore Θ τ hτ0 hτ1 g hg_cont hg_mono h hh_meas hh_nn =
      gplQuantileScore Θ τ' hτ'0 hτ'1 g' hg'_cont hg'_mono h' hh'_meas hh'_nn) :
    h = h' := by
  ext θ
  have hpt := congrArg (fun L : Loss Θ ℝ ↦ L θ θ.1) heq
  simpa only [gplQuantileScore_apply, gplScoreVal_diag, zero_add] using hpt

/-- Whenever $\Theta$ has at least two points, equality of two generalized piecewise linear quantile
scores uniquely identifies the asymmetry level $\tau = \tau'$ (`lines 184--187`). -/
theorem gplQuantileScore_eq_imp_tau_eq {Θ : Set ℝ} (hnt : Nontrivial Θ) {τ τ' : ℝ}
    {hτ0 : 0 < τ} {hτ1 : τ < 1} {hτ'0 : 0 < τ'} {hτ'1 : τ' < 1} {g g' : ℝ → ℝ}
    {hg_cont : Continuous g} {hg_mono : StrictMono g} {hg'_cont : Continuous g'}
    {hg'_mono : StrictMono g'} {h h' : Θ → ℝ} {hh_meas : Measurable h} {hh_nn : ∀ θ, 0 ≤ h θ}
    {hh'_meas : Measurable h'} {hh'_nn : ∀ θ, 0 ≤ h' θ}
    (heq : gplQuantileScore Θ τ hτ0 hτ1 g hg_cont hg_mono h hh_meas hh_nn =
      gplQuantileScore Θ τ' hτ'0 hτ'1 g' hg'_cont hg'_mono h' hh'_meas hh'_nn) :
    τ = τ' := by
  have hh : h = h' := gplQuantileScore_eq_imp_h_eq heq
  obtain ⟨θ₀, θ₁, hne⟩ := exists_pair_ne Θ
  wlog hlt : (θ₀ : ℝ) < (θ₁ : ℝ) generalizing θ₀ θ₁
  · exact this θ₁ θ₀ hne.symm
      (lt_of_le_of_ne (not_lt.mp hlt) (Subtype.coe_ne_coe.mpr hne.symm))
  have hev01 := congrArg (fun L : Loss Θ ℝ ↦ L θ₀ θ₁.1) heq
  have hev10 := congrArg (fun L : Loss Θ ℝ ↦ L θ₁ θ₀.1) heq
  have hnot : ¬ (θ₁ : ℝ) < (θ₀ : ℝ) := not_lt.mpr hlt.le
  simp only [gplQuantileScore_apply, gplScoreVal_def, hh, hlt, hnot, ↓reduceIte] at hev01 hev10
  have h1 : (1 - τ) * (g θ₁.1 - g θ₀.1) = (1 - τ') * (g' θ₁.1 - g' θ₀.1) := by linarith
  have h2 : τ * (g θ₁.1 - g θ₀.1) = τ' * (g' θ₁.1 - g' θ₀.1) := by linarith
  have hdiff : g θ₁.1 - g θ₀.1 = g' θ₁.1 - g' θ₀.1 := by linarith
  have hpos : 0 < g θ₁.1 - g θ₀.1 := sub_pos.mpr (hg_mono hlt)
  rw [← hdiff] at h2
  exact mul_right_cancel₀ hpos.ne' h2

/-- The $\tau$-quantile class $\mathcal{L}_\tau := \{L \in \mathscr{L}_{\mathrm{q}} : \tau(L) =
\tau\}$ of generalized piecewise linear quantile scores at level $\tau$ (`line 187`). -/
def GPLQuantileClass (Θ : Set ℝ) (τ : ℝ) : Set (Loss Θ ℝ) :=
  {L | ∃ (hτ0 : 0 < τ) (hτ1 : τ < 1) (g : ℝ → ℝ) (hg_cont : Continuous g)
    (hg_mono : StrictMono g) (h : Θ → ℝ) (hh_meas : Measurable h) (hh_nn : ∀ θ, 0 ≤ h θ),
    L = gplQuantileScore Θ τ hτ0 hτ1 g hg_cont hg_mono h hh_meas hh_nn}

theorem mem_gplQuantileClass_iff {Θ : Set ℝ} {τ : ℝ} {L : Loss Θ ℝ} :
    L ∈ GPLQuantileClass Θ τ ↔
      ∃ (hτ0 : 0 < τ) (hτ1 : τ < 1) (g : ℝ → ℝ) (hg_cont : Continuous g)
        (hg_mono : StrictMono g) (h : Θ → ℝ) (hh_meas : Measurable h) (hh_nn : ∀ θ, 0 ≤ h θ),
        L = gplQuantileScore Θ τ hτ0 hτ1 g hg_cont hg_mono h hh_meas hh_nn := by
  unfold GPLQuantileClass; rfl

theorem gplQuantileClass_subset_gplQuantileSpace (Θ : Set ℝ) (τ : ℝ) :
    GPLQuantileClass Θ τ ⊆ GPLQuantileSpace Θ := by
  rintro L ⟨hτ0, hτ1, g, hg_cont, hg_mono, h, hh_meas, hh_nn, rfl⟩
  exact gplQuantileScore_mem_gplQuantileSpace Θ τ hτ0 hτ1 g hg_cont hg_mono h hh_meas hh_nn

theorem gplQuantileScore_mem_gplQuantileClass (Θ : Set ℝ) (τ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (g : ℝ → ℝ) (hg_cont : Continuous g) (hg_mono : StrictMono g) (h : Θ → ℝ)
    (hh_meas : Measurable h) (hh_nn : ∀ θ, 0 ≤ h θ) :
    gplQuantileScore Θ τ hτ0 hτ1 g hg_cont hg_mono h hh_meas hh_nn ∈ GPLQuantileClass Θ τ :=
  ⟨hτ0, hτ1, g, hg_cont, hg_mono, h, hh_meas, hh_nn, rfl⟩

theorem quantileCheckLoss_mem_gplQuantileClass (Θ : Set ℝ) (τ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    quantileCheckLoss Θ τ hτ0 hτ1 ∈ GPLQuantileClass Θ τ :=
  ⟨hτ0, hτ1, id, continuous_id, strictMono_id, fun _ ↦ 0, measurable_const, fun _ ↦ le_rfl,
    quantileCheckLoss_def Θ τ hτ0 hτ1⟩

/-- Distinct quantile levels $\tau \neq \tau'$ give disjoint classes $\mathcal{L}_\tau$ and
$\mathcal{L}_{\tau'}$ whenever $\Theta$ has at least two points. -/
theorem disjoint_gplQuantileClass {Θ : Set ℝ} (hnt : Nontrivial Θ) {τ τ' : ℝ} (hne : τ ≠ τ') :
    Disjoint (GPLQuantileClass Θ τ) (GPLQuantileClass Θ τ') := by
  rw [Set.disjoint_left]
  rintro L ⟨hτ0, hτ1, g, hg_cont, hg_mono, h, hh_meas, hh_nn, rfl⟩
    ⟨hτ'0, hτ'1, g', hg'_cont, hg'_mono, h', hh'_meas, hh'_nn, heq⟩
  exact hne (gplQuantileScore_eq_imp_tau_eq hnt heq)

/-- Every $L \in \mathscr{L}_{\mathrm{q}}$ determines a unique quantile level $\tau \in (0, 1)$
with $L \in \mathcal{L}_\tau$ when $\Theta$ has at least two points. -/
theorem existsUnique_gplQuantileClass {Θ : Set ℝ} (hnt : Nontrivial Θ) {L : Loss Θ ℝ}
    (hL : L ∈ GPLQuantileSpace Θ) :
    ∃! τ : ℝ, τ ∈ Set.Ioo 0 1 ∧ L ∈ GPLQuantileClass Θ τ := by
  obtain ⟨τ, hτ0, hτ1, g, hg_cont, hg_mono, h, hh_meas, hh_nn, rfl⟩ :=
    mem_gplQuantileSpace_iff.mp hL
  refine ⟨τ, ⟨⟨hτ0, hτ1⟩,
    gplQuantileScore_mem_gplQuantileClass Θ τ hτ0 hτ1 g hg_cont hg_mono h hh_meas hh_nn⟩, ?_⟩
  rintro τ' ⟨_, hL'⟩
  by_contra hne
  exact Set.disjoint_left.mp (disjoint_gplQuantileClass hnt hne) hL'
    (gplQuantileScore_mem_gplQuantileClass Θ τ hτ0 hτ1 g hg_cont hg_mono h hh_meas hh_nn)

/-- The quantile level functional $\tau(L)$ on $\mathscr{L}_{\mathrm{q}}$ (defaulting to $0$
outside $\mathscr{L}_{\mathrm{q}}$). -/
noncomputable def gplLevel (Θ : Set ℝ) (L : Loss Θ ℝ) : ℝ := by
  classical
  exact if h : L ∈ GPLQuantileSpace Θ then Classical.choose (mem_gplQuantileSpace_iff.mp h)
    else 0

theorem gplLevel_def (Θ : Set ℝ) (L : Loss Θ ℝ) :
    gplLevel Θ L = by
      classical
      exact if h : L ∈ GPLQuantileSpace Θ then
        Classical.choose (mem_gplQuantileSpace_iff.mp h) else 0 := by
  unfold gplLevel; rfl

theorem gplLevel_of_notMem {Θ : Set ℝ} {L : Loss Θ ℝ} (hL : L ∉ GPLQuantileSpace Θ) :
    gplLevel Θ L = 0 := by
  classical
  rw [gplLevel_def]
  split_ifs
  rfl

theorem gplLevel_mem_Ioo {Θ : Set ℝ} {L : Loss Θ ℝ} (hL : L ∈ GPLQuantileSpace Θ) :
    gplLevel Θ L ∈ Set.Ioo 0 1 := by
  classical
  rw [gplLevel_def]
  split_ifs
  obtain ⟨hτ0, hτ1, _⟩ := Classical.choose_spec (mem_gplQuantileSpace_iff.mp hL)
  exact ⟨hτ0, hτ1⟩

theorem mem_gplQuantileClass_gplLevel {Θ : Set ℝ} {L : Loss Θ ℝ} (hL : L ∈ GPLQuantileSpace Θ) :
    L ∈ GPLQuantileClass Θ (gplLevel Θ L) := by
  classical
  rw [gplLevel_def]
  split_ifs
  exact Classical.choose_spec (mem_gplQuantileSpace_iff.mp hL)

theorem gplLevel_eq_iff {Θ : Set ℝ} (hnt : Nontrivial Θ) {L : Loss Θ ℝ}
    (hL : L ∈ GPLQuantileSpace Θ) {τ : ℝ} :
    gplLevel Θ L = τ ↔ L ∈ GPLQuantileClass Θ τ := by
  constructor
  · rintro rfl
    exact mem_gplQuantileClass_gplLevel hL
  · intro hLτ
    by_contra hne
    exact Set.disjoint_left.mp (disjoint_gplQuantileClass hnt hne)
      (mem_gplQuantileClass_gplLevel hL) hLτ

@[simp]
theorem gplLevel_gplQuantileScore {Θ : Set ℝ} (hnt : Nontrivial Θ) (τ : ℝ) (hτ0 : 0 < τ)
    (hτ1 : τ < 1) (g : ℝ → ℝ) (hg_cont : Continuous g) (hg_mono : StrictMono g) (h : Θ → ℝ)
    (hh_meas : Measurable h) (hh_nn : ∀ θ, 0 ≤ h θ) :
    gplLevel Θ (gplQuantileScore Θ τ hτ0 hτ1 g hg_cont hg_mono h hh_meas hh_nn) = τ :=
  (gplLevel_eq_iff hnt
    (gplQuantileScore_mem_gplQuantileSpace Θ τ hτ0 hτ1 g hg_cont hg_mono h hh_meas hh_nn)).mpr
    (gplQuantileScore_mem_gplQuantileClass Θ τ hτ0 hτ1 g hg_cont hg_mono h hh_meas hh_nn)

@[simp]
theorem gplLevel_quantileCheckLoss {Θ : Set ℝ} (hnt : Nontrivial Θ) (τ : ℝ) (hτ0 : 0 < τ)
    (hτ1 : τ < 1) : gplLevel Θ (quantileCheckLoss Θ τ hτ0 hτ1) = τ := by
  rw [quantileCheckLoss_def]
  exact gplLevel_gplQuantileScore hnt τ hτ0 hτ1 id continuous_id strictMono_id (fun _ ↦ 0)
    measurable_const (fun _ ↦ le_rfl)

/-! ### Convexity rigidity and mixtures across quantile levels (`lines 188, 229--232`) -/

/-- If $\Theta = \mathbb{R}$ and $a \mapsto L_{\tau,g,h}(\theta, a)$ is convex on $\mathbb{R}$ for
every $\theta \in \Theta$, then $g$ is convex on every $[\theta, \infty)$ and concave on every
$(-\infty, \theta]$, forcing $g$ to be affine with positive slope (`line 188`). -/
theorem affine_of_convexOn_gplQuantileScore {Θ : Set ℝ} (hΘ : Θ = Set.univ) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) {g : ℝ → ℝ} (_hg_cont : Continuous g) (hg_mono : StrictMono g)
    {h : Θ → ℝ} (hh_meas : Measurable h) (hh_nn : ∀ θ, 0 ≤ h θ)
    (hconv : ∀ θ : Θ, ConvexOn ℝ Set.univ
      (fun a ↦ gplQuantileScore Θ τ hτ0 hτ1 g _hg_cont hg_mono h hh_meas hh_nn θ a)) :
    ∃ c > 0, ∀ a, g a = c * a + g 0 := by
  let pt : ℝ → Θ := fun θ₀ ↦ ⟨θ₀, hΘ ▸ Set.mem_univ θ₀⟩
  have hjensen : ∀ θ₀ x y a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      gplScoreVal τ g θ₀ (a * x + b * y) ≤
        a * gplScoreVal τ g θ₀ x + b * gplScoreVal τ g θ₀ y := by
    intro θ₀ x y a b ha hb hab
    have hc := (hconv (pt θ₀)).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    simp only [gplQuantileScore_apply, smul_eq_mul] at hc
    have hconst : h (pt θ₀) = a * h (pt θ₀) + b * h (pt θ₀) := by
      calc h (pt θ₀) = (a + b) * h (pt θ₀) := by rw [hab, one_mul]
        _ = a * h (pt θ₀) + b * h (pt θ₀) := by ring
    dsimp only [pt] at hc hconst
    linarith
  have hscore_ge : ∀ θ₀ u : ℝ, θ₀ ≤ u → gplScoreVal τ g θ₀ u = (1 - τ) * (g u - g θ₀) := by
    intro θ₀ u hu
    rw [gplScoreVal_def]
    split_ifs with hlt
    · ring
    · have heq : u = θ₀ := le_antisymm (not_lt.mp hlt) hu
      rw [heq]; ring
  have hscore_le : ∀ θ₀ u : ℝ, u ≤ θ₀ → gplScoreVal τ g θ₀ u = τ * (g θ₀ - g u) := by
    intro θ₀ u hu
    rw [gplScoreVal_def]
    split_ifs with hlt
    · exact absurd hlt (not_lt.mpr hu)
    · ring
  have haff_comb : ∀ x y a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      g (a * x + b * y) = a * g x + b * g y := by
    intro x y a b ha hb hab
    have hup : g (a * x + b * y) ≤ a * g x + b * g y := by
      set θ₀ := min x y
      have hθx : θ₀ ≤ x := min_le_left x y
      have hθy : θ₀ ≤ y := min_le_right x y
      have hθxy : θ₀ ≤ a * x + b * y := by
        calc θ₀ = a * θ₀ + b * θ₀ := by rw [← add_mul, hab, one_mul]
          _ ≤ a * x + b * y :=
            add_le_add (mul_le_mul_of_nonneg_left hθx ha) (mul_le_mul_of_nonneg_left hθy hb)
      have hj := hjensen θ₀ x y a b ha hb hab
      rw [hscore_ge θ₀ _ hθxy, hscore_ge θ₀ x hθx, hscore_ge θ₀ y hθy] at hj
      have h1τ : 0 < 1 - τ := sub_pos.mpr hτ1
      have hmul : (1 - τ) * g (a * x + b * y) ≤ (1 - τ) * (a * g x + b * g y) := by
        calc (1 - τ) * g (a * x + b * y)
            = (1 - τ) * (g (a * x + b * y) - g θ₀) + (1 - τ) * g θ₀ := by ring
          _ ≤ (a * ((1 - τ) * (g x - g θ₀)) + b * ((1 - τ) * (g y - g θ₀))) +
              (1 - τ) * g θ₀ := by linarith
          _ = (1 - τ) * (a * g x + b * g y) + (1 - (a + b)) * (1 - τ) * g θ₀ := by ring
          _ = (1 - τ) * (a * g x + b * g y) := by rw [hab, sub_self, zero_mul, zero_mul, add_zero]
      exact le_of_mul_le_mul_left hmul h1τ
    have hlo : a * g x + b * g y ≤ g (a * x + b * y) := by
      set θ₀ := max x y
      have hxθ : x ≤ θ₀ := le_max_left x y
      have hyθ : y ≤ θ₀ := le_max_right x y
      have hxyθ : a * x + b * y ≤ θ₀ := by
        calc a * x + b * y ≤ a * θ₀ + b * θ₀ :=
            add_le_add (mul_le_mul_of_nonneg_left hxθ ha) (mul_le_mul_of_nonneg_left hyθ hb)
          _ = θ₀ := by rw [← add_mul, hab, one_mul]
      have hj := hjensen θ₀ x y a b ha hb hab
      rw [hscore_le θ₀ _ hxyθ, hscore_le θ₀ x hxθ, hscore_le θ₀ y hyθ] at hj
      have hmul : τ * (a * g x + b * g y) ≤ τ * g (a * x + b * y) := by
        have hlin : τ * (g θ₀ - g (a * x + b * y)) ≤
            τ * (g θ₀ - (a * g x + b * g y)) := by
          calc τ * (g θ₀ - g (a * x + b * y))
              ≤ a * (τ * (g θ₀ - g x)) + b * (τ * (g θ₀ - g y)) := hj
            _ = τ * (g θ₀ - (a * g x + b * g y)) + (a + b - 1) * τ * g θ₀ := by ring
            _ = τ * (g θ₀ - (a * g x + b * g y)) := by
                rw [hab, sub_self, zero_mul, zero_mul, add_zero]
        linarith
      exact le_of_mul_le_mul_left hmul hτ0
    exact le_antisymm hup hlo
  refine ⟨g 1 - g 0, sub_pos.mpr (hg_mono zero_lt_one), fun x ↦ ?_⟩
  rcases le_or_gt 0 x with hx0 | hx0
  · rcases le_or_gt x 1 with hx1 | hx1
    · have hc := haff_comb 0 1 (1 - x) x (sub_nonneg.mpr hx1) hx0 (by ring)
      simpa using hc.trans (by ring)
    · have hc := haff_comb 0 x (1 - 1 / x) (1 / x)
        (sub_nonneg.mpr ((div_le_one (zero_lt_one.trans hx1)).mpr hx1.le))
        (div_nonneg zero_le_one hx0) (by ring)
      have hxne : x ≠ 0 := (zero_lt_one.trans hx1).ne'
      have h1 : (1 - 1 / x) * 0 + 1 / x * x = 1 := by field_simp; ring
      rw [h1] at hc
      have hmul : x * g 1 = (x - 1) * g 0 + g x := by
        calc x * g 1 = x * ((1 - 1 / x) * g 0 + (1 / x) * g x) := by rw [← hc]
          _ = (x - 1) * g 0 + g x := by field_simp
      linarith
  · have h1x : 0 < 1 - x := by linarith
    have hc := haff_comb 1 x (-x / (1 - x)) (1 / (1 - x))
      (div_nonneg (neg_nonneg.mpr hx0.le) h1x.le) (div_nonneg zero_le_one h1x.le)
      (by field_simp; ring)
    have h0 : (-x / (1 - x)) * 1 + 1 / (1 - x) * x = 0 := by field_simp; ring
    rw [h0] at hc
    have hmul : (1 - x) * g 0 = -x * g 1 + g x := by
      calc (1 - x) * g 0 = (1 - x) * ((-x / (1 - x)) * g 1 + (1 / (1 - x)) * g x) := by
            rw [← hc]
        _ = -x * g 1 + g x := by field_simp
    linarith

/-- Mixtures across quantile levels preserve the transformation $g$ and interpolate both $\tau$ and
the additive shift $h$ (`lines 229--232`). -/
theorem convexComb_gplQuantileScore (Θ : Set ℝ) {τ₀ τ₁ : ℝ} (hτ₀0 : 0 < τ₀) (hτ₀1 : τ₀ < 1)
    (hτ₁0 : 0 < τ₁) (hτ₁1 : τ₁ < 1) {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_mono : StrictMono g) {h₀ h₁ : Θ → ℝ} (hm₀ : Measurable h₀) (hnn₀ : ∀ θ, 0 ≤ h₀ θ)
    (hm₁ : Measurable h₁) (hnn₁ : ∀ θ, 0 ≤ h₁ θ) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    (gplQuantileScore Θ τ₀ hτ₀0 hτ₀1 g hg_cont hg_mono h₀ hm₀ hnn₀).convexComb w hw0 hw1
        (gplQuantileScore Θ τ₁ hτ₁0 hτ₁1 g hg_cont hg_mono h₁ hm₁ hnn₁) =
      gplQuantileScore Θ ((1 - w) * τ₀ + w * τ₁)
        (by
          rcases eq_or_lt_of_le hw0 with rfl | hwp
          · simpa using hτ₀0
          · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hw1) hτ₀0.le)
              (mul_pos hwp hτ₁0))
        (by
          rcases eq_or_lt_of_le hw0 with rfl | hwp
          · simpa using hτ₀1
          · have hsub : 0 < (1 - w) * (1 - τ₀) + w * (1 - τ₁) :=
              add_pos_of_nonneg_of_pos
                (mul_nonneg (sub_nonneg.mpr hw1) (sub_pos.mpr hτ₀1).le)
                (mul_pos hwp (sub_pos.mpr hτ₁1))
            linarith)
        g hg_cont hg_mono (fun θ ↦ (1 - w) * h₀ θ + w * h₁ θ)
        ((hm₀.const_mul (1 - w)).add (hm₁.const_mul w))
        (fun θ ↦ add_nonneg (mul_nonneg (sub_nonneg.mpr hw1) (hnn₀ θ))
          (mul_nonneg hw0 (hnn₁ θ))) := by
  ext θ a
  simp only [Loss.convexComb_apply, gplQuantileScore_apply, gplScoreVal_def]
  ring

/-! ### Knight's pinball identity and check-loss quantile optimality -/

/-- **Knight (1998) Pinball Identity**: exact decomposition of
$\rho_\tau(\theta - a) - \rho_\tau(\theta - q)$ for all $\theta, a, q \in \mathbb{R}$. -/
theorem checkLoss_sub_checkLoss_eq (τ θ a q : ℝ) :
    checkLoss τ (θ - a) - checkLoss τ (θ - q) =
      (a - q) * ((Set.Iio q).indicator (1 : ℝ → ℝ) θ - τ) +
        if q ≤ θ ∧ θ < a then a - θ else if a ≤ θ ∧ θ < q then θ - a else 0 := by
  rcases le_or_gt q θ with hqθ | hqθ <;> rcases le_or_gt a θ with haθ | haθ
  · have h1 : θ ∉ Set.Iio q := Set.mem_Iio.not.mpr (not_lt.mpr hqθ)
    have h2 : ¬ (q ≤ θ ∧ θ < a) := fun h ↦ not_lt.mpr haθ h.2
    have h3 : ¬ (a ≤ θ ∧ θ < q) := fun h ↦ not_lt.mpr hqθ h.2
    simp only [checkLoss_of_nonneg (sub_nonneg.mpr haθ),
      checkLoss_of_nonneg (sub_nonneg.mpr hqθ),
      Set.indicator_of_notMem h1, h2, h3, ↓reduceIte]
    ring
  · have h1 : θ ∉ Set.Iio q := Set.mem_Iio.not.mpr (not_lt.mpr hqθ)
    have h2 : q ≤ θ ∧ θ < a := ⟨hqθ, haθ⟩
    simp only [checkLoss_of_nonpos (sub_nonpos.mpr haθ.le),
      checkLoss_of_nonneg (sub_nonneg.mpr hqθ),
      Set.indicator_of_notMem h1, h2, and_self, ↓reduceIte]
    ring
  · have h1 : θ ∈ Set.Iio q := Set.mem_Iio.mpr hqθ
    have h2 : ¬ (q ≤ θ ∧ θ < a) := fun h ↦ not_le.mpr hqθ h.1
    have h3 : a ≤ θ ∧ θ < q := ⟨haθ, hqθ⟩
    simp only [checkLoss_of_nonneg (sub_nonneg.mpr haθ),
      checkLoss_of_nonpos (sub_nonpos.mpr hqθ.le),
      Set.indicator_of_mem h1, Pi.one_apply, h2, h3, and_self, ↓reduceIte]
    ring
  · have h1 : θ ∈ Set.Iio q := Set.mem_Iio.mpr hqθ
    have h2 : ¬ (q ≤ θ ∧ θ < a) := fun h ↦ not_le.mpr hqθ h.1
    have h3 : ¬ (a ≤ θ ∧ θ < q) := fun h ↦ not_le.mpr haθ h.1
    simp only [checkLoss_of_nonpos (sub_nonpos.mpr haθ.le),
      checkLoss_of_nonpos (sub_nonpos.mpr hqθ.le),
      Set.indicator_of_mem h1, Pi.one_apply, h2, h3, ↓reduceIte]
    ring

/-- Lower pinball bound for $q \le a$:
$\rho_\tau(\theta - a) - \rho_\tau(\theta - q) \ge (a - q)(\mathbf{1}\{\theta \le q\} - \tau)$. -/
theorem checkLoss_sub_checkLoss_ge_of_ge {τ θ a q : ℝ} (hqa : q ≤ a) :
    (a - q) * ((Set.Iic q).indicator (1 : ℝ → ℝ) θ - τ) ≤
      checkLoss τ (θ - a) - checkLoss τ (θ - q) := by
  rw [checkLoss_sub_checkLoss_eq]
  rcases lt_trichotomy θ q with hlt | rfl | hgt
  · have h2 : ¬ (q ≤ θ ∧ θ < a) := fun h ↦ not_le.mpr hlt h.1
    have h3 : ¬ (a ≤ θ ∧ θ < q) := fun h ↦ not_le.mpr (hlt.trans_le hqa) h.1
    simp only [Set.indicator_of_mem (Set.mem_Iic.mpr hlt.le),
      Set.indicator_of_mem (Set.mem_Iio.mpr hlt), Pi.one_apply, h2, h3, ↓reduceIte]
    linarith
  · simp only [Set.indicator_of_mem (Set.mem_Iic.mpr le_rfl),
      Set.indicator_of_notMem (Set.mem_Iio.not.mpr (lt_irrefl θ)), Pi.one_apply]
    rcases lt_or_eq_of_le hqa with hlt | rfl
    · have h2 : θ ≤ θ ∧ θ < a := ⟨le_rfl, hlt⟩
      simp only [h2, and_self, ↓reduceIte]
      linarith
    · simp
  · have h2 : ¬ (a ≤ θ ∧ θ < q) := fun h ↦ not_lt.mpr hgt.le h.2
    simp only [Set.indicator_of_notMem (Set.mem_Iic.not.mpr (not_le.mpr hgt)),
      Set.indicator_of_notMem (Set.mem_Iio.not.mpr (not_lt.mpr hgt.le)), h2, ↓reduceIte]
    suffices hnonneg : 0 ≤ if q ≤ θ ∧ θ < a then a - θ else 0 by linarith
    split_ifs with h
    · exact sub_nonneg.mpr h.2.le
    · exact le_rfl

/-- Upper pinball bound for $q \le a$:
$\rho_\tau(\theta - a) - \rho_\tau(\theta - q) \le (a - q)(\mathbf{1}\{\theta \le a\} - \tau)$. -/
theorem checkLoss_sub_checkLoss_le_of_ge {τ θ a q : ℝ} (hqa : q ≤ a) :
    checkLoss τ (θ - a) - checkLoss τ (θ - q) ≤
      (a - q) * ((Set.Iic a).indicator (1 : ℝ → ℝ) θ - τ) := by
  rw [checkLoss_sub_checkLoss_eq]
  rcases lt_trichotomy θ q with hlt | rfl | hgt
  · have h2 : ¬ (q ≤ θ ∧ θ < a) := fun h ↦ not_le.mpr hlt h.1
    have h3 : ¬ (a ≤ θ ∧ θ < q) := fun h ↦ not_le.mpr (hlt.trans_le hqa) h.1
    simp only [Set.indicator_of_mem (Set.mem_Iic.mpr (hlt.le.trans hqa)),
      Set.indicator_of_mem (Set.mem_Iio.mpr hlt), Pi.one_apply, h2, h3, ↓reduceIte]
    linarith
  · simp only [Set.indicator_of_mem (Set.mem_Iic.mpr hqa),
      Set.indicator_of_notMem (Set.mem_Iio.not.mpr (lt_irrefl θ)), Pi.one_apply]
    rcases lt_or_eq_of_le hqa with hlt | rfl
    · have h2 : θ ≤ θ ∧ θ < a := ⟨le_rfl, hlt⟩
      simp only [h2, and_self, ↓reduceIte]
      linarith
    · simp
  · have h3 : ¬ (a ≤ θ ∧ θ < q) := fun h ↦ not_lt.mpr hgt.le h.2
    simp only [Set.indicator_of_notMem (Set.mem_Iio.not.mpr (not_lt.mpr hgt.le)), h3, ↓reduceIte]
    rcases lt_trichotomy θ a with hlta | rfl | hgta
    · have h2 : q ≤ θ ∧ θ < a := ⟨hgt.le, hlta⟩
      simp only [Set.indicator_of_mem (Set.mem_Iic.mpr hlta.le), Pi.one_apply, h2, and_self,
        ↓reduceIte]
      nlinarith
    · have h2 : ¬ (q ≤ θ ∧ θ < θ) := fun h ↦ (lt_irrefl θ) h.2
      simp only [Set.indicator_of_mem (Set.mem_Iic.mpr le_rfl), Pi.one_apply, h2, ↓reduceIte]
      nlinarith
    · have h2 : ¬ (q ≤ θ ∧ θ < a) := fun h ↦ not_lt.mpr hgta.le h.2
      simp only [Set.indicator_of_notMem (Set.mem_Iic.not.mpr (not_le.mpr hgta)), h2, ↓reduceIte]
      linarith

/-- Lower pinball bound for $a \le q$:
$\rho_\tau(\theta - a) - \rho_\tau(\theta - q) \ge (q - a)(\tau - \mathbf{1}\{\theta < q\})$. -/
theorem checkLoss_sub_checkLoss_ge_of_le {τ θ a q : ℝ} (haq : a ≤ q) :
    (q - a) * (τ - (Set.Iio q).indicator (1 : ℝ → ℝ) θ) ≤
      checkLoss τ (θ - a) - checkLoss τ (θ - q) := by
  rw [checkLoss_sub_checkLoss_eq]
  have h2 : ¬ (q ≤ θ ∧ θ < a) := fun h ↦ not_le.mpr (h.2.trans_le haq) h.1
  simp only [h2, ↓reduceIte]
  have hnonneg : 0 ≤ if a ≤ θ ∧ θ < q then θ - a else 0 := by
    split_ifs with h
    · exact sub_nonneg.mpr h.1
    · exact le_rfl
  linarith

/-- Upper pinball bound for $a \le q$:
$\rho_\tau(\theta - a) - \rho_\tau(\theta - q) \le (q - a)(\tau - \mathbf{1}\{\theta < a\})$. -/
theorem checkLoss_sub_checkLoss_le_of_le {τ θ a q : ℝ} (haq : a ≤ q) :
    checkLoss τ (θ - a) - checkLoss τ (θ - q) ≤
      (q - a) * (τ - (Set.Iio a).indicator (1 : ℝ → ℝ) θ) := by
  rw [checkLoss_sub_checkLoss_eq]
  have h2 : ¬ (q ≤ θ ∧ θ < a) := fun h ↦ not_le.mpr (h.2.trans_le haq) h.1
  simp only [h2, ↓reduceIte]
  rcases lt_or_ge θ a with hlt | hge
  · have h3 : ¬ (a ≤ θ ∧ θ < q) := fun h ↦ not_le.mpr hlt h.1
    simp only [Set.indicator_of_mem (Set.mem_Iio.mpr (hlt.trans_le haq)),
      Set.indicator_of_mem (Set.mem_Iio.mpr hlt), Pi.one_apply, h3, ↓reduceIte]
    linarith
  · simp only [Set.indicator_of_notMem (Set.mem_Iio.not.mpr (not_lt.mpr hge))]
    rcases lt_or_ge θ q with hltq | hgeq
    · have h3 : a ≤ θ ∧ θ < q := ⟨hge, hltq⟩
      simp only [Set.indicator_of_mem (Set.mem_Iio.mpr hltq), Pi.one_apply, h3, and_self,
        ↓reduceIte]
      nlinarith
    · have h3 : ¬ (a ≤ θ ∧ θ < q) := fun h ↦ not_lt.mpr hgeq h.2
      simp only [Set.indicator_of_notMem (Set.mem_Iio.not.mpr (not_lt.mpr hgeq)), h3, ↓reduceIte]
      linarith

/-- Integrability of $\theta \mapsto \rho_\tau(\theta - a)$ under any finite measure on $\mathbb{R}$
with a finite first moment (`Integrable id ν`). -/
theorem integrable_checkLoss_sub (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : Integrable id ν)
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (a : ℝ) :
    Integrable (fun θ ↦ checkLoss τ (θ - a)) ν := by
  refine Integrable.mono' (hν.norm.add (integrable_const |a|))
    ((continuous_checkLoss τ).measurable.comp
      (measurable_id.sub measurable_const)).aestronglyMeasurable
    (Eventually.of_forall fun θ ↦ ?_)
  rw [Real.norm_eq_abs]
  have hlip : |checkLoss τ (θ - a)| ≤ |θ - a| := by
    simpa using abs_checkLoss_sub_checkLoss_le ⟨hτ0, hτ1⟩ (θ - a) 0
  calc |checkLoss τ (θ - a)| ≤ |θ - a| := hlip
    _ ≤ |θ| + |a| := abs_sub θ a
    _ = ‖(id θ : ℝ)‖ + |a| := by simp [Real.norm_eq_abs]

private theorem integral_indicator_Iic_sub_const (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (q τ : ℝ) :
    ∫ θ, ((Set.Iic q).indicator (fun _ ↦ (1 : ℝ)) θ - τ) ∂ν =
      ProbabilityTheory.cdf ν q - τ := by
  have hint : Integrable (fun θ ↦ (Set.Iic q).indicator (fun _ ↦ (1 : ℝ)) θ) ν :=
    (integrable_indicator_iff measurableSet_Iic).mpr integrableOn_const
  rw [integral_sub hint (integrable_const τ), integral_indicator measurableSet_Iic,
    setIntegral_const, integral_const, probReal_univ, smul_eq_mul, smul_eq_mul, mul_one, one_mul,
    ProbabilityTheory.cdf_eq_real]

private theorem integral_const_sub_indicator_Iio (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (q τ : ℝ) :
    ∫ θ, (τ - (Set.Iio q).indicator (fun _ ↦ (1 : ℝ)) θ) ∂ν = τ - ν.real (Set.Iio q) := by
  have hint : Integrable (fun θ ↦ (Set.Iio q).indicator (fun _ ↦ (1 : ℝ)) θ) ν :=
    (integrable_indicator_iff measurableSet_Iio).mpr integrableOn_const
  rw [integral_sub (integrable_const τ) hint, integral_const, probReal_univ,
    integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul, smul_eq_mul, one_mul,
    mul_one]

/-- **Posterior quantile optimality**: for any probability measure $\nu$ on $\mathbb{R}$ with a
finite first moment and any $\tau \in (0, 1)$, `ν.quantile τ` minimizes the expected check loss
$a \mapsto \int \rho_\tau(\theta - a)\,d\nu(\theta)$ over all $a \in \mathbb{R}$. -/
theorem integral_checkLoss_quantile_le (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : Integrable id ν) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (a : ℝ) :
    ∫ θ, checkLoss τ (θ - ν.quantile τ) ∂ν ≤
      ∫ θ, checkLoss τ (θ - a) ∂ν := by
  set q := ν.quantile τ
  have hq_int := integrable_checkLoss_sub ν hν hτ0.le hτ1.le q
  have ha_int := integrable_checkLoss_sub ν hν hτ0.le hτ1.le a
  suffices hdiff :
      0 ≤ ∫ θ, checkLoss τ (θ - a) ∂ν - ∫ θ, checkLoss τ (θ - q) ∂ν by
    linarith
  rw [← integral_sub ha_int hq_int]
  rcases le_or_gt q a with hqa | haq
  · have hbound :
        Integrable (fun θ ↦ (a - q) * ((Set.Iic q).indicator (fun _ ↦ (1 : ℝ)) θ - τ)) ν :=
      (((integrable_indicator_iff measurableSet_Iic).mpr integrableOn_const).sub
        (integrable_const τ)).const_mul (a - q)
    calc 0 ≤ (a - q) * (ProbabilityTheory.cdf ν q - τ) :=
          mul_nonneg (sub_nonneg.mpr hqa)
            (sub_nonneg.mpr (MeasureTheory.Measure.le_cdf_quantile ν hτ1))
      _ = ∫ θ, (a - q) * ((Set.Iic q).indicator (fun _ ↦ (1 : ℝ)) θ - τ) ∂ν := by
          rw [integral_const_mul, integral_indicator_Iic_sub_const]
      _ ≤ ∫ θ, (checkLoss τ (θ - a) - checkLoss τ (θ - q)) ∂ν :=
          integral_mono hbound (ha_int.sub hq_int) fun θ ↦ checkLoss_sub_checkLoss_ge_of_ge hqa
  · have hbound :
        Integrable (fun θ ↦ (q - a) * (τ - (Set.Iio q).indicator (fun _ ↦ (1 : ℝ)) θ)) ν :=
      ((integrable_const τ).sub
        ((integrable_indicator_iff measurableSet_Iio).mpr integrableOn_const)).const_mul (q - a)
    calc 0 ≤ (q - a) * (τ - ν.real (Set.Iio q)) :=
          mul_nonneg (sub_nonneg.mpr haq.le)
            (sub_nonneg.mpr (MeasureTheory.Measure.measureReal_Iio_quantile_le ν hτ0))
      _ = ∫ θ, (q - a) * (τ - (Set.Iio q).indicator (fun _ ↦ (1 : ℝ)) θ) ∂ν := by
          rw [integral_const_mul, integral_const_sub_indicator_Iio]
      _ ≤ ∫ θ, (checkLoss τ (θ - a) - checkLoss τ (θ - q)) ∂ν :=
          integral_mono hbound (ha_int.sub hq_int) fun θ ↦ checkLoss_sub_checkLoss_ge_of_le haq.le

/-- Any global minimizer $q$ of $a \mapsto \int \rho_\tau(\theta - a)\,d\nu(\theta)$ satisfies
$\nu((-\infty, q)) \le \tau \le F_\nu(q)$. -/
theorem cdf_bounds_of_isMinimizer_checkLoss (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : Integrable id ν) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) {q : ℝ}
    (hq : ∀ a : ℝ,
      ∫ θ, checkLoss τ (θ - q) ∂ν ≤ ∫ θ, checkLoss τ (θ - a) ∂ν) :
    ν.real (Set.Iio q) ≤ τ ∧ τ ≤ ProbabilityTheory.cdf ν q := by
  have hq_int := integrable_checkLoss_sub ν hν hτ0.le hτ1.le q
  constructor
  · have hseq : ∀ n : ℕ, ν.real (Set.Iio (q - 1 / ((n : ℝ) + 1))) ≤ τ := by
      intro n
      set h : ℝ := 1 / ((n : ℝ) + 1)
      have hh : 0 < h := by positivity
      set a := q - h
      have haq : a ≤ q := by linarith
      have ha_int := integrable_checkLoss_sub ν hν hτ0.le hτ1.le a
      have hbound :
          Integrable (fun θ ↦ (q - a) * (τ - (Set.Iio a).indicator (fun _ ↦ (1 : ℝ)) θ)) ν :=
        ((integrable_const τ).sub
          ((integrable_indicator_iff measurableSet_Iio).mpr integrableOn_const)).const_mul (q - a)
      have hle : 0 ≤ (q - a) * (τ - ν.real (Set.Iio a)) := by
        calc 0 ≤ ∫ θ, checkLoss τ (θ - a) ∂ν -
              ∫ θ, checkLoss τ (θ - q) ∂ν := sub_nonneg.mpr (hq a)
          _ = ∫ θ, (checkLoss τ (θ - a) - checkLoss τ (θ - q)) ∂ν :=
              (integral_sub ha_int hq_int).symm
          _ ≤ ∫ θ, (q - a) * (τ - (Set.Iio a).indicator (fun _ ↦ (1 : ℝ)) θ) ∂ν :=
              integral_mono (ha_int.sub hq_int) hbound fun θ ↦
                checkLoss_sub_checkLoss_le_of_le haq
          _ = (q - a) * (τ - ν.real (Set.Iio a)) := by
              rw [integral_const_mul, integral_const_sub_indicator_Iio]
      have hqa_pos : 0 < q - a := by simp [a, hh]
      have hdiff_nn : 0 ≤ τ - ν.real (Set.Iio a) := nonneg_of_mul_nonneg_right hle hqa_pos
      linarith
    have hunion : (⋃ n : ℕ, Set.Iio (q - 1 / ((n : ℝ) + 1))) = Set.Iio q := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_Iio]
      constructor
      · rintro ⟨n, hn⟩
        have : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
        linarith
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / (q - x))
        refine ⟨n, ?_⟩
        have hqx : 0 < q - x := sub_pos.mpr hx
        have hn1 : 1 / (q - x) < (n : ℝ) + 1 := by linarith
        have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hdiv : 1 / ((n : ℝ) + 1) < q - x := (div_lt_comm₀ hqx hn_pos).mp hn1
        linarith
    have hmono : Monotone (fun n : ℕ ↦ Set.Iio (q - 1 / ((n : ℝ) + 1))) := by
      intro m n hmn
      apply Set.Iio_subset_Iio
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hle' : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
      have : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := one_div_le_one_div_of_le hm1 hle'
      linarith
    have htend_enn : Tendsto (fun n : ℕ ↦ ν (Set.Iio (q - 1 / ((n : ℝ) + 1))))
        atTop (𝓝 (ν (Set.Iio q))) := by
      rw [← hunion]
      exact tendsto_measure_iUnion_atTop hmono
    have htend : Tendsto (fun n : ℕ ↦ ν.real (Set.Iio (q - 1 / ((n : ℝ) + 1))))
        atTop (𝓝 (ν.real (Set.Iio q))) :=
      (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp htend_enn
    exact le_of_tendsto' htend hseq
  · have hseq : ∀ n : ℕ, τ ≤ ProbabilityTheory.cdf ν (q + 1 / ((n : ℝ) + 1)) := by
      intro n
      set h : ℝ := 1 / ((n : ℝ) + 1)
      have hh : 0 < h := by positivity
      set a := q + h
      have hqa : q ≤ a := by linarith
      have ha_int := integrable_checkLoss_sub ν hν hτ0.le hτ1.le a
      have hbound_a :
          Integrable (fun θ ↦ (a - q) * ((Set.Iic a).indicator (fun _ ↦ (1 : ℝ)) θ - τ)) ν :=
        (((integrable_indicator_iff measurableSet_Iic).mpr integrableOn_const).sub
          (integrable_const τ)).const_mul (a - q)
      have hle : 0 ≤ (a - q) * (ProbabilityTheory.cdf ν a - τ) := by
        calc 0 ≤ ∫ θ, checkLoss τ (θ - a) ∂ν -
              ∫ θ, checkLoss τ (θ - q) ∂ν := sub_nonneg.mpr (hq a)
          _ = ∫ θ, (checkLoss τ (θ - a) - checkLoss τ (θ - q)) ∂ν :=
              (integral_sub ha_int hq_int).symm
          _ ≤ ∫ θ, (a - q) * ((Set.Iic a).indicator (fun _ ↦ (1 : ℝ)) θ - τ) ∂ν :=
              integral_mono (ha_int.sub hq_int) hbound_a fun θ ↦
                checkLoss_sub_checkLoss_le_of_ge hqa
          _ = (a - q) * (ProbabilityTheory.cdf ν a - τ) := by
              rw [integral_const_mul, integral_indicator_Iic_sub_const]
      have haq_pos : 0 < a - q := by simp [a, hh]
      have hdiff_nn : 0 ≤ ProbabilityTheory.cdf ν a - τ := nonneg_of_mul_nonneg_right hle haq_pos
      linarith
    have htend_arg : Tendsto (fun n : ℕ ↦ q + 1 / ((n : ℝ) + 1)) atTop (𝓝[≥] q) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n ↦ le_add_of_nonneg_right (by positivity)⟩
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have htend : Tendsto (fun n : ℕ ↦ ProbabilityTheory.cdf ν (q + 1 / ((n : ℝ) + 1)))
        atTop (𝓝 (ProbabilityTheory.cdf ν q)) :=
      ((ProbabilityTheory.cdf ν).right_continuous q).tendsto.comp htend_arg
    exact ge_of_tendsto' htend hseq

/-- First-order quantile optimality equation: for an atomless probability law $\nu$ (`ν {q} = 0`,
in particular under `[NullSingletonClass ν]`), any minimizer $q$ of expected check loss satisfies
$F_\nu(q) = \tau$. -/
theorem cdf_eq_tau_of_isMinimizer_checkLoss (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : Integrable id ν) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) {q : ℝ}
    (hq_atom : ν {q} = 0)
    (hq : ∀ a : ℝ,
      ∫ θ, checkLoss τ (θ - q) ∂ν ≤ ∫ θ, checkLoss τ (θ - a) ∂ν) :
    ProbabilityTheory.cdf ν q = τ := by
  obtain ⟨hlo, hhi⟩ := cdf_bounds_of_isMinimizer_checkLoss ν hν hτ0 hτ1 hq
  refine le_antisymm ?_ hhi
  rw [ProbabilityTheory.cdf_eq_real, ← measureReal_congr (Iio_ae_eq_Iic' hq_atom)]
  exact hlo

/-! ### Assumption 1 regularity and strict quantile optimality (`\label{ass:posterior}`) -/

/-- Assumption 1 (`\label{ass:posterior}`) at a single probability law $\nu$: $\nu$ is supported on
an interval $S$ (`S.OrdConnected`, `ν Sᶜ = 0`) and its distribution function $F_\nu$ is continuous
on $\mathbb{R}$ and strictly increasing on $S$. -/
def IsRegularQuantileLaw (ν : Measure ℝ) : Prop :=
  IsProbabilityMeasure ν ∧
    ∃ S : Set ℝ, S.OrdConnected ∧ ν Sᶜ = 0 ∧
      Continuous (ProbabilityTheory.cdf ν) ∧ StrictMonoOn (ProbabilityTheory.cdf ν) S

theorem isRegularQuantileLaw_def (ν : Measure ℝ) :
    IsRegularQuantileLaw ν ↔
      IsProbabilityMeasure ν ∧ ∃ S : Set ℝ, S.OrdConnected ∧ ν Sᶜ = 0 ∧
        Continuous (ProbabilityTheory.cdf ν) ∧ StrictMonoOn (ProbabilityTheory.cdf ν) S := by
  unfold IsRegularQuantileLaw; rfl

theorem isRegularQuantileLaw_iff {ν : Measure ℝ} :
    IsRegularQuantileLaw ν ↔
      IsProbabilityMeasure ν ∧ ∃ S : Set ℝ, S.OrdConnected ∧ ν Sᶜ = 0 ∧
        Continuous (ProbabilityTheory.cdf ν) ∧ StrictMonoOn (ProbabilityTheory.cdf ν) S := by
  unfold IsRegularQuantileLaw; rfl

theorem IsRegularQuantileLaw.isProbabilityMeasure {ν : Measure ℝ}
    (hν : IsRegularQuantileLaw ν) : IsProbabilityMeasure ν :=
  (isRegularQuantileLaw_iff.mp hν).1

theorem IsRegularQuantileLaw.continuous_cdf {ν : Measure ℝ} (hν : IsRegularQuantileLaw ν) :
    Continuous (ProbabilityTheory.cdf ν) :=
  (isRegularQuantileLaw_iff.mp hν).2.choose_spec.2.2.1

private theorem measureReal_Ioc_eq_cdf_sub {ν : Measure ℝ} [IsProbabilityMeasure ν] {a b : ℝ}
    (hab : a ≤ b) :
    ν.real (Set.Ioc a b) = ProbabilityTheory.cdf ν b - ProbabilityTheory.cdf ν a := by
  have hdisj : Disjoint (Set.Iic a) (Set.Ioc a b) := Set.Iic_disjoint_Ioc le_rfl
  have hunion : Set.Iic a ∪ Set.Ioc a b = Set.Iic b := Set.Iic_union_Ioc_eq_Iic hab
  have hm := measureReal_union (μ := ν) hdisj measurableSet_Ioc
    (measure_ne_top ν _) (measure_ne_top ν _)
  rw [hunion] at hm
  rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real, hm]
  ring

theorem IsRegularQuantileLaw.measure_singleton_eq_zero {ν : Measure ℝ}
    (hν : IsRegularQuantileLaw ν) (x : ℝ) : ν {x} = 0 := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  have hle : ∀ n : ℕ,
      ν.real {x} ≤ ProbabilityTheory.cdf ν x - ProbabilityTheory.cdf ν (x - 1 / ((n : ℝ) + 1)) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hsub : {x} ⊆ Set.Ioc (x - 1 / ((n : ℝ) + 1)) x := by
      intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      exact ⟨by linarith, le_rfl⟩
    calc ν.real {x} ≤ ν.real (Set.Ioc (x - 1 / ((n : ℝ) + 1)) x) :=
          measureReal_mono hsub
      _ = ProbabilityTheory.cdf ν x - ProbabilityTheory.cdf ν (x - 1 / ((n : ℝ) + 1)) :=
          measureReal_Ioc_eq_cdf_sub (by linarith)
  have htend_arg : Tendsto (fun n : ℕ ↦ x - 1 / ((n : ℝ) + 1)) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have htend_cdf : Tendsto (fun n : ℕ ↦ ProbabilityTheory.cdf ν (x - 1 / ((n : ℝ) + 1)))
      atTop (𝓝 (ProbabilityTheory.cdf ν x)) :=
    hν.continuous_cdf.continuousAt.tendsto.comp htend_arg
  have htend_diff :
      Tendsto (fun n : ℕ ↦ ProbabilityTheory.cdf ν x -
          ProbabilityTheory.cdf ν (x - 1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    rw [← sub_self (ProbabilityTheory.cdf ν x)]
    exact tendsto_const_nhds.sub htend_cdf
  have hreal0 : ν.real {x} ≤ 0 := ge_of_tendsto' htend_diff hle
  have hreal_eq : ν.real {x} = 0 := le_antisymm hreal0 measureReal_nonneg
  exact (measureReal_eq_zero_iff (measure_ne_top ν {x})).mp hreal_eq

theorem IsRegularQuantileLaw.cdf_quantile_eq {ν : Measure ℝ} (hν : IsRegularQuantileLaw ν)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) :
    ProbabilityTheory.cdf ν (ν.quantile τ) = τ :=
  MeasureTheory.Measure.cdf_quantile ν hν.continuous_cdf hτ.1 hτ.2

theorem IsRegularQuantileLaw.measureReal_Iio_quantile_eq {ν : Measure ℝ}
    (hν : IsRegularQuantileLaw ν) {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) :
    ν.real (Set.Iio (ν.quantile τ)) = τ := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  rw [measureReal_congr (Iio_ae_eq_Iic' (hν.measure_singleton_eq_zero (ν.quantile τ))),
    ← ProbabilityTheory.cdf_eq_real]
  exact hν.cdf_quantile_eq hτ

theorem IsRegularQuantileLaw.quantile_mem {ν : Measure ℝ} (hν : IsRegularQuantileLaw ν)
    {S : Set ℝ} (hS : S.OrdConnected) (hS_null : ν Sᶜ = 0) {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) :
    ν.quantile τ ∈ S := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  exact hS.quantile_mem (ae_iff.mpr hS_null) hτ.1 hτ.2

theorem IsRegularQuantileLaw.quantile_mem_interior {ν : Measure ℝ} (hν : IsRegularQuantileLaw ν)
    {S : Set ℝ} (hS : S.OrdConnected) (hS_null : ν Sᶜ = 0) {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) :
    ν.quantile τ ∈ interior S := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  set q := ν.quantile τ
  have hqS : q ∈ S := hν.quantile_mem hS hS_null hτ
  have hex_lo : ∃ x₁ ∈ S, x₁ < q := by
    by_contra hno
    push Not at hno
    have hsub : Set.Iio q ⊆ Sᶜ := fun y hy hyS ↦ not_le.mpr hy (hno y hyS)
    have hIio0 : ν (Set.Iio q) = 0 := measure_mono_null hsub hS_null
    have hunion : Set.Iic q = Set.Iio q ∪ {q} := by
      ext y; simp [le_iff_lt_or_eq]
    have hIic0 : ν (Set.Iic q) = 0 := by
      rw [hunion]
      exact measure_union_null hIio0 (hν.measure_singleton_eq_zero q)
    have hcdf0 : ProbabilityTheory.cdf ν q = 0 := by
      rw [ProbabilityTheory.cdf_eq_real, measureReal_def, hIic0, ENNReal.toReal_zero]
    linarith [hν.cdf_quantile_eq hτ, hτ.1]
  have hex_hi : ∃ x₂ ∈ S, q < x₂ := by
    by_contra hno
    push Not at hno
    have hsub : (Set.Iic q)ᶜ ⊆ Sᶜ := fun y hy hyS ↦ hy (hno y hyS)
    have hc0 : ν (Set.Iic q)ᶜ = 0 := measure_mono_null hsub hS_null
    have hIic1 : ν.real (Set.Iic q) = 1 := by
      have htot := measureReal_add_measureReal_compl (s := Set.Iic q) measurableSet_Iic (μ := ν)
      rw [probReal_univ, show ν.real (Set.Iic q)ᶜ = 0 from by
        rw [measureReal_def, hc0, ENNReal.toReal_zero], add_zero] at htot
      exact htot
    have hcdf1 : ProbabilityTheory.cdf ν q = 1 := by
      rw [ProbabilityTheory.cdf_eq_real, hIic1]
    linarith [hν.cdf_quantile_eq hτ, hτ.2]
  obtain ⟨x₁, hx₁S, hx₁⟩ := hex_lo
  obtain ⟨x₂, hx₂S, hx₂⟩ := hex_hi
  refine mem_interior.mpr ⟨Set.Ioo x₁ x₂, ?_, isOpen_Ioo, ⟨hx₁, hx₂⟩⟩
  intro y hy
  exact hS.out hx₁S hx₂S ⟨hy.1.le, hy.2.le⟩

theorem IsRegularQuantileLaw.lt_cdf_of_quantile_lt {ν : Measure ℝ} (hν : IsRegularQuantileLaw ν)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) {t : ℝ} (ht : ν.quantile τ < t) :
    τ < ProbabilityTheory.cdf ν t := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  obtain ⟨_, S, hS, hS_null, _, hmono⟩ := isRegularQuantileLaw_iff.mp hν
  have hqS : ν.quantile τ ∈ S := hν.quantile_mem hS hS_null hτ
  by_cases htS : t ∈ S
  · rw [← hν.cdf_quantile_eq hτ]
    exact hmono hqS htS ht
  · have hsub : (Set.Iic t)ᶜ ⊆ Sᶜ := by
      intro y hy hyS
      apply htS
      exact hS.out hqS hyS ⟨ht.le, (not_le.mp hy).le⟩
    have hc0 : ν (Set.Iic t)ᶜ = 0 := measure_mono_null hsub hS_null
    have hIic1 : ν.real (Set.Iic t) = 1 := by
      have htot := measureReal_add_measureReal_compl (s := Set.Iic t) measurableSet_Iic (μ := ν)
      rw [probReal_univ, show ν.real (Set.Iic t)ᶜ = 0 from by
        rw [measureReal_def, hc0, ENNReal.toReal_zero], add_zero] at htot
      exact htot
    rw [ProbabilityTheory.cdf_eq_real, hIic1]
    exact hτ.2

theorem IsRegularQuantileLaw.strictMonoOn_quantile {ν : Measure ℝ} (hν : IsRegularQuantileLaw ν) :
    StrictMonoOn ν.quantile (Set.Ioo 0 1) :=
  MeasureTheory.Measure.strictMonoOn_quantile ν hν.continuous_cdf

theorem IsRegularQuantileLaw.quantile_ne_of_ne {ν : Measure ℝ} (hν : IsRegularQuantileLaw ν)
    {τ τ' : ℝ} (hτ : τ ∈ Set.Ioo 0 1) (hτ' : τ' ∈ Set.Ioo 0 1) (hne : τ ≠ τ') :
    ν.quantile τ ≠ ν.quantile τ' :=
  hν.strictMonoOn_quantile.injOn.ne hτ hτ' hne

/-- Integrability of $L_{\tau,g,h}(\theta, a)$ under a finite measure $\nu_\theta$ on $\Theta$
satisfying $\int (|g(\theta)| + h(\theta))\,d\nu_\theta(\theta) < \infty$. -/
theorem integrable_gplQuantileScore {Θ : Set ℝ} {ν_θ : Measure Θ} [IsFiniteMeasure ν_θ]
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_mono : StrictMono g) {h : Θ → ℝ} (hh_meas : Measurable h) (hh_nn : ∀ θ, 0 ≤ h θ)
    (hint : Integrable (fun θ : Θ ↦ |g θ| + h θ) ν_θ) (a : ℝ) :
    Integrable (fun θ : Θ ↦
      gplQuantileScore Θ τ hτ0 hτ1 g hg_cont hg_mono h hh_meas hh_nn θ a) ν_θ := by
  let L := gplQuantileScore Θ τ hτ0 hτ1 g hg_cont hg_mono h hh_meas hh_nn
  refine Integrable.mono' (hint.add (integrable_const |g a|))
    (L.measurable_fst_eval a).aestronglyMeasurable (Eventually.of_forall fun θ ↦ ?_)
  rw [Real.norm_eq_abs]
  dsimp only [Pi.add_apply]
  have hlip : checkLoss τ (g θ.1 - g a) ≤ |g θ.1| + |g a| := by
    have h1 : |checkLoss τ (g θ.1 - g a)| ≤ |g θ.1 - g a| := by
      simpa using abs_checkLoss_sub_checkLoss_le ⟨hτ0.le, hτ1.le⟩ (g θ.1 - g a) 0
    have h2 : checkLoss τ (g θ.1 - g a) ≤ |checkLoss τ (g θ.1 - g a)| :=
      le_abs_self _
    exact h2.trans (h1.trans (abs_sub _ _))
  have heq : L θ a = checkLoss τ (g θ.1 - g a) + h θ := by
    simp only [L, gplQuantileScore_apply, gplScoreVal_eq_checkLoss hg_mono]
  rw [abs_of_nonneg (L.nonneg θ a), heq]
  linarith

theorem IsRegularQuantileLaw.integrable_gplQuantileScore {Θ : Set ℝ} {ν_θ : Measure Θ}
    (hν : IsRegularQuantileLaw (ν_θ.map Subtype.val)) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_mono : StrictMono g) {h : Θ → ℝ}
    (hh_meas : Measurable h) (hh_nn : ∀ θ, 0 ≤ h θ)
    (hint : Integrable (fun θ : Θ ↦ |g θ| + h θ) ν_θ) (a : ℝ) :
    Integrable (fun θ : Θ ↦
      gplQuantileScore Θ τ hτ0 hτ1 g hg_cont hg_mono h hh_meas hh_nn θ a) ν_θ := by
  have hprob_ν : IsProbabilityMeasure (ν_θ.map Subtype.val) := hν.isProbabilityMeasure
  have hprob_θ : IsProbabilityMeasure ν_θ := ⟨by
    rw [← Set.preimage_univ (f := (Subtype.val : Θ → ℝ)),
      ← Measure.map_apply measurable_subtype_coe MeasurableSet.univ]
    exact measure_univ⟩
  exact Papers.arxiv_2507_12447.integrable_gplQuantileScore hτ0 hτ1 hg_cont hg_mono hh_meas
    hh_nn hint a

/-- **Deterministic strict quantile optimality** under Assumption 1 regularity: for every
$a \neq q_\tau(\nu)$, the $\tau$-quantile $q_\tau(\nu)$ strictly minimizes the expected
generalized piecewise linear score $\int_\Theta L_{\tau,g,h}(\theta, a)\,d\nu_\theta(\theta)$. -/
theorem IsRegularQuantileLaw.integral_gplQuantileScore_lt {Θ : Set ℝ} {ν_θ : Measure Θ}
    (hν : IsRegularQuantileLaw (ν_θ.map Subtype.val)) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_mono : StrictMono g) {h : Θ → ℝ}
    (hh_meas : Measurable h) (hh_nn : ∀ θ, 0 ≤ h θ)
    (hint : Integrable (fun θ : Θ ↦ |g θ| + h θ) ν_θ)
    {a : ℝ} (ha : a ≠ (ν_θ.map Subtype.val).quantile τ) :
    ∫ θ : Θ, gplQuantileScore Θ τ hτ0 hτ1 g hg_cont hg_mono h hh_meas hh_nn θ
        ((ν_θ.map Subtype.val).quantile τ) ∂ν_θ <
      ∫ θ : Θ, gplQuantileScore Θ τ hτ0 hτ1 g hg_cont hg_mono h hh_meas hh_nn θ a ∂ν_θ := by
  have hprob_ν : IsProbabilityMeasure (ν_θ.map Subtype.val) := hν.isProbabilityMeasure
  have hprob_θ : IsProbabilityMeasure ν_θ := ⟨by
    rw [← Set.preimage_univ (f := (Subtype.val : Θ → ℝ)),
      ← Measure.map_apply measurable_subtype_coe MeasurableSet.univ]
    exact measure_univ⟩
  set ν : Measure ℝ := ν_θ.map Subtype.val
  set q₀ : ℝ := ν.quantile τ
  let L := gplQuantileScore Θ τ hτ0 hτ1 g hg_cont hg_mono h hh_meas hh_nn
  have hL_q := hν.integrable_gplQuantileScore hτ0 hτ1 hg_cont hg_mono hh_meas hh_nn hint q₀
  have hL_a := hν.integrable_gplQuantileScore hτ0 hτ1 hg_cont hg_mono hh_meas hh_nn hint a
  let T₁ : Θ → ℝ := fun θ ↦
    (g a - g q₀) * ((Subtype.val ⁻¹' Set.Iio q₀).indicator (fun _ ↦ (1 : ℝ)) θ - τ)
  have hE_Iio : MeasurableSet (Subtype.val ⁻¹' Set.Iio q₀ : Set Θ) :=
    measurableSet_Iio.preimage measurable_subtype_coe
  have hT₁_int : Integrable T₁ ν_θ :=
    (((integrable_indicator_iff hE_Iio).mpr integrableOn_const).sub
      (integrable_const τ)).const_mul (g a - g q₀)
  have hT₁_zero : ∫ θ : Θ, T₁ θ ∂ν_θ = 0 := by
    have hmap : ν_θ.real (Subtype.val ⁻¹' Set.Iio q₀) = ν.real (Set.Iio q₀) := by
      rw [measureReal_def, measureReal_def,
        Measure.map_apply measurable_subtype_coe measurableSet_Iio]
    have hIio : ∫ θ : Θ, ((Subtype.val ⁻¹' Set.Iio q₀).indicator (fun _ ↦ (1 : ℝ)) θ - τ) ∂ν_θ =
        ν.real (Set.Iio q₀) - τ := by
      rw [integral_sub ((integrable_indicator_iff hE_Iio).mpr integrableOn_const)
        (integrable_const τ), integral_indicator hE_Iio, setIntegral_const, integral_const,
        probReal_univ, smul_eq_mul, smul_eq_mul, mul_one, one_mul, hmap]
    calc ∫ θ : Θ, T₁ θ ∂ν_θ =
          (g a - g q₀) * ∫ θ : Θ,
            ((Subtype.val ⁻¹' Set.Iio q₀).indicator (fun _ ↦ (1 : ℝ)) θ - τ) ∂ν_θ :=
          integral_const_mul _ _
      _ = (g a - g q₀) * (ν.real (Set.Iio q₀) - τ) := by rw [hIio]
      _ = (g a - g q₀) * (τ - τ) := by rw [hν.measureReal_Iio_quantile_eq ⟨hτ0, hτ1⟩]
      _ = 0 := by ring
  let R : Θ → ℝ := fun θ ↦ (L θ a - L θ q₀) - T₁ θ
  have hR_int : Integrable R ν_θ := (hL_a.sub hL_q).sub hT₁_int
  have hR_eq : ∀ θ : Θ, R θ =
      if g q₀ ≤ g θ.1 ∧ g θ.1 < g a then g a - g θ.1
      else if g a ≤ g θ.1 ∧ g θ.1 < g q₀ then g θ.1 - g a else 0 := by
    intro θ
    have hdiff : L θ a - L θ q₀ =
        checkLoss τ (g θ.1 - g a) - checkLoss τ (g θ.1 - g q₀) := by
      simp only [L, gplQuantileScore_apply, gplScoreVal_eq_checkLoss hg_mono]
      ring
    have hind : (Subtype.val ⁻¹' Set.Iio q₀).indicator (fun _ ↦ (1 : ℝ)) θ =
        (Set.Iio (g q₀)).indicator (1 : ℝ → ℝ) (g θ.1) := by
      by_cases hθq : θ.1 < q₀
      · have hgθq : g θ.1 < g q₀ := hg_mono hθq
        rw [Set.indicator_of_mem hθq, Set.indicator_of_mem hgθq, Pi.one_apply]
      · have hgθq : ¬ (g θ.1 < g q₀) := fun h ↦ hθq (hg_mono.lt_iff_lt.mp h)
        rw [Set.indicator_of_notMem hθq, Set.indicator_of_notMem hgθq]
    have hT₁_eq : T₁ θ = (g a - g q₀) * ((Set.Iio (g q₀)).indicator (1 : ℝ → ℝ) (g θ.1) - τ) := by
      dsimp only [T₁]; rw [hind]
    dsimp only [R]
    rw [hdiff, checkLoss_sub_checkLoss_eq, hT₁_eq]
    ring
  have hR_nn : ∀ θ : Θ, 0 ≤ R θ := by
    intro θ
    rw [hR_eq θ]
    split_ifs with h1 h2
    · exact sub_nonneg.mpr h1.2.le
    · exact sub_nonneg.mpr h2.1
    · exact le_rfl
  have hIoo_real : ∀ u v : ℝ, u < v →
      ν.real (Set.Ioo u v) = ProbabilityTheory.cdf ν v - ProbabilityTheory.cdf ν u := by
    intro u v huv
    have hdisj : Disjoint (Set.Iic u) (Set.Ioo u v) :=
      Set.disjoint_left.mpr fun y hy1 hy2 ↦ not_lt.mpr hy1 hy2.1
    have hunion : Set.Iic u ∪ Set.Ioo u v = Set.Iio v := by
      ext y
      simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioo, Set.mem_Iio]
      constructor
      · rintro (hy | ⟨_, hy⟩)
        · exact hy.trans_lt huv
        · exact hy
      · intro hy
        rcases le_or_gt y u with hyu | huy
        · exact Or.inl hyu
        · exact Or.inr ⟨huy, hy⟩
    have hm := measureReal_union (μ := ν) hdisj measurableSet_Ioo
      (measure_ne_top ν _) (measure_ne_top ν _)
    rw [hunion, measureReal_congr (Iio_ae_eq_Iic' (hν.measure_singleton_eq_zero v)),
      ← ProbabilityTheory.cdf_eq_real, ← ProbabilityTheory.cdf_eq_real] at hm
    linarith
  have hmap_Ioo : ∀ u v : ℝ, ν_θ.real (Subtype.val ⁻¹' Set.Ioo u v) = ν.real (Set.Ioo u v) := by
    intro u v
    rw [measureReal_def, measureReal_def,
      ← Measure.map_apply measurable_subtype_coe measurableSet_Ioo]
  have hpos_witness : ∃ (E : Set Θ) (δ : ℝ), MeasurableSet E ∧ 0 < δ ∧ 0 < ν_θ.real E ∧
      ∀ θ ∈ E, δ ≤ R θ := by
    rcases lt_or_gt_of_ne ha.symm with hqa | haq
    · set m : ℝ := (q₀ + a) / 2
      have hqm : q₀ < m := by simp [m]; linarith
      have hma : m < a := by simp [m]; linarith
      refine ⟨Subtype.val ⁻¹' Set.Ioo q₀ m, g a - g m,
        measurableSet_Ioo.preimage measurable_subtype_coe, sub_pos.mpr (hg_mono hma), ?_,
        fun θ hθ ↦ ?_⟩
      · rw [hmap_Ioo q₀ m, hIoo_real q₀ m hqm, hν.cdf_quantile_eq ⟨hτ0, hτ1⟩]
        exact sub_pos.mpr (hν.lt_cdf_of_quantile_lt ⟨hτ0, hτ1⟩ hqm)
      · rw [hR_eq θ, ite_eq_left_iff.mpr fun hn ↦
            absurd ⟨(hg_mono hθ.1).le, hg_mono (hθ.2.trans hma)⟩ hn]
        linarith [(hg_mono hθ.2).le]
    · set m : ℝ := (a + q₀) / 2
      have ham : a < m := by simp [m]; linarith
      have hmq : m < q₀ := by simp [m]; linarith
      refine ⟨Subtype.val ⁻¹' Set.Ioo m q₀, g m - g a,
        measurableSet_Ioo.preimage measurable_subtype_coe, sub_pos.mpr (hg_mono ham), ?_,
        fun θ hθ ↦ ?_⟩
      · rw [hmap_Ioo m q₀, hIoo_real m q₀ hmq, hν.cdf_quantile_eq ⟨hτ0, hτ1⟩]
        exact sub_pos.mpr ((MeasureTheory.Measure.lt_quantile_iff ν hτ0 hτ1).mp hmq)
      · rw [hR_eq θ, ite_eq_right_iff.mpr fun h1 ↦ absurd h1.1 (not_le.mpr (hg_mono hθ.2)),
          ite_eq_left_iff.mpr fun hn ↦ absurd ⟨(hg_mono (ham.trans hθ.1)).le, hg_mono hθ.2⟩ hn]
        linarith [(hg_mono hθ.1).le]
  obtain ⟨E, δ, hE_meas, hδ, hE_pos, hE_le⟩ := hpos_witness
  have hind_int : Integrable (E.indicator fun _ : Θ ↦ δ) ν_θ :=
    (integrable_indicator_iff hE_meas).mpr integrableOn_const
  have hmono_int : ∫ θ : Θ, E.indicator (fun _ : Θ ↦ δ) θ ∂ν_θ ≤ ∫ θ : Θ, R θ ∂ν_θ := by
    refine integral_mono hind_int hR_int fun θ ↦ ?_
    by_cases hθ : θ ∈ E
    · rw [Set.indicator_of_mem hθ]; exact hE_le θ hθ
    · rw [Set.indicator_of_notMem hθ]; exact hR_nn θ
  have hpos_int : 0 < ∫ θ : Θ, R θ ∂ν_θ := by
    calc 0 < δ * ν_θ.real E := mul_pos hδ hE_pos
      _ = ∫ θ : Θ, E.indicator (fun _ : Θ ↦ δ) θ ∂ν_θ := by
          rw [integral_indicator hE_meas, setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ θ : Θ, R θ ∂ν_θ := hmono_int
  have hsub1 : ∫ θ : Θ, (L θ a - L θ q₀) - T₁ θ ∂ν_θ =
      ∫ θ : Θ, (L θ a - L θ q₀) ∂ν_θ - ∫ θ : Θ, T₁ θ ∂ν_θ :=
    integral_sub (hL_a.sub hL_q) hT₁_int
  have hsub2 : ∫ θ : Θ, L θ a - L θ q₀ ∂ν_θ =
      ∫ θ : Θ, L θ a ∂ν_θ - ∫ θ : Θ, L θ q₀ ∂ν_θ :=
    integral_sub hL_a hL_q
  have hint_R : ∫ θ : Θ, R θ ∂ν_θ =
      ∫ θ : Θ, L θ a ∂ν_θ - ∫ θ : Θ, L θ q₀ ∂ν_θ := by
    dsimp only [R]
    rw [hsub1, hsub2, hT₁_zero, sub_zero]
  linarith

theorem IsRegularQuantileLaw.integral_gplQuantileScore_le {Θ : Set ℝ} {ν_θ : Measure Θ}
    (hν : IsRegularQuantileLaw (ν_θ.map Subtype.val)) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_mono : StrictMono g) {h : Θ → ℝ}
    (hh_meas : Measurable h) (hh_nn : ∀ θ, 0 ≤ h θ)
    (hint : Integrable (fun θ : Θ ↦ |g θ| + h θ) ν_θ) (a : ℝ) :
    ∫ θ : Θ, gplQuantileScore Θ τ hτ0 hτ1 g hg_cont hg_mono h hh_meas hh_nn θ
        ((ν_θ.map Subtype.val).quantile τ) ∂ν_θ ≤
      ∫ θ : Θ, gplQuantileScore Θ τ hτ0 hτ1 g hg_cont hg_mono h hh_meas hh_nn θ a ∂ν_θ := by
  by_cases ha : a = (ν_θ.map Subtype.val).quantile τ
  · rw [ha]
  · exact (hν.integral_gplQuantileScore_lt hτ0 hτ1 hg_cont hg_mono hh_meas hh_nn hint ha).le

theorem IsRegularQuantileLaw.lintegral_gplQuantileScore_lt {Θ : Set ℝ} {ν_θ : Measure Θ}
    (hν : IsRegularQuantileLaw (ν_θ.map Subtype.val)) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    {g : ℝ → ℝ} (hg_cont : Continuous g) (hg_mono : StrictMono g) {h : Θ → ℝ}
    (hh_meas : Measurable h) (hh_nn : ∀ θ, 0 ≤ h θ)
    (hint : Integrable (fun θ : Θ ↦ |g θ| + h θ) ν_θ)
    {a : ℝ} (ha : a ≠ (ν_θ.map Subtype.val).quantile τ) :
    ∫⁻ θ : Θ, ENNReal.ofReal
        (gplQuantileScore Θ τ hτ0 hτ1 g hg_cont hg_mono h hh_meas hh_nn θ
          ((ν_θ.map Subtype.val).quantile τ)) ∂ν_θ <
      ∫⁻ θ : Θ, ENNReal.ofReal
        (gplQuantileScore Θ τ hτ0 hτ1 g hg_cont hg_mono h hh_meas hh_nn θ a) ∂ν_θ := by
  let L := gplQuantileScore Θ τ hτ0 hτ1 g hg_cont hg_mono h hh_meas hh_nn
  set q₀ := (ν_θ.map Subtype.val).quantile τ
  have hLq := hν.integrable_gplQuantileScore hτ0 hτ1 hg_cont hg_mono hh_meas hh_nn hint q₀
  have hLa := hν.integrable_gplQuantileScore hτ0 hτ1 hg_cont hg_mono hh_meas hh_nn hint a
  rw [← ofReal_integral_eq_lintegral_ofReal hLq (Eventually.of_forall fun θ ↦ L.nonneg θ q₀),
    ← ofReal_integral_eq_lintegral_ofReal hLa (Eventually.of_forall fun θ ↦ L.nonneg θ a)]
  have hpos : 0 < ∫ θ : Θ, L θ a ∂ν_θ := by
    have hnn : 0 ≤ ∫ θ : Θ, L θ q₀ ∂ν_θ := integral_nonneg fun θ ↦ L.nonneg θ q₀
    have hlt := hν.integral_gplQuantileScore_lt hτ0 hτ1 hg_cont hg_mono hh_meas hh_nn hint ha
    linarith
  exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr
    (hν.integral_gplQuantileScore_lt hτ0 hτ1 hg_cont hg_mono hh_meas hh_nn hint ha)

/-- Concrete non-vacuity witness for `IsRegularQuantileLaw`: the uniform distribution on
$[0, 1]$. -/
theorem isRegularQuantileLaw_uniform_Icc_zero_one :
    IsRegularQuantileLaw (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have hprob : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  have hcompl : (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_Icc.compl, Set.compl_inter_self, measure_empty]
  have hcdf_eq : ∀ x : ℝ,
      ProbabilityTheory.cdf (volume.restrict (Set.Icc (0 : ℝ) 1)) x = max (min x 1) 0 := by
    intro x
    rw [ProbabilityTheory.cdf_eq_real, measureReal_def,
      Measure.restrict_apply measurableSet_Iic]
    have hinter : Set.Iic x ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 (min x 1) := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, le_min_iff]
      tauto
    rw [hinter, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal']
  have hcont : Continuous (ProbabilityTheory.cdf (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
    have hfun : ProbabilityTheory.cdf (volume.restrict (Set.Icc (0 : ℝ) 1)) =
        fun x : ℝ ↦ max (min x 1) 0 := funext hcdf_eq
    rw [hfun]
    exact (continuous_id.min continuous_const).max continuous_const
  have hmono : StrictMonoOn (ProbabilityTheory.cdf (volume.restrict (Set.Icc (0 : ℝ) 1)))
      (Set.Icc 0 1) := by
    intro x hx y hy hxy
    rw [hcdf_eq x, hcdf_eq y, min_eq_left hx.2, max_eq_left hx.1, min_eq_left hy.2,
      max_eq_left hy.1]
    exact hxy
  exact ⟨hprob, Set.Icc 0 1, Set.ordConnected_Icc, hcompl, hcont, hmono⟩

end Papers.arxiv_2507_12447
