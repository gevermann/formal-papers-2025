module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christina Schenk, Jacobo Ayensa Jiménez,
   and Ignacio Romero, "Bayesian Calibration and Model Assessment of Cell Migration Dynamics with
   Surrogate Model Integration", arXiv:2509.18998 (v1), https://arxiv.org/abs/2509.18998v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
   statements, and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric

import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Glioblastoma Cell Migration, Proliferation, Death, and Oxygen Moderation Corrections

Formalizes the constitutive model corrections from Sections 2.3 and 2.4 of `arXiv:2509.18998v1`
governing glioblastoma (GBM) cell culture progression in microfluidic devices:

1. **Growth and migration crowding saturation**:
   `Papers.arxiv_2509_18998.growthSatFactor`
   ($F_{\mathrm{gr}}(u, v) = 1 - (u + v) / c_{\mathrm{sat}}$) and
   `Papers.arxiv_2509_18998.goSatFactor` ($F_{\mathrm{go}}(u) = 1 - u / c_{\mathrm{sat}}$),
   including range bounds in $[0, 1]$ for $0 \le u$, $0 \le v$, $u + v \le c_{\mathrm{sat}}$ with
   $c_{\mathrm{sat}} > 0$, comparison $F_{\mathrm{gr}}(u, v) \le F_{\mathrm{go}}(u)$ for $v \ge 0$,
   antitonicity, and vanishing at full saturation.
2. **Hypoxia-mediated go-or-grow metabolic switch**:
   the axiomatic switch predicate `Papers.arxiv_2509_18998.IsGoOrGrowSwitch` on $[0, +\infty)$,
   the piecewise linear proliferation and migration switches
   `Papers.arxiv_2509_18998.piecewiseGrowSwitch` and
   `Papers.arxiv_2509_18998.piecewiseGoSwitch` with hypoxia threshold $h_1 > 0$, their exact
   resource partition $\Pi_{\mathrm{go}} + \Pi_{\mathrm{gr}} = 1$, continuity, monotonicity,
   boundary and asymptotic limits, verification of
   `Papers.arxiv_2509_18998.isGoOrGrowSwitch_piecewise`, and the inverse hypoxic threshold
   parameterization $b = 1 / h_1$ (`Papers.arxiv_2509_18998.invThresholdGrowSwitch`,
   `Papers.arxiv_2509_18998.invThresholdGoSwitch`).
3. **Anoxia-modulated cell death (apoptosis and necrosis)**:
   the axiomatic death moderation predicate `Papers.arxiv_2509_18998.IsDeathOxygenModeration`
   (shown consistent via `Papers.arxiv_2509_18998.isDeathOxygenModeration_exp_neg`), the
   hyperbolic-tangent model `Papers.arxiv_2509_18998.anoxiaDeathMod`
   ($\Pi_{\mathrm{d}}(w) = \frac{1}{2}[1 - \tanh((w - h_2)/\Delta h_2)]$), strict antitonicity,
   strict $(0, 1)$ bounds, midpoint value $\Pi_{\mathrm{d}}(h_2) = 1 / 2$, limits at $\pm\infty$,
   and the formal analysis of the right-hand limit at $w = 0$
   (`Papers.arxiv_2509_18998.tendsto_anoxiaDeathMod_nhdsGT_zero`,
   `Papers.arxiv_2509_18998.anoxiaDeathMod_zero_lt_one`,
   `Papers.arxiv_2509_18998.not_isDeathOxygenModeration_anoxiaDeathMod`,
   `Papers.arxiv_2509_18998.exists_counterexample_anoxiaDeathMod_limit`,
   `Papers.arxiv_2509_18998.tendsto_anoxiaDeathMod_zero_atTop`).
4. **Michaelis–Menten oxygen consumption**:
   the axiomatic consumption moderation predicate
   `Papers.arxiv_2509_18998.IsOxygenConsumptionModeration`, the Michaelis–Menten kinetic law
   `Papers.arxiv_2509_18998.michaelisMenten` ($\Pi_{\mathrm{c}}(w) = w / (w + k_{\mathrm{m}})$),
   its strict monotonicity, continuity, $[0, 1)$ bounds, half-saturation identity
   $\Pi_{\mathrm{c}}(k_{\mathrm{m}}) = 1 / 2$, limits at $0^+$ and $+\infty$, verification of
   `Papers.arxiv_2509_18998.isOxygenConsumptionModeration_michaelisMenten` for every
   $k_{\mathrm{m}} > 0$, and the literature specialization $k_{\mathrm{m}} = 2.5\,\mathrm{mmHg}$
   (`Papers.arxiv_2509_18998.isOxygenConsumptionModeration_michaelisMenten_lit`).

## Main declarations

* `Papers.arxiv_2509_18998.growthSatFactor`, `Papers.arxiv_2509_18998.goSatFactor`,
  `Papers.arxiv_2509_18998.growthSatFactor_zero_right`,
  `Papers.arxiv_2509_18998.growthSatFactor_mem_Icc`,
  `Papers.arxiv_2509_18998.goSatFactor_mem_Icc`,
  `Papers.arxiv_2509_18998.growthSatFactor_le_goSatFactor`.
* `Papers.arxiv_2509_18998.IsGoOrGrowSwitch`,
  `Papers.arxiv_2509_18998.piecewiseGrowSwitch`, `Papers.arxiv_2509_18998.piecewiseGoSwitch`,
  `Papers.arxiv_2509_18998.piecewiseGoSwitch_add_piecewiseGrowSwitch`,
  `Papers.arxiv_2509_18998.isGoOrGrowSwitch_piecewise`,
  `Papers.arxiv_2509_18998.invThresholdGrowSwitch`,
  `Papers.arxiv_2509_18998.invThresholdGoSwitch`,
  `Papers.arxiv_2509_18998.isGoOrGrowSwitch_invThreshold`.
* `Papers.arxiv_2509_18998.IsDeathOxygenModeration`,
  `Papers.arxiv_2509_18998.anoxiaDeathMod`,
  `Papers.arxiv_2509_18998.strictAnti_anoxiaDeathMod`,
  `Papers.arxiv_2509_18998.tendsto_anoxiaDeathMod_nhdsGT_zero`,
  `Papers.arxiv_2509_18998.anoxiaDeathMod_zero_lt_one`,
  `Papers.arxiv_2509_18998.not_isDeathOxygenModeration_anoxiaDeathMod`,
  `Papers.arxiv_2509_18998.exists_counterexample_anoxiaDeathMod_limit`.
* `Papers.arxiv_2509_18998.IsOxygenConsumptionModeration`,
  `Papers.arxiv_2509_18998.michaelisMenten`,
  `Papers.arxiv_2509_18998.isOxygenConsumptionModeration_michaelisMenten`,
  `Papers.arxiv_2509_18998.isOxygenConsumptionModeration_michaelisMenten_lit`.

## Source correspondence

* `ex_article.tex` (`arXiv:2509.18998v1`):
  * Section 2, Subsection 2.3.1 (lines 269–287):
    `Papers.arxiv_2509_18998.growthSatFactor`, `Papers.arxiv_2509_18998.goSatFactor`,
    `Papers.arxiv_2509_18998.growthSatFactor_zero_right`,
    `Papers.arxiv_2509_18998.growthSatFactor_mem_Icc`,
    `Papers.arxiv_2509_18998.goSatFactor_mem_Icc`,
    `Papers.arxiv_2509_18998.growthSatFactor_le_goSatFactor`,
    `Papers.arxiv_2509_18998.strictAnti_goSatFactor`,
    `Papers.arxiv_2509_18998.antitone_growthSatFactor_left`,
    `Papers.arxiv_2509_18998.antitone_growthSatFactor_right`,
    `Papers.arxiv_2509_18998.growthSatFactor_eq_zero_iff`,
    `Papers.arxiv_2509_18998.goSatFactor_eq_zero_iff`.
  * Subsection 2.3.2, go-or-grow paradigm (`\label{eq:go_or_grow}`, lines 291–325) and
    Subsection 2.4 (`\label{subs-param_model}`, lines 364–366):
    `Papers.arxiv_2509_18998.IsGoOrGrowSwitch`,
    `Papers.arxiv_2509_18998.piecewiseGrowSwitch`, `Papers.arxiv_2509_18998.piecewiseGoSwitch`,
    `Papers.arxiv_2509_18998.piecewiseGoSwitch_add_piecewiseGrowSwitch`,
    `Papers.arxiv_2509_18998.continuousOn_piecewiseGrowSwitch`,
    `Papers.arxiv_2509_18998.continuousOn_piecewiseGoSwitch`,
    `Papers.arxiv_2509_18998.monotoneOn_piecewiseGrowSwitch`,
    `Papers.arxiv_2509_18998.antitoneOn_piecewiseGoSwitch`,
    `Papers.arxiv_2509_18998.tendsto_piecewiseGrowSwitch_nhdsGT_zero`,
    `Papers.arxiv_2509_18998.tendsto_piecewiseGrowSwitch_atTop`,
    `Papers.arxiv_2509_18998.tendsto_piecewiseGoSwitch_nhdsGT_zero`,
    `Papers.arxiv_2509_18998.tendsto_piecewiseGoSwitch_atTop`,
    `Papers.arxiv_2509_18998.isGoOrGrowSwitch_piecewise`,
    `Papers.arxiv_2509_18998.invThresholdGrowSwitch`,
    `Papers.arxiv_2509_18998.invThresholdGoSwitch`,
    `Papers.arxiv_2509_18998.isGoOrGrowSwitch_piecewise_inv`,
    `Papers.arxiv_2509_18998.isGoOrGrowSwitch_invThreshold`.
  * Subsection 2.3.2, cell death (`\label{eq:anoxia}`, lines 326–341):
    `Papers.arxiv_2509_18998.IsDeathOxygenModeration`,
    `Papers.arxiv_2509_18998.isDeathOxygenModeration_exp_neg`,
    `Papers.arxiv_2509_18998.anoxiaDeathMod`,
    `Papers.arxiv_2509_18998.anoxiaDeathMod_pos`,
    `Papers.arxiv_2509_18998.anoxiaDeathMod_lt_one`,
    `Papers.arxiv_2509_18998.strictAnti_anoxiaDeathMod`,
    `Papers.arxiv_2509_18998.anoxiaDeathMod_self`,
    `Papers.arxiv_2509_18998.tendsto_anoxiaDeathMod_atTop`,
    `Papers.arxiv_2509_18998.tendsto_anoxiaDeathMod_atBot`,
    `Papers.arxiv_2509_18998.tendsto_anoxiaDeathMod_nhdsGT_zero`,
    `Papers.arxiv_2509_18998.anoxiaDeathMod_zero_lt_one`,
    `Papers.arxiv_2509_18998.not_isDeathOxygenModeration_anoxiaDeathMod`,
    `Papers.arxiv_2509_18998.exists_counterexample_anoxiaDeathMod_limit`,
    `Papers.arxiv_2509_18998.tendsto_anoxiaDeathMod_zero_atTop`.
  * Subsection 2.3.2, oxygen consumption (lines 343–351) and Subsection 2.4
    (`\label{subs-param_model}`, line 357):
    `Papers.arxiv_2509_18998.IsOxygenConsumptionModeration`,
    `Papers.arxiv_2509_18998.michaelisMenten`,
    `Papers.arxiv_2509_18998.michaelisMenten_nonneg`,
    `Papers.arxiv_2509_18998.michaelisMenten_lt_one`,
    `Papers.arxiv_2509_18998.strictMonoOn_michaelisMenten`,
    `Papers.arxiv_2509_18998.continuousOn_michaelisMenten`,
    `Papers.arxiv_2509_18998.michaelisMenten_zero`,
    `Papers.arxiv_2509_18998.michaelisMenten_self`,
    `Papers.arxiv_2509_18998.tendsto_michaelisMenten_nhdsGT_zero`,
    `Papers.arxiv_2509_18998.tendsto_michaelisMenten_atTop`,
    `Papers.arxiv_2509_18998.isOxygenConsumptionModeration_michaelisMenten`,
    `Papers.arxiv_2509_18998.isOxygenConsumptionModeration_michaelisMenten_lit`.

## Formalization Notes

Subsection 2.3.2 (`ex_article.tex`, lines 332–340, `arXiv:2509.18998v1`)
postulates $\lim_{w \to 0^+} \Pi_{\mathrm{d}}(w) = 1$ alongside the hyperbolic-tangent moderation
formula $\Pi_{\mathrm{d}}(w) = \frac{1}{2}[1 - \tanh((w - h_2)/\Delta h_2)]$. Because $\tanh$ is
continuous on $\mathbb{R}$ and strictly bounded below $1$, for every $h_2 \in \mathbb{R}$ and
$\Delta h_2 > 0$ the right-hand limit at $w = 0$ equals
$\Pi_{\mathrm{d}}(0) = \frac{1}{2}[1 + \tanh(h_2 / \Delta h_2)] < 1$
(`Papers.arxiv_2509_18998.tendsto_anoxiaDeathMod_nhdsGT_zero`,
`Papers.arxiv_2509_18998.anoxiaDeathMod_zero_lt_one`,
`Papers.arxiv_2509_18998.not_isDeathOxygenModeration_anoxiaDeathMod`); the value $1$ is the
asymptotic limit as $w \to -\infty$ (`Papers.arxiv_2509_18998.tendsto_anoxiaDeathMod_atBot`) or
as $h_2 \to +\infty$ for fixed $\Delta h_2 > 0$
(`Papers.arxiv_2509_18998.tendsto_anoxiaDeathMod_zero_atTop`). Note also minor typographical
variable-name slips in the display equations on line 295 ($u \to 0^+$ and $u \to +\infty$ written
for the limit variable $w$) and line 315 ($\Pi_{\mathrm{go}}(u)$ written on the left-hand side of
`\label{eq:go}` with $w$ on the right-hand side). See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2509_18998

open Filter Set
open scoped Topology

/-! ### 1. Growth and Migration Crowding Saturation -/

section Saturation

/-- Nonlinear cell-growth crowding correction
$F_{\mathrm{gr}}(u, v) = 1 - (u + v) / c_{\mathrm{sat}}$, accounting for physical space occupied by
both live ($u$) and dead ($v$) cell densities relative to the carrying capacity $c_{\mathrm{sat}}$.
-/
noncomputable def growthSatFactor (cSat u v : ℝ) : ℝ := 1 - (u + v) / cSat

/-- Nonlinear cell-migration crowding correction $F_{\mathrm{go}}(u) = 1 - u / c_{\mathrm{sat}}$,
accounting for space limitation modulated by the live cell density $u$ relative to the carrying
capacity $c_{\mathrm{sat}}$. -/
noncomputable def goSatFactor (cSat u : ℝ) : ℝ := 1 - u / cSat

theorem growthSatFactor_def (cSat u v : ℝ) : growthSatFactor cSat u v = 1 - (u + v) / cSat := rfl

theorem goSatFactor_def (cSat u : ℝ) : goSatFactor cSat u = 1 - u / cSat := rfl

/-- In the absence of dead cells ($v = 0$), the growth saturation factor coincides with the
migration saturation factor. -/
@[simp, grind =]
theorem growthSatFactor_zero_right (cSat u : ℝ) :
    growthSatFactor cSat u 0 = goSatFactor cSat u := by
  simp [growthSatFactor, goSatFactor]

@[simp, grind =]
theorem growthSatFactor_zero_left (cSat v : ℝ) :
    growthSatFactor cSat 0 v = goSatFactor cSat v := by
  simp [growthSatFactor, goSatFactor]

/-- At zero live cell density ($u = 0$) and positive carrying capacity $c_{\mathrm{sat}} > 0$, the
migration saturation factor equals $1$. -/
@[simp, grind =]
theorem goSatFactor_zero {cSat : ℝ} (hc : 0 < cSat) : goSatFactor cSat 0 = 1 := by
  have h0 : (0 : ℝ) / cSat = 0 := (div_eq_iff hc.ne').mpr (zero_mul cSat).symm
  rw [goSatFactor_def, h0, sub_zero]

/-- At zero live and dead cell densities ($u = v = 0$) and $c_{\mathrm{sat}} > 0$, the growth
saturation factor equals $1$. -/
@[grind =]
theorem growthSatFactor_zero_zero {cSat : ℝ} (hc : 0 < cSat) : growthSatFactor cSat 0 0 = 1 := by
  simp [hc]

/-- When total cell density does not exceed $c_{\mathrm{sat}} > 0$, the growth saturation factor is
nonnegative. -/
theorem growthSatFactor_nonneg {cSat u v : ℝ} (hc : 0 < cSat) (huv : u + v ≤ cSat) :
    0 ≤ growthSatFactor cSat u v := by
  rw [growthSatFactor, sub_nonneg, div_le_one hc]
  exact huv

/-- For nonnegative cell densities $u, v \ge 0$ and $c_{\mathrm{sat}} > 0$, the growth saturation
factor is at most $1$. -/
theorem growthSatFactor_le_one {cSat u v : ℝ} (hc : 0 < cSat) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    growthSatFactor cSat u v ≤ 1 := by
  rw [growthSatFactor, sub_le_self_iff]
  exact div_nonneg (add_nonneg hu hv) hc.le

/-- On the physical simplex $0 \le u$, $0 \le v$, $u + v \le c_{\mathrm{sat}}$ with
$c_{\mathrm{sat}} > 0$, the growth saturation factor lies in $[0, 1]$. -/
theorem growthSatFactor_mem_Icc {cSat u v : ℝ} (hc : 0 < cSat) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u + v ≤ cSat) :
    growthSatFactor cSat u v ∈ Icc 0 1 :=
  ⟨growthSatFactor_nonneg hc huv, growthSatFactor_le_one hc hu hv⟩

/-- When live cell density satisfies $u \le c_{\mathrm{sat}}$ with $c_{\mathrm{sat}} > 0$, the
migration saturation factor is nonnegative. -/
theorem goSatFactor_nonneg {cSat u : ℝ} (hc : 0 < cSat) (hu : u ≤ cSat) :
    0 ≤ goSatFactor cSat u := by
  simpa using growthSatFactor_nonneg hc (by simpa using hu : u + 0 ≤ cSat)

/-- For nonnegative live cell density $u \ge 0$ and $c_{\mathrm{sat}} > 0$, the migration
saturation factor is at most $1$. -/
theorem goSatFactor_le_one {cSat u : ℝ} (hc : 0 < cSat) (hu : 0 ≤ u) :
    goSatFactor cSat u ≤ 1 := by
  simpa using growthSatFactor_le_one hc hu le_rfl

/-- For $0 \le u \le c_{\mathrm{sat}}$ with $c_{\mathrm{sat}} > 0$, the migration saturation factor
lies in $[0, 1]$. -/
theorem goSatFactor_mem_Icc {cSat u : ℝ} (hc : 0 < cSat) (hu0 : 0 ≤ u) (hu : u ≤ cSat) :
    goSatFactor cSat u ∈ Icc 0 1 :=
  ⟨goSatFactor_nonneg hc hu, goSatFactor_le_one hc hu0⟩

/-- Dead cells further inhibit proliferation relative to migration: for $c_{\mathrm{sat}} > 0$ and
$v \ge 0$, $F_{\mathrm{gr}}(u, v) \le F_{\mathrm{go}}(u)$. -/
theorem growthSatFactor_le_goSatFactor {cSat u v : ℝ} (hc : 0 < cSat) (hv : 0 ≤ v) :
    growthSatFactor cSat u v ≤ goSatFactor cSat u := by
  rw [growthSatFactor, goSatFactor]
  gcongr
  linarith

/-- Strictly positive dead cell density ($v > 0$) makes the growth saturation factor strictly
smaller than the migration saturation factor when $c_{\mathrm{sat}} > 0$. -/
theorem growthSatFactor_lt_goSatFactor {cSat u v : ℝ} (hc : 0 < cSat) (hv : 0 < v) :
    growthSatFactor cSat u v < goSatFactor cSat u := by
  rw [growthSatFactor, goSatFactor, sub_lt_sub_iff_left]
  exact div_lt_div_of_pos_right (by linarith) hc

/-- For $c_{\mathrm{sat}} > 0$, the migration saturation factor $u \mapsto F_{\mathrm{go}}(u)$ is
strictly decreasing. -/
theorem strictAnti_goSatFactor {cSat : ℝ} (hc : 0 < cSat) :
    StrictAnti (goSatFactor cSat) := by
  intro u₁ u₂ hu
  rw [goSatFactor, goSatFactor, sub_lt_sub_iff_left]
  exact div_lt_div_of_pos_right hu hc

/-- For $c_{\mathrm{sat}} > 0$, the migration saturation factor $u \mapsto F_{\mathrm{go}}(u)$ is
non-increasing. -/
theorem antitone_goSatFactor {cSat : ℝ} (hc : 0 < cSat) :
    Antitone (goSatFactor cSat) :=
  (strictAnti_goSatFactor hc).antitone

/-- For $c_{\mathrm{sat}} > 0$ and fixed dead cell density $v$, $u \mapsto F_{\mathrm{gr}}(u, v)$
is non-increasing. -/
theorem antitone_growthSatFactor_left {cSat : ℝ} (hc : 0 < cSat) (v : ℝ) :
    Antitone fun u ↦ growthSatFactor cSat u v := by
  intro u₁ u₂ hu
  dsimp only
  rw [growthSatFactor_def, growthSatFactor_def]
  gcongr

/-- For $c_{\mathrm{sat}} > 0$ and fixed live cell density $u$, $v \mapsto F_{\mathrm{gr}}(u, v)$
is non-increasing. -/
theorem antitone_growthSatFactor_right {cSat : ℝ} (hc : 0 < cSat) (u : ℝ) :
    Antitone (growthSatFactor cSat u) := by
  intro v₁ v₂ hv
  rw [growthSatFactor_def, growthSatFactor_def]
  gcongr

/-- For $c_{\mathrm{sat}} > 0$, the growth saturation factor vanishes if and only if total cell
density reaches carrying capacity ($u + v = c_{\mathrm{sat}}$). -/
theorem growthSatFactor_eq_zero_iff {cSat u v : ℝ} (hc : 0 < cSat) :
    growthSatFactor cSat u v = 0 ↔ u + v = cSat := by
  rw [growthSatFactor_def, sub_eq_zero, eq_comm, div_eq_one_iff_eq hc.ne']

/-- For $c_{\mathrm{sat}} > 0$, the migration saturation factor vanishes if and only if live cell
density reaches carrying capacity ($u = c_{\mathrm{sat}}$). -/
theorem goSatFactor_eq_zero_iff {cSat u : ℝ} (hc : 0 < cSat) :
    goSatFactor cSat u = 0 ↔ u = cSat := by
  rw [goSatFactor_def, sub_eq_zero, eq_comm, div_eq_one_iff_eq hc.ne']

@[simp, grind =]
theorem goSatFactor_self {cSat : ℝ} (hc : 0 < cSat) : goSatFactor cSat cSat = 0 :=
  (goSatFactor_eq_zero_iff hc).mpr rfl

end Saturation

/-! ### 2. Hypoxia-Mediated Go-or-Grow Metabolic Switch -/

section GoOrGrow

/-- Axiomatic specification of a hypoxia-mediated go-or-grow metabolic switch pair
$(\Pi_{\mathrm{gr}}, \Pi_{\mathrm{go}})$ on $[0, +\infty)$: both functions are continuous and
$[0, 1]$-valued on $[0, +\infty)$, $\Pi_{\mathrm{gr}}$ is non-decreasing from $0$ (as $w \to 0^+$)
to $1$ (as $w \to +\infty$), $\Pi_{\mathrm{go}}$ is non-increasing from $1$ (as $w \to 0^+$) to $0$
(as $w \to +\infty$), and there exists a resource-tradeoff relation $Q$ satisfying
$Q(\Pi_{\mathrm{go}}(w), \Pi_{\mathrm{gr}}(w)) = 1$ for all $w \ge 0$. -/
def IsGoOrGrowSwitch (piGr piGo : ℝ → ℝ) : Prop :=
  ContinuousOn piGr (Ici 0) ∧
    ContinuousOn piGo (Ici 0) ∧
    (∀ w ≥ 0, piGr w ∈ Icc 0 1 ∧ piGo w ∈ Icc 0 1) ∧
    MonotoneOn piGr (Ici 0) ∧
    AntitoneOn piGo (Ici 0) ∧
    Tendsto piGr (𝓝[>] 0) (𝓝 0) ∧
    Tendsto piGr atTop (𝓝 1) ∧
    Tendsto piGo (𝓝[>] 0) (𝓝 1) ∧
    Tendsto piGo atTop (𝓝 0) ∧
    ∃ Q : ℝ → ℝ → ℝ, ∀ w ≥ 0, Q (piGo w) (piGr w) = 1

theorem isGoOrGrowSwitch_def (piGr piGo : ℝ → ℝ) :
    IsGoOrGrowSwitch piGr piGo =
      (ContinuousOn piGr (Ici 0) ∧
        ContinuousOn piGo (Ici 0) ∧
        (∀ w ≥ 0, piGr w ∈ Icc 0 1 ∧ piGo w ∈ Icc 0 1) ∧
        MonotoneOn piGr (Ici 0) ∧
        AntitoneOn piGo (Ici 0) ∧
        Tendsto piGr (𝓝[>] 0) (𝓝 0) ∧
        Tendsto piGr atTop (𝓝 1) ∧
        Tendsto piGo (𝓝[>] 0) (𝓝 1) ∧
        Tendsto piGo atTop (𝓝 0) ∧
        ∃ Q : ℝ → ℝ → ℝ, ∀ w ≥ 0, Q (piGo w) (piGr w) = 1) :=
  rfl

@[simp, grind =]
theorem isGoOrGrowSwitch_iff {piGr piGo : ℝ → ℝ} :
    IsGoOrGrowSwitch piGr piGo ↔
      ContinuousOn piGr (Ici 0) ∧
        ContinuousOn piGo (Ici 0) ∧
        (∀ w ≥ 0, piGr w ∈ Icc 0 1 ∧ piGo w ∈ Icc 0 1) ∧
        MonotoneOn piGr (Ici 0) ∧
        AntitoneOn piGo (Ici 0) ∧
        Tendsto piGr (𝓝[>] 0) (𝓝 0) ∧
        Tendsto piGr atTop (𝓝 1) ∧
        Tendsto piGo (𝓝[>] 0) (𝓝 1) ∧
        Tendsto piGo atTop (𝓝 0) ∧
        ∃ Q : ℝ → ℝ → ℝ, ∀ w ≥ 0, Q (piGo w) (piGr w) = 1 :=
  Iff.rfl

/-- Any go-or-grow switch pair satisfies $\Pi_{\mathrm{gr}}(0) = 0$ by right-continuity at $0$. -/
theorem IsGoOrGrowSwitch.grow_zero {piGr piGo : ℝ → ℝ} (h : IsGoOrGrowSwitch piGr piGo) :
    piGr 0 = 0 := by
  have hcont : Tendsto piGr (𝓝[>] 0) (𝓝 (piGr 0)) :=
    (h.1 0 (le_rfl : (0 : ℝ) ∈ Ici 0)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  exact tendsto_nhds_unique hcont h.2.2.2.2.2.1

/-- Any go-or-grow switch pair satisfies $\Pi_{\mathrm{go}}(0) = 1$ by right-continuity at $0$. -/
theorem IsGoOrGrowSwitch.go_zero {piGr piGo : ℝ → ℝ} (h : IsGoOrGrowSwitch piGr piGo) :
    piGo 0 = 1 := by
  have hcont : Tendsto piGo (𝓝[>] 0) (𝓝 (piGo 0)) :=
    (h.2.1 0 (le_rfl : (0 : ℝ) ∈ Ici 0)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  exact tendsto_nhds_unique hcont h.2.2.2.2.2.2.2.1

/-- Piecewise linear proliferation oxygen switch $\Pi_{\mathrm{gr}}(w) = w / h_1$ for $w \le h_1$
and $1$ for $w > h_1$, where $h_1$ is the hypoxia oxygen threshold. -/
noncomputable def piecewiseGrowSwitch (h1 w : ℝ) : ℝ := if w ≤ h1 then w / h1 else 1

/-- Piecewise linear migration oxygen switch $\Pi_{\mathrm{go}}(w) = 1 - w / h_1$ for $w \le h_1$
and $0$ for $w > h_1$, where $h_1$ is the hypoxia oxygen threshold. -/
noncomputable def piecewiseGoSwitch (h1 w : ℝ) : ℝ := if w ≤ h1 then 1 - w / h1 else 0

theorem piecewiseGrowSwitch_def (h1 w : ℝ) :
    piecewiseGrowSwitch h1 w = if w ≤ h1 then w / h1 else 1 := rfl

theorem piecewiseGoSwitch_def (h1 w : ℝ) :
    piecewiseGoSwitch h1 w = if w ≤ h1 then 1 - w / h1 else 0 := rfl

theorem piecewiseGrowSwitch_of_le {h1 w : ℝ} (hw : w ≤ h1) :
    piecewiseGrowSwitch h1 w = w / h1 := by simp [piecewiseGrowSwitch, hw]

theorem piecewiseGrowSwitch_of_gt {h1 w : ℝ} (hw : h1 < w) :
    piecewiseGrowSwitch h1 w = 1 := by simp [piecewiseGrowSwitch, hw.not_ge]

theorem piecewiseGoSwitch_of_le {h1 w : ℝ} (hw : w ≤ h1) :
    piecewiseGoSwitch h1 w = 1 - w / h1 := by simp [piecewiseGoSwitch, hw]

theorem piecewiseGoSwitch_of_gt {h1 w : ℝ} (hw : h1 < w) :
    piecewiseGoSwitch h1 w = 0 := by simp [piecewiseGoSwitch, hw.not_ge]

/-- Additive energetic resource partition $\Pi_{\mathrm{go}}(w) + \Pi_{\mathrm{gr}}(w) = 1$ for the
piecewise linear go-or-grow switch (`Q(x, y) = x + y`). -/
@[simp, grind =]
theorem piecewiseGoSwitch_add_piecewiseGrowSwitch (h1 w : ℝ) :
    piecewiseGoSwitch h1 w + piecewiseGrowSwitch h1 w = 1 := by
  by_cases hw : w ≤ h1 <;> simp [piecewiseGoSwitch, piecewiseGrowSwitch, hw]

theorem piecewiseGoSwitch_eq_one_sub_piecewiseGrowSwitch (h1 w : ℝ) :
    piecewiseGoSwitch h1 w = 1 - piecewiseGrowSwitch h1 w := by
  linarith [piecewiseGoSwitch_add_piecewiseGrowSwitch h1 w]

/-- For $h_1 > 0$, the piecewise proliferation switch equals $\min(w / h_1, 1)$ everywhere on
$\mathbb{R}$. -/
theorem piecewiseGrowSwitch_eq_min {h1 : ℝ} (hh1 : 0 < h1) (w : ℝ) :
    piecewiseGrowSwitch h1 w = min (w / h1) 1 := by
  by_cases hw : w ≤ h1
  · rw [piecewiseGrowSwitch_of_le hw, min_eq_left ((div_le_one hh1).mpr hw)]
  · have hgt : 1 < w / h1 := (one_lt_div hh1).mpr (lt_of_not_ge hw)
    rw [piecewiseGrowSwitch_of_gt (lt_of_not_ge hw), min_eq_right hgt.le]

@[simp, grind =]
theorem piecewiseGrowSwitch_zero {h1 : ℝ} (hh1 : 0 < h1) : piecewiseGrowSwitch h1 0 = 0 := by
  rw [piecewiseGrowSwitch_of_le hh1.le, div_eq_iff hh1.ne', zero_mul]

@[simp, grind =]
theorem piecewiseGoSwitch_zero {h1 : ℝ} (hh1 : 0 < h1) : piecewiseGoSwitch h1 0 = 1 := by
  rw [piecewiseGoSwitch_eq_one_sub_piecewiseGrowSwitch, piecewiseGrowSwitch_zero hh1, sub_zero]

@[simp, grind =]
theorem piecewiseGrowSwitch_self {h1 : ℝ} (hh1 : 0 < h1) : piecewiseGrowSwitch h1 h1 = 1 := by
  rw [piecewiseGrowSwitch_of_le le_rfl, div_self hh1.ne']

@[simp, grind =]
theorem piecewiseGoSwitch_self {h1 : ℝ} (hh1 : 0 < h1) : piecewiseGoSwitch h1 h1 = 0 := by
  rw [piecewiseGoSwitch_eq_one_sub_piecewiseGrowSwitch, piecewiseGrowSwitch_self hh1, sub_self]

/-- For $h_1 > 0$ and $w \ge 0$, the piecewise proliferation switch is nonnegative. -/
theorem piecewiseGrowSwitch_nonneg {h1 w : ℝ} (hh1 : 0 < h1) (hw : 0 ≤ w) :
    0 ≤ piecewiseGrowSwitch h1 w := by
  rw [piecewiseGrowSwitch_eq_min hh1]
  exact le_min (div_nonneg hw hh1.le) zero_le_one

/-- For $h_1 > 0$, the piecewise proliferation switch is bounded above by $1$. -/
theorem piecewiseGrowSwitch_le_one {h1 : ℝ} (hh1 : 0 < h1) (w : ℝ) :
    piecewiseGrowSwitch h1 w ≤ 1 := by
  rw [piecewiseGrowSwitch_eq_min hh1]
  exact min_le_right _ _

/-- For $h_1 > 0$ and $w \ge 0$, the piecewise proliferation switch takes values in $[0, 1]$. -/
theorem piecewiseGrowSwitch_mem_Icc {h1 w : ℝ} (hh1 : 0 < h1) (hw : 0 ≤ w) :
    piecewiseGrowSwitch h1 w ∈ Icc 0 1 :=
  ⟨piecewiseGrowSwitch_nonneg hh1 hw, piecewiseGrowSwitch_le_one hh1 w⟩

/-- For $h_1 > 0$, the piecewise migration switch is nonnegative everywhere on $\mathbb{R}$. -/
theorem piecewiseGoSwitch_nonneg {h1 : ℝ} (hh1 : 0 < h1) (w : ℝ) :
    0 ≤ piecewiseGoSwitch h1 w := by
  rw [piecewiseGoSwitch_eq_one_sub_piecewiseGrowSwitch, sub_nonneg]
  exact piecewiseGrowSwitch_le_one hh1 w

/-- For $h_1 > 0$ and $w \ge 0$, the piecewise migration switch is bounded above by $1$. -/
theorem piecewiseGoSwitch_le_one {h1 w : ℝ} (hh1 : 0 < h1) (hw : 0 ≤ w) :
    piecewiseGoSwitch h1 w ≤ 1 := by
  rw [piecewiseGoSwitch_eq_one_sub_piecewiseGrowSwitch, sub_le_self_iff]
  exact piecewiseGrowSwitch_nonneg hh1 hw

/-- For $h_1 > 0$ and $w \ge 0$, the piecewise migration switch takes values in $[0, 1]$. -/
theorem piecewiseGoSwitch_mem_Icc {h1 w : ℝ} (hh1 : 0 < h1) (hw : 0 ≤ w) :
    piecewiseGoSwitch h1 w ∈ Icc 0 1 :=
  ⟨piecewiseGoSwitch_nonneg hh1 w, piecewiseGoSwitch_le_one hh1 hw⟩

/-- For $h_1 > 0$, the piecewise proliferation switch is continuous on all of $\mathbb{R}$. -/
theorem continuous_piecewiseGrowSwitch {h1 : ℝ} (hh1 : 0 < h1) :
    Continuous (piecewiseGrowSwitch h1) := by
  rw [funext (piecewiseGrowSwitch_eq_min hh1)]
  exact (continuous_id.div_const h1).min continuous_const

/-- For $h_1 > 0$, the piecewise proliferation switch is continuous on $[0, +\infty)$. -/
theorem continuousOn_piecewiseGrowSwitch {h1 : ℝ} (hh1 : 0 < h1) :
    ContinuousOn (piecewiseGrowSwitch h1) (Ici 0) :=
  (continuous_piecewiseGrowSwitch hh1).continuousOn

/-- For $h_1 > 0$, the piecewise migration switch is continuous on all of $\mathbb{R}$. -/
theorem continuous_piecewiseGoSwitch {h1 : ℝ} (hh1 : 0 < h1) :
    Continuous (piecewiseGoSwitch h1) := by
  rw [funext (piecewiseGoSwitch_eq_one_sub_piecewiseGrowSwitch h1)]
  exact continuous_const.sub (continuous_piecewiseGrowSwitch hh1)

/-- For $h_1 > 0$, the piecewise migration switch is continuous on $[0, +\infty)$. -/
theorem continuousOn_piecewiseGoSwitch {h1 : ℝ} (hh1 : 0 < h1) :
    ContinuousOn (piecewiseGoSwitch h1) (Ici 0) :=
  (continuous_piecewiseGoSwitch hh1).continuousOn

/-- For $h_1 > 0$, the piecewise proliferation switch is non-decreasing on $\mathbb{R}$. -/
theorem monotone_piecewiseGrowSwitch {h1 : ℝ} (hh1 : 0 < h1) :
    Monotone (piecewiseGrowSwitch h1) := by
  rw [funext (piecewiseGrowSwitch_eq_min hh1)]
  exact (monotone_id.div_const hh1.le).min monotone_const

/-- For $h_1 > 0$, the piecewise proliferation switch is non-decreasing on $[0, +\infty)$. -/
theorem monotoneOn_piecewiseGrowSwitch {h1 : ℝ} (hh1 : 0 < h1) :
    MonotoneOn (piecewiseGrowSwitch h1) (Ici 0) :=
  (monotone_piecewiseGrowSwitch hh1).monotoneOn (Ici 0)

/-- For $h_1 > 0$, the piecewise migration switch is non-increasing on $\mathbb{R}$. -/
theorem antitone_piecewiseGoSwitch {h1 : ℝ} (hh1 : 0 < h1) :
    Antitone (piecewiseGoSwitch h1) := by
  intro w₁ w₂ hw
  rw [piecewiseGoSwitch_eq_one_sub_piecewiseGrowSwitch,
    piecewiseGoSwitch_eq_one_sub_piecewiseGrowSwitch]
  exact sub_le_sub_left (monotone_piecewiseGrowSwitch hh1 hw) 1

/-- For $h_1 > 0$, the piecewise migration switch is non-increasing on $[0, +\infty)$. -/
theorem antitoneOn_piecewiseGoSwitch {h1 : ℝ} (hh1 : 0 < h1) :
    AntitoneOn (piecewiseGoSwitch h1) (Ici 0) :=
  (antitone_piecewiseGoSwitch hh1).antitoneOn (Ici 0)

/-- For $h_1 > 0$, $\lim_{w \to 0^+} \Pi_{\mathrm{gr}}(w) = 0$. -/
theorem tendsto_piecewiseGrowSwitch_nhdsGT_zero {h1 : ℝ} (hh1 : 0 < h1) :
    Tendsto (piecewiseGrowSwitch h1) (𝓝[>] 0) (𝓝 0) := by
  have h0 : Tendsto (piecewiseGrowSwitch h1) (𝓝 0) (𝓝 0) := by
    simpa [piecewiseGrowSwitch_zero hh1] using (continuous_piecewiseGrowSwitch hh1).tendsto 0
  exact tendsto_nhdsWithin_of_tendsto_nhds h0

/-- For every threshold $h_1 \in \mathbb{R}$, $\lim_{w \to +\infty} \Pi_{\mathrm{gr}}(w) = 1$. -/
theorem tendsto_piecewiseGrowSwitch_atTop (h1 : ℝ) :
    Tendsto (piecewiseGrowSwitch h1) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop h1] with w hw
  exact (piecewiseGrowSwitch_of_gt hw).symm

/-- For $h_1 > 0$, $\lim_{w \to 0^+} \Pi_{\mathrm{go}}(w) = 1$. -/
theorem tendsto_piecewiseGoSwitch_nhdsGT_zero {h1 : ℝ} (hh1 : 0 < h1) :
    Tendsto (piecewiseGoSwitch h1) (𝓝[>] 0) (𝓝 1) := by
  have h0 : Tendsto (piecewiseGoSwitch h1) (𝓝 0) (𝓝 1) := by
    simpa [piecewiseGoSwitch_zero hh1] using (continuous_piecewiseGoSwitch hh1).tendsto 0
  exact tendsto_nhdsWithin_of_tendsto_nhds h0

/-- For every threshold $h_1 \in \mathbb{R}$, $\lim_{w \to +\infty} \Pi_{\mathrm{go}}(w) = 0$. -/
theorem tendsto_piecewiseGoSwitch_atTop (h1 : ℝ) :
    Tendsto (piecewiseGoSwitch h1) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop h1] with w hw
  exact (piecewiseGoSwitch_of_gt hw).symm

/-- For every positive hypoxia threshold $h_1 > 0$, the piecewise linear pair
`(piecewiseGrowSwitch h1, piecewiseGoSwitch h1)` satisfies all axioms of `IsGoOrGrowSwitch` with
additive resource tradeoff $Q(x, y) = x + y$. -/
theorem isGoOrGrowSwitch_piecewise {h1 : ℝ} (hh1 : 0 < h1) :
    IsGoOrGrowSwitch (piecewiseGrowSwitch h1) (piecewiseGoSwitch h1) :=
  ⟨continuousOn_piecewiseGrowSwitch hh1,
    continuousOn_piecewiseGoSwitch hh1,
    fun _ hw ↦ ⟨piecewiseGrowSwitch_mem_Icc hh1 hw, piecewiseGoSwitch_mem_Icc hh1 hw⟩,
    monotoneOn_piecewiseGrowSwitch hh1,
    antitoneOn_piecewiseGoSwitch hh1,
    tendsto_piecewiseGrowSwitch_nhdsGT_zero hh1,
    tendsto_piecewiseGrowSwitch_atTop h1,
    tendsto_piecewiseGoSwitch_nhdsGT_zero hh1,
    tendsto_piecewiseGoSwitch_atTop h1,
    ⟨(· + ·), fun w _ ↦ piecewiseGoSwitch_add_piecewiseGrowSwitch h1 w⟩⟩

/-- Proliferation switch written in terms of the calibrated inverse hypoxic threshold parameter
$b = 1 / h_1$: $\Pi_{\mathrm{gr}}(w) = b w$ if $b w \le 1$, and $1$ otherwise. -/
noncomputable def invThresholdGrowSwitch (b w : ℝ) : ℝ := if b * w ≤ 1 then b * w else 1

/-- Migration switch written in terms of the calibrated inverse hypoxic threshold parameter
$b = 1 / h_1$: $\Pi_{\mathrm{go}}(w) = 1 - b w$ if $b w \le 1$, and $0$ otherwise. -/
noncomputable def invThresholdGoSwitch (b w : ℝ) : ℝ := if b * w ≤ 1 then 1 - b * w else 0

theorem invThresholdGrowSwitch_def (b w : ℝ) :
    invThresholdGrowSwitch b w = if b * w ≤ 1 then b * w else 1 := rfl

theorem invThresholdGoSwitch_def (b w : ℝ) :
    invThresholdGoSwitch b w = if b * w ≤ 1 then 1 - b * w else 0 := rfl

@[simp, grind =]
theorem invThresholdGoSwitch_add_invThresholdGrowSwitch (b w : ℝ) :
    invThresholdGoSwitch b w + invThresholdGrowSwitch b w = 1 := by
  by_cases hbw : b * w ≤ 1 <;> simp [invThresholdGoSwitch, invThresholdGrowSwitch, hbw]

/-- For $b > 0$, the inverse-threshold proliferation switch coincides with
`piecewiseGrowSwitch b⁻¹`. -/
theorem invThresholdGrowSwitch_eq_piecewiseGrowSwitch_inv {b : ℝ} (hb : 0 < b) (w : ℝ) :
    invThresholdGrowSwitch b w = piecewiseGrowSwitch b⁻¹ w := by
  have hcond : b * w ≤ 1 ↔ w ≤ b⁻¹ := by rw [← le_div_iff₀' hb, one_div]
  have hval : w / b⁻¹ = b * w := by rw [div_inv_eq_mul, mul_comm]
  simp only [invThresholdGrowSwitch, piecewiseGrowSwitch, hcond, hval]

/-- For $b > 0$, the inverse-threshold migration switch coincides with
`piecewiseGoSwitch b⁻¹`. -/
theorem invThresholdGoSwitch_eq_piecewiseGoSwitch_inv {b : ℝ} (hb : 0 < b) (w : ℝ) :
    invThresholdGoSwitch b w = piecewiseGoSwitch b⁻¹ w := by
  linarith [invThresholdGoSwitch_add_invThresholdGrowSwitch b w,
    piecewiseGoSwitch_add_piecewiseGrowSwitch b⁻¹ w,
    invThresholdGrowSwitch_eq_piecewiseGrowSwitch_inv hb w]

/-- Reparameterization identity expressing `piecewiseGrowSwitch h1` via the inverse threshold
$b = h_1^{-1}$ for $h_1 > 0$. -/
theorem piecewiseGrowSwitch_eq_invThresholdGrowSwitch_inv {h1 : ℝ} (hh1 : 0 < h1) (w : ℝ) :
    piecewiseGrowSwitch h1 w = invThresholdGrowSwitch h1⁻¹ w := by
  rw [invThresholdGrowSwitch_eq_piecewiseGrowSwitch_inv (inv_pos.mpr hh1), inv_inv]

/-- Reparameterization identity expressing `piecewiseGoSwitch h1` via the inverse threshold
$b = h_1^{-1}$ for $h_1 > 0$. -/
theorem piecewiseGoSwitch_eq_invThresholdGoSwitch_inv {h1 : ℝ} (hh1 : 0 < h1) (w : ℝ) :
    piecewiseGoSwitch h1 w = invThresholdGoSwitch h1⁻¹ w := by
  rw [invThresholdGoSwitch_eq_piecewiseGoSwitch_inv (inv_pos.mpr hh1), inv_inv]

/-- For every positive inverse threshold $b > 0$, `(piecewiseGrowSwitch b⁻¹, piecewiseGoSwitch b⁻¹)`
is a valid go-or-grow switch pair. -/
theorem isGoOrGrowSwitch_piecewise_inv {b : ℝ} (hb : 0 < b) :
    IsGoOrGrowSwitch (piecewiseGrowSwitch b⁻¹) (piecewiseGoSwitch b⁻¹) :=
  isGoOrGrowSwitch_piecewise (inv_pos.mpr hb)

/-- For every positive inverse threshold $b > 0$, the pair
`(invThresholdGrowSwitch b, invThresholdGoSwitch b)` is a valid go-or-grow switch pair. -/
theorem isGoOrGrowSwitch_invThreshold {b : ℝ} (hb : 0 < b) :
    IsGoOrGrowSwitch (invThresholdGrowSwitch b) (invThresholdGoSwitch b) := by
  rw [funext (invThresholdGrowSwitch_eq_piecewiseGrowSwitch_inv hb),
    funext (invThresholdGoSwitch_eq_piecewiseGoSwitch_inv hb)]
  exact isGoOrGrowSwitch_piecewise_inv hb

end GoOrGrow

/-! ### 3. Cell Death: Apoptosis, Necrosis, and the Anoxia Limit Analysis -/

section CellDeath

/-- Axiomatic specification of oxygen-moderated cell death $\Pi_{\mathrm{d}}$ on $[0, +\infty)$:
$\Pi_{\mathrm{d}}$ is non-increasing on $[0, +\infty)$, strictly positive and at most $1$ for all
$w \ge 0$, tends to $1$ as $w \to 0^+$, and tends to $0$ as $w \to +\infty$. -/
def IsDeathOxygenModeration (piD : ℝ → ℝ) : Prop :=
  AntitoneOn piD (Ici 0) ∧
    (∀ w ≥ 0, 0 < piD w ∧ piD w ≤ 1) ∧
    Tendsto piD (𝓝[>] 0) (𝓝 1) ∧
    Tendsto piD atTop (𝓝 0)

theorem isDeathOxygenModeration_def (piD : ℝ → ℝ) :
    IsDeathOxygenModeration piD =
      (AntitoneOn piD (Ici 0) ∧
        (∀ w ≥ 0, 0 < piD w ∧ piD w ≤ 1) ∧
        Tendsto piD (𝓝[>] 0) (𝓝 1) ∧
        Tendsto piD atTop (𝓝 0)) :=
  rfl

@[simp, grind =]
theorem isDeathOxygenModeration_iff {piD : ℝ → ℝ} :
    IsDeathOxygenModeration piD ↔
      AntitoneOn piD (Ici 0) ∧
        (∀ w ≥ 0, 0 < piD w ∧ piD w ≤ 1) ∧
        Tendsto piD (𝓝[>] 0) (𝓝 1) ∧
        Tendsto piD atTop (𝓝 0) :=
  Iff.rfl

/-- Any function satisfying `IsDeathOxygenModeration` necessarily attains $\Pi_{\mathrm{d}}(0) = 1$,
even without assuming continuity at $0$. -/
theorem IsDeathOxygenModeration.apply_zero {piD : ℝ → ℝ} (h : IsDeathOxygenModeration piD) :
    piD 0 = 1 := by
  have hle : piD 0 ≤ 1 := (h.2.1 0 le_rfl).2
  have hge : 1 ≤ piD 0 := by
    refine le_of_tendsto h.2.2.1 ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact h.1 (le_rfl : (0 : ℝ) ∈ Ici 0) (le_of_lt hw) (le_of_lt hw)
  exact le_antisymm hle hge

/-- Non-vacuity benchmark: the smooth exponential decay $w \mapsto e^{-w}$ satisfies all axioms of
`IsDeathOxygenModeration` on $[0, +\infty)$. -/
theorem isDeathOxygenModeration_exp_neg :
    IsDeathOxygenModeration (fun w ↦ Real.exp (-w)) := by
  refine ⟨?_, ?_, ?_, Real.tendsto_exp_neg_atTop_nhds_zero⟩
  · intro w₁ _ w₂ _ hw
    exact Real.exp_le_exp.mpr (neg_le_neg hw)
  · intro w hw
    exact ⟨Real.exp_pos (-w), Real.exp_le_one_iff.mpr (by linarith)⟩
  · have hcont : Continuous (fun w : ℝ ↦ Real.exp (-w)) := Real.continuous_exp.comp continuous_neg
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto 0)

/-- Hyperbolic-tangent anoxia cell-death moderation function
$\Pi_{\mathrm{d}}(w) = \frac{1}{2}[1 - \tanh((w - h_2) / \Delta h_2)]$, parameterized by the anoxia
threshold $h_2$ and anoxia sensitivity $\Delta h_2$. -/
noncomputable def anoxiaDeathMod (h2 deltaH2 w : ℝ) : ℝ :=
  (1 / 2) * (1 - Real.tanh ((w - h2) / deltaH2))

theorem anoxiaDeathMod_def (h2 deltaH2 w : ℝ) :
    anoxiaDeathMod h2 deltaH2 w = (1 / 2) * (1 - Real.tanh ((w - h2) / deltaH2)) := rfl

/-- For every $h_2, \Delta h_2 \in \mathbb{R}$, $w \mapsto \Pi_{\mathrm{d}}(w)$ is continuous on
$\mathbb{R}$. -/
theorem continuous_anoxiaDeathMod (h2 deltaH2 : ℝ) : Continuous (anoxiaDeathMod h2 deltaH2) := by
  unfold anoxiaDeathMod
  fun_prop

/-- For $\Delta h_2 > 0$, the anoxia death moderation function is strictly decreasing on
$\mathbb{R}$. -/
theorem strictAnti_anoxiaDeathMod {h2 deltaH2 : ℝ} (hdelta : 0 < deltaH2) :
    StrictAnti (anoxiaDeathMod h2 deltaH2) := by
  intro w₁ w₂ hw
  rw [anoxiaDeathMod_def, anoxiaDeathMod_def]
  have harg : (w₁ - h2) / deltaH2 < (w₂ - h2) / deltaH2 :=
    div_lt_div_of_pos_right (sub_lt_sub_right hw h2) hdelta
  linarith [Real.tanh_strictMono harg]

/-- For $\Delta h_2 > 0$, the anoxia death moderation function is non-increasing on $[0, +\infty)$.
-/
theorem antitoneOn_anoxiaDeathMod {h2 deltaH2 : ℝ} (hdelta : 0 < deltaH2) :
    AntitoneOn (anoxiaDeathMod h2 deltaH2) (Ici 0) :=
  (strictAnti_anoxiaDeathMod hdelta).antitone.antitoneOn (Ici 0)

/-- For $\Delta h_2 > 0$, $\lim_{w \to +\infty} \Pi_{\mathrm{d}}(w) = 0$. -/
theorem tendsto_anoxiaDeathMod_atTop {h2 deltaH2 : ℝ} (hdelta : 0 < deltaH2) :
    Tendsto (anoxiaDeathMod h2 deltaH2) atTop (𝓝 0) := by
  have harg : Tendsto (fun w : ℝ ↦ (w - h2) / deltaH2) atTop atTop :=
    (tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const hdelta
  have htanh : Tendsto (fun w : ℝ ↦ Real.tanh ((w - h2) / deltaH2)) atTop (𝓝 1) :=
    Real.tendsto_tanh_atTop.comp harg
  have hlim := (tendsto_const_nhds (x := (1 : ℝ)).sub htanh).const_mul (1 / 2 : ℝ)
  rw [funext (anoxiaDeathMod_def h2 deltaH2)]
  simpa using hlim

/-- For $\Delta h_2 > 0$, $\lim_{w \to -\infty} \Pi_{\mathrm{d}}(w) = 1$. -/
theorem tendsto_anoxiaDeathMod_atBot {h2 deltaH2 : ℝ} (hdelta : 0 < deltaH2) :
    Tendsto (anoxiaDeathMod h2 deltaH2) atBot (𝓝 1) := by
  have harg : Tendsto (fun w : ℝ ↦ (w - h2) / deltaH2) atBot atBot :=
    (tendsto_id.atBot_add tendsto_const_nhds).atBot_div_const hdelta
  have htanh : Tendsto (fun w : ℝ ↦ Real.tanh ((w - h2) / deltaH2)) atBot (𝓝 (-1)) :=
    Real.tendsto_tanh_atBot.comp harg
  have hlim := (tendsto_const_nhds (x := (1 : ℝ)).sub htanh).const_mul (1 / 2 : ℝ)
  rw [funext (anoxiaDeathMod_def h2 deltaH2)]
  convert hlim using 2
  norm_num

/-- For $\Delta h_2 > 0$, the anoxia death moderation function is strictly positive for every
$w \in \mathbb{R}$. -/
theorem anoxiaDeathMod_pos {h2 deltaH2 : ℝ} (hdelta : 0 < deltaH2) (w : ℝ) :
    0 < anoxiaDeathMod h2 deltaH2 w := by
  have hlt : anoxiaDeathMod h2 deltaH2 (w + 1) < anoxiaDeathMod h2 deltaH2 w :=
    strictAnti_anoxiaDeathMod hdelta (lt_add_one w)
  have hnonneg : 0 ≤ anoxiaDeathMod h2 deltaH2 (w + 1) := by
    refine le_of_tendsto (tendsto_anoxiaDeathMod_atTop (h2 := h2) hdelta) ?_
    filter_upwards [eventually_ge_atTop (w + 1)] with u hu
    exact (strictAnti_anoxiaDeathMod hdelta).antitone hu
  exact lt_of_le_of_lt hnonneg hlt

/-- For $\Delta h_2 > 0$, the anoxia death moderation function is strictly less than $1$ for every
$w \in \mathbb{R}$. -/
theorem anoxiaDeathMod_lt_one {h2 deltaH2 : ℝ} (hdelta : 0 < deltaH2) (w : ℝ) :
    anoxiaDeathMod h2 deltaH2 w < 1 := by
  have hlt : anoxiaDeathMod h2 deltaH2 w < anoxiaDeathMod h2 deltaH2 (w - 1) :=
    strictAnti_anoxiaDeathMod hdelta (sub_one_lt w)
  have hle : anoxiaDeathMod h2 deltaH2 (w - 1) ≤ 1 := by
    refine ge_of_tendsto (tendsto_anoxiaDeathMod_atBot (h2 := h2) hdelta) ?_
    filter_upwards [eventually_le_atBot (w - 1)] with u hu
    exact (strictAnti_anoxiaDeathMod hdelta).antitone hu
  exact lt_of_lt_of_le hlt hle

/-- At the anoxia threshold $w = h_2$ with $\Delta h_2 > 0$, $\Pi_{\mathrm{d}}(h_2) = 1 / 2$. -/
@[simp, grind =]
theorem anoxiaDeathMod_self {h2 deltaH2 : ℝ} (hdelta : 0 < deltaH2) :
    anoxiaDeathMod h2 deltaH2 h2 = 1 / 2 := by
  rw [anoxiaDeathMod_def, (div_eq_iff hdelta.ne').mpr (by ring : h2 - h2 = 0 * deltaH2),
    Real.tanh_zero]
  norm_num

/-- Closed-form value at $w = 0$ for $\Delta h_2 > 0$:
$\Pi_{\mathrm{d}}(0) = \frac{1}{2}[1 + \tanh(h_2 / \Delta h_2)]$. -/
theorem anoxiaDeathMod_zero_eq {h2 deltaH2 : ℝ} (hdelta : 0 < deltaH2) :
    anoxiaDeathMod h2 deltaH2 0 = (1 / 2) * (1 + Real.tanh (h2 / deltaH2)) := by
  have hdiv : (0 - h2) / deltaH2 = -(h2 / deltaH2) := by
    rw [div_eq_iff hdelta.ne']
    field_simp [hdelta.ne']
    ring
  rw [anoxiaDeathMod_def, hdiv, Real.tanh_neg, sub_neg_eq_add]

/-- Right-hand limit at $w = 0$: because `anoxiaDeathMod h2 deltaH2` is continuous on $\mathbb{R}$,
$\lim_{w \to 0^+} \Pi_{\mathrm{d}}(w) = \Pi_{\mathrm{d}}(0)$. -/
theorem tendsto_anoxiaDeathMod_nhdsGT_zero (h2 deltaH2 : ℝ) :
    Tendsto (anoxiaDeathMod h2 deltaH2) (𝓝[>] 0) (𝓝 (anoxiaDeathMod h2 deltaH2 0)) :=
  tendsto_nhdsWithin_of_tendsto_nhds (continuous_anoxiaDeathMod h2 deltaH2).continuousAt.tendsto

/-- For every $h_2 \in \mathbb{R}$ and $\Delta h_2 > 0$, the value $\Pi_{\mathrm{d}}(0)$ is
strictly less than $1$. -/
theorem anoxiaDeathMod_zero_lt_one {h2 deltaH2 : ℝ} (hdelta : 0 < deltaH2) :
    anoxiaDeathMod h2 deltaH2 0 < 1 :=
  anoxiaDeathMod_lt_one hdelta 0

/-- For every $h_2 \in \mathbb{R}$ and $\Delta h_2 > 0$, the right-hand limit of
`anoxiaDeathMod h2 deltaH2` as $w \to 0^+$ is strictly below $1$ and therefore does not equal $1$.
-/
theorem not_tendsto_anoxiaDeathMod_nhdsGT_zero_one {h2 deltaH2 : ℝ} (hdelta : 0 < deltaH2) :
    ¬ Tendsto (anoxiaDeathMod h2 deltaH2) (𝓝[>] 0) (𝓝 1) := by
  intro hlim
  have heq : anoxiaDeathMod h2 deltaH2 0 = 1 :=
    tendsto_nhds_unique (tendsto_anoxiaDeathMod_nhdsGT_zero h2 deltaH2) hlim
  exact (anoxiaDeathMod_zero_lt_one hdelta).ne heq

/-- Statement discrepancy theorem for `\label{eq:anoxia}`: for every $h_2 \in \mathbb{R}$ and
$\Delta h_2 > 0$, the hyperbolic-tangent formula `anoxiaDeathMod h2 deltaH2` does not satisfy
`IsDeathOxygenModeration`, because $\lim_{w \to 0^+} \Pi_{\mathrm{d}}(w) = \Pi_{\mathrm{d}}(0) < 1$.
-/
theorem not_isDeathOxygenModeration_anoxiaDeathMod (h2 deltaH2 : ℝ) (hdelta : 0 < deltaH2) :
    ¬ IsDeathOxygenModeration (anoxiaDeathMod h2 deltaH2) := fun h ↦
  not_tendsto_anoxiaDeathMod_nhdsGT_zero_one hdelta h.2.2.1

/-- Concrete positive-parameter counterexample ($h_2 = 1$, $\Delta h_2 = 1$) witnessing that
$\lim_{w \to 0^+} \Pi_{\mathrm{d}}(w) \ne 1$ and `¬ IsDeathOxygenModeration (anoxiaDeathMod 1 1)`.
-/
theorem exists_counterexample_anoxiaDeathMod_limit :
    ∃ h2 deltaH2 : ℝ, 0 < h2 ∧ 0 < deltaH2 ∧
      ¬ Tendsto (anoxiaDeathMod h2 deltaH2) (𝓝[>] 0) (𝓝 1) ∧
      ¬ IsDeathOxygenModeration (anoxiaDeathMod h2 deltaH2) :=
  ⟨1, 1, zero_lt_one, zero_lt_one,
    not_tendsto_anoxiaDeathMod_nhdsGT_zero_one zero_lt_one,
    not_isDeathOxygenModeration_anoxiaDeathMod 1 1 zero_lt_one⟩

/-- Asymptotic recovery of the unit boundary value: for fixed sensitivity $\Delta h_2 > 0$,
$\Pi_{\mathrm{d}}(0) = \frac{1}{2}[1 + \tanh(h_2 / \Delta h_2)] \to 1$ as $h_2 \to +\infty$. -/
theorem tendsto_anoxiaDeathMod_zero_atTop {deltaH2 : ℝ} (hdelta : 0 < deltaH2) :
    Tendsto (fun h2 : ℝ ↦ anoxiaDeathMod h2 deltaH2 0) atTop (𝓝 1) := by
  simp_rw [anoxiaDeathMod_zero_eq hdelta]
  have htanh : Tendsto (fun h2 : ℝ ↦ Real.tanh (h2 / deltaH2)) atTop (𝓝 1) :=
    Real.tendsto_tanh_atTop.comp (tendsto_id.atTop_div_const hdelta)
  have hlim := (tendsto_const_nhds (x := (1 : ℝ)).add htanh).const_mul (1 / 2 : ℝ)
  convert hlim using 1
  norm_num

end CellDeath

/-! ### 4. Oxygen Consumption: Michaelis–Menten Kinetics -/

section OxygenConsumption

/-- Axiomatic specification of oxygen-consumption moderation $\Pi_{\mathrm{c}}$ on $[0, +\infty)$:
$\Pi_{\mathrm{c}}$ is continuous, non-decreasing, and $[0, 1]$-valued on $[0, +\infty)$, with
$\lim_{w \to 0^+} \Pi_{\mathrm{c}}(w) = 0$ and $\lim_{w \to +\infty} \Pi_{\mathrm{c}}(w) = 1$. -/
def IsOxygenConsumptionModeration (piC : ℝ → ℝ) : Prop :=
  ContinuousOn piC (Ici 0) ∧
    MonotoneOn piC (Ici 0) ∧
    (∀ w ≥ 0, piC w ∈ Icc 0 1) ∧
    Tendsto piC (𝓝[>] 0) (𝓝 0) ∧
    Tendsto piC atTop (𝓝 1)

theorem isOxygenConsumptionModeration_def (piC : ℝ → ℝ) :
    IsOxygenConsumptionModeration piC =
      (ContinuousOn piC (Ici 0) ∧
        MonotoneOn piC (Ici 0) ∧
        (∀ w ≥ 0, piC w ∈ Icc 0 1) ∧
        Tendsto piC (𝓝[>] 0) (𝓝 0) ∧
        Tendsto piC atTop (𝓝 1)) :=
  rfl

@[simp, grind =]
theorem isOxygenConsumptionModeration_iff {piC : ℝ → ℝ} :
    IsOxygenConsumptionModeration piC ↔
      ContinuousOn piC (Ici 0) ∧
        MonotoneOn piC (Ici 0) ∧
        (∀ w ≥ 0, piC w ∈ Icc 0 1) ∧
        Tendsto piC (𝓝[>] 0) (𝓝 0) ∧
        Tendsto piC atTop (𝓝 1) :=
  Iff.rfl

/-- Any continuous oxygen-consumption moderation function satisfies $\Pi_{\mathrm{c}}(0) = 0$. -/
theorem IsOxygenConsumptionModeration.apply_zero {piC : ℝ → ℝ}
    (h : IsOxygenConsumptionModeration piC) : piC 0 = 0 := by
  have hcont : Tendsto piC (𝓝[>] 0) (𝓝 (piC 0)) :=
    (h.1 0 (le_rfl : (0 : ℝ) ∈ Ici 0)).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  exact tendsto_nhds_unique hcont h.2.2.2.1

/-- Michaelis–Menten kinetic law $\Pi_{\mathrm{c}}(w) = w / (w + k_{\mathrm{m}})$ for oxidative
phosphorylation, with half-saturation (Michaelis) constant $k_{\mathrm{m}}$. -/
noncomputable def michaelisMenten (km w : ℝ) : ℝ := w / (w + km)

theorem michaelisMenten_def (km w : ℝ) : michaelisMenten km w = w / (w + km) := rfl

/-- Algebraic rewrite $\Pi_{\mathrm{c}}(w) = 1 - k_{\mathrm{m}} / (w + k_{\mathrm{m}})$ valid for
$k_{\mathrm{m}} > 0$ and $w \ge 0$. -/
theorem michaelisMenten_eq_one_sub {km w : ℝ} (hkm : 0 < km) (hw : 0 ≤ w) :
    michaelisMenten km w = 1 - km / (w + km) := by
  have hden : w + km ≠ 0 := by linarith
  rw [michaelisMenten_def]
  field_simp [hden]
  ring

/-- For $k_{\mathrm{m}} > 0$ and $w \ge 0$, the Michaelis–Menten factor is nonnegative. -/
theorem michaelisMenten_nonneg {km w : ℝ} (hkm : 0 < km) (hw : 0 ≤ w) :
    0 ≤ michaelisMenten km w :=
  div_nonneg hw (by linarith)

/-- For $k_{\mathrm{m}} > 0$ and $w \ge 0$, the Michaelis–Menten factor is strictly less than $1$.
-/
theorem michaelisMenten_lt_one {km w : ℝ} (hkm : 0 < km) (hw : 0 ≤ w) :
    michaelisMenten km w < 1 :=
  (div_lt_one (by linarith)).mpr (by linarith)

/-- For $k_{\mathrm{m}} > 0$ and $w \ge 0$, the Michaelis–Menten factor lies in $[0, 1]$. -/
theorem michaelisMenten_mem_Icc {km w : ℝ} (hkm : 0 < km) (hw : 0 ≤ w) :
    michaelisMenten km w ∈ Icc 0 1 :=
  ⟨michaelisMenten_nonneg hkm hw, (michaelisMenten_lt_one hkm hw).le⟩

/-- For $k_{\mathrm{m}} > 0$, the Michaelis–Menten function is strictly increasing on
$[0, +\infty)$. -/
theorem strictMonoOn_michaelisMenten {km : ℝ} (hkm : 0 < km) :
    StrictMonoOn (michaelisMenten km) (Ici 0) := by
  intro w₁ hw₁ w₂ hw₂ hw
  rw [michaelisMenten_eq_one_sub hkm (mem_Ici.mp hw₁),
    michaelisMenten_eq_one_sub hkm (mem_Ici.mp hw₂), sub_lt_sub_iff_left]
  exact div_lt_div_of_pos_left hkm (by linarith [mem_Ici.mp hw₁]) (by linarith)

/-- For $k_{\mathrm{m}} > 0$, the Michaelis–Menten function is non-decreasing on $[0, +\infty)$. -/
theorem monotoneOn_michaelisMenten {km : ℝ} (hkm : 0 < km) :
    MonotoneOn (michaelisMenten km) (Ici 0) :=
  (strictMonoOn_michaelisMenten hkm).monotoneOn

/-- For $k_{\mathrm{m}} > 0$, the Michaelis–Menten function is continuous on $[0, +\infty)$. -/
theorem continuousOn_michaelisMenten {km : ℝ} (hkm : 0 < km) :
    ContinuousOn (michaelisMenten km) (Ici 0) :=
  continuousOn_id.div (continuousOn_id.add continuousOn_const) fun _ hw ↦
    by linarith [mem_Ici.mp hw]

/-- At zero oxygen concentration ($w = 0$) and $k_{\mathrm{m}} > 0$,
$\Pi_{\mathrm{c}}(0) = 0$. -/
@[simp, grind =]
theorem michaelisMenten_zero {km : ℝ} (hkm : 0 < km) : michaelisMenten km 0 = 0 := by
  rw [michaelisMenten_def, div_eq_iff (by linarith : (0 : ℝ) + km ≠ 0), zero_mul]

/-- At the half-saturation concentration $w = k_{\mathrm{m}} > 0$,
$\Pi_{\mathrm{c}}(k_{\mathrm{m}}) = 1 / 2$. -/
@[simp, grind =]
theorem michaelisMenten_self {km : ℝ} (hkm : 0 < km) : michaelisMenten km km = 1 / 2 := by
  rw [michaelisMenten_def, div_eq_div_iff (by linarith : km + km ≠ 0) two_ne_zero]
  ring

/-- For $k_{\mathrm{m}} > 0$, $\lim_{w \to 0^+} \Pi_{\mathrm{c}}(w) = 0$. -/
theorem tendsto_michaelisMenten_nhdsGT_zero {km : ℝ} (hkm : 0 < km) :
    Tendsto (michaelisMenten km) (𝓝[>] 0) (𝓝 0) := by
  have hcont : Tendsto (michaelisMenten km) (𝓝[≥] 0) (𝓝 0) := by
    simpa [michaelisMenten_zero hkm] using
      (continuousOn_michaelisMenten hkm 0 (le_rfl : (0 : ℝ) ∈ Ici 0)).tendsto
  exact hcont.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)

/-- For $k_{\mathrm{m}} > 0$, $\lim_{w \to +\infty} \Pi_{\mathrm{c}}(w) = 1$. -/
theorem tendsto_michaelisMenten_atTop {km : ℝ} (hkm : 0 < km) :
    Tendsto (michaelisMenten km) atTop (𝓝 1) := by
  have hinv : Tendsto (fun w : ℝ ↦ km / (w + km)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
  have hlim : Tendsto (fun w : ℝ ↦ 1 - km / (w + km)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds (x := (1 : ℝ)).sub hinv
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with w hw
  exact (michaelisMenten_eq_one_sub hkm hw).symm

/-- For every positive Michaelis constant $k_{\mathrm{m}} > 0$, `michaelisMenten km` satisfies all
axioms of `IsOxygenConsumptionModeration` on $[0, +\infty)$. -/
theorem isOxygenConsumptionModeration_michaelisMenten {km : ℝ} (hkm : 0 < km) :
    IsOxygenConsumptionModeration (michaelisMenten km) :=
  ⟨continuousOn_michaelisMenten hkm,
    monotoneOn_michaelisMenten hkm,
    fun _ hw ↦ michaelisMenten_mem_Icc hkm hw,
    tendsto_michaelisMenten_nhdsGT_zero hkm,
    tendsto_michaelisMenten_atTop hkm⟩

/-- Literature specialization from Section 2.4 ($k_{\mathrm{m}} = 2.5\,\mathrm{mmHg}$):
`michaelisMenten 2.5` satisfies `IsOxygenConsumptionModeration`. -/
theorem isOxygenConsumptionModeration_michaelisMenten_lit :
    IsOxygenConsumptionModeration (michaelisMenten (2.5 : ℝ)) :=
  isOxygenConsumptionModeration_michaelisMenten (by norm_num)

end OxygenConsumption

end Papers.arxiv_2509_18998
