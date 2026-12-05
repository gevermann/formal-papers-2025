module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhui Zhang, Patrick Jaillet,
   "Multi-Timescale Primal Dual Hybrid Gradient with Application to Distributed Optimization",
   arXiv:2506.15387, https://arxiv.org/abs/2506.15387. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_15387.NormedDuality

import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Saddle-Point Setup and Block-Decomposable Duality

Subgradient oracle inequalities (`\eqref{eq:prop-F}`), exact primal and dual Bregman proximal
solvability (`Assumption 2.1`), proper convex lower-semicontinuous extended-real penalties and their
Fenchel conjugates, block-decomposable saddle-point (`\eqref{eq:objective_pd_block}`), compact
(`\eqref{eq:compact}`), and primal (`\eqref{eq:objective_pd_block-primal}`) formulations, and
extended-real and real duality gaps (`\eqref{eq:def_gap}`) with ergodic Jensen bounds.

## Main declarations

* `Papers.arxiv_2506_15387.IsSubgradOracleOn`,
  `Papers.arxiv_2506_15387.IsSubgradBregmanBounded`,
  `Papers.arxiv_2506_15387.HasExactDualBregmanStep`,
  `Papers.arxiv_2506_15387.HasExactPrimalMirrorStep`: subgradient oracle inequalities and exact
  dual Bregman and primal mirror minimization steps.
* `Papers.arxiv_2506_15387.erealEffDom`, `Papers.arxiv_2506_15387.IsProperEReal`,
  `Papers.arxiv_2506_15387.IsProperConvexLsc`, `Papers.arxiv_2506_15387.zeroIndicatorEReal`,
  `Papers.arxiv_2506_15387.scaledDualNormEReal`: effective domains, proper convex LSC penalties,
  conjugation preservation, and concrete indicator/dual-norm penalties.
* `Papers.arxiv_2506_15387.blockDiagOp`, `Papers.arxiv_2506_15387.blockSumEReal`,
  `Papers.arxiv_2506_15387.blockSaddleObj`, `Papers.arxiv_2506_15387.compactSaddleObj`,
  `Papers.arxiv_2506_15387.iSup_blockSaddleObj_eq_primal`: block-diagonal operators, separable
  conjugates, and saddle/compact/primal equivalences.
* `Papers.arxiv_2506_15387.erealDualityGap`, `Papers.arxiv_2506_15387.realDualityGap`,
  `Papers.arxiv_2506_15387.supDualityGap`,
  `Papers.arxiv_2506_15387.mul_realDualityGap_ergodic_le_sum`: extended-real and real duality
  gaps, effective-domain supremum reduction, and the ergodic Jensen inequality.

## Source correspondence

Read against `arXiv:2506.15387v2` (`main_v2.tex`), Sections 1–3:
* `\label{eq:objective_pd_block}`, `\label{eq:prop-F}`: `IsSubgradOracleOn`,
  `IsSubgradBregmanBounded`, `isSubgradBregmanBounded_of_dualNorm_le`, `blockSaddleObj`.
* `\label{sec:setup}`, `\label{eq:objective_pd_block-primal}`:
  `blockDiagOp`, `blockSumEReal`, `compactSaddleObj`, `blockSaddleObj_eq_compactSaddleObj`,
  `fenchelMoreau_eval_apply`, `iSup_blockSaddleObj_eq_primal`, `zeroIndicatorEReal`,
  `scaledDualNormEReal`.
* `\label{assumption:bregman_easy}`: `HasExactDualBregmanStep`, `HasExactPrimalMirrorStep`,
  `exists_scaled_dualBregmanStep`, `HasExactDualBregmanStep.exists_scaled_of_toReal_eq_zero`,
  `HasExactPrimalMirrorStep.exists_bregman_sum`.
* `\label{eq:def_gap}`, `\label{thm:main}`: `erealDualityGap`, `realDualityGap`,
  `supDualityGap`, `supDualityGap_eq_iSup_effDom`, `mul_realDualityGap_ergodic_le_sum`.

## Formalization notes

None.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Gradient

namespace Papers.arxiv_2506_15387

/-! ### 3. Subgradient oracle boundedness and exact Bregman proximal solvability -/

section SubgradOracle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- `F' : E → E` is a *subgradient oracle* for `F : E → ℝ` on `𝒳`. -/
def IsSubgradOracleOn (𝒳 : Set E) (F : E → ℝ) (F' : E → E) : Prop :=
  ∀ x' ∈ 𝒳, ∀ x ∈ 𝒳, F x' + ⟪F' x', x - x'⟫_ℝ ≤ F x
/-- Defining formula of `IsSubgradOracleOn`. -/
theorem isSubgradOracleOn_def (𝒳 : Set E) (F : E → ℝ) (F' : E → E) :
    IsSubgradOracleOn 𝒳 F F' ↔ ∀ x' ∈ 𝒳, ∀ x ∈ 𝒳, F x' + ⟪F' x', x - x'⟫_ℝ ≤ F x := Iff.rfl
/-- Equivalence between `IsSubgradOracleOn 𝒳 F F'` and membership in `TauCeti.subdifferential`. -/
theorem isSubgradOracleOn_iff_mem_subdifferential {𝒳 : Set E} [DecidablePred (· ∈ 𝒳)]
    {F : E → ℝ} {F' : E → E} :
    IsSubgradOracleOn 𝒳 F F' ↔
      ∀ x' ∈ 𝒳, F' x' ∈ TauCeti.subdifferential (innerₗ E)
        (fun x ↦ if x ∈ 𝒳 then (F x : EReal) else ⊤) x' := by
  refine forall₂_congr fun x' hx' ↦ ?_
  rw [TauCeti.mem_subdifferential_ite_iff (innerₗ E) hx']
  exact forall₂_congr fun x _ ↦ by rw [innerₗ_apply_apply, real_inner_comm]
/-- Subgradient two-sided inequality (`\eqref{eq:prop-F}`) on a convex set `𝒳`. -/
def IsSubgradBregmanBounded (𝒳 : Set E) (p : Seminorm ℝ E) (μ M : ℝ) (F : E → ℝ) (F' : E → E) :
    Prop :=
  Convex ℝ 𝒳 ∧ 0 ≤ μ ∧ 0 ≤ M ∧
    ∀ x ∈ 𝒳, ∀ x' ∈ 𝒳,
      (μ / 2) * (p (x - x')) ^ 2 ≤ F x - F x' - ⟪F' x', x - x'⟫_ℝ ∧
        F x - F x' - ⟪F' x', x - x'⟫_ℝ ≤ M * p (x - x')
/-- Defining formula of `IsSubgradBregmanBounded`. -/
theorem isSubgradBregmanBounded_def (𝒳 : Set E) (p : Seminorm ℝ E) (μ M : ℝ) (F : E → ℝ)
    (F' : E → E) :
    IsSubgradBregmanBounded 𝒳 p μ M F F' ↔
      Convex ℝ 𝒳 ∧ 0 ≤ μ ∧ 0 ≤ M ∧
        ∀ x ∈ 𝒳, ∀ x' ∈ 𝒳,
          (μ / 2) * (p (x - x')) ^ 2 ≤ F x - F x' - ⟪F' x', x - x'⟫_ℝ ∧
            F x - F x' - ⟪F' x', x - x'⟫_ℝ ≤ M * p (x - x') := Iff.rfl
/-- `IsSubgradBregmanBounded` implies `IsSubgradOracleOn`. -/
theorem IsSubgradBregmanBounded.isSubgradOracleOn {𝒳 : Set E} {p : Seminorm ℝ E} {μ M : ℝ}
    {F : E → ℝ} {F' : E → E} (hF : IsSubgradBregmanBounded 𝒳 p μ M F F') :
    IsSubgradOracleOn 𝒳 F F' := fun x' hx' x hx ↦ by
  have hnn : 0 ≤ (μ / 2) * (p (x - x')) ^ 2 := by have := hF.2.1; positivity
  linarith [(hF.2.2.2 x hx x' hx').1]
/-- `IsSubgradBregmanBounded` wrt `normSeminorm ℝ E` implies Mathlib's `StrongConvexOn 𝒳 μ F`. -/
theorem IsSubgradBregmanBounded.strongConvexOn {𝒳 : Set E} {μ M : ℝ}
    {F : E → ℝ} {F' : E → E} (hF : IsSubgradBregmanBounded 𝒳 (normSeminorm ℝ E) μ M F F') :
    StrongConvexOn 𝒳 μ F := by
  refine ⟨hF.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  set z := a • x + b • y
  have hz : z ∈ 𝒳 := hF.1 hx hy ha hb hab
  have h1 := (hF.2.2.2 x hx z hz).1
  have h2 := (hF.2.2.2 y hy z hz).1
  have hxz : x - z = b • (x - y) :=
    calc x - z = (a + b) • x - (a • x + b • y) := by rw [hab, one_smul]
      _ = b • (x - y) := by rw [add_smul]; module
  have hyz : y - z = -(a • (x - y)) :=
    calc y - z = (a + b) • y - (a • x + b • y) := by rw [hab, one_smul]
      _ = -(a • (x - y)) := by rw [add_smul]; module
  rw [coe_normSeminorm, hxz, norm_smul, Real.norm_of_nonneg hb] at h1
  rw [coe_normSeminorm, hyz, norm_neg, norm_smul, Real.norm_of_nonneg ha] at h2
  have hlin : a * ⟪F' z, b • (x - y)⟫_ℝ + b * ⟪F' z, -(a • (x - y))⟫_ℝ = 0 := by
    rw [inner_neg_right, real_inner_smul_right, real_inner_smul_right]; ring
  have hquad : a * ((μ / 2) * (b * ‖x - y‖) ^ 2) + b * ((μ / 2) * (a * ‖x - y‖) ^ 2) =
      a * b * ((μ / 2) * ‖x - y‖ ^ 2) := by
    have h1' : a * b ^ 2 + b * a ^ 2 = a * b * (a + b) := by ring
    rw [hab, mul_one] at h1'
    calc a * ((μ / 2) * (b * ‖x - y‖) ^ 2) + b * ((μ / 2) * (a * ‖x - y‖) ^ 2)
        = (a * b ^ 2 + b * a ^ 2) * ((μ / 2) * ‖x - y‖ ^ 2) := by ring
      _ = a * b * ((μ / 2) * ‖x - y‖ ^ 2) := by rw [h1']
  have ha1 := mul_le_mul_of_nonneg_left h1 ha
  have hb2 := mul_le_mul_of_nonneg_left h2 hb
  have hFz : (a + b) * F z = F z := by rw [hab, one_mul]
  simp only [smul_eq_mul]
  linarith
/-- `IsSubgradBregmanBounded` implies convexity of `F` on `𝒳`. -/
theorem IsSubgradBregmanBounded.convexOn {𝒳 : Set E} {p : Seminorm ℝ E} {μ M : ℝ} {F : E → ℝ}
    {F' : E → E} (hF : IsSubgradBregmanBounded 𝒳 p μ M F F') : ConvexOn ℝ 𝒳 F := by
  refine ⟨hF.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  set z := a • x + b • y
  have hz : z ∈ 𝒳 := hF.1 hx hy ha hb hab
  have h1 := hF.isSubgradOracleOn z hz x hx
  have h2 := hF.isSubgradOracleOn z hz y hy
  have hlin : a • (x - z) + b • (y - z) = 0 := by
    dsimp only [z]
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul, sub_self]
  have hinner : a * ⟪F' z, x - z⟫_ℝ + b * ⟪F' z, y - z⟫_ℝ = 0 := by
    have h0 : ⟪F' z, a • (x - z) + b • (y - z)⟫_ℝ = 0 := by rw [hlin, inner_zero_right]
    simpa [inner_add_right, real_inner_smul_right] using h0
  have h1' : 0 ≤ F x - F z - ⟪F' z, x - z⟫_ℝ := by linarith
  have h2' : 0 ≤ F y - F z - ⟪F' z, y - z⟫_ℝ := by linarith
  have hsum := add_nonneg (mul_nonneg ha h1') (mul_nonneg hb h2')
  have hFz : (a + b) * F z = F z := by rw [hab, one_mul]
  simp only [smul_eq_mul]
  linarith
/-- Dual-norm subgradient boundedness criterion (`M = 2 * M'`). -/
theorem isSubgradBregmanBounded_of_dualNorm_le [FiniteDimensional ℝ E] {𝒳 : Set E}
    {p : Seminorm ℝ E} (hp : IsDefiniteSeminorm p) {μ M' : ℝ} {F : E → ℝ} {F' : E → E}
    (h𝒳 : Convex ℝ 𝒳) (hμ : 0 ≤ μ) (hM' : 0 ≤ M')
    (hlow : ∀ x ∈ 𝒳, ∀ x' ∈ 𝒳, (μ / 2) * (p (x - x')) ^ 2 ≤ F x - F x' - ⟪F' x', x - x'⟫_ℝ)
    (hdual : ∀ x ∈ 𝒳, innerDualNorm p (F' x) ≤ M') :
    IsSubgradBregmanBounded 𝒳 p μ (2 * M') F F' := by
  refine ⟨h𝒳, hμ, by linarith, fun x hx x' hx' ↦ ⟨hlow x hx x' hx', ?_⟩⟩
  have hrev : F x - F x' ≤ ⟪F' x, x - x'⟫_ℝ := by
    have h := hlow x' hx' x hx
    have hnn : 0 ≤ (μ / 2) * (p (x - x')) ^ 2 := by positivity
    rw [show x' - x = -(x - x') by abel, map_neg_eq_map, inner_neg_right] at h; linarith
  have h1 := inner_le_mul_innerDualNorm hp (x - x') (F' x)
  have h2 := inner_le_mul_innerDualNorm hp (-(x - x')) (F' x')
  rw [inner_neg_left, map_neg_eq_map, real_inner_comm] at h2; rw [real_inner_comm] at h1
  nlinarith [hdual x hx, hdual x' hx', apply_nonneg p (x - x')]
end SubgradOracle

section ExactProximalSteps
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
/-- Exact solvability of the dual Bregman proximal subproblem (`Assumption 2.1`, dual part). -/
def HasExactDualBregmanStep (Rstar : F → EReal) (w : F → ℝ) : Prop :=
  ∀ yBar ∈ {y : F | Rstar y < ⊤}, ∀ g : F,
    ∃ yStar ∈ {y : F | Rstar y < ⊤}, ∀ y ∈ {y : F | Rstar y < ⊤},
      (Rstar yStar).toReal + ⟪g, yStar⟫_ℝ + bregmanDivergence w yStar yBar ≤
        (Rstar y).toReal + ⟪g, y⟫_ℝ + bregmanDivergence w y yBar
/-- Defining formula of `HasExactDualBregmanStep`. -/
theorem hasExactDualBregmanStep_def (Rstar : F → EReal) (w : F → ℝ) :
    HasExactDualBregmanStep Rstar w ↔
      ∀ yBar ∈ {y : F | Rstar y < ⊤}, ∀ g : F,
        ∃ yStar ∈ {y : F | Rstar y < ⊤}, ∀ y ∈ {y : F | Rstar y < ⊤},
          (Rstar yStar).toReal + ⟪g, yStar⟫_ℝ + bregmanDivergence w yStar yBar ≤
            (Rstar y).toReal + ⟪g, y⟫_ℝ + bregmanDivergence w y yBar := Iff.rfl
/-- Scaled `τ > 0` dual Bregman step from `HasExactDualBregmanStep` on `τ⁻¹ * Rstar`. -/
theorem exists_scaled_dualBregmanStep {Rstar : F → EReal} {w : F → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hbot : ∀ y, Rstar y ≠ ⊥)
    (hstep : HasExactDualBregmanStep (fun y ↦ ((τ⁻¹ : ℝ) : EReal) * Rstar y) w)
    {yBar : F} (hyBar : yBar ∈ {y : F | Rstar y < ⊤}) (g : F) :
    ∃ yStar ∈ {y : F | Rstar y < ⊤}, ∀ y ∈ {y : F | Rstar y < ⊤},
      (Rstar yStar).toReal + ⟪g, yStar⟫_ℝ + τ * bregmanDivergence w yStar yBar ≤
        (Rstar y).toReal + ⟪g, y⟫_ℝ + τ * bregmanDivergence w y yBar := by
  have hdom : ∀ y : F, (((τ⁻¹ : ℝ) : EReal) * Rstar y < ⊤) ↔ Rstar y < ⊤ := fun y ↦ by
    have hpos : 0 < τ⁻¹ := inv_pos.2 hτ
    induction h : Rstar y with
    | bot => exact absurd h (hbot y)
    | coe r => simp [← EReal.coe_mul]
    | top => simp [EReal.coe_mul_top_of_pos hpos]
  obtain ⟨yStar, hyStar, hmin⟩ := hstep yBar ((hdom yBar).2 hyBar) (τ⁻¹ • g)
  refine ⟨yStar, (hdom yStar).1 hyStar, fun y hy ↦ ?_⟩
  have hle := hmin y ((hdom y).2 hy)
  have htoReal : ∀ u : F, Rstar u < ⊤ →
      ((((τ⁻¹ : ℝ) : EReal) * Rstar u).toReal) = τ⁻¹ * (Rstar u).toReal := fun u hu ↦ by
    rw [← EReal.coe_toReal hu.ne (hbot u), ← EReal.coe_mul, EReal.toReal_coe, EReal.toReal_coe]
  rw [htoReal yStar ((hdom yStar).1 hyStar), htoReal y hy, inner_smul_left, RCLike.conj_to_real,
    inner_smul_left, RCLike.conj_to_real] at hle
  have hmul := mul_le_mul_of_nonneg_left hle hτ.le
  have hne : τ ≠ 0 := hτ.ne'
  calc (Rstar yStar).toReal + ⟪g, yStar⟫_ℝ + τ * bregmanDivergence w yStar yBar =
        τ * (τ⁻¹ * (Rstar yStar).toReal + τ⁻¹ * ⟪g, yStar⟫_ℝ +
          bregmanDivergence w yStar yBar) := by field_simp
    _ ≤ τ * (τ⁻¹ * (Rstar y).toReal + τ⁻¹ * ⟪g, y⟫_ℝ + bregmanDivergence w y yBar) := hmul
    _ = (Rstar y).toReal + ⟪g, y⟫_ℝ + τ * bregmanDivergence w y yBar := by field_simp
/-- When `(Rstar y).toReal = 0` on `dom(Rstar)`, `HasExactDualBregmanStep Rstar w` solves every
`τ > 0` scaled step via `g' = τ⁻¹ • g`. -/
theorem HasExactDualBregmanStep.exists_scaled_of_toReal_eq_zero {Rstar : F → EReal} {w : F → ℝ}
    (hstep : HasExactDualBregmanStep Rstar w) (hzero : ∀ y : F, Rstar y < ⊤ → (Rstar y).toReal = 0)
    {τ : ℝ} (hτ : 0 < τ) {yBar : F} (hyBar : yBar ∈ {y : F | Rstar y < ⊤}) (g : F) :
    ∃ yStar ∈ {y : F | Rstar y < ⊤}, ∀ y ∈ {y : F | Rstar y < ⊤},
      (Rstar yStar).toReal + ⟪g, yStar⟫_ℝ + τ * bregmanDivergence w yStar yBar ≤
        (Rstar y).toReal + ⟪g, y⟫_ℝ + τ * bregmanDivergence w y yBar := by
  obtain ⟨yStar, hyStar, hmin⟩ := hstep yBar hyBar (τ⁻¹ • g)
  refine ⟨yStar, hyStar, fun y hy ↦ ?_⟩
  have hle := hmin y hy
  rw [hzero yStar hyStar, hzero y hy, zero_add, zero_add, inner_smul_left, RCLike.conj_to_real,
    inner_smul_left, RCLike.conj_to_real] at hle
  rw [hzero yStar hyStar, hzero y hy, zero_add, zero_add]
  have hmul := mul_le_mul_of_nonneg_left hle hτ.le
  have hne : τ ≠ 0 := hτ.ne'
  calc ⟪g, yStar⟫_ℝ + τ * bregmanDivergence w yStar yBar =
        τ * (τ⁻¹ * ⟪g, yStar⟫_ℝ + bregmanDivergence w yStar yBar) := by field_simp
    _ ≤ τ * (τ⁻¹ * ⟪g, y⟫_ℝ + bregmanDivergence w y yBar) := hmul
    _ = ⟪g, y⟫_ℝ + τ * bregmanDivergence w y yBar := by field_simp
/-- Exact solvability of the primal mirror subproblem (`Assumption 2.1`, primal part). -/
def HasExactPrimalMirrorStep (𝒳 : Set E) (w : E → ℝ) : Prop :=
  ∀ g : E, ∃ xStar ∈ 𝒳, ∀ x ∈ 𝒳, ⟪g, xStar⟫_ℝ + w xStar ≤ ⟪g, x⟫_ℝ + w x
/-- Defining formula of `HasExactPrimalMirrorStep`. -/
theorem hasExactPrimalMirrorStep_def (𝒳 : Set E) (w : E → ℝ) :
    HasExactPrimalMirrorStep 𝒳 w ↔
      ∀ g : E, ∃ xStar ∈ 𝒳, ∀ x ∈ 𝒳, ⟪g, xStar⟫_ℝ + w xStar ≤ ⟪g, x⟫_ℝ + w x := Iff.rfl
/-- `HasExactPrimalMirrorStep 𝒳 w` solves `min_{x ∈ 𝒳} ⟪g, x⟫_ℝ + c * w x` for `c > 0`. -/
theorem HasExactPrimalMirrorStep.exists_scaled {𝒳 : Set E} {w : E → ℝ}
    (hw : HasExactPrimalMirrorStep 𝒳 w) {c : ℝ} (hc : 0 < c) (g : E) :
    ∃ xStar ∈ 𝒳, ∀ x ∈ 𝒳, ⟪g, xStar⟫_ℝ + c * w xStar ≤ ⟪g, x⟫_ℝ + c * w x := by
  obtain ⟨xStar, hxStar, hmin⟩ := hw (c⁻¹ • g)
  refine ⟨xStar, hxStar, fun x hx ↦ ?_⟩
  have hle := mul_le_mul_of_nonneg_left (hmin x hx) hc.le
  rw [inner_smul_left, RCLike.conj_to_real, inner_smul_left, RCLike.conj_to_real] at hle
  have hne : c ≠ 0 := hc.ne'
  calc ⟪g, xStar⟫_ℝ + c * w xStar = c * (c⁻¹ * ⟪g, xStar⟫_ℝ + w xStar) := by field_simp
    _ ≤ c * (c⁻¹ * ⟪g, x⟫_ℝ + w x) := hle
    _ = ⟪g, x⟫_ℝ + c * w x := by field_simp
/-- **Exact Bregman-mixture mirror step**: on a real Hilbert space, `HasExactPrimalMirrorStep 𝒳 w`
and `0 < ∑ i ∈ s, α i` solve `min_{x ∈ 𝒳} (⟪g, x⟫_ℝ + ∑ i ∈ s, α i * D_w(x, z i))`. -/
theorem HasExactPrimalMirrorStep.exists_bregman_sum [CompleteSpace E] {𝒳 : Set E} {w : E → ℝ}
    (hw : HasExactPrimalMirrorStep 𝒳 w) {ι : Type*} (s : Finset ι) (α : ι → ℝ) (z : ι → E)
    (hsum : 0 < ∑ i ∈ s, α i) (g : E) :
    ∃ xStar ∈ 𝒳, ∀ x ∈ 𝒳,
      ⟪g, xStar⟫_ℝ + ∑ i ∈ s, α i * bregmanDivergence w xStar (z i) ≤
        ⟪g, x⟫_ℝ + ∑ i ∈ s, α i * bregmanDivergence w x (z i) := by
  set c : ℝ := ∑ i ∈ s, α i
  set gTilt : E := g - ∑ i ∈ s, α i • gradient w (z i)
  set C₀ : ℝ := ∑ i ∈ s, α i * (⟪gradient w (z i), z i⟫_ℝ - w (z i))
  have hdecomp : ∀ x : E,
      ⟪g, x⟫_ℝ + ∑ i ∈ s, α i * bregmanDivergence w x (z i) = ⟪gTilt, x⟫_ℝ + c * w x + C₀ := by
    intro x
    have hterm : ∀ i ∈ s, α i * bregmanDivergence w x (z i) =
        α i * w x - ⟪α i • gradient w (z i), x⟫_ℝ +
          α i * (⟪gradient w (z i), z i⟫_ℝ - w (z i)) := fun i _ ↦ by
      rw [bregmanDivergence_def, ← toDual_gradient, InnerProductSpace.toDual_apply_apply,
        inner_sub_right, inner_smul_left, RCLike.conj_to_real]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← sum_inner]
    simp only [c, gTilt, C₀, inner_sub_left]; ring
  obtain ⟨xStar, hxStar, hmin⟩ := hw.exists_scaled hsum gTilt
  exact ⟨xStar, hxStar, fun x hx ↦ by rw [hdecomp xStar, hdecomp x]; linarith [hmin x hx]⟩
/-- Exact primal mirror step for `halfNormSq` on `Set.univ` (`xStar = -g`). -/
theorem hasExactPrimalMirrorStep_halfNormSq_univ :
    HasExactPrimalMirrorStep (Set.univ : Set E) halfNormSq := by
  intro g
  refine ⟨-g, Set.mem_univ _, fun x _ ↦ ?_⟩
  simp only [halfNormSq_def]
  have hsq : 0 ≤ (1 / 2 : ℝ) * ‖x + g‖ ^ 2 := by positivity
  have hexp : (1 / 2 : ℝ) * ‖x + g‖ ^ 2 =
      (⟪g, x⟫_ℝ + (1 / 2 : ℝ) * ‖x‖ ^ 2) - (⟪g, -g⟫_ℝ + (1 / 2 : ℝ) * ‖-g‖ ^ 2) := by
    rw [norm_add_sq_real, norm_neg, inner_neg_right, real_inner_self_eq_norm_sq,
      real_inner_comm x g]
    ring
  linarith
/-- Exact primal mirror step for `halfNormSq` on any nonempty compact set `𝒳`. -/
theorem hasExactPrimalMirrorStep_halfNormSq_of_isCompact {𝒳 : Set E} (hne : 𝒳.Nonempty)
    (hcpt : IsCompact 𝒳) : HasExactPrimalMirrorStep 𝒳 halfNormSq := by
  intro g
  have hcont : Continuous (fun x : E ↦ ⟪g, x⟫_ℝ + halfNormSq x) := by
    simp only [halfNormSq_def]; fun_prop
  obtain ⟨xStar, hxStar, hmin⟩ := hcpt.exists_isMinOn hne hcont.continuousOn
  exact ⟨xStar, hxStar, fun x hx ↦ hmin hx⟩
end ExactProximalSteps

/-! ### 4. Proper convex LSC penalties, block conjugates, and duality gap -/

section ProperConvexLsc
/-- Effective domain `{y : F | f y < ⊤}` of an extended-real function `f : F → EReal`. -/
def erealEffDom {F : Type*} (f : F → EReal) : Set F := {y : F | f y < ⊤}
/-- Defining formula of `erealEffDom`. -/
theorem erealEffDom_def {F : Type*} (f : F → EReal) : erealEffDom f = {y : F | f y < ⊤} := rfl
@[simp, grind =]
theorem mem_erealEffDom_iff {F : Type*} {f : F → EReal} {y : F} :
    y ∈ erealEffDom f ↔ f y < ⊤ := Iff.rfl
/-- An extended-real function `f : F → EReal` is *proper* if `∃ y, f y < ⊤` and `∀ y, f y ≠ ⊥`. -/
def IsProperEReal {F : Type*} (f : F → EReal) : Prop :=
  (∃ y : F, f y < ⊤) ∧ ∀ y : F, f y ≠ ⊥
/-- Defining formula of `IsProperEReal`. -/
theorem isProperEReal_def {F : Type*} (f : F → EReal) :
    IsProperEReal f ↔ (∃ y : F, f y < ⊤) ∧ ∀ y : F, f y ≠ ⊥ := Iff.rfl
/-- `f : F → EReal` is *proper, convex, and lower semicontinuous*. -/
def IsProperConvexLsc {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (f : F → EReal) : Prop :=
  IsProperEReal f ∧ Convex ℝ {p : F × ℝ | f p.1 ≤ p.2} ∧ LowerSemicontinuous f
/-- Defining formula of `IsProperConvexLsc`. -/
theorem isProperConvexLsc_def {F : Type*} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    (f : F → EReal) :
    IsProperConvexLsc f ↔
      IsProperEReal f ∧ Convex ℝ {p : F × ℝ | f p.1 ≤ p.2} ∧ LowerSemicontinuous f := Iff.rfl
/-- Any proper convex lower-semicontinuous extended-real function is proper (`IsProperEReal`). -/
theorem IsProperConvexLsc.isProperEReal {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] {f : F → EReal} (hf : IsProperConvexLsc f) : IsProperEReal f := hf.1
/-- Convexity of `erealEffDom f` from epigraph convexity and `f ≠ ⊥`. -/
theorem convex_erealEffDom {F : Type*} [AddCommGroup F] [Module ℝ F] {f : F → EReal}
    (hepi : Convex ℝ {p : F × ℝ | f p.1 ≤ p.2}) (hbot : ∀ y : F, f y ≠ ⊥) :
    Convex ℝ (erealEffDom f) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab; rw [mem_erealEffDom_iff] at hy₁ hy₂ ⊢
  have hp₁ : (y₁, (f y₁).toReal) ∈ {p : F × ℝ | f p.1 ≤ p.2} := by
    simp [EReal.coe_toReal hy₁.ne (hbot y₁)]
  have hp₂ : (y₂, (f y₂).toReal) ∈ {p : F × ℝ | f p.1 ≤ p.2} := by
    simp [EReal.coe_toReal hy₂.ne (hbot y₂)]
  have hcomb := hepi hp₁ hp₂ ha hb hab
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hcomb
  exact lt_of_le_of_lt hcomb (EReal.coe_lt_top _)
/-- On a real Hilbert space, Fenchel conjugation preserves `IsProperConvexLsc`. -/
theorem IsProperConvexLsc.fenchelConjugate {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {R : F → EReal} (hR : IsProperConvexLsc R) :
    IsProperConvexLsc (TauCeti.fenchelConjugate (innerₗ F) R) := by
  obtain ⟨⟨⟨y₀, hy₀⟩, hbot⟩, hepi, hlsc⟩ := hR
  refine ⟨⟨?_, fun y ↦ TauCeti.fenchelConjugate_ne_bot (innerₗ F) hy₀.ne y⟩,
    TauCeti.convex_epigraph_fenchelConjugate (innerₗ F) R,
    TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ R⟩
  have hlt : (((R y₀).toReal - 1 : ℝ) : EReal) < R y₀ := by
    conv_rhs => rw [← EReal.coe_toReal hy₀.ne (hbot y₀)]
    exact EReal.coe_lt_coe_iff.2 (by linarith)
  obtain ⟨ℓ, c, hle, -⟩ := TauCeti.exists_affine_le_of_lt hepi hlsc hbot hlt
  refine ⟨(InnerProductSpace.toDual ℝ F).symm ℓ, lt_of_le_of_lt ?_ (EReal.coe_lt_top (-c))⟩
  refine TauCeti.fenchelConjugate_le (innerₗ F) fun x ↦ ?_
  rw [innerₗ_apply_apply, real_inner_comm, InnerProductSpace.toDual_symm_apply,
    EReal.coe_sub_le_comm, ← EReal.coe_sub, sub_neg_eq_add]
  exact hle x
end ProperConvexLsc

section ConcretePenalties
/-- Extended-real zero-indicator penalty `I_{0}(u) = 0` if `u = 0` and `⊤` otherwise. -/
def zeroIndicatorEReal {F : Type*} [Zero F] (u : F) : EReal := by
  classical exact if u = 0 then 0 else ⊤
/-- Defining formula of `zeroIndicatorEReal`. -/
theorem zeroIndicatorEReal_def {F : Type*} [Zero F] [DecidableEq F] (u : F) :
    zeroIndicatorEReal u = if u = 0 then 0 else ⊤ := by
  simp only [zeroIndicatorEReal]; split_ifs <;> rfl
@[simp, grind =]
theorem zeroIndicatorEReal_zero {F : Type*} [Zero F] : zeroIndicatorEReal (0 : F) = 0 := by
  simp [zeroIndicatorEReal]
theorem zeroIndicatorEReal_of_ne {F : Type*} [Zero F] {u : F} (hu : u ≠ 0) :
    zeroIndicatorEReal u = ⊤ := by simp [zeroIndicatorEReal, hu]
/-- On any T1 real topological vector space, `zeroIndicatorEReal` is proper, convex, and LSC. -/
theorem isProperConvexLsc_zeroIndicatorEReal {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [T1Space F] :
    IsProperConvexLsc (zeroIndicatorEReal : F → EReal) := by
  refine ⟨⟨⟨0, by simp⟩, fun u ↦ ?_⟩, ?_, fun x ↦ lowerSemicontinuousAt_iff.2 fun y hy ↦ ?_⟩
  · by_cases hu : u = 0
    · subst hu; rw [zeroIndicatorEReal_zero]; exact EReal.coe_ne_bot 0
    · rw [zeroIndicatorEReal_of_ne hu]; exact top_ne_bot
  · intro p₁ hp₁ p₂ hp₂ a b ha hb _; simp only [mem_ofPred_eq] at hp₁ hp₂ ⊢
    by_cases h1 : p₁.1 = 0
    · by_cases h2 : p₂.1 = 0
      · have h0 : a • p₁.1 + b • p₂.1 = 0 := by simp [h1, h2]
        rw [Prod.fst_add, Prod.smul_fst, Prod.smul_fst, h0, zeroIndicatorEReal_zero,
          Prod.snd_add, Prod.smul_snd, Prod.smul_snd, smul_eq_mul, smul_eq_mul]
        rw [h1, zeroIndicatorEReal_zero, EReal.coe_nonneg] at hp₁
        rw [h2, zeroIndicatorEReal_zero, EReal.coe_nonneg] at hp₂
        exact EReal.coe_nonneg.2 (by nlinarith)
      · rw [zeroIndicatorEReal_of_ne h2, top_le_iff] at hp₂; exact absurd hp₂ (EReal.coe_ne_top _)
    · rw [zeroIndicatorEReal_of_ne h1, top_le_iff] at hp₁; exact absurd hp₁ (EReal.coe_ne_top _)
  · by_cases hx : x = 0
    · subst hx; rw [zeroIndicatorEReal_zero] at hy
      exact Eventually.of_forall fun u ↦ lt_of_lt_of_le hy <| by
        by_cases hu : u = 0
        · subst hu; exact zeroIndicatorEReal_zero.symm.le
        · rw [zeroIndicatorEReal_of_ne hu]; exact le_top
    · rw [zeroIndicatorEReal_of_ne hx] at hy
      exact eventually_of_mem (isClosed_singleton.isOpen_compl.mem_nhds hx) fun u hu ↦ by
        simpa [zeroIndicatorEReal_of_ne hu] using hy

section InnerConcretePenalties
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
/-- The Fenchel conjugate of `zeroIndicatorEReal` is identically `0`. -/
@[simp, grind =]
theorem fenchelConjugate_zeroIndicatorEReal (y : F) :
    TauCeti.fenchelConjugate (innerₗ F) zeroIndicatorEReal y = 0 := by
  refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ F) fun u ↦ ?_) ?_
  · by_cases hu : u = 0
    · subst hu; simp
    · simp [zeroIndicatorEReal_of_ne hu]
  · simpa using TauCeti.sub_le_fenchelConjugate (innerₗ F) zeroIndicatorEReal 0 y
/-- Exact solvability of the dual Bregman step for `fenchelConjugate (innerₗ F) zeroIndicatorEReal`
with `halfNormSq`. -/
theorem hasExactDualBregmanStep_fenchelConjugate_zeroIndicatorEReal :
    HasExactDualBregmanStep (TauCeti.fenchelConjugate (innerₗ F) (zeroIndicatorEReal : F → EReal))
      halfNormSq := by
  intro yBar _ g; refine ⟨yBar - g, by simp, fun y _ ↦ ?_⟩
  simp only [fenchelConjugate_zeroIndicatorEReal, EReal.toReal_zero, zero_add,
    bregmanDivergence_halfNormSq]
  have hsq : 0 ≤ (1 / 2 : ℝ) * ‖(y - yBar) + g‖ ^ 2 := by positivity
  have hexp : (1 / 2 : ℝ) * ‖(y - yBar) + g‖ ^ 2 =
      (⟪g, y⟫_ℝ + (1 / 2 : ℝ) * ‖y - yBar‖ ^ 2) -
        (⟪g, yBar - g⟫_ℝ + (1 / 2 : ℝ) * ‖yBar - g - yBar‖ ^ 2) := by
    rw [show yBar - g - yBar = -g by abel, norm_neg, norm_add_sq_real,
      real_inner_comm g (y - yBar), inner_sub_right g y yBar, inner_sub_right g yBar g,
      real_inner_self_eq_norm_sq]; ring
  linarith
/-- Scaled dual-norm extended-real penalty `u ↦ (m * innerDualNorm p u : EReal)`. -/
def scaledDualNormEReal (p : Seminorm ℝ F) (m : ℝ) (u : F) : EReal :=
  ((m * innerDualNorm p u : ℝ) : EReal)
/-- Defining formula of `scaledDualNormEReal`. -/
theorem scaledDualNormEReal_def (p : Seminorm ℝ F) (m : ℝ) (u : F) :
    scaledDualNormEReal p m u = ((m * innerDualNorm p u : ℝ) : EReal) := rfl
@[simp, grind =]
theorem scaledDualNormEReal_apply (p : Seminorm ℝ F) (m : ℝ) (u : F) :
    scaledDualNormEReal p m u = ((m * innerDualNorm p u : ℝ) : EReal) := rfl

section FiniteDimScaledDualNorm
variable [FiniteDimensional ℝ F]
/-- `scaledDualNormEReal p m` (`0 ≤ m`) is proper, convex, and lower semicontinuous. -/
theorem isProperConvexLsc_scaledDualNormEReal {p : Seminorm ℝ F} (hp : IsDefiniteSeminorm p)
    {m : ℝ} (hm : 0 ≤ m) : IsProperConvexLsc (scaledDualNormEReal p m) := by
  let q : Seminorm ℝ F := Real.toNNReal m • innerDualSeminorm p hp
  have hq_eq : scaledDualNormEReal p m = fun u ↦ (q u : EReal) := by
    ext u
    simp only [scaledDualNormEReal_apply, q, smul_apply, innerDualSeminorm_apply,
      NNReal.smul_def, Real.coe_toNNReal m hm, smul_eq_mul]
  rw [hq_eq]
  exact ⟨⟨⟨0, by simp⟩, fun _ ↦ EReal.coe_ne_bot _⟩, convex_epigraph_seminorm q,
    (continuous_coe_real_ereal.comp
      (continuous_seminorm_of_finiteDimensional q)).lowerSemicontinuous⟩
/-- The Fenchel conjugate of `scaledDualNormEReal p m` (`0 ≤ m`) is `I_{\{p y ≤ m\}}`. -/
theorem fenchelConjugate_scaledDualNormEReal {p : Seminorm ℝ F} (hp : IsDefiniteSeminorm p)
    {m : ℝ} (hm : 0 ≤ m) (y : F) :
    TauCeti.fenchelConjugate (innerₗ F) (scaledDualNormEReal p m) y =
      if p y ≤ m then 0 else ⊤ := by
  split_ifs with hle
  · refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ F) fun u ↦ ?_) ?_
    · rw [innerₗ_apply_apply, scaledDualNormEReal_apply, ← EReal.coe_sub]
      have hu := inner_le_mul_innerDualNorm hp y u; rw [real_inner_comm] at hu
      exact EReal.coe_le_coe_iff.2 (by nlinarith [innerDualNorm_nonneg hp u])
    · simpa using TauCeti.sub_le_fenchelConjugate (innerₗ F) (scaledDualNormEReal p m) 0 y
  · push Not at hle
    obtain ⟨u, hu_ball, hu_eq⟩ := exists_mem_unitBall_inner_eq_innerDualNorm
      (isDefiniteSeminorm_innerDualSeminorm hp) y
    rw [innerDualNorm_innerDualSeminorm] at hu_eq; rw [innerDualSeminorm_apply] at hu_ball
    have hdiff : 0 < ⟪u, y⟫_ℝ - m * innerDualNorm p u := by nlinarith
    refine top_le_iff.1 (EReal.ge_of_forall_gt_iff_ge.1 fun r _ ↦ ?_)
    set t : ℝ := max 0 (r / (⟪u, y⟫_ℝ - m * innerDualNorm p u))
    have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ F) (scaledDualNormEReal p m) (t • u) y
    rw [innerₗ_apply_apply, scaledDualNormEReal_apply, inner_smul_left, RCLike.conj_to_real,
      innerDualNorm_smul hp, abs_of_nonneg (le_max_left _ _), ← EReal.coe_sub] at hsub
    have hmul : r ≤ t * (⟪u, y⟫_ℝ - m * innerDualNorm p u) :=
      (div_le_iff₀ hdiff).1 (le_max_right _ _)
    exact le_trans (EReal.coe_le_coe_iff.2 (by linarith)) hsub
/-- Effective domain `{y | p y ≤ m}` of `fenchelConjugate (innerₗ F) (scaledDualNormEReal p m)`. -/
@[simp, grind =]
theorem erealEffDom_fenchelConjugate_scaledDualNormEReal {p : Seminorm ℝ F}
    (hp : IsDefiniteSeminorm p) {m : ℝ} (hm : 0 ≤ m) :
    erealEffDom (TauCeti.fenchelConjugate (innerₗ F) (scaledDualNormEReal p m)) =
      {y : F | p y ≤ m} := by
  ext y; rw [mem_erealEffDom_iff, fenchelConjugate_scaledDualNormEReal hp hm]
  split_ifs with hy <;> simp [hy]
/-- Exact solvability of the dual Bregman step for
`fenchelConjugate (innerₗ F) (scaledDualNormEReal p m)` (`0 ≤ m`) with `halfNormSq`. -/
theorem hasExactDualBregmanStep_fenchelConjugate_scaledDualNormEReal {p : Seminorm ℝ F}
    (hp : IsDefiniteSeminorm p) {m : ℝ} (hm : 0 ≤ m) :
    HasExactDualBregmanStep
      (TauCeti.fenchelConjugate (innerₗ F) (scaledDualNormEReal p m)) halfNormSq := by
  intro yBar _ g
  have hdom : {y : F | TauCeti.fenchelConjugate (innerₗ F) (scaledDualNormEReal p m) y < ⊤} =
      {y : F | p y ≤ m} := erealEffDom_fenchelConjugate_scaledDualNormEReal hp hm
  rw [hdom]
  let φ : F → ℝ := fun y ↦ ⟪g, y⟫_ℝ + bregmanDivergence halfNormSq y yBar
  have hcont : Continuous φ := by simp only [φ, bregmanDivergence_halfNormSq]; fun_prop
  obtain ⟨yStar, hyStar, hmin⟩ := (isCompact_closedBall_of_isDefiniteSeminorm hp m).exists_isMinOn
    ⟨0, by simp [hm]⟩ hcont.continuousOn
  refine ⟨yStar, hyStar, fun y hy ↦ ?_⟩
  have hyStar' : p yStar ≤ m := hyStar
  have hy' : p y ≤ m := hy
  simp only [fenchelConjugate_scaledDualNormEReal hp hm, hyStar', hy', ite_true, EReal.toReal_zero,
    zero_add]
  exact hmin hy
end FiniteDimScaledDualNorm
end InnerConcretePenalties
end ConcretePenalties

section BlockFormulations
variable {S : Type*} [Fintype S] {Y : S → Type*}
/-- Separable extended-real block sum `R(y) = ∑ s, R s (y s)` on `PiLp 2 Y`. -/
def blockSumEReal (R : ∀ s, Y s → EReal) (y : PiLp 2 Y) : EReal := ∑ s, R s (y s)
/-- Defining formula of `blockSumEReal`. -/
theorem blockSumEReal_def (R : ∀ s, Y s → EReal) (y : PiLp 2 Y) :
    blockSumEReal R y = ∑ s, R s (y s) := rfl
@[simp, grind =]
theorem blockSumEReal_apply (R : ∀ s, Y s → EReal) (y : PiLp 2 Y) :
    blockSumEReal R y = ∑ s, R s (y s) := rfl

private lemma ereal_sum_ne_bot {ι : Type*} (t : Finset ι) {a : ι → EReal}
    (ha : ∀ i ∈ t, a i ≠ ⊥) : ∑ i ∈ t, a i ≠ ⊥ := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert j s hjs ih =>
    rw [Finset.sum_insert hjs, ne_eq, EReal.add_eq_bot_iff, not_or]
    exact ⟨ha j (Finset.mem_insert_self j s), ih fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)⟩

private lemma ereal_sum_eq_top_iff {ι : Type*} (t : Finset ι) {a : ι → EReal}
    (ha : ∀ i ∈ t, a i ≠ ⊥) : (∑ i ∈ t, a i = ⊤) ↔ ∃ i ∈ t, a i = ⊤ := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert j s hjs ih =>
    have hj : a j ≠ ⊥ := ha j (Finset.mem_insert_self j s)
    have hs_bot : ∑ i ∈ s, a i ≠ ⊥ :=
      ereal_sum_ne_bot s fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have htop_or : (a j + ∑ i ∈ s, a i = ⊤) ↔ a j = ⊤ ∨ ∑ i ∈ s, a i = ⊤ := by
      set b := ∑ i ∈ s, a i; induction h1 : a j <;> induction h2 : b <;> simp_all [← EReal.coe_add]
    rw [Finset.sum_insert hjs, htop_or, ih fun i hi ↦ ha i (Finset.mem_insert_of_mem hi),
      Finset.exists_mem_insert]

private lemma ereal_sum_eq_coe_sum_toReal {ι : Type*} (t : Finset ι) {a : ι → EReal}
    (hbot : ∀ i ∈ t, a i ≠ ⊥) (htop : ∀ i ∈ t, a i ≠ ⊤) :
    ∑ i ∈ t, a i = ((∑ i ∈ t, (a i).toReal : ℝ) : EReal) := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert j s hjs ih =>
    rw [Finset.sum_insert hjs, Finset.sum_insert hjs, EReal.coe_add,
      ← ih (fun i hi ↦ hbot i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ htop i (Finset.mem_insert_of_mem hi)),
      EReal.coe_toReal (htop j (Finset.mem_insert_self j s)) (hbot j (Finset.mem_insert_self j s))]

private lemma ereal_sum_coe_sub {ι : Type*} (t : Finset ι) (r : ι → ℝ) {a : ι → EReal}
    (ha : ∀ i ∈ t, a i ≠ ⊥) :
    ((∑ i ∈ t, r i : ℝ) : EReal) - ∑ i ∈ t, a i = ∑ i ∈ t, ((r i : EReal) - a i) := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert j s hjs ih =>
    have hj : a j ≠ ⊥ := ha j (Finset.mem_insert_self j s)
    have hs_bot : ∑ i ∈ s, a i ≠ ⊥ :=
      ereal_sum_ne_bot s fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hjs, Finset.sum_insert hjs, Finset.sum_insert hjs,
      ← ih fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)]
    set b := ∑ i ∈ s, a i
    induction h1 : a j with
    | bot => exact absurd h1 hj
    | coe x =>
      induction h2 : b with
      | bot => exact absurd h2 hs_bot
      | coe y =>
        simp only [← EReal.coe_add, ← EReal.coe_sub]; exact EReal.coe_eq_coe_iff.2 (by ring)
      | top => simp [← EReal.coe_sub]
    | top => rw [EReal.top_add_of_ne_bot hs_bot, EReal.sub_top, EReal.sub_top, EReal.bot_add]

private lemma ereal_coe_add_iSup {α : Sort*} (r : ℝ) (f : α → EReal) :
    (r : EReal) + (⨆ i, f i) = ⨆ i, ((r : EReal) + f i) := by
  let hiso : EReal ≃o EReal :=
    { toFun := fun z ↦ (r : EReal) + z
      invFun := fun z ↦ z - (r : EReal)
      left_inv := fun z ↦ by dsimp only; rw [add_comm, EReal.add_sub_cancel_right]
      right_inv := fun z ↦ by dsimp only; rw [add_comm, EReal.sub_add_cancel]
      map_rel_iff' := fun {a b} ↦ by
        change (r : EReal) + a ≤ (r : EReal) + b ↔ a ≤ b
        refine ⟨fun h ↦ ?_, fun h ↦ add_le_add_right h (r : EReal)⟩
        have h' := EReal.sub_le_sub h (le_rfl : (r : EReal) ≤ r)
        rwa [add_comm (r : EReal) a, EReal.add_sub_cancel_right,
          add_comm (r : EReal) b, EReal.add_sub_cancel_right] at h' }
  exact hiso.map_iSup f

private lemma ereal_add_iSup_right {β : Type*} {a : EReal} (ha : a ≠ ⊥) {g : β → EReal}
    (hg : ∃ b₀, g b₀ ≠ ⊥) : a + (⨆ b, g b) = ⨆ b, (a + g b) := by
  obtain ⟨b₀, hb₀⟩ := hg
  have hB_bot : (⨆ b, g b) ≠ ⊥ := fun h ↦ hb₀ (le_bot_iff.1 ((le_iSup g b₀).trans h.le))
  induction a with
  | bot => exact absurd rfl ha
  | coe r => exact ereal_coe_add_iSup r g
  | top =>
    rw [EReal.top_add_of_ne_bot hB_bot]
    exact le_antisymm ((EReal.top_add_of_ne_bot hb₀).symm.le.trans
      (le_iSup (fun b ↦ (⊤ : EReal) + g b) b₀)) le_top

private lemma ereal_add_iSup_of_ne_bot {α β : Type*} {f : α → EReal} {g : β → EReal}
    (hf : ∃ a₀, f a₀ ≠ ⊥) (hg : ∃ b₀, g b₀ ≠ ⊥) :
    (⨆ a, f a) + (⨆ b, g b) = ⨆ (a : α) (b : β), (f a + g b) := by
  obtain ⟨a₀, ha₀⟩ := hf; obtain ⟨b₀, hb₀⟩ := hg
  have hB_bot : (⨆ b, g b) ≠ ⊥ := fun h ↦ hb₀ (le_bot_iff.1 ((le_iSup g b₀).trans h.le))
  have hA : (⨆ a, f a) = ⨆ (a : {a : α // f a ≠ ⊥}), f a.1 :=
    le_antisymm (iSup_le fun a ↦ by
      by_cases ha : f a = ⊥
      · rw [ha]; exact bot_le
      · exact le_iSup (fun u : {a : α // f a ≠ ⊥} ↦ f u.1) ⟨a, ha⟩)
      (iSup_le fun a ↦ le_iSup f a.1)
  refine le_antisymm ?_ (iSup_le fun a ↦ iSup_le fun b ↦ add_le_add (le_iSup f a) (le_iSup g b))
  rw [hA, add_comm, ereal_add_iSup_right hB_bot ⟨⟨a₀, ha₀⟩, ha₀⟩]
  refine iSup_le fun a ↦ ?_
  rw [add_comm, ereal_add_iSup_right a.2 ⟨b₀, hb₀⟩]
  exact iSup_le fun b ↦ le_iSup₂ (f := fun u v ↦ f u + g v) a.1 b

private lemma iSup_piLp_sum_eq_sum_iSup (φ : ∀ s, Y s → EReal)
    (hne : ∀ s, ∃ u₀ : Y s, φ s u₀ ≠ ⊥) :
    (⨆ y : PiLp 2 Y, ∑ s, φ s (y s)) = ∑ s, ⨆ y_s : Y s, φ s y_s := by
  classical
  choose u₀ hu₀ using hne
  refine le_antisymm (iSup_le fun y ↦ Finset.sum_le_sum fun s _ ↦ le_iSup (φ s) (y s)) ?_
  suffices hfin : ∀ t : Finset S,
      (∑ s ∈ t, ⨆ y_s : Y s, φ s y_s) ≤ ⨆ y : PiLp 2 Y, ∑ s ∈ t, φ s (y s) from hfin Finset.univ
  intro t
  induction t using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact le_iSup (fun _ : PiLp 2 Y ↦ (0 : EReal)) ((WithLp.equiv 2 (∀ i, Y i)).symm u₀)
  | insert j s hjs ih =>
    rw [Finset.sum_insert hjs]
    refine le_trans (add_le_add_right ih (⨆ y_s : Y j, φ j y_s)) ?_
    let yBase : PiLp 2 Y := (WithLp.equiv 2 (∀ i, Y i)).symm u₀
    have hyBase : (fun y : PiLp 2 Y ↦ ∑ i ∈ s, φ i (y i)) yBase ≠ ⊥ :=
      ereal_sum_ne_bot s fun i _ ↦ hu₀ i
    rw [ereal_add_iSup_of_ne_bot ⟨u₀ j, hu₀ j⟩ ⟨yBase, hyBase⟩]
    refine iSup_le fun uj ↦ iSup_le fun yRest ↦ ?_
    let yComb : PiLp 2 Y := (WithLp.equiv 2 (∀ i, Y i)).symm (Function.update yRest j uj)
    refine le_trans ?_ (le_iSup (fun y : PiLp 2 Y ↦ ∑ i ∈ insert j s, φ i (y i)) yComb)
    rw [Finset.sum_insert hjs]
    have hj_eq : yComb j = uj := by simp [yComb]
    have hs_eq : ∑ i ∈ s, φ i (yComb i) = ∑ i ∈ s, φ i (yRest i) :=
      Finset.sum_congr rfl fun i hi ↦ by
        simp [yComb, Function.update_of_ne (fun h : i = j ↦ hjs (h ▸ hi))]
    rw [hj_eq, hs_eq]

section BlockInnerProduct
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [∀ s, NormedAddCommGroup (Y s)] [∀ s, InnerProductSpace ℝ (Y s)]
/-- Stacked block-diagonal continuous linear operator `K : E →L[ℝ] PiLp 2 Y`. -/
def blockDiagOp (K : ∀ s, E →L[ℝ] Y s) : E →L[ℝ] PiLp 2 Y :=
  (PiLp.continuousLinearEquiv 2 ℝ Y).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi K)
omit [Fintype S] in
@[simp, grind =]
theorem blockDiagOp_apply (K : ∀ s, E →L[ℝ] Y s) (x : E) (s : S) :
    blockDiagOp K x s = K s x := rfl
/-- Inner product decomposition `⟪blockDiagOp K x, y⟫_ℝ = ∑ s, ⟪K s x, y s⟫_ℝ`. -/
theorem inner_blockDiagOp (K : ∀ s, E →L[ℝ] Y s) (x : E) (y : PiLp 2 Y) :
    ⟪blockDiagOp K x, y⟫_ℝ = ∑ s, ⟪K s x, y s⟫_ℝ := by rw [PiLp.inner_apply]; rfl
/-- Adjoint of `blockDiagOp K`: `(blockDiagOp K).adjoint y = ∑ s, (K s).adjoint (y s)`. -/
@[simp, grind =]
theorem blockDiagOp_adjoint_apply [CompleteSpace E] [∀ s, CompleteSpace (Y s)]
    (K : ∀ s, E →L[ℝ] Y s) (y : PiLp 2 Y) :
    (blockDiagOp K).adjoint y = ∑ s, (K s).adjoint (y s) := by
  refine ext_inner_left ℝ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, inner_blockDiagOp, inner_sum]
  exact Finset.sum_congr rfl fun s _ ↦ (ContinuousLinearMap.adjoint_inner_right (K s) x (y s)).symm
/-- **Separable Fenchel conjugate on `PiLp 2 Y`**: `(∑ s, R s)^*(y) = ∑ s, (R s)^*(y s)`. -/
theorem fenchelConjugate_blockSumEReal {R : ∀ s, Y s → EReal} (hR : ∀ s, IsProperEReal (R s))
    (y : PiLp 2 Y) :
    TauCeti.fenchelConjugate (innerₗ (PiLp 2 Y)) (blockSumEReal R) y =
      ∑ s, TauCeti.fenchelConjugate (innerₗ (Y s)) (R s) (y s) := by
  rw [TauCeti.fenchelConjugate_apply]
  have hterm : ∀ u : PiLp 2 Y,
      (innerₗ (PiLp 2 Y) u y : EReal) - blockSumEReal R u =
        ∑ s, ((innerₗ (Y s) (u s) (y s) : EReal) - R s (u s)) := fun u ↦ by
    rw [innerₗ_apply_apply, PiLp.inner_apply, blockSumEReal_apply,
      ereal_sum_coe_sub Finset.univ (fun s ↦ ⟪u s, y s⟫_ℝ) fun s _ ↦ (hR s).2 (u s)]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [innerₗ_apply_apply]
  simp_rw [hterm, TauCeti.fenchelConjugate_apply]
  refine iSup_piLp_sum_eq_sum_iSup (fun s u_s ↦ (innerₗ (Y s) u_s (y s) : EReal) - R s u_s)
    fun s ↦ ?_
  obtain ⟨u₀, hu₀⟩ := (hR s).1
  refine ⟨u₀, ?_⟩
  rw [← EReal.coe_toReal hu₀.ne ((hR s).2 u₀), ← EReal.coe_sub]; exact EReal.coe_ne_bot _
/-- Effective domain `dom((∑ s, R s)^*) = {y | ∀ s, y s ∈ dom((R s)^*)}` for proper `R s`. -/
theorem erealEffDom_fenchelConjugate_blockSumEReal {R : ∀ s, Y s → EReal}
    (hR : ∀ s, IsProperEReal (R s)) :
    erealEffDom (TauCeti.fenchelConjugate (innerₗ (PiLp 2 Y)) (blockSumEReal R)) =
      {y : PiLp 2 Y | ∀ s, y s ∈ erealEffDom (TauCeti.fenchelConjugate (innerₗ (Y s)) (R s))} := by
  ext y
  have hne_bot : ∀ s ∈ (Finset.univ : Finset S),
      TauCeti.fenchelConjugate (innerₗ (Y s)) (R s) (y s) ≠ ⊥ := fun s _ ↦ by
    obtain ⟨u₀, hu₀⟩ := (hR s).1
    exact TauCeti.fenchelConjugate_ne_bot (innerₗ (Y s)) hu₀.ne (y s)
  rw [mem_erealEffDom_iff, fenchelConjugate_blockSumEReal hR, lt_top_iff_ne_top, ne_eq,
    ereal_sum_eq_top_iff Finset.univ hne_bot]
  simp [mem_erealEffDom_iff, lt_top_iff_ne_top]
/-- Block-decomposable saddle-point objective (`\eqref{eq:objective_pd_block}`). -/
def blockSaddleObj (F : E → ℝ) (K : ∀ s, E →L[ℝ] Y s) (R : ∀ s, Y s → EReal) (x : E)
    (y : PiLp 2 Y) : EReal :=
  (F x : EReal) + ∑ s, (((⟪K s x, y s⟫_ℝ : ℝ) : EReal) -
    TauCeti.fenchelConjugate (innerₗ (Y s)) (R s) (y s))
/-- Defining formula of `blockSaddleObj`. -/
theorem blockSaddleObj_def (F : E → ℝ) (K : ∀ s, E →L[ℝ] Y s) (R : ∀ s, Y s → EReal) (x : E)
    (y : PiLp 2 Y) :
    blockSaddleObj F K R x y =
      (F x : EReal) + ∑ s, (((⟪K s x, y s⟫_ℝ : ℝ) : EReal) -
        TauCeti.fenchelConjugate (innerₗ (Y s)) (R s) (y s)) := rfl
/-- Compact saddle-point objective (`\eqref{eq:compact}`). -/
def compactSaddleObj (F : E → ℝ) (K : ∀ s, E →L[ℝ] Y s) (R : ∀ s, Y s → EReal) (x : E)
    (y : PiLp 2 Y) : EReal :=
  ((F x + ⟪blockDiagOp K x, y⟫_ℝ : ℝ) : EReal) -
    TauCeti.fenchelConjugate (innerₗ (PiLp 2 Y)) (blockSumEReal R) y
/-- Defining formula of `compactSaddleObj`. -/
theorem compactSaddleObj_def (F : E → ℝ) (K : ∀ s, E →L[ℝ] Y s) (R : ∀ s, Y s → EReal) (x : E)
    (y : PiLp 2 Y) :
    compactSaddleObj F K R x y =
      ((F x + ⟪blockDiagOp K x, y⟫_ℝ : ℝ) : EReal) -
        TauCeti.fenchelConjugate (innerₗ (PiLp 2 Y)) (blockSumEReal R) y := rfl
/-- Equivalence of `blockSaddleObj` and `compactSaddleObj` when every `R s` is proper. -/
theorem blockSaddleObj_eq_compactSaddleObj (F : E → ℝ) (K : ∀ s, E →L[ℝ] Y s)
    {R : ∀ s, Y s → EReal} (hR : ∀ s, IsProperEReal (R s)) (x : E) (y : PiLp 2 Y) :
    blockSaddleObj F K R x y = compactSaddleObj F K R x y := by
  have hne_bot : ∀ s ∈ (Finset.univ : Finset S),
      TauCeti.fenchelConjugate (innerₗ (Y s)) (R s) (y s) ≠ ⊥ := fun s _ ↦ by
    obtain ⟨u₀, hu₀⟩ := (hR s).1
    exact TauCeti.fenchelConjugate_ne_bot (innerₗ (Y s)) hu₀.ne (y s)
  rw [blockSaddleObj_def, compactSaddleObj_def, fenchelConjugate_blockSumEReal hR,
    inner_blockDiagOp, ← ereal_sum_coe_sub Finset.univ (fun s ↦ ⟪K s x, y s⟫_ℝ) hne_bot]
  set z := ∑ s, TauCeti.fenchelConjugate (innerₗ (Y s)) (R s) (y s)
  induction z with
  | bot => simp
  | coe r => simp only [← EReal.coe_sub, ← EReal.coe_add]; exact EReal.coe_eq_coe_iff.2 (by ring)
  | top => simp
/-- Fenchel–Moreau variational representation `R_s u = ⨆ y_s, (⟪u, y_s⟫_ℝ - R_s^*(y_s))`. -/
theorem fenchelMoreau_eval_apply {F_s : Type*} [NormedAddCommGroup F_s]
    [InnerProductSpace ℝ F_s] [CompleteSpace F_s] {R_s : F_s → EReal}
    (hR_s : IsProperConvexLsc R_s) (u : F_s) :
    R_s u = ⨆ y_s : F_s, (((⟪u, y_s⟫_ℝ : ℝ) : EReal) -
      TauCeti.fenchelConjugate (innerₗ F_s) R_s y_s) := by
  have hbiconj := congr_fun (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
    hR_s.2.1 hR_s.2.2 hR_s.1.2) u
  rw [← hbiconj, TauCeti.fenchelConjugate_apply]
  exact iSup_congr fun y_s ↦ by rw [innerₗ_apply_apply, real_inner_comm]
/-- **Equivalence with the primal-only formulation (`\eqref{eq:objective_pd_block-primal}`)**. -/
theorem iSup_blockSaddleObj_eq_primal [∀ s, CompleteSpace (Y s)] (F : E → ℝ)
    (K : ∀ s, E →L[ℝ] Y s) {R : ∀ s, Y s → EReal} (hR : ∀ s, IsProperConvexLsc (R s)) (x : E) :
    (⨆ y : PiLp 2 Y, blockSaddleObj F K R x y) = (F x : EReal) + ∑ s, R s (K s x) := by
  let φ : ∀ s, Y s → EReal := fun s y_s ↦
    ((⟪K s x, y_s⟫_ℝ : ℝ) : EReal) - TauCeti.fenchelConjugate (innerₗ (Y s)) (R s) y_s
  have hne : ∀ s, ∃ y₀ : Y s, φ s y₀ ≠ ⊥ := fun s ↦ by
    obtain ⟨⟨y₀, hy₀⟩, hbot⟩ := (hR s).fenchelConjugate.1
    refine ⟨y₀, ?_⟩; dsimp only [φ]
    rw [← EReal.coe_toReal hy₀.ne (hbot y₀), ← EReal.coe_sub]; exact EReal.coe_ne_bot _
  calc (⨆ y : PiLp 2 Y, blockSaddleObj F K R x y) =
        (F x : EReal) + ⨆ y : PiLp 2 Y, ∑ s, φ s (y s) :=
      (ereal_coe_add_iSup (F x) fun y : PiLp 2 Y ↦ ∑ s, φ s (y s)).symm
    _ = (F x : EReal) + ∑ s, ⨆ y_s : Y s, φ s y_s := by rw [iSup_piLp_sum_eq_sum_iSup φ hne]
    _ = (F x : EReal) + ∑ s, R s (K s x) :=
      congrArg ((F x : EReal) + ·) <|
        Finset.sum_congr rfl fun s _ ↦ (fenchelMoreau_eval_apply (hR s) (K s x)).symm
end BlockInnerProduct
end BlockFormulations

section DualityGap
variable {S : Type*} [Fintype S] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Y : S → Type*} [∀ s, NormedAddCommGroup (Y s)] [∀ s, InnerProductSpace ℝ (Y s)]
/-- Extended-real saddle-point duality gap `G(z; z')` (`\eqref{eq:def_gap}`). -/
def erealDualityGap (F : E → ℝ) (K : ∀ s, E →L[ℝ] Y s) (Rstar : ∀ s, Y s → EReal)
    (z z' : E × PiLp 2 Y) : EReal :=
  (((⟪blockDiagOp K z.1, z'.2⟫_ℝ + F z.1 : ℝ) : EReal) - ∑ s, Rstar s (z'.2 s)) -
    (((⟪blockDiagOp K z'.1, z.2⟫_ℝ + F z'.1 : ℝ) : EReal) - ∑ s, Rstar s (z.2 s))
/-- Defining formula of `erealDualityGap`. -/
theorem erealDualityGap_def (F : E → ℝ) (K : ∀ s, E →L[ℝ] Y s) (Rstar : ∀ s, Y s → EReal)
    (z z' : E × PiLp 2 Y) :
    erealDualityGap F K Rstar z z' =
      (((⟪blockDiagOp K z.1, z'.2⟫_ℝ + F z.1 : ℝ) : EReal) - ∑ s, Rstar s (z'.2 s)) -
        (((⟪blockDiagOp K z'.1, z.2⟫_ℝ + F z'.1 : ℝ) : EReal) - ∑ s, Rstar s (z.2 s)) := rfl
/-- Real-valued saddle-point duality gap evaluated via `.toReal` on `erealEffDom (Rstar s)`. -/
def realDualityGap (F : E → ℝ) (K : ∀ s, E →L[ℝ] Y s) (Rstar : ∀ s, Y s → EReal)
    (z z' : E × PiLp 2 Y) : ℝ :=
  (⟪blockDiagOp K z.1, z'.2⟫_ℝ + F z.1 - ∑ s, (Rstar s (z'.2 s)).toReal) -
    (⟪blockDiagOp K z'.1, z.2⟫_ℝ + F z'.1 - ∑ s, (Rstar s (z.2 s)).toReal)
/-- Defining formula of `realDualityGap`. -/
theorem realDualityGap_def (F : E → ℝ) (K : ∀ s, E →L[ℝ] Y s) (Rstar : ∀ s, Y s → EReal)
    (z z' : E × PiLp 2 Y) :
    realDualityGap F K Rstar z z' =
      (⟪blockDiagOp K z.1, z'.2⟫_ℝ + F z.1 - ∑ s, (Rstar s (z'.2 s)).toReal) -
        (⟪blockDiagOp K z'.1, z.2⟫_ℝ + F z'.1 - ∑ s, (Rstar s (z.2 s)).toReal) := rfl
/-- `erealDualityGap` agrees with `realDualityGap` when both `z.2` and `z'.2` lie in `effDom`. -/
theorem erealDualityGap_eq_coe_realDualityGap (F : E → ℝ) (K : ∀ s, E →L[ℝ] Y s)
    (Rstar : ∀ s, Y s → EReal) {z z' : E × PiLp 2 Y}
    (hz_bot : ∀ s, Rstar s (z.2 s) ≠ ⊥) (hz_dom : ∀ s, z.2 s ∈ erealEffDom (Rstar s))
    (hz'_bot : ∀ s, Rstar s (z'.2 s) ≠ ⊥) (hz'_dom : ∀ s, z'.2 s ∈ erealEffDom (Rstar s)) :
    erealDualityGap F K Rstar z z' = (realDualityGap F K Rstar z z' : EReal) := by
  rw [erealDualityGap_def, realDualityGap_def,
    ereal_sum_eq_coe_sum_toReal Finset.univ (fun s _ ↦ hz_bot s) (fun s _ ↦ (hz_dom s).ne),
    ereal_sum_eq_coe_sum_toReal Finset.univ (fun s _ ↦ hz'_bot s) (fun s _ ↦ (hz'_dom s).ne)]
  simp only [← EReal.coe_sub]
/-- `erealDualityGap F K Rstar z z' = ⊥` when `z'.2` leaves `erealEffDom (Rstar s)`. -/
theorem erealDualityGap_eq_bot_of_not_mem_effDom (F : E → ℝ) (K : ∀ s, E →L[ℝ] Y s)
    (Rstar : ∀ s, Y s → EReal) {z z' : E × PiLp 2 Y}
    (hz_bot : ∀ s, Rstar s (z.2 s) ≠ ⊥) (hz_dom : ∀ s, z.2 s ∈ erealEffDom (Rstar s))
    (hz'_bot : ∀ s, Rstar s (z'.2 s) ≠ ⊥) (hz'_out : ∃ s, z'.2 s ∉ erealEffDom (Rstar s)) :
    erealDualityGap F K Rstar z z' = ⊥ := by
  obtain ⟨s₀, hs₀⟩ := hz'_out; rw [mem_erealEffDom_iff, lt_top_iff_ne_top, not_not] at hs₀
  have htop : ∑ s, Rstar s (z'.2 s) = ⊤ :=
    (ereal_sum_eq_top_iff Finset.univ fun s _ ↦ hz'_bot s).2 ⟨s₀, Finset.mem_univ s₀, hs₀⟩
  rw [erealDualityGap_def, htop,
    ereal_sum_eq_coe_sum_toReal Finset.univ (fun s _ ↦ hz_bot s) (fun s _ ↦ (hz_dom s).ne),
    ← EReal.coe_sub, EReal.sub_top, EReal.bot_sub]
/-- **Universal `EReal` gap upper bound from effective-domain `ℝ` gap bound** (`0 < c`). -/
theorem mul_erealDualityGap_le_coe_of_mem_effDom {F : E → ℝ} {K : ∀ s, E →L[ℝ] Y s}
    {Rstar : ∀ s, Y s → EReal} {z z' : E × PiLp 2 Y} {c B : ℝ} (hc : 0 < c)
    (hz_dom : ∀ s, z.2 s ∈ erealEffDom (Rstar s)) (hbot : ∀ s y, Rstar s y ≠ ⊥)
    (hbound : (∀ s, z'.2 s ∈ erealEffDom (Rstar s)) → c * realDualityGap F K Rstar z z' ≤ B) :
    (c : EReal) * erealDualityGap F K Rstar z z' ≤ (B : EReal) := by
  by_cases hdom : ∀ s, z'.2 s ∈ erealEffDom (Rstar s)
  · rw [erealDualityGap_eq_coe_realDualityGap F K Rstar (fun s ↦ hbot s _) hz_dom
      (fun s ↦ hbot s _) hdom, ← EReal.coe_mul, EReal.coe_le_coe_iff]
    exact hbound hdom
  · push Not at hdom
    rw [erealDualityGap_eq_bot_of_not_mem_effDom F K Rstar (fun s ↦ hbot s _) hz_dom
      (fun s ↦ hbot s _) hdom, EReal.coe_mul_bot_of_pos hc]; exact bot_le
/-- Worst-case saddle-point duality gap `G(z) = sup_{z' ∈ 𝒳 × PiLp 2 Y} G(z; z')`. -/
def supDualityGap (𝒳 : Set E) (F : E → ℝ) (K : ∀ s, E →L[ℝ] Y s) (Rstar : ∀ s, Y s → EReal)
    (z : E × PiLp 2 Y) : EReal :=
  sSup ((fun z' : E × PiLp 2 Y ↦ erealDualityGap F K Rstar z z') '' (𝒳 ×ˢ Set.univ))
/-- Defining formula of `supDualityGap`. -/
theorem supDualityGap_def (𝒳 : Set E) (F : E → ℝ) (K : ∀ s, E →L[ℝ] Y s)
    (Rstar : ∀ s, Y s → EReal) (z : E × PiLp 2 Y) :
    supDualityGap 𝒳 F K Rstar z =
      sSup ((fun z' : E × PiLp 2 Y ↦ erealDualityGap F K Rstar z z') '' (𝒳 ×ˢ Set.univ)) := rfl
/-- Upper bound characterization for `supDualityGap`. -/
theorem supDualityGap_le_iff {𝒳 : Set E} {F : E → ℝ} {K : ∀ s, E →L[ℝ] Y s}
    {Rstar : ∀ s, Y s → EReal} {z : E × PiLp 2 Y} {B : EReal} :
    supDualityGap 𝒳 F K Rstar z ≤ B ↔
      ∀ x' ∈ 𝒳, ∀ y' : PiLp 2 Y, erealDualityGap F K Rstar z (x', y') ≤ B := by
  rw [supDualityGap_def, sSup_image]
  simp only [mem_prod, mem_univ, and_true, iSup_le_iff, Prod.forall]
  exact ⟨fun h x' hx' y' ↦ h x' y' hx', fun h x' y' hx' ↦ h x' hx' y'⟩
/-- Pointwise bound `erealDualityGap F K Rstar z (x', y') ≤ supDualityGap 𝒳 F K Rstar z`. -/
theorem erealDualityGap_le_supDualityGap {𝒳 : Set E} {F : E → ℝ} {K : ∀ s, E →L[ℝ] Y s}
    {Rstar : ∀ s, Y s → EReal} {z : E × PiLp 2 Y} {x' : E} (hx' : x' ∈ 𝒳) (y' : PiLp 2 Y) :
    erealDualityGap F K Rstar z (x', y') ≤ supDualityGap 𝒳 F K Rstar z :=
  le_sSup ⟨(x', y'), ⟨hx', trivial⟩, rfl⟩
/-- Reduction of `supDualityGap` to the supremum of `realDualityGap` over effective domains. -/
theorem supDualityGap_eq_iSup_effDom (𝒳 : Set E) (F : E → ℝ) (K : ∀ s, E →L[ℝ] Y s)
    {Rstar : ∀ s, Y s → EReal} (hRstar : ∀ s, IsProperEReal (Rstar s)) {z : E × PiLp 2 Y}
    (hz_dom : ∀ s, z.2 s ∈ erealEffDom (Rstar s)) :
    supDualityGap 𝒳 F K Rstar z =
      ⨆ (x' : 𝒳) (y' : {y' : PiLp 2 Y // ∀ s, y' s ∈ erealEffDom (Rstar s)}),
        (realDualityGap F K Rstar z (x'.1, y'.1) : EReal) := by
  refine le_antisymm (supDualityGap_le_iff.2 fun x' hx' y' ↦ ?_)
    (iSup_le fun x' ↦ iSup_le fun y' ↦ ?_)
  · by_cases hy' : ∀ s, y' s ∈ erealEffDom (Rstar s)
    · rw [erealDualityGap_eq_coe_realDualityGap F K Rstar (fun s ↦ (hRstar s).2 _) hz_dom
        (fun s ↦ (hRstar s).2 _) hy']
      exact le_iSup₂ (f := fun (u : 𝒳)
          (v : {v : PiLp 2 Y // ∀ s, v s ∈ erealEffDom (Rstar s)}) ↦
          (realDualityGap F K Rstar z (u.1, v.1) : EReal)) ⟨x', hx'⟩ ⟨y', hy'⟩
    · push Not at hy'
      rw [erealDualityGap_eq_bot_of_not_mem_effDom F K Rstar (fun s ↦ (hRstar s).2 _) hz_dom
        (fun s ↦ (hRstar s).2 _) hy']; exact bot_le
  · rw [← erealDualityGap_eq_coe_realDualityGap F K Rstar (fun s ↦ (hRstar s).2 _) hz_dom
      (fun s ↦ (hRstar s).2 _) y'.2]
    exact erealDualityGap_le_supDualityGap x'.2 y'.1
/-- **Ergodic feasibility and Jensen inequality for `realDualityGap`** (`main_v2.tex` line 509). -/
theorem mul_realDualityGap_ergodic_le_sum {𝒳 : Set E} {F : E → ℝ} (hF : ConvexOn ℝ 𝒳 F)
    (K : ∀ s, E →L[ℝ] Y s) {Rstar : ∀ s, Y s → EReal}
    (hepi : ∀ s, Convex ℝ {p : Y s × ℝ | Rstar s p.1 ≤ p.2})
    (hbot : ∀ s y, Rstar s y ≠ ⊥) {N : ℕ} {θ : ℕ → ℝ}
    (hθ_nn : ∀ k ≤ N, 0 ≤ θ k) (hθ_pos : 0 < ∑ k ∈ Finset.range (N + 1), θ k)
    {xHat : ℕ → E} (hxHat : ∀ k ≤ N, xHat k ∈ 𝒳)
    {yBar : ℕ → PiLp 2 Y} (hyBar : ∀ k ≤ N, ∀ s, yBar k s ∈ erealEffDom (Rstar s)) :
    let Θ := ∑ k ∈ Finset.range (N + 1), θ k
    let xErg := Θ⁻¹ • ∑ k ∈ Finset.range (N + 1), θ k • xHat k
    let yErg := Θ⁻¹ • ∑ k ∈ Finset.range (N + 1), θ k • yBar k
    xErg ∈ 𝒳 ∧ (∀ s, yErg s ∈ erealEffDom (Rstar s)) ∧
      ∀ z' : E × PiLp 2 Y,
        Θ * realDualityGap F K Rstar (xErg, yErg) z' ≤
          ∑ k ∈ Finset.range (N + 1), θ k * realDualityGap F K Rstar (xHat k, yBar k) z' := by
  intro Θ xErg yErg; let w : ℕ → ℝ := fun k ↦ Θ⁻¹ * θ k
  have hw_nn : ∀ k ∈ Finset.range (N + 1), 0 ≤ w k := fun k hk ↦
    mul_nonneg (inv_nonneg.2 hθ_pos.le) (hθ_nn k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))
  have hw_sum : ∑ k ∈ Finset.range (N + 1), w k = 1 := by
    simp only [w, ← Finset.mul_sum]; exact inv_mul_cancel₀ hθ_pos.ne'
  have hxErg_eq : xErg = ∑ k ∈ Finset.range (N + 1), w k • xHat k := by
    simp only [xErg, w, Finset.smul_sum, mul_smul]
  have hyErg_eq : yErg = ∑ k ∈ Finset.range (N + 1), w k • yBar k := by
    simp only [yErg, w, Finset.smul_sum, mul_smul]
  have hyErg_apply : ∀ s, yErg s = ∑ k ∈ Finset.range (N + 1), w k • yBar k s := fun s ↦ by
    rw [hyErg_eq]; exact map_sum (PiLp.proj (𝕜 := ℝ) 2 Y s) (fun k ↦ w k • yBar k) _
  have hx_mem : xErg ∈ 𝒳 := hxErg_eq ▸ hF.1.sum_mem hw_nn hw_sum fun k hk ↦
    hxHat k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  have hF_jensen : F xErg ≤ ∑ k ∈ Finset.range (N + 1), w k * F (xHat k) := by
    rw [hxErg_eq]; simpa only [smul_eq_mul] using hF.map_sum_le hw_nn hw_sum fun k hk ↦
      hxHat k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
  have hR_epi : ∀ s, Rstar s (yErg s) ≤
      ((∑ k ∈ Finset.range (N + 1), w k * (Rstar s (yBar k s)).toReal : ℝ) : EReal) := fun s ↦ by
    have hmem : ∀ k ∈ Finset.range (N + 1),
        (yBar k s, (Rstar s (yBar k s)).toReal) ∈ {p : Y s × ℝ | Rstar s p.1 ≤ p.2} := fun k hk ↦ by
      have hdom := hyBar k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) s
      simp [EReal.coe_toReal hdom.ne (hbot s (yBar k s))]
    have hcomb := (hepi s).sum_mem hw_nn hw_sum hmem
    have hfst : (∑ k ∈ Finset.range (N + 1), w k • (yBar k s, (Rstar s (yBar k s)).toReal)).1 =
        yErg s := by rw [Prod.fst_sum, hyErg_apply s]; rfl
    have hsnd : (∑ k ∈ Finset.range (N + 1), w k • (yBar k s, (Rstar s (yBar k s)).toReal)).2 =
        ∑ k ∈ Finset.range (N + 1), w k * (Rstar s (yBar k s)).toReal := by rw [Prod.snd_sum]; rfl
    simpa only [mem_ofPred_eq, hfst, hsnd] using hcomb
  have hy_dom : ∀ s, yErg s ∈ erealEffDom (Rstar s) := fun s ↦
    lt_of_le_of_lt (hR_epi s) (EReal.coe_lt_top _)
  have hR_sum : ∑ s, (Rstar s (yErg s)).toReal ≤
      ∑ k ∈ Finset.range (N + 1), w k * ∑ s, (Rstar s (yBar k s)).toReal := by
    calc ∑ s, (Rstar s (yErg s)).toReal ≤
          ∑ s, ∑ k ∈ Finset.range (N + 1), w k * (Rstar s (yBar k s)).toReal :=
        Finset.sum_le_sum fun s _ ↦ by
          simpa using EReal.toReal_le_toReal (hR_epi s) (hbot s _) (EReal.coe_ne_top _)
      _ = ∑ k ∈ Finset.range (N + 1), ∑ s, w k * (Rstar s (yBar k s)).toReal := Finset.sum_comm
      _ = ∑ k ∈ Finset.range (N + 1), w k * ∑ s, (Rstar s (yBar k s)).toReal :=
        Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum Finset.univ _ (w k)).symm
  refine ⟨hx_mem, hy_dom, fun z' ↦ ?_⟩
  have hKx : ⟪blockDiagOp K xErg, z'.2⟫_ℝ =
      ∑ k ∈ Finset.range (N + 1), w k * ⟪blockDiagOp K (xHat k), z'.2⟫_ℝ := by
    rw [hxErg_eq, map_sum, sum_inner]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, inner_smul_left, RCLike.conj_to_real]
  have hKy : ⟪blockDiagOp K z'.1, yErg⟫_ℝ =
      ∑ k ∈ Finset.range (N + 1), w k * ⟪blockDiagOp K z'.1, yBar k⟫_ℝ := by
    rw [hyErg_eq, inner_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [inner_smul_right]
  have hw_gap : realDualityGap F K Rstar (xErg, yErg) z' ≤
      ∑ k ∈ Finset.range (N + 1), w k * realDualityGap F K Rstar (xHat k, yBar k) z' := by
    simp_rw [realDualityGap_def, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, hw_sum, one_mul, hKx, hKy]
    linarith
  calc Θ * realDualityGap F K Rstar (xErg, yErg) z' ≤
        Θ * ∑ k ∈ Finset.range (N + 1), w k * realDualityGap F K Rstar (xHat k, yBar k) z' :=
      mul_le_mul_of_nonneg_left hw_gap hθ_pos.le
    _ = ∑ k ∈ Finset.range (N + 1), θ k * realDualityGap F K Rstar (xHat k, yBar k) z' := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        simp only [w]; rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hθ_pos.ne', one_mul]
/-- Extended-real ergodic gap corollary over all `z' : E × PiLp 2 Y`. -/
theorem mul_erealDualityGap_ergodic_le_coe_of_sum_le {𝒳 : Set E} {F : E → ℝ}
    (hF : ConvexOn ℝ 𝒳 F) (K : ∀ s, E →L[ℝ] Y s) {Rstar : ∀ s, Y s → EReal}
    (hepi : ∀ s, Convex ℝ {p : Y s × ℝ | Rstar s p.1 ≤ p.2})
    (hbot : ∀ s y, Rstar s y ≠ ⊥) {N : ℕ} {θ : ℕ → ℝ}
    (hθ_nn : ∀ k ≤ N, 0 ≤ θ k) (hθ_pos : 0 < ∑ k ∈ Finset.range (N + 1), θ k)
    {xHat : ℕ → E} (hxHat : ∀ k ≤ N, xHat k ∈ 𝒳)
    {yBar : ℕ → PiLp 2 Y} (hyBar : ∀ k ≤ N, ∀ s, yBar k s ∈ erealEffDom (Rstar s))
    {z' : E × PiLp 2 Y} {B : ℝ}
    (hsum_le : (∀ s, z'.2 s ∈ erealEffDom (Rstar s)) →
      ∑ k ∈ Finset.range (N + 1), θ k * realDualityGap F K Rstar (xHat k, yBar k) z' ≤ B) :
    let Θ := ∑ k ∈ Finset.range (N + 1), θ k
    let xErg := Θ⁻¹ • ∑ k ∈ Finset.range (N + 1), θ k • xHat k
    let yErg := Θ⁻¹ • ∑ k ∈ Finset.range (N + 1), θ k • yBar k
    (Θ : EReal) * erealDualityGap F K Rstar (xErg, yErg) z' ≤ (B : EReal) := by
  intro Θ xErg yErg
  obtain ⟨-, hy_dom, herg⟩ :=
    mul_realDualityGap_ergodic_le_sum hF K hepi hbot hθ_nn hθ_pos hxHat hyBar
  exact mul_erealDualityGap_le_coe_of_mem_effDom hθ_pos hy_dom hbot fun hz' ↦
    (herg z').trans (hsum_le hz')
end DualityGap

end Papers.arxiv_2506_15387
