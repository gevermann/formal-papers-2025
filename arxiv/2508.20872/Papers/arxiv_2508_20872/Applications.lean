module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meggie Marschner, Mathias Staudigl,
   "Tikhonov regularized exterior penalty methods for hierarchical variational inequalities",
   arXiv:2508.20872, https://arxiv.org/abs/2508.20872. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20872.InnerConvergence
public import Papers.arxiv_2508_20872.OuterConvergence
public import TauCeti.Analysis.Convex.Conjugate
public import TauCeti.Analysis.Convex.Subdifferential

import PaperLib.Optimization.MonotoneOperator.MaximalMonotone
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Data.EReal.Operations

/-!
# Applications: Stopping-Time Bridge, Simple & Composite Bilevel Problems, and Nash Selection

Formalization of the operational inner-loop stopping-time finiteness bridge and Section 1
applications (`Example 1`, `Example 2`) of Marschner and Staudigl (`arXiv:2508.20872`):

1. **Stopping-time finiteness bridge**: `exists_ikmStoppingTime_of_tendsto`,
   `exists_ikmStoppingTime_of_inexact`, and `norm_ikmV_succ_ikmStoppingTime_le_of_exact`.
2. **Example 1 — Simple and Composite Bilevel Optimization**:
   - Equivalence of $\min_{u \in \mathcal{S}_0} g(u)$ with
     $\mathcal{S}_0 = \argmin_{v \in \mathcal{H}} (r(v) + f(v))$ and the hierarchical variational
     inequality $\mathrm{VI}(\nabla g, \mathrm{zer}(\partial r + \nabla f))$
     (`simpleBilevel_lower_iff`, `simpleBilevel_upper_iff`).
   - Fenchel–Rockafellar saddle-point reformulation of composite bilevel problems
     $\min_v \{f(v) + r(Lv)\}$ via $r^{**} = r$ and conjugate-subgradient reciprocity
     (`compositeBilevel_primal_eq_iSup_lagrangian`, `mem_lowerSolSet_fenchelRockafellar_iff`,
     `fenchelRockafellar_saddle_and_min_of_mem`), monotonicity and Lipschitz continuity of
     $\mathbb{F}_{\mathrm{FR}}$ (`isMonotoneOperator_fenchelRockafellarF`,
     `lipschitzWith_fenchelRockafellarF`), maximal monotonicity of $\{0\} \times \partial r^*$
     (`isMaximalMonotone_fenchelRockafellarA`), and non-cocoercivity of
     $\mathbb{F}_{\mathrm{FR}}$ (`not_isCocoercive_fenchelRockafellarF`).
3. **Example 2 — Equilibrium Selection in $N$-Player Nash Games**:
   - Equivalence of Nash equilibria $\mathrm{NE}(\Gamma)$ with
     $\mathrm{zer}(\mathrm{N}_{\mathcal{X}} + \mathbb{F})$ (`nashEquilibria_eq_lowerSolSet`),
     maximal monotonicity of $\mathrm{N}_{\mathcal{X}}$
     (`isMaximalMonotone_convexNormalCone_nashStrategySet`), and equilibrium selection as
     $\mathrm{VI}(\nabla g, \mathrm{NE}(\Gamma))$ (`nashEquilibriumSelection_eq_upperSolSet`).

## Main declarations

- `Papers.arxiv_2508_20872.exists_ikmStoppingTime_of_tendsto`,
  `Papers.arxiv_2508_20872.exists_ikmStoppingTime_of_inexact`,
  `Papers.arxiv_2508_20872.norm_ikmV_succ_ikmStoppingTime_le_of_exact`.
- `Papers.arxiv_2508_20872.mem_subdifferential_coe_of_hasGradientAt`,
  `Papers.arxiv_2508_20872.inner_grad_sub_le_of_convexOn`,
  `Papers.arxiv_2508_20872.isMonotoneOperator_of_hasGradientAt`,
  `Papers.arxiv_2508_20872.simpleBilevel_lower_iff`,
  `Papers.arxiv_2508_20872.simpleBilevel_upper_iff`.
- `Papers.arxiv_2508_20872.fenchelRockafellarLagrangian`,
  `Papers.arxiv_2508_20872.compositeBilevel_primal_eq_iSup_lagrangian`,
  `Papers.arxiv_2508_20872.fenchelRockafellarF`,
  `Papers.arxiv_2508_20872.fenchelRockafellarA`,
  `Papers.arxiv_2508_20872.isMonotoneOperator_fenchelRockafellarF`,
  `Papers.arxiv_2508_20872.lipschitzWith_fenchelRockafellarF`,
  `Papers.arxiv_2508_20872.isMaximalMonotone_fenchelRockafellarA`,
  `Papers.arxiv_2508_20872.mem_lowerSolSet_fenchelRockafellar_iff`,
  `Papers.arxiv_2508_20872.fenchelRockafellar_saddle_and_min_of_mem`,
  `Papers.arxiv_2508_20872.not_isCocoercive_fenchelRockafellarF`.
- `Papers.arxiv_2508_20872.nashStrategySet`,
  `Papers.arxiv_2508_20872.nashGameOp`,
  `Papers.arxiv_2508_20872.nashEquilibria`,
  `Papers.arxiv_2508_20872.isMaximalMonotone_convexNormalCone_nashStrategySet`,
  `Papers.arxiv_2508_20872.nashEquilibria_eq_lowerSolSet`,
  `Papers.arxiv_2508_20872.nashEquilibriumSelection_eq_upperSolSet`.

## Source correspondence

Anchored to `root.tex` (`arXiv:2508.20872`, Section 1):
- `\label{ex:SBP}`, `\label{eq:SBP}`: Example 1 (`simpleBilevel_lower_iff`,
  `simpleBilevel_upper_iff`, `compositeBilevel_primal_eq_iSup_lagrangian`,
  `mem_lowerSolSet_fenchelRockafellar_iff`, `fenchelRockafellar_saddle_and_min_of_mem`,
  `not_isCocoercive_fenchelRockafellarF`).
- Section 1 Example 2: `nashStrategySet`, `nashGameOp`, `nashEquilibria`,
  `nashEquilibria_eq_lowerSolSet`, `nashEquilibriumSelection_eq_upperSolSet`.
-/

@[expose] public section

open Bornology Filter MonotoneOperator Set Topology VariationalAnalysis
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2508_20872

/-! ### Finite Stopping-Time Bridge from Inner-Loop Convergence -/

section StoppingBridge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ H] in
/-- Whenever both inner sequences $(v^k)$ and $(z^k)$ converge to a common limit $\bar{u}$ and
$\varepsilon > 0$, the stopping residual $\|v^{k+1} - z^k\|$ falls below $\varepsilon$ at some
index $k \ge 1$. -/
theorem exists_ikmStoppingTime_of_tendsto {v z : ℕ → H} {u_bar : H}
    (hv : Tendsto v atTop (𝓝 u_bar)) (hz : Tendsto z atTop (𝓝 u_bar))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, 1 ≤ k ∧ ‖v (k + 1) - z k‖ ≤ ε := by
  have hdiff : Tendsto (fun k ↦ v (k + 1) - z k) atTop (𝓝 (u_bar - u_bar)) :=
    ((tendsto_add_atTop_iff_nat 1).mpr hv).sub hz
  rw [sub_self, tendsto_zero_iff_norm_tendsto_zero] at hdiff
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hdiff ε hε
  refine ⟨max K 1, le_max_right K 1, ?_⟩
  have hd := (hK (max K 1) (le_max_left K 1)).le
  simpa [Real.dist_eq, sub_zero] using hd

/-- Under the hypotheses of `tendsto_ikmV_and_ikmZ_of_inexact`, for every $\varepsilon > 0$ the
inexact inner loop terminates in finitely many steps with
$1 \le \mathbb{K}_{\alpha,\beta}(\varepsilon, w)$ and
$\|v^{K+1} - z^K\| \le \varepsilon$. -/
theorem exists_ikmStoppingTime_of_inexact [CompleteSpace H] {A : H → Set H}
    (hA : IsMaximalMonotone A) {F G : H → H} {L_F L_G : ℝ≥0} (hF_mono : IsMonotoneOperator F)
    (hF_lip : LipschitzWith L_F F) (hG_mono : IsMonotoneOperator G)
    (hG_lip : LipschitzWith L_G G) {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (w : H)
    {γ τ θ : ℕ → ℝ} {δ : ℕ → H} (v₀ v₁ : H)
    {θ_low : ℝ} (hθ_low_pos : 0 < θ_low) (hθ_low : ∀ k, θ_low ≤ θ k) (hθ_le : ∀ k, θ k ≤ 1)
    {τ_high : ℝ} (hτ_nn : ∀ k, 0 ≤ τ k) (hτ_mono : Monotone τ)
    (hτ_high : ∀ k, τ k ≤ τ_high) (hτ_lt : τ_high < 1)
    (hγ_pos : ∀ k, 0 < γ k)
    {q_bar : ℝ} (hq_lt : q_bar < 1)
    (hq_le : ∀ k, 2 * fbContractionRate α (tikhonovLip L_F L_G α β) (γ k) ^ 2 ≤ q_bar)
    (hparam : ∀ k, 1 ≤ k → ikmParamIneq α L_F L_G β γ τ θ k ≤ 0)
    (hδ_sum : Summable (fun k ↦ ‖θ k • δ k‖ ^ 2)) {ε : ℝ} (hε : 0 < ε) :
    (∃ k : ℕ, 1 ≤ k ∧
      ‖ikmV A F G α β w γ τ θ δ v₀ v₁ (k + 1) - ikmZ A F G α β w γ τ θ δ v₀ v₁ k‖ ≤ ε) ∧
    1 ≤ ikmStoppingTime A F G α β w γ τ θ δ v₀ v₁ ε ∧
    ‖ikmV A F G α β w γ τ θ δ v₀ v₁ (ikmStoppingTime A F G α β w γ τ θ δ v₀ v₁ ε + 1) -
      ikmZ A F G α β w γ τ θ δ v₀ v₁ (ikmStoppingTime A F G α β w γ τ θ δ v₀ v₁ ε)‖ ≤ ε := by
  obtain ⟨-, hv, hz⟩ := tendsto_ikmV_and_ikmZ_of_inexact hA hF_mono hF_lip hG_mono hG_lip
    hα hβ w v₀ v₁ hθ_low_pos hθ_low hθ_le hτ_nn hτ_mono hτ_high hτ_lt hγ_pos hq_lt hq_le
    hparam hδ_sum
  have hex := exists_ikmStoppingTime_of_tendsto hv hz hε
  exact ⟨hex, one_le_ikmStoppingTime_of_exists A F G α β w γ τ θ δ v₀ v₁ ε hex,
    norm_sub_le_of_exists_ikmStoppingTime A F G α β w γ τ θ δ v₀ v₁ ε hex⟩

/-- Under the hypotheses of `tendsto_ikmV_and_ikmZ_of_exact`, for every $\varepsilon > 0$ the
exact inner loop terminates finitely and satisfies the contraction stopping bound at
$K = \mathbb{K}_{\alpha,\beta}(\varepsilon, w)$. -/
theorem norm_ikmV_succ_ikmStoppingTime_le_of_exact [CompleteSpace H] {A : H → Set H}
    (hA : IsMaximalMonotone A) {F G : H → H} {L_F L_G : ℝ≥0} (hF_mono : IsMonotoneOperator F)
    (hF_lip : LipschitzWith L_F F) (hG_mono : IsMonotoneOperator G)
    (hG_lip : LipschitzWith L_G G) {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (w : H)
    {γ τ θ : ℕ → ℝ} (v₀ v₁ : H)
    {θ_low : ℝ} (hθ_low_pos : 0 < θ_low) (hθ_low : ∀ k, θ_low ≤ θ k) (hθ_le : ∀ k, θ k ≤ 1)
    {τ_high : ℝ} (hτ_nn : ∀ k, 0 ≤ τ k) (hτ_mono : Monotone τ)
    (hτ_high : ∀ k, τ k ≤ τ_high) (hτ_lt : τ_high < 1)
    (hγ_pos : ∀ k, 0 < γ k)
    {q_bar : ℝ} (hq_lt : q_bar < 1)
    (hq_le : ∀ k, 2 * fbContractionRate α (tikhonovLip L_F L_G α β) (γ k) ^ 2 ≤ q_bar)
    (hparam : ∀ k, 1 ≤ k → ikmParamIneq α L_F L_G β γ τ θ k ≤ 0)
    {ε : ℝ} (hε : 0 < ε) :
    let K := ikmStoppingTime A F G α β w γ τ θ (fun _ ↦ 0) v₀ v₁ ε
    1 ≤ K ∧
    ‖ikmV A F G α β w γ τ θ (fun _ ↦ 0) v₀ v₁ (K + 1) - auxSol A F G α β w‖ ≤
      ε + ε / (θ K * (1 - fbContractionRate α (tikhonovLip L_F L_G α β) (γ K))) := by
  intro K
  have hδ0 : Summable (fun k ↦ ‖θ k • (0 : H)‖ ^ 2) := by
    simp only [smul_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      summable_zero]
  obtain ⟨-, hK1, hKstop⟩ := exists_ikmStoppingTime_of_inexact hA hF_mono hF_lip hG_mono hG_lip
    hα hβ w v₀ v₁ hθ_low_pos hθ_low hθ_le hτ_nn hτ_mono hτ_high hτ_lt hγ_pos hq_lt hq_le
    hparam hδ0 hε
  have hL : α ≤ tikhonovLip L_F L_G α β := le_tikhonovLip L_F L_G α hβ
  have h2q : 2 * fbContractionRate α (tikhonovLip L_F L_G α β) (γ K) ^ 2 < 1 :=
    (hq_le K).trans_lt hq_lt
  have hq_sq : fbContractionRate α (tikhonovLip L_F L_G α β) (γ K) ^ 2 < 1 := by linarith
  rw [fbContractionRate_sq hα.le hL (γ K)] at hq_sq
  have hprod : 0 < γ K * (2 * α - γ K * tikhonovLip L_F L_G α β ^ 2) := by linarith
  have h2a_pos : 0 < 2 * α - γ K * tikhonovLip L_F L_G α β ^ 2 :=
    (mul_pos_iff_of_pos_left (hγ_pos K)).mp hprod
  have hγ_lt : γ K * tikhonovLip L_F L_G α β ^ 2 < 2 * α := sub_pos.mp h2a_pos
  exact ⟨hK1, norm_ikmV_succ_sub_auxSol_le_of_exact hA hF_mono hF_lip hG_mono hG_lip hα hβ w
    hK1 rfl (hθ_low_pos.trans_le (hθ_low K)) (hγ_pos K) hγ_lt hKstop⟩

end StoppingBridge

/-! ### Example 1: Simple and Composite Bilevel Optimization -/

section SimpleBilevelExample

section SmoothConvexHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- If $h : H \to \mathbb{R}$ is convex and has Hilbert gradient $g$ at $x$, then $g$ is a convex
subgradient of $x' \mapsto (h(x') : \overline{\mathbb{R}})$ at $x$. -/
theorem mem_subdifferential_coe_of_hasGradientAt {h : H → ℝ} (hconv : ConvexOn ℝ Set.univ h)
    {g x : H} (hg : HasGradientAt h g x) :
    g ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (h z : EReal)) x := by
  have hepi : Convex ℝ {p : H × ℝ | ((h p.1 : ℝ) : EReal) ≤ (p.2 : EReal)} := by
    have hset : {p : H × ℝ | ((h p.1 : ℝ) : EReal) ≤ (p.2 : EReal)} =
        {p : H × ℝ | p.1 ∈ Set.univ ∧ h p.1 ≤ p.2} := by
      ext p
      simp
    rw [hset]
    exact hconv.convex_epigraph
  refine TauCeti.mem_subdifferential_of_hasFDerivAt (innerₗ H) hepi
    (fun _ ↦ EReal.coe_ne_bot _) (EReal.coe_ne_top _) hg.hasFDerivAt fun v ↦ ?_
  rw [InnerProductSpace.toDual_apply_apply, innerₗ_apply_apply, real_inner_comm]

/-- First-order convexity inequality for Hilbert gradients:
$h(x) + \langle \nabla h(x), y - x \rangle \le h(y)$. -/
theorem inner_grad_sub_le_of_convexOn {h : H → ℝ} (hconv : ConvexOn ℝ Set.univ h)
    {g x : H} (hg : HasGradientAt h g x) (y : H) :
    ⟪g, y - x⟫_ℝ ≤ h y - h x := by
  have hmem := (TauCeti.mem_subdifferential_coe_iff (innerₗ H) h).mp
    (mem_subdifferential_coe_of_hasGradientAt hconv hg) y
  rw [innerₗ_apply_apply, real_inner_comm] at hmem
  linarith

/-- The gradient map $x \mapsto \nabla h(x)$ of a convex Fréchet-differentiable function
$h : H \to \mathbb{R}$ is a monotone operator. -/
theorem isMonotoneOperator_of_hasGradientAt {h : H → ℝ} (hconv : ConvexOn ℝ Set.univ h)
    {grad : H → H} (hgrad : ∀ x : H, HasGradientAt h (grad x) x) :
    IsMonotoneOperator grad := fun x y ↦ by
  have hx := mem_subdifferential_coe_of_hasGradientAt hconv (hgrad x)
  have hy := mem_subdifferential_coe_of_hasGradientAt hconv (hgrad y)
  have hmono := MonotoneOperator.isSetMonotone_subdifferential (fun z ↦ (h z : EReal)) hx hy
  rwa [real_inner_comm] at hmono

private lemma inner_grad_nonneg_of_isMinOn {h : H → ℝ} {S : Set H} (hS : Convex ℝ S)
    {g u : H} (hu : u ∈ S) (hg : HasGradientAt h g u)
    (hmin : ∀ v ∈ S, h u ≤ h v) :
    ∀ v ∈ S, 0 ≤ ⟪g, v - u⟫_ℝ := by
  intro v hv
  let φ : ℝ → ℝ := fun t ↦ h (u + t • (v - u))
  have hline : HasDerivAt (fun t : ℝ ↦ u + t • (v - u)) (v - u) 0 := by
    have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (v - u)
    simpa using h1.const_add u
  have h0 : u + (0 : ℝ) • (v - u) = u := by simp
  have hf : HasFDerivAt h (InnerProductSpace.toDual ℝ H g) (u + (0 : ℝ) • (v - u)) := by
    simpa using hg.hasFDerivAt
  have hcomp := hf.comp_hasDerivAt 0 hline
  have hφ : HasDerivAt φ ⟪g, v - u⟫_ℝ 0 := by
    simpa only [φ, Function.comp_def, InnerProductSpace.toDual_apply_apply] using hcomp
  have htend : Tendsto (fun t : ℝ ↦ (φ t - φ 0) / t) (𝓝[>] 0) (𝓝 ⟪g, v - u⟫_ℝ) := by
    simpa [div_eq_inv_mul] using hφ.tendsto_slope_zero_right
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ (φ t - φ 0) / t := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
    have hmem : u + t • (v - u) ∈ S := by
      have hrew : u + t • (v - u) = (1 - t) • u + t • v := by
        rw [sub_smul, one_smul, smul_sub]
        abel
      rw [hrew]
      exact hS hu hv (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    have hle : h u ≤ h (u + t • (v - u)) := hmin _ hmem
    have hnum : 0 ≤ φ t - φ 0 := by
      dsimp only [φ]
      simpa using sub_nonneg.mpr hle
    exact div_nonneg hnum ht0.le
  exact ge_of_tendsto htend hev

end SmoothConvexHelpers

section SimpleBilevel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Lower-level optimality equivalence**: for a proper epigraph-convex
function $r : H \to \overline{\mathbb{R}}$ and convex differentiable $f : H \to \mathbb{R}$ with
gradient $\nabla f$, a point $v$ with $r(v) \ne \top$ belongs to
$\mathcal{S}_0 = \mathrm{zer}(\partial r + \nabla f)$ if and only if $v$ minimizes $r + f$ on
$H$. -/
theorem simpleBilevel_lower_iff {r : H → EReal}
    (hr_conv : Convex ℝ {p : H × ℝ | r p.1 ≤ (p.2 : EReal)})
    (hr_bot : ∀ x : H, r x ≠ ⊥)
    {f : H → ℝ} (hf_conv : ConvexOn ℝ Set.univ f) {gradF : H → H}
    (hgradF : ∀ x : H, HasGradientAt f (gradF x) x)
    {v : H} (hv_top : r v ≠ ⊤) :
    v ∈ lowerSolSet (TauCeti.subdifferential (innerₗ H) r) gradF ↔
      ∀ w : H, r v + (f v : EReal) ≤ r w + (f w : EReal) := by
  rw [mem_lowerSolSet_iff]
  constructor
  · intro hv_sub w
    rcases eq_or_ne (r w) ⊤ with hw_top | hw_top
    · rw [hw_top, EReal.top_add_coe]
      exact le_top
    · have hr_sub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hv_sub hw_top
      rw [innerₗ_apply_apply, real_inner_comm, inner_neg_left] at hr_sub
      have hf_sub := inner_grad_sub_le_of_convexOn hf_conv (hgradF v) w
      have hreal : (r v).toReal + f v ≤ (r w).toReal + f w := by linarith
      rw [← EReal.coe_toReal hv_top (hr_bot v), ← EReal.coe_toReal hw_top (hr_bot w),
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      exact hreal
  · intro hmin
    refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hr_bot hv_top).2
      fun w hw_top ↦ ?_
    have hdom_conv : Convex ℝ {z : H | r z ≠ ⊤} := TauCeti.convex_setOf_ne_top hr_conv
    have hr_toReal_conv : ConvexOn ℝ {z : H | r z ≠ ⊤} (fun z ↦ (r z).toReal) :=
      TauCeti.convexOn_toReal hr_conv hr_bot
    let φ : ℝ → ℝ := fun t ↦ f (v + t • (w - v))
    have hline : HasDerivAt (fun t : ℝ ↦ v + t • (w - v)) (w - v) 0 := by
      have h1 := (hasDerivAt_id (0 : ℝ)).smul_const (w - v)
      simpa using h1.const_add v
    have h0 : v + (0 : ℝ) • (w - v) = v := by simp
    have hf : HasFDerivAt f (InnerProductSpace.toDual ℝ H (gradF v)) (v + (0 : ℝ) • (w - v)) := by
      simpa using (hgradF v).hasFDerivAt
    have hcomp := hf.comp_hasDerivAt 0 hline
    have hφ : HasDerivAt φ ⟪gradF v, w - v⟫_ℝ 0 := by
      simpa only [φ, Function.comp_def, InnerProductSpace.toDual_apply_apply] using hcomp
    have htend : Tendsto (fun t : ℝ ↦ (φ t - φ 0) / t) (𝓝[>] 0) (𝓝 ⟪gradF v, w - v⟫_ℝ) := by
      simpa [div_eq_inv_mul] using hφ.tendsto_slope_zero_right
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, (r v).toReal - (r w).toReal ≤ (φ t - φ 0) / t := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
      set z : H := v + t • (w - v)
      have hz_rew : z = (1 - t) • v + t • w := by
        dsimp only [z]
        rw [sub_smul, one_smul, smul_sub]
        abel
      have hz_top : r z ≠ ⊤ := by
        rw [hz_rew]
        exact hdom_conv hv_top hw_top (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
      have hmin_z := hmin z
      rw [← EReal.coe_toReal hv_top (hr_bot v), ← EReal.coe_toReal hz_top (hr_bot z),
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin_z
      have hr_conv_ineq : (r z).toReal ≤ (1 - t) * (r v).toReal + t * (r w).toReal := by
        rw [hz_rew]
        simpa [smul_eq_mul] using
          hr_toReal_conv.2 hv_top hw_top (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
      have hdiff_le : t * ((r v).toReal - (r w).toReal) ≤ φ t - φ 0 := by
        dsimp only [φ]
        rw [h0]
        linarith
      exact (le_div_iff₀ ht0).mpr (by linarith)
    have hlim_le : (r v).toReal - (r w).toReal ≤ ⟪gradF v, w - v⟫_ℝ :=
      ge_of_tendsto htend hev
    rw [innerₗ_apply_apply, real_inner_comm, inner_neg_left]
    linarith

/-- **Upper-level optimality equivalence**: for convex differentiable
$g : H \to \mathbb{R}$ with gradient $\nabla g$ and a convex lower-level solution set
$\mathcal{S}_0 = \mathrm{zer}(\mathbb{A} + \mathbb{F})$, a point $u \in \mathcal{S}_0$ solves
$\mathrm{VI}(\nabla g, \mathcal{S}_0)$ if and only if $u$ minimizes $g$ over $\mathcal{S}_0$. -/
theorem simpleBilevel_upper_iff {A : H → Set H} {F : H → H}
    (hS0_conv : Convex ℝ (lowerSolSet A F))
    {g : H → ℝ} (hg_conv : ConvexOn ℝ Set.univ g) {gradG : H → H}
    (hgradG : ∀ x : H, HasGradientAt g (gradG x) x)
    {u : H} (hu : u ∈ lowerSolSet A F) :
    u ∈ upperSolSet A F gradG ↔ ∀ v ∈ lowerSolSet A F, g u ≤ g v := by
  rw [mem_upperSolSet_iff]
  refine ⟨fun ⟨_, hvi⟩ v hv ↦ ?_, fun hmin ↦ ⟨hu, inner_grad_nonneg_of_isMinOn hS0_conv hu
    (hgradG u) hmin⟩⟩
  have h1 := inner_grad_sub_le_of_convexOn hg_conv (hgradG u) v
  have h2 := hvi v hv
  linarith

end SimpleBilevel

section CompositeBilevelSaddlePoint

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Fenchel–Rockafellar Lagrangian
$\mathcal{L}(v, w) = f(v) + \langle L v, w \rangle - r^*(w)$ for the composite lower-level
problem $\min_v \{f(v) + r(Lv)\}$. -/
noncomputable def fenchelRockafellarLagrangian (f : H₁ → ℝ) (r : H₂ → EReal)
    (L : H₁ →L[ℝ] H₂) (v : H₁) (w : H₂) : EReal :=
  (f v : EReal) + (⟪L v, w⟫_ℝ : EReal) - TauCeti.fenchelConjugate (innerₗ H₂) r w

omit [CompleteSpace H₁] in
/-- **Fenchel–Rockafellar primal-dual identity**: when
$r : H_2 \to \overline{\mathbb{R}}$ is epigraph-convex, lower semicontinuous, and never $\bot$,
$$f(v) + r(Lv) = \sup_{w \in H_2} \bigl(f(v) + \langle L v, w \rangle - r^*(w)\bigr).$$ -/
theorem compositeBilevel_primal_eq_iSup_lagrangian (f : H₁ → ℝ) {r : H₂ → EReal}
    (hr_conv : Convex ℝ {p : H₂ × ℝ | r p.1 ≤ (p.2 : EReal)})
    (hr_lsc : LowerSemicontinuous r) (hr_bot : ∀ y : H₂, r y ≠ ⊥)
    (L : H₁ →L[ℝ] H₂) (v : H₁) :
    (f v : EReal) + r (L v) = ⨆ w : H₂, fenchelRockafellarLagrangian f r L v w := by
  have hfm : TauCeti.fenchelConjugate (innerₗ H₂)
      (TauCeti.fenchelConjugate (innerₗ H₂) r) (L v) = r (L v) := by
    have h := TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hr_conv hr_lsc hr_bot
    exact congrArg (fun φ ↦ φ (L v)) h
  rw [← hfm, TauCeti.fenchelConjugate_apply]
  let term : H₂ → EReal := fun w ↦
    ((innerₗ H₂) w (L v) : EReal) - TauCeti.fenchelConjugate (innerₗ H₂) r w
  have hshift : (f v : EReal) + ⨆ w : H₂, term w = ⨆ w : H₂, ((f v : EReal) + term w) := by
    have hs := (EReal.iSup_sub_coe term (-f v)).symm
    have hrew : ∀ x : EReal, x - ((-f v : ℝ) : EReal) = (f v : EReal) + x := fun x ↦ by
      induction x with
      | bot => simp
      | coe r => norm_cast; ring
      | top => simp
    simpa only [hrew] using hs
  rw [hshift]
  refine iSup_congr fun w ↦ ?_
  dsimp only [term, fenchelRockafellarLagrangian]
  rw [innerₗ_apply_apply, real_inner_comm w (L v)]
  induction TauCeti.fenchelConjugate (innerₗ H₂) r w with
  | bot => simp
  | coe c => norm_cast; ring
  | top => simp

/-- Primal-dual monotone operator $\mathbb{F}_{\mathrm{FR}}(v, w) = (\nabla f(v) + L^* w, -L v)$
on $H_1 \times_{\ell^2} H_2$. -/
noncomputable def fenchelRockafellarF (gradF : H₁ → H₁) (L : H₁ →L[ℝ] H₂) :
    WithLp 2 (H₁ × H₂) → WithLp 2 (H₁ × H₂) :=
  fun z ↦ WithLp.toLp 2 (gradF z.ofLp.1 + L.adjoint z.ofLp.2, -L z.ofLp.1)

/-- Set-valued subdifferential operator
$\mathbb{A}_{\mathrm{FR}}(v, w) = \{0\} \times \partial r^*(w)$ on $H_1 \times_{\ell^2} H_2$. -/
noncomputable def fenchelRockafellarA (r : H₂ → EReal) :
    WithLp 2 (H₁ × H₂) → Set (WithLp 2 (H₁ × H₂)) :=
  MonotoneOperator.prodPairOp (ofFun (0 : H₁ → H₁))
    (TauCeti.subdifferential (innerₗ H₂) (TauCeti.fenchelConjugate (innerₗ H₂) r))

/-- Monotonicity of $\mathbb{F}_{\mathrm{FR}}(v, w) = (\nabla f(v) + L^* w, -L v)$ whenever
$\nabla f$ is monotone (the skew-symmetric coupling terms cancel identically). -/
theorem isMonotoneOperator_fenchelRockafellarF {gradF : H₁ → H₁}
    (hF_mono : IsMonotoneOperator gradF) (L : H₁ →L[ℝ] H₂) :
    IsMonotoneOperator (fenchelRockafellarF gradF L) := by
  intro z₁ z₂
  rw [WithLp.prod_inner_apply]
  dsimp only [fenchelRockafellarF, WithLp.ofLp_sub, WithLp.ofLp_toLp, Prod.fst_sub, Prod.snd_sub]
  have hneg_sub : -L z₁.ofLp.1 - (-L z₂.ofLp.1) = -(L (z₁.ofLp.1 - z₂.ofLp.1)) := by
    rw [map_sub]
    abel
  have hskew : ⟪L.adjoint z₁.ofLp.2 - L.adjoint z₂.ofLp.2, z₁.ofLp.1 - z₂.ofLp.1⟫_ℝ +
      ⟪-L z₁.ofLp.1 - (-L z₂.ofLp.1), z₁.ofLp.2 - z₂.ofLp.2⟫_ℝ = 0 := by
    rw [hneg_sub, ← map_sub, ContinuousLinearMap.adjoint_inner_left, inner_neg_left,
      real_inner_comm (z₁.ofLp.2 - z₂.ofLp.2)]
    ring
  have h1 : ⟪gradF z₁.ofLp.1 + L.adjoint z₁.ofLp.2 - (gradF z₂.ofLp.1 + L.adjoint z₂.ofLp.2),
      z₁.ofLp.1 - z₂.ofLp.1⟫_ℝ =
      ⟪gradF z₁.ofLp.1 - gradF z₂.ofLp.1, z₁.ofLp.1 - z₂.ofLp.1⟫_ℝ +
      ⟪L.adjoint z₁.ofLp.2 - L.adjoint z₂.ofLp.2, z₁.ofLp.1 - z₂.ofLp.1⟫_ℝ := by
    rw [show gradF z₁.ofLp.1 + L.adjoint z₁.ofLp.2 - (gradF z₂.ofLp.1 + L.adjoint z₂.ofLp.2) =
      (gradF z₁.ofLp.1 - gradF z₂.ofLp.1) + (L.adjoint z₁.ofLp.2 - L.adjoint z₂.ofLp.2) by abel,
      inner_add_left]
  linarith [hF_mono z₁.ofLp.1 z₂.ofLp.1]

/-- Lipschitz continuity of $\mathbb{F}_{\mathrm{FR}}$ with constant $L_f + \|L\|_{\mathrm{op}}$
when $\nabla f$ is $L_f$-Lipschitz. -/
theorem lipschitzWith_fenchelRockafellarF {gradF : H₁ → H₁} {L_f : ℝ≥0}
    (hF_lip : LipschitzWith L_f gradF) (L : H₁ →L[ℝ] H₂) :
    LipschitzWith (L_f + ‖L‖₊) (fenchelRockafellarF gradF L) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hn1 : ‖z₁.ofLp.1 - z₂.ofLp.1‖ ≤ ‖z₁ - z₂‖ := by
    have hsq : ‖z₁.ofLp.1 - z₂.ofLp.1‖ ^ 2 ≤ ‖z₁ - z₂‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      exact le_add_of_nonneg_right (sq_nonneg _)
    nlinarith [norm_nonneg (z₁.ofLp.1 - z₂.ofLp.1), norm_nonneg (z₁ - z₂)]
  have hn2 : ‖z₁.ofLp.2 - z₂.ofLp.2‖ ≤ ‖z₁ - z₂‖ := by
    have hsq : ‖z₁.ofLp.2 - z₂.ofLp.2‖ ^ 2 ≤ ‖z₁ - z₂‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      exact le_add_of_nonneg_left (sq_nonneg _)
    nlinarith [norm_nonneg (z₁.ofLp.2 - z₂.ofLp.2), norm_nonneg (z₁ - z₂)]
  have hc1 : ‖gradF z₁.ofLp.1 + L.adjoint z₁.ofLp.2 - (gradF z₂.ofLp.1 + L.adjoint z₂.ofLp.2)‖ ≤
      (L_f : ℝ) * ‖z₁ - z₂‖ + ‖L‖ * ‖z₁.ofLp.2 - z₂.ofLp.2‖ := by
    have hf : ‖gradF z₁.ofLp.1 - gradF z₂.ofLp.1‖ ≤ (L_f : ℝ) * ‖z₁.ofLp.1 - z₂.ofLp.1‖ := by
      simpa [dist_eq_norm] using hF_lip.dist_le_mul z₁.ofLp.1 z₂.ofLp.1
    have hadj : ‖L.adjoint z₁.ofLp.2 - L.adjoint z₂.ofLp.2‖ ≤
        ‖L‖ * ‖z₁.ofLp.2 - z₂.ofLp.2‖ := by
      rw [← map_sub]
      have h := L.adjoint.le_opNorm (z₁.ofLp.2 - z₂.ofLp.2)
      rwa [LinearIsometryEquiv.norm_map] at h
    calc ‖gradF z₁.ofLp.1 + L.adjoint z₁.ofLp.2 - (gradF z₂.ofLp.1 + L.adjoint z₂.ofLp.2)‖
        = ‖(gradF z₁.ofLp.1 - gradF z₂.ofLp.1) +
            (L.adjoint z₁.ofLp.2 - L.adjoint z₂.ofLp.2)‖ := by abel_nf
      _ ≤ ‖gradF z₁.ofLp.1 - gradF z₂.ofLp.1‖ +
            ‖L.adjoint z₁.ofLp.2 - L.adjoint z₂.ofLp.2‖ := norm_add_le _ _
      _ ≤ (L_f : ℝ) * ‖z₁.ofLp.1 - z₂.ofLp.1‖ +
            ‖L‖ * ‖z₁.ofLp.2 - z₂.ofLp.2‖ := add_le_add hf hadj
      _ ≤ (L_f : ℝ) * ‖z₁ - z₂‖ + ‖L‖ * ‖z₁.ofLp.2 - z₂.ofLp.2‖ := by
          gcongr
  have hc2 : ‖-L z₁.ofLp.1 - (-L z₂.ofLp.1)‖ ≤ ‖L‖ * ‖z₁.ofLp.1 - z₂.ofLp.1‖ := by
    rw [show -L z₁.ofLp.1 - (-L z₂.ofLp.1) = -(L (z₁.ofLp.1 - z₂.ofLp.1)) by rw [map_sub]; abel,
      norm_neg]
    exact L.le_opNorm (z₁.ofLp.1 - z₂.ofLp.1)
  have hsq : ‖fenchelRockafellarF gradF L z₁ - fenchelRockafellarF gradF L z₂‖ ^ 2 ≤
      (((L_f + ‖L‖₊ : ℝ≥0) : ℝ) * ‖z₁ - z₂‖) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    dsimp [fenchelRockafellarF]
    have hnorm_eq : ‖z₁ - z₂‖ ^ 2 = ‖z₁.ofLp.1 - z₂.ofLp.1‖ ^ 2 + ‖z₁.ofLp.2 - z₂.ofLp.2‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 (z₁ - z₂)
    have hcross : 2 * ((L_f : ℝ) * ‖z₁ - z₂‖) * (‖L‖ * ‖z₁.ofLp.2 - z₂.ofLp.2‖) ≤
        2 * (L_f : ℝ) * ‖L‖ * ‖z₁ - z₂‖ ^ 2 := by
      have hmul : ‖z₁ - z₂‖ * ‖z₁.ofLp.2 - z₂.ofLp.2‖ ≤ ‖z₁ - z₂‖ * ‖z₁ - z₂‖ :=
        mul_le_mul_of_nonneg_left hn2 (norm_nonneg _)
      have h2L : 0 ≤ 2 * (L_f : ℝ) * ‖L‖ := by positivity
      have hmul2 := mul_le_mul_of_nonneg_left hmul h2L
      linarith
    have hp1 :
        ‖gradF z₁.ofLp.1 + L.adjoint z₁.ofLp.2 - (gradF z₂.ofLp.1 + L.adjoint z₂.ofLp.2)‖ ^ 2 ≤
        ((L_f : ℝ) * ‖z₁ - z₂‖ + ‖L‖ * ‖z₁.ofLp.2 - z₂.ofLp.2‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hc1 2
    have hp2 : ‖-L z₁.ofLp.1 - (-L z₂.ofLp.1)‖ ^ 2 ≤
        (‖L‖ * ‖z₁.ofLp.1 - z₂.ofLp.1‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hc2 2
    change ‖gradF z₁.ofLp.1 + L.adjoint z₁.ofLp.2 - (gradF z₂.ofLp.1 + L.adjoint z₂.ofLp.2)‖ ^ 2 +
        ‖-L z₁.ofLp.1 - (-L z₂.ofLp.1)‖ ^ 2 ≤
      (((L_f : ℝ) + ‖L‖) * ‖z₁ - z₂‖) ^ 2
    have halg : ((L_f : ℝ) * ‖z₁ - z₂‖ + ‖L‖ * ‖z₁.ofLp.2 - z₂.ofLp.2‖) ^ 2 +
        (‖L‖ * ‖z₁.ofLp.1 - z₂.ofLp.1‖) ^ 2 ≤
        (((L_f : ℝ) + ‖L‖) * ‖z₁ - z₂‖) ^ 2 := by
      have hid1 : ((L_f : ℝ) * ‖z₁ - z₂‖ + ‖L‖ * ‖z₁.ofLp.2 - z₂.ofLp.2‖) ^ 2 +
          (‖L‖ * ‖z₁.ofLp.1 - z₂.ofLp.1‖) ^ 2 =
          (L_f : ℝ) ^ 2 * ‖z₁ - z₂‖ ^ 2 +
          2 * ((L_f : ℝ) * ‖z₁ - z₂‖) * (‖L‖ * ‖z₁.ofLp.2 - z₂.ofLp.2‖) +
          ‖L‖ ^ 2 * (‖z₁.ofLp.1 - z₂.ofLp.1‖ ^ 2 + ‖z₁.ofLp.2 - z₂.ofLp.2‖ ^ 2) := by ring
      have hid2 : (((L_f : ℝ) + ‖L‖) * ‖z₁ - z₂‖) ^ 2 =
          (L_f : ℝ) ^ 2 * ‖z₁ - z₂‖ ^ 2 + 2 * (L_f : ℝ) * ‖L‖ * ‖z₁ - z₂‖ ^ 2 +
          ‖L‖ ^ 2 * ‖z₁ - z₂‖ ^ 2 := by ring
      rw [hid1, hid2, ← hnorm_eq]
      linarith
    linarith
  nlinarith [norm_nonneg (fenchelRockafellarF gradF L z₁ - fenchelRockafellarF gradF L z₂),
    mul_nonneg (L_f + ‖L‖₊ : ℝ≥0).coe_nonneg (norm_nonneg (z₁ - z₂))]

omit [CompleteSpace H₁] in
/-- Maximal monotonicity of $\mathbb{A}_{\mathrm{FR}}(v, w) = \{0\} \times \partial r^*(w)$ on
$H_1 \times_{\ell^2} H_2$ whenever $r$ is proper, epigraph-convex, and lower semicontinuous. -/
theorem isMaximalMonotone_fenchelRockafellarA {r : H₂ → EReal}
    (hr_prop : VariationalAnalysis.IsProperPotential r)
    (hr_conv : Convex ℝ {p : H₂ × ℝ | r p.1 ≤ (p.2 : EReal)})
    (hr_lsc : LowerSemicontinuous r) :
    IsMaximalMonotone (fenchelRockafellarA (H₁ := H₁) r) := by
  have hrstar_conv : Convex ℝ {p : H₂ × ℝ |
      TauCeti.fenchelConjugate (innerₗ H₂) r p.1 ≤ (p.2 : EReal)} :=
    TauCeti.convex_epigraph_fenchelConjugate (innerₗ H₂) r
  have hrstar_lsc : LowerSemicontinuous (TauCeti.fenchelConjugate (innerₗ H₂) r) :=
    TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ r
  have hrstar_prop : VariationalAnalysis.IsProperPotential
      (TauCeti.fenchelConjugate (innerₗ H₂) r) := by
    obtain ⟨y₀, hy₀⟩ := hr_prop.2
    refine ⟨fun w ↦ TauCeti.fenchelConjugate_ne_bot (innerₗ H₂) hy₀ w, ?_⟩
    obtain ⟨ℓ, c, hle, _⟩ := TauCeti.exists_affine_le_of_lt hr_conv hr_lsc hr_prop.1
      (t := (r y₀).toReal - 1)
      ((EReal.coe_lt_coe_iff.mpr (sub_one_lt _)).trans_eq (EReal.coe_toReal hy₀ (hr_prop.1 y₀)))
    let w₀ : H₂ := (InnerProductSpace.toDual ℝ H₂).symm ℓ
    refine ⟨w₀, ne_top_of_le_ne_top (EReal.coe_ne_top (-c)) ?_⟩
    refine TauCeti.fenchelConjugate_le (innerₗ H₂) fun y ↦ ?_
    have hy_le := hle y
    have hinner : (innerₗ H₂) y w₀ = ℓ y := by
      rw [innerₗ_apply_apply, real_inner_comm]
      exact InnerProductSpace.toDual_symm_apply
    rw [hinner, EReal.coe_sub_le_comm, ← EReal.coe_sub, sub_neg_eq_add]
    exact hy_le
  exact (isMaximalMonotone_zero (H := H₁)).prodPairOp
    (MonotoneOperator.isMaximalMonotone_subdifferential hrstar_prop hrstar_conv hrstar_lsc)

/-- **Fenchel–Rockafellar saddle-point inclusion**: for proper,
epigraph-convex, lower-semicontinuous $r : H_2 \to \overline{\mathbb{R}}$,
$z = (\bar{v}, \bar{w}) \in \mathrm{zer}(\mathbb{A}_{\mathrm{FR}} + \mathbb{F}_{\mathrm{FR}})$
if and only if $\nabla f(\bar{v}) + L^* \bar{w} = 0$ and $\bar{w} \in \partial r(L \bar{v})$; and
when $f$ is convex with gradient $\nabla f$, any such pair $(\bar{v}, \bar{w})$ is a saddle point
of $\mathcal{L}$ and $\bar{v}$ minimizes $v \mapsto f(v) + r(Lv)$ on $H_1$. -/
theorem mem_lowerSolSet_fenchelRockafellar_iff {gradF : H₁ → H₁} {r : H₂ → EReal}
    (hr_conv : Convex ℝ {p : H₂ × ℝ | r p.1 ≤ (p.2 : EReal)})
    (hr_lsc : LowerSemicontinuous r) (hr_bot : ∀ y : H₂, r y ≠ ⊥)
    (L : H₁ →L[ℝ] H₂) (z : WithLp 2 (H₁ × H₂)) :
    z ∈ lowerSolSet (fenchelRockafellarA (H₁ := H₁) r) (fenchelRockafellarF gradF L) ↔
      gradF z.ofLp.1 + L.adjoint z.ofLp.2 = 0 ∧
        z.ofLp.2 ∈ TauCeti.subdifferential (innerₗ H₂) r (L z.ofLp.1) := by
  rw [mem_lowerSolSet_iff]
  dsimp only [fenchelRockafellarA, fenchelRockafellarF]
  rw [mem_prodPairOp_iff, mem_ofFun_iff]
  simp only [WithLp.ofLp_neg, Prod.fst_neg, Prod.snd_neg, Pi.zero_apply, neg_neg]
  have hfm : TauCeti.fenchelConjugate (innerₗ H₂).flip
      (TauCeti.fenchelConjugate (innerₗ H₂) r) (L z.ofLp.1) = r (L z.ofLp.1) := by
    have hflip : (innerₗ H₂).flip = innerₗ H₂ := by
      ext x y
      exact real_inner_comm x y
    rw [hflip]
    exact congrArg (fun φ ↦ φ (L z.ofLp.1))
      (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hr_conv hr_lsc hr_bot)
  have hrec := TauCeti.mem_subdifferential_fenchelConjugate_iff (innerₗ H₂)
    (x := L z.ofLp.1) (y := z.ofLp.2) hfm
  have hflip : (innerₗ H₂).flip = innerₗ H₂ := by
    ext x y
    exact real_inner_comm x y
  rw [hflip] at hrec
  rw [hrec, neg_eq_zero]

/-- **Saddle-point and primal optimality consequence of `mem_lowerSolSet_fenchelRockafellar_iff`**:
every $(\bar{v}, \bar{w}) \in \mathrm{zer}(\mathbb{A}_{\mathrm{FR}} + \mathbb{F}_{\mathrm{FR}})$
satisfies $\mathcal{L}(\bar{v}, w) \le \mathcal{L}(\bar{v}, \bar{w}) \le \mathcal{L}(v, \bar{w})$
for all $v \in H_1, w \in H_2$, and minimizes $f(v) + r(Lv)$ over all $v \in H_1$. -/
theorem fenchelRockafellar_saddle_and_min_of_mem {f : H₁ → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    {gradF : H₁ → H₁} (hgradF : ∀ v : H₁, HasGradientAt f (gradF v) v)
    {r : H₂ → EReal} (hr_conv : Convex ℝ {p : H₂ × ℝ | r p.1 ≤ (p.2 : EReal)})
    (hr_lsc : LowerSemicontinuous r) (hr_bot : ∀ y : H₂, r y ≠ ⊥)
    (L : H₁ →L[ℝ] H₂) {z : WithLp 2 (H₁ × H₂)}
    (hz : z ∈ lowerSolSet (fenchelRockafellarA (H₁ := H₁) r) (fenchelRockafellarF gradF L)) :
    (∀ w : H₂, fenchelRockafellarLagrangian f r L z.ofLp.1 w ≤
        fenchelRockafellarLagrangian f r L z.ofLp.1 z.ofLp.2) ∧
      (∀ v : H₁, fenchelRockafellarLagrangian f r L z.ofLp.1 z.ofLp.2 ≤
        fenchelRockafellarLagrangian f r L v z.ofLp.2) ∧
      (∀ v : H₁, (f z.ofLp.1 : EReal) + r (L z.ofLp.1) ≤ (f v : EReal) + r (L v)) := by
  obtain ⟨hstat, hsub⟩ :=
    (mem_lowerSolSet_fenchelRockafellar_iff hr_conv hr_lsc hr_bot L z).mp hz
  set v_bar := z.ofLp.1
  set w_bar := z.ofLp.2
  have hfy : r (L v_bar) + TauCeti.fenchelConjugate (innerₗ H₂) r w_bar =
      (⟪L v_bar, w_bar⟫_ℝ : EReal) := by
    have h := (TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq (innerₗ H₂)).mp hsub
    rwa [innerₗ_apply_apply] at h
  have hr_top : r (L v_bar) ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H₂) hsub
  have hw_top : TauCeti.fenchelConjugate (innerₗ H₂) r w_bar ≠ ⊤ :=
    TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ H₂) hsub
  have hw_bot : TauCeti.fenchelConjugate (innerₗ H₂) r w_bar ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (innerₗ H₂) hr_top w_bar
  have hreal_fy : (r (L v_bar)).toReal +
      (TauCeti.fenchelConjugate (innerₗ H₂) r w_bar).toReal = ⟪L v_bar, w_bar⟫_ℝ := by
    have h := hfy
    rw [← EReal.coe_toReal hr_top (hr_bot (L v_bar)),
      ← EReal.coe_toReal hw_top hw_bot, ← EReal.coe_add, EReal.coe_eq_coe_iff] at h
    exact h
  have hsaddle_eq : fenchelRockafellarLagrangian f r L v_bar w_bar =
      (f v_bar : EReal) + r (L v_bar) := by
    dsimp only [fenchelRockafellarLagrangian]
    rw [← EReal.coe_toReal hw_top hw_bot, ← EReal.coe_toReal hr_top (hr_bot (L v_bar)),
      ← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    linarith
  have hprimal_le : ∀ v : H₁, f v_bar + ⟪L v_bar, w_bar⟫_ℝ ≤ f v + ⟪L v, w_bar⟫_ℝ := by
    intro v
    have hf_sub := inner_grad_sub_le_of_convexOn hf_conv (hgradF v_bar) v
    have hadj_term : ⟪L (v - v_bar), w_bar⟫_ℝ = ⟪L.adjoint w_bar, v - v_bar⟫_ℝ := by
      rw [real_inner_comm, ← ContinuousLinearMap.adjoint_inner_left]
    have hadj : ⟪gradF v_bar, v - v_bar⟫_ℝ + ⟪L (v - v_bar), w_bar⟫_ℝ = 0 := by
      rw [hadj_term, ← inner_add_left, hstat, inner_zero_left]
    rw [map_sub, inner_sub_left] at hadj
    linarith
  refine ⟨fun w ↦ ?_, fun v ↦ ?_, fun v ↦ ?_⟩
  · rw [hsaddle_eq, compositeBilevel_primal_eq_iSup_lagrangian f hr_conv hr_lsc hr_bot L v_bar]
    exact le_iSup (fun w' ↦ fenchelRockafellarLagrangian f r L v_bar w') w
  · dsimp only [fenchelRockafellarLagrangian]
    have hcoe : ((f v_bar : EReal) + (⟪L v_bar, w_bar⟫_ℝ : EReal)) ≤
        ((f v : EReal) + (⟪L v, w_bar⟫_ℝ : EReal)) := by
      rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      exact hprimal_le v
    exact EReal.sub_le_sub hcoe le_rfl
  · rw [← hsaddle_eq]
    calc fenchelRockafellarLagrangian f r L v_bar w_bar
        ≤ fenchelRockafellarLagrangian f r L v w_bar := by
          dsimp only [fenchelRockafellarLagrangian]
          exact EReal.sub_le_sub (by
            rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
            exact hprimal_le v) le_rfl
      _ ≤ ⨆ w : H₂, fenchelRockafellarLagrangian f r L v w :=
          le_iSup (fun w ↦ fenchelRockafellarLagrangian f r L v w) w_bar
      _ = (f v : EReal) + r (L v) :=
          (compositeBilevel_primal_eq_iSup_lagrangian f hr_conv hr_lsc hr_bot L v).symm

/-- **Non-cocoercivity of the Fenchel–Rockafellar saddle operator**: on any
nontrivial real Hilbert space $H$, for $f = 0$ and $L = \mathrm{id}$, the operator
$\mathbb{F}_{\mathrm{FR}}(v, w) = (w, -v)$ is not $\beta$-cocoercive for any $\beta > 0$. -/
theorem not_isCocoercive_fenchelRockafellarF {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] {c : ℝ} (hc : 0 < c) :
    ¬ IsCocoercive c (fenchelRockafellarF (0 : H → H) (ContinuousLinearMap.id ℝ H)) := by
  intro hco
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let z₁ : WithLp 2 (H × H) := WithLp.toLp 2 (v, (0 : H))
  let z₂ : WithLp 2 (H × H) := WithLp.toLp 2 ((0 : H), (0 : H))
  have hineq := hco z₁ z₂
  have hinner : ⟪fenchelRockafellarF (0 : H → H) (ContinuousLinearMap.id ℝ H) z₁ -
      fenchelRockafellarF (0 : H → H) (ContinuousLinearMap.id ℝ H) z₂, z₁ - z₂⟫_ℝ = 0 := by
    rw [WithLp.prod_inner_apply]
    simp [fenchelRockafellarF, z₁, z₂]
  have hnorm_sq : ‖fenchelRockafellarF (0 : H → H) (ContinuousLinearMap.id ℝ H) z₁ -
      fenchelRockafellarF (0 : H → H) (ContinuousLinearMap.id ℝ H) z₂‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [fenchelRockafellarF, z₁, z₂]
  rw [hinner, hnorm_sq] at hineq
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  linarith [mul_pos hc hv_pos]

end CompositeBilevelSaddlePoint

end SimpleBilevelExample

/-! ### Example 2: Equilibrium Selection in Nash Games -/

section NashEquilibriumSelection

/-- Product strategy set $\mathcal{X} = \prod_{i} \mathcal{X}_i$ inside the $L^2$ Hilbert product
`PiLp 2 (fun _ : ι ↦ H)`. -/
def nashStrategySet {ι H : Type*} (X : ι → Set H) : Set (PiLp 2 (fun _ : ι ↦ H)) :=
  {x | ∀ i, x i ∈ X i}

/-- Definitional unfolding of `nashStrategySet`. -/
theorem nashStrategySet_def {ι H : Type*} (X : ι → Set H) :
    nashStrategySet X = {x | ∀ i, x i ∈ X i} := rfl

/-- Membership characterization for `nashStrategySet`. -/
@[simp, grind =]
theorem mem_nashStrategySet_iff {ι H : Type*} {X : ι → Set H} {x : PiLp 2 (fun _ : ι ↦ H)} :
    x ∈ nashStrategySet X ↔ ∀ i, x i ∈ X i := Iff.rfl

/-- Pseudo-gradient operator $\mathbb{F}(x) = (\nabla_{x_i} f_i(x))_i$ for an $N$-player Nash
game. -/
def nashGameOp {ι H : Type*} (F_grad : ι → PiLp 2 (fun _ : ι ↦ H) → H)
    (x : PiLp 2 (fun _ : ι ↦ H)) : PiLp 2 (fun _ : ι ↦ H) :=
  WithLp.toLp 2 (fun i ↦ F_grad i x)

/-- Definitional unfolding of `nashGameOp`. -/
theorem nashGameOp_def {ι H : Type*} (F_grad : ι → PiLp 2 (fun _ : ι ↦ H) → H)
    (x : PiLp 2 (fun _ : ι ↦ H)) :
    nashGameOp F_grad x = WithLp.toLp 2 (fun i ↦ F_grad i x) := rfl

/-- Coordinate evaluation of `nashGameOp`. -/
@[simp]
theorem nashGameOp_apply {ι H : Type*} (F_grad : ι → PiLp 2 (fun _ : ι ↦ H) → H)
    (x : PiLp 2 (fun _ : ι ↦ H)) (i : ι) :
    nashGameOp F_grad x i = F_grad i x := rfl

/-- Nash equilibrium set $\mathrm{NE}(\Gamma)$ of the game $\Gamma = \{f_i, \mathcal{X}_i\}$. -/
def nashEquilibria {ι H : Type*} [DecidableEq ι] (X : ι → Set H)
    (f : ι → PiLp 2 (fun _ : ι ↦ H) → ℝ) : Set (PiLp 2 (fun _ : ι ↦ H)) :=
  {x ∈ nashStrategySet X |
    ∀ i (y : H), y ∈ X i → f i x ≤ f i (WithLp.toLp 2 (Function.update x.ofLp i y))}

/-- Definitional unfolding of `nashEquilibria`. -/
theorem nashEquilibria_def {ι H : Type*} [DecidableEq ι] (X : ι → Set H)
    (f : ι → PiLp 2 (fun _ : ι ↦ H) → ℝ) :
    nashEquilibria X f =
      {x ∈ nashStrategySet X |
        ∀ i (y : H), y ∈ X i → f i x ≤ f i (WithLp.toLp 2 (Function.update x.ofLp i y))} := rfl

/-- Nonemptiness of `nashStrategySet` when each player's strategy set `X i` is nonempty. -/
theorem nonempty_nashStrategySet {ι H : Type*} {X : ι → Set H} (hX : ∀ i, (X i).Nonempty) :
    (nashStrategySet X).Nonempty := by
  choose x hx using hX
  exact ⟨WithLp.toLp 2 x, hx⟩

/-- Convexity of `nashStrategySet` when each player's strategy set `X i` is convex. -/
theorem convex_nashStrategySet {ι H : Type*} [NormedAddCommGroup H] [Module ℝ H]
    {X : ι → Set H} (hX : ∀ i, Convex ℝ (X i)) :
    Convex ℝ (nashStrategySet X) := by
  intro x hx y hy a b ha hb hab i
  rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
  exact hX i (hx i) (hy i) ha hb hab

/-- Closedness of `nashStrategySet` when each player's strategy set `X i` is closed. -/
theorem isClosed_nashStrategySet {ι H : Type*} [TopologicalSpace H] {X : ι → Set H}
    (hX : ∀ i, IsClosed (X i)) :
    IsClosed (nashStrategySet X) := by
  have hset : nashStrategySet X = ⋂ i : ι, {x : PiLp 2 (fun _ : ι ↦ H) | x i ∈ X i} := by
    ext x
    simp
  rw [hset]
  exact isClosed_iInter fun i ↦ (hX i).preimage (PiLp.continuous_apply 2 _ i)

/-- Maximal monotonicity of $\mathbb{A} = \mathrm{N}_{\mathcal{X}}$ when each player's strategy
set $\mathcal{X}_i$ is nonempty, closed, and convex. -/
theorem isMaximalMonotone_convexNormalCone_nashStrategySet {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {X : ι → Set H}
    (hX_ne : ∀ i, (X i).Nonempty) (hX_closed : ∀ i, IsClosed (X i))
    (hX_conv : ∀ i, Convex ℝ (X i)) :
    IsMaximalMonotone (convexNormalCone (nashStrategySet X)) :=
  isMaximalMonotone_convexNormalCone (nonempty_nashStrategySet hX_ne)
    (isClosed_nashStrategySet hX_closed) (convex_nashStrategySet hX_conv)

/-- **Nash equilibrium variational inequality reformulation (Section 1, Example 2)**: when each
player's payoff $y_i \mapsto f_i(x_i \mapsto y_i, x_{-i})$ is convex and differentiable with partial
gradient $\nabla_{x_i} f_i(x)$ on convex $\mathcal{X}_i$, the Nash equilibrium set coincides with
$\mathrm{zer}(\mathrm{N}_{\mathcal{X}} + \mathbb{F})$. -/
theorem nashEquilibria_eq_lowerSolSet {ι H : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {X : ι → Set H} (hX_conv : ∀ i, Convex ℝ (X i))
    {f : ι → PiLp 2 (fun _ : ι ↦ H) → ℝ}
    {F_grad : ι → PiLp 2 (fun _ : ι ↦ H) → H}
    (hf_conv : ∀ i (x : PiLp 2 (fun _ : ι ↦ H)),
      ConvexOn ℝ Set.univ (fun y : H ↦ f i (WithLp.toLp 2 (Function.update x.ofLp i y))))
    (hf_grad : ∀ i (x : PiLp 2 (fun _ : ι ↦ H)),
      HasGradientAt (fun y : H ↦ f i (WithLp.toLp 2 (Function.update x.ofLp i y)))
        (F_grad i x) (x i)) :
    nashEquilibria X f =
      lowerSolSet (convexNormalCone (nashStrategySet X)) (nashGameOp F_grad) := by
  ext x
  rw [mem_lowerSolSet_iff, mem_convexNormalCone_iff]
  change (x ∈ nashStrategySet X ∧
      ∀ i (y : H), y ∈ X i → f i x ≤ f i (WithLp.toLp 2 (Function.update x.ofLp i y))) ↔
    x ∈ nashStrategySet X ∧ ∀ v ∈ nashStrategySet X, ⟪-nashGameOp F_grad x, v - x⟫_ℝ ≤ 0
  refine and_congr_right fun hx ↦ ?_
  have hvi_coord :
      (∀ i (y : H), y ∈ X i → f i x ≤ f i (WithLp.toLp 2 (Function.update x.ofLp i y))) ↔
        ∀ i (y : H), y ∈ X i → 0 ≤ ⟪F_grad i x, y - x i⟫_ℝ := by
    refine forall_congr' fun i ↦ ?_
    have hupd_self : WithLp.toLp 2 (Function.update x.ofLp i (x i)) = x := by
      ext j
      simp
    constructor
    · intro hmin y hy
      refine inner_grad_nonneg_of_isMinOn (hX_conv i) (hx i) (hf_grad i x) (fun z hz ↦ ?_) y hy
      rw [hupd_self]
      exact hmin z hz
    · intro hge y hy
      have hconv_le := inner_grad_sub_le_of_convexOn (hf_conv i x) (hf_grad i x) y
      have h0 := hge y hy
      rw [hupd_self] at hconv_le
      linarith
  rw [hvi_coord]
  constructor
  · intro hall v hv
    rw [inner_neg_left, neg_nonpos, PiLp.inner_apply]
    exact Finset.sum_nonneg fun i _ ↦ hall i (v i) (hv i)
  · intro hall i y hy
    let v : PiLp 2 (fun _ : ι ↦ H) := WithLp.toLp 2 (Function.update x.ofLp i y)
    have hv : v ∈ nashStrategySet X := fun j ↦ by
      dsimp only [v]
      by_cases hj : j = i
      · subst hj; simpa using hy
      · simp [hj, hx j]
    have hle := hall v hv
    rw [inner_neg_left, neg_nonpos, PiLp.inner_apply] at hle
    have hsum : ∑ j : ι, ⟪(nashGameOp F_grad x).ofLp j, (v - x).ofLp j⟫_ℝ =
        ⟪F_grad i x, y - x i⟫_ℝ := by
      rw [Finset.sum_eq_single i]
      · simp [v]
      · intro j _ hj
        simp [v, hj]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rwa [hsum] at hle

/-- **Equilibrium selection in Nash games (Section 1, Example 2)**: for a convex differentiable
upper-level loss $g$ with gradient $\nabla g$, selecting a $g$-optimal Nash equilibrium in
$\mathrm{NE}(\Gamma)$ coincides with $\mathrm{upperSolSet}(\mathrm{N}_{\mathcal{X}}, \mathbb{F},
\nabla g)$. -/
theorem nashEquilibriumSelection_eq_upperSolSet {ι H : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {X : ι → Set H} (hX_conv : ∀ i, Convex ℝ (X i))
    {f : ι → PiLp 2 (fun _ : ι ↦ H) → ℝ}
    {F_grad : ι → PiLp 2 (fun _ : ι ↦ H) → H}
    (hf_conv : ∀ i (x : PiLp 2 (fun _ : ι ↦ H)),
      ConvexOn ℝ Set.univ (fun y : H ↦ f i (WithLp.toLp 2 (Function.update x.ofLp i y))))
    (hf_grad : ∀ i (x : PiLp 2 (fun _ : ι ↦ H)),
      HasGradientAt (fun y : H ↦ f i (WithLp.toLp 2 (Function.update x.ofLp i y)))
        (F_grad i x) (x i))
    (hNE_conv : Convex ℝ (nashEquilibria X f))
    {g : PiLp 2 (fun _ : ι ↦ H) → ℝ} (hg_conv : ConvexOn ℝ Set.univ g)
    {gradG : PiLp 2 (fun _ : ι ↦ H) → PiLp 2 (fun _ : ι ↦ H)}
    (hgradG : ∀ x, HasGradientAt g (gradG x) x) :
    {x ∈ nashEquilibria X f | ∀ y ∈ nashEquilibria X f, g x ≤ g y} =
      upperSolSet (convexNormalCone (nashStrategySet X)) (nashGameOp F_grad) gradG := by
  have hne_eq := nashEquilibria_eq_lowerSolSet hX_conv hf_conv hf_grad
  have hS0_conv : Convex ℝ
      (lowerSolSet (convexNormalCone (nashStrategySet X)) (nashGameOp F_grad)) :=
    hne_eq ▸ hNE_conv
  ext x
  rw [Set.mem_ofPred_eq, hne_eq]
  constructor
  · rintro ⟨hx, hmin⟩
    exact (simpleBilevel_upper_iff hS0_conv hg_conv hgradG hx).mpr hmin
  · intro hx_up
    have hx_low : x ∈ lowerSolSet (convexNormalCone (nashStrategySet X)) (nashGameOp F_grad) :=
      upperSolSet_subset_lowerSolSet _ _ _ hx_up
    exact ⟨hx_low, (simpleBilevel_upper_iff hS0_conv hg_conv hgradG hx_low).mp hx_up⟩

end NashEquilibriumSelection

end Papers.arxiv_2508_20872
