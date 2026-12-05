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

public import PaperLib.Optimization.VariationalAnalysis.SubdifferentialSum

/-!
# Primal Lower Regular Functions (`arXiv:2502.13466v1`, Sections 1 & 4)

Formalization of primal lower regular functions on real normed and Banach spaces from
M. Ivanov, M. Konstantinov, and N. Zlateva, *"Subdifferential determination of a primal lower
regular function on a Banach space"* (`arXiv:2502.13466v1`):

1. **Primal lower regularity**: `plrBall` ($\mathrm{plr}_{c,\delta} f$) and `IsPrimalLowerRegular`
   ($\bigcup_{c,\delta > 0} \mathrm{plr}_{c,\delta} f = E$), together with monotonicity,
   translation, and constant-shift invariances.
2. **$F$-regularity and stability**: pointwise Fr\'echet regularity on $\mathrm{plr}_{c,\delta}$
   balls (`isFrechetRegularAt_of_mem_plrBall`), positive scaling stability
   (`mem_plrBall_const_mul`), and convex Lipschitz perturbation stability
   (`mem_plrBall_add_convex`, `mem_plrBall_add_convex_of_setLip_eq`).
3. **Convexity and `[Nontrivial]` witnesses**: global primal lower regularity of continuous convex
   functions (`isPrimalLowerRegular_of_convexOn`) and concrete witnesses separating primal lower
   regular functionals from non-regular functionals.

## Main declarations

- `Papers.arxiv_2502_13466.plrBall`, `Papers.arxiv_2502_13466.IsPrimalLowerRegular`.
- `Papers.arxiv_2502_13466.isFrechetRegularAt_of_mem_plrBall`,
  `Papers.arxiv_2502_13466.mem_plrBall_const_mul`,
  `Papers.arxiv_2502_13466.mem_plrBall_add_convex`,
  `Papers.arxiv_2502_13466.mem_plrBall_add_convex_of_setLip_eq`,
  `Papers.arxiv_2502_13466.zero_mem_plrBall_shift_iff`,
  `Papers.arxiv_2502_13466.mem_plrBall_add_real_const`,
  `Papers.arxiv_2502_13466.mem_plrBall_sub_real_const`.
- `Papers.arxiv_2502_13466.isPrimalLowerRegular_of_convexOn`,
  `Papers.arxiv_2502_13466.exists_nontrivial_isPrimalLowerRegular`,
  `Papers.arxiv_2502_13466.exists_nontrivial_not_isPrimalLowerRegular`.

## Source correspondence

- Definition 1: `plrBall`, `IsPrimalLowerRegular`.
- Section 4 observation (`\cite[Theorem 11.16(a)]{thibault-book}`):
  `isFrechetRegularAt_of_mem_plrBall`.
- Lemma 21: `mem_plrBall_const_mul`, `mem_plrBall_const_mul_Ioo`.
- Lemma 22: `mem_plrBall_add_convex`,
  `mem_plrBall_add_convex_of_setLip_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology VariationalAnalysis PaperLib.VariationalAnalysis
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2502_13466

/-! ### Definition and Basic Properties of Primal Lower Regularity -/

section PrimalLowerRegularDef

/-- The set $\mathrm{plr}_{c,\delta} f$ of points $\bar{x} \in E$ where $f$ is primal lower regular
with coefficient $c > 0$ and radius $\delta > 0$: for all $x, y \in B^\circ(\bar{x}; \delta)$ and
$p \in \partial f(x)$,
$f(y) \ge f(x) + p(y - x) - c(1 + \|p\|)\|y - x\|^2$. -/
def plrBall {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → EReal) (c δ : ℝ) : Set E :=
  {xBar | 0 < c ∧ 0 < δ ∧
    ∀ x ∈ Metric.ball xBar δ, ∀ y ∈ Metric.ball xBar δ,
      ∀ p ∈ clarkeRockafellarSubdiff f x,
        f x + ((p (y - x) - c * (1 + ‖p‖) * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤ f y}

/-- Definitional unfolding of `plrBall`. -/
theorem plrBall_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → EReal) (c δ : ℝ) :
    plrBall f c δ =
      {xBar | 0 < c ∧ 0 < δ ∧
        ∀ x ∈ Metric.ball xBar δ, ∀ y ∈ Metric.ball xBar δ,
          ∀ p ∈ clarkeRockafellarSubdiff f x,
            f x + ((p (y - x) - c * (1 + ‖p‖) * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤ f y} := rfl

/-- Membership characterization for `plrBall`. -/
@[simp, grind =]
theorem mem_plrBall_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EReal} {c δ : ℝ} {xBar : E} :
    xBar ∈ plrBall f c δ ↔
      0 < c ∧ 0 < δ ∧
      ∀ x ∈ Metric.ball xBar δ, ∀ y ∈ Metric.ball xBar δ,
        ∀ p ∈ clarkeRockafellarSubdiff f x,
          f x + ((p (y - x) - c * (1 + ‖p‖) * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤ f y := Iff.rfl

/-- Any membership $\bar{x} \in \mathrm{plr}_{c,\delta} f$ forces $c > 0$. -/
theorem plrBall_pos_coeff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EReal} {c δ : ℝ} {xBar : E} (hx : xBar ∈ plrBall f c δ) : 0 < c := hx.1

/-- Any membership $\bar{x} \in \mathrm{plr}_{c,\delta} f$ forces $\delta > 0$. -/
theorem plrBall_pos_radius {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EReal} {c δ : ℝ} {xBar : E} (hx : xBar ∈ plrBall f c δ) : 0 < δ := hx.2.1

/-- Real-valued quadratic lower bound on `plrBall` when $f(y) < +\infty$. -/
theorem toReal_add_sub_le_of_mem_plrBall {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → EReal} {c δ : ℝ} {xBar x y : E} {p : E →L[ℝ] ℝ}
    (hxBar : xBar ∈ plrBall f c δ) (hx : x ∈ Metric.ball xBar δ) (hy : y ∈ Metric.ball xBar δ)
    (hp : p ∈ clarkeRockafellarSubdiff f x) (hy_top : f y ≠ ⊤) :
    (f x).toReal + p (y - x) - c * (1 + ‖p‖) * ‖y - x‖ ^ 2 ≤ (f y).toReal := by
  have hx_bot : f x ≠ ⊥ := hp.1
  have hx_top : f x ≠ ⊤ := hp.2.1
  have hle := hxBar.2.2 x hx y hy p hp
  have hy_bot : f y ≠ ⊥ := by
    have hlhs : f x + ((p (y - x) - c * (1 + ‖p‖) * ‖y - x‖ ^ 2 : ℝ) : EReal) ≠ ⊥ := by
      rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_add]; exact EReal.coe_ne_bot _
    exact ne_bot_of_le_ne_bot hlhs hle
  rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_toReal hy_top hy_bot, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hle
  linarith

/-- Monotonicity of $\mathrm{plr}_{c,\delta} f$: increasing $c$ or shrinking $\delta > 0$ preserves
membership, as does recentering onto a sub-ball
$B^\circ(x_1; \delta_1) \subseteq B^\circ(\bar{x}; \delta)$. -/
theorem plrBall_mono_ball {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EReal} {c₁ c₂ δ₁ δ₂ : ℝ} {x₁ x₂ : E} (hx₁ : x₁ ∈ plrBall f c₁ δ₁)
    (hc : c₁ ≤ c₂) (hδ₂ : 0 < δ₂) (hsub : Metric.ball x₂ δ₂ ⊆ Metric.ball x₁ δ₁) :
    x₂ ∈ plrBall f c₂ δ₂ := by
  refine ⟨hx₁.1.trans_le hc, hδ₂, fun x hx y hy p hp ↦ ?_⟩
  refine le_trans ?_ (hx₁.2.2 x (hsub hx) y (hsub hy) p hp)
  have hx_bot : f x ≠ ⊥ := hp.1
  have hx_top : f x ≠ ⊤ := hp.2.1
  rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hnonneg : 0 ≤ (1 + ‖p‖) * ‖y - x‖ ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hc hnonneg]

/-- Monotonicity of $\mathrm{plr}_{c,\delta} f$ in $c$ and $\delta$ at a fixed center $\bar{x}$. -/
theorem plrBall_mono {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EReal} {c₁ c₂ δ₁ δ₂ : ℝ} {xBar : E} (hx : xBar ∈ plrBall f c₁ δ₁)
    (hc : c₁ ≤ c₂) (hδ₂ : 0 < δ₂) (hδ : δ₂ ≤ δ₁) : xBar ∈ plrBall f c₂ δ₂ :=
  plrBall_mono_ball hx hc hδ₂ (Metric.ball_subset_ball hδ)

/-- Global primal lower regularity: $f : E \to \overline{\mathbb{R}}$ is *primal lower regular* if
$\bigcup_{c, \delta > 0} \mathrm{plr}_{c,\delta} f = E$. -/
def IsPrimalLowerRegular {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → EReal) : Prop :=
  (⋃ (c : ℝ) (_ : 0 < c) (δ : ℝ) (_ : 0 < δ), plrBall f c δ) = Set.univ

/-- Definitional unfolding of `IsPrimalLowerRegular`. -/
theorem isPrimalLowerRegular_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → EReal) :
    IsPrimalLowerRegular f =
      ((⋃ (c : ℝ) (_ : 0 < c) (δ : ℝ) (_ : 0 < δ), plrBall f c δ) = Set.univ) := rfl

/-- Pointwise existential characterization of `IsPrimalLowerRegular`. -/
@[simp, grind =]
theorem isPrimalLowerRegular_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EReal} :
    IsPrimalLowerRegular f ↔
      ∀ xBar : E, ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ), xBar ∈ plrBall f c δ := by
  simp only [isPrimalLowerRegular_def, Set.eq_univ_iff_forall, Set.mem_iUnion, exists_prop]

end PrimalLowerRegularDef

/-! ### Pointwise F-Regularity and Stability Under Scaling and Convex Perturbations -/

section RegularityAndStability

/-- Every point inside $B^\circ(\bar{x}; \delta)$ for $\bar{x} \in \mathrm{plr}_{c,\delta} f$ is a
point of Fr\'echet regularity ($F$-regularity) of $f$. -/
theorem isFrechetRegularAt_of_mem_plrBall {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → EReal} {c δ : ℝ} {xBar x : E}
    (hxBar : xBar ∈ plrBall f c δ) (hx : x ∈ Metric.ball xBar δ) :
    IsFrechetRegularAt f x := by
  refine IsFrechetRegularAt.of_clarkeRockafellarSubdiff_subset fun p hp ↦ ?_
  have hx_bot : f x ≠ ⊥ := hp.1
  have hx_top : f x ≠ ⊤ := hp.2.1
  refine mem_frechetSubdiff_iff.2 ⟨hx_bot, hx_top, fun ε hε ↦ ?_⟩
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.1 (Metric.isOpen_ball.mem_nhds hx)
  set K : ℝ := c * (1 + ‖p‖)
  have hK_pos : 0 < K := mul_pos hxBar.1 (by positivity)
  set r₂ : ℝ := ε / K
  refine Metric.eventually_nhds_iff.2 ⟨min r₁ r₂, lt_min hr₁ (div_pos hε hK_pos), fun y hy ↦ ?_⟩
  have hy_ball : y ∈ Metric.ball xBar δ :=
    hball₁ (Metric.ball_subset_ball (min_le_left _ _) hy)
  have hy_norm : ‖y - x‖ < r₂ := by
    simpa [Metric.mem_ball, dist_eq_norm] using Metric.ball_subset_ball (min_le_right _ _) hy
  have hquad : c * (1 + ‖p‖) * ‖y - x‖ ^ 2 ≤ ε * ‖y - x‖ := by
    have h1 : K * ‖y - x‖ ≤ ε := (mul_le_mul_of_nonneg_left hy_norm.le hK_pos.le).trans_eq
      (mul_div_cancel₀ ε hK_pos.ne')
    calc c * (1 + ‖p‖) * ‖y - x‖ ^ 2 = (K * ‖y - x‖) * ‖y - x‖ := by dsimp only [K]; ring
      _ ≤ ε * ‖y - x‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have hplr := hxBar.2.2 x hx y hy_ball p hp
  have hcoe_le : (((f x).toReal + p (y - x) - ε * ‖y - x‖ : ℝ) : EReal) ≤
      f x + ((p (y - x) - c * (1 + ‖p‖) * ‖y - x‖ ^ 2 : ℝ) : EReal) := by
    conv_rhs => rw [← EReal.coe_toReal hx_top hx_bot]
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith
  exact hcoe_le.trans hplr

private lemma ereal_coe_pos_mul_add {a : ℝ} (ha : 0 < a) (u : EReal) (r : ℝ) :
    (a : EReal) * (u + (r : EReal)) = (a : EReal) * u + ((a * r : ℝ) : EReal) := by
  cases u with
  | bot => rw [EReal.bot_add, EReal.coe_mul_bot_of_pos ha, EReal.bot_add]
  | top => rw [EReal.top_add_coe, EReal.coe_mul_top_of_pos ha, EReal.top_add_coe]
  | coe x => rw [← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, mul_add]

/-- Positive scaling by $\alpha \in (0, 1]$ preserves $\mathrm{plr}_{c,\delta}$ with the same
coefficient $c$ and radius $\delta$. -/
theorem mem_plrBall_const_mul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EReal} {c δ α : ℝ} {xBar : E} (hxBar : xBar ∈ plrBall f c δ)
    (hα_pos : 0 < α) (hα_le : α ≤ 1) :
    xBar ∈ plrBall (fun y ↦ (α : EReal) * f y) c δ := by
  refine ⟨hxBar.1, hxBar.2.1, fun x hx y hy p₁ hp₁ ↦ ?_⟩
  rw [clarkeRockafellarSubdiff_const_mul hα_pos] at hp₁
  obtain ⟨p, hp, rfl⟩ := hp₁
  have hmul := mul_le_mul_of_nonneg_left (hxBar.2.2 x hx y hy p hp) (EReal.coe_nonneg.2 hα_pos.le)
  rw [ereal_coe_pos_mul_add hα_pos] at hmul
  refine le_trans ?_ hmul
  have hfx_bot : (α : EReal) * f x ≠ ⊥ := by
    cases h : f x with
    | bot => exact False.elim (hp.1 h)
    | top => exact False.elim (hp.2.1 h)
    | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
  have hfx_top : (α : EReal) * f x ≠ ⊤ := by
    cases h : f x with
    | bot => exact False.elim (hp.1 h)
    | top => exact False.elim (hp.2.1 h)
    | coe r => rw [← EReal.coe_mul]; exact EReal.coe_ne_top _
  dsimp only
  conv_lhs => arg 1; rw [← EReal.coe_toReal hfx_top hfx_bot]
  conv_rhs => arg 1; rw [← EReal.coe_toReal hfx_top hfx_bot]
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hsmul_apply : α * p (y - x) = (α • p) (y - x) := by simp
  have hnorm_le : α + ‖α • p‖ ≤ 1 + ‖α • p‖ := by linarith
  have hquad_le : c * (α + ‖α • p‖) * ‖y - x‖ ^ 2 ≤ c * (1 + ‖α • p‖) * ‖y - x‖ ^ 2 := by
    have hc0 : 0 ≤ c := hxBar.1.le
    have hn0 : 0 ≤ ‖y - x‖ ^ 2 := sq_nonneg _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm_le hc0) hn0
  linarith [show α * (p (y - x) - c * (1 + ‖p‖) * ‖y - x‖ ^ 2) =
      (α • p) (y - x) - c * (α + ‖α • p‖) * ‖y - x‖ ^ 2 by
    rw [mul_sub, hsmul_apply, norm_smul, Real.norm_of_nonneg hα_pos.le]; ring]

/-- Scaling invariance for $\alpha \in (0, 1)$: if $\bar{x} \in \mathrm{plr}_{c,\delta} f$ and
$\alpha \in (0, 1)$, then $\bar{x} \in \mathrm{plr}_{c,\delta}(\alpha f)$. -/
theorem mem_plrBall_const_mul_Ioo {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EReal} {c δ α : ℝ} {xBar : E} (hxBar : xBar ∈ plrBall f c δ)
    (hα : α ∈ Set.Ioo 0 1) :
    xBar ∈ plrBall (fun y ↦ (α : EReal) * f y) c δ :=
  mem_plrBall_const_mul hxBar hα.1 hα.2.le

private lemma opNorm_le_of_mem_subdifferential_of_setLip_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {h : E → ℝ} {xBar x : E} {δ L : ℝ}
    (hx : x ∈ Metric.ball xBar δ) (hL : 0 ≤ L)
    (hlip : setLip h (Metric.ball xBar δ) ≤ ENNReal.ofReal L)
    {q : E →L[ℝ] ℝ}
    (hq : q ∈ TauCeti.subdifferential (evalPairing E) (fun z ↦ (h z : EReal)) x) :
    ‖q‖ ≤ L := by
  rw [TauCeti.mem_subdifferential_coe_iff] at hq
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (Metric.isOpen_ball.mem_nhds hx)
  have hdir : ∀ w : E, q w ≤ L * ‖w‖ := by
    intro w
    set t : ℝ := r / (2 * (‖w‖ + 1))
    have ht : 0 < t := by positivity
    have hxw_r : x + t • w ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
      have h1 : ‖w‖ ≤ ‖w‖ + 1 := le_add_of_nonneg_right zero_le_one
      have h2 : t * (‖w‖ + 1) = r / 2 := by dsimp only [t]; field_simp
      nlinarith [half_lt_self hr]
    have hxw_δ : x + t • w ∈ Metric.ball xBar δ := hball hxw_r
    have hdist_le : |h (x + t • w) - h x| ≤ L * (t * ‖w‖) := by
      have hlip_le : (setLip h (Metric.ball xBar δ)).toReal ≤ L :=
        ENNReal.toReal_le_of_le_ofReal hL hlip
      have hraw := dist_le_toReal_setLip_mul
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlip) hxw_δ hx
      rw [Real.dist_eq, abs_sub_comm, dist_comm x, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht.le] at hraw
      exact hraw.trans (mul_le_mul_of_nonneg_right hlip_le (by positivity))
    have hconv_ineq : h x + q ((x + t • w) - x) ≤ h (x + t • w) := by
      simpa [evalPairing_apply] using hq (x + t • w)
    rw [add_sub_cancel_left, q.map_smul, smul_eq_mul] at hconv_ineq
    exact le_of_mul_le_mul_left (by linarith [(abs_le.1 hdist_le).2] : t * q w ≤ t * (L * ‖w‖)) ht
  refine ContinuousLinearMap.opNorm_le_bound q hL fun w ↦ ?_
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by have hneg := hdir (-w); rw [q.map_neg, norm_neg] at hneg; linarith, hdir w⟩

/-- Addition of a continuous convex function $h : E \to \mathbb{R}$ with
$\mathrm{Lip}\, h(B^\circ(\bar{x}; \delta)) \le L$ ($L \ge 0$) preserves primal lower regularity:
$\bar{x} \in \mathrm{plr}_{c,\delta} f \implies
\bar{x} \in \mathrm{plr}_{c(L+1),\delta}(f + h)$. -/
theorem mem_plrBall_add_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EReal} {h : E → ℝ} {c δ L : ℝ} {xBar : E}
    (hf_prop : IsProperPotential f) (hf_lsc : LowerSemicontinuous f)
    (hh_conv : ConvexOn ℝ Set.univ h) (hh_cont : Continuous h)
    (hxBar : xBar ∈ plrBall f c δ) (hL : 0 ≤ L)
    (hlip : setLip h (Metric.ball xBar δ) ≤ ENNReal.ofReal L) :
    xBar ∈ plrBall (fun y ↦ f y + (h y : EReal)) (c * (L + 1)) δ := by
  refine ⟨mul_pos hxBar.1 (by positivity), hxBar.2.1, fun x hx y hy ξ hξ ↦ ?_⟩
  have hf_reg : IsFrechetRegularAt f x := isFrechetRegularAt_of_mem_plrBall hxBar hx
  have hh_lip : IsLocallyLipschitzAt h x :=
    isLocallyLipschitzAt_of_convexOn_of_continuousAt hh_conv hh_cont.continuousAt
  have hh_reg : IsFrechetRegularAt (fun z ↦ (h z : EReal)) x :=
    IsFrechetRegularAt.of_convexOn hh_conv hh_cont.continuousAt
  rw [clarkeRockafellarSubdiff_add_coe_of_isFrechetRegularAt hf_prop
    (hf_lsc.lowerSemicontinuousAt x) hh_lip hf_reg hh_reg] at hξ
  obtain ⟨p, hp, q, hq, rfl⟩ := hξ
  rw [clarkeRockafellarSubdiff_coe_eq_subdifferential_of_convexOn hh_conv
    hh_cont.continuousAt] at hq
  have hq_norm : ‖q‖ ≤ L := opNorm_le_of_mem_subdifferential_of_setLip_le hx hL hlip hq
  rw [TauCeti.mem_subdifferential_coe_iff] at hq
  have hhy : h x + q (y - x) ≤ h y := by simpa [evalPairing_apply] using hq y
  have hpf := hxBar.2.2 x hx y hy p hp
  have hx_bot : f x ≠ ⊥ := hp.1
  have hx_top : f x ≠ ⊤ := hp.2.1
  rcases eq_or_ne (f y) ⊤ with hy_top | hy_top
  · simp [hy_top]
  · have hy_bot : f y ≠ ⊥ := hf_prop.ne_bot y
    rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_toReal hy_top hy_bot, ← EReal.coe_add] at hpf
    dsimp only
    conv_lhs => arg 1; arg 1; rw [← EReal.coe_toReal hx_top hx_bot]
    conv_rhs => rw [← EReal.coe_toReal hy_top hy_bot]
    rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    rw [EReal.coe_le_coe_iff] at hpf
    have hp_norm : 1 + ‖p‖ ≤ (L + 1) * (1 + ‖p + q‖) := by
      have h1 : ‖p‖ ≤ ‖p + q‖ + ‖q‖ := by
        simpa [add_sub_cancel_right] using norm_sub_le (p + q) q
      have h2 : 0 ≤ L * ‖p + q‖ := mul_nonneg hL (norm_nonneg _)
      nlinarith
    have hquad_le :
        c * (1 + ‖p‖) * ‖y - x‖ ^ 2 ≤ c * (L + 1) * (1 + ‖p + q‖) * ‖y - x‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hp_norm hxBar.1.le
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖y - x‖)
      linarith
    simp only [add_apply]
    linarith

/-- Exact-equality form of `mem_plrBall_add_convex` matching
$\mathrm{Lip}\, h(B^\circ(\bar{x}; \delta)) = L$. -/
theorem mem_plrBall_add_convex_of_setLip_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EReal} {h : E → ℝ} {c δ L : ℝ} {xBar : E}
    (hf_prop : IsProperPotential f) (hf_lsc : LowerSemicontinuous f)
    (hh_conv : ConvexOn ℝ Set.univ h) (hh_cont : Continuous h)
    (hxBar : xBar ∈ plrBall f c δ) (hL : 0 ≤ L)
    (hlip : setLip h (Metric.ball xBar δ) = ENNReal.ofReal L) :
    xBar ∈ plrBall (fun y ↦ f y + (h y : EReal)) (c * (L + 1)) δ :=
  mem_plrBall_add_convex hf_prop hf_lsc hh_conv hh_cont hxBar hL hlip.le

/-- Domain translation invariance of $\mathrm{plr}_{c,\delta}$:
$0 \in \mathrm{plr}_{c,\delta}(f(\bar{x} + \cdot))$ if and only if
$\bar{x} \in \mathrm{plr}_{c,\delta} f$. -/
theorem zero_mem_plrBall_shift_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EReal} {c δ : ℝ} {xBar : E} :
    (0 : E) ∈ plrBall (fun y ↦ f (xBar + y)) c δ ↔ xBar ∈ plrBall f c δ := by
  simp only [mem_plrBall_iff, Metric.mem_ball, dist_eq_norm, sub_zero]
  refine and_congr_right' (and_congr_right' ?_)
  constructor
  · intro h x hx y hy p hp
    have hp' : p ∈ clarkeRockafellarSubdiff (fun z ↦ f (xBar + z)) (x - xBar) := by
      rwa [mem_clarkeRockafellarSubdiff_shift, add_sub_cancel]
    have h0 := h (x - xBar) hx (y - xBar) hy p hp'
    simpa [add_sub_cancel, sub_sub_sub_cancel_right] using h0
  · intro h x hx y hy p hp
    rw [mem_clarkeRockafellarSubdiff_shift] at hp
    have hx' : ‖(xBar + x) - xBar‖ < δ := by simpa [add_sub_cancel_left] using hx
    have hy' : ‖(xBar + y) - xBar‖ < δ := by simpa [add_sub_cancel_left] using hy
    have h0 := h (xBar + x) hx' (xBar + y) hy' p hp
    simpa [add_sub_add_left_eq_sub] using h0

/-- Adding a finite real constant preserves $\mathrm{plr}_{c,\delta}$. -/
theorem mem_plrBall_add_real_const {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EReal} {c δ : ℝ} {xBar : E} (a : ℝ) (hx : xBar ∈ plrBall f c δ) :
    xBar ∈ plrBall (fun y ↦ f y + (a : EReal)) c δ := by
  refine ⟨hx.1, hx.2.1, fun x hx_ball y hy_ball p hp ↦ ?_⟩
  rw [clarkeRockafellarSubdiff_add_real_const] at hp
  have hle := hx.2.2 x hx_ball y hy_ball p hp
  have hx_bot : f x ≠ ⊥ := hp.1
  have hx_top : f x ≠ ⊤ := hp.2.1
  rcases eq_or_ne (f y) ⊤ with hy_top | hy_top
  · simp [hy_top]
  · have hy_bot : f y ≠ ⊥ := by
      have hlhs : f x + ((p (y - x) - c * (1 + ‖p‖) * ‖y - x‖ ^ 2 : ℝ) : EReal) ≠ ⊥ := by
        rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_add]; exact EReal.coe_ne_bot _
      exact ne_bot_of_le_ne_bot hlhs hle
    rw [← EReal.coe_toReal hx_top hx_bot, ← EReal.coe_toReal hy_top hy_bot, ← EReal.coe_add] at hle
    dsimp only
    conv_lhs => arg 1; arg 1; rw [← EReal.coe_toReal hx_top hx_bot]
    conv_rhs => arg 1; rw [← EReal.coe_toReal hy_top hy_bot]
    rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    rw [EReal.coe_le_coe_iff] at hle
    linarith

/-- Subtracting a finite real constant preserves $\mathrm{plr}_{c,\delta}$. -/
theorem mem_plrBall_sub_real_const {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EReal} {c δ : ℝ} {xBar : E} (a : ℝ) (hx : xBar ∈ plrBall f c δ) :
    xBar ∈ plrBall (fun y ↦ f y - (a : EReal)) c δ := by
  simpa [sub_eq_add_neg, EReal.coe_neg] using mem_plrBall_add_real_const (-a) hx

end RegularityAndStability

/-! ### Convexity and Nontrivial Witnesses -/

section Witnesses

/-- Every continuous finite convex function $h : E \to \mathbb{R}$ is globally primal lower regular
(indeed, $\bar{x} \in \mathrm{plr}_{c,\delta} h$ for all $\bar{x} \in E$ and $c, \delta > 0$). -/
theorem isPrimalLowerRegular_of_convexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → ℝ} (hh_conv : ConvexOn ℝ Set.univ h) (hh_cont : Continuous h) :
    IsPrimalLowerRegular (fun y ↦ (h y : EReal)) := by
  rw [isPrimalLowerRegular_iff]
  refine fun xBar ↦
    ⟨1, zero_lt_one, 1, zero_lt_one, zero_lt_one, zero_lt_one, fun x _ y _ p hp ↦ ?_⟩
  rw [clarkeRockafellarSubdiff_coe_eq_subdifferential_of_convexOn hh_conv hh_cont.continuousAt,
    TauCeti.mem_subdifferential_coe_iff] at hp
  have hsub : h x + p (y - x) ≤ h y := by simpa [evalPairing_apply] using hp y
  dsimp only
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  have hquad : 0 ≤ 1 * (1 + ‖p‖) * ‖y - x‖ ^ 2 := by positivity
  linarith

/-- Non-vacuity and non-triviality witness: on any nontrivial real normed space,
$f(x) := \|x\|$ is non-constant, proper, lower semicontinuous, and globally primal lower regular. -/
theorem exists_nontrivial_isPrimalLowerRegular (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ∃ (f : E → EReal) (a b : E),
      a ≠ b ∧ f a ≠ f b ∧ IsProperPotential f ∧ LowerSemicontinuous f ∧
        IsPrimalLowerRegular f := by
  obtain ⟨b, hb⟩ := exists_ne (0 : E)
  have hconv : ConvexOn ℝ Set.univ (fun x : E ↦ ‖x‖) := by
    refine ⟨convex_univ, fun x _ y _ r s hr hs _ ↦ ?_⟩; simp only [smul_eq_mul]
    calc ‖r • x + s • y‖ ≤ ‖r • x‖ + ‖s • y‖ := norm_add_le _ _
      _ = r * ‖x‖ + s * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hr, Real.norm_of_nonneg hs]
  refine ⟨fun x : E ↦ (‖x‖ : EReal), 0, b, hb.symm, fun h ↦ ?_,
    ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
    (continuous_coe_real_ereal.comp continuous_norm).lowerSemicontinuous,
    isPrimalLowerRegular_of_convexOn hconv continuous_norm⟩
  dsimp only at h
  rw [norm_zero, EReal.coe_zero, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at h
  exact hb (norm_eq_zero.1 h.symm)

/-- Separation witness: on any nontrivial real normed space, $f(x) := -\|x\|$ is non-constant,
proper, and lower semicontinuous, yet fails primal lower regularity at $0$ (hence is not primal
lower regular). -/
theorem exists_nontrivial_not_isPrimalLowerRegular (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ∃ (f : E → EReal) (a b : E),
      a ≠ b ∧ f a ≠ f b ∧ IsProperPotential f ∧ LowerSemicontinuous f ∧
        ¬ IsPrimalLowerRegular f := by
  obtain ⟨b, hb⟩ := exists_ne (0 : E)
  let f : E → EReal := fun x ↦ ((-‖x‖ : ℝ) : EReal)
  refine ⟨f, 0, b, hb.symm, fun h ↦ ?_,
    ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
    (continuous_coe_real_ereal.comp continuous_norm.neg).lowerSemicontinuous, fun hplr ↦ ?_⟩
  · dsimp only [f] at h
    rw [norm_zero, neg_zero, EReal.coe_zero, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at h
    exact hb (norm_eq_zero.1 (neg_eq_zero.1 h.symm))
  · obtain ⟨c, hc, δ, hδ, hball⟩ := (isPrimalLowerRegular_iff.1 hplr) 0
    have hreg : IsFrechetRegularAt f 0 :=
      isFrechetRegularAt_of_mem_plrBall hball (Metric.mem_ball_self hδ)
    have hh_lip : IsLocallyLipschitzAt (fun x : E ↦ -‖x‖) 0 :=
      (isLocallyLipschitzWithAt_norm 0).neg.isLocallyLipschitzAt
    have h0_mem : (0 : E →L[ℝ] ℝ) ∈ clarkeRockafellarSubdiff f 0 := by
      rw [clarkeRockafellarSubdiff_coe_eq_clarkeSubdiff hh_lip, mem_clarkeSubdiff_iff]
      intro v; rw [clarkeDirDeriv_neg_fun, clarkeDirDeriv_norm_zero (-v), norm_neg, zero_apply,
        EReal.coe_zero, EReal.coe_nonneg]; exact norm_nonneg v
    rw [← isFrechetRegularAt_iff.1 hreg] at h0_mem
    obtain ⟨r, hr, hfr⟩ :=
      Metric.mem_nhds_iff.1 ((mem_frechetSubdiff_coe_iff.1 h0_mem) (1 / 2) (by norm_num))
    let y : E := (r / (2 * ‖b‖)) • b
    have hb_pos : 0 < ‖b‖ := norm_pos_iff.2 hb
    have hy_norm : ‖y‖ = r / 2 := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]; field_simp
    have hineq := hfr (by rw [Metric.mem_ball, dist_zero_right, hy_norm]; exact half_lt_self hr)
    simp only [norm_zero, neg_zero, zero_apply, zero_add, sub_zero, one_div] at hineq
    change 0 - 2⁻¹ * ‖y‖ ≤ -‖y‖ at hineq
    have hy_pos : 0 < ‖y‖ := by rw [hy_norm]; positivity
    linarith

end Witnesses

end Papers.arxiv_2502_13466
