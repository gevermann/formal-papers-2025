module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Ryznar, "On the mean exit time from
   a ball for a symmetric stable process", arXiv:2503.12272, https://arxiv.org/abs/2503.12272v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_12272/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2503_12272.OneDimGetoor

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Directional Principal-Value Jump Operators and Radial Ball Profiles

Analytic jump-operator foundations for the mean exit time from a Euclidean ball of a symmetric
$\alpha$-stable process ($\alpha \in (0, 2)$). Building on the one-dimensional Getoor identity in
`Papers.arxiv_2503_12272.OneDimGetoor`, we formalize the $d$-dimensional radial ball profile
$S_r(x) = c_\alpha (r^2 - \|x\|^2)_+^{\alpha / 2}$ with its regularity properties, the directional
principal-value operator $\mathcal{K}_v$ with symmetric second-difference representation, positive
homogeneity, and orthogonal equivariance, and the $d$-dimensional directional and spherical
matrix-weighted evaluations on the open ball $B_r$.

## Main declarations

* `Papers.arxiv_2503_12272.ballProfile`, `Papers.arxiv_2503_12272.ballProfile_nonneg`,
  `Papers.arxiv_2503_12272.ballProfile_le`,
  `Papers.arxiv_2503_12272.ballProfile_eq_zero_of_le_norm`,
  `Papers.arxiv_2503_12272.ballProfile_le_of_le_norm`,
  `Papers.arxiv_2503_12272.continuous_ballProfile`,
  `Papers.arxiv_2503_12272.uniformContinuous_ballProfile`,
  `Papers.arxiv_2503_12272.contDiffOn_ballProfile`
* `Papers.arxiv_2503_12272.truncDirJumpOp`, `Papers.arxiv_2503_12272.HasDirJumpPVAt`,
  `Papers.arxiv_2503_12272.dirJumpOp`,
  `Papers.arxiv_2503_12272.HasDirJumpPVAt.dirJumpOp_eq`,
  `Papers.arxiv_2503_12272.truncDirJumpOp_eq_setIntegral_Ioi_symmDiff`,
  `Papers.arxiv_2503_12272.hasDirJumpPVAt_of_integrableOn_symmDiff`,
  `Papers.arxiv_2503_12272.hasDirJumpPVAt_iff_unit`,
  `Papers.arxiv_2503_12272.dirJumpOp_eq_norm_rpow_mul_unit`,
  `Papers.arxiv_2503_12272.dirJumpOp_comp_linearIsometryEquiv`
* `Papers.arxiv_2503_12272.hasDirJumpPVAt_ballProfile`,
  `Papers.arxiv_2503_12272.dirJumpOp_ballProfile`,
  `Papers.arxiv_2503_12272.sphericalMatrixJumpOp`,
  `Papers.arxiv_2503_12272.sphericalMatrixJumpOp_ballProfile`,
  `Papers.arxiv_2503_12272.tendsto_integral_truncDirJumpOp_ballProfile`,
  `Papers.arxiv_2503_12272.sphericalMatrixJumpOp_ballProfile_of_isometry`
* Concrete non-vacuity benchmarks: `Papers.arxiv_2503_12272.ballProfile_twoDim_origin`,
  `Papers.arxiv_2503_12272.dirJumpOp_ballProfile_twoDim_origin`,
  `Papers.arxiv_2503_12272.sphericalMatrixJumpOp_ballProfile_twoDim_dirac`

## Source correspondence

* `main.tex` (`arXiv:2503.12272v1`):
  * Section 2, `\eqref{scaling}`: `Papers.arxiv_2503_12272.truncDirJumpOp`,
    `Papers.arxiv_2503_12272.HasDirJumpPVAt`, `Papers.arxiv_2503_12272.dirJumpOp`,
    `Papers.arxiv_2503_12272.hasDirJumpPVAt_iff_unit`,
    `Papers.arxiv_2503_12272.dirJumpOp_eq_norm_rpow_mul_unit`,
    `Papers.arxiv_2503_12272.dirJumpOp_comp_linearIsometryEquiv`.
  * Section 2, $S_r$: `Papers.arxiv_2503_12272.ballProfile`,
    `Papers.arxiv_2503_12272.contDiffOn_ballProfile`.
  * Section 2, `\label{basic}`: `Papers.arxiv_2503_12272.hasDirJumpPVAt_ballProfile`,
    `Papers.arxiv_2503_12272.dirJumpOp_ballProfile`.
  * Section 2, `\label{gen1}`: `Papers.arxiv_2503_12272.sphericalMatrixJumpOp`,
    `Papers.arxiv_2503_12272.sphericalMatrixJumpOp_ballProfile`,
    `Papers.arxiv_2503_12272.tendsto_integral_truncDirJumpOp_ballProfile`,
    `Papers.arxiv_2503_12272.sphericalMatrixJumpOp_ballProfile_of_isometry`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2503_12272

/-! ### Radial ball profile $S_r$ on $\mathbb{R}^d$ -/

section RadialBallProfile

/-- The $d$-dimensional radial ball profile $S_r(x) = c_\alpha (r^2 - \|x\|^2)_+^{\alpha / 2}$. -/
noncomputable def ballProfile {d : ℕ} (α r : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  stableProfileConst α * (max (r ^ 2 - ‖x‖ ^ 2) 0) ^ (α / 2)

theorem ballProfile_def {d : ℕ} (α r : ℝ) :
    ballProfile (d := d) α r =
      fun x ↦ stableProfileConst α * (max (r ^ 2 - ‖x‖ ^ 2) 0) ^ (α / 2) := rfl

@[simp, grind =]
theorem ballProfile_apply {d : ℕ} (α r : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ballProfile α r x = stableProfileConst α * (max (r ^ 2 - ‖x‖ ^ 2) 0) ^ (α / 2) := rfl

/-- For $\alpha \in (0, 2)$, $S_r(x) \ge 0$ everywhere on $\mathbb{R}^d$. -/
theorem ballProfile_nonneg {d : ℕ} {α r : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hα₀ : 0 < α) (hα₂ : α < 2) : 0 ≤ ballProfile α r x :=
  mul_nonneg (stableProfileConst_pos hα₀ hα₂).le (Real.rpow_nonneg (le_max_right _ _) _)

/-- For $\alpha \in (0, 2)$ and $r \ge 0$, $S_r(x) \le c_\alpha r^\alpha$. -/
theorem ballProfile_le {d : ℕ} {α r : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hα₀ : 0 < α) (hα₂ : α < 2) (hr : 0 ≤ r) :
    ballProfile α r x ≤ stableProfileConst α * r ^ α := by
  rw [ballProfile_apply]
  exact mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow (le_max_right _ _) (max_le (sub_le_self _ (sq_nonneg _)) (sq_nonneg r))
      (by positivity)).trans_eq (by rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr]; ring_nf))
    (stableProfileConst_pos hα₀ hα₂).le

/-- Outside the open ball of radius $r \ge 0$, $S_r(x) = 0$ for $\alpha > 0$. -/
theorem ballProfile_eq_zero_of_le_norm {d : ℕ} {α r : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hα₀ : 0 < α) (hr : 0 ≤ r) (hx : r ≤ ‖x‖) : ballProfile α r x = 0 := by
  rw [ballProfile_apply, max_eq_right (sub_nonpos.mpr (pow_le_pow_left₀ hr hx 2)),
    Real.zero_rpow (by positivity), mul_zero]

/-- For $\alpha \in (0, 2)$ and $0 \le \rho \le R \le \|x\|$ bound: if $\|x\| \ge \rho$ then
$S_R(x) \le c_\alpha (R^2 - \rho^2)^{\alpha / 2}$. -/
theorem ballProfile_le_of_le_norm {d : ℕ} {α ρ R : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hα₀ : 0 < α) (hα₂ : α < 2) (hρ : 0 ≤ ρ) (hρR : ρ ≤ R) (hx : ρ ≤ ‖x‖) :
    ballProfile α R x ≤ stableProfileConst α * (R ^ 2 - ρ ^ 2) ^ (α / 2) := by
  rw [ballProfile_apply]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_max_right _ _)
    (max_le (sub_le_sub_left (pow_le_pow_left₀ hρ hx 2) (R ^ 2))
      (sub_nonneg.mpr (pow_le_pow_left₀ hρ hρR 2))) (by positivity))
    (stableProfileConst_pos hα₀ hα₂).le

/-- For $\alpha > 0$, $S_r$ is continuous on $\mathbb{R}^d$. -/
theorem continuous_ballProfile {d : ℕ} {α : ℝ} (hα₀ : 0 < α) (r : ℝ) :
    Continuous (ballProfile (d := d) α r) :=
  continuous_const.mul ((Real.continuous_rpow_const (by positivity)).comp
    ((continuous_const.sub (continuous_norm.pow 2)).max continuous_const))

/-- For $\alpha > 0$ and $r > 0$, $S_r$ is uniformly continuous on $\mathbb{R}^d$. -/
theorem uniformContinuous_ballProfile {d : ℕ} {α r : ℝ} (hα₀ : 0 < α) (hr : 0 < r) :
    UniformContinuous (ballProfile (d := d) α r) :=
  (HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) r) fun _ hx ↦
    ballProfile_eq_zero_of_le_norm hα₀ hr.le
      (not_le.mp (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)).le
    ).uniformContinuous_of_continuous (continuous_ballProfile hα₀ r)

/-- For $r > 0$, $S_r$ is $C^2$ on the open ball $B_r(0)$. -/
theorem contDiffOn_ballProfile {d : ℕ} {α r : ℝ} (hr : 0 < r) :
    ContDiffOn ℝ 2 (ballProfile (d := d) α r) (Metric.ball 0 r) := by
  intro x hx
  have hpos : 0 < r ^ 2 - ‖x‖ ^ 2 := by
    rw [show r ^ 2 - ‖x‖ ^ 2 = (r - ‖x‖) * (r + ‖x‖) by ring]
    exact mul_pos (sub_pos.mpr (mem_ball_zero_iff.mp hx))
      (add_pos_of_pos_of_nonneg hr (norm_nonneg x))
  have hsmooth : ContDiffAt ℝ 2
      (fun y : EuclideanSpace ℝ (Fin d) ↦ stableProfileConst α * (r ^ 2 - ‖y‖ ^ 2) ^ (α / 2)) x :=
    contDiffAt_const.mul ((Real.contDiffAt_rpow_const_of_ne hpos.ne').comp x
      (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt))
  have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦
      stableProfileConst α * (r ^ 2 - ‖y‖ ^ 2) ^ (α / 2)) =ᶠ[𝓝 x] ballProfile (d := d) α r := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    have hypos : 0 ≤ r ^ 2 - ‖y‖ ^ 2 := by
      rw [show r ^ 2 - ‖y‖ ^ 2 = (r - ‖y‖) * (r + ‖y‖) by ring]
      exact mul_nonneg (sub_pos.mpr (mem_ball_zero_iff.mp hy)).le
        (add_pos_of_pos_of_nonneg hr (norm_nonneg y)).le
    simp [ballProfile_apply, max_eq_left hypos]
  exact (hsmooth.congr_of_eventuallyEq heq.symm).contDiffWithinAt

end RadialBallProfile

/-! ### Directional principal-value jump operator and positive homogeneity -/

section DirectionalJumpOperator

/-- The $\varepsilon$-truncated directional jump integral
$\int_{|w| > \varepsilon} \frac{f(x + w v) - f(x)}{|w|^{1 + \alpha}}\,dw$. -/
noncomputable def truncDirJumpOp {d : ℕ} (α : ℝ) (v : EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ) : ℝ :=
  ∫ w in {w : ℝ | ε < |w|}, (f (x + w • v) - f x) / |w| ^ (1 + α)

theorem truncDirJumpOp_def {d : ℕ} (α : ℝ) (v : EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    truncDirJumpOp α v f x ε =
      ∫ w in {w : ℝ | ε < |w|}, (f (x + w • v) - f x) / |w| ^ (1 + α) := rfl

@[simp, grind =]
theorem truncDirJumpOp_zero_dir {d : ℕ} (α : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    truncDirJumpOp α 0 f x ε = 0 := by simp [truncDirJumpOp_def]

@[simp]
theorem truncDirJumpOp_const {d : ℕ} (α : ℝ) (v : EuclideanSpace ℝ (Fin d))
    (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    truncDirJumpOp α v (fun _ ↦ c) x ε = 0 := by simp [truncDirJumpOp_def]

/-- Predicate asserting that the directional principal-value jump integral $\mathcal{K}_v f(x)$
has integrable $\varepsilon$-truncations for every $\varepsilon > 0$ and converges to $L$ as
$\varepsilon \to 0^+$. -/
def HasDirJumpPVAt {d : ℕ} (α : ℝ) (v : EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (L : ℝ) : Prop :=
  (∀ ε > 0, IntegrableOn (fun w : ℝ ↦ (f (x + w • v) - f x) / |w| ^ (1 + α))
    {w : ℝ | ε < |w|} volume) ∧
    Tendsto (truncDirJumpOp α v f x) (𝓝[>] 0) (𝓝 L)

theorem hasDirJumpPVAt_def {d : ℕ} (α : ℝ) (v : EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (L : ℝ) :
    HasDirJumpPVAt α v f x L ↔
      (∀ ε > 0, IntegrableOn (fun w : ℝ ↦ (f (x + w • v) - f x) / |w| ^ (1 + α))
        {w : ℝ | ε < |w|} volume) ∧
        Tendsto (truncDirJumpOp α v f x) (𝓝[>] 0) (𝓝 L) := Iff.rfl

/-- The directional principal-value jump operator
$\mathcal{K}_v f(x) = \lim_{\varepsilon \to 0^+} \mathcal{K}_v^{(\varepsilon)} f(x)$. -/
noncomputable def dirJumpOp {d : ℕ} (α : ℝ) (v : EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (truncDirJumpOp α v f x)

theorem dirJumpOp_def {d : ℕ} (α : ℝ) (v : EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    dirJumpOp α v f x = limUnder (𝓝[>] (0 : ℝ)) (truncDirJumpOp α v f x) := rfl

/-- If $\mathcal{K}_v f(x)$ has principal-value limit $L$, then `dirJumpOp α v f x = L`. -/
theorem HasDirJumpPVAt.dirJumpOp_eq {d : ℕ} {α : ℝ} {v : EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (h : HasDirJumpPVAt α v f x L) : dirJumpOp α v f x = L := h.2.limUnder_eq

@[simp, grind =]
theorem dirJumpOp_zero_dir {d : ℕ} (α : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    dirJumpOp α 0 f x = 0 := by
  have h : HasDirJumpPVAt α 0 f x 0 :=
    ⟨fun _ _ ↦ by simp,
      (tendsto_const_nhds (x := (0 : ℝ))).congr fun ε ↦ (truncDirJumpOp_zero_dir α f x ε).symm⟩
  exact h.dirJumpOp_eq

@[simp]
theorem dirJumpOp_const {d : ℕ} (α : ℝ) (v : EuclideanSpace ℝ (Fin d))
    (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    dirJumpOp α v (fun _ ↦ c) x = 0 := by
  have h : HasDirJumpPVAt α v (fun _ ↦ c) x 0 :=
    ⟨fun _ _ ↦ by simp,
      (tendsto_const_nhds (x := (0 : ℝ))).congr fun ε ↦ (truncDirJumpOp_const α v c x ε).symm⟩
  exact h.dirJumpOp_eq

private lemma measurableSet_abs_gt (ε : ℝ) : MeasurableSet {w : ℝ | ε < |w|} :=
  measurableSet_lt measurable_const measurable_norm

private lemma set_abs_gt_eq_union {ε : ℝ} (hε : 0 ≤ ε) :
    {w : ℝ | ε < |w|} = Iio (-ε) ∪ Ioi ε := by
  ext w; simp only [Set.mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi]
  rcases lt_or_ge w 0 with hw | hw
  · rw [abs_of_neg hw]
    exact ⟨fun h ↦ Or.inl (by linarith), fun h ↦ by rcases h with h | h <;> linarith⟩
  · rw [abs_of_nonneg hw]
    exact ⟨Or.inr, fun h ↦ by rcases h with h | h <;> linarith⟩

private lemma integrableOn_Iio_neg_iff {g : ℝ → ℝ} {a : ℝ} :
    IntegrableOn g (Iio (-a)) volume ↔ IntegrableOn (fun w ↦ g (-w)) (Ioi a) volume := by
  let m : MeasurableEmbedding fun x : ℝ ↦ -x := (Homeomorph.neg ℝ).measurableEmbedding
  nth_rw 1 [← Measure.map_neg_eq_self (volume : Measure ℝ)]
  rw [m.integrableOn_map_iff]; simp [Function.comp_def, neg_preimage, neg_Iio]

private lemma integrableOn_abs_rpow_abs_gt {p ε : ℝ} (hp : p < -1) (hε : 0 < ε) :
    IntegrableOn (fun w : ℝ ↦ |w| ^ p) {w : ℝ | ε < |w|} volume := by
  have hpos : IntegrableOn (fun w : ℝ ↦ |w| ^ p) (Ioi ε) volume :=
    (integrableOn_Ioi_rpow_of_lt hp hε).congr_fun
      (fun _ hw ↦ by simp [abs_of_pos (hε.trans hw)]) measurableSet_Ioi
  rw [set_abs_gt_eq_union hε.le]
  exact (integrableOn_Iio_neg_iff.mpr (by simpa [abs_neg] using hpos)).union hpos

/-- Folding the negative and positive half-lines rewrites $\mathcal{K}_v^{(\varepsilon)} f(x)$
for $\varepsilon \ge 0$ as a half-line integral of the symmetric second difference. -/
theorem truncDirJumpOp_eq_setIntegral_Ioi_symmDiff {d : ℕ} {α : ℝ}
    {v : EuclideanSpace ℝ (Fin d)} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {ε : ℝ} (hε : 0 ≤ ε)
    (hint : IntegrableOn (fun w : ℝ ↦ (f (x + w • v) - f x) / |w| ^ (1 + α))
      {w : ℝ | ε < |w|} volume) :
    truncDirJumpOp α v f x ε =
      ∫ w in Ioi ε, (f (x + w • v) + f (x - w • v) - 2 * f x) / w ^ (1 + α) := by
  let g : ℝ → ℝ := fun w ↦ (f (x + w • v) - f x) / |w| ^ (1 + α)
  have hint_union : IntegrableOn g (Iio (-ε) ∪ Ioi ε) volume := by rwa [← set_abs_gt_eq_union hε]
  have hint_pos := hint_union.mono_set subset_union_right
  have hint_neg_src := hint_union.mono_set subset_union_left
  have hint_eq_neg : ∫ w in Iio (-ε), g w = ∫ w in Ioi ε, g (-w) := by
    rw [← integral_Iic_eq_integral_Iio, ← integral_comp_neg_Ioi]
  have hdisj : Disjoint (Iio (-ε)) (Ioi ε) :=
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by linarith [mem_Iio.mp h₁, mem_Ioi.mp h₂]
  rw [truncDirJumpOp_def, set_abs_gt_eq_union hε,
    setIntegral_union hdisj measurableSet_Ioi hint_neg_src hint_pos,
    hint_eq_neg, ← integral_add (integrableOn_Iio_neg_iff.mp hint_neg_src) hint_pos]
  refine setIntegral_congr_fun measurableSet_Ioi fun _ hw ↦ ?_
  simp only [g, abs_neg, abs_of_pos (lt_of_le_of_lt hε hw), neg_smul, ← sub_eq_add_neg]; ring

/-- By evenness of the second difference, half its full-line integral equals its positive
half-line integral. -/
theorem half_integral_symmDiff_eq_setIntegral_Ioi {d : ℕ} (α : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (1 / 2 : ℝ) * (∫ w : ℝ, (f (x + w • v) + f (x - w • v) - 2 * f x) / |w| ^ (1 + α)) =
      ∫ w in Ioi (0 : ℝ), (f (x + w • v) + f (x - w • v) - 2 * f x) / w ^ (1 + α) := by
  let h : ℝ → ℝ := fun u ↦ (f (x + u • v) + f (x - u • v) - 2 * f x) / |u| ^ (1 + α)
  have heven : ∀ w : ℝ, h |w| = h w := fun w ↦ by
    rcases le_or_gt 0 w with hw | hw
    · rw [abs_of_nonneg hw]
    · rw [abs_of_neg hw]; simp only [h, abs_neg, neg_smul, sub_neg_eq_add, ← sub_eq_add_neg]; ring
  have habs : (∫ w : ℝ, h w) = 2 * ∫ w in Ioi (0 : ℝ), h w :=
    (integral_congr_ae (Eventually.of_forall fun w ↦ (heven w).symm)).trans
      (by simpa using (integral_comp_abs (f := h)))
  rw [show (∫ w : ℝ, (f (x + w • v) + f (x - w • v) - 2 * f x) / |w| ^ (1 + α)) = ∫ w : ℝ, h w
    from rfl, habs, show (1 / 2 : ℝ) * (2 * ∫ w in Ioi (0 : ℝ), h w) = ∫ w in Ioi (0 : ℝ), h w
    by ring]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ hw ↦ by simp only [h, abs_of_pos hw]

/-- If all $\varepsilon$-truncated directional jump integrals are integrable and the symmetric
second-difference kernel is integrable on $\mathbb{R}$, then `HasDirJumpPVAt` holds with limit
equal to both half the full-line integral and the positive half-line integral. -/
theorem hasDirJumpPVAt_of_integrableOn_symmDiff {d : ℕ} {α : ℝ}
    {v : EuclideanSpace ℝ (Fin d)} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (htrunc : ∀ ε > 0, IntegrableOn (fun w : ℝ ↦ (f (x + w • v) - f x) / |w| ^ (1 + α))
      {w : ℝ | ε < |w|} volume)
    (hsymm : Integrable
      (fun w : ℝ ↦ (f (x + w • v) + f (x - w • v) - 2 * f x) / |w| ^ (1 + α)) volume) :
    HasDirJumpPVAt α v f x
      ((1 / 2 : ℝ) * ∫ w : ℝ, (f (x + w • v) + f (x - w • v) - 2 * f x) / |w| ^ (1 + α)) ∧
      ((1 / 2 : ℝ) * ∫ w : ℝ, (f (x + w • v) + f (x - w • v) - 2 * f x) / |w| ^ (1 + α)) =
        ∫ w in Ioi (0 : ℝ), (f (x + w • v) + f (x - w • v) - 2 * f x) / w ^ (1 + α) := by
  have heq := half_integral_symmDiff_eq_setIntegral_Ioi α v f x
  refine ⟨⟨htrunc, ?_⟩, heq⟩; rw [heq]
  let g : ℝ → ℝ := fun w ↦ (f (x + w • v) + f (x - w • v) - 2 * f x) / w ^ (1 + α)
  have hg_int : IntegrableOn g (Ioi (0 : ℝ)) volume :=
    hsymm.integrableOn.congr_fun (fun _ hw ↦ by simp [g, abs_of_pos hw]) measurableSet_Ioi
  have hlim : Tendsto (fun ε : ℝ ↦ ∫ w in Ioi (0 : ℝ), (Ioi ε).indicator g w)
      (𝓝[>] 0) (𝓝 (∫ w in Ioi (0 : ℝ), g w)) :=
    tendsto_integral_filter_of_dominated_convergence (fun w ↦ ‖g w‖)
      (Eventually.of_forall fun _ ↦ hg_int.aestronglyMeasurable.indicator measurableSet_Ioi)
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun w ↦ norm_indicator_le_norm_self g w)
      hg_int.norm
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with _ (hw : 0 < _)
          exact tendsto_const_nhds.congr'
            (by filter_upwards [Ioo_mem_nhdsGT hw] with _ hε using (indicator_of_mem hε.2 g).symm))
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [truncDirJumpOp_eq_setIntegral_Ioi_symmDiff hε.le (htrunc ε hε),
    setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right hε.le]

/-- Positive homogeneity of the $\varepsilon$-truncated directional jump integral for $v \neq 0$. -/
theorem truncDirJumpOp_eq_norm_rpow_mul_unit {d : ℕ} {α : ℝ}
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    truncDirJumpOp α v f x ε =
      ‖v‖ ^ α * truncDirJumpOp α (‖v‖⁻¹ • v) f x (‖v‖ * ε) := by
  have hc : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : EuclideanSpace ℝ (Fin d) := ‖v‖⁻¹ • v
  let g_u : ℝ → ℝ := fun z ↦ (f (x + z • u) - f x) / |z| ^ (1 + α)
  let g_v : ℝ → ℝ := fun w ↦ (f (x + w • v) - f x) / |w| ^ (1 + α)
  let s_u : Set ℝ := {z : ℝ | ‖v‖ * ε < |z|}; let s_v : Set ℝ := {w : ℝ | ε < |w|}
  have hcomp := Measure.integral_comp_mul_left (fun z ↦ s_u.indicator g_u z) ‖v‖
  rw [abs_inv, abs_of_pos hc, smul_eq_mul, integral_indicator (measurableSet_abs_gt _)] at hcomp
  have hind : ∀ w : ℝ, s_u.indicator g_u (‖v‖ * w) = ‖v‖ ^ (-(1 + α)) * s_v.indicator g_v w := by
    intro w
    have hmem : ‖v‖ * w ∈ s_u ↔ w ∈ s_v := by
      simp only [s_u, s_v, Set.mem_ofPred_eq, abs_mul, abs_of_pos hc, mul_lt_mul_iff_right₀ hc]
    by_cases hw : w ∈ s_v
    · rw [indicator_of_mem (hmem.mpr hw), indicator_of_mem hw]
      have hsmul : (‖v‖ * w) • u = w • v := by
        simp [u, smul_smul, mul_assoc, mul_comm ‖v‖, inv_mul_cancel₀ hc.ne']
      rcases eq_or_ne w 0 with rfl | _
      · simp [g_u, g_v]
      · simp only [g_u, g_v, hsmul, abs_mul, abs_of_pos hc,
          Real.mul_rpow hc.le (abs_nonneg w), Real.rpow_neg hc.le]; ring
    · rw [indicator_of_notMem (mt hmem.mp hw), indicator_of_notMem hw, mul_zero]
  rw [integral_congr_ae (Eventually.of_forall hind), integral_const_mul,
    integral_indicator (measurableSet_abs_gt ε)] at hcomp
  have hpow : ‖v‖ ^ (1 + α) * ‖v‖ ^ (-(1 + α)) = 1 := by
    rw [← Real.rpow_add hc, add_neg_cancel, Real.rpow_zero]
  have hpow' : ‖v‖ ^ (1 + α) * ‖v‖⁻¹ = ‖v‖ ^ α := by
    rw [← Real.rpow_neg_one ‖v‖, ← Real.rpow_add hc]; congr 1; ring
  rw [truncDirJumpOp_def, truncDirJumpOp_def]
  calc
    _ = ‖v‖ ^ (1 + α) * (‖v‖ ^ (-(1 + α)) * ∫ w in s_v, g_v w) := by rw [← mul_assoc, hpow, one_mul]
    _ = ‖v‖ ^ (1 + α) * (‖v‖⁻¹ * ∫ z in s_u, g_u z) := by rw [hcomp]
    _ = ‖v‖ ^ α * ∫ z in s_u, g_u z := by rw [← mul_assoc, hpow']

/-- Positive homogeneity equivalence for `HasDirJumpPVAt`: for $v \neq 0$, $\mathcal{K}_v f(x)$ has
principal-value limit $L$ iff $\mathcal{K}_{v / \|v\|} f(x)$ has limit $\|v\|^{-\alpha} L$. -/
theorem hasDirJumpPVAt_iff_unit {d : ℕ} {α : ℝ} {v : EuclideanSpace ℝ (Fin d)}
    (hv : v ≠ 0) {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} {L : ℝ} :
    HasDirJumpPVAt α v f x L ↔ HasDirJumpPVAt α (‖v‖⁻¹ • v) f x (‖v‖ ^ (-α) * L) := by
  have hc : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : EuclideanSpace ℝ (Fin d) := ‖v‖⁻¹ • v
  let g_u : ℝ → ℝ := fun z ↦ (f (x + z • u) - f x) / |z| ^ (1 + α)
  let g_v : ℝ → ℝ := fun w ↦ (f (x + w • v) - f x) / |w| ^ (1 + α)
  have hint_iff : (∀ ε > 0, IntegrableOn g_v {w : ℝ | ε < |w|} volume) ↔
      (∀ η > 0, IntegrableOn g_u {z : ℝ | η < |z|} volume) := by
    have hpoint : ∀ ε : ℝ, IntegrableOn g_v {w : ℝ | ε < |w|} volume ↔
        IntegrableOn g_u {z : ℝ | ‖v‖ * ε < |z|} volume := by
      intro ε; have hc' : ‖v‖ ^ (-(1 + α)) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
      rw [← integrable_indicator_iff (measurableSet_abs_gt ε),
        ← integrable_indicator_iff (measurableSet_abs_gt (‖v‖ * ε)),
        ← integrable_comp_mul_left_iff
          (fun z ↦ {z : ℝ | ‖v‖ * ε < |z|}.indicator g_u z) hc.ne',
        ← integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc')]
      refine integrable_congr (Eventually.of_forall fun w ↦ ?_)
      have hmem : ‖v‖ * w ∈ {z : ℝ | ‖v‖ * ε < |z|} ↔ w ∈ {w : ℝ | ε < |w|} := by
        simp only [Set.mem_ofPred_eq, abs_mul, abs_of_pos hc, mul_lt_mul_iff_right₀ hc]
      change ‖v‖ ^ (-(1 + α)) * {w : ℝ | ε < |w|}.indicator g_v w =
        {z : ℝ | ‖v‖ * ε < |z|}.indicator g_u (‖v‖ * w)
      by_cases hw : w ∈ {w : ℝ | ε < |w|}
      · rw [indicator_of_mem hw, indicator_of_mem (hmem.mpr hw)]
        have hsmul : (‖v‖ * w) • u = w • v := by
          simp [u, smul_smul, mul_assoc, mul_comm ‖v‖, inv_mul_cancel₀ hc.ne']
        rcases eq_or_ne w 0 with rfl | _
        · simp [g_u, g_v]
        · simp only [g_u, g_v, hsmul, abs_mul, abs_of_pos hc,
            Real.mul_rpow hc.le (abs_nonneg w), Real.rpow_neg hc.le]; ring
      · rw [indicator_of_notMem hw, indicator_of_notMem (mt hmem.mp hw), mul_zero]
    exact ⟨fun hv_int η hη ↦ by
        have h := (hpoint (‖v‖⁻¹ * η)).mp (hv_int (‖v‖⁻¹ * η) (by positivity))
        rwa [mul_inv_cancel_left₀ hc.ne'] at h,
      fun hu_int ε hε ↦ (hpoint ε).mpr (hu_int (‖v‖ * ε) (by positivity))⟩
  have hmul_nhds : ∀ a : ℝ, 0 < a → Tendsto (fun t : ℝ ↦ a * t) (𝓝[>] 0) (𝓝[>] 0) := fun a ha ↦
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by have h0 : Tendsto (fun t : ℝ ↦ a * t) (𝓝 0) (𝓝 (a * 0)) :=
            (continuous_const.mul continuous_id').tendsto 0
          rw [mul_zero] at h0; exact h0.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with _ ht using mul_pos ha ht)
  refine and_congr hint_iff ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
  · refine ((ht.comp (hmul_nhds ‖v‖⁻¹ (inv_pos.mpr hc))).const_mul (‖v‖ ^ (-α))).congr fun _ ↦ ?_
    simp only [Function.comp_apply, truncDirJumpOp_eq_norm_rpow_mul_unit hv,
      mul_inv_cancel_left₀ hc.ne']
    rw [← mul_assoc, ← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero, one_mul]
  · have h1 := (ht.comp (hmul_nhds ‖v‖ hc)).const_mul (‖v‖ ^ α)
    rw [← mul_assoc, ← Real.rpow_add hc, add_neg_cancel, Real.rpow_zero, one_mul] at h1
    exact h1.congr fun _ ↦ by
      simp [Function.comp_apply, truncDirJumpOp_eq_norm_rpow_mul_unit hv]

/-- Positive homogeneity of the directional principal-value jump operator: for $v \neq 0$,
$\mathcal{K}_v f(x) = \|v\|^\alpha\,\mathcal{K}_{v / \|v\|} f(x)$ whenever the PV exists. -/
theorem dirJumpOp_eq_norm_rpow_mul_unit {d : ℕ} {α : ℝ} {v : EuclideanSpace ℝ (Fin d)}
    (hv : v ≠ 0) {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hpv : ∃ L, HasDirJumpPVAt α v f x L) :
    dirJumpOp α v f x = ‖v‖ ^ α * dirJumpOp α (‖v‖⁻¹ • v) f x := by
  rcases hpv with ⟨L, hL⟩
  rw [hL.dirJumpOp_eq, ((hasDirJumpPVAt_iff_unit hv).mp hL).dirJumpOp_eq, ← mul_assoc,
    ← Real.rpow_add (norm_pos_iff.mpr hv), add_neg_cancel, Real.rpow_zero, one_mul]

/-- Linear-isometry equivariance of `truncDirJumpOp`. -/
theorem truncDirJumpOp_comp_linearIsometryEquiv {d : ℕ} (α : ℝ)
    (e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    truncDirJumpOp α v (f ∘ e) x ε = truncDirJumpOp α (e v) f (e x) ε := by
  simp only [truncDirJumpOp_def, Function.comp_apply, map_add, map_smul]

/-- Linear-isometry equivariance of `HasDirJumpPVAt`. -/
theorem hasDirJumpPVAt_comp_linearIsometryEquiv_iff {d : ℕ} (α : ℝ)
    (e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (L : ℝ) :
    HasDirJumpPVAt α v (f ∘ e) x L ↔ HasDirJumpPVAt α (e v) f (e x) L := by
  simp only [HasDirJumpPVAt, Function.comp_apply, map_add, map_smul]
  rw [show truncDirJumpOp α v (f ∘ e) x = truncDirJumpOp α (e v) f (e x) from
    funext fun ε ↦ truncDirJumpOp_comp_linearIsometryEquiv α e v f x ε]

/-- Linear-isometry equivariance: $\mathcal{K}_v (f \circ R)(x) = \mathcal{K}_{R v} f(R x)$. -/
theorem dirJumpOp_comp_linearIsometryEquiv {d : ℕ} (α : ℝ)
    (e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    dirJumpOp α v (f ∘ e) x = dirJumpOp α (e v) f (e x) := by
  rw [dirJumpOp_def, dirJumpOp_def]
  congr 1; exact funext fun ε ↦ truncDirJumpOp_comp_linearIsometryEquiv α e v f x ε

end DirectionalJumpOperator

/-! ### Directional evaluation on $B_r$, spherical operator, and benchmarks -/

section BallProfileAndSphericalOperator

private lemma norm_add_unit_smul_sq {d : ℕ} {v x : EuclideanSpace ℝ (Fin d)}
    (hv : ‖v‖ = 1) (t : ℝ) :
    ‖x + t • v‖ ^ 2 = ‖x - ⟪x, v⟫ • v‖ ^ 2 + (⟪x, v⟫ + t) ^ 2 := by
  have horth : ⟪x - ⟪x, v⟫ • v, v⟫ = 0 := by simp [inner_sub_left, inner_smul_left, hv]
  have hdec : x + t • v = (x - ⟪x, v⟫ • v) + (⟪x, v⟫ + t) • v := by
    rw [add_smul]; abel
  rw [hdec, norm_add_sq_real, inner_smul_right, horth, mul_zero, mul_zero, add_zero,
    norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs]

private lemma ballProfile_add_unit_smul_eq_oneDim {d : ℕ} (α r : ℝ)
    {v x : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (w : ℝ) :
    ballProfile α r (x + w • v) =
      oneDimBallProfile α (√(r ^ 2 - ‖x - ⟪x, v⟫ • v‖ ^ 2)) (⟪x, v⟫ + w) := by
  rcases le_or_gt (‖x - ⟪x, v⟫ • v‖ ^ 2) (r ^ 2) with hrp | hrp
  · rw [ballProfile_apply, oneDimBallProfile_apply, Real.sq_sqrt (sub_nonneg.mpr hrp),
      norm_add_unit_smul_sq hv w, sub_sub]
  · have h1 : r ^ 2 - ‖x + w • v‖ ^ 2 ≤ 0 := by
      rw [norm_add_unit_smul_sq hv w]; nlinarith [sq_nonneg (⟪x, v⟫ + w)]
    have h2 : (√(r ^ 2 - ‖x - ⟪x, v⟫ • v‖ ^ 2)) ^ 2 - (⟪x, v⟫ + w) ^ 2 ≤ 0 := by
      rw [Real.sqrt_eq_zero_of_nonpos (by linarith), zero_pow two_ne_zero]
      linarith [sq_nonneg (⟪x, v⟫ + w)]
    rw [ballProfile_apply, oneDimBallProfile_apply, max_eq_right h1, max_eq_right h2]

private lemma hasDirJumpPVAt_ballProfile_unit {d : ℕ} {α r : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (hr : 0 < r) {v x : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (hx : ‖x‖ < r) :
    HasDirJumpPVAt α v (ballProfile α r) x (-1) := by
  have hpyth : ‖x‖ ^ 2 = ‖x - ⟪x, v⟫ • v‖ ^ 2 + ⟪x, v⟫ ^ 2 := by
    simpa using norm_add_unit_smul_sq (x := x) hv 0
  have hrx : 0 < r ^ 2 - ‖x‖ ^ 2 := by
    rw [show r ^ 2 - ‖x‖ ^ 2 = (r - ‖x‖) * (r + ‖x‖) by ring]
    exact mul_pos (sub_pos.mpr hx) (add_pos_of_pos_of_nonneg hr (norm_nonneg x))
  let ρ : ℝ := √(r ^ 2 - ‖x - ⟪x, v⟫ • v‖ ^ 2)
  have hρ_sq : ρ ^ 2 = r ^ 2 - ‖x - ⟪x, v⟫ • v‖ ^ 2 :=
    Real.sq_sqrt (by nlinarith [sq_nonneg ⟪x, v⟫])
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (by nlinarith [sq_nonneg ⟪x, v⟫])
  have hu_lt : |⟪x, v⟫| < ρ := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  have hpt : ∀ w : ℝ, ballProfile α r (x + w • v) - ballProfile α r x =
      oneDimBallProfile α ρ (⟪x, v⟫ + w) - oneDimBallProfile α ρ ⟪x, v⟫ := fun w ↦ by
    have h0 := ballProfile_add_unit_smul_eq_oneDim α r hv 0 (x := x)
    simp only [zero_smul, add_zero] at h0
    rw [ballProfile_add_unit_smul_eq_oneDim α r hv w, h0]
  obtain ⟨hint, htend⟩ :=
    getoor_oneDimBallProfile_pv hα₀ hα₂ hρ_pos (abs_lt.mp hu_lt).1 (abs_lt.mp hu_lt).2
  exact ⟨fun ε hε ↦ (hint ε hε).congr_fun (fun w _ ↦ by rw [hpt w]) (measurableSet_abs_gt ε),
    htend.congr fun ε ↦ by
      rw [truncDirJumpOp_def]
      exact setIntegral_congr_fun (measurableSet_abs_gt ε) fun w _ ↦ by rw [hpt w]⟩

/-- Directional principal-value evaluation on the open ball $B_r$: for $\alpha \in (0, 2)$,
$r > 0$, $v \in \mathbb{R}^d$, and $\|x\| < r$, the directional operator $\mathcal{K}_v S_r(x)$
converges to $-\|v\|^\alpha$. -/
theorem hasDirJumpPVAt_ballProfile {d : ℕ} {α r : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (hr : 0 < r)
    (v : EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ < r) :
    HasDirJumpPVAt α v (ballProfile α r) x (-‖v‖ ^ α) := by
  by_cases hv : v = 0
  · subst hv; rw [norm_zero, Real.zero_rpow hα₀.ne', neg_zero]
    exact ⟨fun _ _ ↦ by simp,
      (tendsto_const_nhds (x := (0 : ℝ))).congr fun ε ↦ (truncDirJumpOp_zero_dir _ _ _ ε).symm⟩
  · have hc : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hu_norm : ‖‖v‖⁻¹ • v‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc), inv_mul_cancel₀ hc.ne']
    have heq : ‖v‖ ^ (-α) * (-‖v‖ ^ α) = -1 := by
      linear_combination -(by rw [← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero] :
        ‖v‖ ^ (-α) * ‖v‖ ^ α = 1)
    exact (hasDirJumpPVAt_iff_unit hv).mpr
      (heq ▸ hasDirJumpPVAt_ballProfile_unit hα₀ hα₂ hr hu_norm hx)

/-- Directional principal-value identity on $B_r$: for $\alpha \in (0, 2)$, $r > 0$,
$v \in \mathbb{R}^d$, and $\|x\| < r$, $\mathcal{K}_v S_r(x) = -\|v\|^\alpha$. -/
theorem dirJumpOp_ballProfile {d : ℕ} {α r : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (hr : 0 < r)
    (v : EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ < r) :
    dirJumpOp α v (ballProfile α r) x = -‖v‖ ^ α :=
  (hasDirJumpPVAt_ballProfile hα₀ hα₂ hr v hx).dirJumpOp_eq

/-- The spherical matrix-weighted jump operator
$\mathcal{K} f(x) = \int_{\mathcal{S}} \mathcal{K}_{A(x) z} f(x)\,\mu(dz)$. -/
noncomputable def sphericalMatrixJumpOp {d : ℕ} (α : ℝ)
    (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ z, dirJumpOp α (Matrix.toEuclideanLin (A x) (z : EuclideanSpace ℝ (Fin d))) f x ∂μ

theorem sphericalMatrixJumpOp_def {d : ℕ} (α : ℝ)
    (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    sphericalMatrixJumpOp α μ A f x =
      ∫ z, dirJumpOp α (Matrix.toEuclideanLin (A x) (z : EuclideanSpace ℝ (Fin d))) f x ∂μ := rfl

/-- Evaluation of $\mathcal{K} S_r(x)$ on $B_r$: for $\alpha \in (0, 2)$, $r > 0$, any measure
$\mu$ on $\mathcal{S}$, any matrix field $A$, and $\|x\| < r$,
$\mathcal{K} S_r(x) = -\int_{\mathcal{S}} \|A(x) z\|^\alpha\,\mu(dz)$. -/
theorem sphericalMatrixJumpOp_ballProfile {d : ℕ} {α r : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2)
    (hr : 0 < r) (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1))
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ < r) :
    sphericalMatrixJumpOp α μ A (ballProfile α r) x =
      -∫ z, ‖Matrix.toEuclideanLin (A x) (z : EuclideanSpace ℝ (Fin d))‖ ^ α ∂μ := by
  rw [sphericalMatrixJumpOp_def, ← integral_neg]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ dirJumpOp_ballProfile hα₀ hα₂ hr _ hx)

private lemma symmDiff_ballProfile_le {d : ℕ} {α r : ℝ} (hα₀ : 0 < α) (hα₂ : α < 2) (hr : 0 < r)
    {v x : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ = 1) (hx : ‖x‖ < r) :
    let δ := (r - ‖x‖) / 2
    let γ := (r ^ 2 - (‖x‖ + δ) ^ 2) / 2
    let M₂ := stableProfileConst α * (α * (2 * γ) ^ (α / 2 - 1) +
      α * |α / 2 - 1| * (2 * r ^ 2) * (2 * γ) ^ (α / 2 - 2))
    ∀ w : ℝ, 0 < w → w < δ →
      |ballProfile α r (x + w • v) + ballProfile α r (x - w • v) - 2 * ballProfile α r x| ≤
        M₂ * w ^ 2 := by
  intro δ γ M₂ w hw₀ hwδ
  have hδ : 0 < δ := half_pos (sub_pos.mpr hx)
  have hxd : ‖x‖ + δ < r := by dsimp [δ]; linarith
  have h2γ : 0 < 2 * γ := by
    dsimp [γ]
    rw [show 2 * ((r ^ 2 - (‖x‖ + δ) ^ 2) / 2) =
      (r - (‖x‖ + δ)) * (r + (‖x‖ + δ)) by ring]
    exact mul_pos (by linarith) (by linarith [norm_nonneg x])
  let u : ℝ := ⟪x, v⟫; let xperp : EuclideanSpace ℝ (Fin d) := x - u • v
  let q : ℝ → ℝ := fun t ↦ r ^ 2 - (‖xperp‖ ^ 2 + (u + t) ^ 2)
  have hq_ge : ∀ t ∈ Icc (-δ) δ, 2 * γ ≤ q t := fun t ht ↦ by
    have hxt : ‖x + t • v‖ ≤ ‖x‖ + δ := by
      calc ‖x + t • v‖ ≤ ‖x‖ + ‖t • v‖ := norm_add_le _ _
        _ = ‖x‖ + |t| := by rw [norm_smul, hv, mul_one, Real.norm_eq_abs]
        _ ≤ ‖x‖ + δ := by linarith [abs_le.mpr ht]
    have hsq : ‖x + t • v‖ ^ 2 ≤ (‖x‖ + δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxt 2
    dsimp [q, γ]; rw [← norm_add_unit_smul_sq hv t]; linarith
  have hu_bound : ∀ t ∈ Icc (-δ) δ, (u + t) ^ 2 ≤ r ^ 2 := fun t ht ↦ by
    have h0 := hq_ge t ht; dsimp [q] at h0; nlinarith [sq_nonneg ‖xperp‖]
  let φ : ℝ → ℝ := fun t ↦ stableProfileConst α * (q t) ^ (α / 2)
  let φ' : ℝ → ℝ := fun t ↦ -stableProfileConst α * α * (u + t) * (q t) ^ (α / 2 - 1)
  let φ'' : ℝ → ℝ := fun t ↦
    -stableProfileConst α * α * (q t) ^ (α / 2 - 1) +
      2 * stableProfileConst α * α * (α / 2 - 1) * (u + t) ^ 2 * (q t) ^ (α / 2 - 2)
  have hq_deriv : ∀ t : ℝ, HasDerivAt q (-2 * (u + t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (u + s) ^ 2) (2 * (u + t)) t := by
      have hc := (hasDerivAt_pow 2 (u + t)).comp t ((hasDerivAt_id' t).const_add u)
      simpa [Function.comp_def] using hc
    simpa using (h1.const_add (‖xperp‖ ^ 2)).const_sub (r ^ 2)
  have hφ_d1 : ∀ t ∈ Icc (-δ) δ, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have hqt : 0 < q t := lt_of_lt_of_le h2γ (hq_ge t ht)
    refine (((Real.hasDerivAt_rpow_const (p := α / 2) (Or.inl hqt.ne')).comp t
      (hq_deriv t)).const_mul (stableProfileConst α)).congr_deriv ?_
    dsimp [φ']; ring
  have hφ_d2 : ∀ t ∈ Icc (-δ) δ, HasDerivAt φ' (φ'' t) t := fun t ht ↦ by
    have hqt : 0 < q t := lt_of_lt_of_le h2γ (hq_ge t ht)
    have h1 : HasDerivAt (fun s : ℝ ↦ -stableProfileConst α * α * (u + s))
        (-stableProfileConst α * α) t := by
      simpa using ((hasDerivAt_id' t).const_add u).const_mul (-stableProfileConst α * α)
    have h2 := (Real.hasDerivAt_rpow_const (p := α / 2 - 1) (Or.inl hqt.ne')).comp t (hq_deriv t)
    refine (h1.mul h2).congr_deriv ?_
    dsimp [φ'']; rw [show α / 2 - 1 - 1 = α / 2 - 2 by ring]; ring
  have hφ''_le : ∀ t ∈ Icc (-δ) δ, ‖φ'' t‖ ≤ M₂ := fun t ht ↦ by
    have hqt : 0 < q t := lt_of_lt_of_le h2γ (hq_ge t ht)
    have hcpos := (stableProfileConst_pos hα₀ hα₂).le
    have hq1 : (q t) ^ (α / 2 - 1) ≤ (2 * γ) ^ (α / 2 - 1) :=
      Real.rpow_le_rpow_of_nonpos h2γ (hq_ge t ht) (by linarith)
    have hq2 : (q t) ^ (α / 2 - 2) ≤ (2 * γ) ^ (α / 2 - 2) :=
      Real.rpow_le_rpow_of_nonpos h2γ (hq_ge t ht) (by linarith)
    rw [Real.norm_eq_abs]; dsimp [φ'']
    have h1 : |-stableProfileConst α * α * (q t) ^ (α / 2 - 1)| ≤
        stableProfileConst α * α * (2 * γ) ^ (α / 2 - 1) := by
      rw [show -stableProfileConst α * α * (q t) ^ (α / 2 - 1) =
          -(stableProfileConst α * α * (q t) ^ (α / 2 - 1)) by ring, abs_neg,
        abs_of_nonneg (mul_nonneg (mul_nonneg hcpos hα₀.le) (Real.rpow_nonneg hqt.le _))]
      exact mul_le_mul_of_nonneg_left hq1 (mul_nonneg hcpos hα₀.le)
    have h2 : |2 * stableProfileConst α * α * (α / 2 - 1) * (u + t) ^ 2 * (q t) ^ (α / 2 - 2)| ≤
        stableProfileConst α * (α * |α / 2 - 1| * (2 * r ^ 2) * (2 * γ) ^ (α / 2 - 2)) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg hcpos,
        abs_of_pos hα₀, abs_of_nonneg (sq_nonneg (u + t)), abs_of_pos (Real.rpow_pos_of_pos hqt _)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hu_bound t ht) (by positivity))
        hq2 (Real.rpow_nonneg hqt.le _) (by positivity)).trans_eq (by ring)
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp [M₂]; ring))
  have hlip : ∀ s ∈ Icc (0 : ℝ) w, |φ' s - φ' (-s)| ≤ M₂ * (2 * s) := fun s hs ↦ by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := φ') (f' := φ'')
      (x := -s) (y := s) (fun t ht ↦ (hφ_d2 t ht).hasDerivWithinAt) hφ''_le (convex_Icc (-δ) δ)
      ⟨by linarith [hs.2], by linarith [hs.1]⟩ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_neg_eq_add, ← two_mul] at h
    rwa [abs_of_nonneg (show 0 ≤ 2 * s by linarith [hs.1])] at h
  let ψ : ℝ → ℝ := fun s ↦ φ s + φ (-s) - 2 * φ 0
  have hψ_d : ∀ s ∈ Icc (0 : ℝ) w, HasDerivAt ψ (φ' s - φ' (-s)) s := fun s hs ↦ by
    have h1 := hφ_d1 s ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h2 := (hφ_d1 (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).comp s (hasDerivAt_neg s)
    exact ((h1.add h2).sub_const (2 * φ 0)).congr_deriv (by ring)
  have hψ_bound : |ψ w| ≤ M₂ * w ^ 2 := by
    have hψ0 : ψ 0 = 0 := by simp only [ψ, neg_zero]; ring
    have hψ_int : IntervalIntegrable (fun s ↦ φ' s - φ' (-s)) volume 0 w :=
      ContinuousOn.intervalIntegrable fun s hs ↦ by
        rw [uIcc_of_le hw₀.le] at hs
        exact ((hφ_d2 s ⟨by linarith [hs.1], by linarith [hs.2]⟩).continuousAt.sub
          ((hφ_d2 (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).continuousAt.comp
            continuous_neg.continuousAt)).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hψ_d s (by rwa [uIcc_of_le hw₀.le] at hs)) hψ_int
    rw [hψ0, sub_zero] at hftc
    have hle := intervalIntegral.abs_integral_le_integral_abs (μ := volume) hw₀.le
      (f := fun s ↦ φ' s - φ' (-s))
    have hlin_int : IntervalIntegrable (fun s : ℝ ↦ M₂ * (2 * s)) volume 0 w :=
      ((continuous_const.mul (continuous_const.mul continuous_id')).continuousOn).intervalIntegrable
    have hmono := intervalIntegral.integral_mono_on hw₀.le hψ_int.abs hlin_int
      fun s hs ↦ hlip s hs
    have hquad : ∫ s in (0 : ℝ)..w, M₂ * (2 * s) = M₂ * w ^ 2 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ M₂ * s ^ 2)
        (f' := fun s ↦ M₂ * (2 * s)) (a := 0) (b := w)
        (fun s _ ↦ ((hasDerivAt_pow 2 s).const_mul M₂).congr_deriv (by ring)) hlin_int
      simpa using h
    rw [hquad] at hmono; rw [← hftc]; exact hle.trans hmono
  have hφ_eq : ∀ t ∈ Icc (-δ) δ, ballProfile α r (x + t • v) = φ t := fun t ht ↦ by
    have hqt : 0 ≤ q t := (h2γ.trans_le (hq_ge t ht)).le
    rw [ballProfile_apply, norm_add_unit_smul_sq hv t, max_eq_left hqt]
  have h1 := hφ_eq w ⟨by linarith, hwδ.le⟩
  have h2 := hφ_eq (-w) ⟨by linarith, by linarith⟩
  have h0 := hφ_eq 0 ⟨by linarith, hδ.le⟩
  simp only [neg_smul, ← sub_eq_add_neg, zero_smul, add_zero] at h2 h0
  rw [h1, h2, h0]; exact hψ_bound

private lemma norm_truncDirJumpOp_ballProfile_unit_le {d : ℕ} {α r : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2) (hr : 0 < r) {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ < r) :
    ∃ C ≥ 0, ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 → ∀ ε > 0,
      |truncDirJumpOp α v (ballProfile α r) x ε| ≤ C := by
  let δ : ℝ := (r - ‖x‖) / 2; let γ : ℝ := (r ^ 2 - (‖x‖ + δ) ^ 2) / 2
  let M₂ : ℝ := stableProfileConst α * (α * (2 * γ) ^ (α / 2 - 1) +
    α * |α / 2 - 1| * (2 * r ^ 2) * (2 * γ) ^ (α / 2 - 2))
  let M₀ : ℝ := 2 * (stableProfileConst α * r ^ α)
  have hδ : 0 < δ := half_pos (sub_pos.mpr hx)
  have h2γ : 0 < 2 * γ := by
    dsimp [γ, δ]
    rw [show 2 * ((r ^ 2 - (‖x‖ + (r - ‖x‖) / 2) ^ 2) / 2) =
        ((r - ‖x‖) / 2) * (r + (‖x‖ + (r - ‖x‖) / 2)) by ring]
    exact mul_pos (half_pos (sub_pos.mpr hx)) (by linarith [norm_nonneg x])
  have hM₂ : 0 ≤ M₂ := by
    have hc := (stableProfileConst_pos hα₀ hα₂).le
    have h1 := Real.rpow_nonneg h2γ.le (α / 2 - 1)
    have h2 := Real.rpow_nonneg h2γ.le (α / 2 - 2); dsimp [M₂]; positivity
  have hM₀ : 0 ≤ M₀ := by have hc := (stableProfileConst_pos hα₀ hα₂).le; positivity
  let dom : ℝ → ℝ := fun w ↦ if w < δ then M₂ * w ^ (1 - α) else 2 * M₀ * w ^ (-1 - α)
  have hdom_nonneg : ∀ w ∈ Ioi (0 : ℝ), 0 ≤ dom w := fun w hw ↦ by
    dsimp [dom]; split_ifs
    · exact mul_nonneg hM₂ (Real.rpow_nonneg (mem_Ioi.mp hw).le _)
    · exact mul_nonneg (by positivity) (Real.rpow_nonneg (mem_Ioi.mp hw).le _)
  have hdom_int : IntegrableOn dom (Ioi (0 : ℝ)) volume := by
    have h1 : IntegrableOn (fun w : ℝ ↦ M₂ * w ^ (1 - α)) (Ioo 0 δ) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hδ.le).mp
        ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := δ)
          (by linarith : -1 < 1 - α)).const_mul M₂)
    have h2 : IntegrableOn (fun w : ℝ ↦ 2 * M₀ * w ^ (-1 - α)) (Ioi δ) volume :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -1 - α < -1) hδ).const_mul (2 * M₀)
    have hsplit : Ioi (0 : ℝ) =ᵐ[volume] Ioo 0 δ ∪ Ioi δ := by
      have hsub₁ : Ioi (0 : ℝ) \ (Ioo 0 δ ∪ Ioi δ) ⊆ {δ} := fun w hw ↦ by
        simp only [Set.mem_sdiff, mem_Ioi, mem_union, mem_Ioo, not_or, not_and_or, not_lt,
          mem_singleton_iff] at hw ⊢
        rcases hw.2.1 with h | h
        · linarith
        · linarith [hw.2.2]
      have hsub₂ : (Ioo 0 δ ∪ Ioi δ) \ Ioi (0 : ℝ) = ∅ := by
        ext w; simp only [Set.mem_sdiff, mem_union, mem_Ioo, mem_Ioi, not_lt, mem_empty_iff_false,
          iff_false, not_and]; rintro (⟨h0, _⟩ | h0) <;> linarith
      exact ae_eq_set.mpr ⟨measure_mono_null hsub₁ (measure_singleton δ), by rw [hsub₂]; simp⟩
    rw [integrableOn_congr_set_ae hsplit]
    exact (h1.congr_fun (fun _ hw ↦ by simp [dom, hw.2]) measurableSet_Ioo).union
      (h2.congr_fun (fun _ hw ↦ by simp [dom, not_lt.mpr (mem_Ioi.mp hw).le]) measurableSet_Ioi)
  refine ⟨∫ w in Ioi (0 : ℝ), dom w, setIntegral_nonneg measurableSet_Ioi hdom_nonneg,
    fun v hv ε hε ↦ ?_⟩
  have hint_all := (hasDirJumpPVAt_ballProfile_unit hα₀ hα₂ hr hv hx).1 ε hε
  rw [truncDirJumpOp_eq_setIntegral_Ioi_symmDiff hε.le hint_all]
  let g : ℝ → ℝ := fun w ↦
    (ballProfile α r (x + w • v) + ballProfile α r (x - w • v) - 2 * ballProfile α r x) /
      w ^ (1 + α)
  have hg_le : ∀ w : ℝ, 0 < w → |g w| ≤ dom w := fun w hw ↦ by
    dsimp [g, dom]; split_ifs with hwδ
    · rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hw _)]
      have hpow : w ^ 2 / w ^ (1 + α) = w ^ (1 - α) := by
        rw [← Real.rpow_two, ← Real.rpow_sub hw]; congr 1; ring
      exact (div_le_div_of_nonneg_right (symmDiff_ballProfile_le hα₀ hα₂ hr hv hx w hw hwδ)
        (Real.rpow_pos_of_pos hw _).le).trans_eq (by rw [mul_div_assoc, hpow])
    · have hS_b : ∀ y : EuclideanSpace ℝ (Fin d), |ballProfile α r y - ballProfile α r x| ≤ M₀ :=
        fun y ↦ by
          rw [abs_le]
          constructor <;> linarith [ballProfile_nonneg (r := r) (x := y) hα₀ hα₂,
            ballProfile_le (x := y) hα₀ hα₂ hr.le, ballProfile_nonneg (r := r) (x := x) hα₀ hα₂,
            ballProfile_le (x := x) hα₀ hα₂ hr.le]
      have hnum : |ballProfile α r (x + w • v) + ballProfile α r (x - w • v) -
          2 * ballProfile α r x| ≤ 2 * M₀ := by
        calc
          _ = |(ballProfile α r (x + w • v) - ballProfile α r x) +
              (ballProfile α r (x - w • v) - ballProfile α r x)| := by ring_nf
          _ ≤ |ballProfile α r (x + w • v) - ballProfile α r x| +
              |ballProfile α r (x - w • v) - ballProfile α r x| := abs_add_le _ _
          _ ≤ 2 * M₀ := by linarith [hS_b (x + w • v), hS_b (x - w • v)]
      rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hw _),
        show -1 - α = -(1 + α) by ring, Real.rpow_neg hw.le, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right hnum (Real.rpow_pos_of_pos hw _).le
  have hg_int : IntegrableOn g (Ioi ε) volume := by
    refine (hdom_int.mono_set (Ioi_subset_Ioi hε.le)).mono' ?_ ?_
    · have hcS := continuous_ballProfile (d := d) hα₀ r
      exact ((((hcS.comp (continuous_const.add (continuous_id'.smul continuous_const))).add
        (hcS.comp (continuous_const.sub (continuous_id'.smul continuous_const)))).sub
        continuous_const).continuousOn.div
        (continuousOn_id.rpow_const fun _ hw ↦ Or.inl (hε.trans hw).ne')
        fun _ hw ↦ (Real.rpow_pos_of_pos (hε.trans hw) _).ne').aestronglyMeasurable
        measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
      rw [Real.norm_eq_abs]; exact hg_le w (hε.trans hw)
  calc
    |∫ w in Ioi ε, g w| ≤ ∫ w in Ioi ε, |g w| := abs_integral_le_integral_abs
    _ ≤ ∫ w in Ioi ε, dom w := setIntegral_mono_on hg_int.abs
        (hdom_int.mono_set (Ioi_subset_Ioi hε.le)) measurableSet_Ioi
        fun w hw ↦ hg_le w (hε.trans hw)
    _ ≤ ∫ w in Ioi (0 : ℝ), dom w := setIntegral_mono_set hdom_int
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw using hdom_nonneg w hw)
        (Eventually.of_forall (Ioi_subset_Ioi hε.le))

/-- Dominated convergence for the $\varepsilon$-truncated spherical matrix-weighted jump operator
on the radial ball profile: for $\alpha \in (0, 2)$, $r > 0$, any finite measure $\mu$ on
$\mathcal{S}$, any matrix field $A$, and $\|x\| < r$,
$\lim_{\varepsilon \to 0^+} \int_{\mathcal{S}} \mathcal{K}_{A(x) z}^{(\varepsilon)} S_r(x)\,\mu(dz)
= -\int_{\mathcal{S}} \|A(x) z\|^\alpha\,\mu(dz)$. -/
theorem tendsto_integral_truncDirJumpOp_ballProfile {d : ℕ} {α r : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2) (hr : 0 < r)
    (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) [IsFiniteMeasure μ]
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ < r) :
    Tendsto
      (fun ε : ℝ ↦
        ∫ z, truncDirJumpOp α (Matrix.toEuclideanLin (A x) (z : EuclideanSpace ℝ (Fin d)))
          (ballProfile α r) x ε ∂μ)
      (𝓝[>] 0)
      (𝓝 (-∫ z, ‖Matrix.toEuclideanLin (A x) (z : EuclideanSpace ℝ (Fin d))‖ ^ α ∂μ)) := by
  obtain ⟨C, hC, hC_unit⟩ := norm_truncDirJumpOp_ballProfile_unit_le hα₀ hα₂ hr hx
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (Matrix.toEuclideanLin (A x)).toContinuousLinearMap
  have hL_cont : Continuous (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      L (z : EuclideanSpace ℝ (Fin d))) := L.continuous.comp continuous_subtype_val
  let B : ℝ := C * ‖L‖ ^ α
  have hbound : ∀ ε > 0, ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ‖truncDirJumpOp α (Matrix.toEuclideanLin (A x) (z : EuclideanSpace ℝ (Fin d)))
        (ballProfile α r) x ε‖ ≤ B := by
    intro ε hε z
    let v : EuclideanSpace ℝ (Fin d) := Matrix.toEuclideanLin (A x) (z : EuclideanSpace ℝ (Fin d))
    rw [Real.norm_eq_abs]
    by_cases hv : v = 0
    · rw [show Matrix.toEuclideanLin (A x) (z : EuclideanSpace ℝ (Fin d)) = 0 from hv,
        truncDirJumpOp_zero_dir, abs_zero]; positivity
    · have hc : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hu_norm : ‖‖v‖⁻¹ • v‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc), inv_mul_cancel₀ hc.ne']
      rw [truncDirJumpOp_eq_norm_rpow_mul_unit hv, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos hc α)]
      have hz1 : ‖(z : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
      have hv_le : ‖v‖ ≤ ‖L‖ := by
        simpa [v, L, hz1] using L.le_opNorm (z : EuclideanSpace ℝ (Fin d))
      calc
        ‖v‖ ^ α * |truncDirJumpOp α (‖v‖⁻¹ • v) (ballProfile α r) x (‖v‖ * ε)|
            ≤ ‖v‖ ^ α * C := mul_le_mul_of_nonneg_left
              (hC_unit (‖v‖⁻¹ • v) hu_norm (‖v‖ * ε) (mul_pos hc hε)) (Real.rpow_nonneg hc.le α)
        _ ≤ ‖L‖ ^ α * C := mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (norm_nonneg v) hv_le hα₀.le) hC
        _ = B := mul_comm _ _
  have hmeas : ∀ ε > 0, AEStronglyMeasurable
      (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        truncDirJumpOp α (Matrix.toEuclideanLin (A x) (z : EuclideanSpace ℝ (Fin d)))
          (ballProfile α r) x ε) μ := by
    intro ε hε
    let K : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ → ℝ :=
      fun z w ↦ (ballProfile α r (x + w • L (z : EuclideanSpace ℝ (Fin d))) - ballProfile α r x) /
        |w| ^ (1 + α)
    have hcont_trunc : Continuous (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ∫ w in {w : ℝ | ε < |w|}, K z w) := by
      refine continuous_of_dominated
        (bound := fun w ↦ 2 * (stableProfileConst α * r ^ α) * |w| ^ (-(1 + α))) ?_ ?_
        ((integrableOn_abs_rpow_abs_gt (by linarith : -(1 + α) < -1) hε).const_mul _) ?_
      · intro z
        have hcS := continuous_ballProfile (d := d) hα₀ r
        exact (((hcS.comp (continuous_const.add (continuous_id'.smul continuous_const))).sub
          continuous_const).continuousOn.div
          (continuous_abs.continuousOn.rpow_const fun _ hw ↦ Or.inl (hε.trans hw).ne')
          fun _ hw ↦ (Real.rpow_pos_of_pos (hε.trans hw) _).ne').aestronglyMeasurable
          (measurableSet_abs_gt ε)
      · intro z
        filter_upwards [ae_restrict_mem (measurableSet_abs_gt ε)] with w hw
        have hw_pos : 0 < |w| := hε.trans hw
        have hbd : |ballProfile α r (x + w • L z) - ballProfile α r x| ≤
            2 * (stableProfileConst α * r ^ α) := by
          rw [abs_le]
          constructor <;> linarith [ballProfile_nonneg (r := r) (x := x + w • L z) hα₀ hα₂,
            ballProfile_le (x := x + w • L z) hα₀ hα₂ hr.le,
            ballProfile_nonneg (r := r) (x := x) hα₀ hα₂,
            ballProfile_le (x := x) hα₀ hα₂ hr.le]
        rw [Real.norm_eq_abs]; dsimp [K]
        rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hw_pos _),
          Real.rpow_neg hw_pos.le, ← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right hbd (Real.rpow_pos_of_pos hw_pos _).le
      · filter_upwards [ae_restrict_mem (measurableSet_abs_gt ε)] with w _
        have hcS : Continuous (ballProfile (d := d) α r) := continuous_ballProfile hα₀ r
        have harg : Continuous (fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
            x + w • L (z : EuclideanSpace ℝ (Fin d))) :=
          continuous_const.add (hL_cont.const_smul w)
        exact ((hcS.comp harg).sub continuous_const).div_const (|w| ^ (1 + α))
    exact hcont_trunc.aestronglyMeasurable
  rw [← integral_neg]
  exact tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B)
    (by filter_upwards [self_mem_nhdsWithin] with ε hε using hmeas ε hε)
    (by filter_upwards [self_mem_nhdsWithin] with ε hε using Eventually.of_forall (hbound ε hε))
    (integrable_const B)
    (Eventually.of_forall fun _ ↦ (hasDirJumpPVAt_ballProfile hα₀ hα₂ hr _ hx).2)

/-- Specialization when $A(y)$ is a Euclidean isometry on $B_r$: for any finite measure $\mu$ on
$\mathcal{S}$, $\mathcal{K} S_r(x) = -\mu(\mathcal{S})$ for $\|x\| < r$. -/
theorem sphericalMatrixJumpOp_ballProfile_of_isometry {d : ℕ} {α r : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2) (hr : 0 < r)
    (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) [IsFiniteMeasure μ]
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ y, ‖y‖ < r → Isometry (Matrix.toEuclideanLin (A y)))
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ < r) :
    sphericalMatrixJumpOp α μ A (ballProfile α r) x = -μ.real Set.univ := by
  rw [sphericalMatrixJumpOp_ballProfile hα₀ hα₂ hr μ A hx]
  have h1 : ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ‖Matrix.toEuclideanLin (A x) (z : EuclideanSpace ℝ (Fin d))‖ ^ α = 1 := fun z ↦ by
    have hnorm : ‖Matrix.toEuclideanLin (A x) (z : EuclideanSpace ℝ (Fin d))‖ =
        ‖(z : EuclideanSpace ℝ (Fin d))‖ := by
      simpa [dist_zero_right] using (hA x hx).dist_eq (z : EuclideanSpace ℝ (Fin d)) 0
    have hz1 : ‖(z : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
    rw [hnorm, hz1, Real.one_rpow]
  have hof : ENNReal.ofReal (∫ _ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, (1 : ℝ) ∂μ) =
      ENNReal.ofReal (μ.real Set.univ) := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_const (1 : ℝ))
      (Eventually.of_forall fun _ ↦ zero_le_one)]
    simp [Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ Set.univ)]
  have hint_eq := (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun _ ↦ zero_le_one) measureReal_nonneg).mp hof
  rw [integral_congr_ae (Eventually.of_forall h1), hint_eq]

/-- Outer principal-value specialization when $A(y)$ is a Euclidean isometry on $B_r$:
$\lim_{\varepsilon \to 0^+} \int_{\mathcal{S}} \mathcal{K}_{A(x) z}^{(\varepsilon)} S_r(x)\,\mu(dz)
= -\mu(\mathcal{S})$ for $\|x\| < r$. -/
theorem tendsto_integral_truncDirJumpOp_ballProfile_of_isometry {d : ℕ} {α r : ℝ}
    (hα₀ : 0 < α) (hα₂ : α < 2) (hr : 0 < r)
    (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) [IsFiniteMeasure μ]
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ y, ‖y‖ < r → Isometry (Matrix.toEuclideanLin (A y)))
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ < r) :
    Tendsto
      (fun ε : ℝ ↦
        ∫ z, truncDirJumpOp α (Matrix.toEuclideanLin (A x) (z : EuclideanSpace ℝ (Fin d)))
          (ballProfile α r) x ε ∂μ)
      (𝓝[>] 0)
      (𝓝 (-μ.real Set.univ)) := by
  have heq : -∫ z, ‖Matrix.toEuclideanLin (A x) (z : EuclideanSpace ℝ (Fin d))‖ ^ α ∂μ =
      -μ.real Set.univ := by
    rw [← sphericalMatrixJumpOp_ballProfile hα₀ hα₂ hr μ A hx,
      sphericalMatrixJumpOp_ballProfile_of_isometry hα₀ hα₂ hr μ A hA hx]
  simpa only [heq] using tendsto_integral_truncDirJumpOp_ballProfile hα₀ hα₂ hr μ A hx

/-! ### Concrete non-vacuity benchmarks -/

/-- Benchmark evaluation of the 2D radial ball profile at the origin for $\alpha = 1$, $r = 1$:
$S_1(0) = 1 / \pi$. -/
theorem ballProfile_twoDim_origin : ballProfile (d := 2) 1 1 0 = 1 / Real.pi := by
  rw [ballProfile_apply, stableProfileConst_eq_inv_Gamma_mul_Gamma one_pos]
  norm_num [Real.Gamma_one_half_eq, Real.mul_self_sqrt Real.pi_pos.le]

/-- Benchmark evaluation of directional evaluation in $\mathbb{R}^2$ for $\alpha = 1$, $r = 1$,
$x = 0$: $\mathcal{K}_v S_1(0) = -\|v\|$. -/
theorem dirJumpOp_ballProfile_twoDim_origin (v : EuclideanSpace ℝ (Fin 2)) :
    dirJumpOp 1 v (ballProfile (d := 2) 1 1) 0 = -‖v‖ := by
  simpa using dirJumpOp_ballProfile (d := 2) (α := 1) (r := 1) one_pos (by norm_num) one_pos v
    (x := 0) (by simp)

/-- Benchmark evaluation of the spherical matrix-weighted operator on $S^1 \subset \mathbb{R}^2$
with a Dirac probability measure, identity matrix field, $\alpha = 1$, $r = 1$, and $x = 0$:
$\mathcal{K} S_1(0) = -1$. -/
theorem sphericalMatrixJumpOp_ballProfile_twoDim_dirac
    (z₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    sphericalMatrixJumpOp 1 (Measure.dirac z₀)
      (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (ballProfile (d := 2) 1 1) 0 = -1 := by
  have hid : Isometry (Matrix.toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    have hlin : (Matrix.toEuclideanLin (1 : Matrix (Fin 2) (Fin 2) ℝ) :
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) = id := by
      ext v i; simp [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    rw [hlin]; exact isometry_id
  simpa [Measure.real] using sphericalMatrixJumpOp_ballProfile_of_isometry (d := 2) (α := 1)
    (r := 1) one_pos (by norm_num) one_pos (Measure.dirac z₀)
    (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ _ ↦ hid) (x := 0) (by simp)

end BallProfileAndSphericalOperator

end Papers.arxiv_2503_12272
