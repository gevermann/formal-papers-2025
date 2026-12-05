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

public import Papers.arxiv_2508_20872.Algorithm

import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
import PaperLib.Optimization.VariationalAnalysis.NearestPoint
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Outer-Loop Convergence of the `IKM` Double-Loop Method

Formalization of Section 4.2 of Marschner and Staudigl (`arXiv:2508.20872`):

For any outer sequence $(w^t)_{t \in \mathbb{N}}$ satisfying
$\|w^{t+1} - \bar{u}_{\alpha,\beta_t}(w^t)\| \le \mathtt{e}_t$ (in particular, the `IKM` outer
loop `ikmOuterW`), under Standing Assumption 1 and the slow-control conditions $\beta_t > 0$,
$\beta_t \to 0$, $\sum_{t=0}^\infty \beta_t = \infty$, and $\mathtt{e}_t / \beta_t \to 0$:

1. **One-step fundamental inequalities**: `inner_outerW_sub_le` and
   `outerAnchorDistSq_succ_sub_le`.
2. **Finite-dimensional Hilbert spaces with paramonotone upper-level operator $\mathbb{G}$**:
   $h_t = \frac{1}{2} \mathrm{dist}(w^t, \mathcal{S}_1)^2 \to 0$, $(w^t)_{t \in \mathbb{N}}$ is
   bounded, and every weak/strong limit point belongs to $\mathcal{S}_1$
   (`tendsto_outerAnchorDistSq_zero_of_finiteDimensional`,
   `tendsto_of_approx_auxSol_of_finiteDimensional`, `tendsto_ikmOuterW_of_finiteDimensional`).
3. **Arbitrary real Hilbert spaces with $\mu$-strongly monotone upper-level operator $\mathbb{G}$**:
   $\mathcal{S}_1 = \{u^*\}$ is a singleton and $(w^t)_{t \in \mathbb{N}}$ converges strongly to
   $u^*$ (`existsUnique_mem_upperSolSet_of_isStronglyMonotone`,
   `tendsto_of_approx_auxSol_of_isStronglyMonotone`, `tendsto_ikmOuterW_of_isStronglyMonotone`).

## Source correspondence

Anchored to `root.tex` (`arXiv:2508.20872`, Section 4.2):
- `\label{eq:mainestimate}`: `outerResidual`, `inner_outerW_sub_le`.
- `\label{eq:mainbound}`, `\label{eq:Gap}`: `outerAnchorDistSq`, `outerGap`,
  `outerAnchorDistSq_succ_sub_le`.
- `Theorem 2`, `\label{eq:estimateCase2}`:
  `tendsto_outerAnchorDistSq_zero_of_finiteDimensional`,
  `tendsto_of_approx_auxSol_of_finiteDimensional`, `tendsto_ikmOuterW_of_finiteDimensional`,
  `tendsto_of_approx_auxSol_of_isStronglyMonotone`, `tendsto_ikmOuterW_of_isStronglyMonotone`.

## Formalization Notes

- In `Theorem 2`, slow control requires $\beta_t \to 0$ alongside $(\beta_t) \notin \ell^1$ and
  $\mathtt{e}_t / \beta_t \to 0$, and the projection step via `\label{lem:solution}` requires
  paramonotonicity of $\mathbb{G}$ (with strong convergence in infinite dimensions under strong
  monotonicity of $\mathbb{G}$). Furthermore, boundedness of $(w^t)$ holds from
  $\bar{u}_{\alpha,\beta_t}(w^t) \in \mathrm{dom}(\mathbb{A})$ and $\mathtt{e}_t \to 0$ without
  requiring $w^t \in \mathrm{dom}(\mathbb{A})$.
-/

@[expose] public section

open Bornology Filter MonotoneOperator Set Topology VariationalAnalysis
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2508_20872

section OuterLoopConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Outer-loop squared distance anchor function
$h_t = \frac{1}{2} \|w^t - \Pi_{\mathcal{S}_1}(w^t)\|^2 =
\frac{1}{2} \mathrm{dist}(w^t, \mathcal{S}_1)^2$. -/
noncomputable def outerAnchorDistSq (A : H → Set H) (F G : H → H) (w : ℕ → H) (t : ℕ) : ℝ :=
  halfInfDistSq (upperSolSet A F G) (w t)

/-- Definitional unfolding of `outerAnchorDistSq`. -/
theorem outerAnchorDistSq_def (A : H → Set H) (F G : H → H) (w : ℕ → H) (t : ℕ) :
    outerAnchorDistSq A F G w t = halfInfDistSq (upperSolSet A F G) (w t) := rfl

/-- Nonnegativity of `outerAnchorDistSq`. -/
theorem outerAnchorDistSq_nonneg (A : H → Set H) (F G : H → H) (w : ℕ → H) (t : ℕ) :
    0 ≤ outerAnchorDistSq A F G w t :=
  halfInfDistSq_nonneg _ _

/-- Outer-loop gap quantity
$\Gamma_{t+1} = \langle \mathbb{G}(w^{t+1}), \Pi_{\mathcal{S}_1}(w^t) - w^{t+1} \rangle$. -/
noncomputable def outerGap (A : H → Set H) (F G : H → H) (w : ℕ → H) (t : ℕ) : ℝ :=
  ⟪G (w (t + 1)), Metric.nearestPointProj (upperSolSet A F G) (w t) - w (t + 1)⟫_ℝ

/-- Definitional unfolding of `outerGap`. -/
theorem outerGap_def (A : H → Set H) (F G : H → H) (w : ℕ → H) (t : ℕ) :
    outerGap A F G w t =
      ⟪G (w (t + 1)), Metric.nearestPointProj (upperSolSet A F G) (w t) - w (t + 1)⟫_ℝ := rfl

/-- Outer-loop residual envelope $R_t(v, a)$ from `\label{eq:mainestimate}`:
$R_t(v, a) = \|a\| + L_{\alpha,\beta_t}\|v - w^{t+1}\| + \|F(\bar{u}^{t+1})\| +
\beta_t \|G(\bar{u}^{t+1})\| + \alpha \|\bar{u}^{t+1} - w^t\|$. -/
noncomputable def outerResidual (F G : H → H) (α : ℝ) (L_F L_G : ℝ≥0) (β : ℕ → ℝ)
    (u_bar w : ℕ → H) (t : ℕ) (v a : H) : ℝ :=
  ‖a‖ + tikhonovLip L_F L_G α (β t) * ‖v - w (t + 1)‖ + ‖F (u_bar (t + 1))‖ +
    β t * ‖G (u_bar (t + 1))‖ + α * ‖u_bar (t + 1) - w t‖

omit [InnerProductSpace ℝ H] in
/-- Definitional unfolding of `outerResidual`. -/
theorem outerResidual_def (F G : H → H) (α : ℝ) (L_F L_G : ℝ≥0) (β : ℕ → ℝ)
    (u_bar w : ℕ → H) (t : ℕ) (v a : H) :
    outerResidual F G α L_F L_G β u_bar w t v a =
      ‖a‖ + tikhonovLip L_F L_G α (β t) * ‖v - w (t + 1)‖ + ‖F (u_bar (t + 1))‖ +
        β t * ‖G (u_bar (t + 1))‖ + α * ‖u_bar (t + 1) - w t‖ := rfl

omit [InnerProductSpace ℝ H] in
/-- Nonnegativity of `outerResidual` whenever $\alpha \ge 0$ and $\beta_t \ge 0$. -/
theorem outerResidual_nonneg (F G : H → H) {α : ℝ} (hα : 0 ≤ α) (L_F L_G : ℝ≥0) {β : ℕ → ℝ}
    {t : ℕ} (hβ : 0 ≤ β t) (u_bar w : ℕ → H) (v a : H) :
    0 ≤ outerResidual F G α L_F L_G β u_bar w t v a := by
  dsimp only [outerResidual]
  have hL : 0 ≤ tikhonovLip L_F L_G α (β t) := by
    rw [tikhonovLip_def]
    positivity
  positivity

private lemma inner_op_sub_le_of_lipschitz {B : H → H} {L : ℝ≥0} (hB_lip : LipschitzWith L B)
    {u wt1 v : H} {et : ℝ} (he : ‖wt1 - u‖ ≤ et) :
    ⟪B u, v - u⟫_ℝ ≤ ⟪B wt1, v - wt1⟫_ℝ + et * (‖B u‖ + (L : ℝ) * ‖v - wt1‖) := by
  have h1 : B u = B wt1 + (B u - B wt1) := by abel
  have h2 : v - u = (v - wt1) + (wt1 - u) := by abel
  have hsplit : ⟪B u, v - u⟫_ℝ =
      ⟪B wt1, v - wt1⟫_ℝ + ⟪B u, wt1 - u⟫_ℝ + ⟪B u - B wt1, v - wt1⟫_ℝ := by
    calc ⟪B u, v - u⟫_ℝ
        = ⟪B u, v - wt1⟫_ℝ + ⟪B u, wt1 - u⟫_ℝ := by rw [h2, inner_add_right]
      _ = (⟪B wt1, v - wt1⟫_ℝ + ⟪B u - B wt1, v - wt1⟫_ℝ) + ⟪B u, wt1 - u⟫_ℝ := by
          conv_lhs => arg 1; rw [h1, inner_add_left]
      _ = ⟪B wt1, v - wt1⟫_ℝ + ⟪B u, wt1 - u⟫_ℝ + ⟪B u - B wt1, v - wt1⟫_ℝ := by ring
  have hc1 : ⟪B u, wt1 - u⟫_ℝ ≤ ‖B u‖ * et :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))
  have hc2 : ⟪B u - B wt1, v - wt1⟫_ℝ ≤ (L : ℝ) * et * ‖v - wt1‖ := by
    have hd := hB_lip.dist_le_mul u wt1
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev u wt1] at hd
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hd.trans (mul_le_mul_of_nonneg_left he L.coe_nonneg))
        (norm_nonneg _))
  linarith

/-- **Fundamental variational inequality along outer iterates**:
if $\bar{u}^{t+1} = \bar{u}_{\alpha,\beta_t}(w^t)$ and
$\|w^{t+1} - \bar{u}^{t+1}\| \le \mathtt{e}_t$,
then for every $(v, a) \in \mathrm{gra}(\mathbb{A})$,
$$\alpha \langle w^t - w^{t+1}, v - w^{t+1} \rangle \le
\beta_t \langle \mathbb{G}(w^{t+1}), v - w^{t+1} \rangle +
\langle \mathbb{F}(w^{t+1}) + a, v - w^{t+1} \rangle + \mathtt{e}_t R_t(v, a).$$ -/
theorem inner_outerW_sub_le [CompleteSpace H] {A : H → Set H} (hA : IsMaximalMonotone A)
    {F G : H → H} {L_F L_G : ℝ≥0} (hF_mono : IsMonotoneOperator F)
    (hF_lip : LipschitzWith L_F F) (hG_mono : IsMonotoneOperator G)
    (hG_lip : LipschitzWith L_G G) {α : ℝ} (hα : 0 < α) {β e : ℕ → ℝ}
    {w : ℕ → H} (t : ℕ) (hβ : 0 ≤ β t)
    (he : ‖w (t + 1) - auxSol A F G α (β t) (w t)‖ ≤ e t)
    {v a : H} (ha : a ∈ A v) :
    α * ⟪w t - w (t + 1), v - w (t + 1)⟫_ℝ ≤
      β t * ⟪G (w (t + 1)), v - w (t + 1)⟫_ℝ + ⟪F (w (t + 1)) + a, v - w (t + 1)⟫_ℝ +
        e t * outerResidual F G α L_F L_G β
          (fun s ↦ if s = 0 then 0 else auxSol A F G α (β (s - 1)) (w (s - 1))) w t v a := by
  set u : H := auxSol A F G α (β t) (w t)
  have hu_mem : -tikhonovOp F G α (β t) (w t) u ∈ A u :=
    neg_tikhonovOp_auxSol_mem hA hF_mono hF_lip hG_mono hG_lip hα hβ (w t)
  have hmonoA := hA.isSetMonotone ha hu_mem
  rw [real_inner_comm] at hmonoA
  have hsubA : a - (-tikhonovOp F G α (β t) (w t) u) =
      (F u + a + α • (u - w t)) + β t • G u := by
    rw [tikhonovOp_apply]
    abel
  rw [hsubA, inner_add_left, inner_add_left, inner_add_left, real_inner_smul_left,
    real_inner_smul_left] at hmonoA
  have hwt_u : ⟪w t - u, v - u⟫_ℝ = -⟪u - w t, v - u⟫_ℝ := by
    rw [show w t - u = -(u - w t) by abel, inner_neg_left]
  have hcore : α * ⟪w t - u, v - u⟫_ℝ ≤
      β t * ⟪G u, v - u⟫_ℝ + ⟪F u + a, v - u⟫_ℝ := by
    rw [hwt_u, inner_add_left]
    linarith
  have hid : ⟪w t - w (t + 1), v - w (t + 1)⟫_ℝ =
      ⟪w t - u, v - u⟫_ℝ +
        (⟪u - w (t + 1), v - w (t + 1)⟫_ℝ + ⟪w t - u, u - w (t + 1)⟫_ℝ) := by
    have hs1 : w t - w (t + 1) = (w t - u) + (u - w (t + 1)) := by abel
    have hs2 : v - u = (v - w (t + 1)) - (u - w (t + 1)) := by abel
    have e1 : ⟪w t - w (t + 1), v - w (t + 1)⟫_ℝ =
        ⟪w t - u, v - w (t + 1)⟫_ℝ + ⟪u - w (t + 1), v - w (t + 1)⟫_ℝ := by
      rw [hs1, inner_add_left]
    have e2 : ⟪w t - u, v - u⟫_ℝ =
        ⟪w t - u, v - w (t + 1)⟫_ℝ - ⟪w t - u, u - w (t + 1)⟫_ℝ := by
      rw [hs2, inner_sub_right]
    linarith
  have hG_est := inner_op_sub_le_of_lipschitz hG_lip (v := v) he
  have hF_est := inner_op_sub_le_of_lipschitz hF_lip (v := v) he
  have ha_est : ⟪a, v - u⟫_ℝ ≤ ⟪a, v - w (t + 1)⟫_ℝ + ‖a‖ * e t := by
    have hsplit : ⟪a, v - u⟫_ℝ = ⟪a, v - w (t + 1)⟫_ℝ + ⟪a, w (t + 1) - u⟫_ℝ := by
      rw [← inner_add_right, sub_add_sub_cancel]
    have hc : ⟪a, w (t + 1) - u⟫_ℝ ≤ ‖a‖ * e t :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))
    linarith
  have hprox_est : ⟪u - w (t + 1), v - w (t + 1)⟫_ℝ + ⟪w t - u, u - w (t + 1)⟫_ℝ ≤
      e t * (‖v - w (t + 1)‖ + ‖u - w t‖) := by
    have hc1 : ⟪u - w (t + 1), v - w (t + 1)⟫_ℝ ≤ e t * ‖v - w (t + 1)‖ := by
      have h1 := real_inner_le_norm (u - w (t + 1)) (v - w (t + 1))
      rw [norm_sub_rev u (w (t + 1))] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))
    have hc2 : ⟪w t - u, u - w (t + 1)⟫_ℝ ≤ ‖u - w t‖ * e t := by
      have h1 := real_inner_le_norm (w t - u) (u - w (t + 1))
      rw [norm_sub_rev (w t) u, norm_sub_rev u (w (t + 1))] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left he (norm_nonneg _))
    linarith
  have hG_scaled : β t * ⟪G u, v - u⟫_ℝ ≤ β t * ⟪G (w (t + 1)), v - w (t + 1)⟫_ℝ +
      e t * (β t * ‖G u‖ + β t * (L_G : ℝ) * ‖v - w (t + 1)‖) := by
    have hmul := mul_le_mul_of_nonneg_left hG_est hβ
    linarith
  have hprox_scaled : α * (⟪u - w (t + 1), v - w (t + 1)⟫_ℝ + ⟪w t - u, u - w (t + 1)⟫_ℝ) ≤
      e t * (α * ‖v - w (t + 1)‖ + α * ‖u - w t‖) := by
    have hmul := mul_le_mul_of_nonneg_left hprox_est hα.le
    linarith
  have hFa_split : ⟪F u + a, v - u⟫_ℝ = ⟪F u, v - u⟫_ℝ + ⟪a, v - u⟫_ℝ := inner_add_left _ _ _
  have hFw_split : ⟪F (w (t + 1)) + a, v - w (t + 1)⟫_ℝ =
      ⟪F (w (t + 1)), v - w (t + 1)⟫_ℝ + ⟪a, v - w (t + 1)⟫_ℝ := inner_add_left _ _ _
  dsimp only [outerResidual]
  rw [tikhonovLip_def]
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  change α * ⟪w t - w (t + 1), v - w (t + 1)⟫_ℝ ≤
    β t * ⟪G (w (t + 1)), v - w (t + 1)⟫_ℝ + ⟪F (w (t + 1)) + a, v - w (t + 1)⟫_ℝ +
      e t * (‖a‖ + ((L_F : ℝ) + β t * (L_G : ℝ) + α) * ‖v - w (t + 1)‖ + ‖F u‖ +
        β t * ‖G u‖ + α * ‖u - w t‖)
  rw [hid, mul_add, hFw_split]
  rw [hFa_split] at hcore
  linarith

/-- **One-step squared-distance descent inequality**:
for every $t \in \mathbb{N}$ with $\alpha > 0$, $\beta_t \ge 0$, and
$\|w^{t+1} - \bar{u}_{\alpha,\beta_t}(w^t)\| \le \mathtt{e}_t$,
$$h_{t+1} - h_t \le -\frac{1}{2} \|w^{t+1} - w^t\|^2 + \frac{\beta_t}{\alpha} \Gamma_{t+1} +
\frac{\mathtt{e}_t R_t}{\alpha}.$$ -/
theorem outerAnchorDistSq_succ_sub_le [CompleteSpace H] {A : H → Set H} (hA : IsMaximalMonotone A)
    (hA_dom : IsBounded (effectiveDomain A)) {F G : H → H} {L_F L_G : ℝ≥0}
    (hF_mono : IsMonotoneOperator F) (hF_lip : LipschitzWith L_F F)
    (hG_mono : IsMonotoneOperator G) (hG_lip : LipschitzWith L_G G)
    (hS0_ne : (lowerSolSet A F).Nonempty) {α : ℝ} (hα : 0 < α) {β e : ℕ → ℝ}
    {w : ℕ → H} (t : ℕ) (hβ : 0 ≤ β t)
    (he : ‖w (t + 1) - auxSol A F G α (β t) (w t)‖ ≤ e t) :
    outerAnchorDistSq A F G w (t + 1) - outerAnchorDistSq A F G w t ≤
      -(1 / 2 : ℝ) * ‖w (t + 1) - w t‖ ^ 2 + (β t / α) * outerGap A F G w t +
        (e t * outerResidual F G α L_F L_G β
          (fun s ↦ if s = 0 then 0 else auxSol A F G α (β (s - 1)) (w (s - 1))) w t
          (Metric.nearestPointProj (upperSolSet A F G) (w t))
          (-F (Metric.nearestPointProj (upperSolSet A F G) (w t)))) / α := by
  set S₁ := upperSolSet A F G
  have hS1_ne : S₁.Nonempty := nonempty_upperSolSet hA hA_dom hF_mono hF_lip hG_mono hG_lip hS0_ne
  have hS1_closed : IsClosed S₁ := isClosed_upperSolSet hA hF_mono hF_lip hG_mono hG_lip hS0_ne
  have hS1_conv : Convex ℝ S₁ := convex_upperSolSet hA hF_mono hF_lip hG_mono hG_lip hS0_ne
  have hunp : ∀ x : H, x ∈ Metric.unpSet S₁ := fun x ↦ by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hS1_ne hS1_closed hS1_conv]
    trivial
  set p := Metric.nearestPointProj S₁ (w t)
  have hp_mem : p ∈ S₁ := Metric.nearestPointProj_mem_of_mem_unpSet (hunp (w t))
  have hdist_t : Metric.infDist (w t) S₁ = ‖w t - p‖ := by
    rw [← dist_eq_norm]
    exact (Metric.dist_nearestPointProj_of_mem_unpSet (hunp (w t))).symm
  have hdist_t1 : Metric.infDist (w (t + 1)) S₁ ≤ ‖w (t + 1) - p‖ := by
    rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hp_mem
  have hh_le : outerAnchorDistSq A F G w (t + 1) - outerAnchorDistSq A F G w t ≤
      (1 / 2 : ℝ) * ‖w (t + 1) - p‖ ^ 2 - (1 / 2 : ℝ) * ‖w t - p‖ ^ 2 := by
    dsimp only [outerAnchorDistSq]
    rw [halfInfDistSq_def, halfInfDistSq_def]
    change (1 / 2 : ℝ) * Metric.infDist (w (t + 1)) S₁ ^ 2 -
        (1 / 2 : ℝ) * Metric.infDist (w t) S₁ ^ 2 ≤
      (1 / 2 : ℝ) * ‖w (t + 1) - p‖ ^ 2 - (1 / 2 : ℝ) * ‖w t - p‖ ^ 2
    rw [hdist_t]
    have hsq : Metric.infDist (w (t + 1)) S₁ ^ 2 ≤ ‖w (t + 1) - p‖ ^ 2 := by
      have := Metric.infDist_nonneg (x := w (t + 1)) (s := S₁)
      gcongr
    linarith
  have hid_norm : (1 / 2 : ℝ) * ‖w (t + 1) - p‖ ^ 2 - (1 / 2 : ℝ) * ‖w t - p‖ ^ 2 =
      -(1 / 2 : ℝ) * ‖w (t + 1) - w t‖ ^ 2 + ⟪w (t + 1) - w t, w (t + 1) - p⟫_ℝ := by
    have hrew : w t - p = (w (t + 1) - p) - (w (t + 1) - w t) := by abel
    have hsq : ‖w t - p‖ ^ 2 =
        ‖w (t + 1) - p‖ ^ 2 - 2 * ⟪w (t + 1) - p, w (t + 1) - w t⟫_ℝ +
          ‖w (t + 1) - w t‖ ^ 2 := by
      rw [hrew, norm_sub_sq_real]
    rw [hsq, real_inner_comm (w (t + 1) - p) (w (t + 1) - w t)]
    ring
  have hp_A : -F p ∈ A p :=
    mem_lowerSolSet_iff.mp (upperSolSet_subset_lowerSolSet A F G hp_mem)
  have hmain := inner_outerW_sub_le hA hF_mono hF_lip hG_mono hG_lip hα t hβ he hp_A
  have hF_mono_p : ⟪F (w (t + 1)) + -F p, p - w (t + 1)⟫_ℝ ≤ 0 := by
    have hm := hF_mono (w (t + 1)) p
    have h1 : F (w (t + 1)) + -F p = F (w (t + 1)) - F p := by abel
    have h2 : p - w (t + 1) = -(w (t + 1) - p) := by abel
    rw [h1, h2, inner_neg_right, neg_nonpos]
    exact hm
  have hinner_eq : ⟪w t - w (t + 1), p - w (t + 1)⟫_ℝ = ⟪w (t + 1) - w t, w (t + 1) - p⟫_ℝ := by
    rw [show w t - w (t + 1) = -(w (t + 1) - w t) by abel,
      show p - w (t + 1) = -(w (t + 1) - p) by abel, inner_neg_left, inner_neg_right, neg_neg]
  have hdiv : ⟪w (t + 1) - w t, w (t + 1) - p⟫_ℝ ≤ (β t / α) * outerGap A F G w t +
      (e t * outerResidual F G α L_F L_G β
        (fun s ↦ if s = 0 then 0 else auxSol A F G α (β (s - 1)) (w (s - 1))) w t p (-F p)) /
        α := by
    rw [← hinner_eq]
    have hle1 : α * ⟪w t - w (t + 1), p - w (t + 1)⟫_ℝ ≤ β t * outerGap A F G w t +
        e t * outerResidual F G α L_F L_G β
          (fun s ↦ if s = 0 then 0 else auxSol A F G α (β (s - 1)) (w (s - 1))) w t p (-F p) := by
      dsimp only [outerGap]
      change α * ⟪w t - w (t + 1), p - w (t + 1)⟫_ℝ ≤ β t * ⟪G (w (t + 1)), p - w (t + 1)⟫_ℝ +
        e t * outerResidual F G α L_F L_G β
          (fun s ↦ if s = 0 then 0 else auxSol A F G α (β (s - 1)) (w (s - 1))) w t p (-F p)
      linarith
    have hle2 := div_le_div_of_nonneg_right hle1 hα.le
    rw [mul_div_cancel_left₀ _ hα.ne'] at hle2
    calc ⟪w t - w (t + 1), p - w (t + 1)⟫_ℝ
        ≤ (β t * outerGap A F G w t + e t * outerResidual F G α L_F L_G β
            (fun s ↦ if s = 0 then 0 else auxSol A F G α (β (s - 1)) (w (s - 1))) w t p
            (-F p)) / α := hle2
      _ = (β t / α) * outerGap A F G w t + (e t * outerResidual F G α L_F L_G β
            (fun s ↦ if s = 0 then 0 else auxSol A F G α (β (s - 1)) (w (s - 1))) w t p
            (-F p)) / α := by ring
  linarith

omit [InnerProductSpace ℝ H] in
private lemma norm_apply_le_of_lipschitzWith {B : H → H} {L : ℝ≥0} (hB : LipschitzWith L B)
    (x : H) : ‖B x‖ ≤ ‖B 0‖ + (L : ℝ) * ‖x‖ := by
  have hd : ‖B x - B 0‖ ≤ (L : ℝ) * ‖x‖ := by
    simpa [dist_eq_norm] using hB.dist_le_mul x 0
  calc ‖B x‖ = ‖(B x - B 0) + B 0‖ := by abel_nf
    _ ≤ ‖B x - B 0‖ + ‖B 0‖ := norm_add_le _ _
    _ ≤ (L : ℝ) * ‖x‖ + ‖B 0‖ := add_le_add hd le_rfl
    _ = ‖B 0‖ + (L : ℝ) * ‖x‖ := by ring

private lemma outer_boundedness_package [CompleteSpace H] {A : H → Set H}
    (hA : IsMaximalMonotone A) (hA_dom : IsBounded (effectiveDomain A))
    {F G : H → H} {L_F L_G : ℝ≥0} (hF_mono : IsMonotoneOperator F)
    (hF_lip : LipschitzWith L_F F) (hG_mono : IsMonotoneOperator G)
    (hG_lip : LipschitzWith L_G G) (hS0_ne : (lowerSolSet A F).Nonempty)
    {α : ℝ} (hα : 0 < α) {β e : ℕ → ℝ} {w : ℕ → H}
    (hβ_pos : ∀ t, 0 < β t) (hβ_zero : Tendsto β atTop (𝓝 0))
    (he_ratio : Tendsto (fun t ↦ e t / β t) atTop (𝓝 0))
    (he_bound : ∀ t, ‖w (t + 1) - auxSol A F G α (β t) (w t)‖ ≤ e t) :
    let u_bar : ℕ → H := fun s ↦ if s = 0 then 0 else auxSol A F G α (β (s - 1)) (w (s - 1))
    let p : ℕ → H := fun t ↦ Metric.nearestPointProj (upperSolSet A F G) (w t)
    Tendsto e atTop (𝓝 0) ∧
      (∃ C_w : ℝ, ∀ t, ‖w t‖ ≤ C_w) ∧
      (∃ C_R : ℝ, 0 ≤ C_R ∧ ∀ t, outerResidual F G α L_F L_G β u_bar w t (p t) (-F (p t)) ≤ C_R) ∧
      (∃ C_G : ℝ, ∀ t, |outerGap A F G w t| ≤ C_G) := by
  intro u_bar p
  have he_zero : Tendsto e atTop (𝓝 0) := by
    have hprod : Tendsto (fun t ↦ (e t / β t) * β t) atTop (𝓝 (0 * 0)) := he_ratio.mul hβ_zero
    rw [mul_zero] at hprod
    exact hprod.congr fun t ↦ div_mul_cancel₀ (e t) (hβ_pos t).ne'
  obtain ⟨M_A, hM_A⟩ := isBounded_iff_forall_norm_le.mp hA_dom
  have hS1_ne : (upperSolSet A F G).Nonempty :=
    nonempty_upperSolSet hA hA_dom hF_mono hF_lip hG_mono hG_lip hS0_ne
  obtain ⟨y₀, hy₀⟩ := id hS1_ne
  have hM_A_nn : 0 ≤ M_A :=
    (norm_nonneg y₀).trans (hM_A y₀ (lowerSolSet_subset_effectiveDomain A F
      (upperSolSet_subset_lowerSolSet A F G hy₀)))
  obtain ⟨M_e, hM_e⟩ := isBounded_iff_forall_norm_le.mp he_zero.cauchySeq.isBounded_range
  have hu_norm : ∀ t, ‖u_bar (t + 1)‖ ≤ M_A := fun t ↦ by
    dsimp only [u_bar]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    exact hM_A _ (auxSol_mem_effectiveDomain hA hF_mono hF_lip hG_mono hG_lip hα
      (hβ_pos t).le (w t))
  have hw_norm : ∃ C_w : ℝ, ∀ t, ‖w t‖ ≤ C_w := by
    refine ⟨max ‖w 0‖ (M_A + M_e), fun t ↦ ?_⟩
    cases t with
    | zero => exact le_max_left _ _
    | succ t =>
      have h1 : ‖w (t + 1)‖ ≤ ‖u_bar (t + 1)‖ + ‖w (t + 1) - u_bar (t + 1)‖ := by
        calc ‖w (t + 1)‖ = ‖u_bar (t + 1) + (w (t + 1) - u_bar (t + 1))‖ := by abel_nf
          _ ≤ ‖u_bar (t + 1)‖ + ‖w (t + 1) - u_bar (t + 1)‖ := norm_add_le _ _
      have h2 : ‖w (t + 1) - u_bar (t + 1)‖ ≤ M_e := by
        have he1 : ‖w (t + 1) - u_bar (t + 1)‖ ≤ e t := by simpa [u_bar] using he_bound t
        have he3 := hM_e (e t) (mem_range_self t)
        rw [Real.norm_eq_abs] at he3
        linarith [le_abs_self (e t)]
      exact (by linarith [hu_norm t] : ‖w (t + 1)‖ ≤ M_A + M_e).trans (le_max_right _ _)
  obtain ⟨C_w, hC_w⟩ := hw_norm
  have hC_w_nn : 0 ≤ C_w := (norm_nonneg (w 0)).trans (hC_w 0)
  have hp_norm : ∀ t, ‖p t‖ ≤ M_A := fun t ↦ by
    have hunp : w t ∈ Metric.unpSet (upperSolSet A F G) := by
      rw [Metric.unpSet_eq_univ_of_isClosed_convex hS1_ne
        (isClosed_upperSolSet hA hF_mono hF_lip hG_mono hG_lip hS0_ne)
        (convex_upperSolSet hA hF_mono hF_lip hG_mono hG_lip hS0_ne)]
      trivial
    exact hM_A _ (lowerSolSet_subset_effectiveDomain A F
      (upperSolSet_subset_lowerSolSet A F G (Metric.nearestPointProj_mem_of_mem_unpSet hunp)))
  obtain ⟨M_β, hM_β⟩ := isBounded_iff_forall_norm_le.mp hβ_zero.cauchySeq.isBounded_range
  have hβ_le : ∀ t, β t ≤ M_β := fun t ↦ by
    have h1 := hM_β (β t) (mem_range_self t)
    rwa [Real.norm_of_nonneg (hβ_pos t).le] at h1
  have hM_β_nn : 0 ≤ M_β := (hβ_pos 0).le.trans (hβ_le 0)
  have hL_le : ∀ t, tikhonovLip L_F L_G α (β t) ≤ (L_F : ℝ) + M_β * (L_G : ℝ) + α := fun t ↦ by
    rw [tikhonovLip_def]
    linarith [mul_le_mul_of_nonneg_right (hβ_le t) L_G.coe_nonneg]
  have hR_p : ∃ C_R : ℝ, 0 ≤ C_R ∧
      ∀ t, outerResidual F G α L_F L_G β u_bar w t (p t) (-F (p t)) ≤ C_R := by
    let C_R := (‖F 0‖ + (L_F : ℝ) * M_A) +
        ((L_F : ℝ) + M_β * (L_G : ℝ) + α) * (M_A + C_w) +
        (‖F 0‖ + (L_F : ℝ) * M_A) + M_β * (‖G 0‖ + (L_G : ℝ) * M_A) + α * (M_A + C_w)
    refine ⟨C_R, by positivity, fun t ↦ ?_⟩
    dsimp only [outerResidual, C_R]
    have ha_bd : ‖-F (p t)‖ ≤ ‖F 0‖ + (L_F : ℝ) * M_A := by
      rw [norm_neg]
      exact (norm_apply_le_of_lipschitzWith hF_lip _).trans (by gcongr; exact hp_norm t)
    have hpw : ‖p t - w (t + 1)‖ ≤ M_A + C_w :=
      (norm_sub_le _ _).trans (add_le_add (hp_norm t) (hC_w (t + 1)))
    have hL_nn : 0 ≤ tikhonovLip L_F L_G α (β t) :=
      (tikhonovLip_pos L_F L_G hα (hβ_pos t).le).le
    have hterm1 : tikhonovLip L_F L_G α (β t) * ‖p t - w (t + 1)‖ ≤
        ((L_F : ℝ) + M_β * (L_G : ℝ) + α) * (M_A + C_w) :=
      mul_le_mul (hL_le t) hpw (norm_nonneg _) (by positivity)
    have hterm2 : ‖F (u_bar (t + 1))‖ ≤ ‖F 0‖ + (L_F : ℝ) * M_A :=
      (norm_apply_le_of_lipschitzWith hF_lip _).trans (by gcongr; exact hu_norm t)
    have hterm3 : β t * ‖G (u_bar (t + 1))‖ ≤ M_β * (‖G 0‖ + (L_G : ℝ) * M_A) :=
      mul_le_mul (hβ_le t)
        ((norm_apply_le_of_lipschitzWith hG_lip _).trans (by gcongr; exact hu_norm t))
        (norm_nonneg _) hM_β_nn
    have hterm4 : α * ‖u_bar (t + 1) - w t‖ ≤ α * (M_A + C_w) :=
      mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add (hu_norm t) (hC_w t))) hα.le
    linarith
  have hG_gap : ∃ C_G : ℝ, ∀ t, |outerGap A F G w t| ≤ C_G := by
    refine ⟨(‖G 0‖ + (L_G : ℝ) * C_w) * (M_A + C_w), fun t ↦ ?_⟩
    dsimp only [outerGap]
    have hcs : |⟪G (w (t + 1)), p t - w (t + 1)⟫_ℝ| ≤ ‖G (w (t + 1))‖ * ‖p t - w (t + 1)‖ :=
      abs_real_inner_le_norm _ _
    have hGw : ‖G (w (t + 1))‖ ≤ ‖G 0‖ + (L_G : ℝ) * C_w :=
      (norm_apply_le_of_lipschitzWith hG_lip _).trans (by gcongr; exact hC_w (t + 1))
    have hpw : ‖p t - w (t + 1)‖ ≤ M_A + C_w :=
      (norm_sub_le _ _).trans (add_le_add (hp_norm t) (hC_w (t + 1)))
    exact hcs.trans (mul_le_mul hGw hpw (norm_nonneg _) (by positivity))
  exact ⟨he_zero, ⟨C_w, hC_w⟩, hR_p, hG_gap⟩

private lemma mem_lowerSolSet_of_tendsto_toWeakSpace [CompleteSpace H] {A : H → Set H}
    (hA : IsMaximalMonotone A) {F G : H → H} {L_F L_G : ℝ≥0}
    (hF_mono : IsMonotoneOperator F) (hF_lip : LipschitzWith L_F F)
    (hG_mono : IsMonotoneOperator G) (hG_lip : LipschitzWith L_G G)
    {α : ℝ} (hα : 0 < α) {β e : ℕ → ℝ} {w : ℕ → H}
    (hβ_pos : ∀ t, 0 < β t) (hβ_zero : Tendsto β atTop (𝓝 0))
    (he_zero : Tendsto e atTop (𝓝 0))
    (he_bound : ∀ t, ‖w (t + 1) - auxSol A F G α (β t) (w t)‖ ≤ e t)
    {φ : ℕ → ℕ} (hφ_tend : Tendsto φ atTop atTop) {w_lim : H}
    (hw_weak : Tendsto (fun k ↦ toWeakSpace ℝ H (w (φ k))) atTop (𝓝 (toWeakSpace ℝ H w_lim)))
    (hdiff_zero : Tendsto (fun k ↦ ‖w (φ k + 1) - w (φ k)‖) atTop (𝓝 0)) :
    w_lim ∈ lowerSolSet A F := by
  have hmaxAF : IsMaximalMonotone (opAdd A (ofFun F)) :=
    isMaximalMonotone_add_ofFun hA hF_mono hF_lip
  rw [lowerSolSet_def, mem_zeroSet_iff, mem_iff_forall_inner_nonneg_of_isMaximalMonotone hmaxAF]
  intro v b hb
  rw [zero_sub]
  simp only [mem_opAdd_iff, mem_ofFun_iff] at hb
  rcases hb with ⟨a, ha, _, rfl, rfl⟩
  have hw1_weak :
      Tendsto (fun k ↦ toWeakSpace ℝ H (w (φ k + 1))) atTop (𝓝 (toWeakSpace ℝ H w_lim)) := by
    have hdiff_vec : Tendsto (fun k ↦ w (φ k + 1) - w (φ k)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hdiff_zero
    have hdiff_weak :
        Tendsto (fun k ↦ toWeakSpace ℝ H (w (φ k + 1) - w (φ k))) atTop
          (𝓝 (toWeakSpace ℝ H 0)) :=
      ((toWeakSpaceCLM ℝ H).continuous.tendsto 0).comp hdiff_vec
    have hsum := hw_weak.add hdiff_weak
    rw [← map_add, add_zero] at hsum
    exact hsum.congr fun k ↦ by rw [← map_add, add_sub_cancel]
  obtain ⟨C_w, hC_w⟩ := isBounded_iff_forall_norm_le.mp hw1_weak.isBounded_range_of_toWeakSpace
  obtain ⟨M_w, hM_w⟩ := isBounded_iff_forall_norm_le.mp hw_weak.isBounded_range_of_toWeakSpace
  obtain ⟨M_e, hM_e⟩ := isBounded_iff_forall_norm_le.mp he_zero.cauchySeq.isBounded_range
  obtain ⟨M_β, hM_β⟩ := isBounded_iff_forall_norm_le.mp hβ_zero.cauchySeq.isBounded_range
  have hC_w_nn : 0 ≤ C_w := (norm_nonneg _).trans (hC_w _ (mem_range_self 0))
  have hM_w_nn : 0 ≤ M_w := (norm_nonneg _).trans (hM_w _ (mem_range_self 0))
  have hM_β_nn : 0 ≤ M_β := (hβ_pos 0).le.trans (by
    have h := hM_β (β 0) (mem_range_self 0)
    rwa [Real.norm_of_nonneg (hβ_pos 0).le] at h)
  let u_bar : ℕ → H := fun s ↦ if s = 0 then 0 else auxSol A F G α (β (s - 1)) (w (s - 1))
  have hu_bdd : ∀ k, ‖u_bar (φ k + 1)‖ ≤ C_w + M_e := fun k ↦ by
    have hek : ‖w (φ k + 1) - u_bar (φ k + 1)‖ ≤ M_e := by
      have h1 : ‖w (φ k + 1) - u_bar (φ k + 1)‖ ≤ e (φ k) := by
        simpa [u_bar] using he_bound (φ k)
      have h2 := hM_e (e (φ k)) (mem_range_self (φ k))
      rw [Real.norm_eq_abs] at h2
      exact h1.trans (h2.trans' (le_abs_self _))
    have hwk_exact : ‖w (φ k + 1)‖ ≤ C_w := hC_w _ (mem_range_self k)
    calc ‖u_bar (φ k + 1)‖ = ‖w (φ k + 1) - (w (φ k + 1) - u_bar (φ k + 1))‖ := by abel_nf
      _ ≤ ‖w (φ k + 1)‖ + ‖w (φ k + 1) - u_bar (φ k + 1)‖ := norm_sub_le _ _
      _ ≤ C_w + M_e := add_le_add hwk_exact hek
  let M_u : ℝ := C_w + M_e
  have hM_u_nn : 0 ≤ M_u := (norm_nonneg _).trans (hu_bdd 0)
  let C_R : ℝ := ‖a‖ + ((L_F : ℝ) + M_β * (L_G : ℝ) + α) * (‖v‖ + C_w) +
    (‖F 0‖ + (L_F : ℝ) * M_u) + M_β * (‖G 0‖ + (L_G : ℝ) * M_u) + α * (M_u + M_w)
  have hR_le : ∀ k, outerResidual F G α L_F L_G β u_bar w (φ k) v a ≤ C_R := fun k ↦ by
    dsimp only [outerResidual, C_R]
    have hβk : β (φ k) ≤ M_β := by
      have h := hM_β (β (φ k)) (mem_range_self (φ k))
      rwa [Real.norm_of_nonneg (hβ_pos (φ k)).le] at h
    have hLk : tikhonovLip L_F L_G α (β (φ k)) ≤ (L_F : ℝ) + M_β * (L_G : ℝ) + α := by
      rw [tikhonovLip_def]
      linarith [mul_le_mul_of_nonneg_right hβk L_G.coe_nonneg]
    have hLk_nn : 0 ≤ tikhonovLip L_F L_G α (β (φ k)) :=
      (tikhonovLip_pos L_F L_G hα (hβ_pos (φ k)).le).le
    have hvw : ‖v - w (φ k + 1)‖ ≤ ‖v‖ + C_w :=
      (norm_sub_le v _).trans (add_le_add le_rfl (hC_w _ (mem_range_self k)))
    have ht1 : tikhonovLip L_F L_G α (β (φ k)) * ‖v - w (φ k + 1)‖ ≤
        ((L_F : ℝ) + M_β * (L_G : ℝ) + α) * (‖v‖ + C_w) :=
      mul_le_mul hLk hvw (norm_nonneg _) (by positivity)
    have ht2 : ‖F (u_bar (φ k + 1))‖ ≤ ‖F 0‖ + (L_F : ℝ) * M_u :=
      (norm_apply_le_of_lipschitzWith hF_lip _).trans (by gcongr; exact hu_bdd k)
    have ht3 : β (φ k) * ‖G (u_bar (φ k + 1))‖ ≤ M_β * (‖G 0‖ + (L_G : ℝ) * M_u) :=
      mul_le_mul hβk
        ((norm_apply_le_of_lipschitzWith hG_lip _).trans (by gcongr; exact hu_bdd k))
        (norm_nonneg _) hM_β_nn
    have ht4 : α * ‖u_bar (φ k + 1) - w (φ k)‖ ≤ α * (M_u + M_w) :=
      mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add (hu_bdd k) (hM_w _ (mem_range_self k)))) hα.le
    linarith
  have hineq : ∀ k : ℕ, -(α * (‖v‖ + C_w) * ‖w (φ k + 1) - w (φ k)‖) ≤
      β (φ k) * ⟪G v, v - w (φ k + 1)⟫_ℝ + ⟪a + F v, v - w (φ k + 1)⟫_ℝ + e (φ k) * C_R := by
    intro k
    have hmain := inner_outerW_sub_le hA hF_mono hF_lip hG_mono hG_lip hα (φ k)
      (hβ_pos (φ k)).le (he_bound (φ k)) ha
    change α * ⟪w (φ k) - w (φ k + 1), v - w (φ k + 1)⟫_ℝ ≤
      β (φ k) * ⟪G (w (φ k + 1)), v - w (φ k + 1)⟫_ℝ +
        ⟪F (w (φ k + 1)) + a, v - w (φ k + 1)⟫_ℝ +
        e (φ k) * outerResidual F G α L_F L_G β u_bar w (φ k) v a at hmain
    have hG_le : β (φ k) * ⟪G (w (φ k + 1)), v - w (φ k + 1)⟫_ℝ ≤
        β (φ k) * ⟪G v, v - w (φ k + 1)⟫_ℝ := by
      have hm := hG_mono v (w (φ k + 1))
      rw [inner_sub_left] at hm
      exact mul_le_mul_of_nonneg_left (by linarith) (hβ_pos (φ k)).le
    have hF_le : ⟪F (w (φ k + 1)) + a, v - w (φ k + 1)⟫_ℝ ≤
        ⟪a + F v, v - w (φ k + 1)⟫_ℝ := by
      have hm := hF_mono v (w (φ k + 1))
      rw [inner_sub_left] at hm
      rw [inner_add_left, inner_add_left]
      linarith
    have hek_nn : 0 ≤ e (φ k) := (norm_nonneg _).trans (he_bound (φ k))
    have heR_le : e (φ k) * outerResidual F G α L_F L_G β u_bar w (φ k) v a ≤ e (φ k) * C_R :=
      mul_le_mul_of_nonneg_left (hR_le k) hek_nn
    have hlhs : -(α * (‖v‖ + C_w) * ‖w (φ k + 1) - w (φ k)‖) ≤
        α * ⟪w (φ k) - w (φ k + 1), v - w (φ k + 1)⟫_ℝ := by
      have hcs : |⟪w (φ k) - w (φ k + 1), v - w (φ k + 1)⟫_ℝ| ≤
          ‖w (φ k + 1) - w (φ k)‖ * (‖v‖ + C_w) := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [norm_sub_rev (w (φ k)) (w (φ k + 1))]
        exact mul_le_mul_of_nonneg_left
          ((norm_sub_le v _).trans (add_le_add le_rfl (hC_w _ (mem_range_self k)))) (norm_nonneg _)
      have hneg := (abs_le.mp hcs).1
      have hmul := mul_le_mul_of_nonneg_left hneg hα.le
      linarith
    linarith
  have hinner_tend : ∀ z : H,
      Tendsto (fun k ↦ ⟪z, v - w (φ k + 1)⟫_ℝ) atTop (𝓝 ⟪z, v - w_lim⟫_ℝ) := fun z ↦ by
    have h1 := (tendsto_const_nhds (x := ⟪z, v⟫_ℝ)).sub
      (tendsto_inner_of_tendsto_toWeakSpace hw1_weak z)
    rw [← inner_sub_right] at h1
    exact h1.congr fun k ↦ (inner_sub_right z v (w (φ k + 1))).symm
  have hlhs_lim :
      Tendsto (fun k ↦ -(α * (‖v‖ + C_w) * ‖w (φ k + 1) - w (φ k)‖)) atTop (𝓝 0) := by
    simpa using (hdiff_zero.const_mul (α * (‖v‖ + C_w))).neg
  have hrhs_lim :
      Tendsto (fun k ↦ β (φ k) * ⟪G v, v - w (φ k + 1)⟫_ℝ +
        ⟪a + F v, v - w (φ k + 1)⟫_ℝ + e (φ k) * C_R) atTop
        (𝓝 (0 * ⟪G v, v - w_lim⟫_ℝ + ⟪a + F v, v - w_lim⟫_ℝ + 0 * C_R)) :=
    (((hβ_zero.comp hφ_tend).mul (hinner_tend (G v))).add (hinner_tend (a + F v))).add
      ((he_zero.comp hφ_tend).mul_const C_R)
  have hle_lim : 0 ≤ ⟪a + F v, v - w_lim⟫_ℝ := by
    simpa using le_of_tendsto_of_tendsto' hlhs_lim hrhs_lim hineq
  rwa [show v - w_lim = -(w_lim - v) by abel, inner_neg_right, ← inner_neg_left] at hle_lim

private lemma tendsto_zero_of_forall_subseq_exists_subseq {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hsub : ∀ η : ℕ → ℕ, StrictMono η →
      ∃ χ : ℕ → ℕ, StrictMono χ ∧ Tendsto (fun k ↦ a (η (χ k))) atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 0) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hinf⟩ := hnot
  have hge : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ε ≤ a n := fun N ↦ by
    obtain ⟨n, hnN, hdist⟩ := hinf N
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha n)] at hdist
    exact ⟨n, hnN, hdist⟩
  let η : ℕ → ℕ := Nat.rec (Nat.find (hge 0)) fun _ prev ↦ Nat.find (hge (prev + 1))
  have hη_mono : StrictMono η := strictMono_nat_of_lt_succ fun k ↦
    (Nat.find_spec (hge (η k + 1))).1
  have hη_ge : ∀ k, ε ≤ a (η k) := fun k ↦ by
    cases k with
    | zero => exact (Nat.find_spec (hge 0)).2
    | succ k => exact (Nat.find_spec (hge (η k + 1))).2
  obtain ⟨χ, hχ_mono, hlim⟩ := hsub η hη_mono
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hlim ε hε
  have h1 := hK K le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha (η (χ K)))] at h1
  linarith [hη_ge (χ K)]

private lemma tendsto_and_sub_sq_tendsto_zero_of_antitone_tail {h d : ℕ → ℝ} {T₀ : ℕ}
    (hh_nn : ∀ t, 0 ≤ h t)
    (hstep : ∀ t, T₀ ≤ t → h (t + 1) - h t ≤ -(1 / 2 : ℝ) * d t ^ 2) :
    (∃ L_h : ℝ, Tendsto h atTop (𝓝 L_h)) ∧ Tendsto d atTop (𝓝 0) := by
  have hanti : Antitone (fun k ↦ h (k + T₀)) := antitone_nat_of_succ_le fun k ↦ by
    have hs := hstep (k + T₀) (Nat.le_add_left T₀ k)
    have hsq : 0 ≤ (1 / 2 : ℝ) * d (k + T₀) ^ 2 := by positivity
    rw [show k + 1 + T₀ = k + T₀ + 1 by omega]
    linarith
  have hlim : ∃ L_h : ℝ, Tendsto h atTop (𝓝 L_h) := by
    rcases tendsto_atTop_of_antitone hanti with hbot | ⟨L_h, hL⟩
    · exfalso
      obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atBot.mp hbot (-1))
      linarith [hN N le_rfl, hh_nn (N + T₀)]
    · exact ⟨L_h, (tendsto_add_atTop_iff_nat T₀).mp hL⟩
  have hsum : Summable (fun k ↦ d (k + T₀) ^ 2) := by
    refine summable_of_sum_range_le (fun _ ↦ sq_nonneg _) (c := 2 * h T₀) fun N ↦ ?_
    have htele : ∑ k ∈ Finset.range N, (1 / 2 : ℝ) * d (k + T₀) ^ 2 ≤
        h T₀ - h (N + T₀) := by
      calc ∑ k ∈ Finset.range N, (1 / 2 : ℝ) * d (k + T₀) ^ 2
          ≤ ∑ k ∈ Finset.range N, (h (k + T₀) - h (k + 1 + T₀)) :=
            Finset.sum_le_sum fun k _ ↦ by
              have hs := hstep (k + T₀) (Nat.le_add_left T₀ k)
              rw [show k + 1 + T₀ = k + T₀ + 1 by omega]
              linarith
        _ = h (0 + T₀) - h (N + T₀) :=
            Finset.sum_range_sub' (fun k ↦ h (k + T₀)) N
        _ = h T₀ - h (N + T₀) := by rw [zero_add]
    rw [← Finset.mul_sum] at htele
    linarith [hh_nn (N + T₀)]
  have hd_zero : Tendsto d atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat T₀]
    have hsq_zero : Tendsto (fun k ↦ ‖d (k + T₀)‖ ^ 2) atTop (𝓝 0) := by
      simpa [Real.norm_eq_abs, sq_abs] using hsum.tendsto_atTop_zero
    have hnorm_zero : Tendsto (fun k ↦ ‖d (k + T₀)‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hsq_zero
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_zero
  exact ⟨hlim, hd_zero⟩

private lemma tendsto_outerAnchorDistSq_zero [CompleteSpace H] {A : H → Set H}
    (hA : IsMaximalMonotone A) (hA_dom : IsBounded (effectiveDomain A))
    {F G : H → H} {L_F L_G : ℝ≥0} (hF_mono : IsMonotoneOperator F)
    (hF_lip : LipschitzWith L_F F) (hG_mono : IsMonotoneOperator G)
    (hG_lip : LipschitzWith L_G G) (hS0_ne : (lowerSolSet A F).Nonempty)
    {α : ℝ} (hα : 0 < α) {β e : ℕ → ℝ} {w : ℕ → H}
    (hβ_pos : ∀ t, 0 < β t) (hβ_zero : Tendsto β atTop (𝓝 0))
    (hβ_not_sum : ¬ Summable β)
    (he_ratio : Tendsto (fun t ↦ e t / β t) atTop (𝓝 0))
    (he_bound : ∀ t, ‖w (t + 1) - auxSol A F G α (β t) (w t)‖ ≤ e t)
    (hsubseq : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
      Tendsto (fun k ↦ ‖w (φ k + 1) - w (φ k)‖) atTop (𝓝 0) →
      (∀ ε > 0, ∀ᶠ k in atTop, -ε ≤ outerGap A F G w (φ k)) →
      ∃ χ : ℕ → ℕ, StrictMono χ ∧
        Tendsto (fun k ↦ outerAnchorDistSq A F G w (φ (χ k))) atTop (𝓝 0)) :
    Tendsto (outerAnchorDistSq A F G w) atTop (𝓝 0) := by
  obtain ⟨he_zero, _, ⟨C_R, hC_R_nn, hR_le⟩, ⟨C_G, hG_le⟩⟩ :=
    outer_boundedness_package hA hA_dom hF_mono hF_lip hG_mono hG_lip hS0_ne
      hα hβ_pos hβ_zero he_ratio he_bound
  set u_bar : ℕ → H := fun s ↦ if s = 0 then 0 else auxSol A F G α (β (s - 1)) (w (s - 1))
  set p : ℕ → H := fun t ↦ Metric.nearestPointProj (upperSolSet A F G) (w t)
  set h : ℕ → ℝ := outerAnchorDistSq A F G w
  let R : ℕ → ℝ := fun t ↦ outerResidual F G α L_F L_G β u_bar w t (p t) (-F (p t))
  let D : ℕ → ℝ := fun t ↦ β t * outerGap A F G w t + R t * e t
  let E : ℕ → ℝ := fun t ↦
    -(1 / 2 : ℝ) * ‖w (t + 1) - w t‖ ^ 2 + (β t / α) * outerGap A F G w t + (e t * R t) / α
  have hmain : ∀ t, h (t + 1) - h t ≤ E t := fun t ↦
    outerAnchorDistSq_succ_sub_le hA hA_dom hF_mono hF_lip hG_mono hG_lip hS0_ne
      hα t (hβ_pos t).le (he_bound t)
  have hE_eq : ∀ t, E t = -(1 / 2 : ℝ) * ‖w (t + 1) - w t‖ ^ 2 + D t / α := fun t ↦ by
    dsimp only [E, D]; ring
  have he_nn : ∀ t, 0 ≤ e t := fun t ↦ (norm_nonneg _).trans (he_bound t)
  have hR_nn : ∀ t, 0 ≤ R t := fun t ↦
    outerResidual_nonneg F G hα.le L_F L_G (hβ_pos t).le u_bar w (p t) (-F (p t))
  have hD_gap : ∀ t, 0 < D t → -(C_R * (e t / β t)) < outerGap A F G w t := fun t hDt ↦ by
    dsimp only [D] at hDt
    have hRe : R t * e t ≤ C_R * e t := mul_le_mul_of_nonneg_right (hR_le t) (he_nn t)
    have hpos : 0 < β t * outerGap A F G w t + C_R * e t := lt_of_lt_of_le hDt (by linarith)
    have heq : β t * outerGap A F G w t + C_R * e t =
        β t * (outerGap A F G w t + C_R * (e t / β t)) := by
      field_simp [(hβ_pos t).ne']
    rw [heq] at hpos
    linarith [pos_of_mul_pos_right hpos (hβ_pos t).le]
  have hE_upper : Tendsto (fun t ↦ (β t * C_G + C_R * e t) / α) atTop (𝓝 0) := by
    have hnum : Tendsto (fun t ↦ β t * C_G + C_R * e t) atTop (𝓝 (0 * C_G + C_R * 0)) :=
      (hβ_zero.mul_const C_G).add (he_zero.const_mul C_R)
    have hnum0 : Tendsto (fun t ↦ β t * C_G + C_R * e t) atTop (𝓝 0) := by
      simpa using hnum
    simpa using hnum0.div_const α
  have hE_le : ∀ t, E t ≤ (β t * C_G + C_R * e t) / α := fun t ↦ by
    dsimp only [E]
    have h1 : β t * outerGap A F G w t ≤ β t * C_G :=
      mul_le_mul_of_nonneg_left (le_abs_self _ |>.trans (hG_le t)) (hβ_pos t).le
    have h2 : e t * R t ≤ C_R * e t := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hR_le t) (he_nn t)
    have hsq : 0 ≤ (1 / 2 : ℝ) * ‖w (t + 1) - w t‖ ^ 2 := by positivity
    have hdiv1 : (β t / α) * outerGap A F G w t ≤ (β t * C_G) / α := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right h1 hα.le
    have hdiv2 : (e t * R t) / α ≤ (C_R * e t) / α :=
      div_le_div_of_nonneg_right h2 hα.le
    rw [add_div]
    linarith
  by_cases hcase1 : ∃ T₀ : ℕ, ∀ t, T₀ ≤ t → D t ≤ 0
  · obtain ⟨T₀, hT₀⟩ := hcase1
    have hstep1 : ∀ t, T₀ ≤ t → h (t + 1) - h t ≤ -(1 / 2 : ℝ) * ‖w (t + 1) - w t‖ ^ 2 :=
      fun t ht ↦ by
        have hD_div : D t / α ≤ 0 := div_nonpos_of_nonpos_of_nonneg (hT₀ t ht) hα.le
        linarith [hmain t, hE_eq t]
    obtain ⟨⟨L_h, hL_h⟩, hdiff_all⟩ := tendsto_and_sub_sq_tendsto_zero_of_antitone_tail
      (outerAnchorDistSq_nonneg A F G w) hstep1
    have hgap_nonpos : ∀ t, T₀ ≤ t → outerGap A F G w t ≤ 0 := fun t ht ↦ by
      have hDt := hT₀ t ht
      dsimp only [D] at hDt
      have hRe_nn : 0 ≤ R t * e t := mul_nonneg (hR_nn t) (he_nn t)
      have hmul_np : β t * outerGap A F G w t ≤ 0 := by linarith
      by_contra! hgt
      have hpos := mul_pos (hβ_pos t) hgt
      linarith
    have hno_neg_limsup : ∀ ε > 0, ∀ N : ℕ, ∃ t : ℕ, N ≤ t ∧ -ε < outerGap A F G w t := by
      intro ε hε N
      by_contra! hle
      obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp he_ratio (ε / (2 * (C_R + 1))) (by positivity)
      let M : ℕ := max N T₁
      have hβ_sum : Summable β := by
        rw [← summable_nat_add_iff M]
        refine summable_of_sum_range_le (fun k ↦ (hβ_pos (k + M)).le)
          (c := (2 * α / ε) * h M) fun K ↦ ?_
        have htele : ∑ k ∈ Finset.range K, (ε / (2 * α)) * β (k + M) ≤ h M - h (K + M) := by
          calc ∑ k ∈ Finset.range K, (ε / (2 * α)) * β (k + M)
              ≤ ∑ k ∈ Finset.range K, (h (k + M) - h (k + 1 + M)) := by
                refine Finset.sum_le_sum fun k _ ↦ ?_
                have hMkN : N ≤ k + M := (le_max_left N T₁).trans (Nat.le_add_left M k)
                have hMkT : T₁ ≤ k + M := (le_max_right N T₁).trans (Nat.le_add_left M k)
                have hgap_k : outerGap A F G w (k + M) ≤ -ε := hle (k + M) hMkN
                have hrat_k : e (k + M) / β (k + M) ≤ ε / (2 * (C_R + 1)) := by
                  have hd := (hT₁ (k + M) hMkT).le
                  rw [Real.dist_eq, sub_zero,
                    abs_of_nonneg (div_nonneg (he_nn (k + M)) (hβ_pos (k + M)).le)] at hd
                  exact hd
                have hD_k : D (k + M) ≤ -(ε / 2) * β (k + M) := by
                  dsimp only [D]
                  have h1 : β (k + M) * outerGap A F G w (k + M) ≤ β (k + M) * (-ε) :=
                    mul_le_mul_of_nonneg_left hgap_k (hβ_pos (k + M)).le
                  have h2 : R (k + M) * e (k + M) ≤ (C_R + 1) * e (k + M) :=
                    mul_le_mul_of_nonneg_right (by linarith [hR_le (k + M)]) (he_nn (k + M))
                  have hmul : (C_R + 1) * (e (k + M) / β (k + M)) ≤ ε / 2 := by
                    calc (C_R + 1) * (e (k + M) / β (k + M))
                        ≤ (C_R + 1) * (ε / (2 * (C_R + 1))) :=
                          mul_le_mul_of_nonneg_left hrat_k (by positivity)
                      _ = ε / 2 := by
                          have hne : C_R + 1 ≠ 0 := by linarith
                          field_simp [hne]
                  have hmul2 := mul_le_mul_of_nonneg_right hmul (hβ_pos (k + M)).le
                  have hsimp2 : (C_R + 1) * (e (k + M) / β (k + M)) * β (k + M) =
                      (C_R + 1) * e (k + M) := by
                    rw [mul_assoc, div_mul_cancel₀ _ (hβ_pos (k + M)).ne']
                  linarith
                have hE_k : h (k + 1 + M) - h (k + M) ≤ -(ε / (2 * α)) * β (k + M) := by
                  have hD_div : D (k + M) / α ≤ -(ε / (2 * α)) * β (k + M) := by
                    have hd := div_le_div_of_nonneg_right hD_k hα.le
                    have heq : -(ε / 2) * β (k + M) / α = -(ε / (2 * α)) * β (k + M) := by ring
                    linarith
                  have hsq : 0 ≤ (1 / 2 : ℝ) * ‖w (k + M + 1) - w (k + M)‖ ^ 2 := by positivity
                  rw [show k + 1 + M = k + M + 1 by omega]
                  linarith [hmain (k + M), hE_eq (k + M)]
                linarith
            _ = h (0 + M) - h (K + M) := Finset.sum_range_sub' (fun k ↦ h (k + M)) K
            _ = h M - h (K + M) := by rw [zero_add]
        rw [← Finset.mul_sum] at htele
        have hpos : 0 < 2 * α / ε := by positivity
        have hsum_le : (ε / (2 * α)) * ∑ k ∈ Finset.range K, β (k + M) ≤ h M := by
          linarith [outerAnchorDistSq_nonneg A F G w (K + M)]
        have hmul := mul_le_mul_of_nonneg_left hsum_le hpos.le
        have hcancel : (2 * α / ε) * ((ε / (2 * α)) * ∑ k ∈ Finset.range K, β (k + M)) =
            ∑ k ∈ Finset.range K, β (k + M) := by
          field_simp [hα.ne', hε.ne']
        linarith
      exact hβ_not_sum hβ_sum
    let φ : ℕ → ℕ := Nat.rec
      (Nat.find (hno_neg_limsup 1 zero_lt_one T₀))
      fun k prev ↦ Nat.find (hno_neg_limsup (1 / ((k : ℝ) + 2)) (by positivity)
        (max T₀ (prev + 1)))
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
      lt_of_lt_of_le (Nat.lt_succ_self (φ k))
        ((le_max_right T₀ (φ k + 1)).trans
          (Nat.find_spec (hno_neg_limsup (1 / ((k : ℝ) + 2)) (by positivity)
            (max T₀ (φ k + 1)))).1)
    have hφ_T₀ : ∀ k, T₀ ≤ φ k := fun k ↦ by
      cases k with
      | zero => exact (Nat.find_spec (hno_neg_limsup 1 zero_lt_one T₀)).1
      | succ k =>
        exact (le_max_left T₀ (φ k + 1)).trans
          (Nat.find_spec (hno_neg_limsup (1 / ((k : ℝ) + 2)) (by positivity)
            (max T₀ (φ k + 1)))).1
    have hφ_gap_zero : Tendsto (fun k ↦ outerGap A F G w (φ k)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg)
        tendsto_const_nhds ?_ ?_
      · intro k
        dsimp only
        cases k with
        | zero =>
          have hs := (Nat.find_spec (hno_neg_limsup 1 zero_lt_one T₀)).2.le
          norm_num at hs ⊢
          exact hs
        | succ k =>
          have hs : -(1 / ((k : ℝ) + 2)) ≤ outerGap A F G w (φ (k + 1)) :=
            (Nat.find_spec (hno_neg_limsup (1 / ((k : ℝ) + 2)) (by positivity)
              (max T₀ (φ k + 1)))).2.le
          push_cast
          have hinv : ((k : ℝ) + 1 + 1)⁻¹ = 1 / ((k : ℝ) + 2) := by ring
          rw [hinv]
          exact hs
      · exact fun k ↦ hgap_nonpos (φ k) (hφ_T₀ k)
    have hφ_gap : ∀ ε > 0, ∀ᶠ k in atTop, -ε ≤ outerGap A F G w (φ k) := fun ε hε ↦ by
      obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hφ_gap_zero ε hε
      refine eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
      have hd := (hK k hk).le
      rw [Real.dist_eq, sub_zero] at hd
      exact (abs_le.mp hd).1
    obtain ⟨χ, hχ_mono, hχ_lim⟩ := hsubseq φ hφ_mono.tendsto_atTop
      (hdiff_all.comp hφ_mono.tendsto_atTop) hφ_gap
    have hL_eq : L_h = 0 :=
      tendsto_nhds_unique (hL_h.comp (hφ_mono.tendsto_atTop.comp hχ_mono.tendsto_atTop)) hχ_lim
    rwa [hL_eq] at hL_h
  · push Not at hcase1
    by_cases hcase2 : ∀ N : ℕ, ∃ t : ℕ, N ≤ t ∧ 0 < E t
    · let φ : ℕ → ℕ := Nat.rec (Nat.find (hcase2 0)) fun _ prev ↦ Nat.find (hcase2 (prev + 1))
      have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
        (Nat.find_spec (hcase2 (φ k + 1))).1
      have hφ_pos : ∀ k, 0 < E (φ k) := fun k ↦ by
        cases k with
        | zero => exact (Nat.find_spec (hcase2 0)).2
        | succ k => exact (Nat.find_spec (hcase2 (φ k + 1))).2
      have hdiff_phi : Tendsto (fun k ↦ ‖w (φ k + 1) - w (φ k)‖) atTop (𝓝 0) := by
        have hsq_lim : Tendsto (fun k ↦ ‖w (φ k + 1) - w (φ k)‖ ^ 2) atTop (𝓝 0) := by
          have hlim2 : Tendsto (fun k ↦ 2 * ((β (φ k) * C_G + C_R * e (φ k)) / α))
              atTop (𝓝 0) := by
            simpa using (hE_upper.comp hφ_mono.tendsto_atTop).const_mul 2
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim2
            (fun _ ↦ sq_nonneg _) fun k ↦ ?_
          have hp : 0 < E (φ k) := hφ_pos k
          have heq : E (φ k) = -(1 / 2 : ℝ) * ‖w (φ k + 1) - w (φ k)‖ ^ 2 + D (φ k) / α :=
            hE_eq (φ k)
          have hD_le : D (φ k) ≤ β (φ k) * C_G + C_R * e (φ k) := by
            dsimp only [D]
            have h1 : β (φ k) * outerGap A F G w (φ k) ≤ β (φ k) * C_G :=
              mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hG_le (φ k))) (hβ_pos (φ k)).le
            have h2 : R (φ k) * e (φ k) ≤ C_R * e (φ k) :=
              mul_le_mul_of_nonneg_right (hR_le (φ k)) (he_nn (φ k))
            linarith
          have hD_div : D (φ k) / α ≤ (β (φ k) * C_G + C_R * e (φ k)) / α :=
            div_le_div_of_nonneg_right hD_le hα.le
          linarith
        simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
          (Real.continuous_sqrt.tendsto 0).comp hsq_lim
      have hgap_phi : ∀ ε > 0, ∀ᶠ k in atTop, -ε ≤ outerGap A F G w (φ k) := fun ε hε ↦ by
        have hlim : Tendsto (fun k ↦ -(C_R * (e (φ k) / β (φ k)))) atTop (𝓝 0) := by
          simpa using ((he_ratio.comp hφ_mono.tendsto_atTop).const_mul C_R).neg
        obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hlim ε hε
        refine eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
        have hD_pos : 0 < D (φ k) := by
          have hp := hφ_pos k
          have heq := hE_eq (φ k)
          have hsq : 0 ≤ (1 / 2 : ℝ) * ‖w (φ k + 1) - w (φ k)‖ ^ 2 := by positivity
          have hdiv_pos : 0 < D (φ k) / α := by linarith
          exact (div_pos_iff.mp hdiv_pos).resolve_right (fun h2 ↦ not_lt_of_ge hα.le h2.2) |>.1
        have hd := (hK k hk).le
        rw [Real.dist_eq, sub_zero] at hd
        exact (abs_le.mp hd).1.trans (hD_gap (φ k) hD_pos).le
      have hφ_zero : Tendsto (fun k ↦ h (φ k)) atTop (𝓝 0) := by
        refine tendsto_zero_of_forall_subseq_exists_subseq
          (fun k ↦ outerAnchorDistSq_nonneg A F G w (φ k)) fun η hη_mono ↦ ?_
        refine hsubseq (fun k ↦ φ (η k)) (hφ_mono.tendsto_atTop.comp hη_mono.tendsto_atTop)
          (hdiff_phi.comp hη_mono.tendsto_atTop) fun ε hε ↦ ?_
        obtain ⟨K, hK⟩ := eventually_atTop.mp (hgap_phi ε hε)
        exact eventually_atTop.mpr ⟨K, fun k hk ↦ hK (η k) (hk.trans (hη_mono.id_le k))⟩
      have hbetween : ∀ k d : ℕ, φ k + d ≤ φ (k + 1) →
          h (φ k + d) ≤ h (φ k) + max (E (φ k)) 0 := fun k d hd ↦ by
        induction d with
        | zero =>
          rw [add_zero]
          linarith [le_max_right (E (φ k)) 0]
        | succ m ih =>
          have hm_le : φ k + m ≤ φ (k + 1) := (Nat.le_succ _).trans hd
          rcases eq_or_lt_of_le (Nat.zero_le m) with hm0 | hm_pos
          · rw [← hm0, zero_add]
            linarith [hmain (φ k), le_max_left (E (φ k)) 0]
          · have hlt_next : φ k + m < φ (k + 1) := lt_of_lt_of_le (Nat.lt_succ_self _) hd
            have hge_succ : φ k + 1 ≤ φ k + m := by omega
            have hnot_E : ¬ (φ k + 1 ≤ φ k + m ∧ 0 < E (φ k + m)) :=
              Nat.find_min (hcase2 (φ k + 1)) hlt_next
            have hEm_le : E (φ k + m) ≤ 0 := by
              by_contra! hgt
              exact hnot_E ⟨hge_succ, hgt⟩
            have hstep : h (φ k + (m + 1)) ≤ h (φ k + m) := by
              rw [← add_assoc]
              linarith [hmain (φ k + m)]
            exact hstep.trans (ih hm_le)
      have hcover : ∀ t : ℕ, φ 0 ≤ t → ∃ k : ℕ, φ k ≤ t ∧ t ≤ φ (k + 1) := fun t ht ↦ by
        induction t with
        | zero =>
          have h0 : φ 0 = 0 := Nat.le_zero.mp ht
          exact ⟨0, by rw [h0], Nat.zero_le _⟩
        | succ t ih =>
          rcases eq_or_lt_of_le ht with heq | hlt
          · have hlt_phi : φ 0 < φ 1 := hφ_mono.lt_iff_lt.mpr Nat.zero_lt_one
            have heq_t : t + 1 = φ 0 := heq.symm
            rw [heq_t]
            exact ⟨0, le_rfl, hlt_phi.le⟩
          · obtain ⟨k, hkt1, hkt2⟩ := ih (Nat.lt_succ_iff.mp hlt)
            rcases eq_or_lt_of_le hkt2 with heq2 | hlt2
            · refine ⟨k + 1, ?_, ?_⟩
              · rw [← heq2]; exact Nat.le_succ t
              · rw [heq2]; exact Nat.succ_le_of_lt (hφ_mono (Nat.lt_succ_self (k + 1)))
            · exact ⟨k, hkt1.trans (Nat.le_succ t), hlt2⟩
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hE_max_lim : Tendsto (fun k ↦ max (E (φ k)) 0) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (hE_upper.comp hφ_mono.tendsto_atTop) (fun _ ↦ le_max_right _ _) fun k ↦ ?_
        have hgap_nn : 0 ≤ max (outerGap A F G w (φ k)) 0 := le_max_right _ _
        have hG_pos : 0 ≤ C_G := (abs_nonneg _).trans (hG_le 0)
        exact max_le (hE_le (φ k))
          (div_nonneg (add_nonneg (mul_nonneg (hβ_pos (φ k)).le hG_pos)
            (mul_nonneg hC_R_nn (he_nn (φ k)))) hα.le)
      obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hφ_zero (ε / 2) (by positivity)
      obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp hE_max_lim (ε / 2) (by positivity)
      let K : ℕ := max K₁ K₂
      refine ⟨φ K, fun t ht ↦ ?_⟩
      obtain ⟨k, hkt1, hkt2⟩ := hcover t ((hφ_mono.monotone (Nat.zero_le K)).trans ht)
      by_cases hk_eq : k + 1 = K
      · have ht_eq : t = φ K := le_antisymm (hk_eq ▸ hkt2) ht
        rw [ht_eq, Real.dist_eq, sub_zero,
          abs_of_nonneg (outerAnchorDistSq_nonneg A F G w (φ K))]
        have h1 := hK₁ K (le_max_left K₁ K₂)
        rw [Real.dist_eq, sub_zero,
          abs_of_nonneg (outerAnchorDistSq_nonneg A F G w (φ K))] at h1
        linarith
      · have hKk : K ≤ k := by
          by_contra! hkK
          have hlt1 : k + 1 < K := lt_of_le_of_ne hkK hk_eq
          exact absurd ht (not_le_of_gt (lt_of_le_of_lt hkt2 (hφ_mono hlt1)))
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkt1
        have hbound_t : h (φ k + d) ≤ h (φ k) + max (E (φ k)) 0 := hbetween k d hkt2
        have h1 := hK₁ k ((le_max_left K₁ K₂).trans hKk)
        have h2 := hK₂ k ((le_max_right K₁ K₂).trans hKk)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (outerAnchorDistSq_nonneg A F G w (φ k))] at h1
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_right _ _)] at h2
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (outerAnchorDistSq_nonneg A F G w (φ k + d))]
        exact lt_of_le_of_lt hbound_t (add_lt_add h1 h2 |>.trans_eq (add_halves ε))
    · push Not at hcase2
      obtain ⟨T₂, hT₂⟩ := hcase2
      obtain ⟨⟨L_h, hL_h⟩, -⟩ := tendsto_and_sub_sq_tendsto_zero_of_antitone_tail
        (outerAnchorDistSq_nonneg A F G w) (d := fun _ ↦ 0)
        fun t ht ↦ by simpa using (hmain t).trans (hT₂ t ht)
      have hE_tail_zero : Tendsto E atTop (𝓝 0) := by
        have hdiff_h : Tendsto (fun t ↦ h (t + 1) - h t) atTop (𝓝 0) := by
          simpa using ((tendsto_add_atTop_iff_nat 1).mpr hL_h).sub hL_h
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hdiff_h tendsto_const_nhds
          (Eventually.of_forall hmain) (eventually_atTop.mpr ⟨T₂, hT₂⟩)
      have hdiff_all : Tendsto (fun t ↦ ‖w (t + 1) - w t‖) atTop (𝓝 0) := by
        have hsq_lim : Tendsto (fun t ↦ ‖w (t + 1) - w t‖ ^ 2) atTop (𝓝 0) := by
          have hlim2 :
              Tendsto (fun t ↦ 2 * ((β t / α) * outerGap A F G w t + (e t * R t) / α - E t))
                atTop (𝓝 0) := by
            have hterm1 : Tendsto (fun t ↦ (β t / α) * outerGap A F G w t) atTop (𝓝 0) := by
              refine squeeze_zero_norm (a := fun t ↦ (β t / α) * C_G) (fun t ↦ ?_) ?_
              · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (hβ_pos t).le hα.le)]
                exact mul_le_mul_of_nonneg_left (hG_le t) (div_nonneg (hβ_pos t).le hα.le)
              · simpa using (hβ_zero.div_const α).mul_const C_G
            have hterm2 : Tendsto (fun t ↦ (e t * R t) / α) atTop (𝓝 0) := by
              refine squeeze_zero_norm (a := fun t ↦ (e t * C_R) / α) (fun t ↦ ?_) ?_
              · rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (he_nn t),
                  abs_of_nonneg (hR_nn t), abs_of_nonneg hα.le]
                exact div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hR_le t) (he_nn t)) hα.le
              · simpa using ((he_zero.mul_const C_R).div_const α)
            simpa using ((hterm1.add hterm2).sub hE_tail_zero).const_mul 2
          refine hlim2.congr fun t ↦ ?_
          dsimp only [E]
          ring
        simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
          (Real.continuous_sqrt.tendsto 0).comp hsq_lim
      let φ : ℕ → ℕ := Nat.rec (Nat.find (hcase1 0)) fun _ prev ↦ Nat.find (hcase1 (prev + 1))
      have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
        (Nat.find_spec (hcase1 (φ k + 1))).1
      have hφ_D : ∀ k, 0 < D (φ k) := fun k ↦ by
        cases k with
        | zero => exact (Nat.find_spec (hcase1 0)).2
        | succ k => exact (Nat.find_spec (hcase1 (φ k + 1))).2
      have hgap_phi : ∀ ε > 0, ∀ᶠ k in atTop, -ε ≤ outerGap A F G w (φ k) := fun ε hε ↦ by
        have hlim : Tendsto (fun k ↦ -(C_R * (e (φ k) / β (φ k)))) atTop (𝓝 0) := by
          simpa using ((he_ratio.comp hφ_mono.tendsto_atTop).const_mul C_R).neg
        obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hlim ε hε
        refine eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
        have hd := (hK k hk).le
        rw [Real.dist_eq, sub_zero] at hd
        exact (abs_le.mp hd).1.trans (hD_gap (φ k) (hφ_D k)).le
      obtain ⟨χ, hχ_mono, hχ_lim⟩ := hsubseq φ hφ_mono.tendsto_atTop
        (hdiff_all.comp hφ_mono.tendsto_atTop) hgap_phi
      have hL_eq : L_h = 0 :=
        tendsto_nhds_unique (hL_h.comp (hφ_mono.tendsto_atTop.comp hχ_mono.tendsto_atTop)) hχ_lim
      rwa [hL_eq] at hL_h

/-- **Outer-loop distance convergence in finite dimensions (`Theorem 2`, part 1)**: in a
finite-dimensional real Hilbert space, under Standing Assumption 1 with paramonotone upper-level
operator $\mathbb{G}$ and slow-control conditions $\beta_t > 0$, $\beta_t \to 0$,
$\sum_{t=0}^\infty \beta_t = \infty$, and $\mathtt{e}_t / \beta_t \to 0$, the squared distance
$h_t = \frac{1}{2} \mathrm{dist}(w^t, \mathcal{S}_1)^2$ converges to $0$. -/
theorem tendsto_outerAnchorDistSq_zero_of_finiteDimensional [CompleteSpace H]
    [FiniteDimensional ℝ H] {A : H → Set H} (hA : IsMaximalMonotone A)
    (hA_dom : IsBounded (effectiveDomain A)) {F G : H → H} {L_F L_G : ℝ≥0}
    (hF_mono : IsMonotoneOperator F) (hF_lip : LipschitzWith L_F F)
    (hG_mono : IsMonotoneOperator G) (hG_lip : LipschitzWith L_G G)
    (hG_para : IsParamonotone (ofFun G)) (hS0_ne : (lowerSolSet A F).Nonempty)
    {α : ℝ} (hα : 0 < α) {β e : ℕ → ℝ} {w : ℕ → H}
    (hβ_pos : ∀ t, 0 < β t) (hβ_zero : Tendsto β atTop (𝓝 0))
    (hβ_not_sum : ¬ Summable β)
    (he_ratio : Tendsto (fun t ↦ e t / β t) atTop (𝓝 0))
    (he_bound : ∀ t, ‖w (t + 1) - auxSol A F G α (β t) (w t)‖ ≤ e t) :
    Tendsto (outerAnchorDistSq A F G w) atTop (𝓝 0) := by
  obtain ⟨he_zero, ⟨C_w, hC_w⟩, -⟩ :=
    outer_boundedness_package hA hA_dom hF_mono hF_lip hG_mono hG_lip hS0_ne
      hα hβ_pos hβ_zero he_ratio he_bound
  refine tendsto_outerAnchorDistSq_zero hA hA_dom hF_mono hF_lip hG_mono hG_lip hS0_ne
    hα hβ_pos hβ_zero hβ_not_sum he_ratio he_bound fun φ hφ_tend hdiff hgap ↦ ?_
  have hw_bdd : IsBounded (Set.range fun k ↦ w (φ k)) :=
    (Metric.isBounded_iff_subset_closedBall (0 : H)).2
      ⟨max 0 C_w, by
        rintro _ ⟨k, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (hC_w (φ k)).trans (le_max_right 0 C_w)⟩
  obtain ⟨w_lim, χ, hχ_mono, hχ_weak⟩ := exists_subseq_tendsto_toWeakSpace_of_isBounded hw_bdd
  refine ⟨χ, hχ_mono, ?_⟩
  let ψ : ℕ → ℕ := fun k ↦ φ (χ k)
  have hψ_tend : Tendsto ψ atTop atTop := hφ_tend.comp hχ_mono.tendsto_atTop
  have hψ_diff : Tendsto (fun k ↦ ‖w (ψ k + 1) - w (ψ k)‖) atTop (𝓝 0) :=
    hdiff.comp hχ_mono.tendsto_atTop
  have hw_lim_S0 : w_lim ∈ lowerSolSet A F :=
    mem_lowerSolSet_of_tendsto_toWeakSpace hA hF_mono hF_lip hG_mono hG_lip hα
      hβ_pos hβ_zero he_zero he_bound hψ_tend hχ_weak hψ_diff
  have hψ_strong : Tendsto (fun k ↦ w (ψ k)) atTop (𝓝 w_lim) :=
    tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hχ_weak
  have hψ1_strong : Tendsto (fun k ↦ w (ψ k + 1)) atTop (𝓝 w_lim) := by
    have hdiff_vec : Tendsto (fun k ↦ w (ψ k + 1) - w (ψ k)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hψ_diff
    simpa using hψ_strong.add hdiff_vec
  set S₁ := upperSolSet A F G
  have hS1_ne : S₁.Nonempty := nonempty_upperSolSet hA hA_dom hF_mono hF_lip hG_mono hG_lip hS0_ne
  have hS1_closed : IsClosed S₁ := isClosed_upperSolSet hA hF_mono hF_lip hG_mono hG_lip hS0_ne
  have hS1_conv : Convex ℝ S₁ := convex_upperSolSet hA hF_mono hF_lip hG_mono hG_lip hS0_ne
  have hunp : ∀ x : H, x ∈ Metric.unpSet S₁ := fun x ↦ by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hS1_ne hS1_closed hS1_conv]
    trivial
  have hP : IsMetricProj S₁ (Metric.nearestPointProj S₁) := fun x ↦
    VariationalAnalysis.mem_nearestPts_iff_dist_eq_infDist.2
      ⟨Metric.nearestPointProj_mem_of_mem_unpSet (hunp x),
        Metric.dist_nearestPointProj_of_mem_unpSet (hunp x)⟩
  have hP_cont : Continuous (Metric.nearestPointProj S₁) :=
    (hP.lipschitzWith_one_of_convex hS1_conv).continuous
  have hgap_lim : Tendsto (fun k ↦ outerGap A F G w (ψ k)) atTop
      (𝓝 ⟪G w_lim, Metric.nearestPointProj S₁ w_lim - w_lim⟫_ℝ) :=
    (hG_lip.continuous.continuousAt.tendsto.comp hψ1_strong).inner
      ((hP_cont.continuousAt.tendsto.comp hψ_strong).sub hψ1_strong)
  have hinner_nn : 0 ≤ ⟪G w_lim, Metric.nearestPointProj S₁ w_lim - w_lim⟫_ℝ := by
    by_contra! hlt
    have hK_chi : ∀ᶠ k in atTop,
        -(-(⟪G w_lim, Metric.nearestPointProj S₁ w_lim - w_lim⟫_ℝ) / 2) ≤
          outerGap A F G w (ψ k) := by
      obtain ⟨K, hK⟩ := eventually_atTop.mp
        (hgap (-(⟪G w_lim, Metric.nearestPointProj S₁ w_lim - w_lim⟫_ℝ) / 2) (by linarith))
      exact eventually_atTop.mpr ⟨K, fun k hk ↦ hK (χ k) (hk.trans (hχ_mono.id_le k))⟩
    have hge := ge_of_tendsto hgap_lim hK_chi
    linarith
  have hw_lim_S1 : w_lim ∈ S₁ := by
    change w_lim ∈ upperSolSet A F G
    rw [upperSolSet_def]
    exact mem_zeroSet_add_convexNormalCone_of_isParamonotone hG_para
      (Metric.nearestPointProj_mem_of_mem_unpSet (hunp w_lim)) hw_lim_S0 hinner_nn
  have hinf_zero : Tendsto (fun k ↦ Metric.infDist (w (ψ k)) S₁) atTop (𝓝 0) := by
    have hcont := (Metric.continuous_infDist_pt S₁).continuousAt.tendsto.comp hψ_strong
    rwa [(hS1_closed.mem_iff_infDist_zero hS1_ne).mp hw_lim_S1] at hcont
  have hh_lim : Tendsto (fun k ↦ (1 / 2 : ℝ) * Metric.infDist (w (ψ k)) S₁ ^ 2) atTop
      (𝓝 ((1 / 2 : ℝ) * 0 ^ 2)) :=
    tendsto_const_nhds.mul (hinf_zero.pow 2)
  simpa [outerAnchorDistSq, halfInfDistSq_def, ψ] using hh_lim

/-- **Outer-loop boundedness and limit-point optimality in finite dimensions (`Theorem 2`,
part 2)**: under the assumptions of `tendsto_outerAnchorDistSq_zero_of_finiteDimensional`, the
sequence $(w^t)_{t \in \mathbb{N}}$ is bounded, $h_t \to 0$, and every weak (equivalently strong)
limit point of $(w^t)_{t \in \mathbb{N}}$ belongs to $\mathcal{S}_1$. -/
theorem tendsto_of_approx_auxSol_of_finiteDimensional [CompleteSpace H]
    [FiniteDimensional ℝ H] {A : H → Set H} (hA : IsMaximalMonotone A)
    (hA_dom : IsBounded (effectiveDomain A)) {F G : H → H} {L_F L_G : ℝ≥0}
    (hF_mono : IsMonotoneOperator F) (hF_lip : LipschitzWith L_F F)
    (hG_mono : IsMonotoneOperator G) (hG_lip : LipschitzWith L_G G)
    (hG_para : IsParamonotone (ofFun G)) (hS0_ne : (lowerSolSet A F).Nonempty)
    {α : ℝ} (hα : 0 < α) {β e : ℕ → ℝ} {w : ℕ → H}
    (hβ_pos : ∀ t, 0 < β t) (hβ_zero : Tendsto β atTop (𝓝 0))
    (hβ_not_sum : ¬ Summable β)
    (he_ratio : Tendsto (fun t ↦ e t / β t) atTop (𝓝 0))
    (he_bound : ∀ t, ‖w (t + 1) - auxSol A F G α (β t) (w t)‖ ≤ e t) :
    IsBounded (Set.range w) ∧
      Tendsto (outerAnchorDistSq A F G w) atTop (𝓝 0) ∧
      ∀ (w_lim : H) (φ : ℕ → ℕ), StrictMono φ →
        Tendsto (fun k ↦ toWeakSpace ℝ H (w (φ k))) atTop (𝓝 (toWeakSpace ℝ H w_lim)) →
        w_lim ∈ upperSolSet A F G := by
  obtain ⟨_, ⟨C_w, hC_w⟩, -⟩ :=
    outer_boundedness_package hA hA_dom hF_mono hF_lip hG_mono hG_lip hS0_ne
      hα hβ_pos hβ_zero he_ratio he_bound
  have hw_bdd : IsBounded (Set.range w) :=
    (Metric.isBounded_iff_subset_closedBall (0 : H)).2
      ⟨max 0 C_w, by
        rintro _ ⟨t, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (hC_w t).trans (le_max_right 0 C_w)⟩
  have hh_zero : Tendsto (outerAnchorDistSq A F G w) atTop (𝓝 0) :=
    tendsto_outerAnchorDistSq_zero_of_finiteDimensional hA hA_dom hF_mono hF_lip hG_mono hG_lip
      hG_para hS0_ne hα hβ_pos hβ_zero hβ_not_sum he_ratio he_bound
  refine ⟨hw_bdd, hh_zero, fun w_lim φ hφ_mono hφ_weak ↦ ?_⟩
  have hφ_strong : Tendsto (fun k ↦ w (φ k)) atTop (𝓝 w_lim) :=
    tendsto_of_tendsto_toWeakSpace_of_finiteDimensional hφ_weak
  have hS1_ne : (upperSolSet A F G).Nonempty :=
    nonempty_upperSolSet hA hA_dom hF_mono hF_lip hG_mono hG_lip hS0_ne
  have hS1_closed : IsClosed (upperSolSet A F G) :=
    isClosed_upperSolSet hA hF_mono hF_lip hG_mono hG_lip hS0_ne
  have hinf_sub : Tendsto (fun k ↦ Metric.infDist (w (φ k)) (upperSolSet A F G)) atTop (𝓝 0) := by
    have hh_sub : Tendsto (fun k ↦ 2 * outerAnchorDistSq A F G w (φ k)) atTop (𝓝 0) := by
      simpa using (hh_zero.comp hφ_mono.tendsto_atTop).const_mul 2
    have hsq : Tendsto (fun k ↦ Metric.infDist (w (φ k)) (upperSolSet A F G) ^ 2) atTop (𝓝 0) := by
      refine hh_sub.congr fun k ↦ ?_
      dsimp only [outerAnchorDistSq]
      rw [halfInfDistSq_def]
      ring
    simpa only [Function.comp_def, Real.sqrt_sq Metric.infDist_nonneg, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq
  have hinf_lim : Tendsto (fun k ↦ Metric.infDist (w (φ k)) (upperSolSet A F G)) atTop
      (𝓝 (Metric.infDist w_lim (upperSolSet A F G))) :=
    (Metric.continuous_infDist_pt (upperSolSet A F G)).continuousAt.tendsto.comp hφ_strong
  exact (hS1_closed.mem_iff_infDist_zero hS1_ne).mpr (tendsto_nhds_unique hinf_lim hinf_sub)

/-- **Outer-loop convergence of `ikmOuterW` in finite dimensions (`Theorem 2`)**: specialization
of `tendsto_of_approx_auxSol_of_finiteDimensional` to the double-loop `IKM` iterate sequence
`ikmOuterW` under finite inner-loop termination and bounded relative perturbations. -/
theorem tendsto_ikmOuterW_of_finiteDimensional [CompleteSpace H] [FiniteDimensional ℝ H]
    {A : H → Set H} (hA : IsMaximalMonotone A) (hA_dom : IsBounded (effectiveDomain A))
    {F G : H → H} {L_F L_G : ℝ≥0} (hF_mono : IsMonotoneOperator F)
    (hF_lip : LipschitzWith L_F F) (hG_mono : IsMonotoneOperator G)
    (hG_lip : LipschitzWith L_G G) (hG_para : IsParamonotone (ofFun G))
    (hS0_ne : (lowerSolSet A F).Nonempty) {α : ℝ} (hα : 0 < α)
    {β ε γ_out : ℕ → ℝ} {τ θ : ℕ → ℕ → ℝ} {δ : ℕ → ℕ → H} (w₀ : H)
    (hβ_pos : ∀ t, 0 < β t) (hβ_zero : Tendsto β atTop (𝓝 0))
    (hβ_not_sum : ¬ Summable β) (hγ_pos : ∀ t, 0 < γ_out t)
    {θ_low θ_high D : ℝ} (hθ_low_pos : 0 < θ_low)
    (hθ_low : ∀ t k, θ_low ≤ θ t k) (hθ_high : ∀ t k, θ t k ≤ θ_high)
    (hδ_le : ∀ t k, ‖δ t k‖ ≤ D * ε t)
    (hstop : ∀ t : ℕ, ∃ k : ℕ, 1 ≤ k ∧
      ‖ikmV A F G α (β t) (ikmOuterW A F G α β ε (fun s _ ↦ γ_out s) τ θ δ w₀ t)
          (fun _ ↦ γ_out t) (τ t) (θ t) (δ t)
          (ikmOuterW A F G α β ε (fun s _ ↦ γ_out s) τ θ δ w₀ t)
          (ikmOuterW A F G α β ε (fun s _ ↦ γ_out s) τ θ δ w₀ t) (k + 1) -
        ikmZ A F G α (β t) (ikmOuterW A F G α β ε (fun s _ ↦ γ_out s) τ θ δ w₀ t)
          (fun _ ↦ γ_out t) (τ t) (θ t) (δ t)
          (ikmOuterW A F G α β ε (fun s _ ↦ γ_out s) τ θ δ w₀ t)
          (ikmOuterW A F G α β ε (fun s _ ↦ γ_out s) τ θ δ w₀ t) k‖ ≤ ε t)
    (heps_ratio : Tendsto (fun t ↦
      ((1 + ((1 + θ_high * D) * (1 + γ_out t * tikhonovLip L_F L_G α (β t))) /
        (α * θ_low * γ_out t)) * ε t) / β t) atTop (𝓝 0)) :
    let w := ikmOuterW A F G α β ε (fun s _ ↦ γ_out s) τ θ δ w₀
    IsBounded (Set.range w) ∧
      Tendsto (outerAnchorDistSq A F G w) atTop (𝓝 0) ∧
      ∀ (w_lim : H) (φ : ℕ → ℕ), StrictMono φ →
        Tendsto (fun k ↦ toWeakSpace ℝ H (w (φ k))) atTop (𝓝 (toWeakSpace ℝ H w_lim)) →
        w_lim ∈ upperSolSet A F G :=
  tendsto_of_approx_auxSol_of_finiteDimensional hA hA_dom hF_mono hF_lip hG_mono hG_lip
    hG_para hS0_ne hα hβ_pos hβ_zero hβ_not_sum heps_ratio fun t ↦
      norm_ikmOuterW_succ_sub_auxSol_le hA hF_mono hF_lip hG_mono hG_lip hα w₀ t
        (hβ_pos t).le (hγ_pos t) hθ_low_pos (hθ_low t) (hθ_high t) (hδ_le t) (hstop t)

/-- **Existence and uniqueness of the hierarchical solution under strong monotonicity**: in any
real Hilbert space, if $\mathbb{G}$ is $\mu$-strongly monotone ($\mu > 0$), then the upper-level
solution set $\mathcal{S}_1 = \mathrm{zer}(\mathbb{G} + \mathrm{N}_{\mathcal{S}_0})$ is a
singleton $\{u^*\}$. -/
theorem existsUnique_mem_upperSolSet_of_isStronglyMonotone [CompleteSpace H] {A : H → Set H}
    (hA : IsMaximalMonotone A) (hA_dom : IsBounded (effectiveDomain A))
    {F G : H → H} {L_F L_G : ℝ≥0} (hF_mono : IsMonotoneOperator F)
    (hF_lip : LipschitzWith L_F F) {μ : ℝ} (hμ : 0 < μ)
    (hG_strong : IsStronglyMonotoneOperator μ G) (hG_lip : LipschitzWith L_G G)
    (hS0_ne : (lowerSolSet A F).Nonempty) :
    ∃! u_star : H, u_star ∈ upperSolSet A F G := by
  have hG_mono : IsMonotoneOperator G := hG_strong.isMonotoneOperator hμ.le
  obtain ⟨u_star, hu_star⟩ := nonempty_upperSolSet hA hA_dom hF_mono hF_lip hG_mono hG_lip hS0_ne
  refine ⟨u_star, hu_star, fun u hu ↦ ?_⟩
  dsimp only at hu
  rw [mem_upperSolSet_iff] at hu hu_star
  have h1 : 0 ≤ ⟪G u_star, u - u_star⟫_ℝ := hu_star.2 u hu.1
  have h2 : 0 ≤ ⟪G u, u_star - u⟫_ℝ := hu.2 u_star hu_star.1
  have hs := hG_strong u u_star
  have hexp : ⟪G u - G u_star, u - u_star⟫_ℝ =
      -(⟪G u_star, u - u_star⟫_ℝ + ⟪G u, u_star - u⟫_ℝ) := by
    rw [show u_star - u = -(u - u_star) by abel, inner_neg_right, inner_sub_left]
    ring
  rw [hexp] at hs
  have hsq : μ * ‖u - u_star‖ ^ 2 ≤ 0 := by linarith
  have hnorm_le : ‖u - u_star‖ ^ 2 ≤ 0 := by
    by_contra! hgt
    have hpos := mul_pos hμ hgt
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm_le (sq_nonneg _))))

/-- **Strong convergence of outer iterates in infinite-dimensional Hilbert spaces**: in any real
Hilbert space, under Standing Assumption 1 with $\mu$-strongly monotone upper-level operator
$\mathbb{G}$ ($\mu > 0$) and slow control $\beta_t > 0$, $\beta_t \to 0$,
$\sum_{t=0}^\infty \beta_t = \infty$, and $\mathtt{e}_t / \beta_t \to 0$, the entire outer
sequence $(w^t)_{t \in \mathbb{N}}$ converges strongly to the unique solution
$u^* \in \mathcal{S}_1$. -/
theorem tendsto_of_approx_auxSol_of_isStronglyMonotone [CompleteSpace H] {A : H → Set H}
    (hA : IsMaximalMonotone A) (hA_dom : IsBounded (effectiveDomain A))
    {F G : H → H} {L_F L_G : ℝ≥0} (hF_mono : IsMonotoneOperator F)
    (hF_lip : LipschitzWith L_F F) {μ : ℝ} (hμ : 0 < μ)
    (hG_strong : IsStronglyMonotoneOperator μ G) (hG_lip : LipschitzWith L_G G)
    (hS0_ne : (lowerSolSet A F).Nonempty)
    {α : ℝ} (hα : 0 < α) {β e : ℕ → ℝ} {w : ℕ → H}
    (hβ_pos : ∀ t, 0 < β t) (hβ_zero : Tendsto β atTop (𝓝 0))
    (hβ_not_sum : ¬ Summable β)
    (he_ratio : Tendsto (fun t ↦ e t / β t) atTop (𝓝 0))
    (he_bound : ∀ t, ‖w (t + 1) - auxSol A F G α (β t) (w t)‖ ≤ e t) :
    ∃ u_star : H,
      (∀ u ∈ upperSolSet A F G, u = u_star) ∧
      u_star ∈ upperSolSet A F G ∧
      Tendsto w atTop (𝓝 u_star) := by
  have hG_mono : IsMonotoneOperator G := hG_strong.isMonotoneOperator hμ.le
  obtain ⟨u_star, hu_star_mem, hu_star_uniq⟩ := existsUnique_mem_upperSolSet_of_isStronglyMonotone
    hA hA_dom hF_mono hF_lip hμ hG_strong hG_lip hS0_ne
  obtain ⟨he_zero, ⟨C_w, hC_w⟩, -⟩ :=
    outer_boundedness_package hA hA_dom hF_mono hF_lip hG_mono hG_lip hS0_ne
      hα hβ_pos hβ_zero he_ratio he_bound
  have hS1_eq : upperSolSet A F G = {u_star} := by
    ext u
    exact ⟨fun hu ↦ hu_star_uniq u hu, fun hu ↦ hu ▸ hu_star_mem⟩
  have hproj_eq : ∀ t, Metric.nearestPointProj (upperSolSet A F G) (w t) = u_star := fun t ↦ by
    have hunp : w t ∈ Metric.unpSet (upperSolSet A F G) := by
      rw [Metric.unpSet_eq_univ_of_isClosed_convex ⟨u_star, hu_star_mem⟩
        (isClosed_upperSolSet hA hF_mono hF_lip hG_mono hG_lip hS0_ne)
        (convex_upperSolSet hA hF_mono hF_lip hG_mono hG_lip hS0_ne)]
      trivial
    exact hu_star_uniq _ (Metric.nearestPointProj_mem_of_mem_unpSet hunp)
  have hh_eq : ∀ t, outerAnchorDistSq A F G w t = (1 / 2 : ℝ) * ‖w t - u_star‖ ^ 2 := fun t ↦ by
    dsimp only [outerAnchorDistSq]
    rw [halfInfDistSq_def, hS1_eq, Metric.infDist_singleton, dist_eq_norm]
  have hh_zero : Tendsto (outerAnchorDistSq A F G w) atTop (𝓝 0) := by
    refine tendsto_outerAnchorDistSq_zero hA hA_dom hF_mono hF_lip hG_mono hG_lip hS0_ne
      hα hβ_pos hβ_zero hβ_not_sum he_ratio he_bound fun φ hφ_tend hdiff hgap ↦ ?_
    have hw_bdd : IsBounded (Set.range fun k ↦ w (φ k)) :=
      (Metric.isBounded_iff_subset_closedBall (0 : H)).2
        ⟨max 0 C_w, by
          rintro _ ⟨k, rfl⟩
          rw [Metric.mem_closedBall, dist_zero_right]
          exact (hC_w (φ k)).trans (le_max_right 0 C_w)⟩
    obtain ⟨w_lim, χ, hχ_mono, hχ_weak⟩ := exists_subseq_tendsto_toWeakSpace_of_isBounded hw_bdd
    refine ⟨χ, hχ_mono, ?_⟩
    let ψ : ℕ → ℕ := fun k ↦ φ (χ k)
    have hψ_tend : Tendsto ψ atTop atTop := hφ_tend.comp hχ_mono.tendsto_atTop
    have hψ_diff : Tendsto (fun k ↦ ‖w (ψ k + 1) - w (ψ k)‖) atTop (𝓝 0) :=
      hdiff.comp hχ_mono.tendsto_atTop
    have hw_lim_S0 : w_lim ∈ lowerSolSet A F :=
      mem_lowerSolSet_of_tendsto_toWeakSpace hA hF_mono hF_lip hG_mono hG_lip hα
        hβ_pos hβ_zero he_zero he_bound hψ_tend hχ_weak hψ_diff
    have hw1_weak :
        Tendsto (fun k ↦ toWeakSpace ℝ H (w (ψ k + 1))) atTop (𝓝 (toWeakSpace ℝ H w_lim)) := by
      have hdiff_vec : Tendsto (fun k ↦ w (ψ k + 1) - w (ψ k)) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr hψ_diff
      have hdiff_weak :
          Tendsto (fun k ↦ toWeakSpace ℝ H (w (ψ k + 1) - w (ψ k))) atTop
            (𝓝 (toWeakSpace ℝ H 0)) :=
        ((toWeakSpaceCLM ℝ H).continuous.tendsto 0).comp hdiff_vec
      have hsum := hχ_weak.add hdiff_weak
      rw [← map_add, add_zero] at hsum
      exact hsum.congr fun k ↦ by rw [← map_add, add_sub_cancel]
    have hinner_nonpos : ⟪G u_star, u_star - w_lim⟫_ℝ ≤ 0 := by
      have hvi := (mem_upperSolSet_iff.mp hu_star_mem).2 w_lim hw_lim_S0
      rw [show w_lim - u_star = -(u_star - w_lim) by abel, inner_neg_right, neg_nonneg] at hvi
      exact hvi
    have hinner_tend :
        Tendsto (fun k ↦ ⟪G u_star, u_star - w (ψ k + 1)⟫_ℝ) atTop
          (𝓝 ⟪G u_star, u_star - w_lim⟫_ℝ) := by
      have h1 := (tendsto_const_nhds (x := ⟪G u_star, u_star⟫_ℝ)).sub
        (tendsto_inner_of_tendsto_toWeakSpace hw1_weak (G u_star))
      rw [← inner_sub_right] at h1
      exact h1.congr fun k ↦ (inner_sub_right (G u_star) u_star (w (ψ k + 1))).symm
    have hw1_sq_zero : Tendsto (fun k ↦ ‖w (ψ k + 1) - u_star‖ ^ 2) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hδ : 0 < (μ * (ε / 2)) / 2 := by positivity
      obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hinner_tend ((μ * (ε / 2)) / 2) hδ
      obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (hgap ((μ * (ε / 2)) / 2) hδ)
      refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
      have hk1 : K₁ ≤ k := (le_max_left K₁ K₂).trans hk
      have hk2 : K₂ ≤ χ k := (le_max_right K₁ K₂).trans (hk.trans (hχ_mono.id_le k))
      have hd1 := (hK₁ k hk1).le
      rw [Real.dist_eq] at hd1
      have hterm1 : ⟪G u_star, u_star - w (ψ k + 1)⟫_ℝ ≤ (μ * (ε / 2)) / 2 := by
        linarith [(abs_le.mp hd1).2]
      have hterm2 : -((μ * (ε / 2)) / 2) ≤ outerGap A F G w (ψ k) := hK₂ (χ k) hk2
      have hgap_eq : outerGap A F G w (ψ k) = ⟪G (w (ψ k + 1)), u_star - w (ψ k + 1)⟫_ℝ := by
        dsimp only [outerGap, ψ]
        rw [hproj_eq (φ (χ k))]
      have hstrong : μ * ‖w (ψ k + 1) - u_star‖ ^ 2 ≤
          ⟪G u_star, u_star - w (ψ k + 1)⟫_ℝ - outerGap A F G w (ψ k) := by
        have hs := hG_strong (w (ψ k + 1)) u_star
        rw [show w (ψ k + 1) - u_star = -(u_star - w (ψ k + 1)) by abel,
          norm_neg, norm_sub_rev, inner_neg_right, inner_sub_left] at hs
        rw [hgap_eq]
        linarith
      have hsq_le : ‖w (ψ k + 1) - u_star‖ ^ 2 ≤ ε / 2 := by nlinarith
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
      linarith
    have hw1_zero : Tendsto (fun k ↦ ‖w (ψ k + 1) - u_star‖) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hw1_sq_zero
    have hw0_zero : Tendsto (fun k ↦ ‖w (ψ k) - u_star‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (by simpa using hw1_zero.add hψ_diff)
      calc ‖w (ψ k) - u_star‖
          = ‖(w (ψ k + 1) - u_star) - (w (ψ k + 1) - w (ψ k))‖ := by abel_nf
        _ ≤ ‖w (ψ k + 1) - u_star‖ + ‖w (ψ k + 1) - w (ψ k)‖ := norm_sub_le _ _
    have hh_sub : Tendsto (fun k ↦ outerAnchorDistSq A F G w (ψ k)) atTop (𝓝 0) := by
      simpa [hh_eq] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (hw0_zero.pow 2)
    exact hh_sub
  have hw_norm_zero : Tendsto (fun t ↦ ‖w t - u_star‖) atTop (𝓝 0) := by
    have hsq : Tendsto (fun t ↦ ‖w t - u_star‖ ^ 2) atTop (𝓝 0) := by
      simpa [hh_eq] using hh_zero.const_mul 2
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq
  exact ⟨u_star, hu_star_uniq, hu_star_mem, tendsto_iff_norm_sub_tendsto_zero.mpr hw_norm_zero⟩

/-- **Strong convergence of `ikmOuterW` in infinite-dimensional Hilbert spaces**: specialization
of `tendsto_of_approx_auxSol_of_isStronglyMonotone` to the double-loop `IKM` iterate sequence
`ikmOuterW` under finite inner-loop termination and bounded relative perturbations. -/
theorem tendsto_ikmOuterW_of_isStronglyMonotone [CompleteSpace H] {A : H → Set H}
    (hA : IsMaximalMonotone A) (hA_dom : IsBounded (effectiveDomain A))
    {F G : H → H} {L_F L_G : ℝ≥0} (hF_mono : IsMonotoneOperator F)
    (hF_lip : LipschitzWith L_F F) {μ : ℝ} (hμ : 0 < μ)
    (hG_strong : IsStronglyMonotoneOperator μ G) (hG_lip : LipschitzWith L_G G)
    (hS0_ne : (lowerSolSet A F).Nonempty) {α : ℝ} (hα : 0 < α)
    {β ε γ_out : ℕ → ℝ} {τ θ : ℕ → ℕ → ℝ} {δ : ℕ → ℕ → H} (w₀ : H)
    (hβ_pos : ∀ t, 0 < β t) (hβ_zero : Tendsto β atTop (𝓝 0))
    (hβ_not_sum : ¬ Summable β) (hγ_pos : ∀ t, 0 < γ_out t)
    {θ_low θ_high D : ℝ} (hθ_low_pos : 0 < θ_low)
    (hθ_low : ∀ t k, θ_low ≤ θ t k) (hθ_high : ∀ t k, θ t k ≤ θ_high)
    (hδ_le : ∀ t k, ‖δ t k‖ ≤ D * ε t)
    (hstop : ∀ t : ℕ, ∃ k : ℕ, 1 ≤ k ∧
      ‖ikmV A F G α (β t) (ikmOuterW A F G α β ε (fun s _ ↦ γ_out s) τ θ δ w₀ t)
          (fun _ ↦ γ_out t) (τ t) (θ t) (δ t)
          (ikmOuterW A F G α β ε (fun s _ ↦ γ_out s) τ θ δ w₀ t)
          (ikmOuterW A F G α β ε (fun s _ ↦ γ_out s) τ θ δ w₀ t) (k + 1) -
        ikmZ A F G α (β t) (ikmOuterW A F G α β ε (fun s _ ↦ γ_out s) τ θ δ w₀ t)
          (fun _ ↦ γ_out t) (τ t) (θ t) (δ t)
          (ikmOuterW A F G α β ε (fun s _ ↦ γ_out s) τ θ δ w₀ t)
          (ikmOuterW A F G α β ε (fun s _ ↦ γ_out s) τ θ δ w₀ t) k‖ ≤ ε t)
    (heps_ratio : Tendsto (fun t ↦
      ((1 + ((1 + θ_high * D) * (1 + γ_out t * tikhonovLip L_F L_G α (β t))) /
        (α * θ_low * γ_out t)) * ε t) / β t) atTop (𝓝 0)) :
    ∃ u_star : H,
      (∀ u ∈ upperSolSet A F G, u = u_star) ∧
      u_star ∈ upperSolSet A F G ∧
      Tendsto (ikmOuterW A F G α β ε (fun s _ ↦ γ_out s) τ θ δ w₀) atTop (𝓝 u_star) :=
  tendsto_of_approx_auxSol_of_isStronglyMonotone hA hA_dom hF_mono hF_lip hμ hG_strong hG_lip
    hS0_ne hα hβ_pos hβ_zero hβ_not_sum heps_ratio fun t ↦
      norm_ikmOuterW_succ_sub_auxSol_le hA hF_mono hF_lip
        (hG_strong.isMonotoneOperator hμ.le) hG_lip hα w₀ t (hβ_pos t).le
        (hγ_pos t) hθ_low_pos (hθ_low t) (hθ_high t) (hδ_le t) (hstop t)

end OuterLoopConvergence

end Papers.arxiv_2508_20872
