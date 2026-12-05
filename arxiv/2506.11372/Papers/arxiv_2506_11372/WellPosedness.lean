module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Long Li, Liang Ding,
   "$\ell_{1}^{2}-\eta\ell_{2}^{2}$ regularization for sparse recovery", arXiv:2506.11372,
   https://arxiv.org/abs/2506.11372. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Papers.arxiv_2506_11372.Defs

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.LiminfLimsup
import Papers.arxiv_2506_11372.RegularizerProperties
import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Well-Posedness and Sparsity of Regularized Solutions

Formalization of the well-posedness and sparsity theory for the nonconvex
$\ell_1^2 - \eta \ell_2^2$ Tikhonov regularization problem on $\ell_2(\mathbb{N}, \mathbb{R})$
from Long Li and Liang Ding, "$\ell_{1}^{2}-\eta\ell_{2}^{2}$ regularization for sparse
recovery" (`arXiv:2506.11372`), proved under standard Lean axioms.

## Main declarations

* Weak sequential compactness and weak lower semi-continuity of the fidelity term:
  `exists_weakly_convergent_subseq`, `tendsto_map_toWeakSpace`, `norm_map_sub_le_liminf`,
  `ofReal_fidelity_le_liminf`.
* Existence of regularized minimizers and $\mathcal{R}_\eta$-minimum solutions:
  `exists_tikhonovMinimizer`, `exists_isRegMinimumSolution`.
* Stability of Tikhonov minimizers under perturbations of data and parameters:
  `stability_tikhonovMinimizer`, `stability_tikhonovMinimizer_unique`.
* Convergence as noise level and regularization parameters vanish:
  `convergence_tikhonovMinimizer`, `convergence_tikhonovMinimizer_unique`.
* Sparsity of every quadratic-fidelity minimizer ($q = 2$):
  `isSparse_of_isTikhonovMinimizer`.

## Source correspondence

Compiled source `l12-l22.tex` (`arXiv:2506.11372`):
* Theorem `\label{the3.1}` (Existence): `exists_tikhonovMinimizer` (together with
  `exists_isRegMinimumSolution` for $\mathcal{R}_\eta$-minimum solutions).
* Theorem `\label{the3.2}` (Stability): `stability_tikhonovMinimizer`,
  `stability_tikhonovMinimizer_unique`.
* Theorem `\label{the3.3}` (Convergence, repaired hypotheses: existence of an $\ell_1$-solution
  to $Ax = y$ and $\delta_n^q / \alpha_n \to 0$): `convergence_tikhonovMinimizer`,
  `convergence_tikhonovMinimizer_unique`.
* Proposition 3.5 (`\label{pro2.13}`, Sparsity for $q = 2$): `isSparse_of_isTikhonovMinimizer`.
-/

public section

noncomputable section

open Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2506_11372

/-! ### Private auxiliary lemmas -/

/-- Superadditivity of `liminf` on `ℕ → ℝ≥0∞`. -/
private theorem liminf_add_ge_ennreal (a b : ℕ → ℝ≥0∞) :
    liminf a atTop + liminf b atTop ≤ liminf (fun n ↦ a n + b n) atTop := by
  by_cases ha : liminf a atTop = 0
  · rw [ha, zero_add]
    exact liminf_le_liminf (Filter.Eventually.of_forall fun n ↦ le_add_self)
  by_cases hb : liminf b atTop = 0
  · rw [hb, add_zero]
    exact liminf_le_liminf (Filter.Eventually.of_forall fun n ↦ le_self_add)
  by_cases ha_top : liminf a atTop = ⊤
  · have htop : liminf (fun n ↦ a n + b n) atTop = ⊤ :=
      top_unique (ha_top ▸ liminf_le_liminf (Filter.Eventually.of_forall fun n ↦ le_self_add))
    rw [htop]; exact le_top
  by_cases hb_top : liminf b atTop = ⊤
  · have htop : liminf (fun n ↦ a n + b n) atTop = ⊤ :=
      top_unique (hb_top ▸ liminf_le_liminf (Filter.Eventually.of_forall fun n ↦ le_add_self))
    rw [htop]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  set δ : ℝ≥0∞ := (ε : ℝ≥0∞) / 2
  have hδ_pos : δ ≠ 0 := by
    refine ENNReal.div_ne_zero.mpr ⟨(ENNReal.coe_pos.mpr hε).ne', ENNReal.ofNat_ne_top⟩
  have hlt_a : liminf a atTop - δ < liminf a atTop := ENNReal.sub_lt_self ha_top ha hδ_pos
  have hlt_b : liminf b atTop - δ < liminf b atTop := ENNReal.sub_lt_self hb_top hb hδ_pos
  have hev_a : ∀ᶠ n in atTop, liminf a atTop - δ < a n := eventually_lt_of_lt_liminf hlt_a
  have hev_b : ∀ᶠ n in atTop, liminf b atTop - δ < b n := eventually_lt_of_lt_liminf hlt_b
  have hle : (liminf a atTop - δ) + (liminf b atTop - δ) ≤
      liminf (fun n ↦ a n + b n) atTop := by
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [hev_a, hev_b] with n hna hnb
    exact add_le_add hna.le hnb.le
  calc liminf a atTop + liminf b atTop
      ≤ (liminf a atTop - δ + δ) + (liminf b atTop - δ + δ) :=
        add_le_add le_tsub_add le_tsub_add
    _ = ((liminf a atTop - δ) + (liminf b atTop - δ)) + (δ + δ) := by ac_rfl
    _ ≤ liminf (fun n ↦ a n + b n) atTop + (ε : ℝ≥0∞) := by
        rw [ENNReal.add_halves]
        exact add_le_add hle le_rfl

/-- An eventually bounded-above real sequence is globally bounded above. -/
private theorem exists_forall_le_of_eventually_le {u : ℕ → ℝ} {C : ℝ}
    (h : ∀ᶠ n in atTop, u n ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, u n ≤ B := by
  rw [eventually_atTop] at h
  obtain ⟨N, hN⟩ := h
  refine ⟨max C 0 + ∑ i ∈ Finset.range N, |u i|,
    add_nonneg (le_max_right C 0) (Finset.sum_nonneg fun i _ ↦ abs_nonneg (u i)), fun n ↦ ?_⟩
  by_cases hn : N ≤ n
  · exact (hN n hn).trans ((le_max_left C 0).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ abs_nonneg (u i))))
  · push Not at hn
    have hmem : n ∈ Finset.range N := Finset.mem_range.mpr hn
    have hle : |u n| ≤ ∑ i ∈ Finset.range N, |u i| :=
      Finset.single_le_sum (fun i _ ↦ abs_nonneg (u i)) hmem
    exact (le_abs_self (u n)).trans (hle.trans (le_add_of_nonneg_left (le_max_right C 0)))

/-- A convergent real sequence is globally bounded above by a nonnegative constant. -/
private theorem exists_forall_le_of_tendsto {u : ℕ → ℝ} {a : ℝ} (hu : Tendsto u atTop (𝓝 a)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, u n ≤ B :=
  exists_forall_le_of_eventually_le (hu.eventually (ge_mem_nhds (lt_add_one a)))

/-- Strong convergence implies weak convergence in any real seminormed space. -/
private theorem tendsto_toWeakSpace_of_tendsto {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {u : ℕ → E} {u₀ : E} (hu : Tendsto u atTop (𝓝 u₀)) :
    Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E u₀)) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro f
  exact (f.continuous.tendsto u₀).comp hu

/-- Difference of weakly convergent sequences converges weakly to the difference of limits. -/
private theorem tendsto_sub_toWeakSpace {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {u v : ℕ → E} {u₀ v₀ : E}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E u₀)))
    (hv : Tendsto (fun n ↦ toWeakSpace ℝ E (v n)) atTop (𝓝 (toWeakSpace ℝ E v₀))) :
    Tendsto (fun n ↦ toWeakSpace ℝ E (u n - v n)) atTop (𝓝 (toWeakSpace ℝ E (u₀ - v₀))) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hu hv ⊢
  intro f
  simpa only [map_sub] using (hu f).sub (hv f)

/-- Uniqueness of weak limits in any real inner product space. -/
private theorem eq_of_tendsto_toWeakSpace_unique {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {u : ℕ → H} {u₁ u₂ : H}
    (h1 : Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H u₁)))
    (h2 : Tendsto (fun n ↦ toWeakSpace ℝ H (u n)) atTop (𝓝 (toWeakSpace ℝ H u₂))) :
    u₁ = u₂ := by
  have heq := tendsto_nhds_unique
    ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp h1) (innerSL ℝ (u₁ - u₂)))
    ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp h2) (innerSL ℝ (u₁ - u₂)))
  simp only [innerSL_apply_apply] at heq
  have hzero : ⟪u₁ - u₂, u₁ - u₂⟫ = 0 := by
    rw [inner_sub_right, heq, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

/-- If a sequence in a metric space does not converge to `a`, there exist `ε > 0` and a
strictly increasing subsequence staying at distance at least `ε` from `a`. -/
private theorem exists_strictMono_of_not_tendsto {X : Type*} [MetricSpace X]
    {u : ℕ → X} {a : X} (h : ¬ Tendsto u atTop (𝓝 a)) :
    ∃ ε > 0, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ k, ε ≤ dist (u (ψ k)) a := by
  rw [Metric.tendsto_atTop] at h
  push Not at h
  obtain ⟨ε, hε, hfreq⟩ := h
  let step : ℕ → ℕ := fun m ↦ (hfreq m).choose
  have hstep_ge : ∀ m, m ≤ step m := fun m ↦ (hfreq m).choose_spec.1
  have hstep_dist : ∀ m, ε ≤ dist (u (step m)) a := fun m ↦ (hfreq m).choose_spec.2
  let ψ : ℕ → ℕ := Nat.rec (step 0) (fun _ prev ↦ step (prev + 1))
  have hψ_mono : StrictMono ψ :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (hstep_ge (ψ k + 1))
  have hψ_dist : ∀ k, ε ≤ dist (u (ψ k)) a := fun k ↦ by
    cases k with
    | zero => exact hstep_dist 0
    | succ k => exact hstep_dist (ψ k + 1)
  exact ⟨ε, hε, ψ, hψ_mono, hψ_dist⟩

/-- Coordinates of any vector in $\ell_2(\mathbb{N}, \mathbb{R})$ tend to zero in magnitude. -/
private theorem tendsto_abs_apply_zero (w : lp (fun _ : ℕ ↦ ℝ) 2) :
    Tendsto (fun i : ℕ ↦ |w i|) atTop (𝓝 0) := by
  have hsq : Tendsto (fun i : ℕ ↦ (w i) ^ 2) atTop (𝓝 0) :=
    (summable_sq w).tendsto_atTop_zero
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hsqrt

/-- Real-valued expression for `tikhonovObj` when $\|x\|_{\ell_1} < \infty$. -/
private theorem toReal_tikhonovObj {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) (y : Y) {q α β : ℝ}
    (hq : 0 < q) (hβ : 0 ≤ β) (hβα : β ≤ α) {x : lp (fun _ : ℕ ↦ ℝ) 2} (hx : l1Norm x ≠ ⊤) :
    (tikhonovObj A y q α β x).toReal =
      1 / q * ‖A x - y‖ ^ q + (regAlphaBeta α β x).toReal := by
  have hreg_fin : regAlphaBeta α β x ≠ ⊤ := by
    by_cases hα : 0 < α
    · exact (regAlphaBeta_ne_top_iff hα β x).mpr hx
    · have hα0 : α = 0 := le_antisymm (not_lt.mp hα) (hβ.trans hβα)
      have hβ0 : β = 0 := le_antisymm (hα0 ▸ hβα) hβ
      rw [hα0, hβ0, regAlphaBeta_def]
      simp
  rw [tikhonovObj_def, ENNReal.toReal_add ENNReal.ofReal_ne_top hreg_fin,
    ENNReal.toReal_ofReal (by positivity)]

/-! ### Weak sequential compactness and weak lower semi-continuity of the fidelity term -/

/-- Every norm-bounded sequence in $\ell_2(\mathbb{N}, \mathbb{R})$ admits a weakly convergent
subsequence. -/
theorem exists_weakly_convergent_subseq {x : ℕ → lp (fun _ : ℕ ↦ ℝ) 2}
    (hbdd : ∃ B : ℝ, ∀ n, ‖x n‖ ≤ B) :
    ∃ (xBar : lp (fun _ : ℕ ↦ ℝ) 2) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (x (φ k))) atTop
        (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) xBar)) := by
  obtain ⟨B, hB⟩ := hbdd
  have hfact : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hcomp : IsCompact
      (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) '' Metric.closedBall 0 B) :=
    TauCeti.isCompact_toWeakSpace_closedBall
      (lp.surjective_inclusionInDoubleDual (𝕜 := ℝ) (ι := ℕ) (p := 2)
        (by norm_num : (1 : ℝ≥0∞) < 2) (by norm_num)) 0 B
  have hseq : IsSeqCompact
      (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) '' Metric.closedBall 0 B) :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact hcomp
  obtain ⟨y, hy, φ, hφ, hlim⟩ := hseq fun n ↦
    ⟨x n, mem_closedBall_zero_iff.mpr (hB n), rfl⟩
  rcases hy with ⟨xBar, -, rfl⟩
  exact ⟨xBar, φ, hφ, hlim⟩

/-- Every continuous linear operator between real seminormed spaces is sequentially
weak-to-weak continuous. -/
theorem tendsto_map_toWeakSpace {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] F) {u : ℕ → E} {u₀ : E}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E u₀))) :
    Tendsto (fun n ↦ toWeakSpace ℝ F (A (u n))) atTop (𝓝 (toWeakSpace ℝ F (A u₀))) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hu ⊢
  intro f
  simpa only [ContinuousLinearMap.comp_apply] using hu (f.comp A)

/-- Weak lower semi-continuity of the residual norm $\|A x_n - y_n\|_Y$ when
$x_n \rightharpoonup \bar{x}$ weakly in $\ell_2$ and $y_n \to \bar{y}$ strongly in $Y$. -/
theorem norm_map_sub_le_liminf {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y)
    {x : ℕ → lp (fun _ : ℕ ↦ ℝ) 2} {xBar : lp (fun _ : ℕ ↦ ℝ) 2}
    {y : ℕ → Y} {yBar : Y}
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (x n)) atTop
      (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) xBar)))
    (hy : Tendsto y atTop (𝓝 yBar)) :
    ‖A xBar - yBar‖ ≤ liminf (fun n ↦ ‖A (x n) - y n‖) atTop :=
  norm_le_liminf_of_tendsto_toWeakSpace
    (tendsto_sub_toWeakSpace (tendsto_map_toWeakSpace A hx) (tendsto_toWeakSpace_of_tendsto hy))

/-- Real-valued weak lower semi-continuity of the data-fidelity term
$\frac{1}{q} \|A x_n - y_n\|_Y^q$ for $q > 0$. -/
private theorem fidelity_le_liminf {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) {q : ℝ} (hq : 0 < q)
    {x : ℕ → lp (fun _ : ℕ ↦ ℝ) 2} {xBar : lp (fun _ : ℕ ↦ ℝ) 2}
    {y : ℕ → Y} {yBar : Y}
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (x n)) atTop
      (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) xBar)))
    (hy : Tendsto y atTop (𝓝 yBar)) :
    1 / q * ‖A xBar - yBar‖ ^ q ≤ liminf (fun n ↦ 1 / q * ‖A (x n) - y n‖ ^ q) atTop := by
  have hw : Tendsto (fun n ↦ toWeakSpace ℝ Y (A (x n) - y n)) atTop
      (𝓝 (toWeakSpace ℝ Y (A xBar - yBar))) :=
    tendsto_sub_toWeakSpace (tendsto_map_toWeakSpace A hx) (tendsto_toWeakSpace_of_tendsto hy)
  obtain ⟨B, -, hB⟩ := exists_norm_le_of_tendsto_toWeakSpace hw
  have hbdd_le : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ‖A (x n) - y n‖) :=
    ⟨B, eventually_map.mpr (Filter.Eventually.of_forall hB)⟩
  have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ ‖A (x n) - y n‖) :=
    ⟨0, eventually_map.mpr (Filter.Eventually.of_forall fun n ↦ norm_nonneg _)⟩
  let g : ℝ → ℝ := fun r ↦ 1 / q * (max r 0) ^ q
  have hg_mono : Monotone g := fun a b hab ↦
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (le_max_right a 0) (max_le_max_right 0 hab) hq.le)
      (by positivity)
  have hg_cont : Continuous g :=
    continuous_const.mul
      ((Real.continuous_rpow_const hq.le).comp (continuous_id.max continuous_const))
  have hg_eq : ∀ r : ℝ, 0 ≤ r → g r = 1 / q * r ^ q := fun r hr ↦ by
    simp only [g, max_eq_left hr]
  calc 1 / q * ‖A xBar - yBar‖ ^ q
      = g ‖A xBar - yBar‖ := (hg_eq _ (norm_nonneg _)).symm
    _ ≤ g (liminf (fun n ↦ ‖A (x n) - y n‖) atTop) :=
        hg_mono (norm_map_sub_le_liminf A hx hy)
    _ = liminf (fun n ↦ g ‖A (x n) - y n‖) atTop :=
        hg_mono.map_liminf_of_continuousAt (fun n ↦ ‖A (x n) - y n‖) hg_cont.continuousAt
          hbdd_le.isCoboundedUnder_ge hbdd_ge
    _ = liminf (fun n ↦ 1 / q * ‖A (x n) - y n‖ ^ q) atTop := by
        simp_rw [hg_eq _ (norm_nonneg _)]

/-- Extended-nonnegative weak lower semi-continuity of the data-fidelity term
$\frac{1}{q} \|A x_n - y_n\|_Y^q$ for $q > 0$. -/
theorem ofReal_fidelity_le_liminf {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) {q : ℝ} (hq : 0 < q)
    {x : ℕ → lp (fun _ : ℕ ↦ ℝ) 2} {xBar : lp (fun _ : ℕ ↦ ℝ) 2}
    {y : ℕ → Y} {yBar : Y}
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (x n)) atTop
      (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) xBar)))
    (hy : Tendsto y atTop (𝓝 yBar)) :
    ENNReal.ofReal (1 / q * ‖A xBar - yBar‖ ^ q) ≤
      liminf (fun n ↦ ENNReal.ofReal (1 / q * ‖A (x n) - y n‖ ^ q)) atTop := by
  have hw : Tendsto (fun n ↦ toWeakSpace ℝ Y (A (x n) - y n)) atTop
      (𝓝 (toWeakSpace ℝ Y (A xBar - yBar))) :=
    tendsto_sub_toWeakSpace (tendsto_map_toWeakSpace A hx) (tendsto_toWeakSpace_of_tendsto hy)
  obtain ⟨B, hB0, hB⟩ := exists_norm_le_of_tendsto_toWeakSpace hw
  have hbdd_le : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ 1 / q * ‖A (x n) - y n‖ ^ q) :=
    ⟨1 / q * B ^ q, eventually_map.mpr (Filter.Eventually.of_forall fun n ↦
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (hB n) hq.le) (by positivity))⟩
  have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ 1 / q * ‖A (x n) - y n‖ ^ q) :=
    ⟨0, eventually_map.mpr (Filter.Eventually.of_forall fun n ↦ by positivity)⟩
  have hmono : Monotone ENNReal.ofReal := fun _ _ h ↦ ENNReal.ofReal_le_ofReal h
  calc ENNReal.ofReal (1 / q * ‖A xBar - yBar‖ ^ q)
      ≤ ENNReal.ofReal (liminf (fun n ↦ 1 / q * ‖A (x n) - y n‖ ^ q) atTop) :=
        ENNReal.ofReal_le_ofReal (fidelity_le_liminf A hq hx hy)
    _ = liminf (fun n ↦ ENNReal.ofReal (1 / q * ‖A (x n) - y n‖ ^ q)) atTop :=
        hmono.map_liminf_of_continuousAt (fun n ↦ 1 / q * ‖A (x n) - y n‖ ^ q)
          ENNReal.continuous_ofReal.continuousAt hbdd_le.isCoboundedUnder_ge hbdd_ge

/-! ### Existence of Tikhonov minimizers and $\mathcal{R}_\eta$-minimum solutions -/

/-- Existence of a global minimizer of $\mathcal{J}_{\alpha,\beta}^\delta$ on
$\ell_2(\mathbb{N}, \mathbb{R})$ for all $q > 0$, $\alpha > \beta \ge 0$, and $y^\delta \in Y$. -/
theorem exists_tikhonovMinimizer {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) {q α β : ℝ}
    (hq : 0 < q) (hβ : 0 ≤ β) (hβα : β < α) (yδ : Y) :
    ∃ xBar : lp (fun _ : ℕ ↦ ℝ) 2, IsTikhonovMinimizer A yδ q α β xBar := by
  have hα : 0 < α := lt_of_le_of_lt hβ hβα
  set m : ℝ≥0∞ := ⨅ x : lp (fun _ : ℕ ↦ ℝ) 2, tikhonovObj A yδ q α β x
  have hm_le_zero : m ≤ ENNReal.ofReal (1 / q * ‖yδ‖ ^ q) := by
    calc m ≤ tikhonovObj A yδ q α β 0 := iInf_le _ 0
      _ = ENNReal.ofReal (1 / q * ‖yδ‖ ^ q) := tikhonovObj_zero A yδ q α β
  have hm_ne_top : m ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hm_le_zero
  have hex : ∀ n : ℕ, ∃ x : lp (fun _ : ℕ ↦ ℝ) 2,
      tikhonovObj A yδ q α β x < m + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n ↦ by
    have hpos : ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    exact iInf_lt_iff.mp (ENNReal.lt_add_right hm_ne_top hpos)
  choose x hx using hex
  have hx_tendsto : Tendsto (fun n ↦ tikhonovObj A yδ q α β (x n)) atTop (𝓝 m) := by
    have hinv : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have hreal : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hreal
    have hupper : Tendsto (fun n : ℕ ↦ m + ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 m) := by
      simpa only [add_zero] using tendsto_const_nhds.add hinv
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun n ↦ iInf_le _ (x n)) (fun n ↦ (hx n).le)
  let M : ℝ := 1 / q * ‖yδ‖ ^ q + 1
  have hM0 : 0 ≤ M := by positivity
  have hη0 : 0 ≤ β / α := div_nonneg hβ hα.le
  have hη1 : β / α < 1 := (div_lt_one hα).mpr hβα
  have hbdd : ∃ B : ℝ, ∀ n, ‖x n‖ ≤ B := by
    refine ⟨Real.sqrt ((M / α) / (1 - β / α)), fun n ↦ ?_⟩
    have hreg_le : regAlphaBeta α β (x n) ≤ ENNReal.ofReal M := by
      have h1 : ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ ENNReal.ofReal 1 :=
        ENNReal.ofReal_le_ofReal (div_le_one_of_le₀ (by linarith) (by positivity))
      calc regAlphaBeta α β (x n)
          ≤ tikhonovObj A yδ q α β (x n) := by rw [tikhonovObj_def]; exact le_add_self
        _ ≤ m + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := (hx n).le
        _ ≤ ENNReal.ofReal (1 / q * ‖yδ‖ ^ q) + ENNReal.ofReal 1 := add_le_add hm_le_zero h1
        _ = ENNReal.ofReal M := (ENNReal.ofReal_add (by positivity) zero_le_one).symm
    have heta_le : regEta (β / α) (x n) ≤ ENNReal.ofReal (M / α) := by
      rw [regAlphaBeta_eq_mul_regEta hα β (x n)] at hreg_le
      have hα_pos : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα).ne'
      calc regEta (β / α) (x n)
          = (ENNReal.ofReal α)⁻¹ * (ENNReal.ofReal α * regEta (β / α) (x n)) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hα_pos ENNReal.ofReal_ne_top, one_mul]
        _ ≤ (ENNReal.ofReal α)⁻¹ * ENNReal.ofReal M := by gcongr
        _ = ENNReal.ofReal (M / α) := by
            rw [mul_comm, ← div_eq_mul_inv, ENNReal.ofReal_div_of_pos hα]
    have hsq := norm_sq_le_of_regEta_le hη0 hη1 (div_nonneg hM0 hα.le) heta_le
    exact Real.le_sqrt_of_sq_le hsq
  obtain ⟨xBar, φ, hφ, hφ_weak⟩ := exists_weakly_convergent_subseq hbdd
  refine ⟨xBar, ?_⟩
  rw [isTikhonovMinimizer_iff]
  intro z
  have hlsc_fid := ofReal_fidelity_le_liminf A hq hφ_weak (tendsto_const_nhds (x := yδ))
  have hlsc_reg := regAlphaBeta_weak_lsc hα hβ hβα.le hφ_weak
  have hsub_lim : Tendsto (fun k ↦ tikhonovObj A yδ q α β (x (φ k))) atTop (𝓝 m) :=
    hx_tendsto.comp hφ.tendsto_atTop
  calc tikhonovObj A yδ q α β xBar
      = ENNReal.ofReal (1 / q * ‖A xBar - yδ‖ ^ q) + regAlphaBeta α β xBar :=
        tikhonovObj_def A yδ q α β xBar
    _ ≤ liminf (fun k ↦ ENNReal.ofReal (1 / q * ‖A (x (φ k)) - yδ‖ ^ q)) atTop +
          liminf (fun k ↦ regAlphaBeta α β (x (φ k))) atTop := add_le_add hlsc_fid hlsc_reg
    _ ≤ liminf (fun k ↦ tikhonovObj A yδ q α β (x (φ k))) atTop := by
        simpa only [← tikhonovObj_def] using liminf_add_ge_ennreal
          (fun k ↦ ENNReal.ofReal (1 / q * ‖A (x (φ k)) - yδ‖ ^ q))
          (fun k ↦ regAlphaBeta α β (x (φ k)))
    _ = m := hsub_lim.liminf_eq
    _ ≤ tikhonovObj A yδ q α β z := iInf_le _ z

/-- Existence of an $\mathcal{R}_\eta$-minimum solution $x^\dagger \in \ell_2$ to $Ax = y$
with $\|x^\dagger\|_{\ell_1} < \infty$ whenever $0 \le \eta < 1$ and $Ax = y$ admits at least
one $\ell_1$-solution. -/
theorem exists_isRegMinimumSolution {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1) {y : Y}
    (hsol : ∃ x₀ : lp (fun _ : ℕ ↦ ℝ) 2, A x₀ = y ∧ l1Norm x₀ ≠ ⊤) :
    ∃ xDag : lp (fun _ : ℕ ↦ ℝ) 2, IsRegMinimumSolution A y η xDag ∧ l1Norm xDag ≠ ⊤ := by
  obtain ⟨x₀, hx₀A, hx₀l1⟩ := hsol
  set m : ℝ≥0∞ := ⨅ x : {x : lp (fun _ : ℕ ↦ ℝ) 2 // A x = y}, regEta η x.1
  have hm_le : m ≤ regEta η x₀ := iInf_le (fun x : {x // A x = y} ↦ regEta η x.1) ⟨x₀, hx₀A⟩
  have hx₀_reg : regEta η x₀ ≠ ⊤ := (regEta_ne_top_iff η x₀).mpr hx₀l1
  have hm_ne_top : m ≠ ⊤ := ne_top_of_le_ne_top hx₀_reg hm_le
  have hex : ∀ n : ℕ, ∃ x : {x : lp (fun _ : ℕ ↦ ℝ) 2 // A x = y},
      regEta η x.1 < m + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n ↦ by
    have hpos : ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    exact iInf_lt_iff.mp (ENNReal.lt_add_right hm_ne_top hpos)
  choose x hx using hex
  have hx_tendsto : Tendsto (fun n ↦ regEta η (x n).1) atTop (𝓝 m) := by
    have hinv : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have hreal : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hreal
    have hupper : Tendsto (fun n : ℕ ↦ m + ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 m) := by
      simpa only [add_zero] using tendsto_const_nhds.add hinv
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun n ↦ iInf_le (fun z : {z // A z = y} ↦ regEta η z.1) (x n)) (fun n ↦ (hx n).le)
  let M : ℝ := (regEta η x₀).toReal + 1
  have hM0 : 0 ≤ M := by positivity
  have hbdd : ∃ B : ℝ, ∀ n, ‖(x n).1‖ ≤ B := by
    refine ⟨Real.sqrt (M / (1 - η)), fun n ↦ ?_⟩
    have hreg_le : regEta η (x n).1 ≤ ENNReal.ofReal M := by
      have h1 : ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ ENNReal.ofReal 1 :=
        ENNReal.ofReal_le_ofReal (div_le_one_of_le₀ (by linarith) (by positivity))
      calc regEta η (x n).1
          ≤ m + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := (hx n).le
        _ ≤ regEta η x₀ + ENNReal.ofReal 1 := add_le_add hm_le h1
        _ = ENNReal.ofReal (regEta η x₀).toReal + ENNReal.ofReal 1 := by
            rw [ENNReal.ofReal_toReal hx₀_reg]
        _ = ENNReal.ofReal M := (ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one).symm
    exact Real.le_sqrt_of_sq_le (norm_sq_le_of_regEta_le hη0 hη1 hM0 hreg_le)
  obtain ⟨xDag, φ, hφ, hφ_weak⟩ := exists_weakly_convergent_subseq hbdd
  have hAxDag : A xDag = y := by
    have h1 : Tendsto (fun k ↦ toWeakSpace ℝ Y (A (x (φ k)).1)) atTop
        (𝓝 (toWeakSpace ℝ Y (A xDag))) := tendsto_map_toWeakSpace A hφ_weak
    have h2 : Tendsto (fun k ↦ toWeakSpace ℝ Y (A (x (φ k)).1)) atTop
        (𝓝 (toWeakSpace ℝ Y y)) := by
      simp_rw [(x _).2]
      exact tendsto_const_nhds
    exact eq_of_tendsto_toWeakSpace_unique h1 h2
  have hreg_le_m : regEta η xDag ≤ m := by
    calc regEta η xDag
        ≤ liminf (fun k ↦ regEta η (x (φ k)).1) atTop :=
          regEta_weak_lsc_ennreal hη0 hη1.le hφ_weak
      _ = m := (hx_tendsto.comp hφ.tendsto_atTop).liminf_eq
  refine ⟨xDag, ?_, (regEta_ne_top_iff η xDag).mp (ne_top_of_le_ne_top hm_ne_top hreg_le_m)⟩
  rw [isRegMinimumSolution_iff]
  exact ⟨hAxDag, fun z hz ↦
    hreg_le_m.trans (iInf_le (fun w : {w // A w = y} ↦ regEta η w.1) ⟨z, hz⟩)⟩

/-! ### Stability of Tikhonov minimizers -/

/-- Uniform $\ell_1$- and $\ell_2$-bounds for a sequence of Tikhonov minimizers with converging
data and parameters $\alpha_n \to \alpha > \beta \leftarrow \beta_n$. -/
private theorem stability_uniform_bounds {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y)
    {q α β : ℝ} (hq : 0 < q) (hβα : β < α)
    {yδ : Y} {ySeq : ℕ → Y} (hy : Tendsto ySeq atTop (𝓝 yδ))
    {αSeq βSeq : ℕ → ℝ} (hβSeq : ∀ n, 0 ≤ βSeq n) (hβαSeq : ∀ n, βSeq n < αSeq n)
    (hαSeq : Tendsto αSeq atTop (𝓝 α)) (hβSeq_lim : Tendsto βSeq atTop (𝓝 β))
    {xSeq : ℕ → lp (fun _ : ℕ ↦ ℝ) 2}
    (hmin : ∀ n, IsTikhonovMinimizer A (ySeq n) q (αSeq n) (βSeq n) (xSeq n)) :
    ∃ K : ℝ, 0 ≤ K ∧ (∀ n, l1Norm (xSeq n) ≠ ⊤) ∧
      (∀ n, (l1Norm (xSeq n)).toReal ≤ K) ∧ (∀ n, ‖xSeq n‖ ≤ K) := by
  have hαSeq_pos : ∀ n, 0 < αSeq n := fun n ↦ lt_of_le_of_lt (hβSeq n) (hβαSeq n)
  have hx_l1 : ∀ n, l1Norm (xSeq n) ≠ ⊤ := fun n ↦ (hmin n).l1Norm_ne_top (hαSeq_pos n)
  obtain ⟨Cy, hCy0, hCy⟩ := exists_forall_le_of_tendsto ((continuous_norm.tendsto yδ).comp hy)
  let My : ℝ := 1 / q * Cy ^ q
  have hMy0 : 0 ≤ My := by positivity
  have hdiff_lim : Tendsto (fun n ↦ αSeq n - βSeq n) atTop (𝓝 (α - β)) := hαSeq.sub hβSeq_lim
  have hgap : 0 < (α - β) / 2 := by linarith
  have hev_gap : ∀ᶠ n in atTop, (α - β) / 2 ≤ αSeq n - βSeq n :=
    hdiff_lim.eventually (le_mem_nhds (by linarith))
  have hev_l1 : ∀ᶠ n in atTop, (l1Norm (xSeq n)).toReal ≤ Real.sqrt (My / ((α - β) / 2)) := by
    refine hev_gap.mono fun n hn ↦ ?_
    have hreg_le : regAlphaBeta (αSeq n) (βSeq n) (xSeq n) ≤ ENNReal.ofReal My := by
      calc regAlphaBeta (αSeq n) (βSeq n) (xSeq n)
          ≤ tikhonovObj A (ySeq n) q (αSeq n) (βSeq n) (xSeq n) := by
            rw [tikhonovObj_def]; exact le_add_self
        _ ≤ tikhonovObj A (ySeq n) q (αSeq n) (βSeq n) 0 :=
            (isTikhonovMinimizer_iff.mp (hmin n)) 0
        _ = ENNReal.ofReal (1 / q * ‖ySeq n‖ ^ q) := tikhonovObj_zero _ _ _ _ _
        _ ≤ ENNReal.ofReal My := ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (norm_nonneg _) (hCy n) hq.le) (by positivity))
    have hsub := sub_mul_l1Norm_sq_le_regAlphaBeta (hβSeq n) (hβαSeq n).le (xSeq n)
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hsub.trans hreg_le)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr (hβαSeq n).le),
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hMy0] at hto
    have hsq : (l1Norm (xSeq n)).toReal ^ 2 ≤ My / ((α - β) / 2) := by
      rw [le_div_iff₀' hgap]
      calc (α - β) / 2 * (l1Norm (xSeq n)).toReal ^ 2
          ≤ (αSeq n - βSeq n) * (l1Norm (xSeq n)).toReal ^ 2 :=
            mul_le_mul_of_nonneg_right hn (sq_nonneg _)
        _ ≤ My := hto
    exact Real.le_sqrt_of_sq_le hsq
  obtain ⟨K, hK0, hK⟩ := exists_forall_le_of_eventually_le hev_l1
  exact ⟨K, hK0, hx_l1, hK, fun n ↦ (norm_le_toReal_l1Norm (hx_l1 n)).trans (hK n)⟩

/-- Any weakly convergent subsequence of Tikhonov minimizers under converging data and
parameters converges strongly to a minimizer of the limit problem. -/
private theorem stability_of_weakly_convergent_subseq {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y)
    {q α β : ℝ} (hq : 0 < q) (hβ : 0 ≤ β) (hβα : β < α)
    {yδ : Y} {ySeq : ℕ → Y} (hy : Tendsto ySeq atTop (𝓝 yδ))
    {αSeq βSeq : ℕ → ℝ} (hβSeq : ∀ n, 0 ≤ βSeq n) (hβαSeq : ∀ n, βSeq n < αSeq n)
    (hαSeq : Tendsto αSeq atTop (𝓝 α)) (hβSeq_lim : Tendsto βSeq atTop (𝓝 β))
    {xSeq : ℕ → lp (fun _ : ℕ ↦ ℝ) 2}
    (hmin : ∀ n, IsTikhonovMinimizer A (ySeq n) q (αSeq n) (βSeq n) (xSeq n))
    {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) {xLim : lp (fun _ : ℕ ↦ ℝ) 2}
    (hw : Tendsto (fun k ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (xSeq (ψ k))) atTop
      (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) xLim))) :
    IsTikhonovMinimizer A yδ q α β xLim ∧
      Tendsto (fun k ↦ xSeq (ψ k)) atTop (𝓝 xLim) := by
  have hα : 0 < α := lt_of_le_of_lt hβ hβα
  obtain ⟨K, hK0, hx_l1, hKl1, hKnorm⟩ :=
    stability_uniform_bounds A hq hβα hy hβSeq hβαSeq hαSeq hβSeq_lim hmin
  let u : ℕ → ℝ := fun k ↦ 1 / q * ‖A (xSeq (ψ k)) - ySeq (ψ k)‖ ^ q
  let r : ℕ → ℝ := fun k ↦ (regAlphaBeta α β (xSeq (ψ k))).toReal
  let r' : ℕ → ℝ := fun k ↦ (regAlphaBeta (αSeq (ψ k)) (βSeq (ψ k)) (xSeq (ψ k))).toReal
  have hy_sub : Tendsto (fun k ↦ ySeq (ψ k)) atTop (𝓝 yδ) := hy.comp hψ
  have hα_sub : Tendsto (fun k ↦ αSeq (ψ k)) atTop (𝓝 α) := hαSeq.comp hψ
  have hβ_sub : Tendsto (fun k ↦ βSeq (ψ k)) atTop (𝓝 β) := hβSeq_lim.comp hψ
  have hr_bdd : ∀ k, regAlphaBeta α β (xSeq (ψ k)) ≤ ENNReal.ofReal (α * K ^ 2) := fun k ↦ by
    have hfin : regAlphaBeta α β (xSeq (ψ k)) ≠ ⊤ :=
      (regAlphaBeta_ne_top_iff hα β _).mpr (hx_l1 (ψ k))
    rw [← ENNReal.ofReal_toReal hfin]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [toReal_regAlphaBeta hβ hβα.le (hx_l1 (ψ k))]
    have h1 : (l1Norm (xSeq (ψ k))).toReal ^ 2 ≤ K ^ 2 :=
      pow_le_pow_left₀ ENNReal.toReal_nonneg (hKl1 (ψ k)) 2
    have h2 : 0 ≤ β * ‖xSeq (ψ k)‖ ^ 2 := by positivity
    nlinarith
  have hM_eta : ∀ k, regEta (β / α) (xSeq (ψ k)) ≤ ENNReal.ofReal (K ^ 2) := fun k ↦ by
    have h1 := hr_bdd k
    rw [regAlphaBeta_eq_mul_regEta hα β] at h1
    have hα_pos : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα).ne'
    calc regEta (β / α) (xSeq (ψ k))
        = (ENNReal.ofReal α)⁻¹ * (ENNReal.ofReal α * regEta (β / α) (xSeq (ψ k))) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hα_pos ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal α)⁻¹ * ENNReal.ofReal (α * K ^ 2) := by gcongr
      _ = ENNReal.ofReal (K ^ 2) := by
          rw [ENNReal.ofReal_mul hα.le, ← mul_assoc,
            ENNReal.inv_mul_cancel hα_pos ENNReal.ofReal_ne_top, one_mul]
  have hxLim_l1 : l1Norm xLim ≠ ⊤ :=
    l1Norm_ne_top_of_weak_limit_regEta_le (div_nonneg hβ hα.le) ((div_le_one hα).mpr hβα.le)
      hM_eta hw
  have hdiff_zero : Tendsto (fun k ↦ r k - r' k) atTop (𝓝 0) := by
    have hbound : Tendsto (fun k ↦ (|α - αSeq (ψ k)| + |β - βSeq (ψ k)|) * K ^ 2)
        atTop (𝓝 0) := by
      have h1sub : Tendsto (fun k ↦ α - αSeq (ψ k)) atTop (𝓝 0) := by
        simpa only [sub_self] using (tendsto_const_nhds (x := α)).sub hα_sub
      have h2sub : Tendsto (fun k ↦ β - βSeq (ψ k)) atTop (𝓝 0) := by
        simpa only [sub_self] using (tendsto_const_nhds (x := β)).sub hβ_sub
      have h1 : Tendsto (fun k ↦ |α - αSeq (ψ k)|) atTop (𝓝 0) := by
        simpa only [Function.comp_def, abs_zero] using (continuous_abs.tendsto 0).comp h1sub
      have h2 : Tendsto (fun k ↦ |β - βSeq (ψ k)|) atTop (𝓝 0) := by
        simpa only [Function.comp_def, abs_zero] using (continuous_abs.tendsto 0).comp h2sub
      simpa only [add_zero, zero_mul] using (h1.add h2).mul_const (K ^ 2)
    refine squeeze_zero_norm (fun k ↦ ?_) hbound
    rw [Real.norm_eq_abs]
    have heq : r k - r' k =
        (α - αSeq (ψ k)) * (l1Norm (xSeq (ψ k))).toReal ^ 2 -
          (β - βSeq (ψ k)) * ‖xSeq (ψ k)‖ ^ 2 := by
      dsimp only [r, r']
      rw [toReal_regAlphaBeta hβ hβα.le (hx_l1 (ψ k)),
        toReal_regAlphaBeta (hβSeq (ψ k)) (hβαSeq (ψ k)).le (hx_l1 (ψ k))]
      ring
    rw [heq]
    calc |(α - αSeq (ψ k)) * (l1Norm (xSeq (ψ k))).toReal ^ 2 -
            (β - βSeq (ψ k)) * ‖xSeq (ψ k)‖ ^ 2|
        ≤ |(α - αSeq (ψ k)) * (l1Norm (xSeq (ψ k))).toReal ^ 2| +
            |(β - βSeq (ψ k)) * ‖xSeq (ψ k)‖ ^ 2| := abs_sub _ _
      _ = |α - αSeq (ψ k)| * (l1Norm (xSeq (ψ k))).toReal ^ 2 +
            |β - βSeq (ψ k)| * ‖xSeq (ψ k)‖ ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (l1Norm (xSeq (ψ k))).toReal),
            abs_of_nonneg (sq_nonneg ‖xSeq (ψ k)‖)]
      _ ≤ |α - αSeq (ψ k)| * K ^ 2 + |β - βSeq (ψ k)| * K ^ 2 := add_le_add
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg (hKl1 (ψ k)) 2)
            (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hKnorm (ψ k)) 2)
            (abs_nonneg _))
      _ = (|α - αSeq (ψ k)| + |β - βSeq (ψ k)|) * K ^ 2 := by ring
  let u0 : ℝ := 1 / q * ‖A xLim - yδ‖ ^ q
  let r0 : ℝ := (regAlphaBeta α β xLim).toReal
  have hu_lsc : u0 ≤ liminf u atTop := fidelity_le_liminf A hq hw hy_sub
  have hu_bdd_ge : IsBoundedUnder (· ≥ ·) atTop u :=
    ⟨0, eventually_map.mpr (Filter.Eventually.of_forall fun k ↦ by positivity)⟩
  have hr_lsc : r0 ≤ liminf r atTop := by
    have hreg_lsc := toReal_regEta_weak_lsc (div_nonneg hβ hα.le) ((div_le_one hα).mpr hβα.le)
      hM_eta hw
    have hr_eq : ∀ z : lp (fun _ : ℕ ↦ ℝ) 2,
        (regAlphaBeta α β z).toReal = α * (regEta (β / α) z).toReal := fun z ↦ by
      rw [regAlphaBeta_eq_mul_regEta hα β z, ENNReal.toReal_mul, ENNReal.toReal_ofReal hα.le]
    have hbdd_eta_le :
        IsBoundedUnder (· ≤ ·) atTop (fun k ↦ (regEta (β / α) (xSeq (ψ k))).toReal) :=
      ⟨K ^ 2, eventually_map.mpr (Filter.Eventually.of_forall fun k ↦ by
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hM_eta k)
        rwa [ENNReal.toReal_ofReal (sq_nonneg K)] at this)⟩
    have hbdd_eta_ge :
        IsBoundedUnder (· ≥ ·) atTop (fun k ↦ (regEta (β / α) (xSeq (ψ k))).toReal) :=
      ⟨0, eventually_map.mpr (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)⟩
    have hmono : Monotone fun t : ℝ ↦ α * t := fun _ _ ht ↦ mul_le_mul_of_nonneg_left ht hα.le
    have hcont : Continuous fun t : ℝ ↦ α * t := continuous_const.mul continuous_id
    calc r0 = α * (regEta (β / α) xLim).toReal := hr_eq xLim
      _ ≤ α * liminf (fun k ↦ (regEta (β / α) (xSeq (ψ k))).toReal) atTop :=
          mul_le_mul_of_nonneg_left hreg_lsc hα.le
      _ = liminf (fun k ↦ α * (regEta (β / α) (xSeq (ψ k))).toReal) atTop :=
          hmono.map_liminf_of_continuousAt _ hcont.continuousAt
            hbdd_eta_le.isCoboundedUnder_ge hbdd_eta_ge
      _ = liminf r atTop := by simp_rw [← hr_eq]; rfl
  have hr_bdd_ge : IsBoundedUnder (· ≥ ·) atTop r :=
    ⟨0, eventually_map.mpr (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)⟩
  have hupper_z : ∀ z : lp (fun _ : ℕ ↦ ℝ) 2, l1Norm z ≠ ⊤ →
      ∀ ε > 0, ∀ᶠ k in atTop,
        u k + r k < 1 / q * ‖A z - yδ‖ ^ q + (regAlphaBeta α β z).toReal + ε := by
    intro z hz ε hε
    let rhs : ℕ → ℝ := fun k ↦
      1 / q * ‖A z - ySeq (ψ k)‖ ^ q + (regAlphaBeta (αSeq (ψ k)) (βSeq (ψ k)) z).toReal +
        (r k - r' k)
    have hrhs_lim : Tendsto rhs atTop
        (𝓝 (1 / q * ‖A z - yδ‖ ^ q + (regAlphaBeta α β z).toReal)) := by
      have h1 : Tendsto (fun k ↦ 1 / q * ‖A z - ySeq (ψ k)‖ ^ q) atTop
          (𝓝 (1 / q * ‖A z - yδ‖ ^ q)) := by
        have hnorm : Tendsto (fun k ↦ ‖A z - ySeq (ψ k)‖) atTop (𝓝 ‖A z - yδ‖) :=
          (continuous_norm.tendsto _).comp (tendsto_const_nhds.sub hy_sub)
        exact ((Real.continuous_rpow_const hq.le).tendsto _).comp hnorm |>.const_mul (1 / q)
      have h2 : Tendsto (fun k ↦ (regAlphaBeta (αSeq (ψ k)) (βSeq (ψ k)) z).toReal) atTop
          (𝓝 (regAlphaBeta α β z).toReal) := by
        have heq_k : (fun k ↦ (regAlphaBeta (αSeq (ψ k)) (βSeq (ψ k)) z).toReal) =
            fun k ↦ αSeq (ψ k) * (l1Norm z).toReal ^ 2 - βSeq (ψ k) * ‖z‖ ^ 2 := by
          ext k; exact toReal_regAlphaBeta (hβSeq (ψ k)) (hβαSeq (ψ k)).le hz
        rw [heq_k, toReal_regAlphaBeta hβ hβα.le hz]
        exact (hα_sub.mul_const _).sub (hβ_sub.mul_const _)
      simpa only [add_zero] using (h1.add h2).add hdiff_zero
    have hev := hrhs_lim.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))
    refine hev.mono fun k hk ↦ lt_of_le_of_lt ?_ hk
    have hmin_k := ENNReal.toReal_mono
      ((tikhonovObj_ne_top_iff A (ySeq (ψ k)) q (lt_of_le_of_lt (hβSeq (ψ k)) (hβαSeq (ψ k)))
        (βSeq (ψ k)) z).mpr hz)
      ((isTikhonovMinimizer_iff.mp (hmin (ψ k))) z)
    rw [toReal_tikhonovObj A (ySeq (ψ k)) hq (hβSeq (ψ k)) (hβαSeq (ψ k)).le (hx_l1 (ψ k)),
      toReal_tikhonovObj A (ySeq (ψ k)) hq (hβSeq (ψ k)) (hβαSeq (ψ k)).le hz] at hmin_k
    dsimp only [u, r, r', rhs] at hmin_k ⊢
    linarith
  have hminim : IsTikhonovMinimizer A yδ q α β xLim := by
    rw [isTikhonovMinimizer_iff]
    intro z
    by_cases hz : l1Norm z = ⊤
    · have htop : tikhonovObj A yδ q α β z = ⊤ :=
        not_ne_iff.mp (mt (tikhonovObj_ne_top_iff A yδ q hα β z).mp (not_ne_iff.mpr hz))
      rw [htop]; exact le_top
    · have hreal_le : u0 + r0 ≤ 1 / q * ‖A z - yδ‖ ^ q + (regAlphaBeta α β z).toReal := by
        by_contra hlt
        push Not at hlt
        set ε : ℝ :=
          (u0 + r0 - (1 / q * ‖A z - yδ‖ ^ q + (regAlphaBeta α β z).toReal)) / 3 with hε_def
        have hε : 0 < ε := by linarith
        have h1 : ∀ᶠ k in atTop, u0 - ε < u k :=
          eventually_lt_of_lt_liminf (by linarith) hu_bdd_ge
        have h2 : ∀ᶠ k in atTop, r0 - ε < r k :=
          eventually_lt_of_lt_liminf (by linarith) hr_bdd_ge
        have h3 := hupper_z z hz ε hε
        obtain ⟨k, hk1, hk2, hk3⟩ := (h1.and (h2.and h3)).exists
        linarith
      have hfin_lim : tikhonovObj A yδ q α β xLim ≠ ⊤ :=
        (tikhonovObj_ne_top_iff A yδ q hα β xLim).mpr hxLim_l1
      have hfin_z : tikhonovObj A yδ q α β z ≠ ⊤ :=
        (tikhonovObj_ne_top_iff A yδ q hα β z).mpr hz
      rw [← ENNReal.ofReal_toReal hfin_lim, ← ENNReal.ofReal_toReal hfin_z]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [toReal_tikhonovObj A yδ hq hβ hβα.le hxLim_l1,
        toReal_tikhonovObj A yδ hq hβ hβα.le hz]
      exact hreal_le
  have hr_tendsto : Tendsto r atTop (𝓝 r0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have h1 : ∀ᶠ k in atTop, r0 - ε < r k :=
      eventually_lt_of_lt_liminf (by linarith) hr_bdd_ge
    have h2 : ∀ᶠ k in atTop, u0 - ε / 2 < u k :=
      eventually_lt_of_lt_liminf (by linarith) hu_bdd_ge
    have h3 : ∀ᶠ k in atTop, u k + r k < u0 + r0 + ε / 2 :=
      hupper_z xLim hxLim_l1 (ε / 2) (by linarith)
    have hcomb : ∀ᶠ k in atTop, dist (r k) r0 < ε := by
      filter_upwards [h1, h2, h3] with k hk1 hk2 hk3
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    exact eventually_atTop.mp hcomb
  have hreg_tendsto : Tendsto (fun k ↦ regAlphaBeta α β (xSeq (ψ k))) atTop
      (𝓝 (regAlphaBeta α β xLim)) := by
    have hof := (ENNReal.continuous_ofReal.tendsto r0).comp hr_tendsto
    have hfin_k : ∀ k, regAlphaBeta α β (xSeq (ψ k)) ≠ ⊤ := fun k ↦
      (regAlphaBeta_ne_top_iff hα β _).mpr (hx_l1 (ψ k))
    have hfin_0 : regAlphaBeta α β xLim ≠ ⊤ := (regAlphaBeta_ne_top_iff hα β _).mpr hxLim_l1
    simpa only [Function.comp_def, r, r0, ENNReal.ofReal_toReal (hfin_k _),
      ENNReal.ofReal_toReal hfin_0] using hof
  exact ⟨hminim, radon_riesz_regAlphaBeta hβ hβα hr_bdd hw hreg_tendsto⟩

/-- Stability of Tikhonov minimizers: under $y_n \to y^\delta$, $\alpha_n \to \alpha$,
$\beta_n \to \beta$ with $\alpha > \beta \ge 0$ and $\alpha_n > \beta_n \ge 0$, every sequence
of minimizers admits a strongly convergent subsequence whose limit minimizes
$\mathcal{J}_{\alpha,\beta}^\delta$, and the limit of every strongly convergent subsequence is
a minimizer of $\mathcal{J}_{\alpha,\beta}^\delta$. -/
theorem stability_tikhonovMinimizer {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y)
    {q α β : ℝ} (hq : 0 < q) (hβ : 0 ≤ β) (hβα : β < α)
    {yδ : Y} {ySeq : ℕ → Y} (hy : Tendsto ySeq atTop (𝓝 yδ))
    {αSeq βSeq : ℕ → ℝ} (hβSeq : ∀ n, 0 ≤ βSeq n) (hβαSeq : ∀ n, βSeq n < αSeq n)
    (hαSeq : Tendsto αSeq atTop (𝓝 α)) (hβSeq_lim : Tendsto βSeq atTop (𝓝 β))
    {xSeq : ℕ → lp (fun _ : ℕ ↦ ℝ) 2}
    (hmin : ∀ n, IsTikhonovMinimizer A (ySeq n) q (αSeq n) (βSeq n) (xSeq n)) :
    (∃ (φ : ℕ → ℕ) (xBar : lp (fun _ : ℕ ↦ ℝ) 2), StrictMono φ ∧
        Tendsto (fun k ↦ xSeq (φ k)) atTop (𝓝 xBar) ∧
        IsTikhonovMinimizer A yδ q α β xBar) ∧
      (∀ (ψ : ℕ → ℕ) (xLim : lp (fun _ : ℕ ↦ ℝ) 2), StrictMono ψ →
        Tendsto (fun k ↦ xSeq (ψ k)) atTop (𝓝 xLim) →
        IsTikhonovMinimizer A yδ q α β xLim) := by
  obtain ⟨K, -, -, -, hKnorm⟩ :=
    stability_uniform_bounds A hq hβα hy hβSeq hβαSeq hαSeq hβSeq_lim hmin
  constructor
  · obtain ⟨xBar, φ, hφ, hφ_weak⟩ := exists_weakly_convergent_subseq ⟨K, hKnorm⟩
    obtain ⟨hminim, hstrong⟩ := stability_of_weakly_convergent_subseq A hq hβ hβα hy
      hβSeq hβαSeq hαSeq hβSeq_lim hmin hφ.tendsto_atTop hφ_weak
    exact ⟨φ, xBar, hφ, hstrong, hminim⟩
  · intro ψ xLim hψ hstrong
    exact (stability_of_weakly_convergent_subseq A hq hβ hβα hy
      hβSeq hβαSeq hαSeq hβSeq_lim hmin hψ.tendsto_atTop
      (tendsto_toWeakSpace_of_tendsto hstrong)).1

/-- Full-sequence strong stability when the limit Tikhonov problem has a unique minimizer. -/
theorem stability_tikhonovMinimizer_unique {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y)
    {q α β : ℝ} (hq : 0 < q) (hβ : 0 ≤ β) (hβα : β < α)
    {yδ : Y} {ySeq : ℕ → Y} (hy : Tendsto ySeq atTop (𝓝 yδ))
    {αSeq βSeq : ℕ → ℝ} (hβSeq : ∀ n, 0 ≤ βSeq n) (hβαSeq : ∀ n, βSeq n < αSeq n)
    (hαSeq : Tendsto αSeq atTop (𝓝 α)) (hβSeq_lim : Tendsto βSeq atTop (𝓝 β))
    {xSeq : ℕ → lp (fun _ : ℕ ↦ ℝ) 2}
    (hmin : ∀ n, IsTikhonovMinimizer A (ySeq n) q (αSeq n) (βSeq n) (xSeq n))
    {xStar : lp (fun _ : ℕ ↦ ℝ) 2}
    (huniq : ∀ x, IsTikhonovMinimizer A yδ q α β x → x = xStar) :
    Tendsto xSeq atTop (𝓝 xStar) := by
  by_contra hnot
  obtain ⟨ε, hε, ψ, hψ, hdist⟩ := exists_strictMono_of_not_tendsto hnot
  obtain ⟨⟨φ, xBar, hφ, hstrong, hminim⟩, -⟩ :=
    stability_tikhonovMinimizer A hq hβ hβα (hy.comp hψ.tendsto_atTop)
      (fun k ↦ hβSeq (ψ k)) (fun k ↦ hβαSeq (ψ k))
      (hαSeq.comp hψ.tendsto_atTop) (hβSeq_lim.comp hψ.tendsto_atTop)
      (fun k ↦ hmin (ψ k))
  have hxBar : xBar = xStar := huniq xBar hminim
  rw [hxBar] at hstrong
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hstrong ε hε
  exact not_lt_of_ge (hdist (φ N)) (hN N le_rfl)

/-! ### Convergence as noise level and regularization parameters vanish -/

/-- Convergence of regularized minimizers: if $Ax = y$ admits an $\ell_1$-solution,
$\|y - y^{\delta_n}\|_Y \le \delta_n \to 0$, $\alpha_n \to 0$, $\delta_n^q / \alpha_n \to 0$,
and $\beta_n / \alpha_n \to \eta \in [0, 1)$, then $\{x_n\}$ has a subsequence converging
strongly in $\ell_2$ to an $\mathcal{R}_\eta$-minimum solution $x^\dagger$. -/
theorem convergence_tikhonovMinimizer {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) {q η : ℝ} (hq : 0 < q)
    (hη0 : 0 ≤ η) (hη1 : η < 1) {y : Y}
    (hsol : ∃ x₀ : lp (fun _ : ℕ ↦ ℝ) 2, A x₀ = y ∧ l1Norm x₀ ≠ ⊤)
    {δSeq αSeq βSeq : ℕ → ℝ} {ySeq : ℕ → Y} {xSeq : ℕ → lp (fun _ : ℕ ↦ ℝ) 2}
    (hyδ : ∀ n, ‖y - ySeq n‖ ≤ δSeq n) (hδ_lim : Tendsto δSeq atTop (𝓝 0))
    (hβSeq : ∀ n, 0 ≤ βSeq n) (hβαSeq : ∀ n, βSeq n < αSeq n)
    (hα_lim : Tendsto αSeq atTop (𝓝 0))
    (hδq_div_α : Tendsto (fun n ↦ (δSeq n) ^ q / αSeq n) atTop (𝓝 0))
    (hη_lim : Tendsto (fun n ↦ βSeq n / αSeq n) atTop (𝓝 η))
    (hmin : ∀ n, IsTikhonovMinimizer A (ySeq n) q (αSeq n) (βSeq n) (xSeq n)) :
    ∃ (φ : ℕ → ℕ) (xDag : lp (fun _ : ℕ ↦ ℝ) 2), StrictMono φ ∧
      IsRegMinimumSolution A y η xDag ∧
      Tendsto (fun k ↦ xSeq (φ k)) atTop (𝓝 xDag) := by
  obtain ⟨x₀, hx₀_min, hx₀_l1⟩ := exists_isRegMinimumSolution A hη0 hη1 hsol
  have hx₀A : A x₀ = y := (isRegMinimumSolution_iff.mp hx₀_min).1
  have hα_pos : ∀ n, 0 < αSeq n := fun n ↦ lt_of_le_of_lt (hβSeq n) (hβαSeq n)
  let ηSeq : ℕ → ℝ := fun n ↦ βSeq n / αSeq n
  have hηSeq0 : ∀ n, 0 ≤ ηSeq n := fun n ↦ div_nonneg (hβSeq n) (hα_pos n).le
  have hηSeq1 : ∀ n, ηSeq n < 1 := fun n ↦ (div_lt_one (hα_pos n)).mpr (hβαSeq n)
  have hx_l1 : ∀ n, l1Norm (xSeq n) ≠ ⊤ := fun n ↦ (hmin n).l1Norm_ne_top (hα_pos n)
  have hδ_nonneg : ∀ n, 0 ≤ δSeq n := fun n ↦ (norm_nonneg _).trans (hyδ n)
  have hkey : ∀ n,
      1 / q * ‖A (xSeq n) - ySeq n‖ ^ q + αSeq n * (regEta (ηSeq n) (xSeq n)).toReal ≤
        1 / q * (δSeq n) ^ q + αSeq n * (regEta (ηSeq n) x₀).toReal := fun n ↦ by
    have hto := ENNReal.toReal_mono
      ((tikhonovObj_ne_top_iff A (ySeq n) q (hα_pos n) (βSeq n) x₀).mpr hx₀_l1)
      ((isTikhonovMinimizer_iff.mp (hmin n)) x₀)
    rw [toReal_tikhonovObj A (ySeq n) hq (hβSeq n) (hβαSeq n).le (hx_l1 n),
      toReal_tikhonovObj A (ySeq n) hq (hβSeq n) (hβαSeq n).le hx₀_l1,
      regAlphaBeta_eq_mul_regEta (hα_pos n) (βSeq n) (xSeq n),
      regAlphaBeta_eq_mul_regEta (hα_pos n) (βSeq n) x₀,
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hα_pos n).le] at hto
    have hfid : 1 / q * ‖A x₀ - ySeq n‖ ^ q ≤ 1 / q * (δSeq n) ^ q := by
      rw [hx₀A]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) (hyδ n) hq.le) (by positivity)
    exact hto.trans (add_le_add hfid le_rfl)
  have hAx_lim : Tendsto (fun n ↦ A (xSeq n)) atTop (𝓝 y) := by
    have hfid_zero : Tendsto (fun n ↦ 1 / q * ‖A (xSeq n) - ySeq n‖ ^ q) atTop (𝓝 0) := by
      have hupper : Tendsto (fun n ↦ 1 / q * (δSeq n) ^ q + αSeq n * (l1Norm x₀).toReal ^ 2)
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun n ↦ 1 / q * (δSeq n) ^ q) atTop (𝓝 0) := by
          have hrpow := ((Real.continuous_rpow_const hq.le).tendsto 0).comp hδ_lim
          simpa only [Function.comp_def, Real.zero_rpow hq.ne', mul_zero] using
            hrpow.const_mul (1 / q)
        have h2 : Tendsto (fun n ↦ αSeq n * (l1Norm x₀).toReal ^ 2) atTop (𝓝 0) := by
          simpa only [zero_mul] using hα_lim.mul_const ((l1Norm x₀).toReal ^ 2)
        simpa only [add_zero] using h1.add h2
      refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) hupper
      have hreg_nonneg : 0 ≤ αSeq n * (regEta (ηSeq n) (xSeq n)).toReal :=
        mul_nonneg (hα_pos n).le ENNReal.toReal_nonneg
      have hx₀_bound : (regEta (ηSeq n) x₀).toReal ≤ (l1Norm x₀).toReal ^ 2 := by
        rw [toReal_regEta (hηSeq0 n) (hηSeq1 n).le hx₀_l1]
        have : 0 ≤ ηSeq n * ‖x₀‖ ^ 2 := mul_nonneg (hηSeq0 n) (sq_nonneg _)
        linarith
      have hmul := mul_le_mul_of_nonneg_left hx₀_bound (hα_pos n).le
      linarith [hkey n]
    have hnorm_res : Tendsto (fun n ↦ ‖A (xSeq n) - ySeq n‖) atTop (𝓝 0) := by
      have hpow : Tendsto (fun n ↦ ‖A (xSeq n) - ySeq n‖ ^ q) atTop (𝓝 0) := by
        have hmul := hfid_zero.const_mul q
        have heq : (fun n ↦ q * (1 / q * ‖A (xSeq n) - ySeq n‖ ^ q)) =
            fun n ↦ ‖A (xSeq n) - ySeq n‖ ^ q := by
          ext n; field_simp [hq.ne']
        simpa only [heq, mul_zero] using hmul
      have hinv := ((Real.continuous_rpow_const (inv_nonneg.mpr hq.le)).tendsto 0).comp hpow
      have heq : (fun n ↦ (‖A (xSeq n) - ySeq n‖ ^ q) ^ q⁻¹) =
          fun n ↦ ‖A (xSeq n) - ySeq n‖ := by
        ext n; exact Real.rpow_rpow_inv (norm_nonneg _) hq.ne'
      simpa only [Function.comp_def, heq, Real.zero_rpow (inv_ne_zero hq.ne')] using hinv
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa only [add_zero] using hnorm_res.add hδ_lim)
    calc ‖A (xSeq n) - y‖
        = ‖(A (xSeq n) - ySeq n) + (ySeq n - y)‖ := by abel_nf
      _ ≤ ‖A (xSeq n) - ySeq n‖ + ‖ySeq n - y‖ := norm_add_le _ _
      _ = ‖A (xSeq n) - ySeq n‖ + ‖y - ySeq n‖ := by rw [norm_sub_rev (ySeq n) y]
      _ ≤ ‖A (xSeq n) - ySeq n‖ + δSeq n := add_le_add le_rfl (hyδ n)
  let rhs : ℕ → ℝ := fun n ↦ 1 / q * ((δSeq n) ^ q / αSeq n) + (regEta (ηSeq n) x₀).toReal
  have hreg_div : ∀ n, (regEta (ηSeq n) (xSeq n)).toReal ≤ rhs n := fun n ↦ by
    have h1 : αSeq n * (regEta (ηSeq n) (xSeq n)).toReal ≤
        1 / q * (δSeq n) ^ q + αSeq n * (regEta (ηSeq n) x₀).toReal := by
      have : 0 ≤ 1 / q * ‖A (xSeq n) - ySeq n‖ ^ q := by positivity
      linarith [hkey n]
    have h2 := (le_div_iff₀' (hα_pos n)).mpr h1
    calc (regEta (ηSeq n) (xSeq n)).toReal
        ≤ (1 / q * (δSeq n) ^ q + αSeq n * (regEta (ηSeq n) x₀).toReal) / αSeq n := h2
      _ = rhs n := by dsimp only [rhs]; field_simp [(hα_pos n).ne']
  have hrhs_lim : Tendsto rhs atTop (𝓝 (regEta η x₀).toReal) := by
    have h1 : Tendsto (fun n ↦ 1 / q * ((δSeq n) ^ q / αSeq n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hδq_div_α.const_mul (1 / q)
    have h2 : Tendsto (fun n ↦ (regEta (ηSeq n) x₀).toReal) atTop (𝓝 (regEta η x₀).toReal) := by
      have heq : (fun n ↦ (regEta (ηSeq n) x₀).toReal) =
          fun n ↦ (l1Norm x₀).toReal ^ 2 - ηSeq n * ‖x₀‖ ^ 2 := by
        ext n; exact toReal_regEta (hηSeq0 n) (hηSeq1 n).le hx₀_l1
      rw [heq, toReal_regEta hη0 hη1.le hx₀_l1]
      exact tendsto_const_nhds.sub (hη_lim.mul_const (‖x₀‖ ^ 2))
    simpa only [zero_add] using h1.add h2
  obtain ⟨M, hM0, hM⟩ := exists_forall_le_of_tendsto hrhs_lim
  have hbdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ n, ‖xSeq n‖ ≤ B := by
    have hgap : 0 < (1 - η) / 2 := by linarith
    have hev_η : ∀ᶠ n in atTop, ηSeq n ≤ (1 + η) / 2 :=
      hη_lim.eventually (ge_mem_nhds (by linarith))
    refine exists_forall_le_of_eventually_le (C := Real.sqrt (M / ((1 - η) / 2)))
      (hev_η.mono fun n hn ↦ ?_)
    have h1 := one_sub_mul_norm_sq_le_toReal_regEta (hηSeq0 n) (hηSeq1 n).le (hx_l1 n)
    have hsq : ‖xSeq n‖ ^ 2 ≤ M / ((1 - η) / 2) := by
      rw [le_div_iff₀' hgap]
      calc (1 - η) / 2 * ‖xSeq n‖ ^ 2
          ≤ (1 - ηSeq n) * ‖xSeq n‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        _ ≤ (regEta (ηSeq n) (xSeq n)).toReal := h1
        _ ≤ M := (hreg_div n).trans (hM n)
    exact Real.le_sqrt_of_sq_le hsq
  obtain ⟨B, hB0, hB⟩ := hbdd
  obtain ⟨xDag, φ, hφ, hφ_weak⟩ := exists_weakly_convergent_subseq ⟨B, hB⟩
  have hAxDag : A xDag = y := eq_of_tendsto_toWeakSpace_unique
    (tendsto_map_toWeakSpace A hφ_weak)
    (tendsto_toWeakSpace_of_tendsto (hAx_lim.comp hφ.tendsto_atTop))
  have hη_sub : Tendsto (fun k ↦ ηSeq (φ k)) atTop (𝓝 η) := hη_lim.comp hφ.tendsto_atTop
  have hpert_zero : Tendsto
      (fun k ↦ (regEta η (xSeq (φ k))).toReal - (regEta (ηSeq (φ k)) (xSeq (φ k))).toReal)
      atTop (𝓝 0) := by
    have hbound : Tendsto (fun k ↦ |ηSeq (φ k) - η| * B ^ 2) atTop (𝓝 0) := by
      have hsub : Tendsto (fun k ↦ ηSeq (φ k) - η) atTop (𝓝 0) := by
        simpa only [sub_self] using hη_sub.sub (tendsto_const_nhds (x := η))
      have h1 : Tendsto (fun k ↦ |ηSeq (φ k) - η|) atTop (𝓝 0) := by
        simpa only [Function.comp_def, abs_zero] using (continuous_abs.tendsto 0).comp hsub
      simpa only [zero_mul] using h1.mul_const (B ^ 2)
    refine squeeze_zero_norm (fun k ↦ ?_) hbound
    rw [Real.norm_eq_abs, toReal_regEta hη0 hη1.le (hx_l1 (φ k)),
      toReal_regEta (hηSeq0 (φ k)) (hηSeq1 (φ k)).le (hx_l1 (φ k))]
    have heq : ((l1Norm (xSeq (φ k))).toReal ^ 2 - η * ‖xSeq (φ k)‖ ^ 2) -
        ((l1Norm (xSeq (φ k))).toReal ^ 2 - ηSeq (φ k) * ‖xSeq (φ k)‖ ^ 2) =
        (ηSeq (φ k) - η) * ‖xSeq (φ k)‖ ^ 2 := by ring
    rw [heq, abs_mul, abs_of_nonneg (sq_nonneg ‖xSeq (φ k)‖)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hB (φ k)) 2) (abs_nonneg _)
  let U : ℕ → ℝ := fun k ↦ rhs (φ k) +
    ((regEta η (xSeq (φ k))).toReal - (regEta (ηSeq (φ k)) (xSeq (φ k))).toReal)
  have hU_lim : Tendsto U atTop (𝓝 (regEta η x₀).toReal) := by
    simpa only [Function.comp_def, add_zero] using
      (hrhs_lim.comp hφ.tendsto_atTop).add hpert_zero
  have hreg_le_U : ∀ k, (regEta η (xSeq (φ k))).toReal ≤ U k := fun k ↦ by
    dsimp only [U]
    linarith [hreg_div (φ k)]
  obtain ⟨M', hM'0, hM'⟩ := exists_forall_le_of_tendsto hU_lim
  have hreg_bdd : ∀ k, regEta η (xSeq (φ k)) ≤ ENNReal.ofReal M' := fun k ↦ by
    have hfin : regEta η (xSeq (φ k)) ≠ ⊤ := (regEta_ne_top_iff η _).mpr (hx_l1 (φ k))
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal ((hreg_le_U k).trans (hM' k))
  have hxDag_l1 : l1Norm xDag ≠ ⊤ :=
    l1Norm_ne_top_of_weak_limit_regEta_le hη0 hη1.le hreg_bdd hφ_weak
  have hlsc : (regEta η xDag).toReal ≤
      liminf (fun k ↦ (regEta η (xSeq (φ k))).toReal) atTop :=
    toReal_regEta_weak_lsc hη0 hη1.le hreg_bdd hφ_weak
  have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop (fun k ↦ (regEta η (xSeq (φ k))).toReal) :=
    ⟨0, eventually_map.mpr (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)⟩
  have htoReal_le : (regEta η xDag).toReal ≤ (regEta η x₀).toReal := by
    by_contra hlt
    push Not at hlt
    set ε : ℝ := ((regEta η xDag).toReal - (regEta η x₀).toReal) / 2 with hε_def
    have hε : 0 < ε := by linarith
    have h1 : ∀ᶠ k in atTop, (regEta η xDag).toReal - ε < (regEta η (xSeq (φ k))).toReal :=
      eventually_lt_of_lt_liminf (by linarith) hbdd_ge
    have h2 : ∀ᶠ k in atTop, U k < (regEta η x₀).toReal + ε :=
      hU_lim.eventually (gt_mem_nhds (by linarith))
    obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
    linarith [hreg_le_U k]
  have hreg_le : regEta η xDag ≤ regEta η x₀ := by
    rw [← ENNReal.ofReal_toReal ((regEta_ne_top_iff η xDag).mpr hxDag_l1),
      ← ENNReal.ofReal_toReal ((regEta_ne_top_iff η x₀).mpr hx₀_l1)]
    exact ENNReal.ofReal_le_ofReal htoReal_le
  have hreg_eq : regEta η xDag = regEta η x₀ :=
    le_antisymm hreg_le ((isRegMinimumSolution_iff.mp hx₀_min).2 xDag hAxDag)
  have hxDag_min : IsRegMinimumSolution A y η xDag := by
    rw [isRegMinimumSolution_iff]
    exact ⟨hAxDag, fun z hz ↦ hreg_eq.le.trans ((isRegMinimumSolution_iff.mp hx₀_min).2 z hz)⟩
  have hreg_real_lim : Tendsto (fun k ↦ (regEta η (xSeq (φ k))).toReal) atTop
      (𝓝 (regEta η xDag).toReal) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have h1 : ∀ᶠ k in atTop, (regEta η xDag).toReal - ε < (regEta η (xSeq (φ k))).toReal :=
      eventually_lt_of_lt_liminf (by linarith) hbdd_ge
    have h2 : ∀ᶠ k in atTop, U k < (regEta η xDag).toReal + ε := by
      rw [hreg_eq]
      exact hU_lim.eventually (gt_mem_nhds (by linarith))
    refine eventually_atTop.mp ?_
    filter_upwards [h1, h2] with k hk1 hk2
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hreg_le_U k]
  have hreg_lim : Tendsto (fun k ↦ regEta η (xSeq (φ k))) atTop (𝓝 (regEta η xDag)) := by
    have hof := (ENNReal.continuous_ofReal.tendsto (regEta η xDag).toReal).comp hreg_real_lim
    have hfin_k : ∀ k, regEta η (xSeq (φ k)) ≠ ⊤ := fun k ↦
      (regEta_ne_top_iff η _).mpr (hx_l1 (φ k))
    have hfin_0 : regEta η xDag ≠ ⊤ := (regEta_ne_top_iff η _).mpr hxDag_l1
    simpa only [Function.comp_def, ENNReal.ofReal_toReal (hfin_k _),
      ENNReal.ofReal_toReal hfin_0] using hof
  exact ⟨φ, xDag, hφ, hxDag_min, radon_riesz_regEta hη0 hη1 hreg_bdd hφ_weak hreg_lim⟩

/-- Full-sequence strong convergence when the $\mathcal{R}_\eta$-minimum solution is unique. -/
theorem convergence_tikhonovMinimizer_unique {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y) {q η : ℝ} (hq : 0 < q)
    (hη0 : 0 ≤ η) (hη1 : η < 1) {y : Y}
    (hsol : ∃ x₀ : lp (fun _ : ℕ ↦ ℝ) 2, A x₀ = y ∧ l1Norm x₀ ≠ ⊤)
    {δSeq αSeq βSeq : ℕ → ℝ} {ySeq : ℕ → Y} {xSeq : ℕ → lp (fun _ : ℕ ↦ ℝ) 2}
    (hyδ : ∀ n, ‖y - ySeq n‖ ≤ δSeq n) (hδ_lim : Tendsto δSeq atTop (𝓝 0))
    (hβSeq : ∀ n, 0 ≤ βSeq n) (hβαSeq : ∀ n, βSeq n < αSeq n)
    (hα_lim : Tendsto αSeq atTop (𝓝 0))
    (hδq_div_α : Tendsto (fun n ↦ (δSeq n) ^ q / αSeq n) atTop (𝓝 0))
    (hη_lim : Tendsto (fun n ↦ βSeq n / αSeq n) atTop (𝓝 η))
    (hmin : ∀ n, IsTikhonovMinimizer A (ySeq n) q (αSeq n) (βSeq n) (xSeq n))
    {xDag : lp (fun _ : ℕ ↦ ℝ) 2}
    (huniq : ∀ x, IsRegMinimumSolution A y η x → x = xDag) :
    Tendsto xSeq atTop (𝓝 xDag) := by
  by_contra hnot
  obtain ⟨ε, hε, ψ, hψ, hdist⟩ := exists_strictMono_of_not_tendsto hnot
  obtain ⟨φ, xStar, -, hxStar_min, hstrong⟩ :=
    convergence_tikhonovMinimizer A hq hη0 hη1 hsol
      (fun k ↦ hyδ (ψ k)) (hδ_lim.comp hψ.tendsto_atTop)
      (fun k ↦ hβSeq (ψ k)) (fun k ↦ hβαSeq (ψ k))
      (hα_lim.comp hψ.tendsto_atTop)
      (hδq_div_α.comp hψ.tendsto_atTop)
      (hη_lim.comp hψ.tendsto_atTop)
      (fun k ↦ hmin (ψ k))
  have hxStar : xStar = xDag := huniq xStar hxStar_min
  rw [hxStar] at hstrong
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hstrong ε hε
  exact not_lt_of_ge (hdist (φ N)) (hN N le_rfl)

/-! ### Sparsity of quadratic-fidelity minimizers -/

/-- Every global minimizer of the quadratic-fidelity ($q = 2$) Tikhonov functional
$\mathcal{J}_{\alpha,\beta}^\delta$ with $\alpha > 0$ and $0 \le \beta \le \alpha$ is sparse. -/
theorem isSparse_of_isTikhonovMinimizer {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] (A : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] Y)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hβα : β ≤ α) (yδ : Y)
    {x : lp (fun _ : ℕ ↦ ℝ) 2} (hmin : IsTikhonovMinimizer A yδ 2 α β x) :
    IsSparse x := by
  rw [isSparse_iff]
  by_cases hsub : (supportSet x).Subsingleton
  · exact hsub.finite
  · rw [Set.not_subsingleton_iff] at hsub
    obtain ⟨j₁, hj₁, j₂, hj₂, hjne⟩ := hsub
    have hx_l1 : l1Norm x ≠ ⊤ := hmin.l1Norm_ne_top hα
    let m : ℝ := min |x j₁| |x j₂|
    have hm_pos : 0 < m :=
      lt_min (abs_pos.mpr (mem_supportSet_iff.mp hj₁)) (abs_pos.mpr (mem_supportSet_iff.mp hj₂))
    let z : lp (fun _ : ℕ ↦ ℝ) 2 :=
      (InnerProductSpace.toDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)).symm
        ((innerSL ℝ (A x - yδ)).comp A)
    have hz_apply : ∀ i : ℕ, ⟪A x - yδ, A (stdBasis i)⟫ = z i := fun i ↦ by
      have h := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := lp (fun _ : ℕ ↦ ℝ) 2)
        (y := (innerSL ℝ (A x - yδ)).comp A) (x := stdBasis i)
      simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        inner_stdBasis_right] using h.symm
    have hkey : ∀ i : ℕ,
        2 * α * m * |x i| ≤ |x i| * ((1 / 2 : ℝ) * |x i| * ‖A‖ ^ 2 + |z i|) := fun i ↦ by
      let xBar : lp (fun _ : ℕ ↦ ℝ) 2 := x - x i • stdBasis i
      have hl1_split : l1Norm x = ‖x i‖ₑ + l1Norm xBar := l1Norm_eq_add_sub_single x i
      have hxBar_l1 : l1Norm xBar ≠ ⊤ :=
        ne_top_of_le_ne_top hx_l1 (hl1_split ▸ le_add_self)
      have hl1_real : (l1Norm x).toReal = |x i| + (l1Norm xBar).toReal := by
        rw [hl1_split, ENNReal.toReal_add eNorm_ne_top hxBar_l1, toReal_eNorm, Real.norm_eq_abs]
      have hm_le : m ≤ (l1Norm xBar).toReal := by
        by_cases h1 : j₁ = i
        · have h2 : j₂ ≠ i := fun h ↦ hjne (h1.trans h.symm)
          have hval : xBar j₂ = x j₂ := by
            dsimp only [xBar]
            rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
              stdBasis_apply]
            simp [h2]
          exact (min_le_right _ _).trans (hval ▸ abs_apply_le_toReal_l1Norm hxBar_l1 j₂)
        · have hval : xBar j₁ = x j₁ := by
            dsimp only [xBar]
            rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
              stdBasis_apply]
            simp [h1]
          exact (min_le_left _ _).trans (hval ▸ abs_apply_le_toReal_l1Norm hxBar_l1 j₁)
      have hreg_diff :
          2 * α * m * |x i| ≤ (regAlphaBeta α β x).toReal - (regAlphaBeta α β xBar).toReal := by
        rw [toReal_regAlphaBeta hβ hβα hx_l1, toReal_regAlphaBeta hβ hβα hxBar_l1,
          hl1_real, norm_sq_eq_sq_add_sub_single x i]
        have hsq : |x i| ^ 2 = (x i) ^ 2 := sq_abs (x i)
        have hident :
            (α * (|x i| + (l1Norm xBar).toReal) ^ 2 - β * ((x i) ^ 2 + ‖xBar‖ ^ 2)) -
              (α * (l1Norm xBar).toReal ^ 2 - β * ‖xBar‖ ^ 2) =
            (α - β) * (x i) ^ 2 + 2 * α * |x i| * (l1Norm xBar).toReal := by
          nlinarith
        rw [hident]
        have h1 : 0 ≤ (α - β) * (x i) ^ 2 := mul_nonneg (sub_nonneg.mpr hβα) (sq_nonneg _)
        have h2 : 2 * α * m * |x i| ≤ 2 * α * |x i| * (l1Norm xBar).toReal := by
          have : 2 * α * |x i| * m ≤ 2 * α * |x i| * (l1Norm xBar).toReal :=
            mul_le_mul_of_nonneg_left hm_le (by positivity)
          linarith
        linarith
      have hmin_real :
          (regAlphaBeta α β x).toReal - (regAlphaBeta α β xBar).toReal ≤
            (1 / 2 : ℝ) * (‖A xBar - yδ‖ ^ 2 - ‖A x - yδ‖ ^ 2) := by
        have hto := ENNReal.toReal_mono
          ((tikhonovObj_ne_top_iff A yδ 2 hα β xBar).mpr hxBar_l1)
          ((isTikhonovMinimizer_iff.mp hmin) xBar)
        rw [toReal_tikhonovObj A yδ (by norm_num) hβ hβα hx_l1,
          toReal_tikhonovObj A yδ (by norm_num) hβ hβα hxBar_l1,
          Real.rpow_two, Real.rpow_two] at hto
        linarith
      have hfid_exp :
          (1 / 2 : ℝ) * (‖A xBar - yδ‖ ^ 2 - ‖A x - yδ‖ ^ 2) =
            (1 / 2 : ℝ) * (x i) ^ 2 * ‖A (stdBasis i)‖ ^ 2 - x i * z i := by
        have hsubA : A xBar - yδ = (A x - yδ) - x i • A (stdBasis i) := by
          simp only [xBar, map_sub, map_smul]
          abel
        rw [hsubA, norm_sub_sq_real, real_inner_smul_right, hz_apply i, norm_smul,
          Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      have hA_le : ‖A (stdBasis i)‖ ^ 2 ≤ ‖A‖ ^ 2 := by
        have hle : ‖A (stdBasis i)‖ ≤ ‖A‖ := by
          simpa only [norm_stdBasis, mul_one] using A.le_opNorm (stdBasis i)
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      have hupper :
          (1 / 2 : ℝ) * (x i) ^ 2 * ‖A (stdBasis i)‖ ^ 2 - x i * z i ≤
            |x i| * ((1 / 2 : ℝ) * |x i| * ‖A‖ ^ 2 + |z i|) := by
        have h1 : (1 / 2 : ℝ) * (x i) ^ 2 * ‖A (stdBasis i)‖ ^ 2 ≤
            (1 / 2 : ℝ) * (x i) ^ 2 * ‖A‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hA_le (by positivity)
        have hsq : (x i) ^ 2 = |x i| ^ 2 := (sq_abs (x i)).symm
        have h2 : -(x i * z i) ≤ |x i| * |z i| := by
          rw [← abs_mul, ← abs_neg]
          exact le_abs_self _
        nlinarith
      exact hreg_diff.trans (hmin_real.trans (hfid_exp ▸ hupper))
    have hrhs_zero : Tendsto (fun i : ℕ ↦ (1 / 2 : ℝ) * |x i| * ‖A‖ ^ 2 + |z i|)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun i : ℕ ↦ (1 / 2 : ℝ) * |x i| * ‖A‖ ^ 2) atTop (𝓝 0) := by
        simpa only [mul_zero, zero_mul] using
          ((tendsto_abs_apply_zero x).const_mul (1 / 2 : ℝ)).mul_const (‖A‖ ^ 2)
      simpa only [add_zero] using h1.add (tendsto_abs_apply_zero z)
    have hev := hrhs_zero.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 2 * α * m))
    rw [eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    refine (Set.finite_lt_nat N).subset fun i hi ↦ ?_
    by_contra hge
    simp only [Set.mem_ofPred_eq, not_lt] at hge
    have hpos : 0 < |x i| := abs_pos.mpr (mem_supportSet_iff.mp hi)
    have hlt := hN i hge
    have hle := hkey i
    nlinarith

end Papers.arxiv_2506_11372
