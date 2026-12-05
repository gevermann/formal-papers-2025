module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenzi Odani, "Repeated Eigenvalues Imply
   Nodes? A Problem of Planar Differential Equations", arXiv:2503.04109,
   https://arxiv.org/abs/2503.04109v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04109.Definitions
public import Papers.arxiv_2503_04109.NormalForms

import PaperLib.Analysis.ODE.Bendixson
import PaperLib.Analysis.ODE.CompactExit

/-!
# Poincaré's Node and Focus Criteria for Distinct Eigenvalues

Shared local `C¹` attraction infrastructure together with the node and focus cases (`theorem_1_i`
and `theorem_1_iii`) of Poincaré's criterion for `C¹` planar systems in Kenzi Odani's preprint
*"Repeated Eigenvalues Imply Nodes? A Problem of Planar Differential Equations"*
(`arXiv:2503.04109v1`). All results are proved under standard Lean axioms.

## Main declarations

* `locallyLipschitzOn_of_contDiffOn`, `exists_first_ge_of_continuousOn`,
  `ne_zero_of_isGlobalForwardODESol_of_locallyLipschitzOn`,
  `lt_barrier_Icc_of_hasDerivWithinAt_nonpos`, `tendsto_norm_rem_div_zero`,
  `norm_sq_e2`, `inner_e2_eq`, `abs_cross_le_mul_norm`, `conj_prep`,
  `isAttractingEquilibrium_of_inner_le`, `exists_unitDir_tendsto_of_fderiv_inv`.
* `theorem_1_i`: real same-sign distinct eigenvalues yield a node (`IsNode`).
* `theorem_1_iii`: non-real eigenvalues with nonzero real part yield a focus (`IsFocus`).

## Source correspondence

- `main.tex` (`arXiv:2503.04109v1`, Section 1, lines 205–233, and
  Section 2, lines 270–278).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Metric Set Topology WithLp
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2503_04109

/-! ### 1. Local `C¹` ODE Infrastructure, Non-Vanishing, and Quadratic Attraction -/

/-- Every `C¹` map on an open set `V` is locally Lipschitz on `V`. -/
theorem locallyLipschitzOn_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → E} {V : Set E} (hV : IsOpen V) (hg : ContDiffOn ℝ 1 g V) :
    LocallyLipschitzOn V g := fun z hz ↦ by
  obtain ⟨K, U, hU, hK⟩ := ((hg z hz).contDiffAt (hV.mem_nhds hz)).exists_lipschitzOnWith
  exact ⟨K, U, nhdsWithin_le_nhds hU, hK⟩

private lemma locallyLipschitzOn_neg {E : Type*} [NormedAddCommGroup E]
    {g : E → E} {V : Set E} (hg : LocallyLipschitzOn V g) : LocallyLipschitzOn V (-g) :=
  fun _ hz ↦ by
  obtain ⟨K, U, hU, hK⟩ := hg hz
  exact ⟨K, U, hU, hK.neg⟩

/-- First hitting time of a threshold `B` for a continuous function on `[a, b]`. -/
theorem exists_first_ge_of_continuousOn {F : ℝ → ℝ} {a b B : ℝ}
    (hab : a ≤ b) (hF : ContinuousOn F (Icc a b)) (ha : F a < B) (hb : B ≤ F b) :
    ∃ tstar ∈ Ioc a b, F tstar = B ∧ ∀ u ∈ Ico a tstar, F u < B := by
  let S : Set ℝ := {u ∈ Icc a b | B ≤ F u}
  have hS_closed : IsClosed S := hF.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let tstar : ℝ := sInf S
  have hmem : tstar ∈ S := hS_closed.csInf_mem ⟨b, ⟨hab, le_rfl⟩, hb⟩ ⟨a, fun _ hu ↦ hu.1.1⟩
  have hlt : a < tstar := lt_of_le_of_ne hmem.1.1 fun heq ↦ by
    rw [← heq] at hmem; linarith [hmem.2]
  have hbefore : ∀ u ∈ Ico a tstar, F u < B := fun u hu ↦ by
    by_contra hge
    push Not at hge
    exact not_le_of_gt hu.2 (csInf_le ⟨a, fun _ hr ↦ hr.1.1⟩ ⟨⟨hu.1, hu.2.le.trans hmem.1.2⟩, hge⟩)
  have hle : F tstar ≤ B := by
    have hcont : ContinuousWithinAt F (Ico a tstar) tstar :=
      (hF tstar hmem.1).mono fun _ hu ↦ ⟨hu.1, hu.2.le.trans hmem.1.2⟩
    have hne : (𝓝[Ico a tstar] tstar).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT hlt]; infer_instance
    exact le_of_tendsto hcont (eventually_nhdsWithin_of_forall fun u hu ↦ (hbefore u hu).le)
  exact ⟨tstar, ⟨hlt, hmem.1.2⟩, le_antisymm hle hmem.2, hbefore⟩

/-- Uniqueness at an equilibrium prevents non-equilibrium trajectories from reaching `0`. -/
theorem ne_zero_of_isGlobalForwardODESol_of_locallyLipschitzOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → E} {V : Set E} {x₀ : E} {x : ℝ → E}
    (h0V : (0 : E) ∈ V) (hg0 : g 0 = 0) (hlip : LocallyLipschitzOn V g)
    (hx : ODE.IsGlobalForwardODESol g V x₀ x) (hx₀ : x₀ ≠ 0) :
    ∀ t ≥ 0, x t ≠ 0 := by
  intro T hT hxT
  let y : ℝ → E := fun s ↦ x (T - s)
  have hy_sol : ODE.IsLocalForwardODESol (-g) V 0 T y := by
    have hx_loc := hx.restrict_Icc hT
    refine ⟨hT, by simp [y, hxT], fun s hs ↦ hx_loc.mem_domain ⟨by linarith [hs.2],
      by linarith [hs.1]⟩, fun s hs ↦ ?_⟩
    have hmaps : MapsTo (fun u : ℝ ↦ T - u) (Icc 0 T) (Icc 0 T) :=
      fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hderiv := (hx_loc.hasDerivWithinAt (hmaps hs)).scomp s
      ((hasDerivAt_id' s).const_sub T).hasDerivWithinAt hmaps
    simpa only [y, Function.comp_def, smul_eq_mul, neg_one_smul, Pi.neg_apply] using hderiv
  have hz_sol : ODE.IsLocalForwardODESol (-g) V 0 T (fun _ ↦ 0) :=
    ⟨hT, rfl, fun _ _ ↦ h0V, fun s _ ↦ by
      simpa [Pi.neg_apply, hg0] using hasDerivWithinAt_const s (Icc 0 T) (0 : E)⟩
  have heq := ODE.eqOn_Icc_of_locallyLipschitzOn (locallyLipschitzOn_neg hlip) hy_sol hz_sol
    ⟨hT, le_rfl⟩
  dsimp [y] at heq
  rw [sub_self, hx.apply_zero] at heq
  exact hx₀ heq

/-- Strict upper barrier invariance under nonpositive right derivative at the threshold. -/
theorem lt_barrier_Icc_of_hasDerivWithinAt_nonpos {V V' : ℝ → ℝ} {T B : ℝ}
    (hV : ContinuousOn V (Icc 0 T)) (hVd : ∀ s ∈ Ico 0 T, HasDerivWithinAt V (V' s) (Ici s) s)
    (hV0 : V 0 < B) (hdec : ∀ s ∈ Ico 0 T, V s ≤ B → V' s ≤ 0) :
    ∀ t ∈ Icc 0 T, V t < B := fun t ht ↦ by
  by_contra hnot
  push Not at hnot
  obtain ⟨tstar, htstar, hVtstar, hbefore⟩ :=
    exists_first_ge_of_continuousOn ht.1 (hV.mono (Icc_subset_Icc_right ht.2)) hV0 hnot
  have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := V) (V' := V') (lam := 0)
    (hV.mono (Icc_subset_Icc_right (htstar.2.trans ht.2)))
    (fun s hs ↦ hVd s ⟨hs.1, hs.2.trans_le (htstar.2.trans ht.2)⟩)
    (fun s hs ↦ by
      simpa using hdec s ⟨hs.1, hs.2.trans_le (htstar.2.trans ht.2)⟩ (hbefore s hs).le)
    ⟨htstar.1.le, le_rfl⟩
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hle
  linarith

/-- Along a nowhere-zero curve tending to `0`, the first-order Fréchet remainder is `o(‖x t‖)`. -/
theorem tendsto_norm_rem_div_zero {g : E2 → E2} {L : E2 →L[ℝ] E2} {x : ℝ → E2}
    (hg0 : g 0 = 0) (hg' : HasFDerivAt g L 0)
    (hx_tend : Filter.Tendsto x Filter.atTop (𝓝 0)) (hx_ne : ∀ t ≥ 0, x t ≠ 0) :
    Filter.Tendsto (fun t ↦ ‖g (x t) - L (x t)‖ / ‖x t‖) Filter.atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨ρ, hρ, hρ_ball⟩ := Metric.eventually_nhds_iff.mp
    ((Asymptotics.isLittleO_iff.mp hg'.isLittleO) (half_pos hε))
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hx_tend ρ hρ
  refine ⟨max T₀ 0, fun t ht ↦ ?_⟩
  have htn : 0 ≤ t := (le_max_right T₀ 0).trans ht
  have hrem : ‖g (x t) - L (x t)‖ ≤ (ε / 2) * ‖x t‖ := by
    simpa only [hg0, sub_zero] using hρ_ball (y := x t) (hT₀ t ((le_max_left T₀ 0).trans ht))
  have hpos : 0 < ‖x t‖ := norm_pos_iff.mpr (hx_ne t htn)
  have hdiv : ‖g (x t) - L (x t)‖ / ‖x t‖ ≤ ε / 2 := (div_le_iff₀ hpos).mpr hrem
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) hpos.le)]
  linarith

/-- Squared Euclidean norm on `E2` as sum of coordinate squares. -/
theorem norm_sq_e2 (v : E2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
  ring

/-- Coordinate formula for the real inner product on `E2`. -/
theorem inner_e2_eq (u v : E2) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
  ring

/-- Normal-form reduction of a `C¹` planar vector field at an equilibrium `p ∈ U`. -/
theorem conj_prep {f : E2 → E2} {U : Set E2} {p : E2}
    (hU : IsOpen U) (hp : p ∈ U) (hf : ContDiffOn ℝ 1 f U) (hfp : IsEquilibrium f p)
    (P D : Matrix (Fin 2) (Fin 2) ℝ) (hP : P.det ≠ 0) (hconj : P⁻¹ * jacobianMatrix f p * P = D) :
    let Pe : E2 ≃L[ℝ] E2 := Matrix.toEuclideanCLE P hP
    let g : E2 → E2 := fun y ↦ Pe.symm (f (p + Pe y))
    let V : Set E2 := (fun y ↦ p + Pe y) ⁻¹' U
    IsOpen V ∧ (0 : E2) ∈ V ∧ ContDiffOn ℝ 1 g V ∧ g 0 = 0 ∧
      HasFDerivAt g (Matrix.toEuclideanCLM (𝕜 := ℝ) D) 0 := by
  intro Pe g V
  have hV : IsOpen V := (continuous_const.add Pe.continuous).isOpen_preimage U hU
  have h0V : (0 : E2) ∈ V := by simpa [V] using hp
  have hg_c1 : ContDiffOn ℝ 1 g V := (Pe.symm : E2 →L[ℝ] E2).contDiff.comp_contDiffOn
    (hf.comp (contDiff_const.add (Pe : E2 →L[ℝ] E2).contDiff).contDiffOn
      (Set.mapsTo_preimage _ U))
  have hg0 : g 0 = 0 := by simp [g, show f p = 0 from hfp]
  have hg' : HasFDerivAt g (Matrix.toEuclideanCLM (𝕜 := ℝ) D) 0 := by
    have hdiff := ((hg_c1 0 h0V).contDiffAt (hV.mem_nhds h0V)).differentiableAt one_ne_zero
    have hjac_eq : jacobianMatrix g 0 = D := by
      simpa [g, Pe] using (jacobianMatrix_conj hU hp hf P hP).trans hconj
    simpa only [hjac_eq] using hasFDerivAt_toEuclideanCLM_jacobianMatrix hdiff
  exact ⟨hV, h0V, hg_c1, hg0, hg'⟩

/-- Strict quadratic dissipation of the linearization implies `IsAttractingEquilibrium`. -/
theorem isAttractingEquilibrium_of_inner_le {g : E2 → E2} {V : Set E2}
    {D : Matrix (Fin 2) (Fin 2) ℝ} {c₀ : ℝ}
    (hV : IsOpen V) (h0V : (0 : E2) ∈ V) (hg_c1 : ContDiffOn ℝ 1 g V)
    (hg0 : g 0 = 0) (hg' : HasFDerivAt g (Matrix.toEuclideanCLM (𝕜 := ℝ) D) 0) (hc₀ : 0 < c₀)
    (hinner : ∀ v : E2, inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) D v) ≤ -c₀ * ‖v‖ ^ 2) :
    IsAttractingEquilibrium g V 0 := by
  have hlip : LocallyLipschitzOn V g := locallyLipschitzOn_of_contDiffOn hV hg_c1
  obtain ⟨rV, hrV, hrV_sub⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds h0V)
  obtain ⟨r₁, hr₁, hr₁_ball⟩ := Metric.eventually_nhds_iff.mp
    ((Asymptotics.isLittleO_iff.mp hg'.isLittleO) (half_pos hc₀))
  let r : ℝ := min rV r₁
  have hr : 0 < r := lt_min hrV hr₁
  have hr_sub : Metric.ball (0 : E2) r ⊆ V :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hrV_sub
  have hdiss : ∀ y ∈ Metric.ball (0 : E2) r, inner ℝ y (g y) ≤ -(c₀ / 2) * ‖y‖ ^ 2 := fun y hy ↦ by
    have hrem : ‖g y - Matrix.toEuclideanCLM (𝕜 := ℝ) D y‖ ≤ (c₀ / 2) * ‖y‖ := by
      simpa only [hg0, sub_zero] using
        hr₁_ball (y := y) ((Metric.mem_ball.mp hy).trans_le (min_le_right _ _))
    have hcs : inner ℝ y (g y - Matrix.toEuclideanCLM (𝕜 := ℝ) D y) ≤ (c₀ / 2) * ‖y‖ ^ 2 :=
      (real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left hrem (norm_nonneg y)).trans_eq (by ring))
    have hsplit : inner ℝ y (g y) = inner ℝ y (Matrix.toEuclideanCLM (𝕜 := ℝ) D y) +
        inner ℝ y (g y - Matrix.toEuclideanCLM (𝕜 := ℝ) D y) := by
      rw [← inner_add_right, add_sub_cancel]
    linarith [hinner y]
  have hdiss_bd : ∀ {B : ℝ}, B < r → ∀ y : E2, ‖y‖ ^ 2 ≤ B ^ 2 → 0 ≤ B →
      2 * inner ℝ y (g y) ≤ -c₀ * ‖y‖ ^ 2 := fun {B} hB y hsq hBnn ↦ by
    have hy_ball : y ∈ Metric.ball (0 : E2) r := by
      rw [Metric.mem_ball, dist_zero_right]
      exact (by nlinarith [norm_nonneg y] : ‖y‖ ≤ B).trans_lt hB
    linarith [hdiss y hy_ball]
  have hstab : ∀ ε > 0, ∃ δ > 0, ∀ T ≥ 0, ∀ x : ℝ → E2,
      ODE.IsLocalForwardODESol g V (x 0) T x → ‖x 0 - 0‖ < δ →
      ∀ t ∈ Icc 0 T, ‖x t - 0‖ < ε := fun ε hε ↦ by
    let δ : ℝ := min ε (r / 2)
    have hδ : 0 < δ := lt_min hε (half_pos hr)
    refine ⟨δ, hδ, fun T _ x hx hx0 t ht ↦ ?_⟩
    have hlt := lt_barrier_Icc_of_hasDerivWithinAt_nonpos
      (V := fun s ↦ ‖x s‖ ^ 2) (V' := fun s ↦ 2 * inner ℝ (x s) (g (x s))) (B := δ ^ 2)
      (hx.continuousOn.norm.fun_pow 2)
      (fun s hs ↦ ODE.hasDerivWithinAt_norm_sq (hx.hasDerivWithinAt_Ici hs))
      (by rw [sub_zero] at hx0; exact pow_lt_pow_left₀ hx0 (norm_nonneg _) two_ne_zero)
      (fun s _ hWs ↦ (hdiss_bd ((min_le_right _ _).trans_lt (half_lt_self hr)) (x s) hWs
        hδ.le).trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc₀.le) (sq_nonneg _)))
      t ht
    rw [sub_zero]; exact (by nlinarith [norm_nonneg (x t)] : ‖x t‖ < δ).trans_le (min_le_left _ _)
  let r' : ℝ := r / 2
  have hr' : 0 < r' := half_pos hr
  have hr'_lt : r' < r := half_lt_self hr
  refine ⟨h0V, hg0, hstab, r', hr', (Metric.ball_subset_ball hr'_lt.le).trans hr_sub,
    fun x₀ hx₀ ↦ ?_⟩
  have hx₀_ball : x₀ ∈ Metric.closedBall (0 : E2) r' := Metric.ball_subset_closedBall hx₀
  have htrap : ∀ T ≥ 0, ∀ x : ℝ → E2, ODE.IsLocalForwardODESol g V x₀ T x →
      ∀ t ∈ Icc 0 T, x t ∈ Metric.closedBall (0 : E2) r' := fun T _ x hx t ht ↦ by
    have hlt := lt_barrier_Icc_of_hasDerivWithinAt_nonpos
      (V := fun s ↦ ‖x s‖ ^ 2) (V' := fun s ↦ 2 * inner ℝ (x s) (g (x s))) (B := r' ^ 2)
      (hx.continuousOn.norm.fun_pow 2)
      (fun s hs ↦ ODE.hasDerivWithinAt_norm_sq (hx.hasDerivWithinAt_Ici hs))
      (by rw [hx.apply_zero]; rw [Metric.mem_ball, dist_zero_right] at hx₀
          exact pow_lt_pow_left₀ hx₀ (norm_nonneg _) two_ne_zero)
      (fun s _ hWs ↦ (hdiss_bd hr'_lt (x s) hWs hr'.le).trans
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc₀.le) (sq_nonneg _)))
      t ht
    rw [Metric.mem_closedBall, dist_zero_right]; nlinarith [norm_nonneg (x t)]
  obtain ⟨x_ex, hx_ex, _⟩ := ODE.exists_globalForwardODESol_of_compact_trap hV hlip
    (isCompact_closedBall (0 : E2) r') ((Metric.closedBall_subset_ball hr'_lt).trans hr_sub)
    hx₀_ball htrap
  refine ⟨⟨x_ex, hx_ex⟩, fun x hx ↦ ?_⟩
  have hx_bound : ∀ t ≥ 0, ‖x t‖ ^ 2 ≤ r' ^ 2 ∧ ‖x t‖ ^ 2 ≤ ‖x₀‖ ^ 2 * Real.exp (-c₀ * t) :=
    fun t ht ↦ by
      have hbar := ODE.le_of_hasDerivWithinAt_le_neg_below_barrier
        (V := fun s ↦ ‖x s‖ ^ 2) (V' := fun s ↦ 2 * inner ℝ (x s) (g (x s)))
        (a := 0) (B := r' ^ 2) (μ := c₀) hc₀ (pow_pos hr' 2) (hx.continuousOn.norm.fun_pow 2)
        (fun s hs ↦ ODE.hasDerivWithinAt_norm_sq (hx.hasDerivWithinAt_Ici hs))
        (by rw [hx.apply_zero]; exact pow_le_pow_left₀ (norm_nonneg _)
              (by simpa [dist_zero_right] using Metric.mem_closedBall.mp hx₀_ball) 2)
        (fun s _ hWs ↦ hdiss_bd hr'_lt (x s) hWs hr'.le) ht
      simpa [hx.apply_zero, sub_zero] using hbar
  have htend : Filter.Tendsto x Filter.atTop (𝓝 0) := by
    have hexp :
        Filter.Tendsto (fun t : ℝ ↦ ‖x₀‖ ^ 2 * Real.exp (-c₀ * t)) Filter.atTop (𝓝 0) := by
      simpa only [Function.comp_def, id_eq, mul_zero, neg_mul] using tendsto_const_nhds.mul
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc₀))
    have hlim_sq := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (hx_bound t ht).2)
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hlim_sq
  refine ⟨htend, fun hx₀_ne t ht ↦ ?_⟩
  have hxt_ne := ne_zero_of_isGlobalForwardODESol_of_locallyLipschitzOn h0V hg0 hlip hx hx₀_ne t ht
  refine ⟨hxt_ne, fun hgt0 ↦ ?_⟩
  have hxs_ball : x t ∈ Metric.ball (0 : E2) r := by
    rw [Metric.mem_ball, dist_zero_right]
    have h1 := (hx_bound t ht).1
    exact (by nlinarith [norm_nonneg (x t)] : ‖x t‖ ≤ r').trans_lt hr'_lt
  have hneg := hdiss (x t) hxs_ball
  rw [hgt0, inner_zero_right] at hneg
  linarith [mul_pos (half_pos hc₀) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hxt_ne))]


/-- Bound on the 2D cross product `|u 0 * v 1 - u 1 * v 0|` by `‖u‖ * ‖v‖`. -/
theorem abs_cross_le_mul_norm (u v : E2) : |u 0 * v 1 - u 1 * v 0| ≤ ‖u‖ * ‖v‖ := by
  have heq : u 0 * v 1 - u 1 * v 0 = inner ℝ (rot90CLM u) v := by
    rw [inner_e2_eq, rot90CLM_apply_zero, rot90CLM_apply_one]; ring
  rw [heq]
  exact (abs_real_inner_le_norm (rot90CLM u) v).trans_eq (by rw [norm_rot90CLM])

/-- Convergence of the continuous angle lift `θ` of a trajectory `x(t) → 0` under an invertible
linearization `D` implies convergence of the vector-field direction `unitDir (g (x t))`. -/
theorem exists_unitDir_tendsto_of_fderiv_inv {g : E2 → E2} {D : Matrix (Fin 2) (Fin 2) ℝ}
    {x : ℝ → E2} {θ : ℝ → ℝ} {θlim : ℝ} (hD : D.det ≠ 0) (hg0 : g 0 = 0)
    (hg' : HasFDerivAt g (Matrix.toEuclideanCLM (𝕜 := ℝ) D) 0)
    (hx_tend : Filter.Tendsto x Filter.atTop (𝓝 0)) (hx_ne : ∀ t ≥ 0, x t ≠ 0)
    (hθ : IsAngleLiftOn x θ (Ici 0)) (hθ_tend : Filter.Tendsto θ Filter.atTop (𝓝 θlim)) :
    ∃ u : E2, ‖u‖ = 1 ∧ Filter.Tendsto (fun t ↦ unitDir (g (x t))) Filter.atTop (𝓝 u) := by
  obtain ⟨v, hv_norm, hv_tend⟩ := exists_unitDir_tendsto_of_isAngleLiftOn_tendsto hθ hθ_tend
  let L : E2 →L[ℝ] E2 := Matrix.toEuclideanCLM (𝕜 := ℝ) D
  let Pe : E2 ≃L[ℝ] E2 := Matrix.toEuclideanCLE D hD
  have hLv_ne : L v ≠ 0 := fun h0 ↦ by
    have hv0 : v = 0 := Pe.map_eq_zero_iff.mp (by simpa [Pe, L,
      Matrix.toEuclideanCLE_apply, Matrix.toEuclideanCLM_apply] using h0)
    rw [hv0, norm_zero] at hv_norm; norm_num at hv_norm
  have hrem := tendsto_norm_rem_div_zero hg0 hg' hx_tend hx_ne
  let rem : E2 → E2 := fun y ↦ g y - L y
  have hdiv : Filter.Tendsto (fun t ↦ ‖x t‖⁻¹ • g (x t)) Filter.atTop (𝓝 (L v)) := by
    have h1 : Filter.Tendsto (fun t ↦ L (unitDir (x t)) + ‖x t‖⁻¹ • rem (x t))
        Filter.atTop (𝓝 (L v + 0)) := by
      refine (L.continuous.tendsto _ |>.comp hv_tend).add
        (tendsto_zero_iff_norm_tendsto_zero.mpr <| hrem.congr' ?_)
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t _
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_eq_div]
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t _
    rw [unitDir_def, map_smul, ← smul_add]; dsimp [rem]; rw [add_sub_cancel]
  exact ⟨unitDir (L v), norm_unitDir hLv_ne, tendsto_unitDir_of_tendsto_div
    (by filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
        exact norm_pos_iff.mpr (hx_ne t ht))
    hdiv hLv_ne⟩

/-! ### 2. Theorem 1(i): Distinct Real Eigenvalues of Same Sign -/

private lemma hasDerivAt_s_ratio_neg {s s' err : ℝ → ℝ} {Δ ε : ℝ} {T : ℝ}
    (hΔ : 0 < Δ) (hε : 0 < ε) (hε_half : ε < 1 / 2) (hT : 0 < T)
    (hs_cont : ContinuousOn s (Ici 0)) (hs01 : ∀ t ≥ 0, 0 ≤ s t ∧ s t ≤ 1)
    (hs_deriv : ∀ t > 0, HasDerivAt s (s' t) t)
    (hs_ineq : ∀ t > 0, s' t ≤ -Δ * s t * (1 - s t) + err t)
    (herr : ∀ t ≥ T, err t ≤ (Δ / 2) * ε * (1 - ε)) :
    (∀ᶠ t in Filter.atTop, s t ≤ ε) ∨ (∀ᶠ t in Filter.atTop, 1 - ε ≤ s t) := by
  let c : ℝ := (Δ / 2) * ε * (1 - ε)
  have hc : 0 < c := by
    have h1 : 0 < 1 - ε := by linarith
    positivity
  have hneg_band : ∀ t ≥ T, ε ≤ s t → s t ≤ 1 - ε → s' t ≤ -c := fun t ht hs_lo hs_hi ↦ by
    have hprod : ε * (1 - ε) ≤ s t * (1 - s t) := by
      have hnonneg : 0 ≤ (s t - ε) * (1 - ε - s t) :=
        mul_nonneg (sub_nonneg.mpr hs_lo) (sub_nonneg.mpr hs_hi)
      linarith
    have hΔp : Δ * (ε * (1 - ε)) ≤ Δ * (s t * (1 - s t)) := mul_le_mul_of_nonneg_left hprod hΔ.le
    have h1 := hs_ineq t (hT.trans_le ht); have h2 := herr t ht
    have h2c : Δ * (ε * (1 - ε)) = 2 * c := by dsimp [c]; ring
    have hneg : -Δ * s t * (1 - s t) = -(Δ * (s t * (1 - s t))) := by ring
    linarith
  by_cases hex_lo : ∃ t₁ ≥ T, s t₁ ≤ ε
  · left
    obtain ⟨t₁, ht₁T, ht₁_le⟩ := hex_lo
    refine Filter.eventually_atTop.mpr ⟨t₁, fun t ht ↦ ?_⟩
    by_contra hgt
    push Not at hgt
    let S : Set ℝ := {u ∈ Icc t₁ t | s u ≤ ε}
    have h_sub : ContinuousOn s (Icc t₁ t) :=
      hs_cont.mono fun u hu ↦ hT.le.trans (ht₁T.trans hu.1)
    have hS_closed : IsClosed S :=
      h_sub.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    let tstar : ℝ := sSup S
    have htstar_mem : tstar ∈ S := hS_closed.csSup_mem
      ⟨t₁, ⟨le_rfl, ht⟩, ht₁_le⟩ ⟨t, fun _ hu ↦ hu.1.2⟩
    have htstar_lt : tstar < t := lt_of_le_of_ne htstar_mem.1.2 fun heq ↦ by
      rw [heq] at htstar_mem; linarith [htstar_mem.2]
    have hgt_after : ∀ u ∈ Ioc tstar t, ε < s u := fun u hu ↦ by
      by_contra hle; push Not at hle
      exact not_le_of_gt hu.1
        (le_csSup ⟨t, fun _ hr ↦ hr.1.2⟩ ⟨⟨htstar_mem.1.1.trans hu.1.le, hu.2⟩, hle⟩)
    have htstar_eq : s tstar = ε := by
      have hcont_r : ContinuousWithinAt s (Ioc tstar t) tstar :=
        (hs_cont tstar (hT.le.trans (ht₁T.trans htstar_mem.1.1))).mono
          fun _ hu ↦ hT.le.trans (ht₁T.trans (htstar_mem.1.1.trans hu.1.le))
      have hne : (𝓝[Ioc tstar t] tstar).NeBot := by
        rw [nhdsWithin_Ioc_eq_nhdsGT htstar_lt]; infer_instance
      exact le_antisymm htstar_mem.2 (ge_of_tendsto hcont_r
        (eventually_nhdsWithin_of_forall fun u hu ↦ (hgt_after u hu).le))
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.mp
      (hs_cont.continuousAt (Ici_mem_nhds (hT.trans_le (ht₁T.trans htstar_mem.1.1))))
      (1 - 2 * ε) (by linarith)
    let t₃ : ℝ := min t (tstar + δ / 2)
    have ht₃_gt : tstar < t₃ := lt_min htstar_lt (by linarith)
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope s s' ht₃_gt
      (hs_cont.mono fun u hu ↦ hT.le.trans (ht₁T.trans (htstar_mem.1.1.trans hu.1)))
      (fun u hu ↦ hs_deriv u (hT.trans_le (ht₁T.trans (htstar_mem.1.1.trans hu.1.le))))
    have hξ_lo : ε ≤ s ξ := (hgt_after ξ ⟨hξ.1, hξ.2.le.trans (min_le_left _ _)⟩).le
    have hξ_hi : s ξ ≤ 1 - ε := by
      have hdist : dist ξ tstar < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hξ.1.le)]
        linarith [hξ.2, min_le_right t (tstar + δ / 2)]
      have hsdist := hδ_lt hdist
      rw [Real.dist_eq, htstar_eq] at hsdist; linarith [(abs_lt.mp hsdist).2]
    have hderiv_le : s' ξ ≤ -c :=
      hneg_band ξ (ht₁T.trans (htstar_mem.1.1.trans hξ.1.le)) hξ_lo hξ_hi
    have hmul := (div_le_iff₀ (sub_pos.mpr ht₃_gt)).mp (hξ_eq.symm ▸ hderiv_le)
    have hgt_eps := hgt_after t₃ ⟨ht₃_gt, min_le_left _ _⟩
    linarith [mul_pos hc (sub_pos.mpr ht₃_gt)]
  · right
    push Not at hex_lo
    by_cases hex_mid : ∃ t₁ ≥ T, s t₁ < 1 - ε
    · exfalso
      obtain ⟨t₁, ht₁T, ht₁_lt⟩ := hex_mid
      have hslp : ∀ a b : ℝ, t₁ ≤ a → a < b → (∀ u ∈ Ico a b, s u < 1 - ε) →
          s b - s a ≤ -c * (b - a) := fun a b ha hab hub ↦ by
        obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope s s' hab
          (hs_cont.mono fun u hu ↦ hT.le.trans (ht₁T.trans (ha.trans hu.1)))
          (fun u hu ↦ hs_deriv u (hT.trans_le (ht₁T.trans (ha.trans hu.1.le))))
        have hderiv_le : s' ξ ≤ -c := hneg_band ξ (ht₁T.trans (ha.trans hξ.1.le))
          (hex_lo ξ (ht₁T.trans (ha.trans hξ.1.le))).le (hub ξ ⟨hξ.1.le, hξ.2⟩).le
        have hmul := (div_le_iff₀ (sub_pos.mpr hab)).mp (hξ_eq.symm ▸ hderiv_le)
        linarith
      have hstay_hi : ∀ t ≥ t₁, s t < 1 - ε := fun t ht ↦ by
        by_contra hge; push Not at hge
        obtain ⟨tstar, htstar, htstar_eq, hlt_before⟩ := exists_first_ge_of_continuousOn ht
          (hs_cont.mono fun u hu ↦ hT.le.trans (ht₁T.trans hu.1)) ht₁_lt hge
        have := hslp t₁ tstar le_rfl htstar.1 hlt_before
        linarith [mul_pos hc (sub_pos.mpr htstar.1)]
      let t₂ : ℝ := t₁ + 1 / c + 1
      have ht₁_lt_t₂ : t₁ < t₂ := by dsimp [t₂]; linarith [one_div_pos.mpr hc]
      have := hslp t₁ t₂ le_rfl ht₁_lt_t₂ (fun u hu ↦ hstay_hi u hu.1)
      have hc_mul : c * (t₂ - t₁) = 1 + c := by dsimp [t₂]; field_simp [hc.ne']; ring
      have hst₁_le : s t₁ ≤ 1 := (hs01 t₁ (hT.le.trans ht₁T)).2
      have hst₂_gt : ε < s t₂ := hex_lo t₂ (ht₁T.trans ht₁_lt_t₂.le)
      linarith
    · push Not at hex_mid; exact Filter.eventually_atTop.mpr ⟨T, hex_mid⟩

private lemma tendsto_zero_or_one_of_sq_ratio_ode {s s' err : ℝ → ℝ} {Δ : ℝ}
    (hΔ : 0 < Δ) (hs_cont : ContinuousOn s (Ici 0)) (hs01 : ∀ t ≥ 0, 0 ≤ s t ∧ s t ≤ 1)
    (hs_deriv : ∀ t > 0, HasDerivAt s (s' t) t)
    (hs_ineq : ∀ t > 0, s' t ≤ -Δ * s t * (1 - s t) + err t)
    (herr_tend : Filter.Tendsto err Filter.atTop (𝓝 0)) :
    Filter.Tendsto s Filter.atTop (𝓝 0) ∨ Filter.Tendsto s Filter.atTop (𝓝 1) := by
  have herr_for : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2), ∃ T > (0 : ℝ),
      ∀ t ≥ T, err t ≤ (Δ / 2) * ε * (1 - ε) := fun ε hε ↦ by
    have hpos : 0 < (Δ / 2) * ε * (1 - ε) := by
      have h0 : 0 < ε := hε.1
      have h1 : 0 < 1 - ε := by linarith [hε.2]
      positivity
    obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp herr_tend ((Δ / 2) * ε * (1 - ε)) hpos
    refine ⟨max T₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t ht ↦ ?_⟩
    have ht0 := hT₀ t ((le_max_left T₀ 1).trans ht)
    rw [Real.dist_eq, sub_zero] at ht0
    exact (le_abs_self (err t)).trans ht0.le
  obtain ⟨T₀, hT₀_pos, hT₀⟩ := herr_for (1 / 4) ⟨by norm_num, by norm_num⟩
  have hstep : ∀ ε ∈ Ioo (0 : ℝ) (1 / 2),
      (∀ᶠ t in Filter.atTop, s t ≤ ε) ∨ (∀ᶠ t in Filter.atTop, 1 - ε ≤ s t) := fun ε hε ↦ by
    obtain ⟨T, hT_pos, hT⟩ := herr_for ε hε
    exact hasDerivAt_s_ratio_neg hΔ hε.1 hε.2 hT_pos hs_cont hs01 hs_deriv hs_ineq hT
  rcases hasDerivAt_s_ratio_neg hΔ (by norm_num) (by norm_num) hT₀_pos hs_cont hs01
      hs_deriv hs_ineq hT₀ with hlow | hhigh
  · refine Or.inl (Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_)
    let ε : ℝ := min (δ / 2) (1 / 4)
    rcases hstep ε ⟨lt_min (half_pos hδ) (by norm_num),
        (min_le_right _ _).trans_lt (by norm_num)⟩ with h_eps | h_one_eps
    · obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp h_eps
      refine ⟨max T₁ 0, fun t ht ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hs01 t ((le_max_right T₁ 0).trans ht)).1]
      exact (hT₁ t ((le_max_left T₁ 0).trans ht)).trans_lt
        ((min_le_left _ _).trans_lt (half_lt_self hδ))
    · obtain ⟨t, ht1, ht2⟩ := (hlow.and h_one_eps).exists
      have hε_le : ε ≤ 1 / 4 := min_le_right _ _; linarith
  · refine Or.inr (Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_)
    let ε : ℝ := min (δ / 2) (1 / 4)
    rcases hstep ε ⟨lt_min (half_pos hδ) (by norm_num),
        (min_le_right _ _).trans_lt (by norm_num)⟩ with h_eps | h_one_eps
    · obtain ⟨t, ht1, ht2⟩ := (h_eps.and hhigh).exists
      have hε_le : ε ≤ 1 / 4 := min_le_right _ _; linarith
    · obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp h_one_eps
      refine ⟨max T₁ 0, fun t ht ↦ ?_⟩
      have hs_ge : 1 - ε ≤ s t := hT₁ t ((le_max_left T₁ 0).trans ht)
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hs01 t ((le_max_right T₁ 0).trans ht)).2)]
      have hε_le : ε ≤ δ / 2 := min_le_left _ _; linarith

private lemma tendsto_unitDir_of_sq_ratio_tendsto {x : ℝ → E2} {k : Fin 2}
    (hx_cont : ContinuousOn x (Ici 0)) (hx_ne : ∀ t ≥ 0, x t ≠ 0)
    (hk_tend : Filter.Tendsto (fun t ↦ (x t k) ^ 2 / ‖x t‖ ^ 2) Filter.atTop (𝓝 1)) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ Filter.Tendsto (fun t ↦ unitDir (x t)) Filter.atTop
      (𝓝 (σ • EuclideanSpace.single k 1)) := by
  let p_k : E2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) k
  let q : ℝ → ℝ := fun t ↦ x t k / ‖x t‖
  have hq_cont : ContinuousOn q (Ici 0) :=
    (p_k.continuous.comp_continuousOn hx_cont).div (hx_cont.norm)
      (fun t ht ↦ norm_ne_zero_iff.mpr (hx_ne t ht))
  have hq_abs : Filter.Tendsto (fun t ↦ |q t|) Filter.atTop (𝓝 1) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 1).comp
      (hk_tend.congr fun t ↦ (div_pow (x t k) ‖x t‖ 2).symm)
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_one] using hsqrt
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hq_abs (1 / 2) (by norm_num)
  let T : ℝ := max T₀ 0
  have hq_ne : ∀ t ≥ T, q t ≠ 0 := fun t ht h0 ↦ by
    have hdist := hT₀ t ((le_max_left T₀ 0).trans ht)
    rw [h0, abs_zero, Real.dist_eq] at hdist; linarith [(abs_lt.mp hdist).1]
  have him := isPreconnected_Ici.image q (hq_cont.mono (Ici_subset_Ici.mpr (le_max_right T₀ 0)))
  have hsign : (∀ t ≥ T, 0 < q t) ∨ (∀ t ≥ T, q t < 0) := by
    rcases lt_or_gt_of_ne (hq_ne T le_rfl) with hneg | hpos
    · right; intro t ht; by_contra hge; push Not at hge
      rcases him.Icc_subset (Set.mem_image_of_mem q (le_rfl : T ∈ Ici T))
          (Set.mem_image_of_mem q ht) ⟨hneg.le, hge⟩ with ⟨s, hs, hsq⟩
      exact hq_ne s hs hsq
    · left; intro t ht; by_contra hle; push Not at hle
      rcases him.Icc_subset (Set.mem_image_of_mem q ht)
          (Set.mem_image_of_mem q (le_rfl : T ∈ Ici T)) ⟨hle, hpos.le⟩ with ⟨s, hs, hsq⟩
      exact hq_ne s hs hsq
  have hother_zero : ∀ j : Fin 2, j ≠ k →
      Filter.Tendsto (fun t ↦ x t j / ‖x t‖) Filter.atTop (𝓝 0) := fun j hjk ↦ by
    have hsq_tend : Filter.Tendsto (fun t ↦ (x t j / ‖x t‖) ^ 2) Filter.atTop (𝓝 0) := by
      have hsub := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hk_tend
      rw [sub_self] at hsub
      refine hsub.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
      have hnsq : ‖x t‖ ^ 2 ≠ 0 := (pow_pos (norm_pos_iff.mpr (hx_ne t ht)) 2).ne'
      have hjk_sum : x t j ^ 2 + x t k ^ 2 = ‖x t‖ ^ 2 := by
        rw [norm_sq_e2 (x t)]
        fin_cases j <;> fin_cases k
        · exact absurd rfl hjk
        · rfl
        · exact add_comm _ _
        · exact absurd rfl hjk
      have hsum : (x t j / ‖x t‖) ^ 2 + (x t k / ‖x t‖) ^ 2 = 1 := by
        rw [div_pow, div_pow, ← add_div, hjk_sum, div_self hnsq]
      rw [← div_pow]; linarith
    exact tendsto_zero_iff_norm_tendsto_zero.mpr <| by
      simpa only [Function.comp_def, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hsq_tend
  have hcoord_tend : ∀ σ : ℝ, Filter.Tendsto (fun t ↦ x t k / ‖x t‖) Filter.atTop (𝓝 σ) →
      Filter.Tendsto (fun t ↦ unitDir (x t)) Filter.atTop (𝓝 (σ • EuclideanSpace.single k 1)) := by
    intro σ hσ
    have h0 : Filter.Tendsto (fun t ↦ x t 0 / ‖x t‖) Filter.atTop
        (𝓝 ((σ • EuclideanSpace.single k (1 : ℝ)) 0)) := by
      fin_cases k <;> [simpa using hσ; simpa using hother_zero 0 (by decide)]
    have h1 : Filter.Tendsto (fun t ↦ x t 1 / ‖x t‖) Filter.atTop
        (𝓝 ((σ • EuclideanSpace.single k (1 : ℝ)) 1)) := by
      fin_cases k <;> [simpa using hother_zero 1 (by decide); simpa using hσ]
    have hprod := (e2EquivProd.symm.continuous.tendsto _).comp (h0.prodMk_nhds h1)
    rw [show e2EquivProd.symm ((σ • EuclideanSpace.single k (1 : ℝ)) 0,
        (σ • EuclideanSpace.single k (1 : ℝ)) 1) = σ • EuclideanSpace.single k 1 by
      ext i; fin_cases i <;> simp] at hprod
    exact hprod.congr fun t ↦ by ext i; fin_cases i <;> simp [unitDir_def, div_eq_inv_mul]
  rcases hsign with hpos | hneg
  · exact ⟨1, Or.inl rfl, hcoord_tend 1 (hq_abs.congr' (by
      filter_upwards [Filter.eventually_ge_atTop T] with t ht; exact abs_of_pos (hpos t ht)))⟩
  · exact ⟨-1, Or.inr rfl, hcoord_tend (-1) (hq_abs.neg.congr' (by
      filter_upwards [Filter.eventually_ge_atTop T] with t ht
      rw [abs_of_neg (hneg t ht), neg_neg]))⟩

private lemma isAttractingNode_of_diag_neg_lt {g : E2 → E2} {V : Set E2} {l₁ l₂ : ℝ}
    (hV : IsOpen V) (h0V : (0 : E2) ∈ V) (hg_c1 : ContDiffOn ℝ 1 g V)
    (hg0 : g 0 = 0) (hg' : HasFDerivAt g (Matrix.toEuclideanCLM (𝕜 := ℝ) !![l₁, 0; 0, l₂]) 0)
    (hl : l₂ < l₁) (hl₁ : l₁ < 0) :
    IsAttractingNode g V 0 := by
  let D : Matrix (Fin 2) (Fin 2) ℝ := !![l₁, 0; 0, l₂]
  have hinner : ∀ v : E2, inner ℝ v (Matrix.toEuclideanCLM (𝕜 := ℝ) D v) ≤ -(-l₁) * ‖v‖ ^ 2 := by
    intro v
    rw [inner_e2_eq, Matrix.toEuclideanCLM_apply_apply, Matrix.toEuclideanCLM_apply_apply,
      norm_sq_e2]
    simp only [Fin.sum_univ_two, Fin.isValue, D, Matrix.of_apply, cons_val_zero, cons_val_one,
      cons_val_fin_one, add_zero, zero_mul, zero_add]
    nlinarith [sq_nonneg (v 1)]
  have hattr : IsAttractingEquilibrium g V 0 :=
    isAttractingEquilibrium_of_inner_le hV h0V hg_c1 hg0 hg' (neg_pos.mpr hl₁) hinner
  refine ⟨hattr, ?_⟩
  rcases hattr with ⟨_, _, _, r, hr, hball, hglobal⟩
  refine ⟨r, hr, hball, fun x₀ hx₀ hx₀_ne x hx ↦ ?_⟩
  obtain ⟨htend, hne_all⟩ := (hglobal x₀ hx₀).2 x hx
  have hx_ne : ∀ t ≥ 0, x t ≠ 0 := fun t ht ↦ (hne_all hx₀_ne t ht).1
  let L : E2 →L[ℝ] E2 := Matrix.toEuclideanCLM (𝕜 := ℝ) D
  let rem : E2 → E2 := fun y ↦ g y - L y
  have hrem_tend : Filter.Tendsto (fun t ↦ ‖rem (x t)‖ / ‖x t‖) Filter.atTop (𝓝 0) :=
    tendsto_norm_rem_div_zero hg0 hg' htend hx_ne
  let p₀ : E2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p₁ : E2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  let s : ℝ → ℝ := fun t ↦ x t 1 ^ 2 / ‖x t‖ ^ 2
  have hs_cont : ContinuousOn s (Ici 0) :=
    ((p₁.continuous.comp_continuousOn hx.continuousOn).pow 2).div (hx.continuousOn.norm.pow 2)
      (fun t ht ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (hx_ne t ht)))
  have hs01 : ∀ t ≥ 0, 0 ≤ s t ∧ s t ≤ 1 := fun t ht ↦ by
    have hnsq : 0 < ‖x t‖ ^ 2 := pow_pos (norm_pos_iff.mpr (hx_ne t ht)) 2
    exact ⟨div_nonneg (sq_nonneg _) hnsq.le,
      (div_le_one hnsq).mpr (by rw [norm_sq_e2]; linarith [sq_nonneg (x t 0)])⟩
  let s' : ℝ → ℝ := fun t ↦
    2 * x t 0 * x t 1 * (x t 0 * g (x t) 1 - x t 1 * g (x t) 0) / ‖x t‖ ^ 4
  have hs_deriv : ∀ t > 0, HasDerivAt s (s' t) t := fun t ht ↦ by
    have hxt := hx.hasDerivAt ht
    have h0 := p₀.hasFDerivAt.comp_hasDerivAt t hxt
    have h1 := p₁.hasFDerivAt.comp_hasDerivAt t hxt
    have hnsq_d : HasDerivAt (fun τ ↦ ‖x τ‖ ^ 2)
        (2 * (x t 0 * g (x t) 0 + x t 1 * g (x t) 1)) t :=
      (((h0.fun_pow 2).fun_add (h1.fun_pow 2)).congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ by
          simpa [p₀, p₁] using norm_sq_e2 (x τ))).congr_deriv (by
          change 2 * x t 0 ^ (2 - 1) * g (x t) 0 + 2 * x t 1 ^ (2 - 1) * g (x t) 1 = _; ring)
    refine ((h1.fun_pow 2).div hnsq_d
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hx_ne t ht.le)))).congr_deriv ?_
    dsimp [s']
    rw [show ‖x t‖ ^ 4 = (‖x t‖ ^ 2) ^ 2 by ring, norm_sq_e2 (x t)]
    change (2 * x t 1 ^ (2 - 1) * g (x t) 1 * (x t 0 ^ 2 + x t 1 ^ 2) -
        x t 1 ^ 2 * (2 * (x t 0 * g (x t) 0 + x t 1 * g (x t) 1))) /
        (x t 0 ^ 2 + x t 1 ^ 2) ^ 2 = _
    ring
  let err : ℝ → ℝ := fun t ↦ 4 * (‖rem (x t)‖ / ‖x t‖)
  have hs_ineq : ∀ t > 0, s' t ≤ -(2 * (l₁ - l₂)) * s t * (1 - s t) + err t := fun t ht ↦ by
    have hnorm_pos : 0 < ‖x t‖ := norm_pos_iff.mpr (hx_ne t ht.le)
    have h1s : 1 - s t = x t 0 ^ 2 / ‖x t‖ ^ 2 := by
      dsimp [s]; rw [sub_eq_iff_eq_add, ← add_div, ← norm_sq_e2,
        div_self (pow_ne_zero 2 hnorm_pos.ne')]
    have hg0_eq : g (x t) 0 = l₁ * x t 0 + rem (x t) 0 := by
      have hL0 : L (x t) 0 = l₁ * x t 0 := by
        simp [L, D, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      dsimp [rem]; linarith
    have hg1_eq : g (x t) 1 = l₂ * x t 1 + rem (x t) 1 := by
      have hL1 : L (x t) 1 = l₂ * x t 1 := by
        simp [L, D, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      dsimp [rem]; linarith
    have hs'_split : s' t = -(2 * (l₁ - l₂)) * s t * (1 - s t) +
        2 * x t 0 * x t 1 * (x t 0 * rem (x t) 1 - x t 1 * rem (x t) 0) / ‖x t‖ ^ 4 := by
      dsimp [s', s]; rw [h1s, hg0_eq, hg1_eq]; ring
    have herr_bd :
        2 * x t 0 * x t 1 * (x t 0 * rem (x t) 1 - x t 1 * rem (x t) 0) / ‖x t‖ ^ 4 ≤ err t := by
      have hx0_bd := PiLp.norm_apply_le (x t) (0 : Fin 2)
      have hx1_bd := PiLp.norm_apply_le (x t) (1 : Fin 2)
      have ha : |x t 0 * rem (x t) 1 - x t 1 * rem (x t) 0| ≤ 2 * (‖x t‖ * ‖rem (x t)‖) := by
        have h1 : |x t 0 * rem (x t) 1| ≤ ‖x t‖ * ‖rem (x t)‖ := by
          rw [abs_mul]
          exact mul_le_mul hx0_bd (PiLp.norm_apply_le (rem (x t)) (1 : Fin 2))
            (abs_nonneg _) (norm_nonneg _)
        have h2 : |x t 1 * rem (x t) 0| ≤ ‖x t‖ * ‖rem (x t)‖ := by
          rw [abs_mul]
          exact mul_le_mul hx1_bd (PiLp.norm_apply_le (rem (x t)) (0 : Fin 2))
            (abs_nonneg _) (norm_nonneg _)
        linarith [abs_sub (x t 0 * rem (x t) 1) (x t 1 * rem (x t) 0)]
      have hb : |2 * x t 0 * x t 1| ≤ 2 * ‖x t‖ ^ 2 := by
        rw [abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (by simpa [sq] using mul_le_mul hx0_bd hx1_bd (abs_nonneg _) (norm_nonneg _))
          (by norm_num)
      have hnum : |2 * x t 0 * x t 1 * (x t 0 * rem (x t) 1 - x t 1 * rem (x t) 0)| ≤
          4 * ‖rem (x t)‖ * ‖x t‖ ^ 3 := by
        rw [abs_mul]; exact (mul_le_mul hb ha (abs_nonneg _) (by positivity)).trans_eq (by ring)
      calc 2 * x t 0 * x t 1 * (x t 0 * rem (x t) 1 - x t 1 * rem (x t) 0) / ‖x t‖ ^ 4
          ≤ |2 * x t 0 * x t 1 * (x t 0 * rem (x t) 1 - x t 1 * rem (x t) 0)| / ‖x t‖ ^ 4 :=
            div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
        _ ≤ (4 * ‖rem (x t)‖ * ‖x t‖ ^ 3) / ‖x t‖ ^ 4 :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ = err t := by dsimp [err]; field_simp [hnorm_pos.ne']
    linarith
  have hs_lim := tendsto_zero_or_one_of_sq_ratio_ode (show 0 < 2 * (l₁ - l₂) by linarith)
    hs_cont hs01 hs_deriv hs_ineq (by simpa only [mul_zero] using tendsto_const_nhds.mul hrem_tend)
  have hfinish : ∀ (k : Fin 2) (lk : ℝ), lk ≠ 0 →
      Filter.Tendsto (fun t ↦ x t k ^ 2 / ‖x t‖ ^ 2) Filter.atTop (𝓝 1) →
      L (EuclideanSpace.single k 1) = lk • EuclideanSpace.single k 1 →
      ∃ u : E2, ‖u‖ = 1 ∧ Filter.Tendsto (fun t ↦ unitDir (g (x t))) Filter.atTop (𝓝 u) := by
    intro k lk hlk hk_tend hLk
    obtain ⟨σ, hσ, hunit_x⟩ := tendsto_unitDir_of_sq_ratio_tendsto hx.continuousOn hx_ne hk_tend
    have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    let w : E2 := L (σ • EuclideanSpace.single k 1)
    have hw_ne : w ≠ 0 := by
      rw [show w = (σ * lk) • EuclideanSpace.single k 1 by dsimp [w]; rw [map_smul, hLk, smul_smul]]
      exact smul_ne_zero (mul_ne_zero hσ_ne hlk) (by simp)
    refine ⟨unitDir w, norm_unitDir hw_ne, ?_⟩
    have hdiv_tend : Filter.Tendsto (fun t ↦ ‖x t‖⁻¹ • g (x t)) Filter.atTop (𝓝 w) := by
      have h1 : Filter.Tendsto (fun t ↦ L (unitDir (x t)) + ‖x t‖⁻¹ • rem (x t))
          Filter.atTop (𝓝 (w + 0)) := by
        refine (L.continuous.tendsto _ |>.comp hunit_x).add
          (tendsto_zero_iff_norm_tendsto_zero.mpr ?_)
        refine hrem_tend.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t _
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_eq_div]
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t _
      rw [unitDir_def, map_smul, ← smul_add]; dsimp [rem]; rw [add_sub_cancel]
    exact tendsto_unitDir_of_tendsto_div
      (by filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
          exact norm_pos_iff.mpr (hx_ne t ht))
      hdiv_tend hw_ne
  rcases hs_lim with hs0 | hs1
  · have h0_tend : Filter.Tendsto (fun t ↦ x t 0 ^ 2 / ‖x t‖ ^ 2) Filter.atTop (𝓝 1) := by
      have hsub := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hs0
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
      dsimp [s]
      rw [sub_eq_iff_eq_add, ← add_div, ← norm_sq_e2,
        div_self (pow_pos (norm_pos_iff.mpr (hx_ne t ht)) 2).ne']
    exact hfinish 0 l₁ hl₁.ne h0_tend (by ext i; fin_cases i <;> simp [L, D])
  · exact hfinish 1 l₂ (by linarith) hs1 (by ext i; fin_cases i <;> simp [L, D])

private theorem theorem_1_i_neg {f : E2 → E2} {U : Set E2} {p : E2} {lam₁ lam₂ : ℂ}
    (hU : IsOpen U) (hp : p ∈ U) (hf : ContDiffOn ℝ 1 f U) (hfp : IsEquilibrium f p)
    (heig : HasEigenvalues (jacobianMatrix f p) lam₁ lam₂) (hne : lam₁ ≠ lam₂)
    (h1im : lam₁.im = 0) (h2im : lam₂.im = 0) (h1re : lam₁.re < 0) (h2re : lam₂.re < 0) :
    IsAttractingNode f U p := by
  have aux : ∀ (μ₁ μ₂ : ℂ), HasEigenvalues (jacobianMatrix f p) μ₁ μ₂ → μ₁ ≠ μ₂ →
      μ₁.im = 0 → μ₂.im = 0 → μ₂.re < μ₁.re → μ₁.re < 0 → IsAttractingNode f U p := by
    intro μ₁ μ₂ heig' hne' h1im' h2im' hlt hμ₁
    obtain ⟨P, hP, hconj⟩ := exists_conj_diagonal_of_hasEigenvalues_real_ne
      (jacobianMatrix f p) heig' h1im' h2im' hne'
    obtain ⟨hV, h0V, hg_c1, hg0, hg'⟩ :=
      conj_prep hU hp hf hfp P !![μ₁.re, 0; 0, μ₂.re] hP hconj
    rw [← isAttractingNode_conj_iff (Matrix.toEuclideanCLE P hP)]
    exact isAttractingNode_of_diag_neg_lt hV h0V hg_c1 hg0 hg' hlt hμ₁
  have hne_re : lam₁.re ≠ lam₂.re := fun eq ↦ hne (Complex.ext eq (h1im.trans h2im.symm))
  rcases lt_or_gt_of_ne hne_re with hlt | hgt
  · exact aux lam₂ lam₁ ⟨by rw [add_comm]; exact heig.1, by rw [mul_comm]; exact heig.2⟩
      hne.symm h2im h1im hlt h2re
  · exact aux lam₁ lam₂ heig hne h1im h2im hgt h1re

/-- **Poincaré's criterion (real same-sign eigenvalues)**: for a `C¹` planar system at an
equilibrium `p` whose Jacobian has distinct real eigenvalues of the same nonzero sign, `p` is a
node. -/
theorem theorem_1_i {f : E2 → E2} {U : Set E2} {p : E2} {lam₁ lam₂ : ℂ}
    (hU : IsOpen U) (hp : p ∈ U) (hf : ContDiffOn ℝ 1 f U) (hfp : IsEquilibrium f p)
    (heig : HasEigenvalues (jacobianMatrix f p) lam₁ lam₂) (hne : lam₁ ≠ lam₂) :
    HasRealSameSignEigs lam₁ lam₂ → IsNode f U p := by
  rintro ⟨h1im, h2im, ⟨h1re, h2re⟩ | ⟨h1re, h2re⟩⟩
  · exact Or.inl (theorem_1_i_neg hU hp hf hfp heig hne h1im h2im h1re h2re)
  · rw [← isNode_neg_iff]
    exact Or.inl (theorem_1_i_neg hU hp hf.neg
      (by rw [isEquilibrium_iff, Pi.neg_apply, isEquilibrium_iff.mp hfp, neg_zero])
      (by rw [jacobianMatrix_neg]; exact hasEigenvalues_neg heig) (fun h ↦ hne (neg_inj.mp h))
      (by simp [h1im]) (by simp [h2im]) (by simp [h1re]) (by simp [h2re]))

/-! ### 3. Theorem 1(iii): Non-Real Eigenvalues with Nonzero Real Part -/

private lemma e2EquivComplex_rotMatrix (a b : ℝ) (v : E2) :
    e2EquivComplex (Matrix.toEuclideanCLM (𝕜 := ℝ) !![a, -b; b, a] v) =
      (⟨a, b⟩ : ℂ) * e2EquivComplex v := by
  apply Complex.ext <;> · simp; dsimp [Matrix.vecHead, Matrix.vecTail]; ring

private lemma tendsto_unitDir_sub_of_rot_rem {g : E2 → E2} {L : E2 →L[ℝ] E2} {x : ℝ → E2}
    {z₀ : ℂ} (hz₀ : 0 < ‖z₀‖)
    (hL_norm : ∀ v : E2, ‖L v‖ = ‖z₀‖ * ‖v‖)
    (hx_ne : ∀ t ≥ 0, x t ≠ 0)
    (hrem_tend : Filter.Tendsto (fun t ↦ ‖g (x t) - L (x t)‖ / ‖x t‖) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun t ↦ ‖unitDir (L (x t)) - unitDir (g (x t))‖) Filter.atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hrem_tend
    (min (‖z₀‖ / 2) (ε * ‖z₀‖ / 4)) (lt_min (half_pos hz₀) (by positivity))
  refine ⟨max T₀ 0, fun t ht ↦ ?_⟩
  have htn : 0 ≤ t := (le_max_right T₀ 0).trans ht
  have hrem_bd : ‖g (x t) - L (x t)‖ / ‖x t‖ < min (‖z₀‖ / 2) (ε * ‖z₀‖ / 4) := by
    simpa [Real.dist_eq, abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))] using
      hT₀ t ((le_max_left T₀ 0).trans ht)
  let u : E2 := ‖x t‖⁻¹ • g (x t)
  let w : E2 := ‖x t‖⁻¹ • L (x t)
  have hnx_pos : 0 < ‖x t‖ := norm_pos_iff.mpr (hx_ne t htn)
  have hw_norm : ‖w‖ = ‖z₀‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnx_pos.le), hL_norm, mul_comm ‖z₀‖,
      inv_mul_cancel_left₀ hnx_pos.ne']
  have hw_pos : 0 < ‖w‖ := hw_norm ▸ hz₀
  have huw_norm : ‖u - w‖ = ‖g (x t) - L (x t)‖ / ‖x t‖ := by
    rw [show u - w = ‖x t‖⁻¹ • (g (x t) - L (x t)) by simp [u, w, smul_sub],
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnx_pos.le), inv_mul_eq_div]
  have hu_ge : ‖z₀‖ / 2 ≤ ‖u‖ := by
    have h1 : ‖w‖ - ‖u‖ ≤ ‖w - u‖ := norm_sub_norm_le w u
    rw [norm_sub_rev, hw_norm, huw_norm] at h1
    linarith [hrem_bd.trans_le (min_le_left _ _)]
  have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le (half_pos hz₀) hu_ge
  have hinv_diff : |‖w‖⁻¹ - ‖u‖⁻¹| * ‖w‖ = |‖u‖ - ‖w‖| / ‖u‖ := by
    rw [inv_sub_inv hw_pos.ne' hu_pos.ne', abs_div, abs_mul, abs_of_pos hw_pos, abs_of_pos hu_pos]
    field_simp [hw_pos.ne', hu_pos.ne']
  have hsub_le : ‖unitDir w - unitDir u‖ ≤ 2 * ‖u - w‖ / ‖u‖ := by
    have hsplit : unitDir w - unitDir u = ‖u‖⁻¹ • (w - u) + (‖w‖⁻¹ - ‖u‖⁻¹) • w := by
      simp only [unitDir_def, smul_sub, sub_smul]; abel
    calc ‖unitDir w - unitDir u‖
        ≤ ‖‖u‖⁻¹ • (w - u)‖ + ‖(‖w‖⁻¹ - ‖u‖⁻¹) • w‖ := by rw [hsplit]; exact norm_add_le _ _
      _ = ‖u‖⁻¹ * ‖u - w‖ + |‖w‖⁻¹ - ‖u‖⁻¹| * ‖w‖ := by
          simp only [norm_smul, Real.norm_eq_abs, abs_inv, norm_sub_rev, abs_of_pos hu_pos]
          rw [abs_sub_comm]
      _ = ‖u - w‖ / ‖u‖ + |‖u‖ - ‖w‖| / ‖u‖ := by rw [hinv_diff, inv_mul_eq_div]
      _ ≤ ‖u - w‖ / ‖u‖ + ‖u - w‖ / ‖u‖ := by gcongr; exact abs_norm_sub_norm_le u w
      _ = 2 * ‖u - w‖ / ‖u‖ := by ring
  have hfinal : ‖unitDir (L (x t)) - unitDir (g (x t))‖ < ε := by
    rw [show unitDir (L (x t)) - unitDir (g (x t)) = unitDir w - unitDir u by
      rw [unitDir_smul_pos (inv_pos.mpr hnx_pos), unitDir_smul_pos (inv_pos.mpr hnx_pos)]]
    calc ‖unitDir w - unitDir u‖
        ≤ 2 * ‖u - w‖ / ‖u‖ := hsub_le
      _ ≤ 2 * ‖u - w‖ / (‖z₀‖ / 2) :=
          div_le_div_of_nonneg_left (by positivity) (half_pos hz₀) hu_ge
      _ = 4 * (‖g (x t) - L (x t)‖ / ‖x t‖) / ‖z₀‖ := by rw [huw_norm]; ring
      _ < 4 * (ε * ‖z₀‖ / 4) / ‖z₀‖ :=
          div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (hrem_bd.trans_le (min_le_right _ _))
            (by norm_num)) hz₀
      _ = ε := by field_simp [hz₀.ne']
  simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hfinal

private lemma tendsto_abs_angleLift_of_rot {g : E2 → E2} {V : Set E2} {x : ℝ → E2} {θ_x : ℝ → ℝ}
    {a b : ℝ} (hb : b ≠ 0) (hx : ODE.IsGlobalForwardODESol g V (x 0) x)
    (hx_ne : ∀ t ≥ 0, x t ≠ 0) (hθ_x : IsAngleLiftOn x θ_x (Ici 0))
    (hrem_tend : Filter.Tendsto
      (fun t ↦ ‖g (x t) - Matrix.toEuclideanCLM (𝕜 := ℝ) !![a, -b; b, a] (x t)‖ / ‖x t‖)
      Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun t ↦ |θ_x t|) Filter.atTop Filter.atTop := by
  let L : E2 →L[ℝ] E2 := Matrix.toEuclideanCLM (𝕜 := ℝ) !![a, -b; b, a]
  let rem : E2 → E2 := fun y ↦ g y - L y
  let θ' : ℝ → ℝ := fun t ↦
    ((e2EquivComplex (x t)).re * (e2EquivComplex (g (x t))).im -
      (e2EquivComplex (x t)).im * (e2EquivComplex (g (x t))).re) / ‖x t‖ ^ 2
  have hθ_deriv : ∀ t > 0, HasDerivAt θ_x (θ' t) t := fun t ht ↦
    hasDerivAt_isAngleLiftOn (γ' := fun s ↦ g (x s)) hθ_x ht (hx.hasDerivAt ht)
  have hθ'_eq : ∀ t > 0, θ' t =
      b + (x t 0 * rem (x t) 1 - x t 1 * rem (x t) 0) / ‖x t‖ ^ 2 := fun t ht ↦ by
    have hg0_eq : g (x t) 0 = a * x t 0 - b * x t 1 + rem (x t) 0 := by
      have : L (x t) 0 = a * x t 0 - b * x t 1 := by
        simp [L]; dsimp [Matrix.vecHead, Matrix.vecTail]; ring
      dsimp [rem]; linarith
    have hg1_eq : g (x t) 1 = b * x t 0 + a * x t 1 + rem (x t) 1 := by
      have : L (x t) 1 = b * x t 0 + a * x t 1 := by
        simp [L]; dsimp [Matrix.vecHead, Matrix.vecTail]
      dsimp [rem]; linarith
    have hnsq_ne : ‖x t‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hx_ne t ht.le))
    dsimp [θ']; simp only [hg0_eq, hg1_eq]
    rw [show (x t 0 * (b * x t 0 + a * x t 1 + rem (x t) 1) -
        x t 1 * (a * x t 0 - b * x t 1 + rem (x t) 0)) =
        b * (x t 0 ^ 2 + x t 1 ^ 2) + (x t 0 * rem (x t) 1 - x t 1 * rem (x t) 0) by ring,
      ← norm_sq_e2, add_div, mul_div_cancel_right₀ _ hnsq_ne]
  have herr_bd : ∀ t > 0,
      |(x t 0 * rem (x t) 1 - x t 1 * rem (x t) 0) / ‖x t‖ ^ 2| ≤
        2 * (‖rem (x t)‖ / ‖x t‖) := fun t ht ↦ by
    have hnx_pos : 0 < ‖x t‖ := norm_pos_iff.mpr (hx_ne t ht.le)
    have h1 : |x t 0 * rem (x t) 1| ≤ ‖x t‖ * ‖rem (x t)‖ := by
      rw [abs_mul]; exact mul_le_mul (PiLp.norm_apply_le (x t) (0 : Fin 2))
        (PiLp.norm_apply_le (rem (x t)) (1 : Fin 2)) (abs_nonneg _) hnx_pos.le
    have h2 : |x t 1 * rem (x t) 0| ≤ ‖x t‖ * ‖rem (x t)‖ := by
      rw [abs_mul]; exact mul_le_mul (PiLp.norm_apply_le (x t) (1 : Fin 2))
        (PiLp.norm_apply_le (rem (x t)) (0 : Fin 2)) (abs_nonneg _) hnx_pos.le
    have ha1 : |x t 0 * rem (x t) 1 - x t 1 * rem (x t) 0| ≤ 2 * ‖x t‖ * ‖rem (x t)‖ := by
      linarith [abs_sub (x t 0 * rem (x t) 1) (x t 1 * rem (x t) 0)]
    rw [abs_div, abs_of_pos (sq_pos_of_pos hnx_pos)]
    calc |x t 0 * rem (x t) 1 - x t 1 * rem (x t) 0| / ‖x t‖ ^ 2
        ≤ (2 * ‖x t‖ * ‖rem (x t)‖) / ‖x t‖ ^ 2 := div_le_div_of_nonneg_right ha1 (sq_nonneg _)
      _ = 2 * (‖rem (x t)‖ / ‖x t‖) := by field_simp [hnx_pos.ne']
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hrem_tend (|b| / 4) (by positivity)
  let T : ℝ := max T₀ 1
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hrem_T : ∀ t ≥ T, 2 * (‖rem (x t)‖ / ‖x t‖) ≤ |b| / 2 := fun t ht ↦ by
    have hdist := hT₀ t ((le_max_left T₀ 1).trans ht)
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))] at hdist; linarith
  have hlinear : ∀ {φ φ' : ℝ → ℝ} {c : ℝ}, 0 < c → ContinuousOn φ (Ici T) →
      (∀ t > T, HasDerivAt φ (φ' t) t) → (∀ t > T, c ≤ φ' t) →
      Filter.Tendsto (fun t ↦ |φ t|) Filter.atTop Filter.atTop := by
    intro φ φ' c hc hφ_cont hφ_d hφ_ge
    rw [Filter.tendsto_atTop_atTop]; intro C
    refine ⟨T + 1 + max ((C - φ T) / c) 0, fun t ht ↦ ?_⟩
    have hTt : T < t := by linarith [le_max_right ((C - φ T) / c) 0]
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope φ φ' hTt
      (hφ_cont.mono fun u hu ↦ hu.1) (fun u hu ↦ hφ_d u hu.1)
    have hmul := (le_div_iff₀ (sub_pos.mpr hTt)).mp (hξ_eq.symm ▸ hφ_ge ξ hξ.1)
    have hmul2 := mul_le_mul_of_nonneg_left
      (by linarith [le_max_left ((C - φ T) / c) 0] : (C - φ T) / c ≤ t - T) hc.le
    rw [mul_div_cancel₀ _ hc.ne'] at hmul2
    exact (by linarith : C ≤ φ t).trans (le_abs_self _)
  rcases lt_or_gt_of_ne hb with hb_neg | hb_pos
  · simpa only [abs_neg] using hlinear (φ := fun t ↦ -θ_x t) (φ' := fun t ↦ -θ' t)
      (half_pos (neg_pos.mpr hb_neg)) (hθ_x.continuousOn.mono (Ici_subset_Ici.mpr hT_pos.le)).neg
      (fun t ht ↦ (hθ_deriv t (hT_pos.trans ht)).neg) (fun t ht ↦ by
        have ht0 := hT_pos.trans ht; have := abs_le.mp (herr_bd t ht0)
        have h3 := hrem_T t ht.le; rw [abs_of_neg hb_neg] at h3; linarith [hθ'_eq t ht0])
  · exact hlinear (φ := θ_x) (φ' := θ') (half_pos hb_pos)
      (hθ_x.continuousOn.mono (Ici_subset_Ici.mpr hT_pos.le))
      (fun t ht ↦ hθ_deriv t (hT_pos.trans ht)) (fun t ht ↦ by
        have ht0 := hT_pos.trans ht; have := abs_le.mp (herr_bd t ht0)
        have h3 := hrem_T t ht.le; rw [abs_of_pos hb_pos] at h3; linarith [hθ'_eq t ht0])

private lemma isAttractingFocus_of_rot_neg {g : E2 → E2} {V : Set E2} {a b : ℝ}
    (hV : IsOpen V) (h0V : (0 : E2) ∈ V) (hg_c1 : ContDiffOn ℝ 1 g V)
    (hg0 : g 0 = 0) (hg' : HasFDerivAt g (Matrix.toEuclideanCLM (𝕜 := ℝ) !![a, -b; b, a]) 0)
    (ha : a < 0) (hb : b ≠ 0) :
    IsAttractingFocus g V 0 := by
  let D : Matrix (Fin 2) (Fin 2) ℝ := !![a, -b; b, a]
  let L : E2 →L[ℝ] E2 := Matrix.toEuclideanCLM (𝕜 := ℝ) D
  have hinner : ∀ v : E2, inner ℝ v (L v) ≤ -(-a) * ‖v‖ ^ 2 := fun v ↦ by
    rw [inner_e2_eq, Matrix.toEuclideanCLM_apply_apply, Matrix.toEuclideanCLM_apply_apply,
      norm_sq_e2]
    simp only [Fin.sum_univ_two, Fin.isValue, D, Matrix.of_apply, cons_val_zero, cons_val_one,
      cons_val_fin_one]
    linarith
  have hattr : IsAttractingEquilibrium g V 0 :=
    isAttractingEquilibrium_of_inner_le hV h0V hg_c1 hg0 hg' (neg_pos.mpr ha) hinner
  refine ⟨hattr, ?_⟩
  rcases hattr with ⟨_, _, _, r, hr, hball, hglobal⟩
  refine ⟨r, hr, hball, fun x₀ hx₀ hx₀_ne x hx ↦ ?_⟩
  obtain ⟨htend, hne_all⟩ := (hglobal x₀ hx₀).2 x hx
  have hx_ne : ∀ t ≥ 0, x t ≠ 0 := fun t ht ↦ (hne_all hx₀_ne t ht).1
  have hgx_ne : ∀ t ≥ 0, g (x t) ≠ 0 := fun t ht ↦ (hne_all hx₀_ne t ht).2
  obtain ⟨θ_x, hθ_x⟩ := exists_isAngleLiftOn_Ici hx.continuousOn hx_ne
  obtain ⟨θ_g, hθ_g⟩ := exists_isAngleLiftOn_Ici
    (hg_c1.continuousOn.comp hx.continuousOn fun t ht ↦ hx.mem_domain ht) hgx_ne
  let z₀ : ℂ := ⟨a, b⟩
  have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ hb (by simpa [z₀] using congrArg Complex.im h0)
  have hz₀_norm : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀_ne
  let α₀ : ℝ := Complex.arg z₀
  have hLz : ∀ v : E2, e2EquivComplex (L v) = z₀ * e2EquivComplex v :=
    e2EquivComplex_rotMatrix a b
  have hL_norm : ∀ v : E2, ‖L v‖ = ‖z₀‖ * ‖v‖ := fun v ↦ by
    rw [← e2EquivComplex.norm_map, hLz v, norm_mul, e2EquivComplex.norm_map]
  have hLx_lift : IsAngleLiftOn (fun t ↦ L (x t)) (fun t ↦ θ_x t + α₀) (Ici 0) := by
    refine ⟨hθ_x.continuousOn.add continuousOn_const, fun t ht ↦ ?_⟩
    have hLne : L (x t) ≠ 0 := by
      rw [← norm_ne_zero_iff, hL_norm]
      exact mul_ne_zero hz₀_norm.ne' (norm_ne_zero_iff.mpr (hx_ne t ht))
    refine ⟨hLne, ?_⟩
    have hx_eq := (e2EquivComplex_unitDir_eq_exp_iff (hx_ne t ht) (θ_x t)).mp (hθ_x.exp_eq ht)
    have hz_eq : z₀ = (‖z₀‖ : ℂ) * Complex.exp ((α₀ : ℂ) * Complex.I) :=
      (Complex.norm_mul_exp_arg_mul_I z₀).symm
    have hnum : e2EquivComplex (L (x t)) =
        ((‖z₀‖ * ‖x t‖ : ℝ) : ℂ) * Complex.exp (((θ_x t + α₀ : ℝ) : ℂ) * Complex.I) := by
      calc e2EquivComplex (L (x t)) = z₀ * e2EquivComplex (x t) := hLz (x t)
        _ = ((‖z₀‖ : ℂ) * Complex.exp ((α₀ : ℂ) * Complex.I)) *
              ((‖x t‖ : ℂ) * Complex.exp ((θ_x t : ℂ) * Complex.I)) :=
            congrArg₂ (· * ·) hz_eq hx_eq
        _ = ((‖z₀‖ * ‖x t‖ : ℝ) : ℂ) * Complex.exp (((θ_x t + α₀ : ℝ) : ℂ) * Complex.I) := by
            rw [Complex.ofReal_mul, Complex.ofReal_add, add_mul, Complex.exp_add]
            ring
    rw [e2EquivComplex_unitDir, hnum, hL_norm, mul_div_cancel_left₀ _
      (Complex.ofReal_ne_zero.mpr (mul_ne_zero hz₀_norm.ne' (norm_ne_zero_iff.mpr (hx_ne t ht))))]
  have hrem_tend := tendsto_norm_rem_div_zero hg0 hg' htend hx_ne
  have hθ_x_tend := tendsto_abs_angleLift_of_rot hb (hx.apply_zero ▸ hx) hx_ne hθ_x hrem_tend
  have hL_tend : Filter.Tendsto (fun t ↦ |θ_x t + α₀|) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop] at hθ_x_tend ⊢; intro C
    obtain ⟨N, hN⟩ := hθ_x_tend (C + |α₀|)
    refine ⟨N, fun t ht ↦ ?_⟩
    have htri := abs_add_le (θ_x t + α₀) (-α₀)
    rw [add_neg_cancel_right, abs_neg] at htri; linarith [hN t ht]
  exact ⟨θ_g, hθ_g, (tendsto_abs_angleLift_iff_of_tendsto_unitDir_sub hLx_lift hθ_g
    ((tendsto_unitDir_sub_of_rot_rem hz₀_norm hL_norm hx_ne hrem_tend).congr
      fun t ↦ norm_sub_rev _ _)).mp hL_tend⟩

private theorem theorem_1_iii_neg {f : E2 → E2} {U : Set E2} {p : E2} {lam₁ lam₂ : ℂ}
    (hU : IsOpen U) (hp : p ∈ U) (hf : ContDiffOn ℝ 1 f U) (hfp : IsEquilibrium f p)
    (heig : HasEigenvalues (jacobianMatrix f p) lam₁ lam₂)
    (h1im : lam₁.im ≠ 0) (h1re : lam₁.re < 0) :
    IsAttractingFocus f U p := by
  obtain ⟨P, a, b, hP, hb, ha_eq, hconj⟩ :=
    exists_conj_rot_of_hasEigenvalues_nonreal (jacobianMatrix f p) heig h1im
  obtain ⟨hV, h0V, hg_c1, hg0, hg'⟩ := conj_prep hU hp hf hfp P !![a, -b; b, a] hP hconj
  rw [← isAttractingFocus_conj_iff (Matrix.toEuclideanCLE P hP)]
  exact isAttractingFocus_of_rot_neg hV h0V hg_c1 hg0 hg' (ha_eq ▸ h1re) hb

/-- **Poincaré's criterion (non-real eigenvalues with nonzero real part)**: for a `C¹` planar system
at an equilibrium `p` whose Jacobian has non-real eigenvalues with nonzero real part, `p` is a
focus. -/
theorem theorem_1_iii {f : E2 → E2} {U : Set E2} {p : E2} {lam₁ lam₂ : ℂ}
    (hU : IsOpen U) (hp : p ∈ U) (hf : ContDiffOn ℝ 1 f U) (hfp : IsEquilibrium f p)
    (heig : HasEigenvalues (jacobianMatrix f p) lam₁ lam₂) :
    HasNonRealNonzeroReEigs lam₁ lam₂ → IsFocus f U p := by
  rintro ⟨h1im, _, h1re, _⟩
  rcases lt_or_gt_of_ne h1re with hneg | hpos
  · exact Or.inl (theorem_1_iii_neg hU hp hf hfp heig h1im hneg)
  · rw [← isFocus_neg_iff]
    exact Or.inl (theorem_1_iii_neg (lam₁ := -lam₁) (lam₂ := -lam₂) hU hp hf.neg
      (by rw [isEquilibrium_iff, Pi.neg_apply, isEquilibrium_iff.mp hfp, neg_zero])
      (by rw [jacobianMatrix_neg]; exact hasEigenvalues_neg heig) (by simp [h1im]) (by simp [hpos]))


end Papers.arxiv_2503_04109

end
