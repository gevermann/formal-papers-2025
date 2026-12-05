module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqia Wu, Pengcheng Wu, Yaohua Hu, Shaohua
   Pan, Xiaoqi Yang, "A Globalized Semismooth Newton Method for Prox-regular Optimization
   Problems", arXiv:2509.05765, https://arxiv.org/abs/2509.05765v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05765.SuperlinearRate

import PaperLib.Optimization.VariationalAnalysis.ProxRegularity

/-!
# Joint Non-Vacuity Witness for Local Superlinear Convergence

Constructs a non-degenerate sparse composite optimization instance on `ℝ²` (`f(u) = ½ ‖u‖²`,
`g(u) = ‖u‖₀`, non-stationary initial iterate `y⁰ ≠ x*`) jointly satisfying `IsCompositeRegular`,
`IsProxRegularObjective`, `IsPGSSNRun`, `IsClusterProxModulusBounded`,
`IsLocalConvergenceRegime`, conditions `(C1)`–`(C3)`, and all conclusions of Theorem 5.1
(`superlinear_convergence_of_localRegime`), under standard Lean axioms.

## Main declarations

- `exists_joint_nonvacuous_superlinear_witness`: joint intended-domain non-vacuity witness for
  Section 5.
-/

public section

namespace Papers.arxiv_2509_05765

open Filter Set VariationalAnalysis
open scoped Topology ENNReal NNReal RealInnerProductSpace

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

section JointWitness

private noncomputable def g2Zero (u : EuclideanSpace ℝ (Fin 2)) : EReal :=
  (((if u 0 = 0 then (0 : ℝ) else 1) + (if u 1 = 0 then (0 : ℝ) else 1) : ℝ) : EReal)

private lemma g2Zero_nonneg (u : EuclideanSpace ℝ (Fin 2)) : (0 : EReal) ≤ g2Zero u :=
  EReal.coe_nonneg.2 (add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))

private lemma g2Zero_lsc : LowerSemicontinuous g2Zero := by
  let ind : ℝ → ℝ := Set.indicator {t : ℝ | t ≠ 0} fun _ ↦ (1 : ℝ)
  have hind : LowerSemicontinuous ind := isOpen_ne.lowerSemicontinuous_indicator zero_le_one
  have hind_eq : ∀ r : ℝ, ind r = if r = 0 then 0 else 1 := fun r ↦ by
    dsimp only [ind]; rw [Set.indicator_apply]; by_cases hr : r = 0 <;> simp [hr]
  have hsum : LowerSemicontinuous fun u : EuclideanSpace ℝ (Fin 2) ↦
      ind (u 0) + ind (u 1) :=
    (hind.comp (EuclideanSpace.proj 0).continuous).add
      (hind.comp (EuclideanSpace.proj 1).continuous)
  have heq : g2Zero = fun u ↦ ((ind (u 0) + ind (u 1) : ℝ) : EReal) := by
    funext u; simp only [g2Zero, hind_eq]
  rw [heq]
  exact continuous_coe_real_ereal.comp_lowerSemicontinuous hsum EReal.coe_strictMono.monotone

private lemma g2Zero_innerFrechet_zero_coord {u d : EuclideanSpace ℝ (Fin 2)}
    (hd : d ∈ innerFrechetSubdiff g2Zero u) {i : Fin 2} (hui : u i ≠ 0) : d i = 0 := by
  rw [mem_innerFrechetSubdiff_iff_exists_pos] at hd
  by_contra hne
  let η : ℝ := |d i| / 2
  have hη : 0 < η := half_pos (abs_pos.2 hne)
  obtain ⟨δ, hδ, hball⟩ := hd.2.2 η hη
  let t : ℝ := min δ |u i| / 2
  have ht_pos : 0 < t := half_pos (lt_min hδ (abs_pos.2 hui))
  have ht_lt_δ : t < δ := (half_lt_self (lt_min hδ (abs_pos.2 hui))).trans_le (min_le_left _ _)
  have ht_lt_ui : t < |u i| :=
    (half_lt_self (lt_min hδ (abs_pos.2 hui))).trans_le (min_le_right _ _)
  have hstep : ∀ s : ℝ, s = 1 ∨ s = -1 → s * d i ≤ η := fun s hs ↦ by
    let y : EuclideanSpace ℝ (Fin 2) := u + (s * t) • EuclideanSpace.single i 1
    have hdiff : y - u = (s * t) • EuclideanSpace.single i 1 := add_sub_cancel_left _ _
    have hnorm_y : ‖y - u‖ = t := by
      rw [hdiff, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_mul]
      rcases hs with rfl | rfl <;> simp [abs_of_pos ht_pos]
    have hy_ne : y i ≠ 0 := by
      have hsub : |y i - u i| = t := by
        rw [show y i - u i = s * t by simp [y]]
        rcases hs with rfl | rfl <;> simp [abs_of_pos ht_pos]
      intro hy0; rw [hy0, zero_sub, abs_neg] at hsub; linarith
    have hc_eq : ∀ j : Fin 2,
        (if y j = 0 then (0 : ℝ) else 1) = if u j = 0 then 0 else 1 := fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp [hui, hy_ne]
      · rw [show y j = u j by simp [y, hj]]
    have hg_eq : g2Zero y = ((g2Zero u).toReal : EReal) := by
      dsimp only [g2Zero]; rw [EReal.toReal_coe, hc_eq 0, hc_eq 1]
    have hle := hball y (hnorm_y.symm ▸ ht_lt_δ)
    rw [hg_eq, EReal.coe_le_coe_iff, hnorm_y, hdiff, real_inner_smul_right,
      EuclideanSpace.inner_single_right] at hle
    simp only [starRingEnd_apply, star_trivial, one_mul] at hle
    exact le_of_mul_le_mul_left (by linarith : t * (s * d i) ≤ t * η) ht_pos
  have habs : |d i| ≤ η := abs_le.2 ⟨by linarith [hstep (-1) (Or.inr rfl)],
    by linarith [hstep 1 (Or.inl rfl)]⟩
  dsimp only [η] at habs; linarith [abs_pos.2 hne]

private lemma g2Zero_isProxRegularAt (u : EuclideanSpace ℝ (Fin 2)) :
    IsProxRegularAt g2Zero u := by
  refine ⟨g2Zero_lsc.isLocallyLowerSemicontinuousAt (EReal.coe_ne_bot _) (EReal.coe_ne_top _),
    fun vBar hvBar ↦ ⟨g2Zero_lsc.isLocallyLowerSemicontinuousAt (EReal.coe_ne_bot _)
      (EReal.coe_ne_top _), hvBar, ?_⟩⟩
  let r_u : ℝ := min (if u 0 = 0 then 1 else |u 0| / 2) (if u 1 = 0 then 1 else |u 1| / 2)
  have hr_u : 0 < r_u := lt_min (by split_ifs <;> positivity) (by split_ifs <;> positivity)
  let ε : ℝ := min (1 / 2) (min r_u (1 / (2 * (‖vBar‖ + 1))))
  have hε : 0 < ε := lt_min (by norm_num) (lt_min hr_u (by positivity))
  refine ⟨ε, hε, 0, le_rfl, fun z hz z' hz' hgz v ⟨hv_lim, hv_ball⟩ ↦ ?_⟩
  have hne_pres : ∀ w ∈ Metric.closedBall u ε, ∀ i : Fin 2, u i ≠ 0 → w i ≠ 0 :=
    fun w hw i hui hw0 ↦ by
      have hcoord : |w i - u i| ≤ ε :=
        (PiLp.norm_apply_le (w - u) i).trans ((dist_eq_norm w u) ▸ Metric.mem_closedBall.1 hw)
      have hle_ui : ε ≤ |u i| / 2 := (min_le_right _ _).trans ((min_le_left _ _).trans (by
        fin_cases i <;> dsimp at hui
        · exact (min_le_left _ _).trans (by split_ifs <;> [exact absurd ‹_› hui; exact le_rfl])
        · exact (min_le_right _ _).trans (by split_ifs <;> [exact absurd ‹_› hui; exact le_rfl])))
      rw [hw0, zero_sub, abs_neg] at hcoord; linarith [abs_pos.2 hui]
  have hc_le : ∀ w₁ w₂ : EuclideanSpace ℝ (Fin 2),
      (∀ j : Fin 2, w₁ j ≠ 0 → w₂ j ≠ 0) → ∀ j : Fin 2,
      (if w₁ j = 0 then (0 : ℝ) else 1) ≤ (if w₂ j = 0 then 0 else 1) := by
    intro w₁ w₂ h j; by_cases h1 : w₁ j = 0 <;> [simp [h1]; simp [h1, h j h1]]
    split_ifs <;> norm_num
  have hzero_eq : ∀ i : Fin 2, z i = 0 ↔ u i = 0 := fun i ↦
    ⟨fun hzi ↦ by_contra fun hui ↦ hne_pres z hz i hui hzi, fun hui ↦ by_contra fun hzi ↦ by
      dsimp only [g2Zero] at hgz
      rw [EReal.toReal_coe, EReal.coe_le_coe_iff] at hgz
      have hle_eps : (if z 0 = 0 then (0 : ℝ) else 1) + (if z 1 = 0 then 0 else 1) ≤
          (if u 0 = 0 then (0 : ℝ) else 1) + (if u 1 = 0 then 0 else 1) + 1 / 2 :=
        hgz.trans (add_le_add_right (min_le_left _ _) _)
      have hc0 := hc_le u z (hne_pres z hz) 0
      have hc1 := hc_le u z (hne_pres z hz) 1
      fin_cases i <;> dsimp at hui hzi
      · simp [hui, hzi] at hle_eps; linarith [hc1]
      · simp [hui, hzi] at hle_eps; linarith [hc0]⟩
  have hv_zero : ∀ i : Fin 2, z i ≠ 0 → v i = 0 := fun i hzi ↦ by
    obtain ⟨_, _, seq_u, seq_d, hd_mem, hu_lim, _, hd_lim⟩ :=
      mem_innerLimitingSubdiff_iff_exists_seq.1 hv_lim
    have hev0 : ∀ᶠ k in atTop, seq_d k i = 0 :=
      (((EuclideanSpace.proj i).continuous.tendsto z).comp hu_lim |>.eventually
        (isOpen_ne.mem_nhds hzi)).mono fun k hk ↦ g2Zero_innerFrechet_zero_coord (hd_mem k) hk
    exact tendsto_nhds_unique (((EuclideanSpace.proj i).continuous.tendsto v).comp hd_lim)
      (tendsto_const_nhds.congr' (hev0.mono fun _ h ↦ h.symm))
  dsimp only [g2Zero]; rw [zero_div, zero_mul, sub_zero, EReal.coe_le_coe_iff, EReal.toReal_coe]
  by_cases hjump : ∃ i : Fin 2, z i = 0 ∧ z' i ≠ 0
  · obtain ⟨i, hzi, hz'i⟩ := hjump
    have hcz : ∀ j : Fin 2, (if z j = 0 then (0 : ℝ) else 1) ≤ if z' j = 0 then 0 else 1 :=
      hc_le z z' fun j hzj ↦ hne_pres z' hz' j (mt (hzero_eq j).2 hzj)
    have hjump_real : (if z 0 = 0 then (0 : ℝ) else 1) + (if z 1 = 0 then 0 else 1) + 1 ≤
        (if z' 0 = 0 then (0 : ℝ) else 1) + (if z' 1 = 0 then 0 else 1) := by
      have hc0 := hcz 0; have hc1 := hcz 1
      fin_cases i <;> dsimp at hzi hz'i
      · simp [hzi, hz'i]; linarith [hc1]
      · simp [hzi, hz'i]; linarith [hc0]
    have hv_bd : ‖v‖ ≤ ‖vBar‖ + 1 := by
      have h1 : ‖v - vBar‖ ≤ ε := (dist_eq_norm v vBar) ▸ Metric.mem_closedBall.1 hv_ball
      linarith [norm_sub_norm_le v vBar, (min_le_left _ _ : ε ≤ 1 / 2)]
    have hzz_bd : ‖z' - z‖ ≤ 2 * ε := by
      have h1 : ‖z' - u‖ ≤ ε := (dist_eq_norm z' u) ▸ Metric.mem_closedBall.1 hz'
      have h2 : ‖z - u‖ ≤ ε := (dist_eq_norm z u) ▸ Metric.mem_closedBall.1 hz
      exact (show z' - z = (z' - u) - (z - u) by abel) ▸ (norm_sub_le _ _).trans (by linarith)
    have hinner_bd : ⟪v, z' - z⟫ ≤ 1 := calc
      ⟪v, z' - z⟫ ≤ ‖v‖ * ‖z' - z‖ := real_inner_le_norm _ _
      _ ≤ (‖vBar‖ + 1) * (2 * ε) := mul_le_mul hv_bd hzz_bd (norm_nonneg _) (by positivity)
      _ ≤ (‖vBar‖ + 1) * (2 * (1 / (2 * (‖vBar‖ + 1)))) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) zero_le_two)
          (by positivity)
      _ = 1 := by field_simp [show ‖vBar‖ + 1 ≠ 0 by positivity]
    linarith
  · push Not at hjump
    have hinner0 : ⟪v, z' - z⟫ = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      have hc : ∀ i : Fin 2, inner ℝ (v i) ((z' - z) i) = 0 := fun i ↦ by
        by_cases hzi : z i = 0
        · simp [PiLp.sub_apply, hzi, hjump i hzi]
        · simp [hv_zero i hzi]
      rw [hc 0, hc 1, add_zero]
    have heq_c : ∀ i : Fin 2, (if z' i = 0 then (0 : ℝ) else 1) = if z i = 0 then 0 else 1 :=
      fun i ↦ by
        by_cases hzi : z i = 0
        · simp [hzi, hjump i hzi]
        · simp [hzi, hne_pres z' hz' i (mt (hzero_eq i).2 hzi)]
    rw [hinner0, heq_c 0, heq_c 1, add_zero]

private lemma highOrderProxOp_g2Zero_eq_singleton {γ : ℝ} (hγ : 0 < γ)
    {w : EuclideanSpace ℝ (Fin 2)} (hw : ‖w‖ ^ 2 < 2 * γ) :
    highOrderProxOp g2Zero 2 γ w = {0} := by
  have hnorm2 : ∀ z : EuclideanSpace ℝ (Fin 2), ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := fun z ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hw0 : (w 0) ^ 2 < 2 * γ := by nlinarith [hnorm2 w, sq_nonneg (w 1)]
  have hw1 : (w 1) ^ 2 < 2 * γ := by nlinarith [hnorm2 w, sq_nonneg (w 0)]
  have hterm : ∀ i : Fin 2, ∀ z : EuclideanSpace ℝ (Fin 2),
      (w i) ^ 2 / (2 * γ) ≤ (if z i = 0 then (0 : ℝ) else 1) + (w i - z i) ^ 2 / (2 * γ) ∧
      (z i ≠ 0 → (w i) ^ 2 / (2 * γ) <
        (if z i = 0 then (0 : ℝ) else 1) + (w i - z i) ^ 2 / (2 * γ)) := fun i z ↦ by
    by_cases hzi : z i = 0
    · simp [hzi]
    · have hlt : (w i) ^ 2 / (2 * γ) < 1 := (div_lt_one (by positivity)).2 (by
        fin_cases i <;> [exact hw0; exact hw1])
      have hnn : 0 ≤ (w i - z i) ^ 2 / (2 * γ) := by positivity
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hzi]
      exact ⟨by linarith, fun _ ↦ by linarith⟩
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ highOrderProxOp g2Zero 2 γ w := by
    apply mem_highOrderProxOp_of_isMinOn
    · rw [highOrderProxObj_apply]
      exact EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, EReal.coe_ne_bot _⟩
    · rw [highOrderProxObj_apply]
      exact EReal.add_ne_top (EReal.coe_ne_top _) (EReal.coe_ne_top _)
    · refine isMinOn_univ_iff.2 fun z ↦ ?_
      simp only [highOrderProxObj_apply, Real.rpow_two, g2Zero, sub_zero, hnorm2, PiLp.sub_apply,
        PiLp.zero_apply, ↓reduceIte, add_zero, zero_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      have h0 := (hterm 0 z).1; have h1 := (hterm 1 z).1
      rw [add_div, add_div]; linarith
  ext z; rw [Set.mem_singleton_iff]
  refine ⟨fun hz ↦ by_contra fun hne ↦ ?_, fun hz ↦ hz ▸ h0_mem⟩
  have hmin := isMinOn_univ_iff.1 (isMinOn_highOrderProxObj_of_mem_highOrderProxOp hz) 0
  simp only [highOrderProxObj_apply, Real.rpow_two, g2Zero, sub_zero, hnorm2, PiLp.sub_apply,
    PiLp.zero_apply, ↓reduceIte, add_zero, zero_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin
  have hcoord_ne : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
    by_contra h0; push Not at h0; exact hne (by ext i; fin_cases i <;> simp [h0])
  rw [add_div, add_div] at hmin
  rcases hcoord_ne with h0 | h1
  · linarith [(hterm 0 z).2 h0, (hterm 1 z).1]
  · linarith [(hterm 0 z).1, (hterm 1 z).2 h1]

/-- Joint intended-domain non-vacuity witness on `ℝ²`: a non-degenerate sparse quadratic
composite problem (`f(u) = ½ ‖u‖²`, `g(u) = ‖u‖₀`) with non-stationary initialization `y⁰ ≠ x*`
jointly satisfying `IsCompositeRegular`, `IsProxRegularObjective`, `IsPGSSNRun`,
`IsClusterProxModulusBounded`, `IsLocalConvergenceRegime`, `(C1)`–`(C3)`, and all conclusions
of `superlinear_convergence_of_localRegime`. -/
theorem exists_joint_nonvacuous_superlinear_witness :
    ∃ (O : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : EuclideanSpace ℝ (Fin 2) → EReal)
      (β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh L₂ : ℝ)
      (x y d : ℕ → EuclideanSpace ℝ (Fin 2)) (γ γTilde σ ς : ℕ → ℝ)
      (H : ℕ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (m l : ℕ → ℕ)
      (xStar : EuclideanSpace ℝ (Fin 2)),
      y 0 ≠ xStar ∧
      IsCompositeRegular O f g L L₂ ∧ IsProxRegularObjective g L ∧
      IsPGSSNRun O f g β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh
        x y d γ γTilde σ ς H m l ∧
      IsClusterProxModulusBounded f g lTilde x ∧
      IsLocalConvergenceRegime O f g lTilde x xStar ∧
      HasCalmGenHessian O f g lTilde τ xStar ∧
      HasPosSemidefGenHessian f g lTilde xStar ∧
      HasOrderSemismoothResidual O f g lTilde τ xStar ∧
      ((∃ cTilde₁ > (0 : ℝ), ∀ᶠ k in atTop,
          ‖d k‖ ≤ cTilde₁ * Metric.infDist (x k) (stationarySetStar f g lTilde)) ∧
       (∃ cTilde > (0 : ℝ), ∀ᶠ k in atTop,
          Metric.infDist (x k + d k) (stationarySetStar f g lTilde) ≤
            cTilde * Metric.infDist (x k) (stationarySetStar f g lTilde) ^ (1 + τ)) ∧
       IsSuperlinearDirectionSeq x d (stationarySetStar f g lTilde) ∧
       (∃ kBar : ℕ, ∀ k > kBar, l k = 0 ∧ y (k + 1) = x k + d k) ∧
       (∃ cTilde₂ > (0 : ℝ), ∀ᶠ k in atTop,
          Metric.infDist (y (k + 1)) (stationarySetStar f g lTilde) ≤
            cTilde₂ * Metric.infDist (y k) (stationarySetStar f g lTilde) ^ (1 + τ))) := by
  let O : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2
  let y : ℕ → EuclideanSpace ℝ (Fin 2) := Nat.rec ((1 / 4 : ℝ) • EuclideanSpace.single 0 1)
    fun _ _ ↦ 0
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let d : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let H : ℕ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun _ ↦ ContinuousLinearMap.id ℝ _
  have hf_grad : ∀ u : EuclideanSpace ℝ (Fin 2), gradient f u = u := fun u ↦ by
    have h0 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2 + 0)
        (innerSL ℝ u) u :=
      (hasGradientAt_iff_hasFDerivAt.1 (TauCeti.hasGradientAt_mul_norm_sq_add 1 0 u)).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp)
    exact (hasGradientAt_iff_hasFDerivAt.2 (h0.congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ (add_zero _).symm))).gradient
  have hf_hess : ∀ u : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (gradient f) u = ContinuousLinearMap.id ℝ _ := fun u ↦ by
    rw [show gradient f = fun v ↦ v from funext hf_grad]; exact (hasFDerivAt_id u).fderiv
  have hg_prop : IsProperPotential g2Zero := ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hg0 : g2Zero 0 = 0 := by simp [g2Zero]
  have hreg : IsCompositeRegular O f g2Zero 1 0 := by
    rw [isCompositeRegular_iff]
    refine ⟨isOpen_univ, convex_univ, subset_univ _, zero_lt_one, le_rfl,
      fun u _ ↦ (contDiffAt_const.mul ((contDiffAt_id (𝕜 := ℝ)).norm_sq ℝ)).contDiffWithinAt,
      fun u _ v _ ↦ by rw [hf_grad, hf_grad, one_mul],
      fun u _ v _ ↦ by rw [hf_hess, hf_hess, sub_self, norm_zero, zero_mul],
      hg_prop, g2Zero_lsc, 0, fun u ↦ by
        rw [compositeObj_apply]; exact add_nonneg (EReal.coe_nonneg.2 (by positivity))
          (g2Zero_nonneg u)⟩
  have hthresh : highOrderProxThreshold g2Zero 2 = ⊤ :=
    highOrderProxThreshold_eq_top_of_bddBelow (c := 0) two_pos g2Zero_nonneg
  have hprox : IsProxRegularObjective g2Zero 1 :=
    isProxRegularObjective_iff.2 ⟨fun u _ ↦ g2Zero_isProxRegularAt u, by rw [hthresh]; exact le_top⟩
  have hpg_half : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      pgMap f g2Zero (1 / 2) z = {0} := fun z hz ↦ by
    rw [pgMap_def]; dsimp only
    rw [hf_grad, show z - (1 / 2 : ℝ) • z = (1 / 2 : ℝ) • z by module]
    refine highOrderProxOp_g2Zero_eq_singleton (by norm_num) ?_
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]
    nlinarith [norm_nonneg z, show ‖z‖ < 1 by simpa [dist_zero_right] using Metric.mem_ball.1 hz]
  have hprox_half : ∀ w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2),
      highOrderProxOp g2Zero 2 (1 / 2) w = {0} := fun w hw ↦
    highOrderProxOp_g2Zero_eq_singleton (by norm_num)
      (by nlinarith [norm_nonneg w,
        show ‖w‖ < 1 / 2 by simpa [dist_zero_right] using Metric.mem_ball.1 hw])
  have hclarke_W0 : ∀ w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2),
      clarkeJacobian (proxSelection g2Zero (1 / 2)) w = {0} := fun w hw ↦ by
    have hconst : proxSelection g2Zero (1 / 2) =ᶠ[𝓝 w] fun _ ↦ (0 : EuclideanSpace ℝ (Fin 2)) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw) fun z hz ↦
        proxSelection_eq_of_eq_singleton (hprox_half z hz)
    exact ((hasStrictFDerivAt_const (0 : EuclideanSpace ℝ (Fin 2)) w).congr_of_eventuallyEq
      hconst.symm).clarkeJacobian_eq_singleton
  have hgen_id : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      fbeGenHessian f g2Zero (1 / 2) z = {ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))} :=
    fun z hz ↦ by
      have hw : z - (1 / 2 : ℝ) • gradient f z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2))
          (1 / 2) := by
        rw [hf_grad, Metric.mem_ball, dist_zero_right,
          show z - (1 / 2 : ℝ) • z = (1 / 2 : ℝ) • z by module, norm_smul,
          Real.norm_of_nonneg (by norm_num)]
        linarith [show ‖z‖ < 1 by simpa [dist_zero_right] using Metric.mem_ball.1 hz]
      ext M; rw [mem_fbeGenHessian_iff, Set.mem_singleton_iff]
      simp only [hclarke_W0 _ hw, Set.mem_singleton_iff, exists_eq_left,
        ContinuousLinearMap.zero_comp, sub_zero, ContinuousLinearMap.comp_id]
      constructor
      · rintro rfl; refine ContinuousLinearMap.ext fun v ↦ ?_
        simp only [smul_apply, ContinuousLinearMap.id_apply, hessianShift_apply, hf_hess]; module
      · rintro rfl; refine ContinuousLinearMap.ext fun v ↦ ?_
        simp only [smul_apply, ContinuousLinearMap.id_apply, hessianShift_apply, hf_hess]; module
  have hhalf : (2⁻¹ : ℝ) = 1 / 2 := by norm_num
  have hrun : IsPGSSNRun O f g2Zero (1 / 2) (1 / 2) 1 1 2 (1 / 4) (1 / 2) 1 2 1 2
      x y d (fun _ ↦ 2 / 3) (fun _ ↦ 1 / 2) (fun _ ↦ 1) (fun _ ↦ 1) H (fun _ ↦ 0)
      (fun _ ↦ 0) := by
    refine isPGSSNRun_iff.2 ⟨by rw [isPGSSNConstants_iff]; norm_num, fun k ↦ ?_⟩
    rw [isPGSSNStep_def]
    have hy_norm : ‖y k‖ ≤ 1 / 4 := by
      cases k with
      | zero => simp [y, norm_smul, PiLp.norm_single]
      | succ k' => simp [y]
    have hy_pg : (0 : EuclideanSpace ℝ (Fin 2)) ∈ pgMap f g2Zero (2 / 3) (y k) := by
      rw [mem_pgMap_iff, hf_grad, show y k - (2 / 3 : ℝ) • y k = (1 / 3 : ℝ) • y k by module]
      have hsq : ‖(1 / 3 : ℝ) • y k‖ ^ 2 < 2 * (2 / 3) := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]; nlinarith [norm_nonneg (y k)]
      rw [highOrderProxOp_g2Zero_eq_singleton (by norm_num) hsq]; exact Set.mem_singleton _
    have hy_prox : (0 : EuclideanSpace ℝ (Fin 2)) ∈
        highOrderProxOp g2Zero 2 (2 / 3) ((1 / 3 : ℝ) • y k) := by
      simpa [pgMap_def, hf_grad, show y k - (2 / 3 : ℝ) • y k = (1 / 3 : ℝ) • y k by module] using
        hy_pg
    have hfbe_y : (forwardBackwardEnvelope f g2Zero (2 / 3) (y k)).toReal =
        (1 / 4 : ℝ) * ‖y k‖ ^ 2 := by
      rw [forwardBackwardEnvelope_eq_add_highOrderMoreauEnv f g2Zero (by norm_num) (y k)]
      rw [EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _)
        (highOrderMoreauEnv_ne_top hg_prop _ _ _)
        (highOrderMoreauEnv_two_ne_bot hg_prop (by norm_num)
          (by rw [hthresh]; exact ENNReal.ofReal_lt_top) _),
        EReal.toReal_coe, hf_grad,
        show y k - (2 / 3 : ℝ) • y k = (1 / 3 : ℝ) • y k by module,
        toReal_highOrderMoreauEnv_eq_of_mem_highOrderProxOp hy_prox, hg0, EReal.toReal_zero,
        zero_add, sub_zero, norm_smul, Real.norm_of_nonneg (by norm_num), Real.rpow_two]
      dsimp [f]; ring
    have hloc0 : IsLocallySingleValuedLipschitzAt (pgMap f g2Zero (2⁻¹ * (1 / 2 : ℝ) ^ 0)) 0 :=
      isLocallySingleValuedLipschitzAt_iff.2 ⟨Metric.ball 0 1, Metric.ball_mem_nhds 0 zero_lt_one,
        0, fun _ ↦ 0, fun z hz ↦ by
          rw [show (2⁻¹ * (1 / 2 : ℝ) ^ 0 : ℝ) = 1 / 2 by norm_num]; exact hpg_half z hz,
        (LipschitzWith.const 0).lipschitzOnWith⟩
    have hsel0 : pgSelection f g2Zero (1 / 2) 0 = 0 :=
      pgSelection_eq_of_eq_singleton (hpg_half 0 (Metric.mem_ball_self zero_lt_one))
    have hres0 : pgResidual f g2Zero (1 / 2) 0 = 0 := by
      rw [pgResidual_def, hsel0, sub_zero, smul_zero]
    refine ⟨trivial, ⟨by norm_num, by norm_num⟩, hy_pg, ?_, by norm_num,
      ⟨hloc0, fun _ _ ↦ Nat.zero_le _⟩, ?_, ⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩,
      ?_, ?_, ?_, ?_⟩
    · simp only [x, compositeObj_apply, f, norm_zero, zero_pow two_ne_zero, mul_zero,
        EReal.coe_zero, zero_add, hg0, EReal.toReal_zero, zero_sub, norm_neg, hfbe_y]
      linarith
    · dsimp only [H, x]; rw [hgen_id 0 (Metric.mem_ball_self zero_lt_one)]
      exact Set.mem_singleton _
    · dsimp only [x, d]; rw [hres0, norm_zero, Real.zero_rpow (by norm_num), mul_zero]
      exact Metric.mem_closedBall_self le_rfl
    · refine isMinOn_iff.2 fun d' _ ↦ ?_
      dsimp only [x, d, H]
      rw [ssnSubproblemObj_zero, ssnSubproblemObj_def, hres0, norm_zero,
        Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0), zero_mul, zero_smul, add_zero, map_zero,
        inner_zero_left]
      simp only [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
      positivity
    · refine ⟨isSSNLineSearchAccepted_iff.2 ⟨trivial, ?_⟩, fun _ _ ↦ Nat.zero_le _⟩
      dsimp only [x, d]; rw [ssnTrialPoint_zero, hres0, add_zero, norm_zero, zero_pow two_ne_zero,
        mul_zero, sub_zero]
    · cases k <;> simp [y, x, d, ssnTrialPoint_zero]
  have hstat_eq : stationarySetStar f g2Zero 2 = {0} := by
    ext z; rw [mem_stationarySetStar_iff, Set.mem_singleton_iff]
    refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · rw [pgResidualSetStar_apply] at hz
      have hpg := (zero_mem_pgResidualSet_iff (by norm_num : (2⁻¹ : ℝ) ≠ 0)).1 hz
      have hmin := isMinOn_univ_iff.1 (isMinOn_highOrderProxObj_of_mem_highOrderProxOp
        (mem_pgMap_iff.1 hpg)) 0
      rw [hf_grad, show z - (2⁻¹ : ℝ) • z = (1 / 2 : ℝ) • z by module, highOrderProxObj_apply,
        highOrderProxObj_apply, Real.rpow_two, Real.rpow_two, hg0, zero_add, sub_zero,
        show (1 / 2 : ℝ) • z - z = -((1 / 2 : ℝ) • z) by module, norm_neg] at hmin
      dsimp only [g2Zero] at hmin; rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hmin
      have hle0 : (if z 0 = 0 then (0 : ℝ) else 1) + (if z 1 = 0 then 0 else 1) ≤ 0 := by linarith
      have h01 : z 0 = 0 ∧ z 1 = 0 := by
        by_cases h0 : z 0 = 0 <;> by_cases h1 : z 1 = 0 <;> simp [h0, h1] at hle0 ⊢ <;> linarith
      ext i; fin_cases i <;> simp [h01]
    · subst hz
      rw [pgResidualSetStar_apply, zero_mem_pgResidualSet_iff (by norm_num : (2⁻¹ : ℝ) ≠ 0),
        hhalf, hpg_half 0 (Metric.mem_ball_self zero_lt_one)]
      exact Set.mem_singleton _
  have hres_star_ball : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      pgResidualSetStar f g2Zero 2 z = {(2 : ℝ) • z} ∧ pgResidualStar f g2Zero 2 z = (2 : ℝ) • z :=
    fun z hz ↦ by
      have hpg : pgMap f g2Zero 2⁻¹ z = {0} := by rw [hhalf]; exact hpg_half z hz
      have hsel : pgSelection f g2Zero 2⁻¹ z = 0 := pgSelection_eq_of_eq_singleton hpg
      have hres : pgResidual f g2Zero 2⁻¹ z = (2 : ℝ) • z := by
        rw [pgResidual_def, hsel, sub_zero, inv_inv]
      refine ⟨?_, by simpa [pgResidualStar_apply] using hres⟩
      rw [pgResidualSetStar_apply, pgResidualSet_eq_singleton_pgResidual hpg, hres]
  have hmod : IsClusterProxModulusBounded f g2Zero 2 x := by
    rw [isClusterProxModulusBounded_iff_hasProxModulusLtAt_of_tendsto tendsto_const_nhds,
      hasProxModulusLtAt_iff]
    refine ⟨1 / 2, by norm_num, 0, by norm_num, fun z hz z' hz' hgz v ⟨_, hv_ball⟩ ↦ ?_⟩
    rw [hg0, EReal.toReal_zero, zero_add] at hgz
    have hgz0 : z = 0 := by
      have hle : (if z 0 = 0 then (0 : ℝ) else 1) + (if z 1 = 0 then 0 else 1) ≤ 1 / 2 :=
        EReal.coe_le_coe_iff.1 hgz
      have h01 : z 0 = 0 ∧ z 1 = 0 := by
        by_cases h0 : z 0 = 0 <;> by_cases h1 : z 1 = 0 <;> simp [h0, h1] at hle ⊢ <;>
          norm_num at hle
      ext i; fin_cases i <;> simp [h01]
    rw [hgz0, hg0, EReal.toReal_zero, zero_add, sub_zero, zero_div, zero_mul, sub_zero]
    by_cases hz'0 : z' = 0
    · simp [hz'0, hg0]
    · have hg_ge1 : (1 : EReal) ≤ g2Zero z' := by
        rw [← EReal.coe_one]; dsimp only [g2Zero]; rw [EReal.coe_le_coe_iff]
        by_cases h0 : z' 0 = 0 <;> by_cases h1 : z' 1 = 0
        · exact False.elim (hz'0 (by ext i; fin_cases i <;> simp [h0, h1]))
        all_goals simp [h0, h1]
      have hv_norm : ‖v‖ ≤ 1 / 2 := by
        simpa [hf_grad, dist_zero_right] using Metric.mem_closedBall.1 hv_ball
      have hz'_norm : ‖z'‖ ≤ 1 / 2 := by simpa [dist_zero_right] using Metric.mem_closedBall.1 hz'
      exact (EReal.coe_le_coe_iff.2 ((real_inner_le_norm v z').trans
        (by nlinarith [norm_nonneg v, norm_nonneg z']))).trans hg_ge1
  have hlocal : IsLocalConvergenceRegime O f g2Zero 2 x 0 := by
    rw [isLocalConvergenceRegime_iff]
    refine ⟨tendsto_const_nhds, by simp [hstat_eq], ?_, 1 / 2, by norm_num, 1 / 2, by norm_num,
      fun z ⟨hz, _⟩ _ ↦ ?_, 1 / 4, ⟨by norm_num, by norm_num⟩, fun z hz ↦ ?_⟩
    · refine Eventually.of_forall fun z ↦ ?_
      simp only [compositeObj_apply, f, norm_zero, zero_pow two_ne_zero, mul_zero, EReal.coe_zero,
        zero_add, hg0]
      exact add_nonneg (EReal.coe_nonneg.2 (by positivity)) (g2Zero_nonneg z)
    · have hzb : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
        Metric.closedBall_subset_ball (by norm_num) hz
      rw [(hres_star_ball z hzb).1, hstat_eq, Metric.infDist_singleton, Metric.infDist_singleton,
        dist_zero_right, dist_zero_left, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith
    · rw [hstat_eq, Set.mem_inter_iff, Set.mem_singleton_iff] at hz; rw [hz.2]
  have hc1 : HasCalmGenHessian O f g2Zero 2 (1 / 4) 0 := by
    rw [hasCalmGenHessian_iff]
    refine ⟨1 / 2, by norm_num, 1, zero_lt_one, 1, ⟨by norm_num, le_rfl⟩,
      fun z hz zBar hzBar M hM ↦ ?_⟩
    have hzb : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      Metric.closedBall_subset_ball (by norm_num) hz.1
    rw [mem_metricProjSet_iff, hstat_eq, Set.mem_singleton_iff] at hzBar
    rw [hhalf] at hM ⊢; rw [hgen_id z hzb, Set.mem_singleton_iff] at hM
    refine ⟨ContinuousLinearMap.id ℝ _, ?_, by rw [hM, sub_self, norm_zero]; positivity⟩
    rw [hzBar.1, hgen_id 0 (Metric.mem_ball_self zero_lt_one)]; exact Set.mem_singleton _
  have hc2 : HasPosSemidefGenHessian f g2Zero 2 0 := by
    rw [hasPosSemidefGenHessian_iff]
    refine ⟨1 / 2, by norm_num, fun z hz M hM v ↦ ?_⟩
    rw [hstat_eq, Set.mem_inter_iff, Set.mem_singleton_iff] at hz
    rw [hz.1, hhalf, hgen_id 0 (Metric.mem_ball_self zero_lt_one), Set.mem_singleton_iff] at hM
    rw [hM, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]; exact sq_nonneg _
  have hc3 : HasOrderSemismoothResidual O f g2Zero 2 (1 / 4) 0 := by
    rw [hasOrderSemismoothResidual_iff]
    refine ⟨1 / 2, by norm_num, 1, zero_lt_one, 1, ⟨by norm_num, le_rfl⟩,
      fun u hu v hv Ju hJu ↦ ?_⟩
    have hub : u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      Metric.closedBall_subset_ball (by norm_num) hu.1
    have hvb : v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      Metric.closedBall_subset_ball (by norm_num) hv.1
    have hlin_ev : pgResidualStar f g2Zero 2 =ᶠ[𝓝 u] fun z ↦ (2 : ℝ) • z :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hub) fun z hz ↦ (hres_star_ball z hz).2
    have hst := (((hasStrictFDerivAt_id u).const_smul (2 : ℝ)).congr_of_eventuallyEq
      hlin_ev.symm).clarkeJacobian_eq_singleton
    rw [hst, Set.mem_singleton_iff] at hJu
    rw [(hres_star_ball u hub).2, (hres_star_ball v hvb).2, hJu]
    have h0 : (2 : ℝ) • v - (2 : ℝ) • u - ((2 : ℝ) • ContinuousLinearMap.id ℝ _) (v - u) = 0 := by
      simp only [smul_apply, ContinuousLinearMap.id_apply]; module
    rw [h0, norm_zero]; positivity
  have hy0_ne : y 0 ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h0
    simp [y] at h
  exact ⟨O, f, g2Zero, 1 / 2, 1 / 2, 1, 1, 2, 1 / 4, 1 / 2, 1, 2, 1, 2, 0,
    x, y, d, fun _ ↦ 2 / 3, fun _ ↦ 1 / 2, fun _ ↦ 1, fun _ ↦ 1, H, fun _ ↦ 0, fun _ ↦ 0, 0,
    hy0_ne, hreg, hprox, hrun, hmod, hlocal, hc1, hc2, hc3,
    superlinear_convergence_of_localRegime hreg hprox hrun hmod hlocal hc1 hc2 hc3⟩

end JointWitness

end Papers.arxiv_2509_05765
