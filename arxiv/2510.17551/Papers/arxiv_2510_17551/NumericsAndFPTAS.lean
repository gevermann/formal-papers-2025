module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Marsh, "The Algorithmic Geometry
   of Decompression Schedules", arXiv:2510.17551, https://arxiv.org/abs/2510.17551. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17551.Model
public import Papers.arxiv_2510_17551.GasEnvelope
public import Papers.arxiv_2510_17551.GasPruning
public import Papers.arxiv_2510_17551.MarkovObstruction
public import Papers.arxiv_2510_17551.ProductGridDP
public import Papers.arxiv_2510_17551.BangBangAndGrid
public import Papers.arxiv_2510_17551.StopGrid

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numerical Methods, Nonexpansive Flows, and A-Priori Depth Snapping

First part of Section 7 of Benjamin Marsh, *The Algorithmic Geometry of Decompression Schedules*
(`arXiv:2510.17551`), under standard Lean axioms.

## Main declarations

* `tissueCoord_l1_nonexpansive`, `DecompressionModel.continuationFlow_l1_nonexpansive`,
  `DecompressionModel.holdFlow_l1_nonexpansive`, `DecompressionModel.transitFlow_l1_nonexpansive`,
  `MenuInstance.layerFlow_l1_nonexpansive`: `ℓ₁` nonexpansiveness of compartment and layered flows.
* `holdFlow_mem_boxCube`, `transitFlow_mem_boxCube`, `MenuInstance.layerFlow_mem_boxCube`,
  `MenuInstance.planTissueSeq_mem_boxCube`, `boxRBar`, `holdFlow_sub_l1_time_le`,
  `holdRunningRisk_sub_le`, `transitRunningRisk_sub_le`, `MenuInstance.layerRunningRisk_sub_le`:
  forward invariance of compact pressure hypercubes and time/pressure Lipschitz bounds.
* `DepthGrid`, `snapToDepthGrid`, `apriori_depth_snapping`: monotone floor depth-grid snapping
  within `ppO₂`/`END` feasibility cells, preserving exact transit time `z_start / ż_max` and
  bounding total risk perturbation by `L_stop * Δz * T_max` (`thm:apriori`, part (a)).

## Source correspondence

* `main.tex`: Section 7, lines 1550–1608 (`thm:apriori`, part (a)
  and flow/risk Lipschitz infrastructure; parts (b)–(d) and combined bounds are formalized in
  `DiscretizationError.lean`, and `thm:fixed-n-fptas` / `cor:cap-fptas` in
  `DiscretizationFPTAS.lean`).

## Formalization notes

None in this module.
-/

public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2510_17551

/-! ## `ℓ₁` Nonexpansiveness and Compact-Box Lipschitz Bounds -/

section NonexpansiveAndBox

variable {G : Type*}

private lemma tissueCoord_val (k p0 : ℝ) (q : ℝ → ℝ) (t : ℝ) : tissueCoord k p0 q t =
    Real.exp (-k * t) * p0 + k * ∫ s in (0 : ℝ)..t, Real.exp (-k * (t - s)) * q s := rfl

/-- Single-compartment `tissueCoord` is nonexpansive in initial pressure `p0` for `k, t ≥ 0`. -/
theorem tissueCoord_l1_nonexpansive {k p0 p0' t : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ t) (q : ℝ → ℝ) :
    |tissueCoord k p0 q t - tissueCoord k p0' q t| ≤ |p0 - p0'| := by
  simp only [tissueCoord_val, add_sub_add_right_eq_sub, ← mul_sub, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))

/-- `DecompressionModel.continuationFlow` is `ℓ₁`-nonexpansive in initial pressure for `t ≥ 0`. -/
theorem DecompressionModel.continuationFlow_l1_nonexpansive (m : DecompressionModel G)
    {q : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (P P' : EuclideanSpace ℝ (Fin m.n)) :
    ∑ i : Fin m.n, |m.continuationFlow q t P i - m.continuationFlow q t P' i| ≤
      ∑ i : Fin m.n, |P i - P' i| := Finset.sum_le_sum fun i _ => by
  rw [m.continuationFlow_apply, m.continuationFlow_apply]
  exact tissueCoord_l1_nonexpansive (m.rateConst_pos i).le ht q

/-- `DecompressionModel.holdFlow` is `ℓ₁`-nonexpansive in initial pressure for `tau ≥ 0`. -/
theorem DecompressionModel.holdFlow_l1_nonexpansive (m : DecompressionModel G) (z : ℝ) (g : G)
    {tau : ℝ} (htau : 0 ≤ tau) (P P' : EuclideanSpace ℝ (Fin m.n)) :
    ∑ i : Fin m.n, |m.holdFlow z g tau P i - m.holdFlow z g tau P' i| ≤
      ∑ i : Fin m.n, |P i - P' i| := m.continuationFlow_l1_nonexpansive htau P P'

/-- `DecompressionModel.transitFlow` is `ℓ₁`-nonexpansive in initial pressure for `z₂ ≤ z₁`. -/
theorem DecompressionModel.transitFlow_l1_nonexpansive (m : DecompressionModel G) {z₁ z₂ : ℝ}
    (hz : z₂ ≤ z₁) (g : G) (P P' : EuclideanSpace ℝ (Fin m.n)) :
    ∑ i : Fin m.n, |m.transitFlow z₁ z₂ g P i - m.transitFlow z₁ z₂ g P' i| ≤
      ∑ i : Fin m.n, |P i - P' i| :=
  m.transitFlow_def z₁ z₂ g P ▸ m.transitFlow_def z₁ z₂ g P' ▸
    m.continuationFlow_l1_nonexpansive (div_nonneg (sub_nonneg.mpr hz) m.hzDotMax.le) P P'

/-- `MenuInstance.layerFlow` is `ℓ₁`-nonexpansive in incoming tissue pressure. -/
theorem MenuInstance.layerFlow_l1_nonexpansive {m : DecompressionModel G} (mi : MenuInstance m)
    (j : Fin mi.mDepths) (act : Fin (mi.gCard j) × Fin (mi.mCard j))
    (P P' : EuclideanSpace ℝ (Fin m.n)) :
    ∑ i : Fin m.n, |mi.layerFlow j act P i - mi.layerFlow j act P' i| ≤
      ∑ i : Fin m.n, |P i - P' i| :=
  (mi.layerFlow_def j act P).symm ▸ (mi.layerFlow_def j act P').symm ▸
    (m.transitFlow_l1_nonexpansive (mi.hz_anti j) (mi.transitGas j) _ _).trans
      (m.holdFlow_l1_nonexpansive (mi.z j.castSucc) (mi.gasMenu j act.1)
        (mi.hdwell_nonneg j act.2) P P')

private lemma tissueCoord_box_mem {k p0 t pBar : ℝ} (ht : 0 ≤ t) (hk : 0 ≤ k)
    (hp0 : p0 ∈ Set.Icc 0 pBar) {q : ℝ → ℝ} (hq : IntervalIntegrable q volume 0 t)
    (hq_rng : ∀ s ∈ Set.Icc 0 t, q s ∈ Set.Icc 0 pBar) :
    tissueCoord k p0 q t ∈ Set.Icc 0 pBar :=
  ⟨tissueCoord_nonneg ht hk hp0.1 ((ae_restrict_mem measurableSet_Icc).mono fun s hs =>
    (hq_rng s hs).1), by
    simpa [tissueCoord_const] using tissueCoord_mono ht hk hq intervalIntegrable_const hp0.2
      ((ae_restrict_mem measurableSet_Icc).mono fun s hs => (hq_rng s hs).2)⟩

/-- Forward invariance of `ODE.boxCube (Fin m.n) 0 pBar` under `holdFlow` when `qMax m ≤ pBar`. -/
theorem holdFlow_mem_boxCube {m : DecompressionModel G} {pBar : ℝ} (hq : qMax m ≤ pBar)
    {z : ℝ} (hz : z ∈ Set.Icc 0 m.zMax) (g : G) {tau : ℝ} (htau : 0 ≤ tau)
    {P : EuclideanSpace ℝ (Fin m.n)} (hP : P ∈ ODE.boxCube (Fin m.n) 0 pBar) :
    m.holdFlow z g tau P ∈ ODE.boxCube (Fin m.n) 0 pBar :=
  ODE.mem_boxCube_iff.mpr fun i => tissueCoord_box_mem htau (m.rateConst_pos i).le
    (ODE.mem_boxCube_iff.mp hP i) intervalIntegrable_const fun _ _ =>
    ⟨m.inspiredInert_nonneg g hz.1, (m.inspiredInert_le hz.1 hz.2).trans (qMax_def m ▸ hq)⟩

/-- Forward invariance of `ODE.boxCube (Fin m.n) 0 pBar` under `transitFlow`. -/
theorem transitFlow_mem_boxCube {m : DecompressionModel G} {pBar : ℝ} (hq : qMax m ≤ pBar)
    {z₁ z₂ : ℝ} (hz₂ : 0 ≤ z₂) (hz : z₂ ≤ z₁) (hz₁ : z₁ ≤ m.zMax) (g : G)
    {P : EuclideanSpace ℝ (Fin m.n)} (hP : P ∈ ODE.boxCube (Fin m.n) 0 pBar) :
    m.transitFlow z₁ z₂ g P ∈ ODE.boxCube (Fin m.n) 0 pBar :=
  ODE.mem_boxCube_iff.mpr fun i => tissueCoord_box_mem
    (div_nonneg (sub_nonneg.mpr hz) m.hzDotMax.le) (m.rateConst_pos i).le
    (ODE.mem_boxCube_iff.mp hP i) ((continuous_transitInert m g z₁).intervalIntegrable _ _)
    fun _ hs => have hs1 := (le_div_iff₀' m.hzDotMax).mp hs.2
      ⟨m.inspiredInert_nonneg g (by linarith), (m.inspiredInert_le (by linarith)
        (by linarith [mul_nonneg m.hzDotMax.le hs.1])).trans (qMax_def m ▸ hq)⟩

/-- Forward invariance of `ODE.boxCube (Fin m.n) 0 pBar` under `MenuInstance.layerFlow`. -/
theorem MenuInstance.layerFlow_mem_boxCube {m : DecompressionModel G} (mi : MenuInstance m)
    {pBar : ℝ} (hq : qMax m ≤ pBar) (j : Fin mi.mDepths)
    (act : Fin (mi.gCard j) × Fin (mi.mCard j))
    {P : EuclideanSpace ℝ (Fin m.n)} (hP : P ∈ ODE.boxCube (Fin m.n) 0 pBar) :
    mi.layerFlow j act P ∈ ODE.boxCube (Fin m.n) 0 pBar :=
  (mi.layerFlow_def j act P).symm ▸ transitFlow_mem_boxCube hq (mi.hz_range j.succ).1
    (mi.hz_anti j) (mi.hz_range j.castSucc).2 (mi.transitGas j) (holdFlow_mem_boxCube hq
    (mi.hz_range j.castSucc) (mi.gasMenu j act.1) (mi.hdwell_nonneg j act.2) hP)

/-- Exact tissue trajectory `MenuInstance.planTissueSeq` remains in `boxCube 0 pBar`. -/
theorem MenuInstance.planTissueSeq_mem_boxCube {m : DecompressionModel G} (mi : MenuInstance m)
    {pBar : ℝ} (hpInit : ∀ i, m.pInit i ≤ pBar) (hq : qMax m ≤ pBar)
    (π : MenuPlan mi) {k : ℕ} (hk : k ≤ mi.mDepths) :
    mi.planTissueSeq π k ∈ ODE.boxCube (Fin m.n) 0 pBar := by
  induction k with
  | zero =>
    rw [mi.planTissueSeq_def, ODE.mem_boxCube_iff]; exact fun i => ⟨m.hpInit_nonneg i, hpInit i⟩
  | succ k ih =>
    have hk_lt : k < mi.mDepths := hk; rw [mi.planTissueSeq_def, exactSeq_succ _ _ hk_lt]
    exact mi.layerFlow_mem_boxCube hq ⟨k, hk_lt⟩ (π ⟨k, hk_lt⟩) (ih hk_lt.le)

/-- Upper bound `∑ i, φ_i(pBar / a_i)` on `m.runningPenalty z P` over `boxCube 0 pBar`. -/
noncomputable def boxRBar (m : DecompressionModel G) (pBar : ℝ) : ℝ :=
  ∑ i : Fin m.n, m.phi i (pBar / m.a i)

/-- Definitional equality for `boxRBar`. -/
theorem boxRBar_def (m : DecompressionModel G) (pBar : ℝ) :
    boxRBar m pBar = ∑ i : Fin m.n, m.phi i (pBar / m.a i) := by rfl

private lemma runningPenalty_le_boxRBar (m : DecompressionModel G) {pBar : ℝ} (hpBar : 0 ≤ pBar)
    {z : ℝ} (hz : 0 ≤ z) {P : EuclideanSpace ℝ (Fin m.n)}
    (hP : P ∈ ODE.boxCube (Fin m.n) 0 pBar) : m.runningPenalty z P ≤ boxRBar m pBar := by
  rw [ODE.mem_boxCube_iff] at hP; rw [boxRBar_def]
  refine Finset.sum_le_sum fun i _ => m.hphi_mono i (m.normOversat_nonneg i z (P i))
    (div_nonneg hpBar (m.ha_pos i).le) (max_le (div_nonneg hpBar (m.ha_pos i).le) ?_)
  have ha := m.ha_pos i; have hM := m.a_le_ceiling i hz
  exact (div_le_div_of_nonneg_right (by linarith [(hP i).2]) (ha.trans_le hM).le).trans
    (div_le_div_of_nonneg_left hpBar ha hM)

private lemma abs_exp_neg_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this hb ha (le_of_not_ge hab)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hab))), abs_sub_comm a b,
    abs_of_nonneg (sub_nonneg.mpr hab), show Real.exp (-a) - Real.exp (-b) =
      Real.exp (-a) * (1 - Real.exp (-(b - a))) by rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf]
  exact (mul_le_of_le_one_left (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
    (Real.exp_le_one_iff.mpr (by linarith))).trans (by linarith [Real.add_one_le_exp (-(b - a))])

/-- Time-Lipschitz bound on `holdFlow` over `ODE.boxCube (Fin m.n) 0 pBar`. -/
theorem holdFlow_sub_l1_time_le {m : DecompressionModel G} {pBar : ℝ} (hpBar : 0 ≤ pBar)
    {z : ℝ} (hz : z ∈ Set.Icc 0 m.zMax) (g : G) {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    {P : EuclideanSpace ℝ (Fin m.n)} (hP : P ∈ ODE.boxCube (Fin m.n) 0 pBar) :
    ∑ i : Fin m.n, |m.holdFlow z g τ₁ P i - m.holdFlow z g τ₂ P i| ≤
      (∑ i : Fin m.n, m.rateConst i) * (pBar + qMax m) * |τ₁ - τ₂| := by
  rw [ODE.mem_boxCube_iff] at hP; rw [mul_assoc, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [m.holdFlow_apply, m.holdFlow_apply, show m.inspiredInert g z + (P i - m.inspiredInert g z) *
      Real.exp (-m.rateConst i * τ₁) - (m.inspiredInert g z + (P i - m.inspiredInert g z) *
      Real.exp (-m.rateConst i * τ₂)) = (P i - m.inspiredInert g z) *
        (Real.exp (-(m.rateConst i * τ₁)) - Real.exp (-(m.rateConst i * τ₂))) by ring_nf, abs_mul]
  have hk := (m.rateConst_pos i).le
  have hp_diff : |P i - m.inspiredInert g z| ≤ pBar + qMax m := abs_le.mpr
    ⟨by linarith [(hP i).1, qMax_def m ▸ m.inspiredInert_le (g := g) hz.1 hz.2, hpBar],
     by linarith [(hP i).2, m.inspiredInert_nonneg g hz.1, qMax_nonneg m]⟩
  exact (mul_le_mul hp_diff ((abs_exp_neg_sub_le (mul_nonneg hk hτ₁) (mul_nonneg hk hτ₂)).trans_eq
    (by rw [← mul_sub, abs_mul, abs_of_nonneg hk])) (abs_nonneg _)
    (add_nonneg hpBar (qMax_nonneg m))).trans_eq (by ring)

private lemma continuationRunningRisk_sub_init_le {m : DecompressionModel G} {pBar Lr : ℝ}
    (hLr_nn : 0 ≤ Lr) (hLr : ∀ z ∈ Set.Icc 0 m.zMax, ∀ P ∈ ODE.boxCube (Fin m.n) 0 pBar,
      ∀ Q ∈ ODE.boxCube (Fin m.n) 0 pBar,
      |m.runningPenalty z P - m.runningPenalty z Q| ≤ Lr * ∑ i : Fin m.n, |P i - Q i|)
    {z q : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hz_cont : ContinuousOn z (Set.Icc 0 T))
    (hz_rng : ∀ s ∈ Set.Icc 0 T, z s ∈ Set.Icc 0 m.zMax) (hq_int : IntervalIntegrable q volume 0 T)
    (hq_rng : ∀ s ∈ Set.Icc 0 T, q s ∈ Set.Icc 0 pBar)
    {P P' : EuclideanSpace ℝ (Fin m.n)} (hP : P ∈ ODE.boxCube (Fin m.n) 0 pBar)
    (hP' : P' ∈ ODE.boxCube (Fin m.n) 0 pBar) :
    |m.continuationRunningRisk z q T P - m.continuationRunningRisk z q T P'| ≤
      Lr * T * ∑ i : Fin m.n, |P i - P' i| := by
  have hint (Q) : IntervalIntegrable
      (fun s => m.runningPenalty (z s) (m.continuationFlow q s Q)) volume 0 T :=
    have hc : ContinuousOn (fun s => m.continuationFlow q s Q) (Set.Icc 0 T) :=
      continuousOn_iff_continuous_domRestrict.mpr <| (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun _ => continuousOn_iff_continuous_domRestrict.mp
          (Set.uIcc_of_le hT ▸ continuousOn_tissueCoord hq_int))
    (Set.uIcc_of_le hT ▸ m.runningPenalty_continuousOn.comp (hz_cont.prodMk hc)
      fun s hs => ⟨(hz_rng s hs).1, Set.mem_univ _⟩).intervalIntegrable
  rw [m.continuationRunningRisk_def, m.continuationRunningRisk_def,
    ← intervalIntegral.integral_sub (hint P) (hint P')]
  refine (intervalIntegral.abs_integral_le_integral_abs hT).trans
    ((intervalIntegral.integral_mono_on hT ((hint P).sub (hint P')).abs
      (intervalIntegrable_const (μ := volume) (c := Lr * ∑ i : Fin m.n, |P i - P' i|))
      fun s hs => ?_).trans_eq (by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring))
  have hmem (Q) (hQ : Q ∈ ODE.boxCube (Fin m.n) 0 pBar) :
      m.continuationFlow q s Q ∈ ODE.boxCube (Fin m.n) 0 pBar :=
    ODE.mem_boxCube_iff.mpr fun i => tissueCoord_box_mem hs.1 (m.rateConst_pos i).le
      (ODE.mem_boxCube_iff.mp hQ i) (hq_int.mono_set (Set.uIcc_of_le hT ▸ Set.uIcc_of_le hs.1 ▸
        Set.Icc_subset_Icc_right hs.2)) fun u hu => hq_rng u ⟨hu.1, hu.2.trans hs.2⟩
  exact (hLr (z s) (hz_rng s hs) _ (hmem P hP) _ (hmem P' hP')).trans
    (mul_le_mul_of_nonneg_left (m.continuationFlow_l1_nonexpansive hs.1 P P') hLr_nn)

/-- Joint `(τ, P)`-Lipschitz estimate on `holdRunningRisk` over `ODE.boxCube 0 pBar`. -/
theorem holdRunningRisk_sub_le {m : DecompressionModel G} {pBar Lr : ℝ} (hq : qMax m ≤ pBar)
    (hLr_nn : 0 ≤ Lr) (hLr : ∀ z ∈ Set.Icc 0 m.zMax, ∀ P ∈ ODE.boxCube (Fin m.n) 0 pBar,
      ∀ Q ∈ ODE.boxCube (Fin m.n) 0 pBar,
      |m.runningPenalty z P - m.runningPenalty z Q| ≤ Lr * ∑ i : Fin m.n, |P i - Q i|)
    {z : ℝ} (hz : z ∈ Set.Icc 0 m.zMax) (g : G) {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₂ : 0 ≤ τ₂)
    {P P' : EuclideanSpace ℝ (Fin m.n)} (hP : P ∈ ODE.boxCube (Fin m.n) 0 pBar)
    (hP' : P' ∈ ODE.boxCube (Fin m.n) 0 pBar) :
    |m.holdRunningRisk z g τ₁ P - m.holdRunningRisk z g τ₂ P'| ≤
      Lr * min τ₁ τ₂ * (∑ i : Fin m.n, |P i - P' i|) + boxRBar m pBar * |τ₁ - τ₂| := by
  wlog h12 : τ₁ ≤ τ₂ generalizing τ₁ τ₂ P P'
  · rw [abs_sub_comm, min_comm, abs_sub_comm τ₁ τ₂]
    simpa only [abs_sub_comm (P' _) (P _)] using this hτ₂ hτ₁ hP' hP (le_of_not_ge h12)
  rw [min_eq_left h12, abs_sub_comm τ₁ τ₂, abs_of_nonneg (sub_nonneg.mpr h12)]
  have hI1 := continuationRunningRisk_sub_init_le hLr_nn hLr hτ₁ continuousOn_const (fun _ _ => hz)
    intervalIntegrable_const (fun _ _ => ⟨m.inspiredInert_nonneg g hz.1,
      (m.inspiredInert_le hz.1 hz.2).trans (qMax_def m ▸ hq)⟩) hP hP'
  have hcont : Continuous fun s => m.runningPenalty z (m.holdFlow z g s P') :=
    m.runningPenalty_continuousOn.comp_continuous (continuous_const.prodMk
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
        change Continuous fun s => m.holdFlow z g s P' i; simp_rw [m.holdFlow_apply]; fun_prop)))
      fun _ => ⟨hz.1, Set.mem_univ _⟩
  have hI2 : |m.holdRunningRisk z g τ₁ P' - m.holdRunningRisk z g τ₂ P'| ≤
      boxRBar m pBar * (τ₂ - τ₁) := by
    have hsp : m.holdRunningRisk z g τ₂ P' - m.holdRunningRisk z g τ₁ P' =
        ∫ s in τ₁..τ₂, m.runningPenalty z (m.holdFlow z g s P') := by
      change (∫ s in (0 : ℝ)..τ₂, m.runningPenalty z (m.holdFlow z g s P')) -
        ∫ s in (0 : ℝ)..τ₁, m.runningPenalty z (m.holdFlow z g s P') = _
      linarith [intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (μ := volume) 0 τ₁) (hcont.intervalIntegrable τ₁ τ₂)]
    rw [abs_sub_comm, hsp]
    refine (intervalIntegral.abs_integral_le_integral_abs h12).trans
      ((intervalIntegral.integral_mono_on h12 (hcont.intervalIntegrable τ₁ τ₂).abs
        (intervalIntegrable_const (μ := volume) (c := boxRBar m pBar)) fun s hs => by
          rw [abs_of_nonneg (m.runningPenalty_nonneg _ _)]
          exact runningPenalty_le_boxRBar m ((qMax_nonneg m).trans hq) hz.1
            (holdFlow_mem_boxCube hq hz g (hτ₁.trans hs.1) hP')).trans_eq
        (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring))
  exact (abs_sub_le _ (m.holdRunningRisk z g τ₁ P') _).trans (add_le_add hI1 hI2)

/-- `ℓ₁`-Lipschitz estimate on `transitRunningRisk` over `ODE.boxCube 0 pBar`. -/
theorem transitRunningRisk_sub_le {m : DecompressionModel G} {pBar Lr : ℝ} (hq : qMax m ≤ pBar)
    (hLr_nn : 0 ≤ Lr) (hLr : ∀ z ∈ Set.Icc 0 m.zMax, ∀ P ∈ ODE.boxCube (Fin m.n) 0 pBar,
      ∀ Q ∈ ODE.boxCube (Fin m.n) 0 pBar,
      |m.runningPenalty z P - m.runningPenalty z Q| ≤ Lr * ∑ i : Fin m.n, |P i - Q i|)
    {z₁ z₂ : ℝ} (hz₂ : 0 ≤ z₂) (hz : z₂ ≤ z₁) (hz₁ : z₁ ≤ m.zMax) (g : G)
    {P P' : EuclideanSpace ℝ (Fin m.n)} (hP : P ∈ ODE.boxCube (Fin m.n) 0 pBar)
    (hP' : P' ∈ ODE.boxCube (Fin m.n) 0 pBar) :
    |m.transitRunningRisk z₁ z₂ g P - m.transitRunningRisk z₁ z₂ g P'| ≤
      Lr * m.transitDuration z₁ z₂ * ∑ i : Fin m.n, |P i - P' i| :=
  continuationRunningRisk_sub_init_le hLr_nn hLr (div_nonneg (sub_nonneg.mpr hz) m.hzDotMax.le)
    (by fun_prop) (fun _ hs => ⟨by linarith [(le_div_iff₀' m.hzDotMax).mp hs.2],
      by linarith [mul_nonneg m.hzDotMax.le hs.1]⟩)
    ((continuous_transitInert m g z₁).intervalIntegrable _ _)
    (fun _ hs => ⟨m.inspiredInert_nonneg g (by linarith [(le_div_iff₀' m.hzDotMax).mp hs.2]),
      (m.inspiredInert_le (by linarith [(le_div_iff₀' m.hzDotMax).mp hs.2])
        (by linarith [mul_nonneg m.hzDotMax.le hs.1])).trans (qMax_def m ▸ hq)⟩) hP hP'

/-- `ℓ₁`-Lipschitz estimate on `MenuInstance.layerRunningRisk` over `ODE.boxCube 0 pBar`. -/
theorem MenuInstance.layerRunningRisk_sub_le {m : DecompressionModel G} (mi : MenuInstance m)
    {pBar Lr : ℝ} (hq : qMax m ≤ pBar) (hLr_nn : 0 ≤ Lr)
    (hLr : ∀ z ∈ Set.Icc 0 m.zMax, ∀ P ∈ ODE.boxCube (Fin m.n) 0 pBar,
      ∀ Q ∈ ODE.boxCube (Fin m.n) 0 pBar,
      |m.runningPenalty z P - m.runningPenalty z Q| ≤ Lr * ∑ i : Fin m.n, |P i - Q i|)
    (j : Fin mi.mDepths) (act : Fin (mi.gCard j) × Fin (mi.mCard j))
    {P P' : EuclideanSpace ℝ (Fin m.n)} (hP : P ∈ ODE.boxCube (Fin m.n) 0 pBar)
    (hP' : P' ∈ ODE.boxCube (Fin m.n) 0 pBar) :
    |mi.layerRunningRisk j act P - mi.layerRunningRisk j act P'| ≤
      Lr * mi.layerDuration j act * ∑ i : Fin m.n, |P i - P' i| := by
  rw [mi.layerRunningRisk_def, mi.layerRunningRisk_def, mi.layerDuration_def]
  have h1 := holdRunningRisk_sub_le hq hLr_nn hLr (mi.hz_range j.castSucc) (mi.gasMenu j act.1)
    (mi.hdwell_nonneg j act.2) (mi.hdwell_nonneg j act.2) hP hP'
  simp only [min_self, sub_self, abs_zero, mul_zero, add_zero] at h1
  have h2 := transitRunningRisk_sub_le hq hLr_nn hLr (mi.hz_range j.succ).1 (mi.hz_anti j)
    (mi.hz_range j.castSucc).2 (mi.transitGas j) (holdFlow_mem_boxCube hq
      (mi.hz_range j.castSucc) (mi.gasMenu j act.1) (mi.hdwell_nonneg j act.2) hP)
    (holdFlow_mem_boxCube hq (mi.hz_range j.castSucc) (mi.gasMenu j act.1)
      (mi.hdwell_nonneg j act.2) hP')
  have h3 := mul_le_mul_of_nonneg_left (m.holdFlow_l1_nonexpansive (mi.z j.castSucc)
    (mi.gasMenu j act.1) (mi.hdwell_nonneg j act.2) P P')
    (mul_nonneg hLr_nn (div_nonneg (sub_nonneg.mpr (mi.hz_anti j)) m.hzDotMax.le))
  rw [m.transitDuration_def] at h2 ⊢; rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (by nlinarith)

end NonexpansiveAndBox

/-! ## A-Priori Discretisation and Cap Error (`thm:apriori`) -/

section AprioriError

variable {G : Type*}

/-- Finite depth grid `Z ⊆ [0, m.zMax]` containing `0`, `m.zStart`, `m.zExit`, and all
`ppO₂`/`END` feasibility cell endpoints, with mesh covering radius `dz > 0` (`thm:apriori`). -/
structure DepthGrid (m : DecompressionModel G) [Fintype G] where
  /-- Finite set of grid depths. -/
  points : Finset ℝ
  /-- Every grid depth lies in `[0, m.zMax]`. -/
  hsub : (points : Set ℝ) ⊆ Set.Icc 0 m.zMax
  /-- Surface depth `0` belongs to the grid. -/
  hzero : (0 : ℝ) ∈ points
  /-- Initial depth `m.zStart` belongs to the grid. -/
  hzStart : m.zStart ∈ points
  /-- Terminal exit depth `m.zExit` belongs to the grid. -/
  hzExit : m.zExit ∈ points
  /-- All `ppO₂`/`END` feasibility cell boundary depths belong to the grid. -/
  hendpoints : ∀ j : Fin (m.feasibilityPartition.numCells + 1),
    m.feasibilityPartition.endpoints j ∈ points
  /-- Mesh spacing bound `Δz > 0`. -/
  dz : ℝ
  /-- Positivity of `dz`. -/
  hdz_pos : 0 < dz
  /-- Every depth in `[0, m.zMax]` is within `dz` of a grid depth. -/
  hmesh : ∀ z ∈ Set.Icc 0 m.zMax, ∃ z' ∈ points, |z' - z| ≤ dz

/-- Monotone floor snapping onto a `DepthGrid` `Z`: largest point in `Z.points` at most `z`. -/
noncomputable def snapToDepthGrid [Fintype G] {m : DecompressionModel G}
    (Z : DepthGrid m) (z : ℝ) : ℝ :=
  let F := Z.points.filter (· ≤ z); if h : F.Nonempty then F.max' h else 0

/-- Definitional equality for `snapToDepthGrid`. -/
theorem snapToDepthGrid_def [Fintype G] {m : DecompressionModel G} (Z : DepthGrid m) (z : ℝ) :
    snapToDepthGrid Z z =
      let F := Z.points.filter (· ≤ z); if h : F.Nonempty then F.max' h else 0 := by rfl

private lemma snap_spec [Fintype G] {m : DecompressionModel G} (Z : DepthGrid m) {z : ℝ}
    (hz : 0 ≤ z) : snapToDepthGrid Z z ∈ Z.points ∧ snapToDepthGrid Z z ≤ z ∧
    ∀ g ∈ Z.points, g ≤ z → g ≤ snapToDepthGrid Z z := by
  classical
  let F := Z.points.filter (· ≤ z); have hF : F.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Z.hzero, hz⟩⟩
  rw [snapToDepthGrid_def]; dsimp only; rw [dite_eq_left hF]
  have hm := Finset.mem_filter.mp (F.max'_mem hF)
  exact ⟨hm.1, hm.2, fun g hg hgz => Finset.le_max' F g (Finset.mem_filter.mpr ⟨hg, hgz⟩)⟩

private lemma snapToDepthGrid_props [Fintype G] {m : DecompressionModel G} (Z : DepthGrid m) :
    (∀ z ∈ Set.Icc 0 m.zMax, snapToDepthGrid Z z ∈ Z.points ∧ snapToDepthGrid Z z ≤ z ∧
      z - snapToDepthGrid Z z ≤ 2 * Z.dz ∧ (z = 0 → snapToDepthGrid Z z = 0) ∧
      (z = m.zStart → snapToDepthGrid Z z = m.zStart) ∧
      (m.zExit ≤ z → m.zExit ≤ snapToDepthGrid Z z)) ∧
    MonotoneOn (snapToDepthGrid Z) (Set.Icc 0 m.zMax) := by
  refine ⟨fun z hz => ?_, fun z₁ hz₁ z₂ hz₂ h12 =>
    (snap_spec Z hz₂.1).2.2 _ (snap_spec Z hz₁.1).1 ((snap_spec Z hz₁.1).2.1.trans h12)⟩
  obtain ⟨hmem, hle, hmax⟩ := snap_spec Z hz.1
  have hdist : z - snapToDepthGrid Z z ≤ 2 * Z.dz := by
    rcases le_or_gt z (2 * Z.dz) with hsm | hlg; · exact (sub_le_self z (Z.hsub hmem).1).trans hsm
    · obtain ⟨z', hz'm, hz'd⟩ := Z.hmesh (z - Z.dz)
        ⟨by linarith [Z.hdz_pos], by linarith [hz.2, Z.hdz_pos]⟩
      linarith [hmax z' hz'm (by linarith [(abs_le.mp hz'd).2]), (abs_le.mp hz'd).1]
  exact ⟨hmem, hle, hdist, fun h0 => le_antisymm (h0 ▸ hle) (Z.hsub hmem).1,
    fun hS => le_antisymm (hS ▸ hle) (hmax m.zStart Z.hzStart hS.ge), hmax m.zExit Z.hzExit⟩

private lemma isFeasibleGas_closed {m : DecompressionModel G} (g : G) :
    IsClosed {z : ℝ | m.IsFeasibleGas z g} := by
  have hpp : Continuous fun z => m.ppO2 g z := by
    change Continuous fun z => m.fO2 g * (m.pSurf + m.gamma * z - m.w); fun_prop
  have hend : Continuous fun z => m.endDepth g z := by
    change Continuous fun z =>
      (m.narFrac g / (79 / 100 : ℝ) * (m.pSurf + m.gamma * z - m.w) + m.w - m.pSurf) / m.gamma
    fun_prop
  exact (isClosed_Ici.preimage hpp).inter
    ((isClosed_Iic.preimage hpp).inter (isClosed_Iic.preimage hend))

private lemma isFeasibleGas_between {m : DecompressionModel G} {g : G} {z₁ z₂ y : ℝ}
    (hy1 : z₁ ≤ y) (hy2 : y ≤ z₂) (h1 : m.IsFeasibleGas z₁ g) (h2 : m.IsFeasibleGas z₂ g) :
    m.IsFeasibleGas y g := by
  have hpp {a b : ℝ} (hab : a ≤ b) : m.ppO2 g a ≤ m.ppO2 g b :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right (m.ambientPressure_mono hab) _) (m.hfO2_nonneg g)
  have hend {a b : ℝ} (hab : a ≤ b) : m.endDepth g a ≤ m.endDepth g b := by
    have hnar : 0 ≤ m.narFrac g :=
      add_nonneg (m.hfN2_nonneg g) (mul_nonneg m.heta.1 (m.hfO2_nonneg g))
    change (m.narFrac g / (79 / 100 : ℝ) * (m.ambientPressure _ - m.w) + m.w - m.pSurf) / m.gamma ≤
      (m.narFrac g / (79 / 100 : ℝ) * (m.ambientPressure _ - m.w) + m.w - m.pSurf) / m.gamma
    have hm := m.ambientPressure_mono hab; have := m.hgamma.le; gcongr
  exact ⟨h1.1.trans (hpp hy1), (hpp hy2).trans h2.2.1, (hend hy2).trans h2.2.2⟩

private lemma feasible_on_cell_closure [Fintype G] {m : DecompressionModel G} (g : G)
    (k : Fin m.feasibilityPartition.numCells) {y : ℝ}
    (hy : y ∈ Set.Ioo (m.feasibilityPartition.endpoints k.castSucc)
      (m.feasibilityPartition.endpoints k.succ)) (hg : m.IsFeasibleGas y g) :
    ∀ z ∈ Set.Icc (m.feasibilityPartition.endpoints k.castSucc)
      (m.feasibilityPartition.endpoints k.succ), m.IsFeasibleGas z g :=
  fun _ hz => (isFeasibleGas_closed g).closure_subset_iff.mpr
    (fun _ hw => (m.feasibilityPartition.hfeas_const k hy hw g).mp hg)
    ((closure_Ioo (m.feasibilityPartition.hmono Fin.castSucc_lt_succ).ne).symm ▸ hz)

private lemma snap_cell_mem [Fintype G] {m : DecompressionModel G} (Z : DepthGrid m) {z : ℝ}
    (hz : z ∈ Set.Icc 0 m.zMax) :
    (∃ k : Fin (m.feasibilityPartition.numCells + 1),
      z = m.feasibilityPartition.endpoints k ∧ snapToDepthGrid Z z = z) ∨
      ∃ r : Fin m.feasibilityPartition.numCells,
        z ∈ Set.Ioo (m.feasibilityPartition.endpoints r.castSucc)
          (m.feasibilityPartition.endpoints r.succ) ∧
        snapToDepthGrid Z z ∈ Set.Icc (m.feasibilityPartition.endpoints r.castSucc)
          (m.feasibilityPartition.endpoints r.succ) := by
  classical
  let P := m.feasibilityPartition
  let S := Finset.univ.filter fun j : Fin (P.numCells + 1) => P.endpoints j ≤ z
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, P.hzero.symm ▸ hz.1⟩⟩
  let j := S.max' hS; have hj_le : P.endpoints j ≤ z := (Finset.mem_filter.mp (S.max'_mem hS)).2
  rcases eq_or_lt_of_le hj_le with hjeq | hjlt
  · exact Or.inl ⟨j, hjeq.symm, le_antisymm (snap_spec Z hz.1).2.1
      ((snap_spec Z hz.1).2.2 z (hjeq ▸ Z.hendpoints j) le_rfl)⟩
  · have hj_lt : j.1 < P.numCells := by
      by_contra hge
      have hjlast : j = Fin.last P.numCells := Fin.ext (by have := j.2; rw [Fin.val_last]; omega)
      linarith [P.hzMax ▸ hjlast ▸ hjlt, hz.2]
    let r : Fin P.numCells := ⟨j.1, hj_lt⟩
    have hz_gt : z < P.endpoints r.succ := by
      by_contra hle
      have hm := Finset.le_max' S r.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hle⟩)
      rw [Fin.le_def] at hm; change j.1 + 1 ≤ j.1 at hm; omega
    exact Or.inr ⟨r, ⟨hjlt, hz_gt⟩, (snap_spec Z hz.1).2.2 _ (Z.hendpoints r.castSucc) hjlt.le,
      (snap_spec Z hz.1).2.1.trans hz_gt.le⟩

private noncomputable def pwGasRec {M : ℕ} (t' : Fin (M + 1) → ℝ) (gSeg : Fin M → G) (d : G) :
    ℕ → ℝ → G
  | 0, _ => d
  | k + 1, s => if h : k < M then
      if t' ⟨k, Nat.lt_succ_of_lt h⟩ < s ∧ s ≤ t' ⟨k + 1, Nat.succ_lt_succ h⟩ then
        gSeg ⟨k, h⟩ else pwGasRec t' gSeg d k s
    else d

private lemma pwGasRec_measurable [MeasurableSpace G] {M : ℕ} (t' : Fin (M + 1) → ℝ)
    (gSeg : Fin M → G) (d : G) (k : ℕ) : Measurable (pwGasRec t' gSeg d k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    dsimp only [pwGasRec]; split_ifs
    exacts [Measurable.ite measurableSet_Ioc measurable_const ih, measurable_const]

private lemma pwGasRec_eq_on {M : ℕ} {t' : Fin (M + 1) → ℝ} (ht' : Monotone t')
    (gSeg : Fin M → G) (d : G) {k : ℕ} (hk : k ≤ M) {j : Fin M} (hj : j.1 < k) {s : ℝ}
    (hs : t' j.castSucc < s ∧ s ≤ t' j.succ) : pwGasRec t' gSeg d k s = gSeg j := by
  induction k with
  | zero => exact absurd hj (Nat.not_lt_zero _)
  | succ k ih =>
    have hk_lt : k < M := hk; dsimp only [pwGasRec]; rw [dite_eq_left hk_lt]; split_ifs with h
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · exact absurd hs.2 (not_le.mpr ((ht' (Fin.mk_le_mk.mpr hlt)).trans_lt h.1))
      · congr 1; exact Fin.ext heq.symm
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · exact ih hk_lt.le hlt
      · exfalso; apply h; refine ⟨?_, ?_⟩
        · convert hs.1 using 2; exact Fin.ext heq.symm
        · convert hs.2 using 2; exact Fin.ext (by simp [heq])

private lemma glue_antitone_lip {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) {L : ℝ} (hL : 0 ≤ L)
    {f : ℝ → ℝ} (ha : AntitoneOn f (Set.Icc a b)) (hb : AntitoneOn f (Set.Icc b c))
    (hla : LipschitzOnWith L.toNNReal f (Set.Icc a b))
    (hlb : LipschitzOnWith L.toNNReal f (Set.Icc b c)) :
    AntitoneOn f (Set.Icc a c) ∧ LipschitzOnWith L.toNNReal f (Set.Icc a c) := by
  refine ⟨fun x hx y hy hxy => ?_, lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy => ?_⟩
  · rcases le_total y b with hyb | hby; · exact ha ⟨hx.1, hxy.trans hyb⟩ ⟨hy.1, hyb⟩ hxy
    · rcases le_total x b with hxb | hbx
      exacts [(hb ⟨le_rfl, hbc⟩ ⟨hby, hy.2⟩ hby).trans (ha ⟨hx.1, hxb⟩ ⟨hab, le_rfl⟩ hxb),
        hb ⟨hbx, hx.2⟩ ⟨hby, hy.2⟩ hxy]
  · rw [lipschitzOnWith_iff_dist_le_mul] at hla hlb
    wlog hxy : x ≤ y generalizing x y
    · rw [dist_comm, dist_comm x y]; exact this y hy x hx (le_of_not_ge hxy)
    rcases le_total y b with hyb | hby; · exact hla x ⟨hx.1, hxy.trans hyb⟩ y ⟨hy.1, hyb⟩
    rcases le_total x b with hxb | hbx
    · have h1 := hla x ⟨hx.1, hxb⟩ b ⟨hab, le_rfl⟩; have h2 := hlb b ⟨le_rfl, hbc⟩ y ⟨hby, hy.2⟩
      simp only [Real.dist_eq, Real.coe_toNNReal _ hL] at h1 h2 ⊢
      rw [abs_sub_comm x b, abs_of_nonneg (sub_nonneg.mpr hxb)] at h1
      rw [abs_sub_comm b y, abs_of_nonneg (sub_nonneg.mpr hby)] at h2
      rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact (abs_sub_le (f x) (f b) (f y)).trans (by linarith)
    · exact hlb x ⟨hbx, hx.2⟩ y ⟨hby, hy.2⟩

private lemma pw_staged_pure [MeasurableSpace G] {m : DecompressionModel G} (Z : Finset ℝ)
    {M : ℕ} {T : ℝ} (hT : 0 ≤ T) {t' z' : Fin (M + 1) → ℝ} (ht'_mono : Monotone t')
    (ht'0 : t' 0 = 0) (ht'M : t' (Fin.last M) = T) (hz'0 : z' 0 = m.zStart)
    (hz'M : z' (Fin.last M) = 0) (hz'_range : ∀ k, z' k ∈ Set.Icc 0 m.zMax)
    (isHold : Fin M → Prop) [DecidablePred isHold]
    (hhold_spec : ∀ j : Fin M, isHold j → z' j.succ = z' j.castSucc ∧
      (t' j.castSucc < t' j.succ → z' j.castSucc ∈ Z ∧ m.zExit ≤ z' j.castSucc))
    (htrans_spec : ∀ j : Fin M, ¬isHold j →
      z' j.castSucc - z' j.succ = m.zDotMax * (t' j.succ - t' j.castSucc))
    (gSeg : Fin M → G)
    (hgSeg_feas : ∀ j : Fin M, t' j.castSucc < t' j.succ →
      ∀ z ∈ Set.Icc (z' j.succ) (z' j.castSucc), m.IsFeasibleGas z (gSeg j)) :
    ∃ q : PureProfile m, q.horizon = T ∧
      (∀ j : Fin M, ∀ s ∈ Set.Icc (t' j.castSucc) (t' j.succ), q.z s =
        if isHold j then z' j.castSucc else z' j.castSucc - m.zDotMax * (s - t' j.castSucc)) ∧
      (∀ j : Fin M, ∀ s ∈ Set.Ioo (t' j.castSucc) (t' j.succ), q.g s = gSeg j) := by
  classical
  let segFun : Fin M → ℝ → ℝ := fun j s =>
    if isHold j then z' j.castSucc else z' j.castSucc - m.zDotMax * (s - t' j.castSucc)
  have hseg_end (j : Fin M) : segFun j (t' j.castSucc) = z' j.castSucc ∧
      segFun j (t' j.succ) = z' j.succ := by
    dsimp only [segFun]; split_ifs with hj
    exacts [⟨rfl, (hhold_spec j hj).1.symm⟩, ⟨by ring, by linarith [htrans_spec j hj]⟩]
  have hz_const_eq {a b : Fin (M + 1)} : a ≤ b → t' a = t' b → z' a = z' b := by
    have hrun : ∀ d (a b : Fin (M + 1)), b.1 - a.1 = d → a ≤ b → t' a = t' b → z' a = z' b := by
      intro d; induction d with
      | zero => intro a b _ _ _; obtain rfl : a = b := Fin.ext (by omega); rfl
      | succ d ih =>
        intro a b hd hab hteq; have hlt : a.1 < b.1 := by omega
        let j : Fin M := ⟨a.1, by omega⟩; have hj_le : j.succ ≤ b := Fin.le_def.mpr hlt
        have hj_eq : t' j.castSucc = t' j.succ :=
          le_antisymm (ht'_mono (Fin.castSucc_le_succ j)) ((ht'_mono hj_le).trans_eq hteq.symm)
        have hstep : z' j.castSucc = z' j.succ := by
          by_cases hjh : isHold j; · exact (hhold_spec j hjh).1.symm
          · have := htrans_spec j hjh; rw [← hj_eq, sub_self, mul_zero] at this; linarith
        exact hstep.trans (ih j.succ b (by rw [Fin.val_succ]; dsimp [j]; omega) hj_le
          (le_antisymm (ht'_mono hj_le) (hteq.symm.trans_le (ht'_mono (Fin.castSucc_le_succ j)))))
    exact hrun (b.1 - a.1) a b rfl
  let pwZ : ℝ → ℝ := fun s => if s ≤ 0 then m.zStart else if T ≤ s then 0
    else let S := Finset.univ.filter fun i : Fin (M + 1) => t' i ≤ s
      if hS : S.Nonempty then if hi : (S.max' hS).1 < M then segFun ⟨(S.max' hS).1, hi⟩ s else 0
      else 0
  have hpw0 : pwZ 0 = m.zStart := by simp [pwZ]
  have hpwT : pwZ T = 0 := by
    rcases hT.eq_or_lt with rfl | hTpos
    · rw [hpw0, ← hz'0, ← hz'M]; exact hz_const_eq (Fin.zero_le _) (ht'0.trans ht'M.symm)
    · dsimp only [pwZ]; split_ifs <;> linarith
  have hpw_seg : ∀ j : Fin M, ∀ s ∈ Set.Icc (t' j.castSucc) (t' j.succ), pwZ s = segFun j s :=
    fun j s hs => by
      rcases le_or_gt s 0 with hs0 | hs0_gt
      · obtain rfl : s = 0 :=
          le_antisymm hs0 ((ht'0 ▸ ht'_mono (Fin.zero_le j.castSucc)).trans hs.1)
        have hteq : t' 0 = t' j.castSucc := le_antisymm (ht'_mono (Fin.zero_le _)) (ht'0 ▸ hs.1)
        rw [hpw0, show (0 : ℝ) = t' j.castSucc from ht'0.symm.trans hteq, (hseg_end j).1,
          ← hz_const_eq (Fin.zero_le _) hteq, hz'0]
      · rcases le_or_gt T s with hsT | hsT_lt
        · have hs_eq : s = T :=
            le_antisymm (hs.2.trans ((ht'_mono (Fin.le_last j.succ)).trans_eq ht'M)) hsT
          have hteq : t' j.succ = t' (Fin.last M) :=
            le_antisymm (ht'_mono (Fin.le_last _)) (ht'M ▸ hs_eq ▸ hs.2)
          rw [hs_eq, hpwT, show T = t' j.succ from ht'M.symm.trans hteq.symm, (hseg_end j).2,
            hz_const_eq (Fin.le_last _) hteq, hz'M]
        · obtain ⟨r, hr_lo, hr_hi⟩ :=
            fin_interval_of_mem (ht'0.symm ▸ hs0_gt.le) (ht'M.symm ▸ hsT_lt)
          let S := Finset.univ.filter fun i : Fin (M + 1) => t' i ≤ s
          have hS : S.Nonempty :=
            ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, ht'0.symm ▸ hs0_gt.le⟩⟩
          have hi_eq : (S.max' hS).1 = r.1 := by
            have h1 : t' (S.max' hS) ≤ s := (Finset.mem_filter.mp (S.max'_mem hS)).2
            have h2 :=
              Finset.le_max' S r.castSucc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_lo⟩)
            have h3 : ¬ r.succ ≤ S.max' hS := fun hri => by linarith [ht'_mono hri]
            rw [Fin.le_def, Fin.val_castSucc] at h2; rw [Fin.le_def, Fin.val_succ] at h3; omega
          have hpw_r : pwZ s = segFun r s := by
            dsimp only [pwZ]
            rw [ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hs0_gt)),
              ite_eq_right_iff.mpr (fun h => absurd h (not_le.mpr hsT_lt)),
              dite_eq_left hS, dite_eq_left (hi_eq ▸ r.2)]
            congr 1; exact Fin.ext hi_eq
          rw [hpw_r]; rcases lt_trichotomy r.1 j.1 with hlt | heq | hgt
          · have : t' r.succ ≤ t' j.castSucc := ht'_mono (Fin.succ_le_castSucc_iff.mpr hlt)
            linarith [hr_hi, hs.1]
          · congr 1; exact Fin.ext heq
          · have h_eq : t' j.succ = t' r.castSucc :=
              le_antisymm (ht'_mono (Fin.mk_le_mk.mpr hgt)) (hr_lo.trans hs.2)
            rw [le_antisymm (hs.2.trans_eq h_eq) hr_lo, (hseg_end r).1,
              show t' r.castSucc = t' j.succ from h_eq.symm, (hseg_end j).2]
            exact (hz_const_eq (Fin.mk_le_mk.mpr hgt) h_eq).symm
  have hanti_lip :
      AntitoneOn pwZ (Set.Icc 0 T) ∧ LipschitzOnWith m.zDotMax.toNNReal pwZ (Set.Icc 0 T) := by
    have hpref : ∀ k (hk : k ≤ M), AntitoneOn pwZ (Set.Icc 0 (t' ⟨k, Nat.lt_succ_of_le hk⟩)) ∧
        LipschitzOnWith m.zDotMax.toNNReal pwZ (Set.Icc 0 (t' ⟨k, Nat.lt_succ_of_le hk⟩)) := by
      intro k; induction k with
      | zero =>
        intro _; rw [show t' ⟨0, Nat.succ_pos M⟩ = 0 from ht'0, Set.Icc_self]
        exact ⟨fun _ hx _ hy _ => by rw [hx, hy],
          fun _ hx _ hy => by rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]; simp⟩
      | succ k ih =>
        intro hk; obtain ⟨ha1, hl1⟩ := ih (Nat.le_of_lt hk); let j : Fin M := ⟨k, hk⟩
        refine glue_antitone_lip (ht'0 ▸ ht'_mono (Fin.zero_le _))
          (ht'_mono (Fin.castSucc_le_succ j)) m.hzDotMax.le ha1 (fun x hx y hy hxy => by
            rw [hpw_seg j x hx, hpw_seg j y hy]; dsimp only [segFun]; split_ifs
            exacts [le_rfl, by nlinarith [m.hzDotMax]]) hl1
          (lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy => by
            rw [hpw_seg j x hx, hpw_seg j y hy, Real.dist_eq, Real.dist_eq,
              Real.coe_toNNReal _ m.hzDotMax.le]; dsimp only [segFun]; split_ifs
            · rw [sub_self, abs_zero]; exact mul_nonneg m.hzDotMax.le (abs_nonneg _)
            · rw [show (z' j.castSucc - m.zDotMax * (x - t' j.castSucc)) -
                  (z' j.castSucc - m.zDotMax * (y - t' j.castSucc)) = -m.zDotMax * (x - y) by ring,
                abs_mul, abs_neg, abs_of_pos m.hzDotMax])
    exact (show t' ⟨M, Nat.lt_succ_of_le le_rfl⟩ = T from ht'M) ▸ hpref M le_rfl
  have hknot : ∀ᵐ s : ℝ, s ∉ (Finset.univ.image t' : Finset ℝ) := ae_iff.mpr
    (((Finset.univ.image t').finite_toSet.subset fun _ h => not_not.mp h).measure_zero volume)
  have hopen {s : ℝ} (hs : s ∈ Set.Icc 0 T) (hs_not : s ∉ (Finset.univ.image t' : Finset ℝ)) :
      ∃ j : Fin M, t' j.castSucc < s ∧ s < t' j.succ := by
    obtain ⟨j, hj_lo, hj_hi⟩ := fin_interval_of_mem (ht'0.symm ▸ hs.1) (lt_of_le_of_ne
      (ht'M.symm ▸ hs.2)
      fun h => hs_not (Finset.mem_image.mpr ⟨Fin.last M, Finset.mem_univ _, h.symm⟩))
    exact ⟨j, lt_of_le_of_ne hj_lo fun h =>
      hs_not (Finset.mem_image.mpr ⟨j.castSucc, Finset.mem_univ _, h⟩), hj_hi⟩
  have hderiv : ∀ᵐ s ∂volume.restrict (Set.Icc 0 T), HasDerivAt pwZ (deriv pwZ s) s ∧
      deriv pwZ s ∈ Set.Icc (-m.zDotMax) 0 ∧
      (0 < pwZ s → pwZ s < m.zExit → deriv pwZ s = -m.zDotMax) := by
    rw [ae_restrict_iff' measurableSet_Icc]; filter_upwards [hknot] with s hs_not hs
    obtain ⟨j, hj_lo', hj_hi⟩ := hopen hs hs_not
    have hev : pwZ =ᶠ[𝓝 s] segFun j := Filter.eventually_of_mem (Ioo_mem_nhds hj_lo' hj_hi)
      fun u hu => hpw_seg j u ⟨hu.1.le, hu.2.le⟩
    by_cases hj : isHold j
    · have hd : HasDerivAt pwZ 0 s := (hasDerivAt_const s (z' j.castSucc)).congr_of_eventuallyEq
        (hev.mono fun u hu => by rw [hu]; simp [segFun, hj])
      have hpw_eq : pwZ s = z' j.castSucc := by
        rw [hpw_seg j s ⟨hj_lo'.le, hj_hi.le⟩]; simp [segFun, hj]
      refine ⟨hd.deriv.symm ▸ hd, by rw [hd.deriv]; exact ⟨neg_nonpos.mpr m.hzDotMax.le, le_rfl⟩,
        fun _ _ => by linarith [hpw_eq ▸ ((hhold_spec j hj).2 (hj_lo'.trans hj_hi)).2]⟩
    · have hd : HasDerivAt pwZ (-m.zDotMax) s :=
        ((hasDerivAt_const s (z' j.castSucc)).sub (((hasDerivAt_id' s).sub_const
          (t' j.castSucc)).const_mul m.zDotMax)).congr_of_eventuallyEq
            (hev.mono fun u hu => by rw [hu]; simp [segFun, hj]) |>.congr_deriv (by ring)
      exact ⟨hd.deriv.symm ▸ hd, by rw [hd.deriv]; exact ⟨le_rfl, neg_nonpos.mpr m.hzDotMax.le⟩,
        fun _ _ => hd.deriv⟩
  let traj : DepthTrajectory m 0 :=
    { horizon := T, hhorizon := hT, z := pwZ,
      hz_ac := (Set.uIcc_of_le hT ▸ hanti_lip.2).absolutelyContinuousOnInterval,
      hz_range := fun s hs => ⟨hpwT ▸ hanti_lip.1 hs ⟨hT, le_rfl⟩ hs.2,
        (hpw0 ▸ hanti_lip.1 ⟨le_rfl, hT⟩ hs hs.1).trans m.hzStart.2⟩,
      hz_start := hpw0, hz_end := hpwT,
      hz_first_hit := fun s hs => by
        obtain ⟨j, hj_lo, hj_hi⟩ := fin_interval_of_mem (ht'0.symm ▸ hs.1) (ht'M.symm ▸ hs.2)
        rw [hpw_seg j s ⟨hj_lo, hj_hi.le⟩]; dsimp only [segFun]; split_ifs with hj
        · exact m.hzExit_pos.trans_le ((hhold_spec j hj).2 (hj_lo.trans_lt hj_hi)).2
        · linarith [htrans_spec j hj, mul_pos m.hzDotMax (sub_pos.mpr hj_hi), (hz'_range j.succ).1],
      hz_rate := hderiv.mono fun _ h => ⟨h.1, h.2.1⟩, hz_exit := hderiv.mono fun _ h => h.2.2 }
  let gDef : G := (m.exists_feasibleGas ⟨le_rfl, m.hzMax⟩).choose
  let pwG : ℝ → G := pwGasRec t' gSeg gDef M
  have hg_feas : ∀ᵐ s ∂volume.restrict (Set.Icc 0 T), m.IsFeasibleGas (pwZ s) (pwG s) := by
    rw [ae_restrict_iff' measurableSet_Icc]; filter_upwards [hknot] with s hs_not hs
    obtain ⟨j, hj_lo', hj_hi⟩ := hopen hs hs_not
    have hlo : z' j.succ ≤ pwZ s :=
      ((hpw_seg j (t' j.succ) ⟨ht'_mono (Fin.castSucc_le_succ j), le_rfl⟩).trans
        (hseg_end j).2) ▸ hanti_lip.1 hs ⟨ht'0 ▸ ht'_mono (Fin.zero_le _),
          (ht'_mono (Fin.le_last _)).trans_eq ht'M⟩ hj_hi.le
    have hhi : pwZ s ≤ z' j.castSucc :=
      ((hpw_seg j (t' j.castSucc) ⟨le_rfl, ht'_mono (Fin.castSucc_le_succ j)⟩).trans
        (hseg_end j).1) ▸ hanti_lip.1 ⟨ht'0 ▸ ht'_mono (Fin.zero_le _),
          (ht'_mono (Fin.le_last _)).trans_eq ht'M⟩ hs hj_lo'.le
    dsimp only [pwG]; rw [pwGasRec_eq_on ht'_mono gSeg gDef le_rfl j.2 ⟨hj_lo', hj_hi.le⟩]
    exact hgSeg_feas j (hj_lo'.trans hj_hi) _ ⟨hlo, hhi⟩
  exact ⟨⟨traj, pwG, pwGasRec_measurable t' gSeg gDef M, hg_feas⟩, rfl, hpw_seg,
    fun j s hs => pwGasRec_eq_on ht'_mono gSeg gDef le_rfl j.2 ⟨hs.1, hs.2.le⟩⟩

private lemma seg_overlap_l1_bound {T a b a' b' d B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hd : 0 ≤ d)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) (hda : |a' - a| ≤ d) (hdb : |b' - b| ≤ d)
    {diff : ℝ → ℝ} (hint : IntervalIntegrable diff volume 0 T)
    (hbdd : ∀ s ∈ Set.Icc a b, diff s ≤ B) (hov : ∀ s ∈ Set.Ioo a b ∩ Set.Ioo a' b', diff s ≤ C) :
    ∫ s in a..b, diff s ≤ 2 * B * d + (b - a) * C := by
  let u := min b (max a a'); let v := max u (min b b')
  have hau : a ≤ u := le_min hab (le_max_left _ _); have huv : u ≤ v := le_max_left _ _
  have hvb : v ≤ b := max_le (min_le_left _ _) (min_le_left _ _)
  have hint_sub {x y : ℝ} (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) :
      IntervalIntegrable diff volume x y := hint.mono_set (by
    rw [Set.uIcc_of_le (ha.trans (hab.trans hb)), Set.uIcc_of_le hxy]
    exact Set.Icc_subset_Icc (ha.trans hax) (hyb.trans hb))
  have h_bdd {x y : ℝ} (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) :
      ∫ s in x..y, diff s ≤ (y - x) * B :=
    (intervalIntegral.integral_mono_on hxy (hint_sub hax hxy hyb)
      (intervalIntegrable_const (μ := volume) (c := B)) fun s hs =>
        hbdd s ⟨hax.trans hs.1, hs.2.trans hyb⟩).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul])
  have h1 : ∫ s in a..u, diff s ≤ B * d := (h_bdd le_rfl hau (huv.trans hvb)).trans
    ((mul_le_mul_of_nonneg_right ((sub_le_sub_right (min_le_right b _) a).trans
      (sub_le_iff_le_add'.mpr (max_le (le_add_of_nonneg_right hd)
        (by linarith only [(abs_le.mp hda).2])))) hB).trans_eq (mul_comm _ _))
  have h3 : ∫ s in v..b, diff s ≤ B * d := by
    have hlo : b - d ≤ min b b' := le_min (sub_le_self b hd) (by linarith only [(abs_le.mp hdb).1])
    have hle : b - v ≤ d := by linarith only [hlo, le_max_right u (min b b')]
    exact (h_bdd (hau.trans huv) hvb le_rfl).trans
      ((mul_le_mul_of_nonneg_right hle hB).trans_eq (mul_comm _ _))
  have h2 : ∫ s in u..v, diff s ≤ (b - a) * C := by
    rcases eq_or_lt_of_le huv with huv_eq | huv_lt
    · rw [huv_eq, intervalIntegral.integral_same]; exact mul_nonneg (sub_nonneg.mpr hab) hC
    · have hu_lt : u < min b b' := (lt_max_iff.mp huv_lt).resolve_left (lt_irrefl u)
      have hv_eq : v = min b b' := max_eq_right_of_lt hu_lt
      have hu_eq : u = max a a' := min_eq_right_of_lt (by
        have hlt_b : u < b := hu_lt.trans_le (min_le_left _ _)
        by_contra hle; exact absurd (min_eq_left (not_lt.mp hle) ▸ hlt_b) (lt_irrefl b))
      have hne (c : ℝ) : ∀ᵐ s : ℝ, s ≠ c := by simp [ae_iff, measure_singleton]
      have hae : ∀ᵐ s ∂volume.restrict (Set.Icc u v), diff s ≤ C := by
        rw [ae_restrict_iff' measurableSet_Icc]; filter_upwards [hne u, hne v] with s hsu hsv hs
        have hso : s ∈ Set.Ioo u v := ⟨lt_of_le_of_ne hs.1 hsu.symm, lt_of_le_of_ne hs.2 hsv⟩
        exact hov s ⟨⟨hau.trans_lt hso.1, hso.2.trans_le hvb⟩,
          ⟨(le_max_right a a').trans_lt (hu_eq ▸ hso.1), hso.2.trans_le (hv_eq ▸ min_le_right _ _)⟩⟩
      exact (intervalIntegral.integral_mono_ae_restrict huv_lt.le (hint_sub hau huv hvb)
        (intervalIntegrable_const (μ := volume) (c := C)) hae).trans (by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by linarith only [hau, hvb]) hC)
  have hadd : ∫ s in a..b, diff s =
      (∫ s in a..u, diff s) + (∫ s in u..v, diff s) + ∫ s in v..b, diff s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_sub le_rfl (hau.trans huv) hvb)
        (hint_sub (hau.trans huv) hvb le_rfl), ← intervalIntegral.integral_add_adjacent_intervals
        (hint_sub le_rfl hau (huv.trans hvb)) (hint_sub hau huv hvb)]
  linarith only [h1, h2, h3, hadd]

private lemma tissueState_l1_le_driving_L1 [Finite G] [MeasurableSpace G]
    [MeasurableSingletonClass G] {m : DecompressionModel G} (q p : PureProfile m) {T : ℝ}
    (hqT : q.horizon = T) (hpT : p.horizon = T) {s : ℝ} (hs : s ∈ Set.Icc 0 T) :
    ∑ i : Fin m.n, |q.tissueState s i - p.tissueState s i| ≤ (∑ i : Fin m.n, m.rateConst i) *
      ∫ u in (0 : ℝ)..T, |q.drivingInput u - p.drivingInput u| := by
  have hT_nn : 0 ≤ T := hs.1.trans hs.2; rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_; have hk := m.rateConst_pos i
  have hsub_t := Set.uIcc_of_le hT_nn ▸ Set.uIcc_of_le hs.1 ▸ Set.Icc_subset_Icc_right hs.2
  have he_c : ContinuousOn (fun u => Real.exp (-m.rateConst i * (s - u))) (Set.uIcc 0 s) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
  have hdiff : q.tissueState s i - p.tissueState s i = m.rateConst i * ∫ u in (0 : ℝ)..s,
      Real.exp (-m.rateConst i * (s - u)) * (q.drivingInput u - p.drivingInput u) := by
    rw [pure_tissueState_eq, pure_tissueState_eq, m.tissuePath_apply, m.tissuePath_apply,
      tissueCoord_val, tissueCoord_val, ← show (fun u => Real.exp (-m.rateConst i * (s - u)) *
        q.drivingInput u - Real.exp (-m.rateConst i * (s - u)) * p.drivingInput u) = fun u =>
        Real.exp (-m.rateConst i * (s - u)) * (q.drivingInput u - p.drivingInput u) from
        funext fun _ => by ring, intervalIntegral.integral_sub
        (((hqT ▸ q.drivingInput_intervalIntegrable).mono_set hsub_t).continuousOn_mul he_c)
        (((hpT ▸ p.drivingInput_intervalIntegrable).mono_set hsub_t).continuousOn_mul he_c)]; ring
  rw [hdiff, abs_mul, abs_of_pos hk]; refine mul_le_mul_of_nonneg_left ?_ hk.le
  rw [← Real.norm_eq_abs]
  have hint :=
    ((hqT ▸ q.drivingInput_intervalIntegrable).sub (hpT ▸ p.drivingInput_intervalIntegrable)).norm
  refine (intervalIntegral.norm_integral_le_of_norm_le hs.1 ?_ (hint.mono_set hsub_t)).trans ?_
  · filter_upwards with u hu; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith [hk, hu.2]))
  · have hsum := intervalIntegral.integral_add_adjacent_intervals (hint.mono_set hsub_t)
      (hint.mono_set
        (Set.uIcc_of_le hT_nn ▸ Set.uIcc_of_le hs.2 ▸ Set.Icc_subset_Icc_left hs.1))
    have hnn : 0 ≤ ∫ u in s..T, |q.drivingInput u - p.drivingInput u| :=
      intervalIntegral.integral_nonneg hs.2 fun _ _ => abs_nonneg _
    simp_rw [Real.norm_eq_abs] at hsum ⊢; linarith only [hsum, hnn]

private noncomputable def snapTau [MeasurableSpace G] {m : DecompressionModel G}
    (p : PureProfile m) {M0 : ℕ} (t0 : Fin (M0 + 1) → ℝ) (j : Fin M0) : ℝ :=
  if p.z (t0 j.succ) = p.z (t0 j.castSucc) then t0 j.succ - t0 j.castSucc else 0

private noncomputable def snapZ [Fintype G] [MeasurableSpace G] {m : DecompressionModel G}
    (Z : DepthGrid m) (p : PureProfile m) {M0 : ℕ} (t0 : Fin (M0 + 1) → ℝ)
    (k : Fin (M0 + 1)) : ℝ := snapToDepthGrid Z (p.z (t0 k))

private noncomputable def snapT [Fintype G] [MeasurableSpace G] {m : DecompressionModel G}
    (Z : DepthGrid m) (p : PureProfile m) {M0 : ℕ} (t0 : Fin (M0 + 1) → ℝ)
    (k : Fin (M0 + 1)) : ℝ :=
  (∑ j : Fin M0, if j.1 < k.1 then snapTau p t0 j else 0) +
    (m.zStart - snapZ Z p t0 k) / m.zDotMax

private lemma snapT_spec [Fintype G] [MeasurableSpace G] {m : DecompressionModel G}
    (Z : DepthGrid m) (p : PureProfile m) {M0 : ℕ} (t0 : Fin (M0 + 1) → ℝ)
    (ht0_mono : Monotone t0) (ht0_0 : t0 0 = 0) (ht0_M : t0 (Fin.last M0) = p.horizon)
    (hseg0 : ∀ j : Fin M0,
      (∀ s ∈ Set.Icc (t0 j.castSucc) (t0 j.succ), p.z s = p.z (t0 j.castSucc)) ∨
      ∀ s ∈ Set.Icc (t0 j.castSucc) (t0 j.succ),
        p.z s = p.z (t0 j.castSucc) - m.zDotMax * (s - t0 j.castSucc)) :
    (∀ k : Fin (M0 + 1), t0 k ∈ Set.Icc 0 p.horizon) ∧ Antitone (snapZ Z p t0) ∧
    (∀ k, snapZ Z p t0 k ∈ Set.Icc 0 m.zMax) ∧ snapZ Z p t0 0 = m.zStart ∧
    snapZ Z p t0 (Fin.last M0) = 0 ∧ (∀ j, 0 ≤ snapTau p t0 j) ∧
    Monotone (snapT Z p t0) ∧ snapT Z p t0 0 = 0 ∧ snapT Z p t0 (Fin.last M0) = p.horizon ∧
    (∀ j : Fin M0, snapT Z p t0 j.succ - snapT Z p t0 j.castSucc =
      snapTau p t0 j + (snapZ Z p t0 j.castSucc - snapZ Z p t0 j.succ) / m.zDotMax) ∧
    (∀ k : Fin (M0 + 1), |snapT Z p t0 k - t0 k| ≤ 2 * Z.dz / m.zDotMax) ∧
    (∀ j : Fin M0, snapZ Z p t0 j.castSucc + m.zDotMax * snapT Z p t0 j.castSucc =
      p.z (t0 j.castSucc) + m.zDotMax * t0 j.castSucc) := by
  have hsnap := snapToDepthGrid_props Z
  have ht0_mem (k : Fin (M0 + 1)) : t0 k ∈ Set.Icc 0 p.horizon :=
    ⟨ht0_0 ▸ ht0_mono (Fin.zero_le k), (ht0_mono (Fin.le_last k)).trans_eq ht0_M⟩
  have hz'_anti : Antitone (snapZ Z p t0) := fun k₁ k₂ hk => hsnap.2 (p.hz_range _ (ht0_mem k₂))
    (p.hz_range _ (ht0_mem k₁)) (p.z_antitoneOn (ht0_mem k₁) (ht0_mem k₂) (ht0_mono hk))
  have ht'_step (j : Fin M0) : snapT Z p t0 j.succ - snapT Z p t0 j.castSucc =
      snapTau p t0 j + (snapZ Z p t0 j.castSucc - snapZ Z p t0 j.succ) / m.zDotMax := by
    dsimp only [snapT]; rw [Fin.val_succ, Fin.val_castSucc, sum_lt_succ (snapTau p t0) j.2]; ring
  have hτ_nn (j : Fin M0) : 0 ≤ snapTau p t0 j := by
    dsimp only [snapTau]; split_ifs
    exacts [sub_nonneg.mpr (ht0_mono (Fin.castSucc_le_succ j)), le_rfl]
  have ht0_form : ∀ k : Fin (M0 + 1), t0 k = (∑ j : Fin M0, if j.1 < k.1 then snapTau p t0 j
      else 0) + (m.zStart - p.z (t0 k)) / m.zDotMax :=
    Fin.induction (by simp [ht0_0, p.hz_start]) fun j ih => by
      rw [Fin.val_succ, sum_lt_succ (snapTau p t0) j.2]
      have ht0_step : t0 j.succ - t0 j.castSucc =
          snapTau p t0 j + (p.z (t0 j.castSucc) - p.z (t0 j.succ)) / m.zDotMax := by
        dsimp only [snapTau]; rcases hseg0 j with hh | ht
        · have heq := hh (t0 j.succ) ⟨ht0_mono (Fin.castSucc_le_succ j), le_rfl⟩
          rw [ite_eq_left_iff.mpr fun h => absurd heq h, heq, sub_self, zero_div, add_zero]
        · have heq := ht (t0 j.succ) ⟨ht0_mono (Fin.castSucc_le_succ j), le_rfl⟩
          by_cases h0 : t0 j.succ = t0 j.castSucc; · rw [h0]; simp
          · have hne : p.z (t0 j.succ) ≠ p.z (t0 j.castSucc) := by
              have := lt_of_le_of_ne (ht0_mono (Fin.castSucc_le_succ j)) (Ne.symm h0)
              nlinarith [m.hzDotMax]
            rw [ite_eq_right_iff.mpr fun h => absurd h hne, zero_add, heq]
            field_simp [m.hzDotMax.ne']; ring
      change t0 j.castSucc = _ at ih; rw [Fin.val_castSucc] at ih; linarith [ht0_step, ih, show
        (m.zStart - p.z (t0 j.castSucc)) / m.zDotMax + (p.z (t0 j.castSucc) - p.z (t0 j.succ)) /
        m.zDotMax = (m.zStart - p.z (t0 j.succ)) / m.zDotMax by ring]
  have hz'0 : snapZ Z p t0 0 = m.zStart := by
    dsimp only [snapZ]; rw [ht0_0, p.hz_start]; exact (hsnap.1 _ m.hzStart).2.2.2.2.1 rfl
  have hz'M : snapZ Z p t0 (Fin.last M0) = 0 := by
    dsimp only [snapZ]; rw [ht0_M, p.hz_end]; exact (hsnap.1 _ ⟨le_rfl, m.hzMax⟩).2.2.2.1 rfl
  refine ⟨ht0_mem, hz'_anti, fun k => Z.hsub (Finset.mem_coe.mpr
      (hsnap.1 _ (p.hz_range _ (ht0_mem k))).1), hz'0, hz'M, hτ_nn,
    Fin.monotone_iff_le_succ.mpr fun j => by
      have hnn := add_nonneg (hτ_nn j)
        (div_nonneg (sub_nonneg.mpr (hz'_anti (Fin.castSucc_le_succ j))) m.hzDotMax.le)
      linarith only [ht'_step j, hnn],
    by dsimp only [snapT]; rw [hz'0, sub_self, zero_div]; simp,
    by have h := ht0_form (Fin.last M0); rw [ht0_M, p.hz_end, sub_zero] at h
       dsimp only [snapT]; rw [hz'M, sub_zero]; exact h.symm, ht'_step, fun k => by
      have hsub : snapT Z p t0 k - t0 k = (p.z (t0 k) - snapZ Z p t0 k) / m.zDotMax := by
        dsimp only [snapT]; linear_combination -(ht0_form k)
      rw [hsub, abs_div, abs_of_pos m.hzDotMax]; dsimp only [snapZ]
      rw [abs_of_nonneg (sub_nonneg.mpr (hsnap.1 _ (p.hz_range _ (ht0_mem k))).2.1)]
      exact div_le_div_of_nonneg_right (hsnap.1 _ (p.hz_range _ (ht0_mem k))).2.2.1 m.hzDotMax.le,
    fun j => by
      have h1 : m.zDotMax * snapT Z p t0 j.castSucc = m.zDotMax *
          (∑ i : Fin M0, if i.1 < j.castSucc.1 then snapTau p t0 i else 0) +
          (m.zStart - snapZ Z p t0 j.castSucc) := by
        dsimp only [snapT]; rw [mul_add, mul_div_cancel₀ _ m.hzDotMax.ne']
      have h2 := congrArg (m.zDotMax * ·) (ht0_form j.castSucc)
      rw [mul_add, mul_div_cancel₀ _ m.hzDotMax.ne'] at h2; linarith only [h1, h2]⟩

private lemma snap_seg_feasible [Fintype G] [MeasurableSpace G] {m : DecompressionModel G}
    (Z : DepthGrid m) (p : PureProfile m) {M0 : ℕ} (t0 : Fin (M0 + 1) → ℝ)
    (ht0_mono : Monotone t0) (ht0_0 : t0 0 = 0) (ht0_M : t0 (Fin.last M0) = p.horizon)
    (hseg0 : ∀ j : Fin M0,
      ((∀ s ∈ Set.Icc (t0 j.castSucc) (t0 j.succ), p.z s = p.z (t0 j.castSucc)) ∨
       (∀ s ∈ Set.Icc (t0 j.castSucc) (t0 j.succ),
         p.z s = p.z (t0 j.castSucc) - m.zDotMax * (s - t0 j.castSucc))) ∧
      ∃ g : G, ∀ s ∈ Set.Ioo (t0 j.castSucc) (t0 j.succ), p.g s = g) (gSeg : Fin M0 → G)
    (hgSeg_eq : ∀ j : Fin M0, ∀ s ∈ Set.Ioo (t0 j.castSucc) (t0 j.succ), p.g s = gSeg j) :
    ∀ j : Fin M0, snapT Z p t0 j.castSucc < snapT Z p t0 j.succ →
      ∀ z ∈ Set.Icc (snapZ Z p t0 j.succ) (snapZ Z p t0 j.castSucc),
        m.IsFeasibleGas z (gSeg j) := by
  have ⟨ht0_mem, _, _, _, _, _, _, _, _, ht'_step, _, _⟩ :=
    snapT_spec Z p t0 ht0_mono ht0_0 ht0_M fun j => (hseg0 j).1
  intro j hlt z hz
  have ht0_lt : t0 j.castSucc < t0 j.succ := by
    by_contra hle; have heq := le_antisymm (ht0_mono (Fin.castSucc_le_succ j)) (not_lt.mp hle)
    have hzeq : snapZ Z p t0 j.succ = snapZ Z p t0 j.castSucc := by dsimp only [snapZ]; rw [heq]
    have hτ0 : snapTau p t0 j = 0 := by dsimp only [snapTau]; rw [heq, sub_self, ite_self]
    have hst := ht'_step j
    rw [hzeq, sub_self, zero_div, hτ0, add_zero, sub_eq_zero] at hst; linarith only [hst, hlt]
  have hfeas_open (a b : ℝ) (hab : a < b)
      (hsub : Set.Ioo a b ⊆ Set.Ioo (t0 j.castSucc) (t0 j.succ)) :
      ∃ s ∈ Set.Ioo a b, m.IsFeasibleGas (p.z s) (gSeg j) := by
    have hex : ∃ s ∈ Set.Ioo a b, m.IsFeasibleGas (p.z s) (p.g s) := by
      by_contra hnone; push Not at hnone
      have hae := ((ae_restrict_iff' measurableSet_Icc).mp p.hg_feas).mono fun s hs hsIoo =>
        hnone s hsIoo (hs ⟨(ht0_mem j.castSucc).1.trans (hsub hsIoo).1.le,
          (hsub hsIoo).2.le.trans (ht0_mem j.succ).2⟩)
      have hzero : volume (Set.Ioo a b) = 0 := by
        simpa [Measure.restrict_apply_univ] using
          ae_iff.mp ((ae_restrict_iff' measurableSet_Ioo).mpr hae)
      rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hzero; linarith only [hab, hzero]
    obtain ⟨s, hs, hfs⟩ := hex; exact ⟨s, hs, (hgSeg_eq j s (hsub hs)) ▸ hfs⟩
  have hsnap := snapToDepthGrid_props Z
  by_cases hjh : p.z (t0 j.succ) = p.z (t0 j.castSucc)
  · obtain ⟨s, hs, hfs⟩ := hfeas_open (t0 j.castSucc) (t0 j.succ) ht0_lt fun _ h => h
    have hpz_eq : p.z s = p.z (t0 j.castSucc) := ((hseg0 j).1).elim (fun hh => hh s
      ⟨hs.1.le, hs.2.le⟩) fun ht => absurd (ht (t0 j.succ) ⟨ht0_lt.le, le_rfl⟩)
      (by have := m.hzDotMax; nlinarith)
    have hzeq : snapZ Z p t0 j.succ = snapZ Z p t0 j.castSucc := by dsimp only [snapZ]; rw [hjh]
    rw [hzeq] at hz; rw [le_antisymm hz.2 hz.1]
    rcases snap_cell_mem Z (p.hz_range _ (ht0_mem j.castSucc)) with ⟨_, _, heq⟩ | ⟨r, hr1, hr2⟩
    · dsimp only [snapZ]; rw [heq]; exact hpz_eq ▸ hfs
    · exact feasible_on_cell_closure (gSeg j) r hr1 (hpz_eq ▸ hfs) _ hr2
  · have htran : ∀ s ∈ Set.Icc (t0 j.castSucc) (t0 j.succ),
        p.z s = p.z (t0 j.castSucc) - m.zDotMax * (s - t0 j.castSucc) :=
      ((hseg0 j).1).resolve_left fun hh => hjh (hh _ ⟨ht0_lt.le, le_rfl⟩)
    have hdz_eq : p.z (t0 j.castSucc) - p.z (t0 j.succ) =
        m.zDotMax * (t0 j.succ - t0 j.castSucc) := by
      linarith only [htran (t0 j.succ) ⟨ht0_lt.le, le_rfl⟩]
    have hpz_lo : p.z (t0 j.succ) < p.z (t0 j.castSucc) := by nlinarith [m.hzDotMax, ht0_lt, hdz_eq]
    have h_on_orig : ∀ y ∈ Set.Icc (p.z (t0 j.succ)) (p.z (t0 j.castSucc)),
        m.IsFeasibleGas y (gSeg j) := fun _ hy =>
      (isFeasibleGas_closed (gSeg j)).closure_subset_iff.mpr
        (fun y' (hy' : y' ∈ Set.Ioo (p.z (t0 j.succ)) (p.z (t0 j.castSucc))) => by
          let u := t0 j.castSucc + (p.z (t0 j.castSucc) - y') / m.zDotMax
          have hu1 : t0 j.castSucc < u :=
            lt_add_of_pos_right _ (div_pos (sub_pos.mpr hy'.2) m.hzDotMax)
          have hnum : p.z (t0 j.castSucc) - y' < (t0 j.succ - t0 j.castSucc) * m.zDotMax := by
            linarith only [hdz_eq, hy'.1]
          have hu2 : u < t0 j.succ := by
            have hd := (div_lt_iff₀ m.hzDotMax).mpr hnum; linarith only [hd]
          obtain ⟨s1, hs1, hfs1⟩ := hfeas_open (t0 j.castSucc) u hu1 fun _ h => ⟨h.1, h.2.trans hu2⟩
          obtain ⟨s2, hs2, hfs2⟩ := hfeas_open u (t0 j.succ) hu2 fun _ h => ⟨hu1.trans h.1, h.2⟩
          have hmu : m.zDotMax * (u - t0 j.castSucc) = p.z (t0 j.castSucc) - y' := by
            dsimp only [u]; rw [add_sub_cancel_left, mul_div_cancel₀ _ m.hzDotMax.ne']
          exact isFeasibleGas_between
            (by rw [htran s2 ⟨(hu1.trans hs2.1).le, hs2.2.le⟩]; nlinarith [m.hzDotMax, hs2.1, hmu])
            (by rw [htran s1 ⟨hs1.1.le, (hs1.2.trans hu2).le⟩]; nlinarith [m.hzDotMax, hs1.2, hmu])
            hfs2 hfs1) (by rw [closure_Ioo hpz_lo.ne]; exact hy)
    rcases le_or_gt (p.z (t0 j.succ)) z with hge | hltz
    · exact h_on_orig z ⟨hge, hz.2.trans (hsnap.1 _ (p.hz_range _ (ht0_mem j.castSucc))).2.1⟩
    · rcases snap_cell_mem Z (p.hz_range _ (ht0_mem j.succ)) with ⟨_, _, h_sn⟩ | ⟨r, hr1, hr2⟩
      · have hsn' : snapZ Z p t0 j.succ = p.z (t0 j.succ) := h_sn; linarith only [hz.1, hltz, hsn']
      · let P := m.feasibilityPartition
        let y_mid := (p.z (t0 j.succ) + min (P.endpoints r.succ) (p.z (t0 j.castSucc))) / 2
        have hyt : p.z (t0 j.succ) < min (P.endpoints r.succ) (p.z (t0 j.castSucc)) :=
          lt_min hr1.2 hpz_lo
        exact feasible_on_cell_closure (gSeg j) r
          ⟨lt_of_lt_of_le hr1.1 (by dsimp only [y_mid]; linarith only [hyt]), by
            dsimp only [y_mid]
            linarith only [min_le_left (P.endpoints r.succ) (p.z (t0 j.castSucc)), hyt]⟩
          (h_on_orig y_mid ⟨by dsimp only [y_mid]; linarith only [hyt], by
            dsimp only [y_mid]
            linarith only [min_le_right (P.endpoints r.succ) (p.z (t0 j.castSucc)), hyt]⟩)
          z ⟨hr2.1.trans hz.1, hltz.le.trans hr1.2.le⟩

private lemma snap_z_err [Fintype G] [MeasurableSpace G] {m : DecompressionModel G}
    (Z : DepthGrid m) (p q : PureProfile m) {M0 : ℕ} (t0 : Fin (M0 + 1) → ℝ)
    (ht0_mono : Monotone t0) (ht0_0 : t0 0 = 0) (ht0_M : t0 (Fin.last M0) = p.horizon)
    (hq_hor : q.horizon = p.horizon)
    (hseg0 : ∀ j : Fin M0,
      (∀ s ∈ Set.Icc (t0 j.castSucc) (t0 j.succ), p.z s = p.z (t0 j.castSucc)) ∨
      ∀ s ∈ Set.Icc (t0 j.castSucc) (t0 j.succ),
        p.z s = p.z (t0 j.castSucc) - m.zDotMax * (s - t0 j.castSucc))
    (hq_z : ∀ j : Fin M0, ∀ s ∈ Set.Icc (snapT Z p t0 j.castSucc) (snapT Z p t0 j.succ), q.z s =
      if p.z (t0 j.succ) = p.z (t0 j.castSucc) then snapZ Z p t0 j.castSucc
      else snapZ Z p t0 j.castSucc - m.zDotMax * (s - snapT Z p t0 j.castSucc)) :
    ∀ s ∈ Set.Icc 0 p.horizon, |q.z s - p.z s| ≤ 4 * Z.dz := by
  have ⟨ht0_mem, _, _, _, _, _, ht'_mono, ht'0, ht'M, _, ht'_diff, hfk_rel⟩ :=
    snapT_spec Z p t0 ht0_mono ht0_0 ht0_M hseg0
  have hsnap := snapToDepthGrid_props Z; intro s hs
  rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
  · rw [show q.z p.horizon = 0 from hq_hor ▸ q.hz_end, p.hz_end, sub_self, abs_zero]
    linarith only [Z.hdz_pos]
  · obtain ⟨j, hj_lo, hj_hi⟩ := fin_interval_of_mem (ht0_0.symm ▸ hs.1) (ht0_M.symm ▸ hs_lt)
    have hsj : s ∈ Set.Icc (t0 j.castSucc) (t0 j.succ) := ⟨hj_lo, hj_hi.le⟩
    let t' := snapT Z p t0; let z' := snapZ Z p t0
    let s' := max (t' j.castSucc) (min (t' j.succ) s)
    have hs'_mem : s' ∈ Set.Icc (t' j.castSucc) (t' j.succ) :=
      ⟨le_max_left _ _, max_le (ht'_mono (Fin.castSucc_le_succ j)) (min_le_left _ _)⟩
    have hss'_le : |s' - s| ≤ 2 * Z.dz / m.zDotMax := by
      have ha := (abs_le.mp (ht'_diff j.castSucc)).2; have hb := (abs_le.mp (ht'_diff j.succ)).1
      have hd := div_nonneg (mul_nonneg zero_le_two Z.hdz_pos.le) m.hzDotMax.le
      have hlo : s - 2 * Z.dz / m.zDotMax ≤ s' :=
        (le_min (by linarith only [hsj.2, hb]) (sub_le_self s hd)).trans (le_max_right _ _)
      have hhi : s' ≤ s + 2 * Z.dz / m.zDotMax :=
        max_le (by linarith only [hsj.1, ha]) ((min_le_right _ _).trans (le_add_of_nonneg_right hd))
      exact abs_le.mpr ⟨by linarith only [hlo], by linarith only [hhi]⟩
    have hqz_lip : |q.z s - q.z s'| ≤ 2 * Z.dz := by
      have hlip := (q.z_lipschitzOnWith).dist_le_mul s (hq_hor ▸ hs) s'
        ⟨(ht'0 ▸ ht'_mono (Fin.zero_le j.castSucc)).trans hs'_mem.1,
         hs'_mem.2.trans ((ht'_mono (Fin.le_last j.succ)).trans_eq (ht'M.trans hq_hor.symm))⟩
      simp only [Real.dist_eq, Real.coe_toNNReal _ m.hzDotMax.le, abs_sub_comm s s'] at hlip
      exact hlip.trans ((mul_le_mul_of_nonneg_left hss'_le m.hzDotMax.le).trans_eq
        (mul_div_cancel₀ _ m.hzDotMax.ne'))
    have hmid_err : |q.z s' - p.z s| ≤ 2 * Z.dz := by
      rw [hq_z j s' hs'_mem]; rcases hseg0 j with hhold | htrans
      · have heq := hhold (t0 j.succ) ⟨ht0_mono (Fin.castSucc_le_succ j), le_rfl⟩
        rw [ite_eq_left_iff.mpr fun h => absurd heq h, hhold s hsj, abs_sub_comm]
        have hsj0 := hsnap.1 _ (p.hz_range _ (ht0_mem j.castSucc))
        dsimp only [z', snapZ]; rw [abs_of_nonneg (sub_nonneg.mpr hsj0.2.1)]; exact hsj0.2.2.1
      · by_cases heq : p.z (t0 j.succ) = p.z (t0 j.castSucc)
        · rw [ite_eq_left_iff.mpr fun h => absurd heq h, htrans s hsj]
          have h0 : t0 j.succ = t0 j.castSucc := by
            have := htrans (t0 j.succ) ⟨ht0_mono (Fin.castSucc_le_succ j), le_rfl⟩
            nlinarith [m.hzDotMax]
          rw [le_antisymm (hsj.2.trans_eq h0) hsj.1, sub_self, mul_zero, sub_zero, abs_sub_comm]
          have hsj0 := hsnap.1 _ (p.hz_range _ (ht0_mem j.castSucc))
          dsimp only [z', snapZ]; rw [abs_of_nonneg (sub_nonneg.mpr hsj0.2.1)]; exact hsj0.2.2.1
        · have hfk := hfk_rel j
          rw [ite_eq_right_iff.mpr fun h => absurd h heq, htrans s hsj,
            show z' j.castSucc - m.zDotMax * (s' - t' j.castSucc) - (p.z (t0 j.castSucc) -
              m.zDotMax * (s - t0 j.castSucc)) = m.zDotMax * (s - s') by linarith only [hfk],
            abs_mul, abs_of_pos m.hzDotMax, abs_sub_comm s s']
          exact (mul_le_mul_of_nonneg_left hss'_le m.hzDotMax.le).trans_eq
            (mul_div_cancel₀ _ m.hzDotMax.ne')
    exact (abs_sub_le (q.z s) (q.z s') (p.z s)).trans (by linarith only [hqz_lip, hmid_err])

private lemma snap_driving_L1_le [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {m : DecompressionModel G} {Tmax : ℝ} (mStops : ℕ) (hm0_pos : 0 < m.zStart)
    (Z : DepthGrid m) (p q : PureProfile m) {M0 : ℕ} (t0 : Fin (M0 + 1) → ℝ)
    (hp_hor : p.horizon ≤ Tmax) (hM0 : M0 ≤ 2 * mStops + 1)
    (ht0_mono : Monotone t0) (ht0_0 : t0 0 = 0) (ht0_M : t0 (Fin.last M0) = p.horizon)
    (hq_hor : q.horizon = p.horizon) (gSeg : Fin M0 → G)
    (hgSeg_eq : ∀ j : Fin M0, ∀ s ∈ Set.Ioo (t0 j.castSucc) (t0 j.succ), p.g s = gSeg j)
    (hq_g : ∀ j : Fin M0, ∀ s ∈ Set.Ioo (snapT Z p t0 j.castSucc) (snapT Z p t0 j.succ),
      q.g s = gSeg j)
    (ht'_diff : ∀ k : Fin (M0 + 1), |snapT Z p t0 k - t0 k| ≤ 2 * Z.dz / m.zDotMax)
    (hz_err : ∀ s ∈ Set.Icc 0 p.horizon, |q.z s - p.z s| ≤ 4 * Z.dz) :
    ∫ s in (0 : ℝ)..p.horizon, |q.drivingInput s - p.drivingInput s| ≤
      (4 * m.gamma + 4 * (2 * (mStops : ℝ) + 1) * (qMax m / m.zDotMax) *
        (m.zDotMax / m.zStart)) * Z.dz * Tmax := by
  let diff : ℝ → ℝ := fun s => |q.drivingInput s - p.drivingInput s|
  have hint_diff : IntervalIntegrable diff volume 0 p.horizon :=
    ((hq_hor ▸ q.drivingInput_intervalIntegrable).sub p.drivingInput_intervalIntegrable).norm
  have ht0_mem (k : Fin (M0 + 1)) : t0 k ∈ Set.Icc 0 p.horizon :=
    ⟨ht0_0 ▸ ht0_mono (Fin.zero_le k), (ht0_mono (Fin.le_last k)).trans_eq ht0_M⟩
  rw [show ∫ s in (0 : ℝ)..p.horizon, diff s = ∫ s in t0 0..t0 (Fin.last M0), diff s by
      rw [ht0_0, ht0_M],
    sum_integral_fin_partition ht0_mono (by rw [ht0_0, ht0_M]; exact hint_diff)]
  have hseg_L1 (j : Fin M0) : ∫ s in t0 j.castSucc..t0 j.succ, diff s ≤
      4 * (qMax m / m.zDotMax) * Z.dz + (t0 j.succ - t0 j.castSucc) * (4 * m.gamma * Z.dz) :=
    (seg_overlap_l1_bound (B := qMax m) (C := 4 * m.gamma * Z.dz) (qMax_nonneg m)
      (by positivity [m.hgamma, Z.hdz_pos]) (div_nonneg (mul_nonneg zero_le_two Z.hdz_pos.le)
        m.hzDotMax.le) (ht0_mem j.castSucc).1 (ht0_mono (Fin.castSucc_le_succ j))
      (ht0_mem j.succ).2 (ht'_diff j.castSucc) (ht'_diff j.succ) hint_diff
      (fun s hs => by
        have hs_all : s ∈ Set.Icc 0 p.horizon :=
          ⟨(ht0_mem j.castSucc).1.trans hs.1, hs.2.trans (ht0_mem j.succ).2⟩
        dsimp only [diff]; rw [pure_drivingInput_eq, pure_drivingInput_eq, qMax_def, abs_le]
        exact ⟨by linarith only [m.inspiredInert_nonneg (q.g s) (q.hz_range s (hq_hor ▸ hs_all)).1,
            m.inspiredInert_le (g := p.g s) (p.hz_range s hs_all).1 (p.hz_range s hs_all).2],
          by linarith only [m.inspiredInert_nonneg (p.g s) (p.hz_range s hs_all).1,
            m.inspiredInert_le (g := q.g s) (q.hz_range s (hq_hor ▸ hs_all)).1
              (q.hz_range s (hq_hor ▸ hs_all)).2]⟩)
      (fun s hs => by
        have hs_all : s ∈ Set.Icc 0 p.horizon :=
          ⟨(ht0_mem j.castSucc).1.trans hs.1.1.le, hs.1.2.le.trans (ht0_mem j.succ).2⟩
        have hgeq : q.g s = p.g s := (hq_g j s hs.2).trans (hgSeg_eq j s hs.1).symm
        dsimp only [diff]; rw [pure_drivingInput_eq, pure_drivingInput_eq, hgeq,
          show m.inspiredInert (p.g s) (q.z s) - m.inspiredInert (p.g s) (p.z s) =
            m.inertFrac (p.g s) * (m.gamma * (q.z s - p.z s)) from by
              change m.inertFrac (p.g s) * (m.pSurf + m.gamma * q.z s - m.w) -
                m.inertFrac (p.g s) * (m.pSurf + m.gamma * p.z s - m.w) = _; ring,
          abs_mul, abs_mul, abs_of_nonneg (m.inertFrac_nonneg _), abs_of_pos m.hgamma]
        exact (mul_le_mul (m.inertFrac_le_one _) (mul_le_mul_of_nonneg_left (hz_err s hs_all)
          m.hgamma.le) (mul_nonneg m.hgamma.le (abs_nonneg _)) zero_le_one).trans_eq
          (by ring))).trans_eq (by ring)
  have hsum_le : (∑ j : Fin M0, ∫ s in t0 j.castSucc..t0 j.succ, diff s) ≤
      (M0 : ℝ) * (4 * (qMax m / m.zDotMax) * Z.dz) + p.horizon * (4 * m.gamma * Z.dz) := by
    refine (Finset.sum_le_sum fun j _ => hseg_L1 j).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      ← Finset.sum_mul, fin_sum_sub_telescope t0, ht0_M, ht0_0, sub_zero]
  have h1_le : 1 ≤ Tmax * (m.zDotMax / m.zStart) := by
    have := (div_le_iff₀ m.hzDotMax).mp (p.horizon_ge_transit.trans hp_hor)
    rw [← mul_div_assoc, le_div_iff₀ hm0_pos]; linarith only [this]
  have hstrip : (M0 : ℝ) * (4 * (qMax m / m.zDotMax) * Z.dz) ≤
      (4 * (2 * (mStops : ℝ) + 1) * (qMax m / m.zDotMax) * (m.zDotMax / m.zStart)) *
        Z.dz * Tmax := calc
    (M0 : ℝ) * (4 * (qMax m / m.zDotMax) * Z.dz)
      ≤ (2 * (mStops : ℝ) + 1) * (4 * (qMax m / m.zDotMax) * Z.dz) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hM0)
          (by positivity [qMax_nonneg m, m.hzDotMax, Z.hdz_pos])
    _ = (4 * (2 * (mStops : ℝ) + 1) * (qMax m / m.zDotMax) * Z.dz) * 1 := by ring
    _ ≤ (4 * (2 * (mStops : ℝ) + 1) * (qMax m / m.zDotMax) * Z.dz) *
          (Tmax * (m.zDotMax / m.zStart)) :=
        mul_le_mul_of_nonneg_left h1_le (by positivity [qMax_nonneg m, m.hzDotMax, Z.hdz_pos])
    _ = _ := by ring
  have hhor_le : p.horizon * (4 * m.gamma * Z.dz) ≤ 4 * m.gamma * Z.dz * Tmax :=
    (mul_le_mul_of_nonneg_right hp_hor (by positivity [m.hgamma, Z.hdz_pos])).trans_eq (by ring)
  linarith only [hsum_le, hstrip, hhor_le]

/-- **A-priori depth snapping (`thm:apriori`, part (a))**: snapping all stop depths of a segmented
profile with at most `2 * mStops + 1` alternating segments and horizon `≤ Tmax` onto a `DepthGrid Z`
preserves exact dwell total, exact transit duration `m.zStart / m.zDotMax`, and perturbs
`totalRisk` by at most `L_stop * Z.dz * Tmax`. -/
theorem apriori_depth_snapping (m : DecompressionModel G) [Fintype G] [MeasurableSpace G]
    [MeasurableSingletonClass G] {Tmax : ℝ} (hTmax : 0 ≤ Tmax) (mStops : ℕ) :
    ∃ L_stop : ℝ, 0 < L_stop ∧
      ∀ (Z : DepthGrid m) (p : PureProfile m) (M0 : ℕ) (t0 : Fin (M0 + 1) → ℝ),
        p.horizon ≤ Tmax → M0 ≤ 2 * mStops + 1 →
        Monotone t0 → t0 0 = 0 → t0 (Fin.last M0) = p.horizon →
        (∀ j : Fin M0,
          ((∀ s ∈ Set.Icc (t0 j.castSucc) (t0 j.succ), p.z s = p.z (t0 j.castSucc)) ∨
           (∀ s ∈ Set.Icc (t0 j.castSucc) (t0 j.succ),
             p.z s = p.z (t0 j.castSucc) - m.zDotMax * (s - t0 j.castSucc))) ∧
          ∃ g : G, ∀ s ∈ Set.Ioo (t0 j.castSucc) (t0 j.succ), p.g s = g) →
        ∃ (t' : Fin (M0 + 1) → ℝ) (q : PureProfile m) (τ : Fin M0 → ℝ),
          Monotone t' ∧ t' 0 = 0 ∧ t' (Fin.last M0) = q.horizon ∧ q.horizon = p.horizon ∧
          (∑ j : Fin M0, τ j) + m.zStart / m.zDotMax = q.horizon ∧
          (∀ j : Fin M0, 0 ≤ τ j ∧
            ((q.z (t' j.succ) = q.z (t' j.castSucc) ∧ τ j = t' j.succ - t' j.castSucc ∧
              ∀ s ∈ Set.Icc (t' j.castSucc) (t' j.succ), q.z s = q.z (t' j.castSucc)) ∨
             (τ j = 0 ∧ ∀ s ∈ Set.Icc (t' j.castSucc) (t' j.succ),
               q.z s = q.z (t' j.castSucc) - m.zDotMax * (s - t' j.castSucc))) ∧
            ((∀ s ∈ Set.Icc (t0 j.castSucc) (t0 j.succ),
              p.z s = p.z (t0 j.castSucc) - m.zDotMax * (s - t0 j.castSucc)) → τ j = 0) ∧
            ∃ g : G, ∀ s ∈ Set.Ioo (t' j.castSucc) (t' j.succ), q.g s = g) ∧
          (∀ j : Fin M0, t' j.castSucc < t' j.succ →
            (∀ s ∈ Set.Icc (t' j.castSucc) (t' j.succ), q.z s = q.z (t' j.castSucc)) →
            q.z (t' j.castSucc) ∈ Z.points ∧ m.zExit ≤ q.z (t' j.castSucc)) ∧
          |q.totalRisk - p.totalRisk| ≤ L_stop * Z.dz * Tmax := by
  classical
  obtain ⟨Lz, Lr, hLz_nn, hLr_nn, hLr, hLz⟩ := exists_runningPenalty_lipschitz_box m
  obtain ⟨Lpsi, hLpsi_nn, hLpsi⟩ := exists_psi_lipschitz_box m
  let kSum : ℝ := ∑ i : Fin m.n, m.rateConst i
  have hkSum_nn : 0 ≤ kSum := Finset.sum_nonneg fun i _ => (m.rateConst_pos i).le
  let stripFactor : ℝ := if m.zStart = 0 then 0 else
    4 * (2 * (mStops : ℝ) + 1) * (qMax m / m.zDotMax) * (m.zDotMax / m.zStart)
  let L_stop : ℝ := 4 * Lz + (Lr * Tmax + Lpsi) * kSum * (4 * m.gamma + stripFactor) + 1
  have hL_pos : 0 < L_stop := by
    have hsf : 0 ≤ stripFactor := by
      dsimp only [stripFactor]; split_ifs
      exacts [le_rfl, by positivity [qMax_nonneg m, m.hzDotMax, m.hzStart.1]]
    have := m.hgamma.le; positivity
  refine ⟨L_stop, hL_pos, fun Z p M0 t0 hp_hor hM0 ht0_mono ht0_0 ht0_M hseg0 => ?_⟩
  let τ := snapTau p t0; let z' := snapZ Z p t0; let t' := snapT Z p t0
  obtain ⟨ht0_mem, _, hz'_range, hz'0, hz'M, hτ_nn, ht'_mono, ht'0, ht'M, ht'_step,
    ht'_diff, _⟩ := snapT_spec Z p t0 ht0_mono ht0_0 ht0_M fun j => (hseg0 j).1
  have hsnap := snapToDepthGrid_props Z
  let isHold : Fin M0 → Prop := fun j => p.z (t0 j.succ) = p.z (t0 j.castSucc)
  have hhold_spec (j : Fin M0) (hj : isHold j) : z' j.succ = z' j.castSucc ∧
      (t' j.castSucc < t' j.succ → z' j.castSucc ∈ Z.points ∧ m.zExit ≤ z' j.castSucc) :=
    ⟨by dsimp only [z', snapZ]; rw [hj], fun hlt => by
      have ht_lt : t0 j.castSucc < t0 j.succ := by
        have hst := ht'_step j
        have hz_eq : z' j.succ = z' j.castSucc := by dsimp only [z', snapZ]; rw [hj]
        have hτe : τ j = t0 j.succ - t0 j.castSucc := ite_eq_left_iff.mpr fun h => absurd hj h
        change t' j.succ - t' j.castSucc = τ j + (z' j.castSucc - z' j.succ) / m.zDotMax at hst
        rw [hz_eq, sub_self, zero_div, add_zero, hτe] at hst; linarith only [hst, hlt]
      have hconst : ∀ s ∈ Set.Icc (t0 j.castSucc) (t0 j.succ), p.z s = p.z (t0 j.castSucc) :=
        ((hseg0 j).1).elim id fun ht _ _ => absurd (ht (t0 j.succ) ⟨ht_lt.le, le_rfl⟩)
          (by dsimp only [isHold] at hj; have := m.hzDotMax; nlinarith)
      exact ⟨(hsnap.1 _ (p.hz_range _ (ht0_mem j.castSucc))).1,
        (hsnap.1 _ (p.hz_range _ (ht0_mem j.castSucc))).2.2.2.2.2
          (p.hold_ge_zExit (ht0_mem j.castSucc).1 ht_lt (ht0_mem j.succ).2 hconst)⟩⟩
  have htrans_spec (j : Fin M0) (hj : ¬isHold j) :
      z' j.castSucc - z' j.succ = m.zDotMax * (t' j.succ - t' j.castSucc) := by
    have hst := ht'_step j
    have hτ0 : τ j = 0 := ite_eq_right_iff.mpr fun h => absurd h hj
    change t' j.succ - t' j.castSucc = τ j + (z' j.castSucc - z' j.succ) / m.zDotMax at hst
    rw [hτ0, zero_add] at hst; field_simp [m.hzDotMax.ne'] at hst ⊢; linarith only [hst]
  let gSeg : Fin M0 → G := fun j => (hseg0 j).2.choose
  have hgSeg_eq : ∀ j : Fin M0, ∀ s ∈ Set.Ioo (t0 j.castSucc) (t0 j.succ), p.g s = gSeg j :=
    fun j => (hseg0 j).2.choose_spec
  obtain ⟨q, hq_hor, hq_z, hq_g⟩ := pw_staged_pure Z.points p.hhorizon ht'_mono ht'0 ht'M hz'0
    hz'M hz'_range isHold hhold_spec htrans_spec gSeg
    (snap_seg_feasible Z p t0 ht0_mono ht0_0 ht0_M hseg0 gSeg hgSeg_eq)
  have hsum_τ : (∑ j : Fin M0, τ j) + m.zStart / m.zDotMax = q.horizon := by
    have hsum_ite : (∑ j : Fin M0, if j.1 < (Fin.last M0).1 then τ j else 0) = ∑ j : Fin M0, τ j :=
      Finset.sum_congr rfl fun j _ => ite_eq_left_iff.mpr fun h => absurd j.2 h
    have h := ht'M; change (∑ j : Fin M0, if j.1 < (Fin.last M0).1 then τ j else 0) +
      (m.zStart - z' (Fin.last M0)) / m.zDotMax = p.horizon at h
    rw [show z' (Fin.last M0) = 0 from hz'M, sub_zero, hsum_ite, ← hq_hor] at h; exact h
  refine ⟨t', q, τ, ht'_mono, ht'0, ht'M.trans hq_hor.symm, hq_hor, hsum_τ, fun j =>
    ⟨hτ_nn j, ?_, fun htr => by
      by_cases h0 : t0 j.succ = t0 j.castSucc
      · dsimp only [τ, snapTau]; rw [h0]; simp
      · have heq := htr (t0 j.succ) ⟨ht0_mono (Fin.castSucc_le_succ j), le_rfl⟩
        have hlt := lt_of_le_of_ne (ht0_mono (Fin.castSucc_le_succ j)) (Ne.symm h0)
        have hne : p.z (t0 j.succ) ≠ p.z (t0 j.castSucc) := by nlinarith [m.hzDotMax]
        dsimp only [τ, snapTau]; exact ite_eq_right_iff.mpr fun h => absurd h hne,
      gSeg j, hq_g j⟩, fun j hlt hh => ?_, ?_⟩
  · by_cases hjh : isHold j
    · left
      have hqz (s) (hs : s ∈ Set.Icc (t' j.castSucc) (t' j.succ)) : q.z s = z' j.castSucc := by
        rw [hq_z j s hs, ite_eq_left_iff.mpr fun h => absurd hjh h]
      have hτj : τ j = t' j.succ - t' j.castSucc := by
        have hst := ht'_step j
        change t' j.succ - t' j.castSucc = τ j + (z' j.castSucc - z' j.succ) / m.zDotMax at hst
        rw [(hhold_spec j hjh).1, sub_self, zero_div, add_zero] at hst; exact hst.symm
      exact ⟨by rw [hqz _ ⟨ht'_mono (Fin.castSucc_le_succ j), le_rfl⟩,
          hqz _ ⟨le_rfl, ht'_mono (Fin.castSucc_le_succ j)⟩], hτj,
        fun s hs => (hqz s hs).trans (hqz _ ⟨le_rfl, ht'_mono (Fin.castSucc_le_succ j)⟩).symm⟩
    · right; refine ⟨ite_eq_right_iff.mpr fun h => absurd h hjh, fun s hs => ?_⟩
      rw [hq_z j s hs, ite_eq_right_iff.mpr fun h => absurd h hjh,
        hq_z j (t' j.castSucc) ⟨le_rfl, ht'_mono (Fin.castSucc_le_succ j)⟩,
        ite_eq_right_iff.mpr fun h => absurd h hjh, sub_self, mul_zero, sub_zero]
  · have hh' := hh (t' j.succ) ⟨hlt.le, le_rfl⟩
    rw [hq_z j (t' j.succ) ⟨hlt.le, le_rfl⟩, hq_z j (t' j.castSucc) ⟨le_rfl, hlt.le⟩] at hh'
    have hjh : isHold j := by
      by_contra hnh; rw [ite_eq_right_iff.mpr fun h => absurd h hnh,
        ite_eq_right_iff.mpr fun h => absurd h hnh] at hh'; nlinarith [m.hzDotMax]
    rw [hq_z j (t' j.castSucc) ⟨le_rfl, hlt.le⟩, ite_eq_left_iff.mpr fun h => absurd hjh h]
    exact (hhold_spec j hjh).2 hlt
  · by_cases hm0 : m.zStart = 0
    · have hT0 : p.horizon = 0 := p.toDepthTrajectory.horizon_eq_zero_iff.mpr hm0
      rw [pure_totalRisk_eq, pure_totalRisk_eq, hT0, hq_hor.trans hT0,
        intervalIntegral.integral_same, intervalIntegral.integral_same, zero_add, zero_add,
        pure_tissueState_eq, pure_tissueState_eq, m.tissuePath_zero, m.tissuePath_zero, sub_self,
        abs_zero]
      exact mul_nonneg (mul_nonneg hL_pos.le Z.hdz_pos.le) hTmax
    · have hm0_pos : 0 < m.zStart := lt_of_le_of_ne m.hzStart.1 (Ne.symm hm0)
      have hz_err := snap_z_err Z p q t0 ht0_mono ht0_0 ht0_M hq_hor (fun j => (hseg0 j).1) hq_z
      have hsf_eq : stripFactor = 4 * (2 * (mStops : ℝ) + 1) * (qMax m / m.zDotMax) *
          (m.zDotMax / m.zStart) := by dsimp only [stripFactor]; simp [hm0]
      have hL1 := hsf_eq ▸ snap_driving_L1_le mStops hm0_pos Z p q t0 hp_hor hM0 ht0_mono ht0_0
        ht0_M hq_hor gSeg hgSeg_eq hq_g ht'_diff hz_err
      have hP_err (s : ℝ) (hs : s ∈ Set.Icc 0 p.horizon) :
          ∑ i : Fin m.n, |q.tissueState s i - p.tissueState s i| ≤
            kSum * ((4 * m.gamma + stripFactor) * Z.dz * Tmax) :=
        (tissueState_l1_le_driving_L1 q p hq_hor rfl hs).trans
          (mul_le_mul_of_nonneg_left hL1 hkSum_nn)
      have hrun : |(∫ s in (0 : ℝ)..p.horizon, m.runningPenalty (q.z s) (q.tissueState s)) -
          ∫ s in (0 : ℝ)..p.horizon, m.runningPenalty (p.z s) (p.tissueState s)| ≤
          (4 * Lz + Lr * Tmax * kSum * (4 * m.gamma + stripFactor)) * Z.dz * Tmax := by
        let C_int := 4 * Lz * Z.dz + Lr * kSum * ((4 * m.gamma + stripFactor) * Z.dz * Tmax)
        have hC_nn : 0 ≤ C_int := by
          have hsf : 0 ≤ stripFactor := by
            rw [hsf_eq]; positivity [qMax_nonneg m, m.hzDotMax, hm0_pos]
          have := m.hgamma.le; have := Z.hdz_pos.le; positivity
        rw [← intervalIntegral.integral_sub (hq_hor ▸ q.runningPenalty_intervalIntegrable)
          p.runningPenalty_intervalIntegrable]
        refine (intervalIntegral.abs_integral_le_integral_abs p.hhorizon).trans
          ((intervalIntegral.integral_mono_on p.hhorizon ((hq_hor ▸
            q.runningPenalty_intervalIntegrable).sub p.runningPenalty_intervalIntegrable).abs
            (intervalIntegrable_const (μ := volume) (c := C_int)) fun s hs => ?_).trans ?_)
        · have hLz' := hLz (q.z s) (q.hz_range s (hq_hor ▸ hs)) (p.z s) (p.hz_range s hs)
            (q.tissueState s) (q.tissueState_mem_reachablePressureBox (hq_hor ▸ hs))
          have hLr' := hLr (p.z s) (p.hz_range s hs) (q.tissueState s)
            (q.tissueState_mem_reachablePressureBox (hq_hor ▸ hs))
            (p.tissueState s) (p.tissueState_mem_reachablePressureBox hs)
          exact (abs_sub_le _ (m.runningPenalty (p.z s) (q.tissueState s)) _).trans
            (by nlinarith [hz_err s hs, hP_err s hs])
        · rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
          exact (mul_le_mul_of_nonneg_right hp_hor hC_nn).trans_eq (by dsimp only [C_int]; ring)
      have hterm : |m.psi (q.tissueState p.horizon) - m.psi (p.tissueState p.horizon)| ≤
          Lpsi * kSum * (4 * m.gamma + stripFactor) * Z.dz * Tmax := by
        have hl := hLpsi (q.tissueState p.horizon)
          (q.tissueState_mem_reachablePressureBox ⟨p.hhorizon, hq_hor.ge⟩) (p.tissueState p.horizon)
          (p.tissueState_mem_reachablePressureBox (Set.right_mem_Icc.mpr p.hhorizon))
        exact hl.trans ((mul_le_mul_of_nonneg_left (hP_err p.horizon
          (Set.right_mem_Icc.mpr p.hhorizon)) hLpsi_nn).trans_eq (by ring))
      rw [pure_totalRisk_eq, pure_totalRisk_eq, hq_hor, add_sub_add_comm]
      have hnon : 0 ≤ 1 * Z.dz * Tmax := mul_nonneg (mul_nonneg zero_le_one Z.hdz_pos.le) hTmax
      exact (abs_add_le _ _).trans (by dsimp only [L_stop]; linarith only [hrun, hterm, hnon])

end AprioriError

end Papers.arxiv_2510_17551
end
