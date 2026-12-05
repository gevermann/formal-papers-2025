module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martina Alutto, Leonardo Cianfanelli,
   Giacomo Como, Fabio Fagnani, Francesca Parise, "Behavioral-feedback SIR epidemic model:
   analysis and control", arXiv:2509.12257 (v1), https://arxiv.org/abs/2509.12257v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12257.ControlledWellPosedness
public import Papers.arxiv_2509_12257.Threshold

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Data.Finset.Sort

/-!
# Behavioral-Feedback SIR Optimal Control: Admissible Controls and Feedback Policy

Formalization of the admissible control set, optimal value function, filling-the-box feedback
policy, and closed-loop feedback trajectory and control admissibility from Section 4 of Martina
Alutto, Leonardo Cianfanelli, Giacomo Como, Fabio Fagnani, and Francesca Parise,
*Behavioral-feedback SIR epidemic model: analysis and control* (`arXiv:2509.12257v1`).

## Main declarations

* **Admissible controls and optimal value**: `admissibleControls` (`admissibleControls_def`,
  `mem_admissibleControls_iff`), `const_one_mem_admissibleControls`, `optimalValue`
  (`optimalValue_def`, `optimalValue_le_controlCost`).
* **Feedback policy**: `feedbackMu` (`feedbackMu_def`, `feedbackMu_mem_Icc`,
  `feedbackMu_eq_of_one_lt_reproNum`, `feedbackMu_eq_zero_of_snd_ne`,
  `feedbackMu_eq_zero_of_mem_regionMinus`).
* **Closed-loop feedback trajectory and control**: `feedbackStayDuration`, `feedbackExitTime`,
  `feedbackStayDuration_pos_of_mem_regionPlus`, `firstHitTime_lt_feedbackExitTime`,
  `feedbackTraj`, `feedbackControl` (`feedbackControl_eq_feedbackMu`),
  `isPiecewiseContinuousControl_feedbackControl`, `isPiecewiseC1ControlledSol_feedbackTraj`,
  `eq_controlledBFSIRTraj_feedbackTraj`, `feedbackTraj_mem_belowThresholdD`,
  `feedbackControl_mem_admissibleControls`, `optimalValue_le_controlCost_feedbackControl`.
* **Phase and partition helpers**: `controlledBFSIRField_rho_eq`, `hasDerivAt_prod_shift`,
  `Icc_union_Ici_eq`, `finsetTailSeq`, `continuousOn_rho_line`,
  `hitSusceptible_sub_exit_eq_xBar`, `feedbackTraj_of_not_mem_regionPlus`,
  `feedbackTraj_of_mem_regionPlus`, `feedbackTraj_phase2_mem_Icc`, `feedbackTraj_phase2_mem_Ioc`,
  `continuousOn_rho_phase2`, `feedbackControl_eq_zero_of_mem_regionMinus`,
  `feedbackControl_eq_zero_phase1`, `feedbackControl_eq_rho_phase2`,
  `feedbackControl_eq_zero_phase3`.

## Source correspondence

* Source file: `CDC_bfSIR_revision.tex` (`arXiv:2509.12257v1`),
  Section 4 (`sec:opt`, `\eqref{alwaysinD}`–`\eqref{eq:mu}`).
* Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace Papers.arxiv_2509_12257

/-! ### Auxiliary ODE, Partition, and Feedback-Gain Helpers -/

/-- Under the feedback gain `rho b a γ p`, the controlled BF-SIR vector field reduces to
`(-(γ * p.2), 0)`. -/
theorem controlledBFSIRField_rho_eq {b : ℝ → ℝ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    {p : ℝ × ℝ} (hy : 0 ≤ p.2) (hR : reproNum b a γ p ≠ 0) :
    controlledBFSIRField b a γ (rho b a γ p) p = (-(γ * p.2), 0) := by
  have h1 : (1 - rho b a γ p) * reproNum b a γ p = 1 := by rw [rho_def]; field_simp [hR]; ring
  rw [controlledBFSIRField_eq_reproNum ha hγ hy]
  ext <;> dsimp
  · rw [show -(1 - rho b a γ p) * reproNum b a γ p * γ * p.2 =
      -((1 - rho b a γ p) * reproNum b a γ p) * (γ * p.2) by ring, h1]; ring
  · rw [h1]; ring

/-- Chain rule for precomposing a curve `g : ℝ → ℝ × ℝ` with a unit-slope time shift `h`. -/
theorem hasDerivAt_prod_shift {g : ℝ → ℝ × ℝ} {g' : ℝ × ℝ} {h : ℝ → ℝ} {s : ℝ}
    (hh : HasDerivAt h 1 s) (hg : HasDerivAt g g' (h s)) :
    HasDerivAt (fun r ↦ g (h r)) g' s := by
  have h1 := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (h s) hg).comp s hh
  have h2 := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (h s) hg).comp s hh
  simpa only [Function.comp_def, mul_one, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', Prod.mk.eta] using h1.prodMk h2

/-- Union of `[a, b]` and `[b, ∞)` equals `[a, ∞)` whenever `a ≤ b`. -/
theorem Icc_union_Ici_eq {a b : ℝ} (hab : a ≤ b) : Icc a b ∪ Ici b = Ici a := by
  ext t; simp only [mem_union, mem_Icc, mem_Ici]
  exact ⟨fun h ↦ h.elim (·.1) (hab.trans ·), fun ha ↦ (le_or_gt t b).imp (⟨ha, ·⟩) (·.le)⟩

/-- Partition sequence enumerating `0`, the sorted elements of `P`, and `T, T + 1, ...`
thereafter. -/
def finsetTailSeq (P : Finset ℝ) (T : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0
  else if hk : k - 1 < P.card then P.orderEmbOfFin rfl ⟨k - 1, hk⟩
  else T + ((k - (P.card + 1) : ℕ) : ℝ)

/-- Defining equality for `finsetTailSeq`. -/
theorem finsetTailSeq_def (P : Finset ℝ) (T : ℝ) (k : ℕ) :
    finsetTailSeq P T k =
      if k = 0 then 0
      else if hk : k - 1 < P.card then P.orderEmbOfFin rfl ⟨k - 1, hk⟩
      else T + ((k - (P.card + 1) : ℕ) : ℝ) :=
  rfl

/-- At index `i + 1` with `i < P.card`, `finsetTailSeq P T (i + 1)` is the `i`-th sorted element
of `P`. -/
theorem finsetTailSeq_succ_of_lt {P : Finset ℝ} (T : ℝ) {i : ℕ} (hi : i < P.card) :
    finsetTailSeq P T (i + 1) = P.orderEmbOfFin rfl ⟨i, hi⟩ := by
  simp [finsetTailSeq_def, hi]

/-- At index `0`, `finsetTailSeq P T 0 = 0`. -/
theorem finsetTailSeq_zero (P : Finset ℝ) (T : ℝ) : finsetTailSeq P T 0 = 0 := by
  simp [finsetTailSeq_def]

/-- At index `P.card + 1`, `finsetTailSeq P T` equals the tail start `T`. -/
theorem finsetTailSeq_card_add_one (P : Finset ℝ) (T : ℝ) :
    finsetTailSeq P T (P.card + 1) = T := by simp [finsetTailSeq_def]

private lemma finsetTailSeq_singleton_one (t₁ t₂ : ℝ) : finsetTailSeq {t₁} t₂ 1 = t₁ := by
  have hm := Finset.orderEmbOfFin_mem ({t₁} : Finset ℝ) rfl ⟨0, by simp⟩
  rw [Finset.mem_singleton] at hm; simpa [finsetTailSeq_def] using hm

/-- Whenever `0 < T` and `P ⊆ (0, T)`, `finsetTailSeq P T` is strictly increasing. -/
theorem finsetTailSeq_strictMono {P : Finset ℝ} {T : ℝ} (hT : 0 < T)
    (hP : ∀ x ∈ P, x ∈ Ioo 0 T) : StrictMono (finsetTailSeq P T) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rcases k with _ | j
  · simp only [finsetTailSeq, ↓reduceIte, Nat.add_one_ne_zero, Nat.add_sub_cancel]
    split_ifs with hm
    · exact (hP _ (P.orderEmbOfFin_mem rfl ⟨0, hm⟩)).1
    · simpa [Nat.eq_zero_of_not_pos hm] using hT
  · simp only [finsetTailSeq, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    by_cases hjm : j + 1 < P.card
    · have hj : j < P.card := Nat.lt_of_succ_lt hjm
      rw [dite_eq_left hj, dite_eq_left hjm]
      exact (P.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
    · rw [dite_eq_right hjm]
      by_cases hj : j < P.card
      · rw [dite_eq_left hj, show j + 1 + 1 - (P.card + 1) = 0 by omega, Nat.cast_zero, add_zero]
        exact (hP _ (P.orderEmbOfFin_mem rfl ⟨j, hj⟩)).2
      · rw [dite_eq_right hj]
        linarith [Nat.cast_lt (α := ℝ).mpr
          (by omega : j + 1 - (P.card + 1) < j + 2 - (P.card + 1))]

/-- `finsetTailSeq P T` tends to `+∞` as `k → ∞`. -/
theorem finsetTailSeq_tendsto (P : Finset ℝ) (T : ℝ) :
    Tendsto (finsetTailSeq P T) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro B
  refine ⟨P.card + 1 + Nat.ceil (max (B - T) 0), fun n hn ↦ ?_⟩
  have hτn : finsetTailSeq P T n = T + ((n - (P.card + 1) : ℕ) : ℝ) := by
    simp [finsetTailSeq, show n ≠ 0 by omega, show ¬ n - 1 < P.card by omega]
  linarith [le_max_left (B - T) 0, (Nat.le_ceil _).trans
    (by exact_mod_cast (by omega : Nat.ceil (max (B - T) 0) ≤ n - (P.card + 1)) :
      ((Nat.ceil (max (B - T) 0) : ℕ) : ℝ) ≤ ((n - (P.card + 1) : ℕ) : ℝ))]

/-- Along the horizontal line `y = yBar`, `x ↦ rho b a γ (x, yBar)` is continuous on `(0, 1)`. -/
theorem continuousOn_rho_line {b : ℝ → ℝ} {a γ yBar : ℝ}
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_cont : ContinuousOn b (Icc 0 1)) :
    ContinuousOn (fun x ↦ rho b a γ (x, yBar)) (Ioo 0 1) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ 1 - γ * (1 + a * yBar) / (x * b x)) (Ioo 0 1) :=
    continuousOn_const.sub (continuousOn_const.div
      (continuousOn_id.mul (hb_cont.mono Ioo_subset_Icc_self))
      fun x hx ↦ (mul_pos hx.1 (hb_pos x (Ioo_subset_Icc_self hx))).ne')
  exact hcont.congr fun x _ ↦ rho_eq b a γ (x, yBar)

/-! ### 1. Admissible Controls and Optimal Value -/

section AdmissibleControls

/-- Set of admissible piecewise continuous controls starting from `p₀` whose controlled
trajectory remains in the sub-threshold region `belowThresholdD yBar` for all `t ≥ 0`. -/
def admissibleControls (b : ℝ → ℝ) (a γ yBar : ℝ) (p₀ : ℝ × ℝ) : Set (ℝ → ℝ) :=
  {u | IsPiecewiseContinuousControl u ∧
    ∀ t ∈ Ici (0 : ℝ), controlledBFSIRTraj b a γ u p₀ t ∈ belowThresholdD yBar}

/-- Defining equality for `admissibleControls`. -/
theorem admissibleControls_def (b : ℝ → ℝ) (a γ yBar : ℝ) (p₀ : ℝ × ℝ) :
    admissibleControls b a γ yBar p₀ =
      {u | IsPiecewiseContinuousControl u ∧
        ∀ t ∈ Ici (0 : ℝ), controlledBFSIRTraj b a γ u p₀ t ∈ belowThresholdD yBar} :=
  rfl

/-- Membership characterization for `admissibleControls`. -/
@[simp, grind =]
theorem mem_admissibleControls_iff {b : ℝ → ℝ} {a γ yBar : ℝ} {p₀ : ℝ × ℝ} {u : ℝ → ℝ} :
    u ∈ admissibleControls b a γ yBar p₀ ↔
      IsPiecewiseContinuousControl u ∧
        ∀ t ∈ Ici (0 : ℝ), controlledBFSIRTraj b a γ u p₀ t ∈ belowThresholdD yBar :=
  Iff.rfl

/-- The constant full-lockdown control `u ≡ 1` is admissible from every `p₀ ∈ belowThresholdD yBar`.
-/
theorem const_one_mem_admissibleControls {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_cont : ContinuousOn b (Icc 0 1)) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ belowThresholdD yBar) :
    (1 : ℝ → ℝ) ∈ admissibleControls b a γ yBar p₀ := by
  refine ⟨isPiecewiseContinuousControl_one, fun t ht ↦ ?_⟩
  rw [controlledBFSIRTraj_const_one ha hγ hb_pos hb_mono hb_cont hp₀.1 ht]
  have ht0 : 0 ≤ t := ht
  have hprod_le : p₀.2 * Real.exp (-γ * t) ≤ p₀.2 :=
    mul_le_of_le_one_right hp₀.1.2.1 (Real.exp_le_one_iff.mpr (by nlinarith))
  exact ⟨⟨hp₀.1.1, mul_nonneg hp₀.1.2.1 (Real.exp_pos _).le, by linarith [hp₀.1.2.2]⟩,
    hprod_le.trans hp₀.2⟩

/-- Optimal control value `V*(p₀) = inf {J(u) | u ∈ admissibleControls b a γ yBar p₀}`. -/
def optimalValue (b : ℝ → ℝ) (a γ yBar : ℝ) (p₀ : ℝ × ℝ) : ℝ≥0∞ :=
  sInf (controlCost '' admissibleControls b a γ yBar p₀)

/-- Defining equality for `optimalValue`. -/
theorem optimalValue_def (b : ℝ → ℝ) (a γ yBar : ℝ) (p₀ : ℝ × ℝ) :
    optimalValue b a γ yBar p₀ = sInf (controlCost '' admissibleControls b a γ yBar p₀) :=
  rfl

/-- Any admissible control provides an upper bound on `optimalValue`. -/
theorem optimalValue_le_controlCost {b : ℝ → ℝ} {a γ yBar : ℝ} {p₀ : ℝ × ℝ} {u : ℝ → ℝ}
    (hu : u ∈ admissibleControls b a γ yBar p₀) :
    optimalValue b a γ yBar p₀ ≤ controlCost u :=
  sInf_le ⟨u, hu, rfl⟩

end AdmissibleControls

/-! ### 2. Feedback Policy `feedbackMu` -/

section FeedbackPolicy

/-- Filling-the-box feedback control policy `μ(x, y)`, active with gain `ρ(x, yBar)` when
`y = yBar` and `1 < R(x, yBar)`, and zero otherwise. -/
def feedbackMu (b : ℝ → ℝ) (a γ yBar : ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.2 = yBar ∧ 1 < reproNum b a γ (p.1, yBar) then rho b a γ (p.1, yBar) else 0

/-- Defining equality for `feedbackMu`. -/
theorem feedbackMu_def (b : ℝ → ℝ) (a γ yBar : ℝ) (p : ℝ × ℝ) :
    feedbackMu b a γ yBar p =
      if p.2 = yBar ∧ 1 < reproNum b a γ (p.1, yBar) then rho b a γ (p.1, yBar) else 0 :=
  rfl

/-- The feedback gain policy `feedbackMu` takes values in `[0, 1]` everywhere. -/
theorem feedbackMu_mem_Icc (b : ℝ → ℝ) (a γ yBar : ℝ) (p : ℝ × ℝ) :
    feedbackMu b a γ yBar p ∈ Icc 0 1 := by
  rw [feedbackMu_def]
  split_ifs with h
  · have hR_pos : 0 < reproNum b a γ (p.1, yBar) := zero_lt_one.trans h.2
    exact ⟨(rho_nonneg_iff hR_pos).mpr h.2.le, (rho_lt_one hR_pos).le⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- When `1 < R(1 - yBar, yBar)` and `p.1 ∈ [0, 1]`, `feedbackMu` activates precisely on
`p.2 = yBar` and `xBar < p.1`. -/
theorem feedbackMu_eq_of_one_lt_reproNum {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_cont : ContinuousOn b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1)
    (hR_gt : 1 < reproNum b a γ (1 - yBar, yBar)) {p : ℝ × ℝ} (hp1 : p.1 ∈ Icc 0 1) :
    feedbackMu b a γ yBar p =
      if p.2 = yBar ∧ xBar b a γ yBar < p.1 then rho b a γ (p.1, yBar) else 0 := by
  simp only [feedbackMu_def,
    one_lt_reproNum_iff_xBar_lt ha hγ hb_pos hb_mono hb_cont hyBar hR_gt hp1]

/-- Outside the threshold line `p.2 = yBar`, `feedbackMu` vanishes identically. -/
theorem feedbackMu_eq_zero_of_snd_ne {b : ℝ → ℝ} {a γ yBar : ℝ} {p : ℝ × ℝ} (h : p.2 ≠ yBar) :
    feedbackMu b a γ yBar p = 0 := by
  simp [feedbackMu_def, h]

/-- On the safe region `regionMinus b a γ yBar`, `feedbackMu` vanishes identically. -/
theorem feedbackMu_eq_zero_of_mem_regionMinus {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) {p : ℝ × ℝ}
    (hp : p ∈ regionMinus b a γ yBar) :
    feedbackMu b a γ yBar p = 0 := by
  rw [feedbackMu_def]
  split_ifs with h
  · exfalso
    have hp_eq : p = (p.1, yBar) := Prod.ext rfl h.1
    have hR : 1 < reproNum b a γ p := hp_eq ▸ h.2
    have hlt := snd_lt_peakPhiInv_psiFn ha hγ hb_pos hb_mono hb_diff hp.1.1
      (h.1.symm ▸ hyBar.1) hR
    rcases hp.2 with ⟨_, _⟩ | hR_le | _ <;> linarith [h.1, hyBar.1]
  · rfl

end FeedbackPolicy

/-! ### 3. Closed-Loop Feedback Trajectory and Control -/

section ClosedLoopTrajectory

/-- Duration `(h(p₀) - xBar) / (γ * yBar)` spent sliding along the threshold line `y = yBar` from
`(h(p₀), yBar)` to `(xBar, yBar)`. -/
def feedbackStayDuration (b : ℝ → ℝ) (a γ yBar : ℝ) (p₀ : ℝ × ℝ) : ℝ :=
  (hitSusceptible b a γ yBar p₀ - xBar b a γ yBar) / (γ * yBar)

/-- Defining equality for `feedbackStayDuration`. -/
theorem feedbackStayDuration_def (b : ℝ → ℝ) (a γ yBar : ℝ) (p₀ : ℝ × ℝ) :
    feedbackStayDuration b a γ yBar p₀ =
      (hitSusceptible b a γ yBar p₀ - xBar b a γ yBar) / (γ * yBar) :=
  rfl

/-- Exit time `firstHitTime + feedbackStayDuration` when the feedback trajectory leaves the
threshold line `y = yBar` at `(xBar, yBar)`. -/
def feedbackExitTime (b : ℝ → ℝ) (a γ yBar : ℝ) (p₀ : ℝ × ℝ) : ℝ :=
  firstHitTime b a γ yBar p₀ + feedbackStayDuration b a γ yBar p₀

/-- Defining equality for `feedbackExitTime`. -/
theorem feedbackExitTime_def (b : ℝ → ℝ) (a γ yBar : ℝ) (p₀ : ℝ × ℝ) :
    feedbackExitTime b a γ yBar p₀ =
      firstHitTime b a γ yBar p₀ + feedbackStayDuration b a γ yBar p₀ :=
  rfl

/-- For every `p₀ ∈ regionPlus`, the threshold sliding duration is strictly positive. -/
theorem feedbackStayDuration_pos_of_mem_regionPlus {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a)
    (hγ : 0 < γ) (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ regionPlus b a γ yBar) :
    0 < feedbackStayDuration b a γ yBar p₀ := by
  have hR_gt := one_lt_reproNum_yBar_of_mem_regionPlus ha hγ hb_pos hb_mono hb_diff hyBar hp₀
  exact div_pos (sub_pos.mpr
    (hitSusceptible_mem_Ioc ha hγ hb_pos hb_mono hb_diff hyBar hR_gt hp₀).1) (mul_pos hγ hyBar.1)

/-- For every `p₀ ∈ regionPlus`, `firstHitTime b a γ yBar p₀ < feedbackExitTime b a γ yBar p₀`. -/
theorem firstHitTime_lt_feedbackExitTime {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ regionPlus b a γ yBar) :
    firstHitTime b a γ yBar p₀ < feedbackExitTime b a γ yBar p₀ :=
  lt_add_of_pos_right _
    (feedbackStayDuration_pos_of_mem_regionPlus ha hγ hb_pos hb_mono hb_diff hyBar hp₀)

/-- Explicit three-phase closed-loop feedback trajectory starting from `p₀`. -/
def feedbackTraj (b : ℝ → ℝ) (a γ yBar : ℝ) (p₀ : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  let _ := Classical.propDecidable
  if p₀ ∈ regionPlus b a γ yBar then
    if t ≤ firstHitTime b a γ yBar p₀ then bfSirTraj b a γ p₀ t
    else if t ≤ feedbackExitTime b a γ yBar p₀ then
      (hitSusceptible b a γ yBar p₀ - γ * yBar * (t - firstHitTime b a γ yBar p₀), yBar)
    else bfSirTraj b a γ (xBar b a γ yBar, yBar) (t - feedbackExitTime b a γ yBar p₀)
  else bfSirTraj b a γ p₀ t

/-- Defining equality for `feedbackTraj`. -/
theorem feedbackTraj_def (b : ℝ → ℝ) (a γ yBar : ℝ) (p₀ : ℝ × ℝ) (t : ℝ) :
    feedbackTraj b a γ yBar p₀ t =
      let _ := Classical.propDecidable
      if p₀ ∈ regionPlus b a γ yBar then
        if t ≤ firstHitTime b a γ yBar p₀ then bfSirTraj b a γ p₀ t
        else if t ≤ feedbackExitTime b a γ yBar p₀ then
          (hitSusceptible b a γ yBar p₀ - γ * yBar * (t - firstHitTime b a γ yBar p₀), yBar)
        else bfSirTraj b a γ (xBar b a γ yBar, yBar) (t - feedbackExitTime b a γ yBar p₀)
      else bfSirTraj b a γ p₀ t :=
  rfl

/-- Closed-loop feedback control signal `u*(t) = feedbackMu (feedbackTraj p₀ t)`. -/
def feedbackControl (b : ℝ → ℝ) (a γ yBar : ℝ) (p₀ : ℝ × ℝ) (t : ℝ) : ℝ :=
  feedbackMu b a γ yBar (feedbackTraj b a γ yBar p₀ t)

/-- Defining equality for `feedbackControl`. -/
theorem feedbackControl_def (b : ℝ → ℝ) (a γ yBar : ℝ) (p₀ : ℝ × ℝ) :
    feedbackControl b a γ yBar p₀ =
      fun t ↦ feedbackMu b a γ yBar (feedbackTraj b a γ yBar p₀ t) :=
  rfl

/-- Pointwise evaluation of `feedbackControl` in terms of `feedbackMu` and `feedbackTraj`. -/
@[simp, grind =]
theorem feedbackControl_eq_feedbackMu (b : ℝ → ℝ) (a γ yBar : ℝ) (p₀ : ℝ × ℝ) (t : ℝ) :
    feedbackControl b a γ yBar p₀ t = feedbackMu b a γ yBar (feedbackTraj b a γ yBar p₀ t) :=
  rfl

/-- At the exit time `feedbackExitTime`, the sliding susceptible coordinate reaches `xBar`. -/
theorem hitSusceptible_sub_exit_eq_xBar {b : ℝ → ℝ} {a γ yBar : ℝ} (hγ : 0 < γ)
    (hyBar : yBar ∈ Ioo 0 1) (p₀ : ℝ × ℝ) :
    hitSusceptible b a γ yBar p₀ -
        γ * yBar * (feedbackExitTime b a γ yBar p₀ - firstHitTime b a γ yBar p₀) =
      xBar b a γ yBar := by
  rw [feedbackExitTime_def, add_sub_cancel_left, feedbackStayDuration_def,
    mul_div_cancel₀ _ (mul_pos hγ hyBar.1).ne']
  ring

/-- Outside `regionPlus`, `feedbackTraj` coincides with the uncontrolled trajectory `bfSirTraj`. -/
theorem feedbackTraj_of_not_mem_regionPlus {b : ℝ → ℝ} {a γ yBar : ℝ} {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∉ regionPlus b a γ yBar) (t : ℝ) :
    feedbackTraj b a γ yBar p₀ t = bfSirTraj b a γ p₀ t := by
  classical
  simp only [feedbackTraj_def, hp₀, ↓reduceIte]

/-- Piecewise formula for `feedbackTraj` when `p₀ ∈ regionPlus b a γ yBar`. -/
theorem feedbackTraj_of_mem_regionPlus {b : ℝ → ℝ} {a γ yBar : ℝ} {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ regionPlus b a γ yBar) (t : ℝ) :
    feedbackTraj b a γ yBar p₀ t =
      if t ≤ firstHitTime b a γ yBar p₀ then bfSirTraj b a γ p₀ t
      else if t ≤ feedbackExitTime b a γ yBar p₀ then
        (hitSusceptible b a γ yBar p₀ - γ * yBar * (t - firstHitTime b a γ yBar p₀), yBar)
      else bfSirTraj b a γ (xBar b a γ yBar, yBar) (t - feedbackExitTime b a γ yBar p₀) := by
  classical
  simp only [feedbackTraj_def, hp₀, ↓reduceIte]

/-- During the sliding phase `[firstHitTime, feedbackExitTime]`, the susceptible fraction lies in
`[xBar, hitSusceptible]`. -/
theorem feedbackTraj_phase2_mem_Icc {b : ℝ → ℝ} {a γ yBar : ℝ} (hγ : 0 < γ)
    (hyBar : yBar ∈ Ioo 0 1) {p₀ : ℝ × ℝ} {t : ℝ}
    (ht : t ∈ Icc (firstHitTime b a γ yBar p₀) (feedbackExitTime b a γ yBar p₀)) :
    hitSusceptible b a γ yBar p₀ - γ * yBar * (t - firstHitTime b a γ yBar p₀) ∈
      Icc (xBar b a γ yBar) (hitSusceptible b a γ yBar p₀) := by
  have hprod := mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 (firstHitTime b a γ yBar p₀))
    (mul_pos hγ hyBar.1).le
  rw [← sub_le_sub_iff_left (hitSusceptible b a γ yBar p₀),
    hitSusceptible_sub_exit_eq_xBar hγ hyBar p₀] at hprod
  exact ⟨hprod, by nlinarith [mul_pos hγ hyBar.1, sub_nonneg.mpr ht.1]⟩

/-- On `[firstHitTime, feedbackExitTime)`, the sliding susceptible fraction lies in
`(xBar, hitSusceptible]`. -/
theorem feedbackTraj_phase2_mem_Ioc {b : ℝ → ℝ} {a γ yBar : ℝ} (hγ : 0 < γ)
    (hyBar : yBar ∈ Ioo 0 1) {p₀ : ℝ × ℝ} {t : ℝ}
    (ht : t ∈ Ico (firstHitTime b a γ yBar p₀) (feedbackExitTime b a γ yBar p₀)) :
    hitSusceptible b a γ yBar p₀ - γ * yBar * (t - firstHitTime b a γ yBar p₀) ∈
      Ioc (xBar b a γ yBar) (hitSusceptible b a γ yBar p₀) := by
  have hprod := mul_lt_mul_of_pos_left (sub_lt_sub_right ht.2 (firstHitTime b a γ yBar p₀))
    (mul_pos hγ hyBar.1)
  rw [← sub_lt_sub_iff_left (hitSusceptible b a γ yBar p₀),
    hitSusceptible_sub_exit_eq_xBar hγ hyBar p₀] at hprod
  exact ⟨hprod, (feedbackTraj_phase2_mem_Icc hγ hyBar ⟨ht.1, ht.2.le⟩).2⟩

/-- Continuity of the sliding feedback gain `t ↦ rho b a γ (x*(t), yBar)` over the closed sliding
interval `[firstHitTime, feedbackExitTime]`. -/
theorem continuousOn_rho_phase2 {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ regionPlus b a γ yBar) :
    ContinuousOn
      (fun t ↦ rho b a γ
        (hitSusceptible b a γ yBar p₀ - γ * yBar * (t - firstHitTime b a γ yBar p₀), yBar))
      (Icc (firstHitTime b a γ yBar p₀) (feedbackExitTime b a γ yBar p₀)) := by
  have hR_gt := one_lt_reproNum_yBar_of_mem_regionPlus ha hγ hb_pos hb_mono hb_diff hyBar hp₀
  have hxBar_ioo := xBar_mem_Ioo ha hγ hb_pos hb_mono hb_diff.continuousOn hyBar hR_gt
  have hioc := hitSusceptible_mem_Ioc ha hγ hb_pos hb_mono hb_diff hyBar hR_gt hp₀
  refine (continuousOn_rho_line hb_pos hb_diff.continuousOn).comp
    (continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
    fun t ht ↦ ?_
  have hm := feedbackTraj_phase2_mem_Icc hγ hyBar ht
  exact ⟨hxBar_ioo.1.trans_le hm.1, hm.2.trans_lt (hioc.2.trans_lt (by linarith [hyBar.1]))⟩

/-- Every point of `feedbackTraj b a γ yBar p₀` for `t ≥ 0` remains in `belowThresholdD yBar`
whenever `p₀ ∈ belowThresholdD yBar`. -/
theorem feedbackTraj_mem_belowThresholdD {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ belowThresholdD yBar) :
    ∀ t ∈ Ici (0 : ℝ), feedbackTraj b a γ yBar p₀ t ∈ belowThresholdD yBar := by
  intro t ht
  rcases (regionMinus_union_regionPlus b a γ yBar).symm.subset hp₀ with hp₀_minus | hp₀_plus
  · rw [feedbackTraj_of_not_mem_regionPlus
      (disjoint_left.mp (disjoint_regionMinus_regionPlus b a γ yBar) hp₀_minus)]
    exact (regionMinus_invariant ha hγ hb_pos hb_mono hb_diff hp₀_minus
      (bfSirTraj_spec ha hγ hb_diff.continuousOn hp₀.1) t ht).1
  · have hR_gt := one_lt_reproNum_yBar_of_mem_regionPlus ha hγ hb_pos hb_mono hb_diff hyBar hp₀_plus
    have hxBar_ioo := xBar_mem_Ioo ha hγ hb_pos hb_mono hb_diff.continuousOn hyBar hR_gt
    rw [feedbackTraj_of_mem_regionPlus hp₀_plus]
    split_ifs with ht1 ht2
    · exact (firstHitTime_spec ha hγ hb_pos hb_mono hb_diff hp₀_plus).2.2.2.2.2.1 t ⟨ht, ht1⟩
    · have hm := feedbackTraj_phase2_mem_Icc hγ hyBar ⟨(lt_of_not_ge ht1).le, ht2⟩
      have hioc := hitSusceptible_mem_Ioc ha hγ hb_pos hb_mono hb_diff hyBar hR_gt hp₀_plus
      exact ⟨⟨(hxBar_ioo.1.trans_le hm.1).le, hyBar.1.le, by linarith [hm.2, hioc.2]⟩, le_rfl⟩
    · have hxBar_minus := (mk_yBar_mem_regionMinus_iff ha hγ hb_pos hb_mono hb_diff hyBar hR_gt).mpr
        ⟨hxBar_ioo.1.le, le_rfl⟩
      exact (regionMinus_invariant ha hγ hb_pos hb_mono hb_diff hxBar_minus
        (bfSirTraj_spec ha hγ hb_diff.continuousOn hxBar_minus.1.1)
        (t - feedbackExitTime b a γ yBar p₀) (sub_nonneg.mpr (lt_of_not_ge ht2).le)).1

private lemma feedbackTraj_eq_phase2_on_Icc {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ regionPlus b a γ yBar) {t : ℝ}
    (ht : t ∈ Icc (firstHitTime b a γ yBar p₀) (feedbackExitTime b a γ yBar p₀)) :
    feedbackTraj b a γ yBar p₀ t =
      (hitSusceptible b a γ yBar p₀ - γ * yBar * (t - firstHitTime b a γ yBar p₀), yBar) := by
  rw [feedbackTraj_of_mem_regionPlus hp₀]
  rcases ht.1.eq_or_lt with rfl | hgt
  · rw [ite_eq_left le_rfl, sub_self, mul_zero, sub_zero]
    exact Prod.ext (hitSusceptible_def b a γ yBar p₀).symm
      (firstHitTime_spec ha hγ hb_pos hb_mono hb_diff hp₀).2.2.1
  · rw [ite_eq_right (not_le_of_gt hgt), ite_eq_left ht.2]

private lemma feedbackTraj_eq_phase3_on_Ici {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ regionPlus b a γ yBar) {t : ℝ} (ht : feedbackExitTime b a γ yBar p₀ ≤ t) :
    feedbackTraj b a γ yBar p₀ t =
      bfSirTraj b a γ (xBar b a γ yBar, yBar) (t - feedbackExitTime b a γ yBar p₀) := by
  have ht1_lt := firstHitTime_lt_feedbackExitTime ha hγ hb_pos hb_mono hb_diff hyBar hp₀
  have hx := xBar_mem_Ioo ha hγ hb_pos hb_mono hb_diff.continuousOn hyBar
    (one_lt_reproNum_yBar_of_mem_regionPlus ha hγ hb_pos hb_mono hb_diff hyBar hp₀)
  rcases ht.eq_or_lt with rfl | hgt
  · rw [feedbackTraj_eq_phase2_on_Icc ha hγ hb_pos hb_mono hb_diff hp₀ ⟨ht1_lt.le, le_rfl⟩,
      sub_self, (bfSirTraj_spec ha hγ hb_diff.continuousOn
        ⟨hx.1.le, hyBar.1.le, by linarith [hx.2]⟩).apply_zero,
      hitSusceptible_sub_exit_eq_xBar hγ hyBar p₀]
  · rw [feedbackTraj_of_mem_regionPlus hp₀, ite_eq_right (not_le_of_gt (ht1_lt.trans hgt)),
      ite_eq_right (not_le_of_gt hgt)]

/-- When `p₀ ∈ regionMinus b a γ yBar`, `feedbackControl` vanishes for all `t ≥ 0`. -/
theorem feedbackControl_eq_zero_of_mem_regionMinus {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a)
    (hγ : 0 < γ) (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ regionMinus b a γ yBar) {t : ℝ} (ht : 0 ≤ t) :
    feedbackControl b a γ yBar p₀ t = 0 := by
  rw [feedbackControl_eq_feedbackMu, feedbackTraj_of_not_mem_regionPlus
    (disjoint_left.mp (disjoint_regionMinus_regionPlus b a γ yBar) hp₀)]
  exact feedbackMu_eq_zero_of_mem_regionMinus ha hγ hb_pos hb_mono hb_diff hyBar
    (regionMinus_invariant ha hγ hb_pos hb_mono hb_diff hp₀
      (bfSirTraj_spec ha hγ hb_diff.continuousOn hp₀.1.1) t ht)

/-- For `p₀ ∈ regionPlus` and `t ∈ [0, firstHitTime)`, `feedbackControl` vanishes. -/
theorem feedbackControl_eq_zero_phase1 {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ regionPlus b a γ yBar) {t : ℝ} (ht : t ∈ Ico 0 (firstHitTime b a γ yBar p₀)) :
    feedbackControl b a γ yBar p₀ t = 0 := by
  rw [feedbackControl_eq_feedbackMu, feedbackTraj_of_mem_regionPlus hp₀, ite_eq_left ht.2.le]
  exact feedbackMu_eq_zero_of_snd_ne
    ((firstHitTime_spec ha hγ hb_pos hb_mono hb_diff hp₀).2.2.2.1 t ht).ne

/-- For `p₀ ∈ regionPlus` and `t ∈ [firstHitTime, feedbackExitTime)`, `feedbackControl` equals
`rho b a γ (hitSusceptible - γ * yBar * (t - firstHitTime), yBar)`. -/
theorem feedbackControl_eq_rho_phase2 {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ regionPlus b a γ yBar) {t : ℝ}
    (ht : t ∈ Ico (firstHitTime b a γ yBar p₀) (feedbackExitTime b a γ yBar p₀)) :
    feedbackControl b a γ yBar p₀ t =
      rho b a γ
        (hitSusceptible b a γ yBar p₀ - γ * yBar * (t - firstHitTime b a γ yBar p₀), yBar) := by
  have hR_gt := one_lt_reproNum_yBar_of_mem_regionPlus ha hγ hb_pos hb_mono hb_diff hyBar hp₀
  have hxBar_ioo := xBar_mem_Ioo ha hγ hb_pos hb_mono hb_diff.continuousOn hyBar hR_gt
  have hioc := hitSusceptible_mem_Ioc ha hγ hb_pos hb_mono hb_diff hyBar hR_gt hp₀
  have hm := feedbackTraj_phase2_mem_Ioc hγ hyBar ht
  rw [feedbackControl_eq_feedbackMu,
    feedbackTraj_eq_phase2_on_Icc ha hγ hb_pos hb_mono hb_diff hp₀ ⟨ht.1, ht.2.le⟩,
    feedbackMu_eq_of_one_lt_reproNum ha hγ hb_pos hb_mono hb_diff.continuousOn hyBar hR_gt
      ⟨(hxBar_ioo.1.trans hm.1).le, hm.2.trans (hioc.2.trans (by linarith [hyBar.1]))⟩,
    ite_eq_left ⟨rfl, hm.1⟩]

/-- For `p₀ ∈ regionPlus` and `feedbackExitTime ≤ t`, `feedbackControl` vanishes. -/
theorem feedbackControl_eq_zero_phase3 {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ regionPlus b a γ yBar) {t : ℝ} (ht : feedbackExitTime b a γ yBar p₀ ≤ t) :
    feedbackControl b a γ yBar p₀ t = 0 := by
  have hR_gt := one_lt_reproNum_yBar_of_mem_regionPlus ha hγ hb_pos hb_mono hb_diff hyBar hp₀
  have hxBar_minus := (mk_yBar_mem_regionMinus_iff ha hγ hb_pos hb_mono hb_diff hyBar hR_gt).mpr
    ⟨(xBar_mem_Ioo ha hγ hb_pos hb_mono hb_diff.continuousOn hyBar hR_gt).1.le, le_rfl⟩
  rw [feedbackControl_eq_feedbackMu,
    feedbackTraj_eq_phase3_on_Ici ha hγ hb_pos hb_mono hb_diff hyBar hp₀ ht]
  exact feedbackMu_eq_zero_of_mem_regionMinus ha hγ hb_pos hb_mono hb_diff hyBar
    (regionMinus_invariant ha hγ hb_pos hb_mono hb_diff hxBar_minus
      (bfSirTraj_spec ha hγ hb_diff.continuousOn hxBar_minus.1.1)
      (t - feedbackExitTime b a γ yBar p₀) (sub_nonneg.mpr ht))

/-- The closed-loop control `feedbackControl b a γ yBar p₀` is piecewise continuous for every
initial condition `p₀ ∈ belowThresholdD yBar`. -/
theorem isPiecewiseContinuousControl_feedbackControl {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a)
    (hγ : 0 < γ) (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ belowThresholdD yBar) :
    IsPiecewiseContinuousControl (feedbackControl b a γ yBar p₀) := by
  have hu_mem : ∀ t ∈ Ici (0 : ℝ), feedbackControl b a γ yBar p₀ t ∈ Icc 0 1 := fun _ _ ↦
    feedbackMu_mem_Icc b a γ yBar _
  rcases (regionMinus_union_regionPlus b a γ yBar).symm.subset hp₀ with hp₀_minus | hp₀_plus
  · exact isPiecewiseContinuousControl_of_continuousOn hu_mem (continuousOn_const.congr fun t ht ↦
      feedbackControl_eq_zero_of_mem_regionMinus ha hγ hb_pos hb_mono hb_diff hyBar hp₀_minus ht)
  · exact isPiecewiseContinuousControl_of_three_pieces
      (t₁ := firstHitTime b a γ yBar p₀) (t₂ := feedbackExitTime b a γ yBar p₀) hu_mem
      continuousOn_const
      (fun _ ht ↦ feedbackControl_eq_zero_phase1 ha hγ hb_pos hb_mono hb_diff hp₀_plus
        ⟨ht.1.le, ht.2⟩)
      (continuousOn_rho_phase2 ha hγ hb_pos hb_mono hb_diff hyBar hp₀_plus)
      (fun _ ht ↦ feedbackControl_eq_rho_phase2 ha hγ hb_pos hb_mono hb_diff hyBar hp₀_plus
        ⟨ht.1.le, ht.2⟩)
      continuousOn_const
      (fun _ ht ↦ feedbackControl_eq_zero_phase3 ha hγ hb_pos hb_mono hb_diff hyBar hp₀_plus ht.le)

private lemma feedbackTraj_continuousOn {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ belowThresholdD yBar) :
    ContinuousOn (feedbackTraj b a γ yBar p₀) (Ici 0) := by
  have hb_cont := hb_diff.continuousOn
  rcases (regionMinus_union_regionPlus b a γ yBar).symm.subset hp₀ with hp₀_minus | hp₀_plus
  · exact (bfSirTraj_spec ha hγ hb_cont hp₀.1).continuousOn.congr fun t _ ↦
      feedbackTraj_of_not_mem_regionPlus
        (disjoint_left.mp (disjoint_regionMinus_regionPlus b a γ yBar) hp₀_minus) t
  · have hx := xBar_mem_Ioo ha hγ hb_pos hb_mono hb_cont hyBar
      (one_lt_reproNum_yBar_of_mem_regionPlus ha hγ hb_pos hb_mono hb_diff hyBar hp₀_plus)
    let t₁ := firstHitTime b a γ yBar p₀; let t₂ := feedbackExitTime b a γ yBar p₀
    have ht1_nn : 0 ≤ t₁ := (firstHitTime_spec ha hγ hb_pos hb_mono hb_diff hp₀_plus).1
    have ht12 := firstHitTime_lt_feedbackExitTime ha hγ hb_pos hb_mono hb_diff hyBar hp₀_plus
    have hf_cont_13 : ContinuousOn (feedbackTraj b a γ yBar p₀) (Ici t₁) :=
      Icc_union_Ici_eq ht12.le ▸
        (((continuous_const.sub (continuous_const.mul
          (continuous_id.sub continuous_const))).prodMk continuous_const).continuousOn.congr
          fun t ht ↦ feedbackTraj_eq_phase2_on_Icc ha hγ hb_pos hb_mono hb_diff hp₀_plus
            ht).union_of_isClosed
        (((bfSirTraj_spec ha hγ hb_cont
            ⟨hx.1.le, hyBar.1.le, by linarith [hx.2]⟩).continuousOn.comp
          (continuous_id.sub continuous_const).continuousOn
          fun t ht ↦ sub_nonneg.mpr ht).congr fun t ht ↦
            feedbackTraj_eq_phase3_on_Ici ha hγ hb_pos hb_mono hb_diff hyBar hp₀_plus ht)
        isClosed_Icc isClosed_Ici
    rcases ht1_nn.eq_or_lt with ht1_eq | ht1_pos
    · simpa only [← ht1_eq] using hf_cont_13
    · exact Icc_union_Ici_eq ht1_pos.le ▸
        (((bfSirTraj_spec ha hγ hb_cont hp₀.1).continuousOn.mono Icc_subset_Ici_self).congr
          fun t (ht : t ∈ Icc 0 t₁) ↦ by
            rw [feedbackTraj_of_mem_regionPlus hp₀_plus, ite_eq_left ht.2]).union_of_isClosed
        hf_cont_13 isClosed_Icc isClosed_Ici

private lemma hasDerivAt_feedbackTraj_phase1 {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ regionPlus b a γ yBar) {t : ℝ} (ht : t ∈ Ioo 0 (firstHitTime b a γ yBar p₀)) :
    HasDerivAt (feedbackTraj b a γ yBar p₀) (controlledBFSIRField b a γ
      (feedbackControl b a γ yBar p₀ t) (feedbackTraj b a γ yBar p₀ t)) t := by
  rw [feedbackControl_eq_zero_phase1 ha hγ hb_pos hb_mono hb_diff hp₀ ⟨ht.1.le, ht.2⟩,
    controlledBFSIRField_zero_control]
  simpa only [feedbackTraj_of_mem_regionPlus hp₀, ite_eq_left ht.2.le] using
    ((bfSirTraj_spec ha hγ hb_diff.continuousOn hp₀.1.1).hasDerivAt ht.1).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds ht.2] with s hs
          rw [feedbackTraj_of_mem_regionPlus hp₀, ite_eq_left hs.le])

private lemma hasDerivAt_feedbackTraj_phase2 {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ regionPlus b a γ yBar) {t : ℝ}
    (ht : t ∈ Ioo (firstHitTime b a γ yBar p₀) (feedbackExitTime b a γ yBar p₀)) :
    HasDerivAt (feedbackTraj b a γ yBar p₀) (controlledBFSIRField b a γ
      (feedbackControl b a γ yBar p₀ t) (feedbackTraj b a γ yBar p₀ t)) t := by
  have hR_gt := one_lt_reproNum_yBar_of_mem_regionPlus ha hγ hb_pos hb_mono hb_diff hyBar hp₀
  have hxBar_ioo := xBar_mem_Ioo ha hγ hb_pos hb_mono hb_diff.continuousOn hyBar hR_gt
  have hioc := hitSusceptible_mem_Ioc ha hγ hb_pos hb_mono hb_diff hyBar hR_gt hp₀
  let t₁ := firstHitTime b a γ yBar p₀; let x₁ := hitSusceptible b a γ yBar p₀
  have hf₂_d : HasDerivAt (fun s ↦ (x₁ - γ * yBar * (s - t₁), yBar)) (-(γ * yBar), 0) t :=
    (((hasDerivAt_const t x₁).sub
      (((hasDerivAt_id' t).sub_const t₁).const_mul (γ * yBar))).congr_deriv (by ring)).prodMk
      (hasDerivAt_const t yBar)
  have hf_d := hf₂_d.congr_of_eventuallyEq (by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact feedbackTraj_eq_phase2_on_Icc ha hγ hb_pos hb_mono hb_diff hp₀ ⟨hs.1.le, hs.2.le⟩)
  have hm := feedbackTraj_phase2_mem_Ioc hγ hyBar ⟨ht.1.le, ht.2⟩
  have hR1 : 1 < reproNum b a γ (x₁ - γ * yBar * (t - t₁), yBar) :=
    (one_lt_reproNum_iff_xBar_lt ha hγ hb_pos hb_mono hb_diff.continuousOn hyBar hR_gt
      ⟨(hxBar_ioo.1.trans hm.1).le, hm.2.trans (hioc.2.trans (by linarith [hyBar.1]))⟩).mpr hm.1
  rwa [feedbackControl_eq_rho_phase2 ha hγ hb_pos hb_mono hb_diff hyBar hp₀ ⟨ht.1.le, ht.2⟩,
    feedbackTraj_eq_phase2_on_Icc ha hγ hb_pos hb_mono hb_diff hp₀ ⟨ht.1.le, ht.2.le⟩,
    controlledBFSIRField_rho_eq ha hγ hyBar.1.le (zero_lt_one.trans hR1).ne']

private lemma hasDerivAt_feedbackTraj_phase3 {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ regionPlus b a γ yBar) {t : ℝ} (ht : feedbackExitTime b a γ yBar p₀ < t) :
    HasDerivAt (feedbackTraj b a γ yBar p₀) (controlledBFSIRField b a γ
      (feedbackControl b a γ yBar p₀ t) (feedbackTraj b a γ yBar p₀ t)) t := by
  have hx := xBar_mem_Ioo ha hγ hb_pos hb_mono hb_diff.continuousOn hyBar
    (one_lt_reproNum_yBar_of_mem_regionPlus ha hγ hb_pos hb_mono hb_diff hyBar hp₀)
  let t₂ := feedbackExitTime b a γ yBar p₀
  have hxS : (xBar b a γ yBar, yBar) ∈ stateSetS := ⟨hx.1.le, hyBar.1.le, by linarith [hx.2]⟩
  have hderiv3 := hasDerivAt_prod_shift (h := fun s ↦ s - t₂) ((hasDerivAt_id' t).sub_const t₂)
    ((bfSirTraj_spec ha hγ hb_diff.continuousOn hxS).hasDerivAt (sub_pos.mpr ht))
  rw [feedbackControl_eq_zero_phase3 ha hγ hb_pos hb_mono hb_diff hyBar hp₀ ht.le,
    controlledBFSIRField_zero_control]
  simpa only [feedbackTraj_eq_phase3_on_Ici ha hγ hb_pos hb_mono hb_diff hyBar hp₀ ht.le] using
    hderiv3.congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact feedbackTraj_eq_phase3_on_Ici ha hγ hb_pos hb_mono hb_diff hyBar hp₀ hs.le)

/-- The closed-loop trajectory `feedbackTraj b a γ yBar p₀` is a global piecewise-`C¹` solution of
the controlled BF-SIR system under `feedbackControl b a γ yBar p₀`. -/
theorem isPiecewiseC1ControlledSol_feedbackTraj {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a)
    (hγ : 0 < γ) (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ belowThresholdD yBar) :
    IsPiecewiseC1ControlledSol b a γ (feedbackControl b a γ yBar p₀) p₀
      (feedbackTraj b a γ yBar p₀) := by
  have hb_cont := hb_diff.continuousOn
  have hcont := feedbackTraj_continuousOn ha hγ hb_pos hb_mono hb_diff hyBar hp₀
  have hmem : ∀ t ∈ Ici (0 : ℝ), feedbackTraj b a γ yBar p₀ t ∈ stateSetS := fun t ht ↦
    (feedbackTraj_mem_belowThresholdD ha hγ hb_pos hb_mono hb_diff hyBar hp₀ t ht).1
  rcases (regionMinus_union_regionPlus b a γ yBar).symm.subset hp₀ with hp₀_minus | hp₀_plus
  · have hnot : p₀ ∉ regionPlus b a γ yBar :=
      disjoint_left.mp (disjoint_regionMinus_regionPlus b a γ yBar) hp₀_minus
    have hsol := bfSirTraj_spec ha hγ hb_cont hp₀.1
    refine isPiecewiseC1ControlledSol_of_hasDerivAt_pieces ha hb_cont
      (by rw [feedbackTraj_of_not_mem_regionPlus hnot, hsol.apply_zero]) hcont hmem
      (fun k : ℕ ↦ (k : ℝ)) Nat.cast_zero Nat.strictMono_cast tendsto_natCast_atTop_atTop
      fun k ↦ ⟨0, continuousOn_const, fun t ht ↦ feedbackControl_eq_zero_of_mem_regionMinus
        ha hγ hb_pos hb_mono hb_diff hyBar hp₀_minus ((Nat.cast_nonneg k).trans ht.1.le),
        fun t ht ↦ by
          have ht_pos : 0 < t := (Nat.cast_nonneg k).trans_lt ht.1
          rw [feedbackControl_eq_zero_of_mem_regionMinus ha hγ hb_pos hb_mono hb_diff hyBar
            hp₀_minus ht_pos.le, controlledBFSIRField_zero_control]
          simpa only [feedbackTraj_of_not_mem_regionPlus hnot] using
            (hsol.hasDerivAt ht_pos).congr_of_eventuallyEq
              (Eventually.of_forall fun s ↦ feedbackTraj_of_not_mem_regionPlus hnot s)⟩
  · let t₁ := firstHitTime b a γ yBar p₀; let t₂ := feedbackExitTime b a γ yBar p₀
    have ht1_nn : 0 ≤ t₁ := (firstHitTime_spec ha hγ hb_pos hb_mono hb_diff hp₀_plus).1
    have ht12 := firstHitTime_lt_feedbackExitTime ha hγ hb_pos hb_mono hb_diff hyBar hp₀_plus
    have h0 : feedbackTraj b a γ yBar p₀ 0 = p₀ := by
      rw [feedbackTraj_of_mem_regionPlus hp₀_plus, ite_eq_left ht1_nn,
        (bfSirTraj_spec ha hγ hb_cont hp₀.1).apply_zero]
    have hpiece2 : ∀ {a' b' : ℝ}, Ioo a' b' ⊆ Ioo t₁ t₂ →
        ∃ u_k, ContinuousOn u_k (Ioo a' b') ∧ EqOn (feedbackControl b a γ yBar p₀) u_k (Ioo a' b') ∧
          ∀ t ∈ Ioo a' b', HasDerivAt (feedbackTraj b a γ yBar p₀) (controlledBFSIRField b a γ
            (feedbackControl b a γ yBar p₀ t) (feedbackTraj b a γ yBar p₀ t)) t := fun hsub ↦
      ⟨_, ((continuousOn_rho_phase2 ha hγ hb_pos hb_mono hb_diff hyBar hp₀_plus).mono
        Ioo_subset_Icc_self).mono hsub, fun _ ht ↦ feedbackControl_eq_rho_phase2 ha hγ hb_pos
        hb_mono hb_diff hyBar hp₀_plus ⟨(hsub ht).1.le, (hsub ht).2⟩,
        fun _ ht ↦ hasDerivAt_feedbackTraj_phase2 ha hγ hb_pos hb_mono hb_diff hyBar hp₀_plus
          (hsub ht)⟩
    have hpiece3 : ∀ {a' b' : ℝ}, t₂ ≤ a' →
        ∃ u_k, ContinuousOn u_k (Ioo a' b') ∧ EqOn (feedbackControl b a γ yBar p₀) u_k (Ioo a' b') ∧
          ∀ t ∈ Ioo a' b', HasDerivAt (feedbackTraj b a γ yBar p₀) (controlledBFSIRField b a γ
            (feedbackControl b a γ yBar p₀ t) (feedbackTraj b a γ yBar p₀ t)) t := fun ha' ↦
      ⟨0, continuousOn_const, fun _ ht ↦ feedbackControl_eq_zero_phase3 ha hγ hb_pos hb_mono
        hb_diff hyBar hp₀_plus (ha'.trans ht.1.le), fun _ ht ↦ hasDerivAt_feedbackTraj_phase3
        ha hγ hb_pos hb_mono hb_diff hyBar hp₀_plus (ha'.trans_lt ht.1)⟩
    rcases ht1_nn.eq_or_lt with ht1_eq | ht1_pos
    · have hτ_mono := finsetTailSeq_strictMono (ht1_nn.trans_lt ht12)
        fun _ h ↦ absurd h (Finset.notMem_empty _)
      have hτ0 : finsetTailSeq ∅ t₂ 0 = t₁ := (finsetTailSeq_zero ∅ t₂).trans ht1_eq
      have hτ1 : finsetTailSeq ∅ t₂ 1 = t₂ := by simpa using finsetTailSeq_card_add_one ∅ t₂
      refine isPiecewiseC1ControlledSol_of_hasDerivAt_pieces ha hb_cont h0 hcont hmem
        (finsetTailSeq ∅ t₂) (finsetTailSeq_zero ∅ t₂) hτ_mono (finsetTailSeq_tendsto ∅ t₂)
        fun k ↦ ?_
      rcases k with _ | m
      · exact hpiece2 fun _ ht ↦ ⟨hτ0 ▸ ht.1, hτ1 ▸ ht.2⟩
      · exact hpiece3 (hτ1.symm.trans_le (hτ_mono.monotone (Nat.succ_le_succ (Nat.zero_le m))))
    · have hτ_mono := finsetTailSeq_strictMono (ht1_nn.trans_lt ht12) fun x hx ↦
        (Finset.mem_singleton.mp hx) ▸ ⟨ht1_pos, ht12⟩
      have hτ0 : finsetTailSeq {t₁} t₂ 0 = 0 := finsetTailSeq_zero {t₁} t₂
      have hτ1 : finsetTailSeq {t₁} t₂ 1 = t₁ := finsetTailSeq_singleton_one t₁ t₂
      have hτ2 : finsetTailSeq {t₁} t₂ 2 = t₂ := by simpa using finsetTailSeq_card_add_one {t₁} t₂
      refine isPiecewiseC1ControlledSol_of_hasDerivAt_pieces ha hb_cont h0 hcont hmem
        (finsetTailSeq {t₁} t₂) hτ0 hτ_mono (finsetTailSeq_tendsto {t₁} t₂) fun k ↦ ?_
      rcases k with _ | _ | m
      · refine ⟨0, continuousOn_const, fun _ ht ↦ ?_, fun _ ht ↦ ?_⟩
        · rw [hτ0, hτ1] at ht
          exact feedbackControl_eq_zero_phase1 ha hγ hb_pos hb_mono hb_diff hp₀_plus ⟨ht.1.le, ht.2⟩
        · rw [hτ0, hτ1] at ht
          exact hasDerivAt_feedbackTraj_phase1 ha hγ hb_pos hb_mono hb_diff hp₀_plus ht
      · exact hpiece2 fun _ ht ↦ ⟨hτ1 ▸ ht.1, hτ2 ▸ ht.2⟩
      · exact hpiece3 (hτ2.symm.trans_le (hτ_mono.monotone (Nat.le_add_left 2 m)))

/-- The canonical controlled trajectory under `feedbackControl b a γ yBar p₀` coincides with
`feedbackTraj b a γ yBar p₀` on `[0, ∞)`. -/
theorem eq_controlledBFSIRTraj_feedbackTraj {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ belowThresholdD yBar) :
    EqOn (feedbackTraj b a γ yBar p₀)
      (controlledBFSIRTraj b a γ (feedbackControl b a γ yBar p₀) p₀) (Ici 0) :=
  eq_controlledBFSIRTraj_of_isPiecewiseC1ControlledSol ha hγ hb_pos hb_mono hb_diff.continuousOn
    (isPiecewiseContinuousControl_feedbackControl ha hγ hb_pos hb_mono hb_diff hyBar hp₀)
    (isPiecewiseC1ControlledSol_feedbackTraj ha hγ hb_pos hb_mono hb_diff hyBar hp₀)

/-- The closed-loop feedback control `feedbackControl b a γ yBar p₀` is admissible for every
`p₀ ∈ belowThresholdD yBar`. -/
theorem feedbackControl_mem_admissibleControls {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a)
    (hγ : 0 < γ) (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ belowThresholdD yBar) :
    feedbackControl b a γ yBar p₀ ∈ admissibleControls b a γ yBar p₀ :=
  ⟨isPiecewiseContinuousControl_feedbackControl ha hγ hb_pos hb_mono hb_diff hyBar hp₀,
    fun t ht ↦ eq_controlledBFSIRTraj_feedbackTraj ha hγ hb_pos hb_mono hb_diff hyBar hp₀ ht ▸
      feedbackTraj_mem_belowThresholdD ha hγ hb_pos hb_mono hb_diff hyBar hp₀ t ht⟩

/-- The optimal value is bounded above by the cost of `feedbackControl`. -/
theorem optimalValue_le_controlCost_feedbackControl {b : ℝ → ℝ} {a γ yBar : ℝ} (ha : 0 ≤ a)
    (hγ : 0 < γ) (hb_pos : ∀ x ∈ Icc 0 1, 0 < b x) (hb_mono : MonotoneOn b (Icc 0 1))
    (hb_diff : DifferentiableOn ℝ b (Icc 0 1)) (hyBar : yBar ∈ Ioo 0 1) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ belowThresholdD yBar) :
    optimalValue b a γ yBar p₀ ≤ controlCost (feedbackControl b a γ yBar p₀) :=
  optimalValue_le_controlCost
    (feedbackControl_mem_admissibleControls ha hγ hb_pos hb_mono hb_diff hyBar hp₀)

end ClosedLoopTrajectory

end Papers.arxiv_2509_12257
