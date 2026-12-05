module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnab Bhattacharyya, Weiming Feng, Piyush
   Srivastava, "Approximating the Total Variation Distance between Gaussians", arXiv:2503.11099
   (v1), https://arxiv.org/abs/2503.11099v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.Probability.ProbabilityMassFunction.SimplexRounding
public import Papers.arxiv_2503_11099.GaussianQuadSolver
public import Papers.arxiv_2503_11099.Preliminaries

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# One-Dimensional Gaussian Discretization Algorithm

Deterministic Real-RAM discretization algorithm (`oneDimDiscretizeProg`)
approximating the univariate Gaussian `(γ, δ)`-partition cell distributions `(exactCoordP,
exactCoordQ)` within total variation error `min ε (1 / 2) * Δ / (50 * n)` in
`O((n / ε) * log^3(n / (ε * Δ)))` arithmetic operations, together with the deterministic Real-RAM
tabulation combinator `finTabProg`, from Section 4 (`sec:alg`) of `arXiv:2503.11099v1`
(*Approximating the Total Variation Distance between Gaussians* by Arnab Bhattacharyya, Weiming
Feng, and Piyush Srivastava).

## Main declarations

* `finTabProg`, `finTabProg_spec`: deterministic `RealRAMProg` finite tabulation combinator.
* `oneDimDiscretizeProg`, `oneDimDiscretizeProg_spec`: deterministic `RealRAMProg` algorithm
  computing approximate discrete distributions `(P̃_i, Q̃_i)` on `Fin M`.

## Source correspondence

* `arXiv:2503.11099v1` (`ms.tex`), Section 4 (`sec:alg`, lines 861–948):
  * `\label{lem:one-dim}`: `oneDimDiscretizeProg`, `oneDimDiscretizeProg_spec`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal Real
open MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2503_11099

/-! ### 1. One-Dimensional Gaussian Discretization Algorithm (`lem:one-dim`) -/

section OneDimAlgorithm

private lemma gaussianReal_singleton_eq_zero (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (r : ℝ) :
    (gaussianReal μ v).real ({r} : Set ℝ) = 0 := by
  rw [← Set.Icc_self r, gaussianReal_Icc_eq_erf μ hv le_rfl, sub_self, zero_div]

private lemma gaussianRatio_interval_bounds (μ : ℝ) {v : ℝ≥0} (hv : 0 < v)
    (lo? hi? : Option ℝ) (hlo : ∀ a ∈ lo?, 0 < a) (hhi : ∀ b ∈ hi?, 0 < b) :
    {z : ℝ | (∀ a ∈ lo?, a ≤ gaussianPDFReal μ v z / gaussianPDFReal 0 1 z) ∧
      (∀ b ∈ hi?, gaussianPDFReal μ v z / gaussianPDFReal 0 1 z ≤ b)} =
      {z : ℝ | (∀ L ∈ lo?.map (fun a ↦ Real.log (a * √(v : ℝ))),
          L ≤ ((1 - 1 / (v : ℝ)) / 2) * z ^ 2 + (μ / (v : ℝ)) * z +
            (-μ ^ 2 / (2 * (v : ℝ)))) ∧
        (∀ U ∈ hi?.map (fun b ↦ Real.log (b * √(v : ℝ))),
          ((1 - 1 / (v : ℝ)) / 2) * z ^ 2 + (μ / (v : ℝ)) * z +
            (-μ ^ 2 / (2 * (v : ℝ))) ≤ U)} := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr hv
  have hsv_pos : 0 < √(v : ℝ) := Real.sqrt_pos.mpr hv_pos
  ext z
  simp only [Set.mem_ofPred_eq, Option.mem_def, Option.map_eq_some_iff]
  rw [gaussianPDFReal_div_std_eq μ hv z]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor
  · rintro L ⟨a, ha, rfl⟩
    have ha_pos := hlo a ha
    have hmul : a * √(v : ℝ) ≤ Real.exp (((1 - 1 / (v : ℝ)) / 2) * z ^ 2 +
        (μ / (v : ℝ)) * z + (-μ ^ 2 / (2 * (v : ℝ)))) := by
      have := h1 a ha
      rwa [one_div_mul_eq_div, le_div_iff₀ hsv_pos] at this
    exact (Real.log_le_log (mul_pos ha_pos hsv_pos) hmul).trans_eq (Real.log_exp _)
  · rintro U ⟨b, hb, rfl⟩
    have hb_pos := hhi b hb
    have hmul : Real.exp (((1 - 1 / (v : ℝ)) / 2) * z ^ 2 +
        (μ / (v : ℝ)) * z + (-μ ^ 2 / (2 * (v : ℝ)))) ≤ b * √(v : ℝ) := by
      have := h2 b hb
      rwa [one_div_mul_eq_div, div_le_iff₀ hsv_pos] at this
    exact (Real.log_exp _).symm.le.trans (Real.log_le_log (Real.exp_pos _) hmul)
  · intro a ha
    have ha_pos := hlo a ha
    have hexp := Real.exp_le_exp.mpr (h1 _ ⟨a, ha, rfl⟩)
    rw [Real.exp_log (mul_pos ha_pos hsv_pos)] at hexp
    rwa [one_div_mul_eq_div, le_div_iff₀ hsv_pos]
  · intro b hb
    have hb_pos := hhi b hb
    have hexp := Real.exp_le_exp.mpr (h2 _ ⟨b, hb, rfl⟩)
    rw [Real.exp_log (mul_pos hb_pos hsv_pos)] at hexp
    rwa [one_div_mul_eq_div, div_le_iff₀ hsv_pos]

private def cellRatioBoundsProg (γ δ : ℝ) (m k : ℕ) : RealRAMProg (Option ℝ × Option ℝ) :=
  .op2 .add 1 δ fun opd ↦
    if k < m then
      let j := m - 1 - k
      let p₀ := if j = 0 then .pure (1 : ℝ) else
        (natPowProg opd (j - 1)).bind fun pw ↦ .op2 .mul pw γ fun g ↦ .op2 .sub 1 g .pure
      let p₁ := if j + 1 < m then
          (natPowProg opd j).bind fun pw ↦ .op2 .mul pw γ fun g ↦ .op2 .sub 1 g .pure
        else .pure (0 : ℝ)
      p₀.bind fun hi ↦
        if j + 1 < m then p₁.map fun lo ↦ (some lo, some hi) else .pure (none, some hi)
    else if k = m then .pure (some 1, some 1)
    else
      let j := k - (m + 1)
      let p₀ := if j = 0 then .pure (1 : ℝ) else
        (natPowProg opd (j - 1)).bind fun pw ↦ .op2 .mul pw γ fun g ↦ .op2 .sub 1 g .pure
      let p₁ := if j + 1 < m then
          (natPowProg opd j).bind fun pw ↦ .op2 .mul pw γ fun g ↦ .op2 .sub 1 g .pure
        else .pure (0 : ℝ)
      p₀.bind fun a₀ ↦ .op2 .div 1 a₀ fun lo ↦
        if j + 1 < m then p₁.bind fun a₁ ↦ .op2 .div 1 a₁ fun hi ↦ .pure (some lo, some hi)
        else .pure (some lo, none)

private def cellRatioBoundsVal (γ δ : ℝ) (m k : ℕ) : Option ℝ × Option ℝ :=
  if k < m then
    let j := m - 1 - k
    (if j + 1 < m then some (gdEndpoint γ δ (j + 1)) else none, some (gdEndpoint γ δ j))
  else if k = m then (some 1, some 1)
  else
    let j := k - (m + 1)
    (some (1 / gdEndpoint γ δ j), if j + 1 < m then some (1 / gdEndpoint γ δ (j + 1)) else none)

private lemma cellRatioBoundsProg_spec {γ δ : ℝ} (_hγ₀ : 0 < γ) (_hγ₁ : γ < 1) (_hδ₀ : 0 < δ)
    {k : ℕ} (hk : k < 2 * gdNumSteps γ δ + 1) :
    let m := gdNumSteps γ δ
    IsDetCost (4 * Nat.log2 (m + 1) + 11) (cellRatioBoundsProg γ δ m k) ∧
      (cellRatioBoundsProg γ δ m k).runDet = cellRatioBoundsVal γ δ m k := by
  intro m
  have hlog1 : ∀ n ≤ m, Nat.log2 n ≤ Nat.log2 (m + 1) := fun n hn ↦ by
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
    exact Nat.log_mono_right (by omega)
  have hep_prog : ∀ t : ℕ, t < m → IsDetCost (2 * Nat.log2 (m + 1) + 4)
      (if t = 0 then .pure (1 : ℝ) else
        (natPowProg (1 + δ) (t - 1)).bind fun pw ↦
          .op2 .mul pw γ fun g ↦ .op2 .sub 1 g .pure) ∧
      (if t = 0 then .pure (1 : ℝ) else
        (natPowProg (1 + δ) (t - 1)).bind fun pw ↦
          .op2 .mul pw γ fun g ↦ .op2 .sub 1 g .pure).runDet =
        gdEndpoint γ δ t := fun t ht ↦ by
    by_cases ht0 : t = 0
    · simp only [ht0, ↓reduceIte, gdEndpoint_zero]
      exact ⟨(isDetCost_pure _).mono (Nat.zero_le _), rfl⟩
    · simp only [ht0, ↓reduceIte]
      obtain ⟨hcp, hrp⟩ := natPowProg_spec (1 + δ) (t - 1)
      have hsub := hlog1 (t - 1) (by omega)
      refine ⟨(hcp.bind (isDetCost_op2 .mul _ γ
        (isDetCost_op2 .sub 1 _ (isDetCost_pure _)))).mono (by omega), ?_⟩
      rw [RealRAMProg.runDet_bind hcp.isDeterministic, hrp, rd_op2, evB_mul, rd_op2, evB_sub,
        RealRAMProg.runDet_pure, gdEndpoint_of_ne_zero_of_lt ht0 ht]
  have hnext_prog : ∀ t : ℕ, IsDetCost (2 * Nat.log2 (m + 1) + 4)
      (if t + 1 < m then (natPowProg (1 + δ) t).bind fun pw ↦
        .op2 .mul pw γ fun g ↦ .op2 .sub 1 g .pure else .pure (0 : ℝ)) ∧
      (t + 1 < m → (if t + 1 < m then (natPowProg (1 + δ) t).bind fun pw ↦
        .op2 .mul pw γ fun g ↦ .op2 .sub 1 g .pure else .pure (0 : ℝ)).runDet =
        gdEndpoint γ δ (t + 1)) := fun t ↦ by
    by_cases htm : t + 1 < m
    · simp only [htm, ↓reduceIte]
      obtain ⟨hcp, hrp⟩ := natPowProg_spec (1 + δ) t
      have hsub := hlog1 t (by omega)
      refine ⟨(hcp.bind (isDetCost_op2 .mul _ γ
        (isDetCost_op2 .sub 1 _ (isDetCost_pure _)))).mono (by omega), fun _ ↦ ?_⟩
      rw [RealRAMProg.runDet_bind hcp.isDeterministic, hrp, rd_op2, evB_mul, rd_op2, evB_sub,
        RealRAMProg.runDet_pure, gdEndpoint_of_ne_zero_of_lt (Nat.succ_ne_zero t) htm,
        Nat.succ_sub_one]
    · simp only [htm, ↓reduceIte, false_implies, and_true]
      exact (isDetCost_pure _).mono (Nat.zero_le _)
  refine ⟨isDetCost_op2 .add 1 δ ?_, ?_⟩
  · rw [evB_add]
    by_cases hlt : k < m
    · simp only [hlt, ↓reduceIte]
      set j := m - 1 - k
      have hp0 := (hep_prog j (by omega)).1
      have hp1 := (hnext_prog j).1
      exact (hp0.bind (isDetCost_ite (C := 2 * Nat.log2 (m + 1) + 4) (j + 1 < m)
        (fun _ ↦ hp1.map _) (fun _ ↦ (isDetCost_pure _).mono (Nat.zero_le _)))).mono (by omega)
    · simp only [hlt, ↓reduceIte]
      by_cases heq : k = m
      · simp only [heq, ↓reduceIte]
        exact (isDetCost_pure _).mono (Nat.zero_le _)
      · simp only [heq, ↓reduceIte]
        set j := k - (m + 1)
        have hp0 := (hep_prog j (by omega)).1
        have hp1 := (hnext_prog j).1
        have h_ite : IsDetCost (2 * Nat.log2 (m + 1) + 5)
            (if j + 1 < m then
              (if j + 1 < m then (natPowProg (1 + δ) j).bind fun pw ↦
                  .op2 .mul pw γ fun g ↦ .op2 .sub 1 g .pure else .pure 0).bind fun a₁ ↦
                .op2 .div 1 a₁ fun hi ↦ .pure
                  (some (evalBinaryOp .div 1
                    (if j = 0 then RealRAMProg.pure (1 : ℝ) else
                      (natPowProg (1 + δ) (j - 1)).bind fun pw ↦
                        .op2 .mul pw γ fun g ↦ .op2 .sub 1 g .pure).runDet), some hi)
            else .pure (some (evalBinaryOp .div 1
                    (if j = 0 then RealRAMProg.pure (1 : ℝ) else
                      (natPowProg (1 + δ) (j - 1)).bind fun pw ↦
                        .op2 .mul pw γ fun g ↦ .op2 .sub 1 g .pure).runDet), none)) :=
          isDetCost_ite (j + 1 < m)
            (fun _ ↦ hp1.bind (C₁ := 2 * Nat.log2 (m + 1) + 4) (C₂ := 1)
              (isDetCost_op2 .div 1 _ (C := 0) (isDetCost_pure _)))
            (fun _ ↦ (isDetCost_pure _).mono (Nat.zero_le _))
        exact (hp0.bind (C₁ := 2 * Nat.log2 (m + 1) + 4) (C₂ := 2 * Nat.log2 (m + 1) + 6)
          (isDetCost_op2 .div 1 _ h_ite)).mono (by omega)
  · dsimp only [cellRatioBoundsProg, cellRatioBoundsVal]
    rw [rd_op2, evB_add]
    by_cases hlt : k < m
    · simp only [hlt, ↓reduceIte]
      set j := m - 1 - k
      obtain ⟨hc0, hr0⟩ := hep_prog j (by omega)
      obtain ⟨hc1, hr1⟩ := hnext_prog j
      rw [RealRAMProg.runDet_bind hc0.isDeterministic, hr0]
      by_cases hj1 : j + 1 < m
      · simp only [hj1, ↓reduceIte] at hc1 hr1 ⊢
        rw [runDet_map hc1.isDeterministic, hr1 trivial]
      · simp only [hj1, ↓reduceIte, RealRAMProg.runDet_pure]
    · simp only [hlt, ↓reduceIte]
      by_cases heq : k = m
      · simp only [heq, ↓reduceIte, RealRAMProg.runDet_pure]
      · simp only [heq, ↓reduceIte]
        set j := k - (m + 1)
        obtain ⟨hc0, hr0⟩ := hep_prog j (by omega)
        obtain ⟨hc1, hr1⟩ := hnext_prog j
        rw [RealRAMProg.runDet_bind hc0.isDeterministic, hr0, rd_op2, evB_div]
        by_cases hj1 : j + 1 < m
        · simp only [hj1, ↓reduceIte] at hc1 hr1 ⊢
          rw [RealRAMProg.runDet_bind hc1.isDeterministic, hr1 trivial, rd_op2, evB_div,
            RealRAMProg.runDet_pure]
        · simp only [hj1, ↓reduceIte, RealRAMProg.runDet_pure]

private lemma ratio_eq_const_singleton_null {μ₀ : ℝ} {v₀ : ℝ≥0} (hv₀ : 0 < v₀)
    {μ : ℝ} {v : ℝ≥0} (hv : 0 < v) (hne : μ ≠ 0 ∨ (v : ℝ) ≠ 1) (c : ℝ) :
    (gaussianReal μ₀ v₀).real {z | gaussianPDFReal μ v z / gaussianPDFReal 0 1 z = c} = 0 := by
  by_cases hc : 0 < c
  · let A := (1 - 1 / (v : ℝ)) / 2
    let B := μ / (v : ℝ)
    let C := -μ ^ 2 / (2 * (v : ℝ)) - Real.log (c * √(v : ℝ))
    have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr hv
    have hsv_pos : 0 < √(v : ℝ) := Real.sqrt_pos.mpr hv_pos
    have hAB_ne : A ≠ 0 ∨ B ≠ 0 := by
      rcases hne with hμ | hv1
      · right; exact div_ne_zero hμ hv_pos.ne'
      · left; intro hA; apply hv1
        have : 1 - 1 / (v : ℝ) = 0 := by dsimp [A] at hA; linarith
        exact ((div_eq_one_iff_eq hv_pos.ne').mp (by linarith : 1 / (v : ℝ) = 1)).symm
    have hset : {z | gaussianPDFReal μ v z / gaussianPDFReal 0 1 z = c} =
        {z | A * z ^ 2 + B * z + C = 0} := by
      ext z
      change gaussianPDFReal μ v z / gaussianPDFReal 0 1 z = c ↔ A * z ^ 2 + B * z + C = 0
      rw [gaussianPDFReal_div_std_eq μ hv z, one_div_mul_eq_div, div_eq_iff hsv_pos.ne']
      exact ⟨fun h ↦ by
          have hlog := congrArg Real.log h
          rw [Real.log_exp] at hlog
          dsimp only [A, B, C]
          linarith,
        fun h ↦ by
          have hexp := congrArg Real.exp (show ((1 - 1 / (v : ℝ)) / 2) * z ^ 2 +
            (μ / (v : ℝ)) * z + (-μ ^ 2 / (2 * (v : ℝ))) = Real.log (c * √(v : ℝ)) by
              dsimp only [A, B, C] at h; linarith)
          rwa [Real.exp_log (mul_pos hc hsv_pos)] at hexp⟩
    rw [hset]
    by_cases hA0 : A = 0
    · have hB0 : B ≠ 0 := hAB_ne.resolve_left (not_not.mpr hA0)
      have hsing : {z | A * z ^ 2 + B * z + C = 0} = {-C / B} := by
        ext z
        change A * z ^ 2 + B * z + C = 0 ↔ z = -C / B
        rw [hA0, zero_mul, zero_add, eq_div_iff hB0]
        exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      rw [hsing]
      exact gaussianReal_singleton_eq_zero μ₀ hv₀.ne' _
    · have hdisc : {z | A * z ^ 2 + B * z + C = 0} ⊆
          ({(-B - √(B ^ 2 - 4 * A * C)) / (2 * A),
            (-B + √(B ^ 2 - 4 * A * C)) / (2 * A)} : Finset ℝ) := fun z hz ↦ by
        simp only [Set.mem_ofPred_eq] at hz
        have hcomp : (2 * A * z + B) ^ 2 = B ^ 2 - 4 * A * C := by linear_combination 4 * A * hz
        have hsq : (2 * A * z + B) ^ 2 = (√(B ^ 2 - 4 * A * C)) ^ 2 :=
          hcomp.trans (Real.sq_sqrt (hcomp ▸ sq_nonneg _)).symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h2
        · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff]
          right; rw [eq_div_iff (by positivity : 2 * A ≠ 0)]; linarith
        · simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff]
          left; rw [eq_div_iff (by positivity : 2 * A ≠ 0)]; linarith
      let F : Finset ℝ :=
        {(-B - √(B ^ 2 - 4 * A * C)) / (2 * A), (-B + √(B ^ 2 - 4 * A * C)) / (2 * A)}
      have hF : (gaussianReal μ₀ v₀).real (F : Set ℝ) = 0 := by
        rw [show (F : Set ℝ) = ⋃ r ∈ F, ({r} : Set ℝ) by ext; simp,
          measureReal_biUnion_finset (fun x _ y _ h ↦ Set.disjoint_singleton.mpr h)
            (fun _ _ ↦ measurableSet_singleton _)]
        exact Finset.sum_eq_zero fun r _ ↦ gaussianReal_singleton_eq_zero μ₀ hv₀.ne' r
      exact le_antisymm ((measureReal_mono hdisc).trans_eq hF) measureReal_nonneg
  · have hemp : {z | gaussianPDFReal μ v z / gaussianPDFReal 0 1 z = c} = ∅ :=
      Set.eq_empty_of_forall_notMem fun z hz ↦ hc (hz ▸ div_pos
        (gaussianPDFReal_pos μ v z hv.ne') (gaussianPDFReal_pos 0 1 z one_ne_zero))
    rw [hemp, measureReal_empty]

private lemma exactCell_eq_pairEval {γ δ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ)
    (μ₀ : ℝ) {v₀ : ℝ≥0} (hv₀ : 0 < v₀) (μ : ℝ) {v : ℝ≥0} (hv : 0 < v)
    (hne : μ ≠ 0 ∨ (v : ℝ) ≠ 1) (k : Fin (2 * gdNumSteps γ δ + 1)) :
    let m := gdNumSteps γ δ
    let A := (1 - 1 / (v : ℝ)) / 2
    let B := μ / (v : ℝ)
    let C := -μ ^ 2 / (2 * (v : ℝ))
    let bounds := cellRatioBoundsVal γ δ m k.1
    let lo? := bounds.1.map fun a ↦ Real.log (a * √(v : ℝ))
    let hi? := bounds.2.map fun b ↦ Real.log (b * √(v : ℝ))
    quadPairOrdered (quadBandProg A B C lo? hi?).runDet ∧
      (gaussianReal μ₀ v₀).real {x | gdCellIndex γ δ
          (gaussianPDFReal μ v x / gaussianPDFReal 0 1 x) = (gdCellOrderEquiv m).symm k} =
        pairEval μ₀ v₀ (quadBandProg A B C lo? hi?).runDet := by
  intro m A B C bounds lo? hi?
  obtain ⟨_, hord, hquad⟩ := quadBandProg_spec (μ := μ₀) hv₀ A B C lo? hi?
  refine ⟨hord, ?_⟩
  rw [← hquad]
  have hlo_pos : ∀ a ∈ bounds.1, 0 < a := fun a ha ↦ by
    dsimp [bounds, cellRatioBoundsVal] at ha
    by_cases h1 : k.1 < m
    · simp only [h1, ↓reduceIte] at ha
      by_cases h2 : m - 1 - k.1 + 1 < m
      · simp only [h2, ↓reduceIte, Option.mem_def, Option.some.injEq] at ha
        rw [← ha]; exact gdEndpoint_pos hγ₀ hγ₁ hδ₀ h2
      · simp only [h2, ↓reduceIte, Option.mem_def] at ha; contradiction
    · simp only [h1, ↓reduceIte] at ha
      by_cases h2 : k.1 = m
      · simp only [h2, ↓reduceIte, Option.mem_def, Option.some.injEq] at ha
        rw [← ha]; norm_num
      · simp only [h2, ↓reduceIte, Option.mem_def, Option.some.injEq] at ha
        rw [← ha]
        exact one_div_pos.mpr (gdEndpoint_pos hγ₀ hγ₁ hδ₀ (by have := k.2; omega))
  have hhi_pos : ∀ b ∈ bounds.2, 0 < b := fun b hb ↦ by
    dsimp [bounds, cellRatioBoundsVal] at hb
    by_cases h1 : k.1 < m
    · simp only [h1, ↓reduceIte, Option.mem_def, Option.some.injEq] at hb
      rw [← hb]; exact gdEndpoint_pos hγ₀ hγ₁ hδ₀ (by omega)
    · simp only [h1, ↓reduceIte] at hb
      by_cases h2 : k.1 = m
      · simp only [h2, ↓reduceIte, Option.mem_def, Option.some.injEq] at hb
        rw [← hb]; norm_num
      · simp only [h2, ↓reduceIte] at hb
        by_cases h3 : k.1 - (m + 1) + 1 < m
        · simp only [h3, ↓reduceIte, Option.mem_def, Option.some.injEq] at hb
          rw [← hb]; exact one_div_pos.mpr (gdEndpoint_pos hγ₀ hγ₁ hδ₀ h3)
        · simp only [h3, ↓reduceIte, Option.mem_def] at hb; contradiction
  rw [← gaussianRatio_interval_bounds μ hv bounds.1 bounds.2 hlo_pos hhi_pos]
  let S : Set ℝ := {x | gdCellIndex γ δ (gaussianPDFReal μ v x / gaussianPDFReal 0 1 x) =
    (gdCellOrderEquiv m).symm k}
  let T : Set ℝ := {z | (∀ a ∈ bounds.1, a ≤ gaussianPDFReal μ v z / gaussianPDFReal 0 1 z) ∧
    (∀ b ∈ bounds.2, gaussianPDFReal μ v z / gaussianPDFReal 0 1 z ≤ b)}
  have hr_meas : Measurable fun z ↦ gaussianPDFReal μ v z / gaussianPDFReal 0 1 z :=
    (measurable_gaussianPDFReal μ v).div (measurable_gaussianPDFReal 0 1)
  have hS_meas : MeasurableSet S :=
    ((measurable_gdCellIndex hγ₀ hγ₁ hδ₀).comp hr_meas) (measurableSet_singleton _)
  have hT_meas : MeasurableSet T := by
    change MeasurableSet
      ({z | ∀ a ∈ bounds.1, a ≤ gaussianPDFReal μ v z / gaussianPDFReal 0 1 z} ∩
        {z | ∀ b ∈ bounds.2, gaussianPDFReal μ v z / gaussianPDFReal 0 1 z ≤ b})
    refine MeasurableSet.inter ?_ ?_
    · rcases bounds.1 with _ | a
      · simp [MeasurableSet.univ]
      · simp only [Option.mem_def, Option.some.injEq, forall_eq']
        exact measurableSet_Ici.preimage hr_meas
    · rcases bounds.2 with _ | b
      · simp [MeasurableSet.univ]
      · simp only [Option.mem_def, Option.some.injEq, forall_eq']
        exact measurableSet_Iic.preimage hr_meas
  have hST : ∀ z : ℝ, z ∈ S → z ∈ T := fun z hz ↦ by
    have hnn : 0 ≤ gaussianPDFReal μ v z / gaussianPDFReal 0 1 z :=
      div_nonneg (gaussianPDFReal_nonneg μ v z) (gaussianPDFReal_nonneg 0 1 z)
    have hcell := (mem_gdCellSet_iff_gdCellIndex_eq hγ₀ hγ₁ hδ₀ hnn _).mpr hz
    dsimp [T, bounds, cellRatioBoundsVal]
    by_cases hlt : k.1 < m
    · have hk_eq : (gdCellOrderEquiv m).symm k = .low ⟨m - 1 - k.1, by omega⟩ := by
        apply (gdCellOrderEquiv m).injective
        ext
        simp [Nat.sub_sub_self (by omega : k.1 ≤ m - 1)]
      rw [hk_eq, gdCellSet_low] at hcell
      simp only [hlt, ↓reduceIte]
      split_ifs with hnext
      · exact ⟨fun a ha ↦ (Option.some.inj ha) ▸ hcell.1,
          fun b hb ↦ (Option.some.inj hb) ▸ hcell.2.le⟩
      · exact ⟨by simp, fun b hb ↦ (Option.some.inj hb) ▸ hcell.2.le⟩
    · by_cases heq : k.1 = m
      · have hk_eq : (gdCellOrderEquiv m).symm k = .eqOne := by
          apply (gdCellOrderEquiv m).injective
          ext
          simp [heq]
        rw [hk_eq, gdCellSet_eqOne] at hcell
        simp only [heq, lt_self_iff_false, ↓reduceIte]
        have h1 : gaussianPDFReal μ v z / gaussianPDFReal 0 1 z = 1 := hcell
        simp [h1]
      · have hk_gt : m + 1 ≤ k.1 := by omega
        have hk_eq : (gdCellOrderEquiv m).symm k =
            .high ⟨k.1 - (m + 1), by have := k.2; omega⟩ := by
          apply (gdCellOrderEquiv m).injective
          ext
          simp [hk_gt]
        rw [hk_eq, gdCellSet_high] at hcell
        dsimp only at hcell
        simp only [hlt, heq, ↓reduceIte]
        by_cases hnext : k.1 - (m + 1) + 1 < gdNumSteps γ δ
        · have hnext' : k.1 - (m + 1) + 1 < m := hnext
          simp only [hnext, hnext', ↓reduceIte] at hcell ⊢
          exact ⟨fun a ha ↦ (Option.some.inj ha) ▸ hcell.1.le,
            fun b hb ↦ (Option.some.inj hb) ▸ hcell.2⟩
        · have hnext' : ¬k.1 - (m + 1) + 1 < m := hnext
          simp only [hnext, hnext', ↓reduceIte] at hcell ⊢
          exact ⟨fun a ha ↦ (Option.some.inj ha) ▸ hcell.le, by simp⟩
  have hTS_sub : T \ S ⊆
      (match bounds.1 with
        | none => ∅
        | some a => {z | gaussianPDFReal μ v z / gaussianPDFReal 0 1 z = a}) ∪
      (match bounds.2 with
        | none => ∅
        | some b => {z | gaussianPDFReal μ v z / gaussianPDFReal 0 1 z = b}) := by
    intro z ⟨hzT, hzS⟩
    let r := gaussianPDFReal μ v z / gaussianPDFReal 0 1 z
    have hnn : 0 ≤ r := div_nonneg (gaussianPDFReal_nonneg μ v z) (gaussianPDFReal_nonneg 0 1 z)
    dsimp [T, bounds, cellRatioBoundsVal] at hzT ⊢
    by_cases hlt : k.1 < m
    · simp only [hlt, ↓reduceIte] at hzT ⊢
      have hk_eq : (gdCellOrderEquiv m).symm k = .low ⟨m - 1 - k.1, by omega⟩ := by
        apply (gdCellOrderEquiv m).injective; ext; simp [Nat.sub_sub_self (by omega : k.1 ≤ m - 1)]
      have hnot_mem : ¬r ∈ gdCellSet γ δ (.low ⟨m - 1 - k.1, by omega⟩) := fun hm' ↦
        hzS ((mem_gdCellSet_iff_gdCellIndex_eq hγ₀ hγ₁ hδ₀ hnn _).mp (hk_eq ▸ hm'))
      rw [gdCellSet_low] at hnot_mem
      dsimp only at hnot_mem
      right
      split_ifs at hzT with hnext
      · have h1 := hzT.1 _ rfl; have h2 := hzT.2 _ rfl
        exact le_antisymm h2 (by by_contra hlt'; exact hnot_mem ⟨h1, lt_of_not_ge hlt'⟩)
      · have h2 := hzT.2 _ rfl
        exact le_antisymm h2 (by
          by_contra hlt'
          exact hnot_mem ⟨by
            rw [show m - 1 - k.1 + 1 = m by omega, gdEndpoint_numSteps]
            exact hnn, lt_of_not_ge hlt'⟩)
    · by_cases heq : k.1 = m
      · exfalso
        have hzT' : (∀ a ∈ (some (1 : ℝ)), a ≤ r) ∧ (∀ b ∈ (some (1 : ℝ)), r ≤ b) := by
          simpa [heq] using hzT
        have h1 : r = 1 := le_antisymm (hzT'.2 1 rfl) (hzT'.1 1 rfl)
        have hk_eq : (gdCellOrderEquiv m).symm k = .eqOne := by
          apply (gdCellOrderEquiv m).injective; ext; simp [heq]
        exact hzS ((mem_gdCellSet_iff_gdCellIndex_eq hγ₀ hγ₁ hδ₀ hnn _).mp
          (hk_eq ▸ (by simpa [gdCellSet_eqOne] using h1)))
      · simp only [hlt, heq, ↓reduceIte] at hzT ⊢
        have hk_gt : m + 1 ≤ k.1 := by omega
        have hk_eq : (gdCellOrderEquiv m).symm k =
            .high ⟨k.1 - (m + 1), by have := k.2; omega⟩ := by
          apply (gdCellOrderEquiv m).injective; ext; simp [hk_gt]
        have hnot_mem :
            ¬r ∈ gdCellSet γ δ (.high ⟨k.1 - (m + 1), by have := k.2; omega⟩) := fun hm' ↦
          hzS ((mem_gdCellSet_iff_gdCellIndex_eq hγ₀ hγ₁ hδ₀ hnn _).mp (hk_eq ▸ hm'))
        rw [gdCellSet_high] at hnot_mem
        dsimp only at hnot_mem
        left
        by_cases hnext : k.1 - (m + 1) + 1 < gdNumSteps γ δ
        · have hnext' : k.1 - (m + 1) + 1 < m := hnext
          simp only [hnext, hnext', ↓reduceIte] at hzT hnot_mem ⊢
          have h1 := hzT.1 _ rfl; have h2 := hzT.2 _ rfl
          exact le_antisymm (by by_contra hgt; exact hnot_mem ⟨lt_of_not_ge hgt, h2⟩) h1
        · have hnext' : ¬k.1 - (m + 1) + 1 < m := hnext
          simp only [hnext, hnext', ↓reduceIte] at hzT hnot_mem ⊢
          have h1 := hzT.1 _ rfl
          exact le_antisymm (by by_contra hgt; exact hnot_mem (lt_of_not_ge hgt)) h1
  have hnull1 : (gaussianReal μ₀ v₀).real (S \ T) = 0 := by
    rw [Set.eq_empty_of_forall_notMem (s := S \ T) fun z hz ↦ hz.2 (hST z hz.1), measureReal_empty]
  have hnull2 : (gaussianReal μ₀ v₀).real (T \ S) = 0 := by
    have ha : (gaussianReal μ₀ v₀).real (match bounds.1 with
        | none => ∅
        | some a => {z | gaussianPDFReal μ v z / gaussianPDFReal 0 1 z = a}) = 0 := by
      cases h1 : bounds.1 <;> [simp; exact ratio_eq_const_singleton_null hv₀ hv hne _]
    have hb : (gaussianReal μ₀ v₀).real (match bounds.2 with
        | none => ∅
        | some b => {z | gaussianPDFReal μ v z / gaussianPDFReal 0 1 z = b}) = 0 := by
      cases h2 : bounds.2 <;> [simp; exact ratio_eq_const_singleton_null hv₀ hv hne _]
    exact le_antisymm ((measureReal_mono hTS_sub).trans ((measureReal_union_le _ _).trans_eq
      (by rw [ha, hb, add_zero]))) measureReal_nonneg
  exact measureReal_symmDiff_zero_iff (gaussianReal μ₀ v₀) hS_meas hT_meas hnull1 hnull2

private def exactCellProg (μ₀ σ₀2 μ σ2 γ δ ε : ℝ) (m k : ℕ) : RealRAMProg ℝ :=
  .op2 .div 1 σ2 fun invσ ↦ .op2 .sub 1 invσ fun t₁ ↦ .op2 .div t₁ 2 fun A ↦
    .op2 .div μ σ2 fun B ↦ .op2 .mul μ μ fun μ2 ↦ .op2 .mul 2 σ2 fun tσ2 ↦
      .op2 .div μ2 tσ2 fun Cpos ↦ .op1 .neg Cpos fun C ↦ .op1 .sqrt σ2 fun sσ ↦
        (cellRatioBoundsProg γ δ m k).bind fun (a?, b?) ↦
          (match a? with
            | none => RealRAMProg.pure none
            | some a =>
                RealRAMProg.op2 .mul a sσ fun as ↦ RealRAMProg.op1 .log as fun la ↦
                  RealRAMProg.pure (some la)).bind fun lo? ↦
          (match b? with
            | none => RealRAMProg.pure none
            | some b =>
                RealRAMProg.op2 .mul b sσ fun bs ↦ RealRAMProg.op1 .log bs fun lb ↦
                  RealRAMProg.pure (some lb)).bind fun hi? ↦
          (quadBandProg A B C lo? hi?).bind fun q ↦ approxQuadPairProg μ₀ σ₀2 ε q

private lemma exactCellProg_spec (μ₀ : ℝ) {v₀ : ℝ≥0} (hv₀ : 0 < v₀) (μ : ℝ) {v : ℝ≥0}
    (hv : 0 < v) (hne : μ ≠ 0 ∨ (v : ℝ) ≠ 1) {γ δ ε : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hδ₀ : 0 < δ) (hε : 0 < ε) (k : Fin (2 * gdNumSteps γ δ + 1)) :
    let m := gdNumSteps γ δ
    let p := exactCellProg μ₀ (v₀ : ℝ) μ (v : ℝ) γ δ ε m k.1
    IsDetCost (32040 * (Nat.ceil (Real.log (1 / (ε / 2))) + 1) ^ 2 +
        4 * Nat.log2 (m + 1) + 54) p ∧
      0 ≤ p.runDet ∧
      |p.runDet - (gaussianReal μ₀ v₀).real {x | gdCellIndex γ δ
        (gaussianPDFReal μ v x / gaussianPDFReal 0 1 x) = (gdCellOrderEquiv m).symm k}| ≤ ε := by
  intro m p
  let A := (1 - 1 / (v : ℝ)) / 2
  let B := μ / (v : ℝ)
  let C := -μ ^ 2 / (2 * (v : ℝ))
  let bounds := cellRatioBoundsVal γ δ m k.1
  let lo? := bounds.1.map fun a ↦ Real.log (a * √(v : ℝ))
  let hi? := bounds.2.map fun b ↦ Real.log (b * √(v : ℝ))
  obtain ⟨hcb, hrb⟩ := cellRatioBoundsProg_spec hγ₀ hγ₁ hδ₀ k.2
  obtain ⟨hord, hprob⟩ := exactCell_eq_pairEval hγ₀ hγ₁ hδ₀ μ₀ hv₀ μ hv hne k
  obtain ⟨hcq, _, _⟩ := quadBandProg_spec (μ := μ₀) hv₀ A B C lo? hi?
  obtain ⟨hc_ap, hnn_ap, herr_ap⟩ := approxQuadPairProg_spec μ₀ hv₀ hε _ hord
  have hlo_p : ∀ a? : Option ℝ, IsDetCost 2 (match a? with
        | none => RealRAMProg.pure none
        | some a => RealRAMProg.op2 .mul a √(v : ℝ) fun as ↦
            RealRAMProg.op1 .log as fun la ↦ RealRAMProg.pure (some la)) ∧
      (match a? with
        | none => RealRAMProg.pure none
        | some a => RealRAMProg.op2 .mul a √(v : ℝ) fun as ↦
            RealRAMProg.op1 .log as fun la ↦ RealRAMProg.pure (some la)).runDet =
        a?.map fun a ↦ Real.log (a * √(v : ℝ)) := fun a? ↦ by
    cases a? with
    | none => exact ⟨(isDetCost_pure _).mono (Nat.zero_le _), rfl⟩
    | some a =>
        refine ⟨isDetCost_op2 .mul _ _ <| isDetCost_op1 .log _ <| isDetCost_pure _, ?_⟩
        rw [rd_op2, evB_mul, rd_op1, evU_log, RealRAMProg.runDet_pure]
        rfl
  have h_quad : IsDetCost (32040 * (Nat.ceil (Real.log (1 / (ε / 2))) + 1) ^ 2 + 30)
      ((quadBandProg A B C lo? hi?).bind fun q ↦ approxQuadPairProg μ₀ (v₀ : ℝ) ε q) :=
    (hcq.bind hc_ap).mono (by omega)
  have h_hi : IsDetCost (32040 * (Nat.ceil (Real.log (1 / (ε / 2))) + 1) ^ 2 + 32)
      ((match bounds.2 with
        | none => RealRAMProg.pure none
        | some b => RealRAMProg.op2 .mul b √(v : ℝ) fun bs ↦
            RealRAMProg.op1 .log bs fun lb ↦ RealRAMProg.pure (some lb)).bind fun hi?' ↦
        (quadBandProg A B C lo? hi?').bind fun q ↦ approxQuadPairProg μ₀ (v₀ : ℝ) ε q) := by
    have hb := (hlo_p bounds.2).1.bind (C₁ := 2)
      (C₂ := 32040 * (Nat.ceil (Real.log (1 / (ε / 2))) + 1) ^ 2 + 30)
      (f := fun hi?' ↦ (quadBandProg A B C lo? hi?').bind fun q ↦
        approxQuadPairProg μ₀ (v₀ : ℝ) ε q)
      (by rw [(hlo_p bounds.2).2]; exact h_quad)
    exact hb.mono (by omega)
  have h_lo : IsDetCost (32040 * (Nat.ceil (Real.log (1 / (ε / 2))) + 1) ^ 2 + 34)
      ((match bounds.1 with
        | none => RealRAMProg.pure none
        | some a => RealRAMProg.op2 .mul a √(v : ℝ) fun as ↦
            RealRAMProg.op1 .log as fun la ↦ RealRAMProg.pure (some la)).bind fun lo?' ↦
        (match bounds.2 with
          | none => RealRAMProg.pure none
          | some b => RealRAMProg.op2 .mul b √(v : ℝ) fun bs ↦
              RealRAMProg.op1 .log bs fun lb ↦ RealRAMProg.pure (some lb)).bind fun hi?' ↦
        (quadBandProg A B C lo?' hi?').bind fun q ↦ approxQuadPairProg μ₀ (v₀ : ℝ) ε q) := by
    have ha := (hlo_p bounds.1).1.bind (C₁ := 2)
      (C₂ := 32040 * (Nat.ceil (Real.log (1 / (ε / 2))) + 1) ^ 2 + 32)
      (f := fun lo?' ↦ (match bounds.2 with
          | none => RealRAMProg.pure none
          | some b => RealRAMProg.op2 .mul b √(v : ℝ) fun bs ↦
              RealRAMProg.op1 .log bs fun lb ↦ RealRAMProg.pure (some lb)).bind fun hi?' ↦
        (quadBandProg A B C lo?' hi?').bind fun q ↦ approxQuadPairProg μ₀ (v₀ : ℝ) ε q)
      (by rw [(hlo_p bounds.1).2]; exact h_hi)
    exact ha.mono (by omega)
  have htail : IsDetCost (32040 * (Nat.ceil (Real.log (1 / (ε / 2))) + 1) ^ 2 +
      4 * Nat.log2 (m + 1) + 45) ((cellRatioBoundsProg γ δ m k.1).bind fun (a?, b?) ↦
        (match a? with
          | none => RealRAMProg.pure none
          | some a => RealRAMProg.op2 .mul a √(v : ℝ) fun as ↦
              RealRAMProg.op1 .log as fun la ↦ RealRAMProg.pure (some la)).bind fun lo?' ↦
        (match b? with
          | none => RealRAMProg.pure none
          | some b => RealRAMProg.op2 .mul b √(v : ℝ) fun bs ↦
              RealRAMProg.op1 .log bs fun lb ↦ RealRAMProg.pure (some lb)).bind fun hi?' ↦
        (quadBandProg A B C lo?' hi?').bind fun q ↦ approxQuadPairProg μ₀ (v₀ : ℝ) ε q) := by
    have hc_b := hcb.bind (C₁ := 4 * Nat.log2 (m + 1) + 11)
      (C₂ := 32040 * (Nat.ceil (Real.log (1 / (ε / 2))) + 1) ^ 2 + 34)
      (f := fun x : Option ℝ × Option ℝ ↦
        (match x.1 with
          | none => RealRAMProg.pure none
          | some a => RealRAMProg.op2 .mul a √(v : ℝ) fun as ↦
              RealRAMProg.op1 .log as fun la ↦ RealRAMProg.pure (some la)).bind fun lo?' ↦
        (match x.2 with
          | none => RealRAMProg.pure none
          | some b => RealRAMProg.op2 .mul b √(v : ℝ) fun bs ↦
              RealRAMProg.op1 .log bs fun lb ↦ RealRAMProg.pure (some lb)).bind fun hi?' ↦
        (quadBandProg A B C lo?' hi?').bind fun q ↦ approxQuadPairProg μ₀ (v₀ : ℝ) ε q)
      (by rw [hrb]; exact h_lo)
    exact hc_b.mono (by omega)
  have hC : -(μ * μ / (2 * (v : ℝ))) = C := by dsimp [C]; ring
  have hc : IsDetCost (32040 * (Nat.ceil (Real.log (1 / (ε / 2))) + 1) ^ 2 +
      4 * Nat.log2 (m + 1) + 54) p := by
    dsimp only [p, exactCellProg]
    have hc9 : IsDetCost ((32040 * (Nat.ceil (Real.log (1 / (ε / 2))) + 1) ^ 2 +
        4 * Nat.log2 (m + 1) + 45) + 9)
        (.op2 .div 1 (v : ℝ) fun invσ ↦ .op2 .sub 1 invσ fun t₁ ↦ .op2 .div t₁ 2 fun A ↦
          .op2 .div μ (v : ℝ) fun B ↦ .op2 .mul μ μ fun μ2 ↦ .op2 .mul 2 (v : ℝ) fun tσ2 ↦
            .op2 .div μ2 tσ2 fun Cpos ↦ .op1 .neg Cpos fun C ↦ .op1 .sqrt (v : ℝ) fun sσ ↦
              (cellRatioBoundsProg γ δ m k.1).bind fun (a?, b?) ↦
                (match a? with
                  | none => RealRAMProg.pure none
                  | some a => RealRAMProg.op2 .mul a sσ fun as ↦ RealRAMProg.op1 .log as fun la ↦
                      RealRAMProg.pure (some la)).bind fun lo? ↦
                (match b? with
                  | none => RealRAMProg.pure none
                  | some b => RealRAMProg.op2 .mul b sσ fun bs ↦ RealRAMProg.op1 .log bs fun lb ↦
                      RealRAMProg.pure (some lb)).bind fun hi? ↦
                (quadBandProg A B C lo? hi?).bind fun q ↦ approxQuadPairProg μ₀ (v₀ : ℝ) ε q) := by
      refine isDetCost_op2 .div _ _ <| isDetCost_op2 .sub _ _ <| isDetCost_op2 .div _ _ <|
        isDetCost_op2 .div _ _ <| isDetCost_op2 .mul _ _ <| isDetCost_op2 .mul _ _ <|
        isDetCost_op2 .div _ _ <| isDetCost_op1 .neg _ <| isDetCost_op1 .sqrt _ ?_
      simp only [evB_div, evB_sub, evB_mul, evU_neg, evU_sqrt, hC]
      exact htail
    exact hc9.mono (by omega)
  have hrun :
      p.runDet = (approxQuadPairProg μ₀ (v₀ : ℝ) ε (quadBandProg A B C lo? hi?).runDet).runDet := by
    dsimp only [p, exactCellProg]
    rw [rd_op2, evB_div, rd_op2, evB_sub, rd_op2, evB_div, rd_op2, evB_div, rd_op2, evB_mul,
      rd_op2, evB_mul, rd_op2, evB_div, rd_op1, evU_neg, rd_op1, evU_sqrt, hC,
      RealRAMProg.runDet_bind hcb.isDeterministic, hrb,
      RealRAMProg.runDet_bind (hlo_p bounds.1).1.isDeterministic,
      (hlo_p bounds.1).2, RealRAMProg.runDet_bind (hlo_p bounds.2).1.isDeterministic,
      (hlo_p bounds.2).2]
    exact RealRAMProg.runDet_bind hcq.isDeterministic _
  exact ⟨hc, hrun ▸ hnn_ap, hrun ▸ hprob ▸ herr_ap⟩

/-- Deterministic `RealRAMProg` combinator tabulating `m` independent programs into `Fin m → α`. -/
def finTabProg {α : Type*} : (m : ℕ) → (Fin m → RealRAMProg α) → RealRAMProg (Fin m → α)
  | 0, _ => .pure Fin.elim0
  | m + 1, f => (f 0).bind fun a₀ ↦ (finTabProg m (fun i ↦ f i.succ)).map (Fin.cons a₀)

lemma finTabProg_spec {α : Type*} (m : ℕ) (f : Fin m → RealRAMProg α) (C : ℕ)
    (hf : ∀ i, IsDetCost C (f i)) :
    IsDetCost (m * C) (finTabProg m f) ∧ (finTabProg m f).runDet = fun i ↦ (f i).runDet := by
  induction m with
  | zero => exact ⟨(isDetCost_pure _).mono (by simp), funext fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
      obtain ⟨hc, hr⟩ := ih _ fun i ↦ hf i.succ
      have h0 := hf 0
      refine ⟨(h0.bind (hc.map _)).mono (by lia), ?_⟩
      dsimp [finTabProg]
      rw [RealRAMProg.runDet_bind h0.isDeterministic, runDet_map hc.isDeterministic, hr]
      exact funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i

private def finSumProg : (m : ℕ) → (Fin m → RealRAMProg ℝ) → RealRAMProg ℝ
  | 0, _ => .pure 0
  | m + 1, f =>
      (f 0).bind fun x₀ ↦ (finSumProg m (fun i ↦ f i.succ)).bind fun s ↦ .op2 .add x₀ s .pure

private lemma finSumProg_spec (m : ℕ) (f : Fin m → RealRAMProg ℝ) (C : ℕ)
    (hf : ∀ i, IsDetCost C (f i)) :
    IsDetCost (m * (C + 1)) (finSumProg m f) ∧
      (finSumProg m f).runDet = ∑ i : Fin m, (f i).runDet := by
  induction m with
  | zero => exact ⟨(isDetCost_pure (0 : ℝ)).mono (by simp), by simp [finSumProg]⟩
  | succ m ih =>
      obtain ⟨hc, hr⟩ := ih _ fun i ↦ hf i.succ
      have h0 := hf 0
      refine ⟨(h0.bind (hc.bind (isDetCost_op2 .add _ _ (isDetCost_pure _)))).mono (by lia), ?_⟩
      dsimp [finSumProg]
      rw [RealRAMProg.runDet_bind h0.isDeterministic, RealRAMProg.runDet_bind hc.isDeterministic,
        hr, Fin.sum_univ_succ]
      rfl

private def trimExcessAux : ℕ → (ℕ → ℝ) → ℝ → RealRAMProg (ℕ → ℝ)
  | 0, x, _ => .pure x
  | k + 1, x, rem => .op2 .min (x k) rem fun d ↦ .op2 .sub (x k) d fun xk' ↦
      .op2 .sub rem d fun rem' ↦ trimExcessAux k (fun j ↦ if j = k then xk' else x j) rem'

private lemma trimExcessAux_spec : ∀ (k : ℕ) (x : ℕ → ℝ) (rem : ℝ),
    (∀ j < k, 0 ≤ x j) → 0 ≤ rem → rem ≤ ∑ j ∈ Finset.range k, x j →
    IsDetCost (3 * k) (trimExcessAux k x rem) ∧
      let y := (trimExcessAux k x rem).runDet
      (∀ j, (j < k → 0 ≤ y j ∧ y j ≤ x j) ∧ (k ≤ j → y j = x j)) ∧
      ∑ j ∈ Finset.range k, y j = (∑ j ∈ Finset.range k, x j) - rem := by
  intro k
  induction k with
  | zero =>
      intro x rem _ hrem hle
      simp only [Finset.range_zero, Finset.sum_empty] at hle
      exact ⟨(isDetCost_pure x).mono (Nat.zero_le _),
        fun j ↦ ⟨fun h ↦ absurd h (Nat.not_lt_zero j), fun _ ↦ rfl⟩,
        by simp [trimExcessAux, le_antisymm hle hrem]⟩
  | succ k ih =>
      intro x rem hx hrem hle
      set d := min (x k) rem
      let x' : ℕ → ℝ := fun j ↦ if j = k then x k - d else x j
      have hxk : 0 ≤ x k := hx k (Nat.lt_succ_self k)
      have hd_nn : 0 ≤ d := le_min hxk hrem
      have hd_le_xk : d ≤ x k := min_le_left _ _
      have hd_le_rem : d ≤ rem := min_le_right _ _
      have hrem'_nn : 0 ≤ rem - d := sub_nonneg.mpr hd_le_rem
      have hx'_nn : ∀ j < k, 0 ≤ x' j := fun j hj ↦ by simp [x', hj.ne, hx j (by omega)]
      have hsum_range : ∑ j ∈ Finset.range k, x' j = ∑ j ∈ Finset.range k, x j :=
        Finset.sum_congr rfl fun j hj ↦ by simp [x', (Finset.mem_range.mp hj).ne]
      have hrem'_le : rem - d ≤ ∑ j ∈ Finset.range k, x' j := by
        rw [Finset.sum_range_succ] at hle
        rw [hsum_range]
        dsimp [d]
        rcases le_total (x k) rem with h | h
        · rw [min_eq_left h]; linarith
        · rw [min_eq_right h, sub_self]
          exact Finset.sum_nonneg fun j hj ↦ hx j (by have := Finset.mem_range.mp hj; omega)
      obtain ⟨hc_rec, hy_bd, hy_sum⟩ := ih x' (rem - d) hx'_nn hrem'_nn hrem'_le
      refine ⟨(isDetCost_op2 .min _ _ <| isDetCost_op2 .sub _ _ <|
        isDetCost_op2 .sub _ _ hc_rec).mono (by omega), ?_⟩
      dsimp only [trimExcessAux]
      rw [rd_op2, evB_min, rd_op2, evB_sub, rd_op2, evB_sub]
      change (∀ j, (j < k + 1 → 0 ≤ (trimExcessAux k x' (rem - d)).runDet j ∧
          (trimExcessAux k x' (rem - d)).runDet j ≤ x j) ∧
        (k + 1 ≤ j → (trimExcessAux k x' (rem - d)).runDet j = x j)) ∧
        ∑ j ∈ Finset.range (k + 1), (trimExcessAux k x' (rem - d)).runDet j =
          (∑ j ∈ Finset.range (k + 1), x j) - rem
      refine ⟨fun j ↦ ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · simpa [x', hlt.ne] using (hy_bd j).1 hlt
        · rw [(hy_bd j).2 le_rfl]
          simp only [x', ↓reduceIte]
          exact ⟨sub_nonneg.mpr hd_le_xk, sub_le_self _ hd_nn⟩
      · rw [(hy_bd j).2 (by omega)]
        have hjne : j ≠ k := by omega
        simp [x', hjne]
      · rw [Finset.sum_range_succ, Finset.sum_range_succ, hy_sum, (hy_bd k).2 le_rfl, hsum_range]
        simp only [x', ↓reduceIte]
        ring

private def normDistProg (M center : ℕ) (raw : Fin M → ℝ) : RealRAMProg (Fin M → ℝ) :=
  (finSumProg M fun j ↦ .pure (raw j)).bind fun s ↦ .op2 .lt s 1 fun isLt ↦
    if isLt = 1 then
      if h : center < M then
        .op2 .sub 1 s fun diff ↦ .op2 .add (raw ⟨center, h⟩) diff fun vc ↦
          .pure fun j ↦ if j.1 = center then vc else raw j
      else .pure raw
    else .op2 .sub s 1 fun rem ↦
      (trimExcessAux M (fun j ↦ if h : j < M then raw ⟨j, h⟩ else 0) rem).map fun y j ↦ y j.1

private lemma normDistProg_spec {M center : ℕ} (hc : center < M) (raw : Fin M → ℝ)
    (hnn : ∀ j, 0 ≤ raw j) :
    IsDetCost (4 * M + 4) (normDistProg M center raw) ∧
      IsProbDist (normDistProg M center raw).runDet ∧
      finTvDist (normDistProg M center raw).runDet raw ≤ |∑ j : Fin M, raw j - 1| := by
  obtain ⟨hc_sum, hr_sum⟩ := finSumProg_spec M (fun j : Fin M ↦ (RealRAMProg.pure (raw j))) 0
    fun _ ↦ isDetCost_pure _
  set s := ∑ j : Fin M, raw j
  let x : ℕ → ℝ := fun j ↦ if h : j < M then raw ⟨j, h⟩ else 0
  have hx_sum : ∑ j ∈ Finset.range M, x j = s := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [x, j.2]
  have hcost : IsDetCost (4 * M + 4) (normDistProg M center raw) := by
    have hr_sum' : (finSumProg M fun j ↦ .pure (raw j)).runDet = s := by
      simpa [s, RealRAMProg.runDet_pure] using hr_sum
    dsimp only [normDistProg]
    simp only [hc, ↓reduceDIte]
    have h_then : (if (finSumProg M fun j ↦ .pure (raw j)).runDet < 1 then (1 : ℝ) else 0) = 1 →
        IsDetCost (3 * M + 2) (.op2 .sub 1 (finSumProg M fun j ↦ .pure (raw j)).runDet fun diff ↦
          .op2 .add (raw ⟨center, hc⟩) diff fun vc ↦
            .pure fun j ↦ if j.1 = center then vc else raw j) := fun _ ↦
      isDetCost_mk trivial rfl (by simp only [ac_op2, RealRAMProg.arithCost_pure]; omega)
    have h_else : (if (finSumProg M fun j ↦ .pure (raw j)).runDet < 1 then (1 : ℝ) else 0) ≠ 1 →
        IsDetCost (3 * M + 2) (.op2 .sub (finSumProg M fun j ↦ .pure (raw j)).runDet 1 fun rem ↦
          (trimExcessAux M x rem).map fun y (j : Fin M) ↦ y j.1) := fun hnot ↦ by
      rw [hr_sum'] at hnot
      have hge1 : 1 ≤ s := by by_contra hlt; exact hnot (by simp [hlt])
      have hrec := (trimExcessAux_spec M x (s - 1) (fun j hj ↦ by simp [x, hj, hnn _])
        (sub_nonneg.mpr hge1) (by rw [hx_sum]; linarith)).1
      refine isDetCost_op2 .sub _ 1 ?_
      rw [evB_sub, hr_sum']
      exact (hrec.map _).mono (by omega)
    exact (hc_sum.bind (isDetCost_op2 .lt _ 1 <|
      isDetCost_ite (C := 3 * M + 2) _ h_then h_else)).mono (by omega)
  refine ⟨hcost, ?_⟩
  have hr_sum' : (finSumProg M fun j ↦ .pure (raw j)).runDet = s := by
    simpa [s, RealRAMProg.runDet_pure] using hr_sum
  have hrun_outer : (normDistProg M center raw).runDet =
      (if (if s < 1 then (1 : ℝ) else 0) = 1 then
        RealRAMProg.op2 .sub 1 s fun diff ↦ RealRAMProg.op2 .add (raw ⟨center, hc⟩) diff fun vc ↦
          RealRAMProg.pure fun j ↦ if j.1 = center then vc else raw j
      else
        RealRAMProg.op2 .sub s 1 fun rem ↦
          (trimExcessAux M x rem).map fun y j ↦ y j.1).runDet := by
    dsimp only [normDistProg]
    simp only [hc, ↓reduceDIte]
    rw [RealRAMProg.runDet_bind hc_sum.isDeterministic, hr_sum', rd_op2, evB_lt]
  by_cases hlt : s < 1
  · have hrun : (normDistProg M center raw).runDet =
        fun j : Fin M ↦ if j.1 = center then raw ⟨center, hc⟩ + (1 - s) else raw j := by
      rw [hrun_outer]
      simp only [hlt, ↓reduceIte, rd_op2, evB_sub, evB_add, RealRAMProg.runDet_pure]
    rw [hrun]
    have hpos_d : 0 ≤ 1 - s := sub_nonneg.mpr hlt.le
    have hsum_eq :
        ∑ j : Fin M, (if j.1 = center then raw ⟨center, hc⟩ + (1 - s) else raw j) = 1 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨center, hc⟩ : Fin M))]
      have her :
          ∑ j ∈ Finset.univ.erase ⟨center, hc⟩,
              (if j.1 = center then raw ⟨center, hc⟩ + (1 - s) else raw j) =
            ∑ j ∈ Finset.univ.erase ⟨center, hc⟩, raw j := Finset.sum_congr rfl fun j hj ↦ by
        simp [show j.1 ≠ center from fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), her, add_assoc, add_comm (1 - s), ← add_assoc,
        Finset.add_sum_erase Finset.univ raw (Finset.mem_univ (⟨center, hc⟩ : Fin M))]
      dsimp [s]
      ring
    refine ⟨isProbDist_iff.mpr ⟨fun j ↦ by
        split_ifs
        · exact add_nonneg (hnn _) hpos_d
        · exact hnn _, hsum_eq⟩, ?_⟩
    rw [ProbabilityTheory.finTvDist_apply]
    have hsum_abs :
        ∑ j : Fin M, |(if j.1 = center then raw ⟨center, hc⟩ + (1 - s) else raw j) - raw j| =
          1 - s := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨center, hc⟩ : Fin M)),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Finset.sum_eq_zero fun j hj ↦ by
          simp [show j.1 ≠ center from fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)], add_zero,
        add_sub_cancel_left, abs_of_nonneg hpos_d]
    rw [hsum_abs, abs_of_neg (sub_neg.mpr hlt)]
    linarith
  · have hge1 : 1 ≤ s := not_lt.mp hlt
    obtain ⟨hc_tr, hy_bd, hy_sum⟩ := trimExcessAux_spec M x (s - 1)
      (fun j hj ↦ by simp [x, hj, hnn _]) (sub_nonneg.mpr hge1) (by rw [hx_sum]; linarith)
    have hrun : (normDistProg M center raw).runDet =
        fun j : Fin M ↦ (trimExcessAux M x (s - 1)).runDet j.1 := by
      rw [hrun_outer]
      simp only [hlt, ↓reduceIte, zero_ne_one, rd_op2, evB_sub, runDet_map hc_tr.isDeterministic]
    rw [hrun]
    set y := (trimExcessAux M x (s - 1)).runDet
    refine ⟨isProbDist_iff.mpr ⟨fun j ↦ ((hy_bd j.1).1 j.2).1,
      by rw [Fin.sum_univ_eq_sum_range, hy_sum, hx_sum]; ring⟩, ?_⟩
    rw [ProbabilityTheory.finTvDist_apply]
    have hsum_abs : ∑ j : Fin M, |y j.1 - raw j| = s - 1 := by
      have hterm : ∀ j : Fin M, |y j.1 - raw j| = raw j - y j.1 := fun j ↦ by
        have hle : y j.1 ≤ raw j := ((hy_bd j.1).1 j.2).2.trans_eq (by simp [x])
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      simp_rw [hterm, Finset.sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun k ↦ y k) M,
        hy_sum, hx_sum]
      ring
    rw [hsum_abs, abs_of_nonneg (sub_nonneg.mpr hge1)]
    linarith

private def oneDimDiscretizeTailProg (μ σ2 γ δ ζhalf : ℝ) (m : ℕ) (cond : Bool) :
    RealRAMProg (Σ M : ℕ, (Fin M → ℝ) × (Fin M → ℝ)) :=
  let M := 2 * m + 1
  if cond then
    (finTabProg M fun k ↦ exactCellProg μ σ2 μ σ2 γ δ ζhalf m k.1).bind fun rawP ↦
      (finTabProg M fun k ↦ exactCellProg 0 1 μ σ2 γ δ ζhalf m k.1).bind fun rawQ ↦
        (normDistProg M m rawP).bind fun Ptilde ↦
          (normDistProg M m rawQ).map fun Qtilde ↦ ⟨M, Ptilde, Qtilde⟩
  else
    let e₀ : Fin M → ℝ := fun k ↦ if k.1 = m then 1 else 0
    .pure ⟨M, e₀, e₀⟩

/-- Deterministic `RealRAMProg` routine discretizing
`(gaussianReal μ σ2, gaussianReal 0 1)` onto `Fin (2 * m + 1)` within TV error
`min ε (1 / 2) * Δ / (50 * n)` in `O((n / ε) * log^3(n / (ε * Δ)))` arithmetic ops. -/
def oneDimDiscretizeProg (n : ℕ) (μ σ2 ε Δ : ℝ) :
    RealRAMProg (Σ M : ℕ, (Fin M → ℝ) × (Fin M → ℝ)) :=
  .op2 .min ε (1 / 2) fun ε' ↦ .op2 .mul 50 n fun d50n ↦ .op2 .mul ε' Δ fun eΔ ↦
    .op2 .div eΔ d50n fun γ ↦ .op2 .div ε' d50n fun δ ↦ .op2 .div 1 γ fun invγ ↦
      .op1 .log invγ fun lγ ↦ .op2 .add 1 δ fun opδ ↦ .op1 .log opδ fun lδ ↦
        .op2 .div lγ lδ fun ratioL ↦ .op1 .ceil ratioL fun mC ↦
          let m := 1 + (Int.ceil mC).toNat
          let M := 2 * m + 1
          .op2 .mul 10 M fun tenM ↦ .op2 .div γ tenM fun ζ ↦ .op2 .div ζ 2 fun ζhalf ↦
            .op2 .sub σ2 1 fun dσ ↦ .op1 .abs dσ fun adσ ↦ .op1 .abs μ fun aμ ↦
              .op2 .lt 0 adσ fun cσ ↦ .op2 .lt 0 aμ fun cμ ↦
                oneDimDiscretizeTailProg μ σ2 γ δ ζhalf m (cσ = 1 || cμ = 1)

private lemma oneDimDiscretizeProg_m_le {γ δ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ)
    (hδ₁ : δ ≤ 1 / 100) : gdNumSteps γ δ ≤ Nat.ceil ((2 / δ) * Real.log (1 / γ)) + 2 := by
  have hlog_lb : δ / 2 ≤ Real.log (1 + δ) := by
    have hlog := neg_le_neg (Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 + δ)))
    rw [Real.log_inv, neg_neg, show -((1 + δ)⁻¹ - 1) = δ / (1 + δ) by
      field_simp [(by linarith : 1 + δ ≠ 0)]; ring] at hlog
    exact (div_le_div_of_nonneg_left hδ₀.le (by linarith) (by linarith)).trans hlog
  have hdiv : Real.log (1 / γ) / Real.log (1 + δ) ≤ (2 / δ) * Real.log (1 / γ) := by
    rw [show (2 / δ) * Real.log (1 / γ) = Real.log (1 / γ) / (δ / 2) by ring]
    exact div_le_div_of_nonneg_left
      (Real.log_pos (one_lt_one_div hγ₀ hγ₁)).le (by positivity) hlog_lb
  rw [gdNumSteps_def]
  have hceil := Nat.ceil_mono hdiv
  omega

private lemma log_25_le_4 : Real.log 25 ≤ 4 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have he : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp : (Real.exp 1) ^ 4 = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
  exact ((by norm_num : (25 : ℝ) ≤ (27 / 10 : ℝ) ^ 4).trans
    (pow_le_pow_left₀ (by norm_num) he 4)).trans_eq hexp

private lemma ceil_log_inv_zeta_le {n : ℕ} (hn : 1 ≤ n) {ε Δ : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε ≤ 1 / 2) (hΔ₀ : 0 < Δ) (hΔ₁ : Δ ≤ 1 / 200) :
    let γ := ε * Δ / (50 * n)
    let δ := ε / (50 * n)
    let M := 2 * gdNumSteps γ δ + 1
    let ζ := (1 / (10 * M)) * γ
    (M : ℝ) ≤ (2 * (n : ℝ) / (ε * Δ)) ^ 4 * 2000 ∧
      Nat.ceil (Real.log (1 / (ζ / 4))) ≤ 6 * Nat.ceil (Real.log (2 * n / (ε * Δ))) + 15 := by
  intro γ δ M ζ
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hγ₀ : 0 < γ := by positivity
  have hγ₁ : γ < 1 := by
    have h50 : (1 : ℝ) ≤ 50 * n := by exact_mod_cast (by omega : 1 ≤ 50 * n)
    have heΔ : ε * Δ ≤ 1 / 400 := by nlinarith
    rw [div_lt_one (by positivity)]
    linarith
  have hδ₀ : 0 < δ := by positivity
  have hδ₁ : δ ≤ 1 / 100 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hm_le := oneDimDiscretizeProg_m_le hγ₀ hγ₁ hδ₀ hδ₁
  have hinvγ : 1 / γ = 50 * n / (ε * Δ) := by
    dsimp [γ]; field_simp [(by positivity : (n : ℝ) ≠ 0), hε₀.ne', hΔ₀.ne']
  have hlog_pos : 0 ≤ Real.log (1 / γ) := (Real.log_pos (one_lt_one_div hγ₀ hγ₁)).le
  have hM_le : (M : ℝ) ≤ 400 * (n : ℝ) / ε * Real.log (50 * n / (ε * Δ)) + 10 := by
    have h2δ : 2 / δ = 100 * (n : ℝ) / ε := by
      dsimp [δ]; field_simp [(by positivity : (n : ℝ) ≠ 0), hε₀.ne']; ring
    have hc_lt := Nat.ceil_lt_add_one (mul_nonneg (by positivity : 0 ≤ 2 / δ) hlog_pos)
    have hM_real : (M : ℝ) = 2 * (gdNumSteps γ δ : ℝ) + 1 := by push_cast [M]; rfl
    have hm_real : (gdNumSteps γ δ : ℝ) ≤ (Nat.ceil ((2 / δ) * Real.log (1 / γ)) : ℝ) + 2 := by
      exact_mod_cast hm_le
    rw [h2δ, hinvγ] at hc_lt hm_real
    have hpos_t : 0 ≤ (n : ℝ) / ε * Real.log (50 * n / (ε * Δ)) := by
      rw [← hinvγ]; exact mul_nonneg (by positivity) hlog_pos
    have hc_lt' : (Nat.ceil (100 * (n : ℝ) / ε * Real.log (50 * n / (ε * Δ))) : ℝ) <
        100 * ((n : ℝ) / ε * Real.log (50 * n / (ε * Δ))) + 1 := by
      simpa only [mul_div_assoc, mul_assoc] using hc_lt
    have hm_le' : (M : ℝ) ≤ 200 * ((n : ℝ) / ε * Real.log (50 * n / (ε * Δ))) + 7 := by linarith
    have h_eq : 400 * (n : ℝ) / ε * Real.log (50 * n / (ε * Δ)) =
        400 * ((n : ℝ) / ε * Real.log (50 * n / (ε * Δ))) := by ring
    linarith
  have hQ : 2 ≤ 2 * (n : ℝ) / (ε * Δ) := by
    have heΔ : ε * Δ ≤ 1 / 400 := by nlinarith
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hlog_50 : Real.log (50 * n / (ε * Δ)) ≤ Real.log (2 * n / (ε * Δ)) + 4 := by
    rw [show 50 * (n : ℝ) / (ε * Δ) = 25 * (2 * (n : ℝ) / (ε * Δ)) by ring,
      Real.log_mul (by norm_num) (by positivity)]
    linarith [log_25_le_4]
  have hM_bound : (M : ℝ) ≤ (2 * (n : ℝ) / (ε * Δ)) ^ 4 * 2000 := by
    set R := 2 * (n : ℝ) / (ε * Δ)
    have hR1 : 1 ≤ R := by linarith
    have hlogQ_le : Real.log R ≤ R :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have h_ne : (n : ℝ) / ε ≤ R := by
      dsimp [R]
      rw [div_le_div_iff₀ hε₀ (by positivity)]
      have hΔ2 : Δ ≤ 2 := by linarith
      have hne_pos : 0 ≤ (n : ℝ) * ε := by positivity
      calc (n : ℝ) * (ε * Δ) = ((n : ℝ) * ε) * Δ := by ring
        _ ≤ ((n : ℝ) * ε) * 2 := mul_le_mul_of_nonneg_left hΔ2 hne_pos
        _ = 2 * (n : ℝ) * ε := by ring
    have h400 : 400 * (n : ℝ) / ε ≤ 400 * R := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h_ne (by norm_num)
    have hlogR_nn : 0 ≤ Real.log R + 4 := by
      have : 0 ≤ Real.log R := Real.log_nonneg hR1
      linarith
    have h4 : 400 * (n : ℝ) / ε * (Real.log R + 4) + 10 ≤ 2000 * R ^ 2 := by
      have h1 : 400 * (n : ℝ) / ε * (Real.log R + 4) ≤ 400 * R * (R + 4) :=
        mul_le_mul h400 (by linarith) hlogR_nn (by positivity)
      nlinarith
    have hsq : R ^ 2 ≤ R ^ 4 := by
      have h1 : R ^ 2 ≤ R ^ 2 * R ^ 2 := le_mul_of_one_le_right (sq_nonneg R) (by nlinarith)
      linarith [show R ^ 2 * R ^ 2 = R ^ 4 by ring]
    have h400_nn : 0 ≤ 400 * (n : ℝ) / ε := by positivity
    have hM1 : (M : ℝ) ≤ 400 * (n : ℝ) / ε * (Real.log R + 4) + 10 := by
      exact hM_le.trans (by gcongr)
    nlinarith
  have hinv_z : 1 / (ζ / 4) ≤ (2 * (n : ℝ) / (ε * Δ)) ^ 6 * 2000000 := by
    have h1z : 1 / (ζ / 4) = (1000 * (2 * (n : ℝ) / (ε * Δ))) * (M : ℝ) := by
      dsimp [ζ, γ]
      field_simp [(by positivity : (n : ℝ) ≠ 0), hε₀.ne', hΔ₀.ne', (by positivity : (M : ℝ) ≠ 0)]
      ring
    rw [h1z]
    have hQ1 : 1 ≤ 2 * (n : ℝ) / (ε * Δ) := by linarith
    calc (1000 * (2 * (n : ℝ) / (ε * Δ))) * (M : ℝ)
        ≤ (1000 * (2 * (n : ℝ) / (ε * Δ))) * ((2 * (n : ℝ) / (ε * Δ)) ^ 4 * 2000) := by gcongr
      _ = 2000000 * (2 * (n : ℝ) / (ε * Δ)) ^ 5 := by ring
      _ ≤ (2 * (n : ℝ) / (ε * Δ)) ^ 6 * 2000000 := by
          nlinarith [pow_pos (by linarith : 0 < 2 * (n : ℝ) / (ε * Δ)) 5]
  have hlog_inv_z : Real.log (1 / (ζ / 4)) ≤ 6 * Real.log (2 * n / (ε * Δ)) + 15 := by
    have h1 := Real.log_le_log (by dsimp [ζ, γ]; positivity) hinv_z
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow] at h1
    have h2e6 : Real.log 2000000 ≤ 15 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hexp : (Real.exp 1) ^ 15 = Real.exp 15 := by rw [← Real.exp_nat_mul]; norm_num
      exact ((by norm_num : (2000000 : ℝ) ≤ (27 / 10 : ℝ) ^ 15).trans
        (pow_le_pow_left₀ (by norm_num) he 15)).trans_eq hexp
    push_cast at h1
    linarith
  refine ⟨hM_bound, (Nat.ceil_mono hlog_inv_z).trans (Nat.ceil_le.mpr ?_)⟩
  have hLc := Nat.le_ceil (Real.log (2 * n / (ε * Δ)))
  push_cast
  linarith

private lemma oneDimDiscretizeProg_m_lt_ceil {n : ℕ} (hn : 1 ≤ n) {ε Δ : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2) (hΔ₀ : 0 < Δ) (hΔ₁ : Δ ≤ 1 / 200) :
    let γ := ε * Δ / (50 * n)
    let δ := ε / (50 * n)
    2 * gdNumSteps γ δ + 1 ≤ 401 * Nat.ceil ((n : ℝ) / ε * Real.log (50 * n / (ε * Δ))) + 5 ∧
      2 * gdNumSteps γ δ + 1 ≤
        1210 * Nat.ceil ((n : ℝ) / ε) * (Nat.ceil (Real.log (2 * n / (ε * Δ))) + 1) := by
  intro γ δ
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hγ₀ : 0 < γ := by positivity
  have hγ₁ : γ < 1 := by
    have h50 : (1 : ℝ) ≤ 50 * n := by exact_mod_cast (by omega : 1 ≤ 50 * n)
    have heΔ : ε * Δ ≤ 1 / 400 := by nlinarith
    rw [div_lt_one (by positivity)]
    linarith
  have hδ₀ : 0 < δ := by positivity
  have hδ₁ : δ ≤ 1 / 100 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hm := oneDimDiscretizeProg_m_le hγ₀ hγ₁ hδ₀ hδ₁
  have h2δ : 2 / δ = 100 * ((n : ℝ) / ε) := by
    dsimp [δ]; field_simp [(by positivity : (n : ℝ) ≠ 0), hε₀.ne']; ring
  have hinvγ : 1 / γ = 50 * n / (ε * Δ) := by
    dsimp [γ]; field_simp [(by positivity : (n : ℝ) ≠ 0), hε₀.ne', hΔ₀.ne']
  have hmul : (2 / δ) * Real.log (1 / γ) = 100 * ((n : ℝ) / ε * Real.log (50 * n / (ε * Δ))) := by
    rw [h2δ, hinvγ]; ring
  have hc1 : Nat.ceil ((2 / δ) * Real.log (1 / γ)) ≤
      100 * Nat.ceil ((n : ℝ) / ε * Real.log (50 * n / (ε * Δ))) := by
    rw [hmul]
    exact Nat.ceil_le.mpr
      (by have := Nat.le_ceil ((n : ℝ) / ε * Real.log (50 * n / (ε * Δ))); push_cast; linarith)
  have hL_pos : 0 < Real.log (2 * n / (ε * Δ)) := by
    have heΔ : ε * Δ ≤ 1 / 400 := by nlinarith
    exact Real.log_pos (by rw [lt_div_iff₀ (by positivity)]; linarith)
  have hL_ceil : 1 ≤ Nat.ceil (Real.log (2 * n / (ε * Δ))) := Nat.ceil_pos.mpr hL_pos
  have hn_ceil : 1 ≤ Nat.ceil ((n : ℝ) / ε) := Nat.ceil_pos.mpr (by positivity)
  have hc2 : Nat.ceil ((n : ℝ) / ε * Real.log (50 * n / (ε * Δ))) ≤
      3 * Nat.ceil ((n : ℝ) / ε) * (Nat.ceil (Real.log (2 * n / (ε * Δ))) + 1) := by
    refine Nat.ceil_le.mpr ?_
    have hlog50 : Real.log (50 * n / (ε * Δ)) ≤ Real.log (2 * n / (ε * Δ)) + 4 := by
      rw [show 50 * (n : ℝ) / (ε * Δ) = 25 * (2 * (n : ℝ) / (ε * Δ)) by ring,
        Real.log_mul (by norm_num) (by positivity)]
      linarith [log_25_le_4]
    have hL1 : (1 : ℝ) ≤ Nat.ceil (Real.log (2 * n / (ε * Δ))) := by exact_mod_cast hL_ceil
    have hL3 :
        Real.log (50 * n / (ε * Δ)) ≤ 3 * ((Nat.ceil (Real.log (2 * n / (ε * Δ))) : ℝ) + 1) := by
      linarith [Nat.le_ceil (Real.log (2 * n / (ε * Δ)))]
    have hprod := mul_le_mul (Nat.le_ceil ((n : ℝ) / ε)) hL3
      (by rw [← hinvγ]; exact (Real.log_pos (one_lt_one_div hγ₀ hγ₁)).le) (by positivity)
    push_cast
    linarith
  have h1p : 1 ≤ Nat.ceil ((n : ℝ) / ε) *
      (Nat.ceil (Real.log (2 * n / (ε * Δ))) + 1) := by nlinarith
  exact ⟨by omega, by nlinarith⟩

private lemma probTVDist_fin_eq_finTvDist {M : ℕ} (p q : Fin M → ℝ)
    (hp : IsProbDist p) (hq : IsProbDist q) :
    probTVDist (hp.toPMF.toMeasure) (hq.toPMF.toMeasure) = ProbabilityTheory.finTvDist p q := by
  have h1 := ProbabilityTheory.finTvDist_toProbDist_eq_half_tvDist hp.toPMF hq.toPMF
  rw [probTVDist_def]
  have hp_eq : hp.toPMF.toProbDist = p := by ext k; exact hp.toReal_toPMF_apply k
  have hq_eq : hq.toPMF.toProbDist = q := by ext k; exact hq.toReal_toPMF_apply k
  rw [hp_eq, hq_eq] at h1
  exact h1.symm

private lemma finTvDist_normDist_sub_le {M : ℕ} {p pRaw pEx : Fin M → ℝ}
    (hp : IsProbDist p) (hpEx : IsProbDist pEx)
    (htv : ProbabilityTheory.finTvDist p pRaw ≤ |∑ j : Fin M, pRaw j - 1|)
    {η : ℝ} (hη : ∀ j : Fin M, |pRaw j - pEx j| ≤ η) :
    probTVDist hp.toPMF.toMeasure hpEx.toPMF.toMeasure ≤ (3 / 2 : ℝ) * (M : ℝ) * η := by
  rw [probTVDist_fin_eq_finTvDist p pEx hp hpEx]
  have hsum_raw : |∑ j : Fin M, pRaw j - 1| ≤ (M : ℝ) * η := by
    rw [← hpEx.sum_eq_one, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun j _ ↦ hη j).trans_eq <| by simp [nsmul_eq_mul]
  have hhalf : ProbabilityTheory.finTvDist pRaw pEx ≤ (1 / 2 : ℝ) * ((M : ℝ) * η) := by
    rw [ProbabilityTheory.finTvDist_apply]
    exact mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum fun j _ ↦ hη j).trans_eq (by simp [nsmul_eq_mul])) (by norm_num)
  have htri : ProbabilityTheory.finTvDist p pEx ≤
      ProbabilityTheory.finTvDist p pRaw + ProbabilityTheory.finTvDist pRaw pEx := by
    simp only [ProbabilityTheory.finTvDist_apply]
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ ↦ abs_sub_le (p j) (pRaw j) (pEx j)) (by norm_num)
  linarith [htv.trans hsum_raw]

private lemma sigma_probDist_cast {M : ℕ} {x : Σ M' : ℕ, (Fin M' → ℝ) × (Fin M' → ℝ)}
    {p q p0 q0 : Fin M → ℝ} (hx : x = ⟨M, p, q⟩) (hp : IsProbDist p) (hq : IsProbDist q)
    (hp0 : IsProbDist p0) (hq0 : IsProbDist q0) {b : ℝ}
    (herrP : probTVDist hp.toPMF.toMeasure hp0.toPMF.toMeasure ≤ b)
    (herrQ : probTVDist hq.toPMF.toMeasure hq0.toPMF.toMeasure ≤ b) :
    x.1 = M ∧ ∃ (hp' : IsProbDist x.2.1) (hq' : IsProbDist x.2.2),
      (∀ eM : x.1 = M, probTVDist hp'.toPMF.toMeasure
        (hp0.toPMF.toMeasure.map (Fin.cast eM.symm)) ≤ b) ∧
      (∀ eM : x.1 = M, probTVDist hq'.toPMF.toMeasure
        (hq0.toPMF.toMeasure.map (Fin.cast eM.symm)) ≤ b) := by
  subst hx; exact ⟨rfl, hp, hq,
    fun _ ↦ by simpa only [Fin.cast_refl, Measure.map_id] using herrP,
    fun _ ↦ by simpa only [Fin.cast_refl, Measure.map_id] using herrQ⟩

private lemma log2_add_one_le_of_le_pow_four {m M : ℕ} (hm : m + 1 ≤ M) {Q : ℝ} (hQ : 2 ≤ Q)
    (hM : (M : ℝ) ≤ Q ^ 4 * 2000) :
    Nat.log2 (m + 1) ≤ 16 * (Nat.ceil (Real.log Q) + 1) := by
  set k := Nat.log2 (m + 1)
  set L := Nat.ceil (Real.log Q) + 1
  have hL2 : 2 ≤ L := by
    have : 0 < Real.log Q := Real.log_pos (by linarith)
    exact Nat.succ_le_succ (Nat.ceil_pos.mpr this)
  have h2pow : (2 : ℝ) ^ k ≤ (M : ℝ) := by
    have hnat : 2 ^ k ≤ m + 1 := by
      dsimp only [k]; rw [Nat.log2_eq_log_two]; exact Nat.pow_log_le_self 2 (Nat.succ_ne_zero m)
    exact (by exact_mod_cast hnat : (2 : ℝ) ^ k ≤ (m + 1 : ℝ)).trans (by exact_mod_cast hm)
  have hlog_k : (k : ℝ) * Real.log 2 ≤ 4 * Real.log Q + 8 := by
    have h1 := Real.log_le_log (by positivity) (h2pow.trans hM)
    rw [Real.log_pow, Real.log_mul (by positivity) (by norm_num), Real.log_pow] at h1
    have h2000 : Real.log 2000 ≤ 8 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hexp : (Real.exp 1) ^ 8 = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
      exact ((by norm_num : (2000 : ℝ) ≤ (27 / 10 : ℝ) ^ 8).trans
        (pow_le_pow_left₀ (by norm_num) he 8)).trans_eq hexp
    push_cast at h1
    linarith
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have hsq : Real.exp (1 / 2) ^ 2 ≤ 2 ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2)]
  have hk_real : (k : ℝ) ≤ 16 * (L : ℝ) := by
    have hkl : (k : ℝ) * (1 / 2) ≤ (k : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2 (by positivity)
    have hL_c : Real.log Q ≤ (L : ℝ) :=
      (Nat.le_ceil (Real.log Q)).trans (by push_cast [L]; linarith)
    have hL2_r : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL2
    linarith
  exact_mod_cast hk_real

private lemma exactCoord_eq_center_of_zero_one {γ δ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hδ₀ : 0 < δ) :
    let m := gdNumSteps γ δ
    exactCoordP 0 1 γ δ = (fun k : Fin (2 * m + 1) ↦ if k.1 = m then 1 else 0) ∧
      exactCoordQ 0 1 γ δ = (fun k : Fin (2 * m + 1) ↦ if k.1 = m then 1 else 0) := by
  intro m
  have hcell : ∀ x : ℝ,
      gdCellIndex γ δ (gaussianPDFReal 0 1 x / gaussianPDFReal 0 1 x) = .eqOne := fun x ↦ by
    rw [div_self (gaussianPDFReal_pos 0 1 x one_ne_zero).ne']
    exact (mem_gdCellSet_iff_gdCellIndex_eq hγ₀ hγ₁ hδ₀ zero_le_one .eqOne).mp
      (by simp [gdCellSet_eqOne])
  have hsub : ∀ (P : Measure ℝ) [IsProbabilityMeasure P],
      (fun k : Fin (2 * m + 1) ↦ P.real {x | gdCellIndex γ δ (gaussianPDFReal 0 1 x /
        gaussianPDFReal 0 1 x) = (gdCellOrderEquiv m).symm k}) =
        fun k ↦ if k.1 = m then 1 else 0 := fun P _ ↦ by
    ext k
    simp_rw [hcell]
    by_cases hkm : k.1 = m
    · have hkeq : (gdCellOrderEquiv m).symm k = .eqOne := by
        apply (gdCellOrderEquiv m).injective
        ext
        simp [gdCellOrderEquiv_eqOne, hkm]
      simp [hkeq, hkm, probReal_univ]
    · have hkne : GdCell.eqOne ≠ (gdCellOrderEquiv m).symm k := fun h ↦ hkm <| by
        have hk' := congrArg (gdCellOrderEquiv m) h
        rw [Equiv.apply_symm_apply, gdCellOrderEquiv_eqOne] at hk'
        exact (congrArg Fin.val hk').symm
      simp [hkne, hkm, measureReal_empty]
  exact ⟨hsub (gaussianReal 0 1), hsub (gaussianReal 0 1)⟩

/-- Complete Real-RAM specification of `oneDimDiscretizeProg`. -/
theorem oneDimDiscretizeProg_spec {n : ℕ} (hn : 1 ≤ n) (μ : ℝ) {σ2 ε Δ : ℝ} (hσ2 : 0 < σ2)
    (hε₀ : 0 < ε) (hΔ₀ : 0 < Δ) (hΔ₁ : Δ ≤ 1 / 200) :
    let ε' := min ε (1 / 2)
    let γ := ε' * Δ / (50 * n)
    let δ := ε' / (50 * n)
    let m := gdNumSteps γ δ
    let p := oneDimDiscretizeProg n μ σ2 ε Δ
    ∃ (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hδ₀ : 0 < δ),
      p.IsDeterministic ∧
      p.diagSizes = [] ∧
      p.runDet.1 = 2 * m + 1 ∧
      p.runDet.1 ≤ 401 * Nat.ceil ((n : ℝ) / ε' * Real.log (50 * n / (ε' * Δ))) + 5 ∧
      p.runDet.1 ≤ 1210 * Nat.ceil ((n : ℝ) / ε') *
        (Nat.ceil (Real.log (2 * n / (ε' * Δ))) + 1) ∧
      p.arithCost ≤ 20000000000 * Nat.ceil ((n : ℝ) / ε') *
        (Nat.ceil (Real.log (2 * n / (ε' * Δ))) + 1) ^ 3 ∧
      ∃ (hp : IsProbDist p.runDet.2.1) (hq : IsProbDist p.runDet.2.2),
        (∀ eM : p.runDet.1 = 2 * m + 1, probTVDist (hp.toPMF.toMeasure)
            ((isProbDist_exactCoordP μ ⟨σ2, hσ2.le⟩ hγ₀ hγ₁ hδ₀).toPMF.toMeasure.map
              (Fin.cast eM.symm)) ≤
          ε' * Δ / (50 * n)) ∧
        (∀ eM : p.runDet.1 = 2 * m + 1, probTVDist (hq.toPMF.toMeasure)
            ((isProbDist_exactCoordQ μ ⟨σ2, hσ2.le⟩ hγ₀ hγ₁ hδ₀).toPMF.toMeasure.map
              (Fin.cast eM.symm)) ≤
          ε' * Δ / (50 * n)) := by
  intro ε' γ δ m p
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hε'₀ : 0 < ε' := lt_min hε₀ (by norm_num)
  have hε'₁ : ε' ≤ 1 / 2 := min_le_right _ _
  have hγ₀ : 0 < γ := by positivity
  have hγ₁ : γ < 1 := by
    have h50 : (1 : ℝ) ≤ 50 * n := by exact_mod_cast (by omega : 1 ≤ 50 * n)
    have heΔ : ε' * Δ ≤ 1 / 400 := by nlinarith
    rw [div_lt_one (by positivity)]
    linarith
  have hδ₀ : 0 < δ := by positivity
  let v : ℝ≥0 := ⟨σ2, hσ2.le⟩
  have hv : 0 < v := NNReal.coe_pos.mpr hσ2
  have hM_eq : 1 + (Int.ceil ((Int.ceil (Real.log (1 / γ) / Real.log (1 + δ)) : ℤ) : ℝ)).toNat =
      m := by
    dsimp only [m]
    rw [Int.ceil_intCast, int_ceil_toNat_eq_nat_ceil, gdNumSteps_def]
  set M := 2 * m + 1
  set ζ := γ / (10 * M)
  set ζhalf := ζ / 2
  have hζ_eq : (1 / (10 * (M : ℝ))) * γ = ζ := by dsimp [ζ]; ring
  have hζ0 : 0 < ζ := by dsimp [ζ]; positivity
  have hζh0 : 0 < ζhalf := by dsimp [ζhalf]; positivity
  obtain ⟨hM_c1, hM_c2⟩ := oneDimDiscretizeProg_m_lt_ceil hn hε'₀ hε'₁ hΔ₀ hΔ₁
  obtain ⟨hM_pow4, hceil_z⟩ := ceil_log_inv_zeta_le hn hε'₀ hε'₁ hΔ₀ hΔ₁
  set L := Nat.ceil (Real.log (2 * n / (ε' * Δ))) + 1
  have hL_ge2 : 2 ≤ L := by
    have heΔ : ε' * Δ ≤ 1 / 400 := by nlinarith
    have hlogQ : 0 < Real.log (2 * n / (ε' * Δ)) :=
      Real.log_pos (by rw [lt_div_iff₀ (by positivity)]; linarith)
    exact Nat.succ_le_succ (Nat.ceil_pos.mpr hlogQ)
  have hn_ge : 1 ≤ Nat.ceil ((n : ℝ) / ε') := Nat.ceil_pos.mpr (by positivity)
  have hlog2M : Nat.log2 (m + 1) ≤ 16 * L := by
    have hQ : 2 ≤ 2 * (n : ℝ) / (ε' * Δ) := by
      have heΔ : ε' * Δ ≤ 1 / 400 := by nlinarith
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hm_M : m + 1 ≤ M := by
      change m + 1 ≤ 2 * m + 1
      exact Nat.add_le_add_right ((Nat.le_add_left m m).trans_eq (Nat.two_mul m).symm) 1
    exact log2_add_one_le_of_le_pow_four hm_M hQ hM_pow4
  have h_branch_pre : ∀ (hne : μ ≠ 0 ∨ σ2 ≠ 1),
      let tail := oneDimDiscretizeTailProg μ σ2 γ δ ζhalf m true
      IsDetCost (20000000000 * Nat.ceil ((n : ℝ) / ε') * L ^ 3 - 20) tail ∧
      tail.runDet.1 = M ∧
      ∃ (hp : IsProbDist tail.runDet.2.1) (hq : IsProbDist tail.runDet.2.2),
        (∀ eM : tail.runDet.1 = M, probTVDist (hp.toPMF.toMeasure)
            ((isProbDist_exactCoordP μ v hγ₀ hγ₁ hδ₀).toPMF.toMeasure.map
              (Fin.cast eM.symm)) ≤
          ε' * Δ / (50 * n)) ∧
        (∀ eM : tail.runDet.1 = M, probTVDist (hq.toPMF.toMeasure)
            ((isProbDist_exactCoordQ μ v hγ₀ hγ₁ hδ₀).toPMF.toMeasure.map
              (Fin.cast eM.symm)) ≤
          ε' * Δ / (50 * n)) := by
    intro hne
    dsimp only [oneDimDiscretizeTailProg]
    simp only [↓reduceIte]
    have hne' : μ ≠ 0 ∨ (v : ℝ) ≠ 1 := hne
    have hP_cell := fun k : Fin M ↦ exactCellProg_spec μ hv μ hv hne' hγ₀ hγ₁ hδ₀ hζh0 k
    have hQ_cell := fun k : Fin M ↦ exactCellProg_spec 0 one_pos μ hv hne' hγ₀ hγ₁ hδ₀ hζh0 k
    set Cz := 32040 * (Nat.ceil (Real.log (1 / (ζhalf / 2))) + 1) ^ 2 + 4 * Nat.log2 (m + 1) + 54
    let rawPProg := finTabProg M fun k ↦ exactCellProg μ σ2 μ σ2 γ δ ζhalf m k.1
    let rawQProg := finTabProg M fun k ↦ exactCellProg 0 1 μ σ2 γ δ ζhalf m k.1
    obtain ⟨hc_rP, hr_rP⟩ := finTabProg_spec M
      (fun k ↦ exactCellProg μ σ2 μ σ2 γ δ ζhalf m k.1) Cz fun k ↦ (hP_cell k).1
    obtain ⟨hc_rQ, hr_rQ⟩ := finTabProg_spec M
      (fun k ↦ exactCellProg 0 1 μ σ2 γ δ ζhalf m k.1) Cz fun k ↦ (hQ_cell k).1
    set rawP := rawPProg.runDet
    set rawQ := rawQProg.runDet
    obtain ⟨hc_nP, hp_P, htv_P⟩ := normDistProg_spec (by omega : m < M) rawP fun k ↦
      (congrFun hr_rP k ▸ (hP_cell k).2.1)
    obtain ⟨hc_nQ, hq_Q, htv_Q⟩ := normDistProg_spec (by omega : m < M) rawQ fun k ↦
      (congrFun hr_rQ k ▸ (hQ_cell k).2.1)
    have hCz_bd : Cz ≤ 4000000 * L ^ 2 := by
      have hζh_div : 1 / (ζhalf / 2) =
          1 / (1 / (10 * ((2 * m + 1 : ℕ) : ℝ)) * (ε' * Δ / (50 * (n : ℝ))) / 4) := by
        dsimp [ζhalf, ζ, γ, M]; ring
      have hceil_z' : Nat.ceil (Real.log (1 / (ζhalf / 2))) ≤ 6 * (L - 1) + 15 :=
        hζh_div ▸ hceil_z
      set k := Nat.ceil (Real.log (1 / (ζhalf / 2)))
      have hsq : (k + 1) ^ 2 ≤ 121 * L ^ 2 :=
        (Nat.pow_le_pow_left (by omega : k + 1 ≤ 11 * L) 2).trans_eq (by ring)
      have hL_le_sq : L ≤ L ^ 2 :=
        ((mul_one L).symm.trans_le (Nat.mul_le_mul_left L (by omega : 1 ≤ L))).trans_eq (sq L).symm
      have h4log_le : 4 * Nat.log2 (m + 1) ≤ 64 * L ^ 2 :=
        (Nat.mul_le_mul_left 4 hlog2M).trans ((by ring : 4 * (16 * L) = 64 * L).trans_le
          (Nat.mul_le_mul_left 64 hL_le_sq))
      have h1_le_sq : 1 ≤ L ^ 2 := by nlinarith
      calc Cz = 32040 * (k + 1) ^ 2 + 4 * Nat.log2 (m + 1) + 54 := rfl
        _ ≤ 32040 * (121 * L ^ 2) + 64 * L ^ 2 + 54 * L ^ 2 :=
          Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hsq) h4log_le)
            (Nat.mul_le_mul_left 54 h1_le_sq)
        _ ≤ 4000000 * L ^ 2 := by omega
    have hcost_tot : M * Cz + (M * Cz + ((4 * M + 4) + (4 * M + 4))) ≤
        20000000000 * Nat.ceil ((n : ℝ) / ε') * L ^ 3 - 20 := by
      have hMCz : M * Cz ≤ 4840000000 * Nat.ceil ((n : ℝ) / ε') * L ^ 3 :=
        (Nat.mul_le_mul hM_c2 hCz_bd).trans_eq (by ring)
      set A := Nat.ceil ((n : ℝ) / ε') * L ^ 3
      have hA_ge : 1 ≤ A := Nat.mul_pos hn_ge (pow_pos (by omega : 0 < L) 3)
      have hL_le_L3 : L ≤ L ^ 3 :=
        ((mul_one L).symm.trans_le (Nat.mul_le_mul_left L (by nlinarith : 1 ≤ L ^ 2))).trans_eq
          (by ring)
      have hM_L3 : M ≤ 1210 * A := hM_c2.trans ((by ring :
        1210 * Nat.ceil ((n : ℝ) / ε') * L = 1210 * (Nat.ceil ((n : ℝ) / ε') * L)).symm ▸
        Nat.mul_le_mul_left 1210 (Nat.mul_le_mul_left _ hL_le_L3))
      have hMCz' : M * Cz ≤ 4840000000 * A := hMCz.trans_eq (by dsimp [A]; ring)
      calc M * Cz + (M * Cz + ((4 * M + 4) + (4 * M + 4)))
          ≤ 4840000000 * A + (4840000000 * A + ((4 * (1210 * A) + 4) + (4 * (1210 * A) + 4))) := by
            gcongr
        _ = 9680009680 * A + 8 := by ring
        _ ≤ 20000000000 * A - 20 := by omega
        _ = 20000000000 * Nat.ceil ((n : ℝ) / ε') * L ^ 3 - 20 := by dsimp [A]; rw [mul_assoc]
    let Out := Σ M' : ℕ, (Fin M' → ℝ) × (Fin M' → ℝ)
    let tail : RealRAMProg Out :=
      rawPProg.bind fun rP ↦ rawQProg.bind fun rQ ↦ (normDistProg M m rP).bind fun Ptilde ↦
        (normDistProg M m rQ).map fun Qtilde ↦ ⟨M, Ptilde, Qtilde⟩
    have hc_tail : IsDetCost (20000000000 * Nat.ceil ((n : ℝ) / ε') * L ^ 3 - 20) tail := by
      let fQ : (Fin M → ℝ) → RealRAMProg Out := fun rQ ↦
        (normDistProg M m rawP).bind fun Ptilde ↦
          (normDistProg M m rQ).map fun Qtilde ↦ ⟨M, Ptilde, Qtilde⟩
      let fP : (Fin M → ℝ) → RealRAMProg Out := fun rP ↦
        rawQProg.bind fun rQ ↦ (normDistProg M m rP).bind fun Ptilde ↦
          (normDistProg M m rQ).map fun Qtilde ↦ ⟨M, Ptilde, Qtilde⟩
      have hc_nq : IsDetCost (4 * M + 4) ((normDistProg M m rawQ).map
          fun Qtilde ↦ (⟨M, (normDistProg M m rawP).runDet, Qtilde⟩ : Out)) := hc_nQ.map _
      have hc_npq := hc_nP.bind (C₁ := 4 * M + 4) (C₂ := 4 * M + 4)
        (f := fun Ptilde ↦ (normDistProg M m rawQ).map fun Qtilde ↦ (⟨M, Ptilde, Qtilde⟩ : Out))
        hc_nq
      have hc_rq := hc_rQ.bind (C₁ := M * Cz) (C₂ := (4 * M + 4) + (4 * M + 4)) (f := fQ) hc_npq
      exact (hc_rP.bind (C₁ := M * Cz) (C₂ := M * Cz + ((4 * M + 4) + (4 * M + 4)))
        (f := fP) hc_rq).mono hcost_tot
    have htail_run : tail.runDet =
        ⟨M, (normDistProg M m rawP).runDet, (normDistProg M m rawQ).runDet⟩ := by
      dsimp only [tail]; rw [RealRAMProg.runDet_bind hc_rP.isDeterministic,
        RealRAMProg.runDet_bind hc_rQ.isDeterministic,
        RealRAMProg.runDet_bind hc_nP.isDeterministic, runDet_map hc_nQ.isDeterministic]
    have htv_bd : (3 / 2 : ℝ) * (M : ℝ) * ζhalf ≤ ε' * Δ / (50 * n) := by
      have hM_ne : (M : ℝ) ≠ 0 := by positivity
      have hlin : (3 / 2 : ℝ) * (M : ℝ) * (γ / (10 * (M : ℝ)) / 2) = (3 / 40 : ℝ) * γ := by
        field_simp [hM_ne]; ring
      change (3 / 2 : ℝ) * (M : ℝ) * (γ / (10 * (M : ℝ)) / 2) ≤ _; linarith [hγ₀]
    have hP_err := (finTvDist_normDist_sub_le hp_P (isProbDist_exactCoordP μ v hγ₀ hγ₁ hδ₀)
      htv_P fun k ↦ (congrFun hr_rP k ▸ (hP_cell k).2.2)).trans htv_bd
    have hQ_err := (finTvDist_normDist_sub_le hq_Q (isProbDist_exactCoordQ μ v hγ₀ hγ₁ hδ₀)
      htv_Q fun k ↦ (congrFun hr_rQ k ▸ (hQ_cell k).2.2)).trans htv_bd
    change IsDetCost (20000000000 * Nat.ceil ((n : ℝ) / ε') * L ^ 3 - 20) tail ∧ _
    exact ⟨hc_tail, sigma_probDist_cast htail_run hp_P hq_Q
      (isProbDist_exactCoordP μ v hγ₀ hγ₁ hδ₀) (isProbDist_exactCoordQ μ v hγ₀ hγ₁ hδ₀)
      hP_err hQ_err⟩
  have h_branch_else : μ = 0 → σ2 = 1 →
      let tail := oneDimDiscretizeTailProg μ σ2 γ δ ζhalf m false
      IsDetCost (20000000000 * Nat.ceil ((n : ℝ) / ε') * L ^ 3 - 20) tail ∧
      tail.runDet.1 = M ∧
      ∃ (hp : IsProbDist tail.runDet.2.1) (hq : IsProbDist tail.runDet.2.2),
        (∀ eM : tail.runDet.1 = M, probTVDist (hp.toPMF.toMeasure)
            ((isProbDist_exactCoordP μ v hγ₀ hγ₁ hδ₀).toPMF.toMeasure.map
              (Fin.cast eM.symm)) ≤
          ε' * Δ / (50 * n)) ∧
        (∀ eM : tail.runDet.1 = M, probTVDist (hq.toPMF.toMeasure)
            ((isProbDist_exactCoordQ μ v hγ₀ hγ₁ hδ₀).toPMF.toMeasure.map
              (Fin.cast eM.symm)) ≤
          ε' * Δ / (50 * n)) := by
    intro hμ0 hσ1; let e₀ : Fin M → ℝ := fun k ↦ if k.1 = m then 1 else 0
    have he₀ : IsProbDist e₀ :=
      isProbDist_iff.mpr ⟨fun k ↦ by dsimp [e₀]; split_ifs <;> norm_num, by
      have hm_lt : m < M := by dsimp [M]; omega
      rw [← Finset.add_sum_erase Finset.univ e₀ (Finset.mem_univ (⟨m, hm_lt⟩ : Fin M)),
        Finset.sum_eq_zero fun k hk ↦ by
          dsimp [e₀]; rw [ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h)
            (Finset.mem_erase.mp hk).1], add_zero]; simp [e₀]⟩
    have hv1 : v = 1 := Subtype.ext hσ1
    obtain ⟨hExP, hExQ⟩ := exactCoord_eq_center_of_zero_one hγ₀ hγ₁ hδ₀
    have hP_eq : he₀.toPMF = (isProbDist_exactCoordP μ v hγ₀ hγ₁ hδ₀).toPMF := PMF.ext fun k ↦ by
      rw [IsProbDist.toPMF_apply, IsProbDist.toPMF_apply, hμ0, hv1, hExP]
    have hQ_eq : he₀.toPMF = (isProbDist_exactCoordQ μ v hγ₀ hγ₁ hδ₀).toPMF := PMF.ext fun k ↦ by
      rw [IsProbDist.toPMF_apply, IsProbDist.toPMF_apply, hμ0, hv1, hExQ]
    have htail_eq : oneDimDiscretizeTailProg μ σ2 γ δ ζhalf m false = .pure ⟨M, e₀, e₀⟩ := rfl
    rw [htail_eq]
    refine ⟨(isDetCost_pure _).mono (Nat.zero_le _), sigma_probDist_cast rfl he₀ he₀
      (isProbDist_exactCoordP μ v hγ₀ hγ₁ hδ₀) (isProbDist_exactCoordQ μ v hγ₀ hγ₁ hδ₀)
      (by rw [← hP_eq, probTVDist_self]; positivity)
      (by rw [← hQ_eq, probTVDist_self]; positivity)⟩
  have hp_spec : IsDetCost (20000000000 * Nat.ceil ((n : ℝ) / ε') * L ^ 3) p ∧
      p.runDet.1 = M ∧
      ∃ (hp : IsProbDist p.runDet.2.1) (hq : IsProbDist p.runDet.2.2),
        (∀ eM : p.runDet.1 = M, probTVDist (hp.toPMF.toMeasure)
            ((isProbDist_exactCoordP μ v hγ₀ hγ₁ hδ₀).toPMF.toMeasure.map
              (Fin.cast eM.symm)) ≤
          ε' * Δ / (50 * n)) ∧
        (∀ eM : p.runDet.1 = M, probTVDist (hq.toPMF.toMeasure)
            ((isProbDist_exactCoordQ μ v hγ₀ hγ₁ hδ₀).toPMF.toMeasure.map
              (Fin.cast eM.symm)) ≤
          ε' * Δ / (50 * n)) := by
    have hNL3_20 : 20 ≤ 20000000000 * Nat.ceil ((n : ℝ) / ε') * L ^ 3 := by
      have : 1 ≤ L ^ 3 := by nlinarith [pow_succ L 2]
      nlinarith
    have hγ_eq : ε' * Δ / (50 * (n : ℝ)) = γ := rfl
    have hδ_eq : ε' / (50 * (n : ℝ)) = δ := rfl
    have hζh_eq : γ / (10 * ((2 * m + 1 : ℕ) : ℝ)) / 2 = ζhalf := rfl
    set cond := (evalBinaryOp .lt 0 |σ2 - 1| = 1 || evalBinaryOp .lt 0 |μ| = 1)
    have hc_all : IsDetCost (20000000000 * Nat.ceil ((n : ℝ) / ε') * L ^ 3) p := by
      have hbr_c : IsDetCost (20000000000 * Nat.ceil ((n : ℝ) / ε') * L ^ 3 - 20)
          (oneDimDiscretizeTailProg μ σ2 γ δ ζhalf m cond) := by
        by_cases hne : μ ≠ 0 ∨ σ2 ≠ 1
        · have hct : cond = true := by
            dsimp [cond]
            rw [Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff, evB_lt, evB_lt]
            rcases hne with hμ | hσ
            · right; simp [abs_pos.mpr hμ]
            · left; simp [abs_pos.mpr (sub_ne_zero.mpr hσ)]
          rw [hct]; exact (h_branch_pre hne).1
        · push Not at hne
          have hcf : cond = false := by
            dsimp [cond]; rw [Bool.or_eq_false_iff, decide_eq_false_iff_not,
              decide_eq_false_iff_not, evB_lt, evB_lt, hne.1, hne.2, sub_self, abs_zero]
            simp
          rw [hcf]; exact (h_branch_else hne.1 hne.2).1
      dsimp only [p, oneDimDiscretizeProg]
      have h19 : IsDetCost (20000000000 * Nat.ceil ((n : ℝ) / ε') * L ^ 3 - 20 + 19)
          (.op2 .min ε (1 / 2) fun ε'_v ↦ .op2 .mul 50 n fun d50n ↦
            .op2 .mul ε'_v Δ fun eΔ ↦ .op2 .div eΔ d50n fun γ_v ↦ .op2 .div ε'_v d50n fun δ_v ↦
              .op2 .div 1 γ_v fun invγ ↦ .op1 .log invγ fun lγ ↦ .op2 .add 1 δ_v fun opδ ↦
                .op1 .log opδ fun lδ ↦ .op2 .div lγ lδ fun ratioL ↦ .op1 .ceil ratioL fun mC ↦
                  let m_v := 1 + (Int.ceil mC).toNat
                  .op2 .mul 10 (2 * m_v + 1 : ℕ) fun tenM ↦ .op2 .div γ_v tenM fun ζ_v ↦
                    .op2 .div ζ_v 2 fun ζh_v ↦ .op2 .sub σ2 1 fun dσ ↦
                      .op1 .abs dσ fun adσ ↦ .op1 .abs μ fun aμ ↦
                        .op2 .lt 0 adσ fun cσ ↦ .op2 .lt 0 aμ fun cμ ↦
                          oneDimDiscretizeTailProg μ σ2 γ_v δ_v ζh_v m_v
                            (cσ = 1 || cμ = 1)) := by
        refine isDetCost_op2 .min _ _ <| isDetCost_op2 .mul _ _ <| isDetCost_op2 .mul _ _ <|
          isDetCost_op2 .div _ _ <| isDetCost_op2 .div _ _ <| isDetCost_op2 .div _ _ <|
          isDetCost_op1 .log _ <| isDetCost_op2 .add _ _ <| isDetCost_op1 .log _ <|
          isDetCost_op2 .div _ _ <| isDetCost_op1 .ceil _ <| isDetCost_op2 .mul _ _ <|
          isDetCost_op2 .div _ _ <| isDetCost_op2 .div _ _ <| isDetCost_op2 .sub _ _ <|
          isDetCost_op1 .abs _ <| isDetCost_op1 .abs _ <| isDetCost_op2 .lt _ _ <|
          isDetCost_op2 .lt _ _ ?_
        simp only [evB_min, show min ε (1 / 2) = ε' from rfl, evB_mul, evB_div, hγ_eq,
          hδ_eq, evU_log, evB_add, evU_ceil, hM_eq, hζh_eq, evB_sub, evU_abs]
        exact hbr_c
      exact h19.mono (by omega)
    have hrun_all : p.runDet = (oneDimDiscretizeTailProg μ σ2 γ δ ζhalf m cond).runDet := by
      dsimp only [p, oneDimDiscretizeProg]
      rw [rd_op2, evB_min, show min ε (1 / 2) = ε' from rfl,
        rd_op2, evB_mul, rd_op2, evB_mul, rd_op2, evB_div, hγ_eq,
        rd_op2, evB_div, hδ_eq,
        rd_op2, evB_div, rd_op1, evU_log, rd_op2, evB_add, rd_op1, evU_log,
        rd_op2, evB_div, rd_op1, evU_ceil, hM_eq,
        rd_op2, evB_mul, rd_op2, evB_div, rd_op2, evB_div, hζh_eq,
        rd_op2, evB_sub, rd_op1, evU_abs, rd_op1, evU_abs,
        rd_op2, rd_op2]
    rw [hrun_all]
    refine ⟨hc_all, ?_⟩
    by_cases hne : μ ≠ 0 ∨ σ2 ≠ 1
    · have hct : cond = true := by
        dsimp [cond]; rw [Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff, evB_lt, evB_lt]
        rcases hne with hμ | hσ
        · right; simp [abs_pos.mpr hμ]
        · left; simp [abs_pos.mpr (sub_ne_zero.mpr hσ)]
      rw [hct]; exact (h_branch_pre hne).2
    · push Not at hne
      have hcf : cond = false := by
        dsimp [cond]; rw [Bool.or_eq_false_iff, decide_eq_false_iff_not,
          decide_eq_false_iff_not, evB_lt, evB_lt, hne.1, hne.2, sub_self, abs_zero]
        simp
      rw [hcf]; exact (h_branch_else hne.1 hne.2).2
  exact ⟨hγ₀, hγ₁, hδ₀, hp_spec.1.isDeterministic, hp_spec.1.diagSizes_eq, hp_spec.2.1,
    hp_spec.2.1.symm ▸ hM_c1, hp_spec.2.1.symm ▸ hM_c2, hp_spec.1.arithCost_le, hp_spec.2.2⟩

end OneDimAlgorithm

end Papers.arxiv_2503_11099
