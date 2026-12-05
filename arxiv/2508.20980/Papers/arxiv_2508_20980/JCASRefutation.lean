module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyao Li, Mingzhe Chen, Shuangyang Li,
   Giuseppe Caire, "On Secrecy Capacity of Binary Beampointing Channels with Block Memory and
   Feedback", arXiv:2508.20980 (v1), https://arxiv.org/abs/2508.20980. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20980.Defs

import PaperLib.InformationTheory.Coding.CoveringRate
import PaperLib.InformationTheory.Entropy.Conditional
import PaperLib.InformationTheory.Entropy.Shannon
import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# JCAS Algorithm 1 Formalization and Refutations

Formal counterexamples and exact evaluations analyzing Algorithm 1 (`alg:JSAC-peak`) in
`main.tex` (`arXiv:2508.20980v1`) under all standing hypotheses:
`alg1Prose` and `alg1Literal` give strict main-channel suboptimality at `(16, 4, 4)` and
strictly larger eavesdropper leakage than `claimedEveTerm` at `(8, 3, 4)`.
-/

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2508_20980

public section

/-! ### Part B: Algorithm 1 (`alg:JSAC-peak`) and Refutations at `(16, 4, 4)` and `(8, 3, 4)` -/

private def subsetToBBP {K : ℕ} (A : Finset (Fin K)) : BBPInput K := fun m ↦ decide (m ∈ A)

private def supportOfBBP {K : ℕ} (x : BBPInput K) : Finset (Fin K) :=
  Finset.univ.filter fun m ↦ x m = true

private lemma bbpCostNat_subsetToBBP {K : ℕ} (A : Finset (Fin K)) :
    bbpCostNat (subsetToBBP A) = A.card := by
  rw [bbpCostNat_def, show Finset.univ.filter (fun m : Fin K ↦ subsetToBBP A m = true) = A by
    ext m; simp [subsetToBBP]]

private def countSubset1 : ℕ → ℕ → Bool → Bool → ℕ
  | m, r, true, true => if 1 ≤ r then (m - 1).choose (r - 1) else 0
  | m, r, true, false => (m - 1).choose r
  | _, _, false, true => 0
  | m, r, false, false => m.choose r

private def countSubset (m r : ℕ) (eqSE inCL inCE yL yE : Bool) : ℕ :=
  if eqSE then if yL = yE then countSubset1 m r inCL yL else 0
  else if inCL then
    if yL then if 1 ≤ r then countSubset1 (m - 1) (r - 1) inCE yE else 0
    else countSubset1 (m - 1) r inCE yE
  else if yL then 0 else countSubset1 m r inCE yE

private lemma countSubset1_add (m r : ℕ) (inC : Bool) (hm : inC = true → 1 ≤ m) :
    countSubset1 m r inC false + countSubset1 m r inC true = m.choose r := by
  cases inC
  · simp [countSubset1]
  · have hm1 : 1 ≤ m := hm rfl
    rcases r with _ | r
    · simp [countSubset1]
    · simp only [countSubset1, Nat.add_one_sub_one, Nat.le_add_left, ite_true]
      rw [add_comm, show m = m - 1 + 1 by omega]; exact (Nat.choose_succ_succ (m - 1) r).symm

private lemma countSubset_sum_yE (m r : ℕ) (eqSE inCL inCE yL : Bool)
    (h1 : inCL = true → 1 ≤ m) (h2 : inCE = true → 1 ≤ m) (heq : eqSE = true → inCL = inCE)
    (hd : eqSE = false → inCL = true → inCE = true → 2 ≤ m) :
    countSubset m r eqSE inCL inCE yL false + countSubset m r eqSE inCL inCE yL true =
      countSubset1 m r inCL yL := by
  cases eqSE
  · cases inCL
    · cases yL
      · simp only [countSubset, Bool.false_eq_true, ite_false]
        rw [countSubset1_add m r inCE h2]; rfl
      · simp [countSubset, countSubset1]
    · have hm1 : inCE = true → 1 ≤ m - 1 := fun h ↦ by have := hd rfl rfl h; omega
      cases yL
      · simp only [countSubset, Bool.false_eq_true, ite_false, ite_true]
        rw [countSubset1_add (m - 1) r inCE hm1]; rfl
      · rcases r with _ | r
        · simp [countSubset, countSubset1]
        · simp only [countSubset, Bool.false_eq_true, ite_false, ite_true, Nat.le_add_left,
            Nat.add_one_sub_one]
          rw [countSubset1_add (m - 1) r inCE hm1]; simp [countSubset1]
  · have := heq rfl; subst this; cases yL <;> simp [countSubset]

private lemma card_powersetCard_filter_mem_pred {α : Type*} [DecidableEq α] (C : Finset α)
    (r : ℕ) {s : α} (hs : s ∈ C) (P : Finset α → Bool)
    (hP : ∀ A, s ∈ A → P (A.erase s) = P A) :
    ((C.powersetCard r).filter (fun A ↦ decide (s ∈ A) = true ∧ P A = true)).card =
      if 1 ≤ r then (((C.erase s).powersetCard (r - 1)).filter (fun A ↦ P A = true)).card
      else 0 := by
  split_ifs with hr
  · refine Finset.card_bij (fun A _ ↦ A.erase s) (fun A hA ↦ ?_)
      (fun A₁ h₁ A₂ h₂ heq ↦ ?_) (fun B hB ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_powersetCard, decide_eq_true_eq] at hA ⊢
      rw [Finset.subset_erase, Finset.card_erase_of_mem hA.2.1, hP A hA.2.1]
      exact ⟨⟨⟨(Finset.erase_subset s A).trans hA.1.1, Finset.notMem_erase s A⟩, by omega⟩, hA.2.2⟩
    · simp only [Finset.mem_filter, decide_eq_true_eq] at h₁ h₂
      rw [← Finset.insert_erase h₁.2.1, ← Finset.insert_erase h₂.2.1, heq]
    · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_erase] at hB
      refine ⟨insert s B, ?_, Finset.erase_insert hB.1.1.2⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, decide_eq_true_eq]
      have hPin : P (insert s B) = P B := by
        simpa [Finset.erase_insert hB.1.1.2] using
          (hP (insert s B) (Finset.mem_insert_self s B)).symm
      exact ⟨⟨Finset.insert_subset_iff.mpr ⟨hs, hB.1.1.1⟩,
        by rw [Finset.card_insert_of_notMem hB.1.1.2]; omega⟩, Finset.mem_insert_self s B,
        hPin.trans hB.2⟩
  · obtain rfl : r = 0 := by omega
    simp [Finset.powersetCard_zero]

private lemma card_powersetCard_filter_one {α : Type*} [DecidableEq α] (C : Finset α) (r : ℕ)
    (s : α) (y : Bool) :
    ((C.powersetCard r).filter (fun A ↦ decide (s ∈ A) = y)).card =
      countSubset1 C.card r (decide (s ∈ C)) y := by
  by_cases hs : s ∈ C
  · cases y
    · rw [show (C.powersetCard r).filter (fun A ↦ decide (s ∈ A) = false) =
          (C.erase s).powersetCard r by
            ext A; simp [Finset.mem_powersetCard, Finset.subset_erase]; tauto,
        Finset.card_powersetCard, Finset.card_erase_of_mem hs]; simp [countSubset1, hs]
    · rw [show (C.powersetCard r).filter (fun A ↦ decide (s ∈ A) = true) =
          (C.powersetCard r).filter (fun A ↦ decide (s ∈ A) = true ∧ (fun _ ↦ true) A = true) by
          ext A; simp, card_powersetCard_filter_mem_pred C r hs (fun _ ↦ true) (fun _ _ ↦ rfl)]
      simp [countSubset1, hs, Finset.card_powersetCard, Finset.card_erase_of_mem hs]
  · cases y
    · rw [show (C.powersetCard r).filter (fun A ↦ decide (s ∈ A) = false) = C.powersetCard r by
          ext A; simp only [Finset.mem_filter, Finset.mem_powersetCard, decide_eq_false_iff_not]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hm ↦ hs (h.1 hm)⟩⟩,
        Finset.card_powersetCard]; simp [countSubset1, hs]
    · rw [show (C.powersetCard r).filter (fun A ↦ decide (s ∈ A) = true) = ∅ by
          ext A; simp only [Finset.mem_filter, Finset.mem_powersetCard, decide_eq_true_eq,
            Finset.notMem_empty, iff_false]; exact fun h ↦ hs (h.1.1 h.2),
        Finset.card_empty]; simp [countSubset1, hs]

private lemma card_powersetCard_filter_two {α : Type*} [DecidableEq α] (C : Finset α) (r : ℕ)
    (sL sE : α) (yL yE : Bool) :
    ((C.powersetCard r).filter (fun A ↦ decide (sL ∈ A) = yL ∧ decide (sE ∈ A) = yE)).card =
      countSubset C.card r (decide (sL = sE)) (decide (sL ∈ C)) (decide (sE ∈ C)) yL yE := by
  by_cases hse : sL = sE
  · subst hse; by_cases hy : yL = yE
    · subst hy
      rw [show (C.powersetCard r).filter (fun A ↦ decide (sL ∈ A) = yL ∧ decide (sL ∈ A) = yL) =
          (C.powersetCard r).filter (fun A ↦ decide (sL ∈ A) = yL) by ext A; simp,
        card_powersetCard_filter_one]; simp [countSubset]
    · rw [show (C.powersetCard r).filter (fun A ↦ decide (sL ∈ A) = yL ∧ decide (sL ∈ A) = yE) =
          ∅ by ext A; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
               exact fun ⟨_, h1, h2⟩ ↦ hy (h1.symm.trans h2), Finset.card_empty]
      simp [countSubset, hy]
  · by_cases hsL : sL ∈ C
    · cases yL
      · rw [show (C.powersetCard r).filter
            (fun A ↦ decide (sL ∈ A) = false ∧ decide (sE ∈ A) = yE) =
            ((C.erase sL).powersetCard r).filter (fun A ↦ decide (sE ∈ A) = yE) by
              ext A; simp [Finset.mem_powersetCard, Finset.subset_erase]; tauto,
          card_powersetCard_filter_one, Finset.card_erase_of_mem hsL]
        simp [countSubset, hse, hsL, Finset.mem_erase, Ne.symm hse]
      · rw [show (C.powersetCard r).filter
            (fun A ↦ decide (sL ∈ A) = true ∧ decide (sE ∈ A) = yE) =
            (C.powersetCard r).filter (fun A ↦ decide (sL ∈ A) = true ∧
              decide (decide (sE ∈ A) = yE) = true) by ext A; simp,
          card_powersetCard_filter_mem_pred C r hsL (fun A ↦ decide (decide (sE ∈ A) = yE))
            (fun A _ ↦ by simp [Finset.mem_erase, Ne.symm hse])]
        split_ifs with hr
        · simp only [decide_eq_true_eq]
          rw [card_powersetCard_filter_one, Finset.card_erase_of_mem hsL]
          simp [countSubset, hse, hsL, hr, Finset.mem_erase, Ne.symm hse]
        · simp [countSubset, hse, hsL, hr]
    · cases yL
      · rw [show (C.powersetCard r).filter
            (fun A ↦ decide (sL ∈ A) = false ∧ decide (sE ∈ A) = yE) =
            (C.powersetCard r).filter (fun A ↦ decide (sE ∈ A) = yE) by
              ext A; simp only [Finset.mem_filter, Finset.mem_powersetCard, decide_eq_false_iff_not]
              exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, fun hm ↦ hsL (h.1.1 hm), h.2⟩⟩,
          card_powersetCard_filter_one]; simp [countSubset, hse, hsL]
      · rw [show (C.powersetCard r).filter
            (fun A ↦ decide (sL ∈ A) = true ∧ decide (sE ∈ A) = yE) = ∅ by
              ext A; simp only [Finset.mem_filter, Finset.mem_powersetCard, decide_eq_true_eq,
                Finset.notMem_empty, iff_false]; rintro ⟨h1, h2, _⟩; exact hsL (h1.1 h2),
          Finset.card_empty]; simp [countSubset, hse, hsL]

private def uniformSubsetRaw {K : ℕ} (C : Finset (Fin K)) (r : ℕ) (hrC : r ≤ C.card) :
    PMF (Finset (Fin K)) :=
  PMF.ofFinset (fun A ↦ if A ∈ C.powersetCard r then ((C.card.choose r : ℕ) : ℝ≥0∞)⁻¹ else 0)
    (C.powersetCard r)
    (by rw [Finset.sum_congr rfl fun A hA ↦ ite_eq_left_iff.mpr (fun hn ↦ absurd hA hn),
          Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul,
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.choose_pos hrC).ne')
            (ENNReal.natCast_ne_top _)])
    fun A hA ↦ by simp [hA]

private def subsetToAllowed {K : ℕ} {B : ℝ} (r : ℕ) (hrB : (r : ℝ) ≤ B)
    (A : Finset (Fin K)) : AllowedInput K B :=
  if h : A.card = r then ⟨subsetToBBP A, by rw [bbpCost_def, bbpCostNat_subsetToBBP, h]; exact hrB⟩
  else zeroAllowedInput K (le_trans (Nat.cast_nonneg r) hrB)

private def uniformSubsetPMF {K : ℕ} {B : ℝ} (C : Finset (Fin K)) (r : ℕ)
    (hrC : r ≤ C.card) (hrB : (r : ℝ) ≤ B) : PMF (AllowedInput K B) :=
  (uniformSubsetRaw C r hrC).map (subsetToAllowed r hrB)

private lemma uniformSubsetPMF_ne_zero {K : ℕ} {B : ℝ} {C : Finset (Fin K)} {r : ℕ}
    {hrC : r ≤ C.card} {hrB : (r : ℝ) ≤ B} {x : AllowedInput K B}
    (hx : uniformSubsetPMF C r hrC hrB x ≠ 0) :
    supportOfBBP x.1 ∈ C.powersetCard r := by
  by_contra hmem; apply hx
  rw [uniformSubsetPMF, PMF.map_apply, tsum_eq_zero_iff.mpr]
  intro A
  by_cases hA : A ∈ C.powersetCard r
  · have hne : x ≠ subsetToAllowed r hrB A := by
      simp only [subsetToAllowed, dite_eq_left (Finset.mem_powersetCard.mp hA).2]
      intro hEq; apply hmem
      have : supportOfBBP (subsetToBBP A) = A := by ext m; simp [supportOfBBP, subsetToBBP]
      rwa [congrArg Subtype.val hEq, this]
    simp [hne]
  · rw [uniformSubsetRaw, PMF.ofFinset_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hA, ite_self]

private lemma sum_uniformSubsetPMF_filter {K : ℕ} {B : ℝ} (C : Finset (Fin K)) (r : ℕ)
    (hrC : r ≤ C.card) (hrB : (r : ℝ) ≤ B) (sL sE : Fin K) (yL yE : Bool) :
    (∑ x : AllowedInput K B,
      if bbpOutput sL x.1 = yL ∧ bbpOutput sE x.1 = yE then
        uniformSubsetPMF C r hrC hrB x else 0) =
      ((countSubset C.card r (decide (sL = sE)) (decide (sL ∈ C))
        (decide (sE ∈ C)) yL yE : ℕ) : ℝ≥0∞) * ((C.card.choose r : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  let s : Set (AllowedInput K B) := {x | bbpOutput sL x.1 = yL ∧ bbpOutput sE x.1 = yE}
  have h1 : (∑ x : AllowedInput K B,
      if bbpOutput sL x.1 = yL ∧ bbpOutput sE x.1 = yE then
        uniformSubsetPMF C r hrC hrB x else 0) = (uniformSubsetPMF C r hrC hrB).toMeasure s := by
    rw [PMF.toMeasure_apply_fintype]
    exact Finset.sum_congr rfl fun x _ ↦ by
      by_cases hx : bbpOutput sL x.1 = yL ∧ bbpOutput sE x.1 = yE <;> simp [s, hx]
  rw [h1, uniformSubsetPMF, ← PMF.toMeasure_map _ _ Measurable.of_discrete,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, PMF.toMeasure_apply_fintype]
  have hS_flt : Finset.univ.filter (fun A : Finset (Fin K) ↦ A ∈ C.powersetCard r) =
      C.powersetCard r := by ext A; simp
  have h2 : ∑ A : Finset (Fin K),
      (subsetToAllowed r hrB ⁻¹' s).indicator (⇑(uniformSubsetRaw C r hrC)) A =
      ∑ _A ∈ (C.powersetCard r).filter (fun A ↦ decide (sL ∈ A) = yL ∧ decide (sE ∈ A) = yE),
        ((C.card.choose r : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [Finset.sum_filter, ← hS_flt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    by_cases hA : A ∈ C.powersetCard r
    · have hf : subsetToAllowed r hrB A ∈ s ↔ decide (sL ∈ A) = yL ∧ decide (sE ∈ A) = yE := by
        simp [s, subsetToAllowed, dite_eq_left (Finset.mem_powersetCard.mp hA).2,
          bbpOutput_def, subsetToBBP]
      simp only [Set.indicator_apply, Set.mem_preimage, hf, uniformSubsetRaw, PMF.ofFinset_apply]
      by_cases hfa : decide (sL ∈ A) = yL ∧ decide (sE ∈ A) = yE <;> simp [hA, hfa]
    · simp only [Set.indicator_apply, uniformSubsetRaw, PMF.ofFinset_apply]; simp [hA]
  rw [h2, Finset.sum_const, nsmul_eq_mul, card_powersetCard_filter_two]

/-! ### Binary Conditional Entropy and Eavesdropper Single-Block Entropy -/

private lemma bitCondEntropyRV_bool_eq {Ω Y : Type*} [MeasurableSpace Ω] [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] (U : Ω → Bool) (V : Ω → Y)
    (P : Measure Ω) [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P) :
    bitCondEntropyRV U V P = ∑ y : Y, (P.map V).real {y} *
      Real.qaryEntropyBase 2
        ((P.map fun ω ↦ (U ω, V ω)).real {(true, y)} / (P.map V).real {y}) := by
  let ρ := P.map fun ω ↦ (U ω, V ω)
  have : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff (hU.prodMk hV)).2
    inferInstance
  have hsnd : ρ.snd = P.map V := Measure.snd_map_prodMk₀ hU hV
  rw [bitCondEntropyRV_def, condEntropyRVReal_def]
  change (condEntropyReal ρ) / Real.log 2 = _
  rw [condEntropyReal_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Fintype.sum_bool, hsnd]
  set py := (P.map V).real {y}; set p0 := ρ.real {(false, y)}; set p1 := ρ.real {(true, y)}
  have hsum : py = p0 + p1 := by
    have hpre : Prod.snd ⁻¹' ({y} : Set Y) = ({(false, y)} : Set (Bool × Y)) ∪ {(true, y)} := by
      ext ⟨b, y'⟩; cases b <;> simp [eq_comm]
    have hpy : py = (ρ (Prod.snd ⁻¹' ({y} : Set Y))).toReal := by
      rw [show py = ρ.snd.real {y} by rw [hsnd], Measure.real,
        Measure.snd_apply (measurableSet_singleton y)]
    rw [hpy, hpre, measure_union (by simp) (measurableSet_singleton _),
      ENNReal.toReal_add (measure_ne_top ρ _) (measure_ne_top ρ _)]; rfl
  by_cases hpy0 : py = 0
  · have hnn : 0 ≤ p0 ∧ 0 ≤ p1 := ⟨measureReal_nonneg, measureReal_nonneg⟩
    simp [hpy0, show p0 = 0 by linarith, show p1 = 0 by linarith]
  · have hpy_pos : 0 < py := lt_of_le_of_ne measureReal_nonneg (Ne.symm hpy0)
    by_cases hp10 : p1 = 0
    · have hp0_eq : p0 = py := by linarith
      simp [hp10, hp0_eq, hpy_pos.ne', Real.qaryEntropyBase_zero]
    · by_cases hp00 : p0 = 0
      · have hp1_eq : p1 = py := by linarith
        simp [hp00, hp1_eq, hpy_pos.ne', Real.qaryEntropyBase_one]
      · have hp1_pos : 0 < p1 := lt_of_le_of_ne measureReal_nonneg (Ne.symm hp10)
        have hp0_pos : 0 < p0 := lt_of_le_of_ne measureReal_nonneg (Ne.symm hp00)
        have hq : 1 - p1 / py = p0 / py := by rw [hsum]; field_simp [hpy_pos.ne']; ring
        have hlog1 : Real.log (py / p1) = -Real.log (p1 / py) := by
          rw [Real.log_div hpy_pos.ne' hp1_pos.ne', Real.log_div hp1_pos.ne' hpy_pos.ne']; ring
        have hlog0 : Real.log (py / p0) = -Real.log (1 - p1 / py) := by
          rw [hq, Real.log_div hpy_pos.ne' hp0_pos.ne', Real.log_div hp0_pos.ne' hpy_pos.ne']; ring
        rw [Real.qaryEntropyBase_eq_logb, show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num, Real.logb_one,
          mul_zero, zero_sub, Real.logb, Real.logb, hlog1, hlog0,
          show p0 = py * (1 - p1 / py) by rw [hq, mul_div_cancel₀ _ hpy_pos.ne'],
          show p1 = py * (p1 / py) from (mul_div_cancel₀ _ hpy_pos.ne').symm]
        have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
        push_cast; field_simp [hlog2]; ring

/-- Single-block eavesdropper conditional output entropy
$\sum_{j=1}^L H(Y_j^{(e)} \mid Y^{(e), j-1}, \underline{S}^{(e)})$ (in bits) under `P`. -/
@[irreducible] def blockEveEntropy {K L : ℕ} {B : ℝ} (hK : 0 < K)
    (P : CausalJointInput K L B) : ℝ :=
  ∑ j : Fin L, bitCondEntropyRV (fun st ↦ bbpOutput st.2.1 (st.2.2 j).1)
    (fun st ↦ (st.2.1, fun u : Fin j.val ↦
      bbpOutput st.2.1 (st.2.2 ⟨u.val, u.isLt.trans j.isLt⟩).1))
    (blockJointPMF hK P).toMeasure

/-- Unfolding of `blockEveEntropy`. -/
lemma blockEveEntropy_def {K L : ℕ} {B : ℝ} (hK : 0 < K) (P : CausalJointInput K L B) :
    blockEveEntropy hK P =
      ∑ j : Fin L, bitCondEntropyRV (fun st ↦ bbpOutput st.2.1 (st.2.2 j).1)
        (fun st ↦ (st.2.1, fun u : Fin j.val ↦
          bbpOutput st.2.1 (st.2.2 ⟨u.val, u.isLt.trans j.isLt⟩).1))
        (blockJointPMF hK P).toMeasure := by
  rw [blockEveEntropy]

/-! ### Algorithm 1 Policies and Abstract Markov Prefix Collapse -/

private structure Alg1State (K : ℕ) where
  cand : Finset (Fin K)
  bk : Finset (Fin K)
  seenOne : Bool
  rFirst : ℕ
  firstStep : ℕ

private def alg1StepCountNat (c_j j : ℕ) (seenOne : Bool) (rFirst firstStep : ℕ) : ℕ :=
  if seenOne then max (rFirst / 2 ^ (j - firstStep)) 1 else c_j

private def stepAlg1 (isProse : Bool) {K : ℕ} (c_j j : ℕ) (st : Alg1State K)
    (A : Finset (Fin K)) (yL : Bool) : Alg1State K :=
  if !st.seenOne then
    if yL then ⟨A, A, true, c_j, j⟩ else ⟨st.cand \ A, st.bk, false, st.rFirst, st.firstStep⟩
  else if isProse then
    if yL then ⟨A, st.bk, true, st.rFirst, st.firstStep⟩
    else ⟨st.cand \ A, st.bk, true, st.rFirst, st.firstStep⟩
  else if yL then ⟨st.bk, st.bk, true, st.rFirst, st.firstStep⟩
    else ⟨st.bk \ A, st.bk \ A, true, st.rFirst, st.firstStep⟩

private def foldAlg1 (isProse : Bool) (K : ℕ) (B : ℝ) :
    ∀ (m : ℕ), (Fin m → AllowedInput K B × Bool) → Alg1State K
  | 0, _ => ⟨Finset.univ, ∅, false, 0, 0⟩
  | m + 1, hist =>
      let prev := foldAlg1 isProse K B m fun u ↦ hist ⟨u.val, u.isLt.trans (Nat.lt_succ_self m)⟩
      let last := hist ⟨m, Nat.lt_succ_self m⟩
      stepAlg1 isProse (Nat.floor (beamCount K B m)) m prev (supportOfBBP last.1.1) last.2

private lemma foldAlg1_congr (isProse : Bool) (K : ℕ) (B : ℝ) :
    ∀ (m : ℕ) {h₁ h₂ : Fin m → AllowedInput K B × Bool},
      (∀ u, h₁ u = h₂ u) → foldAlg1 isProse K B m h₁ = foldAlg1 isProse K B m h₂
  | 0, _, _, _ => rfl
  | m + 1, h₁, h₂, heq => by
      simp only [foldAlg1]
      rw [foldAlg1_congr isProse K B m
          (fun u ↦ heq ⟨u.val, u.isLt.trans (Nat.lt_succ_self m)⟩), heq ⟨m, Nat.lt_succ_self m⟩]

/-- Algorithm 1 (`\label{alg:JSAC-peak}`, `main.tex:419-463`) formalized as a causal
legitimate-feedback policy (`isProse = true`: prose binary search; `false`: pseudocode). -/
def alg1Policy (isProse : Bool) {K L : ℕ} {B : ℝ} (hB : 0 ≤ B) : CausalLegitInput K L B :=
  fun j hist ↦
    let st := foldAlg1 isProse K B j.val hist
    let r := alg1StepCountNat (Nat.floor (beamCount K B j.val)) j.val st.seenOne
      st.rFirst st.firstStep
    if h : r ≤ st.cand.card ∧ (r : ℝ) ≤ B then uniformSubsetPMF st.cand r h.1 h.2
    else PMF.pure (zeroAllowedInput K hB)

/-- Prose binary-search reading of Algorithm 1. -/
def alg1Prose {K L : ℕ} {B : ℝ} (hB : 0 ≤ B) : CausalLegitInput K L B := alg1Policy true hB

/-- Unfolding of `alg1Prose`. -/
lemma alg1Prose_def {K L : ℕ} {B : ℝ} (hB : 0 ≤ B) :
    alg1Prose (K := K) (L := L) hB = alg1Policy true hB := (rfl)

/-- Literal pseudocode reading of Algorithm 1. -/
def alg1Literal {K L : ℕ} {B : ℝ} (hB : 0 ≤ B) : CausalLegitInput K L B := alg1Policy false hB

/-- Unfolding of `alg1Literal`. -/
lemma alg1Literal_def {K L : ℕ} {B : ℝ} (hB : 0 ≤ B) :
    alg1Literal (K := K) (L := L) hB = alg1Policy false hB := (rfl)

/-- Prose Algorithm 1 at `(K = 16, L = 4, B = 4)`. -/
def alg1Prose_16_4_4 : CausalLegitInput 16 4 4 := alg1Prose (by norm_num)

/-- Literal Algorithm 1 at `(K = 16, L = 4, B = 4)`. -/
def alg1Literal_16_4_4 : CausalLegitInput 16 4 4 := alg1Literal (by norm_num)

/-- Prose Algorithm 1 at `(K = 8, L = 3, B = 4)`. -/
def alg1Prose_8_3_4 : CausalLegitInput 8 3 4 := alg1Prose (by norm_num)

/-- Literal Algorithm 1 at `(K = 8, L = 3, B = 4)`. -/
def alg1Literal_8_3_4 : CausalLegitInput 8 3 4 := alg1Literal (by norm_num)

private def prefixProd {K L : ℕ} {B : ℝ} (P : CausalJointInput K L B) (sL sE : Fin K) :
    ∀ m : ℕ, m ≤ L → (Fin m → AllowedInput K B) → ℝ≥0∞
  | 0, _, _ => 1
  | m + 1, hm, x =>
      prefixProd P sL sE m (Nat.le_of_lt hm) (Fin.init x) *
        P ⟨m, hm⟩ (fun u ↦ (Fin.init x ⟨u.val, u.isLt⟩,
          bbpOutput sL (Fin.init x ⟨u.val, u.isLt⟩).1,
          bbpOutput sE (Fin.init x ⟨u.val, u.isLt⟩).1)) (x (Fin.last m))

private lemma prefixProd_eq_prod {K L : ℕ} {B : ℝ} (P : CausalJointInput K L B) (sL sE : Fin K) :
    ∀ (m : ℕ) (hm : m ≤ L) (x : Fin m → AllowedInput K B),
      prefixProd P sL sE m hm x = ∏ u : Fin m, P ⟨u.val, u.isLt.trans_le hm⟩
        (fun r ↦ (x ⟨r.val, r.isLt.trans u.isLt⟩,
          bbpOutput sL (x ⟨r.val, r.isLt.trans u.isLt⟩).1,
          bbpOutput sE (x ⟨r.val, r.isLt.trans u.isLt⟩).1)) (x u)
  | 0, _, _ => by simp [prefixProd]
  | m + 1, hm, x => by
      rw [prefixProd, prefixProd_eq_prod P sL sE m (Nat.le_of_lt hm) (Fin.init x),
        Fin.prod_univ_castSucc]; rfl

private lemma sum_prefixProd_le {K L : ℕ} {B : ℝ} (P : CausalJointInput K L B) (sL sE : Fin K)
    (m : ℕ) : ∀ (k : ℕ) (hk : k ≤ L) (hmk : m ≤ k) (g : (Fin m → AllowedInput K B) → ℝ≥0∞),
      (∑ x : Fin k → AllowedInput K B,
        g (fun u ↦ x ⟨u.val, u.isLt.trans_le hmk⟩) * prefixProd P sL sE k hk x) =
        ∑ x : Fin m → AllowedInput K B, g x * prefixProd P sL sE m (hmk.trans hk) x
  | 0, _, hmk, g => by
      obtain rfl : m = 0 := by omega
      exact Finset.sum_congr rfl fun x _ ↦ by
        rw [show (fun u ↦ x ⟨u.val, u.isLt.trans_le hmk⟩) = x from Subsingleton.elim _ _]
  | k + 1, hk, hmk, g => by
      by_cases heq : m = k + 1
      · subst heq; rfl
      · have hmk' : m ≤ k := by omega
        let e := Fin.snocEquiv (fun _ : Fin (k + 1) ↦ AllowedInput K B)
        have hstep : (∑ x : Fin (k + 1) → AllowedInput K B,
            g (fun u ↦ x ⟨u.val, u.isLt.trans_le hmk⟩) * prefixProd P sL sE (k + 1) hk x) =
            ∑ xPrev : Fin k → AllowedInput K B,
              g (fun u ↦ xPrev ⟨u.val, u.isLt.trans_le hmk'⟩) *
                prefixProd P sL sE k (Nat.le_of_lt hk) xPrev := by
          rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl fun xPrev _ ↦ ?_
          have hinit : ∀ xLast, Fin.init (e (xLast, xPrev)) = xPrev := fun _ ↦ Fin.init_snoc _ _
          have hlast : ∀ xLast, e (xLast, xPrev) (Fin.last k) = xLast :=
            fun _ ↦ by dsimp [e]; exact Fin.snoc_last _ _
          have hpre : ∀ xLast (u : Fin m),
              (e (xLast, xPrev)) ⟨u.val, u.isLt.trans_le hmk⟩ =
                xPrev ⟨u.val, u.isLt.trans_le hmk'⟩ := fun xLast u ↦
            Fin.snoc_castSucc (α := fun _ ↦ AllowedInput K B) xLast xPrev
              ⟨u.val, u.isLt.trans_le hmk'⟩
          simp only [prefixProd, hinit, hlast, hpre, ← mul_assoc, ← Finset.mul_sum]
          have hp1 : ∑ xLast : AllowedInput K B,
              P ⟨k, hk⟩ (fun u ↦ (xPrev ⟨u.val, u.isLt⟩,
                bbpOutput sL (xPrev ⟨u.val, u.isLt⟩).1,
                bbpOutput sE (xPrev ⟨u.val, u.isLt⟩).1)) xLast = 1 :=
            (tsum_fintype (L := .unconditional _) _).symm.trans (PMF.tsum_coe _)
          rw [hp1, mul_one]
        exact hstep.trans (sum_prefixProd_le P sL sE m k (Nat.le_of_lt hk) hmk' g)

private structure Alg1Abs where
  size : ℕ
  inCL : Bool
  inCE : Bool
  seenOne : Bool
  rFirst : ℕ
  firstStep : ℕ
  deriving DecidableEq

private def absValid (eqSE : Bool) (st : Alg1Abs) : Prop :=
  (st.inCL = true → 1 ≤ st.size) ∧ (st.inCE = true → 1 ≤ st.size) ∧
  (eqSE = true → st.inCL = st.inCE) ∧
  (eqSE = false → st.inCL = true → st.inCE = true → 2 ≤ st.size)

private def absStep (isProse : Bool) (c_j j : ℕ) (eqSE : Bool) (st : Alg1Abs)
    (yL yE : Bool) : Alg1Abs × ℚ :=
  let r := alg1StepCountNat c_j j st.seenOne st.rFirst st.firstStep
  let w : ℚ := (countSubset st.size r eqSE st.inCL st.inCE yL yE : ℚ) / (st.size.choose r : ℚ)
  let st' : Alg1Abs :=
    if !st.seenOne then
      if yL then ⟨r, true, yE, true, c_j, j⟩
      else ⟨st.size - r, st.inCL, st.inCE && !yE, false, st.rFirst, st.firstStep⟩
    else if isProse then
      if yL then ⟨r, true, yE, true, st.rFirst, st.firstStep⟩
      else ⟨st.size - r, st.inCL, st.inCE && !yE, true, st.rFirst, st.firstStep⟩
    else if yL then st
    else ⟨st.size - r, st.inCL, st.inCE && !yE, true, st.rFirst, st.firstStep⟩
  (st', w)

private def absRun (isProse : Bool) (K : ℕ) (cSched : ℕ → ℕ) (eqSE : Bool) :
    ∀ m : ℕ, (Fin m → Bool) → (Fin m → Bool) → Alg1Abs × ℚ
  | 0, _, _ => (⟨K, true, true, false, 0, 0⟩, 1)
  | m + 1, yL, yE =>
      let prev := absRun isProse K cSched eqSE m (Fin.init yL) (Fin.init yE)
      let res := absStep isProse (cSched m) m eqSE prev.1 (yL (Fin.last m)) (yE (Fin.last m))
      (res.1, prev.2 * res.2)

private def eveMarginal (isProse : Bool) (K : ℕ) (cSched : ℕ → ℕ) (m : ℕ)
    (yE : Fin m → Bool) : ℚ :=
  (∑ yL : Fin m → Bool, (absRun isProse K cSched true m yL yE).2) +
    ((K - 1 : ℕ) : ℚ) * ∑ yL : Fin m → Bool, (absRun isProse K cSched false m yL yE).2

private def legitStepsValid (isProse : Bool) (K L B_nat : ℕ) (cSched : ℕ → ℕ) : Prop :=
  ∀ (m : Fin L) (yL : Fin m.val → Bool),
    0 < (absRun isProse K cSched true m.val yL yL).2 →
    let st := (absRun isProse K cSched true m.val yL yL).1
    let r := alg1StepCountNat (cSched m.val) m.val st.seenOne st.rFirst st.firstStep
    r ≤ st.size ∧ r ≤ B_nat

private lemma absRun_sameLegit (isProse : Bool) (K : ℕ) (cSched : ℕ → ℕ) (eqSE : Bool) :
    ∀ (m : ℕ) (yL yE : Fin m → Bool),
      let a := (absRun isProse K cSched eqSE m yL yE).1
      let b := (absRun isProse K cSched true m yL yL).1
      a.size = b.size ∧ a.inCL = b.inCL ∧ a.seenOne = b.seenOne ∧
        a.rFirst = b.rFirst ∧ a.firstStep = b.firstStep
  | 0, _, _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  | m + 1, yL, yE => by
      have ih := absRun_sameLegit isProse K cSched eqSE m (Fin.init yL) (Fin.init yE)
      rcases ih with ⟨h1, h2, h3, h4, h5⟩
      simp only [absRun, absStep, h3]
      cases (absRun isProse K cSched true m (Fin.init yL) (Fin.init yL)).1.seenOne <;>
        cases isProse <;> cases yL (Fin.last m) <;> simp [h1, h2, h3, h4, h5]

private lemma absValid_step (isProse : Bool) (c_j j : ℕ) (eqSE : Bool) (st : Alg1Abs)
    (yL yE : Bool) (hv : absValid eqSE st)
    (hpos : countSubset st.size (alg1StepCountNat c_j j st.seenOne st.rFirst st.firstStep)
      eqSE st.inCL st.inCE yL yE ≠ 0) :
    absValid eqSE (absStep isProse c_j j eqSE st yL yE).1 := by
  set r := alg1StepCountNat c_j j st.seenOne st.rFirst st.firstStep
  have hle : ∀ a b : ℕ, a.choose b ≠ 0 → b ≤ a := fun a b h ↦ Nat.not_lt.mp fun hlt ↦
    h (Nat.choose_eq_zero_of_lt hlt)
  have heq' : eqSE = true → yL = yE := fun he ↦ by
    by_contra hne; simp [countSubset, he, hne] at hpos
  have ht : yL = true →
      st.inCL = true ∧ 1 ≤ r ∧ (eqSE = false → yE = true → st.inCE = true ∧ 2 ≤ r) := by
    intro hy
    have hL : st.inCL = true := by
      by_contra hLf; cases he : eqSE <;>
        simp [countSubset, countSubset1, he, Bool.eq_false_iff.mpr hLf, hy] at hpos
    have hr1 : 1 ≤ r := by
      by_contra hr0; cases he : eqSE <;>
        simp [countSubset, countSubset1, he, hL, hy, show ¬ 1 ≤ r from hr0] at hpos
    refine ⟨hL, hr1, fun he hyE ↦ ?_⟩
    have hE : st.inCE = true := by
      by_contra hEf
      simp [countSubset, countSubset1, he, hL, Bool.eq_false_iff.mpr hEf, hy, hyE] at hpos
    refine ⟨hE, ?_⟩; by_contra hr2'
    simp [countSubset, countSubset1, he, hL, hE, hy, hyE, hr1, show ¬ 1 ≤ r - 1 by omega] at hpos
  have hf : yL = false →
      (st.inCL = true → r + 1 ≤ st.size) ∧
      (st.inCE = true → yE = false → r + 1 ≤ st.size) ∧
      (eqSE = false → st.inCL = true → st.inCE = true → yE = false → r + 2 ≤ st.size) := by
    intro hy
    have hc3 : eqSE = false → st.inCL = true → st.inCE = true → yE = false →
        r + 2 ≤ st.size := fun he hL hE hyE ↦ by
      simp only [countSubset, he, Bool.false_eq_true, ↓reduceIte, hL, hy, countSubset1,
        hE, hyE] at hpos
      have := hle _ _ hpos; have h2 := hv.2.2.2 he hL hE; omega
    refine ⟨fun hL ↦ ?_, fun hE hyE ↦ ?_, hc3⟩
    · cases he : eqSE
      · cases hE : st.inCE <;> cases hyE : yE
        · simp only [countSubset, he, Bool.false_eq_true, ↓reduceIte, hL, hy, countSubset1,
            hE, hyE] at hpos
          have := hle _ _ hpos; have := hv.1 hL; omega
        · simp [countSubset, countSubset1, he, hL, hE, hy, hyE] at hpos
        · exact Nat.le_trans (Nat.le_succ _) (hc3 he hL hE hyE)
        · simp only [countSubset, he, Bool.false_eq_true, ↓reduceIte, hL, hy, countSubset1,
            hE, hyE] at hpos
          split_ifs at hpos with hr1'
          · have := hle _ _ hpos; have := hv.2.2.2 he hL hE; omega
          · simp at hpos
      · have hyE := (heq' he).symm.trans hy
        simp only [countSubset, he, ↓reduceIte, hy, hyE, countSubset1, hL] at hpos
        have := hle _ _ hpos; have := hv.1 hL; omega
    · cases he : eqSE
      · cases hL : st.inCL
        · simp only [countSubset, he, Bool.false_eq_true, ↓reduceIte, hL, hy, countSubset1,
            hE, hyE] at hpos
          have := hle _ _ hpos; have := hv.2.1 hE; omega
        · exact Nat.le_trans (Nat.le_succ _) (hc3 he hL hE hyE)
      · have hL := (hv.2.2.1 he).trans hE
        simp only [countSubset, he, ↓reduceIte, hy, hyE, countSubset1, hL] at hpos
        have := hle _ _ hpos; have := hv.1 hL; omega
  have h_yL1 : ∀ b1 b2 b3, yL = true → absValid eqSE ⟨r, true, yE, b1, b2, b3⟩ :=
    fun _ _ _ hy ↦ ⟨fun _ ↦ (ht hy).2.1, fun hyE ↦ by
        by_cases he : eqSE = false
        · exact le_trans (by omega) ((ht hy).2.2 he hyE).2
        · exact (ht hy).2.1,
      fun he ↦ hy.symm.trans (heq' he),
      fun he _ hyE ↦ ((ht hy).2.2 he hyE).2⟩
  have h_yL0 : ∀ b1 b2 b3, yL = false →
      absValid eqSE ⟨st.size - r, st.inCL, st.inCE && !yE, b1, b2, b3⟩ :=
    fun _ _ _ hy ↦ ⟨fun h ↦ by dsimp only; have := (hf hy).1 h; omega,
      fun h ↦ by dsimp only at h ⊢; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
                 have := (hf hy).2.1 h.1 h.2; omega,
      fun he ↦ by dsimp only; have hyE : yE = false := (heq' he).symm.trans hy
                  simp [hv.2.2.1 he, hyE],
      fun he h1 h2 ↦ by dsimp only at h2 ⊢; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2
                        have := (hf hy).2.2 he h1 h2.1 h2.2; omega⟩
  dsimp only [r] at h_yL1 h_yL0; dsimp only [absStep]
  rcases hseen : st.seenOne with _ | _ <;> rcases hyL : yL with _ | _
  · rw [hseen] at h_yL0; simp only [Bool.not_false, Bool.false_eq_true, ite_true, ite_false]
    exact h_yL0 _ _ _ hyL
  · rw [hseen] at h_yL1; simp only [Bool.not_false, ite_true]
    exact h_yL1 _ _ _ hyL
  · cases isProse
    · rw [hseen] at h_yL0; simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      exact h_yL0 _ _ _ hyL
    · rw [hseen] at h_yL0; simp only [Bool.not_true, Bool.false_eq_true, ite_true, ite_false]
      exact h_yL0 _ _ _ hyL
  · cases isProse
    · simp only [Bool.not_true, Bool.false_eq_true, ite_true, ite_false]; exact hv
    · rw [hseen] at h_yL1; simp only [Bool.not_true, Bool.false_eq_true, ite_true, ite_false]
      exact h_yL1 _ _ _ hyL

private lemma sum_absRun_eq_legit (isProse : Bool) {K L B_nat : ℕ} (hK2 : 2 ≤ K)
    (cSched : ℕ → ℕ) (hvalid : legitStepsValid isProse K L B_nat cSched) (eqSE : Bool) :
    ∀ m : ℕ, m ≤ L → ∀ yL : Fin m → Bool,
      (∑ yE : Fin m → Bool, (absRun isProse K cSched eqSE m yL yE).2) =
        (absRun isProse K cSched true m yL yL).2 ∧
      (∀ yE : Fin m → Bool, 0 ≤ (absRun isProse K cSched eqSE m yL yE).2 ∧
        ((absRun isProse K cSched eqSE m yL yE).2 ≠ 0 →
          absValid eqSE (absRun isProse K cSched eqSE m yL yE).1))
  | 0, _, _ => ⟨by simp [absRun], fun _ ↦ ⟨by simp [absRun], fun _ ↦ by
      dsimp only [absRun, absValid]
      exact ⟨fun _ ↦ by omega, fun _ ↦ by omega, fun _ ↦ rfl, fun _ _ _ ↦ by omega⟩⟩⟩
  | m + 1, hm, yL => by
      have ih := sum_absRun_eq_legit isProse hK2 cSched hvalid eqSE m (Nat.le_of_lt hm)
        (Fin.init yL)
      have hnonneg : ∀ yE : Fin (m + 1) → Bool,
          0 ≤ (absRun isProse K cSched eqSE (m + 1) yL yE).2 := fun yE ↦ by
        simp only [absRun, absStep]
        exact mul_nonneg (ih.2 (Fin.init yE)).1 (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      by_cases hzero : (absRun isProse K cSched true m (Fin.init yL) (Fin.init yL)).2 = 0
      · have hall0 : ∀ yEPrev : Fin m → Bool,
            (absRun isProse K cSched eqSE m (Fin.init yL) yEPrev).2 = 0 := fun yEPrev ↦
          (Finset.sum_eq_zero_iff_of_nonneg (fun y _ ↦ (ih.2 y).1)).1
            (ih.1.trans hzero) yEPrev (Finset.mem_univ _)
        exact ⟨by simp [absRun, hall0, hzero],
          fun yE ↦ ⟨hnonneg yE, fun hne ↦ False.elim (hne (by simp [absRun, hall0]))⟩⟩
      · have hsum : (∑ yE : Fin (m + 1) → Bool, (absRun isProse K cSched eqSE (m + 1) yL yE).2) =
            (absRun isProse K cSched true (m + 1) yL yL).2 := by
          let e := Fin.snocEquiv (fun _ : Fin (m + 1) ↦ Bool)
          rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type, Finset.sum_comm]
          have hinner : ∀ yEPrev : Fin m → Bool,
              (∑ yEL : Bool, (absRun isProse K cSched eqSE (m + 1) yL (e (yEL, yEPrev))).2) =
              (absRun isProse K cSched eqSE m (Fin.init yL) yEPrev).2 *
                (absStep isProse (cSched m) m true
                  (absRun isProse K cSched true m (Fin.init yL) (Fin.init yL)).1
                  (yL (Fin.last m)) (yL (Fin.last m))).2 := fun yEPrev ↦ by
            have hinit : ∀ b, Fin.init (e (b, yEPrev)) = yEPrev := fun _ ↦ Fin.init_snoc _ _
            have hlast : ∀ b, e (b, yEPrev) (Fin.last m) = b :=
              fun _ ↦ by dsimp [e]; exact Fin.snoc_last _ _
            have hleg := absRun_sameLegit isProse K cSched eqSE m (Fin.init yL) yEPrev
            rw [Fintype.sum_bool]; simp only [absRun, absStep, hinit, hlast]
            by_cases hq0 : (absRun isProse K cSched eqSE m (Fin.init yL) yEPrev).2 = 0
            · simp [hq0]
            · have hv := (ih.2 yEPrev).2 hq0
              set ab := (absRun isProse K cSched eqSE m (Fin.init yL) yEPrev).1
              set r := alg1StepCountNat (cSched m) m ab.seenOne ab.rFirst ab.firstStep
              have hcsQ : (countSubset ab.size r eqSE ab.inCL ab.inCE (yL (Fin.last m))
                    false : ℚ) +
                  (countSubset ab.size r eqSE ab.inCL ab.inCE (yL (Fin.last m)) true : ℚ) =
                  (countSubset1 ab.size r ab.inCL (yL (Fin.last m)) : ℚ) := by
                exact_mod_cast countSubset_sum_yE ab.size r eqSE ab.inCL ab.inCE
                  (yL (Fin.last m)) hv.1 hv.2.1 hv.2.2.1 hv.2.2.2
              rw [← mul_add, ← add_div, add_comm (_ : ℚ) (_ : ℚ), hcsQ]
              rcases hleg with ⟨h1, h2, h3, h4, h5⟩
              simp [ab, r, alg1StepCountNat, h1, h2, h3, h4, h5, countSubset]
          simp_rw [hinner, ← Finset.sum_mul, ih.1]; simp [absRun]
        refine ⟨hsum, fun yE ↦ ⟨hnonneg yE, fun hne ↦ ?_⟩⟩
        have hprev_ne : (absRun isProse K cSched eqSE m (Fin.init yL) (Fin.init yE)).2 ≠ 0 :=
          fun h0 ↦ hne (by simp [absRun, h0])
        let ab := (absRun isProse K cSched eqSE m (Fin.init yL) (Fin.init yE)).1
        have hcnt_ne : countSubset ab.size (alg1StepCountNat (cSched m) m ab.seenOne ab.rFirst
            ab.firstStep) eqSE ab.inCL ab.inCE (yL (Fin.last m)) (yE (Fin.last m)) ≠ 0 :=
          fun h0 ↦ hne (by simp [absRun, absStep, ab, h0])
        exact absValid_step isProse (cSched m) m eqSE _ _ _ ((ih.2 (Fin.init yE)).2 hprev_ne)
          hcnt_ne

private def matchOutputs {K : ℕ} {B : ℝ} (sL sE : Fin K) (m : ℕ)
    (yL yE : Fin m → Bool) (x : Fin m → AllowedInput K B) : Prop :=
  ∀ u : Fin m, bbpOutput sL (x u).1 = yL u ∧ bbpOutput sE (x u).1 = yE u

private instance instDecidableMatchOutputs {K : ℕ} {B : ℝ} (sL sE : Fin K) (m : ℕ)
    (yL yE : Fin m → Bool) (x : Fin m → AllowedInput K B) :
    Decidable (matchOutputs sL sE m yL yE x) :=
  inferInstanceAs
    (Decidable (∀ u : Fin m, bbpOutput sL (x u).1 = yL u ∧ bbpOutput sE (x u).1 = yE u))

private def stateMatches (isProse : Bool) {K : ℕ} (sL sE : Fin K) (st : Alg1State K)
    (ab : Alg1Abs) : Prop :=
  st.cand.card = ab.size ∧ decide (sL ∈ st.cand) = ab.inCL ∧ decide (sE ∈ st.cand) = ab.inCE ∧
  st.seenOne = ab.seenOne ∧ st.rFirst = ab.rFirst ∧ st.firstStep = ab.firstStep ∧
  (isProse = false → st.seenOne = true → st.cand = st.bk)

private lemma stateMatches_step (isProse : Bool) {K : ℕ} (c_j j r : ℕ) (sL sE : Fin K)
    {st : Alg1State K} {ab : Alg1Abs} {A : Finset (Fin K)} {yL yE : Bool}
    (hm : stateMatches isProse sL sE st ab)
    (hr : r = alg1StepCountNat c_j j ab.seenOne ab.rFirst ab.firstStep)
    (hsub : A ⊆ st.cand) (hcard : A.card = r)
    (hyL : decide (sL ∈ A) = yL) (hyE : decide (sE ∈ A) = yE) :
    stateMatches isProse sL sE (stepAlg1 isProse c_j j st A yL)
      (absStep isProse c_j j (decide (sL = sE)) ab yL yE).1 := by
  rcases hm with ⟨hsz, hinL, hinE, hseen, hrF, hfs, hbk⟩
  have hsL_sdiff : yL = false → decide (sL ∈ st.cand \ A) = ab.inCL := fun hy ↦ by
    have hsLA : sL ∉ A :=
      fun hmem ↦ Bool.false_ne_true (hy.symm.trans (hyL.symm.trans (decide_eq_true hmem)))
    simp [Finset.mem_sdiff, hsLA, hinL]
  have hsE_sdiff : decide (sE ∈ st.cand \ A) = (ab.inCE && !yE) := by
    by_cases hEA : sE ∈ A
    · simp [Finset.mem_sdiff, hEA, show yE = true from hyE ▸ decide_eq_true hEA]
    · simp [Finset.mem_sdiff, hEA, show yE = false from hyE ▸ decide_eq_false hEA, hinE]
  have hscard : (st.cand \ A).card = ab.size - r := by
    rw [Finset.card_sdiff_of_subset hsub, hsz, hcard]
  subst hr
  rcases hs : st.seenOne with _ | _ <;> rcases hip : isProse with _ | _ <;>
    rcases hy : yL with _ | _ <;> simp_all [stateMatches, stepAlg1, absStep]

private lemma sum_prefix_alg1 (isProse : Bool) {K L B_nat : ℕ} (hK2 : 2 ≤ K)
    {B : ℝ} (hB_eq : B = (B_nat : ℝ)) (hB0 : 0 ≤ B)
    (cSched : ℕ → ℕ) (hc : ∀ j < L, Nat.floor (beamCount K B j) = cSched j)
    (hvalid : legitStepsValid isProse K L B_nat cSched) (sL sE : Fin K) :
    ∀ (m : ℕ) (hm : m ≤ L) (yL yE : Fin m → Bool),
      (∀ x : Fin m → AllowedInput K B,
        matchOutputs sL sE m yL yE x →
        prefixProd (embedLegit (alg1Policy isProse (K := K) (L := L) hB0)) sL sE m hm x ≠ 0 →
        stateMatches isProse sL sE (foldAlg1 isProse K B m (fun u ↦ (x u, yL u)))
          (absRun isProse K cSched (decide (sL = sE)) m yL yE).1) ∧
      (∑ x : Fin m → AllowedInput K B,
        if matchOutputs sL sE m yL yE x then
          prefixProd (embedLegit (alg1Policy isProse (K := K) (L := L) hB0)) sL sE m hm x
        else 0) =
        ENNReal.ofReal ((absRun isProse K cSched (decide (sL = sE)) m yL yE).2 : ℝ)
  | 0, _, yL, yE => ⟨fun _ _ _ ↦ by simp [stateMatches, foldAlg1, absRun, Finset.card_univ], by
      simp [absRun, prefixProd, show ∀ x : Fin 0 → AllowedInput K B,
        matchOutputs sL sE 0 yL yE x from fun _ u ↦ Fin.elim0 u]⟩
  | m + 1, hm, yL, yE => by
      classical
      let yLP := Fin.init yL; let yEP := Fin.init yE
      let yLL := yL (Fin.last m); let yEL := yE (Fin.last m)
      let abP := absRun isProse K cSched (decide (sL = sE)) m yLP yEP
      let legP := absRun isProse K cSched true m yLP yLP
      have ih := sum_prefix_alg1 isProse hK2 hB_eq hB0 cSched hc hvalid sL sE m
        (Nat.le_of_lt hm) yLP yEP
      have hleg := absRun_sameLegit isProse K cSched (decide (sL = sE)) m yLP yEP
      have hsum_leg := sum_absRun_eq_legit isProse hK2 cSched hvalid (decide (sL = sE)) m
        (Nat.le_of_lt hm) yLP
      have hr_eq_leg : alg1StepCountNat (cSched m) m abP.1.seenOne abP.1.rFirst abP.1.firstStep =
          alg1StepCountNat (cSched m) m legP.1.seenOne legP.1.rFirst legP.1.firstStep := by
        simp [abP, legP, alg1StepCountNat, hleg.2.2.1, hleg.2.2.2.1, hleg.2.2.2.2]
      have hc_m := hc m hm
      let P := embedLegit (alg1Policy isProse (K := K) (L := L) hB0)
      let e := Fin.snocEquiv (fun _ : Fin (m + 1) ↦ AllowedInput K B)
      have hstep_match : ∀ xP : Fin m → AllowedInput K B,
          matchOutputs sL sE m yLP yEP xP → prefixProd P sL sE m (Nat.le_of_lt hm) xP ≠ 0 →
          let st := foldAlg1 isProse K B m (fun u ↦ (xP u, yLP u))
          let r := alg1StepCountNat (cSched m) m abP.1.seenOne abP.1.rFirst abP.1.firstStep
          ∃ (hrCand : r ≤ st.cand.card) (hrB : (r : ℝ) ≤ B),
            P ⟨m, hm⟩ (fun u ↦ (xP ⟨u.val, u.isLt⟩, bbpOutput sL (xP ⟨u.val, u.isLt⟩).1,
              bbpOutput sE (xP ⟨u.val, u.isLt⟩).1)) = uniformSubsetPMF st.cand r hrCand hrB ∧
            stateMatches isProse sL sE st abP.1 := by
        intro xP hxP hpx
        have hsm := ih.1 xP hxP hpx
        have hab_pos : 0 < abP.2 := lt_of_le_of_ne (hsum_leg.2 yEP).1 (Ne.symm fun h0 ↦ hpx (by
          have hsum0 : (∑ x : Fin m → AllowedInput K B,
              if matchOutputs sL sE m yLP yEP x then prefixProd P sL sE m (Nat.le_of_lt hm) x
              else 0) = 0 := by rw [ih.2, h0]; simp
          simpa [hxP] using Finset.sum_eq_zero_iff.1 hsum0 xP (Finset.mem_univ _)))
        have hleg_pos : 0 < legP.2 := lt_of_lt_of_le hab_pos (by
          rw [← hsum_leg.1]; exact Finset.single_le_sum (fun y _ ↦ (hsum_leg.2 y).1)
            (Finset.mem_univ yEP))
        have hv := hvalid ⟨m, hm⟩ yLP hleg_pos; dsimp only at hv
        set st := foldAlg1 isProse K B m (fun u ↦ (xP u, yLP u))
        have hrCand : alg1StepCountNat (cSched m) m abP.1.seenOne abP.1.rFirst abP.1.firstStep ≤
            st.cand.card := by rw [hsm.1, hleg.1, hr_eq_leg]; exact hv.1
        have hrB : (alg1StepCountNat (cSched m) m abP.1.seenOne abP.1.rFirst abP.1.firstStep : ℝ) ≤
            B := by rw [hB_eq]; exact_mod_cast (hr_eq_leg.symm ▸ hv.2)
        have hfold : foldAlg1 isProse K B m
            (fun u ↦ (xP ⟨u.val, u.isLt⟩, bbpOutput sL (xP ⟨u.val, u.isLt⟩).1)) = st :=
          foldAlg1_congr isProse K B m fun u ↦ Prod.ext rfl (hxP u).1
        have hr_alg : alg1StepCountNat (Nat.floor (beamCount K B m)) m st.seenOne st.rFirst
            st.firstStep = alg1StepCountNat (cSched m) m abP.1.seenOne abP.1.rFirst
            abP.1.firstStep := by rw [hc_m, hsm.2.2.2.1, hsm.2.2.2.2.1, hsm.2.2.2.2.2.1]
        refine ⟨hrCand, hrB, ?_, hsm⟩
        change alg1Policy isProse (K := K) (L := L) hB0 ⟨m, hm⟩
          (fun u ↦ (xP ⟨u.val, u.isLt⟩, bbpOutput sL (xP ⟨u.val, u.isLt⟩).1)) = _
        simp only [alg1Policy, hfold, hr_alg]
        split_ifs with h_cond
        · rfl
        · exact absurd ⟨hrCand, hrB⟩ h_cond
      refine ⟨fun x hx hpx ↦ ?_, ?_⟩
      · have hxP : matchOutputs sL sE m yLP yEP (Fin.init x) := fun u ↦ by
          simpa [yLP, yEP, Fin.init] using hx u.castSucc
        obtain ⟨hrCand, hrB, hPeq, hsm⟩ := hstep_match (Fin.init x) hxP
          (fun h0 ↦ hpx (by
            change prefixProd P sL sE m (Nat.le_of_lt hm) (Fin.init x) * _ = 0
            rw [h0, zero_mul]))
        have hmem := uniformSubsetPMF_ne_zero (fun h0 ↦ hpx (by
          change prefixProd P sL sE m (Nat.le_of_lt hm) (Fin.init x) *
            P ⟨m, hm⟩ _ (x (Fin.last m)) = 0; rw [hPeq, h0, mul_zero]))
        rw [Finset.mem_powersetCard] at hmem
        have hfold_succ : foldAlg1 isProse K B (m + 1) (fun u ↦ (x u, yL u)) =
            stepAlg1 isProse (cSched m) m (foldAlg1 isProse K B m (fun u ↦ (Fin.init x u, yLP u)))
              (supportOfBBP (x (Fin.last m)).1) yLL := by
          simp only [foldAlg1, hc_m]; congr 1
        rw [hfold_succ]
        exact stateMatches_step isProse (cSched m) m _ sL sE hsm rfl hmem.1 hmem.2
          (by simpa [supportOfBBP, bbpOutput_def] using (hx (Fin.last m)).1)
          (by simpa [supportOfBBP, bbpOutput_def] using (hx (Fin.last m)).2)
      · rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type, Finset.sum_comm]
        have hinner : ∀ xP : Fin m → AllowedInput K B,
            (∑ xLast : AllowedInput K B,
              if matchOutputs sL sE (m + 1) yL yE (e (xLast, xP)) then
                prefixProd P sL sE (m + 1) hm (e (xLast, xP)) else 0) =
            (if matchOutputs sL sE m yLP yEP xP then
              prefixProd P sL sE m (Nat.le_of_lt hm) xP else 0) *
              ENNReal.ofReal ((absStep isProse (cSched m) m (decide (sL = sE))
                abP.1 yLL yEL).2 : ℝ) := by
          intro xP
          have hinit : ∀ xLast, Fin.init (e (xLast, xP)) = xP := fun _ ↦ Fin.init_snoc _ _
          have hlast : ∀ xLast, e (xLast, xP) (Fin.last m) = xLast :=
            fun _ ↦ by dsimp [e]; exact Fin.snoc_last _ _
          have hm_iff : ∀ xLast, matchOutputs sL sE (m + 1) yL yE (e (xLast, xP)) ↔
              matchOutputs sL sE m yLP yEP xP ∧
                (bbpOutput sL xLast.1 = yLL ∧ bbpOutput sE xLast.1 = yEL) := fun xLast ↦ by
            simp only [matchOutputs, Fin.forall_fin_succ', e, Fin.snocEquiv_apply,
              Fin.snoc_castSucc, Fin.snoc_last, yLP, yEP, yLL, yEL, Fin.init]
          by_cases hxP : matchOutputs sL sE m yLP yEP xP
          · simp only [hxP, ite_true]
            by_cases hpx : prefixProd P sL sE m (Nat.le_of_lt hm) xP = 0
            · simp [prefixProd, hinit, hpx]
            · obtain ⟨hrCand, hrB, hPeq, hsm⟩ := hstep_match xP hxP hpx
              have hsum_last : (∑ xLast : AllowedInput K B,
                  if matchOutputs sL sE (m + 1) yL yE (e (xLast, xP)) then
                    prefixProd P sL sE (m + 1) hm (e (xLast, xP)) else 0) =
                  prefixProd P sL sE m (Nat.le_of_lt hm) xP *
                    ∑ xLast : AllowedInput K B,
                      if bbpOutput sL xLast.1 = yLL ∧ bbpOutput sE xLast.1 = yEL then
                        uniformSubsetPMF _ _ hrCand hrB xLast else 0 := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun xLast _ ↦ ?_
                simp only [hm_iff, hxP, true_and, prefixProd, hinit, hlast, hPeq]
                split_ifs <;> simp
              rw [hsum_last, sum_uniformSubsetPMF_filter, hsm.1, hsm.2.1, hsm.2.2.1]
              congr 1
              set r := alg1StepCountNat (cSched m) m abP.1.seenOne abP.1.rFirst abP.1.firstStep
              have hch_pos : (0 : ℝ) < (abP.1.size.choose r : ℝ) := by
                exact_mod_cast Nat.choose_pos (by rw [← hsm.1]; exact hrCand)
              simp only [absStep, Rat.cast_div, Rat.cast_natCast]
              rw [div_eq_mul_inv, ENNReal.ofReal_mul (Nat.cast_nonneg _),
                ENNReal.ofReal_inv_of_pos hch_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
          · simp only [hxP, ite_false, zero_mul]
            exact Finset.sum_eq_zero fun xLast _ ↦ by
              have : ¬ matchOutputs sL sE (m + 1) yL yE (e (xLast, xP)) := by
                rw [hm_iff]; exact fun h ↦ hxP h.1
              simp [this]
        rw [Finset.sum_congr rfl fun xP _ ↦ hinner xP, ← Finset.sum_mul]
        dsimp only [P]
        rw [ih.2, ← ENNReal.ofReal_mul (by exact_mod_cast (hsum_leg.2 yEP).1)]
        simp only [absRun, yLP, yEP, yLL, yEL, abP, Rat.cast_mul]

private lemma prefixCondEntropy_eq {K L : ℕ} {B : ℝ}
    (μ : Measure (Fin K × Fin K × (Fin L → AllowedInput K B))) [IsProbabilityMeasure μ]
    (sel : Fin K × Fin K × (Fin L → AllowedInput K B) → Fin K)
    (c : ℝ) (hc_nn : 0 ≤ c) (q : ∀ m : ℕ, (Fin m → Bool) → ℚ)
    (hq_nn : ∀ m ≤ L, ∀ y, 0 ≤ q m y)
    (hmarg : ∀ (m : ℕ) (hm : m ≤ L) (s : Fin K) (y : Fin m → Bool),
      μ {st | sel st = s ∧ ∀ u : Fin m,
        bbpOutput (sel st) (st.2.2 ⟨u.val, u.isLt.trans_le hm⟩).1 = y u} =
        ENNReal.ofReal (c * (q m y : ℝ))) :
    (∑ j : Fin L, bitCondEntropyRV (fun st ↦ bbpOutput (sel st) (st.2.2 j).1)
      (fun st ↦ (sel st, fun u : Fin j.val ↦
        bbpOutput (sel st) (st.2.2 ⟨u.val, u.isLt.trans j.isLt⟩).1)) μ) =
      ∑ j : Fin L, (K : ℝ) * c * ∑ y : Fin j.val → Bool, (q j.val y : ℝ) *
        Real.qaryEntropyBase 2
          ((q (j.val + 1) (Fin.snoc y true) : ℝ) / (q j.val y : ℝ)) := by
  classical
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let U := fun st : Fin K × Fin K × (Fin L → AllowedInput K B) ↦ bbpOutput (sel st) (st.2.2 j).1
  let V := fun st : Fin K × Fin K × (Fin L → AllowedInput K B) ↦
    (sel st, fun u : Fin j.val ↦ bbpOutput (sel st) (st.2.2 ⟨u.val, u.isLt.trans j.isLt⟩).1)
  rw [bitCondEntropyRV_bool_eq U V μ Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable, Fintype.sum_prod_type]
  have hV : ∀ s y, (μ.map V).real {(s, y)} = c * (q j.val y : ℝ) := fun s y ↦ by
    have hpre : V ⁻¹' {(s, y)} = {st | sel st = s ∧ ∀ u : Fin j.val,
        bbpOutput (sel st) (st.2.2 ⟨u.val, u.isLt.trans j.isLt⟩).1 = y u} := by
      ext st; simp [V, Prod.ext_iff, funext_iff]
    rw [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _), hpre,
      hmarg j.val (Nat.le_of_lt j.isLt) s y,
      ENNReal.toReal_ofReal (mul_nonneg hc_nn (by exact_mod_cast hq_nn j.val j.isLt.le y))]
  have hUV : ∀ s y, (μ.map fun st ↦ (U st, V st)).real {(true, (s, y))} =
      c * (q (j.val + 1) (Fin.snoc y true) : ℝ) := fun s y ↦ by
    have hpre : (fun st ↦ (U st, V st)) ⁻¹' {(true, (s, y))} = {st | sel st = s ∧
        ∀ u : Fin (j.val + 1),
          bbpOutput (sel st) (st.2.2 ⟨u.val, u.isLt.trans_le j.isLt⟩).1 =
            Fin.snoc (α := fun _ ↦ Bool) y true u} := by
      ext st
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, Prod.ext_iff,
        Fin.forall_fin_succ', Fin.snoc_castSucc, Fin.snoc_last, funext_iff, U, V]
      tauto
    rw [Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _), hpre,
      hmarg (j.val + 1) j.isLt s (Fin.snoc y true),
      ENNReal.toReal_ofReal (mul_nonneg hc_nn (by exact_mod_cast hq_nn (j.val + 1) j.isLt _))]
  simp_rw [hV, hUV]
  rcases hc_nn.eq_or_lt with h0 | hc_pos
  · simp [← h0]
  · simp_rw [mul_div_mul_left _ _ hc_pos.ne']
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc]

private lemma blockJointPMF_match_sum (isProse : Bool) {K L B_nat : ℕ} (hK2 : 2 ≤ K)
    {B : ℝ} (hB_eq : B = (B_nat : ℝ)) (hB0 : 0 ≤ B)
    (cSched : ℕ → ℕ) (hc : ∀ j < L, Nat.floor (beamCount K B j) = cSched j)
    (hvalid : legitStepsValid isProse K L B_nat cSched)
    {m : ℕ} (hm : m ≤ L) (sL sE : Fin K) (yL yE : Fin m → Bool) :
    (∑ x : Fin L → AllowedInput K B,
      if matchOutputs sL sE m yL yE (fun u ↦ x ⟨u.val, u.isLt.trans_le hm⟩) then
        blockJointPMF (by omega : 0 < K)
          (embedLegit (alg1Policy isProse (K := K) (L := L) hB0)) (sL, sE, x)
      else 0) =
      (K : ℝ≥0∞)⁻¹ * (K : ℝ≥0∞)⁻¹ *
        ENNReal.ofReal ((absRun isProse K cSched (decide (sL = sE)) m yL yE).2 : ℝ) := by
  classical
  let P := embedLegit (alg1Policy isProse (K := K) (L := L) hB0)
  let g : (Fin m → AllowedInput K B) → ℝ≥0∞ := fun x ↦ if matchOutputs sL sE m yL yE x then 1 else 0
  have hrew : (∑ x : Fin L → AllowedInput K B,
      if matchOutputs sL sE m yL yE (fun u ↦ x ⟨u.val, u.isLt.trans_le hm⟩) then
        blockJointPMF (by omega) P (sL, sE, x) else 0) =
      (K : ℝ≥0∞)⁻¹ * (K : ℝ≥0∞)⁻¹ *
        ∑ x : Fin m → AllowedInput K B, g x * prefixProd P sL sE m hm x := by
    rw [← sum_prefixProd_le P sL sE m L le_rfl hm g, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hpp : prefixProd P sL sE L le_rfl x =
        ∏ j : Fin L, P j (blockHistory sL sE x j) (x j) := prefixProd_eq_prod P sL sE L le_rfl x
    rw [blockJointPMF_apply, ← hpp]; dsimp [g]; split_ifs <;> simp [mul_assoc]
  rw [hrew, show (∑ x : Fin m → AllowedInput K B, g x * prefixProd P sL sE m hm x) =
      ∑ x : Fin m → AllowedInput K B,
        if matchOutputs sL sE m yL yE x then prefixProd P sL sE m hm x else 0 from
      Finset.sum_congr rfl fun x _ ↦ by dsimp [g]; split_ifs <;> simp,
    (sum_prefix_alg1 isProse hK2 hB_eq hB0 cSched hc hvalid sL sE m hm yL yE).2]

private lemma blockLegitEntropy_alg1 (isProse : Bool) {K L B_nat : ℕ} (hK2 : 2 ≤ K)
    {B : ℝ} (hB_eq : B = (B_nat : ℝ)) (hB0 : 0 ≤ B)
    (cSched : ℕ → ℕ) (hc : ∀ j < L, Nat.floor (beamCount K B j) = cSched j)
    (hvalid : legitStepsValid isProse K L B_nat cSched) :
    blockLegitEntropy (by omega : 0 < K) (embedLegit (alg1Policy isProse (K := K) (L := L) hB0)) =
      ∑ j : Fin L, ∑ yL : Fin j.val → Bool,
        ((absRun isProse K cSched true j.val yL yL).2 : ℝ) *
          Real.qaryEntropyBase 2
            (((absRun isProse K cSched true (j.val + 1) (Fin.snoc yL true)
              (Fin.snoc yL true)).2 : ℝ) /
             ((absRun isProse K cSched true j.val yL yL).2 : ℝ)) := by
  classical
  have hK : 0 < K := by omega
  let P := embedLegit (alg1Policy isProse (K := K) (L := L) hB0)
  rw [blockLegitEntropy_def]; dsimp only
  have hq_nn : ∀ m ≤ L, ∀ y, 0 ≤ (absRun isProse K cSched true m y y).2 := fun m hm y ↦
    ((sum_absRun_eq_legit isProse hK2 cSched hvalid true m hm y).2 y).1
  have hmarg : ∀ (m : ℕ) (hm : m ≤ L) (sL : Fin K) (yL : Fin m → Bool),
      (blockJointPMF hK P).toMeasure {st | st.1 = sL ∧ ∀ u : Fin m,
        bbpOutput st.1 (st.2.2 ⟨u.val, u.isLt.trans_le hm⟩).1 = yL u} =
        ENNReal.ofReal ((K : ℝ)⁻¹ * ((absRun isProse K cSched true m yL yL).2 : ℝ)) := by
    intro m hm sL yL
    rw [PMF.toMeasure_apply_fintype, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, Set.indicator_apply, Set.mem_ofPred_eq]
    rw [Finset.sum_eq_single sL _ (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    · trans ∑ _sE : Fin K, (K : ℝ≥0∞)⁻¹ * (K : ℝ≥0∞)⁻¹ *
          ENNReal.ofReal ((absRun isProse K cSched true m yL yL).2 : ℝ)
      · refine Finset.sum_congr rfl fun sE _ ↦ ?_
        trans ∑ x : Fin L → AllowedInput K B, ∑ yE : Fin m → Bool,
            if matchOutputs sL sE m yL yE (fun u ↦ x ⟨u.val, u.isLt.trans_le hm⟩) then
              blockJointPMF hK P (sL, sE, x) else 0
        · refine Finset.sum_congr rfl fun x _ ↦ ?_
          split_ifs with hx
          · rw [Finset.sum_eq_single
                (fun u : Fin m ↦ bbpOutput sE (x ⟨u.val, u.isLt.trans_le hm⟩).1)]
            · simp [hx.2, matchOutputs]
            · intro yE _ hne; simp [show ¬ matchOutputs sL sE m yL yE _ from
                fun hm' ↦ hne (funext fun u ↦ (hm' u).2.symm)]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          · exact (Finset.sum_eq_zero fun yE _ ↦ by
              simp [show ¬ matchOutputs sL sE m yL yE _ from
                fun hm' ↦ hx ⟨rfl, fun u ↦ (hm' u).1⟩]).symm
        · rw [Finset.sum_comm]; dsimp only [P]
          simp_rw [blockJointPMF_match_sum isProse hK2 hB_eq hB0 cSched hc hvalid hm sL sE yL _]
          have hleg := sum_absRun_eq_legit isProse hK2 cSched hvalid (decide (sL = sE)) m hm yL
          rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg
            (fun yE _ ↦ by exact_mod_cast (hleg.2 yE).1)]
          congr 2; exact_mod_cast hleg.1
      · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc]
        rw [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hK.ne') (ENNReal.natCast_ne_top _),
          one_mul, ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
          ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hK), ENNReal.ofReal_natCast]
    · exact fun sL' _ hsL' ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [hsL']
  have heq := prefixCondEntropy_eq (blockJointPMF hK P).toMeasure Prod.fst (K : ℝ)⁻¹
    (inv_nonneg.2 (Nat.cast_nonneg _)) (fun m yL ↦ (absRun isProse K cSched true m yL yL).2)
    hq_nn hmarg
  dsimp only [P] at heq
  rw [heq]; simp [mul_inv_cancel₀ ((Nat.cast_ne_zero (R := ℝ)).mpr hK.ne')]

private lemma evePrefixProb_alg1 (isProse : Bool) {K L B_nat : ℕ} (hK2 : 2 ≤ K)
    {B : ℝ} (hB_eq : B = (B_nat : ℝ)) (hB0 : 0 ≤ B)
    (cSched : ℕ → ℕ) (hc : ∀ j < L, Nat.floor (beamCount K B j) = cSched j)
    (hvalid : legitStepsValid isProse K L B_nat cSched)
    {m : ℕ} (hm : m ≤ L) (sE : Fin K) (yE : Fin m → Bool) :
    (blockJointPMF (by omega : 0 < K)
      (embedLegit (alg1Policy isProse (K := K) (L := L) hB0))).toMeasure
      {st | st.2.1 = sE ∧ ∀ u : Fin m,
        bbpOutput st.2.1 (st.2.2 ⟨u.val, u.isLt.trans_le hm⟩).1 = yE u} =
      ENNReal.ofReal (((K ^ 2 : ℕ) : ℝ)⁻¹ * (eveMarginal isProse K cSched m yE : ℝ)) := by
  classical
  have hK : 0 < K := by omega
  let P := embedLegit (alg1Policy isProse (K := K) (L := L) hB0)
  rw [PMF.toMeasure_apply_fintype, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Set.indicator_apply, Set.mem_ofPred_eq]
  trans ∑ sL : Fin K, (K : ℝ≥0∞)⁻¹ * (K : ℝ≥0∞)⁻¹ * ENNReal.ofReal
      (∑ yL : Fin m → Bool, ((absRun isProse K cSched (decide (sL = sE)) m yL yE).2 : ℝ))
  · refine Finset.sum_congr rfl fun sL _ ↦ ?_
    rw [Finset.sum_eq_single sE _ (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    · trans ∑ x : Fin L → AllowedInput K B, ∑ yL : Fin m → Bool,
          if matchOutputs sL sE m yL yE (fun u ↦ x ⟨u.val, u.isLt.trans_le hm⟩) then
            blockJointPMF hK P (sL, sE, x) else 0
      · refine Finset.sum_congr rfl fun x _ ↦ ?_
        split_ifs with hx
        · rw [Finset.sum_eq_single
              (fun u : Fin m ↦ bbpOutput sL (x ⟨u.val, u.isLt.trans_le hm⟩).1)]
          · simp [P, hx.2, matchOutputs]
          · intro yL _ hne; simp [show ¬ matchOutputs sL sE m yL yE _ from
              fun hm' ↦ hne (funext fun u ↦ (hm' u).1.symm)]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        · exact (Finset.sum_eq_zero fun yL _ ↦ by
            simp [show ¬ matchOutputs sL sE m yL yE _ from
              fun hm' ↦ hx ⟨rfl, fun u ↦ (hm' u).2⟩]).symm
      · rw [Finset.sum_comm]; dsimp only [P]
        simp_rw [blockJointPMF_match_sum isProse hK2 hB_eq hB0 cSched hc hvalid hm sL sE _ yE]
        rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg (fun yL _ ↦ by
          exact_mod_cast ((sum_absRun_eq_legit isProse hK2 cSched hvalid
            (decide (sL = sE)) m hm yL).2 yE).1)]
    · exact fun sE' _ hsE' ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hsE']
  rw [← Finset.mul_sum]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ sE), decide_eq_true_eq.mpr rfl]
  have herase : ∀ sL ∈ Finset.univ.erase sE, ENNReal.ofReal (∑ yL : Fin m → Bool,
      ((absRun isProse K cSched (decide (sL = sE)) m yL yE).2 : ℝ)) =
      ENNReal.ofReal (∑ yL : Fin m → Bool,
        ((absRun isProse K cSched false m yL yE).2 : ℝ)) := fun sL hsL ↦ by
    simp [(Finset.mem_erase.mp hsL).1]
  rw [Finset.sum_congr rfl herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ sE),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnn : ∀ b, 0 ≤ ∑ yL : Fin m → Bool, ((absRun isProse K cSched b m yL yE).2 : ℝ) :=
    fun b ↦ Finset.sum_nonneg fun yL _ ↦ by
      exact_mod_cast ((sum_absRun_eq_legit isProse hK2 cSched hvalid b m hm yL).2 yE).1
  rw [← ENNReal.ofReal_natCast (K - 1), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_add (hnn true) (mul_nonneg (Nat.cast_nonneg _) (hnn false)),
    ENNReal.ofReal_mul (inv_nonneg.2 (Nat.cast_nonneg _)),
    ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < (K ^ 2 : ℕ)),
    ENNReal.ofReal_natCast, Nat.cast_pow, pow_two,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.2 hK.ne')) (Or.inl (ENNReal.natCast_ne_top _))]
  congr 1; simp [eveMarginal]

private lemma blockEveEntropy_alg1 (isProse : Bool) {K L B_nat : ℕ} (hK2 : 2 ≤ K)
    {B : ℝ} (hB_eq : B = (B_nat : ℝ)) (hB0 : 0 ≤ B)
    (cSched : ℕ → ℕ) (hc : ∀ j < L, Nat.floor (beamCount K B j) = cSched j)
    (hvalid : legitStepsValid isProse K L B_nat cSched) :
    blockEveEntropy (by omega : 0 < K) (embedLegit (alg1Policy isProse (K := K) (L := L) hB0)) =
      ∑ j : Fin L, (K : ℝ)⁻¹ * ∑ yE : Fin j.val → Bool,
        (eveMarginal isProse K cSched j.val yE : ℝ) *
          Real.qaryEntropyBase 2
            ((eveMarginal isProse K cSched (j.val + 1) (Fin.snoc yE true) : ℝ) /
             (eveMarginal isProse K cSched j.val yE : ℝ)) := by
  have hK : 0 < K := by omega
  have hq_nn : ∀ m ≤ L, ∀ yE, 0 ≤ eveMarginal isProse K cSched m yE := fun m hm yE ↦
    add_nonneg (Finset.sum_nonneg fun yL _ ↦
        ((sum_absRun_eq_legit isProse hK2 cSched hvalid true m hm yL).2 yE).1)
      (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun yL _ ↦
        ((sum_absRun_eq_legit isProse hK2 cSched hvalid false m hm yL).2 yE).1))
  rw [blockEveEntropy_def, prefixCondEntropy_eq (blockJointPMF hK _).toMeasure (·.2.1)
    ((K ^ 2 : ℕ) : ℝ)⁻¹ (inv_nonneg.2 (Nat.cast_nonneg _)) (eveMarginal isProse K cSched) hq_nn
    (fun m hm sE yE ↦ evePrefixProb_alg1 isProse hK2 hB_eq hB0 cSched hc hvalid hm sE yE)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Nat.cast_pow, pow_two, mul_inv, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hK.ne'),
    one_mul]

/-! ### Exact Evaluations and Refutations at `(16, 4, 4)` and `(8, 3, 4)` -/

private lemma qary_quarter_third :
    Real.qaryEntropyBase 2 (1 / 4) + (3 / 4) * Real.qaryEntropyBase 2 (1 / 3) = 3 / 2 := by
  rw [Real.qaryEntropyBase_eq_logb, Real.qaryEntropyBase_eq_logb]
  norm_num [Real.logb_one]
  have h4 : Real.logb 2 (1 / 4 : ℝ) = -2 := by
    rw [one_div, Real.logb_inv, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]; norm_num
  have h34 : Real.logb 2 (3 / 4 : ℝ) = Real.logb 2 3 - 2 := by
    rw [Real.logb_div (by norm_num) (by norm_num),
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]; norm_num
  have h13 : Real.logb 2 (1 / 3 : ℝ) = -Real.logb 2 3 := by rw [one_div, Real.logb_inv]
  have h23 : Real.logb 2 (2 / 3 : ℝ) = 1 - Real.logb 2 3 := by
    rw [Real.logb_div (by norm_num) (by norm_num), Real.logb_self_eq_one (by norm_num)]
  rw [h4, h34, h13, h23]; ring

private lemma qary_concave_scale {a x : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    a * Real.qaryEntropyBase 2 x ≤ Real.qaryEntropyBase 2 (a * x) := by
  have hc := (Real.strictConcaveOn_qaryEntropyBase (q := 2) (by decide)).concaveOn.2
    ⟨hx0, hx1⟩ ⟨le_rfl, zero_le_one⟩ ha0 (sub_nonneg.2 ha1) (add_sub_cancel a 1)
  simpa [smul_eq_mul, Real.qaryEntropyBase_zero] using hc

private lemma sum_fin_bool_succ {α : Type*} [AddCommMonoid α] {n : ℕ}
    (f : (Fin (n + 1) → Bool) → α) :
    (∑ y : Fin (n + 1) → Bool, f y) =
      ∑ y : Fin n → Bool, (f (Fin.snoc y false) + f (Fin.snoc y true)) := by
  rw [← Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (n + 1) ↦ Bool)) _ _ (fun _ ↦ rfl),
    Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Fintype.sum_bool, Fin.snocEquiv_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ add_comm _ _

private lemma sum_fin_bool_zero {α : Type*} [AddCommMonoid α] (f : (Fin 0 → Bool) → α) :
    (∑ y : Fin 0 → Bool, f y) = f Fin.elim0 := by
  rw [Fintype.sum_unique]; congr 1

private lemma forall_fin_bool_succ {n : ℕ} {P : (Fin (n + 1) → Bool) → Prop} :
    (∀ y, P y) ↔ ∀ y : Fin n → Bool, P (Fin.snoc y false) ∧ P (Fin.snoc y true) := by
  refine ⟨fun h y ↦ ⟨h _, h _⟩, fun h y ↦ ?_⟩
  rw [← Fin.snoc_init_self y]
  cases y (Fin.last n); exacts [(h (Fin.init y)).1, (h (Fin.init y)).2]

private lemma forall_fin_bool_zero {P : (Fin 0 → Bool) → Prop} : (∀ y, P y) ↔ P Fin.elim0 :=
  ⟨fun h ↦ h _, fun h y ↦ Subsingleton.elim y Fin.elim0 ▸ h⟩

private lemma absRun_snoc (isProse : Bool) (K : ℕ) (cSched : ℕ → ℕ) (eqSE : Bool)
    {m : ℕ} (yL yE : Fin m → Bool) (bL bE : Bool) :
    absRun isProse K cSched eqSE (m + 1) (Fin.snoc yL bL) (Fin.snoc yE bE) =
      let prev := absRun isProse K cSched eqSE m yL yE
      let res := absStep isProse (cSched m) m eqSE prev.1 bL bE
      (res.1, prev.2 * res.2) := by simp [absRun, Fin.init_snoc, Fin.snoc_last]

private def cSched_16_4_4 (j : ℕ) : ℕ := if j < 3 then 4 else 2
private def cSched_8_3_4 : ℕ → ℕ | 0 => 4 | 1 => 2 | _ => 1

private lemma hc_16_4_4 : ∀ j < 4, Nat.floor (beamCount 16 4 j) = cSched_16_4_4 j := fun j hj ↦ by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
    norm_num [beamCount_def, cSched_16_4_4]

private lemma hc_8_3_4 : ∀ j < 3, Nat.floor (beamCount 8 4 j) = cSched_8_3_4 j := fun j hj ↦ by
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
    norm_num [beamCount_def, cSched_8_3_4]

private lemma valid_16_4_4 (isProse : Bool) : legitStepsValid isProse 16 4 4 cSched_16_4_4 := by
  intro m yL _
  have hpure : ∀ (b : Bool) (m' : Fin 4) (y' : Fin m'.val → Bool),
      let st := (absRun b 16 cSched_16_4_4 true m'.val y' y').1
      let r := alg1StepCountNat (cSched_16_4_4 m'.val) m'.val st.seenOne st.rFirst st.firstStep
      r ≤ st.size ∧ r ≤ 4 := by
    intro b m'
    fin_cases m' <;> simp only [forall_fin_bool_succ, forall_fin_bool_zero, absRun_snoc] <;>
      cases b <;> decide
  exact hpure isProse m yL

private lemma valid_8_3_4 (isProse : Bool) : legitStepsValid isProse 8 3 4 cSched_8_3_4 := by
  intro m yL _
  have hpure : ∀ (b : Bool) (m' : Fin 3) (y' : Fin m'.val → Bool),
      let st := (absRun b 8 cSched_8_3_4 true m'.val y' y').1
      let r := alg1StepCountNat (cSched_8_3_4 m'.val) m'.val st.seenOne st.rFirst st.firstStep
      r ≤ st.size ∧ r ≤ 4 := by
    intro b m'
    fin_cases m' <;> simp only [forall_fin_bool_succ, forall_fin_bool_zero, absRun_snoc] <;>
      cases b <;> decide
  exact hpure isProse m yL

/-- Exact value `outerBound 16 4 4 = 15 / 16`. -/
theorem outerBound_16_4_4 : outerBound 16 4 4 = 15 / 16 := by
  rw [outerBound_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  norm_num [outerBoundTerm_def, beamCount_def, Real.qaryEntropyBase_two_half]
  linarith [qary_quarter_third]

/-- Prose Algorithm 1 achieves main-channel entropy rate `7 / 8` at `(16, 4, 4)`. -/
theorem alg1Prose_16_4_4_main_eq :
    blockLegitEntropy (by omega) (embedLegit alg1Prose_16_4_4) / 4 = 7 / 8 := by
  rw [alg1Prose_16_4_4, alg1Prose_def, blockLegitEntropy_alg1 true (by omega) rfl (by norm_num)
    cSched_16_4_4 hc_16_4_4 (valid_16_4_4 true), Fin.sum_univ_four]
  simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.mod_succ, Nat.reduceAdd,
    sum_fin_bool_succ, sum_fin_bool_zero, absRun_snoc]
  simp only [absRun, absStep, countSubset, countSubset1, alg1StepCountNat, cSched_16_4_4]
  norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ,
    Nat.descFactorial_zero, Real.qaryEntropyBase_zero, Real.qaryEntropyBase_one,
    Real.qaryEntropyBase_two_half]
  linarith [qary_quarter_third]

/-- **Refutation of `main.tex:467` (prose Algorithm 1)**: `alg1Prose_16_4_4` achieves strictly
smaller legitimate entropy rate than `outerBound 16 4 4`. -/
theorem alg1Prose_16_4_4_lt_outerBound :
    blockLegitEntropy (by omega) (embedLegit alg1Prose_16_4_4) / 4 < outerBound 16 4 4 := by
  rw [alg1Prose_16_4_4_main_eq, outerBound_16_4_4]; norm_num

private lemma legitQ_succ_add (isProse : Bool) {K L B_nat : ℕ} (hK2 : 2 ≤ K)
    (cSched : ℕ → ℕ) (hvalid : legitStepsValid isProse K L B_nat cSched)
    {m : ℕ} (hm : m < L) (yL : Fin m → Bool) :
    (absRun isProse K cSched true (m + 1) (Fin.snoc yL false) (Fin.snoc yL false)).2 +
      (absRun isProse K cSched true (m + 1) (Fin.snoc yL true) (Fin.snoc yL true)).2 =
      (absRun isProse K cSched true m yL yL).2 := by
  have hsum_leg := sum_absRun_eq_legit isProse hK2 cSched hvalid true m hm.le yL
  by_cases h0 : (absRun isProse K cSched true m yL yL).2 = 0
  · simp [absRun_snoc, h0]
  · have hv := (hsum_leg.2 yL).2 h0
    have hstep := hvalid ⟨m, hm⟩ yL (lt_of_le_of_ne (hsum_leg.2 yL).1 (Ne.symm h0))
    dsimp only at hstep
    set st := (absRun isProse K cSched true m yL yL).1
    set r := alg1StepCountNat (cSched m) m st.seenOne st.rFirst st.firstStep
    have hpos : (0 : ℚ) < (st.size.choose r : ℚ) := by exact_mod_cast Nat.choose_pos hstep.1
    simp only [absRun_snoc, absStep, countSubset, ite_true]
    rw [← mul_add, ← add_div, ← Nat.cast_add, countSubset1_add _ _ _ hv.1, div_self hpos.ne',
      mul_one]

private lemma legitQ_sum_eq_one (isProse : Bool) {K L B_nat : ℕ} (hK2 : 2 ≤ K)
    (cSched : ℕ → ℕ) (hvalid : legitStepsValid isProse K L B_nat cSched) :
    ∀ m : ℕ, m ≤ L → ∑ yL : Fin m → Bool, (absRun isProse K cSched true m yL yL).2 = 1
  | 0, _ => by simp [absRun]
  | m + 1, hm => by
      simp_rw [sum_fin_bool_succ, legitQ_succ_add isProse hK2 cSched hvalid hm]
      exact legitQ_sum_eq_one isProse hK2 cSched hvalid m (Nat.le_of_lt hm)

/-- **Refutation of `main.tex:467` (literal pseudocode Algorithm 1)**: `alg1Literal_16_4_4`
achieves strictly smaller legitimate entropy rate than `outerBound 16 4 4`. -/
theorem alg1Literal_16_4_4_lt_outerBound :
    blockLegitEntropy (by omega) (embedLegit alg1Literal_16_4_4) / 4 < outerBound 16 4 4 := by
  rw [alg1Literal_16_4_4, alg1Literal_def, blockLegitEntropy_alg1 false (by omega) rfl (by norm_num)
    cSched_16_4_4 hc_16_4_4 (valid_16_4_4 false), outerBound_16_4_4, Fin.sum_univ_four]
  simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.reduceMod, Nat.reduceAdd]
  let q := fun m yL ↦ (absRun false 16 cSched_16_4_4 true m yL yL).2
  have hq_nn : ∀ {m : ℕ}, m ≤ 4 → ∀ y, 0 ≤ (q m y : ℝ) := fun hm y ↦ by
    exact_mod_cast ((sum_absRun_eq_legit false (by omega) cSched_16_4_4 (valid_16_4_4 false)
      true _ hm y).2 y).1
  have hterm_le : ∀ {m : ℕ} (hm : m < 4) (yL : Fin m → Bool), (q m yL : ℝ) *
      Real.qaryEntropyBase 2 ((q (m + 1) (Fin.snoc yL true) : ℝ) / (q m yL : ℝ)) ≤
      (q m yL : ℝ) := fun {m} hm yL ↦ by
    have h0 := hq_nn hm.le yL
    have h1 := hq_nn hm (Fin.snoc yL true)
    have h0f := hq_nn hm (Fin.snoc yL false)
    have hadd : (q (m + 1) (Fin.snoc yL false) : ℝ) + (q (m + 1) (Fin.snoc yL true) : ℝ) =
        (q m yL : ℝ) := by
      exact_mod_cast legitQ_succ_add false (by omega) cSched_16_4_4 (valid_16_4_4 false) hm yL
    by_cases hqz : (q m yL : ℝ) = 0
    · simp [hqz]
    · have hpos : 0 < (q m yL : ℝ) := lt_of_le_of_ne h0 (Ne.symm hqz)
      exact mul_le_of_le_one_right h0 (Real.qaryEntropyBase_le_one (by decide)
        (div_nonneg h1 h0) ((div_le_one hpos).2 (by linarith)))
  have hs01 : (∑ yL : Fin 0 → Bool, (q 0 yL : ℝ) *
        Real.qaryEntropyBase 2 ((q 1 (Fin.snoc yL true) : ℝ) / (q 0 yL : ℝ))) +
      (∑ yL : Fin 1 → Bool, (q 1 yL : ℝ) *
        Real.qaryEntropyBase 2 ((q 2 (Fin.snoc yL true) : ℝ) / (q 1 yL : ℝ))) = 7 / 4 := by
    simp only [sum_fin_bool_succ, sum_fin_bool_zero, q, absRun_snoc]
    simp only [absRun, absStep, countSubset, countSubset1, alg1StepCountNat, cSched_16_4_4]
    norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ,
      Nat.descFactorial_zero, Real.qaryEntropyBase_two_half]
    linarith [qary_quarter_third]
  have hs2 : ∑ yL : Fin 2 → Bool, (q 2 yL : ℝ) *
      Real.qaryEntropyBase 2 ((q 3 (Fin.snoc yL true) : ℝ) / (q 2 yL : ℝ)) ≤ 1 := by
    calc _ ≤ ∑ yL : Fin 2 → Bool, (q 2 yL : ℝ) :=
          Finset.sum_le_sum fun yL _ ↦ hterm_le (by omega) yL
      _ = 1 := by
          exact_mod_cast
            legitQ_sum_eq_one false (by omega) cSched_16_4_4 (valid_16_4_4 false) 2 (by omega)
  let yB : Fin 3 → Bool := Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 true) false) false
  have hyB_val : q 3 yB = 1 / 16 ∧ q 4 (Fin.snoc yB true) = 1 / 16 := by
    simp only [q, yB, absRun_snoc]
    simp only [absRun, absStep, countSubset, countSubset1, alg1StepCountNat, cSched_16_4_4]
    norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ,
      Nat.descFactorial_zero]
  have hs3 : ∑ yL : Fin 3 → Bool, (q 3 yL : ℝ) *
      Real.qaryEntropyBase 2 ((q 4 (Fin.snoc yL true) : ℝ) / (q 3 yL : ℝ)) ≤ 15 / 16 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ yB)]
    have hzero : (q 3 yB : ℝ) * Real.qaryEntropyBase 2
        ((q 4 (Fin.snoc yB true) : ℝ) / (q 3 yB : ℝ)) = 0 := by
      rw [hyB_val.1, hyB_val.2]; norm_num [Real.qaryEntropyBase_one]
    have hrest : ∑ yL ∈ Finset.univ.erase yB, (q 3 yL : ℝ) *
        Real.qaryEntropyBase 2 ((q 4 (Fin.snoc yL true) : ℝ) / (q 3 yL : ℝ)) ≤
        ∑ yL ∈ Finset.univ.erase yB, (q 3 yL : ℝ) :=
      Finset.sum_le_sum fun yL _ ↦ hterm_le (by omega) yL
    have hsum_er : ∑ yL ∈ Finset.univ.erase yB, (q 3 yL : ℝ) = 15 / 16 := by
      have htot : (∑ yL : Fin 3 → Bool, (q 3 yL : ℝ)) = 1 := by
        exact_mod_cast
          legitQ_sum_eq_one false (by omega) cSched_16_4_4 (valid_16_4_4 false) 3 (by omega)
      have := Finset.add_sum_erase Finset.univ (fun yL : Fin 3 → Bool ↦ (q 3 yL : ℝ))
        (Finset.mem_univ yB)
      rw [htot, show (q 3 yB : ℝ) = 1 / 16 by rw [hyB_val.1]; norm_num] at this; linarith
    linarith
  dsimp only [q] at hs01 hs2 hs3
  linarith

private lemma claimedEve_8_3_4_eq :
    (∑ j ∈ Finset.range 3, claimedEveTerm 8 4 j) =
      1 + Real.qaryEntropyBase 2 (1 / 4) + (1 / 4) * Real.qaryEntropyBase 2 (1 / 8) +
        (1 / 8) * Real.qaryEntropyBase 2 (1 / 4) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [claimedEveTerm_def, beamCount_def, beamRem_zero, beamRem_succ]
  norm_num [Finset.Ico_eq_empty_of_le, Finset.Ico_self, Real.qaryEntropyBase_two_half]
  ring

private lemma alg1Prose_8_3_4_eve_eq :
    blockEveEntropy (by omega) (embedLegit alg1Prose_8_3_4) =
      1 + Real.qaryEntropyBase 2 (1 / 4) + (3 / 4) * Real.qaryEntropyBase 2 (1 / 12) +
        (1 / 4) * Real.qaryEntropyBase 2 (1 / 4) := by
  rw [alg1Prose_8_3_4, alg1Prose_def, blockEveEntropy_alg1 true (by omega) rfl (by norm_num)
    cSched_8_3_4 hc_8_3_4 (valid_8_3_4 true), Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, sum_fin_bool_succ, sum_fin_bool_zero,
    eveMarginal, absRun_snoc]
  simp only [absRun, absStep, countSubset, countSubset1, alg1StepCountNat, cSched_8_3_4]
  norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ,
    Nat.descFactorial_zero, Real.qaryEntropyBase_two_half]
  ring

private lemma alg1Literal_8_3_4_eve_eq :
    blockEveEntropy (by omega) (embedLegit alg1Literal_8_3_4) =
      1 + Real.qaryEntropyBase 2 (1 / 4) + (3 / 8) * Real.qaryEntropyBase 2 (1 / 12) +
        (1 / 8) * Real.qaryEntropyBase 2 (1 / 4) + (1 / 2) * Real.qaryEntropyBase 2 (1 / 8) := by
  rw [alg1Literal_8_3_4, alg1Literal_def, blockEveEntropy_alg1 false (by omega) rfl (by norm_num)
    cSched_8_3_4 hc_8_3_4 (valid_8_3_4 false), Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, sum_fin_bool_succ, sum_fin_bool_zero,
    eveMarginal, absRun_snoc]
  simp only [absRun, absStep, countSubset, countSubset1, alg1StepCountNat, cSched_8_3_4]
  norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ,
    Nat.descFactorial_zero, Real.qaryEntropyBase_two_half]
  ring

/-- **Refutation of Theorem 2 (`claimedEveTerm`) at `(8, 3, 4)` (prose Algorithm 1)**:
actual eavesdropper leakage strictly exceeds the claimed formula. -/
theorem alg1Prose_8_3_4_claimedEve_lt_actual :
    (∑ j ∈ Finset.range 3, claimedEveTerm 8 4 j) / 3 <
      blockEveEntropy (by omega) (embedLegit alg1Prose_8_3_4) / 3 := by
  rw [claimedEve_8_3_4_eq, alg1Prose_8_3_4_eve_eq]
  have h1 : (2 / 3 : ℝ) * Real.qaryEntropyBase 2 (1 / 8) ≤ Real.qaryEntropyBase 2 (1 / 12) := by
    have hc := qary_concave_scale (a := 2 / 3) (x := 1 / 8)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rwa [show (2 / 3 : ℝ) * (1 / 8) = 1 / 12 by norm_num] at hc
  linarith [(Real.qaryEntropyBase_pos (by decide) (by norm_num) (by norm_num) :
      0 < Real.qaryEntropyBase 2 (1 / 8)),
    (Real.qaryEntropyBase_nonneg 2 (by norm_num) (by norm_num) :
      0 ≤ Real.qaryEntropyBase 2 (1 / 4))]

/-- **Refutation of Theorem 2 (`claimedEveTerm`) at `(8, 3, 4)` (literal pseudocode Algorithm 1)**:
actual eavesdropper leakage strictly exceeds the claimed formula. -/
theorem alg1Literal_8_3_4_claimedEve_lt_actual :
    (∑ j ∈ Finset.range 3, claimedEveTerm 8 4 j) / 3 <
      blockEveEntropy (by omega) (embedLegit alg1Literal_8_3_4) / 3 := by
  rw [claimedEve_8_3_4_eq, alg1Literal_8_3_4_eve_eq]
  linarith [(Real.qaryEntropyBase_pos (by decide) (by norm_num) (by norm_num) :
      0 < Real.qaryEntropyBase 2 (1 / 8)),
    (Real.qaryEntropyBase_nonneg 2 (by norm_num) (by norm_num) :
      0 ≤ Real.qaryEntropyBase 2 (1 / 12))]

/-- **Refutation of Theorem 2 (`innerBound`) at `(8, 3, 4)`**: prose Algorithm 1 achieves
secrecy rate strictly below `innerBound 8 3 4`. -/
theorem alg1Prose_8_3_4_rate_lt_innerBound :
    blockLegitEntropy (by omega) (embedLegit alg1Prose_8_3_4) / 3 -
        blockEveEntropy (by omega) (embedLegit alg1Prose_8_3_4) / 3 <
      innerBound 8 3 4 := by
  have hmain : blockLegitEntropy (by omega) (embedLegit alg1Prose_8_3_4) / 3 = 1 := by
    rw [alg1Prose_8_3_4, alg1Prose_def, blockLegitEntropy_alg1 true (by omega) rfl (by norm_num)
      cSched_8_3_4 hc_8_3_4 (valid_8_3_4 true), Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, sum_fin_bool_succ, sum_fin_bool_zero,
      absRun_snoc]
    simp only [absRun, absStep, countSubset, countSubset1, alg1StepCountNat, cSched_8_3_4]
    norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ,
      Nat.descFactorial_zero, Real.qaryEntropyBase_two_half]
  have hout : outerBound 8 3 4 = 1 := by
    rw [outerBound_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [outerBoundTerm_def, beamCount_def, Real.qaryEntropyBase_two_half]
  have hlin : innerBound 8 3 4 =
      outerBound 8 3 4 - (∑ j ∈ Finset.range 3, claimedEveTerm 8 4 j) / 3 := by
    rw [innerBound_def, outerBound_def]; simp_rw [innerBoundTerm_def]
    rw [Finset.sum_sub_distrib, sub_div]; norm_num
  linarith [alg1Prose_8_3_4_claimedEve_lt_actual]

/-- **Refutation of `main.tex:503-505, 545-553` omission of eavesdropper history `(1, 0)`**:
at `(8, 3, 4)`, the conditional probability `P(Y_2^{(e)} = 1 | Y_0^{(e)} = 1, Y_1^{(e)} = 0)`
is strictly positive. -/
theorem alg1Prose_8_3_4_eve10_pos :
    0 < ((blockJointPMF (by omega) (embedLegit alg1Prose_8_3_4)).toMeasure).real
          {st | bbpOutput st.2.1 (st.2.2 0).1 = true ∧
                bbpOutput st.2.1 (st.2.2 1).1 = false ∧
                bbpOutput st.2.1 (st.2.2 2).1 = true} /
        ((blockJointPMF (by omega) (embedLegit alg1Prose_8_3_4)).toMeasure).real
          {st | bbpOutput st.2.1 (st.2.2 0).1 = true ∧
                bbpOutput st.2.1 (st.2.2 1).1 = false} := by
  have hm : ∀ {m : ℕ} (hm : m ≤ 3) (yE : Fin m → Bool),
      ((blockJointPMF (by omega : 0 < 8) (embedLegit alg1Prose_8_3_4)).toMeasure).real
        {st | ∀ u : Fin m, bbpOutput st.2.1 (st.2.2 ⟨u.val, u.isLt.trans_le hm⟩).1 = yE u} =
        (8 : ℝ)⁻¹ * (eveMarginal true 8 cSched_8_3_4 m yE : ℝ) := fun {m} hm yE ↦ by
    have hun : {st : Fin 8 × Fin 8 × (Fin 3 → AllowedInput 8 4) |
        ∀ u : Fin m, bbpOutput st.2.1 (st.2.2 ⟨u.val, u.isLt.trans_le hm⟩).1 = yE u} =
        ⋃ sE ∈ (Finset.univ : Finset (Fin 8)), {st | st.2.1 = sE ∧
          ∀ u : Fin m, bbpOutput st.2.1 (st.2.2 ⟨u.val, u.isLt.trans_le hm⟩).1 = yE u} := by
      ext st; simp
    rw [Measure.real, hun, MeasureTheory.measure_biUnion_finset]
    · simp_rw [alg1Prose_8_3_4, alg1Prose_def]
      rw [Finset.sum_congr rfl fun sE _ ↦
        evePrefixProb_alg1 true (by omega) rfl (by norm_num) cSched_8_3_4 hc_8_3_4
          (valid_8_3_4 true) hm sE yE]
      have hnn : ∀ b, 0 ≤ ∑ yL : Fin m → Bool, (absRun true 8 cSched_8_3_4 b m yL yE).2 :=
        fun b ↦ Finset.sum_nonneg fun yL _ ↦
          ((sum_absRun_eq_legit true (by omega) cSched_8_3_4
            (valid_8_3_4 true) b m hm yL).2 yE).1
      have heve_nn : 0 ≤ ((8 ^ 2 : ℕ) : ℝ)⁻¹ * (eveMarginal true 8 cSched_8_3_4 m yE : ℝ) :=
        mul_nonneg (inv_nonneg.2 (by norm_num))
          (by exact_mod_cast add_nonneg (hnn true) (mul_nonneg (by norm_num) (hnn false)))
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal heve_nn]
      norm_num; ring
    · exact fun _ _ _ _ hab ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hab (h1.1.symm.trans h2.1)
    · exact fun _ _ ↦ MeasurableSet.of_discrete
  let y2 : Fin 2 → Bool := Fin.snoc (Fin.snoc Fin.elim0 true) false
  let y3 : Fin 3 → Bool := Fin.snoc y2 true
  have hy2 : y2 0 = true ∧ y2 1 = false := by decide
  have hy3 : y3 0 = true ∧ y3 1 = false ∧ y3 2 = true := by decide
  have hs3 : {st : Fin 8 × Fin 8 × (Fin 3 → AllowedInput 8 4) |
      bbpOutput st.2.1 (st.2.2 0).1 = true ∧ bbpOutput st.2.1 (st.2.2 1).1 = false ∧
        bbpOutput st.2.1 (st.2.2 2).1 = true} =
      {st | ∀ u : Fin 3, bbpOutput st.2.1 (st.2.2 ⟨u.val, u.isLt⟩).1 = y3 u} := by
    ext st; simp only [Set.mem_ofPred_eq]; constructor
    · intro h u; fin_cases u; exacts [hy3.1 ▸ h.1, hy3.2.1 ▸ h.2.1, hy3.2.2 ▸ h.2.2]
    · intro h; exact ⟨hy3.1 ▸ h 0, hy3.2.1 ▸ h 1, hy3.2.2 ▸ h 2⟩
  have hs2 : {st : Fin 8 × Fin 8 × (Fin 3 → AllowedInput 8 4) |
      bbpOutput st.2.1 (st.2.2 0).1 = true ∧ bbpOutput st.2.1 (st.2.2 1).1 = false} =
      {st | ∀ u : Fin 2,
        bbpOutput st.2.1 (st.2.2 ⟨u.val, u.isLt.trans_le (by omega)⟩).1 = y2 u} := by
    ext st; simp only [Set.mem_ofPred_eq]; constructor
    · intro h u; fin_cases u; exacts [hy2.1 ▸ h.1, hy2.2 ▸ h.2]
    · intro h; exact ⟨hy2.1 ▸ h 0, hy2.2 ▸ h 1⟩
  rw [hs3, hs2, hm le_rfl y3, hm (by omega) y2]
  have hv3 : eveMarginal true 8 cSched_8_3_4 3 y3 = 1 / 4 := by
    simp only [eveMarginal, y3, y2, sum_fin_bool_succ, sum_fin_bool_zero, absRun_snoc]
    simp only [absRun, absStep, countSubset, countSubset1, alg1StepCountNat, cSched_8_3_4]
    norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ,
      Nat.descFactorial_zero]
  have hv2 : eveMarginal true 8 cSched_8_3_4 2 y2 = 3 := by
    simp only [eveMarginal, y2, sum_fin_bool_succ, sum_fin_bool_zero, absRun_snoc]
    simp only [absRun, absStep, countSubset, countSubset1, alg1StepCountNat, cSched_8_3_4]
    norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ,
      Nat.descFactorial_zero]
  rw [hv3, hv2]; norm_num

/-- **Refutation of `main.tex:465-467` (`alg:JSAC-peak`)**: it is false that prose Algorithm 1
achieves the Theorem 1 outer bound on the legitimate channel for all `0 < K`, `2 ≤ L`, `0 ≤ B`. -/
theorem not_algJSAC_main_eq_outerBound :
    ¬ (∀ K L : ℕ, ∀ B : ℝ, ∀ (hK : 0 < K) (_hL : 2 ≤ L) (hB : 0 ≤ B),
      blockLegitEntropy hK (embedLegit (alg1Prose (L := L) hB)) / (L : ℝ) =
        outerBound K L B) := by
  intro h
  have heq := h 16 4 4 (by omega) (by omega) (by norm_num)
  exact alg1Prose_16_4_4_lt_outerBound.ne (by simpa [alg1Prose_16_4_4] using heq)

/-- **Refutation of `main.tex:545-553` (`alg:JSAC-peak`)**: it is false that eavesdropper
mutual information under prose Algorithm 1 equals the `claimedEveTerm` average for all `0 < K`,
`2 ≤ L`, `0 ≤ B`. -/
theorem not_algJSAC_eve_eq_claimedEve :
    ¬ (∀ K L : ℕ, ∀ B : ℝ, ∀ (hK : 0 < K) (_hL : 2 ≤ L) (hB : 0 ≤ B),
      blockEveEntropy hK (embedLegit (alg1Prose (L := L) hB)) / (L : ℝ) =
        (∑ j ∈ Finset.range L, claimedEveTerm K B j) / (L : ℝ)) := by
  intro h
  have heq := h 8 3 4 (by omega) (by omega) (by norm_num)
  exact alg1Prose_8_3_4_claimedEve_lt_actual.ne' (by simpa [alg1Prose_8_3_4] using heq)

/-- **Refutation of `main.tex:503-505, 545-553` (prefix-support reduction in `eq:H1y`)**:
at `(8, 3, 4)`, the conditional probability `P(Y_2^{(e)} = 1 | Y_0^{(e)} = 1, Y_1^{(e)} = 0)` is
nonzero, disproving that only monotonic prefixes `0^k 1^{j-1-k}` contribute to
`H(Y_j^{(e)} | Y^{(e), j-1}, S^{(e)})`. -/
theorem not_algJSAC_eve10_cond_zero :
    ¬ (((blockJointPMF (by omega : 0 < 8) (embedLegit alg1Prose_8_3_4)).toMeasure).real
          {st | bbpOutput st.2.1 (st.2.2 0).1 = true ∧
                bbpOutput st.2.1 (st.2.2 1).1 = false ∧
                bbpOutput st.2.1 (st.2.2 2).1 = true} /
        ((blockJointPMF (by omega : 0 < 8) (embedLegit alg1Prose_8_3_4)).toMeasure).real
          {st | bbpOutput st.2.1 (st.2.2 0).1 = true ∧
                bbpOutput st.2.1 (st.2.2 1).1 = false} = 0) :=
  alg1Prose_8_3_4_eve10_pos.ne'

end
end Papers.arxiv_2508_20980
end
