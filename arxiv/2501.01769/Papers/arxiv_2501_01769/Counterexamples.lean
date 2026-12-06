module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victory Idowu, "A Topological Proof of the
   Archimedean Axiom for Archimedean Copulas", arXiv:2501.01769,
   https://arxiv.org/abs/2501.01769. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Copula.Archimedean.Families
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.MeasureTheory.Measure.Real
public import Papers.arxiv_2501_01769.ArchimedeanAxiom
public import Papers.arxiv_2501_01769.ArchimedeanGenerator
public import Papers.arxiv_2501_01769.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Source Discrepancy Counterexamples for `arXiv:2501.01769v1`

This module provides compiling Lean 4 counterexamples on genuine canonical carriers (`Copula`,
`IsExtendedArchimedeanGen`, `Measure (Fin 2 → ℝ)`) witnessing the specific statement and proof
discrepancies documented in `README.md#formalization-notes`.

## Main declarations

* `Papers.arxiv_2501_01769.diracNegOneJointCdf`,
  `Papers.arxiv_2501_01769.def2_counterexample_dirac_neg_one`: the joint CDF of the Dirac
  probability measure at `(-1, -1)` satisfies `IsMultivariateCdf 2` (Durante et al. 2013) while
  taking value `1 ≠ 0` at `(0, 0)`.
* `Papers.arxiv_2501_01769.expExtendedGen`,
  `Papers.arxiv_2501_01769.def4_swapped_out_of_domain_at_zero`,
  `Papers.arxiv_2501_01769.def4_swapped_exp_at_one`: refutations of the literal swapped
  formula `φ(∑ φ^{[-1]}(u_j))` both at `0` for any generator in dimension `d ≥ 2` and at `(1, 1)`
  for the exponential/independence generator.
* `Papers.arxiv_2501_01769.lemma31_counterexample_u_one`,
  `Papers.arxiv_2501_01769.lemma31_counterexample_v_zero`: boundary counterexamples on the
  Archimedean independence copula `Copula.indep` showing `V_C([0, u] × [0, v]) < v` fails at
  `u = 1` and at `v = 0`.
* `Papers.arxiv_2501_01769.sec4_noninc_counterexample_indep`: counterexample on `Copula.indep`
  showing `n ↦ copulaPower Copula.indep (n + 1) (1/2)` is not non-decreasing.

## Source correspondence

* Section 2, Definition 2 (`main.tex:65`): `diracNegOneJointCdf`,
  `def2_counterexample_dirac_neg_one`.
* Section 2, Definition 4 (`main.tex:83`): `expExtendedGen`,
  `def4_swapped_out_of_domain_at_zero`, `def4_swapped_exp_at_one`.
* Section 3, Lemma 3.1 (`main.tex:118-120`):
  `lemma31_counterexample_u_one`, `lemma31_counterexample_v_zero`.
* Section 4 (`main.tex:161`): `sec4_noninc_counterexample_indep`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_01769

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

/-! ### 1. Grounding at `0` vs `-∞` for General Multivariate CDFs -/

/-- Extended-real joint cumulative distribution function of the Dirac probability measure on
`Fin 2 → ℝ` concentrated at `(-1, -1)`. -/
@[nolint defsWithUnderscore]
def diracNegOneJointCdf (x : Fin 2 → EReal) : ℝ :=
  (Measure.dirac (fun _ : Fin 2 ↦ (-1 : ℝ))).real
    {ω : Fin 2 → ℝ | ∀ i : Fin 2, (ω i : EReal) ≤ x i}

/-- Definitional unfolding of `diracNegOneJointCdf`. -/
theorem diracNegOneJointCdf_def (x : Fin 2 → EReal) :
    diracNegOneJointCdf x =
      (Measure.dirac (fun _ : Fin 2 ↦ (-1 : ℝ))).real
        {ω : Fin 2 → ℝ | ∀ i : Fin 2, (ω i : EReal) ≤ x i} := (rfl)

private lemma diracNegOneJointCdf_eq_ite (x : Fin 2 → EReal) :
    diracNegOneJointCdf x = if (-1 : EReal) ≤ x 0 ∧ (-1 : EReal) ≤ x 1 then 1 else 0 := by
  have hs_eq : {ω : Fin 2 → ℝ | ∀ i : Fin 2, (ω i : EReal) ≤ x i} =
      ⋂ i : Fin 2, (fun ω : Fin 2 → ℝ ↦ ω i) ⁻¹' (Real.toEReal ⁻¹' Set.Iic (x i)) := by
    ext ω; simp
  have hs_meas : MeasurableSet {ω : Fin 2 → ℝ | ∀ i : Fin 2, (ω i : EReal) ≤ x i} := by
    rw [hs_eq]
    exact MeasurableSet.iInter fun i ↦
      (measurable_pi_apply i) (continuous_coe_real_ereal.measurable measurableSet_Iic)
  rw [diracNegOneJointCdf_def, MeasureTheory.measureReal_def, Measure.dirac_apply' _ hs_meas]
  have hmem : (fun _ : Fin 2 ↦ (-1 : ℝ)) ∈
      {ω : Fin 2 → ℝ | ∀ i : Fin 2, (ω i : EReal) ≤ x i} ↔
      (-1 : EReal) ≤ x 0 ∧ (-1 : EReal) ≤ x 1 := by
    simp only [Set.mem_ofPred_eq, Fin.forall_fin_two, EReal.coe_neg, EReal.coe_one]
  by_cases h : (-1 : EReal) ≤ x 0 ∧ (-1 : EReal) ≤ x 1
  · rw [Set.indicator_of_mem (hmem.mpr h), ite_eq_left h]; simp
  · rw [Set.indicator_of_notMem (mt hmem.mp h), ite_eq_right h]; simp

/-- The joint CDF `diracNegOneJointCdf` of the Dirac measure at `(-1, -1)` satisfies
`IsMultivariateCdf 2` yet takes value `1` at `(0, 0)`. -/
theorem def2_counterexample_dirac_neg_one :
    IsMultivariateCdf 2 diracNegOneJointCdf ∧ diracNegOneJointCdf 0 = 1 := by
  let ind : EReal → ℝ := fun z ↦ if (-1 : EReal) ≤ z then 1 else 0
  have hind_mul : ∀ y : Fin 2 → EReal, diracNegOneJointCdf y = ind (y 0) * ind (y 1) := fun y ↦ by
    rw [diracNegOneJointCdf_eq_ite]
    dsimp [ind]
    by_cases h0 : (-1 : EReal) ≤ y 0 <;> by_cases h1 : (-1 : EReal) ≤ y 1 <;> simp [h0, h1]
  have hind_sub_nonneg : ∀ {z₁ z₂ : EReal}, z₁ ≤ z₂ → 0 ≤ ind z₂ - ind z₁ := fun {z₁ z₂} hz ↦ by
    dsimp [ind]
    by_cases h1 : (-1 : EReal) ≤ z₁
    · have h2 : (-1 : EReal) ≤ z₂ := h1.trans hz
      simp [h1, h2]
    · by_cases h2 : (-1 : EReal) ≤ z₂ <;> simp [h1, h2]
  rw [isMultivariateCdf_iff]
  refine ⟨⟨fun x ↦ ?_, fun x ⟨j, hj⟩ ↦ ?_, ?_, fun j x t ↦ ?_, fun a b hab ↦ ?_⟩, ?_⟩
  · rw [diracNegOneJointCdf_eq_ite]; split_ifs <;> norm_num
  · rw [diracNegOneJointCdf_eq_ite, ite_eq_right]
    rintro ⟨h0, h1⟩
    fin_cases j
    · dsimp at hj; rw [hj] at h0; exact absurd h0 (by decide)
    · dsimp at hj; rw [hj] at h1; exact absurd h1 (by decide)
  · rw [diracNegOneJointCdf_eq_ite, ite_eq_left ⟨le_top, le_top⟩]
  · rcases le_or_gt (-1 : ℝ) t with ht | ht
    · have hev : ∀ s ∈ Set.Ici t,
          diracNegOneJointCdf (Function.update x j (s : EReal)) =
            diracNegOneJointCdf (Function.update x j (t : EReal)) := fun s hs ↦ by
        have hs' : (-1 : ℝ) ≤ s := ht.trans hs
        have htE : (-1 : EReal) ≤ (t : EReal) := by simpa using EReal.coe_le_coe_iff.mpr ht
        have hsE : (-1 : EReal) ≤ (s : EReal) := by simpa using EReal.coe_le_coe_iff.mpr hs'
        rw [diracNegOneJointCdf_eq_ite, diracNegOneJointCdf_eq_ite]
        fin_cases j <;> simp [htE, hsE]
      exact (continuousWithinAt_const
        (b := diracNegOneJointCdf (Function.update x j (t : EReal)))).congr hev (hev t le_rfl)
    · have hopen : IsOpen (Set.Iio (-1 : ℝ)) := isOpen_Iio
      have hev : ∀ᶠ s : ℝ in 𝓝 t,
          diracNegOneJointCdf (Function.update x j (s : EReal)) = 0 := by
        filter_upwards [hopen.mem_nhds ht] with s hs
        have hsE : ¬ (-1 : EReal) ≤ (s : EReal) := by
          rw [not_le]; simpa using EReal.coe_lt_coe_iff.mpr hs
        rw [diracNegOneJointCdf_eq_ite, ite_eq_right]
        fin_cases j <;> simp [hsE]
      exact ((continuousAt_const (y := (0 : ℝ))).congr
        (hev.mono fun _ hs ↦ hs.symm)).continuousWithinAt
  · rw [hVolume_two_eq, hind_mul, hind_mul, hind_mul, hind_mul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hfac : ind (b 0) * ind (b 1) - ind (b 0) * ind (a 1) - ind (a 0) * ind (b 1) +
        ind (a 0) * ind (a 1) = (ind (b 0) - ind (a 0)) * (ind (b 1) - ind (a 1)) := by ring
    rw [hfac]
    exact mul_nonneg (hind_sub_nonneg (hab 0)) (hind_sub_nonneg (hab 1))
  · rw [diracNegOneJointCdf_eq_ite, ite_eq_left ⟨by norm_num, by norm_num⟩]

/-! ### 2. Swapped `φ` and `φ^{[-1]}` Formula -/

/-- For every `d ≥ 2` and every extended Archimedean generator `φ`, at `u = 0` the sum
`∑_{j=1}^d φ^{[-1]}(0) = d` lies strictly outside `[0, 1]`. -/
theorem def4_swapped_out_of_domain_at_zero {d : ℕ} (hd : 2 ≤ d)
    {φ : unitInterval → ℝ≥0∞} (hφ : IsExtendedArchimedeanGen φ) :
    ¬ (∑ _ : Fin d, (genPseudoInv φ 0 : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
  intro hmem
  have hsum : (∑ _ : Fin d, (genPseudoInv φ 0 : ℝ)) = d := by
    simp [genPseudoInv_zero hφ]
  rw [hsum] at hmem
  have hd_le : (d : ℝ) ≤ 1 := hmem.2
  have hd_ge : (2 : ℝ) ≤ d := by exact_mod_cast hd
  linarith

/-- Extended `[0, ∞]`-valued exponential/independence Archimedean generator
`φ(0) = ∞`, `φ(u) = -log u` for `u ∈ (0, 1]`. -/
@[nolint defsWithUnderscore]
def expExtendedGen (u : unitInterval) : ℝ≥0∞ :=
  if (u : ℝ) = 0 then ⊤ else ENNReal.ofReal (strictLaplaceInv expLaplaceGen u)

/-- Definitional unfolding of `expExtendedGen`. -/
theorem expExtendedGen_def (u : unitInterval) :
    expExtendedGen u =
      if (u : ℝ) = 0 then ⊤ else ENNReal.ofReal (strictLaplaceInv expLaplaceGen u) := (rfl)

/-- For the exponential generator `expExtendedGen`, at `u = (1, 1)` the sum
`s = φ^{[-1]}(1) + φ^{[-1]}(1) = 2 * exp(-1)` lies inside `[0, 1]`, yet `φ(s) = 1 - log 2 ≠ 1`
(and `φ(s) ≠ 0`). -/
theorem def4_swapped_exp_at_one :
    IsExtendedArchimedeanGen expExtendedGen ∧
      ((genPseudoInv expExtendedGen 1 : ℝ) + (genPseudoInv expExtendedGen 1 : ℝ)) ∈
        Set.Icc (0 : ℝ) 1 ∧
      ∃ s : unitInterval,
        (s : ℝ) = (genPseudoInv expExtendedGen 1 : ℝ) + (genPseudoInv expExtendedGen 1 : ℝ) ∧
        expExtendedGen s ≠ 0 ∧ (expExtendedGen s).toReal ≠ 1 := by
  have hψ := isStrictLaplaceGenerator_expLaplaceGen
  have hΦ_pos : ∀ {w : unitInterval}, 0 < (w : ℝ) →
      expExtendedGen w = ENNReal.ofReal (strictLaplaceInv expLaplaceGen w) := fun hw ↦ by
    rw [expExtendedGen_def, ite_eq_right hw.ne']
  have hφ : IsExtendedArchimedeanGen expExtendedGen := by
    rw [isExtendedArchimedeanGen_iff]
    have h1 : expExtendedGen 1 = 0 := by
      simp [expExtendedGen_def, strictLaplaceInv_one hψ]
    have hanti : StrictAnti expExtendedGen := fun u v huv ↦ by
      have hv_pos : 0 < (v : ℝ) := (unitInterval.nonneg u).trans_lt huv
      rw [hΦ_pos hv_pos]
      rcases eq_or_lt_of_le (unitInterval.nonneg u) with hu0 | hu_pos
      · have h0 : expExtendedGen u = ⊤ := by rw [expExtendedGen_def, ite_eq_left hu0.symm]
        rw [h0]; exact ENNReal.ofReal_lt_top
      · rw [hΦ_pos hu_pos]
        have hlt := strictAntiOn_strictLaplaceInv hψ ⟨hu_pos, u.2.2⟩ ⟨hv_pos, v.2.2⟩ huv
        have hpos : 0 < strictLaplaceInv expLaplaceGen u :=
          (strictLaplaceInv_nonneg hψ hv_pos).trans_lt hlt
        exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr hlt
    have hcont : Continuous expExtendedGen := by
      rw [continuous_iff_continuousAt]
      intro u
      rcases eq_or_lt_of_le (unitInterval.nonneg u) with hu0 | hu_pos
      · have hu_eq : u = 0 := Subtype.ext hu0.symm
        subst hu_eq
        rw [ContinuousAt, show expExtendedGen 0 = ⊤ by simp [expExtendedGen_def],
          ENNReal.tendsto_nhds_top_iff_nat]
        intro n
        have hopen : IsOpen {w : unitInterval | (w : ℝ) < expLaplaceGen n} :=
          isOpen_Iio.preimage continuous_subtype_val
        filter_upwards [hopen.mem_nhds (by simpa using hψ.apply_pos (Nat.cast_nonneg n))] with w hw
        rcases eq_or_lt_of_le (unitInterval.nonneg w) with hw0 | hw_pos
        · simp [expExtendedGen_def, hw0.symm]
        · rw [hΦ_pos hw_pos]
          have hlt_inv : (n : ℝ) < strictLaplaceInv expLaplaceGen w := by
            rw [← strictLaplaceInv_apply_self hψ (Nat.cast_nonneg n)]
            exact strictAntiOn_strictLaplaceInv hψ ⟨hw_pos, w.2.2⟩
              ⟨hψ.apply_pos (Nat.cast_nonneg n), hψ.apply_le_one (Nat.cast_nonneg n)⟩ hw
          rw [← ENNReal.ofReal_natCast n]
          exact (ENNReal.ofReal_lt_ofReal_iff (Nat.cast_nonneg n |>.trans_lt hlt_inv)).mpr hlt_inv
      · have hopen : IsOpen {w : unitInterval | 0 < (w : ℝ)} :=
          isOpen_Ioi.preimage continuous_subtype_val
        have hlog_eq : ∀ w : unitInterval, 0 < (w : ℝ) →
            strictLaplaceInv expLaplaceGen w = -Real.log (w : ℝ) := fun w hw ↦ by
          have hnn : 0 ≤ -Real.log (w : ℝ) := neg_nonneg.mpr (Real.log_nonpos hw.le w.2.2)
          have hinv := strictLaplaceInv_apply_self hψ (s := -Real.log (w : ℝ)) hnn
          rwa [expLaplaceGen_apply, neg_neg, Real.exp_log hw] at hinv
        have hcont_log :
            ContinuousAt (fun w : unitInterval ↦ ENNReal.ofReal (-Real.log (w : ℝ))) u :=
          ENNReal.continuous_ofReal.continuousAt.comp
            ((Real.continuousAt_log hu_pos.ne').neg.comp continuous_subtype_val.continuousAt)
        refine hcont_log.congr ?_
        filter_upwards [hopen.mem_nhds hu_pos] with w hw
        simp [expExtendedGen_def, hw.ne', hlog_eq w hw]
    exact ⟨h1, hcont, hanti⟩
  have he1 : Real.exp (-1) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by norm_num)⟩
  let e1 : unitInterval := ⟨Real.exp (-1), he1⟩
  have hΦe1 : expExtendedGen e1 = 1 := by
    have hpos : 0 < (e1 : ℝ) := Real.exp_pos (-1)
    rw [hΦ_pos hpos]
    have heq : strictLaplaceInv expLaplaceGen e1 = 1 := by
      have h1 : expLaplaceGen 1 = (e1 : ℝ) := by simp [expLaplaceGen_apply, e1]
      rw [← h1]
      exact strictLaplaceInv_apply_self hψ zero_le_one
    rw [heq, ENNReal.ofReal_one]
  have hinv1 : genPseudoInv expExtendedGen 1 = e1 := by
    rw [← hΦe1, genPseudoInv_apply_self hφ e1]
  have he2 : Real.exp (-1) + Real.exp (-1) ≤ 1 := by
    have h2lt : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    rw [Real.exp_neg 1, ← two_mul, ← div_eq_mul_inv, div_le_one (Real.exp_pos 1)]
    exact h2lt.le
  have hmem :
      ((genPseudoInv expExtendedGen 1 : ℝ) + (genPseudoInv expExtendedGen 1 : ℝ)) ∈
        Set.Icc (0 : ℝ) 1 := by
    rw [hinv1]
    exact ⟨add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le, he2⟩
  let s : unitInterval :=
    ⟨(genPseudoInv expExtendedGen 1 : ℝ) + (genPseudoInv expExtendedGen 1 : ℝ), hmem⟩
  have hs_pos : 0 < (s : ℝ) := by
    rw [show (s : ℝ) = Real.exp (-1) + Real.exp (-1) by simp [s, hinv1, e1]]
    exact add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hs_lt : (s : ℝ) < 1 := by
    have h2lt : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    rw [show (s : ℝ) = 2 * (Real.exp 1)⁻¹ by
      simp [s, hinv1, e1, Real.exp_neg]; ring]
    rw [← div_eq_mul_inv, div_lt_one (Real.exp_pos 1)]
    exact h2lt
  have hs_val : (s : ℝ) = Real.exp (-1) * 2 := by
    simp [s, hinv1, e1]; ring
  have hΦs_ne0 : expExtendedGen s ≠ 0 := (hφ.apply_pos_of_lt_one hs_lt).ne'
  have hlog_eq_s : strictLaplaceInv expLaplaceGen s = -Real.log (s : ℝ) := by
    have hnn : 0 ≤ -Real.log (s : ℝ) := neg_nonneg.mpr (Real.log_nonpos hs_pos.le s.2.2)
    have hinv := strictLaplaceInv_apply_self hψ (s := -Real.log (s : ℝ)) hnn
    rwa [expLaplaceGen_apply, neg_neg, Real.exp_log hs_pos] at hinv
  have htoReal : (expExtendedGen s).toReal = 1 - Real.log 2 := by
    rw [hΦ_pos hs_pos, hlog_eq_s]
    have hnn : 0 ≤ -Real.log (s : ℝ) := neg_nonneg.mpr (Real.log_nonpos hs_pos.le s.2.2)
    rw [ENNReal.toReal_ofReal hnn, hs_val, Real.log_mul (Real.exp_pos (-1)).ne' two_ne_zero,
      Real.log_exp]
    ring
  have hne1 : (expExtendedGen s).toReal ≠ 1 := by
    rw [htoReal]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith
  exact ⟨hφ, hmem, s, rfl, hΦs_ne0, hne1⟩

/-! ### 3. Boundary and Monotonicity-Direction Counterexamples -/

/-- At `u = 1` and `v = 1/2 ∈ (0, 1)`, `Copula.indep` is Archimedean yet
`V_C([0, 1] × [0, 1/2]) = 1/2` is not strictly less than `1/2`. -/
theorem lemma31_counterexample_u_one :
    IsArchimedeanCopula Copula.indep ∧
      ∃ v : unitInterval, (v : ℝ) ∈ Set.Ioo 0 1 ∧
        ¬ (hVolume (copulaERealExtend Copula.indep) ![0, 0] ![unitToEReal 1, unitToEReal v] <
          (v : ℝ)) := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨?_, half, ⟨by norm_num [half], by norm_num [half]⟩, ?_⟩
  · rw [← Copula.ofStrictLaplace_expLaplaceGen]
    exact isArchimedeanCopula_ofStrictLaplace expLaplaceGen isStrictLaplaceGenerator_expLaplaceGen
  · rw [hVolume_copulaERealExtend_origin, Copula.one_left]
    exact lt_irrefl _

/-- At `u = 1/2 ∈ (0, 1)` and `v = 0 < 1`, `Copula.indep` is Archimedean yet
`V_C([0, 1/2] × [0, 0]) = 0` is not strictly less than `0`. -/
theorem lemma31_counterexample_v_zero :
    IsArchimedeanCopula Copula.indep ∧
      ∃ u : unitInterval, (u : ℝ) ∈ Set.Ioo 0 1 ∧ ((0 : unitInterval) : ℝ) < 1 ∧
        ¬ (hVolume (copulaERealExtend Copula.indep) ![0, 0] ![unitToEReal u, unitToEReal 0] <
          ((0 : unitInterval) : ℝ)) := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨?_, half, ⟨by norm_num [half], by norm_num [half]⟩, by simp, ?_⟩
  · rw [← Copula.ofStrictLaplace_expLaplaceGen]
    exact isArchimedeanCopula_ofStrictLaplace expLaplaceGen isStrictLaplaceGenerator_expLaplaceGen
  · rw [hVolume_copulaERealExtend_origin, Copula.zero_right]
    simp

/-- For the Archimedean copula `Copula.indep`, there exists `u ∈ (0, 1)` (`u = 1/2`) for which the
positive-index sequence `n ↦ f_{n+1}(u)` is not non-decreasing (`f_2(1/2) = 1/4 < 1/2 = f_1(1/2)`).
-/
theorem sec4_noninc_counterexample_indep :
    IsArchimedeanCopula Copula.indep ∧
      ∃ u : unitInterval, (u : ℝ) ∈ Set.Ioo 0 1 ∧
        ¬ Monotone (fun n : ℕ ↦ copulaPower Copula.indep (n + 1) u) := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨?_, half, ⟨by norm_num [half], by norm_num [half]⟩, ?_⟩
  · rw [← Copula.ofStrictLaplace_expLaplaceGen]
    exact isArchimedeanCopula_ofStrictLaplace expLaplaceGen isStrictLaplaceGenerator_expLaplaceGen
  · intro hmono
    have hle : copulaPower Copula.indep 1 half ≤ copulaPower Copula.indep 2 half :=
      hmono (Nat.zero_le 1)
    have h1 : (copulaPower Copula.indep 1 half : ℝ) = 1 / 2 := by simp [half]
    have h2 : (copulaPower Copula.indep 2 half : ℝ) = 1 / 4 := by
      rw [coe_copulaPower_succ, copulaPower_one, Copula.indep_apply]
      norm_num [half]
    have hle' : (copulaPower Copula.indep 1 half : ℝ) ≤ copulaPower Copula.indep 2 half := hle
    linarith

end Papers.arxiv_2501_01769
