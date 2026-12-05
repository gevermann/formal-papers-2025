module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Svante Janson, "Rounding of discrete variables", arXiv:2504.06601 (arXiv:2504.06601v1),
https://arxiv.org/abs/2504.06601. Original paper copyright (c) 2025 Svante Janson, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2504_06601.Examples
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Probability.Independence.CharacteristicFunction

import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Sheppard's Correction Bounds for Weighted Sums of Discrete Uniform Variables

This module formalizes Seungki Kim's problem on Sheppard's correction for the variance of the
rounded weighted sum `X = ∑ k, s_k * ξ_k`, where `q` is odd, `n ≥ 1`, `s_k ≥ 1` are positive
integers, and `ξ_1, …, ξ_n` are i.i.d. with law `centeredUnifGridMeasure q` (`arXiv:2504.06601v1`,
Section 7, final example `\eqref{ew1}`–`\eqref{ss7}`).

## Main declarations

- **Canonical product-space witness**:
  `Papers.«arxiv-2504.06601».centeredUnifGridPiMeasure`,
  `Papers.«arxiv-2504.06601».centeredUnifGridPiMeasure_def`,
  `Papers.«arxiv-2504.06601».isProbabilityMeasure_centeredUnifGridPiMeasure`,
  `Papers.«arxiv-2504.06601».iIndepFun_eval_centeredUnifGridPiMeasure`,
  `Papers.«arxiv-2504.06601».hasLaw_eval_centeredUnifGridPiMeasure`,
  `Papers.«arxiv-2504.06601».exists_weightedCenteredGridSum_model`.
- **Moment and grid identities**: `Papers.«arxiv-2504.06601».memLp_weightedCenteredGridSum`,
  `Papers.«arxiv-2504.06601».ae_weightedCenteredGridSum_grid`,
  `Papers.«arxiv-2504.06601».integral_weightedCenteredGridSum_eq_zero`,
  `Papers.«arxiv-2504.06601».variance_weightedCenteredGridSum`,
  `Papers.«arxiv-2504.06601».integral_sq_weightedCenteredGridSum`.
- **Characteristic functions and symmetry**:
  `Papers.«arxiv-2504.06601».charFun_weightedCenteredGridSum`,
  `Papers.«arxiv-2504.06601».charFun_weightedCenteredGridSum_two_pi_mul`,
  `Papers.«arxiv-2504.06601».identDistrib_neg_weightedCenteredGridSum`,
  `Papers.«arxiv-2504.06601».integral_roundHalfUp_weightedCenteredGridSum_eq_zero`,
  `Papers.«arxiv-2504.06601».variance_roundHalfUp_weightedCenteredGridSum`.
- **Bounding the Fourier sums and Sheppard's correction**:
  `Papers.«arxiv-2504.06601».abs_weightedCenteredGridSum_tail_le`,
  `Papers.«arxiv-2504.06601».deriv_charFun_weightedCenteredGridSum`,
  `Papers.«arxiv-2504.06601».charFun_leaveOneOut_two_pi_mul`,
  `Papers.«arxiv-2504.06601».sum_leaveOneOut_deriv_eq`,
  `Papers.«arxiv-2504.06601».abs_weightedCenteredGridSum_deriv_sum_le`,
  `Papers.«arxiv-2504.06601».sum_mul_gcd_sq_le_sum_cube`,
  `Papers.«arxiv-2504.06601».abs_integral_sq_roundHalfUp_sub_le`,
  `Papers.«arxiv-2504.06601».abs_variance_roundHalfUp_sub_le`.

## Source correspondence

- `main.tex` (`arXiv:2504.06601v1`), Section 7 (`\label{Sex}`),
  unnumbered Example 3 (Seungki Kim's problem):
  - `\eqref{ew1}`–`\eqref{ew2}`: `integral_weightedCenteredGridSum_eq_zero`,
    `variance_weightedCenteredGridSum`, `integral_sq_weightedCenteredGridSum`.
  - `\eqref{s1}`–`\eqref{s7}`: `charFun_weightedCenteredGridSum`,
    `charFun_weightedCenteredGridSum_two_pi_mul`.
  - `\eqref{sa1}`: `identDistrib_neg_weightedCenteredGridSum`,
    `integral_roundHalfUp_weightedCenteredGridSum_eq_zero`,
    `variance_roundHalfUp_weightedCenteredGridSum`.
  - `\eqref{sq1}`–`\eqref{sq1a}`: `abs_weightedCenteredGridSum_tail_le`.
  - `\eqref{sq2}`–`\eqref{ss4}`: `deriv_charFun_weightedCenteredGridSum`,
    `charFun_leaveOneOut_two_pi_mul`, `sum_leaveOneOut_deriv_eq`,
    `abs_weightedCenteredGridSum_deriv_sum_le`.
  - `\eqref{ss5}` and `\eqref{ss7}`: `sum_mul_gcd_sq_le_sum_cube`,
    `abs_integral_sq_roundHalfUp_sub_le`, `abs_variance_roundHalfUp_sub_le`.
-/

public section

open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2504_06601

/-! ### Canonical product-space model -/

/-- Canonical product probability measure on `Fin n → ℝ` whose coordinate projections are i.i.d.
random variables distributed according to `centeredUnifGridMeasure q`. -/
noncomputable def centeredUnifGridPiMeasure (n q : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ centeredUnifGridMeasure q

/-- Definitional unfolding lemma for `centeredUnifGridPiMeasure`. -/
theorem centeredUnifGridPiMeasure_def (n q : ℕ) :
    centeredUnifGridPiMeasure n q = Measure.pi fun _ : Fin n ↦ centeredUnifGridMeasure q :=
  (rfl)

/-- For `1 ≤ q`, `centeredUnifGridPiMeasure n q` is a probability measure. -/
theorem isProbabilityMeasure_centeredUnifGridPiMeasure (n : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    IsProbabilityMeasure (centeredUnifGridPiMeasure n q) := by
  have hprob := isProbabilityMeasure_centeredUnifGridMeasure hq
  rw [centeredUnifGridPiMeasure_def]
  infer_instance

/-- Under `centeredUnifGridPiMeasure n q` (`1 ≤ q`), the coordinate projections `fun ω k ↦ ω k`
are mutually independent. -/
theorem iIndepFun_eval_centeredUnifGridPiMeasure (n : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    iIndepFun (fun k (ω : Fin n → ℝ) ↦ ω k) (centeredUnifGridPiMeasure n q) := by
  have hprob := isProbabilityMeasure_centeredUnifGridMeasure hq
  rw [centeredUnifGridPiMeasure_def]
  exact iIndepFun_pi (X := fun (_ : Fin n) (x : ℝ) ↦ x) fun _ ↦ aemeasurable_id

/-- Under `centeredUnifGridPiMeasure n q` (`1 ≤ q`), each coordinate projection has law
`centeredUnifGridMeasure q`. -/
theorem hasLaw_eval_centeredUnifGridPiMeasure (n : ℕ) {q : ℕ} (hq : 1 ≤ q) (k : Fin n) :
    HasLaw (fun ω : Fin n → ℝ ↦ ω k) (centeredUnifGridMeasure q)
      (centeredUnifGridPiMeasure n q) := by
  have hprob := isProbabilityMeasure_centeredUnifGridMeasure hq
  rw [centeredUnifGridPiMeasure_def]
  exact (measurePreserving_eval (fun _ : Fin n ↦ centeredUnifGridMeasure q) k).hasLaw

/-- Joint non-vacuity witness: for any odd `q` and `n : ℕ`, the product probability space
`Fin n → ℝ` with `centeredUnifGridPiMeasure n q` and coordinate projections provides an explicit
family of i.i.d. `centeredUnifGridMeasure q` random variables, together with positive weights. -/
theorem exists_weightedCenteredGridSum_model (q n : ℕ) (hodd : Odd q) (hn : 2 ≤ n) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ξ : Fin n → Ω → ℝ) (s : Fin n → ℕ),
      iIndepFun ξ P ∧ (∀ k, HasLaw (ξ k) (centeredUnifGridMeasure q) P) ∧
        (∀ k, 0 < s k) ∧ 2 ≤ n := by
  have hq : 1 ≤ q := Nat.succ_le_of_lt hodd.pos
  exact ⟨Fin n → ℝ, inferInstance, centeredUnifGridPiMeasure n q,
    isProbabilityMeasure_centeredUnifGridPiMeasure n hq, fun k ω ↦ ω k, fun k ↦ k.1 + 1,
    iIndepFun_eval_centeredUnifGridPiMeasure n hq,
    hasLaw_eval_centeredUnifGridPiMeasure n hq, fun k ↦ Nat.succ_pos k.1, hn⟩

/-! ### Private helpers for the weighted sum, characteristic functions, and divisibility -/

section Helpers

private lemma odd_pos_le {q : ℕ} (hodd : Odd q) : 1 ≤ q := Nat.succ_le_of_lt hodd.pos

private lemma grid_countable (q : ℕ) : (⋃ k : ℤ, {(k : ℝ) / q}).Countable :=
  Set.countable_iUnion fun _ ↦ Set.countable_singleton _

private lemma measurableSet_grid (q : ℕ) :
    MeasurableSet {x : ℝ | ∃ k : ℤ, (q : ℝ) * x = k} := by
  by_cases hq : q = 0
  · subst hq
    simp only [Nat.cast_zero, zero_mul]
    have hset : {x : ℝ | ∃ k : ℤ, (0 : ℝ) = (k : ℝ)} = Set.univ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ⟨0, by simp⟩
    rw [hset]
    exact MeasurableSet.univ
  · have hqR : (q : ℝ) ≠ 0 := by positivity
    have hset : {x : ℝ | ∃ k : ℤ, (q : ℝ) * x = k} = ⋃ k : ℤ, {(k : ℝ) / q} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_singleton_iff]
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨k, by rw [← hk]; field_simp [hqR]⟩
      · rintro ⟨k, rfl⟩
        exact ⟨k, by field_simp [hqR]⟩
    rw [hset]
    exact (grid_countable q).measurableSet

private lemma ae_grid_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {q : ℕ} (hq : 1 ≤ q) {Y : Ω → ℝ} (hY : HasLaw Y (centeredUnifGridMeasure q) P) :
    ∀ᵐ ω ∂P, ∃ k : ℤ, (q : ℝ) * Y ω = k := by
  have hae := ae_centeredUnifGridMeasure_grid hq
  rw [← hY.map_eq, ae_map_iff hY.aemeasurable (measurableSet_grid q)] at hae
  exact hae

private lemma memLp_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {q : ℕ} (hq : 1 ≤ q) {Y : Ω → ℝ} (hY : HasLaw Y (centeredUnifGridMeasure q) P) (r : ℝ≥0∞) :
    MemLp Y r P := by
  simpa [Function.comp_def] using hY.memLp_comp (memLp_centeredUnifGridMeasure hq r)

private lemma memLp_finset_weighted_sum {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {q : ℕ} (hq : 1 ≤ q) {ξ : ι → Ω → ℝ}
    (hξ_law : ∀ k, HasLaw (ξ k) (centeredUnifGridMeasure q) P) (s : ι → ℕ)
    (u : Finset ι) (r : ℝ≥0∞) :
    MemLp (fun ω ↦ ∑ k ∈ u, (s k : ℝ) * ξ k ω) r P := by
  have hmem : MemLp (∑ k ∈ u, fun ω ↦ (s k : ℝ) * ξ k ω) r P :=
    memLp_finsetSum' u fun k _ ↦ (memLp_of_hasLaw hq (hξ_law k) r).const_mul (s k : ℝ)
  convert hmem using 1
  ext ω
  simp only [Finset.sum_apply]

private lemma ae_grid_finset_weighted_sum {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {q : ℕ} (hq : 1 ≤ q) {ξ : ι → Ω → ℝ}
    (hξ_law : ∀ k, HasLaw (ξ k) (centeredUnifGridMeasure q) P) (s : ι → ℕ)
    (u : Finset ι) :
    ∀ᵐ ω ∂P, ∃ m : ℤ, (q : ℝ) * (∑ k ∈ u, (s k : ℝ) * ξ k ω) = m := by
  have hae : ∀ᵐ ω ∂P, ∀ k ∈ u, ∃ m : ℤ, (q : ℝ) * ξ k ω = m :=
    (eventually_all_finset u).mpr fun k _ ↦ ae_grid_of_hasLaw hq (hξ_law k)
  filter_upwards [hae] with ω hω
  choose m hm using hω
  refine ⟨∑ k ∈ u.attach, (s k.1 : ℤ) * m k.1 k.2, ?_⟩
  rw [Finset.mul_sum]
  push_cast
  have hattach :
      ∑ k ∈ u, (q : ℝ) * ((s k : ℝ) * ξ k ω) =
        ∑ k ∈ u.attach, (s k.1 : ℝ) * ((q : ℝ) * ξ k.1 ω) := by
    rw [← Finset.sum_attach u (fun k ↦ (q : ℝ) * ((s k : ℝ) * ξ k ω))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hattach]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hm k.1 k.2]

private lemma charFun_finset_weighted_sum {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {q : ℕ} (hodd : Odd q) {ξ : ι → Ω → ℝ} (hξ_indep : iIndepFun ξ P)
    (hξ_law : ∀ k, HasLaw (ξ k) (centeredUnifGridMeasure q) P) (s : ι → ℕ)
    (u : Finset ι) (t : ℝ) :
    charFun (P.map (fun ω ↦ ∑ k ∈ u, (s k : ℝ) * ξ k ω)) t =
      ∏ k ∈ u, centeredRoundingKernel q ((s k : ℝ) * t) := by
  have hq : 1 ≤ q := odd_pos_le hodd
  let Y : ι → Ω → ℝ := fun k ω ↦ (s k : ℝ) * ξ k ω
  have hYm : ∀ k ∈ u, AEMeasurable (Y k) P := fun k _ ↦
    ((hξ_law k).aemeasurable.const_mul (s k : ℝ))
  have hY_indep : iIndepFun (u.restrict Y) P := by
    have hfull : iIndepFun Y P :=
      hξ_indep.comp (fun k x ↦ (s k : ℝ) * x) (fun k ↦ measurable_const.mul measurable_id)
    exact hfull.precomp (g := Subtype.val) Subtype.val_injective
  have hcf := congrFun (hY_indep.charFun_map_fun_finsetSum_eq_prod hYm) t
  rw [hcf, Finset.prod_apply]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hlaw_k : P.map (Y k) = (centeredUnifGridMeasure q).map ((s k : ℝ) * ·) := by
    rw [← (hξ_law k).map_eq]
    exact ((AEMeasurable.map_map_of_aemeasurable
      (measurable_const.mul measurable_id).aemeasurable (hξ_law k).aemeasurable)).symm
  rw [hlaw_k, charFun_map_mul, charFun_centeredUnifGridMeasure hq,
    centeredRoundingKernel_neg_of_odd hq hodd]

private lemma charFun_finset_weighted_sum_two_pi_mul {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {q : ℕ} (hodd : Odd q) {ξ : ι → Ω → ℝ} (hξ_indep : iIndepFun ξ P)
    (hξ_law : ∀ k, HasLaw (ξ k) (centeredUnifGridMeasure q) P) (s : ι → ℕ)
    (u : Finset ι) (j : ℤ) :
    charFun (P.map (fun ω ↦ ∑ k ∈ u, (s k : ℝ) * ξ k ω)) (2 * Real.pi * j) =
      if (q / Nat.gcd q (u.gcd s) : ℤ) ∣ j then 1 else 0 := by
  have hq : 1 ≤ q := odd_pos_le hodd
  set d := Nat.gcd q (u.gcd s)
  have hd_dvd_q : d ∣ q := Nat.gcd_dvd_left q (u.gcd s)
  have hd_dvd_u : d ∣ u.gcd s := Nat.gcd_dvd_right q (u.gcd s)
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_q hodd.pos
  have hd_q : q = d * (q / d) := (Nat.mul_div_cancel' hd_dvd_q).symm
  rw [charFun_finset_weighted_sum hodd hξ_indep hξ_law s u (2 * Real.pi * j)]
  have hprod_eq :
      ∏ k ∈ u, centeredRoundingKernel q ((s k : ℝ) * (2 * Real.pi * j)) =
        ∏ k ∈ u, (if (q : ℤ) ∣ ((s k : ℤ) * j) then (1 : ℂ) else 0) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [show (s k : ℝ) * (2 * Real.pi * j) = 2 * Real.pi * (((s k : ℤ) * j : ℤ) : ℝ) by
        push_cast; ring,
      centeredRoundingKernel_two_pi_mul_int hq ((s k : ℤ) * j)]
  rw [hprod_eq, Finset.prod_boole]
  have hcond :
      (∀ k ∈ u, (q : ℤ) ∣ (s k : ℤ) * j) ↔ ((q / d : ℕ) : ℤ) ∣ j := by
    have hdZ_ne : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd_pos.ne'
    have hd_s : ∀ k ∈ u, ∃ a : ℕ, s k = d * a := fun k hk ↦
      hd_dvd_u.trans (Finset.gcd_dvd hk)
    constructor
    · intro hk
      have hall : ∀ k ∈ u, ((q / d : ℕ) : ℤ) ∣ ((s k / d : ℕ) : ℤ) * j := by
        intro k hkmem
        obtain ⟨a, ha⟩ := hd_s k hkmem
        have ha_div : s k / d = a := by rw [ha, Nat.mul_div_cancel_left a hd_pos]
        have hmul : (q : ℤ) ∣ (s k : ℤ) * j := hk k hkmem
        rw [hd_q, ha, Nat.cast_mul, Nat.cast_mul, mul_assoc] at hmul
        rw [ha_div]
        exact (Int.mul_dvd_mul_iff_left hdZ_ne).mp hmul
      have hgcd : ((q / d : ℕ) : ℤ) ∣ ((u.gcd s / d : ℕ) : ℤ) * j := by
        have hu_eq : ((u.gcd s / d : ℕ) : ℤ) * j =
            ((Finset.gcd u (fun k ↦ s k / d) : ℕ) : ℤ) * j := by
          have hg := Finset.gcd_mul_left (s := u) (f := fun k ↦ s k / d) (a := d)
          have hcongr : Finset.gcd u (fun k ↦ d * (s k / d)) = u.gcd s := by
            refine Finset.gcd_congr rfl fun k hkmem ↦ ?_
            exact Nat.mul_div_cancel' (hd_dvd_u.trans (Finset.gcd_dvd hkmem))
          rw [hcongr, normalize_eq] at hg
          have hg' : u.gcd s / d = Finset.gcd u (fun k ↦ s k / d) := by
            rw [hg, Nat.mul_div_cancel_left _ hd_pos]
          rw [hg']
        rw [hu_eq]
        have hm : (((Finset.gcd u (fun k ↦ s k / d) : ℕ) : ℤ) * j).natAbs =
            Finset.gcd u (fun k ↦ s k / d) * j.natAbs := by
          rw [Int.natAbs_mul, Int.natAbs_natCast]
        rw [Int.ofNat_dvd_left, hm]
        have hall_nat : ∀ k ∈ u, (q / d) ∣ (s k / d) * j.natAbs := by
          intro k hkmem
          have hk' := Int.ofNat_dvd_left.mp (hall k hkmem)
          rwa [Int.natAbs_mul, Int.natAbs_natCast] at hk'
        have hgcd_dvd : (q / d) ∣ Finset.gcd u (fun k ↦ (s k / d) * j.natAbs) :=
          Finset.dvd_gcd hall_nat
        have hmul_r : Finset.gcd u (fun k ↦ (s k / d) * j.natAbs) =
            Finset.gcd u (fun k ↦ s k / d) * j.natAbs := by
          simpa using Finset.gcd_mul_right (s := u) (f := fun k ↦ s k / d) (a := j.natAbs)
        rwa [hmul_r] at hgcd_dvd
      have hcop : Nat.Coprime (q / d) (u.gcd s / d) :=
        Nat.coprime_div_gcd_div_gcd hd_pos
      have hnat : (q / d) ∣ j.natAbs := by
        refine hcop.dvd_of_dvd_mul_left ?_
        have h1 := Int.ofNat_dvd_left.mp hgcd
        rwa [Int.natAbs_mul, Int.natAbs_natCast] at h1
      exact Int.ofNat_dvd_left.mpr hnat
    · intro hj k hkmem
      rcases hj with ⟨m, hm⟩
      obtain ⟨a, ha⟩ := hd_s k hkmem
      refine ⟨(a : ℤ) * m, ?_⟩
      calc
        (s k : ℤ) * j = ((d * a : ℕ) : ℤ) * ((q / d : ℕ) * m) := by rw [ha, hm]
        _ = ((d * (q / d) : ℕ) : ℤ) * ((a : ℤ) * m) := by push_cast; ring
        _ = (q : ℤ) * ((a : ℤ) * m) := by rw [← hd_q]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; exact h2 (hcond.mp h1)
  · exfalso; exact h1 (hcond.mpr h2)
  · rfl

private lemma centeredRoundingKernel_deriv_two_pi_mul_nat {q : ℕ} (hodd : Odd q) (m : ℕ) :
    deriv (centeredRoundingKernel q) (2 * Real.pi * m) =
      if q ∣ m then 0
      else
        (((-1 : ℝ) ^ m / (2 * q * Real.sin (Real.pi * m / q)) : ℝ) : ℂ) := by
  have hq : 1 ≤ q := odd_pos_le hodd
  have hq_pos : 0 < q := hodd.pos
  have hqR : (q : ℝ) ≠ 0 := by positivity
  set r : ℕ := m % q
  set t : ℕ := m / q
  have hm_eq : m = q * t + r := (Nat.div_add_mod m q).symm
  have hr_lt : r < q := Nat.mod_lt m hq_pos
  have hper_fn : (fun u : ℝ ↦ centeredRoundingKernel q (u + 2 * Real.pi * q * (t : ℤ))) =
      centeredRoundingKernel q :=
    funext fun u ↦ centeredRoundingKernel_add_two_pi_mul q u t
  have hderiv_shift :
      deriv (centeredRoundingKernel q) (2 * Real.pi * m) =
        deriv (centeredRoundingKernel q) (2 * Real.pi * r) := by
    have harg : (2 * Real.pi * (r : ℝ)) + 2 * Real.pi * q * ((t : ℤ) : ℝ) =
        2 * Real.pi * (m : ℝ) := by
      have hmR : (m : ℝ) = (q : ℝ) * (t : ℝ) + (r : ℝ) := by exact_mod_cast hm_eq
      rw [hmR]
      push_cast
      ring
    have hd := congrArg (fun f : ℝ → ℂ ↦ deriv f (2 * Real.pi * (r : ℝ))) hper_fn
    rw [deriv_comp_add_const, harg] at hd
    exact hd
  rw [hderiv_shift]
  by_cases hr0 : r = 0
  · have hdvd : q ∣ m := ⟨t, by rw [hm_eq, hr0, add_zero]⟩
    split_ifs
    rw [hr0, Nat.cast_zero, mul_zero, deriv_centeredRoundingKernel_zero_of_odd hodd]
  · have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hr0
    have hndvd : ¬ q ∣ m := fun h ↦ hr0 (Nat.dvd_iff_mod_eq_zero.mp h)
    split_ifs
    rw [deriv_centeredRoundingKernel_two_pi_mul_of_odd_sin hodd hr_pos hr_lt]
    have hsin_eq : Real.sin (Real.pi * (m : ℝ) / q) =
        (-1 : ℝ) ^ t * Real.sin (Real.pi * (r : ℝ) / q) := by
      have hmR : (m : ℝ) = (q : ℝ) * (t : ℝ) + (r : ℝ) := by exact_mod_cast hm_eq
      have harg : Real.pi * (m : ℝ) / q = Real.pi * (r : ℝ) / q + (t : ℕ) * Real.pi := by
        rw [hmR]
        field_simp [hqR]
        ring
      rw [harg, Real.sin_add_nat_mul_pi]
    have hpow_m : (-1 : ℝ) ^ m = (-1 : ℝ) ^ t * (-1 : ℝ) ^ r := by
      have hqt : (-1 : ℝ) ^ (q * t) = (-1 : ℝ) ^ t := by
        rw [pow_mul, hodd.neg_one_pow]
      rw [hm_eq, pow_add, hqt]
    have hsign_ne : (-1 : ℝ) ^ t ≠ 0 := pow_ne_zero t (by norm_num)
    congr 1
    rw [hsin_eq, hpow_m]
    field_simp [hqR, hsign_ne]

private lemma sum_Ico_one_div_sin_sq_mul_coprime {r a : ℕ} (hr : 1 ≤ r) (hcop : Nat.Coprime a r) :
    ∑ j ∈ Finset.Ico 1 r, 1 / Real.sin (Real.pi * (a * j : ℕ) / r) ^ 2 =
      ∑ j ∈ Finset.Ico 1 r, 1 / Real.sin (Real.pi * (j : ℝ) / r) ^ 2 := by
  have hrR : (r : ℝ) ≠ 0 := by positivity
  refine Finset.sum_bij (fun j _ ↦ (a * j) % r) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_Ico] at hj ⊢
    refine ⟨Nat.pos_of_ne_zero fun hmod ↦ ?_, Nat.mod_lt _ hr⟩
    have hdvd : r ∣ a * j := Nat.dvd_of_mod_eq_zero hmod
    have hj_dvd : r ∣ j := hcop.symm.dvd_of_dvd_mul_left hdvd
    have hle := Nat.le_of_dvd hj.1 hj_dvd
    omega
  · intro j₁ hj₁ j₂ hj₂ heq
    rw [Finset.mem_Ico] at hj₁ hj₂
    have hunit : IsUnit (a : ZMod r) := (ZMod.isUnit_iff_coprime a r).mpr hcop
    obtain ⟨u, hu⟩ := hunit
    have hz : ((u : (ZMod r)ˣ) : ZMod r) * (j₁ : ZMod r) =
        ((u : (ZMod r)ˣ) : ZMod r) * (j₂ : ZMod r) := by
      rw [hu, ← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff']
      exact heq
    have hjz : (j₁ : ZMod r) = (j₂ : ZMod r) := by
      have hinv := congrArg (fun z : ZMod r ↦ ((u⁻¹ : (ZMod r)ˣ) : ZMod r) * z) hz
      simpa [← mul_assoc] using hinv
    have hmod := (ZMod.natCast_eq_natCast_iff' j₁ j₂ r).mp hjz
    rw [Nat.mod_eq_of_lt hj₁.2, Nat.mod_eq_of_lt hj₂.2] at hmod
    exact hmod
  · intro y hy
    rw [Finset.mem_Ico] at hy
    have hunit : IsUnit (a : ZMod r) :=
      (ZMod.isUnit_iff_coprime a r).mpr hcop
    obtain ⟨u, hu⟩ := hunit
    let x : ℕ := ((u⁻¹ : (ZMod r)ˣ) * (y : ZMod r)).val
    have hne : NeZero r := ⟨by omega⟩
    have hx_lt : x < r := @ZMod.val_lt r hne _
    have hax_mod : (a * x) % r = y := by
      have hz : ((a * x : ℕ) : ZMod r) = (y : ZMod r) := by
        have hx_cast : (x : ZMod r) = (u⁻¹ : (ZMod r)ˣ) * (y : ZMod r) := by
          simp [x]
        rw [Nat.cast_mul, hx_cast, ← hu]
        simp [← mul_assoc]
      have hmod := congrArg ZMod.val hz
      rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hy.2] at hmod
      exact hmod
    refine ⟨x, Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero fun hx0 ↦ ?_, hx_lt⟩, hax_mod⟩
    rw [hx0, mul_zero, Nat.zero_mod] at hax_mod
    omega
  · intro j _
    set q' := (a * j) / r
    set rem := (a * j) % r
    have hdiv : a * j = r * q' + rem := (Nat.div_add_mod (a * j) r).symm
    have harg : Real.pi * ((a * j : ℕ) : ℝ) / r =
        Real.pi * (rem : ℝ) / r + (q' : ℕ) * Real.pi := by
      have hdivR : ((a * j : ℕ) : ℝ) = (r : ℝ) * (q' : ℝ) + (rem : ℝ) := by exact_mod_cast hdiv
      rw [hdivR]
      field_simp [hrR]
      ring
    rw [harg, Real.sin_add_nat_mul_pi, mul_pow, ← pow_mul, mul_comm q' 2, pow_mul]
    norm_num

private lemma sum_Ico_div_sin_sq_periodic_block {d r a : ℕ} (hr : 1 ≤ r)
    (hcop : Nat.Coprime a r) :
    ∑ ℓ ∈ (Finset.Ico 1 (d * r)).filter (fun ℓ ↦ ¬ r ∣ ℓ),
        1 / Real.sin (Real.pi * ((a * ℓ : ℕ) : ℝ) / r) ^ 2 =
      (d : ℝ) * ∑ j ∈ Finset.Ico 1 r, 1 / Real.sin (Real.pi * (j : ℝ) / r) ^ 2 := by
  have hrR : (r : ℝ) ≠ 0 := by positivity
  have hprod_sum :
      ∑ ℓ ∈ (Finset.Ico 1 (d * r)).filter (fun ℓ ↦ ¬ r ∣ ℓ),
          1 / Real.sin (Real.pi * ((a * ℓ : ℕ) : ℝ) / r) ^ 2 =
        ∑ p ∈ Finset.range d ×ˢ Finset.Ico 1 r,
          1 / Real.sin (Real.pi * ((a * (p.1 * r + p.2) : ℕ) : ℝ) / r) ^ 2 := by
    refine (Finset.sum_bij (fun (p : ℕ × ℕ) _ ↦ p.1 * r + p.2) ?_ ?_ ?_ ?_).symm
    · intro p hp
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at hp
      rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by nlinarith [hp.2.1], ?_⟩, ?_⟩
      · calc
          p.1 * r + p.2 < p.1 * r + r := by omega
          _ = (p.1 + 1) * r := by ring
          _ ≤ d * r := Nat.mul_le_mul_right r (by omega)
      · intro hdv
        have hrem : (p.1 * r + p.2) % r = 0 := Nat.dvd_iff_mod_eq_zero.mp hdv
        rw [Nat.mul_add_mod_of_lt hp.2.2] at hrem
        omega
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at hp₁ hp₂
      have hdiv1 : (p₁.1 * r + p₁.2) / r = p₁.1 := by
        rw [Nat.add_comm, mul_comm, Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt hp₁.2.2,
          zero_add]
      have hdiv2 : (p₂.1 * r + p₂.2) / r = p₂.1 := by
        rw [Nat.add_comm, mul_comm, Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt hp₂.2.2,
          zero_add]
      have hmod1 : (p₁.1 * r + p₁.2) % r = p₁.2 := by
        rw [Nat.mul_add_mod_of_lt hp₁.2.2]
      have hmod2 : (p₂.1 * r + p₂.2) % r = p₂.2 := by
        rw [Nat.mul_add_mod_of_lt hp₂.2.2]
      ext
      · rw [← hdiv1, ← hdiv2, heq]
      · rw [← hmod1, ← hmod2, heq]
    · intro ℓ hℓ
      rw [Finset.mem_filter, Finset.mem_Ico] at hℓ
      refine ⟨(ℓ / r, ℓ % r), Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
        Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero ?_, Nat.mod_lt _ hr⟩⟩, ?_⟩
      · exact Nat.div_lt_of_lt_mul (by linarith [hℓ.1.2])
      · exact fun hmod ↦ hℓ.2 (Nat.dvd_of_mod_eq_zero hmod)
      · rw [mul_comm (ℓ / r) r, Nat.div_add_mod]
    · intro _ _; rfl
  rw [hprod_sum, Finset.sum_product]
  have hinner : ∀ q' ∈ Finset.range d,
      ∑ j ∈ Finset.Ico 1 r, 1 / Real.sin (Real.pi * ((a * (q' * r + j) : ℕ) : ℝ) / r) ^ 2 =
        ∑ j ∈ Finset.Ico 1 r, 1 / Real.sin (Real.pi * (j : ℝ) / r) ^ 2 := by
    intro q' _
    have hcongr :
        ∑ j ∈ Finset.Ico 1 r, 1 / Real.sin (Real.pi * ((a * (q' * r + j) : ℕ) : ℝ) / r) ^ 2 =
          ∑ j ∈ Finset.Ico 1 r, 1 / Real.sin (Real.pi * ((a * j : ℕ) : ℝ) / r) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have harg : Real.pi * ((a * (q' * r + j) : ℕ) : ℝ) / r =
          Real.pi * ((a * j : ℕ) : ℝ) / r + (a * q' : ℕ) * Real.pi := by
        push_cast
        field_simp [hrR]
        ring
      rw [harg, Real.sin_add_nat_mul_pi, mul_pow, ← pow_mul, mul_comm (a * q') 2, pow_mul,
        neg_one_sq, one_pow, one_mul]
    rw [hcongr, sum_Ico_one_div_sin_sq_mul_coprime hr hcop]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma sum_Ico_leaveOneOut_sin_sq_lt {d_k s_k d : ℕ} (hd : 1 ≤ d)
    (hd_dvd_dk : d ∣ d_k) (hd_dvd_sk : d ∣ s_k) (hd_eq : d = Nat.gcd d_k s_k) (hdk : 1 ≤ d_k) :
    ∑ ℓ ∈ Finset.Ico 1 d_k,
        (if d_k ∣ s_k * ℓ then (0 : ℝ) else 1 / Real.sin (Real.pi * (s_k * ℓ : ℕ) / d_k) ^ 2) ≤
      (d_k : ℝ) ^ 2 / 3 := by
  set r_k := d_k / d
  set s_k' := s_k / d
  have hdk_eq : d_k = d * r_k := (Nat.mul_div_cancel' hd_dvd_dk).symm
  have hsk_eq : s_k = d * s_k' := (Nat.mul_div_cancel' hd_dvd_sk).symm
  have hrk_pos : 1 ≤ r_k := Nat.div_pos (Nat.le_of_dvd hdk hd_dvd_dk) hd
  have hgcd_pos : 0 < Nat.gcd d_k s_k := by rwa [← hd_eq]
  have hcop : Nat.Coprime s_k' r_k := by
    dsimp only [r_k, s_k']
    rw [hd_eq]
    exact (Nat.coprime_div_gcd_div_gcd hgcd_pos).symm
  have hdvd_iff : ∀ ℓ : ℕ, d_k ∣ s_k * ℓ ↔ r_k ∣ ℓ := by
    intro ℓ
    rw [hdk_eq, hsk_eq, mul_assoc, Nat.mul_dvd_mul_iff_left hd]
    exact ⟨fun h ↦ hcop.symm.dvd_of_dvd_mul_left h, fun h ↦ h.mul_left s_k'⟩
  have hfilt :
      ∑ ℓ ∈ Finset.Ico 1 d_k,
          (if d_k ∣ s_k * ℓ then (0 : ℝ)
          else 1 / Real.sin (Real.pi * (s_k * ℓ : ℕ) / d_k) ^ 2) =
        ∑ ℓ ∈ (Finset.Ico 1 (d * r_k)).filter (fun ℓ ↦ ¬ r_k ∣ ℓ),
          1 / Real.sin (Real.pi * ((s_k' * ℓ : ℕ) : ℝ) / r_k) ^ 2 := by
    rw [← hdk_eq, Finset.sum_filter]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    split_ifs with h1 h2 h2
    · rfl
    · exact (h2 ((hdvd_iff ℓ).mp h1)).elim
    · exact (h1 ((hdvd_iff ℓ).mpr h2)).elim
    · have harg : Real.pi * ((s_k * ℓ : ℕ) : ℝ) / d_k =
          Real.pi * ((s_k' * ℓ : ℕ) : ℝ) / r_k := by
        have hdR : (d : ℝ) ≠ 0 := by positivity
        have hdkR : (d_k : ℝ) = (d : ℝ) * (r_k : ℝ) := by exact_mod_cast hdk_eq
        have hskR : (s_k : ℝ) = (d : ℝ) * (s_k' : ℝ) := by exact_mod_cast hsk_eq
        rw [Nat.cast_mul, Nat.cast_mul, hdkR, hskR]
        field_simp [hdR]
      rw [harg]
  rw [hfilt, sum_Ico_div_sin_sq_periodic_block hrk_pos hcop]
  have hlt : (d : ℝ) * ∑ j ∈ Finset.Ico 1 r_k, 1 / Real.sin (Real.pi * (j : ℝ) / r_k) ^ 2 <
      (d : ℝ) * ((r_k : ℝ) ^ 2 / 3) :=
    mul_lt_mul_of_pos_left (sum_Ico_one_div_sin_sq_lt hrk_pos) (by positivity)
  have hle_dk : (d : ℝ) * ((r_k : ℝ) ^ 2 / 3) ≤ (d_k : ℝ) ^ 2 / 3 := by
    have hdkR : (d_k : ℝ) = (d : ℝ) * (r_k : ℝ) := by exact_mod_cast hdk_eq
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    rw [hdkR]
    nlinarith [sq_nonneg (r_k : ℝ)]
  exact hlt.le.trans hle_dk

end Helpers

/-! ### Moment and characteristic-function properties of `X = ∑ k, s_k * ξ_k` -/

section WeightedSum

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- If `ξ : Fin n → Ω → ℝ` have law `centeredUnifGridMeasure q` (`hodd : Odd q`),
then `X ω = ∑ k, s k * ξ k ω` lies in `L^r(P)` for every `r : ℝ≥0∞`. -/
theorem memLp_weightedCenteredGridSum {q n : ℕ} (hodd : Odd q) {ξ : Fin n → Ω → ℝ}
    (hξ_law : ∀ k, HasLaw (ξ k) (centeredUnifGridMeasure q) P) (s : Fin n → ℕ) (r : ℝ≥0∞) :
    MemLp (fun ω ↦ ∑ k : Fin n, (s k : ℝ) * ξ k ω) r P :=
  memLp_finset_weighted_sum (odd_pos_le hodd) hξ_law s Finset.univ r

/-- If `ξ : Fin n → Ω → ℝ` have law `centeredUnifGridMeasure q` (`hodd : Odd q`) and
`s : Fin n → ℕ`, then `q * X ∈ ℤ` almost surely, where `X ω = ∑ k, s k * ξ k ω`. -/
theorem ae_weightedCenteredGridSum_grid {q n : ℕ} (hodd : Odd q) {ξ : Fin n → Ω → ℝ}
    (hξ_law : ∀ k, HasLaw (ξ k) (centeredUnifGridMeasure q) P) (s : Fin n → ℕ) :
    ∀ᵐ ω ∂P, ∃ m : ℤ, (q : ℝ) * (∑ k : Fin n, (s k : ℝ) * ξ k ω) = m :=
  ae_grid_finset_weighted_sum (odd_pos_le hodd) hξ_law s Finset.univ

/-- Mean of `X = ∑ k, s k * ξ k` for odd `q`: `𝔼[X] = 0` (`\eqref{ew1}`). -/
theorem integral_weightedCenteredGridSum_eq_zero {q n : ℕ} (hodd : Odd q) {ξ : Fin n → Ω → ℝ}
    (hξ_law : ∀ k, HasLaw (ξ k) (centeredUnifGridMeasure q) P) (s : Fin n → ℕ) :
    ∫ ω, (∑ k : Fin n, (s k : ℝ) * ξ k ω) ∂P = 0 := by
  have hq : 1 ≤ q := odd_pos_le hodd
  have hint : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun ω ↦ (s k : ℝ) * ξ k ω) P := fun k _ ↦
    memLp_one_iff_integrable.mp ((memLp_of_hasLaw hq (hξ_law k) 1).const_mul (s k : ℝ))
  rw [integral_finsetSum Finset.univ hint]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [integral_const_mul]
  have hmean : ∫ ω, ξ k ω ∂P = 0 := by
    have hid := (hξ_law k).integral_eq
    simpa [integral_centeredUnifGridMeasure_of_odd hodd] using hid
  rw [hmean, mul_zero]

/-- Variance of `X = ∑ k, s k * ξ k` for odd `q` (`\eqref{ew2}`):
`Var[X] = ((q^2 - 1) / (12 * q^2)) * ∑ k, (s k)^2`. -/
theorem variance_weightedCenteredGridSum {q n : ℕ} (hodd : Odd q) {ξ : Fin n → Ω → ℝ}
    (hξ_indep : iIndepFun ξ P) (hξ_law : ∀ k, HasLaw (ξ k) (centeredUnifGridMeasure q) P)
    (s : Fin n → ℕ) :
    Var[fun ω ↦ ∑ k : Fin n, (s k : ℝ) * ξ k ω; P] =
      (((q : ℝ) ^ 2 - 1) / (12 * (q : ℝ) ^ 2)) * ∑ k : Fin n, (s k : ℝ) ^ 2 := by
  have hq : 1 ≤ q := odd_pos_le hodd
  have hfun : (fun ω ↦ ∑ k : Fin n, (s k : ℝ) * ξ k ω) =
      ∑ k : Fin n, (fun ω ↦ (s k : ℝ) * ξ k ω) := by
    ext ω; simp only [Finset.sum_apply]
  have hmem : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      MemLp (fun ω ↦ (s k : ℝ) * ξ k ω) 2 P := fun k _ ↦
    (memLp_of_hasLaw hq (hξ_law k) 2).const_mul (s k : ℝ)
  have hindep_prod : Set.Pairwise (Finset.univ : Finset (Fin n))
      fun i j ↦ (fun ω ↦ (s i : ℝ) * ξ i ω) ⟂ᵢ[P] (fun ω ↦ (s j : ℝ) * ξ j ω) := by
    intro i _ j _ hij
    exact (hξ_indep.indepFun hij).comp (measurable_const.mul measurable_id)
      (measurable_const.mul measurable_id)
  rw [hfun, IndepFun.variance_sum hmem hindep_prod, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [variance_const_mul]
  have hvar : Var[ξ k; P] = ((q : ℝ) ^ 2 - 1) / (12 * (q : ℝ) ^ 2) := by
    have hv := (hξ_law k).variance_eq
    simpa [variance_centeredUnifGridMeasure hq] using hv
  rw [hvar, mul_comm]

/-- Second moment `𝔼[X^2]` equals `Var[X]` for `X = ∑ k, s k * ξ k`
(`\eqref{ew1}`–`\eqref{ew2}`). -/
theorem integral_sq_weightedCenteredGridSum {q n : ℕ} (hodd : Odd q) {ξ : Fin n → Ω → ℝ}
    (hξ_indep : iIndepFun ξ P) (hξ_law : ∀ k, HasLaw (ξ k) (centeredUnifGridMeasure q) P)
    (s : Fin n → ℕ) :
    ∫ ω, (∑ k : Fin n, (s k : ℝ) * ξ k ω) ^ 2 ∂P =
      (((q : ℝ) ^ 2 - 1) / (12 * (q : ℝ) ^ 2)) * ∑ k : Fin n, (s k : ℝ) ^ 2 := by
  have hX := memLp_weightedCenteredGridSum hodd hξ_law s 2
  rw [← variance_weightedCenteredGridSum hodd hξ_indep hξ_law s,
    variance_of_integral_eq_zero hX.aemeasurable
      (integral_weightedCenteredGridSum_eq_zero hodd hξ_law s)]

/-- Characteristic function of `X = ∑ k, s k * ξ k` for odd `q` (`\eqref{s2}`–`\eqref{s3}`):
`φ_X(t) = ∏ k, centeredRoundingKernel q (s k * t)`. -/
theorem charFun_weightedCenteredGridSum {q n : ℕ} (hodd : Odd q) {ξ : Fin n → Ω → ℝ}
    (hξ_indep : iIndepFun ξ P) (hξ_law : ∀ k, HasLaw (ξ k) (centeredUnifGridMeasure q) P)
    (s : Fin n → ℕ) (t : ℝ) :
    charFun (P.map (fun ω ↦ ∑ k : Fin n, (s k : ℝ) * ξ k ω)) t =
      ∏ k : Fin n, centeredRoundingKernel q ((s k : ℝ) * t) :=
  charFun_finset_weighted_sum hodd hξ_indep hξ_law s Finset.univ t

/-- Characteristic function evaluation at integer multiples `2πj` (`\eqref{s4}`–`\eqref{s7}`):
`φ_X(2πj) = if (q / d) ∣ j then 1 else 0`, where `d = gcd q (univ.gcd s)`. -/
theorem charFun_weightedCenteredGridSum_two_pi_mul {q n : ℕ} (hodd : Odd q) {ξ : Fin n → Ω → ℝ}
    (hξ_indep : iIndepFun ξ P) (hξ_law : ∀ k, HasLaw (ξ k) (centeredUnifGridMeasure q) P)
    (s : Fin n → ℕ) (j : ℤ) :
    charFun (P.map (fun ω ↦ ∑ k : Fin n, (s k : ℝ) * ξ k ω)) (2 * Real.pi * j) =
      if (q / Nat.gcd q (Finset.univ.gcd s) : ℤ) ∣ j then 1 else 0 :=
  charFun_finset_weighted_sum_two_pi_mul hodd hξ_indep hξ_law s Finset.univ j

/-- Symmetry `-X =ᵈ X` for `X = ∑ k, s k * ξ k` when `q` is odd (`\eqref{sa1}`). -/
theorem identDistrib_neg_weightedCenteredGridSum {q n : ℕ} (hodd : Odd q) {ξ : Fin n → Ω → ℝ}
    (hξ_indep : iIndepFun ξ P) (hξ_law : ∀ k, HasLaw (ξ k) (centeredUnifGridMeasure q) P)
    (s : Fin n → ℕ) :
    IdentDistrib (fun ω ↦ -(∑ k : Fin n, (s k : ℝ) * ξ k ω))
      (fun ω ↦ ∑ k : Fin n, (s k : ℝ) * ξ k ω) P P := by
  have hq : 1 ≤ q := odd_pos_le hodd
  have hprob := hξ_indep.isProbabilityMeasure
  have hm : AEMeasurable (fun ω ↦ ∑ k : Fin n, (s k : ℝ) * ξ k ω) P :=
    (memLp_weightedCenteredGridSum hodd hξ_law s 2).aemeasurable
  refine ⟨hm.neg, hm, Measure.ext_of_charFun <| funext fun t ↦ ?_⟩
  have hneg :
      charFun (P.map (fun ω ↦ -(∑ k : Fin n, (s k : ℝ) * ξ k ω))) t =
        charFun (P.map (fun ω ↦ ∑ k : Fin n, (s k : ℝ) * ξ k ω)) (-t) := by
    rw [show (fun ω ↦ -(∑ k : Fin n, (s k : ℝ) * ξ k ω)) =
        fun ω ↦ (-1 : ℝ) * ∑ k : Fin n, (s k : ℝ) * ξ k ω by ext ω; ring,
      charFun_map_mul_comp hm, neg_one_mul]
  rw [hneg, charFun_weightedCenteredGridSum hodd hξ_indep hξ_law s (-t),
    charFun_weightedCenteredGridSum hodd hξ_indep hξ_law s t]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [mul_neg, centeredRoundingKernel_neg_of_odd hq hodd]

/-- Symmetry yields `𝔼[roundHalfUp X] = 0` for odd `q` (`\eqref{sa1}`). -/
theorem integral_roundHalfUp_weightedCenteredGridSum_eq_zero {q n : ℕ} (hodd : Odd q)
    {ξ : Fin n → Ω → ℝ} (hξ_indep : iIndepFun ξ P)
    (hξ_law : ∀ k, HasLaw (ξ k) (centeredUnifGridMeasure q) P) (s : Fin n → ℕ) :
    ∫ ω, (roundHalfUp (∑ k : Fin n, (s k : ℝ) * ξ k ω) : ℝ) ∂P = 0 := by
  have hprob := hξ_indep.isProbabilityMeasure
  let X : Ω → ℝ := fun ω ↦ ∑ k : Fin n, (s k : ℝ) * ξ k ω
  have hident := (identDistrib_neg_weightedCenteredGridSum hodd hξ_indep hξ_law s).comp
    ((measurable_from_top : Measurable (Int.cast : ℤ → ℝ)).comp measurable_roundHalfUp)
  have heq : ∫ ω, (roundHalfUp (-X ω) : ℝ) ∂P = ∫ ω, (roundHalfUp (X ω) : ℝ) ∂P :=
    hident.integral_eq
  have hae_neg : (fun ω ↦ (roundHalfUp (-X ω) : ℝ)) =ᵐ[P]
      fun ω ↦ -(roundHalfUp (X ω) : ℝ) := by
    filter_upwards [ae_weightedCenteredGridSum_grid hodd hξ_law s] with ω ⟨m, hm⟩
    rw [roundHalfUp_neg_of_odd hodd hm, Int.cast_neg]
  rw [integral_congr_ae hae_neg, integral_neg] at heq
  linarith

/-- Since `𝔼[roundHalfUp X] = 0` for odd `q`, `Var[roundHalfUp X] = 𝔼[(roundHalfUp X)^2]`
(`\eqref{sa1}`). -/
theorem variance_roundHalfUp_weightedCenteredGridSum {q n : ℕ} (hodd : Odd q)
    {ξ : Fin n → Ω → ℝ} (hξ_indep : iIndepFun ξ P)
    (hξ_law : ∀ k, HasLaw (ξ k) (centeredUnifGridMeasure q) P) (s : Fin n → ℕ) :
    Var[fun ω ↦ (roundHalfUp (∑ k : Fin n, (s k : ℝ) * ξ k ω) : ℝ); P] =
      ∫ ω, (roundHalfUp (∑ k : Fin n, (s k : ℝ) * ξ k ω) : ℝ) ^ 2 ∂P := by
  have hprob := hξ_indep.isProbabilityMeasure
  have hmem := memLp_roundHalfUp_of_memLp (memLp_weightedCenteredGridSum hodd hξ_law s 2)
  exact variance_of_integral_eq_zero hmem.aemeasurable
    (integral_roundHalfUp_weightedCenteredGridSum_eq_zero hodd hξ_indep hξ_law s)

/-! ### Bounding the two Fourier sums in `\eqref{mm2o}` -/

/-- Upper bound for the second Fourier sum in `\eqref{mm2o}` (`\eqref{sq1}`–`\eqref{sq1a}`):
its modulus is strictly less than `d^2 / (6 * q^2)` and at most `(s k₀)^2 / (6 * q^2)` for any
coordinate `k₀ : Fin n` with `0 < s k₀`. -/
theorem abs_weightedCenteredGridSum_tail_le {q n : ℕ} (hodd : Odd q) {ξ : Fin n → Ω → ℝ}
    (hξ_indep : iIndepFun ξ P) (hξ_law : ∀ k, HasLaw (ξ k) (centeredUnifGridMeasure q) P)
    (s : Fin n → ℕ) (k₀ : Fin n) (hs0 : 0 < s k₀) :
    ‖∑ j ∈ Finset.Ico 1 q,
        (((-1 : ℝ) ^ j * Real.cos (Real.pi * j / q) /
          (2 * (q : ℝ) ^ 2 * Real.sin (Real.pi * j / q) ^ 2) : ℝ) : ℂ) *
          charFun (P.map (fun ω ↦ ∑ k : Fin n, (s k : ℝ) * ξ k ω)) (2 * Real.pi * j)‖ <
        ((Nat.gcd q (Finset.univ.gcd s) : ℝ) ^ 2) / (6 * (q : ℝ) ^ 2) ∧
      ((Nat.gcd q (Finset.univ.gcd s) : ℝ) ^ 2) / (6 * (q : ℝ) ^ 2) ≤
        ((s k₀ : ℝ) ^ 2) / (6 * (q : ℝ) ^ 2) := by
  set d := Nat.gcd q (Finset.univ.gcd s)
  set J := q / d
  have hd_dvd_q : d ∣ q := Nat.gcd_dvd_left q (Finset.univ.gcd s)
  have hd_dvd_s : d ∣ s k₀ :=
    (Nat.gcd_dvd_right q (Finset.univ.gcd s)).trans (Finset.gcd_dvd (Finset.mem_univ k₀))
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_q hodd.pos
  have hJ_pos : 0 < J := Nat.div_pos (Nat.le_of_dvd hodd.pos hd_dvd_q) hd_pos
  have hq_eq : q = d * J := (Nat.mul_div_cancel' hd_dvd_q).symm
  have hsum_eq :
      ∑ j ∈ Finset.Ico 1 q,
          (((-1 : ℝ) ^ j * Real.cos (Real.pi * j / q) /
            (2 * (q : ℝ) ^ 2 * Real.sin (Real.pi * j / q) ^ 2) : ℝ) : ℂ) *
            charFun (P.map (fun ω ↦ ∑ k : Fin n, (s k : ℝ) * ξ k ω)) (2 * Real.pi * j) =
        ∑ ℓ ∈ Finset.Ico 1 d,
          (((-1 : ℝ) ^ (ℓ * J) * Real.cos (Real.pi * (ℓ * J : ℕ) / q) /
            (2 * (q : ℝ) ^ 2 * Real.sin (Real.pi * (ℓ * J : ℕ) / q) ^ 2) : ℝ) : ℂ) := by
    have hfilt :
        ∑ j ∈ Finset.Ico 1 q,
            (((-1 : ℝ) ^ j * Real.cos (Real.pi * j / q) /
              (2 * (q : ℝ) ^ 2 * Real.sin (Real.pi * j / q) ^ 2) : ℝ) : ℂ) *
              charFun (P.map (fun ω ↦ ∑ k : Fin n, (s k : ℝ) * ξ k ω)) (2 * Real.pi * j) =
          ∑ j ∈ (Finset.Ico 1 q).filter (fun j ↦ J ∣ j),
            (((-1 : ℝ) ^ j * Real.cos (Real.pi * j / q) /
              (2 * (q : ℝ) ^ 2 * Real.sin (Real.pi * j / q) ^ 2) : ℝ) : ℂ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show (2 * Real.pi * (j : ℝ)) = 2 * Real.pi * ((j : ℤ) : ℝ) by push_cast; ring,
        charFun_weightedCenteredGridSum_two_pi_mul hodd hξ_indep hξ_law s (j : ℤ)]
      have hdvd_iff : (J : ℤ) ∣ (j : ℤ) ↔ J ∣ j := Int.natCast_dvd_natCast
      split_ifs with h1 h2 h2
      · simp
      · exact (h2 (hdvd_iff.mp h1)).elim
      · exact (h1 (hdvd_iff.mpr h2)).elim
      · simp
    rw [hfilt]
    refine (Finset.sum_bij (fun ℓ _ ↦ ℓ * J) ?_ ?_ ?_ ?_).symm
    · intro ℓ hℓ
      rw [Finset.mem_Ico] at hℓ
      rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨Nat.mul_pos hℓ.1 hJ_pos, ?_⟩, dvd_mul_left J ℓ⟩
      calc
        ℓ * J < d * J := Nat.mul_lt_mul_of_pos_right hℓ.2 hJ_pos
        _ = q := hq_eq.symm
    · intro ℓ₁ _ ℓ₂ _ heq
      exact Nat.eq_of_mul_eq_mul_right hJ_pos heq
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_Ico] at hj
      rcases hj.2 with ⟨ℓ, rfl⟩
      refine ⟨ℓ, Finset.mem_Ico.mpr ⟨?_, ?_⟩, (mul_comm J ℓ).symm⟩
      · rcases ℓ with _ | ℓ
        · simp at hj
        · omega
      · exact Nat.lt_of_mul_lt_mul_left (by nlinarith [hj.1.2, hq_eq])
    · intro _ _; rfl
  have hnorm_lt :
      ‖∑ ℓ ∈ Finset.Ico 1 d,
          (((-1 : ℝ) ^ (ℓ * J) * Real.cos (Real.pi * (ℓ * J : ℕ) / q) /
            (2 * (q : ℝ) ^ 2 * Real.sin (Real.pi * (ℓ * J : ℕ) / q) ^ 2) : ℝ) : ℂ)‖ <
        ((d : ℝ) ^ 2) / (6 * (q : ℝ) ^ 2) := by
    calc
      ‖∑ ℓ ∈ Finset.Ico 1 d,
          (((-1 : ℝ) ^ (ℓ * J) * Real.cos (Real.pi * (ℓ * J : ℕ) / q) /
            (2 * (q : ℝ) ^ 2 * Real.sin (Real.pi * (ℓ * J : ℕ) / q) ^ 2) : ℝ) : ℂ)‖
          ≤ ∑ ℓ ∈ Finset.Ico 1 d,
              ‖(((-1 : ℝ) ^ (ℓ * J) * Real.cos (Real.pi * (ℓ * J : ℕ) / q) /
                (2 * (q : ℝ) ^ 2 * Real.sin (Real.pi * (ℓ * J : ℕ) / q) ^ 2) : ℝ) : ℂ)‖ :=
            norm_sum_le _ _
      _ ≤ ∑ ℓ ∈ Finset.Ico 1 d,
            1 / (2 * (q : ℝ) ^ 2 * Real.sin (Real.pi * (ℓ : ℝ) / d) ^ 2) := by
          refine Finset.sum_le_sum fun ℓ _ ↦ ?_
          rw [Complex.norm_real, Real.norm_eq_abs, abs_div]
          have hangle : Real.pi * ((ℓ * J : ℕ) : ℝ) / q = Real.pi * (ℓ : ℝ) / d := by
            have hq_cast : (q : ℝ) = (d : ℝ) * (J : ℝ) := by exact_mod_cast hq_eq
            have hJR : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ_pos.ne'
            rw [Nat.cast_mul, hq_cast]
            field_simp [hJR]
          have hden_nn : 0 ≤ 2 * (q : ℝ) ^ 2 * Real.sin (Real.pi * (ℓ : ℝ) / d) ^ 2 := by
            positivity
          rw [hangle, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg hden_nn]
          exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hden_nn
      _ = (1 / (2 * (q : ℝ) ^ 2)) *
            ∑ ℓ ∈ Finset.Ico 1 d, 1 / Real.sin (Real.pi * (ℓ : ℝ) / d) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          ring
      _ < (1 / (2 * (q : ℝ) ^ 2)) * ((d : ℝ) ^ 2 / 3) := by
          have hpos : 0 < 1 / (2 * (q : ℝ) ^ 2) := by
            have hqR : (0 : ℝ) < q := by exact_mod_cast hodd.pos
            positivity
          exact mul_lt_mul_of_pos_left (sum_Ico_one_div_sin_sq_lt hd_pos) hpos
      _ = ((d : ℝ) ^ 2) / (6 * (q : ℝ) ^ 2) := by ring
  refine ⟨by rw [hsum_eq]; exact hnorm_lt, ?_⟩
  have hle : (d : ℝ) ≤ (s k₀ : ℝ) := by exact_mod_cast Nat.le_of_dvd hs0 hd_dvd_s
  have hd0 : (0 : ℝ) ≤ d := by positivity
  gcongr

/-- Derivative of the characteristic function `φ_X(t)` expressed via leave-one-out characteristic
functions (`\eqref{sq3}`):
`φ_X'(t) = ∑ k, s_k * centeredRoundingKernel' q (s_k * t) * φ_{X_k}(t)`. -/
theorem deriv_charFun_weightedCenteredGridSum {q n : ℕ} (hodd : Odd q) {ξ : Fin n → Ω → ℝ}
    (hξ_indep : iIndepFun ξ P) (hξ_law : ∀ k, HasLaw (ξ k) (centeredUnifGridMeasure q) P)
    (s : Fin n → ℕ) (t : ℝ) :
    deriv (charFun (P.map (fun ω ↦ ∑ k : Fin n, (s k : ℝ) * ξ k ω))) t =
      ∑ k : Fin n,
        (s k : ℂ) * deriv (centeredRoundingKernel q) ((s k : ℝ) * t) *
          charFun (P.map (fun ω ↦ ∑ i ∈ Finset.univ.erase k, (s i : ℝ) * ξ i ω)) t := by
  have hfun : charFun (P.map (fun ω ↦ ∑ k : Fin n, (s k : ℝ) * ξ k ω)) =
      ∏ k : Fin n, fun u : ℝ ↦ centeredRoundingKernel q ((s k : ℝ) * u) := by
    ext u
    rw [Finset.prod_apply, charFun_weightedCenteredGridSum hodd hξ_indep hξ_law s u]
  have hd : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      HasDerivAt (fun u : ℝ ↦ centeredRoundingKernel q ((s k : ℝ) * u))
        ((s k : ℂ) * deriv (centeredRoundingKernel q) ((s k : ℝ) * t)) t := by
    intro k _
    have hk_diff : DifferentiableAt ℝ (centeredRoundingKernel q) ((s k : ℝ) * t) :=
      (contDiff_centeredRoundingKernel q).differentiable one_ne_zero ((s k : ℝ) * t)
    have hmul : HasDerivAt (fun u : ℝ ↦ (s k : ℝ) * u) (s k : ℝ) t := by
      have h0 := (hasDerivAt_id t).const_mul (s k : ℝ)
      simpa only [id_eq, mul_one] using h0
    have hcomp : HasDerivAt (fun u : ℝ ↦ centeredRoundingKernel q ((s k : ℝ) * u))
        ((s k : ℝ) • deriv (centeredRoundingKernel q) ((s k : ℝ) * t)) t :=
      (hk_diff.hasDerivAt).scomp t hmul
    convert hcomp using 1
  rw [hfun, (HasDerivAt.finsetProd hd).deriv]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [charFun_finset_weighted_sum hodd hξ_indep hξ_law s (Finset.univ.erase k) t,
    smul_eq_mul, mul_comm]

/-- Evaluation of the leave-one-out characteristic function at `2πj` (`\eqref{sq7}`):
`φ_{X_k}(2πj) = if J_k ∣ j then 1 else 0`, where `d_k = gcd q ((univ.erase k).gcd s)` and
`J_k = q / d_k`. -/
theorem charFun_leaveOneOut_two_pi_mul {q n : ℕ} (hodd : Odd q) {ξ : Fin n → Ω → ℝ}
    (hξ_indep : iIndepFun ξ P) (hξ_law : ∀ k, HasLaw (ξ k) (centeredUnifGridMeasure q) P)
    (s : Fin n → ℕ) (k : Fin n) (j : ℤ) :
    charFun (P.map (fun ω ↦ ∑ i ∈ Finset.univ.erase k, (s i : ℝ) * ξ i ω)) (2 * Real.pi * j) =
      if (q / Nat.gcd q ((Finset.univ.erase k).gcd s) : ℤ) ∣ j then 1 else 0 :=
  charFun_finset_weighted_sum_two_pi_mul hodd hξ_indep hξ_law s (Finset.univ.erase k) j

/-- Explicit decomposition of the first Fourier sum in `\eqref{mm2o}` via leave-one-out
sums over multiples of `J_k = q / d_k` (`\eqref{sq8}`). -/
theorem sum_leaveOneOut_deriv_eq {q n : ℕ} (hodd : Odd q) {ξ : Fin n → Ω → ℝ}
    (hξ_indep : iIndepFun ξ P) (hξ_law : ∀ k, HasLaw (ξ k) (centeredUnifGridMeasure q) P)
    (s : Fin n → ℕ) :
    ∑ j ∈ Finset.Ico 1 q,
        (((-1 : ℝ) ^ j / ((q : ℝ) * Real.sin (Real.pi * j / q)) : ℝ) : ℂ) *
          deriv (charFun (P.map (fun ω ↦ ∑ k : Fin n, (s k : ℝ) * ξ k ω))) (2 * Real.pi * j) =
      ∑ k : Fin n,
        (((s k : ℝ) / (2 * (q : ℝ) ^ 2) *
          ∑ ℓ ∈ Finset.Ico 1 (Nat.gcd q ((Finset.univ.erase k).gcd s)),
            if Nat.gcd q ((Finset.univ.erase k).gcd s) ∣ s k * ℓ then (0 : ℝ)
            else
              (-1 : ℝ) ^ ((s k + 1) * ℓ) /
                (Real.sin (Real.pi * ℓ / Nat.gcd q ((Finset.univ.erase k).gcd s)) *
                  Real.sin (Real.pi * (s k * ℓ : ℕ) /
                    Nat.gcd q ((Finset.univ.erase k).gcd s))) : ℝ) : ℂ) := by
  have hswap :
      ∑ j ∈ Finset.Ico 1 q,
          (((-1 : ℝ) ^ j / ((q : ℝ) * Real.sin (Real.pi * j / q)) : ℝ) : ℂ) *
            deriv (charFun (P.map (fun ω ↦ ∑ k : Fin n, (s k : ℝ) * ξ k ω)))
              (2 * Real.pi * j) =
        ∑ k : Fin n, ∑ j ∈ Finset.Ico 1 q,
          (((-1 : ℝ) ^ j / ((q : ℝ) * Real.sin (Real.pi * j / q)) : ℝ) : ℂ) *
            ((s k : ℂ) * deriv (centeredRoundingKernel q) ((s k : ℝ) * (2 * Real.pi * j)) *
              charFun (P.map (fun ω ↦ ∑ i ∈ Finset.univ.erase k, (s i : ℝ) * ξ i ω))
                (2 * Real.pi * j)) := by
    simp_rw [deriv_charFun_weightedCenteredGridSum hodd hξ_indep hξ_law s, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  set d_k := Nat.gcd q ((Finset.univ.erase k).gcd s)
  set J_k := q / d_k
  have hd_dvd_q : d_k ∣ q := Nat.gcd_dvd_left q ((Finset.univ.erase k).gcd s)
  have hd_pos : 0 < d_k := Nat.pos_of_dvd_of_pos hd_dvd_q hodd.pos
  have hJ_pos : 0 < J_k := Nat.div_pos (Nat.le_of_dvd hodd.pos hd_dvd_q) hd_pos
  have hJ_odd : Odd J_k := hodd.of_dvd_nat (Nat.div_dvd_of_dvd hd_dvd_q)
  have hq_eq : q = d_k * J_k := (Nat.mul_div_cancel' hd_dvd_q).symm
  have hfilt :
      ∑ j ∈ Finset.Ico 1 q,
          (((-1 : ℝ) ^ j / ((q : ℝ) * Real.sin (Real.pi * j / q)) : ℝ) : ℂ) *
            ((s k : ℂ) * deriv (centeredRoundingKernel q) ((s k : ℝ) * (2 * Real.pi * j)) *
              charFun (P.map (fun ω ↦ ∑ i ∈ Finset.univ.erase k, (s i : ℝ) * ξ i ω))
                (2 * Real.pi * j)) =
        ∑ j ∈ (Finset.Ico 1 q).filter (fun j ↦ J_k ∣ j),
          (((-1 : ℝ) ^ j / ((q : ℝ) * Real.sin (Real.pi * j / q)) : ℝ) : ℂ) *
            ((s k : ℂ) * deriv (centeredRoundingKernel q) (2 * Real.pi * (s k * j : ℕ))) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (2 * Real.pi * (j : ℝ)) = 2 * Real.pi * ((j : ℤ) : ℝ) by push_cast; ring,
      charFun_leaveOneOut_two_pi_mul hodd hξ_indep hξ_law s k (j : ℤ),
      show (s k : ℝ) * (2 * Real.pi * ((j : ℤ) : ℝ)) = 2 * Real.pi * ((s k * j : ℕ) : ℝ) by
        push_cast; ring]
    have hdvd_iff : (J_k : ℤ) ∣ (j : ℤ) ↔ J_k ∣ j := Int.natCast_dvd_natCast
    split_ifs with h1 h2 h2
    · simp
    · exact (h2 (hdvd_iff.mp h1)).elim
    · exact (h1 (hdvd_iff.mpr h2)).elim
    · simp
  rw [hfilt]
  have hbij :
      ∑ j ∈ (Finset.Ico 1 q).filter (fun j ↦ J_k ∣ j),
          (((-1 : ℝ) ^ j / ((q : ℝ) * Real.sin (Real.pi * j / q)) : ℝ) : ℂ) *
            ((s k : ℂ) * deriv (centeredRoundingKernel q) (2 * Real.pi * (s k * j : ℕ))) =
        ∑ ℓ ∈ Finset.Ico 1 d_k,
          (((-1 : ℝ) ^ (ℓ * J_k) / ((q : ℝ) * Real.sin (Real.pi * (ℓ * J_k : ℕ) / q)) : ℝ) : ℂ) *
            ((s k : ℂ) *
              deriv (centeredRoundingKernel q) (2 * Real.pi * (s k * (ℓ * J_k) : ℕ))) := by
    refine (Finset.sum_bij (fun ℓ _ ↦ ℓ * J_k) ?_ ?_ ?_ ?_).symm
    · intro ℓ hℓ
      rw [Finset.mem_Ico] at hℓ
      rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨Nat.mul_pos hℓ.1 hJ_pos, ?_⟩, dvd_mul_left J_k ℓ⟩
      calc
        ℓ * J_k < d_k * J_k := Nat.mul_lt_mul_of_pos_right hℓ.2 hJ_pos
        _ = q := hq_eq.symm
    · intro ℓ₁ _ ℓ₂ _ heq
      exact Nat.eq_of_mul_eq_mul_right hJ_pos heq
    · intro j hj
      rw [Finset.mem_filter, Finset.mem_Ico] at hj
      rcases hj.2 with ⟨ℓ, rfl⟩
      refine ⟨ℓ, Finset.mem_Ico.mpr ⟨?_, ?_⟩, (mul_comm J_k ℓ).symm⟩
      · rcases ℓ with _ | ℓ
        · simp at hj
        · omega
      · exact Nat.lt_of_mul_lt_mul_left (by nlinarith [hj.1.2, hq_eq])
    · intro _ _; rfl
  rw [hbij, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [centeredRoundingKernel_deriv_two_pi_mul_nat hodd (s k * (ℓ * J_k))]
  have hdvd_iff : q ∣ s k * (ℓ * J_k) ↔ d_k ∣ s k * ℓ := by
    rw [hq_eq, show s k * (ℓ * J_k) = (s k * ℓ) * J_k by ring]
    exact Nat.mul_dvd_mul_iff_right hJ_pos
  have hangle1 : Real.pi * ((ℓ * J_k : ℕ) : ℝ) / q = Real.pi * (ℓ : ℝ) / d_k := by
    have hqR : (q : ℝ) = (d_k : ℝ) * (J_k : ℝ) := by exact_mod_cast hq_eq
    have hJR : (J_k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ_pos.ne'
    rw [Nat.cast_mul, hqR]
    field_simp [hJR]
  have hangle2 : Real.pi * ((s k * (ℓ * J_k) : ℕ) : ℝ) / q =
      Real.pi * ((s k * ℓ : ℕ) : ℝ) / d_k := by
    have hqR : (q : ℝ) = (d_k : ℝ) * (J_k : ℝ) := by exact_mod_cast hq_eq
    have hJR : (J_k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hJ_pos.ne'
    simp only [Nat.cast_mul]
    rw [hqR]
    field_simp [hJR]
  have hsign1 : (-1 : ℝ) ^ (ℓ * J_k) = (-1 : ℝ) ^ ℓ := by
    rw [mul_comm, pow_mul, hJ_odd.neg_one_pow]
  have hsign2 : (-1 : ℝ) ^ (s k * (ℓ * J_k)) = (-1 : ℝ) ^ (s k * ℓ) := by
    rw [show s k * (ℓ * J_k) = J_k * (s k * ℓ) by ring, pow_mul, hJ_odd.neg_one_pow]
  have hsign3 : (-1 : ℝ) ^ ℓ * (-1 : ℝ) ^ (s k * ℓ) = (-1 : ℝ) ^ ((s k + 1) * ℓ) := by
    rw [← pow_add, show ℓ + s k * ℓ = (s k + 1) * ℓ by ring]
  split_ifs with h1 h2 h2
  · simp
  · exact (h2 (hdvd_iff.mp h1)).elim
  · exact (h1 (hdvd_iff.mpr h2)).elim
  · have hskC : ((s k : ℕ) : ℂ) = ((s k : ℝ) : ℂ) := rfl
    rw [hskC, ← Complex.ofReal_mul, ← Complex.ofReal_mul, hangle1, hangle2, hsign1, hsign2]
    have hdiv_eq :
        (-1 : ℝ) ^ ℓ / ((q : ℝ) * Real.sin (Real.pi * (ℓ : ℝ) / d_k)) *
            ((s k : ℝ) * ((-1 : ℝ) ^ (s k * ℓ) /
              (2 * (q : ℝ) * Real.sin (Real.pi * ((s k * ℓ : ℕ) : ℝ) / d_k)))) =
          (s k : ℝ) / (2 * (q : ℝ) ^ 2) *
            (((-1 : ℝ) ^ ℓ * (-1 : ℝ) ^ (s k * ℓ)) /
              (Real.sin (Real.pi * (ℓ : ℝ) / d_k) *
                Real.sin (Real.pi * ((s k * ℓ : ℕ) : ℝ) / d_k))) := by
      ring
    rw [hdiv_eq, hsign3, Complex.ofReal_mul]

/-- Upper bound on the modulus of the first Fourier sum in `\eqref{mm2o}` (`\eqref{ss4}`):
bounded by `(1 / (6 * q^2)) * ∑ k, s_k * d_k^2`, where `d_k = gcd q ((univ.erase k).gcd s)`. -/
theorem abs_weightedCenteredGridSum_deriv_sum_le {q n : ℕ} (hodd : Odd q) {ξ : Fin n → Ω → ℝ}
    (hξ_indep : iIndepFun ξ P) (hξ_law : ∀ k, HasLaw (ξ k) (centeredUnifGridMeasure q) P)
    (s : Fin n → ℕ) :
    ‖∑ j ∈ Finset.Ico 1 q,
        (((-1 : ℝ) ^ j / ((q : ℝ) * Real.sin (Real.pi * j / q)) : ℝ) : ℂ) *
          deriv (charFun (P.map (fun ω ↦ ∑ k : Fin n, (s k : ℝ) * ξ k ω)))
            (2 * Real.pi * j)‖ ≤
      (1 / (6 * (q : ℝ) ^ 2)) *
        ∑ k : Fin n, (s k : ℝ) * (Nat.gcd q ((Finset.univ.erase k).gcd s) : ℝ) ^ 2 := by
  rw [sum_leaveOneOut_deriv_eq hodd hξ_indep hξ_law s, ← Complex.ofReal_sum,
    Complex.norm_real, Real.norm_eq_abs, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  set d_k := Nat.gcd q ((Finset.univ.erase k).gcd s)
  set d := Nat.gcd q (Finset.univ.gcd s)
  have hd_dvd_q : d ∣ q := Nat.gcd_dvd_left q (Finset.univ.gcd s)
  have hdk_dvd_q : d_k ∣ q := Nat.gcd_dvd_left q ((Finset.univ.erase k).gcd s)
  have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd_q hodd.pos
  have hdk_pos : 1 ≤ d_k := Nat.pos_of_dvd_of_pos hdk_dvd_q hodd.pos
  have hd_eq : d = Nat.gcd d_k (s k) := by
    have hinsert : insert k (Finset.univ.erase k) = (Finset.univ : Finset (Fin n)) :=
      Finset.insert_erase (Finset.mem_univ k)
    have hgcd_eq : Finset.univ.gcd s = Nat.gcd (s k) ((Finset.univ.erase k).gcd s) := by
      nth_rw 1 [← hinsert]
      rw [Finset.gcd_insert]
      rfl
    rw [show d = Nat.gcd q (Finset.univ.gcd s) from rfl, hgcd_eq, Nat.gcd_left_comm,
      Nat.gcd_comm (s k) _]
  have hd_dvd_dk : d ∣ d_k := by rw [hd_eq]; exact Nat.gcd_dvd_left d_k (s k)
  have hd_dvd_sk : d ∣ s k := by rw [hd_eq]; exact Nat.gcd_dvd_right d_k (s k)
  set S_k : ℝ := ∑ ℓ ∈ Finset.Ico 1 d_k,
    if d_k ∣ s k * ℓ then (0 : ℝ)
    else (-1 : ℝ) ^ ((s k + 1) * ℓ) /
      (Real.sin (Real.pi * ℓ / d_k) * Real.sin (Real.pi * (s k * ℓ : ℕ) / d_k))
  have hS_sq : S_k ^ 2 ≤ ((d_k : ℝ) ^ 2 / 3) ^ 2 := by
    let f : ℕ → ℝ := fun ℓ ↦ 1 / Real.sin (Real.pi * (ℓ : ℝ) / d_k)
    let g : ℕ → ℝ := fun ℓ ↦
      if d_k ∣ s k * ℓ then 0 else (-1 : ℝ) ^ ((s k + 1) * ℓ) /
        Real.sin (Real.pi * (s k * ℓ : ℕ) / d_k)
    have hfg : S_k = ∑ ℓ ∈ Finset.Ico 1 d_k, f ℓ * g ℓ := by
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      dsimp only [f, g]
      split_ifs <;> ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico 1 d_k) f g
    rw [← hfg] at hcs
    have hsum1 : ∑ ℓ ∈ Finset.Ico 1 d_k, f ℓ ^ 2 ≤ (d_k : ℝ) ^ 2 / 3 := by
      have hcongr : ∑ ℓ ∈ Finset.Ico 1 d_k, f ℓ ^ 2 =
          ∑ ℓ ∈ Finset.Ico 1 d_k, 1 / Real.sin (Real.pi * (ℓ : ℝ) / d_k) ^ 2 := by
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        dsimp only [f]; ring
      rw [hcongr]
      exact (sum_Ico_one_div_sin_sq_lt hdk_pos).le
    have hsum2 : ∑ ℓ ∈ Finset.Ico 1 d_k, g ℓ ^ 2 ≤ (d_k : ℝ) ^ 2 / 3 := by
      have hcongr : ∑ ℓ ∈ Finset.Ico 1 d_k, g ℓ ^ 2 =
          ∑ ℓ ∈ Finset.Ico 1 d_k,
            if d_k ∣ s k * ℓ then (0 : ℝ)
            else 1 / Real.sin (Real.pi * ((s k * ℓ : ℕ) : ℝ) / d_k) ^ 2 := by
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        dsimp only [g]
        split_ifs with h
        · simp
        · rw [div_pow, ← pow_mul, mul_comm ((s k + 1) * ℓ) 2, pow_mul, neg_one_sq, one_pow,
            one_div]
      rw [hcongr]
      exact sum_Ico_leaveOneOut_sin_sq_lt hd_pos hd_dvd_dk hd_dvd_sk hd_eq hdk_pos
    have hsum2_nn : 0 ≤ ∑ ℓ ∈ Finset.Ico 1 d_k, g ℓ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    calc
      S_k ^ 2 ≤ (∑ ℓ ∈ Finset.Ico 1 d_k, f ℓ ^ 2) * ∑ ℓ ∈ Finset.Ico 1 d_k, g ℓ ^ 2 := hcs
      _ ≤ ((d_k : ℝ) ^ 2 / 3) * ((d_k : ℝ) ^ 2 / 3) :=
          mul_le_mul hsum1 hsum2 hsum2_nn (by positivity)
      _ = ((d_k : ℝ) ^ 2 / 3) ^ 2 := by ring
  have hS_abs : |S_k| ≤ (d_k : ℝ) ^ 2 / 3 :=
    abs_le.mpr (abs_le_of_sq_le_sq' hS_sq (by positivity))
  change |(s k : ℝ) / (2 * (q : ℝ) ^ 2) * S_k| ≤ _
  rw [abs_mul, abs_of_nonneg (by positivity)]
  calc
    ((s k : ℝ) / (2 * (q : ℝ) ^ 2)) * |S_k|
        ≤ ((s k : ℝ) / (2 * (q : ℝ) ^ 2)) * ((d_k : ℝ) ^ 2 / 3) :=
          mul_le_mul_of_nonneg_left hS_abs (by positivity)
    _ = (1 / (6 * (q : ℝ) ^ 2)) * ((s k : ℝ) * (d_k : ℝ) ^ 2) := by ring

/-! ### Main Sheppard error bounds (`2 ≤ n`, `\eqref{ss5}` and `\eqref{ss7}`) -/

private lemma fin_add_one_ne_self {n : ℕ} (hn : 2 ≤ n) (k : Fin n) :
    k + ⟨1, by omega⟩ ≠ k := by
  intro h
  have hv : (k.1 + 1) % n = k.1 := by
    have hv' := congrArg Fin.val h
    simpa [Fin.val_add] using hv'
  have hk_lt : k.1 < n := k.2
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hk_lt) with hlt | heq
  · rw [Nat.mod_eq_of_lt hlt] at hv
    omega
  · rw [← Nat.succ_eq_add_one, heq, Nat.mod_self] at hv
    omega

/-- Cyclic Hölder inequality (`\eqref{ss5}`): for `2 ≤ n` and positive weights `s : Fin n → ℕ`,
`∑ k, s_k * d_k^2 ≤ ∑ k, s_k^3`, where `d_k = gcd q ((univ.erase k).gcd s)`. -/
theorem sum_mul_gcd_sq_le_sum_cube {q n : ℕ} (hn : 2 ≤ n) (s : Fin n → ℕ)
    (hs : ∀ k, 0 < s k) :
    ∑ k : Fin n, (s k : ℝ) * (Nat.gcd q ((Finset.univ.erase k).gcd s) : ℝ) ^ 2 ≤
      ∑ k : Fin n, (s k : ℝ) ^ 3 := by
  have : NeZero n := ⟨by omega⟩
  let step : Fin n := ⟨1, by omega⟩
  have hk_ne : ∀ k : Fin n, k + step ≠ k := fin_add_one_ne_self hn
  have hd_le : ∀ k : Fin n,
      (Nat.gcd q ((Finset.univ.erase k).gcd s) : ℝ) ≤ (s (k + step) : ℝ) := by
    intro k
    have hd_dvd : Nat.gcd q ((Finset.univ.erase k).gcd s) ∣ s (k + step) :=
      (Nat.gcd_dvd_right _ _).trans
        (Finset.gcd_dvd (Finset.mem_erase.mpr ⟨hk_ne k, Finset.mem_univ _⟩))
    exact_mod_cast Nat.le_of_dvd (hs (k + step)) hd_dvd
  have hpq : Real.HolderConjugate (3 : ℝ) (3 / 2 : ℝ) := by
    refine ⟨by norm_num, by norm_num, by norm_num⟩
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (s := (Finset.univ : Finset (Fin n)))
    (f := fun k ↦ (s k : ℝ))
    (g := fun k ↦ (Nat.gcd q ((Finset.univ.erase k).gcd s) : ℝ) ^ 2)
    hpq (fun k _ ↦ by positivity) (fun k _ ↦ by positivity)
  have hsum_d :
      ∑ k : Fin n, ((Nat.gcd q ((Finset.univ.erase k).gcd s) : ℝ) ^ 2) ^ (3 / 2 : ℝ) ≤
        ∑ k : Fin n, (s k : ℝ) ^ (3 : ℝ) := by
    have hcyc : ∑ k : Fin n, (s (k + step) : ℝ) ^ (3 : ℝ) = ∑ k : Fin n, (s k : ℝ) ^ (3 : ℝ) :=
      Equiv.sum_comp (Equiv.addRight step) (fun k ↦ (s k : ℝ) ^ (3 : ℝ))
    rw [← hcyc]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hpow :
        ((Nat.gcd q ((Finset.univ.erase k).gcd s) : ℝ) ^ 2) ^ (3 / 2 : ℝ) =
          (Nat.gcd q ((Finset.univ.erase k).gcd s) : ℝ) ^ (3 : ℝ) := by
      rw [show (Nat.gcd q ((Finset.univ.erase k).gcd s) : ℝ) ^ 2 =
          (Nat.gcd q ((Finset.univ.erase k).gcd s) : ℝ) ^ (2 : ℝ) by norm_cast,
        ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hpow]
    exact Real.rpow_le_rpow (by positivity) (hd_le k) (by norm_num)
  have hS_pos : 0 ≤ ∑ k : Fin n, (s k : ℝ) ^ (3 : ℝ) :=
    Finset.sum_nonneg fun k _ ↦ by positivity
  have hL :
      (∑ k : Fin n, (s k : ℝ) ^ (3 : ℝ)) ^ (1 / (3 : ℝ)) *
        (∑ k : Fin n, ((Nat.gcd q ((Finset.univ.erase k).gcd s) : ℝ) ^ 2) ^ (3 / 2 : ℝ)) ^
          (1 / (3 / 2 : ℝ)) ≤
        (∑ k : Fin n, (s k : ℝ) ^ (3 : ℝ)) ^ (1 / (3 : ℝ)) *
          (∑ k : Fin n, (s k : ℝ) ^ (3 : ℝ)) ^ (2 / (3 : ℝ)) := by
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hS_pos _)
    rw [show (1 / (3 / 2 : ℝ) : ℝ) = 2 / 3 by norm_num]
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum_d (by norm_num)
  have hprod_eq :
      (∑ k : Fin n, (s k : ℝ) ^ (3 : ℝ)) ^ (1 / (3 : ℝ)) *
        (∑ k : Fin n, (s k : ℝ) ^ (3 : ℝ)) ^ (2 / (3 : ℝ)) =
        ∑ k : Fin n, (s k : ℝ) ^ 3 := by
    by_cases hzero : ∑ k : Fin n, (s k : ℝ) ^ (3 : ℝ) = 0
    · simp only [hzero, Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)]
      symm
      simpa using hzero
    · rw [← Real.rpow_add (lt_of_le_of_ne hS_pos (Ne.symm hzero))]
      norm_num
  exact hholder.trans (hL.trans_eq hprod_eq)

/-- Sheppard's correction second-moment error bound (`\eqref{ss7}`): for odd `q`, `2 ≤ n`,
positive integer weights `s : Fin n → ℕ`, and i.i.d. `ξ_k ~ centeredUnifGridMeasure q`,
`|𝔼[(roundHalfUp X)^2] - (𝔼[X^2] + 1/12)| ≤
(1 + ∑ s_k^3 + (min_k s_k)^2) / (6 q^2) ≤ (∑ s_k^3) / (3 q^2)`. -/
theorem abs_integral_sq_roundHalfUp_sub_le {q n : ℕ} (hodd : Odd q) (hn : 2 ≤ n)
    {ξ : Fin n → Ω → ℝ} (hξ_indep : iIndepFun ξ P)
    (hξ_law : ∀ k, HasLaw (ξ k) (centeredUnifGridMeasure q) P) (s : Fin n → ℕ)
    (hs : ∀ k, 0 < s k) :
    |∫ ω, (roundHalfUp (∑ k : Fin n, (s k : ℝ) * ξ k ω) : ℝ) ^ 2 ∂P -
        (∫ ω, (∑ k : Fin n, (s k : ℝ) * ξ k ω) ^ 2 ∂P + 1 / 12)| ≤
      (1 + (∑ k : Fin n, (s k : ℝ) ^ 3) +
        ((Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) s : ℕ) : ℝ) ^ 2) /
          (6 * (q : ℝ) ^ 2) ∧
      (1 + (∑ k : Fin n, (s k : ℝ) ^ 3) +
        ((Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) s : ℕ) : ℝ) ^ 2) /
          (6 * (q : ℝ) ^ 2) ≤
        (∑ k : Fin n, (s k : ℝ) ^ 3) / (3 * (q : ℝ) ^ 2) := by
  have hprob := hξ_indep.isProbabilityMeasure
  have hmem := memLp_weightedCenteredGridSum hodd hξ_law s 2
  have hgrid := ae_weightedCenteredGridSum_grid hodd hξ_law s
  have hmom := integral_roundHalfUp_sq_eq_of_odd hodd hgrid hmem
  set X : Ω → ℝ := fun ω ↦ ∑ k : Fin n, (s k : ℝ) * ξ k ω
  set S₁ : ℂ := ∑ j ∈ Finset.Ico 1 q,
    (((-1 : ℝ) ^ j / ((q : ℝ) * Real.sin (Real.pi * j / q)) : ℝ) : ℂ) *
      deriv (charFun (P.map X)) (2 * Real.pi * j)
  set S₂ : ℂ := ∑ j ∈ Finset.Ico 1 q,
    (((-1 : ℝ) ^ j * Real.cos (Real.pi * j / q) /
      (2 * (q : ℝ) ^ 2 * Real.sin (Real.pi * j / q) ^ 2) : ℝ) : ℂ) *
      charFun (P.map X) (2 * Real.pi * j)
  have hdiffC :
      ((∫ ω, (roundHalfUp (X ω) : ℝ) ^ 2 ∂P - (∫ ω, X ω ^ 2 ∂P + 1 / 12) : ℝ) : ℂ) =
        (-(1 / (12 * (q : ℂ) ^ 2)) - S₁ + S₂) := by
    push_cast
    linear_combination hmom
  have hdiff_norm :
      |∫ ω, (roundHalfUp (X ω) : ℝ) ^ 2 ∂P - (∫ ω, X ω ^ 2 ∂P + 1 / 12)| =
        ‖-(1 / (12 * (q : ℂ) ^ 2)) - S₁ + S₂‖ := by
    rw [← hdiffC, Complex.norm_real, Real.norm_eq_abs]
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨k₀, _, hk₀_eq⟩ := Finset.exists_mem_eq_inf' hne s
  have htail := abs_weightedCenteredGridSum_tail_le hodd hξ_indep hξ_law s k₀ (hs k₀)
  have hS₂_le : ‖S₂‖ ≤ ((Finset.univ.inf' hne s : ℕ) : ℝ) ^ 2 / (6 * (q : ℝ) ^ 2) := by
    have hlt := htail.1.le.trans htail.2
    simpa [S₂, X, hk₀_eq] using hlt
  have hS₁_le : ‖S₁‖ ≤ (∑ k : Fin n, (s k : ℝ) ^ 3) / (6 * (q : ℝ) ^ 2) := by
    have h1 := abs_weightedCenteredGridSum_deriv_sum_le hodd hξ_indep hξ_law s
    have h2 := sum_mul_gcd_sq_le_sum_cube (q := q) hn s hs
    have hq_nn : 0 ≤ (1 / (6 * (q : ℝ) ^ 2)) := by positivity
    calc
      ‖S₁‖ ≤ (1 / (6 * (q : ℝ) ^ 2)) *
          ∑ k : Fin n, (s k : ℝ) * (Nat.gcd q ((Finset.univ.erase k).gcd s) : ℝ) ^ 2 := h1
      _ ≤ (1 / (6 * (q : ℝ) ^ 2)) * ∑ k : Fin n, (s k : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left h2 hq_nn
      _ = (∑ k : Fin n, (s k : ℝ) ^ 3) / (6 * (q : ℝ) ^ 2) := by ring
  have hconst_le : ‖-(1 / (12 * (q : ℂ) ^ 2))‖ ≤ 1 / (6 * (q : ℝ) ^ 2) := by
    rw [norm_neg, show (1 / (12 * (q : ℂ) ^ 2) : ℂ) = ((1 / (12 * (q : ℝ) ^ 2) : ℝ) : ℂ) by
        push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hqR : (0 : ℝ) < q := by exact_mod_cast hodd.pos
    have hqsq : 0 < (q : ℝ) ^ 2 := sq_pos_of_pos hqR
    have h12 : 6 * (q : ℝ) ^ 2 ≤ 12 * (q : ℝ) ^ 2 := by nlinarith
    exact one_div_le_one_div_of_le (by positivity) h12
  have htri :
      ‖-(1 / (12 * (q : ℂ) ^ 2)) - S₁ + S₂‖ ≤
        ‖-(1 / (12 * (q : ℂ) ^ 2))‖ + ‖S₁‖ + ‖S₂‖ := by
    calc
      ‖-(1 / (12 * (q : ℂ) ^ 2)) - S₁ + S₂‖
          ≤ ‖-(1 / (12 * (q : ℂ) ^ 2)) - S₁‖ + ‖S₂‖ := norm_add_le _ _
      _ ≤ (‖-(1 / (12 * (q : ℂ) ^ 2))‖ + ‖S₁‖) + ‖S₂‖ := by gcongr; exact norm_sub_le _ _
  have hfirst :
      |∫ ω, (roundHalfUp (X ω) : ℝ) ^ 2 ∂P - (∫ ω, X ω ^ 2 ∂P + 1 / 12)| ≤
        (1 + (∑ k : Fin n, (s k : ℝ) ^ 3) +
          ((Finset.univ.inf' hne s : ℕ) : ℝ) ^ 2) / (6 * (q : ℝ) ^ 2) := by
    rw [hdiff_norm]
    calc
      ‖-(1 / (12 * (q : ℂ) ^ 2)) - S₁ + S₂‖
          ≤ ‖-(1 / (12 * (q : ℂ) ^ 2))‖ + ‖S₁‖ + ‖S₂‖ := htri
      _ ≤ 1 / (6 * (q : ℝ) ^ 2) + (∑ k : Fin n, (s k : ℝ) ^ 3) / (6 * (q : ℝ) ^ 2) +
            ((Finset.univ.inf' hne s : ℕ) : ℝ) ^ 2 / (6 * (q : ℝ) ^ 2) := by
          gcongr
      _ = (1 + (∑ k : Fin n, (s k : ℝ) ^ 3) +
            ((Finset.univ.inf' hne s : ℕ) : ℝ) ^ 2) / (6 * (q : ℝ) ^ 2) := by ring
  refine ⟨hfirst, ?_⟩
  let k₁ : Fin n := k₀ + ⟨1, by omega⟩
  have hk₁_ne : k₁ ≠ k₀ := fin_add_one_ne_self hn k₀
  have hk₀_cube : ((Finset.univ.inf' hne s : ℕ) : ℝ) ^ 2 ≤ (s k₀ : ℝ) ^ 3 := by
    rw [hk₀_eq]
    have hs0R : (1 : ℝ) ≤ s k₀ := by exact_mod_cast hs k₀
    nlinarith [sq_nonneg (s k₀ : ℝ)]
  have hk₁_cube : (1 : ℝ) ≤ (s k₁ : ℝ) ^ 3 := by
    have hs1R : (1 : ℝ) ≤ s k₁ := by exact_mod_cast hs k₁
    nlinarith [sq_nonneg (s k₁ : ℝ)]
  have hpair_le : (s k₀ : ℝ) ^ 3 + (s k₁ : ℝ) ^ 3 ≤ ∑ k : Fin n, (s k : ℝ) ^ 3 := by
    have hsub : ({k₀, k₁} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k : Fin n ↦ (s k : ℝ) ^ 3) hsub
      fun k _ _ ↦ by positivity
    rw [Finset.sum_pair hk₁_ne.symm] at hsum
    exact hsum
  have hnum :
      1 + (∑ k : Fin n, (s k : ℝ) ^ 3) + ((Finset.univ.inf' hne s : ℕ) : ℝ) ^ 2 ≤
        2 * ∑ k : Fin n, (s k : ℝ) ^ 3 := by
    linarith
  have hqR : (0 : ℝ) < q := by exact_mod_cast hodd.pos
  have hden : (0 : ℝ) < 6 * (q : ℝ) ^ 2 := by positivity
  calc
    (1 + (∑ k : Fin n, (s k : ℝ) ^ 3) + ((Finset.univ.inf' hne s : ℕ) : ℝ) ^ 2) /
        (6 * (q : ℝ) ^ 2)
        ≤ (2 * ∑ k : Fin n, (s k : ℝ) ^ 3) / (6 * (q : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right hnum hden.le
    _ = (∑ k : Fin n, (s k : ℝ) ^ 3) / (3 * (q : ℝ) ^ 2) := by ring

/-- Sheppard's correction variance error bound (`\eqref{ss7}` via `\eqref{sa1}`): for odd `q`,
`2 ≤ n`, positive integer weights `s : Fin n → ℕ`, and i.i.d. `ξ_k ~ centeredUnifGridMeasure q`,
`|Var[roundHalfUp X] - (Var[X] + 1/12)| ≤
(1 + ∑ s_k^3 + (min_k s_k)^2) / (6 q^2) ≤ (∑ s_k^3) / (3 q^2)`. -/
theorem abs_variance_roundHalfUp_sub_le {q n : ℕ} (hodd : Odd q) (hn : 2 ≤ n)
    {ξ : Fin n → Ω → ℝ} (hξ_indep : iIndepFun ξ P)
    (hξ_law : ∀ k, HasLaw (ξ k) (centeredUnifGridMeasure q) P) (s : Fin n → ℕ)
    (hs : ∀ k, 0 < s k) :
    |Var[fun ω ↦ (roundHalfUp (∑ k : Fin n, (s k : ℝ) * ξ k ω) : ℝ); P] -
        (Var[fun ω ↦ ∑ k : Fin n, (s k : ℝ) * ξ k ω; P] + 1 / 12)| ≤
      (1 + (∑ k : Fin n, (s k : ℝ) ^ 3) +
        ((Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) s : ℕ) : ℝ) ^ 2) /
          (6 * (q : ℝ) ^ 2) ∧
      (1 + (∑ k : Fin n, (s k : ℝ) ^ 3) +
        ((Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) s : ℕ) : ℝ) ^ 2) /
          (6 * (q : ℝ) ^ 2) ≤
        (∑ k : Fin n, (s k : ℝ) ^ 3) / (3 * (q : ℝ) ^ 2) := by
  have hX := memLp_weightedCenteredGridSum hodd hξ_law s 2
  rw [variance_roundHalfUp_weightedCenteredGridSum hodd hξ_indep hξ_law s,
    variance_of_integral_eq_zero hX.aemeasurable
      (integral_weightedCenteredGridSum_eq_zero hodd hξ_law s)]
  exact abs_integral_sq_roundHalfUp_sub_le hodd hn hξ_indep hξ_law s hs

end WeightedSum

end Papers.arxiv_2504_06601

end
