module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolong Liu, Matey Neykov, "Robust density
   estimation over star-shaped density classes", arXiv:2501.10025,
   https://arxiv.org/abs/2501.10025. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10025.Defs
public import Papers.arxiv_2501_10025.KLEquivalence

import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import PaperLib.Probability.Concentration.Bennett
import PaperLib.Probability.Concentration.ChernoffKL
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure

/-!
# Group Log-Likelihood Concentration and Tournament Selection

Formalizes Section 3.1 (`main.tex:350-427`) and Section A.1 (`main.tex:808-952`) of
`arXiv:2501.10025` under standard Lean axioms:
- Group log-likelihood test (`main.tex:353-358`): `groupBetterProp`, `groupLogPsi`, and the
  divisibility-free partition `canonicalGroupCount`, `canonicalGroupSize`, `canonicalGroups`.
- Remark `nrmk:log-likelihood-well-defined` (`main.tex:366-372`): `log_div_mem_Icc_of_mem_ambient`.
- Lemma `likelihood upper bound` (`main.tex:374-407`, proof `809-907`): `klVarConst`,
  `shrotriyaRate`, `corruptRate`, `corruptDeltaConst`, `single_group_log_likelihood_tail`,
  `group_likelihood_concentration_exact`, `group_likelihood_concentration`.
- Lemma `concentration likelihood` (`main.tex:412-426`, proof `910-952`): `tournamentScore`,
  `bestCandidateIdx`, `measurable_bestCandidateIdx`, `tournamentScore_bestCandidateIdx_le`,
  `maximum_likelihood_concentration_exact`, `maximum_likelihood_concentration`,
  `maximum_likelihood_concentration_lt`.

## Formalization Notes

None in this module.
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2501_10025

/-! ### 1. Rate Constants and Log-Likelihood Ratio Bounds -/

/-- Variance-to-KL constant $K(\alpha, \beta) := \beta / (\alpha^2 c(\alpha, \beta))$. -/
noncomputable def klVarConst (α β : ℝ) : ℝ := β / (α ^ 2 * klLowerConst α β)

lemma klVarConst_def (α β : ℝ) : klVarConst α β = β / (α ^ 2 * klLowerConst α β) := by rfl

theorem klVarConst_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : 0 < klVarConst α β := by
  rw [klVarConst_def]; have := klLowerConst_pos hα hβ; positivity

/-- Single-group Bernstein rate $L(\alpha, \beta, C)$ from Lemma 7 of Shrotriya–Neykov (2023). -/
noncomputable def shrotriyaRate (α β C : ℝ) : ℝ :=
  (Real.sqrt (klLowerConst α β) * (C - 1) - Real.sqrt (1 / α)) ^ 2 /
    (2 * (2 * klVarConst α β + (2 / 3 : ℝ) * Real.log (β / α)))

lemma shrotriyaRate_def (α β C : ℝ) :
    shrotriyaRate α β C = (Real.sqrt (klLowerConst α β) * (C - 1) - Real.sqrt (1 / α)) ^ 2 /
      (2 * (2 * klVarConst α β + (2 / 3 : ℝ) * Real.log (β / α))) := by rfl

private lemma shrotriyaNum_pos {α β C : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hC : 1 + Real.sqrt (1 / (α * klLowerConst α β)) < C) :
    0 < Real.sqrt (klLowerConst α β) * (C - 1) - Real.sqrt (1 / α) := by
  have hc := klLowerConst_pos hα hβ
  have hmul := mul_lt_mul_of_pos_left (by linarith : Real.sqrt (1 / (α * klLowerConst α β)) < C - 1)
    (Real.sqrt_pos.mpr hc)
  have hsimp : Real.sqrt (klLowerConst α β) * Real.sqrt (1 / (α * klLowerConst α β)) =
      Real.sqrt (1 / α) := by rw [← Real.sqrt_mul hc.le]; congr 1; field_simp [hα.ne', hc.ne']
  linarith

theorem shrotriyaRate_pos {α β C : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hC : 1 + Real.sqrt (1 / (α * klLowerConst α β)) < C) : 0 < shrotriyaRate α β C := by
  rw [shrotriyaRate_def]; have hβ := hα.trans hαβ
  have := shrotriyaNum_pos hα hβ hC; have := klVarConst_pos hα hβ
  have := Real.log_pos ((one_lt_div hα).mpr hαβ); positivity

/-- Corrupted group-test rate
$C_{10} = \frac{L(\alpha, \beta, C)}{4}\left(\frac{1}{2}-\frac{\phi}{3}\right)$. -/
noncomputable def corruptRate (α β C φ : ℝ) : ℝ := (shrotriyaRate α β C / 4) * (1 / 2 - φ / 3)

lemma corruptRate_def (α β C φ : ℝ) :
    corruptRate α β C φ = (shrotriyaRate α β C / 4) * (1 / 2 - φ / 3) := by rfl

theorem corruptRate_pos {α β C φ : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hC : 1 + Real.sqrt (1 / (α * klLowerConst α β)) < C) (hφ : φ < 3 / 2) :
    0 < corruptRate α β C φ := by
  rw [corruptRate_def]; have := shrotriyaRate_pos hα hαβ hC
  have : 0 < 1 / 2 - φ / 3 := by linarith
  positivity

theorem corruptRate_le_shrotriyaRate {α β C φ : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hC : 1 + Real.sqrt (1 / (α * klLowerConst α β)) < C) (hφ0 : 0 ≤ φ) :
    corruptRate α β C φ ≤ shrotriyaRate α β C := by
  rw [corruptRate_def]; nlinarith [(shrotriyaRate_pos hα hαβ hC).le]

private noncomputable def negBinEntropy (φ : ℝ) : ℝ :=
  (1 / 2 + φ / 3) * Real.log (1 / 2 + φ / 3) + (1 / 2 - φ / 3) * Real.log (1 / 2 - φ / 3)

private noncomputable def corruptMargin (φ : ℝ) : ℝ :=
  max (Real.log 4) (max (max (-Real.log (1 - 1 / φ)) (-Real.log ((3 - 2 * φ) / (6 - 2 * φ))))
    ((-3 * negBinEntropy φ) / (1 / 2 - φ / 3))) + 1

/-- Explicit positive threshold constant $C_1(\alpha, \beta, C, \phi)$ such that
$\delta \ge C_1 \sqrt{\epsilon}$ guarantees the group log-likelihood concentration bound. -/
noncomputable def corruptDeltaConst (α β C φ : ℝ) : ℝ :=
  Real.sqrt ((20 / 3 : ℝ) * corruptMargin φ / shrotriyaRate α β C)

lemma corruptDeltaConst_def (α β C φ : ℝ) :
    corruptDeltaConst α β C φ = Real.sqrt ((20 / 3 : ℝ) *
      (max (Real.log 4) (max (max (-Real.log (1 - 1 / φ)) (-Real.log ((3 - 2 * φ) / (6 - 2 * φ))))
        ((-3 * ((1 / 2 + φ / 3) * Real.log (1 / 2 + φ / 3) +
          (1 / 2 - φ / 3) * Real.log (1 / 2 - φ / 3))) / (1 / 2 - φ / 3))) + 1) /
      shrotriyaRate α β C) := by rfl

private lemma corruptMargin_pos (φ : ℝ) : 0 < corruptMargin φ := by
  dsimp only [corruptMargin]
  linarith [Real.log_pos (by norm_num : (1 : ℝ) < 4), le_max_left (Real.log 4)
    (max (max (-Real.log (1 - 1 / φ)) (-Real.log ((3 - 2 * φ) / (6 - 2 * φ))))
      ((-3 * negBinEntropy φ) / (1 / 2 - φ / 3)))]

theorem corruptDeltaConst_pos {α β C φ : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hC : 1 + Real.sqrt (1 / (α * klLowerConst α β)) < C) : 0 < corruptDeltaConst α β C φ := by
  change 0 < Real.sqrt ((20 / 3 : ℝ) * corruptMargin φ / shrotriyaRate α β C)
  have := shrotriyaRate_pos hα hαβ hC; have := corruptMargin_pos φ
  exact Real.sqrt_pos.mpr (by positivity)

/-- Pointwise log-likelihood ratio bounds on `ambientDensityClass μ α β` (`0 < α ≤ β`). -/
theorem log_div_mem_Icc_of_mem_ambient {B : Type*} [MeasurableSpace B] {μ : Measure B}
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) {g g' : B → ℝ}
    (hg : g ∈ ambientDensityClass μ α β) (hg' : g' ∈ ambientDensityClass μ α β) (x : B) :
    Real.log (α / β) ≤ Real.log (g x / g' x) ∧ Real.log (g x / g' x) ≤ Real.log (β / α) := by
  have hβ := lt_of_lt_of_le hα hαβ
  have hgx := lt_of_lt_of_le hα (hg.2.1 x).1; have hg'x := lt_of_lt_of_le hα (hg'.2.1 x).1
  exact ⟨Real.log_le_log (div_pos hα hβ) (div_le_div₀ hgx.le (hg.2.1 x).1 hg'x (hg'.2.1 x).2),
    Real.log_le_log (div_pos hgx hg'x) (div_le_div₀ hβ.le (hg.2.1 x).2 hα (hg'.2.1 x).1)⟩

/-! ### 2. Group Log-Likelihood Test and Canonical Partition -/

/-- Majority-of-groups log-likelihood preference predicate: `g` beats `g'` on sample `X`
under group family `G` iff at least `m / 2` groups have positive log-likelihood ratio sum. -/
def groupBetterProp {B : Type*} {N m : ℕ} (G : Fin m → Finset (Fin N)) (g g' : B → ℝ)
    (X : Fin N → B) : Prop :=
  (m : ℝ) / 2 ≤ ({j : Fin m | 0 < ∑ i ∈ G j, Real.log (g (X i) / g' (X i))}.ncard : ℝ)

lemma groupBetterProp_iff {B : Type*} {N m : ℕ} (G : Fin m → Finset (Fin N)) (g g' : B → ℝ)
    (X : Fin N → B) : groupBetterProp G g g' X ↔
      (m : ℝ) / 2 ≤ ({j : Fin m | 0 < ∑ i ∈ G j, Real.log (g (X i) / g' (X i))}.ncard : ℝ) :=
  Iff.rfl

private def groupBetterPropGe {B : Type*} {N m : ℕ} (G : Fin m → Finset (Fin N)) (g g' : B → ℝ)
    (X : Fin N → B) : Prop :=
  (m : ℝ) / 2 ≤ ({j : Fin m | 0 ≤ ∑ i ∈ G j, Real.log (g (X i) / g' (X i))}.ncard : ℝ)

private lemma groupBetterProp_imp_ge {B : Type*} {N m : ℕ} (G : Fin m → Finset (Fin N))
    (g g' : B → ℝ) (X : Fin N → B) (h : groupBetterProp G g g' X) :
    groupBetterPropGe G g g' X := by
  have hsub : {j : Fin m | 0 < ∑ i ∈ G j, Real.log (g (X i) / g' (X i))} ⊆
      {j : Fin m | 0 ≤ ∑ i ∈ G j, Real.log (g (X i) / g' (X i))} :=
    fun _ hj ↦ le_of_lt (Set.mem_ofPred_eq.mp hj)
  exact h.trans (by exact_mod_cast Set.ncard_le_ncard hsub (Set.toFinite _))

/-- Indicator test $\psi(g, g', \mathbf{X}) \in \{0, 1\}$ of `groupBetterProp G g g' X`. -/
noncomputable def groupLogPsi {B : Type*} {N m : ℕ} (G : Fin m → Finset (Fin N)) (g g' : B → ℝ)
    (X : Fin N → B) : ℝ := by classical exact if groupBetterProp G g g' X then 1 else 0

lemma groupLogPsi_def {B : Type*} {N m : ℕ} (G : Fin m → Finset (Fin N)) (g g' : B → ℝ)
    (X : Fin N → B) :
    groupLogPsi G g g' X = (by classical exact if groupBetterProp G g g' X then 1 else 0) := by rfl

@[simp]
theorem groupLogPsi_eq_one_iff {B : Type*} {N m : ℕ} (G : Fin m → Finset (Fin N)) (g g' : B → ℝ)
    (X : Fin N → B) : groupLogPsi G g g' X = 1 ↔ groupBetterProp G g g' X := by
  classical rw [groupLogPsi_def]; split_ifs with h <;> simp [h]

theorem groupLogPsi_eq_zero_iff {B : Type*} {N m : ℕ} (G : Fin m → Finset (Fin N)) (g g' : B → ℝ)
    (X : Fin N → B) : groupLogPsi G g g' X = 0 ↔ ¬ groupBetterProp G g g' X := by
  classical rw [groupLogPsi_def]; split_ifs with h <;> simp [h]

theorem measurableSet_groupBetterProp {B : Type*} [MeasurableSpace B] {N m : ℕ}
    (G : Fin m → Finset (Fin N)) {g g' : B → ℝ} (hg : Measurable g) (hg' : Measurable g') :
    MeasurableSet {X : Fin N → B | groupBetterProp G g g' X} := by
  classical
  have hcount : Measurable (fun X : Fin N → B ↦
      ∑ j : Fin m, if 0 < ∑ i ∈ G j, Real.log (g (X i) / g' (X i)) then (1 : ℝ) else 0) :=
    Finset.measurable_sum Finset.univ fun j _ ↦
      Measurable.ite (measurableSet_lt measurable_const (Finset.measurable_sum (G j) fun i _ ↦
        ((hg.comp (measurable_pi_apply i)).div (hg'.comp (measurable_pi_apply i))).log))
        measurable_const measurable_const
  rw [show {X : Fin N → B | groupBetterProp G g g' X} = {X | (m : ℝ) / 2 ≤
      ∑ j : Fin m, if 0 < ∑ i ∈ G j, Real.log (g (X i) / g' (X i)) then (1 : ℝ) else 0} by
    ext X; simp only [Set.mem_ofPred_eq, groupBetterProp_iff]
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]; simp [Finset.sum_boole]]
  exact measurableSet_le measurable_const hcount

theorem measurable_groupLogPsi {B : Type*} [MeasurableSpace B] {N m : ℕ}
    (G : Fin m → Finset (Fin N)) {g g' : B → ℝ} (hg : Measurable g) (hg' : Measurable g') :
    Measurable (groupLogPsi G g g') := by
  classical
  rw [show groupLogPsi G g g' =
    fun X ↦ if X ∈ {X : Fin N → B | groupBetterProp G g g' X} then (1 : ℝ) else 0 by
    ext X; simp [groupLogPsi_def]]
  exact Measurable.ite (measurableSet_groupBetterProp G hg hg') measurable_const measurable_const

/-- Canonical group count `m = 1` if `⌊ε N⌋ = 0`, else `3 * ⌊ε N⌋`. -/
noncomputable def canonicalGroupCount (N : ℕ) (ε : ℝ) : ℕ :=
  if Nat.floor (ε * N) = 0 then 1 else 3 * Nat.floor (ε * N)

lemma canonicalGroupCount_def (N : ℕ) (ε : ℝ) :
    canonicalGroupCount N ε =
      if Nat.floor (ε * N) = 0 then 1 else 3 * Nat.floor (ε * N) := by rfl

/-- Canonical group size `k = N / canonicalGroupCount N ε`. -/
noncomputable def canonicalGroupSize (N : ℕ) (ε : ℝ) : ℕ := N / canonicalGroupCount N ε

lemma canonicalGroupSize_def (N : ℕ) (ε : ℝ) :
    canonicalGroupSize N ε = N / canonicalGroupCount N ε := by rfl

/-- Canonical disjoint blocks of size `canonicalGroupSize N ε` inside `Fin N`. -/
noncomputable def canonicalGroups (N : ℕ) (ε : ℝ) (j : Fin (canonicalGroupCount N ε)) :
    Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦
  j.1 * canonicalGroupSize N ε ≤ i.1 ∧ i.1 < (j.1 + 1) * canonicalGroupSize N ε

lemma canonicalGroups_def (N : ℕ) (ε : ℝ) (j : Fin (canonicalGroupCount N ε)) :
    canonicalGroups N ε j = Finset.univ.filter fun i : Fin N ↦
      j.1 * canonicalGroupSize N ε ≤ i.1 ∧ i.1 < (j.1 + 1) * canonicalGroupSize N ε := by rfl

theorem one_le_canonicalGroupCount (N : ℕ) (ε : ℝ) : 1 ≤ canonicalGroupCount N ε := by
  rw [canonicalGroupCount_def]; split_ifs <;> omega

theorem canonicalGroupCount_le {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) :
    canonicalGroupCount N ε ≤ N := by
  rw [canonicalGroupCount_def]; split_ifs
  · exact hN
  · have : (Nat.floor (ε * N) : ℝ) ≤ ε * N := Nat.floor_le (by positivity)
    exact_mod_cast (by nlinarith : (3 * Nat.floor (ε * N) : ℝ) ≤ N)

theorem one_le_canonicalGroupSize {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) :
    1 ≤ canonicalGroupSize N ε :=
  Nat.div_pos (canonicalGroupCount_le hN hε0 hε1) (one_le_canonicalGroupCount N ε)

theorem card_canonicalGroups {N : ℕ} {ε : ℝ} (j : Fin (canonicalGroupCount N ε)) :
    (canonicalGroups N ε j).card = canonicalGroupSize N ε := by
  have hbound : (j.1 + 1) * canonicalGroupSize N ε ≤ N :=
    (Nat.mul_le_mul_right _ j.isLt).trans (Nat.mul_div_le N _)
  have hmul : (j.1 + 1) * canonicalGroupSize N ε =
      j.1 * canonicalGroupSize N ε + canonicalGroupSize N ε := by ring
  simpa using (Finset.card_bij (t := (Finset.univ : Finset (Fin (canonicalGroupSize N ε))))
    (fun (i : Fin N) hi ↦ ⟨i.1 - j.1 * canonicalGroupSize N ε, by
      rw [canonicalGroups_def, Finset.mem_filter] at hi; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun i₁ hi₁ i₂ hi₂ heq ↦ by
      rw [canonicalGroups_def, Finset.mem_filter] at hi₁ hi₂
      have hv : i₁.1 - j.1 * canonicalGroupSize N ε = i₂.1 - j.1 * canonicalGroupSize N ε :=
        congrArg Fin.val heq
      exact Fin.ext (by omega))
    (fun r _ ↦ ⟨⟨j.1 * canonicalGroupSize N ε + r.1, by omega⟩, by
      rw [canonicalGroups_def, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Nat.le_add_right _ _, by dsimp; omega⟩,
      Fin.ext (by dsimp; omega)⟩))

theorem pairwise_disjoint_canonicalGroups (N : ℕ) (ε : ℝ) :
    Pairwise (Function.onFun Disjoint (canonicalGroups N ε)) := by
  intro j₁ j₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro i hi₁ hi₂
  rw [canonicalGroups_def, Finset.mem_filter] at hi₁ hi₂
  rcases Nat.lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
  · have := Nat.mul_le_mul_right (canonicalGroupSize N ε) (by omega : j₁.1 + 1 ≤ j₂.1); omega
  · have := Nat.mul_le_mul_right (canonicalGroupSize N ε) (by omega : j₂.1 + 1 ≤ j₁.1); omega

theorem half_lt_canonicalGroupCount_mul_size {N : ℕ} (hN : 1 ≤ N) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) :
    (N : ℝ) / 2 < (canonicalGroupCount N ε : ℝ) * (canonicalGroupSize N ε : ℝ) := by
  have hm := one_le_canonicalGroupCount N ε; have hk := one_le_canonicalGroupSize hN hε0 hε1
  rw [canonicalGroupSize_def] at hk ⊢
  have hrem := Nat.div_add_mod N (canonicalGroupCount N ε)
  have hlt := Nat.mod_lt N (by omega : 0 < canonicalGroupCount N ε)
  have hle := Nat.le_mul_of_pos_right (canonicalGroupCount N ε) hk
  have hNlt : N < 2 * (canonicalGroupCount N ε * (N / canonicalGroupCount N ε)) := by omega
  have hR : (N : ℝ) < 2 * ((canonicalGroupCount N ε : ℝ) *
      ((N / canonicalGroupCount N ε : ℕ) : ℝ)) := by exact_mod_cast hNlt
  linarith

theorem inv_six_mul_lt_canonicalGroupSize {N : ℕ} (hN : 1 ≤ N) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 3) (hfloor : 1 ≤ Nat.floor (ε * N)) :
    1 / (6 * ε) < (canonicalGroupSize N ε : ℝ) := by
  have hm_eq : canonicalGroupCount N ε = 3 * Nat.floor (ε * N) := by
    rw [canonicalGroupCount_def]; exact ite_eq_right_iff.mpr fun h ↦ (by omega : False).elim
  have hhalf := half_lt_canonicalGroupCount_mul_size hN hε0.le hε1
  rw [hm_eq] at hhalf
  have hfl : (Nat.floor (ε * N) : ℝ) ≤ ε * N := Nat.floor_le (by positivity)
  have hm_le : ((3 * Nat.floor (ε * N) : ℕ) : ℝ) ≤ 3 * ε * N := by push_cast; nlinarith
  have hlt := hhalf.trans_le (mul_le_mul_of_nonneg_right hm_le (Nat.cast_nonneg _))
  have hNpos : (0 : ℝ) < N := by positivity
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 6 * ε)]; nlinarith

/-! ### 3. Single-Group Bernstein Tail Bound (Lemma 7 of Shrotriya–Neykov) -/

section SingleGroupTail

variable {B : Type*} [MeasurableSpace B]

private lemma integral_eval_iidDensityProduct {μ : Measure B}
    {α β : ℝ} (hα : 0 ≤ α) {f : B → ℝ} (hf : f ∈ ambientDensityClass μ α β)
    {N : ℕ} (i : Fin N) {φ : B → ℝ} (hφ : Measurable φ) :
    ∫ x, φ (x i) ∂iidDensityProduct μ f N = ∫ x, f x * φ x ∂μ := by
  have : IsProbabilityMeasure (densityMeasure μ f) := isProbabilityMeasure_densityMeasure hα hf
  have hmp : MeasurePreserving (Function.eval i) (iidDensityProduct μ f N) (densityMeasure μ f) :=
    measurePreserving_eval (fun _ : Fin N ↦ densityMeasure μ f) i
  have h1 : ∫ x, φ (x i) ∂iidDensityProduct μ f N = ∫ y, φ y ∂densityMeasure μ f := by
    rw [← hmp.map_eq, integral_map (measurable_pi_apply i).aemeasurable hφ.aestronglyMeasurable]
  rw [h1, densityMeasure_def, integral_withDensity_eq_integral_toReal_smul
    hf.1.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (hα.trans (hf.2.1 x).1), smul_eq_mul]

private lemma integral_mul_log_div_eq_sub_kl {μ : Measure B} [IsProbabilityMeasure μ]
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) {f g g' : B → ℝ}
    (hf : f ∈ ambientDensityClass μ α β) (hg : g ∈ ambientDensityClass μ α β)
    (hg' : g' ∈ ambientDensityClass μ α β) :
    ∫ x, f x * Real.log (g x / g' x) ∂μ = densityKLDiv μ f g' - densityKLDiv μ f g := by
  rw [densityKLDiv_def, densityKLDiv_def, ← integral_sub
    (integrable_densityKL_integrand hα hαβ hf hg') (integrable_densityKL_integrand hα hαβ hf hg)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have hfx := lt_of_lt_of_le hα (hf.2.1 x).1; have hgx := lt_of_lt_of_le hα (hg.2.1 x).1
  have hg'x := lt_of_lt_of_le hα (hg'.2.1 x).1
  rw [Real.log_div hgx.ne' hg'x.ne', Real.log_div hfx.ne' hg'x.ne', Real.log_div hfx.ne' hgx.ne']
  ring

private lemma single_group_bernstein_exp_le {α β C δ r s v t0 : ℝ}
    (hα : 0 < α) (hαβ : α < β) (hC : 1 + Real.sqrt (1 / (α * klLowerConst α β)) < C)
    (hδ : 0 < δ) (hs : 0 < s) (hgg' : C * δ ≤ r) (hv_pos : 0 < v)
    (hv_le : v ≤ s * ((β / α ^ 2) * r ^ 2))
    (ht0_ge : s * ((Real.sqrt (klLowerConst α β) * (C - 1) - Real.sqrt (1 / α)) *
      Real.sqrt (klLowerConst α β) * r * δ) ≤ t0) :
    -t0 ^ 2 / (2 * (v + (2 * Real.log (β / α)) * t0 / 3)) ≤
      -s * shrotriyaRate α β C * δ ^ 2 := by
  have hβ := hα.trans hαβ; have hc := klLowerConst_pos hα hβ; have hsc := Real.sqrt_pos.mpr hc
  have hC0 : 0 < C := by linarith [Real.sqrt_nonneg (1 / (α * klLowerConst α β))]
  have hr : 0 < r := lt_of_lt_of_le (mul_pos hC0 hδ) hgg'
  have hlog : 0 < Real.log (β / α) := Real.log_pos ((one_lt_div hα).mpr hαβ)
  have hK := klVarConst_pos hα hβ
  set b : ℝ := 2 * Real.log (β / α)
  set η : ℝ := Real.sqrt (klLowerConst α β) * (C - 1) - Real.sqrt (1 / α)
  have hη : 0 < η := shrotriyaNum_pos hα hβ hC
  set V : ℝ := s * ((β / α ^ 2) * r ^ 2)
  set t1 : ℝ := s * (η * Real.sqrt (klLowerConst α β) * r * δ)
  have hV : 0 < V := by positivity
  have ht1 : 0 < t1 := by positivity
  have ht0 : 0 < t0 := lt_of_lt_of_le ht1 ht0_ge
  have hmono_t : t1 ^ 2 / (2 * (V + b * t1 / 3)) ≤ t0 ^ 2 / (2 * (V + b * t0 / 3)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_nonneg (sub_nonneg.mpr ht0_ge)
      (show 0 ≤ 2 * V * (t0 + t1) + (2 / 3 : ℝ) * b * t0 * t1 by positivity); linarith
  have hmono_v : t0 ^ 2 / (2 * (V + b * t0 / 3)) ≤ t0 ^ 2 / (2 * (v + b * t0 / 3)) :=
    div_le_div_of_nonneg_left (sq_nonneg t0) (by positivity) (by linarith)
  have hK_eq : β / α ^ 2 = klLowerConst α β * klVarConst α β := by
    rw [klVarConst_def]; field_simp [hα.ne', hc.ne']
  have hratio : η * δ ≤ Real.sqrt (klLowerConst α β) * r := by
    have hη_lt : η < Real.sqrt (klLowerConst α β) * C := by
      dsimp only [η]; linarith [Real.sqrt_pos.mpr (show 0 < 1 / α by positivity)]
    exact (mul_le_mul_of_nonneg_right hη_lt.le hδ.le).trans
      ((by ring : Real.sqrt (klLowerConst α β) * C * δ = Real.sqrt (klLowerConst α β) * (C * δ)) ▸
        mul_le_mul_of_nonneg_left hgg' hsc.le)
  have hdenom : V + b * t1 / 3 ≤
      s * klLowerConst α β * r ^ 2 * (2 * klVarConst α β + (2 / 3 : ℝ) * Real.log (β / α)) := by
    have hV_rw : V = s * klLowerConst α β * r ^ 2 * klVarConst α β := by
      dsimp only [V]; rw [hK_eq]; ring
    have hbt1 : b * t1 / 3 ≤ s * klLowerConst α β * r ^ 2 * ((2 / 3 : ℝ) * Real.log (β / α)) := by
      have hmul := mul_le_mul_of_nonneg_left hratio
        (show 0 ≤ s * ((2 / 3 : ℝ) * Real.log (β / α)) * Real.sqrt (klLowerConst α β) * r by
          positivity)
      have hL : s * ((2 / 3 : ℝ) * Real.log (β / α)) * Real.sqrt (klLowerConst α β) * r * (η * δ)
          = b * t1 / 3 := by dsimp only [b, t1]; ring
      have hR : s * ((2 / 3 : ℝ) * Real.log (β / α)) * Real.sqrt (klLowerConst α β) * r *
          (Real.sqrt (klLowerConst α β) * r) =
          s * klLowerConst α β * r ^ 2 * ((2 / 3 : ℝ) * Real.log (β / α)) := by
        rw [show s * ((2 / 3 : ℝ) * Real.log (β / α)) * Real.sqrt (klLowerConst α β) * r *
          (Real.sqrt (klLowerConst α β) * r) =
          s * (Real.sqrt (klLowerConst α β) * Real.sqrt (klLowerConst α β)) * r ^ 2 *
            ((2 / 3 : ℝ) * Real.log (β / α)) by ring, Real.mul_self_sqrt hc.le]
      linarith
    nlinarith [hV_rw, hbt1, hs, hc, sq_nonneg r, hK]
  have hnum : t1 ^ 2 = s ^ 2 * klLowerConst α β * r ^ 2 * (η ^ 2 * δ ^ 2) := by
    dsimp only [t1]
    rw [show (s * (η * Real.sqrt (klLowerConst α β) * r * δ)) ^ 2 =
      s ^ 2 * Real.sqrt (klLowerConst α β) ^ 2 * r ^ 2 * (η ^ 2 * δ ^ 2) by ring,
      Real.sq_sqrt hc.le]
  have hD : 0 < 2 * klVarConst α β + (2 / 3 : ℝ) * Real.log (β / α) := by positivity
  have hrate : s * shrotriyaRate α β C * δ ^ 2 ≤ t1 ^ 2 / (2 * (V + b * t1 / 3)) := by
    rw [shrotriyaRate_def]
    calc s * (η ^ 2 / (2 * (2 * klVarConst α β + (2 / 3 : ℝ) * Real.log (β / α)))) * δ ^ 2
        = t1 ^ 2 / (2 * (s * klLowerConst α β * r ^ 2 *
            (2 * klVarConst α β + (2 / 3 : ℝ) * Real.log (β / α)))) := by
          rw [hnum]; field_simp [hs.ne', hc.ne', hr.ne', hD.ne']
      _ ≤ t1 ^ 2 / (2 * (V + b * t1 / 3)) :=
          div_le_div_of_nonneg_left (sq_nonneg t1) (by positivity) (by linarith)
  have hcomb := hrate.trans (hmono_t.trans hmono_v)
  have hneg : -t0 ^ 2 / (2 * (v + b * t0 / 3)) = -(t0 ^ 2 / (2 * (v + b * t0 / 3))) := by ring
  linarith

private lemma single_group_tail_ge_on_pi {μ : Measure B} [IsProbabilityMeasure μ]
    {α β C δ : ℝ} (hα : 0 < α) (hαβ : α < β) {f g g' : B → ℝ}
    (hf : f ∈ ambientDensityClass μ α β) (hg : g ∈ ambientDensityClass μ α β)
    (hg' : g' ∈ ambientDensityClass μ α β) {N : ℕ} {S : Finset (Fin N)} (hS : S.Nonempty)
    (hC : 1 + Real.sqrt (1 / (α * klLowerConst α β)) < C) (hδ : 0 < δ)
    (hgg' : C * δ ≤ l2Norm μ (g - g')) (hg'f : l2Norm μ (g' - f) ≤ δ) :
    (iidDensityProduct μ f N).real
        {x : Fin N → B | 0 ≤ ∑ i ∈ S, Real.log (g (x i) / g' (x i))} ≤
      Real.exp (-(S.card : ℝ) * shrotriyaRate α β C * δ ^ 2) := by
  have hβ := hα.trans hαβ; have hc := klLowerConst_pos hα hβ; have hsc := Real.sqrt_pos.mpr hc
  have : IsProbabilityMeasure (densityMeasure μ f) := isProbabilityMeasure_densityMeasure hα.le hf
  have : IsProbabilityMeasure (iidDensityProduct μ f N) :=
    isProbabilityMeasure_iidDensityProduct hα.le hf N
  set P := iidDensityProduct μ f N
  let φ : B → ℝ := fun x ↦ Real.log (g x / g' x)
  have hφ_meas : Measurable φ := (hg.1.div hg'.1).log
  have hlog_pos : 0 < Real.log (β / α) := Real.log_pos ((one_lt_div hα).mpr hαβ)
  have hφ_abs : ∀ x, |φ x| ≤ Real.log (β / α) := fun x ↦ by
    have hb := log_div_mem_Icc_of_mem_ambient hα hαβ.le hg hg' x
    have hinv : Real.log (α / β) = -Real.log (β / α) := by rw [← Real.log_inv, inv_div]
    exact abs_le.mpr ⟨by linarith, hb.2⟩
  set mY : ℝ := ∫ x, f x * φ x ∂μ
  have hmY_eq := integral_mul_log_div_eq_sub_kl hα hαβ.le hf hg hg'
  set r : ℝ := l2Norm μ (g - g')
  have hC1 : 1 < C := by linarith [Real.sqrt_nonneg (1 / (α * klLowerConst α β))]
  have hC0 : 0 < C := by linarith
  have hr_pos : 0 < r := lt_of_lt_of_le (mul_pos hC0 hδ) hgg'
  have hfg_ge : r - δ ≤ l2Norm μ (f - g) := by
    have htri := l2Norm_add_le
      ((memLp_two_of_mem_ambientDensityClass hα.le hf).sub
        (memLp_two_of_mem_ambientDensityClass hα.le hg))
      ((memLp_two_of_mem_ambientDensityClass hα.le hg').sub
        (memLp_two_of_mem_ambientDensityClass hα.le hf))
    rw [show (f - g) + (g' - f) = -(g - g') by ext x; simp, l2Norm_neg] at htri; linarith
  have hrδ_pos : 0 < r - δ := by nlinarith
  set η : ℝ := Real.sqrt (klLowerConst α β) * (C - 1) - Real.sqrt (1 / α)
  have hη_pos : 0 < η := shrotriyaNum_pos hα hβ hC
  have hkl_lo := kl_l2_lower hα hαβ.le hf hg
  have hkl_hi := kl_l2_upper hα hαβ.le hf hg'
  rw [show l2Norm μ (f - g') = l2Norm μ (g' - f) by
    rw [← l2Norm_neg μ (g' - f), neg_sub]] at hkl_hi
  have hneg_mY_ge : η * Real.sqrt (klLowerConst α β) * r * δ ≤ -mY := by
    have hδr : δ ≤ r / C := (le_div_iff₀' hC0).mpr hgg'
    have hA_sub_B : (η / C) * r ≤
        Real.sqrt (klLowerConst α β) * (r - δ) - Real.sqrt (1 / α) * δ := by
      have h1 : (C - 1) / C * r ≤ r - δ := by
        have hsub : r - r / C = (C - 1) / C * r := by field_simp [hC0.ne']
        linarith
      have h2 := mul_le_mul_of_nonneg_left hδr (Real.sqrt_nonneg (1 / α))
      have h3 := mul_le_mul_of_nonneg_left h1 hsc.le
      have hid : Real.sqrt (klLowerConst α β) * ((C - 1) / C * r) -
          Real.sqrt (1 / α) * (r / C) = (η / C) * r := by simp only [η]; field_simp [hC0.ne']
      linarith
    have hA_add_B : Real.sqrt (klLowerConst α β) * r ≤
        Real.sqrt (klLowerConst α β) * (r - δ) + Real.sqrt (1 / α) * δ := by
      nlinarith [Real.sqrt_le_sqrt (klLowerConst_lt_inv_alpha hα hαβ.le).le]
    have hdiff_sq : klLowerConst α β * (r - δ) ^ 2 - (1 / α) * δ ^ 2 ≤ -mY := by
      have h3 := (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hrδ_pos.le hfg_ge 2) hc.le).trans hkl_lo
      have h4 := hkl_hi.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (l2Norm_nonneg _ _) hg'f 2) (by positivity))
      linarith [hmY_eq]
    have hfact : klLowerConst α β * (r - δ) ^ 2 - (1 / α) * δ ^ 2 =
        (Real.sqrt (klLowerConst α β) * (r - δ) - Real.sqrt (1 / α) * δ) *
          (Real.sqrt (klLowerConst α β) * (r - δ) + Real.sqrt (1 / α) * δ) := by
      nlinarith [Real.sq_sqrt hc.le, Real.sq_sqrt (show (0 : ℝ) ≤ 1 / α by positivity)]
    have hprod := hfact ▸ mul_le_mul hA_sub_B hA_add_B (by positivity)
      (le_trans (by positivity) hA_sub_B)
    have hscale : η * Real.sqrt (klLowerConst α β) * r * δ ≤
        ((η / C) * r) * (Real.sqrt (klLowerConst α β) * r) := by
      rw [show ((η / C) * r) * (Real.sqrt (klLowerConst α β) * r) =
        η * Real.sqrt (klLowerConst α β) * r * (r / C) by ring]
      exact mul_le_mul_of_nonneg_left hδr (by positivity)
    linarith
  have hneg_mY_pos : 0 < -mY := lt_of_lt_of_le (by positivity) hneg_mY_ge
  let Z : Fin N → (Fin N → B) → ℝ := fun i x ↦ φ (x i) - mY
  have hZ_indep : iIndepFun Z P :=
    iIndepFun_pi (μ := fun _ : Fin N ↦ densityMeasure μ f)
      (X := fun _ b ↦ φ b - mY) fun _ ↦ (hφ_meas.sub measurable_const).aemeasurable
  have hφ_memLp : ∀ i, MemLp (fun x : Fin N → B ↦ φ (x i)) 2 P := fun i ↦
    MemLp.of_bound (hφ_meas.comp (measurable_pi_apply i)).aestronglyMeasurable
      (Real.log (β / α)) (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hφ_abs (x i))
  have hZ_memLp : ∀ i ∈ S, MemLp (Z i) 2 P := fun i _ ↦ (hφ_memLp i).sub (memLp_const mY)
  have hint_φ : ∀ i, Integrable (fun x : Fin N → B ↦ φ (x i)) P := fun i ↦
    (hφ_memLp i).integrable one_le_two
  have hZ_mean : ∀ i ∈ S, P[Z i] = 0 := fun i _ ↦ by
    change ∫ x, (φ (x i) - mY) ∂P = 0
    rw [integral_sub (hint_φ i) (integrable_const mY), integral_eval_iidDensityProduct hα.le hf i
      hφ_meas, integral_const, probReal_univ, one_smul, sub_self]
  set b : ℝ := 2 * Real.log (β / α)
  have hb_pos : 0 < b := by positivity
  have hmY_abs : |mY| ≤ Real.log (β / α) := by
    have hint_le : ∫ x, |f x * φ x| ∂μ ≤ ∫ x, f x * Real.log (β / α) ∂μ :=
      integral_mono (Integrable.of_bound (continuous_abs.measurable.comp
        (hf.1.mul hφ_meas)).aestronglyMeasurable (β * Real.log (β / α)) (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_abs, abs_mul, abs_of_nonneg (hα.le.trans (hf.2.1 x).1)]
          exact mul_le_mul (hf.2.1 x).2 (hφ_abs x) (abs_nonneg _) hβ.le))
        ((integrable_of_integral_eq_one hf.2.2).mul_const _) fun x ↦ by
          rw [abs_mul, abs_of_nonneg (hα.le.trans (hf.2.1 x).1)]
          exact mul_le_mul_of_nonneg_left (hφ_abs x) (hα.le.trans (hf.2.1 x).1)
    rw [integral_mul_const, hf.2.2, one_mul] at hint_le
    exact abs_integral_le_integral_abs.trans hint_le
  have hZ_le_b : ∀ i ∈ S, ∀ᵐ x ∂P, Z i x ≤ b := fun i _ ↦ ae_of_all _ fun x ↦ by
    dsimp only [Z, b]; linarith [(abs_le.mp (hφ_abs (x i))).2, (abs_le.mp hmY_abs).1]
  have hvar_i : ∀ i ∈ S, ∫ x, Z i x ^ 2 ∂P ≤ (β / α ^ 2) * r ^ 2 := fun i _ ↦ by
    have hint_sq := (hφ_memLp i).integrable_sq
    have hint_lin := (hint_φ i).const_mul (2 * mY)
    have hint_sub : Integrable (fun x : Fin N → B ↦ φ (x i) ^ 2 - (2 * mY) * φ (x i)) P :=
      hint_sq.sub hint_lin
    have hvar_eq : ∫ x, Z i x ^ 2 ∂P = (∫ x, f x * φ x ^ 2 ∂μ) - mY ^ 2 := by
      rw [integral_congr_ae (ae_of_all _ fun x ↦ (by dsimp only [Z]; ring :
        Z i x ^ 2 = (φ (x i) ^ 2 - (2 * mY) * φ (x i)) + mY ^ 2)),
        integral_add hint_sub (integrable_const _), integral_sub hint_sq hint_lin,
        integral_const_mul, integral_const, probReal_univ, one_smul,
        integral_eval_iidDensityProduct hα.le hf i (hφ_meas.pow_const 2),
        integral_eval_iidDensityProduct hα.le hf i hφ_meas]
      ring
    rw [hvar_eq]; nlinarith [integral_mul_sq_log_div_le hα hαβ.le hf hg hg', sq_nonneg mY]
  set v : ℝ := ∑ i ∈ S, ∫ x, Z i x ^ 2 ∂P
  have hv_nn : 0 ≤ v := Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hv_le : v ≤ (S.card : ℝ) * ((β / α ^ 2) * r ^ 2) :=
    (Finset.sum_le_sum hvar_i).trans_eq (by simp)
  set t0 : ℝ := (S.card : ℝ) * (-mY)
  have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  have ht0_pos : 0 < t0 := mul_pos hS_pos hneg_mY_pos
  have hmeas_le : P.real {x : Fin N → B | 0 ≤ ∑ i ∈ S, φ (x i)} ≤
      P.real {x : Fin N → B | t0 ≤ ∑ i ∈ S, Z i x} := measureReal_mono fun x hx ↦ by
    simp only [Set.mem_ofPred_eq, Z, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, t0]
      at hx ⊢; linarith
  rcases hv_nn.eq_or_lt with hv0 | hv_pos
  · exact hmeas_le.trans ((hZ_indep.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero
      hZ_memLp hv0.symm ht0_pos).trans_le (Real.exp_pos _).le)
  · exact hmeas_le.trans ((hZ_indep.measureReal_sum_ge_le_exp_bennettRate hZ_memLp hZ_mean hZ_le_b
      hb_pos hv_pos ht0_pos.le).trans ((exp_neg_bennettRate_le_exp_neg_bernstein hb_pos hv_pos
      ht0_pos.le).trans (Real.exp_le_exp.mpr (single_group_bernstein_exp_le hα hαβ hC hδ hS_pos
      hgg' hv_pos hv_le (mul_le_mul_of_nonneg_left hneg_mY_ge hS_pos.le)))))

/-- **Single-group Bernstein inequality (Lemma 7 of Shrotriya–Neykov)**:
for any nonempty block `S : Finset (Fin N)` of an i.i.d. sample `X_clean` from `f` and
`g, g' ∈ ambientDensityClass μ α β` with `‖g - g'‖₂ ≥ C δ` and `‖g' - f‖₂ ≤ δ`,
`P(0 < ∑_{i ∈ S} log(g(X_i) / g'(X_i))) ≤ exp(-|S| * L(α, β, C) * δ²)`. -/
theorem single_group_log_likelihood_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure B} [IsProbabilityMeasure μ]
    {α β C δ : ℝ} (hα : 0 < α) (hαβ : α < β) {f g g' : B → ℝ}
    (hf : f ∈ ambientDensityClass μ α β) (hg : g ∈ ambientDensityClass μ α β)
    (hg' : g' ∈ ambientDensityClass μ α β) {N : ℕ} {X_clean : Ω → Fin N → B}
    (hX_meas : Measurable X_clean) (hX_law : P.map X_clean = iidDensityProduct μ f N)
    {S : Finset (Fin N)} (hS : S.Nonempty)
    (hC : 1 + Real.sqrt (1 / (α * klLowerConst α β)) < C) (hδ : 0 < δ)
    (hgg' : C * δ ≤ l2Norm μ (g - g')) (hg'f : l2Norm μ (g' - f) ≤ δ) :
    P.real {ω | 0 < ∑ i ∈ S, Real.log (g (X_clean ω i) / g' (X_clean ω i))} ≤
      Real.exp (-(S.card : ℝ) * shrotriyaRate α β C * δ ^ 2) := by
  have hsub : {ω | 0 < ∑ i ∈ S, Real.log (g (X_clean ω i) / g' (X_clean ω i))} ⊆
      {ω | 0 ≤ ∑ i ∈ S, Real.log (g (X_clean ω i) / g' (X_clean ω i))} :=
    fun _ h ↦ le_of_lt (Set.mem_ofPred_eq.mp h)
  have hset : MeasurableSet {x : Fin N → B | 0 ≤ ∑ i ∈ S, Real.log (g (x i) / g' (x i))} :=
    measurableSet_le measurable_const (Finset.measurable_sum S fun i _ ↦
      ((hg.1.comp (measurable_pi_apply i)).div (hg'.1.comp (measurable_pi_apply i))).log)
  have hpre : P.real {ω | 0 ≤ ∑ i ∈ S, Real.log (g (X_clean ω i) / g' (X_clean ω i))} =
      (iidDensityProduct μ f N).real
        {x : Fin N → B | 0 ≤ ∑ i ∈ S, Real.log (g (x i) / g' (x i))} := by
    rw [← hX_law, Measure.real, Measure.real, Measure.map_apply hX_meas hset]; rfl
  exact (measureReal_mono hsub).trans (hpre ▸
    single_group_tail_ge_on_pi hα hαβ hf hg hg' hS hC hδ hgg' hg'f)

end SingleGroupTail

/-! ### 4. Group Log-Likelihood Difference Concentration -/

section GroupConcentration

variable {B : Type*} [MeasurableSpace B]

private lemma iIndepFun_block_of_pairwise_disjoint {μ : Measure B} [IsProbabilityMeasure μ]
    {α β : ℝ} (hα : 0 ≤ α) {f : B → ℝ} (hf : f ∈ ambientDensityClass μ α β)
    {N m : ℕ} {G : Fin m → Finset (Fin N)} (hdisj : Pairwise (Function.onFun Disjoint G))
    {h : Fin m → (Fin N → B) → ℝ} (hh_meas : ∀ j, Measurable (h j))
    (hh_dep : ∀ j (x y : Fin N → B), (∀ i ∈ G j, x i = y i) → h j x = h j y) :
    iIndepFun h (iidDensityProduct μ f N) := by
  have : IsProbabilityMeasure (densityMeasure μ f) := isProbabilityMeasure_densityMeasure hα hf
  have : IsProbabilityMeasure (iidDensityProduct μ f N) :=
    isProbabilityMeasure_iidDensityProduct hα hf N
  set P := iidDensityProduct μ f N
  have hpi_eq : P = Measure.infinitePi (fun _ : Fin N ↦ densityMeasure μ f) := by
    refine Measure.eq_infinitePi (fun _ : Fin N ↦ densityMeasure μ f) fun s t _ ↦ ?_
    classical
    rw [show Set.pi (s : Set (Fin N)) t =
      Set.univ.pi (fun i : Fin N ↦ if i ∈ s then t i else Set.univ) by ext x; simp,
      show P = Measure.pi (fun _ : Fin N ↦ densityMeasure μ f) from rfl, Measure.pi_pi,
      ← Finset.prod_subset (Finset.subset_univ s)]
    · exact Finset.prod_congr rfl fun i hi ↦ by simp [hi]
    · intro i _ hi; simp [hi]
  let φ : (j : Fin m) → (G j) → Fin N := fun _ a ↦ a.1
  have hφ_inj : ∀ j, Function.Injective (φ j) := fun _ _ _ h ↦ Subtype.ext h
  have hind_blocks : iIndepFun (fun j (x : Fin N → B) (a : G j) ↦ x (φ j a)) P := by
    rw [hpi_eq, iIndepFun_iff_map_fun_eq_infinitePi_map (by fun_prop)]
    let Φ : (p : Σ j : Fin m, G j) → Fin N := fun p ↦ φ p.1 p.2
    have hΦ_inj : Function.Injective Φ := by
      rintro ⟨j₁, a₁⟩ ⟨j₂, a₂⟩ heq
      by_cases hj : j₁ = j₂
      · subst hj; exact congrArg (Sigma.mk j₁) (hφ_inj j₁ heq)
      · change a₁.1 = a₂.1 at heq
        exact False.elim (Finset.disjoint_left.mp (hdisj hj) a₁.2 (heq ▸ a₂.2))
    have hcurry : (fun (x : Fin N → B) (j : Fin m) (a : G j) ↦ x (φ j a)) =
        (MeasurableEquiv.piCurry (fun _ _ ↦ B)) ∘ (fun x (p : Σ j : Fin m, G j) ↦ x (Φ p)) := rfl
    rw [hcurry, ← Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Fin N ↦ densityMeasure μ f) hΦ_inj,
      Measure.infinitePi_map_piCurry (fun j (a : G j) ↦ densityMeasure μ f)]
    exact congrArg Measure.infinitePi (funext fun j ↦
      (Measure.map_infinitePi_infinitePi_of_inj
        (P := fun _ : Fin N ↦ densityMeasure μ f) (hφ_inj j)).symm)
  have ⟨b₀⟩ : Nonempty B := by
    by_contra hne; rw [not_nonempty_iff] at hne
    have h0 : μ Set.univ = 0 := by simp [Measure.eq_zero_of_isEmpty μ]
    have h1 : μ Set.univ = 1 := measure_univ; simp [h0] at h1
  classical
  let extj : (j : Fin m) → (G j → B) → (Fin N → B) := fun j z i ↦
    if hi : i ∈ G j then z ⟨i, hi⟩ else b₀
  have hextj_meas : ∀ j, Measurable (extj j) := fun j ↦ Measurable.of_eval fun i ↦ by
    change Measurable (fun z : G j → B ↦ if hi : i ∈ G j then z ⟨i, hi⟩ else b₀)
    split_ifs with hi
    · exact measurable_pi_apply (⟨i, hi⟩ : G j)
    · exact measurable_const
  rw [show h = fun j x ↦ (h j ∘ extj j) (fun a : G j ↦ x (φ j a)) by
    ext j x; exact (hh_dep j _ x fun i hi ↦ by simp [extj, hi, φ]).symm]
  exact hind_blocks.comp (fun j ↦ h j ∘ extj j) fun j ↦ (hh_meas j).comp (hextj_meas j)

private lemma binaryKLDiv_corrupt_lower {φ ϱ : ℝ}
    (hφ1 : 1 < φ) (hφ32 : φ < 3 / 2) (hϱ0 : 0 < ϱ) (hϱ_quarter : ϱ < 1 / 4)
    (hϱ_frac : ϱ < (3 - 2 * φ) / (6 - 2 * φ))
    (hlog_bound : (-3 * negBinEntropy φ) / (1 / 2 - φ / 3) ≤ -Real.log ϱ) :
    (2 / 3 : ℝ) * (1 / 2 - φ / 3) * (-Real.log ϱ) ≤
      binaryKLDiv (1 / 2 - φ * (1 - ϱ) / 3) ϱ := by
  have h1ϱ : 0 < 1 - ϱ := by linarith
  have h62φ : 0 < 6 - 2 * φ := by linarith
  have hhalf_sub : 0 < 1 / 2 - φ / 3 := by linarith
  have hhalf_add : 0 < 1 / 2 + φ / 3 := by linarith
  have h1q_pos : 0 < 1 / 2 + φ * (1 - ϱ) / 3 := by nlinarith
  rw [binaryKLDiv_def, show 1 - (1 / 2 - φ * (1 - ϱ) / 3) = 1 / 2 + φ * (1 - ϱ) / 3 by ring]
  have hmul_frac := (lt_div_iff₀ h62φ).mp hϱ_frac
  have hlog_neg : Real.log ((1 / 2 + φ * (1 - ϱ) / 3) / (1 - ϱ)) < 0 :=
    Real.log_neg (div_pos h1q_pos h1ϱ) ((div_lt_one h1ϱ).mpr (by nlinarith))
  have hlog_pos : 0 < Real.log ((1 / 2 - φ * (1 - ϱ) / 3) / ϱ) :=
    Real.log_pos ((one_lt_div hϱ0).mpr (by nlinarith))
  have hcoeff1 : 1 / 2 - φ / 3 ≤ 1 / 2 - φ * (1 - ϱ) / 3 := by nlinarith
  have hcoeff2 : 1 / 2 + φ * (1 - ϱ) / 3 ≤ 1 / 2 + φ / 3 := by nlinarith
  have hstep1 : (1 / 2 - φ / 3) * Real.log ((1 / 2 - φ * (1 - ϱ) / 3) / ϱ) +
      (1 / 2 + φ / 3) * Real.log ((1 / 2 + φ * (1 - ϱ) / 3) / (1 - ϱ)) ≤
      (1 / 2 - φ * (1 - ϱ) / 3) * Real.log ((1 / 2 - φ * (1 - ϱ) / 3) / ϱ) +
      (1 / 2 + φ * (1 - ϱ) / 3) * Real.log ((1 / 2 + φ * (1 - ϱ) / 3) / (1 - ϱ)) := by
    nlinarith [mul_le_mul_of_nonneg_right hcoeff1 hlog_pos.le, hcoeff2, hlog_neg]
  have hinner2 : 1 / 2 + φ / 3 ≤ (1 / 2 + φ * (1 - ϱ) / 3) / (1 - ϱ) := by
    rw [le_div_iff₀ h1ϱ]; nlinarith
  have hstep2 : (1 / 2 - φ / 3) * Real.log ((1 / 2 - φ / 3) / ϱ) +
      (1 / 2 + φ / 3) * Real.log (1 / 2 + φ / 3) ≤
      (1 / 2 - φ / 3) * Real.log ((1 / 2 - φ * (1 - ϱ) / 3) / ϱ) +
      (1 / 2 + φ / 3) * Real.log ((1 / 2 + φ * (1 - ϱ) / 3) / (1 - ϱ)) := by
    linarith [mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hhalf_sub hϱ0)
        (div_le_div_of_nonneg_right hcoeff1 hϱ0.le)) hhalf_sub.le,
      mul_le_mul_of_nonneg_left (Real.log_le_log hhalf_add hinner2) hhalf_add.le]
  have hstep3 : (1 / 2 - φ / 3) * Real.log ((1 / 2 - φ / 3) / ϱ) +
      (1 / 2 + φ / 3) * Real.log (1 / 2 + φ / 3) =
      negBinEntropy φ + (1 / 2 - φ / 3) * (-Real.log ϱ) := by
    rw [Real.log_div hhalf_sub.ne' hϱ0.ne']; dsimp only [negBinEntropy]; ring
  have := (div_le_iff₀ hhalf_sub).mp hlog_bound; linarith

private lemma corrupt_rho_bounds {α β C φ ε δ k : ℝ}
    (hα : 0 < α) (hαβ : α < β) (hC : 1 + Real.sqrt (1 / (α * klLowerConst α β)) < C)
    (hφ1 : 1 < φ) (hφ32 : φ < 3 / 2) (hε_pos : 0 < ε)
    (hδε : corruptDeltaConst α β C φ * Real.sqrt ε ≤ δ) (hk_lb : 1 / (6 * ε) ≤ k) :
    let ϱ : ℝ := Real.exp (-((9 / 10 : ℝ) * k * shrotriyaRate α β C * δ ^ 2))
    0 < ϱ ∧ ϱ < 1 / 4 ∧ 1 < φ * (1 - ϱ) ∧ ϱ < (3 - 2 * φ) / (6 - 2 * φ) ∧
      (-3 * negBinEntropy φ) / (1 / 2 - φ / 3) ≤ -Real.log ϱ := by
  intro ϱ
  have hL_pos := shrotriyaRate_pos hα hαβ hC; have hM_pos := corruptMargin_pos φ
  have h62φ : 0 < 6 - 2 * φ := by linarith
  have h32φ : 0 < 3 - 2 * φ := by linarith
  set x : ℝ := (9 / 10 : ℝ) * k * shrotriyaRate α β C * δ ^ 2
  have hϱ_eq : ϱ = Real.exp (-x) := rfl
  have hC1_sq : (20 / 3 : ℝ) * corruptMargin φ / shrotriyaRate α β C * ε ≤ δ ^ 2 := by
    have hsq := pow_le_pow_left₀
      (mul_nonneg (corruptDeltaConst_pos hα hαβ hC).le (Real.sqrt_nonneg _)) hδε 2
    rw [mul_pow, Real.sq_sqrt hε_pos.le] at hsq
    change Real.sqrt ((20 / 3 : ℝ) * corruptMargin φ / shrotriyaRate α β C) ^ 2 * ε ≤ δ ^ 2 at hsq
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hx_ge : corruptMargin φ ≤ x := by
    have h1 : (20 / 3 : ℝ) * corruptMargin φ * ε ≤ shrotriyaRate α β C * δ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hC1_sq hL_pos.le
      have hsimp : shrotriyaRate α β C * ((20 / 3 : ℝ) * corruptMargin φ / shrotriyaRate α β C * ε)
          = (20 / 3 : ℝ) * corruptMargin φ * ε := by field_simp [hL_pos.ne']
      linarith
    have hmul1 := mul_le_mul hk_lb h1 (by positivity) (le_trans (by positivity) hk_lb)
    have hsimp : (9 / 10 : ℝ) * (1 / (6 * ε)) * ((20 / 3 : ℝ) * corruptMargin φ * ε) =
        corruptMargin φ := by field_simp [hε_pos.ne']; ring
    have hx_eq : x = (9 / 10 : ℝ) * k * (shrotriyaRate α β C * δ ^ 2) := by dsimp only [x]; ring
    nlinarith
  set A1 : ℝ := -Real.log (1 - 1 / φ)
  set A2 : ℝ := -Real.log ((3 - 2 * φ) / (6 - 2 * φ))
  set A3 : ℝ := (-3 * negBinEntropy φ) / (1 / 2 - φ / 3)
  have hM_eq : corruptMargin φ = max (Real.log 4) (max (max A1 A2) A3) + 1 := rfl
  have hlt_x : ∀ t, t ≤ max (Real.log 4) (max (max A1 A2) A3) → t < x := fun _ ht ↦ by linarith
  rw [hϱ_eq]
  refine ⟨Real.exp_pos (-x), ?_, ?_, ?_, ?_⟩
  · have h4 : Real.exp (-Real.log 4) = 1 / 4 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4), one_div]
    exact h4 ▸ Real.exp_lt_exp.mpr (by linarith [hlt_x _ (le_max_left _ _)])
  · have h1φ : 0 < 1 - 1 / φ := by rw [sub_pos, div_lt_one (by linarith)]; exact hφ1
    have hϱ_lt : Real.exp (-x) < 1 - 1 / φ := by
      have hA1 := hlt_x A1 ((le_max_left A1 A2).trans ((le_max_left _ A3).trans (le_max_right _ _)))
      have := Real.exp_lt_exp.mpr (by linarith : -x < Real.log (1 - 1 / φ))
      rwa [Real.exp_log h1φ] at this
    have hmul := mul_lt_mul_of_pos_left (by linarith : 1 / φ < 1 - Real.exp (-x))
      (by linarith : (0 : ℝ) < φ)
    have hsimp : φ * (1 / φ) = 1 := by field_simp [(by linarith : φ ≠ 0)]
    linarith
  · have hA2 := hlt_x A2 ((le_max_right A1 A2).trans ((le_max_left _ A3).trans (le_max_right _ _)))
    have := Real.exp_lt_exp.mpr (by linarith : -x < Real.log ((3 - 2 * φ) / (6 - 2 * φ)))
    rwa [Real.exp_log (div_pos h32φ h62φ)] at this
  · have hA3 := hlt_x A3 ((le_max_right _ A3).trans (le_max_right _ _))
    rw [Real.log_exp, neg_neg]; exact hA3.le

private lemma exists_clean_event_group_core_ge {μ : Measure B} [IsProbabilityMeasure μ]
    {α β C φ ε δ : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hC : 1 + Real.sqrt (1 / (α * klLowerConst α β)) < C) (hφ1 : 1 < φ) (hφ32 : φ < 3 / 2)
    (hδ : 0 < δ) (hδε : corruptDeltaConst α β C φ * Real.sqrt ε ≤ δ) {f g g' : B → ℝ}
    (hf : f ∈ ambientDensityClass μ α β) (hg : g ∈ ambientDensityClass μ α β)
    (hg' : g' ∈ ambientDensityClass μ α β) (hgg' : C * δ ≤ l2Norm μ (g - g'))
    (hg'f : l2Norm μ (g' - f) ≤ δ) {N m k : ℕ} (hk : 1 ≤ k)
    (hN_le : (N : ℝ) / 2 ≤ (m : ℝ) * (k : ℝ)) (hk_lb : 1 / (6 * ε) ≤ (k : ℝ)) (hε_pos : 0 < ε)
    {G : Fin m → Finset (Fin N)} (hdisj : Pairwise (Function.onFun Disjoint G))
    (hcard : ∀ j, (G j).card = k) :
    ∃ E : Set (Fin N → B), MeasurableSet E ∧
      (iidDensityProduct μ f N).real E ≤ Real.exp (-(N : ℝ) * corruptRate α β C φ * δ ^ 2) ∧
      ∀ x y : Fin N → B, ({i : Fin N | y i ≠ x i}.ncard : ℝ) ≤ (m : ℝ) / 3 →
        groupBetterPropGe G g g' y → x ∈ E := by
  have hL_pos := shrotriyaRate_pos hα hαβ hC
  have hhalf_sub : 0 < 1 / 2 - φ / 3 := by linarith
  have h62φ : 0 < 6 - 2 * φ := by linarith
  set x : ℝ := (9 / 10 : ℝ) * (k : ℝ) * shrotriyaRate α β C * δ ^ 2
  set ϱ : ℝ := Real.exp (-x)
  obtain ⟨hϱ_pos, hϱ_lt_quarter, hφϱ, hϱ_lt_frac, hlog_bound⟩ :=
    corrupt_rho_bounds hα hαβ hC hφ1 hφ32 hε_pos hδε hk_lb
  classical
  let indClean : Fin m → (Fin N → B) → ℝ := fun j y ↦
    if 0 ≤ ∑ i ∈ G j, Real.log (g (y i) / g' (y i)) then 1 else 0
  set q : ℝ := 1 / 2 - φ * (1 - ϱ) / 3
  have hq_ge_ϱ : ϱ ≤ q := by
    have := (lt_div_iff₀ h62φ).mp hϱ_lt_frac; dsimp only [q]; nlinarith
  have hq_le_one : q ≤ 1 := by dsimp only [q]; nlinarith [hϱ_lt_quarter]
  have hmeas_ind : ∀ j : Fin m, Measurable (indClean j) := fun j ↦
    Measurable.ite (measurableSet_le measurable_const (Finset.measurable_sum (G j) fun i _ ↦
      ((hg.1.comp (measurable_pi_apply i)).div (hg'.1.comp (measurable_pi_apply i))).log))
      measurable_const measurable_const
  set E : Set (Fin N → B) := {y : Fin N → B | q * (m : ℝ) ≤ ∑ j : Fin m, indClean j y}
  have hmeas_set : MeasurableSet E :=
    measurableSet_le measurable_const (Finset.measurable_sum Finset.univ fun j _ ↦ hmeas_ind j)
  set Q := iidDensityProduct μ f N
  have : IsProbabilityMeasure Q := isProbabilityMeasure_iidDensityProduct hα.le hf N
  refine ⟨E, hmeas_set, ?_, fun xc xo hcorr hpsi ↦ ?_⟩
  · have hind : iIndepFun indClean Q :=
      iIndepFun_block_of_pairwise_disjoint hα.le hf hdisj hmeas_ind fun j y₁ y₂ heq ↦ by
        dsimp only [indClean]; rw [Finset.sum_congr rfl fun i hi ↦ by rw [heq i hi]]
    have hBdd : ∀ j ∈ (Finset.univ : Finset (Fin m)), ∀ᵐ y ∂Q, indClean j y ∈ Set.Icc (0 : ℝ) 1 :=
      fun j _ ↦ ae_of_all _ fun y ↦ by dsimp only [indClean]; split_ifs <;> norm_num
    have hmean : ∑ j ∈ (Finset.univ : Finset (Fin m)), ∫ y, indClean j y ∂Q ≤
        ((Finset.univ : Finset (Fin m)).card : ℝ) * ϱ := by
      refine (Finset.sum_le_sum (g := fun _ ↦ ϱ) fun j _ ↦ ?_).trans_eq (by simp)
      have hset_j : MeasurableSet {y : Fin N → B | 0 ≤ ∑ i ∈ G j, Real.log (g (y i) / g' (y i))} :=
        measurableSet_le measurable_const (Finset.measurable_sum (G j) fun i _ ↦
          ((hg.1.comp (measurable_pi_apply i)).div (hg'.1.comp (measurable_pi_apply i))).log)
      rw [show indClean j = Set.indicator {y | 0 ≤ ∑ i ∈ G j, Real.log (g (y i) / g' (y i))} 1 by
        ext y; simp [indClean, Set.indicator], integral_indicator_one hset_j]
      have htail := single_group_tail_ge_on_pi hα hαβ hf hg hg'
        (Finset.card_pos.mp (by rw [hcard j]; omega)) hC hδ hgg' hg'f
      rw [hcard j] at htail
      refine htail.trans (Real.exp_le_exp.mpr ?_)
      have hnn : 0 ≤ (k : ℝ) * shrotriyaRate α β C * δ ^ 2 := by positivity
      dsimp only [x]; linarith
    have hcher := hind.measureReal_sum_ge_le_exp_neg_card_mul_binaryKLDiv
      (s := (Finset.univ : Finset (Fin m))) (p := ϱ) (q := q)
      (fun j _ ↦ (hmeas_ind j).aemeasurable) hBdd hϱ_pos (by linarith) hmean hq_ge_ϱ hq_le_one
    simp only [Finset.card_univ, Fintype.card_fin] at hcher
    have hkl := binaryKLDiv_corrupt_lower hφ1 hφ32 hϱ_pos hϱ_lt_quarter hϱ_lt_frac hlog_bound
    rw [show -Real.log ϱ = x by simp [ϱ]] at hkl
    refine hcher.trans (Real.exp_le_exp.mpr ?_)
    have hrate_step : (N : ℝ) * corruptRate α β C φ * δ ^ 2 ≤
        (m : ℝ) * ((2 / 3 : ℝ) * (1 / 2 - φ / 3) * x) := by
      rw [corruptRate_def, show (2 / 3 : ℝ) * (1 / 2 - φ / 3) * x =
        (3 / 5 : ℝ) * (k : ℝ) * shrotriyaRate α β C * δ ^ 2 * (1 / 2 - φ / 3) by
          dsimp only [x]; ring]
      have hmul := mul_le_mul_of_nonneg_right (by nlinarith : (N : ℝ) / 4 ≤ (3 / 5 : ℝ) * (m * k))
        (show 0 ≤ shrotriyaRate α β C * δ ^ 2 * (1 / 2 - φ / 3) by positivity)
      linarith
    linarith [mul_le_mul_of_nonneg_left hkl (Nat.cast_nonneg (α := ℝ) m)]
  · let Bset := Finset.univ.filter fun j : Fin m ↦
      0 ≤ ∑ i ∈ G j, Real.log (g (xo i) / g' (xo i))
    let Aset := Finset.univ.filter fun j : Fin m ↦
      0 ≤ ∑ i ∈ G j, Real.log (g (xc i) / g' (xc i))
    let Cset := Finset.univ.filter fun j : Fin m ↦ ∃ i ∈ G j, xo i ≠ xc i
    have hB_sub : Bset ⊆ Aset ∪ Cset := fun j hj ↦ by
      rw [Finset.mem_union]
      by_cases hc : ∃ i ∈ G j, xo i ≠ xc i
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hc⟩)
      · push Not at hc; left; rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ j, ?_⟩
        rw [Finset.sum_congr rfl fun i hi ↦ by rw [hc i hi]] at hj; exact hj.2
    have hC_card : (Cset.card : ℝ) ≤ ({i : Fin N | xo i ≠ xc i}.ncard : ℝ) := by
      let corrFinset := Finset.univ.filter fun i : Fin N ↦ xo i ≠ xc i
      have hcard_le : Cset.card ≤ corrFinset.card := by
        choose pick hpick_mem hpick_ne using (fun j (hj : j ∈ Cset) ↦ (Finset.mem_filter.mp hj).2)
        have hGj_ne : ∀ j : Fin m, (G j).Nonempty := fun j ↦
          Finset.card_pos.mp (by rw [hcard j]; omega)
        let fPick : Fin m → Fin N := fun j ↦ if hj : j ∈ Cset then pick j hj else (hGj_ne j).choose
        refine Finset.card_le_card_of_injOn fPick (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_)
        · have hj' : j ∈ Cset := Finset.mem_coe.mp hj
          simp only [fPick, hj', ↓reduceDIte]
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpick_ne j hj'⟩)
        · have hj₁' : j₁ ∈ Cset := Finset.mem_coe.mp hj₁
          have hj₂' : j₂ ∈ Cset := Finset.mem_coe.mp hj₂
          simp only [fPick, hj₁', hj₂', ↓reduceDIte] at heq
          by_contra hne
          exact Finset.disjoint_left.mp (hdisj hne) (hpick_mem j₁ hj₁') (heq ▸ hpick_mem j₂ hj₂')
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]; exact_mod_cast hcard_le
    have hB_ge : (m : ℝ) / 2 ≤ (Bset.card : ℝ) := by
      simpa [groupBetterPropGe, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Bset] using hpsi
    have hcard_union : (Bset.card : ℝ) ≤ (Aset.card : ℝ) + (Cset.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hB_sub).trans (Finset.card_union_le Aset Cset)
    change q * (m : ℝ) ≤ ∑ j : Fin m, indClean j xc
    rw [show ∑ j : Fin m, indClean j xc = (Aset.card : ℝ) by
      simp [indClean, Aset, Finset.sum_boole]]
    have hC_le_m := hC_card.trans hcorr
    dsimp only [q]; nlinarith [Nat.cast_nonneg (α := ℝ) m]

private lemma group_concentration_core_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure B} [IsProbabilityMeasure μ]
    {α β C φ ε δ : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hC : 1 + Real.sqrt (1 / (α * klLowerConst α β)) < C) (hφ1 : 1 < φ) (hφ32 : φ < 3 / 2)
    (hδ : 0 < δ) (hδε : corruptDeltaConst α β C φ * Real.sqrt ε ≤ δ) {f g g' : B → ℝ}
    (hf : f ∈ ambientDensityClass μ α β) (hg : g ∈ ambientDensityClass μ α β)
    (hg' : g' ∈ ambientDensityClass μ α β) (hgg' : C * δ ≤ l2Norm μ (g - g'))
    (hg'f : l2Norm μ (g' - f) ≤ δ) {N m k : ℕ} (hk : 1 ≤ k)
    (hN_le : (N : ℝ) / 2 ≤ (m : ℝ) * (k : ℝ)) (hk_lb : 1 / (6 * ε) ≤ (k : ℝ)) (hε_pos : 0 < ε)
    {G : Fin m → Finset (Fin N)} (hdisj : Pairwise (Function.onFun Disjoint G))
    (hcard : ∀ j, (G j).card = k) {X_clean X_obs : Ω → Fin N → B} (hXc_meas : Measurable X_clean)
    (hXc_law : P.map X_clean = iidDensityProduct μ f N)
    (hcorrupt_m : ∀ᵐ ω ∂P, ({i : Fin N | X_obs ω i ≠ X_clean ω i}.ncard : ℝ) ≤ (m : ℝ) / 3) :
    P.real {ω | groupBetterPropGe G g g' (X_obs ω)} ≤
      Real.exp (-(N : ℝ) * corruptRate α β C φ * δ ^ 2) := by
  obtain ⟨E, hE_meas, hE_prob, hE_imp⟩ := exists_clean_event_group_core_ge hα hαβ hC hφ1 hφ32
    hδ hδε hf hg hg' hgg' hg'f hk hN_le hk_lb hε_pos hdisj hcard
  have hsub_ae : ∀ᵐ ω ∂P, groupBetterPropGe G g g' (X_obs ω) → X_clean ω ∈ E := by
    filter_upwards [hcorrupt_m] with ω hcorr hpsi using hE_imp (X_clean ω) (X_obs ω) hcorr hpsi
  have h1 : P.real {ω | groupBetterPropGe G g g' (X_obs ω)} ≤ P.real (X_clean ⁻¹' E) := by
    rw [Measure.real, Measure.real]
    exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub_ae)
  have h2 : P.real (X_clean ⁻¹' E) = (iidDensityProduct μ f N).real E := by
    rw [← hXc_law, Measure.real, Measure.real, Measure.map_apply hXc_meas hE_meas]
  exact (h1.trans_eq h2).trans hE_prob

private lemma group_likelihood_concentration_exact_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure B} [IsProbabilityMeasure μ]
    {α β C φ ε δ : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hC : 1 + Real.sqrt (1 / (α * klLowerConst α β)) < C) (hφ1 : 1 < φ) (hφ32 : φ < 3 / 2)
    (hδ : 0 < δ) (hδε : corruptDeltaConst α β C φ * Real.sqrt ε ≤ δ) {f g g' : B → ℝ}
    (hf : f ∈ ambientDensityClass μ α β) (hg : g ∈ ambientDensityClass μ α β)
    (hg' : g' ∈ ambientDensityClass μ α β) (hgg' : C * δ ≤ l2Norm μ (g - g'))
    (hg'f : l2Norm μ (g' - f) ≤ δ) {N m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hmk : m * k = N)
    (hmε : 3 * ε * (N : ℝ) = (m : ℝ)) {G : Fin m → Finset (Fin N)}
    (hdisj : Pairwise (Function.onFun Disjoint G)) (hcard : ∀ j, (G j).card = k)
    {X_clean X_obs : Ω → Fin N → B} (hXc_meas : Measurable X_clean)
    (hXc_law : P.map X_clean = iidDensityProduct μ f N)
    (hcorrupt : ∀ᵐ ω ∂P, {i : Fin N | X_obs ω i ≠ X_clean ω i}.ncard ≤ Nat.floor (ε * N)) :
    P.real {ω | groupBetterPropGe G g g' (X_obs ω)} ≤
      Real.exp (-(N : ℝ) * corruptRate α β C φ * δ ^ 2) := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hN_pos : (0 : ℝ) < N := by
    have : 1 ≤ N := by rw [← hmk]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    positivity
  have hε_pos : 0 < ε := by nlinarith
  have hmk_R : (m : ℝ) * (k : ℝ) = (N : ℝ) := by exact_mod_cast hmk
  have hk_eq : (k : ℝ) = 1 / (3 * ε) := by
    have : 3 * ε * ((m : ℝ) * (k : ℝ)) = (m : ℝ) := by rw [hmk_R]; exact hmε
    field_simp [hε_pos.ne']; nlinarith [hm_pos]
  have hk_lb : 1 / (6 * ε) ≤ (k : ℝ) :=
    hk_eq ▸ div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  have hcorr_m : ∀ᵐ ω ∂P, ({i : Fin N | X_obs ω i ≠ X_clean ω i}.ncard : ℝ) ≤ (m : ℝ) / 3 := by
    filter_upwards [hcorrupt] with ω hω
    have h1 : ({i : Fin N | X_obs ω i ≠ X_clean ω i}.ncard : ℝ) ≤ (Nat.floor (ε * N) : ℝ) := by
      exact_mod_cast hω
    linarith [Nat.floor_le (show 0 ≤ ε * N by positivity)]
  exact group_concentration_core_ge hα hαβ hC hφ1 hφ32 hδ hδε hf hg hg' hgg' hg'f hk
    (by linarith) hk_lb hε_pos hdisj hcard hXc_meas hXc_law hcorr_m

/-- **Group log-likelihood concentration (exact divisible-group version)**:
for a pairwise-disjoint partition `G : Fin m → Finset (Fin N)` into `m = 3 ε N` groups of size `k`
(`m * k = N`), under `δ ≥ corruptDeltaConst α β C φ * √ε` we have
`P(ψ(g, g', X_obs) = 1) ≤ exp(-N * corruptRate α β C φ * δ²)`. -/
theorem group_likelihood_concentration_exact {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure B} [IsProbabilityMeasure μ]
    {α β C φ ε δ : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hC : 1 + Real.sqrt (1 / (α * klLowerConst α β)) < C) (hφ1 : 1 < φ) (hφ32 : φ < 3 / 2)
    (hδ : 0 < δ) (hδε : corruptDeltaConst α β C φ * Real.sqrt ε ≤ δ) {f g g' : B → ℝ}
    (hf : f ∈ ambientDensityClass μ α β) (hg : g ∈ ambientDensityClass μ α β)
    (hg' : g' ∈ ambientDensityClass μ α β) (hgg' : C * δ ≤ l2Norm μ (g - g'))
    (hg'f : l2Norm μ (g' - f) ≤ δ) {N m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hmk : m * k = N)
    (hmε : 3 * ε * (N : ℝ) = (m : ℝ)) {G : Fin m → Finset (Fin N)}
    (hdisj : Pairwise (Function.onFun Disjoint G)) (hcard : ∀ j, (G j).card = k)
    {X_clean X_obs : Ω → Fin N → B} (hXc_meas : Measurable X_clean)
    (hXc_law : P.map X_clean = iidDensityProduct μ f N)
    (hcorrupt : ∀ᵐ ω ∂P, {i : Fin N | X_obs ω i ≠ X_clean ω i}.ncard ≤ Nat.floor (ε * N)) :
    P.real {ω | groupLogPsi G g g' (X_obs ω) = 1} ≤
      Real.exp (-(N : ℝ) * corruptRate α β C φ * δ ^ 2) :=
  (measureReal_mono fun _ h ↦
    groupBetterProp_imp_ge G g g' _ ((groupLogPsi_eq_one_iff _ _ _ _).mp h)).trans
    (group_likelihood_concentration_exact_ge hα hαβ hC hφ1 hφ32 hδ hδε hf hg hg' hgg' hg'f hm hk
      hmk hmε hdisj hcard hXc_meas hXc_law hcorrupt)

private lemma exists_clean_event_group_ge {μ : Measure B} [IsProbabilityMeasure μ]
    {α β C φ ε δ : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hC : 1 + Real.sqrt (1 / (α * klLowerConst α β)) < C) (hφ1 : 1 < φ) (hφ32 : φ < 3 / 2)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) (hδ : 0 < δ)
    (hδε : corruptDeltaConst α β C φ * Real.sqrt ε ≤ δ) {f g g' : B → ℝ}
    (hf : f ∈ ambientDensityClass μ α β) (hg : g ∈ ambientDensityClass μ α β)
    (hg' : g' ∈ ambientDensityClass μ α β) (hgg' : C * δ ≤ l2Norm μ (g - g'))
    (hg'f : l2Norm μ (g' - f) ≤ δ) {N : ℕ} (hN : 1 ≤ N) :
    ∃ E : Set (Fin N → B), MeasurableSet E ∧
      (iidDensityProduct μ f N).real E ≤ Real.exp (-(N : ℝ) * corruptRate α β C φ * δ ^ 2) ∧
      ∀ x y : Fin N → B, {i : Fin N | y i ≠ x i}.ncard ≤ Nat.floor (ε * N) →
        groupBetterPropGe (canonicalGroups N ε) g g' y → x ∈ E := by
  by_cases hs : Nat.floor (ε * N) = 0
  · have hm1 : canonicalGroupCount N ε = 1 := by
      rw [canonicalGroupCount_def]; exact ite_eq_left_iff.mpr fun h ↦ (h hs).elim
    have hkN : canonicalGroupSize N ε = N := by rw [canonicalGroupSize_def, hm1, Nat.div_one]
    have hG0 : ∀ j : Fin (canonicalGroupCount N ε),
        canonicalGroups N ε j = Finset.univ := fun j ↦ by
      ext i; rw [canonicalGroups_def, Finset.mem_filter, hkN]
      have hj0 : j.1 = 0 := by omega
      simp [hj0, i.isLt]
    set E : Set (Fin N → B) :=
      {x : Fin N → B | 0 ≤ ∑ i ∈ (Finset.univ : Finset (Fin N)), Real.log (g (x i) / g' (x i))}
    have hset : MeasurableSet E :=
      measurableSet_le measurable_const (Finset.measurable_sum Finset.univ fun i _ ↦
        ((hg.1.comp (measurable_pi_apply i)).div (hg'.1.comp (measurable_pi_apply i))).log)
    have huniv_ne : (Finset.univ : Finset (Fin N)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero (by omega)⟩, Finset.mem_univ _⟩
    have htail := single_group_tail_ge_on_pi hα hαβ hf hg hg' huniv_ne hC hδ hgg' hg'f
    simp only [Finset.card_univ, Fintype.card_fin] at htail
    have hrate_le := corruptRate_le_shrotriyaRate hα hαβ hC (by linarith : (0 : ℝ) ≤ φ)
    have hmul : (N : ℝ) * corruptRate α β C φ * δ ^ 2 ≤ (N : ℝ) * shrotriyaRate α β C * δ ^ 2 := by
      gcongr
    refine ⟨E, hset, htail.trans (Real.exp_le_exp.mpr (by linarith)), fun xc xo hω hpsi ↦ ?_⟩
    rw [hs, Nat.le_zero] at hω
    have hempty := (Set.ncard_eq_zero (Set.toFinite _)).mp hω
    have hEq : xo = xc := funext fun i ↦ by
      by_contra hne; have : i ∈ ({i : Fin N | xo i ≠ xc i} : Set (Fin N)) := hne
      rw [hempty] at this; exact this
    have hne_set : {j : Fin (canonicalGroupCount N ε) |
        0 ≤ ∑ i ∈ canonicalGroups N ε j, Real.log (g (xo i) / g' (xo i))}.Nonempty := by
      by_contra hem; rw [Set.not_nonempty_iff_eq_empty] at hem
      have hpos_m : (0 : ℝ) < (canonicalGroupCount N ε : ℝ) / 2 := by
        have := one_le_canonicalGroupCount N ε; positivity
      have hle0 : (canonicalGroupCount N ε : ℝ) / 2 ≤ 0 := by
        simpa [groupBetterPropGe, hem] using hpsi
      linarith
    obtain ⟨j, hj⟩ := hne_set
    have hj' : 0 ≤ ∑ i ∈ canonicalGroups N ε j, Real.log (g (xo i) / g' (xo i)) := hj
    change 0 ≤ ∑ i ∈ (Finset.univ : Finset (Fin N)), Real.log (g (xc i) / g' (xc i))
    rwa [hG0 j, hEq] at hj'
  · have hs1 : 1 ≤ Nat.floor (ε * N) := Nat.pos_of_ne_zero hs
    have hε_pos : 0 < ε := by
      by_contra hle; have h0 : ε = 0 := le_antisymm (not_lt.mp hle) hε0; simp [h0] at hs
    have hm_eq : canonicalGroupCount N ε = 3 * Nat.floor (ε * N) := by
      rw [canonicalGroupCount_def]; exact ite_eq_right_iff.mpr fun h ↦ (hs h).elim
    obtain ⟨E, hE_meas, hE_prob, hE_imp⟩ := exists_clean_event_group_core_ge hα hαβ hC hφ1 hφ32
      hδ hδε hf hg hg' hgg' hg'f (one_le_canonicalGroupSize hN hε0 hε1)
      (half_lt_canonicalGroupCount_mul_size hN hε0 hε1).le
      (inv_six_mul_lt_canonicalGroupSize hN hε_pos hε1 hs1).le hε_pos
      (pairwise_disjoint_canonicalGroups N ε) (card_canonicalGroups (N := N))
    refine ⟨E, hE_meas, hE_prob, fun xc xo hω hpsi ↦ hE_imp xc xo ?_ hpsi⟩
    have h1 : ({i : Fin N | xo i ≠ xc i}.ncard : ℝ) ≤ (Nat.floor (ε * N) : ℝ) := by
      exact_mod_cast hω
    rw [hm_eq]; push_cast; linarith

private lemma group_likelihood_concentration_ge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure B} [IsProbabilityMeasure μ]
    {α β C φ ε δ : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hC : 1 + Real.sqrt (1 / (α * klLowerConst α β)) < C) (hφ1 : 1 < φ) (hφ32 : φ < 3 / 2)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) (hδ : 0 < δ)
    (hδε : corruptDeltaConst α β C φ * Real.sqrt ε ≤ δ) {f g g' : B → ℝ}
    (hf : f ∈ ambientDensityClass μ α β) (hg : g ∈ ambientDensityClass μ α β)
    (hg' : g' ∈ ambientDensityClass μ α β) (hgg' : C * δ ≤ l2Norm μ (g - g'))
    (hg'f : l2Norm μ (g' - f) ≤ δ) {N : ℕ} (hN : 1 ≤ N) {X_clean X_obs : Ω → Fin N → B}
    (hXc_meas : Measurable X_clean) (hXc_law : P.map X_clean = iidDensityProduct μ f N)
    (hcorrupt : ∀ᵐ ω ∂P, {i : Fin N | X_obs ω i ≠ X_clean ω i}.ncard ≤ Nat.floor (ε * N)) :
    P.real {ω | groupBetterPropGe (canonicalGroups N ε) g g' (X_obs ω)} ≤
      Real.exp (-(N : ℝ) * corruptRate α β C φ * δ ^ 2) := by
  obtain ⟨E, hE_meas, hE_prob, hE_imp⟩ := exists_clean_event_group_ge hα hαβ hC hφ1 hφ32 hε0 hε1
    hδ hδε hf hg hg' hgg' hg'f hN
  have hsub_ae : ∀ᵐ ω ∂P,
      groupBetterPropGe (canonicalGroups N ε) g g' (X_obs ω) → X_clean ω ∈ E := by
    filter_upwards [hcorrupt] with ω hcorr hpsi using hE_imp (X_clean ω) (X_obs ω) hcorr hpsi
  have h1 : P.real {ω | groupBetterPropGe (canonicalGroups N ε) g g' (X_obs ω)} ≤
      P.real (X_clean ⁻¹' E) := by
    rw [Measure.real, Measure.real]
    exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub_ae)
  have h2 : P.real (X_clean ⁻¹' E) = (iidDensityProduct μ f N).real E := by
    rw [← hXc_law, Measure.real, Measure.real, Measure.map_apply hXc_meas hE_meas]
  exact (h1.trans_eq h2).trans hE_prob

/-- **Group log-likelihood concentration (canonical divisibility-free version)**:
for any `N ≥ 1` and `0 ≤ ε ≤ 1/3`, using `canonicalGroups N ε`, whenever
`δ ≥ corruptDeltaConst α β C φ * √ε` we have
`P(ψ(g, g', X_obs) = 1) ≤ exp(-N * corruptRate α β C φ * δ²)`. -/
theorem group_likelihood_concentration {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure B} [IsProbabilityMeasure μ]
    {α β C φ ε δ : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hC : 1 + Real.sqrt (1 / (α * klLowerConst α β)) < C) (hφ1 : 1 < φ) (hφ32 : φ < 3 / 2)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) (hδ : 0 < δ)
    (hδε : corruptDeltaConst α β C φ * Real.sqrt ε ≤ δ) {f g g' : B → ℝ}
    (hf : f ∈ ambientDensityClass μ α β) (hg : g ∈ ambientDensityClass μ α β)
    (hg' : g' ∈ ambientDensityClass μ α β) (hgg' : C * δ ≤ l2Norm μ (g - g'))
    (hg'f : l2Norm μ (g' - f) ≤ δ) {N : ℕ} (hN : 1 ≤ N) {X_clean X_obs : Ω → Fin N → B}
    (hXc_meas : Measurable X_clean) (hXc_law : P.map X_clean = iidDensityProduct μ f N)
    (hcorrupt : ∀ᵐ ω ∂P, {i : Fin N | X_obs ω i ≠ X_clean ω i}.ncard ≤ Nat.floor (ε * N)) :
    P.real {ω | groupLogPsi (canonicalGroups N ε) g g' (X_obs ω) = 1} ≤
      Real.exp (-(N : ℝ) * corruptRate α β C φ * δ ^ 2) :=
  (measureReal_mono fun _ h ↦
    groupBetterProp_imp_ge _ g g' _ ((groupLogPsi_eq_one_iff _ _ _ _).mp h)).trans
    (group_likelihood_concentration_ge hα hαβ hC hφ1 hφ32 hε0 hε1 hδ hδε hf hg hg' hgg' hg'f
      hN hXc_meas hXc_law hcorrupt)

end GroupConcentration

/-! ### 5. Tournament Selection and Packing Concentration -/

section TournamentSelection

variable {B : Type*} [MeasurableSpace B]

/-- Tournament score $T_i$ of candidate `ν i` among `ν : Fin M → B → ℝ`:
maximum `l2Norm μ (ν i - ν j)` over `j` with `groupBetterProp G (ν j) (ν i) X`
and `C * δ ≤ l2Norm μ (ν i - ν j)`, or `0` if empty. -/
noncomputable def tournamentScore {N m M : ℕ} (μ : Measure B) (G : Fin m → Finset (Fin N))
    (C δ : ℝ) (ν : Fin M → B → ℝ) (X : Fin N → B) (i : Fin M) : ℝ := by
  classical
  exact ((Finset.univ.image fun j : Fin M ↦
    if groupBetterProp G (ν j) (ν i) X ∧ C * δ ≤ l2Norm μ (ν i - ν j) then
      l2Norm μ (ν i - ν j) else 0) ∪ {0}).max' (by simp)

lemma tournamentScore_def {N m M : ℕ} (μ : Measure B) (G : Fin m → Finset (Fin N))
    (C δ : ℝ) (ν : Fin M → B → ℝ) (X : Fin N → B) (i : Fin M) :
    tournamentScore μ G C δ ν X i = (by classical
      exact ((Finset.univ.image fun j : Fin M ↦
        if groupBetterProp G (ν j) (ν i) X ∧ C * δ ≤ l2Norm μ (ν i - ν j) then
          l2Norm μ (ν i - ν j) else 0) ∪ {0}).max' (by simp)) := by rfl

theorem tournamentScore_nonneg {N m M : ℕ} (μ : Measure B) (G : Fin m → Finset (Fin N))
    (C δ : ℝ) (ν : Fin M → B → ℝ) (X : Fin N → B) (i : Fin M) :
    0 ≤ tournamentScore μ G C δ ν X i := by
  classical rw [tournamentScore_def]
  exact Finset.le_max' _ 0 (Finset.mem_union_right _ (Finset.mem_singleton_self 0))

theorem le_tournamentScore_of_better {N m M : ℕ} (μ : Measure B) (G : Fin m → Finset (Fin N))
    {C δ : ℝ} (ν : Fin M → B → ℝ) (X : Fin N → B) {i j : Fin M}
    (hbet : groupBetterProp G (ν j) (ν i) X) (hdist : C * δ ≤ l2Norm μ (ν i - ν j)) :
    l2Norm μ (ν i - ν j) ≤ tournamentScore μ G C δ ν X i := by
  classical rw [tournamentScore_def]
  exact Finset.le_max' _ _ (Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, by simp [hbet, hdist]⟩))

theorem tournamentScore_le_iff {N m M : ℕ} (μ : Measure B) (G : Fin m → Finset (Fin N))
    {C δ t : ℝ} (ht : 0 ≤ t) (ν : Fin M → B → ℝ) (X : Fin N → B) (i : Fin M) :
    tournamentScore μ G C δ ν X i ≤ t ↔
      ∀ j : Fin M, groupBetterProp G (ν j) (ν i) X → C * δ ≤ l2Norm μ (ν i - ν j) →
        l2Norm μ (ν i - ν j) ≤ t := by
  classical rw [tournamentScore_def, Finset.max'_le_iff]
  refine ⟨fun h j hbet hdist ↦ h _ (Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, by simp [hbet, hdist]⟩)), fun h y hy ↦ ?_⟩
  rcases Finset.mem_union.mp hy with hy1 | hy2
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy1
    split_ifs with hc
    · exact h j hc.1 hc.2
    · exact ht
  · rw [Finset.mem_singleton.mp hy2]; exact ht

theorem measurable_tournamentScore {N m M : ℕ} (μ : Measure B) (G : Fin m → Finset (Fin N))
    (C δ : ℝ) {ν : Fin M → B → ℝ} (hν : ∀ i, Measurable (ν i)) (i : Fin M) :
    Measurable (fun X : Fin N → B ↦ tournamentScore μ G C δ ν X i) := by
  refine measurable_of_Iic fun t ↦ ?_
  by_cases ht : 0 ≤ t
  · rw [show (fun X : Fin N → B ↦ tournamentScore μ G C δ ν X i) ⁻¹' Set.Iic t =
      ⋂ j : Fin M, {X | groupBetterProp G (ν j) (ν i) X →
        C * δ ≤ l2Norm μ (ν i - ν j) → l2Norm μ (ν i - ν j) ≤ t} by
      ext X; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iInter, Set.mem_ofPred_eq,
        tournamentScore_le_iff μ G ht ν X i]]
    refine MeasurableSet.iInter fun j ↦ ?_
    by_cases hcond : C * δ ≤ l2Norm μ (ν i - ν j) ∧ ¬ l2Norm μ (ν i - ν j) ≤ t
    · rw [show {X | groupBetterProp G (ν j) (ν i) X →
        C * δ ≤ l2Norm μ (ν i - ν j) → l2Norm μ (ν i - ν j) ≤ t} =
        {X | groupBetterProp G (ν j) (ν i) X}ᶜ by ext X; simp [hcond.1, hcond.2]]
      exact (measurableSet_groupBetterProp G (hν j) (hν i)).compl
    · rw [show {X | groupBetterProp G (ν j) (ν i) X →
        C * δ ≤ l2Norm μ (ν i - ν j) → l2Norm μ (ν i - ν j) ≤ t} = Set.univ by
        ext X; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact fun _ hd ↦ by_contra fun hnt ↦ hcond ⟨hd, hnt⟩]
      exact MeasurableSet.univ
  · rw [show (fun X : Fin N → B ↦ tournamentScore μ G C δ ν X i) ⁻¹' Set.Iic t = ∅ by
      ext X; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
      exact fun h ↦ ht ((tournamentScore_nonneg μ G C δ ν X i).trans h)]
    exact MeasurableSet.empty

private noncomputable def argminFin {M : ℕ} (hM : 1 ≤ M) (s : Fin M → ℝ) : Fin M := by
  classical
  have himg : (Finset.univ.image s).Nonempty :=
    Finset.image_nonempty.mpr ⟨⟨0, Nat.pos_of_ne_zero (by omega)⟩, Finset.mem_univ _⟩
  let mScore : ℝ := (Finset.univ.image s).min' himg
  let mins : Finset (Fin M) := Finset.univ.filter fun i : Fin M ↦ s i = mScore
  have hmins : mins.Nonempty := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem _ himg)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  exact mins.min' hmins

private lemma argminFin_eq_iff {M : ℕ} (hM : 1 ≤ M) (s : Fin M → ℝ) (i : Fin M) :
    argminFin hM s = i ↔ (∀ j : Fin M, s i ≤ s j) ∧ (∀ j : Fin M, j < i → s i < s j) := by
  classical
  have himg : (Finset.univ.image s).Nonempty :=
    Finset.image_nonempty.mpr ⟨⟨0, Nat.pos_of_ne_zero (by omega)⟩, Finset.mem_univ _⟩
  let mScore : ℝ := (Finset.univ.image s).min' himg
  let mins : Finset (Fin M) := Finset.univ.filter fun k : Fin M ↦ s k = mScore
  have hmins : mins.Nonempty := by
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.min'_mem _ himg)
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  change mins.min' hmins = i ↔ _
  constructor
  · intro heq
    have hi_mem : i ∈ mins := heq ▸ Finset.min'_mem mins hmins
    have hi_score : s i = mScore := (Finset.mem_filter.mp hi_mem).2
    refine ⟨fun j ↦ hi_score ▸ Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)),
      fun j hji ↦ lt_of_le_of_ne (hi_score ▸
        Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))) fun hEq ↦
        (not_lt_of_ge (heq ▸ Finset.min'_le mins j
          (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hEq.symm.trans hi_score⟩))) hji⟩
  · rintro ⟨hle, hlt⟩
    have hi_score : s i = mScore := le_antisymm
      (by obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.min'_mem _ himg)
          exact (hle k).trans_eq hk)
      (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    refine le_antisymm (Finset.min'_le mins i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_score⟩))
      (Finset.le_min' mins hmins i fun j hj ↦ by_contra fun hlt_ji ↦ ?_)
    have hj_score : s j = mScore := (Finset.mem_filter.mp hj).2
    linarith [hlt j (lt_of_not_ge hlt_ji), hi_score, hj_score]

/-- Deterministic argmin index `i* ∈ argmin_i T_i`: smallest index `i : Fin M` minimizing
`tournamentScore μ G C δ ν X i`. -/
noncomputable def bestCandidateIdx {N m M : ℕ} (μ : Measure B) (G : Fin m → Finset (Fin N))
    (C δ : ℝ) (ν : Fin M → B → ℝ) (hM : 1 ≤ M) (X : Fin N → B) : Fin M :=
  argminFin hM (tournamentScore μ G C δ ν X)

/-- Exact characterization of `bestCandidateIdx ... X = i`: `T_i ≤ T_j` for all `j` and
`T_i < T_j` for all `j < i`. -/
theorem bestCandidateIdx_eq_iff {N m M : ℕ} (μ : Measure B) (G : Fin m → Finset (Fin N))
    (C δ : ℝ) (ν : Fin M → B → ℝ) (hM : 1 ≤ M) (X : Fin N → B) (i : Fin M) :
    bestCandidateIdx μ G C δ ν hM X = i ↔
      (∀ j : Fin M, tournamentScore μ G C δ ν X i ≤ tournamentScore μ G C δ ν X j) ∧
        (∀ j : Fin M, j < i → tournamentScore μ G C δ ν X i < tournamentScore μ G C δ ν X j) :=
  argminFin_eq_iff hM (tournamentScore μ G C δ ν X) i

theorem tournamentScore_bestCandidateIdx_le {N m M : ℕ} (μ : Measure B)
    (G : Fin m → Finset (Fin N)) (C δ : ℝ) (ν : Fin M → B → ℝ) (hM : 1 ≤ M)
    (X : Fin N → B) (i : Fin M) :
    tournamentScore μ G C δ ν X (bestCandidateIdx μ G C δ ν hM X) ≤
      tournamentScore μ G C δ ν X i :=
  ((bestCandidateIdx_eq_iff μ G C δ ν hM X _).mp rfl).1 i

theorem measurableSet_bestCandidateIdx_eq {N m M : ℕ} (μ : Measure B)
    (G : Fin m → Finset (Fin N)) (C δ : ℝ) {ν : Fin M → B → ℝ} (hν : ∀ i, Measurable (ν i))
    (hM : 1 ≤ M) (i : Fin M) :
    MeasurableSet {X : Fin N → B | bestCandidateIdx μ G C δ ν hM X = i} := by
  rw [show {X : Fin N → B | bestCandidateIdx μ G C δ ν hM X = i} =
    (⋂ j : Fin M, {X | tournamentScore μ G C δ ν X i ≤ tournamentScore μ G C δ ν X j}) ∩
    (⋂ j : Fin M, ⋂ (_ : j < i),
      {X | tournamentScore μ G C δ ν X i < tournamentScore μ G C δ ν X j}) by
    ext X; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      bestCandidateIdx_eq_iff]]
  have hmeas := fun k ↦ measurable_tournamentScore μ G C δ hν k
  exact (MeasurableSet.iInter fun j ↦ measurableSet_le (hmeas i) (hmeas j)).inter
    (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (hmeas i) (hmeas j))

/-- Measurability of `bestCandidateIdx` (discrete measurable space on `Fin M`). -/
theorem measurable_bestCandidateIdx {N m M : ℕ} (μ : Measure B) (G : Fin m → Finset (Fin N))
    (C δ : ℝ) {ν : Fin M → B → ℝ} (hν : ∀ i, Measurable (ν i)) (hM : 1 ≤ M) :
    Measurable (bestCandidateIdx μ G C δ ν hM) := fun s _ ↦ by
  rw [show bestCandidateIdx μ G C δ ν hM ⁻¹' s =
    ⋃ i ∈ s, {X : Fin N → B | bestCandidateIdx μ G C δ ν hM X = i} by ext X; simp]
  exact MeasurableSet.biUnion (Set.to_countable s) fun i _ ↦
    measurableSet_bestCandidateIdx_eq μ G C δ hν hM i

private lemma tournament_error_subset {μ : Measure B} [IsProbabilityMeasure μ]
    {α β C δ : ℝ} (hα : 0 < α) (hCδ : 0 < C * δ) {f : B → ℝ} (hf : f ∈ ambientDensityClass μ α β)
    {N m M : ℕ} (G : Fin m → Finset (Fin N)) {ν : Fin M → B → ℝ}
    (hν : ∀ i, ν i ∈ ambientDensityClass μ α β) (hM : 1 ≤ M) {i₀ : Fin M}
    (hi₀ : l2Norm μ (ν i₀ - f) ≤ δ) (X : Fin N → B)
    (herr : (C + 1) * δ ≤ l2Norm μ (ν (bestCandidateIdx μ G C δ ν hM X) - f)) :
    ∃ j : Fin M, C * δ ≤ l2Norm μ (ν j - ν i₀) ∧ groupBetterPropGe G (ν j) (ν i₀) X := by
  set iStar := bestCandidateIdx μ G C δ ν hM X
  have hdist : C * δ ≤ l2Norm μ (ν iStar - ν i₀) := by
    have htri := l2Norm_add_le
      ((memLp_two_of_mem_ambientDensityClass hα.le (hν iStar)).sub
        (memLp_two_of_mem_ambientDensityClass hα.le (hν i₀)))
      ((memLp_two_of_mem_ambientDensityClass hα.le (hν i₀)).sub
        (memLp_two_of_mem_ambientDensityClass hα.le hf))
    rw [show (ν iStar - ν i₀) + (ν i₀ - f) = ν iStar - f by ext x; simp] at htri; linarith
  by_cases hbet : groupBetterProp G (ν i₀) (ν iStar) X
  · have hTi0 : C * δ ≤ tournamentScore μ G C δ ν X i₀ :=
      (hdist.trans (le_tournamentScore_of_better μ G ν X hbet hdist)).trans
        (tournamentScore_bestCandidateIdx_le μ G C δ ν hM X i₀)
    have hnot0 : ¬ tournamentScore μ G C δ ν X i₀ ≤ 0 := by linarith
    rw [tournamentScore_le_iff μ G le_rfl ν X i₀] at hnot0; push Not at hnot0
    obtain ⟨j, hjbet, hjdist, _⟩ := hnot0
    have hsym : l2Norm μ (ν j - ν i₀) = l2Norm μ (ν i₀ - ν j) := by
      rw [← l2Norm_neg μ (ν i₀ - ν j), neg_sub]
    exact ⟨j, hsym ▸ hjdist, groupBetterProp_imp_ge G (ν j) (ν i₀) X hjbet⟩
  · refine ⟨iStar, hdist, ?_⟩
    classical
    dsimp only [groupBetterProp, groupBetterPropGe] at hbet ⊢; push Not at hbet
    let S1 := Finset.univ.filter fun k : Fin m ↦
      0 < ∑ t ∈ G k, Real.log (ν i₀ (X t) / ν iStar (X t))
    let S2 := Finset.univ.filter fun k : Fin m ↦
      0 ≤ ∑ t ∈ G k, Real.log (ν iStar (X t) / ν i₀ (X t))
    have hcomp : S1ᶜ = S2 := by
      ext k; simp only [Finset.mem_compl, S1, S2, Finset.mem_filter, Finset.mem_univ, true_and,
        not_lt]
      have hneg : ∑ t ∈ G k, Real.log (ν i₀ (X t) / ν iStar (X t)) =
          -(∑ t ∈ G k, Real.log (ν iStar (X t) / ν i₀ (X t))) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun t _ ↦ ?_
        have h1 := lt_of_lt_of_le hα ((hν i₀).2.1 (X t)).1
        have h2 := lt_of_lt_of_le hα ((hν iStar).2.1 (X t)).1
        rw [Real.log_div h1.ne' h2.ne', Real.log_div h2.ne' h1.ne']; ring
      rw [hneg]; constructor <;> intro h <;> linarith
    have hsum_R : (S1.card : ℝ) + (S2.card : ℝ) = (m : ℝ) := by
      exact_mod_cast (show S1.card + S2.card = m by
        rw [← hcomp, Finset.card_add_card_compl, Fintype.card_fin])
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred] at hbet ⊢
    change (S1.card : ℝ) < (m : ℝ) / 2 at hbet
    change (m : ℝ) / 2 ≤ (S2.card : ℝ); linarith

private lemma tournament_union_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure B} [IsProbabilityMeasure μ]
    {α β C δ p : ℝ} (hα : 0 < α) (hCδ : 0 < C * δ) (hp : 0 ≤ p) {f : B → ℝ}
    (hf : f ∈ ambientDensityClass μ α β) {N m M : ℕ} (G : Fin m → Finset (Fin N))
    {ν : Fin M → B → ℝ} (hν : ∀ i, ν i ∈ ambientDensityClass μ α β) (hM : 1 ≤ M)
    {i₀ : Fin M} (hi₀ : l2Norm μ (ν i₀ - f) ≤ δ) {X_obs : Ω → Fin N → B}
    (htail : ∀ j : Fin M, C * δ ≤ l2Norm μ (ν j - ν i₀) →
      P.real {ω | groupBetterPropGe G (ν j) (ν i₀) (X_obs ω)} ≤ p) :
    P.real {ω | (C + 1) * δ ≤ l2Norm μ (ν (bestCandidateIdx μ G C δ ν hM (X_obs ω)) - f)} ≤
      (M : ℝ) * p := by
  classical
  set J : Finset (Fin M) := Finset.univ.filter fun j ↦ C * δ ≤ l2Norm μ (ν j - ν i₀)
  have hsub : {ω | (C + 1) * δ ≤ l2Norm μ (ν (bestCandidateIdx μ G C δ ν hM (X_obs ω)) - f)} ⊆
      ⋃ j ∈ J, {ω | groupBetterPropGe G (ν j) (ν i₀) (X_obs ω)} := fun ω hω ↦ by
    obtain ⟨j, hjdist, hjbet⟩ := tournament_error_subset hα hCδ hf G hν hM hi₀ (X_obs ω) hω
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjdist⟩) hjbet
  have h2 : P.real (⋃ j ∈ J, {ω | groupBetterPropGe G (ν j) (ν i₀) (X_obs ω)}) ≤
      ∑ j ∈ J, P.real {ω | groupBetterPropGe G (ν j) (ν i₀) (X_obs ω)} := by
    rw [Measure.real]
    have hfin : ∑ j ∈ J, P {ω | groupBetterPropGe G (ν j) (ν i₀) (X_obs ω)} ≠ ∞ :=
      ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top P _
    exact (ENNReal.toReal_mono hfin (measure_biUnion_finset_le J _)).trans_eq
      (ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _)
  have h3 : ∑ j ∈ J, P.real {ω | groupBetterPropGe G (ν j) (ν i₀) (X_obs ω)} ≤ (J.card : ℝ) * p :=
    (Finset.sum_le_sum (g := fun _ ↦ p) fun j hj ↦ htail j (Finset.mem_filter.mp hj).2).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul])
  have h4 : (J.card : ℝ) * p ≤ (M : ℝ) * p := mul_le_mul_of_nonneg_right
    (by exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin M)) hp
  exact (measureReal_mono (μ := P) hsub (measure_ne_top P _)).trans (h2.trans (h3.trans h4))

/-- **Maximum likelihood concentration (exact divisible-group version)**:
if `ν : Fin M → B → ℝ` lies in `ambientDensityClass μ α β` and covers `f` within `δ`, then under
`m * k = N` and `3 * ε * N = m`,
`P(‖ν_{i*} - f‖₂ ≥ (C + 1) δ) ≤ M exp(-N * corruptRate α β C φ * δ²)`. -/
theorem maximum_likelihood_concentration_exact {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure B} [IsProbabilityMeasure μ]
    {α β C φ ε δ : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hC : 1 + Real.sqrt (1 / (α * klLowerConst α β)) < C) (hφ1 : 1 < φ) (hφ32 : φ < 3 / 2)
    (hδ : 0 < δ) (hδε : corruptDeltaConst α β C φ * Real.sqrt ε ≤ δ) {f : B → ℝ}
    (hf : f ∈ ambientDensityClass μ α β) {N m k M : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hmk : m * k = N) (hmε : 3 * ε * (N : ℝ) = (m : ℝ)) {G : Fin m → Finset (Fin N)}
    (hdisj : Pairwise (Function.onFun Disjoint G)) (hcard : ∀ j, (G j).card = k)
    {ν : Fin M → B → ℝ} (hM : 1 ≤ M) (hν : ∀ i, ν i ∈ ambientDensityClass μ α β)
    (hcov : ∃ i₀ : Fin M, l2Norm μ (ν i₀ - f) ≤ δ) {X_clean X_obs : Ω → Fin N → B}
    (hXc_meas : Measurable X_clean) (hXc_law : P.map X_clean = iidDensityProduct μ f N)
    (hcorrupt : ∀ᵐ ω ∂P, {i : Fin N | X_obs ω i ≠ X_clean ω i}.ncard ≤ Nat.floor (ε * N)) :
    P.real {ω | (C + 1) * δ ≤ l2Norm μ (ν (bestCandidateIdx μ G C δ ν hM (X_obs ω)) - f)} ≤
      (M : ℝ) * Real.exp (-(N : ℝ) * corruptRate α β C φ * δ ^ 2) := by
  obtain ⟨i₀, hi₀⟩ := hcov
  have hC0 : 0 < C := by linarith [Real.sqrt_nonneg (1 / (α * klLowerConst α β))]
  exact tournament_union_bound hα (mul_pos hC0 hδ) (Real.exp_pos _).le hf G hν hM hi₀ fun j hj ↦
    group_likelihood_concentration_exact_ge hα hαβ hC hφ1 hφ32 hδ hδε hf (hν j) (hν i₀) hj hi₀
      hm hk hmk hmε hdisj hcard hXc_meas hXc_law hcorrupt

/-- **Maximum likelihood concentration (canonical divisibility-free version)**:
if `ν : Fin M → B → ℝ` lies in `ambientDensityClass μ α β` and covers `f` within `δ`, then for any
`1 ≤ N` and `0 ≤ ε ≤ 1 / 3` with `δ ≥ corruptDeltaConst α β C φ * √ε`,
`P(‖ν_{i*} - f‖₂ ≥ (C + 1) δ) ≤ M exp(-N * corruptRate α β C φ * δ²)`. -/
theorem maximum_likelihood_concentration {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure B} [IsProbabilityMeasure μ]
    {α β C φ ε δ : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hC : 1 + Real.sqrt (1 / (α * klLowerConst α β)) < C) (hφ1 : 1 < φ) (hφ32 : φ < 3 / 2)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) (hδ : 0 < δ)
    (hδε : corruptDeltaConst α β C φ * Real.sqrt ε ≤ δ) {f : B → ℝ}
    (hf : f ∈ ambientDensityClass μ α β) {N M : ℕ} (hN : 1 ≤ N) {ν : Fin M → B → ℝ}
    (hM : 1 ≤ M) (hν : ∀ i, ν i ∈ ambientDensityClass μ α β)
    (hcov : ∃ i₀ : Fin M, l2Norm μ (ν i₀ - f) ≤ δ) {X_clean X_obs : Ω → Fin N → B}
    (hXc_meas : Measurable X_clean) (hXc_law : P.map X_clean = iidDensityProduct μ f N)
    (hcorrupt : ∀ᵐ ω ∂P, {i : Fin N | X_obs ω i ≠ X_clean ω i}.ncard ≤ Nat.floor (ε * N)) :
    P.real {ω | (C + 1) * δ ≤
        l2Norm μ (ν (bestCandidateIdx μ (canonicalGroups N ε) C δ ν hM (X_obs ω)) - f)} ≤
      (M : ℝ) * Real.exp (-(N : ℝ) * corruptRate α β C φ * δ ^ 2) := by
  obtain ⟨i₀, hi₀⟩ := hcov
  have hC0 : 0 < C := by linarith [Real.sqrt_nonneg (1 / (α * klLowerConst α β))]
  exact tournament_union_bound hα (mul_pos hC0 hδ) (Real.exp_pos _).le hf (canonicalGroups N ε)
    hν hM hi₀ fun j hj ↦
      group_likelihood_concentration_ge hα hαβ hC hφ1 hφ32 hε0 hε1 hδ hδε hf (hν j) (hν i₀)
        hj hi₀ hN hXc_meas hXc_law hcorrupt

/-- Strict-inequality corollary of `maximum_likelihood_concentration`. -/
theorem maximum_likelihood_concentration_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure B} [IsProbabilityMeasure μ]
    {α β C φ ε δ : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hC : 1 + Real.sqrt (1 / (α * klLowerConst α β)) < C) (hφ1 : 1 < φ) (hφ32 : φ < 3 / 2)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) (hδ : 0 < δ)
    (hδε : corruptDeltaConst α β C φ * Real.sqrt ε ≤ δ) {f : B → ℝ}
    (hf : f ∈ ambientDensityClass μ α β) {N M : ℕ} (hN : 1 ≤ N) {ν : Fin M → B → ℝ}
    (hM : 1 ≤ M) (hν : ∀ i, ν i ∈ ambientDensityClass μ α β)
    (hcov : ∃ i₀ : Fin M, l2Norm μ (ν i₀ - f) ≤ δ) {X_clean X_obs : Ω → Fin N → B}
    (hXc_meas : Measurable X_clean) (hXc_law : P.map X_clean = iidDensityProduct μ f N)
    (hcorrupt : ∀ᵐ ω ∂P, {i : Fin N | X_obs ω i ≠ X_clean ω i}.ncard ≤ Nat.floor (ε * N)) :
    P.real {ω | (C + 1) * δ <
        l2Norm μ (ν (bestCandidateIdx μ (canonicalGroups N ε) C δ ν hM (X_obs ω)) - f)} ≤
      (M : ℝ) * Real.exp (-(N : ℝ) * corruptRate α β C φ * δ ^ 2) := by
  have hsub : {ω | (C + 1) * δ <
        l2Norm μ (ν (bestCandidateIdx μ (canonicalGroups N ε) C δ ν hM (X_obs ω)) - f)} ⊆
      {ω | (C + 1) * δ ≤
        l2Norm μ (ν (bestCandidateIdx μ (canonicalGroups N ε) C δ ν hM (X_obs ω)) - f)} :=
    fun _ h ↦ le_of_lt (Set.mem_ofPred_eq.mp h)
  exact (measureReal_mono hsub).trans (maximum_likelihood_concentration hα hαβ hC hφ1 hφ32 hε0
    hε1 hδ hδε hf hN hM hν hcov hXc_meas hXc_law hcorrupt)

/-- Clean-sample bad-event version of `maximum_likelihood_concentration`: produces a measurable
clean-sample set `E ⊆ (Fin N → B)` of `iidDensityProduct μ f N`-measure at most
`M * exp(-N * corruptRate α β C φ * δ²)` outside which **every** `ε`-corrupted sample `y`
(`{i | y i ≠ x i}.ncard ≤ ⌊ε * N⌋`) selects `bestCandidateIdx` strictly within `(C + 1) * δ` of
`f`. Applies directly to arbitrary Markov corruption kernels without diagonal measurability on `B`.
-/
theorem exists_clean_event_maximum_likelihood_concentration {μ : Measure B}
    [IsProbabilityMeasure μ] {α β C φ ε δ : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hC : 1 + Real.sqrt (1 / (α * klLowerConst α β)) < C) (hφ1 : 1 < φ) (hφ32 : φ < 3 / 2)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) (hδ : 0 < δ)
    (hδε : corruptDeltaConst α β C φ * Real.sqrt ε ≤ δ) {f : B → ℝ}
    (hf : f ∈ ambientDensityClass μ α β) {N M : ℕ} (hN : 1 ≤ N) {ν : Fin M → B → ℝ}
    (hM : 1 ≤ M) (hν : ∀ i, ν i ∈ ambientDensityClass μ α β)
    (hcov : ∃ i₀ : Fin M, l2Norm μ (ν i₀ - f) ≤ δ) :
    ∃ E : Set (Fin N → B), MeasurableSet E ∧
      (iidDensityProduct μ f N).real E ≤
        (M : ℝ) * Real.exp (-(N : ℝ) * corruptRate α β C φ * δ ^ 2) ∧
      ∀ x y : Fin N → B, {i : Fin N | y i ≠ x i}.ncard ≤ Nat.floor (ε * N) →
        (C + 1) * δ ≤
          l2Norm μ (ν (bestCandidateIdx μ (canonicalGroups N ε) C δ ν hM y) - f) →
        x ∈ E := by
  classical
  obtain ⟨i₀, hi₀⟩ := hcov
  have hC0 : 0 < C := by linarith [Real.sqrt_nonneg (1 / (α * klLowerConst α β))]
  set J : Finset (Fin M) := Finset.univ.filter fun j ↦ C * δ ≤ l2Norm μ (ν j - ν i₀)
  set P := iidDensityProduct μ f N
  have : IsProbabilityMeasure P := isProbabilityMeasure_iidDensityProduct hα.le hf N
  set p := Real.exp (-(N : ℝ) * corruptRate α β C φ * δ ^ 2)
  choose Ej hEj_meas hEj_prob hEj_imp using fun (j : Fin M) (hj : j ∈ J) ↦
    exists_clean_event_group_ge hα hαβ hC hφ1 hφ32 hε0 hε1 hδ hδε hf (hν j) (hν i₀)
      (Finset.mem_filter.mp hj).2 hi₀ hN
  let E : Set (Fin N → B) := ⋃ j ∈ J, if hj : j ∈ J then Ej j hj else ∅
  have hE_meas : MeasurableSet E := MeasurableSet.biUnion J.countable_toSet fun j hj ↦ by
    simpa [hj] using hEj_meas j hj
  refine ⟨E, hE_meas, ?_, fun x y hcorr herr ↦ ?_⟩
  · have h2 : P.real E ≤ ∑ j ∈ J, P.real (if hj : j ∈ J then Ej j hj else ∅) := by
      rw [Measure.real]
      have hfin : ∑ j ∈ J, P (if hj : j ∈ J then Ej j hj else ∅) ≠ ∞ :=
        ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top P _
      exact (ENNReal.toReal_mono hfin (measure_biUnion_finset_le J _)).trans_eq
        (ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _)
    have h3 : ∑ j ∈ J, P.real (if hj : j ∈ J then Ej j hj else ∅) ≤ (J.card : ℝ) * p :=
      (Finset.sum_le_sum (g := fun _ ↦ p) fun j hj ↦ by
        simp only [hj, ↓reduceDIte]; exact hEj_prob j hj).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
    have h4 : (J.card : ℝ) * p ≤ (M : ℝ) * p := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin M))
      (Real.exp_pos _).le
    exact h2.trans (h3.trans h4)
  · obtain ⟨j, hjdist, hjbet⟩ :=
      tournament_error_subset hα (mul_pos hC0 hδ) hf (canonicalGroups N ε) hν hM hi₀ y herr
    have hjJ : j ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjdist⟩
    exact Set.mem_biUnion hjJ (by simpa [hjJ] using hEj_imp j hjJ x y hcorr hjbet)

end TournamentSelection

end Papers.arxiv_2501_10025
