module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Giulia Bertaglia, Elisa Iacomini, and
Alex Viguerie, "Ensemble-Based Estimation of Alzheimer's Disease Incidence from Dynamic
Population Reconstructions", arXiv:2507.20179 (v1), https://arxiv.org/abs/2507.20179v1.
Original paper copyright (c) 2025 Giulia Bertaglia, Elisa Iacomini, and Alex Viguerie,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2507_20179.DemographicModel

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Ensemble Initial Age-Bin Consistency and Demographic Forward Mortality Operator

This module formalizes the census age-bin initialization of ensemble population trajectories and
the PDE-based forward mortality count operator $\mathcal{H}(\mu)$ in Section 2 of Giulia
Bertaglia, Elisa Iacomini, and Alex Viguerie, *Ensemble-Based Estimation of Alzheimer's Disease
Incidence from Dynamic Population Reconstructions* (`arXiv:2507.20179v1`):

1. **Census age-bin consistency**: `IsAgeMesh`, `IsEnsembleBinConsistent`, `empiricalBinDensity`,
   and zero-mean intra-bin ensemble perturbations `perturbedBinEnsemble` and
   `linearPerturbedEnsemble`, establishing exact preservation of age-bracket population totals
   together with distinct strictly positive ensemble trajectories.
2. **Demographic forward mortality operator**: `predictedBinDeaths`, integrating
   $\mu(a, t)\,u(a, t)$ over age-time observation cells, and its strict positivity
   `predictedBinDeaths_pos`.

## Main declarations

* `Papers.arxiv_2507_20179.IsAgeMesh`, `Papers.arxiv_2507_20179.IsEnsembleBinConsistent`,
  `Papers.arxiv_2507_20179.empiricalBinDensity`, `Papers.arxiv_2507_20179.perturbedBinEnsemble`,
  `Papers.arxiv_2507_20179.linearPerturbedEnsemble`,
  `Papers.arxiv_2507_20179.isEnsembleBinConsistent_perturbedBinEnsemble`,
  `Papers.arxiv_2507_20179.linearPerturbedEnsemble_consistent_ne_and_pos`.
* `Papers.arxiv_2507_20179.predictedBinDeaths`,
  `Papers.arxiv_2507_20179.predictedBinDeaths_pos`.

## Source correspondence

* `templateArxiv.tex` (`arXiv:2507.20179v1`), Section 2
  (`\label{sec:model}`, lines 133–140).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_20179

open MeasureTheory Set intervalIntegral
open scoped Topology

section EnsembleAndForwardOperator

/-- Strictly increasing nonnegative age mesh `0 ≤ a₀ < a₁ < ⋯ < a_K` partitioning `[a₀, a_K)` into
`K` contiguous age brackets `[a_k, a_{k+1})`. -/
def IsAgeMesh (K : ℕ) (aGrid : Fin (K + 1) → ℝ) : Prop :=
  0 ≤ aGrid 0 ∧ StrictMono aGrid

/-- Unfolded definition of `IsAgeMesh`. -/
theorem isAgeMesh_def (K : ℕ) (aGrid : Fin (K + 1) → ℝ) :
    IsAgeMesh K aGrid = (0 ≤ aGrid 0 ∧ StrictMono aGrid) := rfl

@[simp, grind =]
theorem isAgeMesh_iff {K : ℕ} {aGrid : Fin (K + 1) → ℝ} :
    IsAgeMesh K aGrid ↔ 0 ≤ aGrid 0 ∧ StrictMono aGrid := Iff.rfl

/-- Every grid node of an `IsAgeMesh` is nonnegative. -/
theorem IsAgeMesh.nonneg {K : ℕ} {aGrid : Fin (K + 1) → ℝ} (h : IsAgeMesh K aGrid)
    (i : Fin (K + 1)) : 0 ≤ aGrid i :=
  h.1.trans (h.2.monotone (Fin.zero_le i))

/-- Exact census age-bin consistency for an ensemble `u₀Ens : Fin Ne → ℝ → ℝ` of initial age
distributions: every member `u₀Ens i` is interval-integrable on each age bracket
`[aGrid k.castSucc, aGrid k.succ]` and integrates to the empirical census count `P k`. -/
def IsEnsembleBinConsistent {Ne K : ℕ} (aGrid : Fin (K + 1) → ℝ) (P : Fin K → ℝ)
    (u₀Ens : Fin Ne → ℝ → ℝ) : Prop :=
  (∀ i (k : Fin K), IntervalIntegrable (u₀Ens i) volume (aGrid k.castSucc) (aGrid k.succ)) ∧
    ∀ i (k : Fin K), (∫ a in aGrid k.castSucc..aGrid k.succ, u₀Ens i a) = P k

/-- Unfolded definition of `IsEnsembleBinConsistent`. -/
theorem isEnsembleBinConsistent_def {Ne K : ℕ} (aGrid : Fin (K + 1) → ℝ) (P : Fin K → ℝ)
    (u₀Ens : Fin Ne → ℝ → ℝ) :
    IsEnsembleBinConsistent aGrid P u₀Ens =
      ((∀ i (k : Fin K), IntervalIntegrable (u₀Ens i) volume (aGrid k.castSucc) (aGrid k.succ)) ∧
        ∀ i (k : Fin K), (∫ a in aGrid k.castSucc..aGrid k.succ, u₀Ens i a) = P k) := rfl

@[simp, grind =]
theorem isEnsembleBinConsistent_iff {Ne K : ℕ} {aGrid : Fin (K + 1) → ℝ} {P : Fin K → ℝ}
    {u₀Ens : Fin Ne → ℝ → ℝ} :
    IsEnsembleBinConsistent aGrid P u₀Ens ↔
      (∀ i (k : Fin K), IntervalIntegrable (u₀Ens i) volume (aGrid k.castSucc) (aGrid k.succ)) ∧
        ∀ i (k : Fin K), (∫ a in aGrid k.castSucc..aGrid k.succ, u₀Ens i a) = P k := Iff.rfl

/-- Piecewise-constant empirical age-bin density taking value
`P k / (aGrid k.succ - aGrid k.castSucc)` on `[aGrid k.castSucc, aGrid k.succ)` and `0` outside
`[aGrid 0, aGrid (Fin.last K))`. -/
noncomputable def empiricalBinDensity {K : ℕ} (aGrid : Fin (K + 1) → ℝ) (P : Fin K → ℝ)
    (a : ℝ) : ℝ :=
  ∑ k : Fin K, (Ico (aGrid k.castSucc) (aGrid k.succ)).indicator
    (fun _ ↦ P k / (aGrid k.succ - aGrid k.castSucc)) a

/-- Unfolded formula for `empiricalBinDensity`. -/
theorem empiricalBinDensity_def {K : ℕ} (aGrid : Fin (K + 1) → ℝ) (P : Fin K → ℝ) :
    empiricalBinDensity aGrid P = fun a ↦
      ∑ k : Fin K, (Ico (aGrid k.castSucc) (aGrid k.succ)).indicator
        (fun _ ↦ P k / (aGrid k.succ - aGrid k.castSucc)) a := rfl

@[simp, grind =]
theorem empiricalBinDensity_apply {K : ℕ} (aGrid : Fin (K + 1) → ℝ) (P : Fin K → ℝ) (a : ℝ) :
    empiricalBinDensity aGrid P a =
      ∑ k : Fin K, (Ico (aGrid k.castSucc) (aGrid k.succ)).indicator
        (fun _ ↦ P k / (aGrid k.succ - aGrid k.castSucc)) a := rfl

/-- Ensemble of initial age profiles formed by adding intra-bin perturbations `δ i k` on each age
bracket `[aGrid k.castSucc, aGrid k.succ)` to `empiricalBinDensity aGrid P`. -/
noncomputable def perturbedBinEnsemble {Ne K : ℕ} (aGrid : Fin (K + 1) → ℝ) (P : Fin K → ℝ)
    (δ : Fin Ne → Fin K → ℝ → ℝ) (i : Fin Ne) (a : ℝ) : ℝ :=
  empiricalBinDensity aGrid P a +
    ∑ k : Fin K, (Ico (aGrid k.castSucc) (aGrid k.succ)).indicator (δ i k) a

/-- Unfolded formula for `perturbedBinEnsemble`. -/
theorem perturbedBinEnsemble_def {Ne K : ℕ} (aGrid : Fin (K + 1) → ℝ) (P : Fin K → ℝ)
    (δ : Fin Ne → Fin K → ℝ → ℝ) :
    perturbedBinEnsemble aGrid P δ = fun i a ↦
      empiricalBinDensity aGrid P a +
        ∑ k : Fin K, (Ico (aGrid k.castSucc) (aGrid k.succ)).indicator (δ i k) a := rfl

@[simp, grind =]
theorem perturbedBinEnsemble_apply {Ne K : ℕ} (aGrid : Fin (K + 1) → ℝ) (P : Fin K → ℝ)
    (δ : Fin Ne → Fin K → ℝ → ℝ) (i : Fin Ne) (a : ℝ) :
    perturbedBinEnsemble aGrid P δ i a =
      empiricalBinDensity aGrid P a +
        ∑ k : Fin K, (Ico (aGrid k.castSucc) (aGrid k.succ)).indicator (δ i k) a := rfl

private lemma notMem_Ico_of_ne_of_strictMono {K : ℕ} {aGrid : Fin (K + 1) → ℝ}
    (hMono : StrictMono aGrid) {j k : Fin K} (hjk : j ≠ k) {a : ℝ}
    (ha : a ∈ Ico (aGrid k.castSucc) (aGrid k.succ)) :
    a ∉ Ico (aGrid j.castSucc) (aGrid j.succ) := by
  intro haj
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · linarith [haj.2, ha.1, hMono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
  · linarith [ha.2, haj.1, hMono.monotone (Fin.succ_le_castSucc_iff.mpr hgt)]

/-- Pointwise evaluation of `perturbedBinEnsemble` inside the `k`-th age bracket. -/
theorem perturbedBinEnsemble_eq_on_bin {Ne K : ℕ} {aGrid : Fin (K + 1) → ℝ}
    (hMono : StrictMono aGrid) (P : Fin K → ℝ) (δ : Fin Ne → Fin K → ℝ → ℝ)
    (i : Fin Ne) (k : Fin K) {a : ℝ} (ha : a ∈ Ico (aGrid k.castSucc) (aGrid k.succ)) :
    perturbedBinEnsemble aGrid P δ i a =
      P k / (aGrid k.succ - aGrid k.castSucc) + δ i k a := by
  rw [perturbedBinEnsemble_apply, empiricalBinDensity_apply,
    Finset.sum_eq_single k
      (fun j _ hjk ↦ indicator_of_notMem (notMem_Ico_of_ne_of_strictMono hMono hjk ha) _)
      (fun hk ↦ absurd (Finset.mem_univ k) hk),
    Finset.sum_eq_single k
      (fun j _ hjk ↦ indicator_of_notMem (notMem_Ico_of_ne_of_strictMono hMono hjk ha) _)
      (fun hk ↦ absurd (Finset.mem_univ k) hk),
    indicator_of_mem ha, indicator_of_mem ha]

/-- **Ensemble age-bin consistency under zero-mean intra-bin perturbations.** Adding any
interval-integrable intra-bin perturbation family `δ i k` of integral `0` over
`[aGrid k.castSucc, aGrid k.succ]` to `empiricalBinDensity` preserves exact census bin totals `P k`
for every ensemble member `i` and bin `k`. -/
theorem isEnsembleBinConsistent_perturbedBinEnsemble {Ne K : ℕ} {aGrid : Fin (K + 1) → ℝ}
    (hMono : StrictMono aGrid) (P : Fin K → ℝ) {δ : Fin Ne → Fin K → ℝ → ℝ}
    (hδInt : ∀ i (k : Fin K), IntervalIntegrable (δ i k) volume (aGrid k.castSucc) (aGrid k.succ))
    (hδZero : ∀ i (k : Fin K), (∫ a in aGrid k.castSucc..aGrid k.succ, δ i k a) = 0) :
    IsEnsembleBinConsistent aGrid P (perturbedBinEnsemble aGrid P δ) := by
  have hAeImp : ∀ i (k : Fin K), ∀ᵐ a : ℝ ∂volume,
      a ∈ uIoc (aGrid k.castSucc) (aGrid k.succ) →
        P k / (aGrid k.succ - aGrid k.castSucc) + δ i k a =
          perturbedBinEnsemble aGrid P δ i a := by
    intro i k
    have hlt : aGrid k.castSucc < aGrid k.succ := hMono Fin.castSucc_lt_succ
    rw [uIoc_of_le hlt.le]
    have hNe : ∀ᵐ a : ℝ ∂volume, a ≠ aGrid k.succ := by
      rw [ae_iff]
      simpa only [Classical.not_not, Set.ofPred_eq_eq_singleton] using
        measure_singleton (aGrid k.succ)
    filter_upwards [hNe] with a haNe haMem
    exact (perturbedBinEnsemble_eq_on_bin hMono P δ i k
      ⟨haMem.1.le, lt_of_le_of_ne haMem.2 haNe⟩).symm
  refine ⟨fun i k ↦ (intervalIntegrable_const.add (hδInt i k)).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (hAeImp i k)),
    fun i k ↦ ?_⟩
  have hlt : aGrid k.castSucc < aGrid k.succ := hMono Fin.castSucc_lt_succ
  have hne : aGrid k.succ - aGrid k.castSucc ≠ 0 := sub_ne_zero.mpr hlt.ne'
  rw [← intervalIntegral.integral_congr_ae (hAeImp i k),
    intervalIntegral.integral_add intervalIntegrable_const (hδInt i k),
    intervalIntegral.integral_const, hδZero i k, add_zero, smul_eq_mul, mul_div_cancel₀ _ hne]

/-- Bounded ensemble slope parameter `θ_i = (i + 1) / (Ne + 2) - 1 / 2 ∈ (-1/2, 1/2)`. -/
noncomputable def ensembleSlope {Ne : ℕ} (i : Fin Ne) : ℝ :=
  (((i : ℕ) : ℝ) + 1) / ((Ne : ℝ) + 2) - 1 / 2

/-- Unfolded formula for `ensembleSlope`. -/
theorem ensembleSlope_def {Ne : ℕ} :
    ensembleSlope (Ne := Ne) = fun i : Fin Ne ↦ (((i : ℕ) : ℝ) + 1) / ((Ne : ℝ) + 2) - 1 / 2 :=
  rfl

@[simp, grind =]
theorem ensembleSlope_apply {Ne : ℕ} (i : Fin Ne) :
    ensembleSlope i = (((i : ℕ) : ℝ) + 1) / ((Ne : ℝ) + 2) - 1 / 2 := rfl

/-- Explicit affine intra-bin zero-mean perturbation on `[aGrid k.castSucc, aGrid k.succ)`. -/
noncomputable def linearBinPerturbation {Ne K : ℕ} (aGrid : Fin (K + 1) → ℝ) (P : Fin K → ℝ)
    (i : Fin Ne) (k : Fin K) (a : ℝ) : ℝ :=
  (P k / (aGrid k.succ - aGrid k.castSucc)) *
    (ensembleSlope i * (2 * a - (aGrid k.castSucc + aGrid k.succ)) /
      (aGrid k.succ - aGrid k.castSucc))

/-- Unfolded formula for `linearBinPerturbation`. -/
theorem linearBinPerturbation_def {Ne K : ℕ} (aGrid : Fin (K + 1) → ℝ) (P : Fin K → ℝ) :
    linearBinPerturbation (Ne := Ne) aGrid P = fun i k a ↦
      (P k / (aGrid k.succ - aGrid k.castSucc)) *
        (ensembleSlope i * (2 * a - (aGrid k.castSucc + aGrid k.succ)) /
          (aGrid k.succ - aGrid k.castSucc)) := rfl

@[simp, grind =]
theorem linearBinPerturbation_apply {Ne K : ℕ} (aGrid : Fin (K + 1) → ℝ) (P : Fin K → ℝ)
    (i : Fin Ne) (k : Fin K) (a : ℝ) :
    linearBinPerturbation aGrid P i k a =
      (P k / (aGrid k.succ - aGrid k.castSucc)) *
        (ensembleSlope i * (2 * a - (aGrid k.castSucc + aGrid k.succ)) /
          (aGrid k.succ - aGrid k.castSucc)) := rfl

/-- Concrete ensemble of initial population distributions obtained by adding `linearBinPerturbation`
to `empiricalBinDensity`. -/
noncomputable def linearPerturbedEnsemble {Ne K : ℕ} (aGrid : Fin (K + 1) → ℝ) (P : Fin K → ℝ)
    (i : Fin Ne) (a : ℝ) : ℝ :=
  perturbedBinEnsemble aGrid P (linearBinPerturbation aGrid P) i a

/-- Unfolded formula for `linearPerturbedEnsemble`. -/
theorem linearPerturbedEnsemble_def {Ne K : ℕ} (aGrid : Fin (K + 1) → ℝ) (P : Fin K → ℝ) :
    linearPerturbedEnsemble (Ne := Ne) aGrid P =
      perturbedBinEnsemble aGrid P (linearBinPerturbation aGrid P) := rfl

@[simp, grind =]
theorem linearPerturbedEnsemble_apply {Ne K : ℕ} (aGrid : Fin (K + 1) → ℝ) (P : Fin K → ℝ)
    (i : Fin Ne) (a : ℝ) :
    linearPerturbedEnsemble aGrid P i a =
      perturbedBinEnsemble aGrid P (linearBinPerturbation aGrid P) i a := rfl

private lemma exists_mem_Ico_of_strictMono {K : ℕ} {aGrid : Fin (K + 1) → ℝ}
    (hMono : StrictMono aGrid) {a : ℝ} (ha : a ∈ Ico (aGrid 0) (aGrid (Fin.last K))) :
    ∃ k : Fin K, a ∈ Ico (aGrid k.castSucc) (aGrid k.succ) := by
  induction K with
  | zero => exact absurd (ha.1.trans_lt ha.2) (lt_irrefl _)
  | succ K ih =>
    by_cases hlt : a < aGrid (Fin.last K).castSucc
    · obtain ⟨k, hk⟩ := ih (fun j₁ j₂ hj ↦ hMono (Fin.castSucc_lt_castSucc_iff.mpr hj)) ⟨ha.1, hlt⟩
      exact ⟨k.castSucc, by simpa only [Fin.castSucc_succ] using hk⟩
    · push Not at hlt
      exact ⟨Fin.last K, hlt, by simpa only [Fin.succ_last] using ha.2⟩

/-- **Exact census bin consistency of `linearPerturbedEnsemble`.** -/
theorem isEnsembleBinConsistent_linearPerturbedEnsemble {Ne K : ℕ} {aGrid : Fin (K + 1) → ℝ}
    (hMesh : IsAgeMesh K aGrid) (P : Fin K → ℝ) :
    IsEnsembleBinConsistent aGrid P (linearPerturbedEnsemble (Ne := Ne) aGrid P) := by
  rw [linearPerturbedEnsemble_def]
  refine isEnsembleBinConsistent_perturbedBinEnsemble hMesh.2 P (fun i k ↦ ?_) (fun i k ↦ ?_)
  · exact (by rw [linearBinPerturbation_def]; fun_prop :
      Continuous (linearBinPerturbation aGrid P i k)).intervalIntegrable _ _
  · let a₁ := aGrid k.castSucc
    let a₂ := aGrid k.succ
    let c := (P k / (a₂ - a₁)) * (ensembleSlope i / (a₂ - a₁))
    have hEq : linearBinPerturbation aGrid P i k = fun a ↦ c * (2 * a - (a₁ + a₂)) := by
      ext a; simp only [linearBinPerturbation_apply, a₁, a₂, c]; ring
    rw [hEq, intervalIntegral.integral_const_mul]
    have hAntideriv : ∀ a ∈ uIcc a₁ a₂,
        HasDerivAt (fun x : ℝ ↦ x ^ 2 - (a₁ + a₂) * x) (2 * a - (a₁ + a₂)) a := by
      intro a _
      have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * a) a :=
        (hasDerivAt_pow 2 a).congr_deriv (by norm_num)
      have h2 : HasDerivAt (fun x : ℝ ↦ (a₁ + a₂) * x) (a₁ + a₂) a := by
        simpa only [mul_one] using (hasDerivAt_id' a).const_mul (a₁ + a₂)
      exact h1.sub h2
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hAntideriv
      ((by fun_prop : Continuous fun a : ℝ ↦ 2 * a - (a₁ + a₂)).intervalIntegrable a₁ a₂)
    rw [hFTC]; ring

/-- **Distinctness and strict positivity of intra-bin perturbed ensemble members.** For any age
mesh `aGrid : Fin (K + 2) → ℝ` with at least one age bin, positive empirical bin counts `P k > 0`,
and at least two ensemble members (`Ne + 2`), `linearPerturbedEnsemble` produces distinct ensemble
members (`u₀Ens 0 ≠ u₀Ens 1`) that all satisfy `IsEnsembleBinConsistent aGrid P u₀Ens` and are
strictly positive everywhere on `[aGrid 0, aGrid (Fin.last (K + 1)))`. -/
theorem linearPerturbedEnsemble_consistent_ne_and_pos {Ne K : ℕ} {aGrid : Fin (K + 2) → ℝ}
    (hMesh : IsAgeMesh (K + 1) aGrid) {P : Fin (K + 1) → ℝ} (hP : ∀ k, 0 < P k) :
    let u₀Ens := linearPerturbedEnsemble (Ne := Ne + 2) aGrid P
    IsEnsembleBinConsistent aGrid P u₀Ens ∧
      u₀Ens 0 ≠ u₀Ens 1 ∧
      ∀ i, ∀ a ∈ Ico (aGrid 0) (aGrid (Fin.last (K + 1))), 0 < u₀Ens i a := by
  intro u₀Ens
  refine ⟨isEnsembleBinConsistent_linearPerturbedEnsemble hMesh P, ?_, ?_⟩
  · intro hEq
    have hAt0 := congr_fun hEq (aGrid 0)
    have hlt0 : aGrid (0 : Fin (K + 1)).castSucc < aGrid (0 : Fin (K + 1)).succ :=
      hMesh.2 Fin.castSucc_lt_succ
    have hMem0 : aGrid 0 ∈ Ico (aGrid (0 : Fin (K + 1)).castSucc) (aGrid (0 : Fin (K + 1)).succ) :=
      ⟨le_rfl, hlt0⟩
    have hv0 := perturbedBinEnsemble_eq_on_bin hMesh.2 P (linearBinPerturbation aGrid P)
      (0 : Fin (Ne + 2)) 0 hMem0
    have hv1 := perturbedBinEnsemble_eq_on_bin hMesh.2 P (linearBinPerturbation aGrid P)
      (1 : Fin (Ne + 2)) 0 hMem0
    dsimp only [u₀Ens] at hAt0
    rw [linearPerturbedEnsemble_apply, linearPerturbedEnsemble_apply, hv0, hv1] at hAt0
    simp only [linearBinPerturbation_apply, Fin.castSucc_zero] at hAt0
    have hL : 0 < aGrid (0 : Fin (K + 1)).succ - aGrid 0 := sub_pos.mpr hlt0
    have hDensPos : 0 < P 0 / (aGrid (0 : Fin (K + 1)).succ - aGrid 0) := div_pos (hP 0) hL
    have hSlopeEq : ensembleSlope (0 : Fin (Ne + 2)) = ensembleSlope (1 : Fin (Ne + 2)) := by
      have hSimp : ∀ i : Fin (Ne + 2),
          ensembleSlope i * (2 * aGrid 0 - (aGrid 0 + aGrid (0 : Fin (K + 1)).succ)) /
              (aGrid (0 : Fin (K + 1)).succ - aGrid 0) = -ensembleSlope i := fun i ↦ by
        rw [show 2 * aGrid 0 - (aGrid 0 + aGrid (0 : Fin (K + 1)).succ) =
            -(aGrid (0 : Fin (K + 1)).succ - aGrid 0) by ring,
          mul_neg, neg_div, mul_div_cancel_right₀ _ hL.ne']
      rw [hSimp 0, hSimp 1] at hAt0; nlinarith
    simp only [ensembleSlope_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
      at hSlopeEq
    have hDenPos : (0 : ℝ) < ((Ne + 2 : ℕ) : ℝ) + 2 := by positivity
    linarith [(div_left_inj₀ hDenPos.ne').mp (by linarith :
      ((0 : ℝ) + 1) / (((Ne + 2 : ℕ) : ℝ) + 2) = ((1 : ℝ) + 1) / (((Ne + 2 : ℕ) : ℝ) + 2))]
  · intro i a ha
    obtain ⟨k, hk⟩ := exists_mem_Ico_of_strictMono hMesh.2 ha
    dsimp only [u₀Ens]
    rw [linearPerturbedEnsemble_apply,
      perturbedBinEnsemble_eq_on_bin hMesh.2 P (linearBinPerturbation aGrid P) i k hk,
      linearBinPerturbation_apply]
    let a₁ := aGrid k.castSucc
    let a₂ := aGrid k.succ
    have hL : 0 < a₂ - a₁ := sub_pos.mpr (hk.1.trans_lt hk.2)
    have hSlopeLo : -1 / 2 < ensembleSlope i := by
      rw [ensembleSlope_apply]
      linarith [show 0 < (((i : ℕ) : ℝ) + 1) / (((Ne + 2 : ℕ) : ℝ) + 2) by positivity]
    have hSlopeHi : ensembleSlope i < 1 / 2 := by
      rw [ensembleSlope_apply]
      have hiLt : ((i : ℕ) : ℝ) + 1 < ((Ne + 2 : ℕ) : ℝ) + 2 := by
        exact_mod_cast Nat.lt_add_right 1 (Nat.add_lt_add_right i.isLt 1)
      linarith [(div_lt_one (by positivity)).mpr hiLt]
    have hFactorPos : 0 < 1 + ensembleSlope i * (2 * a - (a₁ + a₂)) / (a₂ - a₁) := by
      have hProdGt : -(a₂ - a₁) / 2 < ensembleSlope i * (2 * a - (a₁ + a₂)) := by
        rcases le_or_gt 0 (2 * a - (a₁ + a₂)) with h0 | h0 <;> nlinarith [hk.1, hk.2]
      have hDivGt : -1 / 2 < ensembleSlope i * (2 * a - (a₁ + a₂)) / (a₂ - a₁) := by
        rw [lt_div_iff₀ hL]; linarith
      linarith
    change 0 < P k / (a₂ - a₁) +
      P k / (a₂ - a₁) * (ensembleSlope i * (2 * a - (a₁ + a₂)) / (a₂ - a₁))
    have hFac : P k / (a₂ - a₁) +
        P k / (a₂ - a₁) * (ensembleSlope i * (2 * a - (a₁ + a₂)) / (a₂ - a₁)) =
        (P k / (a₂ - a₁)) * (1 + ensembleSlope i * (2 * a - (a₁ + a₂)) / (a₂ - a₁)) := by ring
    rw [hFac]
    exact mul_pos (div_pos (hP k) hL) hFactorPos

/-- PDE-based forward mortality count operator $\mathcal{H}(\mu)$ mapping a mortality hazard `μ`
to predicted deaths across age bracket `[aGrid p.1.castSucc, aGrid p.1.succ]` and time interval
`[tGrid p.2.castSucc, tGrid p.2.succ]` by integrating `μ(a, t) * demographicSol(a, t)`. -/
noncomputable def predictedBinDeaths {K J : ℕ} (t₀ : ℝ) (aGrid : Fin (K + 1) → ℝ)
    (tGrid : Fin (J + 1) → ℝ) (ξ : ℝ → ℝ → ℝ) (α u₀ : ℝ → ℝ) (μ : ℝ → ℝ → ℝ)
    (p : Fin K × Fin J) : ℝ :=
  ∫ t in tGrid p.2.castSucc..tGrid p.2.succ,
    ∫ a in aGrid p.1.castSucc..aGrid p.1.succ,
      μ a t * demographicSol t₀ μ ξ α u₀ a t

/-- Unfolded formula for `predictedBinDeaths`. -/
theorem predictedBinDeaths_def {K J : ℕ} (t₀ : ℝ) (aGrid : Fin (K + 1) → ℝ)
    (tGrid : Fin (J + 1) → ℝ) (ξ : ℝ → ℝ → ℝ) (α u₀ : ℝ → ℝ) (μ : ℝ → ℝ → ℝ) :
    predictedBinDeaths t₀ aGrid tGrid ξ α u₀ μ = fun p ↦
      ∫ t in tGrid p.2.castSucc..tGrid p.2.succ,
        ∫ a in aGrid p.1.castSucc..aGrid p.1.succ,
          μ a t * demographicSol t₀ μ ξ α u₀ a t := rfl

@[simp, grind =]
theorem predictedBinDeaths_apply {K J : ℕ} (t₀ : ℝ) (aGrid : Fin (K + 1) → ℝ)
    (tGrid : Fin (J + 1) → ℝ) (ξ : ℝ → ℝ → ℝ) (α u₀ : ℝ → ℝ) (μ : ℝ → ℝ → ℝ)
    (p : Fin K × Fin J) :
    predictedBinDeaths t₀ aGrid tGrid ξ α u₀ μ p =
      ∫ t in tGrid p.2.castSucc..tGrid p.2.succ,
        ∫ a in aGrid p.1.castSucc..aGrid p.1.succ,
          μ a t * demographicSol t₀ μ ξ α u₀ a t := rfl

/-- **Strict positivity of predicted age-time bin death counts.** When `aGrid` is an `IsAgeMesh`,
`tGrid` is strictly increasing above `t₀`, `μ > 0`, `ξ ≥ 0`, `α > 0`, `u₀ > 0`, and the continuous
data satisfy `u₀ 0 = α t₀`, every age-time cell `p : Fin K × Fin J` has strictly positive
predicted death count `0 < predictedBinDeaths t₀ aGrid tGrid ξ α u₀ μ p`. -/
theorem predictedBinDeaths_pos {K J : ℕ} {t₀ : ℝ} {aGrid : Fin (K + 1) → ℝ}
    {tGrid : Fin (J + 1) → ℝ} {ξ : ℝ → ℝ → ℝ} {α u₀ : ℝ → ℝ} {μ : ℝ → ℝ → ℝ}
    (haGrid : IsAgeMesh K aGrid) (ht₀ : t₀ ≤ tGrid 0) (htGrid : StrictMono tGrid)
    (hμCont : Continuous (Function.uncurry μ)) (hξCont : Continuous (Function.uncurry ξ))
    (hαCont : Continuous α) (hu₀Cont : Continuous u₀) (hcompat : u₀ 0 = α t₀)
    (hμPos : ∀ a ≥ 0, ∀ t ≥ t₀, 0 < μ a t)
    (hξNonneg : ∀ a ≥ 0, ∀ t ≥ t₀, 0 ≤ ξ a t)
    (hαPos : ∀ t ≥ t₀, 0 < α t) (hu₀Pos : ∀ a ≥ 0, 0 < u₀ a)
    (p : Fin K × Fin J) :
    0 < predictedBinDeaths t₀ aGrid tGrid ξ α u₀ μ p := by
  have hProdCont : Continuous (fun q : ℝ × ℝ ↦ μ q.1 q.2 * demographicSol t₀ μ ξ α u₀ q.1 q.2) :=
    hμCont.mul (continuous_uncurry_demographicSol hμCont hξCont hαCont hu₀Cont hcompat)
  let a₁ := aGrid p.1.castSucc
  let a₂ := aGrid p.1.succ
  let t₁ := tGrid p.2.castSucc
  let t₂ := tGrid p.2.succ
  have ha₁₂ : a₁ < a₂ := haGrid.2 Fin.castSucc_lt_succ
  have ht₁₂ : t₁ < t₂ := htGrid Fin.castSucc_lt_succ
  have ha₁Nonneg : 0 ≤ a₁ := haGrid.nonneg p.1.castSucc
  have ht₁Ge : t₀ ≤ t₁ := ht₀.trans (htGrid.monotone (Fin.zero_le p.2.castSucc))
  let inner : ℝ → ℝ := fun t ↦ ∫ a in a₁..a₂, μ a t * demographicSol t₀ μ ξ α u₀ a t
  have hInnerCont : Continuous inner :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      (f := fun (t : ℝ) (a : ℝ) ↦ μ a t * demographicSol t₀ μ ξ α u₀ a t)
      (hProdCont.comp (continuous_snd.prodMk continuous_fst)) a₁ a₂
  have hInnerPos : ∀ t ∈ Icc t₁ t₂, 0 < inner t := by
    intro t ht
    have htGe : t₀ ≤ t := ht₁Ge.trans ht.1
    have hfCont : Continuous (fun a ↦ μ a t * demographicSol t₀ μ ξ α u₀ a t) :=
      hProdCont.comp (continuous_id.prodMk continuous_const)
    have hfPos : ∀ a ∈ Icc a₁ a₂, 0 < μ a t * demographicSol t₀ μ ξ α u₀ a t := fun a ha ↦
      mul_pos (hμPos a (ha₁Nonneg.trans ha.1) t htGe)
        (demographicSol_pos (ha₁Nonneg.trans ha.1) htGe hu₀Pos hαPos hξNonneg hμCont hξCont)
    exact intervalIntegral.integral_pos ha₁₂ hfCont.continuousOn
      (fun a ha ↦ (hfPos a ⟨ha.1.le, ha.2⟩).le) ⟨a₁, ⟨le_rfl, ha₁₂.le⟩, hfPos a₁ ⟨le_rfl, ha₁₂.le⟩⟩
  rw [predictedBinDeaths_apply]
  exact intervalIntegral.integral_pos ht₁₂ hInnerCont.continuousOn
    (fun t ht ↦ (hInnerPos t ⟨ht.1.le, ht.2⟩).le)
    ⟨t₁, ⟨le_rfl, ht₁₂.le⟩, hInnerPos t₁ ⟨le_rfl, ht₁₂.le⟩⟩

end EnsembleAndForwardOperator

end Papers.arxiv_2507_20179
