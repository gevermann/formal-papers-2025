module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zbigniew Palmowski, Lewis Ramsden,
   Apostolos D. Papaioannou, "Finite-Time Ruin for the Compound Markov Binomial Risk Model",
   arXiv:2507.16448, https://arxiv.org/abs/2507.16448. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_16448.Ballot
public import Papers.arxiv_2507_16448.UpperHitting

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Distribution of the Time to Ruin and Seal-Type Finite-Time Survival Formula

Formalization under standard Lean axioms of Section 4.2 (`\subsection{Distribution of the time
to ruin}`) and Section 5 (`\section{Finite-Time Ruin - x\geq 0}`, Theorem 4 Seal-Type Formula and
Remark 6) of `arXiv:2507.16448v1` (`BallotV5-Submitted.tex`):

1. **Distribution of the time to ruin (`x = 0` and `x = 1`)**:
   `statePathMeasure_ruinTime_zero_eq_one`, `pathMeasure_ruinTime_zero_eq_one_envState`,
   `statePathMeasure_ruinTime_zero_ge_succ_envState`, `statePathMeasure_ruinTime_zero_eq`,
   `pathMeasure_ruinTime_zero_eq`, `statePathMeasure_ruinTime_one_eq`, and
   `pathMeasure_ruinTime_one_eq`.
2. **Reversed hitting-time decomposition and Seal-type finite-time survival formula (`x ≥ 0`)**:
   `revKernel_upperHitTime_ge_and_surplus_eq`, `seal_survival_prob`, `seal_volterra_identity`,
   `seal_survival_prob_of_unique`, `seal_volterra_identity_of_unique`, and
   `twoStateClaimLaw_seal_witness`.

## Main declarations

* `Papers.arxiv_2507_16448.statePathMeasure_ruinTime_zero_eq_one`,
  `Papers.arxiv_2507_16448.pathMeasure_ruinTime_zero_eq_one_envState`,
  `Papers.arxiv_2507_16448.statePathMeasure_ruinTime_zero_eq`,
  `Papers.arxiv_2507_16448.pathMeasure_ruinTime_zero_eq`,
  `Papers.arxiv_2507_16448.statePathMeasure_ruinTime_one_eq`,
  `Papers.arxiv_2507_16448.pathMeasure_ruinTime_one_eq`.
* `Papers.arxiv_2507_16448.revKernel_upperHitTime_ge_and_surplus_eq`,
  `Papers.arxiv_2507_16448.seal_survival_prob`,
  `Papers.arxiv_2507_16448.seal_volterra_identity`,
  `Papers.arxiv_2507_16448.seal_survival_prob_of_unique`,
  `Papers.arxiv_2507_16448.seal_volterra_identity_of_unique`,
  `Papers.arxiv_2507_16448.twoStateClaimLaw_seal_witness`.

## Source correspondence

Section 4.2 (`Distribution of the time to ruin`, lines 416–460) and Section 5 (`Finite-Time
Ruin - x ≥ 0`, lines 463–559) of `BallotV5-Submitted.tex`
(`arXiv:2507.16448v1`):
* Theorem 3 (lines 420–427): `statePathMeasure_ruinTime_zero_eq_one`,
  `pathMeasure_ruinTime_zero_eq_one_envState`, `statePathMeasure_ruinTime_zero_eq`,
  `pathMeasure_ruinTime_zero_eq`.
* Eq. `\eqref{eq:dist1}` and Remark 5 (lines 449–460): `statePathMeasure_ruinTime_one_eq`,
  `pathMeasure_ruinTime_one_eq`.
* Eq. `\eqref{eq:genx1}` (lines 494–500): `revKernel_upperHitTime_ge_and_surplus_eq`.
* Theorem 4 (`\label{thm:seal}`, Eq. `\eqref{mainidentballot}`, lines 471–538):
  `seal_survival_prob`.
* Remark 6 (lines 541–555): `seal_volterra_identity`, `seal_survival_prob_of_unique`,
  `seal_volterra_identity_of_unique`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix Topology

namespace Papers.arxiv_2507_16448

/-! ### 1. Distribution of the time to ruin (`x = 0` and `x = 1`, Section 4.2) -/

section RuinTimeDistribution

private lemma toReal_measure_partition_seal {E β : Type*} [Countable E] [MeasurableSpace E]
    [DiscreteMeasurableSpace E] (μ : Measure (ℕ → ℕ × E)) [IsFiniteMeasure μ]
    (k : ℕ) (s : Finset β) {P : (ℕ → ℕ × E) → Prop} {g : (ℕ → ℕ × E) → β}
    (hP : ∀ ω₁ ω₂ : ℕ → ℕ × E, (∀ t ≤ k, ω₁ t = ω₂ t) → (P ω₁ ↔ P ω₂))
    (hg : ∀ ω₁ ω₂ : ℕ → ℕ × E, (∀ t ≤ k, ω₁ t = ω₂ t) → g ω₁ = g ω₂)
    (hmem : ∀ ω, P ω → g ω ∈ s) :
    (μ {ω | P ω}).toReal = ∑ b ∈ s, (μ {ω | P ω ∧ g ω = b}).toReal := by
  have hunion : {ω : ℕ → ℕ × E | P ω} = ⋃ b ∈ s, {ω | P ω ∧ g ω = b} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun h ↦ ⟨g ω, hmem ω h, h, rfl⟩, fun ⟨_, _, h, _⟩ ↦ h⟩
  have hdisj : (s : Set β).PairwiseDisjoint (fun b ↦ {ω : ℕ → ℕ × E | P ω ∧ g ω = b}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.2.symm.trans h2.2)
  have hmeas : ∀ b ∈ s, MeasurableSet {ω : ℕ → ℕ × E | P ω ∧ g ω = b} := fun b _ ↦
    measurableSet_of_depends_on_prefix (k := k) fun ω₁ ω₂ h ↦ by
      simp only [Set.mem_ofPred_eq, hg ω₁ ω₂ h]; exact and_congr_left fun _ ↦ hP ω₁ ω₂ h
  rw [hunion, measure_biUnion_finset hdisj hmeas, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _]

private lemma toReal_measure_sdiff_of_subset {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {A B : Set Ω} (hBA : B ⊆ A) (hB : MeasurableSet B) :
    (μ (A \ B)).toReal = (μ A).toReal - (μ B).toReal := by
  rw [measure_sdiff hBA hB.nullMeasurableSet (measure_ne_top μ B),
    ENNReal.toReal_sub_of_le (measure_mono hBA) (measure_ne_top μ A)]

private lemma pathMeasure_toReal_eq_sum_statePathMeasure {E : Type*} [Fintype E]
    [MeasurableSpace E] [DiscreteMeasurableSpace E] (κ : E → PMF (ℕ × E)) (π : PMF E)
    {A : Set (ℕ → ℕ × E)} (hA : MeasurableSet A) :
    (pathMeasure κ π A).toReal = ∑ i : E, pmfVec π i * (statePathMeasure κ i A).toReal := by
  have hfin : ∀ i : E, (π i • statePathMeasure κ i) A ≠ ⊤ := fun i ↦ by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top (PMF.apply_ne_top π i) (measure_ne_top _ _)
  rw [pathMeasure_eq_sum_smul_statePathMeasure κ π, ← Measure.sum_fintype, Measure.sum_apply _ hA,
    tsum_fintype, ENNReal.toReal_sum fun i _ ↦ hfin i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul, pmfVec_apply]

private lemma statePathMeasure_envState_one_toReal {E : Type*} [Fintype E] [MeasurableSpace E]
    [DiscreteMeasurableSpace E] (κ : E → PMF (ℕ × E)) (i j : E) :
    (statePathMeasure κ i {ω | envState ω 1 = j}).toReal = transMat κ i j := by
  have hunion : {ω : ℕ → ℕ × E | envState ω 1 = j} =
      ⋃ m : ℕ, {ω | claimSize ω 1 = m ∧ envState ω 1 = j} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun h ↦ ⟨claimSize ω 1, rfl, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun m : ℕ ↦
      {ω : ℕ → ℕ × E | claimSize ω 1 = m ∧ envState ω 1 = j}) :=
    fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
  have hmeas : ∀ m : ℕ, MeasurableSet {ω : ℕ → ℕ × E | claimSize ω 1 = m ∧ envState ω 1 = j} :=
    fun m ↦ (measurable_claimSize 1 (measurableSet_singleton m)).inter
      (measurable_envState 1 (measurableSet_singleton j))
  rw [hunion, measure_iUnion hdisj hmeas,
    ENNReal.tsum_toReal_eq fun m ↦ measure_ne_top (statePathMeasure κ i) _, transMat_apply]
  refine tsum_congr fun m ↦ ?_
  exact statePathMeasure_step_one_toReal κ i j m

private lemma statePathMeasure_aggClaim_toReal {E : Type*} [Fintype E] [DecidableEq E]
    [MeasurableSpace E] [DiscreteMeasurableSpace E] (κ : E → PMF (ℕ × E))
    (i : E) (n m : ℕ) :
    (statePathMeasure κ i {ω | aggClaim ω n = m}).toReal = ∑ j : E, claimMatConv κ n m i j := by
  rw [toReal_measure_partition_seal (statePathMeasure κ i) n Finset.univ
      (g := fun ω ↦ envState ω n)
      (fun ω₁ ω₂ h ↦ by
        simp only [aggClaim_def, claimSize_apply]
        rw [Finset.sum_congr rfl fun r hr ↦ congrArg Prod.fst (h r (Finset.mem_Icc.mp hr).2)])
      (fun ω₁ ω₂ h ↦ by simp only [envState_apply, h n le_rfl])
      (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact aggClaim_prob_eq_claimMatConv κ n m i j

variable {E : Type*} [Fintype E] [MeasurableSpace E] [DiscreteMeasurableSpace E]

/-- **First-period ruin joint distribution (`n = 1`, fixed initial state)**:
$\mathbb{P}_i(\tau^-_0 = 1, J_1 = j) = (\mathbf{P} - \mathbf{\Lambda}(0))_{i, j}$. -/
theorem statePathMeasure_ruinTime_zero_eq_one (κ : E → PMF (ℕ × E)) (i j : E) :
    (statePathMeasure κ i {ω | ruinTime 0 ω = 1 ∧ envState ω 1 = j}).toReal =
      (transMat κ - claimMat κ 0) i j := by
  let A : Set (ℕ → ℕ × E) := {ω | envState ω 1 = j}
  let B : Set (ℕ → ℕ × E) := {ω | claimSize ω 1 = 0 ∧ envState ω 1 = j}
  have hset : {ω : ℕ → ℕ × E | ruinTime 0 ω = 1 ∧ envState ω 1 = j} = A \ B := by
    ext ω
    simp only [A, B, Set.mem_ofPred_eq, Set.mem_sdiff, ruinTime_eq_one_iff]
    refine ⟨fun ⟨hc, hj⟩ ↦ ⟨hj, fun ⟨hc0, _⟩ ↦ by omega⟩, fun ⟨hj, hnot⟩ ↦ ⟨?_, hj⟩⟩
    by_contra hlt; exact hnot ⟨by omega, hj⟩
  have hBA : B ⊆ A := fun _ h ↦ h.2
  have hB : MeasurableSet B := (measurable_claimSize 1 (measurableSet_singleton 0)).inter
    (measurable_envState 1 (measurableSet_singleton j))
  rw [hset, toReal_measure_sdiff_of_subset _ hBA hB, statePathMeasure_envState_one_toReal,
    statePathMeasure_step_one_toReal, Matrix.sub_apply]

/-- **First-period ruin joint distribution (`n = 1`, stationary initial distribution)**:
$\mathbb{P}_{\boldsymbol{\pi}}(\tau^-_0 = 1, J_1 = j) =
(\boldsymbol{\pi}(\mathbf{P} - \mathbf{\Lambda}(0)))_j$. -/
theorem pathMeasure_ruinTime_zero_eq_one_envState (κ : E → PMF (ℕ × E)) (π : PMF E) (j : E) :
    (pathMeasure κ π {ω | ruinTime 0 ω = 1 ∧ envState ω 1 = j}).toReal =
      (pmfVec π ᵥ* (transMat κ - claimMat κ 0)) j := by
  have hmeas : MeasurableSet {ω : ℕ → ℕ × E | ruinTime 0 ω = 1 ∧ envState ω 1 = j} :=
    measurableSet_of_depends_on_prefix (k := 1) fun ω₁ ω₂ h ↦ by
      simp only [Set.mem_ofPred_eq, ruinTime_eq_one_iff, claimSize_apply, envState_apply]
      rw [h 1 le_rfl]
  rw [pathMeasure_toReal_eq_sum_statePathMeasure κ π hmeas, Matrix.vecMul, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [statePathMeasure_ruinTime_zero_eq_one]

/-- Finite-horizon zero-surplus survival joint matrix for `1 ≤ k`:
$\mathbb{P}_i(\tau^-_0 \ge k + 1, J_k = j) = \left(\sum_{x=1}^k \mathbf{V}(k, x)\right)_{i, j}$. -/
theorem statePathMeasure_ruinTime_zero_ge_succ_envState [DecidableEq E] (κ : E → PMF (ℕ × E))
    (h0 : ∀ a b : E, 0 < claimMat κ 0 a b) {k : ℕ} (hk : 1 ≤ k) (i j : E) :
    (statePathMeasure κ i {ω | ((k + 1 : ℕ) : ℕ∞) ≤ ruinTime 0 ω ∧ envState ω k = j}).toReal =
      (∑ x ∈ Finset.Icc 1 k, lagrangeMatV κ k x) i j := by
  rw [toReal_measure_partition_seal (statePathMeasure κ i) k
      (Finset.Icc (1 : ℤ) (k : ℤ))
      (g := fun ω ↦ surplus 0 ω k)
      (fun ω₁ ω₂ h ↦ by
        simp only [ruinTime_ge_succ_iff, envState_apply]
        rw [h k le_rfl]
        exact and_congr_left fun _ ↦ forall₂_congr fun r _ ↦ imp_congr_right fun hr ↦ by
          rw [surplus_eq_of_eq_on_prefix 0 h hr])
      (fun ω₁ ω₂ h ↦ surplus_eq_of_eq_on_prefix 0 h le_rfl)
      (fun ω ⟨hsurv, _⟩ ↦ Finset.mem_Icc.mpr ⟨by
        have := (ruinTime_ge_succ_iff.mp hsurv) k hk le_rfl; omega, by
        simpa using surplus_le_add 0 ω k⟩),
    Matrix.sum_apply]
  refine Finset.sum_bij (fun (z : ℤ) _ ↦ z.toNat) ?_ ?_ ?_ ?_
  · intro z hz; simp only [Finset.mem_Icc] at hz ⊢; omega
  · intro z₁ hz₁ z₂ hz₂ heq; simp only [Finset.mem_Icc] at hz₁ hz₂; omega
  · intro x hx; simp only [Finset.mem_Icc] at hx ⊢
    exact ⟨(x : ℤ), ⟨by omega, by omega⟩, by omega⟩
  · intro z hz
    have hz_eq : ((z.toNat : ℕ) : ℤ) = z := by
      simp only [Finset.mem_Icc] at hz; omega
    have hz1 : 1 ≤ z.toNat := by simp only [Finset.mem_Icc] at hz; omega
    have hset : {ω : ℕ → ℕ × E | (((k + 1 : ℕ) : ℕ∞) ≤ ruinTime 0 ω ∧ envState ω k = j) ∧
        surplus 0 ω k = z} =
        {ω | ((k + 1 : ℕ) : ℕ∞) ≤ ruinTime 0 ω ∧ surplus 0 ω k = (z.toNat : ℤ) ∧
          envState ω k = j} := by
      ext ω; simp only [Set.mem_ofPred_eq, hz_eq]; tauto
    rw [hset, statePathMeasure_ruinTime_surplus_eq_lagrangeMatV κ h0 k hz1 i j]

private lemma statePathMeasure_ruinTime_zero_ge_eq_mul_transMat [DecidableEq E]
    (κ : E → PMF (ℕ × E)) (h0 : ∀ a b : E, 0 < claimMat κ 0 a b) {k : ℕ} (hk : 1 ≤ k) (i j : E) :
    (statePathMeasure κ i {ω | ((k + 1 : ℕ) : ℕ∞) ≤ ruinTime 0 ω ∧
        envState ω (k + 1) = j}).toReal =
      ((∑ x ∈ Finset.Icc 1 k, lagrangeMatV κ k x) * transMat κ) i j := by
  rw [toReal_measure_partition_seal (statePathMeasure κ i) (k + 1) Finset.univ
      (g := fun ω ↦ envState ω k)
      (fun ω₁ ω₂ h ↦ by
        simp only [ruinTime_ge_succ_iff, envState_apply]
        rw [h (k + 1) le_rfl]
        exact and_congr_left fun _ ↦ forall₂_congr fun r _ ↦ imp_congr_right fun hr ↦ by
          rw [surplus_eq_of_eq_on_prefix 0 h (by omega)])
      (fun ω₁ ω₂ h ↦ by simp only [envState_apply, h k (by omega)])
      (fun _ _ ↦ Finset.mem_univ _),
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  let A : Set (ℕ → ℕ × E) := {ω | ((k + 1 : ℕ) : ℕ∞) ≤ ruinTime 0 ω ∧ envState ω k = l}
  let B : Set (ℕ → ℕ × E) := {ω | envState ω 1 = j}
  have hinter : {ω : ℕ → ℕ × E |
      (((k + 1 : ℕ) : ℕ∞) ≤ ruinTime 0 ω ∧ envState ω (k + 1) = j) ∧ envState ω k = l} =
      A ∩ shiftFrom k ⁻¹' B := by
    ext ω; simp only [A, B, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
      envState_shiftFrom]; tauto
  have hA : ∀ ω₁ ω₂ : ℕ → ℕ × E, (∀ r ≤ k, ω₁ r = ω₂ r) → (ω₁ ∈ A ↔ ω₂ ∈ A) :=
    fun ω₁ ω₂ h ↦ by
      simp only [A, Set.mem_ofPred_eq, ruinTime_ge_succ_iff, envState_apply]
      rw [h k le_rfl]
      exact and_congr_left fun _ ↦ forall₂_congr fun r _ ↦ imp_congr_right fun hr ↦ by
        rw [surplus_eq_of_eq_on_prefix 0 h hr]
  have hB : MeasurableSet B := measurable_envState 1 (measurableSet_singleton j)
  rw [hinter, statePathMeasure_inter_shiftFrom_preimage_toReal κ i k l hA (fun _ h ↦ h.2) hB,
    statePathMeasure_ruinTime_zero_ge_succ_envState κ h0 hk i l,
    statePathMeasure_envState_one_toReal]

/-- **Theorem 3 (`n > 1`, matrix form)**: under $\lambda_{ab}(0) > 0$ for all $a, b \in E$, for
every $n > 1$,
$\mathbb{P}(\tau^-_0 = n, J_n) =
\sum_{x=1}^{n-1} \mathbf{V}(n - 1, x)\mathbf{P} - \sum_{x=1}^n \mathbf{V}(n, x)$. -/
theorem statePathMeasure_ruinTime_zero_eq [DecidableEq E] (κ : E → PMF (ℕ × E))
    (h0 : ∀ a b : E, 0 < claimMat κ 0 a b) {n : ℕ} (hn : 1 < n) (i j : E) :
    (statePathMeasure κ i {ω | ruinTime 0 ω = (n : ℕ∞) ∧ envState ω n = j}).toReal =
      ((∑ x ∈ Finset.Icc 1 (n - 1), lagrangeMatV κ (n - 1) x) * transMat κ -
        ∑ x ∈ Finset.Icc 1 n, lagrangeMatV κ n x) i j := by
  let A : Set (ℕ → ℕ × E) := {ω | (n : ℕ∞) ≤ ruinTime 0 ω ∧ envState ω n = j}
  let B : Set (ℕ → ℕ × E) := {ω | ((n + 1 : ℕ) : ℕ∞) ≤ ruinTime 0 ω ∧ envState ω n = j}
  have hset : {ω : ℕ → ℕ × E | ruinTime 0 ω = (n : ℕ∞) ∧ envState ω n = j} = A \ B := by
    ext ω; simp only [A, B, Set.mem_ofPred_eq, Set.mem_sdiff, not_and]
    refine ⟨fun ⟨heq, hj⟩ ↦ ⟨⟨heq.ge, hj⟩, fun hge _ ↦ ?_⟩, fun ⟨⟨hge, hj⟩, hnot⟩ ↦ ⟨?_, hj⟩⟩
    · rw [heq] at hge; exact not_lt_of_ge hge (Nat.cast_lt.mpr (Nat.lt_succ_self n))
    · rcases eq_or_lt_of_le hge with heq | hlt
      · exact heq.symm
      · exact absurd (Order.add_one_le_of_lt hlt) fun hge1 ↦ hnot hge1 hj
  have hBA : B ⊆ A := fun _ ⟨hge, hj⟩ ↦ ⟨le_trans (Nat.cast_le.mpr (Nat.le_succ n)) hge, hj⟩
  have hB : MeasurableSet B :=
    (measurableSet_ruinTime_ge_succ 0 n).inter (measurable_envState n (measurableSet_singleton j))
  have hn_eq : (n : ℕ∞) = (((n - 1) + 1 : ℕ) : ℕ∞) := by congr 1; omega
  have hA_eq : A = {ω | (((n - 1) + 1 : ℕ) : ℕ∞) ≤ ruinTime 0 ω ∧
      envState ω ((n - 1) + 1) = j} := by
    ext ω; simp only [A, Set.mem_ofPred_eq, hn_eq, show (n - 1) + 1 = n by omega]
  rw [hset, toReal_measure_sdiff_of_subset _ hBA hB, hA_eq,
    statePathMeasure_ruinTime_zero_ge_eq_mul_transMat κ h0 (by omega) i j,
    statePathMeasure_ruinTime_zero_ge_succ_envState κ h0 (by omega) i j, Matrix.sub_apply]

/-- **Theorem 3 (`n > 1`, stationary initial distribution)**: under $\lambda_{ab}(0) > 0$ for all
$a, b \in E$, for every $n > 1$,
$\mathbb{P}_{\boldsymbol{\pi}}(\tau^-_0 = n, J_n = j) =
\left(\boldsymbol{\pi}\left(\sum_{x=1}^{n-1} \mathbf{V}(n - 1, x)\mathbf{P} -
\sum_{x=1}^n \mathbf{V}(n, x)\right)\right)_j$. -/
theorem pathMeasure_ruinTime_zero_eq [DecidableEq E] (κ : E → PMF (ℕ × E))
    (h0 : ∀ a b : E, 0 < claimMat κ 0 a b) (π : PMF E) {n : ℕ} (hn : 1 < n) (j : E) :
    (pathMeasure κ π {ω | ruinTime 0 ω = (n : ℕ∞) ∧ envState ω n = j}).toReal =
      (pmfVec π ᵥ* ((∑ x ∈ Finset.Icc 1 (n - 1), lagrangeMatV κ (n - 1) x) * transMat κ -
        ∑ x ∈ Finset.Icc 1 n, lagrangeMatV κ n x)) j := by
  have hmeas : MeasurableSet {ω : ℕ → ℕ × E | ruinTime 0 ω = (n : ℕ∞) ∧ envState ω n = j} :=
    measurableSet_of_depends_on_prefix (k := n) fun ω₁ ω₂ h ↦ by
      simp only [Set.mem_ofPred_eq, ruinTime_eq_coe_iff, envState_apply]
      rw [h n le_rfl, surplus_eq_of_eq_on_prefix 0 h le_rfl]
      exact and_congr_left fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
        forall₂_congr fun r _ ↦ imp_congr_right fun hr ↦ by
          rw [surplus_eq_of_eq_on_prefix 0 h hr.le]
  rw [pathMeasure_toReal_eq_sum_statePathMeasure κ π hmeas, Matrix.vecMul, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [statePathMeasure_ruinTime_zero_eq κ h0 hn i j]

private lemma ruinTime_zero_eq_succ_iff_claimSize_zero_and_shiftFrom {E' : Type*}
    {n : ℕ} (hn : 1 ≤ n) (ω : ℕ → ℕ × E') :
    ruinTime 0 ω = ((n + 1 : ℕ) : ℕ∞) ↔
      claimSize ω 1 = 0 ∧ ruinTime 1 (shiftFrom 1 ω) = (n : ℕ∞) := by
  have hsurp1 : ∀ (ω' : ℕ → ℕ × E') (k : ℕ), surplus 1 ω' k = surplus 0 ω' k + 1 :=
    fun ω' k ↦ by simp only [surplus_def]; ring
  have hsurp01 : surplus 0 ω 1 = 1 - (claimSize ω 1 : ℤ) := by
    simp only [surplus_def, zero_add, Nat.cast_one, aggClaim_def,
      Finset.Icc_self, Finset.sum_singleton]
  have hn1 : n + 1 = 1 + n := Nat.add_comm n 1
  simp only [ruinTime_eq_coe_iff]
  constructor
  · rintro ⟨_, hle, hpos⟩
    have hc1_pos : (0 : ℤ) < surplus 0 ω 1 := hpos 1 zero_lt_one (by omega)
    rw [hsurp01] at hc1_pos
    have hc1_int : (claimSize ω 1 : ℤ) = 0 := by
      linarith [Nat.cast_nonneg (α := ℤ) (claimSize ω 1)]
    have hc1 : claimSize ω 1 = 0 := Nat.cast_eq_zero.mp hc1_int
    have hs1 : surplus 0 ω 1 = 1 := by linarith
    refine ⟨hc1, by omega, ?_, fun r hr0 hrn ↦ ?_⟩
    · have hadd := surplus_add_eq_add_surplus_shiftFrom 0 1 n ω
      rw [← hn1, hs1] at hadd
      have hs1n := hsurp1 (shiftFrom 1 ω) n
      omega
    · have hr := hpos (1 + r) (by omega) (by omega)
      have hadd := surplus_add_eq_add_surplus_shiftFrom 0 1 r ω
      rw [hs1] at hadd
      have hs1r := hsurp1 (shiftFrom 1 ω) r
      omega
  · rintro ⟨hc1, hn_pos, hle', hpos'⟩
    have hc1_int : (claimSize ω 1 : ℤ) = 0 := Nat.cast_eq_zero.mpr hc1
    have hs1 : surplus 0 ω 1 = 1 := by linarith
    refine ⟨by omega, ?_, fun r hr0 hrn ↦ ?_⟩
    · have hadd := surplus_add_eq_add_surplus_shiftFrom 0 1 n ω
      rw [← hn1, hs1] at hadd
      have hs1n := hsurp1 (shiftFrom 1 ω) n
      omega
    · rcases eq_or_ne r 1 with rfl | hr1
      · omega
      · obtain ⟨s, rfl⟩ : ∃ s, r = 1 + s := ⟨r - 1, by omega⟩
        have hadd := surplus_add_eq_add_surplus_shiftFrom 0 1 s ω
        rw [hs1] at hadd
        have hs := hpos' s (by omega) (by omega)
        have hs1s := hsurp1 (shiftFrom 1 ω) s
        omega

/-- **Eq. `(4.11)` / Remark 5 (`x = 1`, matrix form)**: under $\lambda_{ab}(0) > 0$ and
invertibility of $\mathbf{\Lambda}(0)$, for every $n \ge 1$,
$\mathbb{P}_1(\tau^-_0 = n, J_n) = \mathbf{\Lambda}(0)^{-1}\left(
\sum_{x=1}^n \mathbf{V}(n, x)\mathbf{P} - \sum_{x=1}^{n+1} \mathbf{V}(n + 1, x)\right)$. -/
theorem statePathMeasure_ruinTime_one_eq [DecidableEq E] (κ : E → PMF (ℕ × E))
    (h0 : ∀ a b : E, 0 < claimMat κ 0 a b) (hunit : IsUnit (claimMat κ 0))
    {n : ℕ} (hn : 1 ≤ n) (i j : E) :
    (statePathMeasure κ i {ω | ruinTime 1 ω = (n : ℕ∞) ∧ envState ω n = j}).toReal =
      ((claimMat κ 0)⁻¹ *
        ((∑ x ∈ Finset.Icc 1 n, lagrangeMatV κ n x) * transMat κ -
          ∑ x ∈ Finset.Icc 1 (n + 1), lagrangeMatV κ (n + 1) x)) i j := by
  let M : Matrix E E ℝ := fun l j' ↦
    (statePathMeasure κ l {ω | ruinTime 1 ω = (n : ℕ∞) ∧ envState ω n = j'}).toReal
  let R : Matrix E E ℝ :=
    (∑ x ∈ Finset.Icc 1 n, lagrangeMatV κ n x) * transMat κ -
      ∑ x ∈ Finset.Icc 1 (n + 1), lagrangeMatV κ (n + 1) x
  have hmul : claimMat κ 0 * M = R := by
    ext i' j'
    have hstep := statePathMeasure_ruinTime_zero_eq κ h0 (n := n + 1) (by omega) i' j'
    rw [show (n + 1) - 1 = n by omega] at hstep
    change (claimMat κ 0 * M) i' j' = R i' j'
    dsimp only [R]
    rw [← hstep, Matrix.mul_apply,
      toReal_measure_partition_seal (statePathMeasure κ i') (n + 1) Finset.univ
        (g := fun ω ↦ envState ω 1)
        (fun ω₁ ω₂ h ↦ by
          simp only [ruinTime_eq_coe_iff, envState_apply]
          rw [surplus_eq_of_eq_on_prefix 0 h le_rfl, h (n + 1) le_rfl]
          exact and_congr_left fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
            forall₂_congr fun r _ ↦ imp_congr_right fun hr ↦ by
              rw [surplus_eq_of_eq_on_prefix 0 h hr.le])
        (fun ω₁ ω₂ h ↦ by simp only [envState_apply, h 1 (by omega)])
        (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    let A : Set (ℕ → ℕ × E) := {ω | claimSize ω 1 = 0 ∧ envState ω 1 = l}
    let B : Set (ℕ → ℕ × E) := {ω | ruinTime 1 ω = (n : ℕ∞) ∧ envState ω n = j'}
    have hinter : {ω : ℕ → ℕ × E |
        (ruinTime 0 ω = ((n + 1 : ℕ) : ℕ∞) ∧ envState ω (n + 1) = j') ∧ envState ω 1 = l} =
        A ∩ shiftFrom 1 ⁻¹' B := by
      ext ω
      simp only [A, B, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
        ruinTime_zero_eq_succ_iff_claimSize_zero_and_shiftFrom hn, envState_shiftFrom]
      rw [show 1 + n = n + 1 by omega]
      tauto
    have hA : ∀ ω₁ ω₂ : ℕ → ℕ × E, (∀ r ≤ 1, ω₁ r = ω₂ r) → (ω₁ ∈ A ↔ ω₂ ∈ A) :=
      fun ω₁ ω₂ h ↦ by
        simp only [A, Set.mem_ofPred_eq, claimSize_apply, envState_apply]
        rw [h 1 le_rfl]
    have hB : MeasurableSet B :=
      measurableSet_of_depends_on_prefix (k := n) fun ω₁ ω₂ h ↦ by
        simp only [B, Set.mem_ofPred_eq, ruinTime_eq_coe_iff, envState_apply]
        rw [surplus_eq_of_eq_on_prefix 1 h le_rfl, h n le_rfl]
        exact and_congr_left fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
          forall₂_congr fun r _ ↦ imp_congr_right fun hr ↦ by
            rw [surplus_eq_of_eq_on_prefix 1 h hr.le]
    rw [hinter, statePathMeasure_inter_shiftFrom_preimage_toReal κ i' 1 l hA (fun _ h ↦ h.2) hB,
      statePathMeasure_step_one_toReal]
  have hinv : M = (claimMat κ 0)⁻¹ * R := by
    calc M = 1 * M := (Matrix.one_mul M).symm
      _ = ((claimMat κ 0)⁻¹ * claimMat κ 0) * M := by
          rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det (claimMat κ 0)).mp hunit)]
      _ = (claimMat κ 0)⁻¹ * R := by rw [Matrix.mul_assoc, hmul]
  exact congrFun (congrFun hinv i) j

/-- **Eq. `(4.11)` / Remark 5 (`x = 1`, stationary initial distribution)**: under
$\lambda_{ab}(0) > 0$ and invertibility of $\mathbf{\Lambda}(0)$, for every $n \ge 1$,
$\mathbb{P}_{\boldsymbol{\pi}, 1}(\tau^-_0 = n, J_n = j) =
\left(\boldsymbol{\pi} \mathbf{\Lambda}(0)^{-1}\left(
\sum_{x=1}^n \mathbf{V}(n, x)\mathbf{P} - \sum_{x=1}^{n+1} \mathbf{V}(n + 1, x)\right)\right)_j$. -/
theorem pathMeasure_ruinTime_one_eq [DecidableEq E] (κ : E → PMF (ℕ × E))
    (h0 : ∀ a b : E, 0 < claimMat κ 0 a b) (hunit : IsUnit (claimMat κ 0))
    (π : PMF E) {n : ℕ} (hn : 1 ≤ n) (j : E) :
    (pathMeasure κ π {ω | ruinTime 1 ω = (n : ℕ∞) ∧ envState ω n = j}).toReal =
      (pmfVec π ᵥ* ((claimMat κ 0)⁻¹ *
        ((∑ x ∈ Finset.Icc 1 n, lagrangeMatV κ n x) * transMat κ -
          ∑ x ∈ Finset.Icc 1 (n + 1), lagrangeMatV κ (n + 1) x))) j := by
  have hmeas : MeasurableSet {ω : ℕ → ℕ × E | ruinTime 1 ω = (n : ℕ∞) ∧ envState ω n = j} :=
    measurableSet_of_depends_on_prefix (k := n) fun ω₁ ω₂ h ↦ by
      simp only [Set.mem_ofPred_eq, ruinTime_eq_coe_iff, envState_apply]
      rw [h n le_rfl, surplus_eq_of_eq_on_prefix 1 h le_rfl]
      exact and_congr_left fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
        forall₂_congr fun r _ ↦ imp_congr_right fun hr ↦ by
          rw [surplus_eq_of_eq_on_prefix 1 h hr.le]
  rw [pathMeasure_toReal_eq_sum_statePathMeasure κ π hmeas, Matrix.vecMul, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [statePathMeasure_ruinTime_one_eq κ h0 hunit hn i j]

end RuinTimeDistribution

/-! ### 2. Reversed hitting-time decomposition and Seal-type survival formula (Section 5) -/

section SealFormula

variable {E : Type*} [Fintype E] [DecidableEq E] [MeasurableSpace E] [DiscreteMeasurableSpace E]

omit [MeasurableSpace E] [DiscreteMeasurableSpace E] in
private lemma vecMul_diagStat_inv_conj_mul_conj_dotProduct_one {π : PMF E}
    (hπ_pos : ∀ l : E, 0 < pmfVec π l) (A B : Matrix E E ℝ) :
    pmfVec π ᵥ* (((diagStat π)⁻¹ * Aᵀ * diagStat π) * ((diagStat π)⁻¹ * Bᵀ * diagStat π)) ⬝ᵥ 1 =
      pmfVec π ᵥ* (B * A) ⬝ᵥ 1 := by
  have hprod : ((diagStat π)⁻¹ * Aᵀ * diagStat π) * ((diagStat π)⁻¹ * Bᵀ * diagStat π) =
      (diagStat π)⁻¹ * (B * A)ᵀ * diagStat π := by
    rw [Matrix.transpose_mul]
    calc ((diagStat π)⁻¹ * Aᵀ * diagStat π) * ((diagStat π)⁻¹ * Bᵀ * diagStat π)
        = (diagStat π)⁻¹ * Aᵀ * ((diagStat π * (diagStat π)⁻¹) * Bᵀ) * diagStat π := by
          simp only [Matrix.mul_assoc]
      _ = (diagStat π)⁻¹ * (Aᵀ * Bᵀ) * diagStat π := by
          rw [Matrix.mul_nonsing_inv _
            ((Matrix.isUnit_iff_isUnit_det (diagStat π)).mp (isUnit_diagStat hπ_pos)),
            Matrix.one_mul]
          simp only [Matrix.mul_assoc]
  rw [hprod]
  exact vecMul_diagStat_inv_transpose_diagStat_dotProduct_one hπ_pos (B * A)

private lemma revKernel_upperHitTime_eq_and_surplus_eq_toReal (κ : E → PMF (ℕ × E))
    (h0 : ∀ a b : E, 0 < claimMat κ 0 a b) (π : PMF E) (hπ : IsStationary κ π)
    (hπ_pos : ∀ l : E, 0 < pmfVec π l) {x n m k : ℕ} (hkn : k < n) :
    (pathMeasure (revKernel κ π hπ hπ_pos) π
        {ω | upperHitTime 0 (m : ℤ) ω = (k : ℕ∞) ∧
          surplus 0 ω n = (m : ℤ) - (x : ℤ)}).toReal =
      pmfVec π ᵥ* (claimMatConv κ (n - k) (n + x - k) * lagrangeMatV κ k m) ⬝ᵥ 1 := by
  let κ' := revKernel κ π hπ hπ_pos
  rw [toReal_measure_partition_seal (pathMeasure κ' π) n Finset.univ
      (g := fun ω ↦ envState ω k)
      (fun ω₁ ω₂ h ↦ by
        simp only [upperHitTime_eq_coe_iff]
        rw [surplus_eq_of_eq_on_prefix 0 h (by omega), surplus_eq_of_eq_on_prefix 0 h le_rfl]
        exact and_congr_left fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun r hr ↦ by
          rw [surplus_eq_of_eq_on_prefix 0 h (by omega)])
      (fun ω₁ ω₂ h ↦ by simp only [envState_apply, h k (by omega)])
      (fun _ _ ↦ Finset.mem_univ _),
    ← vecMul_diagStat_inv_conj_mul_conj_dotProduct_one hπ_pos,
    ← upperHitProb_revKernel_eq_conj_lagrangeMatV κ h0 π hπ hπ_pos k m,
    ← claimMatConv_revKernel κ π hπ hπ_pos (n - k) (n + x - k)]
  simp only [dotProduct, Matrix.vecMul, Pi.one_apply, mul_one, Matrix.mul_apply]
  conv_rhs => enter [2, j, 2, x_1]; rw [Finset.mul_sum]
  conv_rhs => enter [2, j]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  conv_rhs => enter [2, i]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let A : Set (ℕ → ℕ × E) := {ω | upperHitTime 0 (m : ℤ) ω = (k : ℕ∞) ∧ envState ω k = j}
  let B : Set (ℕ → ℕ × E) := {ω | aggClaim ω (n - k) = n + x - k}
  have hinter : {ω : ℕ → ℕ × E |
      (upperHitTime 0 (m : ℤ) ω = (k : ℕ∞) ∧ surplus 0 ω n = (m : ℤ) - (x : ℤ)) ∧
        envState ω k = j} = A ∩ shiftFrom k ⁻¹' B := by
    ext ω
    simp only [A, B, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
    refine ⟨fun ⟨⟨hhit, hxn⟩, hj⟩ ↦ ⟨⟨hhit, hj⟩, ?_⟩, fun ⟨⟨hhit, hj⟩, hagg⟩ ↦ ⟨⟨hhit, ?_⟩, hj⟩⟩
    · have hxk := surplus_eq_of_upperHitTime_eq_coe (Nat.cast_nonneg m) hhit
      have hadd := surplus_add_eq_add_surplus_shiftFrom 0 k (n - k) ω
      rw [show k + (n - k) = n by omega, hxk, hxn] at hadd
      simp only [surplus_def, zero_add] at hadd; omega
    · have hxk := surplus_eq_of_upperHitTime_eq_coe (Nat.cast_nonneg m) hhit
      have hadd := surplus_add_eq_add_surplus_shiftFrom 0 k (n - k) ω
      rw [show k + (n - k) = n by omega, hxk] at hadd
      simp only [surplus_def, zero_add] at hadd
      rw [hagg] at hadd
      have hsub : ((n - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) := Nat.cast_sub hkn.le
      have hsub2 : ((n + x - k : ℕ) : ℤ) = (n : ℤ) + (x : ℤ) - (k : ℤ) := Nat.cast_sub (by omega)
      rw [hsub, hsub2] at hadd
      simp only [surplus_def, zero_add]
      linarith
  have hA : ∀ ω₁ ω₂ : ℕ → ℕ × E, (∀ r ≤ k, ω₁ r = ω₂ r) → (ω₁ ∈ A ↔ ω₂ ∈ A) :=
    fun ω₁ ω₂ h ↦ by
      simp only [A, Set.mem_ofPred_eq, upperHitTime_eq_coe_iff, envState_apply]
      rw [surplus_eq_of_eq_on_prefix 0 h le_rfl, h k le_rfl]
      exact and_congr_left fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun r hr ↦ by
        rw [surplus_eq_of_eq_on_prefix 0 h hr.le]
  have hB : MeasurableSet B := measurable_aggClaim (n - k) (measurableSet_singleton _)
  have hA_meas : MeasurableSet A := measurableSet_of_depends_on_prefix (k := k) hA
  rw [hinter, pathMeasure_inter_shiftFrom_preimage_toReal κ' π k j hA (fun _ h ↦ h.2) hB,
    pathMeasure_toReal_eq_sum_statePathMeasure κ' π hA_meas,
    statePathMeasure_aggClaim_toReal κ' j (n - k) (n + x - k), Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hhit_ij : (statePathMeasure κ' i A).toReal = upperHitProb κ' k m i j := by
    rw [upperHitProb_apply]
  rw [hhit_ij]; ring

/-- **Eq. `(5.3)` (`\eqref{eq:genx1}`)**: reversed-process restricted hitting decomposition for
$1 \le m \le x + n$:
$\widetilde{\mathbb{P}}_{\boldsymbol{\pi}}(\widetilde{\tau}^+_m \ge n, \widetilde{X}_n = m - x) =
\boldsymbol{\pi}\mathbf{\Lambda}^{*n}(n + x - m)\vec{\mathbf{e}} -
\boldsymbol{\pi}\sum_{k=m}^{n-1}
\mathbf{\Lambda}^{*(n-k)}(n + x - k)\mathbf{V}(k, m)\vec{\mathbf{e}}$. -/
theorem revKernel_upperHitTime_ge_and_surplus_eq (κ : E → PMF (ℕ × E))
    (h0 : ∀ a b : E, 0 < claimMat κ 0 a b) (π : PMF E) (hπ : IsStationary κ π)
    (hπ_pos : ∀ l : E, 0 < pmfVec π l) {x n m : ℕ} (_hm : 1 ≤ m) (hmx : m ≤ x + n) :
    (pathMeasure (revKernel κ π hπ hπ_pos) π
        {ω | (n : ℕ∞) ≤ upperHitTime 0 (m : ℤ) ω ∧
          surplus 0 ω n = (m : ℤ) - (x : ℤ)}).toReal =
      (pmfVec π ᵥ* claimMatConv κ n (n + x - m) ⬝ᵥ 1) -
        ∑ k ∈ Finset.Ico m n,
          (pmfVec π ᵥ* (claimMatConv κ (n - k) (n + x - k) * lagrangeMatV κ k m) ⬝ᵥ 1) := by
  let κ' := revKernel κ π hπ hπ_pos
  let E_all : Set (ℕ → ℕ × E) := {ω | surplus 0 ω n = (m : ℤ) - (x : ℤ)}
  let E_ge : Set (ℕ → ℕ × E) :=
    {ω | (n : ℕ∞) ≤ upperHitTime 0 (m : ℤ) ω ∧ surplus 0 ω n = (m : ℤ) - (x : ℤ)}
  let E_lt : ℕ → Set (ℕ → ℕ × E) := fun k ↦
    {ω | upperHitTime 0 (m : ℤ) ω = (k : ℕ∞) ∧ surplus 0 ω n = (m : ℤ) - (x : ℤ)}
  have hpart : E_all = E_ge ∪ ⋃ k ∈ Finset.Ico m n, E_lt k := by
    ext ω; simp only [E_all, E_ge, E_lt, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion,
      Finset.mem_Ico]
    constructor
    · intro hxn
      rcases le_or_gt (n : ℕ∞) (upperHitTime 0 (m : ℤ) ω) with hge | hlt
      · exact Or.inl ⟨hge, hxn⟩
      · obtain ⟨k, hk_eq⟩ : ∃ k : ℕ, upperHitTime 0 (m : ℤ) ω = (k : ℕ∞) :=
          Option.ne_none_iff_exists'.mp (ne_top_of_lt hlt)
        have hkn : k < n := by rw [hk_eq] at hlt; exact Nat.cast_lt.mp hlt
        have hxk := surplus_eq_of_upperHitTime_eq_coe (Nat.cast_nonneg m) hk_eq
        have hle_k := surplus_le_add 0 ω k
        exact Or.inr ⟨k, ⟨by omega, hkn⟩, hk_eq, hxn⟩
    · rintro (⟨_, hxn⟩ | ⟨_, _, _, hxn⟩) <;> exact hxn
  have hdisj_lt : ((Finset.Ico m n : Finset ℕ) : Set ℕ).PairwiseDisjoint E_lt :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
      hne (Nat.cast_inj.mp (h1.1.symm.trans h2.1))
  have hdisj_ge : Disjoint E_ge (⋃ k ∈ Finset.Ico m n, E_lt k) :=
    Set.disjoint_left.mpr fun ω hge hlt ↦ by
      simp only [E_ge, E_lt, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_Ico] at hge hlt
      obtain ⟨k, ⟨_, hkn⟩, hk_eq, _⟩ := hlt
      have hge' := hge.1; rw [hk_eq] at hge'
      exact not_lt_of_ge (Nat.cast_le.mp hge') hkn
  have hmeas_lt : ∀ k ∈ Finset.Ico m n, MeasurableSet (E_lt k) := fun k hk ↦
    measurableSet_of_depends_on_prefix (k := n) fun ω₁ ω₂ h ↦ by
      have hkn : k < n := (Finset.mem_Ico.mp hk).2
      simp only [E_lt, Set.mem_ofPred_eq, upperHitTime_eq_coe_iff]
      rw [surplus_eq_of_eq_on_prefix 0 h (by omega), surplus_eq_of_eq_on_prefix 0 h le_rfl]
      exact and_congr_left fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun r hr ↦ by
        rw [surplus_eq_of_eq_on_prefix 0 h (by omega)]
  have hall_eq : (pathMeasure κ' π E_all).toReal =
      pmfVec π ᵥ* claimMatConv κ n (n + x - m) ⬝ᵥ 1 := by
    have hset : E_all = {ω | aggClaim ω n = n + x - m} := by
      ext ω; simp only [E_all, Set.mem_ofPred_eq, surplus_def, zero_add]; omega
    rw [hset, pathMeasure_aggClaim_eq_vecMul_claimMatConv κ' π n (n + x - m),
      claimMatConv_revKernel, vecMul_diagStat_inv_transpose_diagStat_dotProduct_one hπ_pos]
  rw [hpart, measure_union hdisj_ge (Finset.measurableSet_biUnion _ hmeas_lt),
    measure_biUnion_finset hdisj_lt hmeas_lt,
    ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _),
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _] at hall_eq
  have hsum_eq : ∑ k ∈ Finset.Ico m n, (pathMeasure κ' π (E_lt k)).toReal =
      ∑ k ∈ Finset.Ico m n,
        (pmfVec π ᵥ* (claimMatConv κ (n - k) (n + x - k) * lagrangeMatV κ k m) ⬝ᵥ 1) :=
    Finset.sum_congr rfl fun k hk ↦
      revKernel_upperHitTime_eq_and_surplus_eq_toReal κ h0 π hπ hπ_pos (Finset.mem_Ico.mp hk).2
  linarith

omit [MeasurableSpace E] [DiscreteMeasurableSpace E] in
private lemma seal_double_sum_reindex (κ : E → PMF (ℕ × E)) (x n : ℕ) :
    (∑ m ∈ Finset.Icc 1 (x + n), ∑ k ∈ Finset.Ico m n,
        claimMatConv κ (n - k) (n + x - k) * lagrangeMatV κ k m) =
      ∑ j ∈ Finset.Icc (x + 1) (x + n - 1), ∑ ν ∈ Finset.Icc j (x + n - 1),
        claimMatConv κ (j - x) j * lagrangeMatV κ (n + x - j) (n + x - ν) := by
  let S₁ := (Finset.Icc 1 (x + n) ×ˢ Finset.range n).filter (fun p : ℕ × ℕ ↦ p.1 ≤ p.2)
  let S₂ := (Finset.Icc (x + 1) (x + n - 1) ×ˢ Finset.Icc (x + 1) (x + n - 1)).filter
    (fun q : ℕ × ℕ ↦ q.1 ≤ q.2)
  have h1 : (∑ m ∈ Finset.Icc 1 (x + n), ∑ k ∈ Finset.Ico m n,
      claimMatConv κ (n - k) (n + x - k) * lagrangeMatV κ k m) =
      ∑ p ∈ S₁, claimMatConv κ (n - p.2) (n + x - p.2) * lagrangeMatV κ p.2 p.1 := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_filter]; congr 1; ext k
    simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
  have h2 : (∑ j ∈ Finset.Icc (x + 1) (x + n - 1), ∑ ν ∈ Finset.Icc j (x + n - 1),
      claimMatConv κ (j - x) j * lagrangeMatV κ (n + x - j) (n + x - ν)) =
      ∑ q ∈ S₂, claimMatConv κ (q.1 - x) q.1 * lagrangeMatV κ (n + x - q.1) (n + x - q.2) := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_mem := Finset.mem_Icc.mp hj
    rw [← Finset.sum_filter]; congr 1; ext ν
    simp only [Finset.mem_Icc, Finset.mem_filter]; omega
  rw [h1, h2]
  refine Finset.sum_bij (fun p _ ↦ (n + x - p.2, n + x - p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
      at hp ⊢
    omega
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [S₁, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
      at hp₁ hp₂
    have hfst := congrArg Prod.fst heq
    have hsnd := congrArg Prod.snd heq
    ext <;> omega
  · intro q hq
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
      at hq ⊢
    refine ⟨(n + x - q.2, n + x - q.1), ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, ?_⟩
    ext <;> omega
  · intro p hp
    simp only [S₁, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp
    rw [show n + x - (n + x - p.2) = p.2 by omega, show n + x - (n + x - p.1) = p.1 by omega,
      show n + x - p.2 - x = n - p.2 by omega]

/-- **Theorem 4 (`\label{thm:seal}`, Eq. `\eqref{mainidentballot}`, Seal-Type Formula)**:
under $\lambda_{ab}(0) > 0$ for all $a, b \in E$ and stationary initial distribution
$\boldsymbol{\pi}$, for every initial surplus $x \in \mathbb{N}$ and horizon $n \ge 1$,
$$\mathbb{P}_{\boldsymbol{\pi}, x}(\tau^-_0 \ge n + 1) =
\boldsymbol{\pi}\left(\sum_{i=0}^{x+n-1} \mathbf{\Lambda}^{*n}(i) -
\sum_{j=x+1}^{x+n-1} \sum_{\nu=j}^{x+n-1}
\mathbf{\Lambda}^{*(j-x)}(j)\mathbf{V}(n + x - j, n + x - \nu)\right)\vec{\mathbf{e}}.$$ -/
theorem seal_survival_prob (κ : E → PMF (ℕ × E))
    (h0 : ∀ a b : E, 0 < claimMat κ 0 a b) (π : PMF E) (hπ : IsStationary κ π)
    (hπ_pos : ∀ l : E, 0 < pmfVec π l) (x : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (pathMeasure κ π {ω | ((n + 1 : ℕ) : ℕ∞) ≤ ruinTime (x : ℤ) ω}).toReal =
      pmfVec π ᵥ*
        ((∑ i ∈ Finset.range (x + n), claimMatConv κ n i) -
          ∑ j ∈ Finset.Icc (x + 1) (x + n - 1), ∑ ν ∈ Finset.Icc j (x + n - 1),
            claimMatConv κ (j - x) j * lagrangeMatV κ (n + x - j) (n + x - ν)) ⬝ᵥ 1 := by
  have hpart : (pathMeasure κ π {ω | ((n + 1 : ℕ) : ℕ∞) ≤ ruinTime (x : ℤ) ω}).toReal =
      ∑ m ∈ Finset.Icc 1 (x + n),
        (pathMeasure κ π
          {ω | (∀ k, 0 < k → k < n → 0 < surplus (x : ℤ) ω k) ∧
            surplus (x : ℤ) ω n = (m : ℤ)}).toReal := by
    rw [toReal_measure_partition_seal (pathMeasure κ π) n (Finset.Icc (1 : ℤ) ((x + n : ℕ) : ℤ))
        (g := fun ω ↦ surplus (x : ℤ) ω n)
        (fun ω₁ ω₂ h ↦ by
          simp only [ruinTime_ge_succ_iff]
          exact forall₂_congr fun r _ ↦ imp_congr_right fun hr ↦ by
            rw [surplus_eq_of_eq_on_prefix (x : ℤ) h hr])
        (fun ω₁ ω₂ h ↦ surplus_eq_of_eq_on_prefix (x : ℤ) h le_rfl)
        (fun ω hsurv ↦ Finset.mem_Icc.mpr ⟨by
          have := (ruinTime_ge_succ_iff.mp hsurv) n hn le_rfl; omega, by
          simpa using surplus_le_add (x : ℤ) ω n⟩)]
    refine Finset.sum_bij (fun (z : ℤ) _ ↦ z.toNat) ?_ ?_ ?_ ?_
    · intro z hz; simp only [Finset.mem_Icc] at hz ⊢; omega
    · intro z₁ hz₁ z₂ hz₂ heq; simp only [Finset.mem_Icc] at hz₁ hz₂; omega
    · intro m hm; simp only [Finset.mem_Icc] at hm ⊢
      exact ⟨(m : ℤ), ⟨by omega, by omega⟩, by omega⟩
    · intro z hz
      have hz_mem := Finset.mem_Icc.mp hz
      have hz_eq : ((z.toNat : ℕ) : ℤ) = z := by omega
      congr 2; ext ω
      simp only [Set.mem_ofPred_eq, ruinTime_ge_succ_iff, hz_eq]
      refine ⟨fun ⟨hpos, hxn⟩ ↦ ⟨fun k hk0 hkn ↦ hpos k hk0 hkn.le, hxn⟩,
        fun ⟨hpos, hxn⟩ ↦ ⟨fun k hk0 hkle ↦ ?_, hxn⟩⟩
      rcases hkle.eq_or_lt with rfl | hklt
      · omega
      · exact hpos k hk0 hklt
  rw [hpart]
  have hrev_sum : (∑ m ∈ Finset.Icc 1 (x + n),
      (pathMeasure κ π
        {ω | (∀ k, 0 < k → k < n → 0 < surplus (x : ℤ) ω k) ∧
          surplus (x : ℤ) ω n = (m : ℤ)}).toReal) =
      ∑ m ∈ Finset.Icc 1 (x + n),
        ((pmfVec π ᵥ* claimMatConv κ n (n + x - m) ⬝ᵥ 1) -
          ∑ k ∈ Finset.Ico m n,
            (pmfVec π ᵥ* (claimMatConv κ (n - k) (n + x - k) * lagrangeMatV κ k m) ⬝ᵥ 1)) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmx : m ≤ x + n := (Finset.mem_Icc.mp hm).2
    rw [pathMeasure_survival_surplus_eq_revKernel_upperHitTime κ π hπ hπ_pos x n hm1,
      revKernel_upperHitTime_ge_and_surplus_eq κ h0 π hπ hπ_pos hm1 hmx]
  rw [hrev_sum, Finset.sum_sub_distrib]
  have hfirst : (∑ m ∈ Finset.Icc 1 (x + n), pmfVec π ᵥ* claimMatConv κ n (n + x - m) ⬝ᵥ 1) =
      ∑ i ∈ Finset.range (x + n), pmfVec π ᵥ* claimMatConv κ n i ⬝ᵥ 1 := by
    refine Finset.sum_bij (fun m _ ↦ n + x - m) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_Icc] at hm; exact Finset.mem_range.mpr (by omega)
    · intro m₁ hm₁ m₂ hm₂ heq; simp only [Finset.mem_Icc] at hm₁ hm₂; omega
    · intro i hi; rw [Finset.mem_range] at hi
      exact ⟨n + x - i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl
  rw [hfirst, ← sum_dotProduct, ← Matrix.vecMul_sum]
  have hsecond : (∑ m ∈ Finset.Icc 1 (x + n), ∑ k ∈ Finset.Ico m n,
      pmfVec π ᵥ* (claimMatConv κ (n - k) (n + x - k) * lagrangeMatV κ k m) ⬝ᵥ 1) =
      pmfVec π ᵥ* (∑ j ∈ Finset.Icc (x + 1) (x + n - 1), ∑ ν ∈ Finset.Icc j (x + n - 1),
        claimMatConv κ (j - x) j * lagrangeMatV κ (n + x - j) (n + x - ν)) ⬝ᵥ 1 := by
    simp_rw [← sum_dotProduct, ← Matrix.vecMul_sum]
    rw [seal_double_sum_reindex]
  rw [hsecond, Matrix.vecMul_sub, sub_dotProduct]

/-- **Remark 6 (Renewal / Volterra identity at `x = 0`)**: under $\lambda_{ab}(0) > 0$ for all
$a, b \in E$, for every $1 \le m \le n$,
$\boldsymbol{\pi}\left(\mathbf{\Lambda}^{*n}(n - m) -
\sum_{k=m}^n \mathbf{\Lambda}^{*(n-k)}(n - k)\mathbf{V}(k, m)\right)\vec{\mathbf{e}} = 0$. -/
theorem seal_volterra_identity (κ : E → PMF (ℕ × E))
    (h0 : ∀ a b : E, 0 < claimMat κ 0 a b) (π : PMF E) (hπ : IsStationary κ π)
    (hπ_pos : ∀ l : E, 0 < pmfVec π l) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    pmfVec π ᵥ*
      (claimMatConv κ n (n - m) -
        ∑ k ∈ Finset.Icc m n, claimMatConv κ (n - k) (n - k) * lagrangeMatV κ k m) ⬝ᵥ 1 = 0 := by
  let κ' := revKernel κ π hπ hπ_pos
  have hgen := revKernel_upperHitTime_ge_and_surplus_eq κ h0 π hπ hπ_pos (x := 0) (n := n) hm
    (by omega)
  simp only [Nat.add_zero, Nat.cast_zero, sub_zero] at hgen
  have hlhs : (pathMeasure κ' π
      {ω | (n : ℕ∞) ≤ upperHitTime 0 (m : ℤ) ω ∧ surplus 0 ω n = (m : ℤ)}).toReal =
      pmfVec π ᵥ* lagrangeMatV κ n m ⬝ᵥ 1 := by
    have hset : {ω : ℕ → ℕ × E | (n : ℕ∞) ≤ upperHitTime 0 (m : ℤ) ω ∧ surplus 0 ω n = (m : ℤ)} =
        {ω | upperHitTime 0 (m : ℤ) ω = (n : ℕ∞)} := by
      ext ω; simp only [Set.mem_ofPred_eq]
      exact le_upperHitTime_and_surplus_eq_iff_upperHitTime_eq (Nat.cast_nonneg m) n ω
    have hmeas : MeasurableSet {ω : ℕ → ℕ × E | upperHitTime 0 (m : ℤ) ω = (n : ℕ∞)} :=
      measurableSet_upperHitTime_eq_coe 0 (m : ℤ) n
    rw [hset, pathMeasure_toReal_eq_sum_statePathMeasure κ' π hmeas]
    have hvec : (∑ i : E, pmfVec π i *
        (statePathMeasure κ' i {ω | upperHitTime 0 (m : ℤ) ω = (n : ℕ∞)}).toReal) =
        pmfVec π ᵥ* upperHitProb κ' n m ⬝ᵥ 1 := by
      have hpart_i : ∀ i : E,
          (statePathMeasure κ' i {ω | upperHitTime 0 (m : ℤ) ω = (n : ℕ∞)}).toReal =
            ∑ x : E, upperHitProb κ' n m i x := fun i ↦ by
        rw [toReal_measure_partition_seal (statePathMeasure κ' i) n Finset.univ
          (g := fun ω ↦ envState ω n)
          (fun ω₁ ω₂ h ↦ by
            simp only [upperHitTime_eq_coe_iff]
            rw [surplus_eq_of_eq_on_prefix 0 h le_rfl]
            exact and_congr_right fun _ ↦ forall₂_congr fun r hr ↦ by
              rw [surplus_eq_of_eq_on_prefix 0 h hr.le])
          (fun ω₁ ω₂ h ↦ by simp only [envState_apply, h n le_rfl])
          (fun _ _ ↦ Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [upperHitProb_apply]
      simp_rw [hpart_i, Finset.mul_sum]
      simp only [dotProduct, Matrix.vecMul, Pi.one_apply, mul_one]
      rw [Finset.sum_comm]
    rw [hvec, upperHitProb_revKernel_eq_conj_lagrangeMatV κ h0 π hπ hπ_pos n m,
      vecMul_diagStat_inv_transpose_diagStat_dotProduct_one hπ_pos]
  rw [hlhs] at hgen
  have hsplit : ∑ k ∈ Finset.Icc m n,
      (pmfVec π ᵥ* (claimMatConv κ (n - k) (n - k) * lagrangeMatV κ k m) ⬝ᵥ 1) =
      (∑ k ∈ Finset.Ico m n,
        (pmfVec π ᵥ* (claimMatConv κ (n - k) (n - k) * lagrangeMatV κ k m) ⬝ᵥ 1)) +
        (pmfVec π ᵥ* lagrangeMatV κ n m ⬝ᵥ 1) := by
    rw [← Finset.Ico_succ_right_eq_Icc, show Order.succ n = n + 1 from rfl,
      Finset.sum_Ico_succ_top hmn, Nat.sub_self, claimMatConv_zero, ite_eq_left rfl, Matrix.one_mul]
  rw [Matrix.vecMul_sub, sub_dotProduct, Matrix.vecMul_sum, sum_dotProduct, hsplit]
  linarith

/-- **Remark 6 (Scalar `N = 1` Seal-Type Formula, Lefèvre–Loisel 2008 Proposition 2.4)**:
on a single-state type `[Unique ι]`, Theorem 4 reduces unconditionally to
$\mathbb{P}_x(\tau^-_0 \ge n + 1) = \sum_{i=0}^{x+n-1} \lambda^{*n}(i) -
\sum_{j=x+1}^{x+n-1} \sum_{\nu=j}^{x+n-1} \frac{n + x - \nu}{n + x - j}
\lambda^{*(j-x)}(j) \lambda^{*(n+x-j)}(\nu - j)$. -/
theorem seal_survival_prob_of_unique {ι : Type*} [Unique ι] [DecidableEq ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (κ : ι → PMF (ℕ × ι)) (h0 : ∀ a b : ι, 0 < claimMat κ 0 a b)
    (π : PMF ι) (x : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (pathMeasure κ π {ω | ((n + 1 : ℕ) : ℕ∞) ≤ ruinTime (x : ℤ) ω}).toReal =
      (∑ i ∈ Finset.range (x + n), claimMatConv κ n i default default) -
        ∑ j ∈ Finset.Icc (x + 1) (x + n - 1), ∑ ν ∈ Finset.Icc j (x + n - 1),
          (((n + x - ν : ℕ) : ℝ) / ((n + x - j : ℕ) : ℝ)) *
            claimMatConv κ (j - x) j default default *
            claimMatConv κ (n + x - j) (ν - j) default default := by
  have hpi1 : pmfVec π default = 1 := by
    simpa [Finset.univ_unique] using sum_pmfVec π
  have hstat : IsStationary κ π := by
    ext j; rw [Subsingleton.elim j default, Matrix.vecMul, dotProduct, Finset.univ_unique,
      Finset.sum_singleton, hpi1, one_mul]
    simpa [Matrix.mulVec, dotProduct, Finset.univ_unique] using
      congrFun (transMat_mulVec_one κ) default
  have hpi_pos : ∀ l : ι, 0 < pmfVec π l := fun l ↦ by
    rw [Subsingleton.elim l default, hpi1]; exact zero_lt_one
  rw [seal_survival_prob κ h0 π hstat hpi_pos x hn]
  simp only [dotProduct, Matrix.vecMul, Finset.univ_unique, Finset.sum_singleton,
    Pi.one_apply, mul_one, hpi1, one_mul, Matrix.sub_apply, Matrix.sum_apply, Matrix.mul_apply]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun ν hν ↦ ?_
  have hj_lt : j ≤ x + n - 1 := (Finset.mem_Icc.mp hj).2
  have hν_ge : j ≤ ν := (Finset.mem_Icc.mp hν).1
  have hν_le : ν ≤ x + n - 1 := (Finset.mem_Icc.mp hν).2
  rw [lagrangeMatV_eq_smul_claimMatConv_of_unique κ h0 (by omega) (by omega),
    Matrix.smul_apply, smul_eq_mul, show (n + x - j) - (n + x - ν) = ν - j by omega]
  ring

/-- **Remark 6 (Scalar `N = 1` Volterra identity, Lefèvre–Loisel 2008 Eq. `(2.16)`)**:
on `[Unique ι]`, for $1 \le m \le n$,
$\lambda^{*n}(n - m) - \sum_{k=m}^n \frac{m}{k} \lambda^{*(n-k)}(n - k)\lambda^{*k}(k - m) = 0$. -/
theorem seal_volterra_identity_of_unique {ι : Type*} [Unique ι] [DecidableEq ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (κ : ι → PMF (ℕ × ι)) (h0 : ∀ a b : ι, 0 < claimMat κ 0 a b)
    {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    claimMatConv κ n (n - m) default default -
      ∑ k ∈ Finset.Icc m n,
        (((m : ℕ) : ℝ) / ((k : ℕ) : ℝ)) *
          claimMatConv κ (n - k) (n - k) default default *
          claimMatConv κ k (k - m) default default = 0 := by
  let π : PMF ι := PMF.pure default
  have hpi1 : pmfVec π default = 1 := by
    simpa [Finset.univ_unique] using sum_pmfVec π
  have hstat : IsStationary κ π := by
    ext j; rw [Subsingleton.elim j default, Matrix.vecMul, dotProduct, Finset.univ_unique,
      Finset.sum_singleton, hpi1, one_mul]
    simpa [Matrix.mulVec, dotProduct, Finset.univ_unique] using
      congrFun (transMat_mulVec_one κ) default
  have hpi_pos : ∀ l : ι, 0 < pmfVec π l := fun l ↦ by
    rw [Subsingleton.elim l default, hpi1]; exact zero_lt_one
  have hid := seal_volterra_identity κ h0 π hstat hpi_pos hm hmn
  simp only [dotProduct, Matrix.vecMul, Finset.univ_unique, Finset.sum_singleton,
    Pi.one_apply, mul_one, hpi1, one_mul, Matrix.sub_apply, Matrix.sum_apply, Matrix.mul_apply]
    at hid
  rw [← hid]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hmk : m ≤ k := (Finset.mem_Icc.mp hk).1
  rw [lagrangeMatV_eq_smul_claimMatConv_of_unique κ h0 (by omega) hmk,
    Matrix.smul_apply, smul_eq_mul]
  ring

/-! ### 3. Joint non-vacuity witness on `Fin 2` (`twoStateClaimLaw`) -/

/-- Joint non-vacuity witness on `Fin 2`: `twoStateClaimLaw` simultaneously satisfies all
standing assumptions of Theorem 3, Eq. `(4.11)`, and Theorem 4 (Seal's formula), with explicit
stationary evaluation $\mathbb{P}_{\boldsymbol{\pi}, 0}(\tau^-_0 \ge 2) = 3 / 4$ and
$\mathbb{P}_{\boldsymbol{\pi}}(\tau^-_0 = 1) = 1 / 4$. -/
theorem twoStateClaimLaw_seal_witness :
    ∃ π : PMF (Fin 2), IsStationary twoStateClaimLaw π ∧
      (∀ i : Fin 2, 0 < pmfVec π i) ∧
      (∀ a b : Fin 2, 0 < claimMat twoStateClaimLaw 0 a b) ∧
        IsUnit (claimMat twoStateClaimLaw 0) ∧
        (∀ x : ℕ, ∀ n : ℕ, 1 ≤ n →
          (pathMeasure twoStateClaimLaw π
            {ω | ((n + 1 : ℕ) : ℕ∞) ≤ ruinTime (x : ℤ) ω}).toReal =
            pmfVec π ᵥ*
              ((∑ i ∈ Finset.range (x + n), claimMatConv twoStateClaimLaw n i) -
                ∑ j ∈ Finset.Icc (x + 1) (x + n - 1), ∑ ν ∈ Finset.Icc j (x + n - 1),
                  claimMatConv twoStateClaimLaw (j - x) j *
                    lagrangeMatV twoStateClaimLaw (n + x - j) (n + x - ν)) ⬝ᵥ 1) ∧
        (pathMeasure twoStateClaimLaw π {ω | ((1 + 1 : ℕ) : ℕ∞) ≤ ruinTime 0 ω}).toReal = 3 / 4 ∧
        (pathMeasure twoStateClaimLaw π {ω | ruinTime 0 ω = 1}).toReal = 1 / 4 := by
  obtain ⟨h0, hunit, _, _, _⟩ := twoStateClaimLaw_properties
  let π : PMF (Fin 2) := stationaryPMF twoStateClaimLaw h0
  have hπ : IsStationary twoStateClaimLaw π := isStationary_stationaryPMF twoStateClaimLaw h0
  have hπ_pos : ∀ i : Fin 2, 0 < pmfVec π i := pmfVec_pos_of_isStationary h0 hπ
  have hpi_c0_one : pmfVec π ᵥ* claimMat twoStateClaimLaw 0 ⬝ᵥ 1 = 3 / 4 := by
    have hrow : ∀ i : Fin 2, (claimMat twoStateClaimLaw 0 *ᵥ 1) i = 3 / 4 := fun i ↦ by
      simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Fin.sum_univ_two]
      have h00 : claimMat twoStateClaimLaw 0 0 0 = 1 / 2 := by
        have hw : twoStateWeights 0 (0, 0) = ENNReal.ofReal (1 / 2) := rfl
        change (twoStateWeights 0 (0, 0)).toReal = 1 / 2
        rw [hw, ENNReal.toReal_ofReal (by norm_num)]
      have h01 : claimMat twoStateClaimLaw 0 0 1 = 1 / 4 := by
        have hw : twoStateWeights 0 (0, 1) = ENNReal.ofReal (1 / 4) := rfl
        change (twoStateWeights 0 (0, 1)).toReal = 1 / 4
        rw [hw, ENNReal.toReal_ofReal (by norm_num)]
      have h10 : claimMat twoStateClaimLaw 0 1 0 = 1 / 4 := by
        have hw : twoStateWeights 1 (0, 0) = ENNReal.ofReal (1 / 4) := rfl
        change (twoStateWeights 1 (0, 0)).toReal = 1 / 4
        rw [hw, ENNReal.toReal_ofReal (by norm_num)]
      have h11 : claimMat twoStateClaimLaw 0 1 1 = 1 / 2 := by
        have hw : twoStateWeights 1 (0, 1) = ENNReal.ofReal (1 / 2) := rfl
        change (twoStateWeights 1 (0, 1)).toReal = 1 / 2
        rw [hw, ENNReal.toReal_ofReal (by norm_num)]
      fin_cases i
      · change claimMat twoStateClaimLaw 0 0 0 + claimMat twoStateClaimLaw 0 0 1 = 3 / 4
        rw [h00, h01]; norm_num
      · change claimMat twoStateClaimLaw 0 1 0 + claimMat twoStateClaimLaw 0 1 1 = 3 / 4
        rw [h10, h11]; norm_num
    rw [← Matrix.dotProduct_mulVec, dotProduct]
    simp_rw [hrow]
    rw [← Finset.sum_mul, sum_pmfVec π, one_mul]
  have hsurv1 : (pathMeasure twoStateClaimLaw π
      {ω | ((1 + 1 : ℕ) : ℕ∞) ≤ ruinTime 0 ω}).toReal = 3 / 4 := by
    have hs := seal_survival_prob twoStateClaimLaw h0 π hπ hπ_pos 0 (n := 1) le_rfl
    have hemp : (∑ j ∈ Finset.Icc (0 + 1) (0 + 1 - 1), ∑ ν ∈ Finset.Icc j (0 + 1 - 1),
        claimMatConv twoStateClaimLaw (j - 0) j *
          lagrangeMatV twoStateClaimLaw (1 + 0 - j) (1 + 0 - ν)) = 0 := by
      simp
    simp only [Nat.cast_zero, zero_add, Finset.range_one, Finset.sum_singleton, claimMatConv_one]
      at hs
    rw [hs, hemp, sub_zero, hpi_c0_one]
  have hruin1 : (pathMeasure twoStateClaimLaw π {ω | ruinTime 0 ω = 1}).toReal = 1 / 4 := by
    rw [ruinTime_zero_eq_one_prob_eq_sub, hpi_c0_one]; norm_num
  exact ⟨π, hπ, hπ_pos, h0, hunit,
    fun x _ hn ↦ seal_survival_prob twoStateClaimLaw h0 π hπ hπ_pos x hn, hsurv1, hruin1⟩

end SealFormula

end Papers.arxiv_2507_16448
