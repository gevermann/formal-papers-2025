module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amaury Lambert, Emmanuel Schertzer, Yannic
   Wenzel, "Geometry and stability of species complexes: larger species speciate less often",
   arXiv:2503.22784 (v3), https://arxiv.org/abs/2503.22784. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.22784/README.md.
-/

public import Papers.arxiv_2503_22784.Partitions
public import Papers.arxiv_2503_22784.EquilibriaStability
public import Papers.arxiv_2503_22784.UniformizedJumpLaw
public import PaperLib.Probability.MarkovProcess.RateEvolution
public import PaperLib.Probability.MarkovProcess.MatrixUniformization

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Normed
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Dynamical Duality, Coalescing Lineages, Forward Master ODE, and Erratum 3

This module formalizes the nonlinear multi-locus Moran forward Kolmogorov equation, the backward
time-inhomogeneous coalescing ancestral lineage process, the dynamical duality representation
(Proposition `\ref{prop:DynDual}`), the forward derivation of the master proximity ODE (Corollary
`\ref{cor:ODE}`), and Erratum 3 counterexamples:

1. **Nonlinear Moran forward Kolmogorov equation**: `moranPartitionFlow`, `moranProximityFlow`,
   `dynamicalMigrationMatrix`, and `moranForwardEvolution` (`hasDerivAt_moranPartitionFlow`,
   `hasDerivWithinAt_moranForwardEvolution`, `hasDerivAt_moranForwardEvolution`).
2. **Coalescing ancestral lineages, forward master ODE, and dynamical duality (`prop:DynDual`)**:
   `backwardCoalescingRate`, `backwardCoalescingGeneratorOf`, `backwardCoalescingGenerator`,
   `ancestralLineagePair`, `ancestralLineageLeft`, `ancestralLineageRight`, `coalescenceTime`,
   `eq_dualRel_of_hasDerivAt`, `hasDerivAt_moranProximityFlow`,
   `hasDerivWithinAt_moranProximityFlow`, `moranProximityFlow_eq_dualRel`, and
   `moranProximityFlow_eq_dualRel_of_det`.
3. **Erratum 3 counterexamples**: `erratum3_sup_counterexample` (`sup` vs `inf` coalescence time)
   and `erratum3_second_term_counterexample` (`e^{-2 μ T}` vs `e^{-2 μ t}` survival factor).
   The converse dual derivation of the master ODE (`hasDerivWithinAt_of_dualRel`,
   `hasDerivAt_of_dualRel`), canonical `Λ`-free / `C¹` `K`-free duality interfaces, and the
   coalescing fixed-point theorem (`thm:FixPtPb`) live in `DualityEquilibria.lean`.

## Source correspondence

- `main.tex` (`arXiv:2503.22784v3`), Sections `\label{chap:ODE_Dual}`
  and `\label{sec:duality}` (lines 1680–1832): `\eqref{DefGenProx}`–`\eqref{KolmForw}`, Proposition
  `\ref{prop:DynDual}` (`\eqref{DualRel}`), Corollary `\ref{cor:ODE}` (`\eqref{eq:LinSysGenProx}`).

## Formalization Notes

* **Proposition A.6 (`prop:DynDual`, `arXiv:2503.22784v3`, lines 1713 and 1720–1721)**:
  (1) Line 1713 writes `\sup` instead of `\inf` for the unkilled coalescing time, yielding `⊤` on
  the positive-probability coalescence event (`erratum3_sup_counterexample`).
  (2) Line 1721 writes `e^{-2\mu T_{(i,j),t}}` inside the survival expectation over
  `\{ T_{(i,j),t} > t \}` instead of `e^{-2\mu t}` (`erratum3_second_term_counterexample`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2503_22784

private lemma hasDerivWithinAt_matrix {m n : Type*} [Finite m] [Finite n]
    {f : ℝ → Matrix m n ℝ} {f' : Matrix m n ℝ} {s : Set ℝ} {t : ℝ}
    (hf : ∀ i j, HasDerivWithinAt (fun u ↦ f u i j) (f' i j) s t) :
    HasDerivWithinAt f f' s t := by
  have := Fintype.ofFinite m; have := Fintype.ofFinite n
  let g : ℝ → m → n → ℝ := fun u i j ↦ f u i j; let g' : m → n → ℝ := fun i j ↦ f' i j
  have hg : HasDerivWithinAt g g' s t := by
    rw [hasDerivWithinAt_iff_hasFDerivWithinAt, show ContinuousLinearMap.toSpanSingleton ℝ g' =
      ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
        ContinuousLinearMap.toSpanSingleton ℝ (g' i j) from
      ContinuousLinearMap.ext fun c ↦ funext fun i ↦ funext fun j ↦ by simp [g'],
      hasFDerivWithinAt_pi]
    intro i; rw [hasFDerivWithinAt_pi]; intro j
    simpa [hasDerivWithinAt_iff_hasFDerivWithinAt, g, g'] using hf i j
  exact ⟨hg.isLittleOTVS⟩

private lemma hasDerivAt_matrix {m n : Type*} [Finite m] [Finite n]
    {f : ℝ → Matrix m n ℝ} {f' : Matrix m n ℝ} {t : ℝ}
    (hf : ∀ i j, HasDerivAt (fun u ↦ f u i j) (f' i j) t) : HasDerivAt f f' t := by
  have := Fintype.ofFinite m; have := Fintype.ofFinite n
  let g : ℝ → m → n → ℝ := fun u i j ↦ f u i j; let g' : m → n → ℝ := fun i j ↦ f' i j
  have hg : HasDerivAt g g' t := by
    rw [hasDerivAt_iff_hasFDerivAt, show ContinuousLinearMap.toSpanSingleton ℝ g' =
      ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
        ContinuousLinearMap.toSpanSingleton ℝ (g' i j) from
      ContinuousLinearMap.ext fun c ↦ funext fun i ↦ funext fun j ↦ by simp [g'], hasFDerivAt_pi]
    intro i; rw [hasFDerivAt_pi]; intro j
    simpa [hasDerivAt_iff_hasFDerivAt, g, g'] using hf i j
  exact ⟨hg.isLittleOTVS⟩

/-! ### 1. Nonlinear Moran Process and Forward Kolmogorov Equation -/

section NonlinearMoranFlow

/-- Nonlinear Kolmogorov probability flow `η(t)` driven by `partitionRateMatrix μ M h`. -/
noncomputable def moranPartitionFlow {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (h : ℝ → ℝ) (η₀ : EuclideanSpace ℝ (AllelicPartition N)) (t : ℝ) :
    EuclideanSpace ℝ (AllelicPartition N) :=
  Matrix.nonlinearMarkovFlow (fun ξ ↦ partitionRateMatrix μ M h (fun π ↦ ξ π)) η₀ t

/-- Definitional expansion of `moranPartitionFlow`. -/
theorem moranPartitionFlow_def {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (η₀ : EuclideanSpace ℝ (AllelicPartition N)) (t : ℝ) : moranPartitionFlow μ M h η₀ t =
      Matrix.nonlinearMarkovFlow (fun ξ ↦ partitionRateMatrix μ M h (fun π ↦ ξ π)) η₀ t := by rfl

/-- At `t = 0`, `moranPartitionFlow` equals the initial distribution `η₀`. -/
@[simp, grind =] theorem moranPartitionFlow_zero {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (h : ℝ → ℝ) (η₀ : EuclideanSpace ℝ (AllelicPartition N)) :
    moranPartitionFlow μ M h η₀ 0 = η₀ := by
  rw [moranPartitionFlow_def]; exact Matrix.nonlinearMarkovFlow_zero _ η₀

private lemma lipschitz_bdd_Icc {h : ℝ → ℝ} {K : ℝ≥0}
    (hh_lip : LipschitzOnWith K h (Set.Icc (0 : ℝ) 1)) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x ∧ h x ≤ h 0 + K := fun x hx ↦ by
  refine ⟨hh_nn x hx, ?_⟩
  have hd : |h x - h 0| ≤ K * |x - 0| := by
    simpa only [Real.dist_eq] using hh_lip.dist_le_mul x hx 0 ⟨le_rfl, zero_le_one⟩
  have hK : K * |x - 0| ≤ K := by
    rw [sub_zero, abs_of_nonneg hx.1]; exact mul_le_of_le_one_right (NNReal.coe_nonneg K) hx.2
  have habs := abs_sub_abs_le_abs_sub (h x) (h 0)
  rw [abs_of_nonneg (hh_nn x hx), abs_of_nonneg (hh_nn 0 ⟨le_rfl, zero_le_one⟩)] at habs; linarith

/-- Simplex invariance of `moranPartitionFlow` for all `t ≥ 0`. -/
theorem moranPartitionFlow_mem_simplex {N : ℕ} {μ : ℝ} {M : Matrix (Fin N) (Fin N) ℝ}
    {h : ℝ → ℝ} {K : ℝ≥0} (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j)
    (hh_lip : LipschitzOnWith K h (Set.Icc (0 : ℝ) 1)) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    {η₀ : EuclideanSpace ℝ (AllelicPartition N)} (hη₀ : (∀ π, 0 ≤ η₀ π) ∧ ∑ π, η₀ π = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    (∀ π, 0 ≤ moranPartitionFlow μ M h η₀ t π) ∧ ∑ π, moranPartitionFlow μ M h η₀ t π = 1 := by
  obtain ⟨_, hL⟩ := exists_lipschitzOnWith_kolmogorovDrift_partitionRateMatrix μ M hh_lip
  exact Matrix.nonlinearMarkovFlow_mem_simplex
    (fun ξ hξ ↦ isMarkovGenerator_partitionRateMatrix_of_simplex hμ hM hh_nn hξ.1 hξ.2) hL hη₀ ht

/-- `C¹` Kolmogorov ODE for `moranPartitionFlow` on `[0, ∞)` in `Matrix.kolmogorovDrift` form. -/
theorem hasDerivAt_moranPartitionFlow {N : ℕ} {μ : ℝ} {M : Matrix (Fin N) (Fin N) ℝ}
    {h : ℝ → ℝ} {K : ℝ≥0} (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j)
    (hh_lip : LipschitzOnWith K h (Set.Icc (0 : ℝ) 1)) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    {η₀ : EuclideanSpace ℝ (AllelicPartition N)} (hη₀ : (∀ π, 0 ≤ η₀ π) ∧ ∑ π, η₀ π = 1)
    {t : ℝ} (ht : 0 ≤ t) : HasDerivAt (moranPartitionFlow μ M h η₀)
      (Matrix.kolmogorovDrift (fun ξ ↦ partitionRateMatrix μ M h (fun π ↦ ξ π))
        (moranPartitionFlow μ M h η₀ t)) t := by
  obtain ⟨_, hL⟩ := exists_lipschitzOnWith_kolmogorovDrift_partitionRateMatrix μ M hh_lip
  exact Matrix.hasDerivAt_nonlinearMarkovFlow
    (fun ξ hξ ↦ isMarkovGenerator_partitionRateMatrix_of_simplex hμ hM hh_nn hξ.1 hξ.2) hL hη₀ ht

/-- Row-vector form `dη(t)/dt = η(t) A(η(t))` of the nonlinear Kolmogorov ODE. -/
theorem hasDerivAt_moranPartitionFlow_vecMul {N : ℕ} {μ : ℝ} {M : Matrix (Fin N) (Fin N) ℝ}
    {h : ℝ → ℝ} {K : ℝ≥0} (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j)
    (hh_lip : LipschitzOnWith K h (Set.Icc (0 : ℝ) 1)) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    {η₀ : EuclideanSpace ℝ (AllelicPartition N)} (hη₀ : (∀ π, 0 ≤ η₀ π) ∧ ∑ π, η₀ π = 1)
    {t : ℝ} (ht : 0 ≤ t) : HasDerivAt (moranPartitionFlow μ M h η₀)
      (WithLp.toLp 2 ((moranPartitionFlow μ M h η₀ t).ofLp ᵥ*
        partitionRateMatrix μ M h (fun π ↦ moranPartitionFlow μ M h η₀ t π))) t := by
  refine (hasDerivAt_moranPartitionFlow hμ hM hh_lip hh_nn hη₀ ht).congr_deriv ?_
  ext π; simp [Matrix.kolmogorovDrift_apply, Matrix.vecMul, dotProduct]

/-- Genetic proximity matrix `P_{ij}(t)` induced by `moranPartitionFlow`. -/
noncomputable def moranProximityFlow {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (h : ℝ → ℝ) (η₀ : EuclideanSpace ℝ (AllelicPartition N)) (t : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j ↦ blockProb (fun π ↦ moranPartitionFlow μ M h η₀ t π) i j

/-- Definitional expansion of `moranProximityFlow`. -/
theorem moranProximityFlow_def {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (η₀ : EuclideanSpace ℝ (AllelicPartition N)) (t : ℝ) (i j : Fin N) :
    moranProximityFlow μ M h η₀ t i j =
      blockProb (fun π ↦ moranPartitionFlow μ M h η₀ t π) i j := by rfl

/-- Entrywise evaluation of `moranProximityFlow`. -/
@[simp, grind =] theorem moranProximityFlow_apply {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (h : ℝ → ℝ) (η₀ : EuclideanSpace ℝ (AllelicPartition N)) (t : ℝ) (i j : Fin N) :
    moranProximityFlow μ M h η₀ t i j =
      blockProb (fun π ↦ moranPartitionFlow μ M h η₀ t π) i j := by rfl

/-- Diagonal entries of `moranProximityFlow` equal `1` for `t ≥ 0`. -/
theorem moranProximityFlow_diag {N : ℕ} {μ : ℝ} {M : Matrix (Fin N) (Fin N) ℝ}
    {h : ℝ → ℝ} {K : ℝ≥0} (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j)
    (hh_lip : LipschitzOnWith K h (Set.Icc (0 : ℝ) 1)) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    {η₀ : EuclideanSpace ℝ (AllelicPartition N)} (hη₀ : (∀ π, 0 ≤ η₀ π) ∧ ∑ π, η₀ π = 1)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin N) : moranProximityFlow μ M h η₀ t i i = 1 := by
  rw [moranProximityFlow_apply]
  exact blockProb_self (moranPartitionFlow_mem_simplex hμ hM hh_lip hh_nn hη₀ ht).2 i

/-- Symmetry of `moranProximityFlow` in `i` and `j`. -/
theorem moranProximityFlow_symm {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (η₀ : EuclideanSpace ℝ (AllelicPartition N)) (t : ℝ) (i j : Fin N) :
    moranProximityFlow μ M h η₀ t i j = moranProximityFlow μ M h η₀ t j i := by
  simp only [moranProximityFlow_apply]; exact blockProb_symm _ i j

/-- `[0, 1]` bounds on `moranProximityFlow` for `t ≥ 0`. -/
theorem moranProximityFlow_mem_Icc {N : ℕ} {μ : ℝ} {M : Matrix (Fin N) (Fin N) ℝ}
    {h : ℝ → ℝ} {K : ℝ≥0} (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j)
    (hh_lip : LipschitzOnWith K h (Set.Icc (0 : ℝ) 1)) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    {η₀ : EuclideanSpace ℝ (AllelicPartition N)} (hη₀ : (∀ π, 0 ≤ η₀ π) ∧ ∑ π, η₀ π = 1)
    {t : ℝ} (ht : 0 ≤ t) (i j : Fin N) : moranProximityFlow μ M h η₀ t i j ∈ Set.Icc (0 : ℝ) 1 := by
  rw [moranProximityFlow_apply]
  have hm := moranPartitionFlow_mem_simplex hμ hM hh_lip hh_nn hη₀ ht
  exact blockProb_mem_Icc hm.1 hm.2 i j

/-- Dynamical effective migration matrix `M_{ij}(t) = M_{ij} h(P_{ij}(t))` with zero diagonal. -/
def dynamicalMigrationMatrix {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (P : ℝ → Matrix (Fin N) (Fin N) ℝ) (t : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j ↦ if i = j then 0 else M i j * h (P t i j)

/-- Definitional expansion of `dynamicalMigrationMatrix`. -/
theorem dynamicalMigrationMatrix_def {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (P : ℝ → Matrix (Fin N) (Fin N) ℝ) (t : ℝ) (i j : Fin N) :
    dynamicalMigrationMatrix M h P t i j = if i = j then 0 else M i j * h (P t i j) := by rfl

/-- Entrywise evaluation of `dynamicalMigrationMatrix`. -/
@[simp, grind =] theorem dynamicalMigrationMatrix_apply {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (h : ℝ → ℝ) (P : ℝ → Matrix (Fin N) (Fin N) ℝ) (t : ℝ) (i j : Fin N) :
    dynamicalMigrationMatrix M h P t i j = if i = j then 0 else M i j * h (P t i j) := by rfl

/-- Diagonal entries of `dynamicalMigrationMatrix` vanish. -/
theorem dynamicalMigrationMatrix_diag {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (h : ℝ → ℝ) (P : ℝ → Matrix (Fin N) (Fin N) ℝ) (t : ℝ) (i : Fin N) :
    dynamicalMigrationMatrix M h P t i i = 0 := by simp

/-- Off-diagonal entries of `dynamicalMigrationMatrix` equal `M i j * h (P t i j)`. -/
theorem dynamicalMigrationMatrix_of_ne {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (P : ℝ → Matrix (Fin N) (Fin N) ℝ) (t : ℝ) {i j : Fin N} (hij : i ≠ j) :
    dynamicalMigrationMatrix M h P t i j = M i j * h (P t i j) := by simp [hij]

/-- `partitionRateMatrix` depends on `M` and `h` only through `dynamicalMigrationMatrix`. -/
theorem partitionRateMatrix_eq_dynamical {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (h : ℝ → ℝ) (η₀ : EuclideanSpace ℝ (AllelicPartition N)) (t : ℝ) :
    partitionRateMatrix μ M h (fun π ↦ moranPartitionFlow μ M h η₀ t π) =
      partitionRateMatrix μ (dynamicalMigrationMatrix M h (moranProximityFlow μ M h η₀) t)
        id (fun π : AllelicPartition N ↦ if π = ⊤ then 1 else 0) := by
  have hbp (i j : Fin N) :
      blockProb (fun π : AllelicPartition N ↦ if π = ⊤ then (1 : ℝ) else 0) i j = 1 := by
    rw [blockProb_def, Finset.sum_eq_single ⊤ (fun π _ hπ ↦ by simp [hπ]) (by simp)]
    simp [sameBlock_top]
  ext π π'; by_cases hπ : π = π'
  · subst hπ; simp only [partitionRateMatrix_def, ProbabilityTheory.jumpRateMatrix_diag]
    congr 1; refine Finset.sum_congr rfl fun π'' hπ'' ↦ ?_
    have hne : π ≠ π'' := (Finset.ne_of_mem_erase hπ'').symm; simp only [partitionOffDiagRate_def]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp [migratePartition_self, hne]
    · simp [hij, hbp i j]
  · rw [partitionRateMatrix_of_ne _ _ _ _ hπ, partitionRateMatrix_of_ne _ _ _ _ hπ]
    simp only [partitionOffDiagRate_def]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp [migratePartition_self, hπ]
    · simp [hij, hbp i j]

/-- Clamped time-dependent rate matrix `u ↦ A(η(max u 0))` driving `moranForwardEvolution`. -/
noncomputable def moranRateControl {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (h : ℝ → ℝ) (η₀ : EuclideanSpace ℝ (AllelicPartition N)) (u : ℝ) :
    Matrix (AllelicPartition N) (AllelicPartition N) ℝ :=
  partitionRateMatrix μ M h (fun π ↦ moranPartitionFlow μ M h η₀ (max u 0) π)

/-- Definitional expansion of `moranRateControl`. -/
theorem moranRateControl_def {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (h : ℝ → ℝ) (η₀ : EuclideanSpace ℝ (AllelicPartition N)) (u : ℝ) : moranRateControl μ M h η₀ u =
      partitionRateMatrix μ M h (fun π ↦ moranPartitionFlow μ M h η₀ (max u 0) π) := by rfl

private lemma continuous_moranRateControl {N : ℕ} {μ : ℝ} {M : Matrix (Fin N) (Fin N) ℝ}
    {h : ℝ → ℝ} {K : ℝ≥0} (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j)
    (hh_lip : LipschitzOnWith K h (Set.Icc (0 : ℝ) 1)) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    {η₀ : EuclideanSpace ℝ (AllelicPartition N)} (hη₀ : (∀ π, 0 ≤ η₀ π) ∧ ∑ π, η₀ π = 1) :
    Continuous (moranRateControl μ M h η₀) := by
  let S := AllelicPartition N
  have hcont_flow : Continuous (fun u : ℝ ↦ moranPartitionFlow μ M h η₀ (max u 0)) :=
    ContinuousOn.comp_continuous (s := Set.Ici (0 : ℝ))
      (fun t ht ↦
        (hasDerivAt_moranPartitionFlow hμ hM hh_lip hh_nn hη₀ ht).continuousAt.continuousWithinAt)
      (continuous_id.max continuous_const) fun u ↦ le_max_right u 0
  have hbp_cont (i j : Fin N) :
      Continuous (fun η : EuclideanSpace ℝ S ↦ blockProb (fun π ↦ η π) i j) := by
    simp_rw [blockProb_def]; refine continuous_finsetSum _ fun π _ ↦ ?_
    by_cases hsb : sameBlock π i j
    · simp only [hsb, ↓reduceIte]; exact (EuclideanSpace.proj (𝕜 := ℝ) π).continuous
    · simp only [hsb, ↓reduceIte]; exact continuous_const
  have hoff_cont (π π' : S) : ContinuousOn
      (fun η : EuclideanSpace ℝ S ↦ partitionOffDiagRate μ M h (fun π'' ↦ η π'') π π')
      {η | (∀ π, 0 ≤ η π) ∧ ∑ π, η π = 1} := by
    simp_rw [partitionOffDiagRate_def]; refine ContinuousOn.add continuousOn_const
      (continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦ ?_)
    by_cases hmig : migratePartition π i j = π'
    · simp only [hmig, ↓reduceIte]
      exact continuousOn_const.mul (hh_lip.continuousOn.comp (hbp_cont i j).continuousOn
        fun η hη ↦ blockProb_mem_Icc hη.1 hη.2 i j)
    · simp only [hmig, ↓reduceIte]; exact continuousOn_const
  have hmat_cont : ContinuousOn (fun η : EuclideanSpace ℝ S ↦
      partitionRateMatrix μ M h (fun π ↦ η π)) {η | (∀ π, 0 ≤ η π) ∧ ∑ π, η π = 1} := by
    refine continuousOn_pi.mpr fun π ↦ continuousOn_pi.mpr fun π' ↦ ?_
    by_cases hπ : π = π'
    · subst hπ
      rw [show (fun η : EuclideanSpace ℝ S ↦ partitionRateMatrix μ M h (fun r ↦ η r) π π) =
        fun η ↦ -∑ π'' ∈ Finset.univ.erase π, partitionOffDiagRate μ M h (fun r ↦ η r) π π'' from
        funext fun η ↦ by rw [partitionRateMatrix_def, ProbabilityTheory.jumpRateMatrix_diag]]
      exact (continuousOn_finsetSum _ fun π'' _ ↦ hoff_cont π π'').neg
    · rw [show (fun η : EuclideanSpace ℝ S ↦ partitionRateMatrix μ M h (fun r ↦ η r) π π') =
        fun η ↦ partitionOffDiagRate μ M h (fun r ↦ η r) π π' from
        funext fun η ↦ partitionRateMatrix_of_ne μ M h _ hπ]
      exact hoff_cont π π'
  exact hmat_cont.comp_continuous hcont_flow
    fun u ↦ moranPartitionFlow_mem_simplex hμ hM hh_lip hh_nn hη₀ (le_max_right u 0)

private lemma isLocallyIntegrableGenerator_moranRateControl {N : ℕ} {μ : ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} {K : ℝ≥0} (hμ : 0 ≤ μ)
    (hM : ∀ i j, 0 ≤ M i j) (hh_lip : LipschitzOnWith K h (Set.Icc (0 : ℝ) 1))
    (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    {η₀ : EuclideanSpace ℝ (AllelicPartition N)} (hη₀ : (∀ π, 0 ≤ η₀ π) ∧ ∑ π, η₀ π = 1) :
    Matrix.IsLocallyIntegrableGenerator (moranRateControl μ M h η₀) := by
  refine Matrix.isLocallyIntegrableGenerator_of_bounded
    (continuous_moranRateControl hμ hM hh_lip hh_nn hη₀).measurable (fun t _ ↦ ?_)
    (C := (Nat.bell N : ℝ) * ((N : ℝ) * μ + (∑ i : Fin N, ∑ j : Fin N, M i j) * (h 0 + K)))
    (fun t _ ↦ ?_)
  · have hm := moranPartitionFlow_mem_simplex hμ hM hh_lip hh_nn hη₀ (le_max_right t 0)
    exact isMarkovGenerator_partitionRateMatrix_of_simplex hμ hM hh_nn hm.1 hm.2
  · have hm := moranPartitionFlow_mem_simplex hμ hM hh_lip hh_nn hη₀ (le_max_right t 0)
    exact totalOffDiagRate_partitionRateMatrix_le hμ hM (lipschitz_bdd_Icc hh_lip hh_nn) hm.1 hm.2

/-- Two-parameter forward transition matrix `S(s, t)` on `AllelicPartition N` of the nonlinear
Moran process with initial distribution `η₀`. -/
noncomputable def moranForwardEvolution {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (h : ℝ → ℝ) (η₀ : EuclideanSpace ℝ (AllelicPartition N)) (s t : ℝ) :
    Matrix (AllelicPartition N) (AllelicPartition N) ℝ :=
  Matrix.markovEvolution (moranRateControl μ M h η₀) s t

/-- Definitional expansion of `moranForwardEvolution`. -/
theorem moranForwardEvolution_def {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (η₀ : EuclideanSpace ℝ (AllelicPartition N)) (s t : ℝ) :
    moranForwardEvolution μ M h η₀ s t =
      Matrix.markovEvolution (moranRateControl μ M h η₀) s t := by rfl

/-- At `s = t`, `moranForwardEvolution` is the identity matrix. -/
@[simp, grind =]
theorem moranForwardEvolution_self {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (η₀ : EuclideanSpace ℝ (AllelicPartition N)) (s : ℝ) :
    moranForwardEvolution μ M h η₀ s s = 1 := by
  rw [moranForwardEvolution_def]; exact Matrix.markovEvolution_self _ s

/-- Row stochasticity of `moranForwardEvolution` for `0 ≤ s ≤ t`. -/
theorem isStochasticMatrix_moranForwardEvolution {N : ℕ} {μ : ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} {K : ℝ≥0} (hμ : 0 ≤ μ)
    (hM : ∀ i j, 0 ≤ M i j) (hh_lip : LipschitzOnWith K h (Set.Icc (0 : ℝ) 1))
    (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    {η₀ : EuclideanSpace ℝ (AllelicPartition N)} (hη₀ : (∀ π, 0 ≤ η₀ π) ∧ ∑ π, η₀ π = 1)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ProbabilityTheory.IsStochasticMatrix (moranForwardEvolution μ M h η₀ s t) := by
  rw [moranForwardEvolution_def]; exact Matrix.isStochasticMatrix_markovEvolution
    (isLocallyIntegrableGenerator_moranRateControl hμ hM hh_lip hh_nn hη₀) hs hst

/-- Chapman–Kolmogorov composition law for `moranForwardEvolution`. -/
theorem moranForwardEvolution_comp {N : ℕ} {μ : ℝ} {M : Matrix (Fin N) (Fin N) ℝ}
    {h : ℝ → ℝ} {K : ℝ≥0} (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j)
    (hh_lip : LipschitzOnWith K h (Set.Icc (0 : ℝ) 1)) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    {η₀ : EuclideanSpace ℝ (AllelicPartition N)} (hη₀ : (∀ π, 0 ≤ η₀ π) ∧ ∑ π, η₀ π = 1)
    {s r t : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hrt : r ≤ t) :
    moranForwardEvolution μ M h η₀ s r * moranForwardEvolution μ M h η₀ r t =
      moranForwardEvolution μ M h η₀ s t := by
  simp only [moranForwardEvolution_def]; exact Matrix.markovEvolution_comp
    (isLocallyIntegrableGenerator_moranRateControl hμ hM hh_lip hh_nn hη₀) hs hsr hrt

/-- `moranPartitionFlow` coincides with the linear evolution `Matrix.markovFlow` driven by its
own rate control `moranRateControl`. -/
theorem moranPartitionFlow_eq_markovFlow {N : ℕ} {μ : ℝ} {M : Matrix (Fin N) (Fin N) ℝ}
    {h : ℝ → ℝ} {K : ℝ≥0} (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j)
    (hh_lip : LipschitzOnWith K h (Set.Icc (0 : ℝ) 1)) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    {η₀ : EuclideanSpace ℝ (AllelicPartition N)} (hη₀ : (∀ π, 0 ≤ η₀ π) ∧ ∑ π, η₀ π = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    moranPartitionFlow μ M h η₀ t = Matrix.markovFlow (moranRateControl μ M h η₀) η₀ t := by
  have ha := isLocallyIntegrableGenerator_moranRateControl hμ hM hh_lip hh_nn hη₀
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt (moranPartitionFlow μ M h η₀)
      (WithLp.toLp 2 (fun π ↦ ∑ π', moranPartitionFlow μ M h η₀ s π' *
        moranRateControl μ M h η₀ s π' π)) s := fun s hs ↦ by
    convert hasDerivAt_moranPartitionFlow hμ hM hh_lip hh_nn hη₀ hs.1 using 2
    ext π; simp [moranRateControl, max_eq_left hs.1]
  have hac : AbsolutelyContinuousOnInterval (moranPartitionFlow μ M h η₀) 0 t := by
    have hcont : ContinuousOn (fun s ↦ WithLp.toLp 2 (fun π ↦
        ∑ π', moranPartitionFlow μ M h η₀ s π' * moranRateControl μ M h η₀ s π' π)) (Set.Icc 0 t) :=
      (PiLp.continuous_toLp 2 _).comp_continuousOn <| continuousOn_pi.mpr fun π ↦
        continuousOn_finsetSum _ fun π' _ ↦
          ((EuclideanSpace.proj (𝕜 := ℝ) π').continuous.comp_continuousOn
            (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)).mul
            ((continuous_apply_apply π' π).comp_continuousOn
              (continuous_moranRateControl hμ hM hh_lip hh_nn hη₀).continuousOn)
    have heq_int : ∀ s ∈ Set.Icc (0 : ℝ) t, moranPartitionFlow μ M h η₀ s =
        moranPartitionFlow μ M h η₀ 0 + ∫ u in (0 : ℝ)..s,
          WithLp.toLp 2 (fun π ↦ ∑ π', moranPartitionFlow μ M h η₀ u π' *
            moranRateControl μ M h η₀ u π' π) := fun s hs ↦ by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u hu ↦ hderiv u (by rw [Set.uIcc_of_le hs.1] at hu; exact ⟨hu.1, hu.2.trans hs.2⟩))
        ((hcont.mono (by rw [Set.uIcc_of_le hs.1]; exact Set.Icc_subset_Icc_right hs.2))
          |>.intervalIntegrable), add_sub_cancel]
    exact ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := moranPartitionFlow μ M h η₀) ht hcont.integrableOn_Icc).mpr heq_int).1
  exact Matrix.eqOn_markovFlow_of_ac ha ht hac (moranPartitionFlow_zero μ M h η₀)
    ((ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hderiv)) ⟨ht, le_rfl⟩

/-- At any time `t ≥ 0`, `moranPartitionFlow μ M h η₀ t` equals
`η₀ ᵥ* moranForwardEvolution μ M h η₀ 0 t`. -/
theorem moranPartitionFlow_eq_vecMul_moranForwardEvolution {N : ℕ} {μ : ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} {K : ℝ≥0} (hμ : 0 ≤ μ)
    (hM : ∀ i j, 0 ≤ M i j) (hh_lip : LipschitzOnWith K h (Set.Icc (0 : ℝ) 1))
    (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    {η₀ : EuclideanSpace ℝ (AllelicPartition N)} (hη₀ : (∀ π, 0 ≤ η₀ π) ∧ ∑ π, η₀ π = 1)
    {t : ℝ} (ht : 0 ≤ t) (π : AllelicPartition N) :
    moranPartitionFlow μ M h η₀ t π = (η₀.ofLp ᵥ* moranForwardEvolution μ M h η₀ 0 t) π := by
  rw [moranPartitionFlow_eq_markovFlow hμ hM hh_lip hh_nn hη₀ ht, Matrix.markovFlow_apply]; rfl

private lemma hasDerivWithinAt_moranForwardEvolution_apply {N : ℕ} {μ : ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} {K : ℝ≥0} (hμ : 0 ≤ μ)
    (hM : ∀ i j, 0 ≤ M i j) (hh_lip : LipschitzOnWith K h (Set.Icc (0 : ℝ) 1))
    (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    {η₀ : EuclideanSpace ℝ (AllelicPartition N)} (hη₀ : (∀ π, 0 ≤ η₀ π) ∧ ∑ π, η₀ π = 1)
    {t : ℝ} (ht : 0 ≤ t) (π₁ π₂ : AllelicPartition N) :
    HasDerivWithinAt (fun u ↦ moranForwardEvolution μ M h η₀ 0 u π₁ π₂)
      ((moranForwardEvolution μ M h η₀ 0 t *
        partitionRateMatrix μ M h (fun π ↦ moranPartitionFlow μ M h η₀ t π)) π₁ π₂)
      (Set.Ici 0) t := by
  let a := moranRateControl μ M h η₀
  have ha := isLocallyIntegrableGenerator_moranRateControl hμ hM hh_lip hh_nn hη₀
  let clamp : ℝ → ℝ := fun u ↦ min (max u 0) (t + 1)
  have hme_cont : Continuous (fun u ↦ Matrix.markovEvolution a 0 (clamp u)) :=
    (Matrix.continuousOn_markovEvolution ha le_rfl (by linarith)).comp_continuous
      ((continuous_id.max continuous_const).min continuous_const) fun u ↦
        ⟨le_min (le_max_right u 0) (by linarith), min_le_right _ _⟩
  have ha_cont : Continuous a := continuous_moranRateControl hμ hM hh_lip hh_nn hη₀
  have hmem : Set.Icc 0 (t + 1) ∈ 𝓝[Set.Ici 0] t := mem_nhdsWithin.mpr
    ⟨Set.Iio (t + 1), isOpen_Iio, by simp, fun u ⟨hu1, hu2⟩ ↦ ⟨hu2, le_of_lt hu1⟩⟩
  let g : ℝ → ℝ := fun u ↦ (Matrix.markovEvolution a 0 (clamp u) * a u) π₁ π₂
  have hg_cont : Continuous g := by
    simp_rw [g, Matrix.mul_apply]; exact continuous_finsetSum _ fun π₃ _ ↦
      ((continuous_apply_apply π₁ π₃).comp hme_cont).mul
        ((continuous_apply_apply π₃ π₂).comp ha_cont)
  have hF_deriv : HasDerivAt (fun u ↦ (1 : Matrix _ _ ℝ) π₁ π₂ + ∫ s in (0 : ℝ)..u, g s)
      (g t) t := by
    simpa using (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg_cont.continuousAt).const_add
      ((1 : Matrix (AllelicPartition N) (AllelicPartition N) ℝ) π₁ π₂)
  have heq_on : ∀ u ∈ Set.Icc 0 (t + 1),
      (1 : Matrix _ _ ℝ) π₁ π₂ + ∫ s in (0 : ℝ)..u, g s =
        moranForwardEvolution μ M h η₀ 0 u π₁ π₂ := fun u hu ↦ by
    rw [moranForwardEvolution_def, Matrix.markovEvolution_apply_eq_one_add_integral ha le_rfl hu.1]
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hu.1] at hs; dsimp only [g, a]
    rw [show clamp s = s by simp [clamp, max_eq_left hs.1, min_eq_left (hs.2.trans hu.2)]]
  rw [show ((moranForwardEvolution μ M h η₀ 0 t *
      partitionRateMatrix μ M h (fun π ↦ moranPartitionFlow μ M h η₀ t π)) π₁ π₂) = g t by
    dsimp only [g, a]; simp [clamp, moranForwardEvolution_def, moranRateControl, max_eq_left ht]]
  exact hF_deriv.hasDerivWithinAt.congr_of_eventuallyEq
    (by filter_upwards [hmem] with u hu using (heq_on u hu).symm)
    (heq_on t ⟨ht, by linarith⟩).symm

/-- Right-sided forward Kolmogorov derivative of `moranForwardEvolution μ M h η₀ 0` on `[0, ∞)`. -/
theorem hasDerivWithinAt_moranForwardEvolution {N : ℕ} {μ : ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} {K : ℝ≥0} (hμ : 0 ≤ μ)
    (hM : ∀ i j, 0 ≤ M i j) (hh_lip : LipschitzOnWith K h (Set.Icc (0 : ℝ) 1))
    (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    {η₀ : EuclideanSpace ℝ (AllelicPartition N)} (hη₀ : (∀ π, 0 ≤ η₀ π) ∧ ∑ π, η₀ π = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u ↦ moranForwardEvolution μ M h η₀ 0 u)
      (moranForwardEvolution μ M h η₀ 0 t *
        partitionRateMatrix μ M h (fun π ↦ moranPartitionFlow μ M h η₀ t π))
      (Set.Ici 0) t :=
  hasDerivWithinAt_matrix fun π₁ π₂ ↦
    hasDerivWithinAt_moranForwardEvolution_apply hμ hM hh_lip hh_nn hη₀ ht π₁ π₂

/-- Forward Kolmogorov ODE `dS(0, t)/dt = S(0, t) A(η(t))` for `t > 0`. -/
theorem hasDerivAt_moranForwardEvolution {N : ℕ} {μ : ℝ}
    {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} {K : ℝ≥0} (hμ : 0 ≤ μ)
    (hM : ∀ i j, 0 ≤ M i j) (hh_lip : LipschitzOnWith K h (Set.Icc (0 : ℝ) 1))
    (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    {η₀ : EuclideanSpace ℝ (AllelicPartition N)} (hη₀ : (∀ π, 0 ≤ η₀ π) ∧ ∑ π, η₀ π = 1)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u ↦ moranForwardEvolution μ M h η₀ 0 u)
      (moranForwardEvolution μ M h η₀ 0 t *
        partitionRateMatrix μ M h (fun π ↦ moranPartitionFlow μ M h η₀ t π)) t :=
  hasDerivAt_matrix fun π₁ π₂ ↦
    (hasDerivWithinAt_moranForwardEvolution_apply hμ hM hh_lip hh_nn hη₀ ht.le π₁ π₂).hasDerivAt
      (Ici_mem_nhds ht)

end NonlinearMoranFlow

/-! ### 2. Coalescing Ancestral Lineages and Dynamical Duality (`prop:DynDual`) -/

section CoalescingAncestralLineages

/-- Backward time-inhomogeneous single-lineage migration rate matrix at horizon `t` and backward
time `s`, evaluated at `min (max (t - s) 0) (max t 0) ∈ [0, t]`. -/
def backwardCoalescingRate {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (P : ℝ → Matrix (Fin N) (Fin N) ℝ) (t s : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun a k ↦ M k a * h (P (min (max (t - s) 0) (max t 0)) k a)

/-- Entrywise expansion of `backwardCoalescingRate`. -/
@[simp, grind =]
theorem backwardCoalescingRate_apply {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (P : ℝ → Matrix (Fin N) (Fin N) ℝ) (t s : ℝ) (a k : Fin N) :
    backwardCoalescingRate M h P t s a k =
      M k a * h (P (min (max (t - s) 0) (max t 0)) k a) := by rfl

/-- Backward time-inhomogeneous coalescing pair generator driven by a trajectory `P`. -/
noncomputable def backwardCoalescingGeneratorOf {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (P : ℝ → Matrix (Fin N) (Fin N) ℝ) (t s : ℝ) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ :=
  coalescingPairGenerator (backwardCoalescingRate M h P t s)

/-- Definitional expansion of `backwardCoalescingGeneratorOf`. -/
theorem backwardCoalescingGeneratorOf_def {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (P : ℝ → Matrix (Fin N) (Fin N) ℝ) (t s : ℝ) :
    backwardCoalescingGeneratorOf M h P t s =
      coalescingPairGenerator (backwardCoalescingRate M h P t s) := by rfl

/-- Backward time-inhomogeneous coalescing pair generator driven by `moranProximityFlow`. -/
noncomputable def backwardCoalescingGenerator {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (h : ℝ → ℝ) (η₀ : EuclideanSpace ℝ (AllelicPartition N)) (t s : ℝ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ :=
  backwardCoalescingGeneratorOf M h (moranProximityFlow μ M h η₀) t s

/-- Definitional expansion of `backwardCoalescingGenerator`. -/
theorem backwardCoalescingGenerator_def {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ)
    (h : ℝ → ℝ) (η₀ : EuclideanSpace ℝ (AllelicPartition N)) (t s : ℝ) :
    backwardCoalescingGenerator μ M h η₀ t s =
      backwardCoalescingGeneratorOf M h (moranProximityFlow μ M h η₀) t s := by rfl

/-- Unkilled backward coalescing ancestral lineage pair driven by `P` at horizon `t`. -/
noncomputable def ancestralLineagePairOf {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (P : ℝ → Matrix (Fin N) (Fin N) ℝ) (Λ t : ℝ) (p₀ : Fin N × Fin N) (s : ℝ)
    (ω : DualSample) : Fin N × Fin N :=
  uniformizedJumpPath (backwardCoalescingGeneratorOf M h P t) Λ p₀ s ω

/-- Definitional expansion of `ancestralLineagePairOf`. -/
theorem ancestralLineagePairOf_def {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (P : ℝ → Matrix (Fin N) (Fin N) ℝ) (Λ t : ℝ) (p₀ : Fin N × Fin N) (s : ℝ) (ω : DualSample) :
    ancestralLineagePairOf M h P Λ t p₀ s ω =
      uniformizedJumpPath (backwardCoalescingGeneratorOf M h P t) Λ p₀ s ω := by rfl

/-- Coalescence time `inf { u > 0 : S₁(u) = S₂(u) }` of `ancestralLineagePairOf`. -/
noncomputable def coalescenceTimeOf {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (P : ℝ → Matrix (Fin N) (Fin N) ℝ) (Λ t : ℝ) (p₀ : Fin N × Fin N) (ω : DualSample) : ℝ≥0∞ :=
  hittingTime (backwardCoalescingGeneratorOf M h P t) Λ (pairDiagonal N) p₀ ω

/-- Definitional expansion of `coalescenceTimeOf`. -/
theorem coalescenceTimeOf_def {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (P : ℝ → Matrix (Fin N) (Fin N) ℝ) (Λ t : ℝ) (p₀ : Fin N × Fin N) (ω : DualSample) :
    coalescenceTimeOf M h P Λ t p₀ ω =
      hittingTime (backwardCoalescingGeneratorOf M h P t) Λ (pairDiagonal N) p₀ ω := by rfl

/-- Unkilled backward coalescing ancestral lineage pair driven by `moranProximityFlow`. -/
noncomputable def ancestralLineagePair {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (η₀ : EuclideanSpace ℝ (AllelicPartition N)) (Λ t : ℝ) (p₀ : Fin N × Fin N) (s : ℝ)
    (ω : DualSample) : Fin N × Fin N :=
  ancestralLineagePairOf M h (moranProximityFlow μ M h η₀) Λ t p₀ s ω

/-- Definitional expansion of `ancestralLineagePair`. -/
theorem ancestralLineagePair_def {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (η₀ : EuclideanSpace ℝ (AllelicPartition N)) (Λ t : ℝ) (p₀ : Fin N × Fin N) (s : ℝ)
    (ω : DualSample) : ancestralLineagePair μ M h η₀ Λ t p₀ s ω =
      ancestralLineagePairOf M h (moranProximityFlow μ M h η₀) Λ t p₀ s ω := by rfl

/-- Left unkilled ancestral lineage `S_{(i,t)}` extracted from `ancestralLineagePair`. -/
noncomputable def ancestralLineageLeft {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (η₀ : EuclideanSpace ℝ (AllelicPartition N)) (Λ t : ℝ) (p₀ : Fin N × Fin N) (s : ℝ)
    (ω : DualSample) : Fin N := (ancestralLineagePair μ M h η₀ Λ t p₀ s ω).1

/-- Definitional expansion of `ancestralLineageLeft`. -/
theorem ancestralLineageLeft_def {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (η₀ : EuclideanSpace ℝ (AllelicPartition N)) (Λ t : ℝ) (p₀ : Fin N × Fin N) (s : ℝ)
    (ω : DualSample) :
    ancestralLineageLeft μ M h η₀ Λ t p₀ s ω = (ancestralLineagePair μ M h η₀ Λ t p₀ s ω).1 := by
  rfl

/-- Right unkilled ancestral lineage `S_{(j,t)}` extracted from `ancestralLineagePair`. -/
noncomputable def ancestralLineageRight {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (η₀ : EuclideanSpace ℝ (AllelicPartition N)) (Λ t : ℝ) (p₀ : Fin N × Fin N) (s : ℝ)
    (ω : DualSample) : Fin N := (ancestralLineagePair μ M h η₀ Λ t p₀ s ω).2

/-- Definitional expansion of `ancestralLineageRight`. -/
theorem ancestralLineageRight_def {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (η₀ : EuclideanSpace ℝ (AllelicPartition N)) (Λ t : ℝ) (p₀ : Fin N × Fin N) (s : ℝ)
    (ω : DualSample) :
    ancestralLineageRight μ M h η₀ Λ t p₀ s ω = (ancestralLineagePair μ M h η₀ Λ t p₀ s ω).2 := by
  rfl

/-- Repaired coalescence time `T_{(i,j),t} := inf { u > 0 : S_{(i,t)}(u) = S_{(j,t)}(u) }`. -/
noncomputable def coalescenceTime {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (η₀ : EuclideanSpace ℝ (AllelicPartition N)) (Λ t : ℝ) (p₀ : Fin N × Fin N)
    (ω : DualSample) : ℝ≥0∞ :=
  coalescenceTimeOf M h (moranProximityFlow μ M h η₀) Λ t p₀ ω

/-- Definitional expansion of `coalescenceTime`. -/
theorem coalescenceTime_def {N : ℕ} (μ : ℝ) (M : Matrix (Fin N) (Fin N) ℝ) (h : ℝ → ℝ)
    (η₀ : EuclideanSpace ℝ (AllelicPartition N)) (Λ t : ℝ) (p₀ : Fin N × Fin N) (ω : DualSample) :
    coalescenceTime μ M h η₀ Λ t p₀ ω =
      coalescenceTimeOf M h (moranProximityFlow μ M h η₀) Λ t p₀ ω := by rfl

private lemma clampTime_mem_Icc {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    min (max (t - s) 0) (max t 0) ∈ Set.Icc (0 : ℝ) t := by
  rw [max_eq_left ht]; exact ⟨le_min (le_max_right _ _) ht, min_le_right _ _⟩

private lemma clampTime_eq_sub {t s : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) :
    min (max (t - s) 0) (max t 0) = t - s := by
  rw [max_eq_left (hs0.trans hst), max_eq_left (sub_nonneg.mpr hst), min_eq_left (by linarith)]

/-- Continuity of `s ↦ backwardCoalescingGeneratorOf M h P t s` on `ℝ`. -/
theorem continuous_backwardCoalescingGeneratorOf {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    {h : ℝ → ℝ} {P : ℝ → Matrix (Fin N) (Fin N) ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) 1)) (hP_cont : ContinuousOn P (Set.Icc (0 : ℝ) t))
    (hP_mem : ∀ u ∈ Set.Icc (0 : ℝ) t, ∀ i j, P u i j ∈ Set.Icc (0 : ℝ) 1) :
    Continuous (backwardCoalescingGeneratorOf M h P t) := by
  have hcl : Continuous (fun s : ℝ ↦ min (max (t - s) 0) (max t 0)) :=
    ((continuous_const.sub continuous_id).max continuous_const).min continuous_const
  refine continuous_coalescingPairGenerator.comp (continuous_pi fun a ↦ continuous_pi fun k ↦
    continuous_const.mul (hh_cont.comp_continuous (((continuous_apply_apply k a).comp_continuousOn
      hP_cont).comp_continuous hcl (clampTime_mem_Icc ht))
      fun s ↦ hP_mem _ (clampTime_mem_Icc ht s) k a))

/-- `backwardCoalescingGeneratorOf M h P t s` is a Markov generator for every `s : ℝ`. -/
theorem isMarkovGenerator_backwardCoalescingGeneratorOf {N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    {h : ℝ → ℝ} {P : ℝ → Matrix (Fin N) (Fin N) ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hM : ∀ i j, 0 ≤ M i j) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (hP_mem : ∀ u ∈ Set.Icc (0 : ℝ) t, ∀ i j, P u i j ∈ Set.Icc (0 : ℝ) 1) (s : ℝ) :
    (backwardCoalescingGeneratorOf M h P t s).IsMarkovGenerator := by
  rw [backwardCoalescingGeneratorOf_def]; exact isMarkovGenerator_coalescingPairGenerator
    fun a k _ ↦ mul_nonneg (hM k a) (hh_nn _ (hP_mem _ (clampTime_mem_Icc ht s) k a))

/-- `backwardCoalescingGeneratorOf M h P t` is locally integrable under a departure-rate bound. -/
theorem isLocallyIntegrableGenerator_backwardCoalescingGeneratorOf {N : ℕ}
    {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ} {P : ℝ → Matrix (Fin N) (Fin N) ℝ} {t Λ : ℝ}
    (ht : 0 ≤ t) (hM : ∀ i j, 0 ≤ M i j) (hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) 1))
    (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x) (hP_cont : ContinuousOn P (Set.Icc (0 : ℝ) t))
    (hP_mem : ∀ u ∈ Set.Icc (0 : ℝ) t, ∀ i j, P u i j ∈ Set.Icc (0 : ℝ) 1)
    (hΛ_bound : ∀ s, 0 ≤ s → ∀ p,
      Matrix.departureRate (backwardCoalescingGeneratorOf M h P t s) p ≤ Λ) :
    Matrix.IsLocallyIntegrableGenerator (backwardCoalescingGeneratorOf M h P t) :=
  Matrix.isLocallyIntegrableGenerator_of_bounded
    (continuous_backwardCoalescingGeneratorOf M ht hh_cont hP_cont hP_mem).measurable
    (fun s _ ↦ isMarkovGenerator_backwardCoalescingGeneratorOf ht hM hh_nn hP_mem s)
    (C := (Fintype.card (Fin N × Fin N) : ℝ) * Λ) fun s hs ↦ by
      rw [Matrix.totalOffDiagRate_eq_sum_departureRate]
      exact (Finset.sum_le_sum fun p _ ↦ hΛ_bound s hs p).trans (by simp)

/-- **General ODE-to-duality identity**: any continuous `[0, 1]`-valued symmetric unit-diagonal
solution `P` of the master proximity ODE on `[0, t]` satisfies the dynamical duality
representation. -/
theorem eq_dualRel_of_hasDerivAt {N : ℕ} {μ : ℝ} {M : Matrix (Fin N) (Fin N) ℝ} {h : ℝ → ℝ}
    {P : ℝ → Matrix (Fin N) (Fin N) ℝ} {Λ t : ℝ} (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j)
    (hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) 1)) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (ht : 0 ≤ t) (hP_cont : ContinuousOn P (Set.Icc (0 : ℝ) t))
    (hP_diag : ∀ u ∈ Set.Icc (0 : ℝ) t, ∀ i, P u i i = 1)
    (hP_symm : ∀ u ∈ Set.Icc (0 : ℝ) t, ∀ i j, P u i j = P u j i)
    (hP_mem : ∀ u ∈ Set.Icc (0 : ℝ) t, ∀ i j, P u i j ∈ Set.Icc (0 : ℝ) 1)
    (hP_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) t, ∀ i j,
      HasDerivAt (fun r ↦ P r i j) (proximityDrift μ M h (P u) i j) u)
    (hΛ : 0 < Λ) (hΛ_bound : ∀ s, 0 ≤ s → ∀ p,
      Matrix.departureRate (backwardCoalescingGeneratorOf M h P t s) p ≤ Λ) (i j : Fin N) :
    P t i j = (∫ ω : DualSample, (if coalescenceTimeOf M h P Λ t (i, j) ω ≤ ENNReal.ofReal t then
          Real.exp (-(2 * μ * (coalescenceTimeOf M h P Λ t (i, j) ω).toReal)) else 0)
        ∂dualSampleMeasure) + Real.exp (-(2 * μ * t)) * ∫ ω : DualSample,
          (if ENNReal.ofReal t < coalescenceTimeOf M h P Λ t (i, j) ω then
            P 0 (ancestralLineagePairOf M h P Λ t (i, j) t ω).1
              (ancestralLineagePairOf M h P Λ t (i, j) t ω).2 else 0) ∂dualSampleMeasure := by
  let Q := backwardCoalescingGeneratorOf M h P t
  have hQ_cont := continuous_backwardCoalescingGeneratorOf M ht hh_cont hP_cont hP_mem
  have hQ_gen (s : ℝ) (_ : 0 ≤ s) :=
    isMarkovGenerator_backwardCoalescingGeneratorOf ht hM hh_nn hP_mem s
  have hQ_li := isLocallyIntegrableGenerator_backwardCoalescingGeneratorOf ht hM hh_cont hh_nn
    hP_cont hP_mem hΛ_bound
  have habs (s : ℝ) (_ : 0 ≤ s) (a : Fin N × Fin N) (ha : a ∈ pairDiagonal N) (b : Fin N × Fin N)
      (hb : b ∉ pairDiagonal N) :=
    coalescingPairGenerator_absorbing_diagonal (backwardCoalescingRate M h P t s) ha hb
  let Φ := fun s ↦ Matrix.markovEvolution Q 0 s
  let g : ℝ → ℝ := fun s ↦ Real.exp (-(2 * μ * s)) * ∑ q, Φ s (i, j) q * P (t - s) q.1 q.2
  let g' : ℝ → ℝ := fun s ↦ -(2 * μ * Real.exp (-(2 * μ * s)) *
      ∑ q, (pairDiagonal N).indicator (fun q ↦ Φ s (i, j) q) q)
  have hΦ_cont := Matrix.continuousOn_markovEvolution hQ_li le_rfl ht
  have hexp_cont : ContinuousOn (fun s ↦ Real.exp (-(2 * μ * s))) (Set.Icc 0 t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn
  have hg_cont : ContinuousOn g (Set.Icc 0 t) := hexp_cont.mul (continuousOn_finsetSum _ fun q _ ↦
    ((continuous_apply_apply (i, j) q).comp_continuousOn hΦ_cont).mul
      (((continuous_apply_apply q.1 q.2).comp_continuousOn hP_cont).comp
        (continuous_const.sub continuous_id).continuousOn
        fun s hs ↦ ⟨sub_nonneg.mpr hs.2, by linarith [hs.1]⟩))
  have hg'_cont : ContinuousOn g' (Set.Icc 0 t) :=
    ((continuousOn_const.mul hexp_cont).mul (continuousOn_finsetSum _ fun q _ ↦ by
      by_cases hq : q ∈ pairDiagonal N
      · simp_rw [Set.indicator_of_mem hq]
        exact (continuous_apply_apply (i, j) q).comp_continuousOn hΦ_cont
      · simp_rw [Set.indicator_of_notMem hq]; exact continuousOn_const)).neg
  have hg_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) t, HasDerivAt g (g' s) s := fun s hs ↦ by
    have hts : t - s ∈ Set.Ioo (0 : ℝ) t := ⟨sub_pos.mpr hs.2, by linarith [hs.1]⟩
    have hexp_d : HasDerivAt (fun x ↦ Real.exp (-(2 * μ * x)))
        (-(2 * μ) * Real.exp (-(2 * μ * s))) s :=
      ((((hasDerivAt_id s).const_mul (2 * μ)).neg).exp).congr_deriv (by simp; ring)
    have hsum_d : HasDerivAt (fun x ↦ ∑ q, Φ x (i, j) q * P (t - x) q.1 q.2)
        (∑ q, ((Φ s * Q s) (i, j) q * P (t - s) q.1 q.2 +
          Φ s (i, j) q * -(proximityDrift μ M h (P (t - s)) q.1 q.2))) s :=
      HasDerivAt.fun_sum fun q _ ↦
        (hasDerivAt_markovEvolution_of_continuous hQ_cont hQ_li hs.1 hs.2 (i, j) q).mul
          (((hP_deriv (t - s) hts q.1 q.2).comp s ((hasDerivAt_id s).const_sub t)).congr_deriv
            (by ring))
    refine (hexp_d.mul hsum_d).congr_deriv ?_
    have hrearr : ∑ q, (Φ s * Q s) (i, j) q * P (t - s) q.1 q.2 =
        ∑ r, Φ s (i, j) r * (Q s *ᵥ fun q ↦ P (t - s) q.1 q.2) r := by
      simp_rw [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [Matrix.mulVec, dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring
    have hcell (r : Fin N × Fin N) :
        (Q s *ᵥ fun q ↦ P (t - s) q.1 q.2) r - proximityDrift μ M h (P (t - s)) r.1 r.2 -
          2 * μ * P (t - s) r.1 r.2 = if r.1 = r.2 then -(2 * μ) else 0 := by
      rcases r with ⟨a, b⟩; by_cases hab : a = b
      · subst hab; rw [ite_eq_left rfl]; change (coalescingPairGenerator _ *ᵥ _) (a, a) - _ - _ = _
        rw [coalescingPairGenerator_mulVec_diag, proximityDrift_diag,
          hP_diag (t - s) ⟨hts.1.le, hts.2.le⟩ a, Finset.sum_eq_zero fun k _ ↦ by
            rw [hP_diag (t - s) ⟨hts.1.le, hts.2.le⟩ k, sub_self, mul_zero]]; ring
      · rw [ite_eq_right hab]; change (coalescingPairGenerator _ *ᵥ _) (a, b) - _ - _ = _
        rw [coalescingPairGenerator_mulVec_of_ne _ _ hab, proximityDrift_eq_sum_sub μ M h _ hab]
        rw [show ∑ k : Fin N,
              (backwardCoalescingRate M h P t s a k * (P (t - s) k b - P (t - s) a b) +
              backwardCoalescingRate M h P t s b k * (P (t - s) a k - P (t - s) a b)) =
            ∑ k : Fin N, (M k a * h (P (t - s) k a) * (P (t - s) k b - P (t - s) a b) +
              M k b * h (P (t - s) k b) * (P (t - s) k a - P (t - s) a b)) from
          Finset.sum_congr rfl fun k _ ↦ by
            simp only [backwardCoalescingRate, clampTime_eq_sub hs.1.le hs.2.le,
              hP_symm (t - s) ⟨hts.1.le, hts.2.le⟩ a k]]; ring
    rw [Finset.sum_add_distrib, hrearr]
    simp only [g', Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hc := hcell r; by_cases hr : r.1 = r.2
    · rw [ite_eq_left hr] at hc; rw [Set.indicator_of_mem (show r ∈ pairDiagonal N from hr)]
      linarith [congrArg (fun x ↦ Real.exp (-(2 * μ * s)) * (Φ s (i, j) r * x)) hc]
    · rw [ite_eq_right hr] at hc; rw [Set.indicator_of_notMem (show r ∉ pairDiagonal N from hr)]
      linarith [congrArg (fun x ↦ Real.exp (-(2 * μ * s)) * (Φ s (i, j) r * x)) hc]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hg_cont hg_deriv
    (hg'_cont.intervalIntegrable_of_Icc ht)
  have hg0 : g 0 = P t i j := by
    simp only [g, mul_zero, neg_zero, Real.exp_zero, one_mul, sub_zero, Φ,
      Matrix.markovEvolution_self]
    rw [Finset.sum_eq_single (i, j) (fun q _ hq ↦ by simp [Matrix.one_apply_ne (Ne.symm hq)])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  have hgt : g t = Real.exp (-(2 * μ * t)) *
        (∑ q, (pairDiagonal N).indicator (fun q ↦ Φ t (i, j) q) q) +
      Real.exp (-(2 * μ * t)) * (∑ q,
        (pairDiagonal N)ᶜ.indicator (fun q ↦ Φ t (i, j) q * P 0 q.1 q.2) q) := by
    simp only [g, sub_self, ← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hq : q ∈ pairDiagonal N
    · have hq' : q.1 = q.2 := hq; simp [Set.indicator, hq, hq', hP_diag 0 ⟨le_rfl, ht⟩ q.2]
    · simp [Set.indicator, hq]
  have hPt : P t i j = (Real.exp (-(2 * μ * t)) *
        (∑ q, (pairDiagonal N).indicator (fun q ↦ Φ t (i, j) q) q) +
      ∫ s in (0 : ℝ)..t, 2 * μ * Real.exp (-(2 * μ * s)) *
        ∑ q, (pairDiagonal N).indicator (fun q ↦ Φ s (i, j) q) q) +
      Real.exp (-(2 * μ * t)) * (∑ q,
        (pairDiagonal N)ᶜ.indicator (fun q ↦ Φ t (i, j) q * P 0 q.1 q.2) q) := by
    simp only [g', intervalIntegral.integral_neg, hg0, hgt] at hftc; linarith
  rw [hPt]; congr 1
  · have hprob (s : ℝ) (hs : 0 ≤ s) := real_uniformizedJumpPath_mem_eq_sum_markovEvolution
      (Q := Q) hΛ hQ_cont.measurable hQ_gen hΛ_bound (pairDiagonal N) hs (i, j)
    rw [show coalescenceTimeOf M h P Λ t (i, j) = hittingTime Q Λ (pairDiagonal N) (i, j) from rfl,
      integral_exp_hittingTime_le hΛ hQ_cont.measurable habs (i, j) (by linarith : 0 ≤ 2 * μ) ht,
      hprob t ht]
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht] at hs; rw [hprob s hs.1]
  · congr 1
    exact (integral_of_lt_hittingTime_eq_sum_markovEvolution hΛ hQ_cont.measurable hQ_gen hΛ_bound
      habs (i, j) (fun q ↦ P 0 q.1 q.2) ht).symm

/-- Master proximity ODE for `moranProximityFlow` at `t ≥ 0`. -/
theorem hasDerivAt_moranProximityFlow {N : ℕ} {μ : ℝ} {M : Matrix (Fin N) (Fin N) ℝ}
    {h : ℝ → ℝ} {K : ℝ≥0} (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j)
    (hh_lip : LipschitzOnWith K h (Set.Icc (0 : ℝ) 1)) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    {η₀ : EuclideanSpace ℝ (AllelicPartition N)} (hη₀ : (∀ π, 0 ≤ η₀ π) ∧ ∑ π, η₀ π = 1)
    {t : ℝ} (ht : 0 ≤ t) (i j : Fin N) :
    HasDerivAt (fun u ↦ moranProximityFlow μ M h η₀ u i j)
      (proximityDrift μ M h (moranProximityFlow μ M h η₀ t) i j) t := by
  have hd_coord (π : AllelicPartition N) : HasDerivAt (fun u ↦ moranPartitionFlow μ M h η₀ u π)
      (Matrix.kolmogorovDrift (fun ξ ↦ partitionRateMatrix μ M h (fun π' ↦ ξ π'))
        (moranPartitionFlow μ M h η₀ t) π) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) π).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_moranPartitionFlow hμ hM hh_lip hh_nn hη₀ ht)
  rw [show (fun u ↦ moranProximityFlow μ M h η₀ u i j) = fun u ↦ ∑ π : AllelicPartition N,
      moranPartitionFlow μ M h η₀ u π * (if sameBlock π i j then (1 : ℝ) else 0) from
    funext fun u ↦ blockProb_eq_sum_mul _ i j]
  refine (HasDerivAt.fun_sum fun π _ ↦ (hd_coord π).mul_const _).congr_deriv ?_
  by_cases hij : i = j
  · subst hij; rw [proximityDrift_diag]
    have hsim := moranPartitionFlow_mem_simplex hμ hM hh_lip hh_nn hη₀ ht
    have hgen := isMarkovGenerator_partitionRateMatrix_of_simplex hμ hM hh_nn hsim.1 hsim.2
    simp_rw [sameBlock_self, ite_true, mul_one, Matrix.kolmogorovDrift_apply]; rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun π' _ ↦ by rw [← Finset.mul_sum, hgen.row_sum π', mul_zero]
  · rw [proximityDrift_of_ne μ M h _ hij]
    exact sum_sameBlock_kolmogorovDrift μ M h (moranPartitionFlow μ M h η₀ t) hij

/-- Right-sided derivative form of `hasDerivAt_moranProximityFlow` on `Set.Ici 0`. -/
theorem hasDerivWithinAt_moranProximityFlow {N : ℕ} {μ : ℝ} {M : Matrix (Fin N) (Fin N) ℝ}
    {h : ℝ → ℝ} {K : ℝ≥0} (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j)
    (hh_lip : LipschitzOnWith K h (Set.Icc (0 : ℝ) 1)) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    {η₀ : EuclideanSpace ℝ (AllelicPartition N)} (hη₀ : (∀ π, 0 ≤ η₀ π) ∧ ∑ π, η₀ π = 1)
    {t : ℝ} (ht : 0 ≤ t) (i j : Fin N) :
    HasDerivWithinAt (fun u ↦ moranProximityFlow μ M h η₀ u i j)
      (proximityDrift μ M h (moranProximityFlow μ M h η₀ t) i j) (Set.Ici 0) t :=
  (hasDerivAt_moranProximityFlow hμ hM hh_lip hh_nn hη₀ ht i j).hasDerivWithinAt

/-- Dynamical duality representation of `moranProximityFlow μ M h η₀ t i j` in terms of the
backward coalescing ancestral lineage pair and its coalescence time. -/
theorem moranProximityFlow_eq_dualRel {N : ℕ} {μ : ℝ} {M : Matrix (Fin N) (Fin N) ℝ}
    {h : ℝ → ℝ} {K : ℝ≥0} (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j)
    (hh_lip : LipschitzOnWith K h (Set.Icc (0 : ℝ) 1)) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    {η₀ : EuclideanSpace ℝ (AllelicPartition N)} (hη₀ : (∀ π, 0 ≤ η₀ π) ∧ ∑ π, η₀ π = 1)
    {Λ t : ℝ} (hΛ : 0 < Λ) (ht : 0 ≤ t) (hΛ_bound : ∀ s, 0 ≤ s → ∀ p,
      Matrix.departureRate (backwardCoalescingGenerator μ M h η₀ t s) p ≤ Λ) (i j : Fin N) :
    moranProximityFlow μ M h η₀ t i j =
      (∫ ω : DualSample, (if coalescenceTime μ M h η₀ Λ t (i, j) ω ≤ ENNReal.ofReal t then
          Real.exp (-(2 * μ * (coalescenceTime μ M h η₀ Λ t (i, j) ω).toReal)) else 0)
        ∂dualSampleMeasure) + Real.exp (-(2 * μ * t)) * ∫ ω : DualSample,
          (if ENNReal.ofReal t < coalescenceTime μ M h η₀ Λ t (i, j) ω then
            blockProb (fun π ↦ η₀ π) (ancestralLineageLeft μ M h η₀ Λ t (i, j) t ω)
              (ancestralLineageRight μ M h η₀ Λ t (i, j) t ω) else 0) ∂dualSampleMeasure := by
  have heq := eq_dualRel_of_hasDerivAt hμ hM hh_lip.continuousOn hh_nn ht
    (continuousOn_pi.mpr fun a ↦ continuousOn_pi.mpr fun b u hu ↦
      (hasDerivAt_moranProximityFlow hμ hM hh_lip hh_nn hη₀ hu.1 a b).continuousAt
        |>.continuousWithinAt)
    (fun u hu k ↦ moranProximityFlow_diag hμ hM hh_lip hh_nn hη₀ hu.1 k)
    (fun u _ a b ↦ moranProximityFlow_symm μ M h η₀ u a b)
    (fun u hu a b ↦ moranProximityFlow_mem_Icc hμ hM hh_lip hh_nn hη₀ hu.1 a b)
    (fun u hu a b ↦ hasDerivAt_moranProximityFlow hμ hM hh_lip hh_nn hη₀ hu.1.le a b)
    hΛ hΛ_bound i j
  have h0 (a b : Fin N) : moranProximityFlow μ M h η₀ 0 a b = blockProb (fun π ↦ η₀ π) a b := by
    simp [moranPartitionFlow_zero]
  unfold coalescenceTime ancestralLineageLeft ancestralLineageRight ancestralLineagePair
  simpa only [h0] using heq

private lemma euclideanSpace_single_apply {α : Type*} [DecidableEq α]
    (a b : α) (c : ℝ) : EuclideanSpace.single a c b = if b = a then c else 0 := by
  change Pi.single (M := fun _ ↦ ℝ) a c b = _; simp [Pi.single_apply]

private lemma single_simplex {N : ℕ} (σ₀ : AllelicPartition N) :
    (∀ π : AllelicPartition N, 0 ≤ EuclideanSpace.single σ₀ (1 : ℝ) π) ∧
    ∑ π : AllelicPartition N, EuclideanSpace.single σ₀ (1 : ℝ) π = 1 :=
  ⟨fun π ↦ by rw [euclideanSpace_single_apply]; split_ifs <;> norm_num,
   by simp_rw [euclideanSpace_single_apply]; simp⟩

/-- Dynamical duality representation of `moranProximityFlow` starting from a deterministic initial
allelic partition `σ₀` (`η₀ = δ_{σ₀}`). -/
theorem moranProximityFlow_eq_dualRel_of_det {N : ℕ} {μ : ℝ} {M : Matrix (Fin N) (Fin N) ℝ}
    {h : ℝ → ℝ} {K : ℝ≥0} (hμ : 0 ≤ μ) (hM : ∀ i j, 0 ≤ M i j)
    (hh_lip : LipschitzOnWith K h (Set.Icc (0 : ℝ) 1)) (hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ h x)
    (σ₀ : AllelicPartition N) {Λ t : ℝ} (hΛ : 0 < Λ) (ht : 0 ≤ t) (hΛ_bound : ∀ s, 0 ≤ s → ∀ p,
      Matrix.departureRate
        (backwardCoalescingGenerator μ M h (EuclideanSpace.single σ₀ 1) t s) p ≤ Λ) (i j : Fin N) :
    let η₀ := EuclideanSpace.single σ₀ (1 : ℝ)
    moranProximityFlow μ M h η₀ t i j =
      (∫ ω : DualSample, (if coalescenceTime μ M h η₀ Λ t (i, j) ω ≤ ENNReal.ofReal t then
          Real.exp (-(2 * μ * (coalescenceTime μ M h η₀ Λ t (i, j) ω).toReal)) else 0)
        ∂dualSampleMeasure) + Real.exp (-(2 * μ * t)) * dualSampleMeasure.real {ω |
          ENNReal.ofReal t < coalescenceTime μ M h η₀ Λ t (i, j) ω ∧
          sameBlock σ₀ (ancestralLineageLeft μ M h η₀ Λ t (i, j) t ω)
            (ancestralLineageRight μ M h η₀ Λ t (i, j) t ω)} := by
  classical
  dsimp only; have hη₀ := single_simplex σ₀
  have hbp (a b : Fin N) : blockProb (fun π ↦ EuclideanSpace.single σ₀ (1 : ℝ) π) a b =
      if sameBlock σ₀ a b then 1 else 0 := by
    rw [blockProb_def, Finset.sum_eq_single σ₀ (fun π _ hπ ↦ by simp [hπ])
      (fun h ↦ absurd (Finset.mem_univ σ₀) h)]
    by_cases hsb : sameBlock σ₀ a b <;> simp [hsb]
  rw [moranProximityFlow_eq_dualRel hμ hM hh_lip hh_nn hη₀ hΛ ht hΛ_bound i j]; congr 2
  let _ : MeasurableSpace (Fin N × Fin N) := ⊤
  have hSing : MeasurableSingletonClass (Fin N × Fin N) := ⟨fun _ ↦ trivial⟩
  have hQ_meas : Measurable (backwardCoalescingGenerator μ M h (EuclideanSpace.single σ₀ 1) t) :=
    (continuous_backwardCoalescingGeneratorOf M ht hh_lip.continuousOn
      (continuousOn_pi.mpr fun a ↦ continuousOn_pi.mpr fun b u hu ↦
        (hasDerivAt_moranProximityFlow hμ hM hh_lip hh_nn hη₀ hu.1 a b).continuousAt
          |>.continuousWithinAt)
      (fun u hu a b ↦ moranProximityFlow_mem_Icc hμ hM hh_lip hh_nn hη₀ hu.1 a b)).measurable
  have hm : MeasurableSet {ω : DualSample |
      ENNReal.ofReal t < coalescenceTime μ M h (EuclideanSpace.single σ₀ 1) Λ t (i, j) ω ∧
      sameBlock σ₀ (ancestralLineageLeft μ M h (EuclideanSpace.single σ₀ 1) Λ t (i, j) t ω)
        (ancestralLineageRight μ M h (EuclideanSpace.single σ₀ 1) Λ t (i, j) t ω)} :=
    (measurableSet_lt measurable_const (measurable_hittingTime hΛ.le hQ_meas (pairDiagonal N)
      (i, j))).inter ((measurable_uniformizedJumpPath hQ_meas Λ (i, j) t)
        (show MeasurableSet {p : Fin N × Fin N | sameBlock σ₀ p.1 p.2} from trivial))
  rw [← integral_indicator_one hm]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_); dsimp only; rw [hbp]
  by_cases h1 :
      ENNReal.ofReal t < coalescenceTime μ M h (EuclideanSpace.single σ₀ 1) Λ t (i, j) ω <;>
    by_cases h2 :
      sameBlock σ₀ (ancestralLineageLeft μ M h (EuclideanSpace.single σ₀ 1) Λ t (i, j) t ω)
        (ancestralLineageRight μ M h (EuclideanSpace.single σ₀ 1) Λ t (i, j) t ω) <;>
    simp [Set.indicator, h1, h2]

end CoalescingAncestralLineages

/-! ### 3. Erratum 3 Counterexamples (`prop:DynDual`, `DualRel`) -/

section Erratum3Counterexamples

/-- Two-population symmetric unit migration matrix `!![0, 1; 1, 0]`. -/
def erratum3Migration : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]

private lemma erratum3Migration_nn (i j : Fin 2) : 0 ≤ erratum3Migration i j := by
  fin_cases i <;> fin_cases j <;> simp [erratum3Migration]

/-- Counterexample to defining the coalescence time via supremum rather than infimum: on `N = 2`
with `M = !![0, 1; 1, 0]`, `μ = 1`, `h = id`, `σ₀ = ⊤`, `Λ = 2`, `t = 1`, the coalescence event
`{T_{(0,1),1} ≤ 1}` has strictly positive probability, and on every non-explosive positive clock
sample in this event the supremum `⨆ (u > 0) (_ : S₁(u) = S₂(u)), u` equals `⊤` (because the
coalesced pair remains on the diagonal for all later times) whereas the infimum `coalescenceTime`
is finite. -/
theorem erratum3_sup_counterexample :
    let M := erratum3Migration
    let η₀ := EuclideanSpace.single (⊤ : AllelicPartition 2) (1 : ℝ)
    let T := coalescenceTime 1 M id η₀ 2 1 (0, 1)
    let S₁ := ancestralLineageLeft 1 M id η₀ 2 1 (0, 1)
    let S₂ := ancestralLineageRight 1 M id η₀ 2 1 (0, 1)
    0 < dualSampleMeasure.real {ω | T ω ≤ ENNReal.ofReal 1} ∧
    ∀ ω, goodStream (dualClockStream ω) → T ω ≤ ENNReal.ofReal 1 →
      T ω < ⊤ ∧
      (⨆ (u : ℝ≥0) (_ : 0 < u) (_ : S₁ (u : ℝ) ω = S₂ (u : ℝ) ω), (u : ℝ≥0∞)) = ⊤ := by
  classical
  intro M η₀ T S₁ S₂
  have hh_lip : LipschitzOnWith 1 (id : ℝ → ℝ) (Set.Icc 0 1) := LipschitzWith.id.lipschitzOnWith
  have hh_nn : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ id x := fun _ hx ↦ hx.1
  have hη₀ := single_simplex (⊤ : AllelicPartition 2)
  let P := moranProximityFlow 1 M id η₀; let Q := backwardCoalescingGenerator 1 M id η₀ 1
  have hP_mem (u : ℝ) (hu : 0 ≤ u) (a b : Fin 2) :=
    moranProximityFlow_mem_Icc zero_le_one erratum3Migration_nn hh_lip hh_nn hη₀ hu a b
  have hQ_bdd (s : ℝ) (_ : 0 ≤ s) (p : Fin 2 × Fin 2) : Matrix.departureRate (Q s) p ≤ 2 := by
    have hrow (a : Fin 2) :
        ∑ k ∈ Finset.univ.erase a, backwardCoalescingRate M id P 1 s a k ≤ 1 := by
      simp_rw [backwardCoalescingRate_apply]
      have hmem := hP_mem _ (clampTime_mem_Icc zero_le_one s).1
      match a with
      | 0 => rw [show Finset.univ.erase (0 : Fin 2) = {1} by decide, Finset.sum_singleton,
               show M 1 0 = 1 from rfl, one_mul, id_eq]; exact (hmem 1 0).2
      | 1 => rw [show Finset.univ.erase (1 : Fin 2) = {0} by decide, Finset.sum_singleton,
               show M 0 1 = 1 from rfl, one_mul, id_eq]; exact (hmem 0 1).2
    dsimp only [Q, backwardCoalescingGenerator, backwardCoalescingGeneratorOf]
    simpa [one_mul] using departureRate_coalescingPairGenerator_le zero_le_one hrow p
  have habs (s : ℝ) (_ : 0 ≤ s) (a : Fin 2 × Fin 2) (ha : a ∈ pairDiagonal 2) (b : Fin 2 × Fin 2)
      (hb : b ∉ pairDiagonal 2) : Q s a b = 0 := coalescingPairGenerator_absorbing_diagonal _ ha hb
  constructor
  · by_contra hle; push Not at hle
    have hm0 : dualSampleMeasure {ω | T ω ≤ ENNReal.ofReal 1} = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm hle ENNReal.toReal_nonneg)
        |>.resolve_right (measure_ne_top _ _)
    have hae : ∀ᵐ ω ∂dualSampleMeasure, ENNReal.ofReal 1 < T ω := by
      rw [ae_iff]; simpa only [not_lt] using hm0
    have hP1 : P 1 0 1 = Real.exp (-2) := by
      have hdual := moranProximityFlow_eq_dualRel_of_det zero_le_one erratum3Migration_nn hh_lip
        hh_nn (⊤ : AllelicPartition 2) (by norm_num) zero_le_one hQ_bdd (0 : Fin 2) 1
      dsimp only at hdual; rw [show P 1 0 1 = _ from hdual]
      have hI0 : (∫ ω, (if T ω ≤ ENNReal.ofReal 1 then
          Real.exp (-(2 * 1 * (T ω).toReal)) else 0) ∂dualSampleMeasure) = 0 :=
        integral_eq_zero_of_ae (hae.mono fun ω hω ↦ ite_eq_right (not_le.mpr hω))
      have hR1 : dualSampleMeasure.real {ω | ENNReal.ofReal 1 < T ω ∧
          sameBlock (⊤ : AllelicPartition 2) (S₁ 1 ω) (S₂ 1 ω)} = 1 := by
        have hc : dualSampleMeasure {ω | ENNReal.ofReal 1 < T ω ∧
            sameBlock (⊤ : AllelicPartition 2) (S₁ 1 ω) (S₂ 1 ω)} = dualSampleMeasure Set.univ :=
          measure_congr (hae.mono fun ω hω ↦
            ⟨fun _ ↦ Set.mem_univ ω, fun _ ↦ ⟨hω, sameBlock_top _ _⟩⟩)
        rw [Measure.real, hc, measure_univ, ENNReal.toReal_one]
      change (∫ ω, (if T ω ≤ ENNReal.ofReal 1 then Real.exp (-(2 * 1 * (T ω).toReal)) else 0)
        ∂dualSampleMeasure) + Real.exp (-(2 * 1 * 1)) * dualSampleMeasure.real {ω |
        ENNReal.ofReal 1 < T ω ∧ sameBlock (⊤ : AllelicPartition 2) (S₁ 1 ω) (S₂ 1 ω)} = _
      rw [hI0, hR1]; norm_num
    let g : ℝ → ℝ := fun u ↦ Real.exp (2 * u) * P u 0 1
    have hg_deriv (u : ℝ) (hu : 0 ≤ u) :
        HasDerivAt g (2 * Real.exp (2 * u) * P u 0 1 * (1 - P u 0 1)) u := by
      have hd0 : P u 0 0 = 1 :=
        moranProximityFlow_diag zero_le_one erratum3Migration_nn hh_lip hh_nn hη₀ hu 0
      have hd1 : P u 1 1 = 1 :=
        moranProximityFlow_diag zero_le_one erratum3Migration_nn hh_lip hh_nn hη₀ hu 1
      have hsym : P u 1 0 = P u 0 1 := moranProximityFlow_symm 1 M id η₀ u 1 0
      have hd : proximityDrift 1 M id (P u) 0 1 = -(2 * P u 0 1 ^ 2) := by
        rw [proximityDrift_eq_sum_sub 1 M id (P u) (by decide), Fin.sum_univ_two, hd0, hd1, hsym]
        simp [M, erratum3Migration]; ring
      have hexp_d : HasDerivAt (fun x ↦ Real.exp (2 * x)) (2 * Real.exp (2 * u)) u :=
        (((hasDerivAt_id u).const_mul 2).exp).congr_deriv (by simp; ring)
      exact (hexp_d.mul (hd ▸ hasDerivAt_moranProximityFlow zero_le_one erratum3Migration_nn
        hh_lip hh_nn hη₀ hu 0 1)).congr_deriv (by ring)
    have hg_mono : MonotoneOn g (Set.Icc 0 1) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
        (fun u hu ↦ (hg_deriv u hu.1).continuousAt.continuousWithinAt)
        (fun u hu ↦ by rw [interior_Icc] at hu; exact (hg_deriv u hu.1.le).hasDerivWithinAt)
        (fun u hu ↦ by
          rw [interior_Icc] at hu; have hm := hP_mem u hu.1.le 0 1
          exact mul_nonneg (mul_nonneg (by positivity) hm.1) (sub_nonneg.mpr hm.2))
    have hg0 : g 0 = 1 := by
      have hbp : P 0 0 1 = 1 := by
        simp only [P, moranProximityFlow_def, moranPartitionFlow_zero, blockProb_def]
        rw [Finset.sum_eq_single ⊤ (fun π _ hπ ↦ by simp [η₀, hπ])
          (fun h ↦ absurd (Finset.mem_univ ⊤) h)]
        simp [η₀, sameBlock_top]
      simp [g, hbp]
    have hg1 : g 1 = 1 := by simp [g, hP1, ← Real.exp_add]
    have hg_eq (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) : g u = 1 :=
      le_antisymm (hg1 ▸ hg_mono hu ⟨zero_le_one, le_rfl⟩ hu.2)
        (hg0 ▸ hg_mono ⟨le_rfl, zero_le_one⟩ hu hu.1)
    have hzero := (hg_deriv (1 / 2) (by norm_num)).unique
      ((hasDerivAt_const (1 / 2 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Icc_mem_nhds (by norm_num) (by norm_num)) hg_eq))
    have hPh : P (1 / 2) 0 1 = Real.exp (-1) := by
      have h2 : Real.exp (2 * (1 / 2)) * P (1 / 2) 0 1 = 1 :=
        hg_eq (1 / 2) ⟨by norm_num, by norm_num⟩
      have h3 : Real.exp (-1) * (Real.exp (2 * (1 / 2)) * P (1 / 2) 0 1) = Real.exp (-1) := by
        rw [h2, mul_one]
      rw [← mul_assoc, ← Real.exp_add] at h3; norm_num at h3; exact h3
    rw [hPh] at hzero
    have hpos : 0 < 2 * Real.exp (2 * (1 / 2)) * Real.exp (-1) * (1 - Real.exp (-1)) :=
      mul_pos (by positivity) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num)))
    linarith
  · intro ω hgood hT
    refine ⟨lt_of_le_of_lt hT ENNReal.ofReal_lt_top, top_unique ?_⟩
    rw [top_le_iff]; refine ENNReal.eq_top_of_forall_nnreal_le fun M₀ ↦ ?_
    have hmem1 := (hittingTime_le_iff_mem_absorbing (by norm_num) habs hgood zero_le_one).mp hT
    have hmemu : uniformizedJumpPath Q 2 (0, 1) ((max M₀ 1 : ℝ≥0) : ℝ) ω ∈ pairDiagonal 2 :=
      uniformizedJumpPath_mem_of_absorbingSet (by norm_num) habs hgood zero_le_one
        (by exact_mod_cast le_max_right M₀ 1) hmem1
    exact (ENNReal.coe_le_coe.mpr (le_max_left M₀ 1)).trans (le_iSup_of_le (max M₀ 1) <|
      le_iSup_of_le (lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)) <| le_iSup_of_le hmemu le_rfl)

/-- Counterexample to weighting the non-coalescence survival event by `e^{-2 μ T}` instead of
`e^{-2 μ t}`: on `N = 2` with `M = 0`, `μ = 1`, `h = id`, `σ₀ = ⊤`, `Λ = 1`, `t = 1`, the true
genetic proximity is `moranProximityFlow 1 0 id (single ⊤ 1) 1 0 1 = Real.exp (-2) > 0`, whereas
the coalescence time is identically `⊤` so weighting the survival event by `e^{-2 μ T}` (with
`e^{-∞} = 0`) evaluates to `0`. -/
theorem erratum3_second_term_counterexample :
    let M : Matrix (Fin 2) (Fin 2) ℝ := 0
    let η₀ := EuclideanSpace.single (⊤ : AllelicPartition 2) (1 : ℝ)
    let T := coalescenceTime 1 M id η₀ 1 1 (0, 1)
    let S₁ := ancestralLineageLeft 1 M id η₀ 1 1 (0, 1)
    let S₂ := ancestralLineageRight 1 M id η₀ 1 1 (0, 1)
    (∀ ω, T ω = ⊤) ∧ moranProximityFlow 1 M id η₀ 1 0 1 = Real.exp (-2) ∧
    0 < moranProximityFlow 1 M id η₀ 1 0 1 ∧ (∫ ω : DualSample,
      (if T ω < ⊤ ∧ sameBlock (⊤ : AllelicPartition 2) (S₁ 1 ω) (S₂ 1 ω) ∧ ENNReal.ofReal 1 < T ω
        then Real.exp (-(2 * 1 * (T ω).toReal)) else 0) ∂dualSampleMeasure) = 0 := by
  intro M η₀ T S₁ S₂
  have hQ0 (s : ℝ) : backwardCoalescingGenerator 1 M id η₀ 1 s = 0 := by
    unfold backwardCoalescingGenerator backwardCoalescingGeneratorOf
    rw [show backwardCoalescingRate M id (moranProximityFlow 1 M id η₀) 1 s = 0 by
      ext a k; simp [backwardCoalescingRate, M], coalescingPairGenerator_zero]
  have hT_top (ω : DualSample) : T ω = ⊤ := by
    simp only [T, coalescenceTime, coalescenceTimeOf, hittingTime_def]
    refine iInf_eq_top.mpr fun u ↦ iInf_eq_top.mpr fun _ ↦ iInf_eq_top.mpr fun hmem ↦ ?_
    have heq : uniformizedJumpPath (backwardCoalescingGenerator 1 M id η₀ 1) 1 (0, 1) (u : ℝ) ω =
        (0, 1) := uniformizedJumpPath_mem_of_absorbingSet_init
      (Q := backwardCoalescingGenerator 1 M id η₀ 1) (Δ := {((0 : Fin 2), (1 : Fin 2))})
      zero_lt_one (fun s _ _ _ _ _ ↦ by rw [hQ0 s]; rfl) rfl (u : ℝ) ω
    change uniformizedJumpPath (backwardCoalescingGenerator 1 M id η₀ 1) 1 (0, 1) (u : ℝ) ω ∈ _
      at hmem
    rw [heq, mem_pairDiagonal_iff] at hmem; exact absurd hmem (by decide)
  have hP_val : moranProximityFlow 1 M id η₀ 1 0 1 = Real.exp (-2) := by
    have hdual := moranProximityFlow_eq_dualRel_of_det (M := M) zero_le_one (fun _ _ ↦ le_rfl)
      LipschitzWith.id.lipschitzOnWith (fun _ hx ↦ hx.1) (⊤ : AllelicPartition 2) zero_lt_one
      zero_le_one (fun s _ p ↦ by rw [hQ0 s, Matrix.departureRate_zero]; exact zero_le_one) 0 1
    dsimp only at hdual; rw [hdual]
    change (∫ ω : DualSample, (if T ω ≤ ENNReal.ofReal 1 then
          Real.exp (-(2 * 1 * (T ω).toReal)) else 0) ∂dualSampleMeasure) +
        Real.exp (-(2 * 1 * 1)) * dualSampleMeasure.real
          {ω | ENNReal.ofReal 1 < T ω ∧ sameBlock (⊤ : AllelicPartition 2) (S₁ 1 ω) (S₂ 1 ω)} = _
    simp [hT_top, top_le_iff, sameBlock_top]
  exact ⟨hT_top, hP_val, hP_val ▸ Real.exp_pos (-2), by simp [hT_top]⟩

end Erratum3Counterexamples

end Papers.arxiv_2503_22784
