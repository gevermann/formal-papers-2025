module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Como, Fabio Fagnani, and Anton
   Proskurnikov, "Wisdom of Crowds Through Myopic Self-Confidence Adaptation", arXiv:2506.18195
   (2025-06-22, centrality-game-main.tex), https://arxiv.org/abs/2506.18195.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.Optimization.GameTheory.Basic
public import PaperLib.Optimization.Multiobjective.Basic
public import Papers.arxiv_2506_18195.NetworkSetup

/-!
# Asymptotic Estimation Cost, Strategic Game Concepts, and the Pareto Frontier

Formalization of Section 2.2 (asymptotic estimation cost, precision utility, Pareto optimality,
Nash equilibria, and strict Nash equilibria) and Section 3 (common interior cost, minimum-variance
simplex allocation, and exact characterization of the Pareto frontier) of Como, Fagnani, and
Proskurnikov, *Wisdom of Crowds Through Myopic Self-Confidence Adaptation* (`arXiv:2506.18195`,
`centrality-game-main.tex`), together with Appendix B.

## Main declarations

* `Papers.arxiv_2506_18195.estVariance`, `Papers.arxiv_2506_18195.estPrecision`:
  asymptotic estimation variance `v_i(z) = ∑ j, H_{ij}(z)^2 σ_j^2` and precision
  `u_i(z) = v_i(z)⁻¹`.
* `Papers.arxiv_2506_18195.IsParetoOptimal`, `Papers.arxiv_2506_18195.IsNashEq`,
  `Papers.arxiv_2506_18195.IsStrictNashEq`, `Papers.arxiv_2506_18195.bestResponseSet`,
  `Papers.arxiv_2506_18195.paretoFrontier`, `Papers.arxiv_2506_18195.nashEqSet`,
  `Papers.arxiv_2506_18195.strictNashEqSet`:
  Pareto frontier `P`, Nash equilibria `N`, strict Nash equilibria `N*`, best-response sets
  `B_i(z_{-i})`, and bridges to `Multiobjective.IsEfficient` and
  `GameTheory.IsNashEquilibriumOn` / `GameTheory.IsBestResponseOn`.
* `Papers.arxiv_2506_18195.commonCost`, `Papers.arxiv_2506_18195.minEstVariance`,
  `Papers.arxiv_2506_18195.optWeights`,
  `Papers.arxiv_2506_18195.minEstVariance_le_sum_sq_mul`:
  common interior cost `V(z)` and Lemma 2.
* `Papers.arxiv_2506_18195.alphaStar`, `Papers.arxiv_2506_18195.paretoSet`,
  `Papers.arxiv_2506_18195.paretoFrontier_eq_paretoSet_and_subset_strictNashEqSet`:
  exact characterization `P = Z* ⊆ N*` of the Pareto frontier (Proposition 2)
  under `[Nontrivial V]`.

## Source correspondence

* Section 2.2 (`\label{sec:start}`, lines 341–367):
  `estVariance` (`\eqref{estimation-cost}`), `estPrecision`, `IsParetoOptimal`, `IsNashEq`,
  `IsStrictNashEq`, `bestResponseSet`, `paretoFrontier`, `nashEqSet`, `strictNashEqSet`.
* Section 3 (`\label{sec:pareto}`, lines 372–422) & Appendix B (`\label{sec:proof-lemma:min}`,
  lines 1021–1031):
  `commonCost` (`\eqref{unique-cost}`), `minEstVariance` (`\eqref{eq:Vmin}`),
  `optWeights` (`\eqref{mu}`), `minEstVariance_le_sum_sq_mul`,
  `paretoSet` (`\eqref{Z*}`), `alphaStar` (`\eqref{alpha*}`),
  `paretoFrontier_eq_paretoSet_and_subset_strictNashEqSet`.

## Formalization Notes

None (standing nontriviality `|V| ≥ 2` for Proposition 2 is recorded explicitly via
`[Nontrivial V]`).
-/

@[expose] public section

open Matrix
open scoped BigOperators

namespace Papers.arxiv_2506_18195

/-! ### 1. Asymptotic estimation cost, precision utility, and game solution concepts -/

section GameConcepts

variable {V : Type*}

/-- Asymptotic mean-square estimation cost `v_i(z) = ∑ j, H_{ij}(z)^2 σ_j^2`
(`\eqref{estimation-cost}`). -/
noncomputable def estVariance [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (σSq : V → ℝ) (z : V → ℝ) (i : V) : ℝ :=
  ∑ j : V, (limitMatrix P z i j) ^ 2 * σSq j

theorem estVariance_def [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (σSq : V → ℝ) (z : V → ℝ) (i : V) :
    estVariance P σSq z i = ∑ j : V, (limitMatrix P z i j) ^ 2 * σSq j := rfl

@[simp, grind =] theorem estVariance_apply [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (σSq : V → ℝ) (z : V → ℝ) (i : V) :
    estVariance P σSq z i = ∑ j : V, (limitMatrix P z i j) ^ 2 * σSq j := rfl

/-- Asymptotic estimation precision (utility) `u_i(z) = v_i(z)⁻¹`. -/
noncomputable def estPrecision [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (σSq : V → ℝ) (z : V → ℝ) (i : V) : ℝ :=
  (estVariance P σSq z i)⁻¹

theorem estPrecision_def [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (σSq : V → ℝ) (z : V → ℝ) (i : V) :
    estPrecision P σSq z i = (estVariance P σSq z i)⁻¹ := rfl

theorem estPrecision_apply [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (σSq : V → ℝ) (z : V → ℝ) (i : V) :
    estPrecision P σSq z i = (estVariance P σSq z i)⁻¹ := rfl

theorem estVariance_pos [Fintype V] [DecidableEq V] [Nonempty V] {P : Matrix V V ℝ}
    (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible) (hAp : P.IsAperiodic)
    {σSq : V → ℝ} (hσ : ∀ j, 0 < σSq j) {z : V → ℝ} (hz : z ∈ selfConfCube V) (i : V) :
    0 < estVariance P σSq z i := by
  have hH := limitMatrix_mem_rowStochastic hSto hIrr hAp hz
  have hsum : ∑ j : V, limitMatrix P z i j = 1 := Matrix.sum_row_of_mem_rowStochastic hH i
  have hex : ∃ j : V, limitMatrix P z i j ≠ 0 := by
    by_contra hno
    push Not at hno
    have h0 : ∑ j : V, limitMatrix P z i j = 0 := Finset.sum_eq_zero fun j _ ↦ hno j
    linarith
  obtain ⟨j₀, hj₀⟩ := hex
  rw [estVariance_apply]
  refine Finset.sum_pos' (fun j _ ↦ mul_nonneg (sq_nonneg _) (hσ j).le)
    ⟨j₀, Finset.mem_univ j₀, mul_pos (sq_pos_of_ne_zero hj₀) (hσ j₀)⟩

theorem estPrecision_pos [Fintype V] [DecidableEq V] [Nonempty V] {P : Matrix V V ℝ}
    (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible) (hAp : P.IsAperiodic)
    {σSq : V → ℝ} (hσ : ∀ j, 0 < σSq j) {z : V → ℝ} (hz : z ∈ selfConfCube V) (i : V) :
    0 < estPrecision P σSq z i :=
  inv_pos.mpr (estVariance_pos hSto hIrr hAp hσ hz i)

theorem estPrecision_le_iff [Fintype V] [DecidableEq V] [Nonempty V] {P : Matrix V V ℝ}
    (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible) (hAp : P.IsAperiodic)
    {σSq : V → ℝ} (hσ : ∀ j, 0 < σSq j) {z₁ z₂ : V → ℝ}
    (hz₁ : z₁ ∈ selfConfCube V) (hz₂ : z₂ ∈ selfConfCube V) (i : V) :
    estPrecision P σSq z₁ i ≤ estPrecision P σSq z₂ i ↔
      estVariance P σSq z₂ i ≤ estVariance P σSq z₁ i :=
  inv_le_inv₀ (estVariance_pos hSto hIrr hAp hσ hz₁ i) (estVariance_pos hSto hIrr hAp hσ hz₂ i)

theorem estPrecision_lt_iff [Fintype V] [DecidableEq V] [Nonempty V] {P : Matrix V V ℝ}
    (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible) (hAp : P.IsAperiodic)
    {σSq : V → ℝ} (hσ : ∀ j, 0 < σSq j) {z₁ z₂ : V → ℝ}
    (hz₁ : z₁ ∈ selfConfCube V) (hz₂ : z₂ ∈ selfConfCube V) (i : V) :
    estPrecision P σSq z₁ i < estPrecision P σSq z₂ i ↔
      estVariance P σSq z₂ i < estVariance P σSq z₁ i :=
  inv_lt_inv₀ (estVariance_pos hSto hIrr hAp hσ hz₁ i) (estVariance_pos hSto hIrr hAp hσ hz₂ i)

theorem estVariance_eq_of_stubbornSet_eq [Fintype V] [DecidableEq V] [Nonempty V]
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) (σSq : V → ℝ) {z₁ z₂ : V → ℝ}
    (hz₁ : z₁ ∈ selfConfCube V) (hz₂ : z₂ ∈ selfConfCube V)
    (heq : stubbornSet z₁ = stubbornSet z₂) (hS : (stubbornSet z₁).Nonempty) :
    estVariance P σSq z₁ = estVariance P σSq z₂ := by
  ext i
  simp only [estVariance_apply, limitMatrix_eq_of_stubbornSet_eq hSto hIrr hAp hz₁ hz₂ heq hS]

theorem estVariance_of_mem_stubbornSet [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (σSq : V → ℝ) {z : V → ℝ} {i : V} (hi : i ∈ stubbornSet z) :
    estVariance P σSq z i = σSq i := by
  rw [estVariance_apply]
  have hterm : ∀ j : V, (limitMatrix P z i j) ^ 2 * σSq j = if j = i then σSq i else 0 := by
    intro j
    rw [limitMatrix_apply_of_mem_stubbornSet P hi j]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem estVariance_eq_of_singleton_stubborn [Fintype V] [DecidableEq V] [Nonempty V]
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) (σSq : V → ℝ) {z : V → ℝ} (hz : z ∈ selfConfCube V)
    {k : V} (hk : stubbornSet z = {k}) (i : V) :
    estVariance P σSq z i = σSq k := by
  rw [estVariance_apply, limitMatrix_eq_singleton_stubborn hSto hIrr hAp hz hk]
  simp [Matrix.vecMulVec_apply, Pi.single_apply, ite_pow, mul_ite, mul_zero]

/-- Pareto optimality of a self-confidence profile `z ∈ [0, 1]^V` (`Definition 1(i)`). -/
def IsParetoOptimal [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (σSq : V → ℝ) (z : V → ℝ) : Prop :=
  z ∈ selfConfCube V ∧ ¬ ∃ zBar ∈ selfConfCube V,
    (∀ i, estVariance P σSq zBar i ≤ estVariance P σSq z i) ∧
      ∃ j, estVariance P σSq zBar j < estVariance P σSq z j

theorem isParetoOptimal_def [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (σSq : V → ℝ) (z : V → ℝ) :
    IsParetoOptimal P σSq z = (z ∈ selfConfCube V ∧ ¬ ∃ zBar ∈ selfConfCube V,
      (∀ i, estVariance P σSq zBar i ≤ estVariance P σSq z i) ∧
        ∃ j, estVariance P σSq zBar j < estVariance P σSq z j) := rfl

@[simp, grind =] theorem isParetoOptimal_iff [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (σSq : V → ℝ) (z : V → ℝ) :
    IsParetoOptimal P σSq z ↔ z ∈ selfConfCube V ∧ ¬ ∃ zBar ∈ selfConfCube V,
      (∀ i, estVariance P σSq zBar i ≤ estVariance P σSq z i) ∧
        ∃ j, estVariance P σSq zBar j < estVariance P σSq z j := Iff.rfl

theorem isParetoOptimal_iff_isEfficient [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (σSq : V → ℝ) (z : V → ℝ) :
    IsParetoOptimal P σSq z ↔
      Multiobjective.IsEfficient (selfConfCube V) (estVariance P σSq) z := by
  rw [isParetoOptimal_iff, Multiobjective.isEfficient_iff_forall_lt]
  refine and_congr_right fun _ ↦ ?_
  push Not
  rfl

theorem isParetoOptimal_iff_precision [Fintype V] [DecidableEq V] [Nonempty V]
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) {σSq : V → ℝ} (hσ : ∀ j, 0 < σSq j) (z : V → ℝ) :
    IsParetoOptimal P σSq z ↔ z ∈ selfConfCube V ∧ ¬ ∃ zBar ∈ selfConfCube V,
      (∀ i, estPrecision P σSq z i ≤ estPrecision P σSq zBar i) ∧
        ∃ j, estPrecision P σSq z j < estPrecision P σSq zBar j := by
  rw [isParetoOptimal_iff]
  refine and_congr_right fun hz ↦ not_congr <| exists_congr fun zBar ↦
    and_congr_right fun hzBar ↦ and_congr (forall_congr' fun i ↦ ?_) (exists_congr fun j ↦ ?_)
  · exact (estPrecision_le_iff hSto hIrr hAp hσ hz hzBar i).symm
  · exact (estPrecision_lt_iff hSto hIrr hAp hσ hz hzBar j).symm

/-- Pure-strategy Nash equilibrium (`Definition 1(ii)`). -/
def IsNashEq [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (σSq : V → ℝ) (z : V → ℝ) : Prop :=
  z ∈ selfConfCube V ∧ ∀ i : V, ∀ zBar_i ∈ Set.Icc (0 : ℝ) 1,
    estVariance P σSq z i ≤ estVariance P σSq (Function.update z i zBar_i) i

theorem isNashEq_def [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (σSq : V → ℝ) (z : V → ℝ) :
    IsNashEq P σSq z = (z ∈ selfConfCube V ∧ ∀ i : V, ∀ zBar_i ∈ Set.Icc (0 : ℝ) 1,
      estVariance P σSq z i ≤ estVariance P σSq (Function.update z i zBar_i) i) := rfl

@[simp, grind =] theorem isNashEq_iff [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (σSq : V → ℝ) (z : V → ℝ) :
    IsNashEq P σSq z ↔ z ∈ selfConfCube V ∧ ∀ i : V, ∀ zBar_i ∈ Set.Icc (0 : ℝ) 1,
      estVariance P σSq z i ≤ estVariance P σSq (Function.update z i zBar_i) i := Iff.rfl

theorem isNashEq_iff_isNashEquilibriumOn [Fintype V] [DecidableEq V] [Nonempty V]
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) {σSq : V → ℝ} (hσ : ∀ j, 0 < σSq j) (z : V → ℝ) :
    IsNashEq P σSq z ↔
      GameTheory.IsNashEquilibriumOn (fun _ : V ↦ Set.Icc (0 : ℝ) 1)
        (fun i z' ↦ estPrecision P σSq z' i) z := by
  rw [isNashEq_iff, GameTheory.isNashEquilibriumOn_iff, mem_selfConfCube_iff]
  refine and_congr_right fun hz ↦ forall_congr' fun i ↦ forall_congr' fun zBar_i ↦
    imp_congr_right fun hzBar_i ↦ ?_
  have hz_cube : z ∈ selfConfCube V := mem_selfConfCube_iff.mpr fun j ↦ hz j
  have hupd_cube : Function.update z i zBar_i ∈ selfConfCube V :=
    mem_selfConfCube_iff.mpr fun j ↦ by
      by_cases hj : j = i
      · subst hj; simpa using hzBar_i
      · simp [hj, hz j]
  exact (estPrecision_le_iff hSto hIrr hAp hσ hupd_cube hz_cube i).symm

/-- Strict pure-strategy Nash equilibrium (`Definition 1(iii)`). -/
def IsStrictNashEq [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (σSq : V → ℝ) (z : V → ℝ) : Prop :=
  z ∈ selfConfCube V ∧ ∀ i : V, ∀ zBar_i ∈ Set.Icc (0 : ℝ) 1, zBar_i ≠ z i →
    estVariance P σSq z i < estVariance P σSq (Function.update z i zBar_i) i

theorem isStrictNashEq_def [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (σSq : V → ℝ) (z : V → ℝ) :
    IsStrictNashEq P σSq z = (z ∈ selfConfCube V ∧ ∀ i : V, ∀ zBar_i ∈ Set.Icc (0 : ℝ) 1,
      zBar_i ≠ z i → estVariance P σSq z i < estVariance P σSq (Function.update z i zBar_i) i) :=
  rfl

@[simp, grind =] theorem isStrictNashEq_iff [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (σSq : V → ℝ) (z : V → ℝ) :
    IsStrictNashEq P σSq z ↔ z ∈ selfConfCube V ∧ ∀ i : V, ∀ zBar_i ∈ Set.Icc (0 : ℝ) 1,
      zBar_i ≠ z i → estVariance P σSq z i < estVariance P σSq (Function.update z i zBar_i) i :=
  Iff.rfl

theorem IsStrictNashEq.isNashEq [Fintype V] [DecidableEq V] [Nonempty V]
    {P : Matrix V V ℝ} {σSq : V → ℝ} {z : V → ℝ} (h : IsStrictNashEq P σSq z) :
    IsNashEq P σSq z := by
  refine ⟨h.1, fun i zBar_i hzBar ↦ ?_⟩
  by_cases heq : zBar_i = z i
  · subst heq; simp
  · exact (h.2 i zBar_i hzBar heq).le

theorem isStrictNashEq_iff_precision [Fintype V] [DecidableEq V] [Nonempty V]
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) {σSq : V → ℝ} (hσ : ∀ j, 0 < σSq j) (z : V → ℝ) :
    IsStrictNashEq P σSq z ↔ z ∈ selfConfCube V ∧ ∀ i : V, ∀ zBar_i ∈ Set.Icc (0 : ℝ) 1,
      zBar_i ≠ z i →
        estPrecision P σSq (Function.update z i zBar_i) i < estPrecision P σSq z i := by
  rw [isStrictNashEq_iff]
  refine and_congr_right fun hz ↦ forall₃_congr fun i zBar_i hzBar ↦ forall_congr' fun _ ↦ ?_
  have hupd_cube : Function.update z i zBar_i ∈ selfConfCube V :=
    mem_selfConfCube_iff.mpr fun j ↦ by
      by_cases hj : j = i
      · subst hj; simpa using hzBar
      · simp [hj, mem_selfConfCube_iff.mp hz j]
  exact (estPrecision_lt_iff hSto hIrr hAp hσ hupd_cube hz i).symm

/-- Best-response set `B_i(z_{-i}) ⊆ [0, 1]` minimizing `v_i(·, z_{-i})` (Section 4.1). -/
def bestResponseSet [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (σSq : V → ℝ) (z : V → ℝ) (i : V) : Set ℝ :=
  {z_i ∈ Set.Icc (0 : ℝ) 1 | ∀ zBar_i ∈ Set.Icc (0 : ℝ) 1,
    estVariance P σSq (Function.update z i z_i) i ≤
      estVariance P σSq (Function.update z i zBar_i) i}

theorem bestResponseSet_def [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (σSq : V → ℝ) (z : V → ℝ) (i : V) :
    bestResponseSet P σSq z i = {z_i ∈ Set.Icc (0 : ℝ) 1 | ∀ zBar_i ∈ Set.Icc (0 : ℝ) 1,
      estVariance P σSq (Function.update z i z_i) i ≤
        estVariance P σSq (Function.update z i zBar_i) i} := rfl

@[simp, grind =] theorem mem_bestResponseSet_iff [Fintype V] [DecidableEq V] [Nonempty V]
    {P : Matrix V V ℝ} {σSq : V → ℝ} {z : V → ℝ} {i : V} {z_i : ℝ} :
    z_i ∈ bestResponseSet P σSq z i ↔ z_i ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ zBar_i ∈ Set.Icc (0 : ℝ) 1,
      estVariance P σSq (Function.update z i z_i) i ≤
        estVariance P σSq (Function.update z i zBar_i) i := Iff.rfl

theorem bestResponseSet_eq_of_eq_on_ne [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (σSq : V → ℝ) {z₁ z₂ : V → ℝ} {i : V}
    (h : ∀ j, j ≠ i → z₁ j = z₂ j) :
    bestResponseSet P σSq z₁ i = bestResponseSet P σSq z₂ i := by
  have hupd : ∀ a : ℝ, Function.update z₁ i a = Function.update z₂ i a := fun a ↦ by
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, h j hj]
  ext z_i
  simp only [mem_bestResponseSet_iff, hupd]

theorem mem_bestResponseSet_iff_isBestResponseOn [Fintype V] [DecidableEq V] [Nonempty V]
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) {σSq : V → ℝ} (hσ : ∀ j, 0 < σSq j) {z : V → ℝ}
    (hz : z ∈ selfConfCube V) (i : V) (z_i : ℝ) :
    z_i ∈ bestResponseSet P σSq z i ↔
      GameTheory.IsBestResponseOn (fun _ : V ↦ Set.Icc (0 : ℝ) 1)
        (fun k z' ↦ estPrecision P σSq z' k) i z z_i := by
  rw [mem_bestResponseSet_iff, GameTheory.isBestResponseOn_iff]
  refine and_congr_right fun hzi ↦ forall₂_congr fun zBar_i hzBar ↦ ?_
  have h1 : Function.update z i z_i ∈ selfConfCube V := mem_selfConfCube_iff.mpr fun j ↦ by
    by_cases hj : j = i
    · subst hj; simpa using hzi
    · simp [hj, mem_selfConfCube_iff.mp hz j]
  have h2 : Function.update z i zBar_i ∈ selfConfCube V := mem_selfConfCube_iff.mpr fun j ↦ by
    by_cases hj : j = i
    · subst hj; simpa using hzBar
    · simp [hj, mem_selfConfCube_iff.mp hz j]
  exact (estPrecision_le_iff hSto hIrr hAp hσ h2 h1 i).symm

theorem isNashEq_iff_forall_mem_bestResponseSet [Fintype V] [DecidableEq V] [Nonempty V]
    {P : Matrix V V ℝ} {σSq : V → ℝ} {z : V → ℝ} :
    IsNashEq P σSq z ↔ ∀ i : V, z i ∈ bestResponseSet P σSq z i := by
  rw [isNashEq_iff, mem_selfConfCube_iff]
  constructor
  · intro ⟨hz, hle⟩ i
    exact ⟨by simpa [Set.mem_Icc] using hz i, fun zBar_i hzBar ↦ by
      simpa [Function.update_eq_self] using hle i zBar_i hzBar⟩
  · intro hbr
    refine ⟨fun i ↦ by simpa [Set.mem_Icc] using (hbr i).1, fun i zBar_i hzBar ↦ ?_⟩
    simpa [Function.update_eq_self] using (hbr i).2 zBar_i hzBar

theorem isStrictNashEq_iff_forall_bestResponseSet_eq_singleton [Fintype V] [DecidableEq V]
    [Nonempty V] {P : Matrix V V ℝ} {σSq : V → ℝ} {z : V → ℝ} :
    IsStrictNashEq P σSq z ↔ ∀ i : V, bestResponseSet P σSq z i = {z i} := by
  rw [isStrictNashEq_iff, mem_selfConfCube_iff]
  constructor
  · rintro ⟨hz, hlt⟩ i
    ext a
    simp only [mem_bestResponseSet_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨ha, hle⟩
      by_contra hne
      have h1 := hlt i a ha hne
      have h2 : estVariance P σSq (Function.update z i a) i ≤ estVariance P σSq z i := by
        simpa [Function.update_eq_self] using hle (z i) (by simpa [Set.mem_Icc] using hz i)
      linarith
    · rintro rfl
      refine ⟨by simpa [Set.mem_Icc] using hz i, fun b hb ↦ ?_⟩
      by_cases hba : b = z i
      · subst hba; simp
      · simpa [Function.update_eq_self] using (hlt i b hb hba).le
  · intro hset
    have hz : ∀ i, 0 ≤ z i ∧ z i ≤ 1 := fun i ↦ by
      have hmem : z i ∈ bestResponseSet P σSq z i := by rw [hset i]; exact rfl
      exact hmem.1
    refine ⟨hz, fun i b hb hne ↦ ?_⟩
    have hnot : b ∉ bestResponseSet P σSq z i := by rw [hset i]; exact hne
    have hmem : z i ∈ bestResponseSet P σSq z i := by rw [hset i]; exact rfl
    have hle : estVariance P σSq z i ≤ estVariance P σSq (Function.update z i b) i := by
      simpa [Function.update_eq_self] using hmem.2 b hb
    refine lt_of_le_of_ne hle fun heq ↦ hnot ⟨hb, fun c hc ↦ ?_⟩
    rw [← heq]
    simpa [Function.update_eq_self] using hmem.2 c hc

/-- The Pareto frontier `P ⊆ [0, 1]^V`. -/
def paretoFrontier [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (σSq : V → ℝ) : Set (V → ℝ) :=
  {z | IsParetoOptimal P σSq z}

@[simp, grind =] theorem mem_paretoFrontier_iff [Fintype V] [DecidableEq V] [Nonempty V]
    {P : Matrix V V ℝ} {σSq : V → ℝ} {z : V → ℝ} :
    z ∈ paretoFrontier P σSq ↔ IsParetoOptimal P σSq z := Iff.rfl

/-- The set `N ⊆ [0, 1]^V` of pure-strategy Nash equilibria. -/
def nashEqSet [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (σSq : V → ℝ) : Set (V → ℝ) :=
  {z | IsNashEq P σSq z}

@[simp, grind =] theorem mem_nashEqSet_iff [Fintype V] [DecidableEq V] [Nonempty V]
    {P : Matrix V V ℝ} {σSq : V → ℝ} {z : V → ℝ} :
    z ∈ nashEqSet P σSq ↔ IsNashEq P σSq z := Iff.rfl

/-- The set `N* ⊆ [0, 1]^V` of strict pure-strategy Nash equilibria. -/
def strictNashEqSet [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (σSq : V → ℝ) : Set (V → ℝ) :=
  {z | IsStrictNashEq P σSq z}

@[simp, grind =] theorem mem_strictNashEqSet_iff [Fintype V] [DecidableEq V] [Nonempty V]
    {P : Matrix V V ℝ} {σSq : V → ℝ} {z : V → ℝ} :
    z ∈ strictNashEqSet P σSq ↔ IsStrictNashEq P σSq z := Iff.rfl

theorem strictNashEqSet_subset_nashEqSet [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (σSq : V → ℝ) : strictNashEqSet P σSq ⊆ nashEqSet P σSq :=
  fun _ hz ↦ hz.isNashEq

end GameConcepts

/-! ### 2. Common interior cost `V(z)` and Lemma 2 -/

section MinEstVariance

variable {V : Type*}

/-- Common interior estimation cost `V(z) = (∑ j, π_j / (1 - z_j))⁻² ∑ j, π_j^2 σ_j^2 / (1 - z_j)^2`
(`\eqref{unique-cost}`). -/
noncomputable def commonCost [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (σSq : V → ℝ) (z : V → ℝ) : ℝ :=
  (gammaScale P z ^ 2)⁻¹ * ∑ j : V, (centralityVec P j) ^ 2 * σSq j / (1 - z j) ^ 2

theorem commonCost_def [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (σSq : V → ℝ) (z : V → ℝ) :
    commonCost P σSq z =
      (gammaScale P z ^ 2)⁻¹ * ∑ j : V, (centralityVec P j) ^ 2 * σSq j / (1 - z j) ^ 2 := rfl

theorem commonCost_eq_sum_socialPowerVec [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (σSq : V → ℝ) (z : V → ℝ) :
    commonCost P σSq z = ∑ j : V, (socialPowerVec P z j) ^ 2 * σSq j := by
  rw [commonCost_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [socialPowerVec_def, mul_pow, div_pow, inv_pow]
  ring

theorem estVariance_eq_commonCost [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (σSq : V → ℝ) {z : V → ℝ} (hz : z ∈ interiorCube V) (i : V) :
    estVariance P σSq z i = commonCost P σSq z := by
  have hS : stubbornSet z = ∅ := (mem_interiorCube_iff_selfConf_and_stubbornSet_empty.mp hz).2
  rw [estVariance_apply, limitMatrix_eq_vecMulVec_of_stubbornSet_eq_empty P hS,
    commonCost_eq_sum_socialPowerVec]
  simp [Matrix.vecMulVec_apply]

/-- Minimum centralized estimator variance `V_min = (∑ i, σ_i⁻²)⁻¹` (`\eqref{eq:Vmin}`). -/
noncomputable def minEstVariance [Fintype V] (σSq : V → ℝ) : ℝ :=
  (∑ i : V, (σSq i)⁻¹)⁻¹

theorem minEstVariance_def [Fintype V] (σSq : V → ℝ) :
    minEstVariance σSq = (∑ i : V, (σSq i)⁻¹)⁻¹ := rfl

/-- Optimal centralized estimation weights `μ^*_i = σ_i⁻² / ∑ j, σ_j⁻²` (`\eqref{mu}`). -/
noncomputable def optWeights [Fintype V] (σSq : V → ℝ) (i : V) : ℝ :=
  (σSq i)⁻¹ / ∑ j : V, (σSq j)⁻¹

theorem optWeights_def [Fintype V] (σSq : V → ℝ) (i : V) :
    optWeights σSq i = (σSq i)⁻¹ / ∑ j : V, (σSq j)⁻¹ := rfl

section LemmaMin

variable [Fintype V] [Nonempty V] {σSq : V → ℝ} (hσ : ∀ i, 0 < σSq i)

include hσ

private lemma sum_inv_σSq_pos : 0 < ∑ i : V, (σSq i)⁻¹ :=
  Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hσ i)) Finset.univ_nonempty

theorem minEstVariance_pos : 0 < minEstVariance σSq :=
  inv_pos.mpr (sum_inv_σSq_pos hσ)

theorem optWeights_pos (i : V) : 0 < optWeights σSq i :=
  div_pos (inv_pos.mpr (hσ i)) (sum_inv_σSq_pos hσ)

theorem optWeights_nonneg (i : V) : 0 ≤ optWeights σSq i :=
  (optWeights_pos hσ i).le

theorem sum_optWeights : ∑ i : V, optWeights σSq i = 1 := by
  simp only [optWeights_def, ← Finset.sum_div]
  exact div_self (sum_inv_σSq_pos hσ).ne'

theorem sum_sq_mul_optWeights :
    ∑ i : V, (optWeights σSq i) ^ 2 * σSq i = minEstVariance σSq := by
  let S : ℝ := ∑ j : V, (σSq j)⁻¹
  have hS : S ≠ 0 := (sum_inv_σSq_pos hσ).ne'
  have hterm : ∀ i : V, (optWeights σSq i) ^ 2 * σSq i = S⁻¹ ^ 2 * (σSq i)⁻¹ := fun i ↦ by
    have hi : σSq i ≠ 0 := (hσ i).ne'
    rw [optWeights_def]
    dsimp [S]
    field_simp [hi, hS]
  simp_rw [hterm, ← Finset.mul_sum]
  change S⁻¹ ^ 2 * S = S⁻¹
  field_simp [hS]

theorem sum_sq_mul_sub_optWeights {μ : V → ℝ} (hsum : ∑ i : V, μ i = 1) :
    ∑ i : V, σSq i * (μ i - optWeights σSq i) ^ 2 =
      ∑ i : V, (μ i) ^ 2 * σSq i - minEstVariance σSq := by
  let S : ℝ := ∑ j : V, (σSq j)⁻¹
  have hS : S ≠ 0 := (sum_inv_σSq_pos hσ).ne'
  have hexp : ∀ i : V, σSq i * (μ i - optWeights σSq i) ^ 2 =
      (μ i) ^ 2 * σSq i - 2 * S⁻¹ * μ i + (optWeights σSq i) ^ 2 * σSq i := fun i ↦ by
    have hi : σSq i ≠ 0 := (hσ i).ne'
    rw [optWeights_def]
    dsimp [S]
    field_simp [hi, hS]
    ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, mul_one,
    sum_sq_mul_optWeights hσ, minEstVariance_def]
  change (∑ i, (μ i) ^ 2 * σSq i) - 2 * S⁻¹ + S⁻¹ = (∑ i, (μ i) ^ 2 * σSq i) - S⁻¹
  ring

/-- **Lemma 2**: For positive variances `σ_i^2 > 0`, `∑ i, μ_i^2 σ_i^2` is
uniquely minimized over probability distributions `μ` at `optWeights σSq`, with minimum value
`minEstVariance σSq`. -/
theorem minEstVariance_le_sum_sq_mul {μ : V → ℝ} (_ : ∀ i, 0 ≤ μ i) (hsum : ∑ i : V, μ i = 1) :
    minEstVariance σSq ≤ ∑ i : V, (μ i) ^ 2 * σSq i ∧
      (∑ i : V, (μ i) ^ 2 * σSq i = minEstVariance σSq ↔ μ = optWeights σSq) := by
  have hdiff := sum_sq_mul_sub_optWeights hσ hsum
  have hnn : 0 ≤ ∑ i : V, σSq i * (μ i - optWeights σSq i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hσ i).le (sq_nonneg _)
  refine ⟨by linarith, ?_⟩
  rw [← sub_eq_zero, ← hdiff, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦
    mul_nonneg (hσ i).le (sq_nonneg _))]
  constructor
  · intro h0
    ext i
    have hi := mul_eq_zero.mp (h0 i (Finset.mem_univ i)) |>.resolve_left (hσ i).ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)
  · intro hμ i _
    subst hμ
    simp

end LemmaMin

theorem minEstVariance_le_estVariance [Fintype V] [DecidableEq V] [Nonempty V]
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) {σSq : V → ℝ} (hσ : ∀ j, 0 < σSq j)
    {z : V → ℝ} (hz : z ∈ selfConfCube V) (i : V) :
    minEstVariance σSq ≤ estVariance P σSq z i := by
  have hH := limitMatrix_mem_rowStochastic hSto hIrr hAp hz
  exact (minEstVariance_le_sum_sq_mul hσ (fun j ↦ Matrix.nonneg_of_mem_rowStochastic hH)
    (Matrix.sum_row_of_mem_rowStochastic hH i)).1

theorem estVariance_eq_minEstVariance_iff [Fintype V] [DecidableEq V] [Nonempty V]
    {P : Matrix V V ℝ} (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible)
    (hAp : P.IsAperiodic) {σSq : V → ℝ} (hσ : ∀ j, 0 < σSq j)
    {z : V → ℝ} (hz : z ∈ selfConfCube V) (i : V) :
    estVariance P σSq z i = minEstVariance σSq ↔ limitMatrix P z i = optWeights σSq := by
  have hH := limitMatrix_mem_rowStochastic hSto hIrr hAp hz
  exact (minEstVariance_le_sum_sq_mul hσ (fun j ↦ Matrix.nonneg_of_mem_rowStochastic hH)
    (Matrix.sum_row_of_mem_rowStochastic hH i)).2

end MinEstVariance

/-! ### 3. Pareto frontier characterization -/

section ParetoCharacterization

variable {V : Type*}

/-- Upper endpoint `α_* = (max_i π_i σ_i^2)⁻¹` of the Pareto frontier segment (`\eqref{alpha*}`).
-/
noncomputable def alphaStar [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (σSq : V → ℝ) : ℝ :=
  (Finset.univ.sup' Finset.univ_nonempty fun i : V ↦ centralityVec P i * σSq i)⁻¹

theorem alphaStar_def [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (σSq : V → ℝ) :
    alphaStar P σSq =
      (Finset.univ.sup' Finset.univ_nonempty fun i : V ↦ centralityVec P i * σSq i)⁻¹ := rfl

/-- The half-open segment `Z* = {1 - α [π] σ^2 | 0 < α ≤ α_*}` (`\eqref{Z*}`). -/
def paretoSet [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (σSq : V → ℝ) : Set (V → ℝ) :=
  {z | ∃ α ∈ Set.Ioc (0 : ℝ) (alphaStar P σSq), ∀ i : V, z i = 1 - α * centralityVec P i * σSq i}

theorem paretoSet_def [Fintype V] [DecidableEq V] [Nonempty V]
    (P : Matrix V V ℝ) (σSq : V → ℝ) :
    paretoSet P σSq = {z | ∃ α ∈ Set.Ioc (0 : ℝ) (alphaStar P σSq),
      ∀ i : V, z i = 1 - α * centralityVec P i * σSq i} := rfl

@[simp, grind =] theorem mem_paretoSet_iff [Fintype V] [DecidableEq V] [Nonempty V]
    {P : Matrix V V ℝ} {σSq : V → ℝ} {z : V → ℝ} :
    z ∈ paretoSet P σSq ↔ ∃ α ∈ Set.Ioc (0 : ℝ) (alphaStar P σSq),
      ∀ i : V, z i = 1 - α * centralityVec P i * σSq i := Iff.rfl

section ParetoLemmas

variable [Fintype V] [DecidableEq V] [Nonempty V] {P : Matrix V V ℝ}
  (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible)
  {σSq : V → ℝ} (hσ : ∀ j, 0 < σSq j)

include hSto hIrr hσ

theorem alphaStar_pos : 0 < alphaStar P σSq := by
  obtain ⟨i₀⟩ := ‹Nonempty V›
  have hpos : 0 < centralityVec P i₀ * σSq i₀ := mul_pos (centralityVec_pos hSto hIrr i₀) (hσ i₀)
  have hsup : 0 < Finset.univ.sup' Finset.univ_nonempty fun i : V ↦ centralityVec P i * σSq i :=
    lt_of_lt_of_le hpos
      (Finset.le_sup' (fun i : V ↦ centralityVec P i * σSq i) (Finset.mem_univ i₀))
  exact inv_pos.mpr hsup

theorem paretoSet_nonempty : (paretoSet P σSq).Nonempty :=
  ⟨fun i ↦ 1 - alphaStar P σSq * centralityVec P i * σSq i, alphaStar P σSq,
    ⟨alphaStar_pos hSto hIrr hσ, le_rfl⟩, fun _ ↦ rfl⟩

theorem paretoSet_subset_interiorCube : paretoSet P σSq ⊆ interiorCube V := by
  rintro z ⟨α, ⟨hα_pos, hα_le⟩, hz⟩
  rw [mem_interiorCube_iff]
  intro i
  have hsup_pos : 0 < Finset.univ.sup' Finset.univ_nonempty
      fun j : V ↦ centralityVec P j * σSq j :=
    lt_of_lt_of_le (mul_pos (centralityVec_pos hSto hIrr i) (hσ i))
      (Finset.le_sup' (fun j : V ↦ centralityVec P j * σSq j) (Finset.mem_univ i))
  have hle_sup : centralityVec P i * σSq i ≤
      Finset.univ.sup' Finset.univ_nonempty fun j : V ↦ centralityVec P j * σSq j :=
    Finset.le_sup' (fun j : V ↦ centralityVec P j * σSq j) (Finset.mem_univ i)
  have hmul_le : α * (centralityVec P i * σSq i) ≤ 1 := calc
    α * (centralityVec P i * σSq i)
        ≤ alphaStar P σSq *
            (Finset.univ.sup' Finset.univ_nonempty fun j : V ↦ centralityVec P j * σSq j) :=
          mul_le_mul hα_le hle_sup (mul_pos (centralityVec_pos hSto hIrr i) (hσ i)).le
            (alphaStar_pos hSto hIrr hσ).le
    _ = 1 := inv_mul_cancel₀ hsup_pos.ne'
  have hmul_pos : 0 < α * centralityVec P i * σSq i :=
    mul_pos (mul_pos hα_pos (centralityVec_pos hSto hIrr i)) (hσ i)
  rw [hz i]
  exact ⟨by linarith, by linarith⟩

theorem paretoSet_subset_selfConfCube : paretoSet P σSq ⊆ selfConfCube V :=
  (paretoSet_subset_interiorCube hSto hIrr hσ).trans interiorCube_subset_selfConfCube

theorem socialPowerVec_eq_optWeights_iff {z : V → ℝ} (hz : z ∈ interiorCube V) :
    socialPowerVec P z = optWeights σSq ↔ z ∈ paretoSet P σSq := by
  have hγ_pos : 0 < gammaScale P z := gammaScale_pos hSto hIrr hz
  have hS_pos : 0 < ∑ j : V, (σSq j)⁻¹ := sum_inv_σSq_pos hσ
  constructor
  · intro heq
    let α : ℝ := (gammaScale P z)⁻¹ * ∑ j : V, (σSq j)⁻¹
    have hα_pos : 0 < α := mul_pos (inv_pos.mpr hγ_pos) hS_pos
    have hz_eq : ∀ i : V, z i = 1 - α * centralityVec P i * σSq i := fun i ↦ by
      have hi := congrFun heq i
      rw [socialPowerVec_def, optWeights_def] at hi
      have h1z : 1 - z i ≠ 0 := sub_ne_zero.mpr (mem_interiorCube_iff.mp hz i).2.ne'
      have hσi : σSq i ≠ 0 := (hσ i).ne'
      have hS_ne : ∑ j : V, (σSq j)⁻¹ ≠ 0 := hS_pos.ne'
      have h1 : 1 - z i = α * centralityVec P i * σSq i := by
        dsimp [α]
        field_simp [hγ_pos.ne', h1z, hσi, hS_ne] at hi ⊢
        linarith
      linarith
    have hsup_pos : 0 < Finset.univ.sup' Finset.univ_nonempty
        fun j : V ↦ centralityVec P j * σSq j := by
      obtain ⟨i₀⟩ := ‹Nonempty V›
      exact lt_of_lt_of_le (mul_pos (centralityVec_pos hSto hIrr i₀) (hσ i₀))
        (Finset.le_sup' (fun j : V ↦ centralityVec P j * σSq j) (Finset.mem_univ i₀))
    have hα_le : α ≤ alphaStar P σSq := by
      rw [alphaStar_def, le_inv_comm₀ hα_pos hsup_pos]
      refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
      have hzi_nn : 0 ≤ z i := (mem_interiorCube_iff.mp hz i).1
      rw [inv_eq_one_div, le_div_iff₀ hα_pos]
      linarith [hz_eq i]
    exact ⟨α, ⟨hα_pos, hα_le⟩, hz_eq⟩
  · rintro ⟨α, ⟨hα_pos, _⟩, hz_eq⟩
    have h1z_eq : ∀ i : V, 1 - z i = α * centralityVec P i * σSq i := fun i ↦ by linarith [hz_eq i]
    have hγ_eq : gammaScale P z = α⁻¹ * ∑ j : V, (σSq j)⁻¹ := by
      rw [gammaScale_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [h1z_eq j]
      have hπj : centralityVec P j ≠ 0 := (centralityVec_pos hSto hIrr j).ne'
      have hσj : σSq j ≠ 0 := (hσ j).ne'
      field_simp [hα_pos.ne', hπj, hσj]
    ext i
    rw [socialPowerVec_def, optWeights_def, hγ_eq, h1z_eq i]
    have hπi : centralityVec P i ≠ 0 := (centralityVec_pos hSto hIrr i).ne'
    have hσi : σSq i ≠ 0 := (hσ i).ne'
    have hS_ne : ∑ j : V, (σSq j)⁻¹ ≠ 0 := hS_pos.ne'
    field_simp [hα_pos.ne', hπi, hσi, hS_ne]

theorem estVariance_eq_minEstVariance_of_mem_paretoSet {z : V → ℝ}
    (hz : z ∈ paretoSet P σSq) (i : V) :
    estVariance P σSq z i = minEstVariance σSq := by
  have hz_int : z ∈ interiorCube V := paretoSet_subset_interiorCube hSto hIrr hσ hz
  rw [estVariance_eq_commonCost P σSq hz_int i, commonCost_eq_sum_socialPowerVec,
    (socialPowerVec_eq_optWeights_iff hSto hIrr hσ hz_int).mpr hz,
    sum_sq_mul_optWeights hσ]

end ParetoLemmas

section NontrivialPareto

variable [Fintype V] [DecidableEq V] [Nontrivial V] {P : Matrix V V ℝ}
  (hSto : P ∈ Matrix.rowStochastic ℝ V) (hIrr : P.IsIrreducible)
  {σSq : V → ℝ} (hσ : ∀ j, 0 < σSq j)

include hSto hIrr hσ

theorem limitMatrix_eq_optWeights_iff {z : V → ℝ} (hz : z ∈ selfConfCube V) :
    limitMatrix P z = Matrix.vecMulVec (fun _ ↦ 1) (optWeights σSq) ↔ z ∈ paretoSet P σSq := by
  constructor
  · intro hH
    have hSe : stubbornSet z = ∅ := by
      by_contra hne
      obtain ⟨s, hs⟩ := Set.nonempty_iff_ne_empty.mpr hne
      obtain ⟨k, hks⟩ := exists_ne s
      have h0 : limitMatrix P z s k = 0 := by
        rw [limitMatrix_apply_of_mem_stubbornSet P hs k, ite_eq_right fun h ↦ hks h.symm]
      have hk : limitMatrix P z s k = optWeights σSq k := by
        rw [hH, Matrix.vecMulVec_apply, one_mul]
      linarith [optWeights_pos hσ k]
    have hz_int : z ∈ interiorCube V :=
      mem_interiorCube_iff_selfConf_and_stubbornSet_empty.mpr ⟨hz, hSe⟩
    rw [← socialPowerVec_eq_optWeights_iff hSto hIrr hσ hz_int]
    ext j
    obtain ⟨i₀⟩ := ‹Nontrivial V›.to_nonempty
    have hij := congrFun (congrFun hH i₀) j
    rw [limitMatrix_eq_vecMulVec_of_stubbornSet_eq_empty P hSe] at hij
    simpa [Matrix.vecMulVec_apply] using hij
  · intro hz_par
    have hz_int : z ∈ interiorCube V := paretoSet_subset_interiorCube hSto hIrr hσ hz_par
    have hSe : stubbornSet z = ∅ :=
      (mem_interiorCube_iff_selfConf_and_stubbornSet_empty.mp hz_int).2
    rw [limitMatrix_eq_vecMulVec_of_stubbornSet_eq_empty P hSe,
      (socialPowerVec_eq_optWeights_iff hSto hIrr hσ hz_int).mpr hz_par]

/-- **Proposition 2**: Under `[Nontrivial V]`, the Pareto frontier `P`
coincides with the segment `Z*`, every point of `Z*` is a strict Nash equilibrium (`Z* ⊆ N*`), and
at every `z ∈ Z*`, the social powers equal `μ^*` and every agent achieves `V_min`. -/
theorem paretoFrontier_eq_paretoSet_and_subset_strictNashEqSet (hAp : P.IsAperiodic) :
    paretoFrontier P σSq = paretoSet P σSq ∧
      paretoSet P σSq ⊆ strictNashEqSet P σSq ∧
      ∀ z ∈ paretoSet P σSq, socialPowerVec P z = optWeights σSq ∧
        commonCost P σSq z = minEstVariance σSq ∧
        ∀ i, estVariance P σSq z i = minEstVariance σSq := by
  have hfront : paretoFrontier P σSq = paretoSet P σSq := by
    ext z
    rw [mem_paretoFrontier_iff, isParetoOptimal_iff]
    constructor
    · rintro ⟨hz_cube, hno⟩
      obtain ⟨zStar, hzStar⟩ := paretoSet_nonempty hSto hIrr hσ
      have hzStar_cube : zStar ∈ selfConfCube V := paretoSet_subset_selfConfCube hSto hIrr hσ hzStar
      have hrow : ∀ i : V, limitMatrix P z i = optWeights σSq := fun i ↦ by
        have hle : minEstVariance σSq ≤ estVariance P σSq z i :=
          minEstVariance_le_estVariance hSto hIrr hAp hσ hz_cube i
        have heq : estVariance P σSq z i = minEstVariance σSq := by
          by_contra hne
          have hlt : minEstVariance σSq < estVariance P σSq z i := lt_of_le_of_ne hle (Ne.symm hne)
          refine hno ⟨zStar, hzStar_cube, fun k ↦ ?_, i, ?_⟩
          · rw [estVariance_eq_minEstVariance_of_mem_paretoSet hSto hIrr hσ hzStar k]
            exact minEstVariance_le_estVariance hSto hIrr hAp hσ hz_cube k
          · rwa [estVariance_eq_minEstVariance_of_mem_paretoSet hSto hIrr hσ hzStar i]
        exact (estVariance_eq_minEstVariance_iff hSto hIrr hAp hσ hz_cube i).mp heq
      have hH : limitMatrix P z = Matrix.vecMulVec (fun _ ↦ 1) (optWeights σSq) := by
        ext i j
        have hij := congrFun (hrow i) j
        simpa [Matrix.vecMulVec_apply] using hij
      exact (limitMatrix_eq_optWeights_iff hSto hIrr hσ hz_cube).mp hH
    · intro hz_par
      refine ⟨paretoSet_subset_selfConfCube hSto hIrr hσ hz_par, ?_⟩
      rintro ⟨zBar, hzBar, _, j, hlt⟩
      have hmin := minEstVariance_le_estVariance hSto hIrr hAp hσ hzBar j
      rw [estVariance_eq_minEstVariance_of_mem_paretoSet hSto hIrr hσ hz_par j] at hlt
      linarith
  have hstrict : paretoSet P σSq ⊆ strictNashEqSet P σSq := by
    intro z hz_par
    rw [mem_strictNashEqSet_iff, isStrictNashEq_iff]
    refine ⟨paretoSet_subset_selfConfCube hSto hIrr hσ hz_par, fun i zBar_i hzBar hne ↦ ?_⟩
    let zBar : V → ℝ := Function.update z i zBar_i
    have hz_int : z ∈ interiorCube V := paretoSet_subset_interiorCube hSto hIrr hσ hz_par
    have hzBar_cube : zBar ∈ selfConfCube V := mem_selfConfCube_iff.mpr fun j ↦ by
      by_cases hj : j = i
      · subst hj; simpa [zBar] using hzBar
      · simp [zBar, hj, (mem_interiorCube_iff.mp hz_int j).1,
          (mem_interiorCube_iff.mp hz_int j).2.le]
    have hle : estVariance P σSq z i ≤ estVariance P σSq zBar i := by
      rw [estVariance_eq_minEstVariance_of_mem_paretoSet hSto hIrr hσ hz_par i]
      exact minEstVariance_le_estVariance hSto hIrr hAp hσ hzBar_cube i
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    rw [estVariance_eq_minEstVariance_of_mem_paretoSet hSto hIrr hσ hz_par i] at heq
    have hrow : limitMatrix P zBar i = optWeights σSq :=
      (estVariance_eq_minEstVariance_iff hSto hIrr hAp hσ hzBar_cube i).mp heq.symm
    by_cases h1 : zBar_i = 1
    · have hiS : i ∈ stubbornSet zBar := by simp [zBar, mem_stubbornSet_iff, h1]
      obtain ⟨k, hki⟩ := exists_ne i
      have h0 : limitMatrix P zBar i k = 0 := by
        rw [limitMatrix_apply_of_mem_stubbornSet P hiS k, ite_eq_right fun h ↦ hki h.symm]
      have hk := congrFun hrow k
      linarith [optWeights_pos hσ k]
    · have hzBar_int : zBar ∈ interiorCube V := mem_interiorCube_iff.mpr fun j ↦ by
        by_cases hj : j = i
        · subst hj
          exact ⟨by simpa [zBar] using hzBar.1,
            by simpa [zBar] using lt_of_le_of_ne hzBar.2 h1⟩
        · simpa [zBar, hj] using mem_interiorCube_iff.mp hz_int j
      have hSe : stubbornSet zBar = ∅ :=
        (mem_interiorCube_iff_selfConf_and_stubbornSet_empty.mp hzBar_int).2
      have hsp : socialPowerVec P zBar = optWeights σSq := by
        ext j
        have hj := congrFun hrow j
        rw [limitMatrix_eq_vecMulVec_of_stubbornSet_eq_empty P hSe] at hj
        simpa [Matrix.vecMulVec_apply] using hj
      have hzBar_par : zBar ∈ paretoSet P σSq :=
        (socialPowerVec_eq_optWeights_iff hSto hIrr hσ hzBar_int).mp hsp
      obtain ⟨α, _, hz_eq⟩ := hz_par
      obtain ⟨αBar, _, hzBar_eq⟩ := hzBar_par
      obtain ⟨k, hki⟩ := exists_ne i
      have hzk : zBar k = z k := by simp [zBar, hki]
      rw [hzBar_eq k, hz_eq k] at hzk
      have hπσ_ne : centralityVec P k * σSq k ≠ 0 :=
        (mul_pos (centralityVec_pos hSto hIrr k) (hσ k)).ne'
      have hα_eq : αBar = α := by
        have hdiff : (αBar - α) * (centralityVec P k * σSq k) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hπσ_ne)
      have hzi : zBar_i = zBar i := by simp [zBar]
      rw [hzi, hzBar_eq i, hz_eq i, hα_eq] at hne
      exact hne rfl
  refine ⟨hfront, hstrict, fun z hz ↦ ?_⟩
  have hz_int : z ∈ interiorCube V := paretoSet_subset_interiorCube hSto hIrr hσ hz
  have hsp : socialPowerVec P z = optWeights σSq :=
    (socialPowerVec_eq_optWeights_iff hSto hIrr hσ hz_int).mpr hz
  have hV : commonCost P σSq z = minEstVariance σSq := by
    rw [commonCost_eq_sum_socialPowerVec, hsp, sum_sq_mul_optWeights hσ]
  exact ⟨hsp, hV, estVariance_eq_minEstVariance_of_mem_paretoSet hSto hIrr hσ hz⟩

end NontrivialPareto

end ParetoCharacterization

end Papers.arxiv_2506_18195
