module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lasse Leskelä, Maximilien Dreveton,
   "Robust estimation of a Markov chain transition matrix from multiple sample paths",
   arXiv:2506.20325v2, https://arxiv.org/abs/2506.20325v2, DOI: https://doi.org/10.1111/stan.70023
   (Statistica Neerlandica 80(1):e70023, 2026). Original paper copyright (c) 2026 The Author(s).
   Statistica Neerlandica published by John Wiley & Sons Ltd on behalf of Netherlands Society for
   Statistics and Operations Research; licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Martingale.Basic
public import Papers.arxiv_2506_20325.Defs

import PaperLib.Probability.Martingale.MatrixFreedman
import Papers.arxiv_2506_20325.Technical

/-!
# Martingale Concentration of Empirical Transition Frequencies

This module establishes the column-stacked vector martingale representation, predictable quadratic
variation identities, Euclidean spectral-norm bounds, and Freedman–Tropp concentration inequality
for empirical Markov transition frequencies across a heterogeneous ensemble of independent sample
paths under standard Lean axioms.

Given an $M \times (T + 1)$ random array $X$ whose rows are independent Markov chains with
row-stochastic transition matrices $(P_m)_{m=1}^M$, vectorizing $X$ column-by-column via
$(m, t) \mapsto m + M t$ produces a filtration $(\mathcal{F}_k)_{k \ge 0}$ under which the centered
transition indicators out of a fixed state $i \in \Omega$ form a $\mathbb{R}^\Omega$-valued
martingale difference sequence bounded in Euclidean norm by $\sqrt{2}$. Evaluating the scalar and
matrix predictable quadratic variations explicitly and applying the vector Freedman inequality on
the canonical finite-horizon ensemble path space yields exponential concentration of row $i$ of the
empirical transition matrix $\hat{P}$ around the visit-weighted ensemble mean $\tilde{P}$ on any
state-visit interval $[s_1, s_2]$.

## Main declarations

* **Column-stacked indexing, filtration, and cumulative process**:
  `colIndexEquiv`, `colFiltration`, `colIncrement`, `colCumProcess`, `colCumProcess_terminal_eq`.
* **Martingale property and bounded increments**:
  `stronglyMeasurable_colIncrement`, `norm_colIncrement_le_sqrt_two`,
  `ae_norm_colIncrement_le_sqrt_two`, `condExp_colIncrement_ae_eq_zero`,
  `martingale_colCumProcess`.
* **Predictable quadratic variation formulas and spectral bounds**:
  `colQuadVarCol`, `colQuadVarRow`, `colQuadVarCol_ae_eq`, `colQuadVarRow_ae_eq`,
  `colQuadVarCol_ae_nonneg`, `colQuadVarCol_ae_le_stateCount`,
  `norm_colQuadVarRow_ae_le_sqrt_two_mul_stateCount`,
  `max_quadVar_ae_le_sqrt_two_mul_stateCount`.
* **Empirical transition-row concentration**:
  `transition_frequency_l2_concentration`, `transition_frequency_concentration`.

## Source correspondence

In `Paper-2025-12-04-Revision1-Submitted.tex` (`arXiv:2506.20325v2`):
* `\label{sec:ConcentrationTransitionFrequencies}`: `colIndexEquiv`, `colFiltration`,
  `colIncrement`, `colCumProcess`, `colCumProcess_terminal_eq`.
* `\label{the:Martingale}`:
  `stronglyMeasurable_colIncrement`, `norm_colIncrement_le_sqrt_two`,
  `ae_norm_colIncrement_le_sqrt_two`, `condExp_colIncrement_ae_eq_zero`,
  `martingale_colCumProcess`.
* `\label{the:QV}`:
  `colQuadVarCol`, `colQuadVarRow`, `colQuadVarCol_ae_eq`, `colQuadVarRow_ae_eq`,
  `colQuadVarCol_ae_nonneg`, `colQuadVarCol_ae_le_stateCount`,
  `norm_colQuadVarRow_ae_le_sqrt_two_mul_stateCount`,
  `max_quadVar_ae_le_sqrt_two_mul_stateCount`.
* `\label{the:TransitionFrequencies}`:
  `transition_frequency_l2_concentration`, `transition_frequency_concentration`.

## Formalization Notes

None.
-/

public section

open Finset MeasureTheory Matrix ProbabilityTheory
open scoped BigOperators ENNReal NNReal Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2506_20325

/-! ### Part 1: Column-Stacked Indexing, Filtration, and Increments -/

section ColumnIndexingAndProcess

/-- Column-major bijection $(m, t) \mapsto m + M t$ between $\mathrm{Fin}\, M \times
\mathrm{Fin}\, (T + 1)$ and $\mathrm{Fin}\, (M (T + 1))$, stacking the columns of an
$M \times (T + 1)$ trajectory array on top of each other. -/
def colIndexEquiv (M T : ℕ) : Fin M × Fin (T + 1) ≃ Fin (M * (T + 1)) where
  toFun p := ⟨p.1.1 + M * p.2.1, by
    calc p.1.1 + M * p.2.1
        < M + M * p.2.1 := Nat.add_lt_add_right p.1.isLt _
      _ = M * (p.2.1 + 1) := by ring
      _ ≤ M * (T + 1) := Nat.mul_le_mul_left M (Nat.succ_le_of_lt p.2.isLt)⟩
  invFun q :=
    have hM : 0 < M := Nat.pos_of_ne_zero fun h ↦ by have hq := q.isLt; simp [h] at hq
    (⟨q.1 % M, Nat.mod_lt q.1 hM⟩,
      ⟨q.1 / M, (Nat.div_lt_iff_lt_mul hM).mpr (q.isLt.trans_eq (Nat.mul_comm M (T + 1)))⟩)
  left_inv := fun ⟨m, t⟩ ↦ by
    have hM : 0 < M := m.pos
    ext <;> dsimp only
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt m.isLt]
    · rw [Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt m.isLt, Nat.zero_add]
  right_inv q := by
    ext; dsimp only
    rw [Nat.add_comm, Nat.div_add_mod]

@[simp, grind =]
lemma colIndexEquiv_apply_coe (M T : ℕ) (p : Fin M × Fin (T + 1)) :
    (colIndexEquiv M T p : ℕ) = p.1.1 + M * p.2.1 := by rfl

@[simp, grind =]
lemma colIndexEquiv_symm_fst_coe (M T : ℕ) (q : Fin (M * (T + 1))) :
    ((colIndexEquiv M T).symm q).1.1 = q.1 % M := by rfl

@[simp, grind =]
lemma colIndexEquiv_symm_snd_coe (M T : ℕ) (q : Fin (M * (T + 1))) :
    ((colIndexEquiv M T).symm q).2.1 = q.1 / M := by rfl

private lemma colIndexEquiv_castSucc_lt_succ {M T : ℕ} (m : Fin M) (t' : Fin T) :
    (colIndexEquiv M T (m, t'.castSucc)).1 < (colIndexEquiv M T (m, t'.succ)).1 := by
  simp only [colIndexEquiv_apply_coe, Fin.val_castSucc, Fin.val_succ]
  have hM : 0 < M := m.pos
  calc m.1 + M * t'.1 < m.1 + (M * t'.1 + M) := by omega
    _ = m.1 + M * (t'.1 + 1) := by ring

private lemma snd_le_of_colIndexEquiv_lt_succ {M T : ℕ} {m : Fin M} {s : Fin (T + 1)} {t' : Fin T}
    (h : (colIndexEquiv M T (m, s)).1 < (colIndexEquiv M T (m, t'.succ)).1) :
    s.1 < t'.1 + 1 := by
  simp only [colIndexEquiv_apply_coe, Fin.val_succ] at h
  have hmul : M * s.1 < M * (t'.1 + 1) := by omega
  exact (Nat.mul_lt_mul_left m.pos).mp hmul

private def colPrefixProj {Ω E : Type*} {M T : ℕ} (X : E → Fin M → Fin (T + 1) → Ω) (k : ℕ)
    (e : E) (idx : {q : Fin (M * (T + 1)) // q.1 < k}) : Ω :=
  let (m, t) := (colIndexEquiv M T).symm idx.1
  X e m t

private lemma measurable_colPrefixProj {Ω E : Type*} [MeasurableSpace Ω] {mE : MeasurableSpace E}
    {M T : ℕ} {X : E → Fin M → Fin (T + 1) → Ω} (hX : Measurable X) (k : ℕ) :
    Measurable (colPrefixProj X k) := by
  refine measurable_pi_iff.mpr fun idx ↦ ?_
  dsimp only [colPrefixProj]
  exact (measurable_pi_apply _).comp ((measurable_pi_apply _).comp hX)

/-- Natural filtration $(\mathcal{F}_k)_{k \in \mathbb{N}}$ of the column-vectorized array
$\mathrm{vec}(X)$, where $\mathcal{F}_k$ is generated by the first $\min(k, M(T+1))$ entries of
$\mathrm{vec}(X)$. -/
def colFiltration {Ω : Type*} {E : Type*} [MeasurableSpace Ω] {mE : MeasurableSpace E}
    {M T : ℕ} (X : E → Fin M → Fin (T + 1) → Ω) (hX : Measurable X) : Filtration ℕ mE where
  seq k := MeasurableSpace.comap
    (fun e (idx : {q : Fin (M * (T + 1)) // q.1 < k}) ↦
      let (m, t) := (colIndexEquiv M T).symm idx.1; X e m t) inferInstance
  mono' := by
    intro j k hjk
    let res : ({q : Fin (M * (T + 1)) // q.1 < k} → Ω) →
        ({q : Fin (M * (T + 1)) // q.1 < j} → Ω) :=
      fun u idx ↦ u ⟨idx.1, lt_of_lt_of_le idx.2 hjk⟩
    have hres : Measurable res := measurable_pi_iff.mpr fun idx ↦
      measurable_pi_apply (⟨idx.1, lt_of_lt_of_le idx.2 hjk⟩ : {q : Fin (M * (T + 1)) // q.1 < k})
    change MeasurableSpace.comap (res ∘ colPrefixProj X k) inferInstance ≤
      MeasurableSpace.comap (colPrefixProj X k) inferInstance
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hres.comap_le
  le' k := (measurable_colPrefixProj hX k).comap_le

lemma colFiltration_def {Ω : Type*} {E : Type*} [MeasurableSpace Ω] {mE : MeasurableSpace E}
    {M T : ℕ} (X : E → Fin M → Fin (T + 1) → Ω) (hX : Measurable X) (k : ℕ) :
    (colFiltration X hX) k = MeasurableSpace.comap
      (fun e (idx : {q : Fin (M * (T + 1)) // q.1 < k}) ↦
        let (m, t) := (colIndexEquiv M T).symm idx.1; X e m t) inferInstance := by rfl

@[simp]
lemma colFiltration_zero {Ω : Type*} {E : Type*} [MeasurableSpace Ω] {mE : MeasurableSpace E}
    {M T : ℕ} (X : E → Fin M → Fin (T + 1) → Ω) (hX : Measurable X) :
    (colFiltration X hX) 0 = ⊥ := by
  rw [eq_bot_iff]
  rintro s ⟨B, _, rfl⟩
  have hsub : Subsingleton ({q : Fin (M * (T + 1)) // q.1 < 0} → Ω) :=
    ⟨fun f g ↦ funext fun idx ↦ absurd idx.2 (Nat.not_lt_zero _)⟩
  by_cases hne : B.Nonempty
  · obtain ⟨y₀, hy₀⟩ := hne
    have hB : B = Set.univ := Set.eq_univ_of_forall fun y ↦ Subsingleton.elim y y₀ ▸ hy₀
    rw [hB, Set.preimage_univ]
    exact @MeasurableSet.univ E ⊥
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.preimage_empty]
    exact @MeasurableSet.empty E ⊥

/-- Column-stacked centered transition increment $\bar{U}_{k,i,:} \in \mathbb{R}^\Omega$ out of
state $i$ at step $k$: equal to $0$ when $k \ge M(T + 1)$ or when $k$ corresponds to $t = 0$, and
equal to $\mathbf{1}(X_{m,t-1} = i)(\mathbf{1}(X_{m,t} = \cdot) - P_{m,i,\cdot})$ when
$k = m + M t$ with $t \ge 1$. -/
noncomputable def colIncrement {Ω : Type*} {E : Type*} {M T : ℕ}
    (P_ens : Fin M → Matrix Ω Ω ℝ) (X : E → Fin M → Fin (T + 1) → Ω)
    (i : Ω) (k : ℕ) (e : E) : EuclideanSpace ℝ Ω :=
  if hk : k < M * (T + 1) then
    let mt := (colIndexEquiv M T).symm ⟨k, hk⟩
    Fin.cases 0 (fun t' ↦ WithLp.toLp 2 fun j ↦
      ({i} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) (X e mt.1 t'.castSucc) *
        (({j} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) (X e mt.1 t'.succ) -
          P_ens mt.1 i j)) mt.2
  else 0

lemma colIncrement_def {Ω : Type*} {E : Type*} {M T : ℕ}
    (P_ens : Fin M → Matrix Ω Ω ℝ) (X : E → Fin M → Fin (T + 1) → Ω)
    (i : Ω) (k : ℕ) (e : E) :
    colIncrement P_ens X i k e =
      if hk : k < M * (T + 1) then
        let mt := (colIndexEquiv M T).symm ⟨k, hk⟩
        Fin.cases 0 (fun t' ↦ WithLp.toLp 2 fun j ↦
          ({i} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) (X e mt.1 t'.castSucc) *
            (({j} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) (X e mt.1 t'.succ) -
              P_ens mt.1 i j)) mt.2
      else 0 := by rfl

lemma colIncrement_of_ge {Ω : Type*} {E : Type*} {M T : ℕ}
    (P_ens : Fin M → Matrix Ω Ω ℝ) (X : E → Fin M → Fin (T + 1) → Ω)
    (i : Ω) {k : ℕ} (hk : M * (T + 1) ≤ k) (e : E) :
    colIncrement P_ens X i k e = 0 := by
  rw [colIncrement_def]; split_ifs with hk'
  · exact absurd hk' (not_lt.mpr hk)
  · rfl

lemma colIncrement_colIndexEquiv_zero {Ω : Type*} {E : Type*} {M T : ℕ}
    (P_ens : Fin M → Matrix Ω Ω ℝ) (X : E → Fin M → Fin (T + 1) → Ω)
    (i : Ω) (m : Fin M) (e : E) :
    colIncrement P_ens X i (colIndexEquiv M T (m, 0)).1 e = 0 := by
  let q := colIndexEquiv M T (m, 0)
  have hsymm : (colIndexEquiv M T).symm ⟨q.1, q.2⟩ = (m, 0) :=
    (colIndexEquiv M T).symm_apply_apply (m, 0)
  rw [colIncrement_def, dite_eq_left_of_eq_true (eq_true q.2)]
  simp only [q, hsymm, Fin.cases_zero]

lemma colIncrement_colIndexEquiv_succ {Ω : Type*} {E : Type*} {M T : ℕ}
    (P_ens : Fin M → Matrix Ω Ω ℝ) (X : E → Fin M → Fin (T + 1) → Ω)
    (i : Ω) (m : Fin M) (t' : Fin T) (e : E) :
    colIncrement P_ens X i (colIndexEquiv M T (m, t'.succ)).1 e =
      WithLp.toLp 2 fun j ↦
        ({i} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) (X e m t'.castSucc) *
          (({j} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) (X e m t'.succ) - P_ens m i j) := by
  let q := colIndexEquiv M T (m, t'.succ)
  have hsymm : (colIndexEquiv M T).symm ⟨q.1, q.2⟩ = (m, t'.succ) :=
    (colIndexEquiv M T).symm_apply_apply (m, t'.succ)
  rw [colIncrement_def, dite_eq_left_of_eq_true (eq_true q.2)]
  simp only [q, hsymm, Fin.cases_succ]

/-- Cumulative column-stacked process $\bar{V}_{k,i,:} = \sum_{k' < k} \bar{U}_{k',i,:}$ in
$\mathbb{R}^\Omega$. -/
noncomputable def colCumProcess {Ω : Type*} {E : Type*} {M T : ℕ}
    (P_ens : Fin M → Matrix Ω Ω ℝ) (X : E → Fin M → Fin (T + 1) → Ω)
    (i : Ω) (k : ℕ) (e : E) : EuclideanSpace ℝ Ω :=
  ∑ k' ∈ Finset.range k, colIncrement P_ens X i k' e

lemma colCumProcess_def {Ω : Type*} {E : Type*} {M T : ℕ}
    (P_ens : Fin M → Matrix Ω Ω ℝ) (X : E → Fin M → Fin (T + 1) → Ω)
    (i : Ω) (k : ℕ) (e : E) :
    colCumProcess P_ens X i k e = ∑ k' ∈ Finset.range k, colIncrement P_ens X i k' e := by rfl

@[simp, grind =]
lemma colCumProcess_zero {Ω : Type*} {E : Type*} {M T : ℕ}
    (P_ens : Fin M → Matrix Ω Ω ℝ) (X : E → Fin M → Fin (T + 1) → Ω)
    (i : Ω) (e : E) :
    colCumProcess P_ens X i 0 e = 0 := by
  simp [colCumProcess_def]

@[simp, grind =]
lemma colCumProcess_succ {Ω : Type*} {E : Type*} {M T : ℕ}
    (P_ens : Fin M → Matrix Ω Ω ℝ) (X : E → Fin M → Fin (T + 1) → Ω)
    (i : Ω) (k : ℕ) (e : E) :
    colCumProcess P_ens X i (k + 1) e =
      colCumProcess P_ens X i k e + colIncrement P_ens X i k e := by
  rw [colCumProcess_def, Finset.sum_range_succ, ← colCumProcess_def]

/-- Terminal identity $\bar{V}_{M(T+1),i,j} = N_{i,j} - N_i \tilde{P}_{i,j}$ relating the full
column-stacked sum to the empirical transition count and visit-weighted mean transition matrix. -/
theorem colCumProcess_terminal_eq {Ω : Type*} [Fintype Ω] {E : Type*} {M T : ℕ}
    (P_ens : Fin M → Matrix Ω Ω ℝ) (X : E → Fin M → Fin (T + 1) → Ω)
    (i j : Ω) (e : E) :
    (colCumProcess P_ens X i (M * (T + 1)) e).ofLp j =
      (transitionCount (X e) i j : ℝ) -
        (stateCount (X e) i : ℝ) * meanTransitionMatrix P_ens (X e) i j := by
  rw [colCumProcess_def, WithLp.ofLp_sum, Finset.sum_apply, ← Fin.sum_univ_eq_sum_range,
    ← (colIndexEquiv M T).sum_comp, Fintype.sum_prod_type]
  have hrow : ∀ m : Fin M,
      (∑ t : Fin (T + 1), (colIncrement P_ens X i (colIndexEquiv M T (m, t)).1 e).ofLp j) =
        (rowTransitionCount (X e) m i j : ℝ) - (rowStateCount (X e) m i : ℝ) * P_ens m i j := by
    intro m
    rw [Fin.sum_univ_succ, colIncrement_colIndexEquiv_zero, WithLp.ofLp_zero, Pi.zero_apply,
      zero_add]
    have hsucc_apply : ∀ t' : Fin T,
        (colIncrement P_ens X i (colIndexEquiv M T (m, t'.succ)).1 e).ofLp j =
          ({i} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) (X e m t'.castSucc) *
            (({j} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) (X e m t'.succ) - P_ens m i j) := by
      intro t'; rw [colIncrement_colIndexEquiv_succ]
    simp_rw [hsucc_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← cast_rowTransitionCount_eq_sum_indicator, ← cast_rowStateCount_eq_sum_indicator]
  simp_rw [hrow, Finset.sum_sub_distrib, ← cast_transitionCount,
    ← stateCount_mul_meanTransitionMatrix_apply]

end ColumnIndexingAndProcess

/-! ### Part 2: Finite-Path Marginalization and Martingale Property -/

section MartingaleProperty

private lemma ensemblePathLaw_real_singleton {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {M T : ℕ} {μ_ens : Fin M → Ω → ℝ}
    {P_ens : Fin M → Matrix Ω Ω ℝ} (hμ : ∀ m, IsProbDist (μ_ens m))
    (hP : ∀ m, IsStochasticMatrix (P_ens m)) (x : Fin M → Fin (T + 1) → Ω) :
    (ensemblePathLaw μ_ens P_ens T).real {x} =
      ∏ m : Fin M, markovPathWeight (μ_ens m) (P_ens m) (x m) := by
  have : ∀ m, IsProbabilityMeasure (markovPathLaw (μ_ens m) (P_ens m) T) :=
    fun m ↦ isProbabilityMeasure_markovPathLaw (hμ m) (hP m) T
  have hset : ({x} : Set (Fin M → Fin (T + 1) → Ω)) = Set.univ.pi fun m ↦ {x m} := by
    ext y; simp [Set.mem_pi, funext_iff]
  rw [Measure.real, hset, ensemblePathLaw_def, Measure.pi_pi]
  simp_rw [markovPathLaw_singleton]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun m _ ↦ markovPathWeight_nonneg (hμ m) (hP m) (x m)),
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun m _ ↦
      markovPathWeight_nonneg (hμ m) (hP m) (x m))]

private lemma integrable_comp_array {Ω E F : Type*} [Finite Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [MeasurableSpace E] {P₀ : Measure E} [IsFiniteMeasure P₀]
    [NormedAddCommGroup F] {M T : ℕ} {X : E → Fin M → Fin (T + 1) → Ω} (hX : Measurable X)
    (H : (Fin M → Fin (T + 1) → Ω) → F) :
    Integrable (fun e ↦ H (X e)) P₀ := by
  cases nonempty_fintype Ω
  have hsm : StronglyMeasurable (fun e ↦ H (X e)) :=
    (StronglyMeasurable.of_discrete (f := H)).comp_measurable hX
  refine Integrable.of_bound hsm.aestronglyMeasurable
    (∑ x : Fin M → Fin (T + 1) → Ω, ‖H x‖) (ae_of_all _ fun e ↦ ?_)
  exact Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ (X e))

private lemma setIntegral_preimage_eq_sum_ensemble {Ω E F : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [MeasurableSpace E] {P₀ : Measure E}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {M T : ℕ}
    {X : E → Fin M → Fin (T + 1) → Ω} {μ_ens : Fin M → Ω → ℝ} {P_ens : Fin M → Matrix Ω Ω ℝ}
    (hIndep : ProbabilityTheory.iIndepFun (fun m e ↦ X e m) P₀)
    (hμ : ∀ m, IsProbDist (μ_ens m)) (hP : ∀ m, IsStochasticMatrix (P_ens m))
    (hRow : ∀ m, IsMarkovChainRow P₀ (fun e ↦ X e m) (μ_ens m) (P_ens m))
    (A : Set (Fin M → Fin (T + 1) → Ω)) (H : (Fin M → Fin (T + 1) → Ω) → F) :
    ∫ e in X ⁻¹' A, H (X e) ∂P₀ =
      ∑ x : Fin M → Fin (T + 1) → Ω,
        (∏ m : Fin M, markovPathWeight (μ_ens m) (P_ens m) (x m)) • A.indicator H x := by
  obtain ⟨hX_meas, hX_map⟩ := map_eq_ensemblePathLaw hIndep hRow
  have : IsProbabilityMeasure (ensemblePathLaw μ_ens P_ens T) :=
    isProbabilityMeasure_ensemblePathLaw hμ hP T
  have hA_meas : MeasurableSet (X ⁻¹' A) := MeasurableSet.of_discrete.preimage hX_meas
  rw [← integral_indicator hA_meas]
  have hind : (X ⁻¹' A).indicator (fun e ↦ H (X e)) = fun e ↦ A.indicator H (X e) := by
    ext e; by_cases hx : X e ∈ A <;> simp [hx]
  rw [hind, ← integral_map hX_meas.aemeasurable
    (StronglyMeasurable.of_discrete (f := A.indicator H)).aestronglyMeasurable,
    hX_map, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [ensemblePathLaw_real_singleton hμ hP x]

private lemma markovPathWeight_snoc {Ω : Type*} (μ : Ω → ℝ) (P : Matrix Ω Ω ℝ) {n : ℕ}
    (q : Fin (n + 1) → Ω) (z : Ω) :
    markovPathWeight μ P (Fin.snoc q z) = markovPathWeight μ P q * P (q (Fin.last n)) z := by
  simp only [markovPathWeight_def]
  have h0 : (Fin.snoc q z : Fin (n + 2) → Ω) 0 = q 0 := by
    rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
  rw [h0, Fin.prod_univ_castSucc, mul_assoc]
  congr 2
  · refine Finset.prod_congr rfl fun s _ ↦ ?_
    rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
  · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]

private lemma sum_markovPathWeight_step {Ω F : Type*} [Fintype Ω] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (μ : Ω → ℝ) {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P)
    {t₀ : ℕ} (ψ : (Fin (t₀ + 1) → Ω) → Ω → F) :
    ∀ {T : ℕ} (ht : t₀ + 1 ≤ T),
      (∑ p : Fin (T + 1) → Ω, markovPathWeight μ P p •
          ψ (fun s : Fin (t₀ + 1) ↦ p ⟨s.1, by omega⟩) (p ⟨t₀ + 1, by omega⟩)) =
        ∑ u : Fin (t₀ + 1) → Ω, markovPathWeight μ P u •
          ∑ z : Ω, P (u (Fin.last t₀)) z • ψ u z := by
  intro T ht
  induction T, ht using Nat.le_induction with
  | base =>
    rw [← (Fin.snocEquiv (fun _ : Fin (t₀ + 2) ↦ Ω)).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    dsimp only [Fin.snocEquiv, Equiv.coe_fn_mk]
    have hu : (fun s : Fin (t₀ + 1) ↦ (Fin.snoc u z : Fin (t₀ + 2) → Ω) ⟨s.1, by omega⟩) = u := by
      funext s
      change (Fin.snoc u z : Fin (t₀ + 2) → Ω) s.castSucc = u s
      rw [Fin.snoc_castSucc]
    have hz : (Fin.snoc u z : Fin (t₀ + 2) → Ω) ⟨t₀ + 1, by omega⟩ = z := by
      change (Fin.snoc u z : Fin (t₀ + 2) → Ω) (Fin.last (t₀ + 1)) = z
      rw [Fin.snoc_last]
    rw [markovPathWeight_snoc, mul_smul, hu, hz]
  | succ n hn ih =>
    rw [← (Fin.snocEquiv (fun _ : Fin (n + 2) ↦ Ω)).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    have hcollapse : ∀ q : Fin (n + 1) → Ω,
        (∑ w : Ω, markovPathWeight μ P (Fin.snoc q w) •
            ψ (fun s : Fin (t₀ + 1) ↦ (Fin.snoc q w : Fin (n + 2) → Ω) ⟨s.1, by omega⟩)
              ((Fin.snoc q w : Fin (n + 2) → Ω) ⟨t₀ + 1, by omega⟩)) =
          markovPathWeight μ P q •
            ψ (fun s : Fin (t₀ + 1) ↦ q ⟨s.1, by omega⟩) (q ⟨t₀ + 1, by omega⟩) := by
      intro q
      have harg1 : ∀ w : Ω,
          (fun s : Fin (t₀ + 1) ↦ (Fin.snoc q w : Fin (n + 2) → Ω) ⟨s.1, by omega⟩) =
            fun s : Fin (t₀ + 1) ↦ q ⟨s.1, by omega⟩ := fun w ↦ by
        funext s
        let idx : Fin (n + 1) := ⟨s.1, by omega⟩
        change (Fin.snoc q w : Fin (n + 2) → Ω) idx.castSucc = q idx
        rw [Fin.snoc_castSucc]
      have harg2 : ∀ w : Ω,
          (Fin.snoc q w : Fin (n + 2) → Ω) ⟨t₀ + 1, by omega⟩ = q ⟨t₀ + 1, by omega⟩ := fun w ↦ by
        let idx : Fin (n + 1) := ⟨t₀ + 1, by omega⟩
        change (Fin.snoc q w : Fin (n + 2) → Ω) idx.castSucc = q idx
        rw [Fin.snoc_castSucc]
      simp_rw [harg1, harg2, markovPathWeight_snoc, ← Finset.sum_smul, ← Finset.mul_sum,
        hP.row_sum, mul_one]
    dsimp only [Fin.snocEquiv, Equiv.coe_fn_mk]
    simp_rw [hcollapse]
    exact ih

private lemma sum_markovPathWeight_cond_eq {Ω F : Type*} [Fintype Ω] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (μ : Ω → ℝ) {P : Matrix Ω Ω ℝ} (hP : IsStochasticMatrix P)
    {T : ℕ} (t' : Fin T) (θ : (Fin (t'.1 + 1) → Ω) → Ω → F) :
    (∑ p : Fin (T + 1) → Ω, markovPathWeight μ P p •
        θ (fun s : Fin (t'.1 + 1) ↦ p ⟨s.1, by omega⟩) (p t'.succ)) =
      ∑ p : Fin (T + 1) → Ω, markovPathWeight μ P p •
        ∑ z : Ω, P (p t'.castSucc) z •
          θ (fun s : Fin (t'.1 + 1) ↦ p ⟨s.1, by omega⟩) z := by
  have ht : t'.1 + 1 ≤ T := Nat.succ_le_of_lt t'.isLt
  have h1 := sum_markovPathWeight_step μ hP θ ht
  have h2 := sum_markovPathWeight_step μ hP
    (fun u (_ : Ω) ↦ ∑ z : Ω, P (u (Fin.last t'.1)) z • θ u z) ht
  have hsucc : ∀ p : Fin (T + 1) → Ω, p ⟨t'.1 + 1, by omega⟩ = p t'.succ := fun _ ↦ rfl
  have hlast : ∀ p : Fin (T + 1) → Ω,
      (fun s : Fin (t'.1 + 1) ↦ p ⟨s.1, by omega⟩) (Fin.last t'.1) = p t'.castSucc := fun _ ↦ rfl
  simp_rw [← hsucc]
  rw [h1]
  symm
  simp_rw [← hlast]
  rw [h2]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_smul, hP.row_sum, one_smul]

/-- Master conditional-expectation formula at column step $k = m_0 + M (t' + 1)$: for any
two-step observable $\varphi(X_{m_0, t'}, X_{m_0, t' + 1})$ taking values in a real Banach space,
conditioning on $\mathcal{F}_k$ integrates out $X_{m_0, t' + 1}$ against row $X_{m_0, t'}$ of
$P_{m_0}$. -/
private theorem condExp_colStep_ae_eq {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {E : Type*} {mE : MeasurableSpace E} {P₀ : Measure E}
    [IsProbabilityMeasure P₀] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {M T : ℕ} {X : E → Fin M → Fin (T + 1) → Ω} (hX : Measurable X)
    {P_ens : Fin M → Matrix Ω Ω ℝ}
    (hIndep : ProbabilityTheory.iIndepFun (fun m e ↦ X e m) P₀)
    (hP : ∀ m, IsStochasticMatrix (P_ens m))
    (hMC : ∀ m, IsMarkovChain P₀ (fun e ↦ X e m) (P_ens m))
    (m₀ : Fin M) (t' : Fin T) (φ : Ω → Ω → F) :
    P₀[fun e ↦ φ (X e m₀ t'.castSucc) (X e m₀ t'.succ) |
        (colFiltration X hX) (colIndexEquiv M T (m₀, t'.succ)).1] =ᵐ[P₀]
      fun e ↦ ∑ z : Ω, P_ens m₀ (X e m₀ t'.castSucc) z • φ (X e m₀ t'.castSucc) z := by
  let k : ℕ := (colIndexEquiv M T (m₀, t'.succ)).1
  let f : E → F := fun e ↦ φ (X e m₀ t'.castSucc) (X e m₀ t'.succ)
  let g : E → F := fun e ↦ ∑ z : Ω, P_ens m₀ (X e m₀ t'.castSucc) z • φ (X e m₀ t'.castSucc) z
  let q₀ : {q : Fin (M * (T + 1)) // q.1 < k} :=
    ⟨colIndexEquiv M T (m₀, t'.castSucc), colIndexEquiv_castSucc_lt_succ m₀ t'⟩
  have hproj_q₀ : ∀ e : E, colPrefixProj X k e q₀ = X e m₀ t'.castSucc := fun e ↦ by
    dsimp only [colPrefixProj, q₀]
    rw [(colIndexEquiv M T).symm_apply_apply]
  have hg_sm : StronglyMeasurable[(colFiltration X hX) k] g := by
    have hg_eq : g = (fun u : {q : Fin (M * (T + 1)) // q.1 < k} → Ω ↦
        ∑ z : Ω, P_ens m₀ (u q₀) z • φ (u q₀) z) ∘ colPrefixProj X k := by
      ext e; simp only [Function.comp_apply, hproj_q₀, g]
    rw [hg_eq]
    exact StronglyMeasurable.of_discrete.comp_measurable (comap_measurable _)
  have hf_int : Integrable f P₀ :=
    integrable_comp_array hX (fun x ↦ φ (x m₀ t'.castSucc) (x m₀ t'.succ))
  have hg_int : Integrable g P₀ :=
    integrable_comp_array hX
      (fun x ↦ ∑ z : Ω, P_ens m₀ (x m₀ t'.castSucc) z • φ (x m₀ t'.castSucc) z)
  have hm_le : (colFiltration X hX) k ≤ mE := (colFiltration X hX).le k
  have : IsFiniteMeasure (P₀.trim hm_le) := isFiniteMeasure_trim hm_le
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm_le hf_int
    (fun s _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_) hg_sm.aestronglyMeasurable
  obtain ⟨B, _, rfl⟩ := hs
  let μ_ens : Fin M → Ω → ℝ := fun m ↦
    (exists_isProbDist_isMarkovChainRow_of_isMarkovChain (hMC m)).choose
  have hμ : ∀ m, IsProbDist (μ_ens m) := fun m ↦
    (exists_isProbDist_isMarkovChainRow_of_isMarkovChain (hMC m)).choose_spec.1
  have hRow : ∀ m, IsMarkovChainRow P₀ (fun e ↦ X e m) (μ_ens m) (P_ens m) := fun m ↦
    (exists_isProbDist_isMarkovChainRow_of_isMarkovChain (hMC m)).choose_spec.2
  let A : Set (Fin M → Fin (T + 1) → Ω) := colPrefixProj id k ⁻¹' B
  change ∫ e in X ⁻¹' A, g e ∂P₀ = ∫ e in X ⁻¹' A, f e ∂P₀
  rw [setIntegral_preimage_eq_sum_ensemble hIndep hμ hP hRow A
      (fun x ↦ ∑ z : Ω, P_ens m₀ (x m₀ t'.castSucc) z • φ (x m₀ t'.castSucc) z),
    setIntegral_preimage_eq_sum_ensemble hIndep hμ hP hRow A
      (fun x ↦ φ (x m₀ t'.castSucc) (x m₀ t'.succ))]
  let splitEquiv := Equiv.funSplitAt m₀ (Fin (T + 1) → Ω)
  rw [← splitEquiv.symm.sum_comp, ← splitEquiv.symm.sum_comp,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun rest _ ↦ ?_
  let wRest : ℝ := ∏ m ∈ Finset.univ.erase m₀,
    if hm : m = m₀ then 0 else markovPathWeight (μ_ens m) (P_ens m) (rest ⟨m, hm⟩)
  have hw_split : ∀ p : Fin (T + 1) → Ω,
      (∏ m : Fin M, markovPathWeight (μ_ens m) (P_ens m) (splitEquiv.symm (p, rest) m)) =
        wRest * markovPathWeight (μ_ens m₀) (P_ens m₀) p := by
    intro p
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₀), mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun m hm ↦ ?_
      have hne : m ≠ m₀ := Finset.ne_of_mem_erase hm
      simp [splitEquiv, hne]
    · simp [splitEquiv]
  let buildPref (u : Fin (t'.1 + 1) → Ω) (idx : {q : Fin (M * (T + 1)) // q.1 < k}) : Ω :=
    let ms := (colIndexEquiv M T).symm idx.1
    if hm : ms.1 = m₀ then
      u ⟨ms.2.1, snd_le_of_colIndexEquiv_lt_succ (by
        have heq : colIndexEquiv M T (m₀, ms.2) = idx.1 := by
          rw [← hm]; exact (colIndexEquiv M T).apply_symm_apply idx.1
        rw [heq]; exact idx.2)⟩
    else rest ⟨ms.1, hm⟩ ms.2
  have hpref_eq : ∀ p : Fin (T + 1) → Ω,
      colPrefixProj id k (splitEquiv.symm (p, rest)) =
        buildPref (fun s : Fin (t'.1 + 1) ↦ p ⟨s.1, by omega⟩) := by
    intro p; ext idx
    dsimp only [colPrefixProj, buildPref, id_eq]
    by_cases hm : ((colIndexEquiv M T).symm idx.1).1 = m₀
    · simp only [splitEquiv, Equiv.funSplitAt_symm_apply, hm, ↓reduceDIte]
    · simp only [splitEquiv, Equiv.funSplitAt_symm_apply, hm, ↓reduceDIte]
  let θ (u : Fin (t'.1 + 1) → Ω) (z : Ω) : F :=
    B.indicator (fun _ ↦ φ (u (Fin.last t'.1)) z) (buildPref u)
  have hlhs : ∀ p : Fin (T + 1) → Ω,
      A.indicator (fun x ↦ ∑ z : Ω, P_ens m₀ (x m₀ t'.castSucc) z • φ (x m₀ t'.castSucc) z)
          (splitEquiv.symm (p, rest)) =
        ∑ z : Ω, P_ens m₀ (p t'.castSucc) z •
          θ (fun s : Fin (t'.1 + 1) ↦ p ⟨s.1, by omega⟩) z := by
    intro p
    have hmem : splitEquiv.symm (p, rest) ∈ A ↔
        buildPref (fun s : Fin (t'.1 + 1) ↦ p ⟨s.1, by omega⟩) ∈ B := by
      change colPrefixProj id k (splitEquiv.symm (p, rest)) ∈ B ↔ _; rw [hpref_eq]
    have hp_m₀ : splitEquiv.symm (p, rest) m₀ = p := by simp [splitEquiv]
    by_cases hb : buildPref (fun s : Fin (t'.1 + 1) ↦ p ⟨s.1, by omega⟩) ∈ B
    · rw [Set.indicator_of_mem (hmem.mpr hb), hp_m₀]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      simp only [θ, Set.indicator_of_mem hb]; rfl
    · rw [Set.indicator_of_notMem (mt hmem.mp hb)]
      symm
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      simp [θ, Set.indicator_of_notMem hb]
  have hrhs : ∀ p : Fin (T + 1) → Ω,
      A.indicator (fun x ↦ φ (x m₀ t'.castSucc) (x m₀ t'.succ)) (splitEquiv.symm (p, rest)) =
        θ (fun s : Fin (t'.1 + 1) ↦ p ⟨s.1, by omega⟩) (p t'.succ) := by
    intro p
    have hmem : splitEquiv.symm (p, rest) ∈ A ↔
        buildPref (fun s : Fin (t'.1 + 1) ↦ p ⟨s.1, by omega⟩) ∈ B := by
      change colPrefixProj id k (splitEquiv.symm (p, rest)) ∈ B ↔ _; rw [hpref_eq]
    have hp_m₀ : splitEquiv.symm (p, rest) m₀ = p := by simp [splitEquiv]
    by_cases hb : buildPref (fun s : Fin (t'.1 + 1) ↦ p ⟨s.1, by omega⟩) ∈ B
    · rw [Set.indicator_of_mem (hmem.mpr hb), hp_m₀]
      simp only [θ, Set.indicator_of_mem hb]; rfl
    · rw [Set.indicator_of_notMem (mt hmem.mp hb)]
      simp [θ, Set.indicator_of_notMem hb]
  simp_rw [hw_split, hlhs, hrhs, mul_smul, ← Finset.smul_sum]
  rw [sum_markovPathWeight_cond_eq (μ_ens m₀) (hP m₀) t' θ]

private lemma colIndex_eq_or_ge (M T k : ℕ) :
    (∃ m : Fin M, k = (colIndexEquiv M T (m, 0)).1) ∨
      (∃ (m : Fin M) (t' : Fin T), k = (colIndexEquiv M T (m, t'.succ)).1) ∨
      M * (T + 1) ≤ k := by
  by_cases hk : k < M * (T + 1)
  · rcases hsymm : (colIndexEquiv M T).symm ⟨k, hk⟩ with ⟨m, t⟩
    have hk_eq : k = (colIndexEquiv M T (m, t)).1 := by
      have hmt : colIndexEquiv M T (m, t) = ⟨k, hk⟩ := by
        rw [← hsymm, (colIndexEquiv M T).apply_symm_apply]
      exact (congrArg Fin.val hmt).symm
    cases t using Fin.cases with
    | zero => exact Or.inl ⟨m, hk_eq⟩
    | succ t' => exact Or.inr (Or.inl ⟨m, t', hk_eq⟩)
  · exact Or.inr (Or.inr (not_lt.mp hk))

private lemma sum_mul_indicator_singleton {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) (b : Ω) :
    (∑ z : Ω, f z * ({b} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) z) = f b := by
  classical
  have heq : ∀ z : Ω, f z * ({b} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) z =
      if z = b then f b else 0 := fun z ↦ by
    by_cases hz : z = b <;> simp [hz]
  simp_rw [heq]; simp

/-- Each increment `colIncrement P_ens X i k` is $\mathcal{F}_{k+1}$-strongly measurable. -/
theorem stronglyMeasurable_colIncrement {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {E : Type*} {mE : MeasurableSpace E} {M T : ℕ}
    (P_ens : Fin M → Matrix Ω Ω ℝ) {X : E → Fin M → Fin (T + 1) → Ω} (hX : Measurable X)
    (i : Ω) (k : ℕ) :
    StronglyMeasurable[(colFiltration X hX) (k + 1)] (colIncrement P_ens X i k) := by
  rcases colIndex_eq_or_ge M T k with ⟨m, rfl⟩ | ⟨m, t', rfl⟩ | hk'
  · have hzero : colIncrement P_ens X i (colIndexEquiv M T (m, 0)).1 = fun _ ↦ 0 :=
      funext fun e ↦ colIncrement_colIndexEquiv_zero P_ens X i m e
    rw [hzero]
    exact stronglyMeasurable_const
  · set k₀ : ℕ := (colIndexEquiv M T (m, t'.succ)).1
    let q₁ : {q : Fin (M * (T + 1)) // q.1 < k₀ + 1} :=
      ⟨colIndexEquiv M T (m, t'.castSucc),
        (colIndexEquiv_castSucc_lt_succ m t').trans (Nat.lt_succ_self k₀)⟩
    let q₂ : {q : Fin (M * (T + 1)) // q.1 < k₀ + 1} :=
      ⟨colIndexEquiv M T (m, t'.succ), Nat.lt_succ_self k₀⟩
    have hq₁ : ∀ e : E, colPrefixProj X (k₀ + 1) e q₁ = X e m t'.castSucc := fun e ↦ by
      dsimp only [colPrefixProj, q₁]; rw [(colIndexEquiv M T).symm_apply_apply]
    have hq₂ : ∀ e : E, colPrefixProj X (k₀ + 1) e q₂ = X e m t'.succ := fun e ↦ by
      dsimp only [colPrefixProj, q₂]; rw [(colIndexEquiv M T).symm_apply_apply]
    have hfactor : colIncrement P_ens X i k₀ =
        (fun u : {q : Fin (M * (T + 1)) // q.1 < k₀ + 1} → Ω ↦
          WithLp.toLp 2 fun j ↦
            ({i} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) (u q₁) *
              (({j} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) (u q₂) - P_ens m i j)) ∘
          colPrefixProj X (k₀ + 1) := by
      funext e
      rw [Function.comp_apply, hq₁, hq₂]
      exact colIncrement_colIndexEquiv_succ P_ens X i m t' e
    rw [hfactor]
    exact StronglyMeasurable.of_discrete.comp_measurable (comap_measurable _)
  · have hzero : colIncrement P_ens X i k = fun _ ↦ 0 :=
      funext fun e ↦ colIncrement_of_ge P_ens X i hk' e
    rw [hzero]
    exact stronglyMeasurable_const

/-- Pointwise Euclidean norm bound $\Vert \bar{U}_{k,i,:} \Vert_2 \le \sqrt{2}$ when every $P_m$
is row-stochastic. -/
theorem norm_colIncrement_le_sqrt_two {Ω : Type*} [Fintype Ω] {E : Type*} {M T : ℕ}
    {P_ens : Fin M → Matrix Ω Ω ℝ} (hP : ∀ m, IsStochasticMatrix (P_ens m))
    (X : E → Fin M → Fin (T + 1) → Ω) (i : Ω) (k : ℕ) (e : E) :
    ‖colIncrement P_ens X i k e‖ ≤ Real.sqrt 2 := by
  classical
  rcases colIndex_eq_or_ge M T k with ⟨m, rfl⟩ | ⟨m, t', rfl⟩ | hk'
  · rw [colIncrement_colIndexEquiv_zero, norm_zero]
    exact Real.sqrt_nonneg 2
  · rw [colIncrement_colIndexEquiv_succ]
    by_cases hi : X e m t'.castSucc = i
    · refine Real.le_sqrt_of_sq_le ?_
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [hi, Set.mem_singleton_iff, Set.indicator_of_mem, one_mul,
        Real.norm_eq_abs, sq_abs]
      set z : Ω := X e m t'.succ
      have hpt : ∀ j : Ω,
          (({j} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) z - P_ens m i j) ^ 2 ≤
            ({j} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) z + P_ens m i j := fun j ↦ by
        have hp0 : 0 ≤ P_ens m i j := (hP m).nonneg i j
        have hp1 : P_ens m i j ≤ 1 :=
          (Finset.single_le_sum (fun j' _ ↦ (hP m).nonneg i j')
            (Finset.mem_univ j)).trans_eq ((hP m).row_sum i)
        by_cases hj : z = j
        · simp only [hj, Set.mem_singleton_iff, Set.indicator_of_mem]; nlinarith
        · simp only [Set.mem_singleton_iff, hj, not_false_eq_true, Set.indicator_of_notMem,
            zero_sub, zero_add]; nlinarith
      have hind_sum : (∑ j : Ω, ({j} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) z) = 1 := by simp
      calc ∑ j : Ω, (({j} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) z - P_ens m i j) ^ 2
          ≤ ∑ j : Ω, (({j} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) z + P_ens m i j) :=
            Finset.sum_le_sum fun j _ ↦ hpt j
        _ = (∑ j : Ω, ({j} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) z) +
              ∑ j : Ω, P_ens m i j := Finset.sum_add_distrib
        _ = 2 := by rw [hind_sum, (hP m).row_sum i]; norm_num
    · have hzero : (WithLp.toLp 2 fun j ↦
          ({i} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) (X e m t'.castSucc) *
            (({j} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) (X e m t'.succ) - P_ens m i j)) = 0 := by
        ext j; simp [hi]
      rw [hzero, norm_zero]
      exact Real.sqrt_nonneg 2
  · rw [colIncrement_of_ge P_ens X i hk', norm_zero]
    exact Real.sqrt_nonneg 2

/-- Almost-sure Euclidean norm bound $\Vert \bar{U}_{k,i,:} \Vert_2 \le \sqrt{2}$. -/
theorem ae_norm_colIncrement_le_sqrt_two {Ω : Type*} [Fintype Ω] {E : Type*} [MeasurableSpace E]
    (P₀ : Measure E) {M T : ℕ} {P_ens : Fin M → Matrix Ω Ω ℝ}
    (hP : ∀ m, IsStochasticMatrix (P_ens m))
    (X : E → Fin M → Fin (T + 1) → Ω) (i : Ω) (k : ℕ) :
    ∀ᵐ e ∂P₀, ‖colIncrement P_ens X i k e‖ ≤ Real.sqrt 2 :=
  ae_of_all _ (norm_colIncrement_le_sqrt_two hP X i k)

/-- Martingale-difference property $\mathbb{E}[\bar{U}_{k,i,:} \mid \mathcal{F}_k] = 0$ almost
surely for an array of independent Markov chains. -/
theorem condExp_colIncrement_ae_eq_zero {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {E : Type*} {mE : MeasurableSpace E} {P₀ : Measure E}
    [IsProbabilityMeasure P₀] {M T : ℕ} {X : E → Fin M → Fin (T + 1) → Ω} (hX : Measurable X)
    {P_ens : Fin M → Matrix Ω Ω ℝ}
    (hIndep : ProbabilityTheory.iIndepFun (fun m e ↦ X e m) P₀)
    (hP : ∀ m, IsStochasticMatrix (P_ens m))
    (hMC : ∀ m, IsMarkovChain P₀ (fun e ↦ X e m) (P_ens m))
    (i : Ω) (k : ℕ) :
    P₀[colIncrement P_ens X i k | (colFiltration X hX) k] =ᵐ[P₀] 0 := by
  classical
  rcases colIndex_eq_or_ge M T k with ⟨m, rfl⟩ | ⟨m, t', rfl⟩ | hk'
  · have hzero : colIncrement P_ens X i (colIndexEquiv M T (m, 0)).1 = 0 :=
      funext fun e ↦ colIncrement_colIndexEquiv_zero P_ens X i m e
    rw [hzero, condExp_zero]
  · let φ (y z : Ω) : EuclideanSpace ℝ Ω :=
      WithLp.toLp 2 fun j ↦
        ({i} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) y *
          (({j} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) z - P_ens m i j)
    have hinc : colIncrement P_ens X i (colIndexEquiv M T (m, t'.succ)).1 =
        fun e ↦ φ (X e m t'.castSucc) (X e m t'.succ) :=
      funext fun e ↦ colIncrement_colIndexEquiv_succ P_ens X i m t' e
    rw [hinc]
    refine (condExp_colStep_ae_eq hX hIndep hP hMC m t' φ).trans (ae_of_all _ fun e ↦ ?_)
    ext j
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [Pi.zero_apply, WithLp.ofLp_zero, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, φ]
    change (∑ z : Ω, P_ens m (X e m t'.castSucc) z *
        (({i} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) (X e m t'.castSucc) *
          (({j} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) z - P_ens m i j))) = 0
    by_cases hi : X e m t'.castSucc = i
    · simp only [hi, Set.mem_singleton_iff, Set.indicator_of_mem, one_mul, mul_sub,
        Finset.sum_sub_distrib, ← Finset.sum_mul, (hP m).row_sum i, one_mul]
      rw [sum_mul_indicator_singleton (P_ens m i) j, sub_self]
    · simp [hi]
  · have hzero : colIncrement P_ens X i k = 0 :=
      funext fun e ↦ colIncrement_of_ge P_ens X i hk' e
    rw [hzero, condExp_zero]

/-- The cumulative column-stacked process $k \mapsto \bar{V}_{k,i,:}$ is a martingale with respect
to $(\mathcal{F}_k)_{k \in \mathbb{N}}$. -/
theorem martingale_colCumProcess {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {E : Type*} {mE : MeasurableSpace E} {P₀ : Measure E}
    [IsProbabilityMeasure P₀] {M T : ℕ} {X : E → Fin M → Fin (T + 1) → Ω} (hX : Measurable X)
    {P_ens : Fin M → Matrix Ω Ω ℝ}
    (hIndep : ProbabilityTheory.iIndepFun (fun m e ↦ X e m) P₀)
    (hP : ∀ m, IsStochasticMatrix (P_ens m))
    (hMC : ∀ m, IsMarkovChain P₀ (fun e ↦ X e m) (P_ens m))
    (i : Ω) :
    Martingale (colCumProcess P_ens X i) (colFiltration X hX) P₀ := by
  have hadp : StronglyAdapted (colFiltration X hX) (colCumProcess P_ens X i) := fun k ↦ by
    have heq : colCumProcess P_ens X i k = ∑ k' ∈ Finset.range k, colIncrement P_ens X i k' := by
      funext e; simp [colCumProcess_def]
    rw [heq]
    exact Finset.stronglyMeasurable_sum _ fun k' hk' ↦
      (stronglyMeasurable_colIncrement P_ens hX i k').mono
        ((colFiltration X hX).mono (Nat.succ_le_of_lt (Finset.mem_range.mp hk')))
  have hint : ∀ k, Integrable (colCumProcess P_ens X i k) P₀ := fun k ↦
    integrable_comp_array hX (colCumProcess P_ens id i k)
  refine martingale_of_condExp_sub_eq_zero_nat hadp hint fun k ↦ ?_
  have hdiff : colCumProcess P_ens X i (k + 1) - colCumProcess P_ens X i k =
      colIncrement P_ens X i k := by
    funext e; simp [colCumProcess_succ]
  rw [hdiff]
  exact condExp_colIncrement_ae_eq_zero hX hIndep hP hMC i k

end MartingaleProperty

/-! ### Part 3: Predictable Quadratic Variation Identities and Spectral Bounds -/

section QuadraticVariation

/-- Scalar predictable quadratic variation
$W^{\mathrm{col}}_{K,i} = \sum_{k < M(T+1)} \mathbb{E}[\Vert \bar{U}_{k,i,:} \Vert_2^2 \mid
\mathcal{F}_k]$. -/
noncomputable def colQuadVarCol {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] {E : Type*}
    {mE : MeasurableSpace E} {M T : ℕ} (P_ens : Fin M → Matrix Ω Ω ℝ)
    (X : E → Fin M → Fin (T + 1) → Ω) (hX : Measurable X) (P₀ : Measure E)
    (i : Ω) (e : E) : ℝ :=
  ∑ k ∈ Finset.range (M * (T + 1)),
    P₀[fun e' ↦ ‖colIncrement P_ens X i k e'‖ ^ 2 | (colFiltration X hX) k] e

lemma colQuadVarCol_def {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] {E : Type*}
    {mE : MeasurableSpace E} {M T : ℕ} (P_ens : Fin M → Matrix Ω Ω ℝ)
    (X : E → Fin M → Fin (T + 1) → Ω) (hX : Measurable X) (P₀ : Measure E)
    (i : Ω) (e : E) :
    colQuadVarCol P_ens X hX P₀ i e =
      ∑ k ∈ Finset.range (M * (T + 1)),
        P₀[fun e' ↦ ‖colIncrement P_ens X i k e'‖ ^ 2 | (colFiltration X hX) k] e := by rfl

/-- Matrix predictable quadratic variation
$W^{\mathrm{row}}_{K,i} = \sum_{k < M(T+1)} \mathbb{E}[\bar{U}_{k,i,:}^\top \bar{U}_{k,i,:} \mid
\mathcal{F}_k] \in \mathbb{R}^{\Omega \times \Omega}$. -/
noncomputable def colQuadVarRow {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω]
    {E : Type*} {mE : MeasurableSpace E} {M T : ℕ} (P_ens : Fin M → Matrix Ω Ω ℝ)
    (X : E → Fin M → Fin (T + 1) → Ω) (hX : Measurable X) (P₀ : Measure E)
    (i : Ω) (e : E) : Matrix Ω Ω ℝ :=
  ∑ k ∈ Finset.range (M * (T + 1)),
    P₀[fun e' ↦ Matrix.vecMulVec (fun j ↦ (colIncrement P_ens X i k e').ofLp j)
      (fun j ↦ (colIncrement P_ens X i k e').ofLp j) | (colFiltration X hX) k] e

lemma colQuadVarRow_def {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω] {E : Type*}
    {mE : MeasurableSpace E} {M T : ℕ} (P_ens : Fin M → Matrix Ω Ω ℝ)
    (X : E → Fin M → Fin (T + 1) → Ω) (hX : Measurable X) (P₀ : Measure E)
    (i : Ω) (e : E) :
    colQuadVarRow P_ens X hX P₀ i e =
      ∑ k ∈ Finset.range (M * (T + 1)),
        P₀[fun e' ↦ Matrix.vecMulVec (fun j ↦ (colIncrement P_ens X i k e').ofLp j)
          (fun j ↦ (colIncrement P_ens X i k e').ofLp j) | (colFiltration X hX) k] e := by rfl

/-- Explicit visit-count identity
$W^{\mathrm{col}}_{K,i} = \sum_{m=1}^M N_{m,i} (1 - \Vert P_{m,i,:} \Vert_2^2)$ almost surely. -/
theorem colQuadVarCol_ae_eq {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {E : Type*} {mE : MeasurableSpace E} {P₀ : Measure E}
    [IsProbabilityMeasure P₀] {M T : ℕ} {X : E → Fin M → Fin (T + 1) → Ω} (hX : Measurable X)
    {P_ens : Fin M → Matrix Ω Ω ℝ}
    (hIndep : ProbabilityTheory.iIndepFun (fun m e ↦ X e m) P₀)
    (hP : ∀ m, IsStochasticMatrix (P_ens m))
    (hMC : ∀ m, IsMarkovChain P₀ (fun e ↦ X e m) (P_ens m)) (i : Ω) :
    colQuadVarCol P_ens X hX P₀ i =ᵐ[P₀]
      fun e ↦ ∑ m : Fin M, (rowStateCount (X e) m i : ℝ) *
        (1 - ∑ j : Ω, (P_ens m i j) ^ 2) := by
  classical
  have hstep : ∀ p : Fin M × Fin (T + 1),
      P₀[fun e' ↦ ‖colIncrement P_ens X i (colIndexEquiv M T p).1 e'‖ ^ 2 |
          (colFiltration X hX) (colIndexEquiv M T p).1] =ᵐ[P₀]
        Fin.cases (fun _ ↦ (0 : ℝ))
          (fun t' e ↦ ({i} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) (X e p.1 t'.castSucc) *
            (1 - ∑ j : Ω, (P_ens p.1 i j) ^ 2)) p.2 := by
    rintro ⟨m, t⟩
    cases t using Fin.cases with
    | zero =>
      have hzero : (fun e' : E ↦ ‖colIncrement P_ens X i (colIndexEquiv M T (m, 0)).1 e'‖ ^ 2) =
          0 := by
        funext e'
        rw [colIncrement_colIndexEquiv_zero, norm_zero, zero_pow two_ne_zero]; rfl
      rw [hzero, condExp_zero]
      exact Filter.EventuallyEq.rfl
    | succ t' =>
      let φ (y z : Ω) : ℝ :=
        ‖WithLp.toLp 2 fun j ↦
          ({i} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) y *
            (({j} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) z - P_ens m i j)‖ ^ 2
      have hinc : (fun e' : E ↦
            ‖colIncrement P_ens X i (colIndexEquiv M T (m, t'.succ)).1 e'‖ ^ 2) =
          fun e' ↦ φ (X e' m t'.castSucc) (X e' m t'.succ) := by
        funext e'; rw [colIncrement_colIndexEquiv_succ]
      rw [hinc]
      refine (condExp_colStep_ae_eq hX hIndep hP hMC m t' φ).trans (ae_of_all _ fun e ↦ ?_)
      by_cases hi : X e m t'.castSucc = i
      · simp only [Fin.cases_succ, smul_eq_mul, φ, hi, Set.mem_singleton_iff, Set.indicator_of_mem,
          one_mul]
        have hnorm_sq : ∀ z : Ω,
            ‖WithLp.toLp 2 fun j ↦ ({j} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) z -
                P_ens m i j‖ ^ 2 =
              1 - 2 * P_ens m i z + ∑ j : Ω, (P_ens m i j) ^ 2 := fun z ↦ by
          rw [PiLp.norm_sq_eq_of_L2]
          have hpt : ∀ j : Ω,
              ‖({j} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) z - P_ens m i j‖ ^ 2 =
                (if j = z then 1 - 2 * P_ens m i z else 0) + (P_ens m i j) ^ 2 := fun j ↦ by
            rw [Real.norm_eq_abs, sq_abs]
            by_cases hj : j = z
            · subst hj; simp; ring
            · simp [hj, Ne.symm hj]
          simp_rw [hpt, Finset.sum_add_distrib]
          simp
        simp_rw [hnorm_sq, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.sum_mul, (hP m).row_sum i, one_mul]
        have hsq : (∑ z : Ω, P_ens m i z * (2 * P_ens m i z)) =
            2 * ∑ j : Ω, (P_ens m i j) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hsq]; ring
      · have h0 : ∀ z : Ω, φ (X e m t'.castSucc) z = 0 := fun z ↦ by
          dsimp only [φ]
          have hv : (WithLp.toLp 2 fun j ↦
              ({i} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) (X e m t'.castSucc) *
                (({j} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) z - P_ens m i j)) = 0 := by
            ext j; simp [hi]
          rw [hv, norm_zero, zero_pow two_ne_zero]
        simp [Fin.cases_succ, hi, h0]
  filter_upwards [ae_all_iff.mpr hstep] with e he
  rw [colQuadVarCol_def, ← Fin.sum_univ_eq_sum_range, ← (colIndexEquiv M T).sum_comp]
  simp_rw [he]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ, zero_add, ← Finset.sum_mul,
    ← cast_rowStateCount_eq_sum_indicator]

/-- Explicit visit-count identity
$W^{\mathrm{row}}_{K,i} = \sum_{m=1}^M N_{m,i} (\mathrm{diag}(P_{m,i,:}) - P_{m,i,:}^\top
P_{m,i,:})$ almost surely. -/
theorem colQuadVarRow_ae_eq {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {E : Type*} {mE : MeasurableSpace E} {P₀ : Measure E}
    [IsProbabilityMeasure P₀] {M T : ℕ} {X : E → Fin M → Fin (T + 1) → Ω} (hX : Measurable X)
    {P_ens : Fin M → Matrix Ω Ω ℝ}
    (hIndep : ProbabilityTheory.iIndepFun (fun m e ↦ X e m) P₀)
    (hP : ∀ m, IsStochasticMatrix (P_ens m))
    (hMC : ∀ m, IsMarkovChain P₀ (fun e ↦ X e m) (P_ens m)) (i : Ω) :
    colQuadVarRow P_ens X hX P₀ i =ᵐ[P₀]
      fun e ↦ ∑ m : Fin M, (rowStateCount (X e) m i : ℝ) •
        (Matrix.diagonal (P_ens m i) - Matrix.vecMulVec (P_ens m i) (P_ens m i)) := by
  have hstep : ∀ p : Fin M × Fin (T + 1),
      P₀[fun e' ↦ Matrix.vecMulVec
          (fun j ↦ (colIncrement P_ens X i (colIndexEquiv M T p).1 e').ofLp j)
          (fun j ↦ (colIncrement P_ens X i (colIndexEquiv M T p).1 e').ofLp j) |
          (colFiltration X hX) (colIndexEquiv M T p).1] =ᵐ[P₀]
        Fin.cases (fun _ ↦ (0 : Matrix Ω Ω ℝ))
          (fun t' e ↦ ({i} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) (X e p.1 t'.castSucc) •
            (Matrix.diagonal (P_ens p.1 i) -
              Matrix.vecMulVec (P_ens p.1 i) (P_ens p.1 i))) p.2 := by
    rintro ⟨m, t⟩
    cases t using Fin.cases with
    | zero =>
      have hzero : (fun e' : E ↦ Matrix.vecMulVec
            (fun j ↦ (colIncrement P_ens X i (colIndexEquiv M T (m, 0)).1 e').ofLp j)
            (fun j ↦ (colIncrement P_ens X i (colIndexEquiv M T (m, 0)).1 e').ofLp j)) = 0 := by
        funext e'; ext j j'
        rw [colIncrement_colIndexEquiv_zero]
        simp [Matrix.vecMulVec_apply]
      rw [hzero, condExp_zero]
      exact Filter.EventuallyEq.rfl
    | succ t' =>
      let φ (y z : Ω) : Matrix Ω Ω ℝ :=
        Matrix.vecMulVec
          (fun j ↦ ({i} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) y *
            (({j} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) z - P_ens m i j))
          (fun j ↦ ({i} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) y *
            (({j} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) z - P_ens m i j))
      have hinc : (fun e' : E ↦ Matrix.vecMulVec
            (fun j ↦ (colIncrement P_ens X i (colIndexEquiv M T (m, t'.succ)).1 e').ofLp j)
            (fun j ↦ (colIncrement P_ens X i (colIndexEquiv M T (m, t'.succ)).1 e').ofLp j)) =
          fun e' ↦ φ (X e' m t'.castSucc) (X e' m t'.succ) := by
        funext e'; rw [colIncrement_colIndexEquiv_succ]
      rw [hinc]
      refine (condExp_colStep_ae_eq hX hIndep hP hMC m t' φ).trans (ae_of_all _ fun e ↦ ?_)
      by_cases hi : X e m t'.castSucc = i
      · simp only [Fin.cases_succ, hi, Set.mem_singleton_iff, Set.indicator_of_mem, one_smul]
        ext j j'
        rw [Matrix.sum_apply]
        simp only [φ, Set.mem_singleton_iff, Set.indicator_of_mem, one_mul,
          Matrix.smul_apply, Matrix.sub_apply, Matrix.vecMulVec_apply, smul_eq_mul]
        have hexp : ∀ z : Ω,
            P_ens m i z * (({j} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) z - P_ens m i j) *
              (({j'} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) z - P_ens m i j') =
              P_ens m i z * ({j} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) z *
                ({j'} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) z -
              P_ens m i z * ({j} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) z * P_ens m i j' -
              P_ens m i z * ({j'} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) z * P_ens m i j +
              P_ens m i z * (P_ens m i j * P_ens m i j') := fun _ ↦ by ring
        have hmul_assoc : ∀ z : Ω,
            P_ens m i z * ((({j} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) z - P_ens m i j) *
              (({j'} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) z - P_ens m i j')) =
            P_ens m i z * (({j} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) z - P_ens m i j) *
              (({j'} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) z - P_ens m i j') :=
          fun _ ↦ (mul_assoc ..).symm
        simp_rw [hmul_assoc, hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.sum_mul, (hP m).row_sum i, one_mul]
        have hpick : ∀ b : Ω,
            (∑ z : Ω, P_ens m i z * ({b} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) z) =
              P_ens m i b := fun b ↦ by
          have heq : ∀ z : Ω, P_ens m i z * ({b} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) z =
              if z = b then P_ens m i b else 0 := fun z ↦ by
            by_cases hz : z = b <;> simp [hz]
          simp_rw [heq]; simp
        have hdiag : (∑ z : Ω, P_ens m i z * ({j} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) z *
              ({j'} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) z) =
            Matrix.diagonal (P_ens m i) j j' := by
          have heq : ∀ z : Ω, P_ens m i z * ({j} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) z *
                ({j'} : Set Ω).indicator (fun _ ↦ (1 : ℝ)) z =
              if z = j ∧ j = j' then P_ens m i j else 0 := fun z ↦ by
            by_cases hzj : z = j <;> by_cases hjj' : j = j' <;> subst_vars <;> simp [*]
          simp_rw [heq]
          by_cases hjj' : j = j' <;> simp [hjj']
        rw [hdiag, hpick j, hpick j']; ring
      · have h0 : ∀ z : Ω, φ (X e m t'.castSucc) z = 0 := fun z ↦ by
          ext j j'; simp [φ, hi, Matrix.vecMulVec_apply]
        simp [Fin.cases_succ, hi, h0]
  filter_upwards [ae_all_iff.mpr hstep] with e he
  rw [colQuadVarRow_def, ← Fin.sum_univ_eq_sum_range, ← (colIndexEquiv M T).sum_comp]
  simp_rw [he]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero, Fin.cases_succ, zero_add, ← Finset.sum_smul,
    ← cast_rowStateCount_eq_sum_indicator]

/-- Almost-sure nonnegativity $0 \le W^{\mathrm{col}}_{K,i}$. -/
theorem colQuadVarCol_ae_nonneg {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {E : Type*} {mE : MeasurableSpace E} {P₀ : Measure E}
    [IsProbabilityMeasure P₀] {M T : ℕ} {X : E → Fin M → Fin (T + 1) → Ω} (hX : Measurable X)
    {P_ens : Fin M → Matrix Ω Ω ℝ}
    (hIndep : ProbabilityTheory.iIndepFun (fun m e ↦ X e m) P₀)
    (hP : ∀ m, IsStochasticMatrix (P_ens m))
    (hMC : ∀ m, IsMarkovChain P₀ (fun e ↦ X e m) (P_ens m)) (i : Ω) :
    ∀ᵐ e ∂P₀, 0 ≤ colQuadVarCol P_ens X hX P₀ i e := by
  filter_upwards [colQuadVarCol_ae_eq hX hIndep hP hMC i] with e he
  rw [he]
  refine Finset.sum_nonneg fun m _ ↦ mul_nonneg (Nat.cast_nonneg _) ?_
  have hsq_le : ∑ j : Ω, (P_ens m i j) ^ 2 ≤ 1 := by
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq ((hP m).row_sum i)
    have hp0 : 0 ≤ P_ens m i j := (hP m).nonneg i j
    have hp1 : P_ens m i j ≤ 1 :=
      (Finset.single_le_sum (fun j' _ ↦ (hP m).nonneg i j')
        (Finset.mem_univ j)).trans_eq ((hP m).row_sum i)
    nlinarith
  linarith

/-- Almost-sure upper bound $W^{\mathrm{col}}_{K,i} \le N_i$. -/
theorem colQuadVarCol_ae_le_stateCount {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {E : Type*} {mE : MeasurableSpace E} {P₀ : Measure E}
    [IsProbabilityMeasure P₀] {M T : ℕ} {X : E → Fin M → Fin (T + 1) → Ω} (hX : Measurable X)
    {P_ens : Fin M → Matrix Ω Ω ℝ}
    (hIndep : ProbabilityTheory.iIndepFun (fun m e ↦ X e m) P₀)
    (hP : ∀ m, IsStochasticMatrix (P_ens m))
    (hMC : ∀ m, IsMarkovChain P₀ (fun e ↦ X e m) (P_ens m)) (i : Ω) :
    ∀ᵐ e ∂P₀, colQuadVarCol P_ens X hX P₀ i e ≤ (stateCount (X e) i : ℝ) := by
  filter_upwards [colQuadVarCol_ae_eq hX hIndep hP hMC i] with e he
  rw [he, cast_stateCount]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  have hsq_nn : 0 ≤ ∑ j : Ω, (P_ens m i j) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)).trans_eq (mul_one _)

/-- Almost-sure Euclidean spectral-norm bound $\Vert W^{\mathrm{row}}_{K,i} \Vert_2 \le
\sqrt{2}\, N_i$. -/
theorem norm_colQuadVarRow_ae_le_sqrt_two_mul_stateCount {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {E : Type*} {mE : MeasurableSpace E}
    {P₀ : Measure E} [IsProbabilityMeasure P₀] {M T : ℕ}
    {X : E → Fin M → Fin (T + 1) → Ω} (hX : Measurable X)
    {P_ens : Fin M → Matrix Ω Ω ℝ}
    (hIndep : ProbabilityTheory.iIndepFun (fun m e ↦ X e m) P₀)
    (hP : ∀ m, IsStochasticMatrix (P_ens m))
    (hMC : ∀ m, IsMarkovChain P₀ (fun e ↦ X e m) (P_ens m)) (i : Ω) :
    ∀ᵐ e ∂P₀, ‖colQuadVarRow P_ens X hX P₀ i e‖ ≤ Real.sqrt 2 * (stateCount (X e) i : ℝ) := by
  filter_upwards [colQuadVarRow_ae_eq hX hIndep hP hMC i] with e he
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ m : Fin M, ‖(rowStateCount (X e) m i : ℝ) •
          (Matrix.diagonal (P_ens m i) - Matrix.vecMulVec (P_ens m i) (P_ens m i))‖
      ≤ ∑ m : Fin M, (rowStateCount (X e) m i : ℝ) * Real.sqrt 2 := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left
          (spectralNorm_diag_sub_outer_le_sqrt_two ⟨fun j ↦ (hP m).nonneg i j, (hP m).row_sum i⟩)
          (Nat.cast_nonneg _)
    _ = Real.sqrt 2 * (stateCount (X e) i : ℝ) := by
        rw [← Finset.sum_mul, ← cast_stateCount, mul_comm]

/-- Combined almost-sure predictable quadratic-variation bound
$\max\{\Vert W^{\mathrm{row}}_{K,i} \Vert_2, |W^{\mathrm{col}}_{K,i}|\} \le \sqrt{2}\, N_i$. -/
theorem max_quadVar_ae_le_sqrt_two_mul_stateCount {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {E : Type*} {mE : MeasurableSpace E}
    {P₀ : Measure E} [IsProbabilityMeasure P₀] {M T : ℕ}
    {X : E → Fin M → Fin (T + 1) → Ω} (hX : Measurable X)
    {P_ens : Fin M → Matrix Ω Ω ℝ}
    (hIndep : ProbabilityTheory.iIndepFun (fun m e ↦ X e m) P₀)
    (hP : ∀ m, IsStochasticMatrix (P_ens m))
    (hMC : ∀ m, IsMarkovChain P₀ (fun e ↦ X e m) (P_ens m)) (i : Ω) :
    ∀ᵐ e ∂P₀,
      max ‖colQuadVarRow P_ens X hX P₀ i e‖ |colQuadVarCol P_ens X hX P₀ i e| ≤
        Real.sqrt 2 * (stateCount (X e) i : ℝ) := by
  have h1_le_sqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt zero_le_one zero_le_two]; norm_num
  filter_upwards [norm_colQuadVarRow_ae_le_sqrt_two_mul_stateCount hX hIndep hP hMC i,
    colQuadVarCol_ae_nonneg hX hIndep hP hMC i,
    colQuadVarCol_ae_le_stateCount hX hIndep hP hMC i] with e hrow hcol0 hcol
  refine max_le hrow ?_
  rw [abs_of_nonneg hcol0]
  exact hcol.trans ((one_mul _).symm.trans_le
    (mul_le_mul_of_nonneg_right h1_le_sqrt2 (Nat.cast_nonneg _)))

end QuadraticVariation

/-! ### Part 4: Concentration of Empirical Transition Frequencies -/

section TransitionConcentration

/-- Euclidean ($\ell_2$) concentration inequality for row $i$ of the empirical transition matrix
$\hat{P}$ around the visit-weighted ensemble mean $\tilde{P}$ on a state-visit interval
$s_1 \le N_i \le s_2$. -/
theorem transition_frequency_l2_concentration {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {E : Type*} [MeasurableSpace E] {P₀ : Measure E}
    [IsProbabilityMeasure P₀] {M T : ℕ} {X : E → Fin M → Fin (T + 1) → Ω}
    {P_ens : Fin M → Matrix Ω Ω ℝ}
    (hIndep : ProbabilityTheory.iIndepFun (fun m e ↦ X e m) P₀)
    (hP : ∀ m, IsStochasticMatrix (P_ens m))
    (hMC : ∀ m, IsMarkovChain P₀ (fun e ↦ X e m) (P_ens m))
    (i : Ω) {ε s₁ s₂ : ℝ} (hε : 0 < ε) (hs₁ : 0 < s₁) (hs₁₂ : s₁ ≤ s₂) :
    P₀.real {e |
        ε ≤ ‖WithLp.toLp 2 (fun j ↦
          empiricalTransitionMatrix (X e) i j - meanTransitionMatrix P_ens (X e) i j)‖ ∧
        s₁ ≤ (stateCount (X e) i : ℝ) ∧ (stateCount (X e) i : ℝ) ≤ s₂} ≤
      (1 + (Fintype.card Ω : ℝ)) *
        Real.exp (- (3 * ε ^ 2 * s₁) /
          (6 * Real.sqrt 2 * (s₂ / s₁) + 2 * Real.sqrt 2 * ε)) := by
  let μ_ens : Fin M → Ω → ℝ := fun m ↦
    (exists_isProbDist_isMarkovChainRow_of_isMarkovChain (hMC m)).choose
  have hμ : ∀ m, IsProbDist (μ_ens m) := fun m ↦
    (exists_isProbDist_isMarkovChainRow_of_isMarkovChain (hMC m)).choose_spec.1
  have hRow : ∀ m, IsMarkovChainRow P₀ (fun e ↦ X e m) (μ_ens m) (P_ens m) := fun m ↦
    (exists_isProbDist_isMarkovChainRow_of_isMarkovChain (hMC m)).choose_spec.2
  let S_arr : Set (Fin M → Fin (T + 1) → Ω) := {x |
    ε ≤ ‖WithLp.toLp 2 (fun j ↦
      empiricalTransitionMatrix x i j - meanTransitionMatrix P_ens x i j)‖ ∧
    s₁ ≤ (stateCount x i : ℝ) ∧ (stateCount x i : ℝ) ≤ s₂}
  have htrans : P₀.real {e |
      ε ≤ ‖WithLp.toLp 2 (fun j ↦
        empiricalTransitionMatrix (X e) i j - meanTransitionMatrix P_ens (X e) i j)‖ ∧
      s₁ ≤ (stateCount (X e) i : ℝ) ∧ (stateCount (X e) i : ℝ) ≤ s₂} =
      (ensemblePathLaw μ_ens P_ens T).real S_arr :=
    measureReal_preimage_eq_ensemblePathLaw hIndep hRow S_arr
  rw [htrans]
  set Q := ensemblePathLaw μ_ens P_ens T
  have : IsProbabilityMeasure Q := isProbabilityMeasure_ensemblePathLaw hμ hP T
  have hIndepQ : ProbabilityTheory.iIndepFun (fun m (x : Fin M → Fin (T + 1) → Ω) ↦ x m) Q :=
    iIndepFun_ensemblePathLaw hμ hP T
  have hMCQ : ∀ m, IsMarkovChain Q (fun x : Fin M → Fin (T + 1) → Ω ↦ x m) (P_ens m) :=
    fun m ↦ (isMarkovChainRow_ensemblePathLaw hμ hP T m).isMarkovChain (hμ m) (hP m)
  let ℱ := colFiltration (id : (Fin M → Fin (T + 1) → Ω) → Fin M → Fin (T + 1) → Ω) measurable_id
  let U := colIncrement P_ens (id : (Fin M → Fin (T + 1) → Ω) → Fin M → Fin (T + 1) → Ω) i
  have hs₂_pos : 0 < s₂ := hs₁.trans_le hs₁₂
  have h1_le_sqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt zero_le_one zero_le_two]; norm_num
  have hsub : S_arr ≤ᵐ[Q]
      {x | ∃ k ≤ M * (T + 1),
        ε * s₁ ≤ ‖∑ k' ∈ Finset.range k, U k' x‖ ∧
        ∑ k' ∈ Finset.range k, Q[fun x' ↦ ‖U k' x'‖ ^ 2 | ℱ k'] x ≤ Real.sqrt 2 * s₂} := by
    filter_upwards [colQuadVarCol_ae_le_stateCount measurable_id hIndepQ hP hMCQ i] with x hqv hx
    rcases hx with ⟨hε_le, hs₁_le, hs₂_ge⟩
    refine ⟨M * (T + 1), le_rfl, ?_, ?_⟩
    · have hNi_pos_real : 0 < (stateCount x i : ℝ) := hs₁.trans_le hs₁_le
      have hNi_pos : 0 < stateCount x i := Nat.cast_pos.mp hNi_pos_real
      have hNi_ne : (stateCount x i : ℝ) ≠ 0 := hNi_pos_real.ne'
      have hcum : (∑ k' ∈ Finset.range (M * (T + 1)), U k' x) =
          (stateCount x i : ℝ) • WithLp.toLp 2 (fun j ↦
            empiricalTransitionMatrix x i j - meanTransitionMatrix P_ens x i j) := by
        ext j
        change (colCumProcess P_ens id i (M * (T + 1)) x).ofLp j =
          ((stateCount x i : ℝ) • WithLp.toLp 2 (fun j ↦
            empiricalTransitionMatrix x i j - meanTransitionMatrix P_ens x i j)).ofLp j
        rw [colCumProcess_terminal_eq, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        change (transitionCount x i j : ℝ) -
            (stateCount x i : ℝ) * meanTransitionMatrix P_ens x i j =
          (stateCount x i : ℝ) *
            (empiricalTransitionMatrix x i j - meanTransitionMatrix P_ens x i j)
        simp only [empiricalTransitionMatrix_apply, hNi_pos, ↓reduceIte]
        rw [mul_sub, mul_div_cancel₀ _ hNi_ne]
      rw [hcum, norm_smul, Real.norm_of_nonneg hNi_pos_real.le]
      nlinarith
    · exact (hqv.trans hs₂_ge).trans
        ((one_mul s₂).symm.trans_le (mul_le_mul_of_nonneg_right h1_le_sqrt2 hs₂_pos.le))
  have hfreedman := MeasureTheory.measureReal_exists_le_norm_sum_euclidean_ge_and_quadVar_le
    (ℱ := ℱ) (X := U) (R := Real.sqrt 2) (t := ε * s₁) (v := Real.sqrt 2 * s₂)
    (stronglyMeasurable_colIncrement P_ens measurable_id i)
    (Real.sqrt_nonneg 2)
    (ae_norm_colIncrement_le_sqrt_two Q hP id i)
    (condExp_colIncrement_ae_eq_zero measurable_id hIndepQ hP hMCQ i)
    (M * (T + 1))
    (by positivity)
    (by positivity)
  refine (ENNReal.toReal_mono (measure_ne_top Q _) (measure_mono_ae hsub)).trans ?_
  refine hfreedman.trans_eq ?_
  have hs₁_ne : s₁ ≠ 0 := hs₁.ne'
  have hd1 : Real.sqrt 2 * s₂ + Real.sqrt 2 * (ε * s₁) / 3 ≠ 0 := by positivity
  have hd2 : 6 * Real.sqrt 2 * (s₂ / s₁) + 2 * Real.sqrt 2 * ε ≠ 0 := by positivity
  rw [add_comm (Fintype.card Ω : ℝ) 1]
  congr 2
  field_simp [hs₁_ne, hd1, hd2]
  ring

/-- Concentration inequality for row $i$ of the empirical transition matrix $\hat{P}$ around the
visit-weighted ensemble mean $\tilde{P}$ in $\ell_1$ norm on a state-visit interval
$s_1 \le N_i \le s_2$: for any independent ensemble of Markov chains, state $i \in \Omega$,
$\varepsilon > 0$, and $0 < s_1 \le s_2$,
$$\mathbb{P}\!\left(\Vert \hat{P}_{i,:} - \tilde{P}_{i,:} \Vert_1 \ge \varepsilon,\;
s_1 \le N_i \le s_2\right) \le (1 + |\Omega|) \exp\!\left(
-\frac{3 \varepsilon^2 s_1}{6\sqrt{2}|\Omega|(s_2 / s_1) + 2\sqrt{2}|\Omega|^{1/2}\varepsilon}
\right).$$ -/
theorem transition_frequency_concentration {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {E : Type*} [MeasurableSpace E] {P₀ : Measure E}
    [IsProbabilityMeasure P₀] {M T : ℕ} {X : E → Fin M → Fin (T + 1) → Ω}
    {P_ens : Fin M → Matrix Ω Ω ℝ}
    (hIndep : ProbabilityTheory.iIndepFun (fun m e ↦ X e m) P₀)
    (hP : ∀ m, IsStochasticMatrix (P_ens m))
    (hMC : ∀ m, IsMarkovChain P₀ (fun e ↦ X e m) (P_ens m))
    (i : Ω) {ε s₁ s₂ : ℝ} (hε : 0 < ε) (hs₁ : 0 < s₁) (hs₁₂ : s₁ ≤ s₂) :
    P₀.real {e |
        ε ≤ ∑ j : Ω, |empiricalTransitionMatrix (X e) i j -
          meanTransitionMatrix P_ens (X e) i j| ∧
        s₁ ≤ (stateCount (X e) i : ℝ) ∧ (stateCount (X e) i : ℝ) ≤ s₂} ≤
      (1 + (Fintype.card Ω : ℝ)) *
        Real.exp (- (3 * ε ^ 2 * s₁) /
          (6 * Real.sqrt 2 * (Fintype.card Ω : ℝ) * (s₂ / s₁) +
            2 * Real.sqrt 2 * Real.sqrt (Fintype.card Ω : ℝ) * ε)) := by
  have : Nonempty Ω := ⟨i⟩
  set C : ℝ := (Fintype.card Ω : ℝ)
  have hC_pos : 0 < C := Nat.cast_pos.mpr Fintype.card_pos
  set sC : ℝ := Real.sqrt C
  have hsC_pos : 0 < sC := Real.sqrt_pos.mpr hC_pos
  have hl1_le_l2 : ∀ u : Ω → ℝ,
      ∑ j : Ω, |u j| ≤ sC * ‖WithLp.toLp 2 u‖ := fun u ↦ by
    refine le_of_sq_le_sq ?_ (by positivity)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Ω ↦ (1 : ℝ)) (fun j ↦ |u j|)
    have hsum1 : (∑ _ : Ω, (1 : ℝ) ^ 2) = C := by simp [C]
    have hsumu : (∑ j : Ω, |u j| ^ 2) = ‖WithLp.toLp 2 u‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs]
    simp only [one_mul] at hcs
    rw [hsum1, hsumu] at hcs
    rwa [mul_pow, Real.sq_sqrt hC_pos.le]
  have hsub : {e |
      ε ≤ ∑ j : Ω, |empiricalTransitionMatrix (X e) i j -
        meanTransitionMatrix P_ens (X e) i j| ∧
      s₁ ≤ (stateCount (X e) i : ℝ) ∧ (stateCount (X e) i : ℝ) ≤ s₂} ⊆
      {e |
        ε / sC ≤ ‖WithLp.toLp 2 (fun j ↦
          empiricalTransitionMatrix (X e) i j - meanTransitionMatrix P_ens (X e) i j)‖ ∧
        s₁ ≤ (stateCount (X e) i : ℝ) ∧ (stateCount (X e) i : ℝ) ≤ s₂} := by
    rintro e ⟨hl1, hs₁_le, hs₂_ge⟩
    refine ⟨?_, hs₁_le, hs₂_ge⟩
    rw [div_le_iff₀' hsC_pos]
    exact hl1.trans (hl1_le_l2 _)
  refine (measureReal_mono hsub).trans ?_
  refine (transition_frequency_l2_concentration hIndep hP hMC i
    (div_pos hε hsC_pos) hs₁ hs₁₂).trans_eq ?_
  congr 2
  have hs₂_pos : 0 < s₂ := hs₁.trans_le hs₁₂
  have hsC_sq : sC ^ 2 = C := Real.sq_sqrt hC_pos.le
  have hsC_ne : sC ≠ 0 := hsC_pos.ne'
  have hs₁_ne : s₁ ≠ 0 := hs₁.ne'
  have hd1 : 6 * Real.sqrt 2 * (s₂ / s₁) + 2 * Real.sqrt 2 * (ε / sC) ≠ 0 := by positivity
  have hd2 : 6 * Real.sqrt 2 * sC ^ 2 * (s₂ / s₁) + 2 * Real.sqrt 2 * sC * ε ≠ 0 := by positivity
  rw [← hsC_sq]
  field_simp [hsC_ne, hs₁_ne, hd1, hd2]

end TransitionConcentration

end Papers.arxiv_2506_20325
