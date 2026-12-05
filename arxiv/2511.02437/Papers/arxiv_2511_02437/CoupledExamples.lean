/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. M. D. Chan, D. T. Crommelin, M. R. H.
   Mandjes, "Asymptotic behavior for a general class of spreading models", arXiv:2511.02437
   (v1), https://arxiv.org/abs/2511.02437v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02437.CompleteCharacterization

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coupled Spreading Models: Heterogeneous Rumor and SIR–DK Hybrid Dynamics

This module formalizes Section 4 (Sections 4.1–4.2, Figures 8–15) and Appendices D.3–D.4 of
K. M. D. Chan, D. T. Crommelin, and M. R. H. Mandjes, *"Asymptotic behavior for a general class of
spreading models"* (`arXiv:2511.02437v1`):
- **Heterogeneous rumor models (`Section 4.1`, `Figures 8–10`, `Appendix D.3`)**: `heteroRumorModel`
  and `altHeteroRumorModel` on `Fin 6` ($B_1, \dots, B_6$), unconditional `IsDagMinus` violation,
  subexponential decay in `altHeteroRumorModel`, and complete characterizations (`Figures 9a–b`).
- **Coupled nine-state SIR–DK model (`Section 4.2`, `Figures 11–15`, `Appendix D.4`)**: grid
  bijection `sirDkStateEquiv`, `sirDkModel` ($B_1, \dots, B_9$), transition DAG, dependency union
  (`Figures 12b–c`), 16-edge modified DAG (`Figure 13`), and complete asymptotic classification.

## Main declarations

- `Papers.arxiv_2511_02437.heteroRumorModel`, `Papers.arxiv_2511_02437.altHeteroRumorModel`,
  `Papers.arxiv_2511_02437.heteroRumorModel_rateMatrix_zero`–`five`,
  `Papers.arxiv_2511_02437.asymptotic_characterization_heteroRumorModel`,
  `Papers.arxiv_2511_02437.not_isDagMinus_altHeteroRumorModel`,
  `Papers.arxiv_2511_02437.asymptotic_characterization_altHeteroRumorModel`
- `Papers.arxiv_2511_02437.sirDkStateEquiv`, `Papers.arxiv_2511_02437.sirDkModel`,
  `Papers.arxiv_2511_02437.sirDkModel_rateMatrix_apply`,
  `Papers.arxiv_2511_02437.sirDkModel_rateMatrix_zero`–`eight`,
  `Papers.arxiv_2511_02437.sirDkModel_transitionGraph_adj`,
  `Papers.arxiv_2511_02437.sirDkModel_dependencyGraph_adj`,
  `Papers.arxiv_2511_02437.sirDkModel_sinkReducedDependencyGraph_adj`,
  `Papers.arxiv_2511_02437.asymptotic_characterization_sirDkModel`

## Source correspondence

- `main.tex`: Section 4.1, Appendix D.3
  (`heteroRumorModel_rateMatrix_zero`–`five`), Section 4.2, and Appendix D.4
  (`sirDkModel_rateMatrix_zero`–`eight`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_02437

open Digraph Filter Finset Function Matrix MeasureTheory Relation Topology

/-! ### Private structural helpers -/

private lemma isAcyclic_of_level {V : Type*} {D : Digraph V} (lvl : V → ℕ)
    (hlvl : ∀ {u v : V}, D.Adj u v → lvl u < lvl v) : D.IsAcyclic := by
  have htr : ∀ {u v : V}, TransGen D.Adj u v → lvl u < lvl v := fun huv ↦ by
    induction huv with | single h => exact hlvl h | tail _ h ih => exact ih.trans (hlvl h)
  exact fun u hu ↦ Nat.lt_irrefl _ (htr hu)

private lemma integrableOn_of_isPersistent_of_dependencyGraph_adj {V : Type*} [Fintype V]
    [DecidableEq V] {M : DispersionModel V} {y : ℝ → V → ℝ} (hy : M.IsSolution y)
    (hacyc : M.transitionGraph.IsAcyclic) {i k : V} (hp : IsPersistent y i)
    (hadj : M.dependencyGraph.Adj i k) : IntegrableOn (fun t ↦ y t k) (Set.Ici 0) := by
  obtain ⟨hi_pos, hi_tendsto⟩ := isPersistent_iff.mp hp
  let C : ℝ := asymptoticLimit y i / 2
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp ((tendsto_order.mp hi_tendsto).1 C (half_lt_self hi_pos))
  let T₀ : ℝ := max T₁ 0; have hT₀ : 0 ≤ T₀ := le_max_right T₁ 0
  have hβ : 0 < M.rate i i k := (M.dependencyGraph_adj i k).mp hadj
  have hout_T₀ : IntegrableOn (fun t ↦ (M.rate i i k * C)⁻¹ * M.outflow (y t) i) (Set.Ici T₀) :=
    ((hy.integrableOn_outflow hacyc i).mono_set (Set.Ici_subset_Ici.mpr hT₀)).const_mul _
  have hy_T₀ : IntegrableOn (fun t ↦ y t k) (Set.Ici T₀) := by
    refine hout_T₀.mono' (((hy.continuousOn_apply k).mono
      (Set.Ici_subset_Ici.mpr hT₀)).aestronglyMeasurable measurableSet_Ici) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    have ht0 : 0 ≤ t := hT₀.trans ht; rw [Real.norm_of_nonneg (hy.nonneg ht0 k)]
    have hunit : M.rate i i k * y t k ≤ M.unitOutflowRate (y t) i := M.unitOutflowRate_def _ _ ▸
      single_le_sum (fun m _ ↦ mul_nonneg (M.rate_nonneg i i m) (hy.nonneg ht0 m)) (mem_univ k)
    refine (le_inv_mul_iff₀ (mul_pos hβ (half_pos hi_pos))).mpr ?_
    rw [M.outflow_def]
    calc (M.rate i i k * C) * y t k = C * (M.rate i i k * y t k) := by ring
      _ ≤ y t i * (M.rate i i k * y t k) := mul_le_mul_of_nonneg_right
          (hT₁ t ((le_max_left T₁ 0).trans ht)).le (mul_nonneg hβ.le (hy.nonneg ht0 k))
      _ ≤ y t i * M.unitOutflowRate (y t) i := mul_le_mul_of_nonneg_left hunit (hy.nonneg ht0 i)
  rw [← Set.Icc_union_Ici_eq_Ici hT₀]
  exact (((hy.continuousOn_apply k).mono Set.Icc_subset_Ici_self).integrableOn_Icc).union hy_T₀

private lemma sum_fin6 {M : Type*} [AddCommMonoid M] (f : Fin 6 → M) :
    ∑ k : Fin 6, f k = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ +
      f ⟨3, by decide⟩ + f ⟨4, by decide⟩ + f ⟨5, by decide⟩ := by simp only [Fin.sum_univ_six]; rfl
private lemma sum_fin9 {M : Type*} [AddCommMonoid M] (f : Fin 9 → M) :
    ∑ k : Fin 9, f k = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ +
      f ⟨3, by decide⟩ + f ⟨4, by decide⟩ + f ⟨5, by decide⟩ + f ⟨6, by decide⟩ +
      f ⟨7, by decide⟩ + f ⟨8, by decide⟩ := by rw [Fin.sum_univ_castSucc, Fin.sum_univ_eight]; rfl
private lemma all9 {P : Fin 9 → Prop} (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩)
    (h2 : P ⟨2, by decide⟩) (h3 : P ⟨3, by decide⟩) (h4 : P ⟨4, by decide⟩)
    (h5 : P ⟨5, by decide⟩) (h6 : P ⟨6, by decide⟩) (h7 : P ⟨7, by decide⟩)
    (h8 : P ⟨8, by decide⟩) : ∀ i : Fin 9, P i := fun ⟨i, hi⟩ ↦ by
  match i with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3 | 4 => exact h4
  | 5 => exact h5 | 6 => exact h6 | 7 => exact h7 | 8 => exact h8

/-! ### Section 4.1 & Appendix D.3: Six-state heterogeneous rumor model -/

/-- Off-diagonal transition rates of the six-state heterogeneous rumor model on `Fin 6`, indexing
low-activity (`0, 1, 2`) and high-activity (`3, 4, 5`) Ignorant, Spreader, and Stifler states. -/
noncomputable def heteroRumorOffDiagRate (k n m : Fin 6) : ℝ :=
  match k.1, n.1, m.1 with
  | 1, 0, 1 | 2, 1, 1 | 2, 1, 2 | 4, 3, 1 | 5, 4, 1 | 5, 4, 2 => 1 / 2
  | 1, 0, 4 | 2, 1, 4 | 2, 1, 5 => 1 / 4 | 4, 3, 4 | 5, 4, 4 | 5, 4, 5 => 1 | _, _, _ => 0
private lemma heteroRumorOffDiagRate_nonneg (k n m : Fin 6) :
    0 ≤ heteroRumorOffDiagRate k n m := by dsimp [heteroRumorOffDiagRate]; split <;> norm_num
/-- Diagonal outflow coefficients $\beta^n_{nm}$ of the six-state heterogeneous rumor model. -/
noncomputable def heteroRumorDiagRate (n m : Fin 6) : ℝ :=
  match n.1, m.1 with
  | 0, 1 | 1, 1 | 1, 2 | 3, 1 | 4, 1 | 4, 2 => 1 / 2
  | 0, 4 | 1, 4 | 1, 5 => 1 / 4 | 3, 4 | 4, 4 | 4, 5 => 1 | _, _ => 0
/-- The six-state heterogeneous rumor dispersion model on `Fin 6`. -/
noncomputable def heteroRumorModel : DispersionModel (Fin 6) :=
  DispersionModel.ofOffDiag heteroRumorOffDiagRate fun k n m _ ↦ heteroRumorOffDiagRate_nonneg k n m
/-- Off-diagonal rate evaluation for `heteroRumorModel`. -/
theorem heteroRumorModel_rate_of_ne {k n : Fin 6} (m : Fin 6) (hkn : k ≠ n) :
    heteroRumorModel.rate k n m = heteroRumorOffDiagRate k n m :=
  DispersionModel.ofOffDiag_rate_of_ne _ _ m hkn
/-- Diagonal outflow rate evaluation for `heteroRumorModel`. -/
theorem heteroRumorModel_rate_diag (n m : Fin 6) :
    heteroRumorModel.rate n n m = heteroRumorDiagRate n m := by
  rw [heteroRumorModel, DispersionModel.ofOffDiag_rate_self,
    Finset.sum_erase_eq_sub (Finset.mem_univ n), sum_fin6]
  fin_cases n <;> fin_cases m <;> norm_num [heteroRumorOffDiagRate, heteroRumorDiagRate]
/-- Entrywise formula for all six state rate matrices `heteroRumorModel.rateMatrix i`. -/
theorem heteroRumorModel_rateMatrix_apply (i n m : Fin 6) :
    heteroRumorModel.rateMatrix i n m =
      if n = i then -heteroRumorDiagRate i m else heteroRumorOffDiagRate i n m := by
  rw [DispersionModel.rateMatrix_apply]
  split_ifs with hni <;>
    [rw [heteroRumorModel_rate_diag]; exact heteroRumorModel_rate_of_ne m (Ne.symm hni)]
/-- Explicit matrix representation of `heteroRumorModel.rateMatrix 0` ($B_1$, Appendix D.3). -/
theorem heteroRumorModel_rateMatrix_zero :
    heteroRumorModel.rateMatrix 0 = Matrix.of ![
      ![0, -(1 / 2 : ℝ), 0, 0, -(1 / 4 : ℝ), 0],
      ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]] := by
  ext n m; rw [heteroRumorModel_rateMatrix_apply]
  fin_cases n <;> fin_cases m <;> norm_num [heteroRumorDiagRate, heteroRumorOffDiagRate]
/-- Explicit matrix representation of `heteroRumorModel.rateMatrix 1` ($B_2$, Appendix D.3). -/
theorem heteroRumorModel_rateMatrix_one :
    heteroRumorModel.rateMatrix 1 = Matrix.of ![
      ![0, (1 / 2 : ℝ), 0, 0, (1 / 4 : ℝ), 0],
      ![0, -(1 / 2 : ℝ), -(1 / 2 : ℝ), 0, -(1 / 4 : ℝ), -(1 / 4 : ℝ)],
      ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]] := by
  ext n m; rw [heteroRumorModel_rateMatrix_apply]
  fin_cases n <;> fin_cases m <;> norm_num [heteroRumorDiagRate, heteroRumorOffDiagRate]
/-- Explicit matrix representation of `heteroRumorModel.rateMatrix 2` ($B_3$, Appendix D.3). -/
theorem heteroRumorModel_rateMatrix_two :
    heteroRumorModel.rateMatrix 2 = Matrix.of ![
      ![0, 0, 0, 0, 0, 0],
      ![0, (1 / 2 : ℝ), (1 / 2 : ℝ), 0, (1 / 4 : ℝ), (1 / 4 : ℝ)],
      ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]] := by
  ext n m; rw [heteroRumorModel_rateMatrix_apply]
  fin_cases n <;> fin_cases m <;> norm_num [heteroRumorDiagRate, heteroRumorOffDiagRate]
/-- Explicit matrix representation of `heteroRumorModel.rateMatrix 3` ($B_4$, Appendix D.3). -/
theorem heteroRumorModel_rateMatrix_three :
    heteroRumorModel.rateMatrix 3 = Matrix.of ![
      ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0],
      ![0, -(1 / 2 : ℝ), 0, 0, -1, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]] := by
  ext n m; rw [heteroRumorModel_rateMatrix_apply]
  fin_cases n <;> fin_cases m <;> norm_num [heteroRumorDiagRate, heteroRumorOffDiagRate]
/-- Explicit matrix representation of `heteroRumorModel.rateMatrix 4` ($B_5$, Appendix D.3). -/
theorem heteroRumorModel_rateMatrix_four :
    heteroRumorModel.rateMatrix 4 = Matrix.of ![
      ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0],
      ![0, (1 / 2 : ℝ), 0, 0, 1, 0],
      ![0, -(1 / 2 : ℝ), -(1 / 2 : ℝ), 0, -1, -1], ![0, 0, 0, 0, 0, 0]] := by
  ext n m; rw [heteroRumorModel_rateMatrix_apply]
  fin_cases n <;> fin_cases m <;> norm_num [heteroRumorDiagRate, heteroRumorOffDiagRate]
/-- Explicit matrix representation of `heteroRumorModel.rateMatrix 5` ($B_6$, Appendix D.3). -/
theorem heteroRumorModel_rateMatrix_five :
    heteroRumorModel.rateMatrix 5 = Matrix.of ![
      ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0], ![0, (1 / 2 : ℝ), (1 / 2 : ℝ), 0, 1, 1],
      ![0, 0, 0, 0, 0, 0]] := by
  ext n m; rw [heteroRumorModel_rateMatrix_apply]
  fin_cases n <;> fin_cases m <;> norm_num [heteroRumorDiagRate, heteroRumorOffDiagRate]
/-- Exact four-edge characterization of `heteroRumorModel.transitionGraph`. -/
theorem heteroRumorModel_transitionGraph_adj (u v : Fin 6) :
    heteroRumorModel.transitionGraph.Adj u v ↔
      (u, v) ∈ ({(0, 1), (1, 2), (3, 4), (4, 5)} : Finset (Fin 6 × Fin 6)) := by
  rw [DispersionModel.transitionGraph_adj]; refine ⟨fun ⟨huv, m, hpos⟩ ↦ ?_, fun hmem ↦ ?_⟩
  · rw [heteroRumorModel_rate_of_ne m huv.symm] at hpos
    fin_cases u <;> fin_cases v <;>
      first | decide | (fin_cases m <;> norm_num [heteroRumorOffDiagRate] at hpos)
  · simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      refine ⟨by decide, 1, ?_⟩ <;>
      rw [heteroRumorModel_rate_of_ne 1 (by decide)] <;> norm_num [heteroRumorOffDiagRate]
/-- The transition graph of `heteroRumorModel` is acyclic. -/
theorem isAcyclic_transitionGraph_heteroRumorModel : heteroRumorModel.transitionGraph.IsAcyclic :=
  isAcyclic_of_level Fin.val fun {u v} huv ↦ by
    rw [heteroRumorModel_transitionGraph_adj] at huv
    revert huv; fin_cases u <;> fin_cases v <;> decide
/-- Exact twelve-edge characterization of `heteroRumorModel.dependencyGraph`. -/
theorem heteroRumorModel_dependencyGraph_adj (u v : Fin 6) :
    heteroRumorModel.dependencyGraph.Adj u v ↔
      (u, v) ∈ ({(0, 1), (0, 4), (3, 1), (3, 4), (1, 1), (1, 2), (1, 4), (1, 5),
        (4, 1), (4, 2), (4, 4), (4, 5)} : Finset (Fin 6 × Fin 6)) := by
  rw [DispersionModel.dependencyGraph_adj, heteroRumorModel_rate_diag]
  fin_cases u <;> fin_cases v <;> norm_num [heteroRumorDiagRate]
/-- States `2` and `5` are the exact sinks of `heteroRumorModel.dependencyGraph`. -/
theorem heteroRumorModel_isSink_dependencyGraph_iff (u : Fin 6) :
    heteroRumorModel.dependencyGraph.IsSink u ↔ u = 2 ∨ u = 5 := by
  simp only [Digraph.isSink_iff, heteroRumorModel_dependencyGraph_adj]; fin_cases u <;> decide
/-- Exact eight-edge characterization of `heteroRumorModel.sinkReducedDependencyGraph`. -/
theorem heteroRumorModel_sinkReducedDependencyGraph_adj (u v : Fin 6) :
    heteroRumorModel.sinkReducedDependencyGraph.Adj u v ↔
      (u, v) ∈ ({(0, 1), (0, 4), (3, 1), (3, 4), (1, 2), (1, 5), (4, 2), (4, 5)} :
        Finset (Fin 6 × Fin 6)) := by
  rw [DispersionModel.sinkReducedDependencyGraph_adj]
  simp only [heteroRumorModel_dependencyGraph_adj, heteroRumorModel_isSink_dependencyGraph_iff]
  fin_cases u <;> fin_cases v <;> decide
/-- The sink-reduced dependency graph of `heteroRumorModel` is acyclic. -/
theorem isAcyclic_sinkReducedDependencyGraph_heteroRumorModel :
    heteroRumorModel.sinkReducedDependencyGraph.IsAcyclic :=
  isAcyclic_of_level (fun u : Fin 6 ↦ u.1 % 3) fun {u v} huv ↦ by
    rw [heteroRumorModel_sinkReducedDependencyGraph_adj] at huv
    revert huv; fin_cases u <;> fin_cases v <;> decide
/-- Every solution of `heteroRumorModel` satisfies `IsDagMinus`. -/
theorem isDagMinus_heteroRumorModel {y : ℝ → Fin 6 → ℝ} (hy : heteroRumorModel.IsSolution y) :
    heteroRumorModel.IsDagMinus y :=
  hy.isDagMinus_of_isAcyclic_induce_not_adj_isSink isAcyclic_transitionGraph_heteroRumorModel
    (heteroRumorModel.isAcyclic_sinkReducedDependencyGraph_iff.mp
      isAcyclic_sinkReducedDependencyGraph_heteroRumorModel)
/-- Benchmark initial state $(0.48, 0.01, 0.01, 0.48, 0.01, 0.01)$ on `Fin 6`. -/
noncomputable def heteroRumorInit (i : Fin 6) : ℝ := if i = 0 ∨ i = 3 then 48 / 100 else 1 / 100
lemma heteroRumorInit_def (i : Fin 6) :
    heteroRumorInit i = if i = 0 ∨ i = 3 then 48 / 100 else 1 / 100 := by rfl
/-- Global forward solution existence for `heteroRumorModel` from `heteroRumorInit`. -/
theorem exists_isSolution_heteroRumorModel_init :
    ∃ y : ℝ → Fin 6 → ℝ, heteroRumorModel.IsSolution y ∧ y 0 = heteroRumorInit := by
  refine heteroRumorModel.exists_isSolution_of_init (fun i ↦ ?_) (fun i ↦ ?_)
    (by rw [sum_fin6]; norm_num [heteroRumorInit_def])
  all_goals fin_cases i <;> norm_num [heteroRumorInit_def]
/-- Asymptotic stability for every solution of `heteroRumorModel`. -/
theorem asymptotic_stability_heteroRumorModel {y : ℝ → Fin 6 → ℝ}
    (hy : heteroRumorModel.IsSolution y) (i : Fin 6) :
    asymptoticLimit y i ∈ Set.Icc 0 1 ∧
      Tendsto (fun t ↦ y t i) atTop (𝓝 (asymptoticLimit y i)) ∧
      Tendsto (deriv fun t ↦ y t i) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ heteroRumorModel.netFlow (y t) i) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ heteroRumorModel.outflow (y t) i) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ heteroRumorModel.inflow (y t) i) atTop (𝓝 0) :=
  hy.asymptotic_stability isAcyclic_transitionGraph_heteroRumorModel i
/-- Rate-magnitude and initial-state invariant asymptotic characterization for any six-state
dispersion model `M` with acyclic transition graph and the same sink-reduced dependency graph as
`heteroRumorModel`: `{0, 2, 3, 5}` persist, while `{1, 4}` vanish and are integrable. -/
theorem asymptotic_characterization_of_heteroRumor_graphs {M : DispersionModel (Fin 6)}
    {y : ℝ → Fin 6 → ℝ} (hy : M.IsSolution y) (hacyc : M.transitionGraph.IsAcyclic)
    (hsink_eq : M.sinkReducedDependencyGraph = heteroRumorModel.sinkReducedDependencyGraph) :
    (∀ i : Fin 6, IsPersistent y i ↔ i ∈ ({0, 2, 3, 5} : Finset (Fin 6))) ∧
      (∀ i : Fin 6, IsVanishing y i ↔ i ∈ ({1, 4} : Finset (Fin 6))) ∧
      (∀ i ∈ ({1, 4} : Finset (Fin 6)), IntegrableOn (fun t ↦ y t i) (Set.Ici 0)) := by
  have hsink_acyc : M.sinkReducedDependencyGraph.IsAcyclic :=
    hsink_eq.symm ▸ isAcyclic_sinkReducedDependencyGraph_heteroRumorModel
  have hdagm : M.IsDagMinus y := hy.isDagMinus_of_isAcyclic_induce_not_adj_isSink hacyc
    (M.isAcyclic_sinkReducedDependencyGraph_iff.mp hsink_acyc)
  let E : Finset (Fin 6 × Fin 6) := {(0, 1), (0, 4), (3, 1), (3, 4), (1, 2), (1, 5), (4, 2), (4, 5)}
  have hrec : ∀ i : Fin 6, IsPersistent y i ↔ ∀ j : Fin 6, (i, j) ∈ E → IsVanishing y j :=
    fun i ↦ (hy.isPersistent_iff_forall_sinkReducedDependencyGraph_adj_isVanishing hacyc
      hsink_acyc i).trans (forall_congr' fun j ↦ imp_congr_left
        (by rw [hsink_eq, heteroRumorModel_sinkReducedDependencyGraph_adj]))
  have hp2 : IsPersistent y 2 := (hrec 2).mpr fun j hj ↦ by simp [E] at hj
  have hp5 : IsPersistent y 5 := (hrec 5).mpr fun j hj ↦ by simp [E] at hj
  have hv1 : IsVanishing y 1 := (hy.not_isPersistent_iff_isVanishing hacyc 1).mp fun hp1 ↦
    hp2.not_isVanishing ((hrec 1).mp hp1 2 (by decide))
  have hv4 : IsVanishing y 4 := (hy.not_isPersistent_iff_isVanishing hacyc 4).mp fun hp4 ↦
    hp5.not_isVanishing ((hrec 4).mp hp4 5 (by decide))
  have hp0 : IsPersistent y 0 := (hrec 0).mpr fun j hj ↦ by
    fin_cases j <;> first | assumption | (simp [E] at hj)
  have hp3 : IsPersistent y 3 := (hrec 3).mpr fun j hj ↦ by
    fin_cases j <;> first | assumption | (simp [E] at hj)
  have hn1 := hv1.not_isPersistent; have hn4 := hv4.not_isPersistent
  have hpers : ∀ i : Fin 6, IsPersistent y i ↔ i ∈ ({0, 2, 3, 5} : Finset (Fin 6)) := fun i ↦ by
    fin_cases i <;> first | exact iff_of_true ‹_› (by decide) | exact iff_of_false ‹_› (by decide)
  have hvan : ∀ i : Fin 6, IsVanishing y i ↔ i ∈ ({1, 4} : Finset (Fin 6)) := fun i ↦ by
    rw [← hy.not_isPersistent_iff_isVanishing hacyc i, hpers i]; fin_cases i <;> decide
  exact ⟨hpers, hvan, fun i hi ↦ hy.integrableOn_of_isVanishing hacyc hdagm ((hvan i).mpr hi)⟩
/-- Complete asymptotic characterization for every solution `y` of `heteroRumorModel`: states
`{0, 2, 3, 5}` persist, while Spreaders `{1, 4}` vanish and are integrable on $[0, \infty)$. -/
theorem asymptotic_characterization_heteroRumorModel {y : ℝ → Fin 6 → ℝ}
    (hy : heteroRumorModel.IsSolution y) :
    (∀ i : Fin 6, IsPersistent y i ↔ i ∈ ({0, 2, 3, 5} : Finset (Fin 6))) ∧
      (∀ i : Fin 6, IsVanishing y i ↔ i ∈ ({1, 4} : Finset (Fin 6))) ∧
      (∀ i ∈ ({1, 4} : Finset (Fin 6)), IntegrableOn (fun t ↦ y t i) (Set.Ici 0)) :=
  asymptotic_characterization_of_heteroRumor_graphs hy
    isAcyclic_transitionGraph_heteroRumorModel rfl

/-! ### Section 4.1 (Figures 8c, 9b, 10b): Alternative six-state heterogeneous rumor model -/

/-- Off-diagonal transition rates of the alternative heterogeneous rumor model on `Fin 6`, setting
the high-activity Spreader–Stifler stifling rates `(5, 4, 2)` and `(5, 4, 5)` to `0`. -/
noncomputable def altHeteroRumorOffDiagRate (k n m : Fin 6) : ℝ :=
  if k = 5 ∧ n = 4 ∧ (m = 2 ∨ m = 5) then 0 else heteroRumorOffDiagRate k n m
lemma altHeteroRumorOffDiagRate_def (k n m : Fin 6) :
    altHeteroRumorOffDiagRate k n m =
      if k = 5 ∧ n = 4 ∧ (m = 2 ∨ m = 5) then 0 else heteroRumorOffDiagRate k n m := by rfl
private lemma altHeteroRumorOffDiagRate_nonneg (k n m : Fin 6) :
    0 ≤ altHeteroRumorOffDiagRate k n m := by
  rw [altHeteroRumorOffDiagRate_def]
  split_ifs <;> [exact le_rfl; exact heteroRumorOffDiagRate_nonneg k n m]

/-- The alternative six-state heterogeneous rumor dispersion model on `Fin 6`. -/
noncomputable def altHeteroRumorModel : DispersionModel (Fin 6) :=
  DispersionModel.ofOffDiag altHeteroRumorOffDiagRate fun k n m _ ↦
    altHeteroRumorOffDiagRate_nonneg k n m
/-- Off-diagonal rate evaluation for `altHeteroRumorModel`. -/
theorem altHeteroRumorModel_rate_of_ne {k n : Fin 6} (m : Fin 6) (hkn : k ≠ n) :
    altHeteroRumorModel.rate k n m = altHeteroRumorOffDiagRate k n m :=
  DispersionModel.ofOffDiag_rate_of_ne _ _ m hkn
/-- Diagonal outflow rates of `altHeteroRumorModel`. -/
theorem altHeteroRumorModel_rate_diag (n m : Fin 6) :
    altHeteroRumorModel.rate n n m =
      if n = 4 ∧ (m = 2 ∨ m = 5) then 0 else heteroRumorDiagRate n m := by
  rw [altHeteroRumorModel, DispersionModel.ofOffDiag_rate_self,
    Finset.sum_erase_eq_sub (Finset.mem_univ n), sum_fin6]
  fin_cases n <;> fin_cases m <;>
    norm_num [altHeteroRumorOffDiagRate_def, heteroRumorOffDiagRate, heteroRumorDiagRate]
/-- `altHeteroRumorModel` has the exact same transition graph as `heteroRumorModel`. -/
theorem altHeteroRumorModel_transitionGraph_eq :
    altHeteroRumorModel.transitionGraph = heteroRumorModel.transitionGraph := by
  ext u v; rw [DispersionModel.transitionGraph_adj, heteroRumorModel_transitionGraph_adj]
  refine ⟨fun ⟨huv, m, hpos⟩ ↦ ?_, fun hmem ↦ ?_⟩
  · rw [altHeteroRumorModel_rate_of_ne m huv.symm, altHeteroRumorOffDiagRate_def] at hpos
    fin_cases u <;> fin_cases v <;>
      first | decide | (fin_cases m <;> norm_num [heteroRumorOffDiagRate] at hpos)
  · simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      refine ⟨by decide, 1, ?_⟩ <;>
      rw [altHeteroRumorModel_rate_of_ne 1 (by decide), altHeteroRumorOffDiagRate_def] <;>
      norm_num [heteroRumorOffDiagRate]
/-- The transition graph of `altHeteroRumorModel` is acyclic. -/
theorem isAcyclic_transitionGraph_altHeteroRumorModel :
    altHeteroRumorModel.transitionGraph.IsAcyclic :=
  altHeteroRumorModel_transitionGraph_eq.symm ▸ isAcyclic_transitionGraph_heteroRumorModel
/-- Global forward solution existence for `altHeteroRumorModel` from `heteroRumorInit`. -/
theorem exists_isSolution_altHeteroRumorModel_init :
    ∃ y : ℝ → Fin 6 → ℝ, altHeteroRumorModel.IsSolution y ∧ y 0 = heteroRumorInit := by
  refine altHeteroRumorModel.exists_isSolution_of_init (fun i ↦ ?_) (fun i ↦ ?_)
    (by rw [sum_fin6]; norm_num [heteroRumorInit_def])
  all_goals fin_cases i <;> norm_num [heteroRumorInit_def]
/-- Asymptotic stability holds for every solution of `altHeteroRumorModel`. -/
theorem asymptotic_stability_altHeteroRumorModel {y : ℝ → Fin 6 → ℝ}
    (hy : altHeteroRumorModel.IsSolution y) (i : Fin 6) :
    asymptoticLimit y i ∈ Set.Icc 0 1 ∧
      Tendsto (fun t ↦ y t i) atTop (𝓝 (asymptoticLimit y i)) ∧
      Tendsto (deriv fun t ↦ y t i) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ altHeteroRumorModel.netFlow (y t) i) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ altHeteroRumorModel.outflow (y t) i) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ altHeteroRumorModel.inflow (y t) i) atTop (𝓝 0) :=
  hy.asymptotic_stability isAcyclic_transitionGraph_altHeteroRumorModel i
/-- Exact ten-edge characterization of `altHeteroRumorModel.dependencyGraph`. -/
theorem altHeteroRumorModel_dependencyGraph_adj (u v : Fin 6) :
    altHeteroRumorModel.dependencyGraph.Adj u v ↔
      (u, v) ∈ ({(0, 1), (0, 4), (3, 1), (3, 4), (1, 1), (1, 2), (1, 4), (1, 5),
        (4, 1), (4, 4)} : Finset (Fin 6 × Fin 6)) := by
  rw [DispersionModel.dependencyGraph_adj, altHeteroRumorModel_rate_diag]
  fin_cases u <;> fin_cases v <;> norm_num [heteroRumorDiagRate]
/-- `altHeteroRumorModel.dependencyGraph` removes `(4, 2)` and `(4, 5)` from the original graph. -/
theorem altHeteroRumorModel_dependencyGraph_adj_iff_removed (u v : Fin 6) :
    altHeteroRumorModel.dependencyGraph.Adj u v ↔
      heteroRumorModel.dependencyGraph.Adj u v ∧ (u, v) ≠ (4, 2) ∧ (u, v) ≠ (4, 5) := by
  rw [altHeteroRumorModel_dependencyGraph_adj, heteroRumorModel_dependencyGraph_adj]
  fin_cases u <;> fin_cases v <;> decide
/-- Complete asymptotic and integrability characterization for every solution `y` of
`altHeteroRumorModel`: Stiflers `{2, 5}` persist, `{0, 1, 3, 4}` vanish, Spreader `1` is integrable
on $[0, \infty)$, and Spreader `4` is non-integrable (hence decays subexponentially). -/
theorem asymptotic_characterization_altHeteroRumorModel {y : ℝ → Fin 6 → ℝ}
    (hy : altHeteroRumorModel.IsSolution y) :
    (∀ i : Fin 6, IsPersistent y i ↔ i ∈ ({2, 5} : Finset (Fin 6))) ∧
      (∀ i : Fin 6, IsVanishing y i ↔ i ∈ ({0, 1, 3, 4} : Finset (Fin 6))) ∧
      IntegrableOn (fun t ↦ y t 1) (Set.Ici 0) ∧
      ¬ IntegrableOn (fun t ↦ y t 4) (Set.Ici 0) ∧ ¬ HasExponentialDecay y 4 := by
  have hacyc := isAcyclic_transitionGraph_altHeteroRumorModel
  have hp2 : IsPersistent y 2 := hy.isPersistent_of_isSink_dependencyGraph hacyc
    (by simp only [Digraph.isSink_iff, altHeteroRumorModel_dependencyGraph_adj]; decide)
  have hp5 : IsPersistent y 5 := hy.isPersistent_of_isSink_dependencyGraph hacyc
    (by simp only [Digraph.isSink_iff, altHeteroRumorModel_dependencyGraph_adj]; decide)
  have hadj12 := (altHeteroRumorModel_dependencyGraph_adj 1 2).mpr (by decide)
  have hv1 : IsVanishing y 1 := (hy.not_isPersistent_iff_isVanishing hacyc 1).mp fun hp1 ↦
    hp2.not_isVanishing (hy.isVanishing_of_isPersistent_of_dependencyGraph_adj hacyc hp1 hadj12)
  have hint1 : IntegrableOn (fun t ↦ y t 1) (Set.Ici 0) :=
    hy.integrableOn_of_hasPersistentDependencySuccessor hacyc
      (DispersionModel.hasPersistentDependencySuccessor_iff.mpr ⟨2, hadj12, hp2⟩)
  have hadj44 := (altHeteroRumorModel_dependencyGraph_adj 4 4).mpr (by decide)
  have hv4 : IsVanishing y 4 := (hy.not_isPersistent_iff_isVanishing hacyc 4).mp fun hp4 ↦
    hp4.not_isVanishing (hy.isVanishing_of_isPersistent_of_dependencyGraph_adj hacyc hp4 hadj44)
  have hnot_int4 : ¬ IntegrableOn (fun t ↦ y t 4) (Set.Ici 0) := fun hint4 ↦ by
    refine hy.not_integrableOn_unitOutflowRate_of_isVanishing hv4 ?_
    have hunit : (fun t ↦ altHeteroRumorModel.unitOutflowRate (y t) 4) =
        fun t ↦ (1 / 2 : ℝ) * y t 1 + y t 4 := by
      funext t; rw [DispersionModel.unitOutflowRate_def, sum_fin6]
      norm_num [altHeteroRumorModel_rate_diag, heteroRumorDiagRate]
    rw [hunit]; exact (hint1.const_mul (1 / 2 : ℝ)).add hint4
  have hv0 : IsVanishing y 0 := (hy.not_isPersistent_iff_isVanishing hacyc 0).mp fun hp0 ↦
    hnot_int4 (integrableOn_of_isPersistent_of_dependencyGraph_adj hy hacyc hp0
      ((altHeteroRumorModel_dependencyGraph_adj 0 4).mpr (by decide)))
  have hv3 : IsVanishing y 3 := (hy.not_isPersistent_iff_isVanishing hacyc 3).mp fun hp3 ↦
    hnot_int4 (integrableOn_of_isPersistent_of_dependencyGraph_adj hy hacyc hp3
      ((altHeteroRumorModel_dependencyGraph_adj 3 4).mpr (by decide)))
  have hn0 := hv0.not_isPersistent; have hn1 := hv1.not_isPersistent
  have hn3 := hv3.not_isPersistent; have hn4 := hv4.not_isPersistent
  have hpers : ∀ i : Fin 6, IsPersistent y i ↔ i ∈ ({2, 5} : Finset (Fin 6)) := fun i ↦ by
    fin_cases i <;> first | exact iff_of_true ‹_› (by decide) | exact iff_of_false ‹_› (by decide)
  have hvan : ∀ i : Fin 6, IsVanishing y i ↔ i ∈ ({0, 1, 3, 4} : Finset (Fin 6)) := fun i ↦ by
    rw [← hy.not_isPersistent_iff_isVanishing hacyc i, hpers i]; fin_cases i <;> decide
  exact ⟨hpers, hvan, hint1, hnot_int4,
    fun hexp ↦ hnot_int4 (hy.integrableOn_of_hasExponentialDecay hexp)⟩
/-- Along every solution `y` of `altHeteroRumorModel`, state `4` has no persistent dependency
successor, and consequently `altHeteroRumorModel.IsDagMinus y` is unconditionally violated. -/
theorem not_isDagMinus_altHeteroRumorModel {y : ℝ → Fin 6 → ℝ}
    (hy : altHeteroRumorModel.IsSolution y) :
    ¬ altHeteroRumorModel.HasPersistentDependencySuccessor y 4 ∧
      ¬ altHeteroRumorModel.IsDagMinus y := by
  have hpers := (asymptotic_characterization_altHeteroRumorModel hy).1
  have hno4 : ¬ altHeteroRumorModel.HasPersistentDependencySuccessor y 4 := by
    rw [DispersionModel.hasPersistentDependencySuccessor_iff]; rintro ⟨k, hadj, hpk⟩
    rw [altHeteroRumorModel_dependencyGraph_adj] at hadj; rw [hpers k] at hpk
    revert hadj hpk; fin_cases k <;> decide
  refine ⟨hno4, fun hdagm ↦ ?_⟩
  have h44 := (altHeteroRumorModel_dependencyGraph_adj 4 4).mpr (by decide)
  obtain ⟨j, hjC, hjP⟩ := (DispersionModel.isDagMinus_iff.mp hdagm) {4} ⟨4, rfl⟩
    (.single (Digraph.induce_adj.mpr h44))
  exact hno4 (Set.mem_singleton_iff.mp hjC ▸ hjP)

/-! ### Section 4.2 & Appendix D.4: Coupled nine-state SIR–DK hybrid model -/

/-- Grid bijection `Fin 3 × Fin 3 ≃ Fin 9` encoding `(sirRole, dkRole) ↦ 3 * sirRole + dkRole` for
Susceptible/Infectious/Recovered rows and Ignorant/Spreader/Stifler columns. -/
def sirDkStateEquiv : Fin 3 × Fin 3 ≃ Fin 9 where
  toFun p := ⟨3 * p.1.1 + p.2.1, by omega⟩
  invFun i := (⟨i.1 / 3, by omega⟩, ⟨i.1 % 3, by omega⟩)
  left_inv p := by rcases p with ⟨⟨s, hs⟩, ⟨d, hd⟩⟩; ext <;> dsimp <;> omega
  right_inv i := by rcases i with ⟨v, hv⟩; ext; dsimp; omega
@[simp, grind =] theorem coe_sirDkStateEquiv (p : Fin 3 × Fin 3) :
    (sirDkStateEquiv p : ℕ) = 3 * (p.1 : ℕ) + (p.2 : ℕ) := by rfl
@[simp, grind =] theorem sirDkStateEquiv_symm_apply (i : Fin 9) :
    sirDkStateEquiv.symm i = (⟨i.1 / 3, by omega⟩, ⟨i.1 % 3, by omega⟩) := by rfl

/-- Off-diagonal transition rates $\beta^k_{nm}$ ($k \ne n$) of the nine-state coupled SIR–DK model
with rumor rates $q, r$, infection rates $p_1, p_2, p_3$, and recovery rate $\alpha$. -/
def sirDkOffDiagRate (q r p₁ p₂ p₃ α : ℝ) (k n m : Fin 9) : ℝ :=
  match k.1, n.1, m.1 with
  | 1, 0, 1 | 1, 0, 7 | 7, 6, 1 | 7, 6, 4 | 7, 6, 7 => q | 1, 0, 4 => q * (1 - p₁)
  | 2, 1, 1 | 2, 1, 2 | 2, 1, 7 | 2, 1, 8
  | 8, 7, 1 | 8, 7, 2 | 8, 7, 4 | 8, 7, 5 | 8, 7, 7 | 8, 7, 8 => r
  | 2, 1, 4 | 2, 1, 5 => r * (1 - p₂)
  | 3, 0, 3 | 3, 0, 5 => p₁ | 3, 0, 4 => p₁ * (1 - q) | 4, 0, 4 => q * p₁ | 4, 1, 3 => p₂
  | 4, 1, 4 | 4, 1, 5 => p₂ * (1 - r) | 4, 3, 1 | 4, 3, 4 | 4, 3, 7 => q * (1 - α)
  | 5, 1, 4 | 5, 1, 5 => r * p₂ | 5, 2, 3 | 5, 2, 4 | 5, 2, 5 => p₃
  | 5, 4, 1 | 5, 4, 2 | 5, 4, 4 | 5, 4, 5 | 5, 4, 7 | 5, 4, 8 => r * (1 - α)
  | 6, 3, 1 | 6, 3, 4 | 6, 3, 7 => α * (1 - q)
  | 6, 3, _ | 7, 4, 0 | 7, 4, 3 | 7, 4, 6 | 8, 5, _ => α
  | 7, 3, 1 | 7, 3, 4 | 7, 3, 7 => α * q | 7, 4, _ => α * (1 - r)
  | 8, 4, 1 | 8, 4, 2 | 8, 4, 4 | 8, 4, 5 | 8, 4, 7 | 8, 4, 8 => r * α
  | _, _, _ => 0
private lemma sirDkOffDiagRate_eq_zero_of_le (q r p₁ p₂ p₃ α : ℝ) {k n : Fin 9} (m : Fin 9)
    (hkn : k ≤ n) : sirDkOffDiagRate q r p₁ p₂ p₃ α k n m = 0 := by
  have hle : k.1 ≤ n.1 := hkn; dsimp [sirDkOffDiagRate]; split <;> first | rfl | omega
/-- Diagonal outflow coefficients $\beta^n_{nm}$ of the nine-state coupled SIR–DK model. -/
def sirDkDiagRate (q r p₁ p₂ p₃ α : ℝ) (n m : Fin 9) : ℝ :=
  match n.1, m.1 with
  | 0, 1 | 0, 7 | 6, 1 | 6, 4 | 6, 7 => q | 0, 3 | 0, 5 => p₁
  | 0, 4 => q * p₁ + (1 - q) * p₁ + q * (1 - p₁)
  | 1, 1 | 1, 2 | 1, 7 | 1, 8 | 7, 1 | 7, 2 | 7, 4 | 7, 5 | 7, 7 | 7, 8 => r | 1, 3 => p₂
  | 1, 4 | 1, 5 => r * p₂ + (1 - r) * p₂ + r * (1 - p₂) | 2, 3 | 2, 4 | 2, 5 => p₃
  | 3, 1 | 3, 4 | 3, 7 => α * q + (1 - α) * q + α * (1 - q)
  | 3, _ | 4, 0 | 4, 3 | 4, 6 | 5, _ => α | 4, _ => α * r + (1 - α) * r + α * (1 - r)
  | _, _ => 0
/-- Benchmark initial state $(0.92, 0.01, \dots, 0.01)$ for the nine-state SIR–DK model. -/
noncomputable def sirDkInit (i : Fin 9) : ℝ := if i = 0 then 92 / 100 else 1 / 100
lemma sirDkInit_def (i : Fin 9) : sirDkInit i = if i = 0 then 92 / 100 else 1 / 100 := by rfl

section SirDkClosed
variable {q r p₁ p₂ p₃ α : ℝ} (hq : q ∈ Set.Icc 0 1) (hr : r ∈ Set.Icc 0 1)
  (hp₁ : p₁ ∈ Set.Icc 0 1) (hp₂ : p₂ ∈ Set.Icc 0 1)
  (hp₃ : p₃ ∈ Set.Icc 0 1) (hα : α ∈ Set.Icc 0 1)
include hq hr hp₁ hp₂ hp₃ hα in
private lemma sirDkOffDiagRate_nonneg (k n m : Fin 9) :
    0 ≤ sirDkOffDiagRate q r p₁ p₂ p₃ α k n m := by
  have hq0 := hq.1; have hr0 := hr.1; have hp₁0 := hp₁.1
  have hp₂0 := hp₂.1; have hp₃0 := hp₃.1; have hα0 := hα.1
  have hq' := sub_nonneg.mpr hq.2; have hr' := sub_nonneg.mpr hr.2
  have hp₁' := sub_nonneg.mpr hp₁.2; have hp₂' := sub_nonneg.mpr hp₂.2
  have hα' := sub_nonneg.mpr hα.2; dsimp [sirDkOffDiagRate]; split <;> positivity
/-- The nine-state coupled SIR–DK dispersion model on `Fin 9` for parameters in $[0, 1]$. -/
def sirDkModel (q r p₁ p₂ p₃ α : ℝ) (hq : q ∈ Set.Icc 0 1) (hr : r ∈ Set.Icc 0 1)
    (hp₁ : p₁ ∈ Set.Icc 0 1) (hp₂ : p₂ ∈ Set.Icc 0 1) (hp₃ : p₃ ∈ Set.Icc 0 1)
    (hα : α ∈ Set.Icc 0 1) : DispersionModel (Fin 9) :=
  DispersionModel.ofOffDiag (sirDkOffDiagRate q r p₁ p₂ p₃ α) fun k n m _ ↦
    sirDkOffDiagRate_nonneg hq hr hp₁ hp₂ hp₃ hα k n m
/-- Off-diagonal rate evaluation for `sirDkModel`. -/
theorem sirDkModel_rate_of_ne {k n : Fin 9} (m : Fin 9) (hkn : k ≠ n) :
    (sirDkModel q r p₁ p₂ p₃ α hq hr hp₁ hp₂ hp₃ hα).rate k n m =
      sirDkOffDiagRate q r p₁ p₂ p₃ α k n m :=
  DispersionModel.ofOffDiag_rate_of_ne _ _ m hkn
private lemma sum_fin9_erase_eq {f : Fin 9 → ℝ} {n : Fin 9} {a0 a1 a2 a3 a4 a5 a6 a7 a8 an d : ℝ}
    (h0 : f ⟨0, by decide⟩ = a0) (h1 : f ⟨1, by decide⟩ = a1) (h2 : f ⟨2, by decide⟩ = a2)
    (h3 : f ⟨3, by decide⟩ = a3) (h4 : f ⟨4, by decide⟩ = a4) (h5 : f ⟨5, by decide⟩ = a5)
    (h6 : f ⟨6, by decide⟩ = a6) (h7 : f ⟨7, by decide⟩ = a7) (h8 : f ⟨8, by decide⟩ = a8)
    (hn : f n = an) (hd : a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 - an = d) :
    ∑ x ∈ univ.erase n, f x = d := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ n), sum_fin9, h0, h1, h2, h3, h4, h5, h6, h7, h8,
    hn, hd]
private def sirDkDiagEq (q r p₁ p₂ p₃ α : ℝ) (n m : Fin 9) : Prop :=
  ∑ x ∈ univ.erase n, sirDkOffDiagRate q r p₁ p₂ p₃ α x n m = sirDkDiagRate q r p₁ p₂ p₃ α n m
private lemma sirDkDiag_row0 (m : Fin 9) : sirDkDiagEq q r p₁ p₂ p₃ α ⟨0, by decide⟩ m := by
  refine sum_fin9_erase_eq (a0 := 0) (a2 := 0) (a5 := 0) (a6 := 0) (a7 := 0) (a8 := 0) (an := 0)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  simp only [zero_add, add_zero, sub_zero]; revert m
  refine all9 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sirDkOffDiagRate, sirDkDiagRate]; ring
private lemma sirDkDiag_row1 (m : Fin 9) : sirDkDiagEq q r p₁ p₂ p₃ α ⟨1, by decide⟩ m := by
  refine sum_fin9_erase_eq (a0 := 0) (a1 := 0) (a3 := 0) (a6 := 0) (a7 := 0) (a8 := 0) (an := 0)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  simp only [zero_add, add_zero, sub_zero]; revert m
  refine all9 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sirDkOffDiagRate, sirDkDiagRate] <;> ring
private lemma sirDkDiag_row3 (m : Fin 9) : sirDkDiagEq q r p₁ p₂ p₃ α ⟨3, by decide⟩ m := by
  refine sum_fin9_erase_eq (a0 := 0) (a1 := 0) (a2 := 0) (a3 := 0) (a5 := 0) (a8 := 0) (an := 0)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  simp only [zero_add, add_zero, sub_zero]; revert m
  refine all9 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sirDkOffDiagRate, sirDkDiagRate] <;> ring
private lemma sirDkDiag_row4 (m : Fin 9) : sirDkDiagEq q r p₁ p₂ p₃ α ⟨4, by decide⟩ m := by
  refine sum_fin9_erase_eq (a0 := 0) (a1 := 0) (a2 := 0) (a3 := 0) (a4 := 0) (a6 := 0) (an := 0)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  simp only [zero_add, add_zero, sub_zero]; revert m
  refine all9 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num [sirDkOffDiagRate, sirDkDiagRate] <;> ring
private lemma sirDkDiag_2567 (m : Fin 9) :
    sirDkDiagEq q r p₁ p₂ p₃ α ⟨2, by decide⟩ m ∧ sirDkDiagEq q r p₁ p₂ p₃ α ⟨5, by decide⟩ m ∧
      sirDkDiagEq q r p₁ p₂ p₃ α ⟨6, by decide⟩ m ∧
      sirDkDiagEq q r p₁ p₂ p₃ α ⟨7, by decide⟩ m := by
  refine ⟨sum_fin9_erase_eq (a0 := 0) (a1 := 0) (a2 := 0) (a3 := 0) (a4 := 0) (a6 := 0) (a7 := 0)
    (a8 := 0) (an := 0) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_, sum_fin9_erase_eq (a0 := 0)
    (a1 := 0) (a2 := 0) (a3 := 0) (a4 := 0) (a5 := 0) (a6 := 0) (a7 := 0) (an := 0) rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl ?_, sum_fin9_erase_eq (a0 := 0) (a1 := 0) (a2 := 0) (a3 := 0)
    (a4 := 0) (a5 := 0) (a6 := 0) (a8 := 0) (an := 0) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_,
    sum_fin9_erase_eq (a0 := 0) (a1 := 0) (a2 := 0) (a3 := 0) (a4 := 0) (a5 := 0) (a6 := 0)
    (a7 := 0) (an := 0) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_⟩; all_goals
    simp only [zero_add, add_zero, sub_zero]; revert m
    exact all9 rfl rfl rfl rfl rfl rfl rfl rfl rfl
/-- Diagonal outflow rate evaluation for `sirDkModel`, verifying conservation of every diagonal row
of the nine coupled SIR–DK rate matrices. -/
theorem sirDkModel_rate_diag (n m : Fin 9) :
    (sirDkModel q r p₁ p₂ p₃ α hq hr hp₁ hp₂ hp₃ hα).rate n n m =
      sirDkDiagRate q r p₁ p₂ p₃ α n m := by
  rw [sirDkModel, DispersionModel.ofOffDiag_rate_self]
  have hrst := sirDkDiag_2567 (q := q) (r := r) (p₁ := p₁) (p₂ := p₂) (p₃ := p₃) (α := α) m
  have h8 : sirDkDiagEq q r p₁ p₂ p₃ α ⟨8, by decide⟩ m := Finset.sum_eq_zero fun x _ ↦
    sirDkOffDiagRate_eq_zero_of_le _ _ _ _ _ _ m (Nat.le_of_lt_succ x.2)
  revert n; exact all9 (sirDkDiag_row0 m) (sirDkDiag_row1 m) hrst.1 (sirDkDiag_row3 m)
    (sirDkDiag_row4 m) hrst.2.1 hrst.2.2.1 hrst.2.2.2 h8
/-- Entrywise formula for all nine state rate matrices `rateMatrix i` of `sirDkModel`. -/
theorem sirDkModel_rateMatrix_apply (i n m : Fin 9) :
    (sirDkModel q r p₁ p₂ p₃ α hq hr hp₁ hp₂ hp₃ hα).rateMatrix i n m =
      if n = i then -sirDkDiagRate q r p₁ p₂ p₃ α i m
      else sirDkOffDiagRate q r p₁ p₂ p₃ α i n m := by
  rw [DispersionModel.rateMatrix_apply]
  split_ifs with hni <;>
    [rw [sirDkModel_rate_diag]; exact sirDkModel_rate_of_ne hq hr hp₁ hp₂ hp₃ hα m (Ne.symm hni)]
/-- Explicit matrix representation of `sirDkModel.rateMatrix 0` ($B_1$, Appendix D.4). -/
theorem sirDkModel_rateMatrix_zero :
    (sirDkModel q r p₁ p₂ p₃ α hq hr hp₁ hp₂ hp₃ hα).rateMatrix 0 = Matrix.of ![
      ![0, -q, 0, -p₁, -(q * p₁ + (1 - q) * p₁ + q * (1 - p₁)), -p₁, 0, -q, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0]] := by
  ext n m; rw [sirDkModel_rateMatrix_apply]; revert n m
  refine all9 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> refine all9 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    first | rfl | exact neg_zero
/-- Explicit matrix representation of `sirDkModel.rateMatrix 1` ($B_2$, Appendix D.4). -/
theorem sirDkModel_rateMatrix_one :
    (sirDkModel q r p₁ p₂ p₃ α hq hr hp₁ hp₂ hp₃ hα).rateMatrix 1 = Matrix.of ![
      ![0, q, 0, 0, q * (1 - p₁), 0, 0, q, 0],
      ![0, -r, -r, -p₂, -(r * p₂ + (1 - r) * p₂ + r * (1 - p₂)),
        -(r * p₂ + (1 - r) * p₂ + r * (1 - p₂)), 0, -r, -r],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0]] := by
  ext n m; rw [sirDkModel_rateMatrix_apply]; revert n m
  refine all9 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> refine all9 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    first | rfl | exact neg_zero
/-- Explicit matrix representation of `sirDkModel.rateMatrix 2` ($B_3$, Appendix D.4). -/
theorem sirDkModel_rateMatrix_two :
    (sirDkModel q r p₁ p₂ p₃ α hq hr hp₁ hp₂ hp₃ hα).rateMatrix 2 = Matrix.of ![
      ![0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, r, r, 0, r * (1 - p₂), r * (1 - p₂), 0, r, r],
      ![0, 0, 0, -p₃, -p₃, -p₃, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0]] := by
  ext n m; rw [sirDkModel_rateMatrix_apply]; revert n m
  refine all9 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> refine all9 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    first | rfl | exact neg_zero
/-- Explicit matrix representation of `sirDkModel.rateMatrix 3` ($B_4$, Appendix D.4). -/
theorem sirDkModel_rateMatrix_three :
    (sirDkModel q r p₁ p₂ p₃ α hq hr hp₁ hp₂ hp₃ hα).rateMatrix 3 = Matrix.of ![
      ![0, 0, 0, p₁, p₁ * (1 - q), p₁, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![-α, -(α * q + (1 - α) * q + α * (1 - q)), -α, -α,
        -(α * q + (1 - α) * q + α * (1 - q)), -α, -α,
        -(α * q + (1 - α) * q + α * (1 - q)), -α],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0]] := by
  ext n m; rw [sirDkModel_rateMatrix_apply]; revert n m
  refine all9 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> refine all9 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rfl
/-- Explicit matrix representation of `sirDkModel.rateMatrix 4` ($B_5$, Appendix D.4). -/
theorem sirDkModel_rateMatrix_four :
    (sirDkModel q r p₁ p₂ p₃ α hq hr hp₁ hp₂ hp₃ hα).rateMatrix 4 = Matrix.of ![
      ![0, 0, 0, 0, q * p₁, 0, 0, 0, 0],
      ![0, 0, 0, p₂, p₂ * (1 - r), p₂ * (1 - r), 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, q * (1 - α), 0, 0, q * (1 - α), 0, 0, q * (1 - α), 0],
      ![-α, -(α * r + (1 - α) * r + α * (1 - r)),
        -(α * r + (1 - α) * r + α * (1 - r)), -α,
        -(α * r + (1 - α) * r + α * (1 - r)),
        -(α * r + (1 - α) * r + α * (1 - r)), -α,
        -(α * r + (1 - α) * r + α * (1 - r)),
        -(α * r + (1 - α) * r + α * (1 - r))],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0]] := by
  ext n m; rw [sirDkModel_rateMatrix_apply]; revert n m
  refine all9 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> refine all9 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rfl
/-- Explicit matrix representation of `sirDkModel.rateMatrix 5` ($B_6$, Appendix D.4). -/
theorem sirDkModel_rateMatrix_five :
    (sirDkModel q r p₁ p₂ p₃ α hq hr hp₁ hp₂ hp₃ hα).rateMatrix 5 = Matrix.of ![
      ![0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, r * p₂, r * p₂, 0, 0, 0],
      ![0, 0, 0, p₃, p₃, p₃, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, r * (1 - α), r * (1 - α), 0, r * (1 - α), r * (1 - α), 0,
        r * (1 - α), r * (1 - α)],
      ![-α, -α, -α, -α, -α, -α, -α, -α, -α],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0]] := by
  ext n m; rw [sirDkModel_rateMatrix_apply]; revert n m
  refine all9 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> refine all9 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rfl
/-- Explicit matrix representation of `sirDkModel.rateMatrix 6` ($B_7$, Appendix D.4). -/
theorem sirDkModel_rateMatrix_six :
    (sirDkModel q r p₁ p₂ p₃ α hq hr hp₁ hp₂ hp₃ hα).rateMatrix 6 = Matrix.of ![
      ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![α, α * (1 - q), α, α, α * (1 - q), α, α, α * (1 - q), α],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, -q, 0, 0, -q, 0, 0, -q, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0]] := by
  ext n m; rw [sirDkModel_rateMatrix_apply]; revert n m
  refine all9 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> refine all9 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    first | rfl | exact neg_zero
/-- Explicit matrix representation of `sirDkModel.rateMatrix 7` ($B_8$, Appendix D.4). -/
theorem sirDkModel_rateMatrix_seven :
    (sirDkModel q r p₁ p₂ p₃ α hq hr hp₁ hp₂ hp₃ hα).rateMatrix 7 = Matrix.of ![
      ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, α * q, 0, 0, α * q, 0, 0, α * q, 0],
      ![α, α * (1 - r), α * (1 - r), α, α * (1 - r), α * (1 - r), α,
        α * (1 - r), α * (1 - r)],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, q, 0, 0, q, 0, 0, q, 0],
      ![0, -r, -r, 0, -r, -r, 0, -r, -r], ![0, 0, 0, 0, 0, 0, 0, 0, 0]] := by
  ext n m; rw [sirDkModel_rateMatrix_apply]; revert n m
  refine all9 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> refine all9 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    first | rfl | exact neg_zero
/-- Explicit matrix representation of `sirDkModel.rateMatrix 8` ($B_9$, Appendix D.4). -/
theorem sirDkModel_rateMatrix_eight :
    (sirDkModel q r p₁ p₂ p₃ α hq hr hp₁ hp₂ hp₃ hα).rateMatrix 8 = Matrix.of ![
      ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, r * α, r * α, 0, r * α, r * α, 0, r * α, r * α],
      ![α, α, α, α, α, α, α, α, α], ![0, 0, 0, 0, 0, 0, 0, 0, 0],
      ![0, r, r, 0, r, r, 0, r, r], ![0, 0, 0, 0, 0, 0, 0, 0, 0]] := by
  ext n m; rw [sirDkModel_rateMatrix_apply]; revert n m
  refine all9 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> refine all9 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    first | rfl | exact neg_zero
/-- For all parameter choices in $[0, 1]^6$, the transition graph of `sirDkModel` is acyclic. -/
theorem isAcyclic_transitionGraph_sirDkModel :
    (sirDkModel q r p₁ p₂ p₃ α hq hr hp₁ hp₂ hp₃ hα).transitionGraph.IsAcyclic :=
  isAcyclic_of_level Fin.val fun {u v} huv ↦ by
    obtain ⟨huv_ne, m, hpos⟩ := (DispersionModel.transitionGraph_adj _ u v).mp huv
    rw [sirDkModel_rate_of_ne hq hr hp₁ hp₂ hp₃ hα m huv_ne.symm] at hpos
    by_contra! hle; exact lt_irrefl 0 (sirDkOffDiagRate_eq_zero_of_le q r p₁ p₂ p₃ α m hle ▸ hpos)
/-- Global forward solution existence for `sirDkModel` from `sirDkInit` across $[0, 1]^6$. -/
theorem exists_isSolution_sirDkModel_init :
    ∃ y : ℝ → Fin 9 → ℝ,
      (sirDkModel q r p₁ p₂ p₃ α hq hr hp₁ hp₂ hp₃ hα).IsSolution y ∧ y 0 = sirDkInit := by
  refine (sirDkModel q r p₁ p₂ p₃ α hq hr hp₁ hp₂ hp₃ hα).exists_isSolution_of_init
    (fun i ↦ ?_) (fun i ↦ ?_) (by rw [sum_fin9]; norm_num [sirDkInit_def])
  all_goals fin_cases i <;> norm_num [sirDkInit_def]
/-- Asymptotic stability for every solution of `sirDkModel` across all parameters in $[0, 1]^6$. -/
theorem asymptotic_stability_sirDkModel {y : ℝ → Fin 9 → ℝ}
    (hy : (sirDkModel q r p₁ p₂ p₃ α hq hr hp₁ hp₂ hp₃ hα).IsSolution y) (i : Fin 9) :
    let M := sirDkModel q r p₁ p₂ p₃ α hq hr hp₁ hp₂ hp₃ hα
    asymptoticLimit y i ∈ Set.Icc 0 1 ∧
      Tendsto (fun t ↦ y t i) atTop (𝓝 (asymptoticLimit y i)) ∧
      Tendsto (deriv fun t ↦ y t i) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ M.netFlow (y t) i) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ M.outflow (y t) i) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ M.inflow (y t) i) atTop (𝓝 0) :=
  hy.asymptotic_stability (isAcyclic_transitionGraph_sirDkModel hq hr hp₁ hp₂ hp₃ hα) i
end SirDkClosed
/-- The sixteen directed transition edges of `sirDkModel` under interior parameters $(0, 1)^6$. -/
def sirDkTransitionEdges : Finset (Fin 9 × Fin 9) :=
  {(0, 1), (1, 2), (0, 3), (0, 4), (1, 4), (1, 5), (2, 5), (3, 4),
    (4, 5), (3, 6), (3, 7), (4, 7), (4, 8), (5, 8), (6, 7), (7, 8)}
lemma sirDkTransitionEdges_def :
    sirDkTransitionEdges = {(0, 1), (1, 2), (0, 3), (0, 4), (1, 4), (1, 5), (2, 5), (3, 4),
      (4, 5), (3, 6), (3, 7), (4, 7), (4, 8), (5, 8), (6, 7), (7, 8)} := by rfl
/-- Grid characterization of `sirDkTransitionEdges`: `(u, v)` is a transition edge if and only if
`u ≠ v` and `sirDkStateEquiv.symm v` advances each coordinate of `sirDkStateEquiv.symm u` by `0` or
`1`. -/
theorem sirDkTransitionEdges_iff_grid (u v : Fin 9) :
    (u, v) ∈ sirDkTransitionEdges ↔
      u ≠ v ∧ (sirDkStateEquiv.symm u).1.1 ≤ (sirDkStateEquiv.symm v).1.1 ∧
        (sirDkStateEquiv.symm v).1.1 ≤ (sirDkStateEquiv.symm u).1.1 + 1 ∧
        (sirDkStateEquiv.symm u).2.1 ≤ (sirDkStateEquiv.symm v).2.1 ∧
        (sirDkStateEquiv.symm v).2.1 ≤ (sirDkStateEquiv.symm u).2.1 + 1 := by
  rw [sirDkTransitionEdges_def]; fin_cases u <;> fin_cases v <;> decide
/-- Rumor-side component of the SIR–DK dependency graph: Ignorants `{0, 3, 6}` depend on Spreaders
`{1, 4, 7}`, and Spreaders `{1, 4, 7}` depend on Spreaders and Stiflers `{1, 2, 4, 5, 7, 8}`. -/
def sirDkRumorDependencyGraph : Digraph (Fin 9) where
  Adj u v := (u ∈ ({0, 3, 6} : Finset (Fin 9)) ∧ v ∈ ({1, 4, 7} : Finset (Fin 9))) ∨
    (u ∈ ({1, 4, 7} : Finset (Fin 9)) ∧ v ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9)))
@[simp, grind =] theorem sirDkRumorDependencyGraph_adj (u v : Fin 9) :
    sirDkRumorDependencyGraph.Adj u v ↔
      (u ∈ ({0, 3, 6} : Finset (Fin 9)) ∧ v ∈ ({1, 4, 7} : Finset (Fin 9))) ∨
        (u ∈ ({1, 4, 7} : Finset (Fin 9)) ∧ v ∈ ({1, 2, 4, 5, 7, 8} : Finset (Fin 9))) := by rfl
/-- Epidemic-side component of the SIR–DK dependency graph: Susceptibles `{0, 1, 2}` depend on
Infectious `{3, 4, 5}`, and Infectious `{3, 4, 5}` depend on all nine states. -/
def sirDkEpidemicDependencyGraph : Digraph (Fin 9) where
  Adj u v := (u ∈ ({0, 1, 2} : Finset (Fin 9)) ∧ v ∈ ({3, 4, 5} : Finset (Fin 9))) ∨
    u ∈ ({3, 4, 5} : Finset (Fin 9))
@[simp, grind =] theorem sirDkEpidemicDependencyGraph_adj (u v : Fin 9) :
    sirDkEpidemicDependencyGraph.Adj u v ↔
      (u ∈ ({0, 1, 2} : Finset (Fin 9)) ∧ v ∈ ({3, 4, 5} : Finset (Fin 9))) ∨
        u ∈ ({3, 4, 5} : Finset (Fin 9)) := by rfl
/-- The sixteen directed edges of the modified (sink-reduced) dependency graph of `sirDkModel`. -/
def sirDkModifiedEdges : Finset (Fin 9 × Fin 9) :=
  {(1, 8), (3, 8), (4, 8), (5, 8), (7, 8), (0, 1), (0, 3), (0, 4), (0, 5), (0, 7),
    (2, 3), (2, 4), (2, 5), (6, 1), (6, 4), (6, 7)}
lemma sirDkModifiedEdges_def :
    sirDkModifiedEdges = {(1, 8), (3, 8), (4, 8), (5, 8), (7, 8), (0, 1), (0, 3), (0, 4),
      (0, 5), (0, 7), (2, 3), (2, 4), (2, 5), (6, 1), (6, 4), (6, 7)} := by rfl
private lemma isAcyclic_of_sirDkModifiedEdges {D : Digraph (Fin 9)}
    (hmod : ∀ u v : Fin 9, D.Adj u v ↔ (u, v) ∈ sirDkModifiedEdges) : D.IsAcyclic :=
  isAcyclic_of_level
    (fun u : Fin 9 ↦ if u = 8 then 2 else if u = 0 ∨ u = 2 ∨ u = 6 then 0 else 1) fun {u v} huv ↦ by
    rw [hmod u v, sirDkModifiedEdges_def] at huv; revert huv; fin_cases u <;> fin_cases v <;> decide
/-- Parameter and initial-state invariant asymptotic characterization for any nine-state dispersion
model `M` with acyclic transition graph whose sink-reduced dependency graph has edge set
`sirDkModifiedEdges`: `{0, 2, 6, 8}` persist, while `{1, 3, 4, 5, 7}` vanish and are integrable. -/
theorem asymptotic_characterization_of_sirDk_graphs {M : DispersionModel (Fin 9)}
    {y : ℝ → Fin 9 → ℝ} (hy : M.IsSolution y) (hacyc : M.transitionGraph.IsAcyclic)
    (hmod : ∀ u v : Fin 9, M.sinkReducedDependencyGraph.Adj u v ↔ (u, v) ∈ sirDkModifiedEdges) :
    (∀ i : Fin 9, IsPersistent y i ↔ i ∈ ({0, 2, 6, 8} : Finset (Fin 9))) ∧
      (∀ i : Fin 9, IsVanishing y i ↔ i ∈ ({1, 3, 4, 5, 7} : Finset (Fin 9))) ∧
      (∀ i ∈ ({1, 3, 4, 5, 7} : Finset (Fin 9)), IntegrableOn (fun t ↦ y t i) (Set.Ici 0)) := by
  have hsink_acyc : M.sinkReducedDependencyGraph.IsAcyclic := isAcyclic_of_sirDkModifiedEdges hmod
  have hdagm : M.IsDagMinus y := hy.isDagMinus_of_isAcyclic_induce_not_adj_isSink hacyc
    (M.isAcyclic_sinkReducedDependencyGraph_iff.mp hsink_acyc)
  have hrec : ∀ i : Fin 9,
      IsPersistent y i ↔ ∀ j : Fin 9, (i, j) ∈ sirDkModifiedEdges → IsVanishing y j := fun i ↦
    (hy.isPersistent_iff_forall_sinkReducedDependencyGraph_adj_isVanishing hacyc hsink_acyc i).trans
      (forall_congr' fun j ↦ imp_congr_left (hmod i j))
  have hp8 : IsPersistent y 8 := (hrec 8).mpr fun j hj ↦ by simp [sirDkModifiedEdges_def] at hj
  have hv : ∀ i : Fin 9, (i, (8 : Fin 9)) ∈ sirDkModifiedEdges → IsVanishing y i :=
    fun i hi8 ↦ (hy.not_isPersistent_iff_isVanishing hacyc i).mp fun hpi ↦
      hp8.not_isVanishing ((hrec i).mp hpi 8 hi8)
  have hv1 := hv 1 (by decide); have hv3 := hv 3 (by decide); have hv4 := hv 4 (by decide)
  have hv5 := hv 5 (by decide); have hv7 := hv 7 (by decide)
  have hp0 : IsPersistent y 0 := (hrec 0).mpr fun j hj ↦ by
    fin_cases j <;> first | assumption | (simp [sirDkModifiedEdges_def] at hj)
  have hp2 : IsPersistent y 2 := (hrec 2).mpr fun j hj ↦ by
    fin_cases j <;> first | assumption | (simp [sirDkModifiedEdges_def] at hj)
  have hp6 : IsPersistent y 6 := (hrec 6).mpr fun j hj ↦ by
    fin_cases j <;> first | assumption | (simp [sirDkModifiedEdges_def] at hj)
  have n1 := hv1.not_isPersistent; have n3 := hv3.not_isPersistent; have n4 := hv4.not_isPersistent
  have n5 := hv5.not_isPersistent; have n7 := hv7.not_isPersistent
  have hpers : ∀ i : Fin 9, IsPersistent y i ↔ i ∈ ({0, 2, 6, 8} : Finset (Fin 9)) := fun i ↦ by
    fin_cases i <;> first | exact iff_of_true ‹_› (by decide) | exact iff_of_false ‹_› (by decide)
  have hvan : ∀ i : Fin 9, IsVanishing y i ↔ i ∈ ({1, 3, 4, 5, 7} : Finset (Fin 9)) := fun i ↦ by
    rw [← hy.not_isPersistent_iff_isVanishing hacyc i, hpers i]; fin_cases i <;> decide
  exact ⟨hpers, hvan, fun i hi ↦ hy.integrableOn_of_isVanishing hacyc hdagm ((hvan i).mpr hi)⟩
section SirDkPositive
variable {q r p₁ p₂ p₃ α : ℝ} (hq : q ∈ Set.Ioc 0 1) (hr : r ∈ Set.Ioc 0 1)
  (hp₁ : p₁ ∈ Set.Ioc 0 1) (hp₂ : p₂ ∈ Set.Ioc 0 1)
  (hp₃ : p₃ ∈ Set.Ioc 0 1) (hα : α ∈ Set.Ioc 0 1)
/-- Exact edge characterization of `sirDkModel.transitionGraph` for `q, r, p₁, p₂, p₃ ∈ (0, 1]` and
`α ∈ (0, 1)`. -/
theorem sirDkModel_transitionGraph_adj (hq : q ∈ Set.Ioc 0 1) (hr : r ∈ Set.Ioc 0 1)
    (hp₁ : p₁ ∈ Set.Ioc 0 1) (hp₂ : p₂ ∈ Set.Ioc 0 1) (hp₃ : p₃ ∈ Set.Ioc 0 1)
    (hα : α ∈ Set.Ioo 0 1) (u v : Fin 9) :
    (sirDkModel q r p₁ p₂ p₃ α (Set.Ioc_subset_Icc_self hq) (Set.Ioc_subset_Icc_self hr)
      (Set.Ioc_subset_Icc_self hp₁) (Set.Ioc_subset_Icc_self hp₂) (Set.Ioc_subset_Icc_self hp₃)
      (Set.Ioo_subset_Icc_self hα)).transitionGraph.Adj u v ↔ (u, v) ∈ sirDkTransitionEdges := by
  have hq0 := hq.1; have hr0 := hr.1; have hp₁0 := hp₁.1; have hp₂0 := hp₂.1
  have hp₃0 := hp₃.1; have hα0 := hα.1; have hq' := sub_nonneg.mpr hq.2
  have hr' := sub_nonneg.mpr hr.2; have hp₁' := sub_nonneg.mpr hp₁.2
  have hp₂' := sub_nonneg.mpr hp₂.2; have hα' := sub_pos.mpr hα.2
  rw [DispersionModel.transitionGraph_adj]; constructor
  · rintro ⟨huv, m, hpos⟩; rw [sirDkModel_rate_of_ne _ _ _ _ _ _ m huv.symm] at hpos
    have hne : sirDkOffDiagRate q r p₁ p₂ p₃ α v u m ≠ 0 := hpos.ne'
    clear hpos huv; revert hne; revert v; revert u
    refine all9 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> refine all9 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      intro hne <;> first | decide | exact (hne (by dsimp only [sirDkOffDiagRate]; rfl)).elim
  · intro hmem; rw [sirDkTransitionEdges_def] at hmem
    simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first
      | exact ⟨by decide, ⟨1, by decide⟩, by
          rw [sirDkModel_rate_of_ne _ _ _ _ _ _ ⟨1, by decide⟩ (by decide)]
          norm_num [sirDkOffDiagRate]; positivity⟩
      | exact ⟨by decide, ⟨3, by decide⟩, by
          rw [sirDkModel_rate_of_ne _ _ _ _ _ _ ⟨3, by decide⟩ (by decide)]
          norm_num [sirDkOffDiagRate]; positivity⟩
      | exact ⟨by decide, ⟨4, by decide⟩, by
          rw [sirDkModel_rate_of_ne _ _ _ _ _ _ ⟨4, by decide⟩ (by decide)]
          norm_num [sirDkOffDiagRate]; positivity⟩
/-- For parameters in $(0, 1]^6$, `sirDkModel.dependencyGraph` is the edge union of
`sirDkRumorDependencyGraph` and `sirDkEpidemicDependencyGraph`. -/
theorem sirDkModel_dependencyGraph_adj (u v : Fin 9) :
    (sirDkModel q r p₁ p₂ p₃ α (Set.Ioc_subset_Icc_self hq) (Set.Ioc_subset_Icc_self hr)
      (Set.Ioc_subset_Icc_self hp₁) (Set.Ioc_subset_Icc_self hp₂) (Set.Ioc_subset_Icc_self hp₃)
      (Set.Ioc_subset_Icc_self hα)).dependencyGraph.Adj u v ↔
      sirDkRumorDependencyGraph.Adj u v ∨ sirDkEpidemicDependencyGraph.Adj u v := by
  have hq0 := hq.1; have hr0 := hr.1; have hp₁0 := hp₁.1; have hp₂0 := hp₂.1
  have hp₃0 := hp₃.1; have hα0 := hα.1; have hq' := sub_nonneg.mpr hq.2
  have hr' := sub_nonneg.mpr hr.2; have hp₁' := sub_nonneg.mpr hp₁.2
  have hp₂' := sub_nonneg.mpr hp₂.2; have hα' := sub_nonneg.mpr hα.2
  have h04 : 0 < q * p₁ + (1 - q) * p₁ + q * (1 - p₁) := by positivity
  have h14 : 0 < r * p₂ + (1 - r) * p₂ + r * (1 - p₂) := by positivity
  have h31 : 0 < α * q + (1 - α) * q + α * (1 - q) := by positivity
  have h41 : 0 < α * r + (1 - α) * r + α * (1 - r) := by positivity
  have h00 : ¬ (0 : ℝ) < 0 := lt_irrefl 0
  rw [DispersionModel.dependencyGraph_adj, sirDkModel_rate_diag, sirDkRumorDependencyGraph_adj,
    sirDkEpidemicDependencyGraph_adj]; revert u v
  refine all9 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> refine all9 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    dsimp only [sirDkDiagRate] <;>
    first | exact iff_of_true ‹_› (by decide) | exact iff_of_false h00 (by decide)
/-- State `8` is the unique sink of `sirDkModel.dependencyGraph` on $(0, 1]^6$. -/
theorem sirDkModel_isSink_dependencyGraph_iff (u : Fin 9) :
    (sirDkModel q r p₁ p₂ p₃ α (Set.Ioc_subset_Icc_self hq) (Set.Ioc_subset_Icc_self hr)
      (Set.Ioc_subset_Icc_self hp₁) (Set.Ioc_subset_Icc_self hp₂) (Set.Ioc_subset_Icc_self hp₃)
      (Set.Ioc_subset_Icc_self hα)).dependencyGraph.IsSink u ↔ u = 8 := by
  simp only [Digraph.isSink_iff, sirDkModel_dependencyGraph_adj hq hr hp₁ hp₂ hp₃ hα,
    sirDkRumorDependencyGraph_adj, sirDkEpidemicDependencyGraph_adj]; fin_cases u <;> decide
/-- Exact edge characterization of `sirDkModel.sinkReducedDependencyGraph` on $(0, 1]^6$. -/
theorem sirDkModel_sinkReducedDependencyGraph_adj (u v : Fin 9) :
    (sirDkModel q r p₁ p₂ p₃ α (Set.Ioc_subset_Icc_self hq) (Set.Ioc_subset_Icc_self hr)
      (Set.Ioc_subset_Icc_self hp₁) (Set.Ioc_subset_Icc_self hp₂) (Set.Ioc_subset_Icc_self hp₃)
      (Set.Ioc_subset_Icc_self hα)).sinkReducedDependencyGraph.Adj u v ↔
      (u, v) ∈ sirDkModifiedEdges := by
  rw [DispersionModel.sinkReducedDependencyGraph_adj]
  simp only [sirDkModel_dependencyGraph_adj hq hr hp₁ hp₂ hp₃ hα,
    sirDkModel_isSink_dependencyGraph_iff hq hr hp₁ hp₂ hp₃ hα,
    sirDkRumorDependencyGraph_adj, sirDkEpidemicDependencyGraph_adj, sirDkModifiedEdges_def]
  fin_cases u <;> fin_cases v <;> decide
/-- For parameters in $(0, 1]^6$, `sirDkModel.sinkReducedDependencyGraph` is acyclic. -/
theorem isAcyclic_sinkReducedDependencyGraph_sirDkModel :
    (sirDkModel q r p₁ p₂ p₃ α (Set.Ioc_subset_Icc_self hq) (Set.Ioc_subset_Icc_self hr)
      (Set.Ioc_subset_Icc_self hp₁) (Set.Ioc_subset_Icc_self hp₂) (Set.Ioc_subset_Icc_self hp₃)
      (Set.Ioc_subset_Icc_self hα)).sinkReducedDependencyGraph.IsAcyclic :=
  isAcyclic_of_sirDkModifiedEdges (sirDkModel_sinkReducedDependencyGraph_adj hq hr hp₁ hp₂ hp₃ hα)
/-- Every solution `y` of `sirDkModel` with parameters in $(0, 1]^6$ satisfies `IsDagMinus`. -/
theorem isDagMinus_sirDkModel {y : ℝ → Fin 9 → ℝ}
    (hy : (sirDkModel q r p₁ p₂ p₃ α (Set.Ioc_subset_Icc_self hq) (Set.Ioc_subset_Icc_self hr)
      (Set.Ioc_subset_Icc_self hp₁) (Set.Ioc_subset_Icc_self hp₂) (Set.Ioc_subset_Icc_self hp₃)
      (Set.Ioc_subset_Icc_self hα)).IsSolution y) :
    (sirDkModel q r p₁ p₂ p₃ α (Set.Ioc_subset_Icc_self hq) (Set.Ioc_subset_Icc_self hr)
      (Set.Ioc_subset_Icc_self hp₁) (Set.Ioc_subset_Icc_self hp₂) (Set.Ioc_subset_Icc_self hp₃)
      (Set.Ioc_subset_Icc_self hα)).IsDagMinus y :=
  hy.isDagMinus_of_isAcyclic_induce_not_adj_isSink
    (isAcyclic_transitionGraph_sirDkModel _ _ _ _ _ _)
    ((DispersionModel.isAcyclic_sinkReducedDependencyGraph_iff _).mp
      (isAcyclic_sinkReducedDependencyGraph_sirDkModel hq hr hp₁ hp₂ hp₃ hα))
/-- Complete asymptotic characterization for every solution `y` of `sirDkModel` on $(0, 1]^6$:
states `{0, 2, 6, 8}` persist, while all Infectious and Spreader states `{1, 3, 4, 5, 7}` vanish
and are integrable on $[0, \infty)$. -/
theorem asymptotic_characterization_sirDkModel {y : ℝ → Fin 9 → ℝ}
    (hy : (sirDkModel q r p₁ p₂ p₃ α (Set.Ioc_subset_Icc_self hq) (Set.Ioc_subset_Icc_self hr)
      (Set.Ioc_subset_Icc_self hp₁) (Set.Ioc_subset_Icc_self hp₂) (Set.Ioc_subset_Icc_self hp₃)
      (Set.Ioc_subset_Icc_self hα)).IsSolution y) :
    (∀ i : Fin 9, IsPersistent y i ↔ i ∈ ({0, 2, 6, 8} : Finset (Fin 9))) ∧
      (∀ i : Fin 9, IsVanishing y i ↔ i ∈ ({1, 3, 4, 5, 7} : Finset (Fin 9))) ∧
      (∀ i ∈ ({1, 3, 4, 5, 7} : Finset (Fin 9)), IntegrableOn (fun t ↦ y t i) (Set.Ici 0)) ∧
      (∀ s d : Fin 3, IsPersistent y (sirDkStateEquiv (s, d)) ↔ s ≠ 1 ∧ d ≠ 1) ∧
      (∀ s d : Fin 3, IsVanishing y (sirDkStateEquiv (s, d)) ↔ s = 1 ∨ d = 1) := by
  obtain ⟨hpers, hvan, hint⟩ := asymptotic_characterization_of_sirDk_graphs hy
    (isAcyclic_transitionGraph_sirDkModel _ _ _ _ _ _)
    (sirDkModel_sinkReducedDependencyGraph_adj hq hr hp₁ hp₂ hp₃ hα)
  refine ⟨hpers, hvan, hint, fun s d ↦ ?_, fun s d ↦ ?_⟩
  · rw [hpers (sirDkStateEquiv (s, d))]; fin_cases s <;> fin_cases d <;> decide
  · rw [hvan (sirDkStateEquiv (s, d))]; fin_cases s <;> fin_cases d <;> decide
end SirDkPositive

end Papers.arxiv_2511_02437
