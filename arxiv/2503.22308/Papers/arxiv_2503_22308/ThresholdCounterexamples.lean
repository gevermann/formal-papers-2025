module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald Woukeng, "Persistent homology of
   Morse decomposition in Markov chains based on combinatorial multivector fields",
   arXiv:2503.22308 (v1), https://arxiv.org/abs/2503.22308v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2503_22308.StabilityCounterexamples
public import Papers.arxiv_2503_22308.ThresholdComplex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Support-Preserving Threshold-Crossing Errata Counterexamples

Supplies formal disproofs (under standard Lean axioms) showing that the unguarded stability
statements of `Lemma 1`, `Theorem 1`, and `Theorem 4` in `arXiv:2503.22308v1` remain false even
for strictly support-preserving row-stochastic and single-entry perturbations on `Fin 4` (see
`README.md#formalization-notes`).

## Main declarations
- `Papers.arxiv_2503_22308.bottleneckDist_crossPerturbBase_stoch`: support-preserving
  row-stochastic perturbation jump `d_B ≥ 3 / 20` for arbitrarily small `0 < η ≤ 1 / 10`.
- `Papers.arxiv_2503_22308.bottleneckDist_crossPerturbBase_single`: support-preserving
  single-entry perturbation jump `d_B ≥ 3 / 20`.
- `Papers.arxiv_2503_22308.not_stability_theorem_1_support_preserving`: refutation of
  unguarded `Theorem 1` (`d_B < C * δ`) across all `C : ℝ`, restricted to support-preserving
  row-stochastic matrices.
- `Papers.arxiv_2503_22308.counterexample_lemma1_and_thm4_concrete`: explicit `η = 1 / 1000`
  witness refuting both unguarded `Theorem 4` (`n² * δ`) and unguarded `Lemma 1` under identical
  nonzero off-diagonal support.

## Source correspondence
- Section 1.2 (`main.tex:226–240`): `Theorem 1`.
- Section 4.2.3 (`main.tex:752–824`): `Theorem 4` and `Lemma 1`.

## Formalization Notes
Supplies support-preserving counterexamples for `README.md#formalization-notes`.
-/

public section
namespace Papers.arxiv_2503_22308
open Relation Set Topology TopologicalSpace
open scoped Matrix Matrix.Norms.Elementwise

/-! ### Threshold-resolved multivector blocks and Morse decompositions of `crossMatrix` -/

section CrossMatrixBlocksAndMorse

private lemma cross_dm_cv2 {a00 a03 γ : ℝ} (h50 : γ < 1 / 2)
    (x : MarkovCell (crossMatrix a00 a03)) :
    ¬ DirectMerge (crossMatrix a00 a03) γ (crossCellV a00 a03 2) x := by
  intro hd
  rcases directMerge_iff.mp hd with ⟨i, j, hne, _, hij₀, hijγ, ⟨hi, _⟩ | ⟨he, _⟩⟩
  · obtain rfl := vertexCell_inj.mp hi
    fin_cases j <;> simp [crossMatrix_def] at hne hij₀ hijγ <;> linarith
  · exact vertexCell_ne_edgeCell _ _ _ _ he

private lemma cross_dm_cv3 {a00 a03 γ : ℝ} (ha : 0 < a03)
    {y : MarkovCell (crossMatrix a00 a03)}
    (hd : DirectMerge (crossMatrix a00 a03) γ (crossCellV a00 a03 3) y) :
    y = crossEdge03 a00 a03 ha ∧ 1 / 4 ≤ γ := by
  rcases directMerge_iff.mp hd with ⟨i, j, hne, _, hij₀, hijγ, ⟨hx, rfl⟩ | ⟨hx, _⟩⟩
  · obtain rfl := vertexCell_inj.mp hx
    fin_cases j <;> simp [crossMatrix_def] at hne hij₀
    exact ⟨by rw [crossEdge03_def]; exact edgeCell_symm _ _ _,
      by simpa [crossMatrix_def] using hijγ⟩
  · exact (vertexCell_ne_edgeCell _ _ _ _ hx).elim

private lemma cross_dm_ce03 {a00 a03 γ : ℝ} (ha : 0 < a03)
    {y : MarkovCell (crossMatrix a00 a03)}
    (hd : DirectMerge (crossMatrix a00 a03) γ (crossEdge03 a00 a03 ha) y) :
    (y = crossCellV a00 a03 0 ∧ a03 ≤ γ) ∨ (y = crossCellV a00 a03 3 ∧ 1 / 4 ≤ γ) := by
  rcases directMerge_iff.mp hd with ⟨i, j, hne, hpos, _, hijγ, ⟨hx, _⟩ | ⟨hx, rfl⟩⟩
  · rw [crossEdge03_def] at hx
    exact (vertexCell_ne_edgeCell _ _ _ _ hx.symm).elim
  · rw [crossEdge03_def] at hx
    rcases (edgeCell_eq_edgeCell_iff (i := (0 : Fin 4)) (j := 3) _ _ hne hpos).mp hx with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, by simpa [crossMatrix_def] using hijγ⟩
    · exact Or.inr ⟨rfl, by simpa [crossMatrix_def] using hijγ⟩

private lemma cross_block_cv2 {a00 a03 γ : ℝ} (h50 : γ < 1 / 2) :
    (markovMultivectorField (crossMatrix a00 a03) γ).block (crossCellV a00 a03 2) =
      {crossCellV a00 a03 2} :=
  markovMultivectorField_block_eq_of_closed _ _ rfl
    (singleton_subset_iff.mpr ((markovMultivectorField _ _).mem_block _))
    fun _ hx y hd ↦ (cross_dm_cv2 h50 y (mem_singleton_iff.mp hx ▸ hd)).elim

private lemma cross_block_cv3 {a00 a03 γ : ℝ} (ha : 0 < a03) (h25 : γ < 1 / 4) :
    (markovMultivectorField (crossMatrix a00 a03) γ).block (crossCellV a00 a03 3) =
      {crossCellV a00 a03 3} :=
  markovMultivectorField_block_eq_of_closed _ _ rfl
    (singleton_subset_iff.mpr ((markovMultivectorField _ _).mem_block _))
    fun _ hx _ hd ↦ by linarith [(cross_dm_cv3 ha (mem_singleton_iff.mp hx ▸ hd)).2]

private lemma cross_block_ce03 {a00 a03 γ : ℝ} (ha : 0 < a03) (haγ : γ < a03)
    (h25 : γ < 1 / 4) :
    (markovMultivectorField (crossMatrix a00 a03) γ).block (crossEdge03 a00 a03 ha) =
      {crossEdge03 a00 a03 ha} :=
  markovMultivectorField_block_eq_of_closed _ _ rfl
    (singleton_subset_iff.mpr ((markovMultivectorField _ _).mem_block _))
    fun _ hx _ hd ↦ by
      rcases cross_dm_ce03 ha (mem_singleton_iff.mp hx ▸ hd) with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith

private lemma cross_sub_block_A {a00 a03 γ : ℝ} (h10 : 1 / 10 ≤ γ) :
    crossSetA a00 a03 ⊆
      (markovMultivectorField (crossMatrix a00 a03) γ).block (crossCellV a00 a03 0) := by
  have h0e01 : DirectMerge (crossMatrix a00 a03) γ (crossCellV a00 a03 0) (crossEdge01 a00 a03) :=
    by rw [crossEdge01_def]
       exact directMerge_vertexCell_edgeCell (by decide) _ (by norm_num [crossMatrix_def])
         (by simpa [crossMatrix_def] using h10)
  have h1e01 : DirectMerge (crossMatrix a00 a03) γ (crossCellV a00 a03 1) (crossEdge01 a00 a03) :=
    by rw [crossEdge01_def, ← edgeCell_symm]
       exact directMerge_vertexCell_edgeCell (by decide) _ (by norm_num [crossMatrix_def])
         (by simpa [crossMatrix_def] using h10)
  have h0e02 : DirectMerge (crossMatrix a00 a03) γ (crossCellV a00 a03 0) (crossEdge02 a00 a03) :=
    by rw [crossEdge02_def]
       exact directMerge_vertexCell_edgeCell (by decide) _ (by norm_num [crossMatrix_def])
         (by simpa [crossMatrix_def] using h10)
  have h1e12 : DirectMerge (crossMatrix a00 a03) γ (crossCellV a00 a03 1) (crossEdge12 a00 a03) :=
    by rw [crossEdge12_def]
       exact directMerge_vertexCell_edgeCell (by decide) _ (by norm_num [crossMatrix_def])
         (by simpa [crossMatrix_def] using h10)
  intro x hx; simp only [mem_crossSetA_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact (markovMultivectorField _ _).mem_block _
  · rw [mem_markovMultivectorField_block_iff]
    exact EqvGen.trans _ _ _ (EqvGen.rel _ _ h0e01) (EqvGen.symm _ _ (EqvGen.rel _ _ h1e01))
  · exact (mem_markovMultivectorField_block_iff).mpr (EqvGen.rel _ _ h0e01)
  · exact (mem_markovMultivectorField_block_iff).mpr (EqvGen.rel _ _ h0e02)
  · rw [mem_markovMultivectorField_block_iff]
    exact EqvGen.trans _ _ _ (EqvGen.trans _ _ _ (EqvGen.rel _ _ h0e01)
      (EqvGen.symm _ _ (EqvGen.rel _ _ h1e01))) (EqvGen.rel _ _ h1e12)

private lemma cross_dm_crossSetA {a00 a03 γ : ℝ} (ha : 0 < a03)
    {x y : MarkovCell (crossMatrix a00 a03)} (hx : x ∈ crossSetA a00 a03)
    (hd : DirectMerge (crossMatrix a00 a03) γ x y) :
    y ∈ crossSetA a00 a03 ∨ (y = crossEdge03 a00 a03 ha ∧ a03 ≤ γ) ∨
      (y = crossCellV a00 a03 2 ∧ 1 / 2 ≤ γ) := by
  simp only [mem_crossSetA_iff] at hx
  rcases directMerge_iff.mp hd with ⟨i, j, hne, hpos, hij₀, hijγ, ⟨hx', rfl⟩ | ⟨hx', rfl⟩⟩
  · rcases hx with rfl | rfl | rfl | rfl | rfl
    · obtain rfl := vertexCell_inj.mp hx'
      fin_cases j <;> simp [crossMatrix_def] at hne hij₀
      · exact Or.inl (by simp [crossEdge01_def])
      · exact Or.inl (by simp [crossEdge02_def])
      · exact Or.inr (Or.inl ⟨by rw [crossEdge03_def], by simpa [crossMatrix_def] using hijγ⟩)
    · obtain rfl := vertexCell_inj.mp hx'
      fin_cases j <;> simp [crossMatrix_def] at hne hij₀
      · exact Or.inl (by rw [← edgeCell_symm]; simp [crossEdge01_def])
      · exact Or.inl (by simp [crossEdge12_def])
    · rw [crossEdge01_def] at hx'; exact (vertexCell_ne_edgeCell _ _ _ _ hx'.symm).elim
    · rw [crossEdge02_def] at hx'; exact (vertexCell_ne_edgeCell _ _ _ _ hx'.symm).elim
    · rw [crossEdge12_def] at hx'; exact (vertexCell_ne_edgeCell _ _ _ _ hx'.symm).elim
  · rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact (vertexCell_ne_edgeCell _ _ _ _ hx').elim
    · exact (vertexCell_ne_edgeCell _ _ _ _ hx').elim
    · rw [crossEdge01_def] at hx'
      rcases (edgeCell_eq_edgeCell_iff (i := (0 : Fin 4)) (j := 1) _ _ hne hpos).mp hx' with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact Or.inl (by simp)
    · rw [crossEdge02_def] at hx'
      rcases (edgeCell_eq_edgeCell_iff (i := (0 : Fin 4)) (j := 2) _ _ hne hpos).mp hx' with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (by simp)
      · exact Or.inr (Or.inr ⟨rfl, by simpa [crossMatrix_def] using hijγ⟩)
    · rw [crossEdge12_def] at hx'
      rcases (edgeCell_eq_edgeCell_iff (i := (1 : Fin 4)) (j := 2) _ _ hne hpos).mp hx' with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (by simp)
      · exact Or.inr (Or.inr ⟨rfl, by simpa [crossMatrix_def] using hijγ⟩)

private lemma cross_block_crossSetA {a00 a03 γ : ℝ} (ha : 0 < a03) (h10 : 1 / 10 ≤ γ)
    (haγ : γ < a03) (h50 : γ < 1 / 2) :
    (markovMultivectorField (crossMatrix a00 a03) γ).block (crossCellV a00 a03 0) =
      crossSetA a00 a03 :=
  markovMultivectorField_block_eq_of_closed _ _ (by simp) (cross_sub_block_A h10)
    fun _ hx _ hd ↦ by
      rcases cross_dm_crossSetA ha hx hd with hy | ⟨_, h⟩ | ⟨_, h⟩ <;>
        [exact hy; linarith; linarith]

private lemma cross_sub_block_B {a00 a03 γ : ℝ} (ha : 0 < a03) (h10 : 1 / 10 ≤ γ)
    (haγ : a03 ≤ γ) :
    crossSetB a00 a03 ha ⊆
      (markovMultivectorField (crossMatrix a00 a03) γ).block (crossCellV a00 a03 0) :=
  fun x hx ↦ by
    have hx' : x ∈ crossSetA a00 a03 ∨ x = crossEdge03 a00 a03 ha := by
      simp only [mem_crossSetB_iff, mem_crossSetA_iff] at hx ⊢; tauto
    rcases hx' with hxA | rfl
    · exact cross_sub_block_A h10 hxA
    · rw [crossEdge03_def]
      exact (mem_markovMultivectorField_block_iff).mpr <| EqvGen.rel _ _
        (directMerge_vertexCell_edgeCell (by decide) _ (by simpa [crossMatrix_def] using ha)
          (by simpa [crossMatrix_def] using haγ))

private lemma cross_block_crossSetB {a00 a03 γ : ℝ} (ha : 0 < a03) (h10 : 1 / 10 ≤ γ)
    (haγ : a03 ≤ γ) (h25 : γ < 1 / 4) :
    (markovMultivectorField (crossMatrix a00 a03) γ).block (crossCellV a00 a03 0) =
      crossSetB a00 a03 ha :=
  markovMultivectorField_block_eq_of_closed _ _ (by simp) (cross_sub_block_B ha h10 haγ)
    fun x hx y hd ↦ by
      have hx' : x ∈ crossSetA a00 a03 ∨ x = crossEdge03 a00 a03 ha := by
        simp only [mem_crossSetB_iff, mem_crossSetA_iff] at hx ⊢; tauto
      rcases hx' with hxA | rfl
      · rcases cross_dm_crossSetA ha hxA hd with hy | ⟨rfl, _⟩ | ⟨_, h50⟩
        · simp only [mem_crossSetB_iff, mem_crossSetA_iff] at hy ⊢; tauto
        · simp
        · linarith
      · rcases cross_dm_ce03 ha hd with ⟨rfl, _⟩ | ⟨_, h⟩
        · simp
        · linarith

private lemma cross_block_crossSetC {a00 a03 γ : ℝ} (ha : 0 < a03) (h10 : 1 / 10 ≤ γ)
    (haγ : a03 ≤ γ) (h25 : 1 / 4 ≤ γ) (h50 : γ < 1 / 2) :
    (markovMultivectorField (crossMatrix a00 a03) γ).block (crossCellV a00 a03 0) =
      crossSetC a00 a03 ha := by
  have hsub : crossSetC a00 a03 ha ⊆
      (markovMultivectorField (crossMatrix a00 a03) γ).block (crossCellV a00 a03 0) :=
    fun x hx ↦ by
      have hx' : x ∈ crossSetB a00 a03 ha ∨ x = crossCellV a00 a03 3 := by
        simp only [mem_crossSetC_iff, mem_crossSetB_iff] at hx ⊢; tauto
      rcases hx' with hxB | rfl
      · exact cross_sub_block_B ha h10 haγ hxB
      · rw [mem_markovMultivectorField_block_iff]
        refine EqvGen.trans _ (crossEdge03 a00 a03 ha) _
          (EqvGen.rel _ _ (by
            rw [crossEdge03_def]
            exact directMerge_vertexCell_edgeCell (by decide) _
              (by simpa [crossMatrix_def] using ha) (by simpa [crossMatrix_def] using haγ)))
          (EqvGen.symm _ _ (EqvGen.rel _ _ (by
            rw [crossEdge03_def, ← edgeCell_symm]
            exact directMerge_vertexCell_edgeCell (by decide) _
              (by norm_num [crossMatrix_def]) (by simpa [crossMatrix_def] using h25))))
  refine markovMultivectorField_block_eq_of_closed _ _ (by simp) hsub fun x hx _ hd ↦ ?_
  have hx' : x ∈ crossSetA a00 a03 ∨ x = crossEdge03 a00 a03 ha ∨ x = crossCellV a00 a03 3 := by
    simp only [mem_crossSetC_iff, mem_crossSetA_iff] at hx ⊢; tauto
  rcases hx' with hxA | rfl | rfl
  · rcases cross_dm_crossSetA ha hxA hd with hy | ⟨rfl, _⟩ | ⟨_, h⟩
    · simp only [mem_crossSetC_iff, mem_crossSetA_iff] at hy ⊢; tauto
    · simp
    · linarith
  · rcases cross_dm_ce03 ha hd with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  · rw [(cross_dm_cv3 ha hd).1]; simp

private lemma cross_block_crossSetE {a00 a03 γ : ℝ} (ha : 0 < a03) (h25 : 1 / 4 ≤ γ)
    (haγ : γ < a03) :
    (markovMultivectorField (crossMatrix a00 a03) γ).block (crossCellV a00 a03 3) =
      crossSetE a00 a03 ha := by
  refine markovMultivectorField_block_eq_of_closed _ _ (by simp) ?_ ?_
  · intro x hx; simp only [mem_crossSetE_iff] at hx
    rcases hx with rfl | rfl
    · exact (markovMultivectorField _ _).mem_block _
    · rw [mem_markovMultivectorField_block_iff, crossEdge03_def, ← edgeCell_symm]
      exact EqvGen.rel _ _ (directMerge_vertexCell_edgeCell (by decide) _
        (by norm_num [crossMatrix_def]) (by simpa [crossMatrix_def] using h25))
  · intro x hx _ hd; simp only [mem_crossSetE_iff] at hx
    rcases hx with rfl | rfl
    · rw [(cross_dm_cv3 ha hd).1]; simp
    · rcases cross_dm_ce03 ha hd with ⟨_, h⟩ | ⟨rfl, _⟩ <;> [linarith; simp]

private lemma cross_block_univ {a00 a03 γ : ℝ} (ha : 0 < a03) (haγ : a03 ≤ γ)
    (h50 : 1 / 2 ≤ γ) :
    (markovMultivectorField (crossMatrix a00 a03) γ).block (crossCellV a00 a03 0) = univ := by
  refine markovMultivectorField_block_eq_of_closed _ _ (mem_univ _) ?_ (fun _ _ _ _ ↦ mem_univ _)
  have h10 : 1 / 10 ≤ γ := by linarith
  have h25 : 1 / 4 ≤ γ := by linarith
  have hC : crossSetC a00 a03 ha ⊆
      (markovMultivectorField (crossMatrix a00 a03) γ).block (crossCellV a00 a03 0) :=
    fun x hx ↦ by
      have hx' : x ∈ crossSetB a00 a03 ha ∨ x = crossCellV a00 a03 3 := by
        simp only [mem_crossSetC_iff, mem_crossSetB_iff] at hx ⊢; tauto
      rcases hx' with hxB | rfl
      · exact cross_sub_block_B ha h10 haγ hxB
      · rw [mem_markovMultivectorField_block_iff]
        exact EqvGen.trans _ (crossEdge03 a00 a03 ha) _
          ((mem_markovMultivectorField_block_iff).mp (cross_sub_block_B ha h10 haγ (by simp)))
          (EqvGen.symm _ _ (EqvGen.rel _ _ (by
            rw [crossEdge03_def, ← edgeCell_symm]
            exact directMerge_vertexCell_edgeCell (by decide) _
              (by norm_num [crossMatrix_def]) (by simpa [crossMatrix_def] using h25))))
  intro y _
  rcases crossCell_cases ha y with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hC (by simp)
  · exact hC (by simp)
  · rw [mem_markovMultivectorField_block_iff]
    exact EqvGen.trans _ (crossEdge02 a00 a03) _ ((mem_markovMultivectorField_block_iff).mp
      (hC (by simp))) (EqvGen.symm _ _ (EqvGen.rel _ _ (by
        rw [crossEdge02_def, ← edgeCell_symm]
        exact directMerge_vertexCell_edgeCell (by decide) _
          (by norm_num [crossMatrix_def]) (by simpa [crossMatrix_def] using h50))))
  all_goals exact hC (by simp)

private lemma morseSets_crossMatrix_tenth {a00 a03 : ℝ} (ha10 : 1 / 10 < a03) :
    morseSets (crossMatrix a00 a03) (1 / 10) =
      {crossSetA a00 a03, {crossCellV a00 a03 2}, {crossCellV a00 a03 3},
        {crossEdge03 a00 a03 (by linarith)}} := by
  have ha : 0 < a03 := by linarith
  let ms : List (Set (MarkovCell (crossMatrix a00 a03))) :=
    [crossSetA a00 a03, {crossCellV a00 a03 2}, {crossCellV a00 a03 3},
      {crossEdge03 a00 a03 ha}]
  refine ((eq_of_morse_dag (crossMatrix a00 a03) (1 / 10) ms
    (fun x ↦ by rcases crossCell_cases ha x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [ms])
    (by
      intro M hM; simp only [ms, List.mem_cons, List.not_mem_nil, or_false] at hM
      rcases hM with rfl | rfl | rfl | rfl
      · exact ⟨crossCellV a00 a03 0, by simp, cross_block_crossSetA ha le_rfl ha10 (by norm_num)⟩
      · exact ⟨crossCellV a00 a03 2, rfl, cross_block_cv2 (by norm_num)⟩
      · exact ⟨crossCellV a00 a03 3, rfl, cross_block_cv3 ha (by norm_num)⟩
      · exact ⟨crossEdge03 a00 a03 ha, rfl, cross_block_ce03 ha ha10 (by norm_num)⟩)
    (fun M ↦ if M = {crossEdge03 a00 a03 ha} then 2 else if M = crossSetA a00 a03 then 1 else 0)
    (by
      have hneA : crossSetA a00 a03 ≠ {crossEdge03 a00 a03 ha} := fun h ↦ by
        have hm : crossCellV a00 a03 0 ∈ ({crossEdge03 a00 a03 ha} : Set _) := h ▸ by simp
        simp only [mem_singleton_iff, Subtype.ext_iff, vertexCell_val, crossEdge03_val] at hm
        revert hm; decide
      have hne2_ce : ({crossCellV a00 a03 2} : Set _) ≠ {crossEdge03 a00 a03 ha} := fun h ↦ by
        have hm : crossCellV a00 a03 2 ∈ ({crossEdge03 a00 a03 ha} : Set _) := h ▸ rfl
        simp only [mem_singleton_iff, Subtype.ext_iff, vertexCell_val, crossEdge03_val] at hm
        revert hm; decide
      have hne3_ce : ({crossCellV a00 a03 3} : Set _) ≠ {crossEdge03 a00 a03 ha} := fun h ↦ by
        have hm : crossCellV a00 a03 3 ∈ ({crossEdge03 a00 a03 ha} : Set _) := h ▸ rfl
        simp only [mem_singleton_iff, Subtype.ext_iff, vertexCell_val, crossEdge03_val] at hm
        revert hm; decide
      have hne2_A : ({crossCellV a00 a03 2} : Set _) ≠ crossSetA a00 a03 := fun h ↦ by
        have hm : crossCellV a00 a03 2 ∈ crossSetA a00 a03 := h.symm ▸ rfl
        simp only [mem_crossSetA_iff, Subtype.ext_iff, vertexCell_val, crossEdge01_val,
          crossEdge02_val, crossEdge12_val] at hm; revert hm; decide
      have hne3_A : ({crossCellV a00 a03 3} : Set _) ≠ crossSetA a00 a03 := fun h ↦ by
        have hm : crossCellV a00 a03 3 ∈ crossSetA a00 a03 := h.symm ▸ rfl
        simp only [mem_crossSetA_iff, Subtype.ext_iff, vertexCell_val, crossEdge01_val,
          crossEdge02_val, crossEdge12_val] at hm; revert hm; decide
      intro M₁ hM₁ M₂ hM₂ hne ⟨z, hz₂, hzmo⟩
      simp only [ms, List.mem_cons, List.not_mem_nil, or_false] at hM₁ hM₂
      rcases hM₁ with rfl | rfl | rfl | rfl
      · rw [mouth_crossSetA _ _ ha, mem_singleton_iff] at hzmo; subst hzmo
        rcases hM₂ with rfl | rfl | rfl | rfl
        · exact (hne rfl).elim
        · simp [hneA, hne2_ce, hne2_A]
        · exfalso; simp [Subtype.ext_iff] at hz₂
        · exfalso; simp only [mem_singleton_iff, Subtype.ext_iff, vertexCell_val,
            crossEdge03_val] at hz₂; revert hz₂; decide
      · rw [mouth_singleton_vertexCell] at hzmo; exact hzmo.elim
      · rw [mouth_singleton_vertexCell] at hzmo; exact hzmo.elim
      · rcases hM₂ with rfl | rfl | rfl | rfl
        · simp [hneA]
        · simp [hne2_ce, hne2_A]
        · simp [hne3_ce, hne3_A]
        · exact (hne rfl).elim)).2.trans ?_)
  ext M; simp [ms]

private lemma morseSets_crossMatrix_B {a00 a03 : ℝ} (ha10 : 1 / 10 < a03) (ha25 : a03 < 1 / 4) :
    morseSets (crossMatrix a00 a03) a03 =
      {crossSetB a00 a03 (by linarith), {crossCellV a00 a03 2}, {crossCellV a00 a03 3}} := by
  have ha : 0 < a03 := by linarith
  let ms : List (Set (MarkovCell (crossMatrix a00 a03))) :=
    [crossSetB a00 a03 ha, {crossCellV a00 a03 2}, {crossCellV a00 a03 3}]
  refine ((eq_of_morse_dag (crossMatrix a00 a03) a03 ms
    (fun x ↦ by rcases crossCell_cases ha x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [ms])
    (by
      intro M hM; simp only [ms, List.mem_cons, List.not_mem_nil, or_false] at hM
      rcases hM with rfl | rfl | rfl
      · exact ⟨crossCellV a00 a03 0, by simp, cross_block_crossSetB ha ha10.le le_rfl ha25⟩
      · exact ⟨crossCellV a00 a03 2, rfl, cross_block_cv2 (by linarith)⟩
      · exact ⟨crossCellV a00 a03 3, rfl, cross_block_cv3 ha ha25⟩)
    (fun M ↦ if M = crossSetB a00 a03 ha then 1 else 0)
    (by
      intro M₁ hM₁ M₂ hM₂ hne ⟨_, _, hzmo⟩
      simp only [ms, List.mem_cons, List.not_mem_nil, or_false] at hM₁ hM₂
      rcases hM₁ with rfl | rfl | rfl
      · rcases hM₂ with rfl | rfl | rfl <;>
          [exact (hne rfl).elim; simp [hne.symm]; simp [hne.symm]]
      · rw [mouth_singleton_vertexCell] at hzmo; exact hzmo.elim
      · rw [mouth_singleton_vertexCell] at hzmo; exact hzmo.elim)).2.trans ?_)
  ext M; simp [ms]

private lemma morseSets_crossMatrix_E {a00 a03 : ℝ} (ha25 : 1 / 4 < a03) :
    morseSets (crossMatrix a00 a03) (1 / 4) =
      {crossSetA a00 a03, crossSetE a00 a03 (by linarith), {crossCellV a00 a03 2}} := by
  have ha : 0 < a03 := by linarith
  let ms : List (Set (MarkovCell (crossMatrix a00 a03))) :=
    [crossSetA a00 a03, crossSetE a00 a03 ha, {crossCellV a00 a03 2}]
  refine ((eq_of_morse_dag (crossMatrix a00 a03) (1 / 4) ms
    (fun x ↦ by rcases crossCell_cases ha x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [ms])
    (by
      intro M hM; simp only [ms, List.mem_cons, List.not_mem_nil, or_false] at hM
      rcases hM with rfl | rfl | rfl
      · exact ⟨crossCellV a00 a03 0, by simp,
          cross_block_crossSetA ha (by norm_num) ha25 (by norm_num)⟩
      · exact ⟨crossCellV a00 a03 3, by simp, cross_block_crossSetE ha le_rfl ha25⟩
      · exact ⟨crossCellV a00 a03 2, rfl, cross_block_cv2 (by norm_num)⟩)
    (fun M ↦ if M = crossSetE a00 a03 ha then 2 else if M = crossSetA a00 a03 then 1 else 0)
    (by
      have hneAE : crossSetA a00 a03 ≠ crossSetE a00 a03 ha := fun h ↦ by
        have hm : crossCellV a00 a03 0 ∈ crossSetE a00 a03 ha := h ▸ by simp
        simp only [mem_crossSetE_iff, Subtype.ext_iff, vertexCell_val, crossEdge03_val] at hm
        revert hm; decide
      have hne2E : ({crossCellV a00 a03 2} : Set _) ≠ crossSetE a00 a03 ha := fun h ↦ by
        have hm : crossCellV a00 a03 2 ∈ crossSetE a00 a03 ha := h.symm ▸ rfl
        simp only [mem_crossSetE_iff, Subtype.ext_iff, vertexCell_val, crossEdge03_val] at hm
        revert hm; decide
      have hne2A : ({crossCellV a00 a03 2} : Set _) ≠ crossSetA a00 a03 := fun h ↦ by
        have hm : crossCellV a00 a03 2 ∈ crossSetA a00 a03 := h.symm ▸ rfl
        simp only [mem_crossSetA_iff, Subtype.ext_iff, vertexCell_val, crossEdge01_val,
          crossEdge02_val, crossEdge12_val] at hm; revert hm; decide
      intro M₁ hM₁ M₂ hM₂ hne ⟨z, hz₂, hzmo⟩
      simp only [ms, List.mem_cons, List.not_mem_nil, or_false] at hM₁ hM₂
      rcases hM₁ with rfl | rfl | rfl
      · rw [mouth_crossSetA _ _ ha, mem_singleton_iff] at hzmo; subst hzmo
        rcases hM₂ with rfl | rfl | rfl
        · exact (hne rfl).elim
        · exfalso
          simp only [mem_crossSetE_iff, Subtype.ext_iff, vertexCell_val, crossEdge03_val] at hz₂
          revert hz₂; decide
        · simp [hneAE, hne2E, hne2A]
      · rcases hM₂ with rfl | rfl | rfl
        · simp [hneAE]
        · exact (hne rfl).elim
        · simp [hne2E, hne2A]
      · rw [mouth_singleton_vertexCell] at hzmo; exact hzmo.elim)).2.trans ?_)
  ext M; simp [ms]

private lemma morseSets_crossMatrix_C {a00 a03 γ : ℝ} (ha : 0 < a03) (haγ : a03 ≤ γ)
    (h25 : 1 / 4 ≤ γ) (h50 : γ < 1 / 2) :
    morseSets (crossMatrix a00 a03) γ = {crossSetC a00 a03 ha, {crossCellV a00 a03 2}} := by
  let ms : List (Set (MarkovCell (crossMatrix a00 a03))) :=
    [crossSetC a00 a03 ha, {crossCellV a00 a03 2}]
  refine ((eq_of_morse_dag (crossMatrix a00 a03) γ ms
    (fun x ↦ by rcases crossCell_cases ha x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [ms])
    (by
      intro M hM; simp only [ms, List.mem_cons, List.not_mem_nil, or_false] at hM
      rcases hM with rfl | rfl
      · exact ⟨crossCellV a00 a03 0, by simp, cross_block_crossSetC ha (by linarith) haγ h25 h50⟩
      · exact ⟨crossCellV a00 a03 2, rfl, cross_block_cv2 h50⟩)
    (fun M ↦ if M = crossSetC a00 a03 ha then 1 else 0)
    (by
      intro M₁ hM₁ M₂ hM₂ hne ⟨_, _, hzmo⟩
      simp only [ms, List.mem_cons, List.not_mem_nil, or_false] at hM₁ hM₂
      rcases hM₁ with rfl | rfl
      · rcases hM₂ with rfl | rfl <;> [exact (hne rfl).elim; simp [hne.symm]]
      · rw [mouth_singleton_vertexCell] at hzmo; exact hzmo.elim)).2.trans ?_)
  ext M; simp [ms]

private lemma morseSets_crossMatrix_half {a00 a03 : ℝ} (ha : 0 < a03) (ha50 : a03 < 1 / 2) :
    morseSets (crossMatrix a00 a03) (1 / 2) = {univ} := by
  refine ((eq_of_morse_dag (crossMatrix a00 a03) (1 / 2) [univ]
    (fun x ↦ ⟨univ, by simp, mem_univ x⟩)
    (fun M hM ↦ by
      rw [List.mem_singleton] at hM; subst hM
      exact ⟨crossCellV a00 a03 0, mem_univ _, cross_block_univ ha ha50.le le_rfl⟩)
    (fun _ ↦ 0) (fun M₁ hM₁ M₂ hM₂ hne _ ↦ by
      rw [List.mem_singleton] at hM₁ hM₂; exact (hne (hM₁.trans hM₂.symm)).elim)).2.trans ?_)
  ext M; simp

private lemma crossMatrix_posOffDiagThresholds_lt {a00 a03 : ℝ} (ha10 : 1 / 10 < a03)
    (ha25 : a03 < 1 / 4) :
    posOffDiagThresholds (crossMatrix a00 a03) = [1 / 10, a03, 1 / 4, 1 / 2] := by
  have ha : 0 < a03 := by linarith
  refine posOffDiagThresholds_eq_of_pairwise ?_ fun r ↦ ?_
  · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr
      ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩⟩⟩
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> linarith
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> linarith
    · intro x hx; simp only [List.mem_singleton] at hx; subst hx; norm_num
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨?_, fun ⟨i, j, hij, hp, heq⟩ ↦ by
      subst heq; fin_cases i <;> fin_cases j <;> simp [crossMatrix_def] at hij hp ⊢⟩
    rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, 1, by decide, by norm_num [crossMatrix_def], by simp [crossMatrix_def]⟩
    · exact ⟨0, 3, by decide, by simpa [crossMatrix_def] using ha, by simp [crossMatrix_def]⟩
    · exact ⟨3, 0, by decide, by norm_num [crossMatrix_def], by simp [crossMatrix_def]⟩
    · exact ⟨2, 0, by decide, by norm_num [crossMatrix_def], by simp [crossMatrix_def]⟩

private lemma crossMatrix_posOffDiagThresholds_gt {a00 a03 : ℝ} (ha25 : 1 / 4 < a03)
    (ha50 : a03 < 1 / 2) :
    posOffDiagThresholds (crossMatrix a00 a03) = [1 / 10, 1 / 4, a03, 1 / 2] := by
  have ha : 0 < a03 := by linarith
  refine posOffDiagThresholds_eq_of_pairwise ?_ fun r ↦ ?_
  · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr
      ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩⟩⟩
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> linarith
    · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> linarith
    · intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact ha50
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨?_, fun ⟨i, j, hij, hp, heq⟩ ↦ by
      subst heq; fin_cases i <;> fin_cases j <;> simp [crossMatrix_def] at hij hp ⊢⟩
    rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, 1, by decide, by norm_num [crossMatrix_def], by simp [crossMatrix_def]⟩
    · exact ⟨3, 0, by decide, by norm_num [crossMatrix_def], by simp [crossMatrix_def]⟩
    · exact ⟨0, 3, by decide, by simpa [crossMatrix_def] using ha, by simp [crossMatrix_def]⟩
    · exact ⟨2, 0, by decide, by norm_num [crossMatrix_def], by simp [crossMatrix_def]⟩

end CrossMatrixBlocksAndMorse

/-! ### Threshold-crossing persistence bounds and support-preserving refutations -/

section SupportPreservingThresholdRefutations

private lemma mem_morsePersistenceDiagram_crossMatrix_lt {a00 a03 : ℝ} (ha10 : 1 / 10 < a03)
    (ha25 : a03 < 1 / 4) :
    (⟨1 / 4, ⊤, (1, 1)⟩ : Metric.PersistencePoint (ℕ × ℕ)) ∈
      morsePersistenceDiagram (crossMatrix a00 a03) := by
  classical
  have ha : 0 < a03 := by linarith
  have hms_B := morseSets_crossMatrix_B (a00 := a00) ha10 ha25
  have hms_C := morseSets_crossMatrix_C (a00 := a00) ha ha25.le le_rfl (by norm_num)
  have hms_U := morseSets_crossMatrix_half (a00 := a00) ha (ha25.trans (by norm_num))
  have hfilt := filter_death_top_morsePersistenceDiagram (crossMatrix a00 a03)
  rw [crossMatrix_posOffDiagThresholds_lt ha10 ha25, morseBirthAfter_cons,
    morseBirthAfter_cons, morseBirthAfter_cons, morseBirthAfter_cons,
    morseBirthAfter_nil] at hfilt
  let b₁ := morseNextBirth (crossMatrix a00 a03) (fun _ ↦ 0) 0 (1 / 10)
  let b₂ := morseNextBirth (crossMatrix a00 a03) b₁ (1 / 10) a03
  let b₃ := morseNextBirth (crossMatrix a00 a03) b₂ a03 (1 / 4)
  let b₄ := morseNextBirth (crossMatrix a00 a03) b₃ (1 / 4) (1 / 2)
  have hb3 : b₃ (crossSetC a00 a03 ha) = 1 / 4 := by
    have hsame : ((morsePredecessors (crossMatrix a00 a03) a03
        (crossSetC a00 a03 ha)).filter fun M ↦ morseTopologicalIndex (crossMatrix a00 a03) M =
          morseTopologicalIndex (crossMatrix a00 a03) (crossSetC a00 a03 ha)) = ∅ := by
      ext M; simp only [Finset.mem_filter, mem_morsePredecessors_iff, hms_B, mem_insert_iff,
        mem_singleton_iff, Finset.notMem_empty, iff_false, not_and]
      rintro ⟨rfl | rfl | rfl, _⟩
      · rw [morseTopologicalIndex_crossSetB _ _ ha, morseTopologicalIndex_crossSetC _ _ ha]
        decide
      · rw [morseTopologicalIndex_singleton_vertex, morseTopologicalIndex_crossSetC _ _ ha]
        decide
      · rw [morseTopologicalIndex_singleton_vertex, morseTopologicalIndex_crossSetC _ _ ha]
        decide
    dsimp only [b₃]; rw [morseNextBirth_def]; dsimp only; rw [hsame]; simp
  have hb4 : b₄ univ = 1 / 4 := by
    have hsame : ((morsePredecessors (crossMatrix a00 a03) (1 / 4) univ).filter fun M ↦
        morseTopologicalIndex (crossMatrix a00 a03) M =
          morseTopologicalIndex (crossMatrix a00 a03) univ) = {crossSetC a00 a03 ha} := by
      ext M; simp only [Finset.mem_filter, mem_morsePredecessors_iff, hms_C, mem_insert_iff,
        mem_singleton_iff, Finset.mem_singleton]
      refine ⟨?_, fun h ↦ by
        rw [h]; exact ⟨⟨Or.inl rfl, subset_univ _⟩, by
          rw [morseTopologicalIndex_crossSetC _ _ ha, morseTopologicalIndex_crossUniv _ _ ha]⟩⟩
      rintro ⟨⟨rfl | rfl, _⟩, hidx⟩
      · rfl
      · rw [morseTopologicalIndex_singleton_vertex, morseTopologicalIndex_crossUniv _ _ ha] at hidx
        cases hidx
    dsimp only [b₄]; rw [morseNextBirth_def]; dsimp only; rw [hsame]; simp [hb3]
  have hmem_filt : (⟨1 / 4, ⊤, (1, 1)⟩ : Metric.PersistencePoint (ℕ × ℕ)) ∈
      (morsePersistenceDiagram (crossMatrix a00 a03)).filter (·.death = ⊤) := by
    rw [hfilt, morseImmortalPoints_def]
    refine Multiset.mem_map.mpr ⟨univ, mem_morseSetsFinset.mpr (hms_U.symm ▸ mem_singleton _), ?_⟩
    change Metric.PersistencePoint.mk (b₄ univ) ⊤
      (morseTopologicalIndex (crossMatrix a00 a03) univ) = _
    rw [hb4, morseTopologicalIndex_crossUniv _ _ ha]
  exact (Multiset.mem_filter.mp hmem_filt).1

private lemma filter_death_top_morsePersistenceDiagram_crossMatrix_gt {a00 a03 : ℝ}
    (ha25 : 1 / 4 < a03) (ha50 : a03 < 1 / 2) :
    (morsePersistenceDiagram (crossMatrix a00 a03)).filter (·.death = ⊤) =
      ({⟨1 / 10, ⊤, (1, 1)⟩} : Metric.PersistenceDiagram (ℕ × ℕ)) := by
  classical
  have ha : 0 < a03 := by linarith
  have hms_10 := morseSets_crossMatrix_tenth (a00 := a00) (a03 := a03) (by linarith)
  have hms_E := morseSets_crossMatrix_E (a00 := a00) ha25
  have hms_C := morseSets_crossMatrix_C (a00 := a00) ha le_rfl (by linarith) ha50
  have hms_U := morseSets_crossMatrix_half (a00 := a00) ha ha50
  have hfilt := filter_death_top_morsePersistenceDiagram (crossMatrix a00 a03)
  rw [crossMatrix_posOffDiagThresholds_gt ha25 ha50, morseBirthAfter_cons,
    morseBirthAfter_cons, morseBirthAfter_cons, morseBirthAfter_cons,
    morseBirthAfter_nil] at hfilt
  let b₁ := morseNextBirth (crossMatrix a00 a03) (fun _ ↦ 0) 0 (1 / 10)
  let b₂ := morseNextBirth (crossMatrix a00 a03) b₁ (1 / 10) (1 / 4)
  let b₃ := morseNextBirth (crossMatrix a00 a03) b₂ (1 / 4) a03
  let b₄ := morseNextBirth (crossMatrix a00 a03) b₃ a03 (1 / 2)
  have hb1 : b₁ (crossSetA a00 a03) = 1 / 10 := by
    have hsame : ((morsePredecessors (crossMatrix a00 a03) 0 (crossSetA a00 a03)).filter fun M ↦
        morseTopologicalIndex (crossMatrix a00 a03) M =
          morseTopologicalIndex (crossMatrix a00 a03) (crossSetA a00 a03)) = ∅ := by
      ext M; simp only [Finset.mem_filter, mem_morsePredecessors_iff, morseSets_zero, mem_range,
        Finset.notMem_empty, iff_false, not_and]
      rintro ⟨⟨x, rfl⟩, _⟩ hidx
      rcases crossCell_cases ha x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [morseTopologicalIndex_singleton_vertex,
          morseTopologicalIndex_crossSetA _ _ ha] at hidx; cases hidx
      · rw [morseTopologicalIndex_singleton_vertex,
          morseTopologicalIndex_crossSetA _ _ ha] at hidx; cases hidx
      · rw [morseTopologicalIndex_singleton_vertex,
          morseTopologicalIndex_crossSetA _ _ ha] at hidx; cases hidx
      · rw [morseTopologicalIndex_singleton_vertex,
          morseTopologicalIndex_crossSetA _ _ ha] at hidx; cases hidx
      · rw [crossEdge01_def, morseTopologicalIndex_singleton_edge,
          morseTopologicalIndex_crossSetA _ _ ha] at hidx; cases hidx
      · rw [crossEdge02_def, morseTopologicalIndex_singleton_edge,
          morseTopologicalIndex_crossSetA _ _ ha] at hidx; cases hidx
      · rw [crossEdge12_def, morseTopologicalIndex_singleton_edge,
          morseTopologicalIndex_crossSetA _ _ ha] at hidx; cases hidx
      · rw [crossEdge03_def, morseTopologicalIndex_singleton_edge,
          morseTopologicalIndex_crossSetA _ _ ha] at hidx; cases hidx
    dsimp only [b₁]; rw [morseNextBirth_def]; dsimp only; rw [hsame]; simp
  have hb2 : b₂ (crossSetA a00 a03) = 1 / 10 := by
    have hsame : ((morsePredecessors (crossMatrix a00 a03) (1 / 10)
        (crossSetA a00 a03)).filter fun M ↦ morseTopologicalIndex (crossMatrix a00 a03) M =
          morseTopologicalIndex (crossMatrix a00 a03) (crossSetA a00 a03)) =
        {crossSetA a00 a03} := by
      ext M; simp only [Finset.mem_filter, mem_morsePredecessors_iff, hms_10, mem_insert_iff,
        mem_singleton_iff, Finset.mem_singleton]
      refine ⟨?_, fun h ↦ by rw [h]; exact ⟨⟨Or.inl rfl, Subset.rfl⟩, rfl⟩⟩
      rintro ⟨⟨rfl | rfl | rfl | rfl, _⟩, hidx⟩
      · rfl
      · rw [morseTopologicalIndex_singleton_vertex,
          morseTopologicalIndex_crossSetA _ _ ha] at hidx; cases hidx
      · rw [morseTopologicalIndex_singleton_vertex,
          morseTopologicalIndex_crossSetA _ _ ha] at hidx; cases hidx
      · rw [crossEdge03_def, morseTopologicalIndex_singleton_edge,
          morseTopologicalIndex_crossSetA _ _ ha] at hidx; cases hidx
    dsimp only [b₂]; rw [morseNextBirth_def]; dsimp only; rw [hsame]; simp [hb1]
  have hb3 : b₃ (crossSetC a00 a03 ha) = 1 / 10 := by
    have hsame : ((morsePredecessors (crossMatrix a00 a03) (1 / 4)
        (crossSetC a00 a03 ha)).filter fun M ↦ morseTopologicalIndex (crossMatrix a00 a03) M =
          morseTopologicalIndex (crossMatrix a00 a03) (crossSetC a00 a03 ha)) =
        {crossSetA a00 a03} := by
      ext M; simp only [Finset.mem_filter, mem_morsePredecessors_iff, hms_E, mem_insert_iff,
        mem_singleton_iff, Finset.mem_singleton]
      refine ⟨?_, fun h ↦ by
        rw [h]; exact ⟨⟨Or.inl rfl, by
          intro x hx; simp only [mem_crossSetA_iff, mem_crossSetC_iff] at hx ⊢; tauto⟩,
          by rw [morseTopologicalIndex_crossSetA _ _ ha, morseTopologicalIndex_crossSetC _ _ ha]⟩⟩
      rintro ⟨⟨rfl | rfl | rfl, _⟩, hidx⟩
      · rfl
      · rw [morseTopologicalIndex_crossSetE _ _ ha,
          morseTopologicalIndex_crossSetC _ _ ha] at hidx; cases hidx
      · rw [morseTopologicalIndex_singleton_vertex,
          morseTopologicalIndex_crossSetC _ _ ha] at hidx; cases hidx
    dsimp only [b₃]; rw [morseNextBirth_def]; dsimp only; rw [hsame]; simp [hb2]
  have hb4 : b₄ univ = 1 / 10 := by
    have hsame : ((morsePredecessors (crossMatrix a00 a03) a03 univ).filter fun M ↦
        morseTopologicalIndex (crossMatrix a00 a03) M =
          morseTopologicalIndex (crossMatrix a00 a03) univ) = {crossSetC a00 a03 ha} := by
      ext M; simp only [Finset.mem_filter, mem_morsePredecessors_iff, hms_C, mem_insert_iff,
        mem_singleton_iff, Finset.mem_singleton]
      refine ⟨?_, fun h ↦ by
        rw [h]; exact ⟨⟨Or.inl rfl, subset_univ _⟩, by
          rw [morseTopologicalIndex_crossSetC _ _ ha, morseTopologicalIndex_crossUniv _ _ ha]⟩⟩
      rintro ⟨⟨rfl | rfl, _⟩, hidx⟩
      · rfl
      · rw [morseTopologicalIndex_singleton_vertex,
          morseTopologicalIndex_crossUniv _ _ ha] at hidx; cases hidx
    dsimp only [b₄]; rw [morseNextBirth_def]; dsimp only; rw [hsame]; simp [hb3]
  have hmsf : (morseSetsFinset (crossMatrix a00 a03) (1 / 2)).val = ({univ} : Multiset _) :=
    morseSetsFinset_eq_of_nodup (List.nodup_singleton _) fun M ↦ by rw [hms_U]; simp
  have hlast : ([0, 1 / 10, 1 / 4, a03, 1 / 2] : List ℝ).getLast (List.cons_ne_nil _ _) =
      1 / 2 := rfl
  rw [hfilt, hlast, morseImmortalPoints_def]
  change (morseSetsFinset (crossMatrix a00 a03) (1 / 2)).val.map
      (fun M ↦ (⟨b₄ M, ⊤, morseTopologicalIndex (crossMatrix a00 a03) M⟩ :
        Metric.PersistencePoint (ℕ × ℕ))) = _
  rw [hmsf, Multiset.map_singleton, hb4, morseTopologicalIndex_crossUniv _ _ ha]

private lemma bottleneckDist_crossMatrix_ge_three_twentieths {a00 a03 a00' a03' : ℝ}
    (ha10 : 1 / 10 < a03) (ha25 : a03 < 1 / 4) (ha25' : 1 / 4 < a03') (ha50' : a03' < 1 / 2) :
    ENNReal.ofReal (3 / 20) ≤
      Metric.bottleneckDist (morsePersistenceDiagram (crossMatrix a00 a03))
        (morsePersistenceDiagram (crossMatrix a00' a03')) := by
  refine le_bottleneckDist_of_essential_point_all_ge
    (mem_morsePersistenceDiagram_crossMatrix_lt ha10 ha25) rfl fun q hq hqtop _ ↦ ?_
  have hqmem : q ∈ (morsePersistenceDiagram (crossMatrix a00' a03')).filter (·.death = ⊤) :=
    Multiset.mem_filter.mpr ⟨hq, hqtop⟩
  rw [filter_death_top_morsePersistenceDiagram_crossMatrix_gt ha25' ha50',
    Multiset.mem_singleton] at hqmem
  subst hqmem
  rw [Metric.PersistencePoint.edist_of_index_eq
    (p := (⟨1 / 4, ⊤, (1, 1)⟩ : Metric.PersistencePoint (ℕ × ℕ)))
    (q := (⟨1 / 10, ⊤, (1, 1)⟩ : Metric.PersistencePoint (ℕ × ℕ))) rfl,
    Metric.withTopRealEDist_top_top]
  exact le_trans (by norm_num : ENNReal.ofReal (3 / 20) ≤ ENNReal.ofReal |(1 / 4 : ℝ) - 1 / 10|)
    (le_max_left _ _)

/-- Support-preserving row-stochastic jump: for every `0 < η ≤ 1 / 10`, `crossPerturbBase η`
and `crossPerturbStoch η` satisfy `d_B ≥ 3 / 20` despite having identical nonzero support and
`‖crossPerturbBase η - crossPerturbStoch η‖ ≤ 2 * η`. -/
theorem bottleneckDist_crossPerturbBase_stoch {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 10) :
    ENNReal.ofReal (3 / 20) ≤
      Metric.bottleneckDist (morsePersistenceDiagram (crossPerturbBase η))
        (morsePersistenceDiagram (crossPerturbStoch η)) := by
  rw [crossPerturbBase_def, crossPerturbStoch_def]
  exact bottleneckDist_crossMatrix_ge_three_twentieths (by linarith) (by linarith) (by linarith)
    (by linarith)

/-- Support-preserving single-entry jump refuting unguarded `Lemma 1` (`main.tex:770`): for
every `0 < η ≤ 1 / 10`, `crossPerturbBase η` and `crossPerturbSingle η` satisfy
`d_B ≥ 3 / 20` even though they differ only at `(0, 3)` by `2 * η` with identical support. -/
theorem bottleneckDist_crossPerturbBase_single {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 10) :
    ENNReal.ofReal (3 / 20) ≤
      Metric.bottleneckDist (morsePersistenceDiagram (crossPerturbBase η))
        (morsePersistenceDiagram (crossPerturbSingle η)) := by
  rw [crossPerturbBase_def, crossPerturbSingle_def]
  exact bottleneckDist_crossMatrix_ge_three_twentieths (by linarith) (by linarith) (by linarith)
    (by linarith)

/-- Refutation of unguarded `Theorem 1` (`main.tex:226–240`) even for row-stochastic matrices
sharing the exact same nonzero transition graph: no finite constant `C` suffices across
support-preserving perturbations. -/
theorem not_stability_theorem_1_support_preserving :
    ∀ C : ℝ, ∃ P P' : Matrix (Fin 4) (Fin 4) ℝ,
      P ∈ Matrix.rowStochastic ℝ (Fin 4) ∧ P' ∈ Matrix.rowStochastic ℝ (Fin 4) ∧
      (∀ i j : Fin 4, P i j ≠ 0 ↔ P' i j ≠ 0) ∧
      ∃ δ : ℝ, 0 < δ ∧ ‖P - P'‖ < δ ∧
      ¬ (Metric.bottleneckDist (morsePersistenceDiagram P) (morsePersistenceDiagram P') <
        ENNReal.ofReal (C * δ)) := by
  intro C
  let M : ℝ := max C 1
  let η : ℝ := min (1 / 10 : ℝ) (1 / (40 * M))
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hη0 : 0 < η := lt_min (by norm_num) (one_div_pos.mpr (by positivity))
  have hη1 : η ≤ 1 / 10 := min_le_left _ _
  let δ : ℝ := 3 * η
  refine ⟨crossPerturbBase η, crossPerturbStoch η,
    crossPerturbBase_mem_rowStochastic hη0.le (by linarith),
    crossPerturbStoch_mem_rowStochastic hη0.le (by linarith),
    crossPerturbBase_support_iff_stoch hη0 hη1, δ, by positivity,
    (norm_crossPerturbBase_sub_stoch hη0.le).trans_lt (by dsimp [δ]; linarith), ?_⟩
  have hlt : C * δ < 3 / 20 := by
    have h1 : C * δ ≤ M * (3 * η) := mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity)
    have h2 : η ≤ 1 / (40 * M) := min_le_right _ _
    have h3 : M * (3 * η) ≤ M * (3 * (1 / (40 * M))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by norm_num)) hM.le
    have h4 : M * (3 * (1 / (40 * M))) = 3 / 40 := by field_simp
    linarith
  exact not_lt_of_ge ((ENNReal.ofReal_le_ofReal hlt.le).trans
    (bottleneckDist_crossPerturbBase_stoch hη0 hη1))

/-- Concrete `η = 1 / 1000` witness refuting unguarded `Theorem 4` (`d_B < n² * δ` fails even
with identical nonzero support) and unguarded `Lemma 1` (`d_B < ε` fails for single-entry
support-preserving perturbation of size `2 / 1000 < 1 / 100`). -/
theorem counterexample_lemma1_and_thm4_concrete :
    let P := crossPerturbBase (1 / 1000)
    let P_stoch := crossPerturbStoch (1 / 1000)
    let P_single := crossPerturbSingle (1 / 1000)
    P ∈ Matrix.rowStochastic ℝ (Fin 4) ∧ P_stoch ∈ Matrix.rowStochastic ℝ (Fin 4) ∧
      (∀ i j : Fin 4, P i j ≠ 0 ↔ P_stoch i j ≠ 0) ∧
      ‖P - P_stoch‖ < (1 / 400 : ℝ) ∧
      ¬ (Metric.bottleneckDist (morsePersistenceDiagram P) (morsePersistenceDiagram P_stoch) <
        ENNReal.ofReal ((Fintype.card (Fin 4) ^ 2 : ℕ) * (1 / 400 : ℝ))) ∧
      (∀ i j : Fin 4, (i, j) ≠ (0, 3) → P i j = P_single i j) ∧
      (∀ i j : Fin 4, P i j ≠ 0 ↔ P_single i j ≠ 0) ∧
      |P_single 0 3 - P 0 3| < (1 / 100 : ℝ) ∧
      ¬ (Metric.bottleneckDist (morsePersistenceDiagram P) (morsePersistenceDiagram P_single) <
        ENNReal.ofReal (1 / 100 : ℝ)) := by
  refine ⟨crossPerturbBase_mem_rowStochastic (by norm_num) (by norm_num),
    crossPerturbStoch_mem_rowStochastic (by norm_num) (by norm_num),
    crossPerturbBase_support_iff_stoch (by norm_num) (by norm_num),
    (norm_crossPerturbBase_sub_stoch (by norm_num)).trans_lt (by norm_num), ?_, ?_,
    crossPerturbBase_support_iff_single (by norm_num) (by norm_num), ?_, ?_⟩
  · exact not_lt_of_ge ((ENNReal.ofReal_le_ofReal (by norm_num)).trans
      (bottleneckDist_crossPerturbBase_stoch (by norm_num) (by norm_num)))
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [crossPerturbBase_def, crossPerturbSingle_def, crossMatrix_def] at hij ⊢
  · rw [show crossPerturbSingle (1 / 1000) 0 3 - crossPerturbBase (1 / 1000) 0 3 = 1 / 500 by
      simp [crossPerturbBase_def, crossPerturbSingle_def, crossMatrix_def]; norm_num]
    norm_num
  · exact not_lt_of_ge ((ENNReal.ofReal_le_ofReal (by norm_num)).trans
      (bottleneckDist_crossPerturbBase_single (by norm_num) (by norm_num)))

end SupportPreservingThresholdRefutations

end Papers.arxiv_2503_22308
