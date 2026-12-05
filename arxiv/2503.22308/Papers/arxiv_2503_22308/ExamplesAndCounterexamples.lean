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
public import Papers.arxiv_2503_22308.MarkovMultivector
public import Papers.arxiv_2503_22308.MorsePersistence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Worked Three-State Markov Persistence Computation

Formalizes Example 1 and Section 5 of Donald Woukeng, *Persistent homology of Morse decomposition
in Markov chains based on combinatorial multivector fields* (`arXiv:2503.22308v1`), under standard
Lean axioms.

## Main declarations
- `Papers.arxiv_2503_22308.exampleMarkovMatrix`,
  `Papers.arxiv_2503_22308.exampleMarkovMatrix_mem_rowStochastic`,
  `Papers.arxiv_2503_22308.posOffDiagThresholds_exampleMarkovMatrix`: three-state row-stochastic
  transition matrix and its four positive off-diagonal thresholds.
- `Papers.arxiv_2503_22308.exampleEdge01`, `Papers.arxiv_2503_22308.exampleEdge02`,
  `Papers.arxiv_2503_22308.exampleEdge12`, `Papers.arxiv_2503_22308.exampleCluster01`,
  `Papers.arxiv_2503_22308.exampleCluster2`: explicit cells and merged multivectors.
- `Papers.arxiv_2503_22308.morseTopologicalIndex_exampleCluster01`,
  `Papers.arxiv_2503_22308.morseTopologicalIndex_exampleCluster2`,
  `Papers.arxiv_2503_22308.morseTopologicalIndex_exampleUniv`: explicit `(H_1, Ind_1)`
  topological indices.
- `Papers.arxiv_2503_22308.morseSets_exampleMarkovMatrix_of_lt_15`,
  `Papers.arxiv_2503_22308.morseSets_exampleMarkovMatrix_15`,
  `Papers.arxiv_2503_22308.morseSets_exampleMarkovMatrix_17`,
  `Papers.arxiv_2503_22308.strata_exampleMarkovMatrix_one_fifth`,
  `Papers.arxiv_2503_22308.morseSets_exampleMarkovMatrix_23`,
  `Papers.arxiv_2503_22308.morsePersistenceDiagram_exampleMarkovMatrix`: Section 3.1 / Section 5
  worked three-state computation yielding the seven-point persistence diagram.

## Source correspondence
- Example 1 (`main.tex:555–599`) and Section 5 (`main.tex:858–944`).

## Formalization Notes
None.
-/

public section
namespace Papers.arxiv_2503_22308
open Relation Set Topology TopologicalSpace
open scoped Matrix

/-! ### Private combinatorial helpers for finite concrete Markov cell complexes -/

section ConcreteHelpers

private lemma markovMultivectorField_block_eq_of_closed {S : Type*} (P : Matrix S S ℝ) (γ : ℝ)
    {M : Set (MarkovCell P)} {x₀ : MarkovCell P} (hx₀ : x₀ ∈ M)
    (hsub : M ⊆ (markovMultivectorField P γ).block x₀)
    (hclosed : ∀ x ∈ M, ∀ y : MarkovCell P, DirectMerge P γ x y → y ∈ M) :
    (markovMultivectorField P γ).block x₀ = M := by
  refine Subset.antisymm (fun y hy ↦ ?_) hsub
  rw [markovMultivectorField_block, mem_ofPred_eq, mergeEquiv_iff] at hy
  have hle : EqvGen.setoid (DirectMerge P γ) ≤ Setoid.ker (· ∈ M) :=
    Setoid.eqvGen_le fun a b hd ↦ propext ⟨fun ha ↦ hclosed a ha b hd,
      fun hb ↦ hclosed b hb a hd.symm⟩
  exact (hle hy).mp hx₀

private lemma eq_of_morse_dag {S : Type*} (P : Matrix S S ℝ) (γ : ℝ)
    (ms : List (Set (MarkovCell P)))
    (hcov : ∀ x : MarkovCell P, ∃ M ∈ ms, x ∈ M)
    (hstrata : ∀ M ∈ ms, ∃ x₀ ∈ M, (markovMultivectorField P γ).block x₀ = M)
    (rk : Set (MarkovCell P) → ℕ)
    (hrk : ∀ M₁ ∈ ms, ∀ M₂ ∈ ms, M₁ ≠ M₂ → (M₂ ∩ mouth M₁).Nonempty → rk M₂ < rk M₁) :
    (markovMultivectorField P γ).strata = {M | M ∈ ms} ∧
      morseSets P γ = {M | M ∈ ms} := by
  let V := markovMultivectorField P γ
  have hmem_ms : ∀ W : V.Multivector, W.1 ∈ ms := by
    intro W
    obtain ⟨x, hxW⟩ := V.nonempty_of_mem W.1 W.2
    obtain ⟨M, hM, hxM⟩ := hcov x
    obtain ⟨x₀, _, hblk⟩ := hstrata M hM
    have hxblk : x ∈ V.block x₀ := hblk ▸ hxM
    have heq : W.1 = M :=
      (V.eq_block_of_mem W.2 hxW).trans ((V.block_eq_of_mem hxblk).trans hblk)
    exact heq ▸ hM
  have hstr : V.strata = {M | M ∈ ms} := by
    ext M
    refine ⟨fun hM ↦ hmem_ms ⟨M, hM⟩, fun hM ↦ ?_⟩
    obtain ⟨x₀, _, hblk⟩ := hstrata M hM
    exact hblk ▸ V.block_mem_strata x₀
  have hstep : ∀ {W₁ W₂ : V.Multivector},
      Nonempty (@Quiver.Hom V.Multivector V.mGraphQuiver W₁ W₂) →
        rk W₂.1 ≤ rk W₁.1 ∧ (rk W₂.1 = rk W₁.1 → W₁ = W₂) := by
    intro W₁ W₂ he
    rcases V.nonempty_mGraphQuiver_hom_iff.mp he with rfl | ⟨z, hz₂, hzmo⟩
    · exact ⟨le_rfl, fun _ ↦ rfl⟩
    · have hne : W₁.1 ≠ W₂.1 := fun heq ↦ (mem_mouth_iff.mp hzmo).2 (heq ▸ hz₂)
      have hlt : rk W₂.1 < rk W₁.1 :=
        hrk W₁.1 (hmem_ms W₁) W₂.1 (hmem_ms W₂) hne ⟨z, hz₂, hzmo⟩
      exact ⟨hlt.le, fun heq ↦ (ne_of_lt hlt heq).elim⟩
  have hpath : ∀ {W₁ W₂ : V.Multivector},
      @Quiver.Path V.Multivector V.mGraphQuiver W₁ W₂ →
        rk W₂.1 ≤ rk W₁.1 ∧ (rk W₂.1 = rk W₁.1 → W₁ = W₂) := fun p ↦ by
    induction p with
    | nil => exact ⟨le_rfl, fun _ ↦ rfl⟩
    | cons _ e ih =>
      obtain ⟨hle, heq⟩ := hstep ⟨e⟩
      exact ⟨hle.trans ih.1, fun h ↦ (ih.2 (by omega)).trans (heq (by omega))⟩
  have hscc_val : ∀ W₀ : V.Multivector,
      V.sccUnion (@Quiver.StronglyConnectedComponent.mk V.Multivector V.mGraphQuiver W₀) =
        W₀.1 := fun W₀ ↦ Set.ext fun y ↦ V.mem_sccUnion_iff.trans
    ⟨fun ⟨W, hW, hy⟩ ↦ by
      obtain ⟨⟨p₁⟩, ⟨p₂⟩⟩ :=
        (@Quiver.StronglyConnectedComponent.mk_eq_mk V.Multivector V.mGraphQuiver W W₀).mp hW
      exact (hpath p₁).2 (le_antisymm (hpath p₁).1 (hpath p₂).1) ▸ hy,
     fun hy ↦ ⟨W₀, rfl, hy⟩⟩
  have hmorse : morseSets P γ = {M | M ∈ ms} := by
    ext M
    simp only [morseSets_def, mem_range, mem_ofPred_eq]
    refine ⟨fun ⟨C, hC⟩ ↦ ?_, fun hM ↦ ?_⟩
    · subst hC
      induction C using Quotient.inductionOn with
      | h W₀ => exact (hscc_val W₀).symm ▸ hmem_ms W₀
    · obtain ⟨x₀, _, hblk⟩ := hstrata M hM
      let W₀ : V.Multivector := ⟨M, hblk ▸ V.block_mem_strata x₀⟩
      exact ⟨@Quiver.StronglyConnectedComponent.mk V.Multivector V.mGraphQuiver W₀,
        hscc_val W₀⟩
  exact ⟨hstr, hmorse⟩

private lemma nodup_of_pairwise_disjoint_nonempty {α : Type*} {l : List (Set α)}
    (hdisj : l.Pairwise Disjoint) (hne : ∀ s ∈ l, s.Nonempty) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.pairwise_cons] at hdisj
    refine List.nodup_cons.mpr ⟨fun ha ↦ ?_,
      ih hdisj.2 fun s hs ↦ hne s (List.mem_cons_of_mem a hs)⟩
    obtain ⟨x, hx⟩ := hne a List.mem_cons_self
    exact disjoint_left.mp (hdisj.1 a ha) hx hx

private lemma morseNextBirth_eq_of_lists {S : Type*} [Fintype S] [LinearOrder S]
    {P : Matrix S S ℝ} {birth : Set (MarkovCell P) → ℝ} {γ_prev γ : ℝ}
    {M' : Set (MarkovCell P)} (sameL : List (Set (MarkovCell P)))
    (hsame : ∀ M, (M ∈ morseSets P γ_prev ∧ M ⊆ M' ∧
        morseTopologicalIndex P M = morseTopologicalIndex P M') ↔ M ∈ sameL) :
    morseNextBirth P birth γ_prev γ M' = by
      classical
      exact if h : (sameL.toFinset).Nonempty then
        ((sameL.toFinset).image birth).min' (h.image birth) else γ := by
  classical
  rw [morseNextBirth_def]
  have hfeq : (morsePredecessors P γ_prev M').filter
      (fun M ↦ morseTopologicalIndex P M = morseTopologicalIndex P M') = sameL.toFinset := by
    ext M
    simp only [Finset.mem_filter, mem_morsePredecessors_iff, List.mem_toFinset, ← hsame M,
      and_assoc]
  simp only [hfeq]

private lemma morseClusterDeaths_eq_of_lists {S : Type*} [Fintype S] [LinearOrder S]
    {P : Matrix S S ℝ} {birth : Set (MarkovCell P) → ℝ} {γ_prev γ : ℝ}
    {M' : Set (MarkovCell P)} (diffL sameL : List (Set (MarkovCell P)))
    (hdnd : diffL.Nodup) (hsnd : sameL.Nodup)
    (hdiff : ∀ M, (M ∈ morseSets P γ_prev ∧ M ⊆ M' ∧
        morseTopologicalIndex P M ≠ morseTopologicalIndex P M') ↔ M ∈ diffL)
    (hsame : ∀ M, (M ∈ morseSets P γ_prev ∧ M ⊆ M' ∧
        morseTopologicalIndex P M = morseTopologicalIndex P M') ↔ M ∈ sameL) :
    morseClusterDeaths P birth γ_prev γ M' = by
      classical
      exact ((diffL : Multiset _).map fun M ↦
          ⟨birth M, (γ : WithTop ℝ), morseTopologicalIndex P M⟩) +
        ((((sameL : Multiset _).map birth).erase
          (morseNextBirth P birth γ_prev γ M')).map fun b ↦
            ⟨b, (γ : WithTop ℝ), morseTopologicalIndex P M'⟩) := by
  classical
  rw [morseClusterDeaths_def]
  have hfdiff : (morsePredecessors P γ_prev M').filter
      (fun M ↦ morseTopologicalIndex P M ≠ morseTopologicalIndex P M') =
      ⟨(diffL : Multiset _), Multiset.coe_nodup.mpr hdnd⟩ := by
    ext M
    simp only [Finset.mem_filter, mem_morsePredecessors_iff, Finset.mem_mk, Multiset.mem_coe,
      ← hdiff M, and_assoc]
  have hfsame : (morsePredecessors P γ_prev M').filter
      (fun M ↦ morseTopologicalIndex P M = morseTopologicalIndex P M') =
      ⟨(sameL : Multiset _), Multiset.coe_nodup.mpr hsnd⟩ := by
    ext M
    simp only [Finset.mem_filter, mem_morsePredecessors_iff, Finset.mem_mk, Multiset.mem_coe,
      ← hsame M, and_assoc]
  simp only [hfdiff, hfsame]

end ConcreteHelpers

/-! ### Section 3.1 (Example 1) and Section 5: Three-state persistence diagram computation -/

/-- Three-state row-stochastic transition matrix from Example 1 (`main.tex:559–565`,
`main.tex:865–871`). -/
noncomputable def exampleMarkovMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦ match i, j with
  | 0, 0 => 1 / 2
  | 0, 1 => 17 / 100
  | 0, 2 => 33 / 100
  | 1, 0 => 17 / 100
  | 1, 1 => 3 / 5
  | 1, 2 => 23 / 100
  | 2, 0 => 3 / 20
  | 2, 1 => 3 / 20
  | 2, 2 => 7 / 10

theorem exampleMarkovMatrix_def :
    exampleMarkovMatrix =
      Matrix.of fun i j : Fin 3 ↦ match i, j with
      | 0, 0 => 1 / 2
      | 0, 1 => 17 / 100
      | 0, 2 => 33 / 100
      | 1, 0 => 17 / 100
      | 1, 1 => 3 / 5
      | 1, 2 => 23 / 100
      | 2, 0 => 3 / 20
      | 2, 1 => 3 / 20
      | 2, 2 => 7 / 10 := by rfl

theorem exampleMarkovMatrix_mem_rowStochastic :
    exampleMarkovMatrix ∈ Matrix.rowStochastic ℝ (Fin 3) :=
  Matrix.mem_rowStochastic_iff_sum.mpr
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [exampleMarkovMatrix],
      fun i ↦ by fin_cases i <;> norm_num [exampleMarkovMatrix, Fin.sum_univ_three]⟩

/-- Positive off-diagonal transition thresholds of `exampleMarkovMatrix` (`main.tex:873`). -/
theorem posOffDiagThresholds_exampleMarkovMatrix :
    posOffDiagThresholds exampleMarkovMatrix = [3 / 20, 17 / 100, 23 / 100, 33 / 100] := by
  refine posOffDiagThresholds_eq_of_pairwise (by norm_num) fun r ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨2, 0, by decide, by norm_num [exampleMarkovMatrix], by norm_num [exampleMarkovMatrix]⟩
    · exact ⟨0, 1, by decide, by norm_num [exampleMarkovMatrix], by norm_num [exampleMarkovMatrix]⟩
    · exact ⟨1, 2, by decide, by norm_num [exampleMarkovMatrix], by norm_num [exampleMarkovMatrix]⟩
    · exact ⟨0, 2, by decide, by norm_num [exampleMarkovMatrix], by norm_num [exampleMarkovMatrix]⟩
  · rintro ⟨i, j, hij, _, rfl⟩
    fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [exampleMarkovMatrix]

section ExampleComputation

private noncomputable abbrev exN₀ : MarkovCell exampleMarkovMatrix :=
  vertexCell exampleMarkovMatrix 0
private noncomputable abbrev exN₁ : MarkovCell exampleMarkovMatrix :=
  vertexCell exampleMarkovMatrix 1
private noncomputable abbrev exN₂ : MarkovCell exampleMarkovMatrix :=
  vertexCell exampleMarkovMatrix 2

private lemma exPos01 :
    0 < exampleMarkovMatrix 0 1 ∨ 0 < exampleMarkovMatrix 1 0 :=
  Or.inl (by norm_num [exampleMarkovMatrix])
private lemma exPos02 :
    0 < exampleMarkovMatrix 0 2 ∨ 0 < exampleMarkovMatrix 2 0 :=
  Or.inl (by norm_num [exampleMarkovMatrix])
private lemma exPos12 :
    0 < exampleMarkovMatrix 1 2 ∨ 0 < exampleMarkovMatrix 2 1 :=
  Or.inl (by norm_num [exampleMarkovMatrix])

/-- Undirected transition edge $\{N_1, N_2\}$ of `exampleMarkovMatrix` (`0`-indexed as `{0, 1}`). -/
noncomputable def exampleEdge01 : MarkovCell exampleMarkovMatrix :=
  edgeCell exampleMarkovMatrix (by decide : (0 : Fin 3) ≠ 1) exPos01
theorem exampleEdge01_def :
    exampleEdge01 =
      edgeCell exampleMarkovMatrix (by decide : (0 : Fin 3) ≠ 1)
        (Or.inl (by norm_num [exampleMarkovMatrix])) := by rfl

/-- Undirected transition edge $\{N_1, N_3\}$ of `exampleMarkovMatrix` (`0`-indexed as `{0, 2}`). -/
noncomputable def exampleEdge02 : MarkovCell exampleMarkovMatrix :=
  edgeCell exampleMarkovMatrix (by decide : (0 : Fin 3) ≠ 2) exPos02
theorem exampleEdge02_def :
    exampleEdge02 =
      edgeCell exampleMarkovMatrix (by decide : (0 : Fin 3) ≠ 2)
        (Or.inl (by norm_num [exampleMarkovMatrix])) := by rfl

/-- Undirected transition edge $\{N_2, N_3\}$ of `exampleMarkovMatrix` (`0`-indexed as `{1, 2}`). -/
noncomputable def exampleEdge12 : MarkovCell exampleMarkovMatrix :=
  edgeCell exampleMarkovMatrix (by decide : (1 : Fin 3) ≠ 2) exPos12
theorem exampleEdge12_def :
    exampleEdge12 =
      edgeCell exampleMarkovMatrix (by decide : (1 : Fin 3) ≠ 2)
        (Or.inl (by norm_num [exampleMarkovMatrix])) := by rfl

private lemma card_exampleEdge01 : (exampleEdge01 : Finset (Fin 3)).card = 2 := by
  rw [exampleEdge01]; simp
private lemma card_exampleEdge02 : (exampleEdge02 : Finset (Fin 3)).card = 2 := by
  rw [exampleEdge02]; simp
private lemma card_exampleEdge12 : (exampleEdge12 : Finset (Fin 3)).card = 2 := by
  rw [exampleEdge12]; simp

private lemma exampleMarkovCell_cases (x : MarkovCell exampleMarkovMatrix) :
    x = exN₀ ∨ x = exN₁ ∨ x = exN₂ ∨
      x = exampleEdge01 ∨ x = exampleEdge02 ∨ x = exampleEdge12 := by
  rcases markovCell_eq_vertex_or_edge x with ⟨i, rfl⟩ | ⟨i, j, hne, hpos, rfl⟩
  · fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  · fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (edgeCell_symm _ _ _))))
    · exact (hne rfl).elim
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (edgeCell_symm _ _ _)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (edgeCell_symm _ _ _)))))
    · exact (hne rfl).elim

private lemma exampleCell_distinct :
    exN₀ ≠ exN₁ ∧ exN₀ ≠ exN₂ ∧ exN₁ ≠ exN₂ ∧
    exN₀ ≠ exampleEdge01 ∧ exN₀ ≠ exampleEdge02 ∧ exN₀ ≠ exampleEdge12 ∧
    exN₁ ≠ exampleEdge01 ∧ exN₁ ≠ exampleEdge02 ∧ exN₁ ≠ exampleEdge12 ∧
    exN₂ ≠ exampleEdge01 ∧ exN₂ ≠ exampleEdge02 ∧ exN₂ ≠ exampleEdge12 ∧
    exampleEdge01 ≠ exampleEdge02 ∧ exampleEdge01 ≠ exampleEdge12 ∧
    exampleEdge02 ≠ exampleEdge12 := by
  refine ⟨by simp, by simp, by simp,
    vertexCell_ne_edgeCell _ _ _ _, vertexCell_ne_edgeCell _ _ _ _, vertexCell_ne_edgeCell _ _ _ _,
    vertexCell_ne_edgeCell _ _ _ _, vertexCell_ne_edgeCell _ _ _ _, vertexCell_ne_edgeCell _ _ _ _,
    vertexCell_ne_edgeCell _ _ _ _, vertexCell_ne_edgeCell _ _ _ _, vertexCell_ne_edgeCell _ _ _ _,
    (by rw [exampleEdge01, exampleEdge02, Ne, edgeCell_eq_edgeCell_iff]; decide),
    (by rw [exampleEdge01, exampleEdge12, Ne, edgeCell_eq_edgeCell_iff]; decide),
    (by rw [exampleEdge02, exampleEdge12, Ne, edgeCell_eq_edgeCell_iff]; decide)⟩

/-- Merged multivector $V_1^* = \{N_1, N_2, (N_1, N_2)\}$ (`main.tex:590, 885, 911`). -/
noncomputable def exampleCluster01 : Set (MarkovCell exampleMarkovMatrix) :=
  {exN₀, exN₁, exampleEdge01}
theorem exampleCluster01_def :
    exampleCluster01 = {vertexCell exampleMarkovMatrix 0, vertexCell exampleMarkovMatrix 1,
      exampleEdge01} := by rfl

/-- Merged multivector $V_3^* = \{N_3, (N_1, N_3), (N_2, N_3)\}$ (`main.tex:590, 883, 906`). -/
noncomputable def exampleCluster2 : Set (MarkovCell exampleMarkovMatrix) :=
  {exN₂, exampleEdge02, exampleEdge12}
theorem exampleCluster2_def :
    exampleCluster2 = {vertexCell exampleMarkovMatrix 2, exampleEdge02, exampleEdge12} := by rfl

private lemma closure_exampleCluster01 :
    closure exampleCluster01 = exampleCluster01 := by
  refine Subset.antisymm (fun x hx ↦ ?_) subset_closure
  rw [closure_upperSet] at hx
  obtain ⟨y, hy, hxy⟩ := hx
  rcases exampleMarkovCell_cases x with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [exampleCluster01]
  · simp [exampleCluster01]
  · simp only [exampleCluster01, mem_insert_iff, mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · exact absurd (vertexCell_inj.mp (Subtype.ext (Finset.eq_of_subset_of_card_le hxy (by simp))))
        (by decide)
    · exact absurd (vertexCell_inj.mp (Subtype.ext (Finset.eq_of_subset_of_card_le hxy (by simp))))
        (by decide)
    · have := (vertexCell_le_edgeCell_iff _ _).mp hxy; omega
  · simp only [exampleCluster01, mem_insert_iff, mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · exact (not_edgeCell_le_vertexCell _ _ hxy).elim
    · exact (not_edgeCell_le_vertexCell _ _ hxy).elim
    · simp [exampleCluster01]
  · simp only [exampleCluster01, mem_insert_iff, mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · exact (not_edgeCell_le_vertexCell _ _ hxy).elim
    · exact (not_edgeCell_le_vertexCell _ _ hxy).elim
    · exact absurd (Subtype.ext (Finset.eq_of_subset_of_card_le hxy
          (by rw [card_exampleEdge02, card_exampleEdge01])))
        exampleCell_distinct.2.2.2.2.2.2.2.2.2.2.2.2.1.symm
  · simp only [exampleCluster01, mem_insert_iff, mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · exact (not_edgeCell_le_vertexCell _ _ hxy).elim
    · exact (not_edgeCell_le_vertexCell _ _ hxy).elim
    · exact absurd (Subtype.ext (Finset.eq_of_subset_of_card_le hxy
          (by rw [card_exampleEdge12, card_exampleEdge01])))
        exampleCell_distinct.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm

private lemma isClosed_exampleCluster01 : IsClosed exampleCluster01 :=
  closure_subset_iff_isClosed.mp closure_exampleCluster01.le

private lemma mouth_exampleCluster01 : mouth exampleCluster01 = ∅ := by
  rw [mouth_def, closure_exampleCluster01, sdiff_self]

private lemma closure_exampleCluster2 :
    closure exampleCluster2 = {exN₀, exN₁, exN₂, exampleEdge02, exampleEdge12} := by
  have hle0 : exN₀ ≤ exampleEdge02 := (vertexCell_le_edgeCell_iff _ _).mpr (Or.inl rfl)
  have hle1 : exN₁ ≤ exampleEdge12 := (vertexCell_le_edgeCell_iff _ _).mpr (Or.inl rfl)
  ext x
  rcases exampleMarkovCell_cases x with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [mem_insert_iff, mem_singleton_iff, true_or, iff_true]
    exact (isLowerSet_closure_markovCell _ _) hle0 (subset_closure (by simp [exampleCluster2]))
  · simp only [mem_insert_iff, mem_singleton_iff, true_or, or_true, iff_true]
    exact (isLowerSet_closure_markovCell _ _) hle1 (subset_closure (by simp [exampleCluster2]))
  · simp only [mem_insert_iff, mem_singleton_iff, true_or, or_true, iff_true]
    exact subset_closure (by simp [exampleCluster2])
  · have hnot : exampleEdge01 ∉ ({exN₀, exN₁, exN₂, exampleEdge02, exampleEdge12} : Set _) := by
      obtain ⟨_, _, _, h4, _, _, h7, _, _, h10, _, _, h13, h14, _⟩ := exampleCell_distinct
      simp [h4.symm, h7.symm, h10.symm, h13, h14]
    simp only [hnot, iff_false]
    rw [closure_upperSet]
    rintro ⟨y, hy, hxy⟩
    simp only [exampleCluster2, mem_insert_iff, mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl
    · exact not_edgeCell_le_vertexCell _ _ hxy
    · exact exampleCell_distinct.2.2.2.2.2.2.2.2.2.2.2.2.1
        (Subtype.ext (Finset.eq_of_subset_of_card_le hxy
          (by rw [card_exampleEdge01, card_exampleEdge02])))
    · exact exampleCell_distinct.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (Subtype.ext (Finset.eq_of_subset_of_card_le hxy
          (by rw [card_exampleEdge01, card_exampleEdge12])))
  · exact iff_of_true (subset_closure (by simp [exampleCluster2])) (by simp)
  · exact iff_of_true (subset_closure (by simp [exampleCluster2])) (by simp)

private lemma mouth_exampleCluster2 : mouth exampleCluster2 = {exN₀, exN₁} := by
  obtain ⟨h01, h02, h12, _, h0e02, h0e12, _, h1e02, h1e12, _, _, _, _, _, _⟩ :=
    exampleCell_distinct
  rw [mouth_def, closure_exampleCluster2]
  ext x
  simp only [exampleCluster2, mem_sdiff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl | rfl, hn⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (hn (Or.inl rfl)).elim
    · exact (hn (Or.inr (Or.inl rfl))).elim
    · exact (hn (Or.inr (Or.inr rfl))).elim
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, by simp [h02, h0e02, h0e12]⟩
    · exact ⟨Or.inr (Or.inl rfl), by simp [h12, h1e02, h1e12]⟩

/-- Topological index of `exampleCluster01 = {N₁, N₂, (N₁, N₂)}` is `(0, 0)` (`main.tex:911`). -/
theorem morseTopologicalIndex_exampleCluster01 :
    morseTopologicalIndex exampleMarkovMatrix exampleCluster01 = (0, 0) := by
  obtain ⟨h01, h02, h12, h0e01, _, _, h1e01, _, _, h2e01, _, _, _, _, _⟩ := exampleCell_distinct
  have hf0 : (closurePreComplex exampleMarkovMatrix exampleCluster01).faceCount 0 = 2 := by
    rw [faceCount_zero_closurePreComplex_eq_cellVertexCount, closure_exampleCluster01,
      cellVertexCount_def, show {x ∈ exampleCluster01 | (x : Finset (Fin 3)).card = 1} =
        {exN₀, exN₁} by
      ext x; simp only [exampleCluster01, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
      refine ⟨?_, by rintro (rfl | rfl) <;> simp⟩
      rintro ⟨rfl | rfl | rfl, hc⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · rw [card_exampleEdge01] at hc; omega,
      ncard_pair h01]
  have he1 : cellEdgeCount exampleMarkovMatrix exampleCluster01 = 1 := by
    rw [cellEdgeCount_def, show {x ∈ exampleCluster01 | (x : Finset (Fin 3)).card = 2} =
        {exampleEdge01} by
      ext x; simp only [exampleCluster01, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
      refine ⟨?_, by rintro rfl; exact ⟨Or.inr (Or.inr rfl), card_exampleEdge01⟩⟩
      rintro ⟨rfl | rfl | rfl, hc⟩
      · simp at hc
      · simp at hc
      · rfl, ncard_singleton]
  have hb1 := bettiOne_closure_of_connected (M := exampleCluster01) (i₀ := 0)
    (subset_closure (by simp [exampleCluster01])) fun i hi ↦ by
      fin_cases i
      · exact .refl
      · exact .single ⟨by decide, exPos01.symm,
          by simpa [exampleCluster01, exampleEdge01] using Or.inr (Or.inr (edgeCell_symm _ _ _))⟩
      · rw [closure_exampleCluster01] at hi
        simp [exampleCluster01, h02.symm, h12.symm, h2e01] at hi
  rw [hf0, he1] at hb1
  have h1 : (morseTopologicalIndex exampleMarkovMatrix exampleCluster01).1 = 0 := by omega
  exact Prod.ext h1 ((morseTopologicalIndex_of_isClosed isClosed_exampleCluster01).trans h1)

/-- Topological index of `exampleCluster2 = {N₃, (N₁, N₃), (N₂, N₃)}` is `(0, 1)` (`main.tex:906,
912`). -/
theorem morseTopologicalIndex_exampleCluster2 :
    morseTopologicalIndex exampleMarkovMatrix exampleCluster2 = (0, 1) := by
  obtain ⟨h01, h02, h12, _, h0e02, h0e12, _, h1e02, h1e12, _, _, _, _, _, he02_12⟩ :=
    exampleCell_distinct
  have hf0 : (closurePreComplex exampleMarkovMatrix exampleCluster2).faceCount 0 = 3 := by
    rw [faceCount_zero_closurePreComplex_eq_cellVertexCount, closure_exampleCluster2,
      cellVertexCount_def, show {x ∈ ({exN₀, exN₁, exN₂, exampleEdge02, exampleEdge12} : Set _) |
        (x : Finset (Fin 3)).card = 1} = {exN₀, exN₁, exN₂} by
      ext x; simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
      refine ⟨?_, by rintro (rfl | rfl | rfl) <;> simp⟩
      rintro ⟨rfl | rfl | rfl | rfl | rfl, hc⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · rw [card_exampleEdge02] at hc; omega
      · rw [card_exampleEdge12] at hc; omega,
      ncard_insert_of_notMem (by simp [h01, h02]), ncard_pair h12]
  have hv1 : cellVertexCount exampleMarkovMatrix exampleCluster2 = 1 := by
    rw [cellVertexCount_def, show {x ∈ exampleCluster2 | (x : Finset (Fin 3)).card = 1} = {exN₂} by
      ext x; simp only [exampleCluster2, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
      refine ⟨?_, by rintro rfl; simp⟩
      rintro ⟨rfl | rfl | rfl, hc⟩
      · rfl
      · rw [card_exampleEdge02] at hc; omega
      · rw [card_exampleEdge12] at hc; omega, ncard_singleton]
  have he2 : cellEdgeCount exampleMarkovMatrix exampleCluster2 = 2 := by
    rw [cellEdgeCount_def, show {x ∈ exampleCluster2 | (x : Finset (Fin 3)).card = 2} =
        {exampleEdge02, exampleEdge12} by
      ext x; simp only [exampleCluster2, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
      refine ⟨?_, by rintro (rfl | rfl) <;> simp [exampleEdge02, exampleEdge12]⟩
      rintro ⟨rfl | rfl | rfl, hc⟩
      · simp at hc
      · exact Or.inl rfl
      · exact Or.inr rfl, ncard_pair he02_12]
  have hb1 := bettiOne_closure_of_connected (M := exampleCluster2) (i₀ := 2)
    (subset_closure (by simp [exampleCluster2])) fun i _ ↦ by
      fin_cases i
      · exact .single ⟨by decide, exPos02, by simp [exampleCluster2, exampleEdge02]⟩
      · exact .single ⟨by decide, exPos12, by simp [exampleCluster2, exampleEdge12]⟩
      · exact .refl
  have hrel := relBettiOne_of_edge_anchored (M := exampleCluster2) fun i hi ↦ by
    fin_cases i
    · exfalso; simp [exampleCluster2, h02, h0e02, h0e12] at hi
    · exfalso; simp [exampleCluster2, h12, h1e02, h1e12] at hi
    · exact ⟨0, by simp [mouth_exampleCluster2],
        .single ⟨by decide, exPos02.symm,
          by simpa [exampleCluster2, exampleEdge02] using Or.inr (Or.inl (edgeCell_symm _ _ _))⟩⟩
  rw [hf0, he2] at hb1; rw [hv1, he2] at hrel
  exact Prod.ext (by omega) (by omega)

/-- Topological index of the full complex `Set.univ` of `exampleMarkovMatrix` is `(1, 1)`
(`main.tex:916`). -/
theorem morseTopologicalIndex_exampleUniv :
    morseTopologicalIndex exampleMarkovMatrix univ = (1, 1) := by
  obtain ⟨h01, h02, h12, h0e01, h0e02, h0e12, h1e01, h1e02, h1e12, h2e01, h2e02, h2e12,
    he01_02, he01_12, he02_12⟩ := exampleCell_distinct
  have hf0 : (closurePreComplex exampleMarkovMatrix univ).faceCount 0 = 3 := by
    rw [faceCount_zero_closurePreComplex_eq_cellVertexCount, closure_univ, cellVertexCount_def,
      show {x ∈ (univ : Set (MarkovCell exampleMarkovMatrix)) | (x : Finset (Fin 3)).card = 1} =
        {exN₀, exN₁, exN₂} by
      ext x; rcases exampleMarkovCell_cases x with rfl | rfl | rfl | rfl | rfl | rfl
      · simp
      · simp
      · simp
      · simp [h0e01.symm, h1e01.symm, h2e01.symm, card_exampleEdge01]
      · simp [h0e02.symm, h1e02.symm, h2e02.symm, card_exampleEdge02]
      · simp [h0e12.symm, h1e12.symm, h2e12.symm, card_exampleEdge12],
      ncard_insert_of_notMem (by simp [h01, h02]), ncard_pair h12]
  have he3 : cellEdgeCount exampleMarkovMatrix univ = 3 := by
    rw [cellEdgeCount_def, show {x ∈ (univ : Set (MarkovCell exampleMarkovMatrix)) |
        (x : Finset (Fin 3)).card = 2} = {exampleEdge01, exampleEdge02, exampleEdge12} by
      ext x; rcases exampleMarkovCell_cases x with rfl | rfl | rfl | rfl | rfl | rfl
      · simp [h0e01, h0e02, h0e12]
      · simp [h1e01, h1e02, h1e12]
      · simp [h2e01, h2e02, h2e12]
      · simp [card_exampleEdge01]
      · simp [card_exampleEdge02]
      · simp [card_exampleEdge12],
      ncard_insert_of_notMem (by simp [he01_02, he01_12]), ncard_pair he02_12]
  have hb1 := bettiOne_closure_of_connected (M := (univ : Set (MarkovCell exampleMarkovMatrix)))
    (i₀ := 0) ((closure_univ (X := MarkovCell exampleMarkovMatrix)).symm ▸ mem_univ _)
    fun i _ ↦ by
      fin_cases i
      · exact .refl
      · exact .single ⟨by decide, exPos01.symm, mem_univ _⟩
      · exact .single ⟨by decide, exPos02.symm, mem_univ _⟩
  rw [hf0, he3] at hb1
  have h1 : (morseTopologicalIndex exampleMarkovMatrix univ).1 = 1 := by omega
  exact Prod.ext h1 ((morseTopologicalIndex_of_isClosed isClosed_univ).trans h1)

private lemma example_block_cluster2 {γ : ℝ} (h15 : 3 / 20 ≤ γ) (h23 : γ < 23 / 100) :
    (markovMultivectorField exampleMarkovMatrix γ).block exN₂ = exampleCluster2 := by
  refine markovMultivectorField_block_eq_of_closed _ _ (by simp [exampleCluster2]) ?_ ?_
  · rintro x (rfl | rfl | rfl)
    · exact (markovMultivectorField _ _).mem_block _
    · rw [mem_markovMultivectorField_block_iff, exampleEdge02, ← edgeCell_symm]
      exact EqvGen.rel _ _ (directMerge_vertexCell_edgeCell (by decide) _
        (by norm_num [exampleMarkovMatrix])
        (by simpa [exampleMarkovMatrix] using h15))
    · rw [mem_markovMultivectorField_block_iff, exampleEdge12, ← edgeCell_symm]
      exact EqvGen.rel _ _ (directMerge_vertexCell_edgeCell (by decide) _
        (by norm_num [exampleMarkovMatrix])
        (by simpa [exampleMarkovMatrix] using h15))
  · intro x hx y hd
    rcases exampleMarkovCell_cases y with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [exampleCluster2, mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact (not_directMerge_vertexCell_vertexCell hd).elim
      · rcases (directMerge_edgeCell_vertexCell_iff _ _).mp hd with ⟨h, _, hle⟩ | ⟨h, _⟩
        · norm_num [exampleMarkovMatrix] at hle; linarith
        · exact absurd h (by decide)
      · rcases (directMerge_edgeCell_vertexCell_iff _ _).mp hd with ⟨h, _⟩ | ⟨h, _⟩ <;>
          exact absurd h (by decide)
    · simp only [exampleCluster2, mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact (not_directMerge_vertexCell_vertexCell hd).elim
      · rcases (directMerge_edgeCell_vertexCell_iff _ _).mp hd with ⟨h, _⟩ | ⟨h, _⟩ <;>
          exact absurd h (by decide)
      · rcases (directMerge_edgeCell_vertexCell_iff _ _).mp hd with ⟨h, _, hle⟩ | ⟨h, _⟩
        · norm_num [exampleMarkovMatrix] at hle; linarith
        · exact absurd h (by decide)
    · simp [exampleCluster2]
    · simp only [exampleCluster2, mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · rcases (directMerge_vertexCell_edgeCell_iff _ _).mp hd with ⟨h, _⟩ | ⟨h, _⟩ <;>
          exact absurd h (by decide)
      · exact (not_directMerge_edgeCell_edgeCell _ _ _ _ hd).elim
      · exact (not_directMerge_edgeCell_edgeCell _ _ _ _ hd).elim
    · simp [exampleCluster2]
    · simp [exampleCluster2]

private lemma example_block_cluster01 {γ : ℝ} (h17 : 17 / 100 ≤ γ) (h23 : γ < 23 / 100) :
    (markovMultivectorField exampleMarkovMatrix γ).block exN₀ = exampleCluster01 := by
  refine markovMultivectorField_block_eq_of_closed _ _ (by simp [exampleCluster01]) ?_ ?_
  · rintro x (rfl | rfl | rfl)
    · exact (markovMultivectorField _ _).mem_block _
    · rw [mem_markovMultivectorField_block_iff]
      exact EqvGen.trans _ exampleEdge01 _
        (EqvGen.rel _ _ (directMerge_vertexCell_edgeCell (by decide) exPos01
          (by norm_num [exampleMarkovMatrix]) (by simpa [exampleMarkovMatrix] using h17)))
        (EqvGen.symm _ _ (EqvGen.rel _ _ (by
          rw [exampleEdge01, ← edgeCell_symm]
          exact directMerge_vertexCell_edgeCell (by decide) _
            (by norm_num [exampleMarkovMatrix]) (by simpa [exampleMarkovMatrix] using h17))))
    · rw [mem_markovMultivectorField_block_iff]
      exact EqvGen.rel _ _ (directMerge_vertexCell_edgeCell (by decide) exPos01
        (by norm_num [exampleMarkovMatrix]) (by simpa [exampleMarkovMatrix] using h17))
  · intro x hx y hd
    rcases exampleMarkovCell_cases y with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [exampleCluster01]
    · simp [exampleCluster01]
    · simp only [exampleCluster01, mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact (not_directMerge_vertexCell_vertexCell hd).elim
      · exact (not_directMerge_vertexCell_vertexCell hd).elim
      · rcases (directMerge_edgeCell_vertexCell_iff _ _).mp hd with ⟨h, _⟩ | ⟨h, _⟩ <;>
          exact absurd h (by decide)
    · simp [exampleCluster01]
    · simp only [exampleCluster01, mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · rcases (directMerge_vertexCell_edgeCell_iff _ _).mp hd with ⟨_, _, hle⟩ | ⟨h, _⟩
        · norm_num [exampleMarkovMatrix] at hle; linarith
        · exact absurd h (by decide)
      · rcases (directMerge_vertexCell_edgeCell_iff _ _).mp hd with ⟨h, _⟩ | ⟨h, _⟩ <;>
          exact absurd h (by decide)
      · exact (not_directMerge_edgeCell_edgeCell _ _ _ _ hd).elim
    · simp only [exampleCluster01, mem_insert_iff, mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · rcases (directMerge_vertexCell_edgeCell_iff _ _).mp hd with ⟨h, _⟩ | ⟨h, _⟩ <;>
          exact absurd h (by decide)
      · rcases (directMerge_vertexCell_edgeCell_iff _ _).mp hd with ⟨_, _, hle⟩ | ⟨h, _⟩
        · norm_num [exampleMarkovMatrix] at hle; linarith
        · exact absurd h (by decide)
      · exact (not_directMerge_edgeCell_edgeCell _ _ _ _ hd).elim

/-- Multivector field and Morse sets of `exampleMarkovMatrix` for $\gamma < 0.15$
(`main.tex:878–880, 894–901`). -/
theorem morseSets_exampleMarkovMatrix_of_lt_15 {γ : ℝ} (hγ : γ < 3 / 20) :
    (markovMultivectorField exampleMarkovMatrix γ).strata =
      {{vertexCell exampleMarkovMatrix 0}, {vertexCell exampleMarkovMatrix 1},
        {vertexCell exampleMarkovMatrix 2},
        {exampleEdge01}, {exampleEdge02}, {exampleEdge12}} ∧
    morseSets exampleMarkovMatrix γ =
      {{vertexCell exampleMarkovMatrix 0}, {vertexCell exampleMarkovMatrix 1},
        {vertexCell exampleMarkovMatrix 2},
        {exampleEdge01}, {exampleEdge02}, {exampleEdge12}} := by
  change (markovMultivectorField exampleMarkovMatrix γ).strata =
      {{exN₀}, {exN₁}, {exN₂}, {exampleEdge01}, {exampleEdge02}, {exampleEdge12}} ∧
    morseSets exampleMarkovMatrix γ =
      {{exN₀}, {exN₁}, {exN₂}, {exampleEdge01}, {exampleEdge02}, {exampleEdge12}}
  have hlt : ∀ i j : Fin 3, i ≠ j → 0 < exampleMarkovMatrix i j → γ < exampleMarkovMatrix i j := by
    intro i j hij _
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      (norm_num [exampleMarkovMatrix]; linarith)
  have hset : (range fun x : MarkovCell exampleMarkovMatrix ↦ ({x} : Set _)) =
      {{exN₀}, {exN₁}, {exN₂}, {exampleEdge01}, {exampleEdge02}, {exampleEdge12}} := by
    ext M; simp only [mem_range, mem_insert_iff, mem_singleton_iff]
    refine ⟨by rintro ⟨x, rfl⟩
               rcases exampleMarkovCell_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto,
            by rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩⟩
  refine ⟨?_, (morseSets_of_lt_pos hlt).trans hset⟩
  rw [← (markovMultivectorField exampleMarkovMatrix γ).range_block_eq_strata,
    funext (markovMultivectorField_block_of_lt_pos hlt)]
  exact hset

/-- Multivector field and Morse sets of `exampleMarkovMatrix` at $0.15 \le \gamma < 0.17$
(`main.tex:882–883, 903–908`). -/
theorem morseSets_exampleMarkovMatrix_15 {γ : ℝ} (h15 : 3 / 20 ≤ γ) (h17 : γ < 17 / 100) :
    (markovMultivectorField exampleMarkovMatrix γ).strata =
      {{vertexCell exampleMarkovMatrix 0}, {vertexCell exampleMarkovMatrix 1},
        {exampleEdge01}, exampleCluster2} ∧
    morseSets exampleMarkovMatrix γ =
      {{vertexCell exampleMarkovMatrix 0}, {vertexCell exampleMarkovMatrix 1},
        {exampleEdge01}, exampleCluster2} := by
  classical
  change (markovMultivectorField exampleMarkovMatrix γ).strata =
      {{exN₀}, {exN₁}, {exampleEdge01}, exampleCluster2} ∧
    morseSets exampleMarkovMatrix γ =
      {{exN₀}, {exN₁}, {exampleEdge01}, exampleCluster2}
  have hblk0 : (markovMultivectorField exampleMarkovMatrix γ).block exN₀ = {exN₀} := by
    refine markovMultivectorField_block_eq_of_closed _ _ rfl (singleton_subset_iff.mpr
      ((markovMultivectorField _ _).mem_block _)) fun x hx y hd ↦ ?_
    rw [mem_singleton_iff] at hx; subst hx
    rcases exampleMarkovCell_cases y with rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact (not_directMerge_vertexCell_vertexCell hd).elim
    · exact (not_directMerge_vertexCell_vertexCell hd).elim
    · rcases (directMerge_vertexCell_edgeCell_iff _ _).mp hd with ⟨_, _, hle⟩ | ⟨h, _⟩
      · norm_num [exampleMarkovMatrix] at hle; linarith
      · exact absurd h (by decide)
    · rcases (directMerge_vertexCell_edgeCell_iff _ _).mp hd with ⟨_, _, hle⟩ | ⟨h, _⟩
      · norm_num [exampleMarkovMatrix] at hle; linarith
      · exact absurd h (by decide)
    · rcases (directMerge_vertexCell_edgeCell_iff _ _).mp hd with ⟨h, _⟩ | ⟨h, _⟩ <;>
        exact absurd h (by decide)
  have hblk1 : (markovMultivectorField exampleMarkovMatrix γ).block exN₁ = {exN₁} := by
    refine markovMultivectorField_block_eq_of_closed _ _ rfl (singleton_subset_iff.mpr
      ((markovMultivectorField _ _).mem_block _)) fun x hx y hd ↦ ?_
    rw [mem_singleton_iff] at hx; subst hx
    rcases exampleMarkovCell_cases y with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (not_directMerge_vertexCell_vertexCell hd).elim
    · rfl
    · exact (not_directMerge_vertexCell_vertexCell hd).elim
    · rcases (directMerge_vertexCell_edgeCell_iff _ _).mp hd with ⟨h, _⟩ | ⟨_, _, hle⟩
      · exact absurd h (by decide)
      · norm_num [exampleMarkovMatrix] at hle; linarith
    · rcases (directMerge_vertexCell_edgeCell_iff _ _).mp hd with ⟨h, _⟩ | ⟨h, _⟩ <;>
        exact absurd h (by decide)
    · rcases (directMerge_vertexCell_edgeCell_iff _ _).mp hd with ⟨_, _, hle⟩ | ⟨h, _⟩
      · norm_num [exampleMarkovMatrix] at hle; linarith
      · exact absurd h (by decide)
  have hblke01 :
      (markovMultivectorField exampleMarkovMatrix γ).block exampleEdge01 = {exampleEdge01} := by
    refine markovMultivectorField_block_eq_of_closed _ _ rfl (singleton_subset_iff.mpr
      ((markovMultivectorField _ _).mem_block _)) fun x hx y hd ↦ ?_
    rw [mem_singleton_iff] at hx; subst hx
    rcases exampleMarkovCell_cases y with rfl | rfl | rfl | rfl | rfl | rfl
    · rcases (directMerge_edgeCell_vertexCell_iff _ _).mp hd with ⟨_, _, hle⟩ | ⟨h, _⟩
      · norm_num [exampleMarkovMatrix] at hle; linarith
      · exact absurd h (by decide)
    · rcases (directMerge_edgeCell_vertexCell_iff _ _).mp hd with ⟨h, _⟩ | ⟨_, _, hle⟩
      · exact absurd h (by decide)
      · norm_num [exampleMarkovMatrix] at hle; linarith
    · rcases (directMerge_edgeCell_vertexCell_iff _ _).mp hd with ⟨h, _⟩ | ⟨h, _⟩ <;>
        exact absurd h (by decide)
    · rfl
    · exact (not_directMerge_edgeCell_edgeCell _ _ _ _ hd).elim
    · exact (not_directMerge_edgeCell_edgeCell _ _ _ _ hd).elim
  let ms : List (Set (MarkovCell exampleMarkovMatrix)) :=
    [{exN₀}, {exN₁}, {exampleEdge01}, exampleCluster2]
  have hdag := eq_of_morse_dag exampleMarkovMatrix γ ms
    (fun x ↦ by
      rcases exampleMarkovCell_cases x with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨{exN₀}, by simp [ms], rfl⟩
      · exact ⟨{exN₁}, by simp [ms], rfl⟩
      · exact ⟨exampleCluster2, by simp [ms], by simp [exampleCluster2]⟩
      · exact ⟨{exampleEdge01}, by simp [ms], rfl⟩
      · exact ⟨exampleCluster2, by simp [ms], by simp [exampleCluster2]⟩
      · exact ⟨exampleCluster2, by simp [ms], by simp [exampleCluster2]⟩)
    (by
      intro M hM; simp only [ms, List.mem_cons, List.not_mem_nil, or_false] at hM
      rcases hM with rfl | rfl | rfl | rfl
      · exact ⟨exN₀, rfl, hblk0⟩
      · exact ⟨exN₁, rfl, hblk1⟩
      · exact ⟨exampleEdge01, rfl, hblke01⟩
      · exact ⟨exN₂, by simp [exampleCluster2], example_block_cluster2 h15 (by linarith)⟩)
    (fun M ↦ if M = {exN₀} ∨ M = {exN₁} then 0 else 1)
    (by
      obtain ⟨h01, h02, h12, h0e01, h0e02, h0e12, h1e01, h1e02, h1e12, _, _, _, _, _, _⟩ :=
        exampleCell_distinct
      intro M₁ hM₁ M₂ hM₂ _ ⟨z, hz₂, hzmo⟩
      simp only [ms, List.mem_cons, List.not_mem_nil, or_false] at hM₁ hM₂
      rcases hM₁ with rfl | rfl | rfl | rfl
      · rw [mouth_singleton_vertexCell] at hzmo; exact hzmo.elim
      · rw [mouth_singleton_vertexCell] at hzmo; exact hzmo.elim
      · have hmo : mouth ({exampleEdge01} : Set _) = {exN₀, exN₁} := by
          simp [exampleEdge01]
        rw [hmo] at hzmo
        have hM₁_ne : ({exampleEdge01} : Set _) ≠ {exN₀} ∧
            ({exampleEdge01} : Set _) ≠ {exN₁} :=
          ⟨fun h ↦ h0e01.symm (mem_singleton_iff.mp (h ▸ rfl)),
           fun h ↦ h1e01.symm (mem_singleton_iff.mp (h ▸ rfl))⟩
        rcases hM₂ with rfl | rfl | rfl | rfl
        · simp [hM₁_ne.1, hM₁_ne.2]
        · simp [hM₁_ne.1, hM₁_ne.2]
        · rw [mem_singleton_iff] at hz₂; subst hz₂; simp [h0e01.symm, h1e01.symm] at hzmo
        · rcases hzmo with rfl | rfl
          · simp [exampleCluster2, h02, h0e02, h0e12] at hz₂
          · simp [exampleCluster2, h12, h1e02, h1e12] at hz₂
      · rw [mouth_exampleCluster2] at hzmo
        have hcl_ne : exampleCluster2 ≠ {exN₀} ∧ exampleCluster2 ≠ {exN₁} :=
          ⟨fun h ↦ h02.symm (mem_singleton_iff.mp (h ▸ by simp [exampleCluster2])),
           fun h ↦ h12.symm (mem_singleton_iff.mp (h ▸ by simp [exampleCluster2]))⟩
        rcases hM₂ with rfl | rfl | rfl | rfl
        · simp [hcl_ne.1, hcl_ne.2]
        · simp [hcl_ne.1, hcl_ne.2]
        · rw [mem_singleton_iff] at hz₂; subst hz₂; simp [h0e01.symm, h1e01.symm] at hzmo
        · rcases hzmo with rfl | rfl
          · simp [exampleCluster2, h02, h0e02, h0e12] at hz₂
          · simp [exampleCluster2, h12, h1e02, h1e12] at hz₂)
  have hset : {M | M ∈ ms} = {{exN₀}, {exN₁}, {exampleEdge01}, exampleCluster2} := by
    ext M; simp [ms]
  exact ⟨hdag.1.trans hset, hdag.2.trans hset⟩

/-- Multivector field and Morse sets of `exampleMarkovMatrix` at $0.17 \le \gamma < 0.23$,
including Example 1 at $\gamma = 0.2$ (`main.tex:593–598, 884–885, 909–913`). -/
theorem morseSets_exampleMarkovMatrix_17 {γ : ℝ} (h17 : 17 / 100 ≤ γ) (h23 : γ < 23 / 100) :
    (markovMultivectorField exampleMarkovMatrix γ).strata =
      {exampleCluster01, exampleCluster2} ∧
    morseSets exampleMarkovMatrix γ = {exampleCluster01, exampleCluster2} := by
  classical
  let ms : List (Set (MarkovCell exampleMarkovMatrix)) := [exampleCluster01, exampleCluster2]
  have hdag := eq_of_morse_dag exampleMarkovMatrix γ ms
    (fun x ↦ by
      rcases exampleMarkovCell_cases x with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨exampleCluster01, by simp [ms], by simp [exampleCluster01]⟩
      · exact ⟨exampleCluster01, by simp [ms], by simp [exampleCluster01]⟩
      · exact ⟨exampleCluster2, by simp [ms], by simp [exampleCluster2]⟩
      · exact ⟨exampleCluster01, by simp [ms], by simp [exampleCluster01]⟩
      · exact ⟨exampleCluster2, by simp [ms], by simp [exampleCluster2]⟩
      · exact ⟨exampleCluster2, by simp [ms], by simp [exampleCluster2]⟩)
    (by
      intro M hM; simp only [ms, List.mem_cons, List.not_mem_nil, or_false] at hM
      rcases hM with rfl | rfl
      · exact ⟨exN₀, by simp [exampleCluster01], example_block_cluster01 h17 h23⟩
      · exact ⟨exN₂, by simp [exampleCluster2], example_block_cluster2 (by linarith) h23⟩)
    (fun M ↦ if M = exampleCluster01 then 0 else 1)
    (by
      obtain ⟨_, h02, _, _, h0e02, h0e12, _, _, _, _, _, _, _, _, _⟩ := exampleCell_distinct
      have hne01_2 : exampleCluster2 ≠ exampleCluster01 := fun h ↦ by
        have hmem : exN₀ ∈ exampleCluster2 := h.symm ▸ by simp [exampleCluster01]
        simp [exampleCluster2, h02, h0e02, h0e12] at hmem
      intro M₁ hM₁ M₂ hM₂ hne ⟨z, _, hzmo⟩
      simp only [ms, List.mem_cons, List.not_mem_nil, or_false] at hM₁ hM₂
      rcases hM₁ with rfl | rfl
      · rw [mouth_exampleCluster01] at hzmo; exact hzmo.elim
      · rcases hM₂ with rfl | rfl
        · simp [hne01_2]
        · exact (hne rfl).elim)
  have hset : {M | M ∈ ms} = {exampleCluster01, exampleCluster2} := by ext M; simp [ms]
  exact ⟨hdag.1.trans hset, hdag.2.trans hset⟩

/-- Example 1 (`main.tex:555–599`): at $\gamma = 0.2 = 1/5$, the final multivector field is
$\mathcal{V}_{0.2} = \{V_1^*, V_3^*\}$. -/
theorem strata_exampleMarkovMatrix_one_fifth :
    (markovMultivectorField exampleMarkovMatrix (1 / 5)).strata =
      {exampleCluster01, exampleCluster2} :=
  (morseSets_exampleMarkovMatrix_17 (by norm_num) (by norm_num)).1

/-- Multivector field and Morse sets of `exampleMarkovMatrix` for $\gamma \ge 0.23$
(`main.tex:887–891, 914–918`). -/
theorem morseSets_exampleMarkovMatrix_23 {γ : ℝ} (h23 : 23 / 100 ≤ γ) :
    (markovMultivectorField exampleMarkovMatrix γ).strata = {univ} ∧
    morseSets exampleMarkovMatrix γ = {univ} := by
  have hblk : (markovMultivectorField exampleMarkovMatrix γ).block exN₀ = univ := by
    refine markovMultivectorField_block_eq_of_closed _ _ (mem_univ _) ?_ (fun _ _ _ _ ↦ mem_univ _)
    have he01 : EqvGen (DirectMerge exampleMarkovMatrix γ) exN₀ exampleEdge01 :=
      EqvGen.rel _ _ (directMerge_vertexCell_edgeCell (by decide) exPos01
        (by norm_num [exampleMarkovMatrix]) (by norm_num [exampleMarkovMatrix]; linarith))
    have h1 : EqvGen (DirectMerge exampleMarkovMatrix γ) exN₀ exN₁ :=
      EqvGen.trans _ _ _ he01 (EqvGen.symm _ _ (EqvGen.rel _ _ (by
        rw [exampleEdge01, ← edgeCell_symm]
        exact directMerge_vertexCell_edgeCell (by decide) _
          (by norm_num [exampleMarkovMatrix]) (by norm_num [exampleMarkovMatrix]; linarith))))
    have he12 : EqvGen (DirectMerge exampleMarkovMatrix γ) exN₀ exampleEdge12 :=
      EqvGen.trans _ _ _ h1 (EqvGen.rel _ _ (directMerge_vertexCell_edgeCell (by decide) exPos12
        (by norm_num [exampleMarkovMatrix]) (by simpa [exampleMarkovMatrix] using h23)))
    have h2 : EqvGen (DirectMerge exampleMarkovMatrix γ) exN₀ exN₂ :=
      EqvGen.trans _ _ _ he12 (EqvGen.symm _ _ (EqvGen.rel _ _ (by
        rw [exampleEdge12, ← edgeCell_symm]
        exact directMerge_vertexCell_edgeCell (by decide) _
          (by norm_num [exampleMarkovMatrix]) (by norm_num [exampleMarkovMatrix]; linarith))))
    have he02 : EqvGen (DirectMerge exampleMarkovMatrix γ) exN₀ exampleEdge02 :=
      EqvGen.trans _ _ _ h2 (EqvGen.rel _ _ (by
        rw [exampleEdge02, ← edgeCell_symm]
        exact directMerge_vertexCell_edgeCell (by decide) _
          (by norm_num [exampleMarkovMatrix]) (by norm_num [exampleMarkovMatrix]; linarith)))
    intro x _
    rw [mem_markovMultivectorField_block_iff]
    rcases exampleMarkovCell_cases x with rfl | rfl | rfl | rfl | rfl | rfl
    · exact EqvGen.refl _
    · exact h1
    · exact h2
    · exact he01
    · exact he02
    · exact he12
  have hdag := eq_of_morse_dag exampleMarkovMatrix γ [univ]
    (fun x ↦ ⟨univ, by simp, mem_univ x⟩)
    (fun M hM ↦ by rw [List.mem_singleton] at hM; subst hM; exact ⟨exN₀, mem_univ _, hblk⟩)
    (fun _ ↦ 0)
    (fun M₁ hM₁ M₂ hM₂ hne _ ↦ by
      rw [List.mem_singleton] at hM₁ hM₂; exact (hne (hM₁.trans hM₂.symm)).elim)
  have hset : {M : Set (MarkovCell exampleMarkovMatrix) | M ∈ ([univ] : List _)} = {univ} := by
    ext M; simp
  exact ⟨hdag.1.trans hset, hdag.2.trans hset⟩

private lemma morseNextBirth_singleton {S : Type*} [Fintype S] [LinearOrder S]
    {P : Matrix S S ℝ} {birth : Set (MarkovCell P) → ℝ} {γ_prev γ : ℝ}
    {M : Set (MarkovCell P)} (hpred : morsePredecessors P γ_prev M = {M}) :
    morseNextBirth P birth γ_prev γ M = birth M := by
  classical
  rw [morseNextBirth_def, hpred]
  have hfilt : (({M} : Finset (Set (MarkovCell P))).filter
      fun N ↦ morseTopologicalIndex P N = morseTopologicalIndex P M) = {M} := by
    ext N; simp +contextual
  simp [hfilt]

private lemma morseClusterDeaths_singleton {S : Type*} [Fintype S] [LinearOrder S]
    {P : Matrix S S ℝ} {birth : Set (MarkovCell P) → ℝ} {γ_prev γ : ℝ}
    {M : Set (MarkovCell P)} (hpred : morsePredecessors P γ_prev M = {M}) :
    morseClusterDeaths P birth γ_prev γ M = 0 := by
  classical
  have hb := morseNextBirth_singleton (birth := birth) (γ := γ) hpred
  rw [morseClusterDeaths_def, hpred, hb]
  have hf1 : (({M} : Finset (Set (MarkovCell P))).filter
      fun N ↦ morseTopologicalIndex P N ≠ morseTopologicalIndex P M) = ∅ := by
    ext N; simp +contextual
  have hf2 : (({M} : Finset (Set (MarkovCell P))).filter
      fun N ↦ morseTopologicalIndex P N = morseTopologicalIndex P M) = {M} := by
    ext N; simp +contextual
  simp [hf1, hf2]

private lemma morseNextBirth_eq_const_of_lists {S : Type*} [Fintype S] [LinearOrder S]
    {P : Matrix S S ℝ} {birth : Set (MarkovCell P) → ℝ} {γ_prev γ c : ℝ}
    {M' : Set (MarkovCell P)} (sameL : List (Set (MarkovCell P)))
    (hne : sameL ≠ []) (hc : ∀ M ∈ sameL, birth M = c)
    (hsame : ∀ M, (M ∈ morseSets P γ_prev ∧ M ⊆ M' ∧
        morseTopologicalIndex P M = morseTopologicalIndex P M') ↔ M ∈ sameL) :
    morseNextBirth P birth γ_prev γ M' = c := by
  classical
  rw [morseNextBirth_eq_of_lists sameL hsame]
  obtain ⟨M₀, hM₀⟩ := List.exists_mem_of_ne_nil sameL hne
  have hneF : sameL.toFinset.Nonempty := ⟨M₀, List.mem_toFinset.mpr hM₀⟩
  split_ifs
  · exact le_antisymm
      (Finset.min'_le _ _ (Finset.mem_image.mpr ⟨M₀, List.mem_toFinset.mpr hM₀, hc M₀ hM₀⟩))
      (Finset.le_min' _ _ _ fun y hy ↦ by
        obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hy
        exact (hc M (List.mem_toFinset.mp hM)).ge)

private lemma morseClusterDeaths_one_two {S : Type*} [Fintype S] [LinearOrder S]
    {P : Matrix S S ℝ} {birth : Set (MarkovCell P) → ℝ} {γ_prev γ c : ℝ}
    {M' D₀ S₀ S₁ : Set (MarkovCell P)} (hS : S₀ ≠ S₁)
    (hdiff : ∀ M, (M ∈ morseSets P γ_prev ∧ M ⊆ M' ∧
        morseTopologicalIndex P M ≠ morseTopologicalIndex P M') ↔ M ∈ ([D₀] : List _))
    (hsame : ∀ M, (M ∈ morseSets P γ_prev ∧ M ⊆ M' ∧
        morseTopologicalIndex P M = morseTopologicalIndex P M') ↔ M ∈ ([S₀, S₁] : List _))
    (hbS₀ : birth S₀ = c) (hbS₁ : birth S₁ = c) :
    morseClusterDeaths P birth γ_prev γ M' =
      {⟨birth D₀, (γ : WithTop ℝ), morseTopologicalIndex P D₀⟩,
        ⟨c, (γ : WithTop ℝ), morseTopologicalIndex P M'⟩} := by
  have hsnd : ([S₀, S₁] : List (Set (MarkovCell P))).Nodup := by
    rw [List.nodup_cons, List.mem_singleton]
    exact ⟨hS, List.nodup_singleton _⟩
  have hnb : morseNextBirth P birth γ_prev γ M' = c :=
    morseNextBirth_eq_const_of_lists [S₀, S₁] (by simp)
      (by intro M hM; rcases List.mem_cons.mp hM with rfl | hM'
          · exact hbS₀
          · rw [List.mem_singleton.mp hM']; exact hbS₁) hsame
  rw [morseClusterDeaths_eq_of_lists [D₀] [S₀, S₁] (List.nodup_singleton _) hsnd hdiff hsame, hnb]
  have hcoe2 : (([S₀, S₁] : List (Set (MarkovCell P))) : Multiset _) = S₀ ::ₘ ({S₁} : Multiset _) :=
    rfl
  rw [Multiset.coe_singleton, Multiset.map_singleton, hcoe2, Multiset.map_cons, hbS₀,
    Multiset.erase_cons_head, Multiset.map_singleton, hbS₁, Multiset.map_singleton,
    Multiset.singleton_add, Multiset.insert_eq_cons]

private lemma add_seven_perm {α : Type*} [AddCommMonoid α] (a b c d e f g : α) :
    (a + b) + ((c + d) + ((e + f) + g)) = e + (d + (a + (c + (f + (b + g))))) := by
  let _ : Std.Associative (α := α) (· + ·) := ⟨add_assoc⟩
  let _ : Std.Commutative (α := α) (· + ·) := ⟨add_comm⟩
  ac_rfl

/-- Full seven-point Morse persistence diagram of `exampleMarkovMatrix` (`main.tex:920–939`). -/
theorem morsePersistenceDiagram_exampleMarkovMatrix :
    morsePersistenceDiagram exampleMarkovMatrix =
      ({⟨0, (23 / 100 : ℝ), (0, 0)⟩,
        ⟨0, (17 / 100 : ℝ), (0, 0)⟩,
        ⟨0, (3 / 20 : ℝ), (0, 0)⟩,
        ⟨0, (17 / 100 : ℝ), (0, 1)⟩,
        ⟨0, (23 / 100 : ℝ), (0, 1)⟩,
        ⟨0, (3 / 20 : ℝ), (0, 1)⟩,
        ⟨23 / 100, ⊤, (1, 1)⟩} : Metric.PersistenceDiagram (ℕ × ℕ)) := by
  classical
  obtain ⟨h01, h02, h12, h0e01, h0e02, h0e12, h1e01, h1e02, h1e12, h2e01, h2e02, h2e12,
    he01_02, he01_12, he02_12⟩ := exampleCell_distinct
  have hm0 : morseSets exampleMarkovMatrix 0 =
      {{exN₀}, {exN₁}, {exN₂}, {exampleEdge01}, {exampleEdge02}, {exampleEdge12}} :=
    (morseSets_exampleMarkovMatrix_of_lt_15 (γ := 0) (by norm_num)).2
  have hm1 : morseSets exampleMarkovMatrix (3 / 20) =
      {{exN₀}, {exN₁}, {exampleEdge01}, exampleCluster2} :=
    (morseSets_exampleMarkovMatrix_15 (γ := 3 / 20) le_rfl (by norm_num)).2
  have hm2 := (morseSets_exampleMarkovMatrix_17 (γ := 17 / 100) le_rfl (by norm_num)).2
  have hm3 := (morseSets_exampleMarkovMatrix_23 (γ := 23 / 100) le_rfl).2
  have hm4 := (morseSets_exampleMarkovMatrix_23 (γ := 33 / 100) (by norm_num)).2
  rw [morsePersistenceDiagram_def, posOffDiagThresholds_exampleMarkovMatrix]
  have hdrop : morsePersistenceDiagramFromList exampleMarkovMatrix 0
      [3 / 20, 17 / 100, 23 / 100, 33 / 100] =
      morsePersistenceDiagramFromList exampleMarkovMatrix 0 [3 / 20, 17 / 100, 23 / 100] :=
    morsePersistenceDiagramFromList_eq_of_morseSets_eq 0 [3 / 20, 17 / 100, 23 / 100] (33 / 100) []
      (by simp [hm3, hm4])
  rw [hdrop, morsePersistenceDiagramFromList_def]
  simp only [morsePersistenceAux_cons, morsePersistenceAux_nil]
  have hi_n0 : morseTopologicalIndex exampleMarkovMatrix {exN₀} = (0, 0) :=
    morseTopologicalIndex_singleton_vertex _ _
  have hi_n1 : morseTopologicalIndex exampleMarkovMatrix {exN₁} = (0, 0) :=
    morseTopologicalIndex_singleton_vertex _ _
  have hi_n2 : morseTopologicalIndex exampleMarkovMatrix {exN₂} = (0, 0) :=
    morseTopologicalIndex_singleton_vertex _ _
  have hi_e01 : morseTopologicalIndex exampleMarkovMatrix {exampleEdge01} = (0, 1) :=
    morseTopologicalIndex_singleton_edge _ _ _
  have hi_e02 : morseTopologicalIndex exampleMarkovMatrix {exampleEdge02} = (0, 1) :=
    morseTopologicalIndex_singleton_edge _ _ _
  have hi_e12 : morseTopologicalIndex exampleMarkovMatrix {exampleEdge12} = (0, 1) :=
    morseTopologicalIndex_singleton_edge _ _ _
  let b0 : Set (MarkovCell exampleMarkovMatrix) → ℝ := fun _ ↦ 0
  let b1 := morseNextBirth exampleMarkovMatrix b0 0 (3 / 20)
  let b2 := morseNextBirth exampleMarkovMatrix b1 (3 / 20) (17 / 100)
  let b3 := morseNextBirth exampleMarkovMatrix b2 (17 / 100) (23 / 100)
  -- Step 1: 0 → 3/20
  have hpred0_n0 : morsePredecessors exampleMarkovMatrix 0 {exN₀} = {{exN₀}} := by
    ext M; rw [mem_morsePredecessors_iff, hm0]
    simp only [mem_insert_iff, mem_singleton_iff, Finset.mem_singleton]
    refine ⟨?_, by rintro rfl; exact ⟨Or.inl rfl, Subset.rfl⟩⟩
    rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hsub⟩
    · rfl
    · exact absurd (mem_singleton_iff.mp (hsub rfl)) h01.symm
    · exact absurd (mem_singleton_iff.mp (hsub rfl)) h02.symm
    · exact absurd (mem_singleton_iff.mp (hsub rfl)) h0e01.symm
    · exact absurd (mem_singleton_iff.mp (hsub rfl)) h0e02.symm
    · exact absurd (mem_singleton_iff.mp (hsub rfl)) h0e12.symm
  have hpred0_n1 : morsePredecessors exampleMarkovMatrix 0 {exN₁} = {{exN₁}} := by
    ext M; rw [mem_morsePredecessors_iff, hm0]
    simp only [mem_insert_iff, mem_singleton_iff, Finset.mem_singleton]
    refine ⟨?_, by rintro rfl; exact ⟨Or.inr (Or.inl rfl), Subset.rfl⟩⟩
    rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hsub⟩
    · exact absurd (mem_singleton_iff.mp (hsub rfl)) h01
    · rfl
    · exact absurd (mem_singleton_iff.mp (hsub rfl)) h12.symm
    · exact absurd (mem_singleton_iff.mp (hsub rfl)) h1e01.symm
    · exact absurd (mem_singleton_iff.mp (hsub rfl)) h1e02.symm
    · exact absurd (mem_singleton_iff.mp (hsub rfl)) h1e12.symm
  have hpred0_e01 :
      morsePredecessors exampleMarkovMatrix 0 {exampleEdge01} = {{exampleEdge01}} := by
    ext M; rw [mem_morsePredecessors_iff, hm0]
    simp only [mem_insert_iff, mem_singleton_iff, Finset.mem_singleton]
    refine ⟨?_, by rintro rfl; exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), Subset.rfl⟩⟩
    rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hsub⟩
    · exact absurd (mem_singleton_iff.mp (hsub rfl)) h0e01
    · exact absurd (mem_singleton_iff.mp (hsub rfl)) h1e01
    · exact absurd (mem_singleton_iff.mp (hsub rfl)) h2e01
    · rfl
    · exact absurd (mem_singleton_iff.mp (hsub rfl)) he01_02.symm
    · exact absurd (mem_singleton_iff.mp (hsub rfl)) he01_12.symm
  have hb1_n0 : b1 {exN₀} = 0 := morseNextBirth_singleton hpred0_n0
  have hb1_n1 : b1 {exN₁} = 0 := morseNextBirth_singleton hpred0_n1
  have hb1_e01 : b1 {exampleEdge01} = 0 := morseNextBirth_singleton hpred0_e01
  have hcd1_n0 : morseClusterDeaths exampleMarkovMatrix b0 0 (3 / 20) {exN₀} = 0 :=
    morseClusterDeaths_singleton hpred0_n0
  have hcd1_n1 : morseClusterDeaths exampleMarkovMatrix b0 0 (3 / 20) {exN₁} = 0 :=
    morseClusterDeaths_singleton hpred0_n1
  have hcd1_e01 : morseClusterDeaths exampleMarkovMatrix b0 0 (3 / 20) {exampleEdge01} = 0 :=
    morseClusterDeaths_singleton hpred0_e01
  have hsame1_c2 : ∀ M, (M ∈ morseSets exampleMarkovMatrix 0 ∧ M ⊆ exampleCluster2 ∧
      morseTopologicalIndex exampleMarkovMatrix M =
        morseTopologicalIndex exampleMarkovMatrix exampleCluster2) ↔
      M ∈ ([{exampleEdge02}, {exampleEdge12}] : List _) := by
    intro M; rw [hm0, morseTopologicalIndex_exampleCluster2]
    simp only [List.mem_cons, List.not_mem_nil, or_false, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hsub, hidx⟩
      · rw [hi_n0] at hidx; cases hidx
      · rw [hi_n1] at hidx; cases hidx
      · rw [hi_n2] at hidx; cases hidx
      · exfalso; have := hsub rfl; simp [exampleCluster2, h2e01.symm, he01_02, he01_12] at this
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
          by simp [exampleCluster2], hi_e02⟩
      · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))),
          by simp [exampleCluster2], hi_e12⟩
  have hdiff1_c2 : ∀ M, (M ∈ morseSets exampleMarkovMatrix 0 ∧ M ⊆ exampleCluster2 ∧
      morseTopologicalIndex exampleMarkovMatrix M ≠
        morseTopologicalIndex exampleMarkovMatrix exampleCluster2) ↔
      M ∈ ([{exN₂}] : List _) := by
    intro M; rw [hm0, morseTopologicalIndex_exampleCluster2]
    simp only [List.mem_singleton, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, hsub, hidx⟩
      · exfalso; have := hsub rfl; simp [exampleCluster2, h02, h0e02, h0e12] at this
      · exfalso; have := hsub rfl; simp [exampleCluster2, h12, h1e02, h1e12] at this
      · rfl
      · exfalso; have := hsub rfl; simp [exampleCluster2, h2e01.symm, he01_02, he01_12] at this
      · exact (hidx hi_e02).elim
      · exact (hidx hi_e12).elim
    · rintro rfl
      exact ⟨Or.inr (Or.inr (Or.inl rfl)), by simp [exampleCluster2], by rw [hi_n2]; decide⟩
  have hb1_c2 : b1 exampleCluster2 = 0 :=
    morseNextBirth_eq_const_of_lists [{exampleEdge02}, {exampleEdge12}] (by simp)
      (fun _ _ ↦ rfl) hsame1_c2
  have hcd1_c2 : morseClusterDeaths exampleMarkovMatrix b0 0 (3 / 20) exampleCluster2 =
      {⟨0, (3 / 20 : ℝ), (0, 0)⟩, ⟨0, (3 / 20 : ℝ), (0, 1)⟩} := by
    have hS : ({exampleEdge02} : Set _) ≠ {exampleEdge12} :=
      fun h ↦ he02_12 (mem_singleton_iff.mp (h ▸ rfl))
    simpa [b0, hi_n2, morseTopologicalIndex_exampleCluster2] using
      morseClusterDeaths_one_two (birth := b0) (γ_prev := 0) (γ := 3 / 20) (c := 0)
        hS hdiff1_c2 hsame1_c2 rfl rfl
  have hms1 : (morseSetsFinset exampleMarkovMatrix (3 / 20)).val =
      ([{exN₀}, {exN₁}, {exampleEdge01}, exampleCluster2] : Multiset _) := by
    refine morseSetsFinset_eq_of_nodup ?_ fun M ↦ by rw [hm1]; simp
    refine nodup_of_pairwise_disjoint_nonempty ?_ ?_
    · rw [List.pairwise_cons, List.pairwise_cons, List.pairwise_cons]
      refine ⟨?_, ?_, ?_, List.pairwise_singleton _ _⟩
      · intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl
        · exact disjoint_singleton_left.mpr fun hm ↦ h01 (mem_singleton_iff.mp hm)
        · exact disjoint_singleton_left.mpr fun hm ↦ h0e01 (mem_singleton_iff.mp hm)
        · exact disjoint_singleton_left.mpr fun hm ↦ by
            simp [exampleCluster2, h02, h0e02, h0e12] at hm
      · intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · exact disjoint_singleton_left.mpr fun hm ↦ h1e01 (mem_singleton_iff.mp hm)
        · exact disjoint_singleton_left.mpr fun hm ↦ by
            simp [exampleCluster2, h12, h1e02, h1e12] at hm
      · intro s hs; rw [List.mem_singleton] at hs; subst hs
        exact disjoint_singleton_left.mpr fun hm ↦ by
          simp [exampleCluster2, h2e01.symm, he01_02, he01_12] at hm
    · intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · exact ⟨exN₀, rfl⟩
      · exact ⟨exN₁, rfl⟩
      · exact ⟨exampleEdge01, rfl⟩
      · exact ⟨exN₂, by simp [exampleCluster2]⟩
  have hsd1 : morseStepDeaths exampleMarkovMatrix b0 0 (3 / 20) =
      {⟨0, (3 / 20 : ℝ), (0, 0)⟩, ⟨0, (3 / 20 : ℝ), (0, 1)⟩} := by
    have hcoe4 : (([{exN₀}, {exN₁}, {exampleEdge01}, exampleCluster2] : List _) : Multiset _) =
        {exN₀} ::ₘ {exN₁} ::ₘ {exampleEdge01} ::ₘ ({exampleCluster2} : Multiset _) := rfl
    rw [morseStepDeaths_def, hms1, hcoe4, Multiset.cons_bind, Multiset.cons_bind,
      Multiset.cons_bind, Multiset.singleton_bind, hcd1_n0, hcd1_n1, hcd1_e01, hcd1_c2,
      zero_add, zero_add, zero_add]
  -- Step 2: 3/20 → 17/100
  have hpred1_c2 : morsePredecessors exampleMarkovMatrix (3 / 20) exampleCluster2 =
      {exampleCluster2} := by
    ext M; rw [mem_morsePredecessors_iff, hm1]
    simp only [mem_insert_iff, mem_singleton_iff, Finset.mem_singleton]
    refine ⟨?_, by rintro rfl; exact ⟨Or.inr (Or.inr (Or.inr rfl)), Subset.rfl⟩⟩
    rintro ⟨rfl | rfl | rfl | rfl, hsub⟩
    · exfalso; have := hsub rfl; simp [exampleCluster2, h02, h0e02, h0e12] at this
    · exfalso; have := hsub rfl; simp [exampleCluster2, h12, h1e02, h1e12] at this
    · exfalso; have := hsub rfl; simp [exampleCluster2, h2e01.symm, he01_02, he01_12] at this
    · rfl
  have hb2_c2 : b2 exampleCluster2 = 0 := (morseNextBirth_singleton hpred1_c2).trans hb1_c2
  have hcd2_c2 : morseClusterDeaths exampleMarkovMatrix b1 (3 / 20) (17 / 100)
      exampleCluster2 = 0 := morseClusterDeaths_singleton hpred1_c2
  have hsame2_c01 : ∀ M, (M ∈ morseSets exampleMarkovMatrix (3 / 20) ∧ M ⊆ exampleCluster01 ∧
      morseTopologicalIndex exampleMarkovMatrix M =
        morseTopologicalIndex exampleMarkovMatrix exampleCluster01) ↔
      M ∈ ([{exN₀}, {exN₁}] : List _) := by
    intro M; rw [hm1, morseTopologicalIndex_exampleCluster01]
    simp only [List.mem_cons, List.not_mem_nil, or_false, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hsub, hidx⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · rw [hi_e01] at hidx; cases hidx
      · rw [morseTopologicalIndex_exampleCluster2] at hidx; cases hidx
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, by simp [exampleCluster01], hi_n0⟩
      · exact ⟨Or.inr (Or.inl rfl), by simp [exampleCluster01], hi_n1⟩
  have hdiff2_c01 : ∀ M, (M ∈ morseSets exampleMarkovMatrix (3 / 20) ∧ M ⊆ exampleCluster01 ∧
      morseTopologicalIndex exampleMarkovMatrix M ≠
        morseTopologicalIndex exampleMarkovMatrix exampleCluster01) ↔
      M ∈ ([{exampleEdge01}] : List _) := by
    intro M; rw [hm1, morseTopologicalIndex_exampleCluster01]
    simp only [List.mem_singleton, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hsub, hidx⟩
      · exact (hidx hi_n0).elim
      · exact (hidx hi_n1).elim
      · rfl
      · exfalso; have := hsub (by simp [exampleCluster2] : exN₂ ∈ exampleCluster2)
        simp [exampleCluster01, h02.symm, h12.symm, h2e01] at this
    · rintro rfl
      exact ⟨Or.inr (Or.inr (Or.inl rfl)), by simp [exampleCluster01], by rw [hi_e01]; decide⟩
  have hb2_c01 : b2 exampleCluster01 = 0 :=
    morseNextBirth_eq_const_of_lists [{exN₀}, {exN₁}] (by simp)
      (by intro M hM; rcases List.mem_cons.mp hM with rfl | hM'
          · exact hb1_n0
          · rw [List.mem_singleton.mp hM']; exact hb1_n1)
      hsame2_c01
  have hcd2_c01 : morseClusterDeaths exampleMarkovMatrix b1 (3 / 20) (17 / 100)
      exampleCluster01 = {⟨0, (17 / 100 : ℝ), (0, 1)⟩, ⟨0, (17 / 100 : ℝ), (0, 0)⟩} := by
    have hS : ({exN₀} : Set _) ≠ {exN₁} := fun h ↦ h01 (mem_singleton_iff.mp (h ▸ rfl))
    simpa [hb1_e01, hi_e01, morseTopologicalIndex_exampleCluster01] using
      morseClusterDeaths_one_two (birth := b1) (γ_prev := 3 / 20) (γ := 17 / 100) (c := 0)
        hS hdiff2_c01 hsame2_c01 hb1_n0 hb1_n1
  have hms2 : (morseSetsFinset exampleMarkovMatrix (17 / 100)).val =
      ([exampleCluster01, exampleCluster2] : Multiset _) := by
    refine morseSetsFinset_eq_of_nodup ?_ fun M ↦ by rw [hm2]; simp
    rw [List.nodup_cons, List.mem_singleton]
    refine ⟨fun h ↦ ?_, List.nodup_singleton _⟩
    have hm : exN₂ ∈ exampleCluster01 := h ▸ by simp [exampleCluster2]
    simp [exampleCluster01, h02.symm, h12.symm, h2e01] at hm
  have hsd2 : morseStepDeaths exampleMarkovMatrix b1 (3 / 20) (17 / 100) =
      {⟨0, (17 / 100 : ℝ), (0, 1)⟩, ⟨0, (17 / 100 : ℝ), (0, 0)⟩} := by
    have hcoe2 : (([exampleCluster01, exampleCluster2] : List _) : Multiset _) =
        exampleCluster01 ::ₘ ({exampleCluster2} : Multiset _) := rfl
    rw [morseStepDeaths_def, hms2, hcoe2, Multiset.cons_bind, Multiset.singleton_bind,
      hcd2_c01, hcd2_c2, add_zero]
  -- Step 3: 17/100 → 23/100
  have hsame3 : ∀ M, (M ∈ morseSets exampleMarkovMatrix (17 / 100) ∧ M ⊆ univ ∧
      morseTopologicalIndex exampleMarkovMatrix M =
        morseTopologicalIndex exampleMarkovMatrix univ) ↔ M ∈ ([] : List _) := by
    intro M; rw [hm2, morseTopologicalIndex_exampleUniv]
    simp only [List.not_mem_nil, iff_false, mem_insert_iff, mem_singleton_iff, not_and]
    rintro (rfl | rfl) _
    · rw [morseTopologicalIndex_exampleCluster01]; decide
    · rw [morseTopologicalIndex_exampleCluster2]; decide
  have hdiff3 : ∀ M, (M ∈ morseSets exampleMarkovMatrix (17 / 100) ∧ M ⊆ univ ∧
      morseTopologicalIndex exampleMarkovMatrix M ≠
        morseTopologicalIndex exampleMarkovMatrix univ) ↔
      M ∈ ([exampleCluster01, exampleCluster2] : List _) := by
    intro M; rw [hm2, morseTopologicalIndex_exampleUniv]
    simp only [List.mem_cons, List.not_mem_nil, or_false, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨h, _, _⟩; exact h
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, subset_univ _, by rw [morseTopologicalIndex_exampleCluster01]; decide⟩
      · exact ⟨Or.inr rfl, subset_univ _, by rw [morseTopologicalIndex_exampleCluster2]; decide⟩
  have hb3_univ : b3 univ = 23 / 100 := by
    dsimp only [b3]; rw [morseNextBirth_eq_of_lists _ hsame3]; simp
  have hnd_01_2 : ([exampleCluster01, exampleCluster2] : List (Set _)).Nodup := by
    rw [List.nodup_cons, List.mem_singleton]
    refine ⟨fun h ↦ ?_, List.nodup_singleton _⟩
    have hm : exN₂ ∈ exampleCluster01 := h ▸ by simp [exampleCluster2]
    simp [exampleCluster01, h02.symm, h12.symm, h2e01] at hm
  have hcd3_univ : morseClusterDeaths exampleMarkovMatrix b2 (17 / 100) (23 / 100) univ =
      {⟨0, (23 / 100 : ℝ), (0, 0)⟩, ⟨0, (23 / 100 : ℝ), (0, 1)⟩} := by
    rw [morseClusterDeaths_eq_of_lists [exampleCluster01, exampleCluster2] []
      hnd_01_2 List.nodup_nil hdiff3 hsame3]
    have hcoe2 : (([exampleCluster01, exampleCluster2] : List (Set _)) : Multiset _) =
        exampleCluster01 ::ₘ ({exampleCluster2} : Multiset _) := rfl
    rw [hcoe2, Multiset.map_cons, Multiset.map_singleton, Multiset.coe_nil, Multiset.map_zero,
      Multiset.erase_zero, Multiset.map_zero, add_zero, hb2_c01, hb2_c2,
      morseTopologicalIndex_exampleCluster01, morseTopologicalIndex_exampleCluster2,
      Multiset.insert_eq_cons]
  have hms3 : (morseSetsFinset exampleMarkovMatrix (23 / 100)).val = ({univ} : Multiset _) :=
    morseSetsFinset_eq_of_nodup (List.nodup_singleton _) fun M ↦ by rw [hm3]; simp
  have hsd3 : morseStepDeaths exampleMarkovMatrix b2 (17 / 100) (23 / 100) =
      {⟨0, (23 / 100 : ℝ), (0, 0)⟩, ⟨0, (23 / 100 : ℝ), (0, 1)⟩} := by
    rw [morseStepDeaths_def, hms3]
    simp [hcd3_univ]
  have himm3 : morseImmortalPoints exampleMarkovMatrix b3 (23 / 100) =
      {⟨23 / 100, ⊤, (1, 1)⟩} := by
    rw [morseImmortalPoints_def, hms3]
    simp [hb3_univ, morseTopologicalIndex_exampleUniv]
  change morseStepDeaths exampleMarkovMatrix b0 0 (3 / 20) +
      (morseStepDeaths exampleMarkovMatrix b1 (3 / 20) (17 / 100) +
        (morseStepDeaths exampleMarkovMatrix b2 (17 / 100) (23 / 100) +
          morseImmortalPoints exampleMarkovMatrix b3 (23 / 100))) = _
  rw [hsd1, hsd2, hsd3, himm3]
  simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
  exact add_seven_perm _ _ _ _ _ _ _

end ExampleComputation

end Papers.arxiv_2503_22308
