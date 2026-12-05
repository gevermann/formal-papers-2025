module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marwa Ennaceur, Amel Jadlaoui, "Hodge
   Laplacians on Weighted Simplicial Complexes: Forms, Closures, and Bounded Realizations",
   arXiv:2510.15546, https://arxiv.org/abs/2510.15546. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marwa Ennaceur and Amel Jadlaoui, "Hodge Laplacians on Weighted Simplicial Complexes: Forms,
Closures, and Bounded Realizations", arXiv:2510.15546, https://arxiv.org/abs/2510.15546.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2510_15546/README.md.
-/

public import Papers.arxiv_2510_15546.HodgeIdentities
public import Papers.arxiv_2510_15546.Coloring

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases

/-!
# Strip Complex Construction and Cochain Approximations (`rem:4-7-forms`)

Constructs the locally finite `2`-dimensional weighted flag complex `stripComplex` on `ℕ` (with
graph `stripGraph`), explicit clique parametrizations, dual harmonic cocycles `stripG0`/`stripG2`,
and the `ℓ²` cochain `stripU` used in `OperatorSumCounterexample.lean` to disprove the unqualified
operator-sum inclusion of `rem:4-7-forms`.

## Source correspondence

* `rem:4-7-forms` (`arXiv:2510.15546`, `0712_v26.tex`): `stripGraph`, `stripComplex`,
  `stripG0`, `stripG2`, `stripU`, `stripW`, `stripCodiffU`.

## Formalization Notes

None (supporting construction for `OperatorSumCounterexample.lean`).
-/

public section

noncomputable section

open Filter Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal

namespace Papers.arxiv_2510_15546

section StripConstruction

lemma strip_perm_fin2_cases (π : Equiv.Perm (Fin 2)) : π = 1 ∨ π = Equiv.swap 0 1 := by
  have hp0 : (π 0).1 = 0 ∨ (π 0).1 = 1 := by omega
  have hp1 : (π 1).1 = 0 ∨ (π 1).1 = 1 := by omega
  have hne : (π 0).1 ≠ (π 1).1 := fun h ↦ π.injective.ne (by decide : (0 : Fin 2) ≠ 1) (Fin.ext h)
  rcases hp0 with h0 | h0 <;> rcases hp1 with h1 | h1
  · exact absurd (h0.trans h1.symm) hne
  · left; ext i; fin_cases i <;> [exact h0; exact h1]
  · right; ext i; fin_cases i <;> [exact h0; exact h1]
  · exact absurd (h0.trans h1.symm) hne

lemma strip_perm_fin2_eq_of_apply0 {π σ : Equiv.Perm (Fin 2)} (h : π 0 = σ 0) : π = σ := by
  rcases strip_perm_fin2_cases π with rfl | rfl <;>
    rcases strip_perm_fin2_cases σ with rfl | rfl <;> first | rfl | exact absurd h (by decide)

/-- Vertex weight `m₀(j) = 8⁻ʲ` on `stripGraph`. -/
@[expose] def stripM₀ (i : ℕ) : ℝ := (8 : ℝ)⁻¹ ^ i

/-- Edge weight `m₁(i, j)` on `stripGraph` for `|i - j| ∈ {1, 2}`. -/
@[expose] def stripM₁ (i j : ℕ) : ℝ :=
  if i + 1 = j ∨ j + 1 = i then if min i j = 0 then (8 : ℝ) / 7 else (4 : ℝ) ^ min i j
  else if i + 2 = j ∨ j + 2 = i then ((8 : ℝ) / 7) * (4 : ℝ) ^ min i j else 0

lemma stripM₁_symm (i j : ℕ) : stripM₁ i j = stripM₁ j i := by
  dsimp only [stripM₁]
  by_cases h1 : i + 1 = j ∨ j + 1 = i
  · simp only [h1, h1.symm, ↓reduceIte, min_comm i j]
  · have h1' : ¬ (j + 1 = i ∨ i + 1 = j) := fun h ↦ h1 h.symm
    by_cases h2 : i + 2 = j ∨ j + 2 = i
    · simp only [h1, h1', h2, h2.symm, ↓reduceIte, min_comm i j]
    · have h2' : ¬ (j + 2 = i ∨ i + 2 = j) := fun h ↦ h2 h.symm
      simp only [h1, h1', h2, h2', ↓reduceIte]

/-- Locally finite weighted graph on `ℕ` with edges `i ~ j` iff `|i - j| ∈ {1, 2}`. -/
@[expose] def stripGraph : WeightedGraph ℕ where
  m₀ := stripM₀
  m₁ := stripM₁
  m₀_pos _ := pow_pos (by norm_num) _
  m₁_nonneg _ _ := by dsimp only [stripM₁]; split_ifs <;> positivity
  m₁_symm := stripM₁_symm
  m₁_diag _ := by dsimp only [stripM₁]; split_ifs <;> first | omega | rfl

lemma stripGraph_adj_iff (i j : ℕ) :
    stripGraph.toSimpleGraph.Adj i j ↔ (i + 1 = j ∨ j + 1 = i) ∨ (i + 2 = j ∨ j + 2 = i) := by
  rw [WeightedGraph.toSimpleGraph_adj]
  change 0 < stripM₁ i j ↔ _; dsimp only [stripM₁]
  split_ifs with h1 _ h2
  · exact ⟨fun _ ↦ Or.inl h1, fun _ ↦ by positivity⟩
  · exact ⟨fun _ ↦ Or.inl h1, fun _ ↦ by positivity⟩
  · exact ⟨fun _ ↦ Or.inr h2, fun _ ↦ by positivity⟩
  · exact ⟨fun h ↦ (lt_irrefl 0 h).elim, fun h ↦ by rcases h with h | h <;> contradiction⟩

theorem isLocallyFinite_stripGraph : stripGraph.IsLocallyFinite := fun i ↦ by
  refine (Finset.range (i + 3)).finite_toSet.subset fun j hj ↦ ?_
  rw [SimpleGraph.mem_neighborSet, stripGraph_adj_iff] at hj
  rw [Finset.mem_coe, Finset.mem_range]; omega

/-- Minimum entry of a `3`-tuple in `ℕ`. -/
@[expose] def stripMin3 (x : Fin 3 → ℕ) : ℕ := min (x 0) (min (x 1) (x 2))

lemma stripMin3_le_zero (x : Fin 3 → ℕ) : stripMin3 x ≤ x 0 := min_le_left _ _

private lemma stripMin3_perm (x : Fin 3 → ℕ) (π : Equiv.Perm (Fin 3)) :
    stripMin3 (x ∘ π) = stripMin3 x := by
  have hle : ∀ y z : Fin 3 → ℕ, (∀ i : Fin 3, ∃ j : Fin 3, y i = z j) →
      stripMin3 z ≤ stripMin3 y := fun y z hyz ↦ by
    obtain ⟨j0, hj0⟩ := hyz 0; obtain ⟨j1, hj1⟩ := hyz 1; obtain ⟨j2, hj2⟩ := hyz 2
    have hmem : ∀ j : Fin 3, stripMin3 z ≤ z j := fun j ↦ by
      fin_cases j <;> dsimp only [stripMin3] <;>
        [exact min_le_left _ _; exact min_le_of_right_le (min_le_left _ _);
          exact min_le_of_right_le (min_le_right _ _)]
    simp only [stripMin3, le_min_iff]
    exact ⟨hj0 ▸ hmem j0, hj1 ▸ hmem j1, hj2 ▸ hmem j2⟩
  exact le_antisymm
    (hle x (x ∘ π) fun i ↦ ⟨π.symm i, by simp⟩) (hle (x ∘ π) x fun i ↦ ⟨π i, rfl⟩)

/-- Boolean predicate checking whether a `3`-tuple forms a triangle in `stripGraph`. -/
@[expose] def stripIsTri (x : Fin 3 → ℕ) : Bool :=
  decide (∀ i j : Fin 3, i ≠ j →
    (x i + 1 = x j ∨ x j + 1 = x i) ∨ (x i + 2 = x j ∨ x j + 2 = x i))

private lemma stripIsTri_eq_true_iff (x : Fin 3 → ℕ) :
    stripIsTri x = true ↔ ∀ i j : Fin 3, i ≠ j → stripGraph.toSimpleGraph.Adj (x i) (x j) := by
  simp only [stripIsTri, decide_eq_true_eq, stripGraph_adj_iff]

/-- Locally finite `2`-dimensional weighted flag complex `stripComplex` on `ℕ`. -/
@[expose] def stripComplex : WeightedFlagComplex ℕ 2 where
  graph := stripGraph
  hn := by norm_num
  weight k x := match k with
    | 0 => stripGraph.m₀ (x 0)
    | 1 => stripGraph.m₁ (x 0) (x 1)
    | 2 => if stripIsTri x then (128 : ℝ) ^ stripMin3 x else 0
    | _ + 3 => 0
  weight_zero _ := rfl
  weight_one _ := rfl
  weight_nonneg k x := by
    rcases k with _ | _ | _ | k
    · exact stripGraph.m₀_nonneg _
    · exact stripGraph.m₁_nonneg _ _
    · dsimp only; split_ifs <;> positivity
    · exact le_rfl
  weight_symm k x π := by
    rcases k with _ | _ | _ | k
    · simp [Fin.eq_zero (π 0)]
    · rcases strip_perm_fin2_cases π with rfl | rfl
      · rfl
      · exact stripGraph.m₁_symm _ _
    · dsimp only
      have hiff : stripIsTri (x ∘ π) = stripIsTri x := by
        rw [Bool.eq_iff_iff, stripIsTri_eq_true_iff, stripIsTri_eq_true_iff]
        exact ⟨fun h i j hij ↦ by simpa using h (π.symm i) (π.symm j) (π.symm.injective.ne hij),
          fun h i j hij ↦ h (π i) (π j) (π.injective.ne hij)⟩
      rw [hiff, stripMin3_perm]
    · rfl
  weight_pos_iff {k} hk x := by
    rcases k with _ | _ | _ | k
    · simp only [stripGraph.m₀_pos, true_iff]
      intro i j hij; exact (hij (Fin.ext (by omega))).elim
    · change 0 < stripGraph.m₁ (x 0) (x 1) ↔ _
      rw [← WeightedGraph.toSimpleGraph_adj]
      refine ⟨fun h i j hij ↦ ?_, fun h ↦ h 0 1 (by decide)⟩
      fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | exact h | exact h.symm
    · dsimp only; rw [← stripIsTri_eq_true_iff]
      split_ifs with h
      · exact ⟨fun _ ↦ h, fun _ ↦ by positivity⟩
      · exact ⟨fun h0 ↦ (lt_irrefl (0 : ℝ) h0).elim, fun h' ↦ (h h').elim⟩
    · omega

theorem isLocallyFinite_stripComplex : stripComplex.graph.IsLocallyFinite :=
  isLocallyFinite_stripGraph

/-- Ordered `0`-clique `[j]` of `stripComplex`. -/
@[expose] def stripV (j : ℕ) : OrderedClique stripComplex.graph.toSimpleGraph 0 :=
  ⟨![j], fun a b hab ↦ (hab (Fin.ext (by omega))).elim⟩

/-- Ordered step-`1` edge `[j, j + 1]` of `stripComplex`. -/
@[expose] def stripE1 (j : ℕ) : OrderedClique stripComplex.graph.toSimpleGraph 1 :=
  ⟨![j, j + 1], fun a b hab ↦ by
    change stripGraph.toSimpleGraph.Adj _ _; rw [stripGraph_adj_iff]
    fin_cases a <;> fin_cases b <;> first | exact (hab rfl).elim | (dsimp; omega)⟩

/-- Ordered step-`2` edge `[j, j + 2]` of `stripComplex`. -/
@[expose] def stripE2 (j : ℕ) : OrderedClique stripComplex.graph.toSimpleGraph 1 :=
  ⟨![j, j + 2], fun a b hab ↦ by
    change stripGraph.toSimpleGraph.Adj _ _; rw [stripGraph_adj_iff]
    fin_cases a <;> fin_cases b <;> first | exact (hab rfl).elim | (dsimp; omega)⟩

/-- Ordered triangle `[j, j + 1, j + 2]` of `stripComplex`. -/
@[expose] def stripT (j : ℕ) : OrderedClique stripComplex.graph.toSimpleGraph 2 :=
  ⟨![j, j + 1, j + 2], fun a b hab ↦ by
    change stripGraph.toSimpleGraph.Adj _ _; rw [stripGraph_adj_iff]
    fin_cases a <;> fin_cases b <;> first | exact (hab rfl).elim | (dsimp; omega)⟩

@[simp] lemma stripV_apply (j : ℕ) (i : Fin 1) : (stripV j).1 i = j := by fin_cases i; rfl
@[simp] lemma stripE1_apply0 (j : ℕ) : (stripE1 j).1 0 = j := rfl
@[simp] lemma stripE1_apply1 (j : ℕ) : (stripE1 j).1 1 = j + 1 := rfl
@[simp] lemma stripE2_apply0 (j : ℕ) : (stripE2 j).1 0 = j := rfl
@[simp] lemma stripE2_apply1 (j : ℕ) : (stripE2 j).1 1 = j + 2 := rfl

@[simp] lemma stripV_insertAt_zero (j z : ℕ)
    (hz : z ∈ commonNeighbors stripComplex.graph.toSimpleGraph (stripV j)) :
    ((stripV j).insertAt 0 z hz).1 0 = z := rfl

@[simp] lemma stripV_insertAt_one (j z : ℕ)
    (hz : z ∈ commonNeighbors stripComplex.graph.toSimpleGraph (stripV j)) :
    ((stripV j).insertAt 0 z hz).1 1 = j := rfl

@[simp] lemma stripWeight_zero (x : OrderedClique stripComplex.graph.toSimpleGraph 0) :
    stripComplex.weightOnClique x = (8 : ℝ)⁻¹ ^ (x.1 0) := rfl

@[simp] lemma stripWeight_E1_zero :
    stripComplex.weightOnClique (stripE1 0) = (8 : ℝ) / 7 := by
  change stripM₁ 0 1 = _; simp [stripM₁]

@[simp] lemma stripWeight_E1_succ (j : ℕ) :
    stripComplex.weightOnClique (stripE1 (j + 1)) = (4 : ℝ) ^ (j + 1) := by
  change stripM₁ (j + 1) (j + 2) = _; simp [stripM₁]

@[simp] lemma stripWeight_E2 (j : ℕ) :
    stripComplex.weightOnClique (stripE2 j) = ((8 : ℝ) / 7) * (4 : ℝ) ^ j := by
  change stripM₁ j (j + 2) = _; dsimp only [stripM₁]
  split_ifs <;> first | omega | exact congrArg _ (congrArg _ (by omega))

@[simp] lemma stripMin3_stripT (j : ℕ) : stripMin3 (stripT j).1 = j := by
  change min j (min (j + 1) (j + 2)) = j; omega

@[simp] lemma stripWeight_T (j : ℕ) :
    stripComplex.weightOnClique (stripT j) = (128 : ℝ) ^ j := by
  change (if stripIsTri (stripT j).1 then (128 : ℝ) ^ stripMin3 (stripT j).1 else 0) = _
  simp only [(stripIsTri_eq_true_iff _).mpr (stripT j).2, ↓reduceIte, stripMin3_stripT]

lemma strip_clique1_min_cases (x : OrderedClique stripComplex.graph.toSimpleGraph 1) :
    (x.1 0 < x.1 1 ∧ (x = stripE1 (x.1 0) ∨ x = stripE2 (x.1 0))) ∨
      (x.1 1 < x.1 0 ∧
        (x = (stripE1 (x.1 1)).permute (Equiv.swap 0 1) ∨
          x = (stripE2 (x.1 1)).permute (Equiv.swap 0 1))) := by
  have hadj := (stripGraph_adj_iff (x.1 0) (x.1 1)).mp (x.adj (by decide))
  rcases lt_trichotomy (x.1 0) (x.1 1) with hlt | heq | hgt
  · refine Or.inl ⟨hlt, ?_⟩
    rcases hadj with h1 | h2
    · left; ext i; fin_cases i
      · rfl
      · simp [stripE1]; omega
    · right; ext i; fin_cases i
      · rfl
      · simp [stripE2]; omega
  · omega
  · refine Or.inr ⟨hgt, ?_⟩
    rcases hadj with h1 | h2
    · left; ext i; rw [OrderedClique.permute_apply]; fin_cases i
      · simp [stripE1]; omega
      · rfl
    · right; ext i; rw [OrderedClique.permute_apply]; fin_cases i
      · simp [stripE2]; omega
      · rfl

lemma strip_clique2_min (x : OrderedClique stripComplex.graph.toSimpleGraph 2) :
    ∃ π : Equiv.Perm (Fin 3), x = (stripT (stripMin3 x.1)).permute π := by
  let j := stripMin3 x.1
  have hmin_eq : x.1 0 = j ∨ x.1 1 = j ∨ x.1 2 = j := by
    dsimp only [j, stripMin3]
    rcases min_choice (x.1 0) (min (x.1 1) (x.1 2)) with h | h
    · exact Or.inl h.symm
    · rcases min_choice (x.1 1) (x.1 2) with h' | h' <;>
        [exact Or.inr (Or.inl (h.trans h').symm); exact Or.inr (Or.inr (h.trans h').symm)]
  have hmin_le : ∀ i : Fin 3, j ≤ x.1 i := fun i ↦ by
    fin_cases i <;> simp only [j, stripMin3] <;>
      [exact min_le_left _ _; exact min_le_of_right_le (min_le_left _ _);
        exact min_le_of_right_le (min_le_right _ _)]
  have hbd : ∀ i b : Fin 3, x.1 b = j → x.1 i ≤ j + 2 := fun i b hb ↦ by
    by_cases hib : i = b
    · subst hib; omega
    · have hadj := (stripGraph_adj_iff (x.1 i) (x.1 b)).mp (x.adj hib); omega
  have hbd_all : ∀ i : Fin 3, x.1 i ≤ j + 2 := fun i ↦ by
    rcases hmin_eq with h | h | h <;> [exact hbd i 0 h; exact hbd i 1 h; exact hbd i 2 h]
  refine OrderedClique.toUnoriented_eq_iff_exists_perm.mp (Subtype.ext ?_); ext v
  rw [x.mem_toUnoriented_iff, (stripT j).mem_toUnoriented_iff]
  constructor
  · rintro ⟨i, rfl⟩
    have hi1 := hmin_le i; have hi2 := hbd_all i
    rcases (show x.1 i = j ∨ x.1 i = j + 1 ∨ x.1 i = j + 2 by omega) with h | h | h <;>
      [exact ⟨0, by dsimp [stripT]; exact h.symm⟩;
        exact ⟨1, by dsimp [stripT]; exact h.symm⟩;
        exact ⟨2, by dsimp [stripT]; exact h.symm⟩]
  · rintro ⟨i, hi⟩
    have hm0 := hmin_le 0; have hm1 := hmin_le 1; have hm2 := hmin_le 2
    have hb0 := hbd_all 0; have hb1 := hbd_all 1; have hb2 := hbd_all 2
    have hd01 : x.1 0 ≠ x.1 1 := fun h ↦ x.injective.ne (by decide) h
    have hd02 : x.1 0 ≠ x.1 2 := fun h ↦ x.injective.ne (by decide) h
    have hd12 : x.1 1 ≠ x.1 2 := fun h ↦ x.injective.ne (by decide) h
    fin_cases i <;> dsimp only [stripT, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two] at hi <;> subst hi
    · rcases hmin_eq with h | h | h <;> [exact ⟨0, h⟩; exact ⟨1, h⟩; exact ⟨2, h⟩]
    · have : x.1 0 = j + 1 ∨ x.1 1 = j + 1 ∨ x.1 2 = j + 1 := by omega
      rcases this with h | h | h <;> [exact ⟨0, h⟩; exact ⟨1, h⟩; exact ⟨2, h⟩]
    · have : x.1 0 = j + 2 ∨ x.1 1 = j + 2 ∨ x.1 2 = j + 2 := by omega
      rcases this with h | h | h <;> [exact ⟨0, h⟩; exact ⟨1, h⟩; exact ⟨2, h⟩]

/-- Equivalence identifying ordered `0`-cliques of `stripComplex` with `ℕ`. -/
@[expose] def stripClique0Equiv : ℕ ≃ OrderedClique stripComplex.graph.toSimpleGraph 0 where
  toFun := stripV
  invFun x := x.1 0
  left_inv _ := rfl
  right_inv x := by ext i; fin_cases i; rfl

/-- Canonical increasing `1`-clique `{j, j + 1}` (`false`) or `{j, j + 2}` (`true`). -/
@[expose] def stripClique1Base (j : ℕ) (b : Bool) :
    OrderedClique stripComplex.graph.toSimpleGraph 1 :=
  cond b (stripE2 j) (stripE1 j)

@[simp] lemma stripClique1Base_false (j : ℕ) : stripClique1Base j false = stripE1 j := rfl
@[simp] lemma stripClique1Base_true (j : ℕ) : stripClique1Base j true = stripE2 j := rfl

/-- Equivalence parametrizing ordered `1`-cliques of `stripComplex` by `(min, step, perm)`. -/
@[expose] def stripClique1Equiv :
    (ℕ × Bool) × Equiv.Perm (Fin 2) ≃ OrderedClique stripComplex.graph.toSimpleGraph 1 where
  toFun p := (stripClique1Base p.1.1 p.1.2).permute p.2
  invFun x := ((min (x.1 0) (x.1 1), decide (max (x.1 0) (x.1 1) = min (x.1 0) (x.1 1) + 2)),
    if x.1 0 < x.1 1 then 1 else Equiv.swap 0 1)
  left_inv := fun ⟨⟨j, b⟩, π⟩ ↦ by
    rcases strip_perm_fin2_cases π with rfl | rfl <;> cases b <;>
      refine Prod.ext (Prod.ext ?_ ?_) (strip_perm_fin2_eq_of_apply0 ?_)
    · simp only [stripClique1Base_false, OrderedClique.permute_one,
        stripE1_apply0, stripE1_apply1]; omega
    · simp only [stripClique1Base_false, OrderedClique.permute_one,
        stripE1_apply0, stripE1_apply1, decide_eq_false_iff_not]; omega
    · simp only [stripClique1Base_false, OrderedClique.permute_one,
        stripE1_apply0, stripE1_apply1, show j < j + 1 by omega, ↓reduceIte,
        Equiv.Perm.coe_one, id_eq]
    · simp only [stripClique1Base_true, OrderedClique.permute_one,
        stripE2_apply0, stripE2_apply1]; omega
    · simp only [stripClique1Base_true, OrderedClique.permute_one,
        stripE2_apply0, stripE2_apply1, decide_eq_true_iff]; omega
    · simp only [stripClique1Base_true, OrderedClique.permute_one,
        stripE2_apply0, stripE2_apply1, show j < j + 2 by omega, ↓reduceIte,
        Equiv.Perm.coe_one, id_eq]
    · simp only [stripClique1Base_false, OrderedClique.permute_apply,
        Equiv.swap_apply_left, Equiv.swap_apply_right, stripE1_apply0, stripE1_apply1]; omega
    · simp only [stripClique1Base_false, OrderedClique.permute_apply,
        Equiv.swap_apply_left, Equiv.swap_apply_right, stripE1_apply0, stripE1_apply1,
        decide_eq_false_iff_not]; omega
    · simp only [stripClique1Base_false, OrderedClique.permute_apply,
        Equiv.swap_apply_left, Equiv.swap_apply_right, stripE1_apply0, stripE1_apply1,
        show ¬ (j + 1 < j) by omega, ↓reduceIte]
    · simp only [stripClique1Base_true, OrderedClique.permute_apply,
        Equiv.swap_apply_left, Equiv.swap_apply_right, stripE2_apply0, stripE2_apply1]; omega
    · simp only [stripClique1Base_true, OrderedClique.permute_apply,
        Equiv.swap_apply_left, Equiv.swap_apply_right, stripE2_apply0, stripE2_apply1,
        decide_eq_true_iff]; omega
    · simp only [stripClique1Base_true, OrderedClique.permute_apply,
        Equiv.swap_apply_left, Equiv.swap_apply_right, stripE2_apply0, stripE2_apply1,
        show ¬ (j + 2 < j) by omega, ↓reduceIte]
  right_inv x := by
    rcases strip_clique1_min_cases x with ⟨hlt, hx | hx⟩ | ⟨hlt, hx | hx⟩
    · have h1 : x.1 1 = x.1 0 + 1 := by rw [hx]; rfl
      have hmin : min (x.1 0) (x.1 1) = x.1 0 := by omega
      have hd : decide (max (x.1 0) (x.1 1) = min (x.1 0) (x.1 1) + 2) = false :=
        decide_eq_false (by omega)
      dsimp only
      rw [ite_eq_left_iff.mpr fun hc ↦ (hc hlt).elim, hd, hmin,
        stripClique1Base_false, OrderedClique.permute_one]
      ext i; fin_cases i <;> simp [stripE1, h1]
    · have h1 : x.1 1 = x.1 0 + 2 := by rw [hx]; rfl
      have hmin : min (x.1 0) (x.1 1) = x.1 0 := by omega
      have hd : decide (max (x.1 0) (x.1 1) = min (x.1 0) (x.1 1) + 2) = true :=
        decide_eq_true (by omega)
      dsimp only
      rw [ite_eq_left_iff.mpr fun hc ↦ (hc hlt).elim, hd, hmin,
        stripClique1Base_true, OrderedClique.permute_one]
      ext i; fin_cases i <;> simp [stripE2, h1]
    · have h0 : x.1 0 = x.1 1 + 1 := by rw [hx]; rfl
      have hmin : min (x.1 0) (x.1 1) = x.1 1 := by omega
      have hd : decide (max (x.1 0) (x.1 1) = min (x.1 0) (x.1 1) + 2) = false :=
        decide_eq_false (by omega)
      dsimp only
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc (not_lt.mpr hlt.le), hd, hmin,
        stripClique1Base_false]
      ext i; rw [OrderedClique.permute_apply]
      fin_cases i
      · simp [stripE1, h0]
      · simp [stripE1]
    · have h0 : x.1 0 = x.1 1 + 2 := by rw [hx]; rfl
      have hmin : min (x.1 0) (x.1 1) = x.1 1 := by omega
      have hd : decide (max (x.1 0) (x.1 1) = min (x.1 0) (x.1 1) + 2) = true :=
        decide_eq_true (by omega)
      dsimp only
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc (not_lt.mpr hlt.le), hd, hmin,
        stripClique1Base_true]
      ext i; rw [OrderedClique.permute_apply]
      fin_cases i
      · simp [stripE2, h0]
      · simp [stripE2]

@[simp] lemma stripClique1Equiv_symm_fst_fst
    (x : OrderedClique stripComplex.graph.toSimpleGraph 1) :
    (stripClique1Equiv.symm x).1.1 = min (x.1 0) (x.1 1) := rfl

/-- Equivalence parametrizing ordered `2`-cliques of `stripComplex` by minimal vertex and `S₃`. -/
@[expose] def stripClique2Equiv :
    ℕ × Equiv.Perm (Fin 3) ≃ OrderedClique stripComplex.graph.toSimpleGraph 2 where
  toFun p := (stripT p.1).permute p.2
  invFun x := (stripMin3 x.1, (strip_clique2_min x).choose)
  left_inv p := by
    let y := (stripT p.1).permute p.2
    have hm : stripMin3 y.1 = p.1 := by
      change stripMin3 ((stripT p.1).1 ∘ p.2) = p.1; rw [stripMin3_perm, stripMin3_stripT]
    have hspec := (strip_clique2_min y).choose_spec
    refine Prod.ext hm ((stripT p.1).permute_injective ?_)
    exact (congrArg (fun m ↦ (stripT m).permute (strip_clique2_min y).choose) hm).symm.trans
      hspec.symm
  right_inv x := (strip_clique2_min x).choose_spec.symm

@[simp] lemma stripClique2Equiv_symm_fst
    (x : OrderedClique stripComplex.graph.toSimpleGraph 2) :
    (stripClique2Equiv.symm x).1 = stripMin3 x.1 := rfl

/-- Embeds a square-summable skew `k`-cochain into `WeightedL2Cochain S k hk`. -/
def stripWeightedL2OfSkew {V : Type*} {n k : ℕ} (S : WeightedFlagComplex V n) (hk : k ≤ n)
    (f : OrderedClique S.graph.toSimpleGraph k → ℂ)
    (hf : IsSkewCochain S.graph.toSimpleGraph k f)
    (hsum : Summable fun x : OrderedClique S.graph.toSimpleGraph k ↦
      S.weightOnClique x * ‖f x‖ ^ 2) : WeightedL2Cochain S k hk :=
  ⟨⟨⟨fun x ↦ (Real.sqrt (S.weightOnClique x / (k + 1).factorial) : ℂ) * f x,
      (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr <| by
        simp only [ENNReal.toReal_ofNat, Real.rpow_two]
        exact (hsum.mul_left ((k + 1).factorial : ℝ)⁻¹).congr fun x ↦ by
          rw [norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
            Real.sq_sqrt (div_nonneg (S.weightOnClique_nonneg x) (Nat.cast_nonneg _)),
            div_eq_inv_mul, mul_assoc]⟩,
    fun x π ↦ by
      change (Real.sqrt (S.weightOnClique (x.permute π) / (k + 1).factorial) : ℂ) *
          f (x.permute π) = ((Equiv.Perm.sign π : ℤ) : ℂ) *
          ((Real.sqrt (S.weightOnClique x / (k + 1).factorial) : ℂ) * f x)
      rw [S.weightOnClique_permute, hf x π]; ring⟩⟩

@[simp] lemma toCochain_stripWeightedL2OfSkew {V : Type*} {n k : ℕ}
    (S : WeightedFlagComplex V n) (hk : k ≤ n)
    (f : OrderedClique S.graph.toSimpleGraph k → ℂ)
    (hf : IsSkewCochain S.graph.toSimpleGraph k f)
    (hsum : Summable fun x : OrderedClique S.graph.toSimpleGraph k ↦
      S.weightOnClique x * ‖f x‖ ^ 2) :
    (stripWeightedL2OfSkew S hk f hf hsum).toCochain = f := by
  ext x; exact mul_div_cancel_left₀ (f x)
    (Complex.ofReal_ne_zero.mpr (sqrt_weight_div_factorial_pos S hk x).ne')

lemma isSkewCochain_strip0 (f : OrderedClique stripComplex.graph.toSimpleGraph 0 → ℂ) :
    IsSkewCochain stripComplex.graph.toSimpleGraph 0 f := fun _ π ↦ by
  have hπ : π = 1 := Equiv.ext fun i ↦ (Fin.eq_zero (π i)).trans (Fin.eq_zero i).symm
  subst hπ; simp

/-- Dual `0`-cochain `g₀(j) = (-2)^j` on `stripComplex`. -/
@[expose] def stripG0Fun (x : OrderedClique stripComplex.graph.toSimpleGraph 0) : ℂ :=
  ((-2 : ℂ)) ^ (x.1 0)

@[simp] lemma stripG0Fun_apply (x : OrderedClique stripComplex.graph.toSimpleGraph 0) :
    stripG0Fun x = ((-2 : ℂ)) ^ (x.1 0) := rfl

/-- Skew `2`-cochain `g₂` on `stripComplex` balancing `d¹ g₀ + δ² g₂ = 0`. -/
@[expose] def stripG2Fun (x : OrderedClique stripComplex.graph.toSimpleGraph 2) : ℂ :=
  ((colorSign x.1 : ℤ) : ℂ) * ((24 : ℂ) / 7 * ((-16 : ℂ)⁻¹) ^ (stripMin3 x.1))

lemma isSkewCochain_stripG2Fun :
    IsSkewCochain stripComplex.graph.toSimpleGraph 2 stripG2Fun := fun x π ↦ by
  dsimp only [stripG2Fun]
  rw [OrderedClique.permute_val, colorSign_comp_perm x.injective π, stripMin3_perm, Units.val_mul,
    Int.cast_mul]; ring

lemma stripG2Fun_stripT (j : ℕ) :
    stripG2Fun (stripT j) = (24 : ℂ) / 7 * ((-16 : ℂ)⁻¹) ^ j := by
  have hsm : StrictMono (stripT j).1 := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | (dsimp [stripT]; omega)
  rw [stripG2Fun, colorSign_of_strictMono hsm, stripMin3_stripT]; simp

/-- Potential `φ(j) = (-8)⁻ʲ` on vertices of `stripComplex`. -/
@[expose] def stripPhi (x : OrderedClique stripComplex.graph.toSimpleGraph 0) : ℂ :=
  ((-8 : ℂ)⁻¹) ^ (x.1 0)

/-- Skew `1`-cochain `u₀ = d¹ φ` on `stripComplex`. -/
@[expose] def stripU0Fun : OrderedClique stripComplex.graph.toSimpleGraph 1 → ℂ :=
  coboundary stripComplex.graph.toSimpleGraph 0 stripPhi

lemma stripU0Fun_apply (x : OrderedClique stripComplex.graph.toSimpleGraph 1) :
    stripU0Fun x = ((-8 : ℂ)⁻¹) ^ (x.1 1) - ((-8 : ℂ)⁻¹) ^ (x.1 0) := by
  rw [stripU0Fun, coboundary_def, Fin.sum_univ_two]
  simp [stripPhi, OrderedClique.face_apply, sub_eq_add_neg]

/-- Weighted `ℓ²` `0`-cochain `g₀` on `stripComplex`. -/
def stripG0 : WeightedL2Cochain stripComplex 0 (Nat.zero_le 2) :=
  stripWeightedL2OfSkew stripComplex (Nat.zero_le 2) stripG0Fun (isSkewCochain_strip0 _) <| by
    rw [← stripClique0Equiv.summable_iff]
    refine (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).congr
      fun j ↦ ?_
    change _ = stripComplex.weightOnClique (stripV j) * ‖stripG0Fun (stripV j)‖ ^ 2
    rw [stripWeight_zero, stripG0Fun_apply, stripV_apply, norm_pow, norm_neg, Complex.norm_ofNat,
      ← pow_mul, mul_comm j 2, pow_mul, ← mul_pow]; norm_num

@[simp] lemma toCochain_stripG0 : stripG0.toCochain = stripG0Fun :=
  toCochain_stripWeightedL2OfSkew _ _ _ _ _

/-- Weighted `ℓ²` `2`-cochain `g₂` on `stripComplex`. -/
def stripG2 : WeightedL2Cochain stripComplex 2 le_rfl :=
  stripWeightedL2OfSkew stripComplex le_rfl stripG2Fun isSkewCochain_stripG2Fun <| by
    rw [← stripClique2Equiv.summable_iff]
    refine (summable_prod_of_nonneg (fun _ ↦ mul_nonneg (stripComplex.weightOnClique_nonneg _)
      (sq_nonneg _))).mpr ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
    have hgeom : Summable fun j : ℕ ↦ 6 * (((24 / 7 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ j) :=
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
        _).mul_left 6
    refine hgeom.congr fun j ↦ ?_
    have hterm : ∀ π : Equiv.Perm (Fin 3), stripComplex.weightOnClique ((stripT j).permute π) *
        ‖stripG2Fun ((stripT j).permute π)‖ ^ 2 = ((24 / 7 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ j := by
      intro π
      rw [stripComplex.weightOnClique_permute, stripWeight_T, isSkewCochain_stripG2Fun _ π,
        norm_mul, show ‖((Equiv.Perm.sign π : ℤ) : ℂ)‖ = 1 by
          rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h],
        one_mul, stripG2Fun_stripT, norm_mul, norm_pow, norm_inv, norm_neg, Complex.norm_ofNat,
        show ‖(24 : ℂ) / 7‖ = 24 / 7 by norm_num, mul_pow, ← pow_mul, mul_comm j 2, pow_mul,
        mul_comm ((128 : ℝ) ^ j), mul_assoc, ← mul_pow]; norm_num
    change 6 * (((24 / 7 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ j) = ∑' π : Equiv.Perm (Fin 3),
      stripComplex.weightOnClique ((stripT j).permute π) * ‖stripG2Fun ((stripT j).permute π)‖ ^ 2
    rw [tsum_fintype]; simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul]; norm_num

@[simp] lemma toCochain_stripG2 : stripG2.toCochain = stripG2Fun :=
  toCochain_stripWeightedL2OfSkew _ _ _ _ _

private lemma norm_neg_eight_inv_pow_sq (m : ℕ) : ‖((-8 : ℂ)⁻¹) ^ m‖ ^ 2 = (64 : ℝ)⁻¹ ^ m := by
  rw [norm_pow, norm_inv, norm_neg, Complex.norm_ofNat, ← pow_mul, mul_comm m 2, pow_mul]; norm_num

lemma summable_stripPhi_diff_sq :
    Summable fun x : OrderedClique stripComplex.graph.toSimpleGraph 1 ↦
      4 * stripComplex.weightOnClique x *
        (‖((-8 : ℂ)⁻¹) ^ (x.1 1)‖ ^ 2 + ‖((-8 : ℂ)⁻¹) ^ (x.1 0)‖ ^ 2) := by
  rw [← stripClique1Equiv.summable_iff]
  have hdom : Summable fun p : (ℕ × Bool) × Equiv.Perm (Fin 2) ↦ 8 * (16 : ℝ)⁻¹ ^ p.1.1 := by
    refine (summable_prod_of_nonneg (fun _ ↦ by positivity)).mpr
      ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
    simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, Nat.factorial_two, nsmul_eq_mul]
    refine (summable_prod_of_nonneg (fun _ ↦ by positivity)).mpr
      ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
    exact ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (16 : ℝ)⁻¹ < 1)).mul_left
      32).congr fun j ↦ by simp only [tsum_fintype, Fintype.sum_bool, Nat.cast_ofNat]; ring
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (mul_nonneg (by norm_num)
    (stripComplex.weightOnClique_nonneg _)) (by positivity)) (fun ⟨⟨j, b⟩, π⟩ ↦ ?_) hdom
  have h464 : (4 : ℝ) ^ j * (64 : ℝ)⁻¹ ^ j = (16 : ℝ)⁻¹ ^ j := by rw [← mul_pow]; norm_num
  cases b
  · change 4 * stripComplex.weightOnClique ((stripE1 j).permute π) *
      (‖((-8 : ℂ)⁻¹) ^ (((stripE1 j).permute π).1 1)‖ ^ 2 +
        ‖((-8 : ℂ)⁻¹) ^ (((stripE1 j).permute π).1 0)‖ ^ 2) ≤ 8 * (16 : ℝ)⁻¹ ^ j
    rw [stripComplex.weightOnClique_permute]
    have hw : stripComplex.weightOnClique (stripE1 j) ≤ (8 / 7) * (4 : ℝ) ^ j := by
      cases j with
      | zero => rw [stripWeight_E1_zero]; norm_num
      | succ k => rw [stripWeight_E1_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) (k + 1)]
    have hadd : ‖((-8 : ℂ)⁻¹) ^ (((stripE1 j).permute π).1 1)‖ ^ 2 +
        ‖((-8 : ℂ)⁻¹) ^ (((stripE1 j).permute π).1 0)‖ ^ 2 = (65 / 64 : ℝ) * (64 : ℝ)⁻¹ ^ j := by
      rcases strip_perm_fin2_cases π with rfl | rfl <;>
        simp only [OrderedClique.permute_one, OrderedClique.permute_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_right, stripE1_apply0, stripE1_apply1] <;>
        rw [norm_neg_eight_inv_pow_sq, norm_neg_eight_inv_pow_sq, pow_succ] <;> ring
    rw [hadd]
    have h1 := mul_le_mul_of_nonneg_right hw (by positivity : (0 : ℝ) ≤ 4 * ((65 / 64) * 64⁻¹ ^ j))
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 64⁻¹) j, pow_pos (by norm_num : (0 : ℝ) < 4) j]
  · change 4 * stripComplex.weightOnClique ((stripE2 j).permute π) *
      (‖((-8 : ℂ)⁻¹) ^ (((stripE2 j).permute π).1 1)‖ ^ 2 +
        ‖((-8 : ℂ)⁻¹) ^ (((stripE2 j).permute π).1 0)‖ ^ 2) ≤ 8 * (16 : ℝ)⁻¹ ^ j
    rw [stripComplex.weightOnClique_permute, stripWeight_E2]
    have hadd : ‖((-8 : ℂ)⁻¹) ^ (((stripE2 j).permute π).1 1)‖ ^ 2 +
        ‖((-8 : ℂ)⁻¹) ^ (((stripE2 j).permute π).1 0)‖ ^ 2 =
        (4097 / 4096 : ℝ) * (64 : ℝ)⁻¹ ^ j := by
      rcases strip_perm_fin2_cases π with rfl | rfl <;>
        simp only [OrderedClique.permute_one, OrderedClique.permute_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_right, stripE2_apply0, stripE2_apply1] <;>
        rw [norm_neg_eight_inv_pow_sq, norm_neg_eight_inv_pow_sq, pow_succ] <;> ring
    rw [hadd]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 64⁻¹) j, pow_pos (by norm_num : (0 : ℝ) < 4) j]

/-- Key `1`-cochain `u` in `D((\mathbf{L}_1^-)^{\mathrm{F}}) ∩ D((\mathbf{L}_1^+)^{\mathrm{F}})`
outside `D[\mathfrak{q}_1]`. -/
def stripU : WeightedL2Cochain stripComplex 1 stripComplex.hn :=
  stripWeightedL2OfSkew stripComplex stripComplex.hn stripU0Fun
    (isSkewCochain_coboundary (isSkewCochain_strip0 _)) <|
    Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (stripComplex.weightOnClique_nonneg x)
      (sq_nonneg _)) (fun x ↦ by
        rw [stripU0Fun_apply]
        have h1 := norm_sub_le (((-8 : ℂ)⁻¹) ^ (x.1 1)) (((-8 : ℂ)⁻¹) ^ (x.1 0))
        have htri : ‖((-8 : ℂ)⁻¹) ^ (x.1 1) - ((-8 : ℂ)⁻¹) ^ (x.1 0)‖ ^ 2 ≤
            4 * (‖((-8 : ℂ)⁻¹) ^ (x.1 1)‖ ^ 2 + ‖((-8 : ℂ)⁻¹) ^ (x.1 0)‖ ^ 2) := by
          nlinarith [sq_nonneg (‖((-8 : ℂ)⁻¹) ^ (x.1 1)‖ - ‖((-8 : ℂ)⁻¹) ^ (x.1 0)‖),
            norm_nonneg (((-8 : ℂ)⁻¹) ^ (x.1 1) - ((-8 : ℂ)⁻¹) ^ (x.1 0))]
        linarith [mul_le_mul_of_nonneg_left htri (stripComplex.weightOnClique_nonneg x)])
      summable_stripPhi_diff_sq

@[simp] lemma toCochain_stripU : stripU.toCochain = stripU0Fun :=
  toCochain_stripWeightedL2OfSkew _ _ _ _ _

lemma tendsto_stripL2_of_bound (f : ℕ → WeightedL2Cochain stripComplex 1 stripComplex.hn)
    (hlim : ∀ x : OrderedClique stripComplex.graph.toSimpleGraph 1,
      ∃ N₀, ∀ N ≥ N₀, (f N).toCochain x = stripU.toCochain x)
    (hbd : ∀ N x, ‖(f N).toCochain x - stripU.toCochain x‖ ≤
      ‖((-8 : ℂ)⁻¹) ^ (x.1 1)‖ + ‖((-8 : ℂ)⁻¹) ^ (x.1 0)‖) :
    Tendsto f atTop (nhds stripU) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  suffices hsq : Tendsto (fun N ↦ ‖f N - stripU‖ ^ 2) atTop (nhds 0) by
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt
  have heq : ∀ N, ‖f N - stripU‖ ^ 2 = (2 : ℝ)⁻¹ *
      ∑' x : OrderedClique stripComplex.graph.toSimpleGraph 1,
        stripComplex.weightOnClique x * ‖(f N).toCochain x - stripU.toCochain x‖ ^ 2 :=
    fun N ↦ by simpa [Nat.factorial_two] using weightedL2_norm_sq_eq_tsum (f N - stripU)
  simp_rw [heq]
  have hsum := tendsto_tsum_of_dominated_convergence
    (f := fun N x ↦ stripComplex.weightOnClique x * ‖(f N).toCochain x - stripU.toCochain x‖ ^ 2)
    (g := fun _ ↦ (0 : ℝ))
    (bound := fun x : OrderedClique stripComplex.graph.toSimpleGraph 1 ↦
      4 * stripComplex.weightOnClique x *
        (‖((-8 : ℂ)⁻¹) ^ (x.1 1)‖ ^ 2 + ‖((-8 : ℂ)⁻¹) ^ (x.1 0)‖ ^ 2))
    summable_stripPhi_diff_sq
    (fun x ↦ by
      obtain ⟨N₀, hN₀⟩ := hlim x
      exact tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN ↦ by
        rw [hN₀ N hN, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero])
    (Eventually.of_forall fun N x ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (stripComplex.weightOnClique_nonneg x) (sq_nonneg _))]
      have hb := hbd N x
      have h1 : ‖(f N).toCochain x - stripU.toCochain x‖ ^ 2 ≤
          4 * (‖((-8 : ℂ)⁻¹) ^ (x.1 1)‖ ^ 2 + ‖((-8 : ℂ)⁻¹) ^ (x.1 0)‖ ^ 2) := by
        nlinarith [norm_nonneg ((f N).toCochain x - stripU.toCochain x),
          sq_nonneg (‖((-8 : ℂ)⁻¹) ^ (x.1 1)‖ - ‖((-8 : ℂ)⁻¹) ^ (x.1 0)‖)]
      have h2 := mul_le_mul_of_nonneg_left h1 (stripComplex.weightOnClique_nonneg x)
      linarith)
  simpa using hsum.const_mul (2 : ℝ)⁻¹

private def stripPhiTrunc (N : ℕ) (x : OrderedClique stripComplex.graph.toSimpleGraph 0) : ℂ :=
  if x.1 0 ≤ N then stripPhi x else 0

private lemma finite_support_stripPhiTrunc (N : ℕ) :
    (Function.support (stripPhiTrunc N)).Finite := by
  classical
  refine ((Finset.range (N + 1)).image stripV).finite_toSet.subset fun x hx ↦ ?_
  rw [Finset.coe_image, Finset.coe_range, Set.mem_image]
  refine ⟨x.1 0, Set.mem_Iio.mpr ?_, stripClique0Equiv.right_inv x⟩
  by_contra hlt; exact hx (by simp [stripPhiTrunc, show ¬ x.1 0 ≤ N by omega])

/-- Compactly supported coboundary approximants `w_N = d¹(φ_N) → u` in `ℓ²(C¹, m₁)`. -/
def stripW (N : ℕ) : WeightedL2Cochain stripComplex 1 stripComplex.hn :=
  coboundaryWeighted stripComplex 0 stripComplex.hn isLocallyFinite_stripComplex.hasFiniteUpDegrees
    (weightedL2OfCompact stripComplex (Nat.zero_le 2) (stripPhiTrunc N)
      (isSkewCochain_strip0 _) (finite_support_stripPhiTrunc N))
    (weightedL2OfCompact_mem_compactSkewCore stripComplex (Nat.zero_le 2) (stripPhiTrunc N)
      (isSkewCochain_strip0 _) (finite_support_stripPhiTrunc N))

lemma stripW_mem_core (N : ℕ) : stripW N ∈ compactSkewCore stripComplex 1 stripComplex.hn :=
  coboundaryWeighted_mem_compactSkewCore isLocallyFinite_stripComplex stripComplex.hn _

lemma coboundaryPMap_stripW (N : ℕ) :
    coboundaryPMap stripComplex 1 (Nat.lt_succ_self 1)
      isLocallyFinite_stripComplex.hasFiniteUpDegrees ⟨stripW N, stripW_mem_core N⟩ = 0 := by
  rw [coboundaryPMap_apply]; apply WeightedL2Cochain.toCochain_injective
  have h1 : (coboundaryWeighted stripComplex 1 (Nat.lt_succ_self 1)
      isLocallyFinite_stripComplex.hasFiniteUpDegrees (stripW N) (stripW_mem_core N)).toCochain =
      coboundary stripComplex.graph.toSimpleGraph 1 (stripW N).toCochain :=
    toCochain_coboundaryWeighted _ _ _ _ _ _
  have h0 : (0 : WeightedL2Cochain stripComplex 2 le_rfl).toCochain = 0 :=
    funext fun _ ↦ WeightedL2Cochain.toCochain_zero _
  rw [h1, h0, stripW, toCochain_coboundaryWeighted, toCochain_weightedL2OfCompact]
  exact coboundary_comp_coboundary _ 0 _

lemma upBlockOp_stripW (N : ℕ) :
    upBlockOp stripComplex 1 stripComplex.hn isLocallyFinite_stripComplex
      ⟨stripW N, stripW_mem_core N⟩ = 0 := by
  rw [upBlockOp_apply, upBlockCoreLM_apply]; simp only [Nat.lt_succ_self 1, ↓reduceDIte]
  have hzero : coboundaryWeighted stripComplex 1 (Nat.lt_succ_self 1)
      isLocallyFinite_stripComplex.hasFiniteUpDegrees (stripW N) (stripW_mem_core N) = 0 := by
    simpa only [coboundaryPMap_apply] using coboundaryPMap_stripW N
  have hsub : (⟨coboundaryWeighted stripComplex 1 (Nat.lt_succ_self 1)
      isLocallyFinite_stripComplex.hasFiniteUpDegrees (stripW N) (stripW_mem_core N),
      coboundaryWeighted_mem_compactSkewCore isLocallyFinite_stripComplex (Nat.lt_succ_self 1)
        (stripW_mem_core N)⟩ : compactSkewCore stripComplex 2 le_rfl) = 0 :=
    Subtype.ext hzero
  rw [← codiffCoreLM_apply (S := stripComplex) 1 stripComplex.hn (hk1 := le_rfl)
    ⟨_, coboundaryWeighted_mem_compactSkewCore isLocallyFinite_stripComplex (Nat.lt_succ_self 1)
      (stripW_mem_core N)⟩, hsub, map_zero]

lemma tendsto_stripW : Tendsto stripW atTop (nhds stripU) := by
  refine tendsto_stripL2_of_bound stripW (fun x ↦ ⟨max (x.1 0) (x.1 1), fun N hN ↦ ?_⟩)
    fun N x ↦ ?_
  · have h0 : x.1 0 ≤ N := (le_max_left _ _).trans hN
    have h1 : x.1 1 ≤ N := (le_max_right _ _).trans hN
    rw [stripW, toCochain_coboundaryWeighted, toCochain_weightedL2OfCompact, toCochain_stripU,
      coboundary_def, Fin.sum_univ_two, stripU0Fun_apply]
    simp [stripPhiTrunc, stripPhi, OrderedClique.face_apply, h0, h1, sub_eq_add_neg]
  · rw [stripW, toCochain_coboundaryWeighted, toCochain_weightedL2OfCompact, toCochain_stripU,
      coboundary_def, Fin.sum_univ_two, stripU0Fun_apply]
    have hf0 : (x.face 0).1 0 = x.1 1 := rfl; have hf1 : (x.face 1).1 0 = x.1 0 := rfl
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul, ← sub_eq_add_neg,
      stripPhiTrunc, stripPhi, hf0, hf1]
    have hbd : ∀ m : ℕ, ‖(if m ≤ N then ((-8 : ℂ)⁻¹) ^ m else 0) - ((-8 : ℂ)⁻¹) ^ m‖ ≤
        ‖((-8 : ℂ)⁻¹) ^ m‖ := fun m ↦ by by_cases hm : m ≤ N <;> simp [hm]
    have hrew : (if x.1 1 ≤ N then ((-8 : ℂ)⁻¹) ^ (x.1 1) else 0) -
        (if x.1 0 ≤ N then ((-8 : ℂ)⁻¹) ^ (x.1 0) else 0) -
        (((-8 : ℂ)⁻¹) ^ (x.1 1) - ((-8 : ℂ)⁻¹) ^ (x.1 0)) =
        ((if x.1 1 ≤ N then ((-8 : ℂ)⁻¹) ^ (x.1 1) else 0) - ((-8 : ℂ)⁻¹) ^ (x.1 1)) -
        ((if x.1 0 ≤ N then ((-8 : ℂ)⁻¹) ^ (x.1 0) else 0) - ((-8 : ℂ)⁻¹) ^ (x.1 0)) := by ring
    rw [hrew]; exact (norm_sub_le _ _).trans (add_le_add (hbd (x.1 1)) (hbd (x.1 0)))

lemma strip_commonNeighbors_V0 (z : ℕ) :
    z ∈ commonNeighbors stripComplex.graph.toSimpleGraph (stripV 0) ↔ z = 1 ∨ z = 2 := by
  change (∀ i : Fin 1, stripGraph.toSimpleGraph.Adj ((stripV 0).1 i) z) ↔ _
  simp only [stripGraph_adj_iff, stripV_apply]
  exact ⟨fun h ↦ by have := h 0; omega, fun h i ↦ by rcases h with rfl | rfl <;> omega⟩

lemma strip_commonNeighbors_V1 (z : ℕ) :
    z ∈ commonNeighbors stripComplex.graph.toSimpleGraph (stripV 1) ↔
      z = 0 ∨ z = 2 ∨ z = 3 := by
  change (∀ i : Fin 1, stripGraph.toSimpleGraph.Adj ((stripV 1).1 i) z) ↔ _
  simp only [stripGraph_adj_iff, stripV_apply]
  exact ⟨fun h ↦ by have := h 0; omega,
    fun h i ↦ by rcases h with rfl | rfl | rfl <;> omega⟩

lemma strip_commonNeighbors_V_add2 (m z : ℕ) :
    z ∈ commonNeighbors stripComplex.graph.toSimpleGraph (stripV (m + 2)) ↔
      z = m ∨ z = m + 1 ∨ z = m + 3 ∨ z = m + 4 := by
  change (∀ i : Fin 1, stripGraph.toSimpleGraph.Adj ((stripV (m + 2)).1 i) z) ↔ _
  simp only [stripGraph_adj_iff, stripV_apply]
  exact ⟨fun h ↦ by have := h 0; omega,
    fun h i ↦ by rcases h with rfl | rfl | rfl | rfl <;> omega⟩

lemma strip_commonNeighbors_E1_zero (z : ℕ) :
    z ∈ commonNeighbors stripComplex.graph.toSimpleGraph (stripE1 0) ↔ z = 2 := by
  change (∀ i : Fin 2, stripGraph.toSimpleGraph.Adj ((stripE1 0).1 i) z) ↔ _
  simp only [stripGraph_adj_iff]
  exact ⟨fun h ↦ by have h0 := h 0; have h1 := h 1; dsimp [stripE1] at h0 h1; omega,
    fun h i ↦ by subst h; fin_cases i <;> dsimp [stripE1] <;> omega⟩

lemma strip_commonNeighbors_E1_succ (j z : ℕ) :
    z ∈ commonNeighbors stripComplex.graph.toSimpleGraph (stripE1 (j + 1)) ↔
      z = j ∨ z = j + 3 := by
  change (∀ i : Fin 2, stripGraph.toSimpleGraph.Adj ((stripE1 (j + 1)).1 i) z) ↔ _
  simp only [stripGraph_adj_iff]
  exact ⟨fun h ↦ by have h0 := h 0; have h1 := h 1; dsimp [stripE1] at h0 h1; omega,
    fun h i ↦ by rcases h with rfl | rfl <;> fin_cases i <;> dsimp [stripE1] <;> omega⟩

lemma strip_commonNeighbors_E2 (j z : ℕ) :
    z ∈ commonNeighbors stripComplex.graph.toSimpleGraph (stripE2 j) ↔ z = j + 1 := by
  change (∀ i : Fin 2, stripGraph.toSimpleGraph.Adj ((stripE2 j).1 i) z) ↔ _
  simp only [stripGraph_adj_iff]
  exact ⟨fun h ↦ by have h0 := h 0; have h1 := h 1; dsimp [stripE2] at h0 h1; omega,
    fun h i ↦ by subst h; fin_cases i <;> dsimp [stripE2] <;> omega⟩

lemma strip_tsum_sub_1 {P : ℕ → Prop} (f : {z // P z} → ℂ) {a : ℕ} (ha : P a)
    (h : ∀ z : {z // P z}, z.1 = a) : (∑' z, f z) = f ⟨a, ha⟩ :=
  tsum_eq_single ⟨a, ha⟩ fun z hz ↦ (hz (Subtype.ext (h z))).elim

lemma strip_tsum_sub_2 {P : ℕ → Prop} (f : {z // P z} → ℂ) {a b : ℕ} (hab : a < b)
    (ha : P a) (hb : P b) (h : ∀ z : {z // P z}, z.1 = a ∨ z.1 = b) :
    (∑' z, f z) = f ⟨a, ha⟩ + f ⟨b, hb⟩ := by
  classical
  rw [tsum_eq_sum (s := ({⟨a, ha⟩, ⟨b, hb⟩} : Finset {z // P z})) fun z hz ↦ by
    exfalso; apply hz; simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
    exact h z, Finset.sum_pair fun h' ↦ absurd (congrArg Subtype.val h') (Nat.ne_of_lt hab)]

lemma strip_tsum_sub_3 {P : ℕ → Prop} (f : {z // P z} → ℂ) {a b c : ℕ} (hab : a < b)
    (hbc : b < c) (ha : P a) (hb : P b) (hc : P c)
    (h : ∀ z : {z // P z}, z.1 = a ∨ z.1 = b ∨ z.1 = c) :
    (∑' z, f z) = f ⟨a, ha⟩ + (f ⟨b, hb⟩ + f ⟨c, hc⟩) := by
  classical
  rw [tsum_eq_sum (s := ({⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩} : Finset {z // P z})) fun z hz ↦ by
    exfalso; apply hz; simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
    exact h z,
    Finset.sum_insert (fun h' ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at h'; omega),
    Finset.sum_pair fun h' ↦ absurd (congrArg Subtype.val h') (Nat.ne_of_lt hbc)]

lemma strip_tsum_sub_4 {P : ℕ → Prop} (f : {z // P z} → ℂ) {a b c d : ℕ} (hab : a < b)
    (hbc : b < c) (hcd : c < d) (ha : P a) (hb : P b) (hc : P c) (hd : P d)
    (h : ∀ z : {z // P z}, z.1 = a ∨ z.1 = b ∨ z.1 = c ∨ z.1 = d) :
    (∑' z, f z) = f ⟨a, ha⟩ + (f ⟨b, hb⟩ + (f ⟨c, hc⟩ + f ⟨d, hd⟩)) := by
  classical
  rw [tsum_eq_sum (s := ({⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩} : Finset {z // P z})) fun z hz ↦ by
    exfalso; apply hz; simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
    exact h z,
    Finset.sum_insert (fun h' ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at h'; omega),
    Finset.sum_insert (fun h' ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at h'; omega),
    Finset.sum_pair fun h' ↦ absurd (congrArg Subtype.val h') (Nat.ne_of_lt hcd)]

lemma codiff0_stripV0 (f : OrderedClique stripComplex.graph.toSimpleGraph 1 → ℂ) :
    codifferential stripComplex 0 f (stripV 0) =
      ((8 : ℂ) / 7) *
        (f ((stripV 0).insertAt 0 1 ((strip_commonNeighbors_V0 1).mpr (Or.inl rfl))) +
          f ((stripV 0).insertAt 0 2 ((strip_commonNeighbors_V0 2).mpr (Or.inr rfl)))) := by
  have h1 := (strip_commonNeighbors_V0 1).mpr (Or.inl rfl)
  have h2 := (strip_commonNeighbors_V0 2).mpr (Or.inr rfl)
  rw [codifferential_def,
    strip_tsum_sub_2 _ (by omega) h1 h2 fun z ↦ (strip_commonNeighbors_V0 z.1).mp z.2]
  have hw0 : stripComplex.weightOnClique (stripV 0) = 1 := by simp
  have hw1 : stripComplex.weightOnClique ((stripV 0).insertAt 0 1 h1) = (8 : ℝ) / 7 := by
    rw [show (stripV 0).insertAt 0 1 h1 = (stripE1 0).permute (Equiv.swap 0 1) from
      by ext i; fin_cases i <;> rfl, stripComplex.weightOnClique_permute, stripWeight_E1_zero]
  have hw2 : stripComplex.weightOnClique ((stripV 0).insertAt 0 2 h2) = (8 : ℝ) / 7 := by
    rw [show (stripV 0).insertAt 0 2 h2 = (stripE2 0).permute (Equiv.swap 0 1) from
      by ext i; fin_cases i <;> rfl, stripComplex.weightOnClique_permute, stripWeight_E2]; norm_num
  rw [hw0, hw1, hw2]; push_cast; ring

lemma codiff0_stripV1 (f : OrderedClique stripComplex.graph.toSimpleGraph 1 → ℂ) :
    codifferential stripComplex 0 f (stripV 1) =
      (64 : ℂ) / 7 * f ((stripV 1).insertAt 0 0 ((strip_commonNeighbors_V1 0).mpr (Or.inl rfl))) +
      32 * f ((stripV 1).insertAt 0 2 ((strip_commonNeighbors_V1 2).mpr (Or.inr (Or.inl rfl)))) +
      (256 : ℂ) / 7 *
        f ((stripV 1).insertAt 0 3 ((strip_commonNeighbors_V1 3).mpr (Or.inr (Or.inr rfl)))) := by
  have h0 := (strip_commonNeighbors_V1 0).mpr (Or.inl rfl)
  have h2 := (strip_commonNeighbors_V1 2).mpr (Or.inr (Or.inl rfl))
  have h3 := (strip_commonNeighbors_V1 3).mpr (Or.inr (Or.inr rfl))
  rw [codifferential_def, strip_tsum_sub_3 _ (by omega) (by omega) h0 h2 h3
    fun z ↦ (strip_commonNeighbors_V1 z.1).mp z.2]
  have hw1 : stripComplex.weightOnClique (stripV 1) = (8 : ℝ)⁻¹ := by simp
  have hw0 : stripComplex.weightOnClique ((stripV 1).insertAt 0 0 h0) = (8 : ℝ) / 7 := by
    rw [show (stripV 1).insertAt 0 0 h0 = stripE1 0 from by ext i; fin_cases i <;> rfl,
      stripWeight_E1_zero]
  have hw2 : stripComplex.weightOnClique ((stripV 1).insertAt 0 2 h2) = 4 := by
    rw [show (stripV 1).insertAt 0 2 h2 = (stripE1 1).permute (Equiv.swap 0 1) from
      by ext i; fin_cases i <;> rfl, stripComplex.weightOnClique_permute,
      stripWeight_E1_succ]; norm_num
  have hw3 : stripComplex.weightOnClique ((stripV 1).insertAt 0 3 h3) = (32 : ℝ) / 7 := by
    rw [show (stripV 1).insertAt 0 3 h3 = (stripE2 1).permute (Equiv.swap 0 1) from
      by ext i; fin_cases i <;> rfl, stripComplex.weightOnClique_permute, stripWeight_E2]; norm_num
  rw [hw1, hw0, hw2, hw3]; push_cast; ring

lemma codiff0_stripV_add2 (m : ℕ)
    (f : OrderedClique stripComplex.graph.toSimpleGraph 1 → ℂ) :
    codifferential stripComplex 0 f (stripV (m + 2)) =
      (8 : ℂ) ^ (m + 2) *
        ((((8 : ℂ) / 7) * (4 : ℂ) ^ m) *
            f ((stripV (m + 2)).insertAt 0 m
              ((strip_commonNeighbors_V_add2 m m).mpr (Or.inl rfl))) +
          ((4 : ℂ) ^ (m + 1)) *
            f ((stripV (m + 2)).insertAt 0 (m + 1)
              ((strip_commonNeighbors_V_add2 m (m + 1)).mpr (Or.inr (Or.inl rfl)))) +
          ((4 : ℂ) ^ (m + 2)) *
            f ((stripV (m + 2)).insertAt 0 (m + 3)
              ((strip_commonNeighbors_V_add2 m (m + 3)).mpr (Or.inr (Or.inr (Or.inl rfl))))) +
          (((8 : ℂ) / 7) * (4 : ℂ) ^ (m + 2)) *
            f ((stripV (m + 2)).insertAt 0 (m + 4)
              ((strip_commonNeighbors_V_add2 m (m + 4)).mpr (Or.inr (Or.inr (Or.inr rfl)))))) := by
  have hm0 := (strip_commonNeighbors_V_add2 m m).mpr (Or.inl rfl)
  have hm1 := (strip_commonNeighbors_V_add2 m (m + 1)).mpr (Or.inr (Or.inl rfl))
  have hm3 := (strip_commonNeighbors_V_add2 m (m + 3)).mpr (Or.inr (Or.inr (Or.inl rfl)))
  have hm4 := (strip_commonNeighbors_V_add2 m (m + 4)).mpr (Or.inr (Or.inr (Or.inr rfl)))
  rw [codifferential_def, strip_tsum_sub_4 _ (by omega) (by omega) (by omega) hm0 hm1 hm3 hm4
    fun z ↦ (strip_commonNeighbors_V_add2 m z.1).mp z.2]
  have hwv : stripComplex.weightOnClique (stripV (m + 2)) = (8 : ℝ)⁻¹ ^ (m + 2) := by simp
  have hw0 : stripComplex.weightOnClique ((stripV (m + 2)).insertAt 0 m hm0) =
      (8 : ℝ) / 7 * 4 ^ m := by
    rw [show (stripV (m + 2)).insertAt 0 m hm0 = stripE2 m from by ext i; fin_cases i <;> rfl,
      stripWeight_E2]
  have hw1 : stripComplex.weightOnClique ((stripV (m + 2)).insertAt 0 (m + 1) hm1) =
      (4 : ℝ) ^ (m + 1) := by
    rw [show (stripV (m + 2)).insertAt 0 (m + 1) hm1 = stripE1 (m + 1) from
      by ext i; fin_cases i <;> rfl, stripWeight_E1_succ]
  have hw3 : stripComplex.weightOnClique ((stripV (m + 2)).insertAt 0 (m + 3) hm3) =
      (4 : ℝ) ^ (m + 2) := by
    rw [show (stripV (m + 2)).insertAt 0 (m + 3) hm3 =
      (stripE1 (m + 2)).permute (Equiv.swap 0 1) from by ext i; fin_cases i <;> rfl,
      stripComplex.weightOnClique_permute, stripWeight_E1_succ]
  have hw4 : stripComplex.weightOnClique ((stripV (m + 2)).insertAt 0 (m + 4) hm4) =
      (8 : ℝ) / 7 * 4 ^ (m + 2) := by
    rw [show (stripV (m + 2)).insertAt 0 (m + 4) hm4 =
      (stripE2 (m + 2)).permute (Equiv.swap 0 1) from by ext i; fin_cases i <;> rfl,
      stripComplex.weightOnClique_permute, stripWeight_E2]
  rw [hwv, hw0, hw1, hw3, hw4]; simp only [inv_pow]; push_cast; rw [inv_inv]; ring

/-- Target compactly supported `0`-cochain `δ¹ u` on `stripComplex`. -/
@[expose] def stripCodiffUFun (v : OrderedClique stripComplex.graph.toSimpleGraph 0) : ℂ :=
  if v.1 0 = 0 then (135 : ℂ) / 56 else if v.1 0 = 1 then (-135 : ℂ) / 7 else 0

@[simp] lemma stripCodiffUFun_zero : stripCodiffUFun (stripV 0) = (135 : ℂ) / 56 := rfl

@[simp] lemma stripCodiffUFun_one : stripCodiffUFun (stripV 1) = (-135 : ℂ) / 7 := rfl

@[simp] lemma stripCodiffUFun_of_ne {v : OrderedClique stripComplex.graph.toSimpleGraph 0}
    (h0 : v.1 0 ≠ 0) (h1 : v.1 0 ≠ 1) : stripCodiffUFun v = 0 :=
  (ite_eq_right_iff.mpr fun hc ↦ (h0 hc).elim).trans
    (ite_eq_right_iff.mpr fun hc ↦ (h1 hc).elim)

lemma finite_support_stripCodiffUFun : (Function.support stripCodiffUFun).Finite := by
  classical
  refine ({stripV 0, stripV 1} : Finset _).finite_toSet.subset fun v hv ↦ ?_
  rw [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
  by_cases h0 : v.1 0 = 0
  · left; ext i; fin_cases i; exact h0
  · by_cases h1 : v.1 0 = 1
    · right; ext i; fin_cases i; exact h1
    · exact absurd (stripCodiffUFun_of_ne h0 h1) hv

/-- Compactly supported `0`-cochain `δ¹ u ∈ ℓ²(C⁰, m₀)` on `stripComplex`. -/
def stripCodiffU : WeightedL2Cochain stripComplex 0 (Nat.zero_le 2) :=
  weightedL2OfCompact stripComplex (Nat.zero_le 2) stripCodiffUFun (isSkewCochain_strip0 _)
    finite_support_stripCodiffUFun

lemma stripCodiffU_mem_core :
    stripCodiffU ∈ compactSkewCore stripComplex 0 (Nat.zero_le 2) :=
  weightedL2OfCompact_mem_compactSkewCore stripComplex (Nat.zero_le 2) stripCodiffUFun
    (isSkewCochain_strip0 _) finite_support_stripCodiffUFun

@[simp] lemma toCochain_stripCodiffU : stripCodiffU.toCochain = stripCodiffUFun :=
  toCochain_weightedL2OfCompact _ _ _ _ _

lemma codifferential_stripU0Fun :
    codifferential stripComplex 0 stripU0Fun = stripCodiffUFun := by
  ext v; have hv : v = stripV (v.1 0) := by ext i; fin_cases i; rfl
  rw [hv]; set j := v.1 0
  rcases j with _ | _ | m
  · rw [codiff0_stripV0, stripU0Fun_apply, stripU0Fun_apply]
    simp only [stripV_insertAt_zero, stripV_insertAt_one, stripCodiffUFun, stripV_apply, ↓reduceIte]
    norm_num
  · rw [codiff0_stripV1, stripU0Fun_apply, stripU0Fun_apply, stripU0Fun_apply]
    simp only [stripV_insertAt_zero, stripV_insertAt_one, stripCodiffUFun, stripV_apply, ↓reduceIte]
    norm_num
  · rw [codiff0_stripV_add2 m]
    simp only [stripU0Fun_apply, stripV_insertAt_zero, stripV_insertAt_one, stripCodiffUFun,
      stripV_apply, show m + 2 ≠ 0 by omega, show m + 2 ≠ 1 by omega, ↓reduceIte]
    have hpow : ∀ k : ℕ, ((-8 : ℂ)⁻¹) ^ (m + k) = ((-8 : ℂ)⁻¹) ^ m * ((-8 : ℂ)⁻¹) ^ k :=
      fun k ↦ pow_add _ _ _
    simp only [hpow, pow_add, pow_one]
    calc _ = ((8 : ℂ) ^ (m + 2) * ((-8 : ℂ)⁻¹) ^ m) * (4 : ℂ) ^ m *
          ((8 / 7) * ((-8 : ℂ)⁻¹ ^ 2 - 1) + 4 * ((-8)⁻¹ ^ 2 - (-8)⁻¹) +
            4 ^ 2 * ((-8)⁻¹ ^ 2 - (-8)⁻¹ ^ 3) + (8 / 7 * 4 ^ 2) * ((-8)⁻¹ ^ 2 - (-8)⁻¹ ^ 4)) := by
          ring
      _ = 0 := by norm_num

end StripConstruction

end Papers.arxiv_2510_15546
