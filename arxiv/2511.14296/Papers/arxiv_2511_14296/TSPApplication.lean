module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinonso Onah, Roman Firt, Kristel
   Michielsen, "Empirical Quantum Advantage in Constrained Optimization from Encoded Unitary
   Designs", arXiv:2511.14296 (v1), https://arxiv.org/abs/2511.14296. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14296.EncoderOptimality
public import Papers.arxiv_2511_14296.OneDesignSolver

import Mathlib.Data.Fintype.Perm

/-!
# Traveling Salesman Problem (TSP) Double One-Hot Encoding, Anchored Reduction, and Instantiation

This module formalizes Section 4.1 and the anchored $(n - 1) \times
(n - 1)$ reduction of Section 4.2 of `arXiv:2511.14296v1` under
standard Lean axioms, and instantiates the CE-QAOA kernel, fixed-depth state preparation, 1-design
parameter-existence, classical competitiveness, and PHQC sample-complexity theorems on concrete
multi-city TSP instances.

## Main declarations

- **Double one-hot TSP encoding (`\label{subsec:tsp-encoding}`, `\eqref{eq:tsp-obj}`,
  `\eqref{eq:tsp-pen}`)**: `nextStep`, `tspRawObj`, `tspRawPen`, `tspObj`, `realAssignmentMatrix`,
  `tspRawObj_realAssignmentMatrix`, `row_penalty_realAssignmentMatrix_eq_zero`,
  `tspRawPen_realAssignmentMatrix`, `tspKernel`, `tspKernel_feasibleSet_iff`,
  `tspKernel_feasibleSet_eq_image_perm`, `card_tspKernel_feasibleSet`,
  `exists_isFeasibleOptimum_tspKernel`, `tspKernel_pen_nonadditive`,
  `selfLoopForbidPenalty`, `selfLoopForbidPenalty_eq_zero_of_bijective`.
- **Anchored $(n - 1) \times (n - 1)$ reduction**:
  `anchoredFeasibleSet`, `anchorExtend`, `anchoredTspObj`, `anchoredTspKernel`,
  `card_anchoredFeasibleSet`, `tspObj_cyclicShift`, `isFeasibleOptimum_anchoredTspKernel_iff`.
- **Concrete multi-city TSP non-vacuity witnesses**: `threeCityDist`, `fourCityDist`,
  `threeCityDist_optimal_tour`, `fourCity_anchored_optimal_tour`,
  `tsp_end_to_end_ce_qaoa_guarantee`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2511_14296

open QuantumInformation
open scoped BigOperators Matrix

/-! ### 1. Double one-hot TSP objective, penalty, and CE-QAOA kernel
-/

section TSPEncoding

/-- Cyclic successor position $i \mapsto (i + 1) \bmod n$ on tour indices `Fin n`. -/
def nextStep {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩

lemma nextStep_def {n : ℕ} (i : Fin n) :
    nextStep i = ⟨(i.val + 1) % n, Nat.mod_lt _ i.pos⟩ := rfl

/-- Cyclic predecessor position $i \mapsto (i + n - 1) \bmod n$ on tour indices `Fin n`. -/
def prevStep {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + (n - 1)) % n, Nat.mod_lt _ i.pos⟩

lemma nextStep_prevStep {n : ℕ} (i : Fin n) : nextStep (prevStep i) = i := by
  have hn : 0 < n := i.pos
  ext
  simp only [nextStep, prevStep]
  rw [Nat.mod_add_mod, show i.val + (n - 1) + 1 = i.val + n by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

lemma prevStep_nextStep {n : ℕ} (i : Fin n) : prevStep (nextStep i) = i := by
  have hn : 0 < n := i.pos
  ext
  simp only [nextStep, prevStep]
  rw [Nat.mod_add_mod, show i.val + 1 + (n - 1) = i.val + n by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

/-- Equivalence bundling `nextStep` on `Fin n`. -/
def nextStepEquiv (n : ℕ) : Fin n ≃ Fin n where
  toFun := nextStep
  invFun := prevStep
  left_inv := prevStep_nextStep
  right_inv := nextStep_prevStep

lemma nextStep_bijective (n : ℕ) : Function.Bijective (nextStep (n := n)) :=
  (nextStepEquiv n).bijective

/-- Full $n^2$-variable QUBO TSP cyclic tour objective `\eqref{eq:tsp-obj}` on an $n \times n$
matrix $X = (x_{i,a})$ with distance matrix $C = (C_{a,b})$. -/
def tspRawObj {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ a : Fin n, ∑ b : Fin n, C a b * X i a * X (nextStep i) b

lemma tspRawObj_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    tspRawObj C X =
      ∑ i : Fin n, ∑ a : Fin n, ∑ b : Fin n, C a b * X i a * X (nextStep i) b := rfl

/-- Full $n^2$-variable QUBO double one-hot penalty `\eqref{eq:tsp-pen}` with row weight
$\lambda_{\mathrm{row}}$ and column weight $\lambda_{\mathrm{col}}$. -/
def tspRawPen {n : ℕ} (lamRow lamCol : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  lamRow * ∑ i : Fin n, ((∑ a : Fin n, X i a) - 1) ^ 2 +
    lamCol * ∑ a : Fin n, ((∑ i : Fin n, X i a) - 1) ^ 2

lemma tspRawPen_def {n : ℕ} (lamRow lamCol : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    tspRawPen lamRow lamCol X =
      lamRow * ∑ i : Fin n, ((∑ a : Fin n, X i a) - 1) ^ 2 +
        lamCol * ∑ a : Fin n, ((∑ i : Fin n, X i a) - 1) ^ 2 := rfl

/-- Encoded TSP cyclic tour cost $H_{\mathrm{obj}}(z) = \sum_{i=0}^{n-1} C_{z(i), z(i+1)}$
restricted to the block one-hot assignment $z : \mathrm{Fin}\,n \to \mathrm{Fin}\,n$. -/
def tspObj {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → Fin n) : ℝ :=
  ∑ i : Fin n, C (z i) (z (nextStep i))

lemma tspObj_def {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → Fin n) :
    tspObj C z = ∑ i : Fin n, C (z i) (z (nextStep i)) := rfl

/-- Real-valued $n \times n$ binary assignment matrix $X_{i,a} = \mathbf{1}_{a = z(i)}$
corresponding to block one-hot configuration $z : \mathrm{Fin}\,n \to \mathrm{Fin}\,n$. -/
def realAssignmentMatrix {n : ℕ} (z : Fin n → Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i a ↦ if a = z i then 1 else 0

@[simp] lemma realAssignmentMatrix_apply {n : ℕ} (z : Fin n → Fin n) (i a : Fin n) :
    realAssignmentMatrix z i a = if a = z i then 1 else 0 := rfl

/-- On any block one-hot configuration $z$, the full $n^2$-variable objective `\eqref{eq:tsp-obj}`
reduces exactly to `tspObj C z`. -/
theorem tspRawObj_realAssignmentMatrix {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ)
    (z : Fin n → Fin n) :
    tspRawObj C (realAssignmentMatrix z) = tspObj C z := by
  simp only [tspRawObj_def, tspObj_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single (z i)]
  · rw [Finset.sum_eq_single (z (nextStep i))]
    · simp
    · intro b _ hb; simp [hb]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- On the block one-hot manifold, every row sum $\sum_{a} X_{i,a}$ equals $1$, so the row
penalty term in `\eqref{eq:tsp-pen}` vanishes identically (`main-ce-qaoa.tex:1864`). -/
theorem row_penalty_realAssignmentMatrix_eq_zero {n : ℕ} (z : Fin n → Fin n) :
    ∑ i : Fin n, ((∑ a : Fin n, realAssignmentMatrix z i a) - 1) ^ 2 = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp

/-- On the block one-hot manifold, the full QUBO penalty `\eqref{eq:tsp-pen}` reduces to
$\lambda_{\mathrm{col}}$ times the column-collision penalty `colCollisionPenalty n z`. -/
theorem tspRawPen_realAssignmentMatrix {n : ℕ} (lamRow lamCol : ℝ) (z : Fin n → Fin n) :
    tspRawPen lamRow lamCol (realAssignmentMatrix z) = lamCol * colCollisionPenalty n z := by
  rw [tspRawPen_def, row_penalty_realAssignmentMatrix_eq_zero, mul_zero, zero_add]
  congr 1
  rw [colCollisionPenalty_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hcol : ∑ i : Fin n, realAssignmentMatrix z i a =
      ((Finset.univ.filter (fun i : Fin n ↦ z i = a)).card : ℝ) := by
    simp only [realAssignmentMatrix_apply, eq_comm, Finset.sum_boole]
  rw [hcol]

/-- Canonical `CEQAOAKernel n n` instance for the $n$-city Traveling Salesman Problem with
distance matrix $C$. -/
def tspKernel (n : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) : CEQAOAKernel n n :=
  permConstraintKernel n (tspObj C)

lemma tspKernel_def (n : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) :
    tspKernel n C = permConstraintKernel n (tspObj C) := rfl

@[simp] lemma tspKernel_obj (n : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) :
    (tspKernel n C).obj = tspObj C := rfl

@[simp] lemma tspKernel_pen (n : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) :
    (tspKernel n C).pen = colCollisionPenalty n := rfl

/-- A configuration $z : \mathrm{Fin}\,n \to \mathrm{Fin}\,n$ is feasible for `tspKernel n C` iff
it is a permutation of the $n$ cities. -/
theorem tspKernel_feasibleSet_iff (n : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) (z : Fin n → Fin n) :
    z ∈ (tspKernel n C).feasibleSet ↔ Function.Bijective z :=
  mem_feasibleSet_permConstraintKernel_iff (tspObj C) z

/-- The feasible set `(tspKernel n C).feasibleSet` is the exact image of `Equiv.Perm (Fin n)`. -/
theorem tspKernel_feasibleSet_eq_image_perm (n : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) :
    (tspKernel n C).feasibleSet =
      Finset.univ.image (fun σ : Equiv.Perm (Fin n) ↦ (⇑σ : Fin n → Fin n)) := by
  ext z
  rw [tspKernel_feasibleSet_iff, Finset.mem_image]
  exact ⟨fun hz ↦ ⟨Equiv.ofBijective z hz, Finset.mem_univ _, rfl⟩,
    fun ⟨σ, _, hσ⟩ ↦ hσ ▸ σ.bijective⟩

/-- There are exactly $n!$ feasible TSP tours in `(tspKernel n C).feasibleSet` out of the $n^n$
encoded block one-hot basis states (`main-ce-qaoa.tex:240, 1843`). -/
theorem card_tspKernel_feasibleSet (n : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) :
    (tspKernel n C).feasibleSet.card = Nat.factorial n := by
  rw [tspKernel_feasibleSet_eq_image_perm,
    Finset.card_image_of_injective Finset.univ
      (fun (σ₁ σ₂ : Equiv.Perm (Fin n)) (h : (⇑σ₁ : Fin n → Fin n) = ⇑σ₂) ↦ DFunLike.ext' h),
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

theorem tspKernel_feasibleSet_nonempty (n : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) :
    (tspKernel n C).feasibleSet.Nonempty :=
  ⟨⇑(1 : Equiv.Perm (Fin n)),
    (tspKernel_feasibleSet_iff n C _).mpr (1 : Equiv.Perm (Fin n)).bijective⟩

/-- Every $n$-city TSP kernel admits at least one global feasible optimum. -/
theorem exists_isFeasibleOptimum_tspKernel (n : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) :
    ∃ z : Fin n → Fin n, (tspKernel n C).IsFeasibleOptimum z := by
  obtain ⟨z₀, hz₀, hmin⟩ :=
    Finset.exists_min_image (tspKernel n C).feasibleSet (tspKernel n C).obj
      (tspKernel_feasibleSet_nonempty n C)
  exact ⟨z₀, hz₀, hmin⟩

private lemma colCollisionPenalty_of_range_subset_two {n : ℕ} {c₀ c₁ : Fin n} (hc : c₀ ≠ c₁)
    {z : Fin n → Fin n} (hz : ∀ x : Fin n, z x = c₀ ∨ z x = c₁) :
    colCollisionPenalty n z =
      (((Finset.univ.filter (fun x ↦ z x = c₀)).card : ℝ) - 1) ^ 2 +
        (((Finset.univ.filter (fun x ↦ z x = c₁)).card : ℝ) - 1) ^ 2 + ((n : ℝ) - 2) := by
  have hn : 2 ≤ n := by
    have hcard : ({c₀, c₁} : Finset (Fin n)).card ≤ Fintype.card (Fin n) := Finset.card_le_univ _
    rw [Finset.card_pair hc, Fintype.card_fin] at hcard
    exact hcard
  rw [colCollisionPenalty_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ c₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hc.symm, Finset.mem_univ c₁⟩)]
  have hrest : ∑ j ∈ (Finset.univ.erase c₀).erase c₁,
      (((Finset.univ.filter (fun x : Fin n ↦ z x = j)).card : ℝ) - 1) ^ 2 = (n : ℝ) - 2 := by
    have hterm : ∀ j ∈ (Finset.univ.erase c₀).erase c₁,
        (((Finset.univ.filter (fun x : Fin n ↦ z x = j)).card : ℝ) - 1) ^ 2 = 1 := by
      intro j hj
      have hj1 : j ≠ c₁ := Finset.ne_of_mem_erase hj
      have hj0 : j ≠ c₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
      have hemp : Finset.univ.filter (fun x : Fin n ↦ z x = j) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun x _ hxj ↦
          (hz x).elim (fun h ↦ hj0 (hxj.symm.trans h)) (fun h ↦ hj1 (hxj.symm.trans h))
      simp [hemp]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hc.symm, Finset.mem_univ c₁⟩),
      Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, show n - 1 - 1 = n - 2 by omega, Nat.cast_sub hn, Nat.cast_ofNat]
  rw [hrest, add_assoc]

/-- For $n \ge 2$, the TSP column-collision penalty `(tspKernel n C).pen` is genuinely
non-additive across every pair of distinct blocks $b \ne b'$. -/
theorem tspKernel_pen_nonadditive {n : ℕ} (hn : 2 ≤ n) (C : Matrix (Fin n) (Fin n) ℝ)
    {b b' : Fin n} (hbb' : b ≠ b') :
    ∃ (z₀ : Fin n → Fin n) (j₁ j₂ k₁ k₂ : Fin n),
      (tspKernel n C).pen (Function.update (Function.update z₀ b j₁) b' k₁) +
        (tspKernel n C).pen (Function.update (Function.update z₀ b j₂) b' k₂) ≠
      (tspKernel n C).pen (Function.update (Function.update z₀ b j₁) b' k₂) +
        (tspKernel n C).pen (Function.update (Function.update z₀ b j₂) b' k₁) := by
  have hn0 : 0 < n := by omega
  let c₀ : Fin n := ⟨0, hn0⟩
  let c₁ : Fin n := ⟨1, hn⟩
  have hc01 : c₀ ≠ c₁ := fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
  let z₀ : Fin n → Fin n := fun _ ↦ c₀
  refine ⟨z₀, c₀, c₁, c₀, c₁, ?_⟩
  let z00 := Function.update (Function.update z₀ b c₀) b' c₀
  let z11 := Function.update (Function.update z₀ b c₁) b' c₁
  let z01 := Function.update (Function.update z₀ b c₀) b' c₁
  let z10 := Function.update (Function.update z₀ b c₁) b' c₀
  have hz00_eq : z00 = fun _ ↦ c₀ := by
    funext x; simp only [z00, z₀, Function.update_apply]; split_ifs <;> rfl
  have hz01_eq : z01 = fun x ↦ if x = b' then c₁ else c₀ := by
    funext x; simp only [z01, z₀, Function.update_apply]; split_ifs <;> rfl
  have hz10_eq : z10 = fun x ↦ if x = b then c₁ else c₀ := by
    funext x; simp only [z10, z₀, Function.update_apply]; split_ifs with h1 h2
    · exact absurd (h2.symm.trans h1) hbb'
    all_goals rfl
  have hz11_eq : z11 = fun x ↦ if x = b' ∨ x = b then c₁ else c₀ := by
    funext x; simp only [z11, z₀, Function.update_apply]
    by_cases h1 : x = b' <;> by_cases h2 : x = b <;> simp [h1, h2]
  have hpen00 : colCollisionPenalty n z00 = ((n : ℝ) - 1) ^ 2 + (0 - 1) ^ 2 + ((n : ℝ) - 2) := by
    rw [hz00_eq, colCollisionPenalty_of_range_subset_two hc01 fun _ ↦ Or.inl rfl]
    have hf0 : (Finset.univ.filter (fun _ : Fin n ↦ c₀ = c₀)).card = n := by simp
    have hf1 : (Finset.univ.filter (fun _ : Fin n ↦ c₀ = c₁)).card = 0 := by
      simp [Finset.filter_eq_empty_iff.mpr fun _ _ ↦ hc01]
    rw [hf0, hf1, Nat.cast_zero]
  have hpen01 : colCollisionPenalty n z01 =
      (((n - 1 : ℕ) : ℝ) - 1) ^ 2 + (1 - 1) ^ 2 + ((n : ℝ) - 2) := by
    rw [hz01_eq, colCollisionPenalty_of_range_subset_two hc01 fun x ↦ by split_ifs <;> simp]
    have hf0 : (Finset.univ.filter (fun x : Fin n ↦ (if x = b' then c₁ else c₀) = c₀)).card =
        n - 1 := by
      rw [show Finset.univ.filter (fun x : Fin n ↦ (if x = b' then c₁ else c₀) = c₀) =
          Finset.univ.erase b' by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hx : x = b' <;> simp [hx, hc01.symm]]
      simp
    have hf1 :
        (Finset.univ.filter (fun x : Fin n ↦ (if x = b' then c₁ else c₀) = c₁)).card = 1 := by
      rw [show Finset.univ.filter (fun x : Fin n ↦ (if x = b' then c₁ else c₀) = c₁) = {b'} by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases hx : x = b' <;> simp [hx, hc01]]
      simp
    rw [hf0, hf1, Nat.cast_one]
  have hpen10 : colCollisionPenalty n z10 =
      (((n - 1 : ℕ) : ℝ) - 1) ^ 2 + (1 - 1) ^ 2 + ((n : ℝ) - 2) := by
    rw [hz10_eq, colCollisionPenalty_of_range_subset_two hc01 fun x ↦ by split_ifs <;> simp]
    have hf0 : (Finset.univ.filter (fun x : Fin n ↦ (if x = b then c₁ else c₀) = c₀)).card =
        n - 1 := by
      rw [show Finset.univ.filter (fun x : Fin n ↦ (if x = b then c₁ else c₀) = c₀) =
          Finset.univ.erase b by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases hx : x = b <;> simp [hx, hc01.symm]]
      simp
    have hf1 : (Finset.univ.filter (fun x : Fin n ↦ (if x = b then c₁ else c₀) = c₁)).card = 1 := by
      rw [show Finset.univ.filter (fun x : Fin n ↦ (if x = b then c₁ else c₀) = c₁) = {b} by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases hx : x = b <;> simp [hx, hc01]]
      simp
    rw [hf0, hf1, Nat.cast_one]
  have hpen11 : colCollisionPenalty n z11 =
      (((n - 2 : ℕ) : ℝ) - 1) ^ 2 + (2 - 1) ^ 2 + ((n : ℝ) - 2) := by
    rw [hz11_eq, colCollisionPenalty_of_range_subset_two hc01 fun x ↦ by split_ifs <;> simp]
    have hf0 : (Finset.univ.filter
        (fun x : Fin n ↦ (if x = b' ∨ x = b then c₁ else c₀) = c₀)).card = n - 2 := by
      rw [show Finset.univ.filter
          (fun x : Fin n ↦ (if x = b' ∨ x = b then c₁ else c₀) = c₀) =
          (Finset.univ.erase b').erase b by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        by_cases h1 : x = b' <;> by_cases h2 : x = b <;> simp [h1, h2, hc01.symm]]
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hbb', Finset.mem_univ b⟩),
        Finset.card_erase_of_mem (Finset.mem_univ b'), Finset.card_univ, Fintype.card_fin]
      omega
    have hf1 : (Finset.univ.filter
        (fun x : Fin n ↦ (if x = b' ∨ x = b then c₁ else c₀) = c₁)).card = 2 := by
      rw [show Finset.univ.filter
          (fun x : Fin n ↦ (if x = b' ∨ x = b then c₁ else c₀) = c₁) = insert b' {b} by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        by_cases h1 : x = b' <;> by_cases h2 : x = b <;> simp [h1, h2, hc01]]
      rw [Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr hbb'.symm),
        Finset.card_singleton]
    rw [hf0, hf1, Nat.cast_ofNat]
  have hcast1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hcast2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub hn, Nat.cast_ofNat]
  simp only [tspKernel_pen]
  change colCollisionPenalty n z00 + colCollisionPenalty n z11 ≠
    colCollisionPenalty n z01 + colCollisionPenalty n z10
  rw [hpen00, hpen11, hpen01, hpen10, hcast1, hcast2]
  intro heq
  linarith

/-- Optional linear self-loop forbid penalty $\sum_i \mathbf{1}_{z(i+1) = z(i)}$ mentioned in
`main-ce-qaoa.tex:1864`. -/
def selfLoopForbidPenalty {n : ℕ} (z : Fin n → Fin n) : ℝ :=
  ∑ i : Fin n, if z (nextStep i) = z i then 1 else 0

/-- For $n \ge 2$, every feasible permutation tour automatically satisfies
`selfLoopForbidPenalty z = 0`. -/
theorem selfLoopForbidPenalty_eq_zero_of_bijective {n : ℕ} (hn : 2 ≤ n) {z : Fin n → Fin n}
    (hz : Function.Bijective z) : selfLoopForbidPenalty z = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [ite_eq_right_iff]
  intro heq
  have hnext : nextStep i = i := hz.1 heq
  have hmod : (i.val + 1) % n = i.val := congrArg Fin.val hnext
  have hlt : i.val + 1 < n ∨ i.val + 1 = n := by omega
  rcases hlt with h1 | h2
  · rw [Nat.mod_eq_of_lt h1] at hmod; omega
  · rw [h2, Nat.mod_self] at hmod; omega

end TSPEncoding

/-! ### 2. Anchored $(n - 1) \times (n - 1)$ TSP reduction -/

section AnchoredReduction

/-- Cyclic shift of a tour assignment $z : \mathrm{Fin}\,n \to \mathrm{Fin}\,n$ by $k$ steps. -/
def cyclicShiftTour {n : ℕ} (k : ℕ) (z : Fin n → Fin n) : Fin n → Fin n :=
  fun i ↦ z ((nextStepEquiv n ^ k) i)

/-- Cyclic tour cost `tspObj C z` is invariant under cyclic shifts of tour positions for any
(possibly asymmetric) distance matrix $C$. -/
theorem tspObj_cyclicShift {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (z : Fin n → Fin n) :
    tspObj C (cyclicShiftTour k z) = tspObj C z := by
  simp only [tspObj_def, cyclicShiftTour]
  have hcomm : ∀ i : Fin n, nextStep ((nextStepEquiv n ^ k) i) =
      (nextStepEquiv n ^ k) (nextStep i) := fun i ↦ by
    change (nextStepEquiv n) ((nextStepEquiv n ^ k) i) =
      (nextStepEquiv n ^ k) ((nextStepEquiv n) i)
    rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← pow_succ', ← pow_succ]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_) |>.trans
    (Equiv.sum_comp (nextStepEquiv n ^ k) fun j ↦ C (z j) (z (nextStep j)))
  rw [hcomm]

/-- Extension of an $(n - 1)$-block assignment $w : \mathrm{Fin}\,m \to \mathrm{Fin}\,m$
($n = m + 1$) to an $n$-block assignment anchored at `Fin.last m ↦ Fin.last m`. -/
def anchorExtend {m : ℕ} (w : Fin m → Fin m) (x : Fin (m + 1)) : Fin (m + 1) :=
  if h : x.val < m then (w ⟨x.val, h⟩).castSucc else Fin.last m

@[simp] lemma anchorExtend_last {m : ℕ} (w : Fin m → Fin m) :
    anchorExtend w (Fin.last m) = Fin.last m := by
  dsimp [anchorExtend]; simp

@[simp] lemma anchorExtend_castSucc {m : ℕ} (w : Fin m → Fin m) (i : Fin m) :
    anchorExtend w i.castSucc = (w i).castSucc := by
  dsimp [anchorExtend]; simp [i.isLt]

lemma anchorExtend_injective {m : ℕ} : Function.Injective (anchorExtend (m := m)) := by
  intro w₁ w₂ h
  funext i
  exact Fin.castSucc_injective m (by simpa using congrFun h i.castSucc)

/-- Anchored feasible tours on $m + 1$ cities fixing the start/anchor city `Fin.last m` at
position `Fin.last m` (`main-ce-qaoa.tex:1870`). -/
noncomputable def anchoredFeasibleSet (m : ℕ) (C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    Finset (Fin (m + 1) → Fin (m + 1)) :=
  (tspKernel (m + 1) C).feasibleSet.filter fun z ↦ z (Fin.last m) = Fin.last m

/-- Induced $(n - 1) \times (n - 1)$ anchored TSP objective on $m = n - 1$ logical blocks. -/
def anchoredTspObj {m : ℕ} (C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (w : Fin m → Fin m) : ℝ :=
  tspObj C (anchorExtend w)

/-- Induced $(n - 1) \times (n - 1)$ anchored TSP `CEQAOAKernel` on $(n - 1)^2$ qubits. -/
def anchoredTspKernel (m : ℕ) (C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) : CEQAOAKernel m m :=
  permConstraintKernel m (anchoredTspObj C)

lemma anchorExtend_bijective_iff {m : ℕ} (w : Fin m → Fin m) :
    Function.Bijective (anchorExtend w) ↔ Function.Bijective w := by
  refine ⟨fun hbij ↦ ?_, fun hbij ↦ ?_⟩
  · refine ⟨fun i₁ i₂ h ↦ Fin.castSucc_injective m
        (hbij.1 (by rw [anchorExtend_castSucc, anchorExtend_castSucc, h])),
      fun j ↦ ?_⟩
    obtain ⟨x, hx⟩ := hbij.2 j.castSucc
    revert hx
    refine Fin.lastCases ?_ (fun i hx ↦ ?_) x
    · intro hx
      rw [anchorExtend_last] at hx
      exact (Fin.castSucc_ne_last j hx.symm).elim
    · exact ⟨i, Fin.castSucc_injective m (by simpa [anchorExtend_castSucc] using hx)⟩
  · have hinj : Function.Injective (anchorExtend w) := by
      intro x₁ x₂
      refine Fin.lastCases ?_ (fun i₁ ↦ ?_) x₁ <;> refine Fin.lastCases ?_ (fun i₂ ↦ ?_) x₂
      · intro _; rfl
      · intro h
        rw [anchorExtend_last, anchorExtend_castSucc] at h
        exact (Fin.castSucc_ne_last _ h.symm).elim
      · intro h
        rw [anchorExtend_last, anchorExtend_castSucc] at h
        exact (Fin.castSucc_ne_last _ h).elim
      · intro h
        rw [anchorExtend_castSucc, anchorExtend_castSucc] at h
        exact congrArg Fin.castSucc (hbij.1 (Fin.castSucc_injective m h))
    exact (Fintype.bijective_iff_injective_and_card (anchorExtend w)).mpr ⟨hinj, rfl⟩

/-- Anchored feasible tours of `(tspKernel (m + 1) C)` correspond bijectively via `anchorExtend`
to feasible assignments of the reduced $m \times m$ kernel `anchoredTspKernel m C`. -/
theorem anchoredFeasibleSet_eq_image (m : ℕ) (C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    anchoredFeasibleSet m C = (anchoredTspKernel m C).feasibleSet.image anchorExtend := by
  ext z
  simp only [anchoredFeasibleSet, Finset.mem_filter, tspKernel_feasibleSet_iff,
    Finset.mem_image, anchoredTspKernel, mem_feasibleSet_permConstraintKernel_iff]
  refine ⟨fun ⟨hz_bij, hz_last⟩ ↦ ?_, ?_⟩
  · have hlt : ∀ i : Fin m, (z i.castSucc).val < m := fun i ↦ by
      have hne : z i.castSucc ≠ Fin.last m := fun h ↦
        Fin.castSucc_ne_last i (hz_bij.1 (h.trans hz_last.symm))
      have hle : (z i.castSucc).val ≤ m := Nat.le_of_lt_succ (z i.castSucc).isLt
      exact lt_of_le_of_ne hle fun heq ↦ hne (Fin.ext heq)
    let w : Fin m → Fin m := fun i ↦ ⟨(z i.castSucc).val, hlt i⟩
    have hw_ext : anchorExtend w = z := by
      funext x
      refine Fin.lastCases ?_ (fun i ↦ ?_) x
      · rw [anchorExtend_last]; exact hz_last.symm
      · simp [w]
    exact ⟨w, (anchorExtend_bijective_iff w).mp (hw_ext ▸ hz_bij), hw_ext⟩
  · rintro ⟨w, hw_bij, rfl⟩
    exact ⟨(anchorExtend_bijective_iff w).mpr hw_bij, anchorExtend_last w⟩

/-- The anchored $(n - 1) \times (n - 1)$ reduction has $(n - 1)!$ feasible tours on $(n - 1)^2$
qubits (`main-ce-qaoa.tex:1870`). -/
theorem card_anchoredFeasibleSet (m : ℕ) (C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    (anchoredFeasibleSet m C).card = Nat.factorial m := by
  rw [anchoredFeasibleSet_eq_image,
    Finset.card_image_of_injective _ (fun _ _ h ↦ anchorExtend_injective h)]
  exact card_tspKernel_feasibleSet m (0 : Matrix (Fin m) (Fin m) ℝ)

private lemma nextStepEquiv_pow_apply {n k : ℕ} (i : Fin n) :
    ((nextStepEquiv n ^ k) i).val = (i.val + k) % n := by
  induction k generalizing i with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    change (((nextStepEquiv n ^ k) i).val + 1) % n = (i.val + (k + 1)) % n
    rw [ih, Nat.mod_add_mod, add_assoc]

/-- Every feasible tour of `tspKernel (m + 1) C` has a cyclic position-shift in
`anchoredFeasibleSet m C` with identical tour cost. -/
theorem exists_anchored_shift_of_mem_feasibleSet {m : ℕ}
    (C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) {z : Fin (m + 1) → Fin (m + 1)}
    (hz : z ∈ (tspKernel (m + 1) C).feasibleSet) :
    ∃ w ∈ (anchoredTspKernel m C).feasibleSet,
      (anchoredTspKernel m C).obj w = (tspKernel (m + 1) C).obj z := by
  have hz_bij : Function.Bijective z := (tspKernel_feasibleSet_iff (m + 1) C z).mp hz
  obtain ⟨i₀, hi₀⟩ := hz_bij.2 (Fin.last m)
  let k : ℕ := (m + 1) + i₀.val - m
  let z' : Fin (m + 1) → Fin (m + 1) := cyclicShiftTour k z
  have hz'_last : z' (Fin.last m) = Fin.last m := by
    have hidx : (nextStepEquiv (m + 1) ^ k) (Fin.last m) = i₀ := by
      ext
      rw [nextStepEquiv_pow_apply]
      have hk : m + k = i₀.val + (m + 1) := by dsimp [k]; omega
      change (m + k) % (m + 1) = i₀.val
      rw [hk, Nat.add_mod_right, Nat.mod_eq_of_lt i₀.isLt]
    simp only [z', cyclicShiftTour, hidx, hi₀]
  have hz'_bij : Function.Bijective z' := hz_bij.comp (nextStepEquiv (m + 1) ^ k).bijective
  have hz'_mem : z' ∈ anchoredFeasibleSet m C :=
    Finset.mem_filter.mpr ⟨(tspKernel_feasibleSet_iff (m + 1) C z').mpr hz'_bij, hz'_last⟩
  rw [anchoredFeasibleSet_eq_image, Finset.mem_image] at hz'_mem
  obtain ⟨w, hw_mem, hw_eq⟩ := hz'_mem
  refine ⟨w, hw_mem, ?_⟩
  change tspObj C (anchorExtend w) = tspObj C z
  rw [hw_eq]
  exact tspObj_cyclicShift C k z

/-- Exact optimality equivalence between the full $(m + 1)$-city TSP and the anchored $m \times m$
reduced TSP: `w` is a global feasible optimum of `anchoredTspKernel m C` iff `anchorExtend w`
is a global feasible optimum of `tspKernel (m + 1) C`. -/
theorem isFeasibleOptimum_anchoredTspKernel_iff {m : ℕ}
    (C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (w : Fin m → Fin m) :
    (anchoredTspKernel m C).IsFeasibleOptimum w ↔
      (tspKernel (m + 1) C).IsFeasibleOptimum (anchorExtend w) := by
  refine ⟨fun ⟨hw_feas, hw_min⟩ ↦ ⟨?_, ?_⟩, fun ⟨hext_feas, hext_min⟩ ↦ ⟨?_, ?_⟩⟩
  · have hmem : anchorExtend w ∈ anchoredFeasibleSet m C := by
      rw [anchoredFeasibleSet_eq_image]
      exact Finset.mem_image_of_mem _ hw_feas
    exact (Finset.mem_filter.mp hmem).1
  · intro z hz
    obtain ⟨w', hw'_feas, hw'_cost⟩ := exists_anchored_shift_of_mem_feasibleSet C hz
    rw [← hw'_cost]
    exact hw_min w' hw'_feas
  · have hmem : anchorExtend w ∈ anchoredFeasibleSet m C :=
      Finset.mem_filter.mpr ⟨hext_feas, anchorExtend_last w⟩
    rw [anchoredFeasibleSet_eq_image, Finset.mem_image] at hmem
    obtain ⟨w', hw'_feas, hw'_eq⟩ := hmem
    exact anchorExtend_injective hw'_eq ▸ hw'_feas
  · intro w' hw'_feas
    have hmem : anchorExtend w' ∈ anchoredFeasibleSet m C := by
      rw [anchoredFeasibleSet_eq_image]
      exact Finset.mem_image_of_mem _ hw'_feas
    exact hext_min (anchorExtend w') (Finset.mem_filter.mp hmem).1

end AnchoredReduction

/-! ### 3. Concrete multi-city TSP non-vacuity witnesses -/

section ConcreteTSPInstances

/-- Concrete $3$-city directed TSP distance matrix with unit forward cycle $0 \to 1 \to 2 \to 0$
(cost $3$) and cost-$2$ reverse edges (cost $6$). -/
def threeCityDist : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b ↦
    if a = b then 0
    else if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 0) then 1
    else 2

lemma threeCityDist_nonneg (a b : Fin 3) : 0 ≤ threeCityDist a b := by
  fin_cases a <;> fin_cases b <;> norm_num [threeCityDist]

/-- On `threeCityDist`, the identity tour `0 → 1 → 2 → 0` has tour cost $3$ and is a global
feasible optimum of `tspKernel 3 threeCityDist`. -/
theorem threeCityDist_optimal_tour :
    (tspKernel 3 threeCityDist).obj (⇑(1 : Equiv.Perm (Fin 3))) = 3 ∧
      (tspKernel 3 threeCityDist).IsFeasibleOptimum (⇑(1 : Equiv.Perm (Fin 3))) := by
  have hobj_id : (tspKernel 3 threeCityDist).obj (⇑(1 : Equiv.Perm (Fin 3))) = 3 := by
    simp only [tspKernel_obj, tspObj_def, Fin.sum_univ_three]
    norm_num [threeCityDist, nextStep]
  refine ⟨hobj_id,
    (tspKernel_feasibleSet_iff 3 threeCityDist _).mpr (1 : Equiv.Perm (Fin 3)).bijective, ?_⟩
  intro z hz
  rw [hobj_id]
  have hbij : Function.Bijective z := (tspKernel_feasibleSet_iff 3 threeCityDist z).mp hz
  have hne01 : z 0 ≠ z 1 := fun h ↦ by have := hbij.1 h; exact absurd this (by decide)
  have hne12 : z 1 ≠ z 2 := fun h ↦ by have := hbij.1 h; exact absurd this (by decide)
  have hne20 : z 2 ≠ z 0 := fun h ↦ by have := hbij.1 h; exact absurd this (by decide)
  have hge1 : ∀ a b : Fin 3, a ≠ b → 1 ≤ threeCityDist a b := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | norm_num [threeCityDist]
  have h0 : nextStep (0 : Fin 3) = 1 := rfl
  have h1 : nextStep (1 : Fin 3) = 2 := rfl
  have h2 : nextStep (2 : Fin 3) = 0 := rfl
  simp only [tspKernel_obj, tspObj_def, Fin.sum_univ_three, h0, h1, h2]
  linarith [hge1 (z 0) (z 1) hne01, hge1 (z 1) (z 2) hne12, hge1 (z 2) (z 0) hne20]

/-- Concrete $4$-city TSP distance matrix whose anchored $3 \times 3$ reduction
(`anchoredTspKernel 3 fourCityDist`, $9$ qubits, $3! = 6$ feasible tours out of $27$ encoded basis
states) has `id : Fin 3 → Fin 3` (`0 → 1 → 2 → 3 → 0`) as its unique anchored optimum with cost
$4$. -/
def fourCityDist : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b ↦
    if a = b then 0
    else if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 0) then 1
    else 3

/-- On `fourCityDist`, the anchored $3 \times 3$ kernel has $6$ feasible tours and achieves its
unique anchored global optimum at `id : Fin 3 → Fin 3` (corresponding to `0 → 1 → 2 → 3 → 0`)
with tour cost $4$. -/
theorem fourCity_anchored_optimal_tour :
    (anchoredFeasibleSet 3 fourCityDist).card = 6 ∧
      (anchoredTspKernel 3 fourCityDist).obj id = 4 ∧
      (anchoredTspKernel 3 fourCityDist).IsFeasibleOptimum id := by
  have hcard : (anchoredFeasibleSet 3 fourCityDist).card = 6 := by
    rw [card_anchoredFeasibleSet]; decide
  have hobj_id : (anchoredTspKernel 3 fourCityDist).obj id = 4 := by
    change tspObj fourCityDist (anchorExtend id) = 4
    rw [tspObj_def, Fin.sum_univ_four]
    norm_num [fourCityDist, anchorExtend, nextStep]
  have hid_feas : id ∈ (anchoredTspKernel 3 fourCityDist).feasibleSet :=
    (mem_feasibleSet_permConstraintKernel_iff _ id).mpr Function.bijective_id
  refine ⟨hcard, hobj_id, hid_feas, ?_⟩
  intro w hw
  rw [hobj_id]
  have hbij : Function.Bijective w := (mem_feasibleSet_permConstraintKernel_iff _ w).mp hw
  have hge1 : ∀ a b : Fin 4, a ≠ b → 1 ≤ fourCityDist a b := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | norm_num [fourCityDist]
  have hne01 : anchorExtend w 0 ≠ anchorExtend w 1 := fun h ↦ by
    have := (anchorExtend_bijective_iff w).mpr hbij |>.1 h
    exact absurd this (by decide)
  have hne12 : anchorExtend w 1 ≠ anchorExtend w 2 := fun h ↦ by
    have := (anchorExtend_bijective_iff w).mpr hbij |>.1 h
    exact absurd this (by decide)
  have hne23 : anchorExtend w 2 ≠ anchorExtend w 3 := fun h ↦ by
    have := (anchorExtend_bijective_iff w).mpr hbij |>.1 h
    exact absurd this (by decide)
  have hne30 : anchorExtend w 3 ≠ anchorExtend w 0 := fun h ↦ by
    have := (anchorExtend_bijective_iff w).mpr hbij |>.1 h
    exact absurd this (by decide)
  have hn0 : nextStep (0 : Fin 4) = 1 := rfl
  have hn1 : nextStep (1 : Fin 4) = 2 := rfl
  have hn2 : nextStep (2 : Fin 4) = 3 := rfl
  have hn3 : nextStep (3 : Fin 4) = 0 := rfl
  change tspObj fourCityDist (anchorExtend w) ≥ 4
  rw [tspObj_def, Fin.sum_univ_four, hn0, hn1, hn2, hn3]
  linarith [hge1 _ _ hne01, hge1 _ _ hne12, hge1 _ _ hne23, hge1 _ _ hne30]

/-- End-to-end joint instantiation of the CE-QAOA pipeline on
`K := anchoredTspKernel 3 fourCityDist`:
(1) `oneHotMultiBlockPrepare 3 3` prepares `ceQaoaInitState 3 3` (which is non-stabilizer) in
    fixed parallel depth $3$;
(2) `K` has $6$ feasible tours out of $27$ encoded states, non-additive cross-block penalties, and
    optimal tour `id` with cost $4$;
(3) at every coarse-grid pair $(\gamma, \beta) \in \mathcal{G}_3^2$, there exists a blockwise
    permutation $\sigma^\star$ achieving twirled overlap $\ge 1 / 27$ on `id`;
(4) PHQC recovers a global feasible optimum with probability $\ge 1 - \delta$ whenever $S$
    satisfies the Chernoff bound. -/
theorem tsp_end_to_end_ce_qaoa_guarantee :
    let K := anchoredTspKernel 3 fourCityDist
    oneHotMultiBlockPrepare 3 3 = ceQaoaInitState 3 3 ∧
      ¬ IsStabilizerState (ceQaoaInitState 3 3) ∧
      K.feasibleSet.card = 6 ∧
      K.IsFeasibleOptimum id ∧
      (∀ γ ∈ coarseAngleGrid 3, ∀ β ∈ coarseAngleGrid 3,
        ∃ σStar : Fin 3 → Equiv.Perm (Fin 3),
          (27 : ℝ)⁻¹ ≤ twirledCEQAOAOverlap K.cost γ β id σStar) ∧
      (∀ (γ β : ℝ) {δ : ℝ} {S : ℕ}, 0 < δ →
        0 < ∑ z ∈ K.optimalSet,
          bornProb (encodedCEQAOAState K.cost (fun _ : Fin 1 ↦ γ) (fun _ : Fin 1 ↦ β)) z →
        Nat.ceil (Real.log (1 / δ) /
          (∑ z ∈ K.optimalSet,
            bornProb (encodedCEQAOAState K.cost (fun _ : Fin 1 ↦ γ) (fun _ : Fin 1 ↦ β)) z)) ≤ S →
        1 - δ ≤
          ∑ ω ∈ Finset.univ.filter (fun ω : Fin S → (Fin 3 → Fin 3) ↦
            ∃ bStar ∈ K.optimalSet, phqcChecker K (List.ofFn ω) = some (bStar, K.obj bStar)),
            ∏ i : Fin S,
              bornProb (encodedCEQAOAState K.cost
                (fun _ : Fin 1 ↦ γ) (fun _ : Fin 1 ↦ β)) (ω i)) := by
  dsimp only
  refine ⟨oneHotMultiBlockPrepare_eq_ceQaoaInitState 3 (by decide),
    ceQaoaInitState_not_isStabilizerState (by decide : 1 ≤ 3) (by decide : 3 ≤ 3), ?_,
    fourCity_anchored_optimal_tour.2.2, ?_, ?_⟩
  · have h := card_anchoredFeasibleSet 3 fourCityDist
    rw [anchoredFeasibleSet_eq_image,
      Finset.card_image_of_injective _ (fun _ _ heq ↦ anchorExtend_injective heq)] at h
    exact h
  · intro γ hγ β hβ
    obtain ⟨σStar, hbound⟩ :=
      forall_coarseAngleGrid_exists_le_twirledCEQAOAOverlap (by decide : 0 < 3)
        (anchoredTspKernel 3 fourCityDist) γ hγ β hβ id fourCity_anchored_optimal_tour.2.2
    refine ⟨σStar, ?_⟩
    norm_num at hbound
    simpa only [one_div] using hbound
  · intro γ β δ S hδ hp hS
    exact phqc_sample_complexity (by decide : 0 < 3) (anchoredTspKernel 3 fourCityDist)
      (fun _ : Fin 1 ↦ γ) (fun _ : Fin 1 ↦ β) hδ hp hS

end ConcreteTSPInstances

end Papers.arxiv_2511_14296
