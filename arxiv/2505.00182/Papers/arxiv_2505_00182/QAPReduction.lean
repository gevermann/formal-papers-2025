module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Daly, Thomas Krauss, Julia Shapiro,
   "Quantum Approaches to the Quadratic Assignment Problem", arXiv:2505.00182,
   https://arxiv.org/abs/2505.00182. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00182.Defs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# QAP Formulations as Constrained Binary Optimization Problems (Section 4)

This module formalizes the two QAP-to-CBOP reductions of Section 4 of
*Quantum Approaches to the Quadratic Assignment Problem* (`arXiv:2505.00182`), together with
exact algebraic derivations and compiling counterexamples to two formula discrepancies in the
source preprint:

- **Section 4.1 (Initial `n²`-variable reduction, `main.tex:627-645`)**:
  - `IsPartialPerm`, `initialQAPWeight`, `initialQAPCBOP`.
  - `initialQAPWeight_eq_quad` and `initialQAPWeight_perm`: for every permutation matrix `Π`,
    `w(Π) = n² * w₀ - C(Π)`.
  - `initialQAPCBOP_optimal_iff`: when `w₀ > max_{x,y,i,j} f_{xy} d_{ij}`, every optimal solution
    of `initialQAPCBOP I w₀` is a permutation matrix minimizing `qapCost I`.
  - `initial_qap_constant_disproof`: public disproof showing that the prose identity
    `∑_{x,y,i,j} π_{xi} π_{yj} = n(n + 1) / 2` (`main.tex:642`) fails for `n = 2` (`4 ≠ 3`).
- **Section 4.2 (Reduced `(n - 1)²`-variable formulation, `main.tex:680-726`)**:
  - `IsValidReducedQAP`, `restrictPerm`, `extendReducedBool`,
    `exists_unique_perm_of_isValidReducedQAP`.
  - `reducedFlow`, `reducedDist`, `reducedLinearWeight`, `reducedQuadWeight`, `reducedQAPWeight`,
    `reducedQAPCBOP`.
  - `reducedQAPWeight_eq_const_sub_qapCost` and `reducedQAPCBOP_encodes_canonical`: exact proof that
    `reducedQAPCBOP I` encodes `canonicalQAPCBOP I` for all `n = m + 1 ≥ 1` and all real matrices
    `F, D`.
  - `paper_reduced_weights_disproof`: public disproof showing that the verbatim weight formulas at
    `main.tex:704-711` (which have `-2 f'_{xx} d'_{ii}`, `f_{xm} - f_{xn}`, `f_{mx} - f_{nx}`, and
    `d'_{yj}` instead of `-f'_{xx} d'_{ii}`, `f_{xm} - f_{nm}`, `f_{mx} - f_{mn}`, and `d'_{ij}`)
    fail to encode QAP and select a strictly suboptimal permutation on a concrete symmetric,
    nonnegative, zero-diagonal `3 × 3` QAP instance.
-/

public section

namespace Papers.arxiv_2505_00182

/-! ### Section 4.1: Initial `n²`-Variable Crossing-Lattice Formulation -/

/-- A binary `n × n` matrix has at most one `1` in each row and each column
(the `(1, 1)`-restriction constraints of Section 4.1, `main.tex:632`). -/
def IsPartialPerm {n : ℕ} (a : Fin n × Fin n → Bool) : Prop :=
  (∀ x : Fin n, ∑ i : Fin n, boolToNat (a (x, i)) ≤ 1) ∧
  (∀ i : Fin n, ∑ x : Fin n, boolToNat (a (x, i)) ≤ 1)

theorem IsPartialPerm.eq_of_row {n : ℕ} {a : Fin n × Fin n → Bool} (ha : IsPartialPerm a)
    {x i j : Fin n} (hi : a (x, i) = true) (hj : a (x, j) = true) : i = j := by
  by_contra hne
  have hle := ha.1 x
  have htwo : 2 ≤ ∑ k : Fin n, boolToNat (a (x, k)) := by
    have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    calc
      2 = boolToNat (a (x, i)) + boolToNat (a (x, j)) := by simp [hi, hj]
      _ = ∑ k ∈ ({i, j} : Finset (Fin n)), boolToNat (a (x, k)) := by
        rw [Finset.sum_pair hne]
      _ ≤ ∑ k ∈ Finset.univ, boolToNat (a (x, k)) :=
        Finset.sum_le_sum_of_subset hsub
  omega

theorem IsPartialPerm.eq_of_col {n : ℕ} {a : Fin n × Fin n → Bool} (ha : IsPartialPerm a)
    {x y i : Fin n} (hx : a (x, i) = true) (hy : a (y, i) = true) : x = y := by
  by_contra hne
  have hle := ha.2 i
  have htwo : 2 ≤ ∑ k : Fin n, boolToNat (a (k, i)) := by
    have hsub : ({x, y} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    calc
      2 = boolToNat (a (x, i)) + boolToNat (a (y, i)) := by simp [hx, hy]
      _ = ∑ k ∈ ({x, y} : Finset (Fin n)), boolToNat (a (k, i)) := by
        rw [Finset.sum_pair hne]
      _ ≤ ∑ k ∈ Finset.univ, boolToNat (a (k, i)) :=
        Finset.sum_le_sum_of_subset hsub
  omega

theorem permToAssignment_isPartialPerm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsPartialPerm (permToAssignment π) := by
  have h := mem_canonicalQAPCBOP_valid_iff.mp
    (permToAssignment_mem_canonicalQAPCBOP (⟨0, 0⟩ : QAPInstance n) π)
  exact ⟨fun x ↦ le_of_eq (h.1 x), fun i ↦ le_of_eq (h.2 i)⟩

/-- Weight function of the initial `n²`-variable crossing-lattice CBOP
(Section 4.1, `main.tex:634-640`): `1`-bias `w₀ - f_{xx} d_{ii}` on each wire `(x, i)` and
`(1, 1)`-bias `2 w₀ - f_{xy} d_{ij} - f_{yx} d_{ji}` at each unrestricted intersection
`(x < y, i ≠ j)`. -/
def initialQAPWeight {n : ℕ} (I : QAPInstance n) (w₀ : ℝ) (a : Fin n × Fin n → Bool) : ℝ :=
  (∑ x : Fin n, ∑ i : Fin n, boolToReal (a (x, i)) * (w₀ - I.flow x x * I.dist i i)) +
  ∑ x : Fin n, ∑ y ∈ Finset.univ.filter (fun y ↦ x < y),
    ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i),
      boolToReal (a (x, i)) * boolToReal (a (y, j)) *
        (2 * w₀ - I.flow x y * I.dist i j - I.flow y x * I.dist j i)

/-- The initial `n²`-variable CBOP of Section 4.1 (`main.tex:627-645`). -/
def initialQAPCBOP {n : ℕ} (I : QAPInstance n) (w₀ : ℝ) : CBOP (Fin n × Fin n) where
  valid := {a | IsPartialPerm a}
  weight := initialQAPWeight I w₀

private theorem boolToReal_mul_self (b : Bool) : boolToReal b * boolToReal b = boolToReal b := by
  cases b <;> simp

/-- Exact algebraic identity for the initial `n²`-variable crossing-lattice weight on any partial
permutation matrix (Section 4.1, `main.tex:636-640`). -/
theorem initialQAPWeight_eq_full_sum {n : ℕ} (I : QAPInstance n) (w₀ : ℝ)
    {a : Fin n × Fin n → Bool} (ha : IsPartialPerm a) :
    initialQAPWeight I w₀ a =
      ∑ x : Fin n, ∑ y : Fin n, ∑ i : Fin n, ∑ j : Fin n,
        boolToReal (a (x, i)) * boolToReal (a (y, j)) * (w₀ - I.flow x y * I.dist i j) := by
  let term : Fin n → Fin n → Fin n → Fin n → ℝ := fun x y i j ↦
    boolToReal (a (x, i)) * boolToReal (a (y, j)) * (w₀ - I.flow x y * I.dist i j)
  have hvanish_row : ∀ x i j, i ≠ j → term x x i j = 0 := by
    intro x i j hij
    dsimp only [term]
    cases h1 : a (x, i)
    · simp
    · cases h2 : a (x, j)
      · simp
      · exact absurd (ha.eq_of_row h1 h2) hij
  have hvanish_col : ∀ x y i, x ≠ y → term x y i i = 0 := by
    intro x y i hxy
    dsimp only [term]
    cases h1 : a (x, i)
    · simp
    · cases h2 : a (y, i)
      · simp
      · exact absurd (ha.eq_of_col h1 h2) hxy
  -- Split the `(x, y)` sum into `x = y`, `x < y`, and `y < x`.
  have hsplit :
      (∑ x : Fin n, ∑ y : Fin n, ∑ i : Fin n, ∑ j : Fin n, term x y i j) =
        (∑ x : Fin n, ∑ i : Fin n, ∑ j : Fin n, term x x i j) +
        (∑ x : Fin n, ∑ y ∈ Finset.univ.filter (fun y ↦ x < y),
          ∑ i : Fin n, ∑ j : Fin n, term x y i j) +
        (∑ x : Fin n, ∑ y ∈ Finset.univ.filter (fun y ↦ y < x),
          ∑ i : Fin n, ∑ j : Fin n, term x y i j) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hunion :
        Finset.univ =
          ({x} : Finset (Fin n)) ∪
            (Finset.univ.filter (fun y ↦ x < y) ∪ Finset.univ.filter (fun y ↦ y < x)) := by
      ext y
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
        true_and, true_iff]
      rcases lt_trichotomy y x with hlt | rfl | hgt
      · exact Or.inr (Or.inr hlt)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hgt)
    have hdisj1 : Disjoint ({x} : Finset (Fin n))
        (Finset.univ.filter (fun y ↦ x < y) ∪ Finset.univ.filter (fun y ↦ y < x)) := by
      rw [Finset.disjoint_left]
      intro y hy
      simp only [Finset.mem_singleton] at hy
      subst hy
      simp
    have hdisj2 : Disjoint (Finset.univ.filter (fun y ↦ x < y))
        (Finset.univ.filter (fun y ↦ y < x)) := by
      rw [Finset.disjoint_left]
      intro y h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact lt_asymm h1 h2
    let F : Fin n → ℝ := fun y ↦ ∑ i : Fin n, ∑ j : Fin n, term x y i j
    change ∑ y ∈ Finset.univ, F y =
      F x + ∑ y ∈ Finset.univ.filter (fun y ↦ x < y), F y +
        ∑ y ∈ Finset.univ.filter (fun y ↦ y < x), F y
    conv_lhs => rw [hunion]
    rw [Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton]
    ring
  have hdiag :
      (∑ x : Fin n, ∑ i : Fin n, ∑ j : Fin n, term x x i j) =
        ∑ x : Fin n, ∑ i : Fin n, boolToReal (a (x, i)) * (w₀ - I.flow x x * I.dist i i) := by
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hji ↦ hvanish_row x i j hji.symm) (by simp)]
    dsimp only [term]
    rw [boolToReal_mul_self]
  have hswap :
      (∑ x : Fin n, ∑ y ∈ Finset.univ.filter (fun y ↦ y < x),
        ∑ i : Fin n, ∑ j : Fin n, term x y i j) =
      ∑ x : Fin n, ∑ y ∈ Finset.univ.filter (fun y ↦ x < y),
        ∑ i : Fin n, ∑ j : Fin n, term y x j i := by
    calc
      (∑ x : Fin n, ∑ y ∈ Finset.univ.filter (fun y ↦ y < x),
          ∑ i : Fin n, ∑ j : Fin n, term x y i j)
        = ∑ x : Fin n, ∑ y : Fin n,
            if y < x then ∑ i : Fin n, ∑ j : Fin n, term x y i j else 0 := by
          refine Finset.sum_congr rfl fun x _ ↦ by rw [Finset.sum_filter]
      _ = ∑ y : Fin n, ∑ x : Fin n,
            if y < x then ∑ i : Fin n, ∑ j : Fin n, term x y i j else 0 := Finset.sum_comm
      _ = ∑ x : Fin n, ∑ y : Fin n,
            if x < y then ∑ i : Fin n, ∑ j : Fin n, term y x j i else 0 := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          split_ifs
          · exact Finset.sum_comm
          · rfl
      _ = ∑ x : Fin n, ∑ y ∈ Finset.univ.filter (fun y ↦ x < y),
            ∑ i : Fin n, ∑ j : Fin n, term y x j i := by
          refine Finset.sum_congr rfl fun x _ ↦ by rw [Finset.sum_filter]
  have hoff :
      (∑ x : Fin n, ∑ y ∈ Finset.univ.filter (fun y ↦ x < y),
          ∑ i : Fin n, ∑ j : Fin n, term x y i j) +
      (∑ x : Fin n, ∑ y ∈ Finset.univ.filter (fun y ↦ y < x),
          ∑ i : Fin n, ∑ j : Fin n, term x y i j) =
      ∑ x : Fin n, ∑ y ∈ Finset.univ.filter (fun y ↦ x < y),
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i),
          boolToReal (a (x, i)) * boolToReal (a (y, j)) *
            (2 * w₀ - I.flow x y * I.dist i j - I.flow y x * I.dist j i) := by
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hxy : x ≠ y := ne_of_lt (Finset.mem_filter.mp hy).2
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : j = i
    · subst hij
      rw [hvanish_col x y j hxy, hvanish_col y x j hxy.symm]
      simp
    · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte, term]
      ring
  rw [hsplit, add_assoc, hdiag, hoff]
  rfl

/-- On any permutation matrix `Π`, the initial `n²`-variable weight equals `n² * w₀ - C(Π)`
(correcting the constant `(n(n+1)/2) * w₀` written at `main.tex:642`). -/
theorem initialQAPWeight_perm {n : ℕ} (I : QAPInstance n) (w₀ : ℝ) (π : Equiv.Perm (Fin n)) :
    initialQAPWeight I w₀ (permToAssignment π) = (n : ℝ) ^ 2 * w₀ - qapCost I π := by
  rw [initialQAPWeight_eq_full_sum I w₀ (permToAssignment_isPartialPerm π)]
  have hsep :
      (∑ x : Fin n, ∑ y : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          boolToReal (permToAssignment π (x, i)) * boolToReal (permToAssignment π (y, j)) *
            (w₀ - I.flow x y * I.dist i j)) =
      (∑ x : Fin n, ∑ y : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          boolToReal (permToAssignment π (x, i)) * boolToReal (permToAssignment π (y, j)) * w₀) -
      qapCost I π := by
    rw [qapCost_eq_four_sum]
    have hcongr : ∀ x y i j : Fin n,
        boolToReal (permToAssignment π (x, i)) * boolToReal (permToAssignment π (y, j)) *
            (w₀ - I.flow x y * I.dist i j) =
        boolToReal (permToAssignment π (x, i)) * boolToReal (permToAssignment π (y, j)) * w₀ -
        I.flow x y * I.dist i j * permIndicator π x i * permIndicator π y j := by
      intro x y i j
      rw [boolToReal_permToAssignment, boolToReal_permToAssignment]
      ring
    simp only [hcongr, Finset.sum_sub_distrib]
  rw [hsep]
  have hcount :
      (∑ x : Fin n, ∑ y : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          boolToReal (permToAssignment π (x, i)) * boolToReal (permToAssignment π (y, j)) * w₀) =
        (n : ℝ) ^ 2 * w₀ := by
    have hinner : ∀ x y : Fin n,
        (∑ i : Fin n, ∑ j : Fin n,
            boolToReal (permToAssignment π (x, i)) * boolToReal (permToAssignment π (y, j)) * w₀) =
          w₀ := by
      intro x y
      simp only [boolToReal_permToAssignment, permIndicator_apply]
      simp
    simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hcount]

/-- When `w₀ > f_{xy} d_{ij}` for all `x, y, i, j`, every optimal solution of the initial
`n²`-variable CBOP is a permutation matrix, and `permToAssignment π` is optimal if and only if
`π` minimizes `qapCost I` (Section 4.1, `main.tex:642`). -/
theorem initialQAPCBOP_optimal_iff {n : ℕ} (I : QAPInstance n) {w₀ : ℝ}
    (hw₀ : ∀ x y i j : Fin n, I.flow x y * I.dist i j < w₀) :
    (∀ a : Fin n × Fin n → Bool, IsOptimalCBOP (initialQAPCBOP I w₀) a →
      ∃ π : Equiv.Perm (Fin n), permToAssignment π = a) ∧
    (∀ π : Equiv.Perm (Fin n),
      IsOptimalCBOP (initialQAPCBOP I w₀) (permToAssignment π) ↔ IsOptimalQAP I π) := by
  classical
  have hperm_of_opt :
      ∀ a : Fin n × Fin n → Bool, IsOptimalCBOP (initialQAPCBOP I w₀) a →
        a ∈ (canonicalQAPCBOP I).valid := by
    intro a hopt_a
    obtain ⟨ha_part, ha_max⟩ := isOptimalCBOP_iff.mp hopt_a
    -- If some row had sum 0, some column must also have sum 0, allowing a strict weight increase.
    have hrow_eq_col :
        (∑ x : Fin n, ∑ i : Fin n, boolToNat (a (x, i))) =
          ∑ i : Fin n, ∑ x : Fin n, boolToNat (a (x, i)) := Finset.sum_comm
    have hall_rows : ∀ x : Fin n, ∑ i : Fin n, boolToNat (a (x, i)) = 1 := by
      intro x₀
      by_contra hne1
      have hx0 : ∑ i : Fin n, boolToNat (a (x₀, i)) = 0 := by
        have := ha_part.1 x₀; omega
      have htot_lt : ∑ x : Fin n, ∑ i : Fin n, boolToNat (a (x, i)) < n := by
        have hlt_x0 : ∑ i : Fin n, boolToNat (a (x₀, i)) < 1 := by omega
        calc
          ∑ x : Fin n, ∑ i : Fin n, boolToNat (a (x, i))
            < ∑ _x : Fin n, (1 : ℕ) :=
              Finset.sum_lt_sum (fun x _ ↦ ha_part.1 x) ⟨x₀, Finset.mem_univ x₀, hlt_x0⟩
          _ = n := by simp
      have hex_col : ∃ i₀ : Fin n, ∑ x : Fin n, boolToNat (a (x, i₀)) = 0 := by
        by_contra hall
        push Not at hall
        have hge : n ≤ ∑ i : Fin n, ∑ x : Fin n, boolToNat (a (x, i)) := by
          calc
            n = ∑ _i : Fin n, (1 : ℕ) := by simp
            _ ≤ ∑ i : Fin n, ∑ x : Fin n, boolToNat (a (x, i)) :=
              Finset.sum_le_sum fun i _ ↦ by
                have := hall i; omega
        omega
      obtain ⟨i₀, hi0⟩ := hex_col
      let a' : Fin n × Fin n → Bool := fun p ↦ if p = (x₀, i₀) then true else a p
      have hrow_zero : ∀ i : Fin n, a (x₀, i) = false := by
        intro i
        cases hval : a (x₀, i)
        · rfl
        · have hpos : 1 ≤ ∑ j : Fin n, boolToNat (a (x₀, j)) := by
            calc
              1 = boolToNat (a (x₀, i)) := by simp [hval]
              _ ≤ ∑ j : Fin n, boolToNat (a (x₀, j)) :=
                Finset.single_le_sum (f := fun j ↦ boolToNat (a (x₀, j)))
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          omega
      have hcol_zero : ∀ x : Fin n, a (x, i₀) = false := by
        intro x
        cases hval : a (x, i₀)
        · rfl
        · have hpos : 1 ≤ ∑ y : Fin n, boolToNat (a (y, i₀)) := by
            calc
              1 = boolToNat (a (x, i₀)) := by simp [hval]
              _ ≤ ∑ y : Fin n, boolToNat (a (y, i₀)) :=
                Finset.single_le_sum (f := fun y ↦ boolToNat (a (y, i₀)))
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x)
          omega
      have ha'_part : IsPartialPerm a' := by
        refine ⟨fun x ↦ ?_, fun i ↦ ?_⟩
        · by_cases hx : x = x₀
          · subst hx
            have hsum1 : ∑ i : Fin n, boolToNat (a' (x, i)) = 1 := by
              rw [Finset.sum_eq_single i₀]
              · simp [a']
              · intro j _ hji
                simp [a', hji, hrow_zero j]
              · simp
            omega
          · have hsame : ∑ i : Fin n, boolToNat (a' (x, i)) =
                ∑ i : Fin n, boolToNat (a (x, i)) :=
              Finset.sum_congr rfl fun i _ ↦ by simp [a', hx]
            rw [hsame]; exact ha_part.1 x
        · by_cases hi : i = i₀
          · subst hi
            have hsum1 : ∑ x : Fin n, boolToNat (a' (x, i)) = 1 := by
              rw [Finset.sum_eq_single x₀]
              · simp [a']
              · intro y _ hyx
                simp [a', hyx, hcol_zero y]
              · simp
            omega
          · have hsame : ∑ x : Fin n, boolToNat (a' (x, i)) =
                ∑ x : Fin n, boolToNat (a (x, i)) :=
              Finset.sum_congr rfl fun x _ ↦ by simp [a', hi]
            rw [hsame]; exact ha_part.2 i
      have hle_wt := ha_max a' ha'_part
      dsimp only [initialQAPCBOP] at hle_wt
      rw [initialQAPWeight_eq_full_sum I w₀ ha_part,
        initialQAPWeight_eq_full_sum I w₀ ha'_part] at hle_wt
      have hterm_le : ∀ x y i j : Fin n,
          boolToReal (a (x, i)) * boolToReal (a (y, j)) * (w₀ - I.flow x y * I.dist i j) ≤
          boolToReal (a' (x, i)) * boolToReal (a' (y, j)) * (w₀ - I.flow x y * I.dist i j) := by
        intro x y i j
        have hpos : 0 < w₀ - I.flow x y * I.dist i j := sub_pos.mpr (hw₀ x y i j)
        have hle1 : boolToReal (a (x, i)) ≤ boolToReal (a' (x, i)) := by
          dsimp only [a']; split_ifs <;> cases a (x, i) <;> norm_num
        have hle2 : boolToReal (a (y, j)) ≤ boolToReal (a' (y, j)) := by
          dsimp only [a']; split_ifs <;> cases a (y, j) <;> norm_num
        have hn1 : 0 ≤ boolToReal (a (y, j)) := by cases a (y, j) <;> norm_num
        have hn2 : 0 ≤ boolToReal (a' (x, i)) := by cases a' (x, i) <;> norm_num
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hle1 hle2 hn1 hn2) hpos.le
      have hstrict :
          (∑ x : Fin n, ∑ y : Fin n, ∑ i : Fin n, ∑ j : Fin n,
              boolToReal (a (x, i)) * boolToReal (a (y, j)) *
                (w₀ - I.flow x y * I.dist i j)) <
          (∑ x : Fin n, ∑ y : Fin n, ∑ i : Fin n, ∑ j : Fin n,
              boolToReal (a' (x, i)) * boolToReal (a' (y, j)) *
                (w₀ - I.flow x y * I.dist i j)) := by
        refine Finset.sum_lt_sum (fun x _ ↦ Finset.sum_le_sum fun y _ ↦
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm_le x y i j)
          ⟨x₀, Finset.mem_univ x₀, ?_⟩
        refine Finset.sum_lt_sum (fun y _ ↦ Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun j _ ↦ hterm_le x₀ y i j)
          ⟨x₀, Finset.mem_univ x₀, ?_⟩
        refine Finset.sum_lt_sum (fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm_le x₀ x₀ i j)
          ⟨i₀, Finset.mem_univ i₀, ?_⟩
        refine Finset.sum_lt_sum (fun j _ ↦ hterm_le x₀ x₀ i₀ j) ⟨i₀, Finset.mem_univ i₀, ?_⟩
        simp only [a', ↓reduceIte, hrow_zero i₀, boolToReal_false, boolToReal_true,
          mul_zero, zero_mul, one_mul]
        exact sub_pos.mpr (hw₀ x₀ x₀ i₀ i₀)
      linarith
    have hall_cols : ∀ i : Fin n, ∑ x : Fin n, boolToNat (a (x, i)) = 1 := by
      have hsum_n : ∑ i : Fin n, ∑ x : Fin n, boolToNat (a (x, i)) = n := by
        rw [← hrow_eq_col]
        simp [hall_rows]
      intro i₀
      by_contra hne1
      have hlt : ∑ x : Fin n, boolToNat (a (x, i₀)) < 1 := by
        have := ha_part.2 i₀; omega
      have hlt_sum : ∑ i : Fin n, ∑ x : Fin n, boolToNat (a (x, i)) < n := by
        calc
          ∑ i : Fin n, ∑ x : Fin n, boolToNat (a (x, i))
            < ∑ _i : Fin n, (1 : ℕ) :=
              Finset.sum_lt_sum (fun i _ ↦ ha_part.2 i) ⟨i₀, Finset.mem_univ i₀, hlt⟩
          _ = n := by simp
      omega
    exact mem_canonicalQAPCBOP_valid_iff.mpr ⟨hall_rows, hall_cols⟩
  constructor
  · intro a hopt
    obtain ⟨π, hπ, _⟩ := exists_perm_of_mem_canonicalQAPCBOP (hperm_of_opt a hopt)
    exact ⟨π, hπ⟩
  · intro π
    constructor
    · intro hopt
      rw [isOptimalQAP_iff]
      intro σ
      have hle := (isOptimalCBOP_iff.mp hopt).2 (permToAssignment σ)
        (permToAssignment_isPartialPerm σ)
      dsimp only [initialQAPCBOP] at hle
      rw [initialQAPWeight_perm, initialQAPWeight_perm] at hle
      linarith
    · intro hopt
      rw [isOptimalQAP_iff] at hopt
      refine isOptimalCBOP_iff.mpr ⟨permToAssignment_isPartialPerm π, fun a ha ↦ ?_⟩
      -- Every partial perm is bounded above by the maximum over `initialQAPCBOP I w₀`,
      -- which is achieved by some permutation `σ`.
      have hfin : (Finset.univ.filter fun b : Fin n × Fin n → Bool ↦ IsPartialPerm b).Nonempty :=
        ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
      obtain ⟨b, hb_mem, hb_max⟩ :=
        (Finset.univ.filter fun b : Fin n × Fin n → Bool ↦ IsPartialPerm b).exists_max_image
          (initialQAPWeight I w₀) hfin
      have hb_opt : IsOptimalCBOP (initialQAPCBOP I w₀) b :=
        isOptimalCBOP_iff.mpr ⟨(Finset.mem_filter.mp hb_mem).2, fun y hy ↦
          hb_max y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)⟩
      obtain ⟨σ, rfl, _⟩ := exists_perm_of_mem_canonicalQAPCBOP (hperm_of_opt b hb_opt)
      have ha_le_b : initialQAPWeight I w₀ a ≤ initialQAPWeight I w₀ (permToAssignment σ) :=
        hb_max a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)
      dsimp only [initialQAPCBOP]
      rw [initialQAPWeight_perm] at ha_le_b ⊢
      linarith [hopt σ]

/-- **Public disproof of the prose constant `n(n + 1)/2` at `main.tex:642`**: for the `2 × 2`
identity permutation matrix, `∑_{x,y,i,j} π_{xi} π_{yj} = 4 ≠ 3 = 2 · (2 + 1) / 2`, and on the
zero `2 × 2` QAP instance with `w₀ = 1` the weight is `4 ≠ 3`. -/
theorem initial_qap_constant_disproof :
    let π : Equiv.Perm (Fin 2) := 1
    let I : QAPInstance 2 := ⟨0, 0⟩
    (∑ x : Fin 2, ∑ y : Fin 2, ∑ i : Fin 2, ∑ j : Fin 2,
      permIndicator π x i * permIndicator π y j) = 4 ∧
    initialQAPWeight I 1 (permToAssignment π) = 4 ∧
    (4 : ℝ) ≠ ((2 : ℝ) * (2 + 1) / 2) := by
  refine ⟨?_, ?_, by norm_num⟩
  · simp [permIndicator_apply, Fin.sum_univ_two]
    norm_num
  · rw [initialQAPWeight_perm]
    simp [qapCost_eq_sum]
    norm_num

/-! ### Section 4.2: Reduced `(n - 1)²`-Variable QAP Formulation -/

/-- Constraints `C'_{xn}`, `C'_{ni}`, `C'_{nn}` of the reduced `(n - 1)²`-variable QAP CBOP
(with `n = m + 1`; Section 4.2, `main.tex:718-723`). -/
@[expose]
def IsValidReducedQAP {m : ℕ} (b : Fin m × Fin m → Bool) : Prop :=
  (∀ x : Fin m, ∑ i : Fin m, boolToNat (b (x, i)) ≤ 1) ∧
  (∀ i : Fin m, ∑ x : Fin m, boolToNat (b (x, i)) ≤ 1) ∧
  m - 1 ≤ ∑ x : Fin m, ∑ i : Fin m, boolToNat (b (x, i))

theorem IsValidReducedQAP.toIsPartialPerm {m : ℕ} {b : Fin m × Fin m → Bool}
    (hb : IsValidReducedQAP b) : IsPartialPerm b :=
  ⟨hb.1, hb.2.1⟩

/-- Restriction of a permutation `π : Equiv.Perm (Fin (m + 1))` to its top-left `m × m` block
`Π|_{n-1}` (Section 4.2, `main.tex:691`). -/
@[expose]
def restrictPerm {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) : Fin m × Fin m → Bool :=
  fun p ↦ decide (π p.1.castSucc = p.2.castSucc)

/-- Implicit extension of a reduced `m × m` binary matrix to a full `(m + 1) × (m + 1)` real matrix
via Equations (4.1)–(4.3) (`main.tex:692-699`). -/
def extendReducedReal {m : ℕ} (b : Fin m × Fin m → Bool) :
    Fin (m + 1) → Fin (m + 1) → ℝ := fun u p ↦
  Fin.lastCases
    (Fin.lastCases
      ((1 - (m : ℝ)) + ∑ x : Fin m, ∑ i : Fin m, boolToReal (b (x, i)))
      (fun i ↦ 1 - ∑ x : Fin m, boolToReal (b (x, i))) p)
    (fun x ↦ Fin.lastCases
      (1 - ∑ i : Fin m, boolToReal (b (x, i)))
      (fun i ↦ boolToReal (b (x, i))) p)
    u

/-- Boolean version of the Equations (4.1)–(4.3) extension mapping `(Fin m × Fin m → Bool)` to
`(Fin (m + 1) × Fin (m + 1) → Bool)`. -/
@[expose]
def extendReducedBool {m : ℕ} (b : Fin m × Fin m → Bool) :
    Fin (m + 1) × Fin (m + 1) → Bool := fun up ↦
  Fin.lastCases
    (Fin.lastCases
      (decide (∑ x : Fin m, ∑ i : Fin m, boolToNat (b (x, i)) = m))
      (fun i ↦ decide (∑ x : Fin m, boolToNat (b (x, i)) = 0)) up.2)
    (fun x ↦ Fin.lastCases
      (decide (∑ i : Fin m, boolToNat (b (x, i)) = 0))
      (fun i ↦ b (x, i)) up.2)
    up.1

theorem restrictPerm_apply {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) (x i : Fin m) :
    restrictPerm π (x, i) = decide (π x.castSucc = i.castSucc) := rfl

@[simp] theorem extendReducedBool_castSucc {m : ℕ} (b : Fin m × Fin m → Bool) (x i : Fin m) :
    extendReducedBool b (x.castSucc, i.castSucc) = b (x, i) := by
  simp [extendReducedBool]

private theorem perm_reduced_block_sums {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) :
    (∀ x : Fin (m + 1), ∑ i : Fin (m + 1), boolToNat (permToAssignment π (x, i)) = 1) ∧
    (∀ i : Fin (m + 1), ∑ x : Fin (m + 1), boolToNat (permToAssignment π (x, i)) = 1) ∧
    (∀ x i : Fin m, restrictPerm π (x, i) = permToAssignment π (x.castSucc, i.castSucc)) ∧
    ((∑ x : Fin m, ∑ i : Fin m, boolToNat (restrictPerm π (x, i))) +
      (∑ x : Fin m, boolToNat (permToAssignment π (x.castSucc, Fin.last m))) +
      (∑ i : Fin m, boolToNat (permToAssignment π (Fin.last m, i.castSucc))) +
      boolToNat (permToAssignment π (Fin.last m, Fin.last m)) = m + 1) := by
  have hfull := mem_canonicalQAPCBOP_valid_iff.mp
    (permToAssignment_mem_canonicalQAPCBOP (⟨0, 0⟩ : QAPInstance (m + 1)) π)
  have hrestr : ∀ (x i : Fin m),
      restrictPerm π (x, i) = permToAssignment π (x.castSucc, i.castSucc) := fun x i ↦ by
    rw [permToAssignment_apply]; rfl
  refine ⟨hfull.1, hfull.2, hrestr, ?_⟩
  have htot :
      (∑ x : Fin (m + 1), ∑ i : Fin (m + 1), boolToNat (permToAssignment π (x, i))) = m + 1 := by
    simp [hfull.1]
  rw [Fin.sum_univ_castSucc] at htot
  have hsplit :
      (∑ x : Fin m, ∑ i : Fin (m + 1), boolToNat (permToAssignment π (x.castSucc, i))) =
        (∑ x : Fin m, ∑ i : Fin m, boolToNat (restrictPerm π (x, i))) +
        (∑ x : Fin m, boolToNat (permToAssignment π (x.castSucc, Fin.last m))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Fin.sum_univ_castSucc]; simp only [hrestr]
  rw [hsplit, Fin.sum_univ_castSucc] at htot
  omega

theorem restrictPerm_valid {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) :
    IsValidReducedQAP (restrictPerm π) := by
  obtain ⟨hrow_full, hcol_full, hrestr, htot⟩ := perm_reduced_block_sums π
  have hrow : ∀ x : Fin m, ∑ i : Fin m, boolToNat (restrictPerm π (x, i)) ≤ 1 := fun x ↦ by
    have hx := hrow_full x.castSucc
    rw [Fin.sum_univ_castSucc] at hx
    simp only [← hrestr] at hx; omega
  have hcol : ∀ i : Fin m, ∑ x : Fin m, boolToNat (restrictPerm π (x, i)) ≤ 1 := fun i ↦ by
    have hi := hcol_full i.castSucc
    rw [Fin.sum_univ_castSucc] at hi
    simp only [← hrestr] at hi; omega
  have hlr := hrow_full (Fin.last m); rw [Fin.sum_univ_castSucc] at hlr
  have hlc := hcol_full (Fin.last m); rw [Fin.sum_univ_castSucc] at hlc
  exact ⟨hrow, hcol, by omega⟩

theorem extendReducedBool_restrictPerm {m : ℕ} (π : Equiv.Perm (Fin (m + 1))) :
    extendReducedBool (restrictPerm π) = permToAssignment π := by
  obtain ⟨hrow_full, hcol_full, hrestr, htot⟩ := perm_reduced_block_sums π
  ext ⟨u, p⟩
  refine Fin.lastCases ?_ (fun x ↦ ?_) u
  · refine Fin.lastCases ?_ (fun i ↦ ?_) p
    · -- `(last m, last m)`
      simp only [extendReducedBool, Fin.lastCases_last, permToAssignment_apply]
      have hlr := hrow_full (Fin.last m); rw [Fin.sum_univ_castSucc] at hlr
      have hlc := hcol_full (Fin.last m); rw [Fin.sum_univ_castSucc] at hlc
      by_cases hll : π (Fin.last m) = Fin.last m
      · have hb : boolToNat (permToAssignment π (Fin.last m, Fin.last m)) = 1 := by
          simp [permToAssignment_apply, hll]
        have hsum_m : ∑ x : Fin m, ∑ i : Fin m, boolToNat (restrictPerm π (x, i)) = m := by omega
        simp [hll, hsum_m]
      · have hb : boolToNat (permToAssignment π (Fin.last m, Fin.last m)) = 0 := by
          simp [permToAssignment_apply, hll]
        have hsum_ne : ∑ x : Fin m, ∑ i : Fin m, boolToNat (restrictPerm π (x, i)) ≠ m := by omega
        simp [hll, hsum_ne]
    · -- `(last m, i.castSucc)`
      simp only [extendReducedBool, Fin.lastCases_last, Fin.lastCases_castSucc,
        permToAssignment_apply]
      have hi := hcol_full i.castSucc
      rw [Fin.sum_univ_castSucc] at hi
      simp only [← hrestr] at hi
      by_cases h : π (Fin.last m) = i.castSucc
      · have hb : boolToNat (permToAssignment π (Fin.last m, i.castSucc)) = 1 := by
          simp [permToAssignment_apply, h]
        have h0 : ∑ x : Fin m, boolToNat (restrictPerm π (x, i)) = 0 := by omega
        simp [h, h0]
      · have hb : boolToNat (permToAssignment π (Fin.last m, i.castSucc)) = 0 := by
          simp [permToAssignment_apply, h]
        have h1 : ∑ x : Fin m, boolToNat (restrictPerm π (x, i)) ≠ 0 := by omega
        simp [h, h1]
  · refine Fin.lastCases ?_ (fun i ↦ ?_) p
    · -- `(x.castSucc, last m)`
      simp only [extendReducedBool, Fin.lastCases_castSucc, Fin.lastCases_last,
        permToAssignment_apply]
      have hx := hrow_full x.castSucc
      rw [Fin.sum_univ_castSucc] at hx
      simp only [← hrestr] at hx
      by_cases h : π x.castSucc = Fin.last m
      · have hb : boolToNat (permToAssignment π (x.castSucc, Fin.last m)) = 1 := by
          simp [permToAssignment_apply, h]
        have h0 : ∑ i : Fin m, boolToNat (restrictPerm π (x, i)) = 0 := by omega
        simp [h, h0]
      · have hb : boolToNat (permToAssignment π (x.castSucc, Fin.last m)) = 0 := by
          simp [permToAssignment_apply, h]
        have h1 : ∑ i : Fin m, boolToNat (restrictPerm π (x, i)) ≠ 0 := by omega
        simp [h, h1]
    · -- `(x.castSucc, i.castSucc)`
      simp [extendReducedBool, restrictPerm, permToAssignment_apply]

theorem extendReducedBool_mem_canonical {m : ℕ} (I : QAPInstance (m + 1))
    {b : Fin m × Fin m → Bool} (hb : IsValidReducedQAP b) :
    extendReducedBool b ∈ (canonicalQAPCBOP I).valid := by
  have htot_le : ∑ x : Fin m, ∑ i : Fin m, boolToNat (b (x, i)) ≤ m := by
    calc
      ∑ x : Fin m, ∑ i : Fin m, boolToNat (b (x, i))
        ≤ ∑ _x : Fin m, (1 : ℕ) := Finset.sum_le_sum fun x _ ↦ hb.1 x
      _ = m := by simp
  have hrow_sum : ∀ x : Fin m,
      (∑ i : Fin m, boolToNat (b (x, i))) +
        boolToNat (decide (∑ i : Fin m, boolToNat (b (x, i)) = 0)) = 1 := by
    intro x
    have hx := hb.1 x
    by_cases h0 : ∑ i : Fin m, boolToNat (b (x, i)) = 0
    · simp [h0]
    · simp only [h0, decide_false, boolToNat_false, add_zero]; omega
  have hcol_sum : ∀ i : Fin m,
      (∑ x : Fin m, boolToNat (b (x, i))) +
        boolToNat (decide (∑ x : Fin m, boolToNat (b (x, i)) = 0)) = 1 := by
    intro i
    have hi := hb.2.1 i
    by_cases h0 : ∑ x : Fin m, boolToNat (b (x, i)) = 0
    · simp [h0]
    · simp only [h0, decide_false, boolToNat_false, add_zero]; omega
  refine mem_canonicalQAPCBOP_valid_iff.mpr ⟨fun u ↦ ?_, fun p ↦ ?_⟩
  · refine Fin.lastCases ?_ (fun x ↦ ?_) u
    · rw [Fin.sum_univ_castSucc]
      simp only [extendReducedBool, Fin.lastCases_last, Fin.lastCases_castSucc]
      have hsum_zero_cols :
          (∑ i : Fin m, boolToNat (decide (∑ x : Fin m, boolToNat (b (x, i)) = 0))) +
            (∑ x : Fin m, ∑ i : Fin m, boolToNat (b (x, i))) = m := by
        rw [Finset.sum_comm, ← Finset.sum_add_distrib]
        have h1 : ∀ i : Fin m,
            boolToNat (decide (∑ x : Fin m, boolToNat (b (x, i)) = 0)) +
              ∑ x : Fin m, boolToNat (b (x, i)) = 1 := fun i ↦ by
          rw [add_comm]; exact hcol_sum i
        rw [Finset.sum_congr rfl fun i _ ↦ h1 i]
        simp
      have hge := hb.2.2
      by_cases hm : ∑ x : Fin m, ∑ i : Fin m, boolToNat (b (x, i)) = m
      · simp only [hm, decide_true, boolToNat_true]; omega
      · simp only [hm, decide_false, boolToNat_false, add_zero]; omega
    · rw [Fin.sum_univ_castSucc]
      simp only [extendReducedBool, Fin.lastCases_castSucc, Fin.lastCases_last]
      exact hrow_sum x
  · refine Fin.lastCases ?_ (fun i ↦ ?_) p
    · rw [Fin.sum_univ_castSucc]
      simp only [extendReducedBool, Fin.lastCases_last, Fin.lastCases_castSucc]
      have hsum_zero_rows :
          (∑ x : Fin m, boolToNat (decide (∑ i : Fin m, boolToNat (b (x, i)) = 0))) +
            (∑ x : Fin m, ∑ i : Fin m, boolToNat (b (x, i))) = m := by
        rw [← Finset.sum_add_distrib]
        have h1 : ∀ x : Fin m,
            boolToNat (decide (∑ i : Fin m, boolToNat (b (x, i)) = 0)) +
              ∑ i : Fin m, boolToNat (b (x, i)) = 1 := fun x ↦ by
          rw [add_comm]; exact hrow_sum x
        rw [Finset.sum_congr rfl fun x _ ↦ h1 x]
        simp
      have hge := hb.2.2
      by_cases hm : ∑ x : Fin m, ∑ i : Fin m, boolToNat (b (x, i)) = m
      · simp only [hm, decide_true, boolToNat_true]; omega
      · simp only [hm, decide_false, boolToNat_false, add_zero]; omega
    · rw [Fin.sum_univ_castSucc]
      simp only [extendReducedBool, Fin.lastCases_castSucc, Fin.lastCases_last]
      exact hcol_sum i

/-- Every valid reduced `m × m` binary matrix corresponds to a unique permutation of `Fin (m + 1)`.
-/
theorem exists_unique_perm_of_isValidReducedQAP {m : ℕ} {b : Fin m × Fin m → Bool}
    (hb : IsValidReducedQAP b) :
    ∃! π : Equiv.Perm (Fin (m + 1)), restrictPerm π = b := by
  have hmem := extendReducedBool_mem_canonical (⟨0, 0⟩ : QAPInstance (m + 1)) hb
  obtain ⟨π, hπ, huniq⟩ := exists_perm_of_mem_canonicalQAPCBOP hmem
  refine ⟨π, ?_, fun σ hσ ↦ ?_⟩
  · ext ⟨x, i⟩
    have hval := congrFun hπ (x.castSucc, i.castSucc)
    simpa [restrictPerm, permToAssignment_apply, extendReducedBool] using hval
  · apply huniq
    rw [← extendReducedBool_restrictPerm σ, hσ]

/-- Centered flow entries `f'_{xy} = f_{xy} - f_{xn} - f_{ny} + f_{nn}` (`main.tex:702`). -/
@[expose]
def reducedFlow {m : ℕ} (I : QAPInstance (m + 1)) (x y : Fin (m + 1)) : ℝ :=
  I.flow x y - I.flow x (Fin.last m) - I.flow (Fin.last m) y + I.flow (Fin.last m) (Fin.last m)

theorem reducedFlow_eq_sub {m : ℕ} (I : QAPInstance (m + 1)) (x y : Fin (m + 1)) :
    reducedFlow I x y =
      I.flow x y - I.flow x (Fin.last m) - I.flow (Fin.last m) y +
        I.flow (Fin.last m) (Fin.last m) := rfl

/-- Centered distance entries `d'_{ij} = d_{ij} - d_{in} - d_{nj} + d_{nn}` (`main.tex:702`). -/
@[expose]
def reducedDist {m : ℕ} (I : QAPInstance (m + 1)) (i j : Fin (m + 1)) : ℝ :=
  I.dist i j - I.dist i (Fin.last m) - I.dist (Fin.last m) j + I.dist (Fin.last m) (Fin.last m)

theorem reducedDist_eq_sub {m : ℕ} (I : QAPInstance (m + 1)) (i j : Fin (m + 1)) :
    reducedDist I i j =
      I.dist i j - I.dist i (Fin.last m) - I.dist (Fin.last m) j +
        I.dist (Fin.last m) (Fin.last m) := rfl

/-- Exact repaired linear weight coefficient `w_{xi}` for `x, i ∈ Fin m` (correcting
`-2 f'_{xx} d'_{ii}`, `f_{xm} - f_{xn}`, and `f_{mx} - f_{nx}` at `main.tex:704-708`). -/
@[expose]
def reducedLinearWeight {m : ℕ} (I : QAPInstance (m + 1)) (x i : Fin m) : ℝ :=
  - reducedFlow I x.castSucc x.castSucc * reducedDist I i.castSucc i.castSucc +
  ∑ k : Fin (m + 1),
    (reducedFlow I x.castSucc k * reducedDist I i.castSucc k -
      (I.flow x.castSucc k - I.flow (Fin.last m) k) *
        (I.dist i.castSucc k - I.dist (Fin.last m) k) +
     reducedFlow I k x.castSucc * reducedDist I k i.castSucc -
      (I.flow k x.castSucc - I.flow k (Fin.last m)) *
        (I.dist k i.castSucc - I.dist k (Fin.last m)))

theorem reducedLinearWeight_eq_sum {m : ℕ} (I : QAPInstance (m + 1)) (x i : Fin m) :
    reducedLinearWeight I x i =
      - reducedFlow I x.castSucc x.castSucc * reducedDist I i.castSucc i.castSucc +
      ∑ k : Fin (m + 1),
        (reducedFlow I x.castSucc k * reducedDist I i.castSucc k -
          (I.flow x.castSucc k - I.flow (Fin.last m) k) *
            (I.dist i.castSucc k - I.dist (Fin.last m) k) +
         reducedFlow I k x.castSucc * reducedDist I k i.castSucc -
          (I.flow k x.castSucc - I.flow k (Fin.last m)) *
            (I.dist k i.castSucc - I.dist k (Fin.last m))) := rfl

/-- Exact repaired quadratic weight coefficient `w_{xi, yj} = -(f'_{xy} d'_{ij} + f'_{yx} d'_{ji})`
(correcting `d'_{yj}` to `d'_{ij}` at `main.tex:711`). -/
@[expose]
def reducedQuadWeight {m : ℕ} (I : QAPInstance (m + 1)) (x i y j : Fin m) : ℝ :=
  -(reducedFlow I x.castSucc y.castSucc * reducedDist I i.castSucc j.castSucc +
    reducedFlow I y.castSucc x.castSucc * reducedDist I j.castSucc i.castSucc)

theorem reducedQuadWeight_eq_neg {m : ℕ} (I : QAPInstance (m + 1)) (x i y j : Fin m) :
    reducedQuadWeight I x i y j =
      -(reducedFlow I x.castSucc y.castSucc * reducedDist I i.castSucc j.castSucc +
        reducedFlow I y.castSucc x.castSucc * reducedDist I j.castSucc i.castSucc) := rfl

theorem reducedQuadWeight_symm {m : ℕ} (I : QAPInstance (m + 1)) (x i y j : Fin m) :
    reducedQuadWeight I x i y j = reducedQuadWeight I y j x i := by
  unfold reducedQuadWeight
  ring

/-- The reduced `(n - 1)²`-variable weight polynomial `w(Π|_{n-1})`
(Section 4.2, `main.tex:701`, `main.tex:725`). -/
@[expose]
def reducedQAPWeight {m : ℕ} (I : QAPInstance (m + 1)) (b : Fin m × Fin m → Bool) : ℝ :=
  (∑ x : Fin m, ∑ y ∈ Finset.univ.filter (fun y ↦ x < y),
    ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i),
      reducedQuadWeight I x i y j * boolToReal (b (x, i)) * boolToReal (b (y, j))) +
  (∑ x : Fin m, ∑ i : Fin m, reducedLinearWeight I x i * boolToReal (b (x, i)))

theorem reducedQAPWeight_eq_sum {m : ℕ} (I : QAPInstance (m + 1)) (b : Fin m × Fin m → Bool) :
    reducedQAPWeight I b =
      (∑ x : Fin m, ∑ y ∈ Finset.univ.filter (fun y ↦ x < y),
        ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i),
          reducedQuadWeight I x i y j * boolToReal (b (x, i)) * boolToReal (b (y, j))) +
      (∑ x : Fin m, ∑ i : Fin m, reducedLinearWeight I x i * boolToReal (b (x, i))) := rfl

/-- The reduced `(n - 1)²`-variable CBOP `P_I` (Section 4.2, `main.tex:715-726`). -/
@[expose, simps]
def reducedQAPCBOP {m : ℕ} (I : QAPInstance (m + 1)) : CBOP (Fin m × Fin m) where
  valid := {b | IsValidReducedQAP b}
  weight := reducedQAPWeight I

/-- Base matrix `Π⁽⁰⁾` of the affine parameterization of `(m + 1) × (m + 1)` permutation matrices
by their top-left `m × m` block. -/
private def piZero (m : ℕ) : Fin (m + 1) → Fin (m + 1) → ℝ := fun u p ↦
  Fin.lastCases
    (Fin.lastCases (1 - (m : ℝ)) (fun _ ↦ 1) p)
    (fun _ ↦ Fin.lastCases 1 (fun _ ↦ 0) p)
    u

/-- Rank-1 basis perturbation `E^{(x,i)}_{up} = (δ_{ux} - δ_{um})(δ_{pi} - δ_{pm})`. -/
private def basisE {m : ℕ} (x i : Fin m) (u p : Fin (m + 1)) : ℝ :=
  ((if u = x.castSucc then (1 : ℝ) else 0) - (if u = Fin.last m then 1 else 0)) *
  ((if p = i.castSucc then (1 : ℝ) else 0) - (if p = Fin.last m then 1 else 0))

/-- Bilinear QAP form `B(U, V) = ∑_{u,v,p,q} f_{uv} d_{pq} U_{up} V_{vq}`. -/
private def qapBilin {n : ℕ} (I : QAPInstance n) (U V : Fin n → Fin n → ℝ) : ℝ :=
  ∑ u : Fin n, ∑ v : Fin n, ∑ p : Fin n, ∑ q : Fin n,
    I.flow u v * I.dist p q * U u p * V v q

/-- Constant offset `w₀ = B(Π⁽⁰⁾, Π⁽⁰⁾)` in `w(Π|_{n-1}) = w₀ - C(Π)`. -/
def reducedQAPConstant {m : ℕ} (I : QAPInstance (m + 1)) : ℝ :=
  qapBilin I (piZero m) (piZero m)

private theorem permIndicator_eq_decomp {m : ℕ} (π : Equiv.Perm (Fin (m + 1)))
    (u p : Fin (m + 1)) :
    permIndicator π u p =
      piZero m u p +
        ∑ x : Fin m, ∑ i : Fin m, boolToReal (restrictPerm π (x, i)) * basisE x i u p := by
  obtain ⟨hrow_full, hcol_full, hrestr, htot⟩ := perm_reduced_block_sums π
  have hne_last : ∀ x : Fin m, Fin.last m ≠ x.castSucc := fun x ↦ (Fin.castSucc_ne_last x).symm
  refine Fin.lastCases ?_ (fun x₀ ↦ ?_) u
  · refine Fin.lastCases ?_ (fun i₀ ↦ ?_) p
    · -- `(last m, last m)`
      have hbasis : ∀ x i : Fin m, basisE x i (Fin.last m) (Fin.last m) = 1 := fun x i ↦ by
        simp [basisE, hne_last]
      simp only [piZero, Fin.lastCases_last, hbasis, mul_one]
      have hlr := hrow_full (Fin.last m); rw [Fin.sum_univ_castSucc] at hlr
      have hlc := hcol_full (Fin.last m); rw [Fin.sum_univ_castSucc] at hlc
      have hnat :
          boolToNat (permToAssignment π (Fin.last m, Fin.last m)) + m =
            1 + ∑ x : Fin m, ∑ i : Fin m, boolToNat (restrictPerm π (x, i)) := by omega
      have hreal :
          (boolToNat (permToAssignment π (Fin.last m, Fin.last m)) : ℝ) + (m : ℝ) =
            1 + ∑ x : Fin m, ∑ i : Fin m, (boolToNat (restrictPerm π (x, i)) : ℝ) := by
        exact_mod_cast hnat
      have hind : permIndicator π (Fin.last m) (Fin.last m) =
          boolToReal (permToAssignment π (Fin.last m, Fin.last m)) :=
        (boolToReal_permToAssignment π (Fin.last m) (Fin.last m)).symm
      simp only [boolToNat_cast_real] at hreal
      linarith
    · -- `(last m, i₀.castSucc)`
      have hbasis : ∀ x i : Fin m,
          basisE x i (Fin.last m) i₀.castSucc = if i = i₀ then -1 else 0 := fun x i ↦ by
        simp only [basisE, hne_last, Fin.castSucc_ne_last, ↓reduceIte, Fin.castSucc_inj]
        by_cases h : i₀ = i
        · subst h; simp
        · have h' : i ≠ i₀ := fun heq ↦ h heq.symm
          simp [h, h']
      simp only [piZero, Fin.lastCases_last, Fin.lastCases_castSucc, hbasis]
      have hsum :
          (∑ x : Fin m, ∑ i : Fin m,
              boolToReal (restrictPerm π (x, i)) * (if i = i₀ then (-1 : ℝ) else 0)) =
            - ∑ x : Fin m, boolToReal (restrictPerm π (x, i₀)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp
      rw [hsum]
      have hi := hcol_full i₀.castSucc
      rw [Fin.sum_univ_castSucc] at hi
      simp only [← hrestr] at hi
      have hreal :
          (∑ x : Fin m, (boolToNat (restrictPerm π (x, i₀)) : ℝ)) +
            (boolToNat (permToAssignment π (Fin.last m, i₀.castSucc)) : ℝ) = 1 := by
        exact_mod_cast hi
      have hind : permIndicator π (Fin.last m) i₀.castSucc =
          boolToReal (permToAssignment π (Fin.last m, i₀.castSucc)) :=
        (boolToReal_permToAssignment π (Fin.last m) i₀.castSucc).symm
      simp only [boolToNat_cast_real] at hreal
      linarith
  · refine Fin.lastCases ?_ (fun i₀ ↦ ?_) p
    · -- `(x₀.castSucc, last m)`
      have hbasis : ∀ x i : Fin m,
          basisE x i x₀.castSucc (Fin.last m) = if x = x₀ then -1 else 0 := fun x i ↦ by
        simp only [basisE, hne_last, Fin.castSucc_ne_last, ↓reduceIte, Fin.castSucc_inj]
        by_cases h : x₀ = x
        · subst h; simp
        · have h' : x ≠ x₀ := fun heq ↦ h heq.symm
          simp [h, h']
      simp only [piZero, Fin.lastCases_castSucc, Fin.lastCases_last, hbasis]
      have hsum :
          (∑ x : Fin m, ∑ i : Fin m,
              boolToReal (restrictPerm π (x, i)) * (if x = x₀ then (-1 : ℝ) else 0)) =
            - ∑ i : Fin m, boolToReal (restrictPerm π (x₀, i)) := by
        rw [Finset.sum_eq_single x₀]
        · rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by simp
        · intro x _ hne; simp [hne]
        · simp
      rw [hsum]
      have hx := hrow_full x₀.castSucc
      rw [Fin.sum_univ_castSucc] at hx
      simp only [← hrestr] at hx
      have hreal :
          (∑ i : Fin m, (boolToNat (restrictPerm π (x₀, i)) : ℝ)) +
            (boolToNat (permToAssignment π (x₀.castSucc, Fin.last m)) : ℝ) = 1 := by
        exact_mod_cast hx
      have hind : permIndicator π x₀.castSucc (Fin.last m) =
          boolToReal (permToAssignment π (x₀.castSucc, Fin.last m)) :=
        (boolToReal_permToAssignment π x₀.castSucc (Fin.last m)).symm
      simp only [boolToNat_cast_real] at hreal
      linarith
    · -- `(x₀.castSucc, i₀.castSucc)`
      have hbasis : ∀ x i : Fin m,
          basisE x i x₀.castSucc i₀.castSucc = if x = x₀ ∧ i = i₀ then 1 else 0 := fun x i ↦ by
        simp only [basisE, Fin.castSucc_ne_last, ↓reduceIte, Fin.castSucc_inj]
        by_cases hx : x₀ = x <;> by_cases hi : i₀ = i
        · subst hx; subst hi; simp
        · subst hx
          have hi' : i ≠ i₀ := fun h ↦ hi h.symm
          simp [hi, hi']
        · subst hi
          have hx' : x ≠ x₀ := fun h ↦ hx h.symm
          simp [hx, hx']
        · have hx' : x ≠ x₀ := fun h ↦ hx h.symm
          simp [hx, hx']
      simp only [piZero, Fin.lastCases_castSucc, hbasis, zero_add]
      rw [Finset.sum_eq_single x₀]
      · rw [Finset.sum_eq_single i₀]
        · simp [hrestr, boolToReal_permToAssignment]
        · intro i _ hi; simp [hi]
        · simp
      · intro x _ hx; simp [hx]
      · simp

private theorem qapBilin_basisE_basisE {m : ℕ} (I : QAPInstance (m + 1)) (x i y j : Fin m) :
    qapBilin I (basisE x i) (basisE y j) =
      reducedFlow I x.castSucc y.castSucc * reducedDist I i.castSucc j.castSucc := by
  unfold qapBilin basisE reducedFlow reducedDist
  have hfactor :
      (∑ u : Fin (m + 1), ∑ v : Fin (m + 1), ∑ p : Fin (m + 1), ∑ q : Fin (m + 1),
          I.flow u v * I.dist p q *
            (((if u = x.castSucc then (1 : ℝ) else 0) - (if u = Fin.last m then 1 else 0)) *
              ((if p = i.castSucc then (1 : ℝ) else 0) - (if p = Fin.last m then 1 else 0))) *
            (((if v = y.castSucc then (1 : ℝ) else 0) - (if v = Fin.last m then 1 else 0)) *
              ((if q = j.castSucc then (1 : ℝ) else 0) - (if q = Fin.last m then 1 else 0)))) =
      (∑ u : Fin (m + 1), ∑ v : Fin (m + 1),
          I.flow u v *
            ((if u = x.castSucc then (1 : ℝ) else 0) - (if u = Fin.last m then 1 else 0)) *
            ((if v = y.castSucc then (1 : ℝ) else 0) - (if v = Fin.last m then 1 else 0))) *
      (∑ p : Fin (m + 1), ∑ q : Fin (m + 1),
          I.dist p q *
            ((if p = i.castSucc then (1 : ℝ) else 0) - (if p = Fin.last m then 1 else 0)) *
            ((if q = j.castSucc then (1 : ℝ) else 0) - (if q = Fin.last m then 1 else 0))) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hfactor]
  have hsum2 : ∀ (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (a b : Fin m),
      (∑ u : Fin (m + 1), ∑ v : Fin (m + 1),
          M u v *
            ((if u = a.castSucc then (1 : ℝ) else 0) - (if u = Fin.last m then 1 else 0)) *
            ((if v = b.castSucc then (1 : ℝ) else 0) - (if v = Fin.last m then 1 else 0))) =
        M a.castSucc b.castSucc - M a.castSucc (Fin.last m) -
          M (Fin.last m) b.castSucc + M (Fin.last m) (Fin.last m) := by
    intro M a b
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  rw [hsum2 I.flow x y, hsum2 I.dist i j]

private theorem qapBilin_basisE_piZero {m : ℕ} (I : QAPInstance (m + 1)) (x i : Fin m) :
    qapBilin I (basisE x i) (piZero m) =
      - ∑ k : Fin (m + 1),
          (reducedFlow I x.castSucc k * reducedDist I i.castSucc k -
            (I.flow x.castSucc k - I.flow (Fin.last m) k) *
              (I.dist i.castSucc k - I.dist (Fin.last m) k)) := by
  have hpi : ∀ (A : Fin (m + 1) → Fin (m + 1) → ℝ),
      (∑ v : Fin (m + 1), ∑ q : Fin (m + 1), A v q * piZero m v q) =
        ∑ k : Fin (m + 1), (A k (Fin.last m) + A (Fin.last m) k - A (Fin.last m) (Fin.last m)) := by
    intro A
    rw [Fin.sum_univ_castSucc]
    have h1 :
        (∑ v : Fin m, ∑ q : Fin (m + 1), A v.castSucc q * piZero m v.castSucc q) =
          ∑ v : Fin m, A v.castSucc (Fin.last m) := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Fin.sum_univ_castSucc]
      simp [piZero]
    have h2 :
        (∑ q : Fin (m + 1), A (Fin.last m) q * piZero m (Fin.last m) q) =
          (∑ q : Fin m, A (Fin.last m) q.castSucc) +
            A (Fin.last m) (Fin.last m) * (1 - (m : ℝ)) := by
      rw [Fin.sum_univ_castSucc]
      simp [piZero]
    rw [h1, h2]
    rw [Fin.sum_univ_castSucc]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  unfold qapBilin basisE
  have hreord :
      (∑ u : Fin (m + 1), ∑ v : Fin (m + 1), ∑ p : Fin (m + 1), ∑ q : Fin (m + 1),
          I.flow u v * I.dist p q *
            (((if u = x.castSucc then (1 : ℝ) else 0) - (if u = Fin.last m then 1 else 0)) *
              ((if p = i.castSucc then (1 : ℝ) else 0) - (if p = Fin.last m then 1 else 0))) *
            piZero m v q) =
      ∑ v : Fin (m + 1), ∑ q : Fin (m + 1),
        ((I.flow x.castSucc v - I.flow (Fin.last m) v) *
          (I.dist i.castSucc q - I.dist (Fin.last m) q)) * piZero m v q := by
    trans (∑ v : Fin (m + 1), ∑ q : Fin (m + 1), ∑ u : Fin (m + 1), ∑ p : Fin (m + 1),
        (I.flow u v *
            ((if u = x.castSucc then (1 : ℝ) else 0) - (if u = Fin.last m then 1 else 0))) *
          (I.dist p q *
            ((if p = i.castSucc then (1 : ℝ) else 0) - (if p = Fin.last m then 1 else 0))) *
          piZero m v q)
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext p
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
    · refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      have hfactor :
          (∑ u : Fin (m + 1), ∑ p : Fin (m + 1),
              (I.flow u v *
                  ((if u = x.castSucc then (1 : ℝ) else 0) - (if u = Fin.last m then 1 else 0))) *
                (I.dist p q *
                  ((if p = i.castSucc then (1 : ℝ) else 0) - (if p = Fin.last m then 1 else 0))) *
                piZero m v q) =
          ((∑ u : Fin (m + 1), I.flow u v *
              ((if u = x.castSucc then (1 : ℝ) else 0) - (if u = Fin.last m then 1 else 0))) *
            (∑ p : Fin (m + 1), I.dist p q *
              ((if p = i.castSucc then (1 : ℝ) else 0) - (if p = Fin.last m then 1 else 0)))) *
            piZero m v q := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hfactor]
      simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hreord, hpi, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  unfold reducedFlow reducedDist
  ring

private theorem qapBilin_piZero_basisE {m : ℕ} (I : QAPInstance (m + 1)) (x i : Fin m) :
    qapBilin I (piZero m) (basisE x i) =
      - ∑ k : Fin (m + 1),
          (reducedFlow I k x.castSucc * reducedDist I k i.castSucc -
            (I.flow k x.castSucc - I.flow k (Fin.last m)) *
              (I.dist k i.castSucc - I.dist k (Fin.last m))) := by
  let I' : QAPInstance (m + 1) := ⟨I.flow.transpose, I.dist.transpose⟩
  have hsym : qapBilin I (piZero m) (basisE x i) = qapBilin I' (basisE x i) (piZero m) := by
    unfold qapBilin I'
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [Matrix.transpose_apply]
    ring
  rw [hsym, qapBilin_basisE_piZero I' x i]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun k _ ↦ ?_)
  simp only [I', reducedFlow, reducedDist, Matrix.transpose_apply]
  ring

/-- **Exact algebraic identity for Section 4.2 (`main.tex:700-712`)**: for every `m`, every
`(m + 1) × (m + 1)` QAP instance `I`, and every permutation `π`, the reduced weight polynomial
satisfies `reducedQAPWeight I (restrictPerm π) = reducedQAPConstant I - qapCost I π`. -/
theorem reducedQAPWeight_eq_const_sub_qapCost {m : ℕ} (I : QAPInstance (m + 1))
    (π : Equiv.Perm (Fin (m + 1))) :
    reducedQAPWeight I (restrictPerm π) = reducedQAPConstant I - qapCost I π := by
  let b := restrictPerm π
  have hb : IsPartialPerm b := by
    have hv := restrictPerm_valid π
    exact ⟨hv.1, hv.2.1⟩
  -- Expand `qapCost I π` via `permIndicator_eq_decomp`.
  have hcost_expand :
      qapCost I π =
        qapBilin I (piZero m) (piZero m) +
        (∑ x : Fin m, ∑ i : Fin m,
          (qapBilin I (basisE x i) (piZero m) + qapBilin I (piZero m) (basisE x i)) *
            boolToReal (b (x, i))) +
        (∑ x : Fin m, ∑ i : Fin m, ∑ y : Fin m, ∑ j : Fin m,
          qapBilin I (basisE x i) (basisE y j) *
            boolToReal (b (x, i)) * boolToReal (b (y, j))) := by
    have h0 : qapCost I π = qapBilin I (permIndicator π) (permIndicator π) :=
      qapCost_eq_four_sum I π
    rw [h0]
    unfold qapBilin
    have hexp_term : ∀ u v p q : Fin (m + 1),
        I.flow u v * I.dist p q * permIndicator π u p * permIndicator π v q =
        I.flow u v * I.dist p q * piZero m u p * piZero m v q +
        (∑ x : Fin m, ∑ i : Fin m,
          (I.flow u v * I.dist p q * basisE x i u p * piZero m v q +
           I.flow u v * I.dist p q * piZero m u p * basisE x i v q) * boolToReal (b (x, i))) +
        (∑ x : Fin m, ∑ i : Fin m, ∑ y : Fin m, ∑ j : Fin m,
          (I.flow u v * I.dist p q * basisE x i u p * basisE y j v q) *
            boolToReal (b (x, i)) * boolToReal (b (y, j))) := by
      intro u v p q
      rw [permIndicator_eq_decomp π u p, permIndicator_eq_decomp π v q]
      simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib]
      have h1 :
          (∑ x : Fin m, ∑ i : Fin m,
              I.flow u v * I.dist p q * (boolToReal (b (x, i)) * basisE x i u p) * piZero m v q) =
            ∑ x : Fin m, ∑ i : Fin m,
              I.flow u v * I.dist p q * basisE x i u p * piZero m v q * boolToReal (b (x, i)) :=
        Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      have h2 :
          (∑ x : Fin m, ∑ i : Fin m,
              I.flow u v * I.dist p q * piZero m u p * (boolToReal (b (x, i)) * basisE x i v q)) =
            ∑ x : Fin m, ∑ i : Fin m,
              I.flow u v * I.dist p q * piZero m u p * basisE x i v q * boolToReal (b (x, i)) :=
        Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      have h3 :
          (∑ y : Fin m, ∑ j : Fin m, ∑ x : Fin m, ∑ i : Fin m,
              I.flow u v * I.dist p q * (boolToReal (b (x, i)) * basisE x i u p) *
                (boolToReal (b (y, j)) * basisE y j v q)) =
            ∑ x : Fin m, ∑ i : Fin m, ∑ y : Fin m, ∑ j : Fin m,
              I.flow u v * I.dist p q * basisE x i u p * basisE y j v q *
                boolToReal (b (x, i)) * boolToReal (b (y, j)) := by
        calc
          (∑ y : Fin m, ∑ j : Fin m, ∑ x : Fin m, ∑ i : Fin m,
              I.flow u v * I.dist p q * (boolToReal (b (x, i)) * basisE x i u p) *
                (boolToReal (b (y, j)) * basisE y j v q))
            = ∑ y : Fin m, ∑ x : Fin m, ∑ j : Fin m, ∑ i : Fin m,
                I.flow u v * I.dist p q * (boolToReal (b (x, i)) * basisE x i u p) *
                  (boolToReal (b (y, j)) * basisE y j v q) :=
              Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm
          _ = ∑ x : Fin m, ∑ y : Fin m, ∑ j : Fin m, ∑ i : Fin m,
                I.flow u v * I.dist p q * (boolToReal (b (x, i)) * basisE x i u p) *
                  (boolToReal (b (y, j)) * basisE y j v q) := Finset.sum_comm
          _ = ∑ x : Fin m, ∑ y : Fin m, ∑ i : Fin m, ∑ j : Fin m,
                I.flow u v * I.dist p q * (boolToReal (b (x, i)) * basisE x i u p) *
                  (boolToReal (b (y, j)) * basisE y j v q) :=
              Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm
          _ = ∑ x : Fin m, ∑ i : Fin m, ∑ y : Fin m, ∑ j : Fin m,
                I.flow u v * I.dist p q * (boolToReal (b (x, i)) * basisE x i u p) *
                  (boolToReal (b (y, j)) * basisE y j v q) :=
              Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
          _ = _ :=
              Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun i _ ↦
                Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      change _ + _ + (_ + ∑ y : Fin m, ∑ j : Fin m, ∑ x : Fin m, ∑ i : Fin m,
          I.flow u v * I.dist p q * (boolToReal (b (x, i)) * basisE x i u p) *
            (boolToReal (b (y, j)) * basisE y j v q)) = _
      rw [h1, h2, h3]
      ring
    simp only [hexp_term, Finset.sum_add_distrib]
    congr 1
    · congr 1
      -- Exchange `(u, v, p, q)` with `(x, i)`
      simp only [Finset.sum_mul, add_mul, Finset.sum_add_distrib]
      have hswap2 : ∀ (F : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Fin (m + 1) →
          Fin m → Fin m → ℝ),
          (∑ u, ∑ v, ∑ p, ∑ q, ∑ x, ∑ i, F u v p q x i) =
            ∑ x, ∑ i, ∑ u, ∑ v, ∑ p, ∑ q, F u v p q x i := by
        intro F
        calc
          (∑ u, ∑ v, ∑ p, ∑ q, ∑ x, ∑ i, F u v p q x i)
            = ∑ u, ∑ v, ∑ p, ∑ x, ∑ q, ∑ i, F u v p q x i := by
              refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
                Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
          _ = ∑ u, ∑ v, ∑ x, ∑ p, ∑ q, ∑ i, F u v p q x i := by
              refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ Finset.sum_comm
          _ = ∑ u, ∑ x, ∑ v, ∑ p, ∑ q, ∑ i, F u v p q x i := by
              refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
          _ = ∑ x, ∑ u, ∑ v, ∑ p, ∑ q, ∑ i, F u v p q x i := Finset.sum_comm
          _ = ∑ x, ∑ u, ∑ v, ∑ p, ∑ i, ∑ q, F u v p q x i := by
              refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun u _ ↦
                Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
          _ = ∑ x, ∑ u, ∑ v, ∑ i, ∑ p, ∑ q, F u v p q x i := by
              refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun u _ ↦
                Finset.sum_congr rfl fun v _ ↦ Finset.sum_comm
          _ = ∑ x, ∑ u, ∑ i, ∑ v, ∑ p, ∑ q, F u v p q x i := by
              refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
          _ = ∑ x, ∑ i, ∑ u, ∑ v, ∑ p, ∑ q, F u v p q x i := by
              refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_comm
      rw [hswap2, hswap2]
    · -- Exchange `(u, v, p, q)` with `(x, i, y, j)`
      have hswap4 : ∀ (F : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Fin (m + 1) →
          Fin m → Fin m → Fin m → Fin m → ℝ),
          (∑ u, ∑ v, ∑ p, ∑ q, ∑ x, ∑ i, ∑ y, ∑ j, F u v p q x i y j) =
            ∑ x, ∑ i, ∑ y, ∑ j, ∑ u, ∑ v, ∑ p, ∑ q, F u v p q x i y j := by
        intro F
        have h1 : ∀ (G : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → Fin m → ℝ),
            (∑ u, ∑ v, ∑ p, ∑ q, ∑ a, G u v p q a) =
              ∑ a, ∑ u, ∑ v, ∑ p, ∑ q, G u v p q a := by
          intro G
          calc
            (∑ u, ∑ v, ∑ p, ∑ q, ∑ a, G u v p q a)
              = ∑ u, ∑ v, ∑ p, ∑ a, ∑ q, G u v p q a := by
                refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
                  Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
            _ = ∑ u, ∑ v, ∑ a, ∑ p, ∑ q, G u v p q a := by
                refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ Finset.sum_comm
            _ = ∑ u, ∑ a, ∑ v, ∑ p, ∑ q, G u v p q a := by
                refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
            _ = ∑ a, ∑ u, ∑ v, ∑ p, ∑ q, G u v p q a := Finset.sum_comm
        rw [h1 (fun u v p q x ↦ ∑ i, ∑ y, ∑ j, F u v p q x i y j)]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [h1 (fun u v p q i ↦ ∑ y, ∑ j, F u v p q x i y j)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [h1 (fun u v p q y ↦ ∑ j, F u v p q x i y j)]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        exact h1 (fun u v p q j ↦ F u v p q x i y j)
      rw [hswap4]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Finset.sum_mul]
  -- Split the quadratic sum over `(x, y)` into `x = y`, `x < y`, `y < x`.
  have hquad_split :
      (∑ x : Fin m, ∑ i : Fin m, ∑ y : Fin m, ∑ j : Fin m,
          qapBilin I (basisE x i) (basisE y j) *
            boolToReal (b (x, i)) * boolToReal (b (y, j))) =
      (∑ x : Fin m, ∑ i : Fin m,
          reducedFlow I x.castSucc x.castSucc * reducedDist I i.castSucc i.castSucc *
            boolToReal (b (x, i))) -
      (∑ x : Fin m, ∑ y ∈ Finset.univ.filter (fun y ↦ x < y),
        ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i),
          reducedQuadWeight I x i y j * boolToReal (b (x, i)) * boolToReal (b (y, j))) := by
    let term : Fin m → Fin m → Fin m → Fin m → ℝ := fun x y i j ↦
      reducedFlow I x.castSucc y.castSucc * reducedDist I i.castSucc j.castSucc *
        boolToReal (b (x, i)) * boolToReal (b (y, j))
    have hreord :
        (∑ x : Fin m, ∑ i : Fin m, ∑ y : Fin m, ∑ j : Fin m,
            qapBilin I (basisE x i) (basisE y j) *
              boolToReal (b (x, i)) * boolToReal (b (y, j))) =
          ∑ x : Fin m, ∑ y : Fin m, ∑ i : Fin m, ∑ j : Fin m, term x y i j := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ ?_
      rw [qapBilin_basisE_basisE]
    rw [hreord]
    have hvanish_row : ∀ x i j, i ≠ j → term x x i j = 0 := by
      intro x i j hij
      dsimp only [term]
      cases h1 : b (x, i)
      · simp
      · cases h2 : b (x, j)
        · simp
        · exact absurd (hb.eq_of_row h1 h2) hij
    have hvanish_col : ∀ x y i, x ≠ y → term x y i i = 0 := by
      intro x y i hxy
      dsimp only [term]
      cases h1 : b (x, i)
      · simp
      · cases h2 : b (y, i)
        · simp
        · exact absurd (hb.eq_of_col h1 h2) hxy
    have htri :
        (∑ x : Fin m, ∑ y : Fin m, ∑ i : Fin m, ∑ j : Fin m, term x y i j) =
          (∑ x : Fin m, ∑ i : Fin m, ∑ j : Fin m, term x x i j) +
          (∑ x : Fin m, ∑ y ∈ Finset.univ.filter (fun y ↦ x < y),
            ∑ i : Fin m, ∑ j : Fin m, term x y i j) +
          (∑ x : Fin m, ∑ y ∈ Finset.univ.filter (fun y ↦ y < x),
            ∑ i : Fin m, ∑ j : Fin m, term x y i j) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hunion :
          Finset.univ =
            ({x} : Finset (Fin m)) ∪
              (Finset.univ.filter (fun y ↦ x < y) ∪ Finset.univ.filter (fun y ↦ y < x)) := by
        ext y
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
          true_and, true_iff]
        rcases lt_trichotomy y x with hlt | rfl | hgt
        · exact Or.inr (Or.inr hlt)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hgt)
      have hdisj1 : Disjoint ({x} : Finset (Fin m))
          (Finset.univ.filter (fun y ↦ x < y) ∪ Finset.univ.filter (fun y ↦ y < x)) := by
        rw [Finset.disjoint_left]
        intro y hy; simp only [Finset.mem_singleton] at hy; subst hy; simp
      have hdisj2 : Disjoint (Finset.univ.filter (fun y ↦ x < y))
          (Finset.univ.filter (fun y ↦ y < x)) := by
        rw [Finset.disjoint_left]
        intro y h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact lt_asymm h1 h2
      let F : Fin m → ℝ := fun y ↦ ∑ i : Fin m, ∑ j : Fin m, term x y i j
      change ∑ y ∈ Finset.univ, F y =
        F x + ∑ y ∈ Finset.univ.filter (fun y ↦ x < y), F y +
          ∑ y ∈ Finset.univ.filter (fun y ↦ y < x), F y
      conv_lhs => rw [hunion]
      rw [Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton]
      ring
    have hdiag :
        (∑ x : Fin m, ∑ i : Fin m, ∑ j : Fin m, term x x i j) =
          ∑ x : Fin m, ∑ i : Fin m,
            reducedFlow I x.castSucc x.castSucc * reducedDist I i.castSucc i.castSucc *
              boolToReal (b (x, i)) := by
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i (fun j _ hji ↦ hvanish_row x i j hji.symm) (by simp)]
      dsimp only [term]
      rw [mul_assoc _ (boolToReal (b (x, i))) (boolToReal (b (x, i))), boolToReal_mul_self]
    have hswap :
        (∑ x : Fin m, ∑ y ∈ Finset.univ.filter (fun y ↦ y < x),
            ∑ i : Fin m, ∑ j : Fin m, term x y i j) =
          ∑ x : Fin m, ∑ y ∈ Finset.univ.filter (fun y ↦ x < y),
            ∑ i : Fin m, ∑ j : Fin m, term y x j i := by
      calc
        (∑ x : Fin m, ∑ y ∈ Finset.univ.filter (fun y ↦ y < x),
            ∑ i : Fin m, ∑ j : Fin m, term x y i j)
          = ∑ x : Fin m, ∑ y : Fin m,
              if y < x then ∑ i : Fin m, ∑ j : Fin m, term x y i j else 0 := by
            refine Finset.sum_congr rfl fun x _ ↦ by rw [Finset.sum_filter]
        _ = ∑ y : Fin m, ∑ x : Fin m,
              if y < x then ∑ i : Fin m, ∑ j : Fin m, term x y i j else 0 := Finset.sum_comm
        _ = ∑ x : Fin m, ∑ y : Fin m,
              if x < y then ∑ i : Fin m, ∑ j : Fin m, term y x j i else 0 := by
            refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
            split_ifs
            · exact Finset.sum_comm
            · rfl
        _ = ∑ x : Fin m, ∑ y ∈ Finset.univ.filter (fun y ↦ x < y),
              ∑ i : Fin m, ∑ j : Fin m, term y x j i := by
            refine Finset.sum_congr rfl fun x _ ↦ by rw [Finset.sum_filter]
    have hoff :
        (∑ x : Fin m, ∑ y ∈ Finset.univ.filter (fun y ↦ x < y),
            ∑ i : Fin m, ∑ j : Fin m, term x y i j) +
        (∑ x : Fin m, ∑ y ∈ Finset.univ.filter (fun y ↦ y < x),
            ∑ i : Fin m, ∑ j : Fin m, term x y i j) =
        - ∑ x : Fin m, ∑ y ∈ Finset.univ.filter (fun y ↦ x < y),
            ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i),
              reducedQuadWeight I x i y j * boolToReal (b (x, i)) * boolToReal (b (y, j)) := by
      rw [hswap, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hxy : x ≠ y := ne_of_lt (Finset.mem_filter.mp hy).2
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : j = i
      · subst hij
        rw [hvanish_col x y j hxy, hvanish_col y x j hxy.symm]
        simp
      · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte, term, reducedQuadWeight]
        ring
    rw [htri, add_assoc, hdiag, hoff]
    ring
  have hlin_eq :
      (∑ x : Fin m, ∑ i : Fin m,
          (qapBilin I (basisE x i) (piZero m) + qapBilin I (piZero m) (basisE x i)) *
            boolToReal (b (x, i))) +
      (∑ x : Fin m, ∑ i : Fin m,
          reducedFlow I x.castSucc x.castSucc * reducedDist I i.castSucc i.castSucc *
            boolToReal (b (x, i))) =
      - ∑ x : Fin m, ∑ i : Fin m, reducedLinearWeight I x i * boolToReal (b (x, i)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [qapBilin_basisE_piZero, qapBilin_piZero_basisE]
    unfold reducedLinearWeight
    rw [← neg_add, ← Finset.sum_add_distrib]
    have hsum_same :
        (∑ k : Fin (m + 1),
            (reducedFlow I x.castSucc k * reducedDist I i.castSucc k -
              (I.flow x.castSucc k - I.flow (Fin.last m) k) *
                (I.dist i.castSucc k - I.dist (Fin.last m) k) +
             reducedFlow I k x.castSucc * reducedDist I k i.castSucc -
              (I.flow k x.castSucc - I.flow k (Fin.last m)) *
                (I.dist k i.castSucc - I.dist k (Fin.last m)))) =
        (∑ k : Fin (m + 1),
            ((reducedFlow I x.castSucc k * reducedDist I i.castSucc k -
              (I.flow x.castSucc k - I.flow (Fin.last m) k) *
                (I.dist i.castSucc k - I.dist (Fin.last m) k)) +
             (reducedFlow I k x.castSucc * reducedDist I k i.castSucc -
              (I.flow k x.castSucc - I.flow k (Fin.last m)) *
                (I.dist k i.castSucc - I.dist k (Fin.last m))))) :=
      Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum_same]
    ring
  rw [hcost_expand, hquad_split]
  dsimp only [reducedQAPWeight, reducedQAPConstant]
  linarith

/-- **Section 4.2 CBOP encoding theorem**: `reducedQAPCBOP I` encodes `canonicalQAPCBOP I` via
`extendReducedBool` with constant offset `-reducedQAPConstant I` (`main.tex:688-726`). -/
theorem reducedQAPCBOP_encodes_canonical {m : ℕ} (I : QAPInstance (m + 1)) :
    EncodesWith (reducedQAPCBOP I) (canonicalQAPCBOP I) extendReducedBool
      (-reducedQAPConstant I) := by
  rw [encodesWith_iff]
  refine ⟨?_, fun b hb ↦ ?_⟩
  · ext a
    simp only [Set.mem_image, reducedQAPCBOP]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact extendReducedBool_mem_canonical I hb
    · intro ha
      obtain ⟨π, rfl, _⟩ := exists_perm_of_mem_canonicalQAPCBOP ha
      exact ⟨restrictPerm π, restrictPerm_valid π, extendReducedBool_restrictPerm π⟩
  · obtain ⟨π, rfl, _⟩ := exists_unique_perm_of_isValidReducedQAP hb
    rw [extendReducedBool_restrictPerm π, canonicalQAPCBOP_weight_perm I π]
    dsimp only [reducedQAPCBOP]
    rw [reducedQAPWeight_eq_const_sub_qapCost I π]
    ring

/-! ### Public Disproof of the Verbatim Reduced Weight Formulas at `main.tex:704-711` -/

/-- Verbatim linear weight formula printed at `main.tex:704-708` (with `-2 f'_{xx} d'_{ii}`,
`f_{xm} - f_{xn}`, and `f_{mx} - f_{nx}`). -/
def paperLiteralLinearWeight {m : ℕ} (I : QAPInstance (m + 1)) (x i : Fin m) : ℝ :=
  -2 * reducedFlow I x.castSucc x.castSucc * reducedDist I i.castSucc i.castSucc +
  ∑ k : Fin (m + 1),
    (reducedFlow I x.castSucc k * reducedDist I i.castSucc k -
      (I.flow x.castSucc k - I.flow x.castSucc (Fin.last m)) *
        (I.dist i.castSucc k - I.dist (Fin.last m) k) +
     reducedFlow I k x.castSucc * reducedDist I k i.castSucc -
      (I.flow k x.castSucc - I.flow (Fin.last m) x.castSucc) *
        (I.dist k i.castSucc - I.dist k (Fin.last m)))

/-- Verbatim quadratic weight formula printed at `main.tex:711` (with `d'_{yj}` instead of
`d'_{ij}`). -/
def paperLiteralQuadWeight {m : ℕ} (I : QAPInstance (m + 1)) (x i y j : Fin m) : ℝ :=
  -(reducedFlow I x.castSucc y.castSucc * reducedDist I y.castSucc j.castSucc +
    reducedFlow I y.castSucc x.castSucc * reducedDist I j.castSucc i.castSucc)

/-- Reduced weight polynomial using the verbatim printed formulas at `main.tex:704-711`. -/
def paperLiteralReducedWeight {m : ℕ} (I : QAPInstance (m + 1))
    (b : Fin m × Fin m → Bool) : ℝ :=
  (∑ x : Fin m, ∑ y ∈ Finset.univ.filter (fun y ↦ x < y),
    ∑ i : Fin m, ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i),
      paperLiteralQuadWeight I x i y j * boolToReal (b (x, i)) * boolToReal (b (y, j))) +
  (∑ x : Fin m, ∑ i : Fin m, paperLiteralLinearWeight I x i * boolToReal (b (x, i)))

/-- **Public disproof of the verbatim weight formulas at `main.tex:704-711`**: even on a
symmetric, nonnegative, zero-diagonal `3 × 3` QAP instance, `paperLiteralReducedWeight` does not
satisfy `w(Π|_{n-1}) = w₀ - C(Π)` for any constant `w₀`, and assigns strictly higher weight to a
strictly suboptimal permutation `σ` than to the optimal permutation `π`. -/
theorem paper_reduced_weights_disproof :
    ∃ (I : QAPInstance 3),
      I.flow.IsSymm ∧ I.dist.IsSymm ∧
      (∀ x y, 0 ≤ I.flow x y) ∧ (∀ i j, 0 ≤ I.dist i j) ∧
      (∀ x, I.flow x x = 0) ∧ (∀ i, I.dist i i = 0) ∧
      (¬ ∃ w₀ : ℝ, ∀ π : Equiv.Perm (Fin 3),
        paperLiteralReducedWeight I (restrictPerm π) = w₀ - qapCost I π) ∧
      (∃ π σ : Equiv.Perm (Fin 3),
        qapCost I π < qapCost I σ ∧
        paperLiteralReducedWeight I (restrictPerm π) <
          paperLiteralReducedWeight I (restrictPerm σ)) := by
  let F : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun a b ↦
      if a = b then 0
      else if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then 2
      else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) then 1
      else 0
  let D : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun a b ↦
      if a = b then 0
      else if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then 1
      else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) then 3
      else 1
  let I : QAPInstance 3 := ⟨F, D⟩
  have hFsym : I.flow.IsSymm := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [I, F]
  have hDsym : I.dist.IsSymm := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [I, D]
  have hFnn : ∀ x y, 0 ≤ I.flow x y := by
    intro x y; fin_cases x <;> fin_cases y <;> norm_num [I, F]
  have hDnn : ∀ i j, 0 ≤ I.dist i j := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [I, D]
  have hFdiag : ∀ x, I.flow x x = 0 := by intro x; simp [I, F]
  have hDdiag : ∀ i, I.dist i i = 0 := by intro i; simp [I, D]
  let π : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  have hcπ : qapCost I π = 6 := by
    rw [qapCost_eq_sum]
    norm_num [Fin.sum_univ_three, I, F, D, π, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  have hcσ : qapCost I σ = 10 := by
    rw [qapCost_eq_sum]
    norm_num [Fin.sum_univ_three, I, F, D, σ, Equiv.swap_apply_def]
  have hwπ : paperLiteralReducedWeight I (restrictPerm π) = -2 := by
    unfold paperLiteralReducedWeight paperLiteralQuadWeight paperLiteralLinearWeight
      reducedFlow reducedDist restrictPerm
    simp only [Fin.sum_univ_succ, Finset.sum_filter, Fin.last, I, F, D, π,
      Matrix.of_apply, boolToReal_eq_ite, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    norm_num
  have hwσ : paperLiteralReducedWeight I (restrictPerm σ) = 2 := by
    unfold paperLiteralReducedWeight paperLiteralQuadWeight paperLiteralLinearWeight
      reducedFlow reducedDist restrictPerm
    simp only [Fin.sum_univ_succ, Finset.sum_filter, Fin.last, I, F, D, σ,
      Matrix.of_apply, boolToReal_eq_ite, Equiv.swap_apply_def]
    norm_num
  refine ⟨I, hFsym, hDsym, hFnn, hDnn, hFdiag, hDdiag, ?_, ⟨π, σ, by linarith, by linarith⟩⟩
  rintro ⟨w₀, hw₀⟩
  have h1 := hw₀ π
  have h2 := hw₀ σ
  linarith

end Papers.arxiv_2505_00182

end
