module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Priestley, Petros Wallden, "A
   Practically Scalable Approach to the Closest Vector Problem for Sieving via QAOA with Fixed
   Angles", arXiv:2503.08403, https://arxiv.org/abs/2503.08403, DOI:
   https://doi.org/10.1088/2058-9565/ae4cc6. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_08403.AdiabaticQAOA
public import Papers.arxiv_2503_08403.Lattices

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CVP Refinement as a QAOA Minimum-Eigenstate Problem

This module formalizes Section 4.2 (`sec:minimum-eigenstate-problem`, `main.tex:363-449`,
Equations 10–13) and the exact statistical definitions of Sections 5.2–5.3 (`main.tex:584-598`)
of Priestley and Wallden (`arXiv:2503.08403`):

* Babai rounding direction `babaiSign` (`main.tex:374`) and the unit-neighborhood candidate
  vector `refinementVector bop κ d z = bop + ∑_j κ_j z_j d_j` (Eq. 11, `main.tex:376`),
  including lattice membership and `z = 0 ↦ bop`.
* QUBO objective `refinementCost t bop κ d z = ‖t - v_new(z)‖²` (Eq. 12, `eq:cost-function`,
  `main.tex:434`) and its explicit quadratic binary expansion (`refinementCost_eq_qubo`).
* Quantum problem Hamiltonian `cvpHamiltonian t bop κ d` built verbatim from the binary
  Pauli-`Z` observables `ẑ_j = (I - σ_j^z) / 2` (Eq. 13, `main.tex:440-442`), its exact
  equivalence to `costHamiltonian (refinementCost t bop κ d)`, eigenstate spectrum on `|z⟩`,
  explicit Pauli-`Z` Ising expansion (`qubo_to_ising_hamiltonian`, `cvpHamiltonian_eq_ising`),
  and asymptotic QAOA convergence to the neighborhood minimum (`tendsto_qaoaInfExpect_cvp`).
* Refinement set `refinementSet`, QAOA refinement probability `refinementProb` (`main.tex:593`),
  expected geometric query count `∑_{k=0}^∞ (k + 1)(1 - q)^k q = 1 / q` (`main.tex:597`),
  end-to-end strict improvement over Babai's `2(2/√3)^n` guarantee, and a concrete
  non-degenerate 2-qubit refinement witness.
-/

public section

namespace Papers.arxiv_2503_08403

open Matrix Finset InnerProductSpace Cslib.Quantum Cslib.BitString

/-! ### Section 4.2: Unit-neighborhood search, QUBO objective, and CVP Hamiltonian -/

/-- Rounding sign `κ_j = Sign(μ_j - c_j) ∈ {-1, 0, 1}` (`main.tex:374`) pointing from a rounded
integer coefficient `c_j` toward the unrounded Gram-Schmidt coefficient `μ_j`. -/
noncomputable def babaiSign (μ : ℝ) (c : ℤ) : ℤ :=
  if (c : ℝ) < μ then 1 else if μ < (c : ℝ) then -1 else 0

/-- `babaiSign μ c` has absolute value at most `1`. -/
theorem abs_babaiSign_le_one (μ : ℝ) (c : ℤ) : |babaiSign μ c| ≤ 1 := by
  rw [babaiSign]
  split_ifs <;> norm_num

/-- When `c = round μ`, the unrounded coefficient `μ` lies in the unit interval spanned by
`c` and `c + babaiSign μ c` (`main.tex:367-374`). -/
theorem round_bracket_babaiSign (μ : ℝ) :
    let c := round μ
    min (c : ℝ) ((c + babaiSign μ c : ℤ) : ℝ) ≤ μ ∧
      μ ≤ max (c : ℝ) ((c + babaiSign μ c : ℤ) : ℝ) := by
  intro c
  have hle : |μ - (c : ℝ)| ≤ 1 / 2 := abs_sub_round μ
  rw [abs_le] at hle
  rw [babaiSign]
  split_ifs with hlt hgt
  · push_cast
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    exact ⟨hlt.le, by linarith⟩
  · push_cast
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    exact ⟨by linarith, hgt.le⟩
  · have heq : μ = (c : ℝ) := le_antisymm (not_lt.mp hlt) (not_lt.mp hgt)
    simp [heq]

/-- Equation (11) (`main.tex:376`): the candidate lattice vector
`v_new(z) = b_op + ∑_{j=1}^n κ_j z_j d_j` in the unit neighborhood centered on `b_op`. -/
noncomputable def refinementVector {m n : ℕ} (bop : EuclideanSpace ℝ (Fin m))
    (κ : Fin n → ℤ) (d : Fin n → EuclideanSpace ℝ (Fin m)) (z : Fin n → Bool) :
    EuclideanSpace ℝ (Fin m) :=
  bop + ∑ j : Fin n, ((κ j : ℝ) * bitVal ℝ (z j)) • d j

/-- The all-zero bitstring recovers the initial classical approximation `b_op` (`main.tex:446`). -/
@[simp]
theorem refinementVector_zero {m n : ℕ} (bop : EuclideanSpace ℝ (Fin m))
    (κ : Fin n → ℤ) (d : Fin n → EuclideanSpace ℝ (Fin m)) :
    refinementVector bop κ d (fun _ => false) = bop := by
  simp [refinementVector]

/-- Every candidate vector `v_new(z)` lies in the lattice `L(D)` whenever `b_op ∈ L(D)`. -/
theorem refinementVector_mem_lattice {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℝ)
    {bop : EuclideanSpace ℝ (Fin m)} (hbop : bop ∈ latticeOfMatrix D)
    (κ : Fin n → ℤ) (z : Fin n → Bool) :
    refinementVector bop κ (matrixCols D) z ∈ latticeOfMatrix D := by
  rw [mem_latticeOfMatrix_iff] at hbop ⊢
  rcases hbop with ⟨c, rfl⟩
  refine ⟨fun j => c j + κ j * (if z j then 1 else 0), ?_⟩
  rw [refinementVector, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_zsmul]
  congr 1
  cases z j
  · simp [bitVal]
  · simp [bitVal, Int.cast_smul_eq_zsmul]

/-- Equation (12) (`eq:cost-function`, `main.tex:434`): squared Euclidean distance
`C(z) = ‖t - b_op - ∑_{j=1}^n κ_j z_j d_j‖²`. -/
noncomputable def refinementCost {m n : ℕ} (t bop : EuclideanSpace ℝ (Fin m))
    (κ : Fin n → ℤ) (d : Fin n → EuclideanSpace ℝ (Fin m)) (z : Fin n → Bool) : ℝ :=
  ‖t - refinementVector bop κ d z‖ ^ 2

theorem refinementCost_nonneg {m n : ℕ} (t bop : EuclideanSpace ℝ (Fin m))
    (κ : Fin n → ℤ) (d : Fin n → EuclideanSpace ℝ (Fin m)) (z : Fin n → Bool) :
    0 ≤ refinementCost t bop κ d z :=
  sq_nonneg _

@[simp]
theorem refinementCost_zero {m n : ℕ} (t bop : EuclideanSpace ℝ (Fin m))
    (κ : Fin n → ℤ) (d : Fin n → EuclideanSpace ℝ (Fin m)) :
    refinementCost t bop κ d (fun _ => false) = ‖t - bop‖ ^ 2 := by
  simp [refinementCost]

/-- Coordinate sum form of `refinementCost` (`main.tex:441`):
`C(z) = ∑_i (t_i - b_op^i - ∑_j κ_j z_j d_{j, i})²`. -/
theorem refinementCost_eq_sum {m n : ℕ} (t bop : EuclideanSpace ℝ (Fin m))
    (κ : Fin n → ℤ) (d : Fin n → EuclideanSpace ℝ (Fin m)) (z : Fin n → Bool) :
    refinementCost t bop κ d z =
      ∑ i : Fin m,
        (t.ofLp i - bop.ofLp i -
          ∑ j : Fin n, (κ j : ℝ) * bitVal ℝ (z j) * (d j).ofLp i) ^ 2 := by
  rw [refinementCost, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcoord :
      (t - refinementVector bop κ d z).ofLp i =
        t.ofLp i - bop.ofLp i - ∑ j : Fin n, (κ j : ℝ) * bitVal ℝ (z j) * (d j).ofLp i := by
    simp only [refinementVector, WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_sum,
      WithLp.ofLp_smul, Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hcoord, Real.norm_eq_abs, sq_abs]

/-- Equation (13) (`main.tex:440-442`): the CVP refinement problem Hamiltonian
`H_C = ∑_{i=1}^m ( (t_i - b_op^i) I - ∑_{j=1}^n κ_j d_{j,i} ẑ_j )²`, constructed directly
from the binary observables `ẑ_j = (I - σ_j^z) / 2`. -/
noncomputable def cvpHamiltonian {m n : ℕ} (t bop : EuclideanSpace ℝ (Fin m))
    (κ : Fin n → ℤ) (d : Fin n → EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ i : Fin m,
    (((t.ofLp i - bop.ofLp i : ℝ) : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) -
      ∑ j : Fin n, (((κ j : ℝ) * (d j).ofLp i : ℝ) : ℂ) • bitOp j) ^ 2

/-- Exact equivalence between the operator-defined CVP Hamiltonian (Eq. 13) and the diagonal
objective Hamiltonian `costHamiltonian (refinementCost t bop κ d)` (Eq. 12). -/
theorem cvpHamiltonian_eq_costHamiltonian {m n : ℕ} (t bop : EuclideanSpace ℝ (Fin m))
    (κ : Fin n → ℤ) (d : Fin n → EuclideanSpace ℝ (Fin m)) :
    cvpHamiltonian t bop κ d = costHamiltonian (refinementCost t bop κ d) := by
  have hterm : ∀ i : Fin m,
      (((t.ofLp i - bop.ofLp i : ℝ) : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) -
        ∑ j : Fin n, (((κ j : ℝ) * (d j).ofLp i : ℝ) : ℂ) • bitOp j) =
      diagonal fun z : Fin n → Bool =>
        ((t.ofLp i - bop.ofLp i -
          ∑ j : Fin n, (κ j : ℝ) * bitVal ℝ (z j) * (d j).ofLp i : ℝ) : ℂ) := by
    intro i
    ext y z
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.sum_apply, diagonal_apply]
    have hsum :
        (∑ j : Fin n, ((((κ j : ℝ) * (d j).ofLp i : ℝ) : ℂ) • bitOp j) y z) =
          if y = z then
            ∑ j : Fin n, ((κ j : ℝ) * (d j).ofLp i : ℂ) * bitVal ℂ (y j)
          else 0 := by
      split_ifs with hyz
      · subst hyz
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Matrix.smul_apply, bitOp_eq_diagonal, diagonal_apply_eq, smul_eq_mul]
        push_cast; rfl
      · refine Finset.sum_eq_zero fun j _ => ?_
        rw [Matrix.smul_apply, bitOp_eq_diagonal, diagonal_apply_ne _ hyz, smul_zero]
    rw [hsum]
    split_ifs with hyz
    · subst hyz
      simp only [smul_eq_mul, mul_one]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      cases y j <;> simp [bitVal]
    · simp
  rw [cvpHamiltonian]
  have hsq : ∀ i : Fin m,
      (((t.ofLp i - bop.ofLp i : ℝ) : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) -
        ∑ j : Fin n, (((κ j : ℝ) * (d j).ofLp i : ℝ) : ℂ) • bitOp j) ^ 2 =
      diagonal fun z : Fin n → Bool =>
        (((t.ofLp i - bop.ofLp i -
          ∑ j : Fin n, (κ j : ℝ) * bitVal ℝ (z j) * (d j).ofLp i) ^ 2 : ℝ) : ℂ) := by
    intro i
    rw [hterm i, sq, diagonal_mul_diagonal]
    congr 1; funext z; push_cast; ring
  simp_rw [hsq]
  ext y z
  rw [Matrix.sum_apply, costHamiltonian_apply]
  split_ifs with hyz
  · subst hyz
    rw [refinementCost_eq_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ => by simp
  · refine Finset.sum_eq_zero fun i _ => by rw [diagonal_apply_ne _ hyz]

theorem cvpHamiltonian_isHermitian {m n : ℕ} (t bop : EuclideanSpace ℝ (Fin m))
    (κ : Fin n → ℤ) (d : Fin n → EuclideanSpace ℝ (Fin m)) :
    (cvpHamiltonian t bop κ d).IsHermitian := by
  rw [cvpHamiltonian_eq_costHamiltonian]
  exact costHamiltonian_isHermitian _

/-- Section 4.2 (`main.tex:446`): every computational basis state `|z⟩` is an eigenstate of
`cvpHamiltonian t bop κ d` with eigenvalue `‖t - v_new(z)‖²`. -/
theorem toEuclideanCLM_cvpHamiltonian_ket {m n : ℕ} (t bop : EuclideanSpace ℝ (Fin m))
    (κ : Fin n → ℤ) (d : Fin n → EuclideanSpace ℝ (Fin m)) (z : Fin n → Bool) :
    toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ) (cvpHamiltonian t bop κ d) (ket z) =
      (refinementCost t bop κ d z : ℂ) • ket z := by
  rw [cvpHamiltonian_eq_costHamiltonian, toEuclideanCLM_costHamiltonian_ket]

/-- The ground-state energy of `cvpHamiltonian t bop κ d` equals `min_z ‖t - v_new(z)‖²`, and is
attained by a computational basis state `|z*⟩` (`main.tex:446`). -/
theorem cvpHamiltonian_ground_energy {m n : ℕ} (t bop : EuclideanSpace ℝ (Fin m))
    (κ : Fin n → ℤ) (d : Fin n → EuclideanSpace ℝ (Fin m)) :
    (∀ ψ : EuclideanSpace ℂ (Fin n → Bool), ‖ψ‖ = 1 →
      minCost (refinementCost t bop κ d) ≤
        (inner ℂ ψ (toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ)
          (cvpHamiltonian t bop κ d) ψ)).re) ∧
    ∃ z : Fin n → Bool,
      (inner ℂ (ket z) (toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ)
        (cvpHamiltonian t bop κ d) (ket z))).re = minCost (refinementCost t bop κ d) := by
  constructor
  · intro ψ hψ
    rw [cvpHamiltonian_eq_costHamiltonian, inner_costHamiltonian_re]
    have hsum1 : ∑ z : Fin n → Bool, ‖ψ.ofLp z‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
    calc
      minCost (refinementCost t bop κ d)
        = ∑ z : Fin n → Bool, minCost (refinementCost t bop κ d) * ‖ψ.ofLp z‖ ^ 2 := by
          rw [← Finset.mul_sum, hsum1, mul_one]
      _ ≤ ∑ z : Fin n → Bool, refinementCost t bop κ d z * ‖ψ.ofLp z‖ ^ 2 :=
          Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_right (minCost_le (refinementCost t bop κ d) z) (sq_nonneg _)
  · obtain ⟨z, hz⟩ := exists_eq_minCost (refinementCost t bop κ d)
    refine ⟨z, ?_⟩
    rw [toEuclideanCLM_cvpHamiltonian_ket, inner_smul_right, inner_self_eq_norm_sq_to_K, norm_ket]
    simp [hz]

/-! ### Explicit QUBO and Pauli-`Z` Ising Expansions (`main.tex:437`) -/

/-- Explicit QUBO expansion of `refinementCost` (`main.tex:432-437`):
`C(z) = ‖r‖² + ∑_j (κ_j² ‖d_j‖² - 2 κ_j ⟨r, d_j⟩) z_j + ∑_{j < k} (2 κ_j κ_k ⟨d_j, d_k⟩) z_j z_k`
where `r = t - b_op`. -/
theorem refinementCost_eq_qubo {m n : ℕ} (t bop : EuclideanSpace ℝ (Fin m))
    (κ : Fin n → ℤ) (d : Fin n → EuclideanSpace ℝ (Fin m)) (z : Fin n → Bool) :
    refinementCost t bop κ d z =
      ‖t - bop‖ ^ 2 +
        ∑ j : Fin n,
          ((κ j : ℝ) ^ 2 * ‖d j‖ ^ 2 - 2 * (κ j : ℝ) * inner ℝ (t - bop) (d j)) *
            bitVal ℝ (z j) +
        ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k),
          (2 * (κ j : ℝ) * (κ k : ℝ) * inner ℝ (d j) (d k)) *
            bitVal ℝ (z j) * bitVal ℝ (z k) := by
  set r : EuclideanSpace ℝ (Fin m) := t - bop
  set w : EuclideanSpace ℝ (Fin m) := ∑ j : Fin n, ((κ j : ℝ) * bitVal ℝ (z j)) • d j
  have hsub : t - refinementVector bop κ d z = r - w := by
    simp only [refinementVector, r, w]; abel
  rw [refinementCost, hsub, norm_sub_sq_real]
  have hinner_rw :
      inner ℝ r w = ∑ j : Fin n, ((κ j : ℝ) * inner ℝ r (d j)) * bitVal ℝ (z j) := by
    simp only [w, inner_sum, inner_smul_right]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hnorm_w :
      ‖w‖ ^ 2 =
        ∑ j : Fin n, (κ j : ℝ) ^ 2 * ‖d j‖ ^ 2 * bitVal ℝ (z j) +
          ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k),
            (2 * (κ j : ℝ) * (κ k : ℝ) * inner ℝ (d j) (d k)) *
              bitVal ℝ (z j) * bitVal ℝ (z k) := by
    have hdouble :
        ‖w‖ ^ 2 = ∑ j : Fin n, ∑ k : Fin n,
          ((κ j : ℝ) * bitVal ℝ (z j)) * ((κ k : ℝ) * bitVal ℝ (z k)) * inner ℝ (d j) (d k) := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [w, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [real_inner_comm]
      ring
    rw [hdouble]
    have hsplit : ∀ j : Fin n,
        ∑ k : Fin n,
            ((κ j : ℝ) * bitVal ℝ (z j)) * ((κ k : ℝ) * bitVal ℝ (z k)) * inner ℝ (d j) (d k) =
          (κ j : ℝ) ^ 2 * ‖d j‖ ^ 2 * bitVal ℝ (z j) +
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k),
            ((κ j : ℝ) * bitVal ℝ (z j)) * ((κ k : ℝ) * bitVal ℝ (z k)) * inner ℝ (d j) (d k) +
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => k < j),
            ((κ j : ℝ) * bitVal ℝ (z j)) * ((κ k : ℝ) * bitVal ℝ (z k)) * inner ℝ (d j) (d k) := by
      intro j
      have hunion :
          (Finset.univ : Finset (Fin n)) =
            insert j (Finset.univ.filter (fun k : Fin n => j < k) ∪
              Finset.univ.filter (fun k : Fin n => k < j)) := by
        ext k
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
          true_and, true_iff]
        rcases lt_trichotomy j k with h | rfl | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)
      have hnotmem : j ∉ Finset.univ.filter (fun k : Fin n => j < k) ∪
          Finset.univ.filter (fun k : Fin n => k < j) := by simp
      have hdisj : Disjoint (Finset.univ.filter (fun k : Fin n => j < k))
          (Finset.univ.filter (fun k : Fin n => k < j)) := by
        rw [Finset.disjoint_filter]
        intro k _ h1 h2; exact lt_asymm h1 h2
      conv_lhs => rw [hunion]
      rw [Finset.sum_insert hnotmem, Finset.sum_union hdisj, ← add_assoc]
      congr 2
      rw [real_inner_self_eq_norm_sq]
      have hbit : bitVal ℝ (z j) * bitVal ℝ (z j) = bitVal ℝ (z j) := by
        cases z j <;> simp [bitVal]
      calc
        (κ j : ℝ) * bitVal ℝ (z j) * ((κ j : ℝ) * bitVal ℝ (z j)) * ‖d j‖ ^ 2
          = (κ j : ℝ) ^ 2 * ‖d j‖ ^ 2 * (bitVal ℝ (z j) * bitVal ℝ (z j)) := by ring
        _ = (κ j : ℝ) ^ 2 * ‖d j‖ ^ 2 * bitVal ℝ (z j) := by rw [hbit]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hsym :
        ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => k < j),
            ((κ j : ℝ) * bitVal ℝ (z j)) * ((κ k : ℝ) * bitVal ℝ (z k)) * inner ℝ (d j) (d k) =
          ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k),
            ((κ j : ℝ) * bitVal ℝ (z j)) * ((κ k : ℝ) * bitVal ℝ (z k)) * inner ℝ (d j) (d k) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      split_ifs
      · rw [real_inner_comm]; ring
      · rfl
    rw [add_assoc, hsym, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hinner_rw, hnorm_w]
  have hlin :
      ∑ j : Fin n, ((κ j : ℝ) ^ 2 * ‖d j‖ ^ 2 - 2 * (κ j : ℝ) * inner ℝ r (d j)) * bitVal ℝ (z j) =
        ∑ j : Fin n, (κ j : ℝ) ^ 2 * ‖d j‖ ^ 2 * bitVal ℝ (z j) -
          2 * ∑ j : Fin n, ((κ j : ℝ) * inner ℝ r (d j)) * bitVal ℝ (z j) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  linarith

/-- General QUBO-to-Ising Hamiltonian identity (`main.tex:437`): substituting
`z_j = (1 - σ_j^z) / 2` converts any QUBO objective
`c₀ + ∑_j h_j z_j + ∑_{j < k} J_{jk} z_j z_k` into a Pauli-`Z` Ising Hamiltonian with exact
constant offset, linear fields, and quadratic couplings. -/
theorem qubo_to_ising_hamiltonian {n : ℕ} (c₀ : ℝ) (h : Fin n → ℝ) (J : Fin n → Fin n → ℝ) :
    costHamiltonian (fun z : Fin n → Bool =>
      c₀ + ∑ j : Fin n, h j * bitVal ℝ (z j) +
        ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k),
          J j k * bitVal ℝ (z j) * bitVal ℝ (z k)) =
    ((c₀ + (1 / 2) * ∑ j : Fin n, h j +
        (1 / 4) * ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k),
          J j k : ℝ) : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) -
    ∑ j : Fin n,
      (((1 / 2) * h j +
          (1 / 4) * ∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k), J j k +
          (1 / 4) * ∑ k ∈ Finset.univ.filter (fun k : Fin n => k < j), J k j : ℝ) : ℂ) •
        sigmaZ j +
    ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k),
      (((1 / 4) * J j k : ℝ) : ℂ) • (sigmaZ j * sigmaZ k) := by
  ext y z
  rw [costHamiltonian_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.sum_apply, Matrix.sum_apply]
  have hlin_entry : ∀ j : Fin n,
      ((((1 / 2) * h j +
          (1 / 4) * ∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k), J j k +
          (1 / 4) * ∑ k ∈ Finset.univ.filter (fun k : Fin n => k < j), J k j : ℝ) : ℂ) •
        sigmaZ j) y z =
      if y = z then
        (((1 / 2) * h j +
            (1 / 4) * ∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k), J j k +
            (1 / 4) * ∑ k ∈ Finset.univ.filter (fun k : Fin n => k < j), J k j : ℝ) : ℂ) *
          (signVal (y j) : ℂ)
      else 0 := by
    intro j
    rw [Matrix.smul_apply, sigmaZ_eq_diagonal, diagonal_apply, smul_eq_mul]
    split_ifs <;> simp
  have hquad_entry : ∀ j : Fin n,
      (∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k),
        (((1 / 4) * J j k : ℝ) : ℂ) • (sigmaZ j * sigmaZ k)) y z =
      if y = z then
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k),
          (((1 / 4) * J j k : ℝ) : ℂ) * ((signVal (y j) : ℂ) * (signVal (y k) : ℂ))
      else 0 := by
    intro j
    rw [Matrix.sum_apply]
    split_ifs with hyz
    · subst hyz
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.smul_apply, sigmaZ_eq_diagonal, sigmaZ_eq_diagonal, diagonal_mul_diagonal,
        diagonal_apply_eq, smul_eq_mul]
    · refine Finset.sum_eq_zero fun k _ => ?_
      rw [Matrix.smul_apply, sigmaZ_eq_diagonal, sigmaZ_eq_diagonal, diagonal_mul_diagonal,
        diagonal_apply_ne _ hyz, smul_zero]
  simp_rw [hlin_entry, hquad_entry]
  split_ifs with hyz
  · subst hyz
    simp only [smul_eq_mul, mul_one]
    have hbit : ∀ j : Fin n, (bitVal ℝ (y j) : ℂ) = (1 - (signVal (y j) : ℂ)) / 2 := by
      intro j; cases y j <;> simp [bitVal, signVal]
    have hswap :
        ∑ j : Fin n,
            (∑ k ∈ Finset.univ.filter (fun k : Fin n => k < j), (J k j : ℂ)) *
              (signVal (y j) : ℂ) =
          ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k),
            (J j k : ℂ) * (signVal (y k) : ℂ) := by
      simp_rw [Finset.sum_mul, Finset.sum_filter]
      rw [Finset.sum_comm]
    have hlin_sum :
        ∑ j : Fin n,
            (((1 / 2) * h j +
                (1 / 4) * ∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k), J j k +
                (1 / 4) * ∑ k ∈ Finset.univ.filter (fun k : Fin n => k < j), J k j : ℝ) : ℂ) *
              (signVal (y j) : ℂ) =
          (1 / 2 : ℂ) * ∑ j : Fin n, (h j : ℂ) * (signVal (y j) : ℂ) +
          (1 / 4 : ℂ) * ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k),
            (J j k : ℂ) * (signVal (y j) : ℂ) +
          (1 / 4 : ℂ) * ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k),
            (J j k : ℂ) * (signVal (y k) : ℂ) := by
      have hexp : ∀ j : Fin n,
          (((1 / 2) * h j +
              (1 / 4) * ∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k), J j k +
              (1 / 4) * ∑ k ∈ Finset.univ.filter (fun k : Fin n => k < j), J k j : ℝ) : ℂ) *
            (signVal (y j) : ℂ) =
          (1 / 2 : ℂ) * ((h j : ℂ) * (signVal (y j) : ℂ)) +
          (1 / 4 : ℂ) * ((∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k), (J j k : ℂ)) *
            (signVal (y j) : ℂ)) +
          (1 / 4 : ℂ) * ((∑ k ∈ Finset.univ.filter (fun k : Fin n => k < j), (J k j : ℂ)) *
            (signVal (y j) : ℂ)) := by
        intro j; push_cast; ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hswap]
      congr 2
      congr 1
      refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
    rw [hlin_sum]
    push_cast
    have hlhs1 : ∑ j : Fin n, (h j : ℂ) * (bitVal ℝ (y j) : ℂ) =
        (1 / 2 : ℂ) * ∑ j : Fin n, (h j : ℂ) -
          (1 / 2 : ℂ) * ∑ j : Fin n, (h j : ℂ) * (signVal (y j) : ℂ) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by rw [hbit j]; ring
    have hlhs2 :
        ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k),
            (J j k : ℂ) * (bitVal ℝ (y j) : ℂ) * (bitVal ℝ (y k) : ℂ) =
          (1 / 4 : ℂ) * ∑ j : Fin n,
            ∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k), (J j k : ℂ) -
          (1 / 4 : ℂ) * ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k),
            (J j k : ℂ) * (signVal (y j) : ℂ) -
          (1 / 4 : ℂ) * ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k),
            (J j k : ℂ) * (signVal (y k) : ℂ) +
          ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k),
            (1 / 4 : ℂ) * (J j k : ℂ) * ((signVal (y j) : ℂ) * (signVal (y k) : ℂ)) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [hbit j, hbit k]; ring
    rw [hlhs1, hlhs2]
    ring
  · simp

/-- Explicit Pauli-`Z` Ising Hamiltonian expansion of `cvpHamiltonian t bop κ d`
(`main.tex:437-443`). -/
theorem cvpHamiltonian_eq_ising {m n : ℕ} (t bop : EuclideanSpace ℝ (Fin m))
    (κ : Fin n → ℤ) (d : Fin n → EuclideanSpace ℝ (Fin m)) :
    let h : Fin n → ℝ := fun j =>
      (κ j : ℝ) ^ 2 * ‖d j‖ ^ 2 - 2 * (κ j : ℝ) * inner ℝ (t - bop) (d j)
    let J : Fin n → Fin n → ℝ := fun j k =>
      2 * (κ j : ℝ) * (κ k : ℝ) * inner ℝ (d j) (d k)
    cvpHamiltonian t bop κ d =
      ((‖t - bop‖ ^ 2 + (1 / 2) * ∑ j : Fin n, h j +
          (1 / 4) * ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k),
            J j k : ℝ) : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) -
      ∑ j : Fin n,
        (((1 / 2) * h j +
            (1 / 4) * ∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k), J j k +
            (1 / 4) * ∑ k ∈ Finset.univ.filter (fun k : Fin n => k < j), J k j : ℝ) : ℂ) •
          sigmaZ j +
      ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k : Fin n => j < k),
        (((1 / 4) * J j k : ℝ) : ℂ) • (sigmaZ j * sigmaZ k) := by
  intro h J
  rw [cvpHamiltonian_eq_costHamiltonian, ← qubo_to_ising_hamiltonian (‖t - bop‖ ^ 2) h J]
  congr 1; funext z
  exact refinementCost_eq_qubo t bop κ d z

/-- Witness for Section 4.2 prose (`main.tex:437`): on 1 qubit with `h₀ = 1` and `J = 0`, the exact
QUBO cost Hamiltonian `H_C = (I - σ_0^z) / 2` disagrees with the unshifted expression `-σ_0^z`,
since `(H_C)_{0,0} = 0 ≠ -1 = (-σ_0^z)_{0,0}`. -/
theorem qubo_naive_ising_ne_costHamiltonian :
    costHamiltonian (fun z : Fin 1 → Bool => bitVal ℝ (z 0)) ≠ -(sigmaZ (n := 1) 0) := by
  intro heq
  have h0 := congrFun (congrFun heq (fun _ => false)) (fun _ => false)
  rw [costHamiltonian_apply, Matrix.neg_apply, sigmaZ_eq_diagonal] at h0
  simp [bitVal, signVal] at h0

/-- Asymptotic optimality of QAOA for the CVP refinement Hamiltonian (`main.tex:279, 446`):
as depth `p → ∞`, the optimal QAOA expectation value on `cvpHamiltonian` converges to the exact
unit-neighborhood minimum `min_z ‖t - v_new(z)‖² ≤ ‖t - b_op‖²`. -/
theorem tendsto_qaoaInfExpect_cvp {m n : ℕ} (t bop : EuclideanSpace ℝ (Fin m))
    (κ : Fin n → ℤ) (d : Fin n → EuclideanSpace ℝ (Fin m)) :
    Filter.Tendsto (qaoaInfExpect (refinementCost t bop κ d)) Filter.atTop
        (nhds (minCost (refinementCost t bop κ d))) ∧
      minCost (refinementCost t bop κ d) ≤ ‖t - bop‖ ^ 2 := by
  refine ⟨tendsto_qaoaInfExpect _, ?_⟩
  rw [← refinementCost_zero t bop κ d]
  exact minCost_le (refinementCost t bop κ d) (fun _ => false)

/-! ### Sections 5.2–5.3: Refinement Probability `q` and Expected Query Count `1 / q` -/

/-- Section 5.2 (`main.tex:593`): the set of bitstrings `z ∈ {0, 1}^n` whose corresponding
lattice vector `v_new(z)` strictly improves upon the classical approximation `b_op`. -/
noncomputable def refinementSet {m n : ℕ} (t bop : EuclideanSpace ℝ (Fin m))
    (κ : Fin n → ℤ) (d : Fin n → EuclideanSpace ℝ (Fin m)) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun z => refinementCost t bop κ d z < ‖t - bop‖ ^ 2

/-- Section 5.2 (`main.tex:593`): the probability `q` that measuring the `p`-layer QAOA state
for `cvpHamiltonian` yields a strict refinement over `b_op`. -/
noncomputable def refinementProb {m n : ℕ} (t bop : EuclideanSpace ℝ (Fin m))
    (κ : Fin n → ℤ) (d : Fin n → EuclideanSpace ℝ (Fin m))
    (p : ℕ) (γ β : Fin p → ℝ) : ℝ :=
  measureProb (qaoaState (cvpHamiltonian t bop κ d) p γ β) (refinementSet t bop κ d)

theorem refinementProb_nonneg {m n : ℕ} (t bop : EuclideanSpace ℝ (Fin m))
    (κ : Fin n → ℤ) (d : Fin n → EuclideanSpace ℝ (Fin m))
    (p : ℕ) (γ β : Fin p → ℝ) :
    0 ≤ refinementProb t bop κ d p γ β :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem refinementProb_le_one {m n : ℕ} (t bop : EuclideanSpace ℝ (Fin m))
    (κ : Fin n → ℤ) (d : Fin n → EuclideanSpace ℝ (Fin m))
    (p : ℕ) (γ β : Fin p → ℝ) :
    refinementProb t bop κ d p γ β ≤ 1 := by
  rw [refinementProb, ← measureProb_qaoaState_univ (cvpHamiltonian_isHermitian t bop κ d) p γ β]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

/-- When `b_op` is already optimal in the unit neighborhood (`main.tex:586`), `refinementSet` is
empty and `refinementProb` vanishes identically. -/
theorem refinementProb_eq_zero_of_optimal {m n : ℕ} (t bop : EuclideanSpace ℝ (Fin m))
    (κ : Fin n → ℤ) (d : Fin n → EuclideanSpace ℝ (Fin m))
    (hopt : ∀ z : Fin n → Bool, ‖t - bop‖ ^ 2 ≤ refinementCost t bop κ d z)
    (p : ℕ) (γ β : Fin p → ℝ) :
    refinementProb t bop κ d p γ β = 0 := by
  have hempty : refinementSet t bop κ d = ∅ := by
    rw [refinementSet, Finset.filter_eq_empty_iff]
    intro z _
    exact not_lt.mpr (hopt z)
  simp [refinementProb, hempty, measureProb]

/-- At zero angles (`γ = 0`, `β = 0`), QAOA samples uniformly over `{0, 1}^n`, giving refinement
probability `|refinementSet| / 2^n`. -/
theorem refinementProb_zero_angles {m n : ℕ} (t bop : EuclideanSpace ℝ (Fin m))
    (κ : Fin n → ℤ) (d : Fin n → EuclideanSpace ℝ (Fin m)) (p : ℕ) :
    refinementProb t bop κ d p 0 0 =
      ((refinementSet t bop κ d).card : ℝ) / (2 : ℝ) ^ n := by
  rw [refinementProb, qaoaState_zero_angles, measureProb_uniformState]

/-- Section 5.3 (`main.tex:597`): for independent circuit queries succeeding with probability
`q ∈ (0, 1]`, the expected number of queries to first success equals `1 / q`. -/
theorem tsum_geometric_expected_queries {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    ∑' k : ℕ, ((k + 1 : ℝ) * (1 - q) ^ k * q) = 1 / q := by
  by_cases h1 : q = 1
  · subst h1
    have hterm : (fun k : ℕ => ((k + 1 : ℝ) * (1 - 1) ^ k * 1)) =
        fun k : ℕ => if k = 0 then (1 : ℝ) else 0 := by
      funext k
      cases k <;> simp
    rw [hterm, tsum_ite_eq]
    norm_num
  · have hlt : q < 1 := lt_of_le_of_ne hq1 h1
    have hr0 : 0 ≤ 1 - q := by linarith
    have hr1 : 1 - q < 1 := by linarith
    have hnorm : ‖(1 - q : ℝ)‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1
    have hgeom : HasSum (fun k : ℕ => (1 - q) ^ k) (1 - (1 - q))⁻¹ :=
      hasSum_geometric_of_lt_one hr0 hr1
    have hlin : HasSum (fun k : ℕ => (k : ℝ) * (1 - q) ^ k)
        ((1 - q) / (1 - (1 - q)) ^ 2) :=
      hasSum_coe_mul_geometric_of_norm_lt_one hnorm
    have hsum := (hlin.add hgeom).mul_right q
    have hfun : (fun k : ℕ => ((k : ℝ) * (1 - q) ^ k + (1 - q) ^ k) * q) =
        fun k : ℕ => ((k + 1 : ℝ) * (1 - q) ^ k * q) := by
      funext k; ring
    rw [hfun] at hsum
    have hval : ((1 - q) / (1 - (1 - q)) ^ 2 + (1 - (1 - q))⁻¹) * q = 1 / q := by
      have hsub : 1 - (1 - q) = q := by ring
      rw [hsub]
      field_simp [hq0.ne']
      ring
    rw [hsum.tsum_eq, hval]

/-! ### End-to-End Refinement Over Babai's Bound and Non-Degenerate 2D Witness -/

/-- End-to-end guarantee combining Sections 4.1 and 4.2 (`main.tex:357, 376, 593`): given a
`1`-LLL reduced basis `D` and a Babai nearest-plane point `b_op` for target `t`, any
bitstring `z ∈ refinementSet t b_op κ (matrixCols D)` produces a lattice vector
`v_new ∈ L(D)` strictly closer to `t` than `b_op`, and therefore strictly tighter than Babai's
`2 (2 / √3)^n dist(L(D), t)` approximation bound. -/
theorem refinement_strictly_improves_babai {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℝ)
    (hred : Cslib.Algorithms.LatticeReduction.IsReduced 1 (matrixCols D))
    (t bop : EuclideanSpace ℝ (Fin m))
    (hnp : Cslib.Algorithms.LatticeReduction.IsNearestPlane (matrixCols D) t bop)
    (κ : Fin n → ℤ) {z : Fin n → Bool}
    (hz : z ∈ refinementSet t bop κ (matrixCols D)) :
    refinementVector bop κ (matrixCols D) z ∈ latticeOfMatrix D ∧
      ‖t - refinementVector bop κ (matrixCols D) z‖ < ‖t - bop‖ ∧
      ‖t - refinementVector bop κ (matrixCols D) z‖ <
        2 * (2 / Real.sqrt 3) ^ n * latticeDist (latticeOfMatrix D) t := by
  have hlat_eq : latticeOfMatrix D = Submodule.span ℤ (Set.range (matrixCols D)) := by
    ext v
    rw [mem_latticeOfMatrix_iff, Submodule.mem_span_range_iff_exists_fun]
    simp only [eq_comm]
  have hbop_mem : bop ∈ latticeOfMatrix D := hlat_eq.symm ▸ hnp.mem_span
  have hlt_sq : ‖t - refinementVector bop κ (matrixCols D) z‖ ^ 2 < ‖t - bop‖ ^ 2 :=
    (Finset.mem_filter.mp hz).2
  have hlt : ‖t - refinementVector bop κ (matrixCols D) z‖ < ‖t - bop‖ := by
    by_contra hge
    push Not at hge
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hge 2
    linarith
  have hbabai := isApproxCVPSolution_of_isNearestPlane_one hred hnp
  have hdist : ‖t - bop‖ ≤ 2 * (2 / Real.sqrt 3) ^ n * latticeDist (latticeOfMatrix D) t := by
    rw [hlat_eq]
    simpa [norm_sub_rev] using hbabai.norm_sub_le
  exact ⟨refinementVector_mem_lattice D hbop_mem κ z, hlt, lt_of_lt_of_le hlt hdist⟩

/-- Non-degenerate 2-qubit CVP refinement witness: on the `(3/4)`-LLL reduced sheared lattice
`D = !![2, 1; 0, 2]` with target `t = (1, 1)` and Babai nearest-plane point `b_op = (0, 0)`,
the exact Babai rounding signs `κ = ![1, 1]` yield a genuine strict refinement
`z = ![false, true] ↦ (1, 2) ∈ L(D)` with `‖t - v_new‖² = 1 < 2 = ‖t - b_op‖²`, strict
improvement in `minCost`, and positive refinement probability at depth `p = 0`. -/
theorem cvpRefinement_nonvacuity_witness_2d :
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j =>
      if i = 0 then (if j = 0 then 2 else 1) else (if j = 0 then 0 else 2)
    let t : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let bop : EuclideanSpace ℝ (Fin 2) := 0
    let κ : Fin 2 → ℤ := fun j =>
      babaiSign (inner ℝ (gramSchmidt ℝ (matrixCols D) j) t /
        ‖gramSchmidt ℝ (matrixCols D) j‖ ^ 2) 0
    LinearIndependent ℝ (matrixCols D) ∧
      Cslib.Algorithms.LatticeReduction.IsReduced (3 / 4) (matrixCols D) ∧
      Cslib.Algorithms.LatticeReduction.IsNearestPlane (matrixCols D) t bop ∧
      κ = ![1, 1] ∧
      (![false, true] : Fin 2 → Bool) ∈ refinementSet t bop κ (matrixCols D) ∧
      minCost (refinementCost t bop κ (matrixCols D)) < ‖t - bop‖ ^ 2 ∧
      0 < refinementProb t bop κ (matrixCols D) 0 0 0 := by
  intro D t bop κ
  obtain ⟨hli, -, hred, -⟩ := lattice_nonvacuity_witness_2d
  have hgs0 : gramSchmidt ℝ (matrixCols D) 0 = WithLp.toLp 2 ![2, 0] := by
    change gramSchmidt ℝ (matrixCols D) (⊥ : Fin 2) = WithLp.toLp 2 ![2, 0]
    rw [gramSchmidt_bot]
    ext i; fin_cases i <;> simp [D, matrixCols_apply, bot_eq_zero]
  have hgs1 : gramSchmidt ℝ (matrixCols D) 1 = WithLp.toLp 2 ![0, 2] := by
    symm
    refine eq_gramSchmidt_of_sub_mem_of_mem_orthogonal (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2))
      (ι := Fin 2) ?_ ?_
    · have hsub : WithLp.toLp 2 (![0, 2] : Fin 2 → ℝ) - matrixCols D 1 =
          (-(1 / 2) : ℝ) • matrixCols D 0 := by
        ext i; fin_cases i <;> simp [D, matrixCols_apply]
      rw [hsub]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp, rfl⟩)
    · rw [Submodule.mem_orthogonal']
      intro u hu
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨j, hj, rfl⟩
        have hj0 : j = 0 := by fin_cases j <;> simp_all
        subst hj0
        simp [PiLp.inner_apply, D, matrixCols_apply]
      · exact inner_zero_right _
      · intro x y _ _ hx hy; rw [inner_add_right, hx, hy, add_zero]
      · intro a x _ hx; rw [inner_smul_right, hx, mul_zero]
  have hnp : Cslib.Algorithms.LatticeReduction.IsNearestPlane (matrixCols D) t bop := by
    refine ⟨?_, fun i => ?_⟩
    · exact Submodule.zero_mem _
    · fin_cases i
      · change |inner ℝ (gramSchmidt ℝ (matrixCols D) 0) (t - bop)| ≤
          ‖gramSchmidt ℝ (matrixCols D) 0‖ ^ 2 / 2
        rw [hgs0]
        have hin : inner ℝ (WithLp.toLp 2 (![2, 0] : Fin 2 → ℝ)) (t - bop) = 2 := by
          simp [PiLp.inner_apply, Fin.sum_univ_two, t, bop]
        have hno : ‖WithLp.toLp 2 (![2, 0] : Fin 2 → ℝ)‖ ^ 2 = 4 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
        rw [hin, hno]; norm_num
      · change |inner ℝ (gramSchmidt ℝ (matrixCols D) 1) (t - bop)| ≤
          ‖gramSchmidt ℝ (matrixCols D) 1‖ ^ 2 / 2
        rw [hgs1]
        have hin : inner ℝ (WithLp.toLp 2 (![0, 2] : Fin 2 → ℝ)) (t - bop) = 2 := by
          simp [PiLp.inner_apply, Fin.sum_univ_two, t, bop]
        have hno : ‖WithLp.toLp 2 (![0, 2] : Fin 2 → ℝ)‖ ^ 2 = 4 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
        rw [hin, hno]; norm_num
  have hκ0 : κ 0 = 1 := by
    simp only [κ, hgs0, babaiSign]
    have hin : inner ℝ (WithLp.toLp 2 (![2, 0] : Fin 2 → ℝ)) t = 2 := by
      simp [PiLp.inner_apply, Fin.sum_univ_two, t]
    have hno : ‖WithLp.toLp 2 (![2, 0] : Fin 2 → ℝ)‖ ^ 2 = 4 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
    rw [hin, hno]; norm_num
  have hκ1 : κ 1 = 1 := by
    simp only [κ, hgs1, babaiSign]
    have hin : inner ℝ (WithLp.toLp 2 (![0, 2] : Fin 2 → ℝ)) t = 2 := by
      simp [PiLp.inner_apply, Fin.sum_univ_two, t]
    have hno : ‖WithLp.toLp 2 (![0, 2] : Fin 2 → ℝ)‖ ^ 2 = 4 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
    rw [hin, hno]; norm_num
  have hbop_sq : ‖t - bop‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [t, bop]; norm_num
  have hcost_z : refinementCost t bop κ (matrixCols D) ![false, true] = 1 := by
    rw [refinementCost_eq_sum, Fin.sum_univ_two]
    simp [Fin.sum_univ_two, t, bop, hκ1, D, matrixCols_apply, bitVal]
    norm_num
  have hmem : (![false, true] : Fin 2 → Bool) ∈ refinementSet t bop κ (matrixCols D) := by
    rw [refinementSet, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [hcost_z, hbop_sq]; norm_num⟩
  have hmin_lt : minCost (refinementCost t bop κ (matrixCols D)) < ‖t - bop‖ ^ 2 := by
    have hle := minCost_le (refinementCost t bop κ (matrixCols D)) (![false, true] : Fin 2 → Bool)
    linarith
  have hprob_pos : 0 < refinementProb t bop κ (matrixCols D) 0 0 0 := by
    rw [refinementProb_zero_angles]
    have hcard : 0 < (refinementSet t bop κ (matrixCols D)).card :=
      Finset.card_pos.mpr ⟨_, hmem⟩
    have hcard_real : (0 : ℝ) < ((refinementSet t bop κ (matrixCols D)).card : ℝ) := by
      exact_mod_cast hcard
    positivity
  have hκ_eq : κ = ![1, 1] := by ext j; fin_cases j <;> simp [hκ0, hκ1]
  exact ⟨hli, hred, hnp, hκ_eq, hmem, hmin_lt, hprob_pos⟩

end Papers.arxiv_2503_08403
