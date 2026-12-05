module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Mane, "Solutions of inhomogeneous
   linear difference equations using Green's functions", arXiv:2503.19231v1,
   https://arxiv.org/abs/2503.19231v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.Casoratian
public import Mathlib.Data.Int.Interval

/-!
# Section 2: Inhomogeneous Linear Difference Equations and Green's Functions

This module formalizes Section 2 (`\label{sec:lineq}`, lines 142–295) of S. R. Mane,
"Solutions of inhomogeneous linear difference equations using Green's functions"
(`arXiv:2503.19231v1`), proved under standard Lean axioms over a field `K` and order `d ≥ 2`:
$$\sum_{k = 0}^{d} c_k(n)\, f(n - k) = r(n) \qquad (n \in \mathbb{Z}),$$
assuming $c_0(n) \ne 0$ and $c_d(n) \ne 0$ for all $n \in \mathbb{Z}$.

## Main declarations

* `Papers.arxiv_2503_19231.evalOp_eq_split`, `Papers.arxiv_2503_19231.eq_diff_eq_inhom`,
  `Papers.arxiv_2503_19231.eq_diff_eq_hom`,
  `Papers.arxiv_2503_19231.fundamental_solutions_span`,
  `Papers.arxiv_2503_19231.canonical_basis_properties`,
  `Papers.arxiv_2503_19231.complementary_solution_eq_init`,
  `Papers.arxiv_2503_19231.particular_solution_unique`,
  `Papers.arxiv_2503_19231.full_solution_decomp`: equations, bases, and `f = C + P`.
* `Papers.arxiv_2503_19231.retardedDetMatrix`, `Papers.arxiv_2503_19231.retardedDet`,
  `Papers.arxiv_2503_19231.advancedDetMatrix`, `Papers.arxiv_2503_19231.advancedDet`,
  `Papers.arxiv_2503_19231.isHomSol_retardedDet`,
  `Papers.arxiv_2503_19231.isHomSol_advancedDet`,
  `Papers.arxiv_2503_19231.retardedDet_div_invariant`,
  `Papers.arxiv_2503_19231.advancedDet_div_invariant`: retarded and advanced determinants.
* `Papers.arxiv_2503_19231.retardedGreen`, `Papers.arxiv_2503_19231.retardedGreenRaw`,
  `Papers.arxiv_2503_19231.retardedGreen_delta_eq`,
  `Papers.arxiv_2503_19231.retardedGreen_unique_from_boundary`,
  `Papers.arxiv_2503_19231.retardedParticular`,
  `Papers.arxiv_2503_19231.retarded_particular_solves`: retarded Green's function and sum.
* `Papers.arxiv_2503_19231.advancedGreen`, `Papers.arxiv_2503_19231.advancedGreenRaw`,
  `Papers.arxiv_2503_19231.advancedGreen_shift_delta_eq`,
  `Papers.arxiv_2503_19231.advancedGreen_unique_from_boundary`,
  `Papers.arxiv_2503_19231.advancedParticular`,
  `Papers.arxiv_2503_19231.advanced_particular_solves`: advanced Green's function and sum.
* `Papers.arxiv_2503_19231.greenParticular`, `Papers.arxiv_2503_19231.greenFullSol`,
  `Papers.arxiv_2503_19231.full_solution_piecewise_solves`,
  `Papers.arxiv_2503_19231.full_solution_piecewise_unique`,
  `Papers.arxiv_2503_19231.determinant_ratios_basis_invariant`,
  `Papers.arxiv_2503_19231.green_functions_basis_invariant`: full solution and basis invariance.
* `Papers.arxiv_2503_19231.ex3Coeffs`, `Papers.arxiv_2503_19231.ex3Basis`,
  `Papers.arxiv_2503_19231.nonvacuity_ex3Witness`,
  `Papers.arxiv_2503_19231.erratum_raw_retarded_ne_zero_at_sub_order`,
  `Papers.arxiv_2503_19231.erratum_raw_advanced_ne_zero_at_add_order`,
  `Papers.arxiv_2503_19231.erratum_raw_advanced_ne_zero_neg_node`: variable-coefficient carrier,
  non-vacuity witness, and discrepancy counterexamples.

## Source correspondence

Section 2 (`\label{sec:lineq}`, lines 142–295) of `arXiv:2503.19231v1`:
* `\label{eq:diff_eq_inhom}`, `\label{eq:cs}` (L142–183):
  `evalOp_eq_split`, `eq_diff_eq_inhom`, `eq_diff_eq_hom`, `fundamental_solutions_span`,
  `canonical_basis_properties`, `complementary_solution_eq_init`, `particular_solution_unique`,
  `full_solution_decomp`.
* Subsection 2.1: `retardedDetMatrix`, `retardedDet`, `retardedGreen`, `retardedGreenRaw`,
  `retardedGreen_vanishes_window`, `retardedGreen_vanishes_lt`, `retardedGreen_diag`,
  `retardedGreen_hom_of_gt`, `retardedGreen_delta_eq`, `retardedGreen_eq_raw_of_sub_le`,
  `retardedGreen_unique_from_boundary`, `retardedParticular`, `retarded_particular_solves`.
* Subsection 2.2:
  `advancedDetMatrix`, `advancedDet`, `advancedGreen`, `advancedGreenRaw`,
  `advancedGreen_vanishes_window`, `advancedGreen_vanishes_gt`, `advancedGreen_diag`,
  `advancedGreen_hom_of_lt`, `advancedGreen_shift_delta_eq`, `advancedGreen_eq_raw_of_le_add`,
  `advancedGreen_unique_from_boundary`, `advancedParticular`, `advanced_particular_solves`.
* Subsection 2.3: `greenParticular`, `greenFullSol`,
  `full_solution_piecewise_solves`, `full_solution_piecewise_unique`.
* Subsection 2.4: `retardedDet_div_invariant`, `advancedDet_div_invariant`,
  `determinant_ratios_basis_invariant`, `green_functions_basis_invariant`.

## Formalization Notes

* Subsection 2.1 (`\label{eq:Gret_sol}`, `arXiv:2503.19231v1`): the un-cutoff ratio
  `(c₀ m)⁻¹ * (Δ_r(m, n) / Δ_r(m, m))` omits the causal cutoff `0` for `n < m`, even though the
  sum upper limit states `G_r(n, m) = 0` for `n < m` and `\label{eq:diff_eq_Gret}` requires unit
  impulse at `n = m`. `Papers.arxiv_2503_19231.erratum_raw_retarded_ne_zero_at_sub_order`
  refutes both at `n = m - 2` and `n = m` on `ex3Coeffs`.
* Subsection 2.2 (`\label{eq:Gadv_sol}`, `arXiv:2503.19231v1`): the un-cutoff ratio
  `(c_d(m + d))⁻¹ * (Δ_a(m, n) / Δ_a(m, m))` omits the anticausal cutoff `0` for `m < n`, and
  prose after condition (1) writes `G_r(n, m)` instead of `G_a(n, m)`.
  `Papers.arxiv_2503_19231.erratum_raw_advanced_ne_zero_at_add_order` refutes the un-cutoff
  formula at `n = m + 2`, and `Papers.arxiv_2503_19231.erratum_raw_advanced_ne_zero_neg_node`
  specializes to negative nodes `m = -3`, `n = -1`.
-/

public section

namespace Papers.arxiv_2503_19231

open LinearDifference

private lemma ite_true_eq {α : Type*} {p : Prop} [Decidable p] {a b : α} (hp : p) :
    (if p then a else b) = a := ite_eq_left_iff.mpr fun hnp ↦ absurd hp hnp

private lemma ite_false_eq {α : Type*} {p : Prop} [Decidable p] {a b : α} (hnp : ¬ p) :
    (if p then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp hnp

/-! ### Difference equations, fundamental bases, and `C + P` decomposition -/

section EquationsAndBases

variable {K : Type*} [Field K]

/-- Explicit head, interior, and tail decomposition of `evalOp d c f n` for order `d ≥ 2`:
`c₀(n)f(n) + ∑_{k=1}^{d-1} c_k(n)f(n - k) + c_d(n)f(n - d)`. -/
theorem evalOp_eq_split {d : ℕ} (hd : 2 ≤ d) (c : Fin (d + 1) → ℤ → K) (f : ℤ → K) (n : ℤ) :
    evalOp d c f n =
      c 0 n * f n + (∑ k : Fin (d - 1), c ⟨k.val + 1, by omega⟩ n * f (n - ((k : ℤ) + 1))) +
        c (Fin.last d) n * f (n - d) := by
  have hd1 : d - 1 + 1 = d := by omega
  let e : Fin ((d - 1) + 1) ≃ Fin d := finCongr hd1
  rw [evalOp_apply, Fin.sum_univ_succ, Fin.val_zero, Int.ofNat_zero, sub_zero,
    ← Equiv.sum_comp e, Fin.sum_univ_castSucc]
  have hmid : (∑ k : Fin (d - 1), c (e k.castSucc).succ n * f (n - ((e k.castSucc).succ : ℤ))) =
      ∑ k : Fin (d - 1), c ⟨k.val + 1, by omega⟩ n * f (n - ((k : ℤ) + 1)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hidx : (e k.castSucc).succ = ⟨k.val + 1, by omega⟩ := by ext; simp [e]
    rw [show (((e k.castSucc).succ : Fin (d + 1)) : ℤ) = (k : ℤ) + 1 by rw [hidx]; simp, hidx]
  have hlast : (e (Fin.last (d - 1))).succ = Fin.last d := by ext; simp [e, hd1]
  rw [hmid, hlast, show ((Fin.last d : Fin (d + 1)) : ℤ) = (d : ℤ) by simp, add_assoc]

/-- Characterization of an inhomogeneous linear difference equation of order `d ≥ 2`, bridging
`IsInhomSol d c r f` with `c₀(n)f(n) + c₁(n)f(n - 1) + ⋯ + c_d(n)f(n - d) = r(n)`. -/
theorem eq_diff_eq_inhom {d : ℕ} (hd : 2 ≤ d) (c : Fin (d + 1) → ℤ → K) (r f : ℤ → K) :
    IsInhomSol d c r f ↔ ∀ n : ℤ,
      c 0 n * f n + (∑ k : Fin (d - 1), c ⟨k.val + 1, by omega⟩ n * f (n - ((k : ℤ) + 1))) +
        c (Fin.last d) n * f (n - d) = r n := by
  rw [isInhomSol_iff]; exact forall_congr' fun n ↦ by rw [evalOp_eq_split hd c f n]

/-- Characterization of a homogeneous linear difference equation of order `d ≥ 2`, bridging
`IsHomSol d c f` with `c₀(n)f(n) + c₁(n)f(n - 1) + ⋯ + c_d(n)f(n - d) = 0`. -/
theorem eq_diff_eq_hom {d : ℕ} (hd : 2 ≤ d) (c : Fin (d + 1) → ℤ → K) (f : ℤ → K) :
    IsHomSol d c f ↔ ∀ n : ℤ,
      c 0 n * f n + (∑ k : Fin (d - 1), c ⟨k.val + 1, by omega⟩ n * f (n - ((k : ℤ) + 1))) +
        c (Fin.last d) n * f (n - d) = 0 := by
  rw [← isInhomSol_zero_iff]; exact eq_diff_eq_inhom hd c 0 f

/-- Any `d` linearly independent homogeneous solutions `F` of a nondegenerate order-`d` difference
equation span every homogeneous solution `g` uniquely as a `K`-linear combination. -/
theorem fundamental_solutions_span {d : ℕ} {c : Fin (d + 1) → ℤ → K}
    (hc0 : ∀ n, c 0 n ≠ 0) (hcd : ∀ n, c (Fin.last d) n ≠ 0)
    {F : Fin d → (ℤ → K)} (hF : ∀ j, IsHomSol d c (F j)) (hli : LinearIndependent K F)
    {g : ℤ → K} (hg : IsHomSol d c g) :
    ∃! β : Fin d → K, ∀ n : ℤ, g n = ∑ j : Fin d, β j * F j n :=
  existsUnique_linearCombination_of_linearIndependent hc0 hcd hF hli hg

/-- The canonical basis `canonBasis d c` consists of `d` linearly independent homogeneous
solutions satisfying `B_i(n) = δ_{i, n}` for `0 ≤ n < d`. -/
theorem canonical_basis_properties {d : ℕ} {c : Fin (d + 1) → ℤ → K}
    (hc0 : ∀ n, c 0 n ≠ 0) (hcd : ∀ n, c (Fin.last d) n ≠ 0) :
    (∀ i : Fin d, IsHomSol d c (canonBasis d c i)) ∧
      (∀ i : Fin d, ∀ n : ℤ, 0 ≤ n → n < (d : ℤ) →
        canonBasis d c i n = if (i : ℤ) = n then 1 else 0) ∧
      LinearIndependent K (canonBasis d c) := by
  refine ⟨isHomSol_canonBasis hc0 hcd, fun i n hn0 hnd ↦ ?_, linearIndependent_canonBasis hc0 hcd⟩
  let j : Fin d := ⟨n.toNat, by omega⟩
  rw [show n = (j : ℤ) by simp [j]; omega, canonBasis_apply_fin]
  simp only [show (j = i) ↔ ((i : ℤ) = (j : ℤ)) from
    ⟨fun h ↦ by rw [h], fun h ↦ Fin.ext (by omega)⟩]

/-- The complementary solution `complementarySol d c α` is a homogeneous solution matching the
prescribed initial values `α` on `0, ..., d - 1`. -/
theorem complementary_solution_eq_init {d : ℕ} {c : Fin (d + 1) → ℤ → K}
    (hc0 : ∀ n, c 0 n ≠ 0) (hcd : ∀ n, c (Fin.last d) n ≠ 0) (α : Fin d → K) :
    IsHomSol d c (complementarySol d c α) ∧ ∀ i : Fin d, complementarySol d c α (i : ℤ) = α i :=
  ⟨isHomSol_complementarySol hc0 hcd α, complementarySol_apply_fin d c α⟩

/-- Requiring a particular solution of `evalOp d c f = r` to vanish on `0, ..., d - 1`
determines it uniquely across all `ℤ`. -/
theorem particular_solution_unique {d : ℕ} {c : Fin (d + 1) → ℤ → K}
    (hc0 : ∀ n, c 0 n ≠ 0) (hcd : ∀ n, c (Fin.last d) n ≠ 0)
    {r P₁ P₂ : ℤ → K} (hP₁ : IsInhomSol d c r P₁) (hP₂ : IsInhomSol d c r P₂)
    (hvan₁ : ∀ i : Fin d, P₁ (i : ℤ) = 0) (hvan₂ : ∀ i : Fin d, P₂ (i : ℤ) = 0) : P₁ = P₂ :=
  eq_of_isInhomSol_eqOn hc0 hcd hP₁ hP₂ 0 fun i ↦ by rw [zero_add, hvan₁ i, hvan₂ i]

/-- Decomposition `f = C + P` of an arbitrary inhomogeneous solution matching `α` on
`0, ..., d - 1`, where `C = complementarySol d c α` and `P` vanishes on `0, ..., d - 1`. -/
theorem full_solution_decomp {d : ℕ} {c : Fin (d + 1) → ℤ → K}
    (hc0 : ∀ n, c 0 n ≠ 0) (hcd : ∀ n, c (Fin.last d) n ≠ 0)
    {r f : ℤ → K} (hf : IsInhomSol d c r f) (α : Fin d → K)
    (hinit : ∀ i : Fin d, f (i : ℤ) = α i) :
    ∃! P : ℤ → K, IsInhomSol d c r P ∧ (∀ i : Fin d, P (i : ℤ) = 0) ∧
      ∀ n : ℤ, f n = complementarySol d c α n + P n := by
  have hvan0 : ∀ i : Fin d, solveFrom d c r 0 0 (i : ℤ) = 0 := fun i ↦ by
    have h0 := solveFrom_eq_init d c r 0 0 i; rw [zero_add] at h0; exact h0
  refine ⟨solveFrom d c r 0 0, ⟨isInhomSol_solveFrom hc0 hcd 0 0, hvan0,
    fun n ↦ congrFun (eq_complementarySol_add_particular hc0 hcd hf hinit) n⟩, fun P' hP' ↦ ?_⟩
  exact particular_solution_unique hc0 hcd hP'.1 (isInhomSol_solveFrom hc0 hcd 0 0) hP'.2.1 hvan0

end EquationsAndBases

/-! ### Retarded and advanced determinants -/

section Determinants

section MatrixDefs

variable {K : Type*}

/-- The `d × d` retarded determinant matrix of `F : Fin d → (ℤ → K)` at `(m, n)`, placing
`m - d + 1, ..., m - 1` in the first `d - 1` rows and `n` in the last row. -/
def retardedDetMatrix (d : ℕ) (F : Fin d → (ℤ → K)) (m n : ℤ) : Matrix (Fin d) (Fin d) K :=
  Matrix.of fun i j ↦ if (i : ℕ) + 1 < d then F j (m - (d : ℤ) + 1 + i) else F j n

theorem retardedDetMatrix_def (d : ℕ) (F : Fin d → (ℤ → K)) (m n : ℤ) :
    retardedDetMatrix d F m n = Matrix.of fun (i j : Fin d) ↦
      if (i : ℕ) + 1 < d then F j (m - (d : ℤ) + 1 + i) else F j n := by rfl

@[simp, grind =] theorem retardedDetMatrix_apply (d : ℕ) (F : Fin d → (ℤ → K)) (m n : ℤ)
    (i j : Fin d) : retardedDetMatrix d F m n i j =
      if (i : ℕ) + 1 < d then F j (m - (d : ℤ) + 1 + i) else F j n := by rfl

/-- Initial-row entry formula for `retardedDetMatrix` when `(i : ℕ) + 1 < d`. -/
theorem retardedDetMatrix_apply_lt {d : ℕ} (F : Fin d → (ℤ → K)) (m n : ℤ)
    {i : Fin d} (hi : (i : ℕ) + 1 < d) (j : Fin d) :
    retardedDetMatrix d F m n i j = F j (m - (d : ℤ) + 1 + i) := by
  rw [retardedDetMatrix_apply, ite_true_eq hi]

/-- Last-row entry formula for `retardedDetMatrix` on `Fin (d + 1)`. -/
theorem retardedDetMatrix_apply_last (d : ℕ) (F : Fin (d + 1) → (ℤ → K)) (m n : ℤ)
    (j : Fin (d + 1)) : retardedDetMatrix (d + 1) F m n (Fin.last d) j = F j n := by
  rw [retardedDetMatrix_apply, ite_false_eq (by simp)]

/-- At `n = m`, `retardedDetMatrix d F m m` coincides with `casoratianMatrix d F (m - (d - 1))`. -/
theorem retardedDetMatrix_self (d : ℕ) (F : Fin d → (ℤ → K)) (m : ℤ) :
    retardedDetMatrix d F m m = casoratianMatrix d F (m - ((d : ℤ) - 1)) := by
  ext i j; rw [retardedDetMatrix_apply, casoratianMatrix_apply]
  have hilt : (i : ℕ) < d := i.isLt
  split_ifs with hi <;> congr 1 <;> omega

/-- The `d × d` advanced determinant matrix of `F : Fin d → (ℤ → K)` at `(m, n)`, placing
`m + d - 1, ..., m + 1` in the first `d - 1` rows and `n` in the last row. -/
def advancedDetMatrix (d : ℕ) (F : Fin d → (ℤ → K)) (m n : ℤ) : Matrix (Fin d) (Fin d) K :=
  Matrix.of fun i j ↦ if (i : ℕ) + 1 < d then F j (m + (d : ℤ) - 1 - i) else F j n

theorem advancedDetMatrix_def (d : ℕ) (F : Fin d → (ℤ → K)) (m n : ℤ) :
    advancedDetMatrix d F m n = Matrix.of fun (i j : Fin d) ↦
      if (i : ℕ) + 1 < d then F j (m + (d : ℤ) - 1 - i) else F j n := by rfl

@[simp, grind =] theorem advancedDetMatrix_apply (d : ℕ) (F : Fin d → (ℤ → K)) (m n : ℤ)
    (i j : Fin d) : advancedDetMatrix d F m n i j =
      if (i : ℕ) + 1 < d then F j (m + (d : ℤ) - 1 - i) else F j n := by rfl

/-- Initial-row entry formula for `advancedDetMatrix` when `(i : ℕ) + 1 < d`. -/
theorem advancedDetMatrix_apply_lt {d : ℕ} (F : Fin d → (ℤ → K)) (m n : ℤ)
    {i : Fin d} (hi : (i : ℕ) + 1 < d) (j : Fin d) :
    advancedDetMatrix d F m n i j = F j (m + (d : ℤ) - 1 - i) := by
  rw [advancedDetMatrix_apply, ite_true_eq hi]

/-- Last-row entry formula for `advancedDetMatrix` on `Fin (d + 1)`. -/
theorem advancedDetMatrix_apply_last (d : ℕ) (F : Fin (d + 1) → (ℤ → K)) (m n : ℤ)
    (j : Fin (d + 1)) : advancedDetMatrix (d + 1) F m n (Fin.last d) j = F j n := by
  rw [advancedDetMatrix_apply, ite_false_eq (by simp)]

/-- At `n = m`, `advancedDetMatrix d F m m` reverses the rows of `casoratianMatrix d F m`. -/
theorem advancedDetMatrix_self (d : ℕ) (F : Fin d → (ℤ → K)) (m : ℤ) :
    advancedDetMatrix d F m m = (casoratianMatrix d F m).submatrix Fin.rev id := by
  ext i j; rw [advancedDetMatrix_apply, Matrix.submatrix_apply, id_eq, casoratianMatrix_apply,
    Fin.val_rev]
  have hilt : (i : ℕ) < d := i.isLt
  split_ifs with hi <;> congr 1 <;> omega

end MatrixDefs

section CommRing

variable {K : Type*} [CommRing K]

/-- The retarded determinant `(retardedDetMatrix d F m n).det` of `F` at `(m, n)`. -/
def retardedDet (d : ℕ) (F : Fin d → (ℤ → K)) (m n : ℤ) : K := (retardedDetMatrix d F m n).det

theorem retardedDet_def (d : ℕ) (F : Fin d → (ℤ → K)) (m n : ℤ) :
    retardedDet d F m n = (retardedDetMatrix d F m n).det := by rfl

theorem retardedDet_apply (d : ℕ) (F : Fin d → (ℤ → K)) (m n : ℤ) :
    retardedDet d F m n = (retardedDetMatrix d F m n).det := by rfl

/-- At `n = m`, `retardedDet d F m m` equals `casoratian d F (m - ((d : ℤ) - 1))`. -/
theorem retardedDet_self (d : ℕ) (F : Fin d → (ℤ → K)) (m : ℤ) :
    retardedDet d F m m = casoratian d F (m - ((d : ℤ) - 1)) := by
  rw [retardedDet_def, casoratian_def, retardedDetMatrix_self]

/-- When `n` lies in `[m - (d - 1), m)`, `retardedDet d F m n = 0` via a repeated nodal row. -/
theorem retardedDet_eq_zero_of_mem_Ico {d : ℕ} (F : Fin d → (ℤ → K)) {m n : ℤ}
    (hlo : m - ((d : ℤ) - 1) ≤ n) (hhi : n < m) : retardedDet d F m n = 0 := by
  set k : ℕ := (n - (m - (d : ℤ) + 1)).toNat
  have hk_lt : k + 1 < d := by omega
  let i₀ : Fin d := ⟨k, by omega⟩
  let i₁ : Fin d := ⟨d - 1, by omega⟩
  have hne : i₀ ≠ i₁ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [i₀, i₁] at hv; omega
  have hrow : retardedDetMatrix d F m n i₀ = retardedDetMatrix d F m n i₁ := by
    ext j; rw [retardedDetMatrix_apply_lt F m n hk_lt j, retardedDetMatrix_apply,
      ite_false_eq (by dsimp [i₁]; omega)]
    dsimp [i₀]; rw [show m - (d : ℤ) + 1 + (k : ℤ) = n by omega]
  rw [retardedDet_def]; exact Matrix.det_zero_of_row_eq hne hrow

/-- Right multiplication of `F` by `M` multiplies `retardedDetMatrix` on the right by `M`. -/
theorem retardedDetMatrix_mul_matrix (d : ℕ) (F : Fin d → (ℤ → K)) (M : Matrix (Fin d) (Fin d) K)
    (m n : ℤ) :
    retardedDetMatrix d (fun j n ↦ ∑ l, M l j * F l n) m n = retardedDetMatrix d F m n * M := by
  ext i j; simp only [retardedDetMatrix_apply, Matrix.mul_apply]
  split_ifs with hi <;> exact Finset.sum_congr rfl fun l _ ↦ mul_comm (M l j) _

/-- Right multiplication of `F` by `M` scales `retardedDet d F m n` by `M.det`. -/
theorem retardedDet_mul_matrix (d : ℕ) (F : Fin d → (ℤ → K)) (M : Matrix (Fin d) (Fin d) K)
    (m n : ℤ) :
    retardedDet d (fun j n ↦ ∑ l, M l j * F l n) m n = retardedDet d F m n * M.det := by
  rw [retardedDet_def, retardedDetMatrix_mul_matrix, Matrix.det_mul, ← retardedDet_def]

/-- For `1 ≤ d`, if every `F j` solves `IsHomSol d c`, then `n ↦ retardedDet d F m n` solves
`IsHomSol d c` via cofactor expansion along the last row. -/
theorem isHomSol_retardedDet {d : ℕ} {c : Fin (d + 1) → ℤ → K} (hd : 1 ≤ d)
    {F : Fin d → (ℤ → K)} (hF : ∀ j, IsHomSol d c (F j)) (m : ℤ) :
    IsHomSol d c (retardedDet d F m) := by
  rw [show retardedDet d F m = fun n ↦ (Matrix.of fun i j : Fin d ↦
      if (i : ℕ) + 1 < d then F j (m - (d : ℤ) + 1 + i) else F j n).det from
    funext fun n ↦ by rw [retardedDet_def, retardedDetMatrix_def]]
  exact isHomSol_det_of_initRows_const hd (fun i j ↦ F j (m - (d : ℤ) + 1 + i)) hF

/-- The advanced determinant `(advancedDetMatrix d F m n).det` of `F` at `(m, n)`. -/
def advancedDet (d : ℕ) (F : Fin d → (ℤ → K)) (m n : ℤ) : K := (advancedDetMatrix d F m n).det

theorem advancedDet_def (d : ℕ) (F : Fin d → (ℤ → K)) (m n : ℤ) :
    advancedDet d F m n = (advancedDetMatrix d F m n).det := by rfl

theorem advancedDet_apply (d : ℕ) (F : Fin d → (ℤ → K)) (m n : ℤ) :
    advancedDet d F m n = (advancedDetMatrix d F m n).det := by rfl

/-- At `n = m`, `advancedDet d F m m` equals `Perm.sign Fin.revPerm * casoratian d F m`. -/
theorem advancedDet_self_eq_sign_mul (d : ℕ) (F : Fin d → (ℤ → K)) (m : ℤ) :
    advancedDet d F m m =
      Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin d)) * casoratian d F m := by
  rw [advancedDet_def, advancedDetMatrix_self, casoratian_def]
  exact Matrix.det_permute Fin.revPerm (casoratianMatrix d F m)

/-- When `n` lies in `(m, m + (d - 1)]`, `advancedDet d F m n = 0` via a repeated nodal row. -/
theorem advancedDet_eq_zero_of_mem_Ioc {d : ℕ} (F : Fin d → (ℤ → K)) {m n : ℤ}
    (hlo : m < n) (hhi : n ≤ m + ((d : ℤ) - 1)) : advancedDet d F m n = 0 := by
  set k : ℕ := (m + (d : ℤ) - 1 - n).toNat
  have hk_lt : k + 1 < d := by omega
  let i₀ : Fin d := ⟨k, by omega⟩
  let i₁ : Fin d := ⟨d - 1, by omega⟩
  have hne : i₀ ≠ i₁ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [i₀, i₁] at hv; omega
  have hrow : advancedDetMatrix d F m n i₀ = advancedDetMatrix d F m n i₁ := by
    ext j; rw [advancedDetMatrix_apply_lt F m n hk_lt j, advancedDetMatrix_apply,
      ite_false_eq (by dsimp [i₁]; omega)]
    dsimp [i₀]; rw [show m + (d : ℤ) - 1 - (k : ℤ) = n by omega]
  rw [advancedDet_def]; exact Matrix.det_zero_of_row_eq hne hrow

/-- Right multiplication of `F` by `M` multiplies `advancedDetMatrix` on the right by `M`. -/
theorem advancedDetMatrix_mul_matrix (d : ℕ) (F : Fin d → (ℤ → K)) (M : Matrix (Fin d) (Fin d) K)
    (m n : ℤ) :
    advancedDetMatrix d (fun j n ↦ ∑ l, M l j * F l n) m n = advancedDetMatrix d F m n * M := by
  ext i j; simp only [advancedDetMatrix_apply, Matrix.mul_apply]
  split_ifs with hi <;> exact Finset.sum_congr rfl fun l _ ↦ mul_comm (M l j) _

/-- Right multiplication of `F` by `M` scales `advancedDet d F m n` by `M.det`. -/
theorem advancedDet_mul_matrix (d : ℕ) (F : Fin d → (ℤ → K)) (M : Matrix (Fin d) (Fin d) K)
    (m n : ℤ) :
    advancedDet d (fun j n ↦ ∑ l, M l j * F l n) m n = advancedDet d F m n * M.det := by
  rw [advancedDet_def, advancedDetMatrix_mul_matrix, Matrix.det_mul, ← advancedDet_def]

/-- For `1 ≤ d`, if every `F j` solves `IsHomSol d c`, then `n ↦ advancedDet d F m n` solves
`IsHomSol d c` via cofactor expansion along the last row. -/
theorem isHomSol_advancedDet {d : ℕ} {c : Fin (d + 1) → ℤ → K} (hd : 1 ≤ d)
    {F : Fin d → (ℤ → K)} (hF : ∀ j, IsHomSol d c (F j)) (m : ℤ) :
    IsHomSol d c (advancedDet d F m) := by
  rw [show advancedDet d F m = fun n ↦ (Matrix.of fun i j : Fin d ↦
      if (i : ℕ) + 1 < d then F j (m + (d : ℤ) - 1 - i) else F j n).det from
    funext fun n ↦ by rw [advancedDet_def, advancedDetMatrix_def]]
  exact isHomSol_det_of_initRows_const hd (fun i j ↦ F j (m + (d : ℤ) - 1 - i)) hF

end CommRing

section Field

variable {K : Type*} [Field K]

/-- For a linearly independent `d`-tuple `F` of homogeneous solutions of a nondegenerate difference
equation over `K`, `retardedDet d F m m ≠ 0` for every `m : ℤ`. -/
theorem retardedDet_self_ne_zero_of_linearIndependent {d : ℕ} {c : Fin (d + 1) → ℤ → K}
    (hc0 : ∀ n, c 0 n ≠ 0) (hcd : ∀ n, c (Fin.last d) n ≠ 0)
    {F : Fin d → (ℤ → K)} (hF : ∀ j, IsHomSol d c (F j)) (hli : LinearIndependent K F) (m : ℤ) :
    retardedDet d F m m ≠ 0 := by
  rw [retardedDet_self]
  exact (casoratian_ne_zero_iff_linearIndependent hc0 hcd (m - ((d : ℤ) - 1)) hF).mpr hli

/-- For a linearly independent `d`-tuple `F` of homogeneous solutions of a nondegenerate difference
equation over `K`, `advancedDet d F m m ≠ 0` for every `m : ℤ`. -/
theorem advancedDet_self_ne_zero_of_linearIndependent {d : ℕ} {c : Fin (d + 1) → ℤ → K}
    (hc0 : ∀ n, c 0 n ≠ 0) (hcd : ∀ n, c (Fin.last d) n ≠ 0)
    {F : Fin d → (ℤ → K)} (hF : ∀ j, IsHomSol d c (F j)) (hli : LinearIndependent K F) (m : ℤ) :
    advancedDet d F m m ≠ 0 := by
  rw [advancedDet_self_eq_sign_mul]
  have hsign : ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin d)) : ℤ) : K) ≠ 0 :=
    (Units.map (Int.castRingHom K).toMonoidHom
      (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin d)))).ne_zero
  exact mul_ne_zero hsign ((casoratian_ne_zero_iff_linearIndependent hc0 hcd m hF).mpr hli)

/-- Basis-change invariance of the normalized retarded determinant ratio across any two linearly
independent `d`-tuples `F, F'` of homogeneous solutions. -/
theorem retardedDet_div_invariant {d : ℕ} {c : Fin (d + 1) → ℤ → K}
    (hc0 : ∀ n, c 0 n ≠ 0) (hcd : ∀ n, c (Fin.last d) n ≠ 0) {F F' : Fin d → (ℤ → K)}
    (hF : ∀ j, IsHomSol d c (F j)) (hli : LinearIndependent K F)
    (hF' : ∀ j, IsHomSol d c (F' j)) (hli' : LinearIndependent K F') (m n : ℤ) :
    retardedDet d F' m n / retardedDet d F' m m = retardedDet d F m n / retardedDet d F m m := by
  obtain ⟨M, hM, rfl⟩ := exists_basis_change_matrix hc0 hcd hF hli hF' hli'
  rw [retardedDet_mul_matrix, retardedDet_mul_matrix, mul_div_mul_right _ _ hM]

/-- Basis-change invariance of the normalized advanced determinant ratio across any two linearly
independent `d`-tuples `F, F'` of homogeneous solutions. -/
theorem advancedDet_div_invariant {d : ℕ} {c : Fin (d + 1) → ℤ → K}
    (hc0 : ∀ n, c 0 n ≠ 0) (hcd : ∀ n, c (Fin.last d) n ≠ 0) {F F' : Fin d → (ℤ → K)}
    (hF : ∀ j, IsHomSol d c (F j)) (hli : LinearIndependent K F)
    (hF' : ∀ j, IsHomSol d c (F' j)) (hli' : LinearIndependent K F') (m n : ℤ) :
    advancedDet d F' m n / advancedDet d F' m m = advancedDet d F m n / advancedDet d F m m := by
  obtain ⟨M, hM, rfl⟩ := exists_basis_change_matrix hc0 hcd hF hli hF' hli'
  rw [advancedDet_mul_matrix, advancedDet_mul_matrix, mul_div_mul_right _ _ hM]

end Field

end Determinants

/-! ### Retarded Green's function and causal particular solution -/

section RetardedGreen

variable {K : Type*} [Field K]

/-- Retarded discrete Green's function associated to `F : Fin d → (ℤ → K)` and `c₀ : ℤ → K`,
equal to `0` for `n < m` and `(c₀ m)⁻¹ * (retardedDet d F m n / retardedDet d F m m)` for
`m ≤ n`. -/
def retardedGreen (d : ℕ) (F : Fin d → (ℤ → K)) (c₀ : ℤ → K) (n m : ℤ) : K :=
  if n < m then 0 else (c₀ m)⁻¹ * (retardedDet d F m n / retardedDet d F m m)

theorem retardedGreen_def (d : ℕ) (F : Fin d → (ℤ → K)) (c₀ : ℤ → K) (n m : ℤ) :
    retardedGreen d F c₀ n m =
      if n < m then 0 else (c₀ m)⁻¹ * (retardedDet d F m n / retardedDet d F m m) := by rfl

theorem retardedGreen_apply (d : ℕ) (F : Fin d → (ℤ → K)) (c₀ : ℤ → K) (n m : ℤ) :
    retardedGreen d F c₀ n m =
      if n < m then 0 else (c₀ m)⁻¹ * (retardedDet d F m n / retardedDet d F m m) := by rfl

@[simp, grind =] theorem retardedGreen_of_lt (d : ℕ) (F : Fin d → (ℤ → K)) (c₀ : ℤ → K) {n m : ℤ}
    (h : n < m) : retardedGreen d F c₀ n m = 0 := by rw [retardedGreen_def, ite_true_eq h]

/-- Formula for `retardedGreen` in the causal regime `m ≤ n`. -/
theorem retardedGreen_of_le (d : ℕ) (F : Fin d → (ℤ → K)) (c₀ : ℤ → K) {n m : ℤ} (h : m ≤ n) :
    retardedGreen d F c₀ n m = (c₀ m)⁻¹ * (retardedDet d F m n / retardedDet d F m m) := by
  rw [retardedGreen_def, ite_false_eq (not_lt.mpr h)]

/-- Diagonal evaluation `retardedGreen d F c₀ m m = (c₀ m)⁻¹` when `retardedDet d F m m ≠ 0`. -/
@[simp, grind =] theorem retardedGreen_self (d : ℕ) (F : Fin d → (ℤ → K)) (c₀ : ℤ → K) (m : ℤ)
    (hdet : retardedDet d F m m ≠ 0) : retardedGreen d F c₀ m m = (c₀ m)⁻¹ := by
  rw [retardedGreen_of_le d F c₀ le_rfl, div_self hdet, mul_one]

/-- On `m - ((d : ℤ) - 1) ≤ n`, `retardedGreen` agrees with the un-cutoff determinant ratio. -/
theorem retardedGreen_eq_of_sub_le {d : ℕ} (F : Fin d → (ℤ → K)) (c₀ : ℤ → K) {m n : ℤ}
    (h : m - ((d : ℤ) - 1) ≤ n) :
    retardedGreen d F c₀ n m = (c₀ m)⁻¹ * (retardedDet d F m n / retardedDet d F m m) := by
  by_cases hnm : n < m
  · rw [retardedGreen_of_lt d F c₀ hnm, retardedDet_eq_zero_of_mem_Ico F h hnm, zero_div, mul_zero]
  · exact retardedGreen_of_le d F c₀ (not_lt.mp hnm)

/-- Basis invariance of `retardedGreen` across any two linearly independent `d`-tuples of
homogeneous solutions. -/
theorem retardedGreen_invariant {d : ℕ} {c : Fin (d + 1) → ℤ → K}
    (hc0 : ∀ n, c 0 n ≠ 0) (hcd : ∀ n, c (Fin.last d) n ≠ 0) {F F' : Fin d → (ℤ → K)}
    (hF : ∀ j, IsHomSol d c (F j)) (hli : LinearIndependent K F)
    (hF' : ∀ j, IsHomSol d c (F' j)) (hli' : LinearIndependent K F')
    (c₀ : ℤ → K) (n m : ℤ) : retardedGreen d F' c₀ n m = retardedGreen d F c₀ n m := by
  rw [retardedGreen_def, retardedGreen_def, retardedDet_div_invariant hc0 hcd hF hli hF' hli' m n]

/-- Un-cutoff retarded determinant ratio
`(c₀ m)⁻¹ * (retardedDet d F m n / retardedDet d F m m)`. -/
def retardedGreenRaw (d : ℕ) (F : Fin d → (ℤ → K)) (c₀ : ℤ → K) (n m : ℤ) : K :=
  (c₀ m)⁻¹ * (retardedDet d F m n / retardedDet d F m m)

theorem retardedGreenRaw_def (d : ℕ) (F : Fin d → (ℤ → K)) (c₀ : ℤ → K) :
    retardedGreenRaw d F c₀ =
      fun n m ↦ (c₀ m)⁻¹ * (retardedDet d F m n / retardedDet d F m m) := by rfl

@[simp, grind =] theorem retardedGreenRaw_apply (d : ℕ) (F : Fin d → (ℤ → K)) (c₀ : ℤ → K)
    (n m : ℤ) : retardedGreenRaw d F c₀ n m =
      (c₀ m)⁻¹ * (retardedDet d F m n / retardedDet d F m m) := by rfl

/-- Window vanishing for `retardedGreen`: `G_r(n, m) = 0` for `n ∈ [m - d + 1, m - 1]`, proved
via nodal vanishing of `retardedDet` on `[m - d + 1, m]`. -/
theorem retardedGreen_vanishes_window {d : ℕ} (F : Fin d → (ℤ → K)) (c : Fin (d + 1) → ℤ → K)
    {n m : ℤ} (hlo : m - (d : ℤ) + 1 ≤ n) (hhi : n ≤ m - 1) :
    retardedGreen d F (c 0) n m = 0 := by
  rw [retardedGreen_eq_of_sub_le F (c 0) (by omega),
    retardedDet_eq_zero_of_mem_Ico F (by omega) (by omega), zero_div, mul_zero]

/-- Causal cutoff for the retarded Green's function: `G_r(n, m) = 0` whenever `n < m`. -/
theorem retardedGreen_vanishes_lt {d : ℕ} (F : Fin d → (ℤ → K)) (c : Fin (d + 1) → ℤ → K)
    {n m : ℤ} (h : n < m) : retardedGreen d F (c 0) n m = 0 :=
  retardedGreen_of_lt d F (c 0) h

/-- Diagonal value of the retarded Green's function: `G_r(m, m) = (c 0 m)⁻¹`. -/
theorem retardedGreen_diag {d : ℕ} {c : Fin (d + 1) → ℤ → K}
    (hc0 : ∀ n, c 0 n ≠ 0) (hcd : ∀ n, c (Fin.last d) n ≠ 0)
    {F : Fin d → (ℤ → K)} (hF : ∀ j, IsHomSol d c (F j)) (hli : LinearIndependent K F) (m : ℤ) :
    retardedGreen d F (c 0) m m = (c 0 m)⁻¹ :=
  retardedGreen_self d F (c 0) m (retardedDet_self_ne_zero_of_linearIndependent hc0 hcd hF hli m)

/-- For `1 ≤ d` and homogeneous solutions `F`, `k ↦ retardedGreen d F c₀ k m` satisfies the
homogeneous difference equation at every `n > m`. -/
theorem evalOp_retardedGreen_of_gt {d : ℕ} {c : Fin (d + 1) → ℤ → K} (hd : 1 ≤ d)
    {F : Fin d → (ℤ → K)} (hF : ∀ j, IsHomSol d c (F j)) {c₀ : ℤ → K} {m n : ℤ}
    (hmn : m < n) : evalOp d c (fun k ↦ retardedGreen d F c₀ k m) n = 0 := by
  have heq : evalOp d c (fun k ↦ retardedGreen d F c₀ k m) n =
      ((c₀ m)⁻¹ / retardedDet d F m m) * evalOp d c (retardedDet d F m) n := by
    rw [evalOp_apply, evalOp_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : m - ((d : ℤ) - 1) ≤ n - (k : ℤ) := by
      have := Nat.le_of_lt_succ k.isLt; omega
    rw [retardedGreen_eq_of_sub_le F c₀ hk, div_eq_mul_inv, div_eq_mul_inv]; ring
  rw [heq, isHomSol_retardedDet hd hF m n, mul_zero]

/-- For `d ≥ 2` and `m < n`, `retardedGreen d F (c 0) · m` solves the homogeneous equation at
`n`. -/
theorem retardedGreen_hom_of_gt {d : ℕ} (hd : 2 ≤ d) {c : Fin (d + 1) → ℤ → K}
    {F : Fin d → (ℤ → K)} (hF : ∀ j, IsHomSol d c (F j)) {n m : ℤ} (hmn : m < n) :
    evalOp d c (fun k ↦ retardedGreen d F (c 0) k m) n = 0 :=
  evalOp_retardedGreen_of_gt (by omega) hF hmn

/-- Retarded Kronecker delta equation for `1 ≤ d` and a linearly independent `d`-tuple `F` of
homogeneous solutions: `evalOp d c (retardedGreen d F (c 0) · m) n = if m = n then 1 else 0`. -/
theorem evalOp_retardedGreen_eq_delta {d : ℕ} {c : Fin (d + 1) → ℤ → K} (hd : 1 ≤ d)
    (hc0 : ∀ n, c 0 n ≠ 0) (hcd : ∀ n, c (Fin.last d) n ≠ 0)
    {F : Fin d → (ℤ → K)} (hF : ∀ j, IsHomSol d c (F j)) (hli : LinearIndependent K F) (n m : ℤ) :
    evalOp d c (fun k ↦ retardedGreen d F (c 0) k m) n = if m = n then 1 else 0 := by
  rcases lt_trichotomy n m with hlt | rfl | hgt
  · rw [ite_false_eq (ne_of_gt hlt), evalOp_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [retardedGreen_of_lt d F (c 0) (by omega), mul_zero]
  · rw [ite_true_eq rfl, evalOp_apply, Fin.sum_univ_succ, Fin.val_zero, Int.ofNat_zero, sub_zero]
    have hdet := retardedDet_self_ne_zero_of_linearIndependent hc0 hcd hF hli n
    have htail : (∑ j : Fin d, c j.succ n * retardedGreen d F (c 0) (n - j.succ) n) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [retardedGreen_of_lt d F (c 0) (by simp only [Fin.val_succ]; omega), mul_zero]
    rw [htail, add_zero, retardedGreen_self d F (c 0) n hdet, mul_inv_cancel₀ (hc0 n)]
  · rw [ite_false_eq (ne_of_lt hgt)]; exact evalOp_retardedGreen_of_gt hd hF hgt

/-- Retarded Kronecker delta equation for order `d ≥ 2` and a linearly independent `d`-tuple `F`
of homogeneous solutions. -/
theorem retardedGreen_delta_eq {d : ℕ} (hd : 2 ≤ d) {c : Fin (d + 1) → ℤ → K}
    (hc0 : ∀ n, c 0 n ≠ 0) (hcd : ∀ n, c (Fin.last d) n ≠ 0)
    {F : Fin d → (ℤ → K)} (hF : ∀ j, IsHomSol d c (F j)) (hli : LinearIndependent K F) (n m : ℤ) :
    evalOp d c (fun k ↦ retardedGreen d F (c 0) k m) n = if m = n then 1 else 0 :=
  evalOp_retardedGreen_eq_delta (by omega) hc0 hcd hF hli n m

/-- On `[m - d + 1, ∞)`, `retardedGreen` agrees with `retardedGreenRaw`. -/
theorem retardedGreen_eq_raw_of_sub_le {d : ℕ} (F : Fin d → (ℤ → K)) (c : Fin (d + 1) → ℤ → K)
    {n m : ℤ} (h : m - (d : ℤ) + 1 ≤ n) :
    retardedGreen d F (c 0) n m = retardedGreenRaw d F (c 0) n m := by
  rw [retardedGreenRaw_apply]; exact retardedGreen_eq_of_sub_le F (c 0) (by omega)

/-- Forward uniqueness from the `d`-point window `[m - (d - 1), m]`: any sequence `g` vanishing on
`[m - (d - 1), m)`, satisfying `g m = (c 0 m)⁻¹`, and solving `evalOp d c g n = 0` for `n > m`
agrees with `retardedGreen d F (c 0) · m` on `[m - (d - 1), ∞)`. -/
theorem eq_retardedGreen_of_ge_sub {d : ℕ} {c : Fin (d + 1) → ℤ → K} (hd : 1 ≤ d)
    (hc0 : ∀ n, c 0 n ≠ 0) (hcd : ∀ n, c (Fin.last d) n ≠ 0)
    {F : Fin d → (ℤ → K)} (hF : ∀ j, IsHomSol d c (F j)) (hli : LinearIndependent K F)
    {g : ℤ → K} {m : ℤ} (hvan : ∀ n, m - ((d : ℤ) - 1) ≤ n → n < m → g n = 0)
    (hm : g m = (c 0 m)⁻¹) (hgt : ∀ n, m < n → evalOp d c g n = 0) {n : ℤ}
    (hn : m - ((d : ℤ) - 1) ≤ n) : g n = retardedGreen d F (c 0) n m := by
  let g₀ : ℤ → K := fun k ↦ retardedGreen d F (c 0) k m
  have hdet := retardedDet_self_ne_zero_of_linearIndependent hc0 hcd hF hli m
  have hkey : ∀ k : ℕ, g (m - ((d : ℤ) - 1) + k) = g₀ (m - ((d : ℤ) - 1) + k) := by
    intro k; induction k using Nat.strong_induction_on with | ind k ih =>
    rcases lt_trichotomy k (d - 1) with hlt | rfl | hgt_k
    · have hhi : m - ((d : ℤ) - 1) + k < m := by omega
      dsimp only [g₀]; rw [hvan _ (by omega) hhi, retardedGreen_of_lt d F (c 0) hhi]
    · dsimp only [g₀]; rw [show m - ((d : ℤ) - 1) + ((d - 1 : ℕ) : ℤ) = m by omega, hm,
        retardedGreen_self d F (c 0) m hdet]
    · set N : ℤ := m - ((d : ℤ) - 1) + k
      have hNm : m < N := by omega
      have hgN := hgt N hNm
      have hg₀N : evalOp d c g₀ N = 0 := evalOp_retardedGreen_of_gt hd hF hNm
      rw [evalOp_apply, Fin.sum_univ_succ, Fin.val_zero, Int.ofNat_zero, sub_zero] at hgN hg₀N
      have hsum : (∑ j : Fin d, c j.succ N * g (N - j.succ)) =
          ∑ j : Fin d, c j.succ N * g₀ (N - j.succ) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have := j.isLt
        rw [show N - (j.succ : ℤ) = m - ((d : ℤ) - 1) + ((k - (j.val + 1) : ℕ) : ℤ) by
          simp only [Fin.val_succ, N]; omega, ih (k - (j.val + 1)) (by omega)]
      rw [hsum, ← hg₀N] at hgN
      exact mul_left_cancel₀ (hc0 N) (add_right_cancel hgN)
  set k : ℕ := (n - (m - ((d : ℤ) - 1))).toNat
  rw [show n = m - ((d : ℤ) - 1) + k from by omega]; exact hkey k

/-- Uniqueness of the retarded Green's function from its `d` consecutive boundary conditions on
`[m - d + 1, m]`, homogeneous propagation on `(m, ∞)`, and causal cutoff `n ≤ m - d ↦ 0`. -/
theorem retardedGreen_unique_from_boundary {d : ℕ} (hd : 2 ≤ d) {c : Fin (d + 1) → ℤ → K}
    (hc0 : ∀ n, c 0 n ≠ 0) (hcd : ∀ n, c (Fin.last d) n ≠ 0)
    {F : Fin d → (ℤ → K)} (hF : ∀ j, IsHomSol d c (F j)) (hli : LinearIndependent K F)
    {g : ℤ → K} {m : ℤ} (hvan : ∀ n, m - (d : ℤ) + 1 ≤ n → n ≤ m - 1 → g n = 0)
    (hm : g m = (c 0 m)⁻¹) (hgt : ∀ n, m < n → evalOp d c g n = 0)
    (hlt : ∀ n, n ≤ m - (d : ℤ) → g n = 0) : g = fun n ↦ retardedGreen d F (c 0) n m := by
  ext n; by_cases hwin : m - ((d : ℤ) - 1) ≤ n
  · exact eq_retardedGreen_of_ge_sub (by omega) hc0 hcd hF hli
      (fun k hk1 hk2 ↦ hvan k (by omega) (by omega)) hm hgt hwin
  · rw [hlt n (by omega), retardedGreen_of_lt d F (c 0) (by omega)]

/-- Retarded particular solution `∑ m ∈ Finset.Icc (d : ℤ) n, retardedGreen d F c₀ n m * r m`,
vanishing for `n < d`. -/
def retardedParticular (d : ℕ) (F : Fin d → (ℤ → K)) (c₀ r : ℤ → K) (n : ℤ) : K :=
  ∑ m ∈ Finset.Icc (d : ℤ) n, retardedGreen d F c₀ n m * r m

theorem retardedParticular_def (d : ℕ) (F : Fin d → (ℤ → K)) (c₀ r : ℤ → K) (n : ℤ) :
    retardedParticular d F c₀ r n =
      ∑ m ∈ Finset.Icc (d : ℤ) n, retardedGreen d F c₀ n m * r m := by rfl

theorem retardedParticular_apply (d : ℕ) (F : Fin d → (ℤ → K)) (c₀ r : ℤ → K) (n : ℤ) :
    retardedParticular d F c₀ r n =
      ∑ m ∈ Finset.Icc (d : ℤ) n, retardedGreen d F c₀ n m * r m := by rfl

@[simp, grind =] theorem retardedParticular_of_lt (d : ℕ) (F : Fin d → (ℤ → K)) (c₀ r : ℤ → K)
    {n : ℤ} (h : n < (d : ℤ)) : retardedParticular d F c₀ r n = 0 := by
  rw [retardedParticular_def, Finset.Icc_eq_empty_of_lt h, Finset.sum_empty]

/-- Basis invariance of `retardedParticular` across any two linearly independent `d`-tuples of
homogeneous solutions. -/
theorem retardedParticular_invariant {d : ℕ} {c : Fin (d + 1) → ℤ → K}
    (hc0 : ∀ n, c 0 n ≠ 0) (hcd : ∀ n, c (Fin.last d) n ≠ 0) {F F' : Fin d → (ℤ → K)}
    (hF : ∀ j, IsHomSol d c (F j)) (hli : LinearIndependent K F)
    (hF' : ∀ j, IsHomSol d c (F' j)) (hli' : LinearIndependent K F')
    (c₀ r : ℤ → K) (n : ℤ) : retardedParticular d F' c₀ r n = retardedParticular d F c₀ r n := by
  rw [retardedParticular_def, retardedParticular_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [retardedGreen_invariant hc0 hcd hF hli hF' hli']

/-- Evaluating `evalOp` on `retardedParticular` gives `r n` for `n ≥ d` and `0` for `n < d`. -/
theorem evalOp_retardedParticular {d : ℕ} {c : Fin (d + 1) → ℤ → K} (hd : 1 ≤ d)
    (hc0 : ∀ n, c 0 n ≠ 0) (hcd : ∀ n, c (Fin.last d) n ≠ 0)
    {F : Fin d → (ℤ → K)} (hF : ∀ j, IsHomSol d c (F j)) (hli : LinearIndependent K F)
    (r : ℤ → K) (n : ℤ) :
    evalOp d c (retardedParticular d F (c 0) r) n = if (d : ℤ) ≤ n then r n else 0 := by
  by_cases hn : (d : ℤ) ≤ n
  · rw [ite_true_eq hn, evalOp_apply]
    have hexp : ∀ k : Fin (d + 1), retardedParticular d F (c 0) r (n - k) =
        ∑ m ∈ Finset.Icc (d : ℤ) n, retardedGreen d F (c 0) (n - k) m * r m := fun k ↦ by
      rw [retardedParticular_def]
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun m hm hnot ↦ ?_
      rw [Finset.mem_Icc] at hm hnot; rw [retardedGreen_of_lt d F (c 0) (by omega), zero_mul]
    calc (∑ k : Fin (d + 1), c k n * retardedParticular d F (c 0) r (n - k))
        = ∑ k : Fin (d + 1), ∑ m ∈ Finset.Icc (d : ℤ) n,
            c k n * (retardedGreen d F (c 0) (n - k) m * r m) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hexp k, Finset.mul_sum]
      _ = ∑ m ∈ Finset.Icc (d : ℤ) n,
            (evalOp d c (fun j ↦ retardedGreen d F (c 0) j m) n) * r m := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [evalOp_apply, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_assoc]
      _ = ∑ m ∈ Finset.Icc (d : ℤ) n, (if m = n then 1 else 0) * r m :=
          Finset.sum_congr rfl fun m _ ↦ by
            rw [evalOp_retardedGreen_eq_delta hd hc0 hcd hF hli n m]
      _ = r n := by simp [hn]
  · rw [ite_false_eq hn, evalOp_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [retardedParticular_of_lt d F (c 0) r (by omega), mul_zero]

/-- The retarded particular solution vanishes on `[0, d - 1]` and solves `evalOp d c P_r n = r n`
for all `n ≥ d`. -/
theorem retarded_particular_solves {d : ℕ} (hd : 2 ≤ d) {c : Fin (d + 1) → ℤ → K}
    (hc0 : ∀ n, c 0 n ≠ 0) (hcd : ∀ n, c (Fin.last d) n ≠ 0)
    {F : Fin d → (ℤ → K)} (hF : ∀ j, IsHomSol d c (F j)) (hli : LinearIndependent K F)
    (r : ℤ → K) :
    (∀ n : ℤ, 0 ≤ n → n < (d : ℤ) → retardedParticular d F (c 0) r n = 0) ∧
      (∀ n : ℤ, (d : ℤ) ≤ n → evalOp d c (retardedParticular d F (c 0) r) n = r n) := by
  refine ⟨fun n _ hnd ↦ retardedParticular_of_lt d F (c 0) r hnd, fun n hn ↦ ?_⟩
  rw [evalOp_retardedParticular (by omega) hc0 hcd hF hli r n, ite_true_eq hn]

end RetardedGreen

/-! ### Advanced Green's function and anticausal particular solution -/

section AdvancedGreen

variable {K : Type*} [Field K]

/-- Advanced discrete Green's function associated to `F : Fin d → (ℤ → K)` and `cd : ℤ → K`,
equal to `0` for `m < n` and `(cd (m + d))⁻¹ * (advancedDet d F m n / advancedDet d F m m)` for
`n ≤ m`. -/
def advancedGreen (d : ℕ) (F : Fin d → (ℤ → K)) (cd : ℤ → K) (n m : ℤ) : K :=
  if m < n then 0 else (cd (m + d))⁻¹ * (advancedDet d F m n / advancedDet d F m m)

theorem advancedGreen_def (d : ℕ) (F : Fin d → (ℤ → K)) (cd : ℤ → K) (n m : ℤ) :
    advancedGreen d F cd n m =
      if m < n then 0 else (cd (m + d))⁻¹ * (advancedDet d F m n / advancedDet d F m m) := by rfl

theorem advancedGreen_apply (d : ℕ) (F : Fin d → (ℤ → K)) (cd : ℤ → K) (n m : ℤ) :
    advancedGreen d F cd n m =
      if m < n then 0 else (cd (m + d))⁻¹ * (advancedDet d F m n / advancedDet d F m m) := by rfl

@[simp, grind =] theorem advancedGreen_of_lt (d : ℕ) (F : Fin d → (ℤ → K)) (cd : ℤ → K) {n m : ℤ}
    (h : m < n) : advancedGreen d F cd n m = 0 := by rw [advancedGreen_def, ite_true_eq h]

/-- Formula for `advancedGreen` in the anticausal regime `n ≤ m`. -/
theorem advancedGreen_of_le (d : ℕ) (F : Fin d → (ℤ → K)) (cd : ℤ → K) {n m : ℤ} (h : n ≤ m) :
    advancedGreen d F cd n m = (cd (m + d))⁻¹ * (advancedDet d F m n / advancedDet d F m m) := by
  rw [advancedGreen_def, ite_false_eq (not_lt.mpr h)]

/-- Diagonal evaluation `advancedGreen d F cd m m = (cd (m + d))⁻¹` when
`advancedDet d F m m ≠ 0`. -/
@[simp, grind =] theorem advancedGreen_self (d : ℕ) (F : Fin d → (ℤ → K)) (cd : ℤ → K) (m : ℤ)
    (hdet : advancedDet d F m m ≠ 0) : advancedGreen d F cd m m = (cd (m + d))⁻¹ := by
  rw [advancedGreen_of_le d F cd le_rfl, div_self hdet, mul_one]

/-- On `n ≤ m + ((d : ℤ) - 1)`, `advancedGreen` agrees with the un-cutoff determinant ratio. -/
theorem advancedGreen_eq_of_le_add {d : ℕ} (F : Fin d → (ℤ → K)) (cd : ℤ → K) {m n : ℤ}
    (h : n ≤ m + ((d : ℤ) - 1)) :
    advancedGreen d F cd n m = (cd (m + d))⁻¹ * (advancedDet d F m n / advancedDet d F m m) := by
  by_cases hmn : m < n
  · rw [advancedGreen_of_lt d F cd hmn, advancedDet_eq_zero_of_mem_Ioc F hmn h, zero_div, mul_zero]
  · exact advancedGreen_of_le d F cd (not_lt.mp hmn)

/-- Basis invariance of `advancedGreen` across any two linearly independent `d`-tuples of
homogeneous solutions. -/
theorem advancedGreen_invariant {d : ℕ} {c : Fin (d + 1) → ℤ → K}
    (hc0 : ∀ n, c 0 n ≠ 0) (hcd : ∀ n, c (Fin.last d) n ≠ 0) {F F' : Fin d → (ℤ → K)}
    (hF : ∀ j, IsHomSol d c (F j)) (hli : LinearIndependent K F)
    (hF' : ∀ j, IsHomSol d c (F' j)) (hli' : LinearIndependent K F')
    (cd : ℤ → K) (n m : ℤ) : advancedGreen d F' cd n m = advancedGreen d F cd n m := by
  rw [advancedGreen_def, advancedGreen_def, advancedDet_div_invariant hc0 hcd hF hli hF' hli' m n]

/-- Un-cutoff advanced determinant ratio
`(cd (m + d))⁻¹ * (advancedDet d F m n / advancedDet d F m m)`. -/
def advancedGreenRaw (d : ℕ) (F : Fin d → (ℤ → K)) (cd : ℤ → K) (n m : ℤ) : K :=
  (cd (m + d))⁻¹ * (advancedDet d F m n / advancedDet d F m m)

theorem advancedGreenRaw_def (d : ℕ) (F : Fin d → (ℤ → K)) (cd : ℤ → K) :
    advancedGreenRaw d F cd =
      fun n m ↦ (cd (m + d))⁻¹ * (advancedDet d F m n / advancedDet d F m m) := by rfl

@[simp, grind =] theorem advancedGreenRaw_apply (d : ℕ) (F : Fin d → (ℤ → K)) (cd : ℤ → K)
    (n m : ℤ) : advancedGreenRaw d F cd n m =
      (cd (m + d))⁻¹ * (advancedDet d F m n / advancedDet d F m m) := by rfl

/-- Window vanishing for `advancedGreen`: `G_a(n, m) = 0` for `n ∈ [m + 1, m + d - 1]`, proved
via nodal vanishing of `advancedDet` on `[m, m + d - 1]`. -/
theorem advancedGreen_vanishes_window {d : ℕ} (F : Fin d → (ℤ → K)) (c : Fin (d + 1) → ℤ → K)
    {n m : ℤ} (hlo : m + 1 ≤ n) (hhi : n ≤ m + (d : ℤ) - 1) :
    advancedGreen d F (c (Fin.last d)) n m = 0 := by
  rw [advancedGreen_eq_of_le_add F (c (Fin.last d)) (by omega),
    advancedDet_eq_zero_of_mem_Ioc F (by omega) (by omega), zero_div, mul_zero]

/-- Anticausal cutoff for the advanced Green's function: `G_a(n, m) = 0` whenever `m < n`. -/
theorem advancedGreen_vanishes_gt {d : ℕ} (F : Fin d → (ℤ → K)) (c : Fin (d + 1) → ℤ → K)
    {n m : ℤ} (h : m < n) : advancedGreen d F (c (Fin.last d)) n m = 0 :=
  advancedGreen_of_lt d F (c (Fin.last d)) h

/-- Diagonal value of the advanced Green's function: `G_a(m, m) = (c (Fin.last d) (m + d))⁻¹`. -/
theorem advancedGreen_diag {d : ℕ} {c : Fin (d + 1) → ℤ → K}
    (hc0 : ∀ n, c 0 n ≠ 0) (hcd : ∀ n, c (Fin.last d) n ≠ 0)
    {F : Fin d → (ℤ → K)} (hF : ∀ j, IsHomSol d c (F j)) (hli : LinearIndependent K F) (m : ℤ) :
    advancedGreen d F (c (Fin.last d)) m m = (c (Fin.last d) (m + d))⁻¹ :=
  advancedGreen_self d F (c (Fin.last d)) m
    (advancedDet_self_ne_zero_of_linearIndependent hc0 hcd hF hli m)

private lemma evalOp_advancedGreen_of_le_add {d : ℕ} {c : Fin (d + 1) → ℤ → K} (hd : 1 ≤ d)
    {F : Fin d → (ℤ → K)} (hF : ∀ j, IsHomSol d c (F j)) {cd : ℤ → K} {m N : ℤ}
    (hN : N ≤ m + ((d : ℤ) - 1)) : evalOp d c (fun k ↦ advancedGreen d F cd k m) N = 0 := by
  have heq : evalOp d c (fun k ↦ advancedGreen d F cd k m) N =
      ((cd (m + d))⁻¹ / advancedDet d F m m) * evalOp d c (advancedDet d F m) N := by
    rw [evalOp_apply, evalOp_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hle : N - (k : ℤ) ≤ m + ((d : ℤ) - 1) := by
      have := Int.natCast_nonneg k; omega
    rw [advancedGreen_eq_of_le_add F cd hle, div_eq_mul_inv, div_eq_mul_inv]; ring
  rw [heq, isHomSol_advancedDet hd hF m N, mul_zero]

/-- For `1 ≤ d` and homogeneous solutions `F`, `k ↦ advancedGreen d F cd k m` satisfies the
homogeneous difference equation at every `n < m`. -/
theorem evalOp_advancedGreen_of_lt {d : ℕ} {c : Fin (d + 1) → ℤ → K} (hd : 1 ≤ d)
    {F : Fin d → (ℤ → K)} (hF : ∀ j, IsHomSol d c (F j)) {cd : ℤ → K} {n m : ℤ}
    (hnm : n < m) : evalOp d c (fun k ↦ advancedGreen d F cd k m) n = 0 :=
  evalOp_advancedGreen_of_le_add hd hF (by omega)

/-- For `1 ≤ d` and homogeneous solutions `F`, `k ↦ advancedGreen d F cd k m` satisfies the
shifted homogeneous difference equation at `n + d` for every `n < m`. -/
theorem evalOp_advancedGreen_shift_of_lt {d : ℕ} {c : Fin (d + 1) → ℤ → K} (hd : 1 ≤ d)
    {F : Fin d → (ℤ → K)} (hF : ∀ j, IsHomSol d c (F j)) {cd : ℤ → K} {n m : ℤ}
    (hnm : n < m) : evalOp d c (fun k ↦ advancedGreen d F cd k m) (n + d) = 0 :=
  evalOp_advancedGreen_of_le_add hd hF (by omega)

/-- For `d ≥ 2` and `n < m`, `advancedGreen d F (c (Fin.last d)) · m` satisfies the homogeneous
difference equation both at `n` and at `n + d`. -/
theorem advancedGreen_hom_of_lt {d : ℕ} (hd : 2 ≤ d) {c : Fin (d + 1) → ℤ → K}
    {F : Fin d → (ℤ → K)} (hF : ∀ j, IsHomSol d c (F j)) {n m : ℤ} (hnm : n < m) :
    evalOp d c (fun k ↦ advancedGreen d F (c (Fin.last d)) k m) n = 0 ∧
      evalOp d c (fun k ↦ advancedGreen d F (c (Fin.last d)) k m) (n + d) = 0 :=
  ⟨evalOp_advancedGreen_of_lt (by omega) hF hnm, evalOp_advancedGreen_shift_of_lt (by omega) hF hnm⟩

/-- Shifted advanced Kronecker delta equation for `1 ≤ d` and a linearly independent `d`-tuple `F`
of homogeneous solutions:
`evalOp d c (advancedGreen d F (c (Fin.last d)) · m) (n + d) = if m = n then 1 else 0`. -/
theorem evalOp_advancedGreen_shift_eq_delta {d : ℕ} {c : Fin (d + 1) → ℤ → K} (hd : 1 ≤ d)
    (hc0 : ∀ n, c 0 n ≠ 0) (hcd : ∀ n, c (Fin.last d) n ≠ 0)
    {F : Fin d → (ℤ → K)} (hF : ∀ j, IsHomSol d c (F j)) (hli : LinearIndependent K F) (n m : ℤ) :
    evalOp d c (fun k ↦ advancedGreen d F (c (Fin.last d)) k m) (n + d) =
      if m = n then 1 else 0 := by
  rcases lt_trichotomy n m with hlt | rfl | hgt
  · rw [ite_false_eq (ne_of_gt hlt)]; exact evalOp_advancedGreen_shift_of_lt hd hF hlt
  · rw [ite_true_eq rfl, evalOp_apply, Fin.sum_univ_castSucc]
    have hdet := advancedDet_self_ne_zero_of_linearIndependent hc0 hcd hF hli n
    have hhead : (∑ j : Fin d, c j.castSucc (n + d) *
        advancedGreen d F (c (Fin.last d)) (n + d - j.castSucc) n) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        have hj : n < n + (d : ℤ) - (j.castSucc : ℤ) := by
          simp only [Fin.val_castSucc]; have := j.isLt; omega
        rw [advancedGreen_of_lt d F (c (Fin.last d)) hj, mul_zero]
    rw [hhead, zero_add, show n + (d : ℤ) - (Fin.last d : ℤ) = n by simp,
      advancedGreen_self d F (c (Fin.last d)) n hdet, mul_inv_cancel₀ (hcd (n + d))]
  · rw [ite_false_eq (ne_of_lt hgt), evalOp_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by
      have := Nat.le_of_lt_succ k.isLt
      rw [advancedGreen_of_lt d F (c (Fin.last d)) (by omega), mul_zero]

/-- Shifted advanced Kronecker delta equation for order `d ≥ 2` and a linearly independent `d`-tuple
`F` of homogeneous solutions. -/
theorem advancedGreen_shift_delta_eq {d : ℕ} (hd : 2 ≤ d) {c : Fin (d + 1) → ℤ → K}
    (hc0 : ∀ n, c 0 n ≠ 0) (hcd : ∀ n, c (Fin.last d) n ≠ 0)
    {F : Fin d → (ℤ → K)} (hF : ∀ j, IsHomSol d c (F j)) (hli : LinearIndependent K F) (n m : ℤ) :
    evalOp d c (fun k ↦ advancedGreen d F (c (Fin.last d)) k m) (n + d) =
      if m = n then 1 else 0 :=
  evalOp_advancedGreen_shift_eq_delta (by omega) hc0 hcd hF hli n m

/-- On `(-∞, m + d - 1]`, `advancedGreen` agrees with `advancedGreenRaw`. -/
theorem advancedGreen_eq_raw_of_le_add {d : ℕ} (F : Fin d → (ℤ → K)) (c : Fin (d + 1) → ℤ → K)
    {n m : ℤ} (h : n ≤ m + (d : ℤ) - 1) :
    advancedGreen d F (c (Fin.last d)) n m = advancedGreenRaw d F (c (Fin.last d)) n m := by
  rw [advancedGreenRaw_apply]; exact advancedGreen_eq_of_le_add F (c (Fin.last d)) (by omega)

/-- Backward uniqueness from the `d`-point window `[m, m + (d - 1)]`: any sequence `g` vanishing on
`(m, m + (d - 1)]`, satisfying `g m = (c (Fin.last d) (m + d))⁻¹`, and solving
`evalOp d c g (n + d) = 0` for `n < m` agrees with `advancedGreen d F (c (Fin.last d)) · m` on
`(-∞, m + (d - 1)]`. -/
theorem eq_advancedGreen_of_le_add {d : ℕ} {c : Fin (d + 1) → ℤ → K} (hd : 1 ≤ d)
    (hc0 : ∀ n, c 0 n ≠ 0) (hcd : ∀ n, c (Fin.last d) n ≠ 0)
    {F : Fin d → (ℤ → K)} (hF : ∀ j, IsHomSol d c (F j)) (hli : LinearIndependent K F)
    {g : ℤ → K} {m : ℤ} (hvan : ∀ n, m < n → n ≤ m + ((d : ℤ) - 1) → g n = 0)
    (hm : g m = (c (Fin.last d) (m + d))⁻¹) (hlt : ∀ n, n < m → evalOp d c g (n + d) = 0)
    {n : ℤ} (hn : n ≤ m + ((d : ℤ) - 1)) : g n = advancedGreen d F (c (Fin.last d)) n m := by
  let g₀ : ℤ → K := fun k ↦ advancedGreen d F (c (Fin.last d)) k m
  have hdet := advancedDet_self_ne_zero_of_linearIndependent hc0 hcd hF hli m
  have hkey : ∀ k : ℕ, g (m + ((d : ℤ) - 1) - k) = g₀ (m + ((d : ℤ) - 1) - k) := by
    intro k; induction k using Nat.strong_induction_on with | ind k ih =>
    rcases lt_trichotomy k (d - 1) with hlt_k | rfl | hgt_k
    · have hlo : m < m + ((d : ℤ) - 1) - k := by omega
      dsimp only [g₀]; rw [hvan _ hlo (by omega), advancedGreen_of_lt d F (c (Fin.last d)) hlo]
    · dsimp only [g₀]; rw [show m + ((d : ℤ) - 1) - ((d - 1 : ℕ) : ℤ) = m by omega, hm,
        advancedGreen_self d F (c (Fin.last d)) m hdet]
    · set n' : ℤ := m + ((d : ℤ) - 1) - k
      have hn'm : n' < m := by omega
      have hgn' := hlt n' hn'm
      have hg₀n' : evalOp d c g₀ (n' + d) = 0 := evalOp_advancedGreen_shift_of_lt hd hF hn'm
      rw [evalOp_apply, Fin.sum_univ_castSucc] at hgn' hg₀n'
      have hsum : (∑ j : Fin d, c j.castSucc (n' + d) * g (n' + d - j.castSucc)) =
          ∑ j : Fin d, c j.castSucc (n' + d) * g₀ (n' + d - j.castSucc) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have := j.isLt
        rw [show n' + (d : ℤ) - (j.castSucc : ℤ) =
            m + ((d : ℤ) - 1) - ((k - (d - j.val) : ℕ) : ℤ) by
          simp only [Fin.val_castSucc, n']; omega, ih (k - (d - j.val)) (by omega)]
      have hlast : n' + (d : ℤ) - (Fin.last d : ℤ) = n' := by simp
      rw [hsum, hlast, ← hg₀n'] at hgn'; rw [hlast] at hgn'
      exact mul_left_cancel₀ (hcd (n' + d)) (add_left_cancel hgn')
  set k : ℕ := (m + ((d : ℤ) - 1) - n).toNat
  rw [show n = m + ((d : ℤ) - 1) - k from by omega]; exact hkey k

/-- Uniqueness of the advanced Green's function from its `d` consecutive boundary conditions on
`[m, m + d - 1]`, shifted homogeneous propagation for `n < m`, and cutoff `m + d ≤ n ↦ 0`. -/
theorem advancedGreen_unique_from_boundary {d : ℕ} (hd : 2 ≤ d) {c : Fin (d + 1) → ℤ → K}
    (hc0 : ∀ n, c 0 n ≠ 0) (hcd : ∀ n, c (Fin.last d) n ≠ 0)
    {F : Fin d → (ℤ → K)} (hF : ∀ j, IsHomSol d c (F j)) (hli : LinearIndependent K F)
    {g : ℤ → K} {m : ℤ} (hvan : ∀ n, m + 1 ≤ n → n ≤ m + (d : ℤ) - 1 → g n = 0)
    (hm : g m = (c (Fin.last d) (m + d))⁻¹) (hlt : ∀ n, n < m → evalOp d c g (n + d) = 0)
    (hgt : ∀ n, m + (d : ℤ) ≤ n → g n = 0) :
    g = fun n ↦ advancedGreen d F (c (Fin.last d)) n m := by
  ext n; by_cases hwin : n ≤ m + ((d : ℤ) - 1)
  · exact eq_advancedGreen_of_le_add (by omega) hc0 hcd hF hli
      (fun k hk1 hk2 ↦ hvan k hk1 (by omega)) hm hlt hwin
  · rw [hgt n (by omega), advancedGreen_of_lt d F (c (Fin.last d)) (by omega)]

/-- Advanced particular solution
`∑ m ∈ Finset.Icc n (-1 : ℤ), advancedGreen d F cd n m * r (m + d)`, vanishing for `0 ≤ n`. -/
def advancedParticular (d : ℕ) (F : Fin d → (ℤ → K)) (cd r : ℤ → K) (n : ℤ) : K :=
  ∑ m ∈ Finset.Icc n (-1 : ℤ), advancedGreen d F cd n m * r (m + d)

theorem advancedParticular_def (d : ℕ) (F : Fin d → (ℤ → K)) (cd r : ℤ → K) (n : ℤ) :
    advancedParticular d F cd r n =
      ∑ m ∈ Finset.Icc n (-1 : ℤ), advancedGreen d F cd n m * r (m + d) := by rfl

theorem advancedParticular_apply (d : ℕ) (F : Fin d → (ℤ → K)) (cd r : ℤ → K) (n : ℤ) :
    advancedParticular d F cd r n =
      ∑ m ∈ Finset.Icc n (-1 : ℤ), advancedGreen d F cd n m * r (m + d) := by rfl

@[simp, grind =] theorem advancedParticular_of_nonneg (d : ℕ) (F : Fin d → (ℤ → K)) (cd r : ℤ → K)
    {n : ℤ} (h : 0 ≤ n) : advancedParticular d F cd r n = 0 := by
  rw [advancedParticular_def, Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty]

/-- Basis invariance of `advancedParticular` across any two linearly independent `d`-tuples of
homogeneous solutions. -/
theorem advancedParticular_invariant {d : ℕ} {c : Fin (d + 1) → ℤ → K}
    (hc0 : ∀ n, c 0 n ≠ 0) (hcd : ∀ n, c (Fin.last d) n ≠ 0) {F F' : Fin d → (ℤ → K)}
    (hF : ∀ j, IsHomSol d c (F j)) (hli : LinearIndependent K F)
    (hF' : ∀ j, IsHomSol d c (F' j)) (hli' : LinearIndependent K F')
    (cd r : ℤ → K) (n : ℤ) : advancedParticular d F' cd r n = advancedParticular d F cd r n := by
  rw [advancedParticular_def, advancedParticular_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [advancedGreen_invariant hc0 hcd hF hli hF' hli']

/-- Evaluating `evalOp` on `advancedParticular` gives `r n` for `n < d` and `0` for `n ≥ d`. -/
theorem evalOp_advancedParticular {d : ℕ} {c : Fin (d + 1) → ℤ → K} (hd : 1 ≤ d)
    (hc0 : ∀ n, c 0 n ≠ 0) (hcd : ∀ n, c (Fin.last d) n ≠ 0)
    {F : Fin d → (ℤ → K)} (hF : ∀ j, IsHomSol d c (F j)) (hli : LinearIndependent K F)
    (r : ℤ → K) (n : ℤ) :
    evalOp d c (advancedParticular d F (c (Fin.last d)) r) n =
      if n < (d : ℤ) then r n else 0 := by
  by_cases hn : n < (d : ℤ)
  · rw [ite_true_eq hn, evalOp_apply]
    have hexp : ∀ k : Fin (d + 1), advancedParticular d F (c (Fin.last d)) r (n - k) =
        ∑ m ∈ Finset.Icc (n - d) (-1 : ℤ),
          advancedGreen d F (c (Fin.last d)) (n - k) m * r (m + d) := fun k ↦ by
      have := Nat.le_of_lt_succ k.isLt; rw [advancedParticular_def]
      refine Finset.sum_subset (Finset.Icc_subset_Icc_left (by omega)) fun m hm hnot ↦ ?_
      rw [Finset.mem_Icc] at hm hnot
      rw [advancedGreen_of_lt d F (c (Fin.last d)) (by omega), zero_mul]
    have hnd : n = (n - d) + d := (sub_add_cancel n (d : ℤ)).symm
    calc (∑ k : Fin (d + 1), c k n * advancedParticular d F (c (Fin.last d)) r (n - k))
        = ∑ k : Fin (d + 1), ∑ m ∈ Finset.Icc (n - d) (-1 : ℤ),
            c k n * (advancedGreen d F (c (Fin.last d)) (n - k) m * r (m + d)) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hexp k, Finset.mul_sum]
      _ = ∑ m ∈ Finset.Icc (n - d) (-1 : ℤ),
            (evalOp d c (fun j ↦ advancedGreen d F (c (Fin.last d)) j m) ((n - d) + d)) *
              r (m + d) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [← hnd, evalOp_apply, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_assoc]
      _ = ∑ m ∈ Finset.Icc (n - d) (-1 : ℤ), (if m = n - d then 1 else 0) * r (m + d) :=
          Finset.sum_congr rfl fun m _ ↦ by
            rw [evalOp_advancedGreen_shift_eq_delta hd hc0 hcd hF hli (n - d) m]
      _ = r n := by
          have hmem : n - (d : ℤ) ∈ Finset.Icc (n - d) (-1 : ℤ) :=
            Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
          simp [hmem, sub_add_cancel]
  · rw [ite_false_eq hn, evalOp_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by
      have := Nat.le_of_lt_succ k.isLt
      rw [advancedParticular_of_nonneg d F (c (Fin.last d)) r (by omega), mul_zero]

/-- The advanced particular solution vanishes on `[0, d - 1]` and solves `evalOp d c P_a n = r n`
for all `n < d`. -/
theorem advanced_particular_solves {d : ℕ} (hd : 2 ≤ d) {c : Fin (d + 1) → ℤ → K}
    (hc0 : ∀ n, c 0 n ≠ 0) (hcd : ∀ n, c (Fin.last d) n ≠ 0)
    {F : Fin d → (ℤ → K)} (hF : ∀ j, IsHomSol d c (F j)) (hli : LinearIndependent K F)
    (r : ℤ → K) :
    (∀ n : ℤ, 0 ≤ n → n < (d : ℤ) → advancedParticular d F (c (Fin.last d)) r n = 0) ∧
      (∀ n : ℤ, n < (d : ℤ) →
        evalOp d c (advancedParticular d F (c (Fin.last d)) r) n = r n) := by
  refine ⟨fun n hn0 _ ↦ advancedParticular_of_nonneg d F (c (Fin.last d)) r hn0, fun n hn ↦ ?_⟩
  rw [evalOp_advancedParticular (by omega) hc0 hcd hF hli r n, ite_true_eq hn]

end AdvancedGreen

/-! ### Full three-zone piecewise solution and basis invariance -/

section FullSolutionAndInvariance

variable {K : Type*} [Field K]

/-- Two-sided particular solution `retardedParticular + advancedParticular`, vanishing on
`0, ..., d - 1` and solving `evalOp d c f = r` across all `ℤ`. -/
def greenParticular (d : ℕ) (F : Fin d → (ℤ → K)) (c₀ cd r : ℤ → K) (n : ℤ) : K :=
  retardedParticular d F c₀ r n + advancedParticular d F cd r n

theorem greenParticular_def (d : ℕ) (F : Fin d → (ℤ → K)) (c₀ cd r : ℤ → K) (n : ℤ) :
    greenParticular d F c₀ cd r n =
      retardedParticular d F c₀ r n + advancedParticular d F cd r n := by rfl

theorem greenParticular_apply (d : ℕ) (F : Fin d → (ℤ → K)) (c₀ cd r : ℤ → K) (n : ℤ) :
    greenParticular d F c₀ cd r n =
      retardedParticular d F c₀ r n + advancedParticular d F cd r n := by rfl

@[simp, grind =] theorem greenParticular_apply_fin (d : ℕ) (F : Fin d → (ℤ → K)) (c₀ cd r : ℤ → K)
    (i : Fin d) : greenParticular d F c₀ cd r (i : ℤ) = 0 := by
  rw [greenParticular_def, retardedParticular_of_lt d F c₀ r (Int.ofNat_lt.mpr i.isLt),
    advancedParticular_of_nonneg d F cd r (Int.natCast_nonneg i), zero_add]

/-- Basis invariance of `greenParticular` across any two linearly independent `d`-tuples of
homogeneous solutions. -/
theorem greenParticular_invariant {d : ℕ} {c : Fin (d + 1) → ℤ → K}
    (hc0 : ∀ n, c 0 n ≠ 0) (hcd : ∀ n, c (Fin.last d) n ≠ 0) {F F' : Fin d → (ℤ → K)}
    (hF : ∀ j, IsHomSol d c (F j)) (hli : LinearIndependent K F)
    (hF' : ∀ j, IsHomSol d c (F' j)) (hli' : LinearIndependent K F')
    (c₀ cd r : ℤ → K) (n : ℤ) : greenParticular d F' c₀ cd r n = greenParticular d F c₀ cd r n := by
  rw [greenParticular_def, greenParticular_def,
    retardedParticular_invariant hc0 hcd hF hli hF' hli',
    advancedParticular_invariant hc0 hcd hF hli hF' hli']

/-- For `1 ≤ d` and a linearly independent `d`-tuple `F` of homogeneous solutions of `c`,
`greenParticular d F (c 0) (c (Fin.last d)) r` solves `evalOp d c f = r` across all `ℤ`. -/
theorem isInhomSol_greenParticular {d : ℕ} {c : Fin (d + 1) → ℤ → K} (hd : 1 ≤ d)
    (hc0 : ∀ n, c 0 n ≠ 0) (hcd : ∀ n, c (Fin.last d) n ≠ 0)
    {F : Fin d → (ℤ → K)} (hF : ∀ j, IsHomSol d c (F j)) (hli : LinearIndependent K F)
    (r : ℤ → K) : IsInhomSol d c r (greenParticular d F (c 0) (c (Fin.last d)) r) := by
  intro n
  rw [show greenParticular d F (c 0) (c (Fin.last d)) r =
      retardedParticular d F (c 0) r + advancedParticular d F (c (Fin.last d)) r from
    funext fun k ↦ greenParticular_def d F (c 0) (c (Fin.last d)) r k, evalOp_add,
    evalOp_retardedParticular hd hc0 hcd hF hli r n,
    evalOp_advancedParticular hd hc0 hcd hF hli r n]
  by_cases hn : (d : ℤ) ≤ n
  · rw [ite_true_eq hn, ite_false_eq (not_lt.mpr hn), add_zero]
  · rw [ite_false_eq hn, ite_true_eq (not_le.mp hn), zero_add]

/-- Full two-sided inhomogeneous solution matching `α : Fin d → K` on `0, ..., d - 1`, formed as
`complementarySol d c α + greenParticular d F (c 0) (c (Fin.last d)) r`. -/
def greenFullSol (d : ℕ) (c : Fin (d + 1) → ℤ → K) (F : Fin d → (ℤ → K))
    (α : Fin d → K) (r : ℤ → K) (n : ℤ) : K :=
  complementarySol d c α n + greenParticular d F (c 0) (c (Fin.last d)) r n

theorem greenFullSol_def (d : ℕ) (c : Fin (d + 1) → ℤ → K) (F : Fin d → (ℤ → K))
    (α : Fin d → K) (r : ℤ → K) (n : ℤ) :
    greenFullSol d c F α r n =
      complementarySol d c α n + greenParticular d F (c 0) (c (Fin.last d)) r n := by rfl

theorem greenFullSol_apply (d : ℕ) (c : Fin (d + 1) → ℤ → K) (F : Fin d → (ℤ → K))
    (α : Fin d → K) (r : ℤ → K) (n : ℤ) :
    greenFullSol d c F α r n =
      complementarySol d c α n + greenParticular d F (c 0) (c (Fin.last d)) r n := by rfl

@[simp, grind =] theorem greenFullSol_apply_fin (d : ℕ) (c : Fin (d + 1) → ℤ → K)
    (F : Fin d → (ℤ → K)) (α : Fin d → K) (r : ℤ → K) (i : Fin d) :
    greenFullSol d c F α r (i : ℤ) = α i := by
  rw [greenFullSol_def, complementarySol_apply_fin, greenParticular_apply_fin, add_zero]

/-- `greenFullSol d c F α r` solves `evalOp d c f = r` across all `ℤ`. -/
theorem isInhomSol_greenFullSol {d : ℕ} {c : Fin (d + 1) → ℤ → K} (hd : 1 ≤ d)
    (hc0 : ∀ n, c 0 n ≠ 0) (hcd : ∀ n, c (Fin.last d) n ≠ 0)
    {F : Fin d → (ℤ → K)} (hF : ∀ j, IsHomSol d c (F j)) (hli : LinearIndependent K F)
    (α : Fin d → K) (r : ℤ → K) : IsInhomSol d c r (greenFullSol d c F α r) := by
  rw [show greenFullSol d c F α r =
      greenParticular d F (c 0) (c (Fin.last d)) r + complementarySol d c α by
    ext n; rw [greenFullSol_def, Pi.add_apply, add_comm]]
  exact (isInhomSol_greenParticular hd hc0 hcd hF hli r).add_hom
    (isHomSol_complementarySol hc0 hcd α)

/-- Every solution `f` of `evalOp d c f = r` matching `α` on `0, ..., d - 1` equals
`greenFullSol d c F α r` across all `ℤ`. -/
theorem eq_greenFullSol_of_isInhomSol {d : ℕ} {c : Fin (d + 1) → ℤ → K} (hd : 1 ≤ d)
    (hc0 : ∀ n, c 0 n ≠ 0) (hcd : ∀ n, c (Fin.last d) n ≠ 0)
    {F : Fin d → (ℤ → K)} (hF : ∀ j, IsHomSol d c (F j)) (hli : LinearIndependent K F)
    {r f : ℤ → K} (hf : IsInhomSol d c r f) {α : Fin d → K}
    (hinit : ∀ i : Fin d, f (i : ℤ) = α i) : f = greenFullSol d c F α r :=
  eq_of_isInhomSol_eqOn hc0 hcd hf (isInhomSol_greenFullSol hd hc0 hcd hF hli α r) 0 fun i ↦ by
    rw [zero_add, hinit i, greenFullSol_apply_fin]

/-- Three-zone piecewise expansion of `greenFullSol d c F α r` on `n < 0`, `0 ≤ n < d`, and
`d ≤ n`. -/
theorem greenFullSol_piecewise_eq (d : ℕ) (c : Fin (d + 1) → ℤ → K) (F : Fin d → (ℤ → K))
    (α : Fin d → K) (r : ℤ → K) (n : ℤ) :
    greenFullSol d c F α r n =
      if n < 0 then complementarySol d c α n + advancedParticular d F (c (Fin.last d)) r n
      else if n < (d : ℤ) then complementarySol d c α n
      else complementarySol d c α n + retardedParticular d F (c 0) r n := by
  rw [greenFullSol_def, greenParticular_def]; split_ifs with hneg hlt
  · rw [retardedParticular_of_lt d F (c 0) r (by omega), zero_add]
  · rw [retardedParticular_of_lt d F (c 0) r hlt,
      advancedParticular_of_nonneg d F (c (Fin.last d)) r (not_lt.mp hneg), add_zero, add_zero]
  · rw [advancedParticular_of_nonneg d F (c (Fin.last d)) r (not_lt.mp hneg), add_zero]

/-- The three-zone piecewise Green's function formula agrees with `greenFullSol`, solves
`evalOp d c f n = r n` for all `n : ℤ`, and satisfies `f i = α i` for `0 ≤ i < d`. -/
theorem full_solution_piecewise_solves {d : ℕ} (hd : 2 ≤ d) {c : Fin (d + 1) → ℤ → K}
    (hc0 : ∀ n, c 0 n ≠ 0) (hcd : ∀ n, c (Fin.last d) n ≠ 0)
    {F : Fin d → (ℤ → K)} (hF : ∀ j, IsHomSol d c (F j)) (hli : LinearIndependent K F)
    (α : Fin d → K) (r : ℤ → K) :
    let f : ℤ → K := fun n ↦
      if n < 0 then complementarySol d c α n + advancedParticular d F (c (Fin.last d)) r n
      else if n < (d : ℤ) then complementarySol d c α n
      else complementarySol d c α n + retardedParticular d F (c 0) r n
    (∀ n : ℤ, evalOp d c f n = r n) ∧ (∀ i : Fin d, f (i : ℤ) = α i) ∧
      f = greenFullSol d c F α r := by
  intro f
  have hfeq : f = greenFullSol d c F α r :=
    funext fun n ↦ (greenFullSol_piecewise_eq d c F α r n).symm
  exact ⟨fun n ↦ by rw [hfeq]; exact isInhomSol_greenFullSol (by omega) hc0 hcd hF hli α r n,
    fun i ↦ by rw [hfeq]; exact greenFullSol_apply_fin d c F α r i, hfeq⟩

/-- Any solution `f` of `evalOp d c f = r` matching `α` on `0, ..., d - 1` equals the three-zone
piecewise Green's function formula at every `n : ℤ`. -/
theorem full_solution_piecewise_unique {d : ℕ} (hd : 2 ≤ d) {c : Fin (d + 1) → ℤ → K}
    (hc0 : ∀ n, c 0 n ≠ 0) (hcd : ∀ n, c (Fin.last d) n ≠ 0)
    {F : Fin d → (ℤ → K)} (hF : ∀ j, IsHomSol d c (F j)) (hli : LinearIndependent K F)
    {r f : ℤ → K} (hf : IsInhomSol d c r f) (α : Fin d → K)
    (hinit : ∀ i : Fin d, f (i : ℤ) = α i) (n : ℤ) :
    f n = if n < 0 then complementarySol d c α n + advancedParticular d F (c (Fin.last d)) r n
      else if n < (d : ℤ) then complementarySol d c α n
      else complementarySol d c α n + retardedParticular d F (c 0) r n := by
  rw [eq_greenFullSol_of_isInhomSol (by omega) hc0 hcd hF hli hf hinit, greenFullSol_piecewise_eq]

/-- Basis invariance of both normalized retarded and advanced determinant ratios across any two
linearly independent `d`-tuples of homogeneous solutions. -/
theorem determinant_ratios_basis_invariant {d : ℕ} {c : Fin (d + 1) → ℤ → K}
    (hc0 : ∀ n, c 0 n ≠ 0) (hcd : ∀ n, c (Fin.last d) n ≠ 0) {F F' : Fin d → (ℤ → K)}
    (hF : ∀ j, IsHomSol d c (F j)) (hli : LinearIndependent K F)
    (hF' : ∀ j, IsHomSol d c (F' j)) (hli' : LinearIndependent K F') (m n : ℤ) :
    retardedDet d F' m n / retardedDet d F' m m = retardedDet d F m n / retardedDet d F m m ∧
      advancedDet d F' m n / advancedDet d F' m m = advancedDet d F m n / advancedDet d F m m :=
  ⟨retardedDet_div_invariant hc0 hcd hF hli hF' hli' m n,
    advancedDet_div_invariant hc0 hcd hF hli hF' hli' m n⟩

/-- Basis invariance of `retardedGreen`, `advancedGreen`, and `greenFullSol` across any two
linearly independent `d`-tuples of homogeneous solutions. -/
theorem green_functions_basis_invariant {d : ℕ} {c : Fin (d + 1) → ℤ → K}
    (hc0 : ∀ n, c 0 n ≠ 0) (hcd : ∀ n, c (Fin.last d) n ≠ 0) {F F' : Fin d → (ℤ → K)}
    (hF : ∀ j, IsHomSol d c (F j)) (hli : LinearIndependent K F)
    (hF' : ∀ j, IsHomSol d c (F' j)) (hli' : LinearIndependent K F') :
    (∀ n m : ℤ, retardedGreen d F' (c 0) n m = retardedGreen d F (c 0) n m) ∧
      (∀ n m : ℤ, advancedGreen d F' (c (Fin.last d)) n m =
        advancedGreen d F (c (Fin.last d)) n m) ∧
      (∀ (α : Fin d → K) (r : ℤ → K) (n : ℤ),
        greenFullSol d c F' α r n = greenFullSol d c F α r n) := by
  refine ⟨retardedGreen_invariant hc0 hcd hF hli hF' hli' (c 0),
    advancedGreen_invariant hc0 hcd hF hli hF' hli' (c (Fin.last d)), fun α r n ↦ ?_⟩
  rw [greenFullSol_def, greenFullSol_def,
    greenParticular_invariant hc0 hcd hF hli hF' hli' (c 0) (c (Fin.last d)) r n]

end FullSolutionAndInvariance

/-! ### Variable-coefficient carrier, non-vacuity witness, and discrepancy counterexamples -/

section VariableCoeffAndErrata

/-- Variable-coefficient second-order difference coefficients over `ℚ` corresponding to
`(2n - 1) f(n) - 4n f(n - 1) + (2n + 1) f(n - 2)`. -/
def ex3Coeffs : Fin 3 → ℤ → ℚ :=
  ![fun n ↦ 2 * (n : ℚ) - 1, fun n ↦ -4 * (n : ℚ), fun n ↦ 2 * (n : ℚ) + 1]

theorem ex3Coeffs_def : ex3Coeffs = (![fun n ↦ 2 * (n : ℚ) - 1, fun n ↦ -4 * (n : ℚ),
    fun n ↦ 2 * (n : ℚ) + 1] : Fin 3 → ℤ → ℚ) := by rfl

@[simp, grind =] theorem ex3Coeffs_zero (n : ℤ) : ex3Coeffs 0 n = 2 * (n : ℚ) - 1 := by rfl
@[simp, grind =] theorem ex3Coeffs_one (n : ℤ) : ex3Coeffs 1 n = -4 * (n : ℚ) := by rfl
@[simp, grind =] theorem ex3Coeffs_two (n : ℤ) : ex3Coeffs 2 n = 2 * (n : ℚ) + 1 := by rfl
@[simp, grind =] theorem ex3Coeffs_last (n : ℤ) :
    ex3Coeffs (Fin.last 2) n = 2 * (n : ℚ) + 1 := by rfl

/-- The leading coefficient `2n - 1` of `ex3Coeffs` never vanishes on `ℤ`. -/
theorem ex3Coeffs_zero_ne_zero (n : ℤ) : ex3Coeffs 0 n ≠ 0 := by
  rw [ex3Coeffs_zero]; intro h; have : (2 * n - 1 : ℤ) = 0 := by exact_mod_cast h
  omega

/-- The trailing coefficient `2n + 1` of `ex3Coeffs` never vanishes on `ℤ`. -/
theorem ex3Coeffs_last_ne_zero (n : ℤ) : ex3Coeffs (Fin.last 2) n ≠ 0 := by
  rw [ex3Coeffs_last]; intro h; have : (2 * n + 1 : ℤ) = 0 := by exact_mod_cast h
  omega

/-- Noncanonical fundamental basis `![fun _ ↦ 1, fun n ↦ (n + 1) ^ 2]` for `ex3Coeffs` over `ℚ`. -/
def ex3Basis : Fin 2 → (ℤ → ℚ) := ![fun _ ↦ (1 : ℚ), fun n ↦ ((n : ℚ) + 1) ^ 2]

theorem ex3Basis_def :
    ex3Basis = (![fun _ ↦ (1 : ℚ), fun n ↦ ((n : ℚ) + 1) ^ 2] : Fin 2 → ℤ → ℚ) := by rfl

@[simp, grind =] theorem ex3Basis_zero (n : ℤ) : ex3Basis 0 n = 1 := by rfl
@[simp, grind =] theorem ex3Basis_one (n : ℤ) : ex3Basis 1 n = ((n : ℚ) + 1) ^ 2 := by rfl

/-- Both members of `ex3Basis` satisfy `IsHomSol 2 ex3Coeffs`. -/
theorem isHomSol_ex3Basis (j : Fin 2) : IsHomSol 2 ex3Coeffs (ex3Basis j) := by
  intro n; rw [evalOp_apply, Fin.sum_univ_three]
  simp only [Fin.val_zero, CharP.cast_eq_zero, sub_zero, Fin.val_one, Nat.cast_one, Fin.val_two,
    Nat.cast_ofNat, ex3Coeffs_zero, ex3Coeffs_one, ex3Coeffs_two]
  fin_cases j
  · simp only [Fin.zero_eta, ex3Basis_zero]; ring
  · simp only [Fin.mk_one, ex3Basis_one]; push_cast; ring

/-- Closed-form Casoratian of `ex3Basis`: `casoratian 2 ex3Basis m = 2 * m + 3`. -/
theorem casoratian_ex3Basis (m : ℤ) : casoratian 2 ex3Basis m = 2 * (m : ℚ) + 3 := by
  rw [casoratian_two, ex3Basis_zero, ex3Basis_zero, ex3Basis_one, ex3Basis_one]; push_cast; ring

/-- `ex3Basis` is linearly independent over `ℚ`. -/
theorem linearIndependent_ex3Basis : LinearIndependent ℚ ex3Basis := by
  rw [← casoratian_ne_zero_iff_linearIndependent ex3Coeffs_zero_ne_zero
    ex3Coeffs_last_ne_zero 0 isHomSol_ex3Basis, casoratian_ex3Basis]
  norm_num

/-- Closed-form retarded determinant: `retardedDet 2 ex3Basis m n = (n + 1) ^ 2 - m ^ 2`. -/
theorem retardedDet_ex3Basis (m n : ℤ) :
    retardedDet 2 ex3Basis m n = ((n : ℚ) + 1) ^ 2 - (m : ℚ) ^ 2 := by
  rw [retardedDet_def, Matrix.det_fin_two]; simp; ring

/-- Self-evaluated retarded determinant: `retardedDet 2 ex3Basis m m = 2 * m + 1`. -/
theorem retardedDet_ex3Basis_self (m : ℤ) : retardedDet 2 ex3Basis m m = 2 * (m : ℚ) + 1 := by
  rw [retardedDet_ex3Basis]; ring

/-- The self-evaluated retarded determinant `2 * m + 1` of `ex3Basis` never vanishes on `ℤ`. -/
theorem retardedDet_ex3Basis_self_ne_zero (m : ℤ) : retardedDet 2 ex3Basis m m ≠ 0 := by
  rw [retardedDet_ex3Basis_self]; intro h; have : (2 * m + 1 : ℤ) = 0 := by exact_mod_cast h
  omega

/-- Closed-form advanced determinant: `advancedDet 2 ex3Basis m n = (n + 1) ^ 2 - (m + 2) ^ 2`. -/
theorem advancedDet_ex3Basis (m n : ℤ) :
    advancedDet 2 ex3Basis m n = ((n : ℚ) + 1) ^ 2 - ((m : ℚ) + 2) ^ 2 := by
  rw [advancedDet_def, Matrix.det_fin_two]; simp

/-- Self-evaluated advanced determinant: `advancedDet 2 ex3Basis m m = -(2 * m + 3)`. -/
theorem advancedDet_ex3Basis_self (m : ℤ) : advancedDet 2 ex3Basis m m = -(2 * (m : ℚ) + 3) := by
  rw [advancedDet_ex3Basis]; ring

/-- The self-evaluated advanced determinant `-(2 * m + 3)` of `ex3Basis` never vanishes on `ℤ`. -/
theorem advancedDet_ex3Basis_self_ne_zero (m : ℤ) : advancedDet 2 ex3Basis m m ≠ 0 := by
  rw [advancedDet_ex3Basis_self, neg_ne_zero]; intro h
  have : (2 * m + 3 : ℤ) = 0 := by exact_mod_cast h
  omega

/-- Intended-domain non-vacuity witness on the variable-coefficient equation `ex3Coeffs` (`d = 2`
over `ℚ`): `ex3Coeffs` and `ex3Basis` satisfy all nondegeneracy and fundamental-basis hypotheses
jointly and realize the retarded/advanced delta equations and piecewise full solution. -/
theorem nonvacuity_ex3Witness (α : Fin 2 → ℚ) (r : ℤ → ℚ) :
    (2 ≤ (2 : ℕ)) ∧ (∀ n, ex3Coeffs 0 n ≠ 0) ∧ (∀ n, ex3Coeffs (Fin.last 2) n ≠ 0) ∧
      (∀ j, IsHomSol 2 ex3Coeffs (ex3Basis j)) ∧ LinearIndependent ℚ ex3Basis ∧
      (∀ n m : ℤ, evalOp 2 ex3Coeffs
        (fun k ↦ retardedGreen 2 ex3Basis (ex3Coeffs 0) k m) n = if m = n then 1 else 0) ∧
      (∀ n m : ℤ, evalOp 2 ex3Coeffs
        (fun k ↦ advancedGreen 2 ex3Basis (ex3Coeffs (Fin.last 2)) k m) (n + 2) =
        if m = n then 1 else 0) ∧
      (∀ n : ℤ, evalOp 2 ex3Coeffs (greenFullSol 2 ex3Coeffs ex3Basis α r) n = r n) := by
  have hc0 := ex3Coeffs_zero_ne_zero
  have hcd := ex3Coeffs_last_ne_zero
  have hF := isHomSol_ex3Basis
  have hli := linearIndependent_ex3Basis
  have hfull := full_solution_piecewise_solves le_rfl hc0 hcd hF hli α r
  exact ⟨le_rfl, hc0, hcd, hF, hli, retardedGreen_delta_eq le_rfl hc0 hcd hF hli,
    advancedGreen_shift_delta_eq le_rfl hc0 hcd hF hli,
    fun n ↦ by rw [← hfull.2.2]; exact hfull.1 n⟩

/-- Counterexample for the un-cutoff retarded determinant ratio `retardedGreenRaw` on `ex3Coeffs`:
at `n = m - 2 < m` it evaluates to `-1 / (2 * m + 1) ≠ 0`, and at `n = m` it satisfies
`evalOp 2 ex3Coeffs (fun n ↦ retardedGreenRaw 2 ex3Basis (ex3Coeffs 0) n m) m = 0 ≠ 1`. -/
theorem erratum_raw_retarded_ne_zero_at_sub_order (m : ℤ) :
    retardedGreenRaw 2 ex3Basis (ex3Coeffs 0) (m - 2) m = -1 / (2 * (m : ℚ) + 1) ∧
      retardedGreenRaw 2 ex3Basis (ex3Coeffs 0) (m - 2) m ≠ 0 ∧
      evalOp 2 ex3Coeffs (fun n ↦ retardedGreenRaw 2 ex3Basis (ex3Coeffs 0) n m) m = 0 ∧
      evalOp 2 ex3Coeffs (fun n ↦ retardedGreenRaw 2 ex3Basis (ex3Coeffs 0) n m) m ≠ 1 := by
  have hc0 : (2 * (m : ℚ) - 1) ≠ 0 := by simpa only [ex3Coeffs_zero] using ex3Coeffs_zero_ne_zero m
  have hden : (2 * (m : ℚ) + 1) ≠ 0 := by
    simpa only [retardedDet_ex3Basis_self] using retardedDet_ex3Basis_self_ne_zero m
  have hval : retardedGreenRaw 2 ex3Basis (ex3Coeffs 0) (m - 2) m = -1 / (2 * (m : ℚ) + 1) := by
    rw [retardedGreenRaw_apply, retardedDet_ex3Basis, retardedDet_ex3Basis_self, ex3Coeffs_zero,
      show ((((m - 2 : ℤ) : ℚ) + 1) ^ 2 - (m : ℚ) ^ 2) = -(2 * (m : ℚ) - 1) by push_cast; ring]
    field_simp
  have heval : evalOp 2 ex3Coeffs
      (fun n ↦ retardedGreenRaw 2 ex3Basis (ex3Coeffs 0) n m) m = 0 := by
    let a : ℚ := (ex3Coeffs 0 m)⁻¹ / retardedDet 2 ex3Basis m m
    rw [show (fun n ↦ retardedGreenRaw 2 ex3Basis (ex3Coeffs 0) n m) =
        a • retardedDet 2 ex3Basis m by
      ext n; rw [retardedGreenRaw_apply, Pi.smul_apply, smul_eq_mul]; dsimp only [a]; ring,
      evalOp_smul, isHomSol_retardedDet (by omega : 1 ≤ 2) isHomSol_ex3Basis m m, mul_zero]
  exact ⟨hval, by rw [hval]; exact div_ne_zero (by norm_num) hden, heval,
    by rw [heval]; exact zero_ne_one⟩

/-- Counterexample for the un-cutoff advanced determinant ratio `advancedGreenRaw` on `ex3Coeffs`:
at `n = m + 2 > m` it evaluates to `-1 / (2 * m + 3) ≠ 0` and satisfies
`evalOp 2 ex3Coeffs (fun n ↦ advancedGreenRaw 2 ex3Basis (ex3Coeffs (Fin.last 2)) n m) (m + 2) =
0 ≠ 1`. -/
theorem erratum_raw_advanced_ne_zero_at_add_order (m : ℤ) :
    advancedGreenRaw 2 ex3Basis (ex3Coeffs (Fin.last 2)) (m + 2) m = -1 / (2 * (m : ℚ) + 3) ∧
      advancedGreenRaw 2 ex3Basis (ex3Coeffs (Fin.last 2)) (m + 2) m ≠ 0 ∧
      evalOp 2 ex3Coeffs
        (fun n ↦ advancedGreenRaw 2 ex3Basis (ex3Coeffs (Fin.last 2)) n m) (m + 2) = 0 ∧
      evalOp 2 ex3Coeffs
        (fun n ↦ advancedGreenRaw 2 ex3Basis (ex3Coeffs (Fin.last 2)) n m) (m + 2) ≠ 1 := by
  have hc2 : (2 * (m : ℚ) + 5) ≠ 0 := by
    have h := ex3Coeffs_last_ne_zero (m + 2); rw [ex3Coeffs_last] at h
    intro hc; apply h; push_cast; linarith
  have hden : (2 * (m : ℚ) + 3) ≠ 0 :=
    neg_ne_zero.mp (by simpa only [advancedDet_ex3Basis_self] using
      advancedDet_ex3Basis_self_ne_zero m)
  have hval : advancedGreenRaw 2 ex3Basis (ex3Coeffs (Fin.last 2)) (m + 2) m =
      -1 / (2 * (m : ℚ) + 3) := by
    rw [advancedGreenRaw_apply, advancedDet_ex3Basis, advancedDet_ex3Basis_self, ex3Coeffs_last,
      show 2 * (((m + (2 : ℕ) : ℤ) : ℚ)) + 1 = 2 * (m : ℚ) + 5 by push_cast; ring,
      show ((((m + 2 : ℤ) : ℚ) + 1) ^ 2 - ((m : ℚ) + 2) ^ 2) = 2 * (m : ℚ) + 5 by push_cast; ring]
    field_simp
  have heval : evalOp 2 ex3Coeffs
      (fun n ↦ advancedGreenRaw 2 ex3Basis (ex3Coeffs (Fin.last 2)) n m) (m + 2) = 0 := by
    let a : ℚ := (ex3Coeffs (Fin.last 2) (m + 2))⁻¹ / advancedDet 2 ex3Basis m m
    rw [show (fun n ↦ advancedGreenRaw 2 ex3Basis (ex3Coeffs (Fin.last 2)) n m) =
        a • advancedDet 2 ex3Basis m by
      ext n; rw [advancedGreenRaw_apply, Pi.smul_apply, smul_eq_mul,
        show (m + ((2 : ℕ) : ℤ)) = m + 2 from rfl]; dsimp only [a]; ring,
      evalOp_smul, isHomSol_advancedDet (by omega : 1 ≤ 2) isHomSol_ex3Basis m (m + 2), mul_zero]
  exact ⟨hval, by rw [hval]; exact div_ne_zero (by norm_num) hden, heval,
    by rw [heval]; exact zero_ne_one⟩

/-- Concrete negative-node specialization (`m = -3 < 0`, `n = -1 < 0`, `m < n`) of
`erratum_raw_advanced_ne_zero_at_add_order`. -/
theorem erratum_raw_advanced_ne_zero_neg_node :
    (-3 : ℤ) < 0 ∧ (-1 : ℤ) < 0 ∧ (-3 : ℤ) < -1 ∧
      advancedGreenRaw 2 ex3Basis (ex3Coeffs (Fin.last 2)) (-1) (-3) = 1 / 3 ∧
      advancedGreenRaw 2 ex3Basis (ex3Coeffs (Fin.last 2)) (-1) (-3) ≠ 0 ∧
      evalOp 2 ex3Coeffs
        (fun n ↦ advancedGreenRaw 2 ex3Basis (ex3Coeffs (Fin.last 2)) n (-3)) (-1) = 0 ∧
      evalOp 2 ex3Coeffs
        (fun n ↦ advancedGreenRaw 2 ex3Basis (ex3Coeffs (Fin.last 2)) n (-3)) (-1) ≠ 1 := by
  obtain ⟨hval, hne, heval, hne1⟩ := erratum_raw_advanced_ne_zero_at_add_order (-3)
  have hm2 : (-3 : ℤ) + 2 = -1 := by decide
  rw [hm2] at hval hne heval hne1
  rw [show -1 / (2 * ((-3 : ℤ) : ℚ) + 3) = 1 / 3 by norm_num] at hval
  exact ⟨by decide, by decide, by decide, hval, hne, heval, hne1⟩

end VariableCoeffAndErrata

end Papers.arxiv_2503_19231
