module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Baeza, Pep Mulet, David Zorío,
   "High Order Extrapolation Techniques for WENO Finite-Difference Schemes Applied to NACA
   Airfoil Profiles", arXiv:2501.17590 (v1), https://arxiv.org/abs/2501.17590v1, DOI:
   https://doi.org/10.1007/978-3-319-63082-3_6. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.Weno5.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
/-!
# One-Dimensional Shu–Osher WENO5 Discretization and Linear Fifth-Order Consistency

Formalization under standard Lean axioms of `coordUpdate`, 1D cell-centered meshes, exact `2 * k`
ghost-cell counts, the semi-discrete Shu–Osher spatial operator `shuOsherSpatialOp`, RK3
constant-state preservation, scalar Lax–Friedrichs flux splitting, and fifth-order linear WENO5
polynomial exactness and `O(h^5)` truncation bounds.
-/

public section

open scoped Nat

noncomputable section

namespace Papers.arxiv_2501_17590


/-! ### 1. Multi-Dimensional Coordinate Update and 1D Shu–Osher / RK3 Scheme -/

/-- Coordinate perturbation updating coordinate `α` of `x : EuclideanSpace ℝ (Fin d)` to `ξ`. -/
def coordUpdate {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (α : Fin d) (ξ : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  x + (ξ - x α) • EuclideanSpace.single α (1 : ℝ)

theorem coordUpdate_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (α : Fin d) (ξ : ℝ) :
    coordUpdate x α ξ = x + (ξ - x α) • EuclideanSpace.single α (1 : ℝ) := by
  unfold coordUpdate; rfl

@[simp, grind =] theorem coordUpdate_same {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (α : Fin d)
    (ξ : ℝ) : coordUpdate x α ξ α = ξ := by simp [coordUpdate_def]

@[simp, grind =] theorem coordUpdate_ne {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {α β : Fin d}
    (ξ : ℝ) (h : β ≠ α) : coordUpdate x α ξ β = x β := by simp [coordUpdate_def, h]

@[simp, grind =] theorem coordUpdate_self {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (α : Fin d) :
    coordUpdate x α (x α) = x := by rw [coordUpdate_def, sub_self, zero_smul, add_zero]

/-- Equivalence between `coordUpdate` and `Function.update` lifted via `WithLp.toLp 2`. -/
theorem coordUpdate_eq_toLp_update {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (α : Fin d) (ξ : ℝ) :
    coordUpdate x α ξ = WithLp.toLp 2 (Function.update x.ofLp α ξ) := by
  ext β; by_cases h : β = α <;> simp [h]

section ShuOsherAndWeno5

/-- Uniform cell width $h = 1 / N$ on $(0, 1)$. -/
@[expose] def meshStep (N : ℕ) : ℝ := 1 / (N : ℝ)

/-- Cell-centered grid coordinate $x_j = (j + 1 / 2) h$ for $j \in \mathbb{Z}$. -/
@[expose] def cellCenter (N : ℕ) (j : ℤ) : ℝ := ((j : ℝ) + 1 / 2) * meshStep N

theorem meshStep_def (N : ℕ) : meshStep N = 1 / (N : ℝ) := rfl
theorem cellCenter_def (N : ℕ) (j : ℤ) : cellCenter N j = ((j : ℝ) + 1 / 2) * meshStep N := rfl

@[simp, grind =] theorem meshStep_zero : meshStep 0 = 0 := by simp [meshStep_def]

/-- For $0 < N$, the mesh step $h = 1 / N$ is strictly positive. -/
theorem meshStep_pos {N : ℕ} (hN : 0 < N) : 0 < meshStep N := by rw [meshStep_def]; positivity

/-- Partition identity $N \cdot h = 1$ for $0 < N$. -/
theorem natCast_mul_meshStep {N : ℕ} (hN : 0 < N) : (N : ℝ) * meshStep N = 1 := by
  rw [meshStep_def, mul_one_div, div_self (Nat.cast_ne_zero.mpr hN.ne')]

/-- Adjacent cell centers have uniform spacing $x_{j+1} - x_j = h$. -/
theorem cellCenter_add_one_sub (N : ℕ) (j : ℤ) :
    cellCenter N (j + 1) - cellCenter N j = meshStep N := by
  rw [cellCenter_def, cellCenter_def]; push_cast; ring

/-- For $0 < N$, $j \mapsto x_j$ is strictly increasing on $\mathbb{Z}$. -/
theorem strictMono_cellCenter {N : ℕ} (hN : 0 < N) : StrictMono (cellCenter N) := fun i j hij ↦
  mul_lt_mul_of_pos_right (by linarith [show (i : ℝ) < (j : ℝ) from Int.cast_lt.mpr hij])
    (meshStep_pos hN)

/-- Every interior index $0 \le j < N$ places $x_j \in (0, 1)$. -/
theorem cellCenter_mem_Ioo_of_bounds {N : ℕ} (hN : 0 < N) {j : ℤ}
    (hj0 : 0 ≤ j) (hjN : j < (N : ℤ)) : cellCenter N j ∈ Set.Ioo 0 1 := by
  have hpos : 0 < meshStep N := meshStep_pos hN
  have hj_real : (0 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj0
  have hj1_real : (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hjN
  exact ⟨mul_pos (by linarith) hpos,
    (mul_lt_mul_of_pos_right (by linarith) hpos).trans_eq (natCast_mul_meshStep hN)⟩

/-- Exact characterization of interior cell centers: for $0 < N$,
$x_j \in (0, 1) \iff 0 \le j < N$. -/
theorem cellCenter_mem_Ioo_iff {N : ℕ} (hN : 0 < N) {j : ℤ} :
    cellCenter N j ∈ Set.Ioo 0 1 ↔ 0 ≤ j ∧ j < (N : ℤ) := by
  refine ⟨fun ⟨hleft, hright⟩ ↦ ?_, fun ⟨hj0, hjN⟩ ↦ cellCenter_mem_Ioo_of_bounds hN hj0 hjN⟩
  have hpos : 0 < meshStep N := meshStep_pos hN
  rw [cellCenter_def] at hleft hright
  have hj_gt : (0 : ℝ) < (j : ℝ) + 1 / 2 := (mul_pos_iff_of_pos_right hpos).mp hleft
  have hj_lt : (j : ℝ) + 1 / 2 < (N : ℝ) := (mul_lt_mul_iff_of_pos_right hpos).mp
    (by rwa [natCast_mul_meshStep hN])
  refine ⟨?_, ?_⟩
  · by_contra hneg; push Not at hneg
    linarith [show (j : ℝ) ≤ -1 by exact_mod_cast Int.le_sub_one_of_lt hneg]
  · by_contra hge; push Not at hge
    linarith [show (N : ℝ) ≤ (j : ℝ) by exact_mod_cast hge]

/-- Full 1D stencil index set $\{-k, \dots, N + k - 1\}$ needed across $0 \le j < N$ by a
$2k$-point Shu–Osher numerical flux of order $2k - 1$. -/
def stencilIndexRange (N k : ℕ) : Finset ℤ := Finset.Ico (-(k : ℤ)) ((N : ℤ) + (k : ℤ))

/-- Exterior 1D ghost-cell index set outside $\{0, \dots, N - 1\}$. -/
def ghostIndexSet1D (N k : ℕ) : Finset ℤ := stencilIndexRange N k \ Finset.Ico 0 (N : ℤ)

theorem stencilIndexRange_def (N k : ℕ) :
    stencilIndexRange N k = Finset.Ico (-(k : ℤ)) ((N : ℤ) + (k : ℤ)) := by
  unfold stencilIndexRange; rfl

theorem ghostIndexSet1D_def (N k : ℕ) :
    ghostIndexSet1D N k = stencilIndexRange N k \ Finset.Ico 0 (N : ℤ) := by
  unfold ghostIndexSet1D; rfl

/-- Left and right $2k$-point interface stencils at every interior cell $0 \le j < N$ lie inside
`stencilIndexRange N k`. -/
theorem stencil_indices_mem_stencilIndexRange {N k : ℕ} {j : ℤ}
    (hj : j ∈ Finset.Ico (0 : ℤ) (N : ℤ)) (s : Fin (2 * k)) :
    j - (k : ℤ) + (s : ℤ) ∈ stencilIndexRange N k ∧
      j - (k : ℤ) + 1 + (s : ℤ) ∈ stencilIndexRange N k := by
  rw [Finset.mem_Ico] at hj
  have hs : (s : ℤ) < 2 * (k : ℤ) := by exact_mod_cast s.isLt
  simp only [stencilIndexRange_def, Finset.mem_Ico]; omega

/-- Decomposition of `ghostIndexSet1D N k` into $k$ left and $k$ right ghost indices. -/
theorem ghostIndexSet1D_eq_union (N k : ℕ) :
    ghostIndexSet1D N k = Finset.Ico (-(k : ℤ)) 0 ∪ Finset.Ico (N : ℤ) ((N : ℤ) + (k : ℤ)) := by
  ext m; simp only [ghostIndexSet1D_def, stencilIndexRange_def, Finset.mem_sdiff, Finset.mem_union,
    Finset.mem_Ico]; omega

/-- Exact 1D ghost-cell count: a $(2k - 1)$-th order WENO scheme requires $2k$ ghost cells. -/
@[simp, grind =] theorem card_ghostIndexSet1D (N k : ℕ) : (ghostIndexSet1D N k).card = 2 * k := by
  rw [ghostIndexSet1D_eq_union, Finset.card_union_of_disjoint]
  · simp only [Int.card_Ico]; omega
  · refine Finset.disjoint_left.mpr fun m hm1 hm2 ↦ ?_
    simp only [Finset.mem_Ico] at hm1 hm2; omega

/-- Semi-discrete Shu–Osher spatial operator
$L(v)_j = -\frac{1}{h}\bigl(\hat{f}_{j+1/2} - \hat{f}_{j-1/2}\bigr)$ for a $2k$-point flux. -/
def shuOsherSpatialOp {E : Type*} [AddCommGroup E] [Module ℝ E]
    (k : ℕ) (h : ℝ) (numFlux : (Fin (2 * k) → E) → E) (v : ℤ → E) (j : ℤ) : E :=
  -(1 / h) • (numFlux (fun s ↦ v (j - (k : ℤ) + 1 + (s : ℤ))) -
    numFlux (fun s ↦ v (j - (k : ℤ) + (s : ℤ))))

theorem shuOsherSpatialOp_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (k : ℕ) (h : ℝ) (numFlux : (Fin (2 * k) → E) → E) (v : ℤ → E) (j : ℤ) :
    shuOsherSpatialOp k h numFlux v j =
      -(1 / h) • (numFlux (fun s ↦ v (j - (k : ℤ) + 1 + (s : ℤ))) -
        numFlux (fun s ↦ v (j - (k : ℤ) + (s : ℤ)))) := by
  unfold shuOsherSpatialOp; rfl

/-- Additivity of `shuOsherSpatialOp` when `numFlux` is additive. -/
theorem shuOsherSpatialOp_add {E : Type*} [AddCommGroup E] [Module ℝ E]
    (k : ℕ) (h : ℝ) {numFlux : (Fin (2 * k) → E) → E}
    (hadd : ∀ w₁ w₂, numFlux (w₁ + w₂) = numFlux w₁ + numFlux w₂) (v₁ v₂ : ℤ → E) (j : ℤ) :
    shuOsherSpatialOp k h numFlux (v₁ + v₂) j =
      shuOsherSpatialOp k h numFlux v₁ j + shuOsherSpatialOp k h numFlux v₂ j := by
  rw [shuOsherSpatialOp_def, shuOsherSpatialOp_def, shuOsherSpatialOp_def]
  have hr : (fun s : Fin (2 * k) ↦ (v₁ + v₂) (j - (k : ℤ) + 1 + (s : ℤ))) =
      (fun s : Fin (2 * k) ↦ v₁ (j - (k : ℤ) + 1 + (s : ℤ))) +
        (fun s : Fin (2 * k) ↦ v₂ (j - (k : ℤ) + 1 + (s : ℤ))) := rfl
  have hl : (fun s : Fin (2 * k) ↦ (v₁ + v₂) (j - (k : ℤ) + (s : ℤ))) =
      (fun s : Fin (2 * k) ↦ v₁ (j - (k : ℤ) + (s : ℤ))) +
        (fun s : Fin (2 * k) ↦ v₂ (j - (k : ℤ) + (s : ℤ))) := rfl
  rw [hr, hl, hadd, hadd]; module

/-- Discrete telescoping conservation of `shuOsherSpatialOp` over `0 ≤ j < N` for `h ≠ 0`. -/
theorem sum_shuOsherSpatialOp_Ico {E : Type*} [AddCommGroup E] [Module ℝ E]
    (k N : ℕ) {h : ℝ} (hh : h ≠ 0) (numFlux : (Fin (2 * k) → E) → E) (v : ℤ → E) :
    h • (∑ j ∈ Finset.Ico (0 : ℤ) (N : ℤ), shuOsherSpatialOp k h numFlux v j) =
      numFlux (fun s ↦ v (-(k : ℤ) + (s : ℤ))) -
        numFlux (fun s ↦ v ((N : ℤ) - (k : ℤ) + (s : ℤ))) := by
  let F : ℤ → E := fun j ↦ numFlux (fun s ↦ v (j - (k : ℤ) + (s : ℤ)))
  have hrange :
      Finset.Ico (0 : ℤ) (N : ℤ) = (Finset.range N).map ⟨Nat.cast, Nat.cast_injective⟩ := by
    ext m; simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨hm0, _⟩ ↦ ⟨m.toNat, by omega, Int.toNat_of_nonneg hm0⟩,
      fun ⟨n, hn, hm⟩ ↦ hm ▸ ⟨Int.natCast_nonneg n, Int.ofNat_lt.mpr hn⟩⟩
  have htel_range : ∀ M : ℕ, (∑ n ∈ Finset.range M, (F ((n : ℤ) + 1) - F (n : ℤ))) =
      F (M : ℤ) - F 0 := fun M ↦ by
    induction M with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]; push_cast; abel
  have htel : (∑ j ∈ Finset.Ico (0 : ℤ) (N : ℤ), (F (j + 1) - F j)) = F (N : ℤ) - F 0 := by
    rw [hrange, Finset.sum_map]; exact htel_range N
  have hterm : ∀ j : ℤ, h • shuOsherSpatialOp k h numFlux v j = -(F (j + 1) - F j) := fun j ↦ by
    rw [shuOsherSpatialOp_def, smul_smul, mul_neg, mul_one_div, div_self hh, neg_one_smul]
    have hshift : (fun s : Fin (2 * k) ↦ v (j - (k : ℤ) + 1 + (s : ℤ))) =
        fun s : Fin (2 * k) ↦ v ((j + 1) - (k : ℤ) + (s : ℤ)) := by ext s; congr 1; ring
    rw [hshift]
  rw [Finset.smul_sum, Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_neg_distrib, htel]
  simp [F, sub_eq_add_neg, add_comm]

/-- Constant-state annihilation of `shuOsherSpatialOp`. -/
@[simp] theorem shuOsherSpatialOp_const {E : Type*} [AddCommGroup E] [Module ℝ E]
    (k : ℕ) (h : ℝ) (numFlux : (Fin (2 * k) → E) → E) (c : E) (j : ℤ) :
    shuOsherSpatialOp k h numFlux (fun _ ↦ c) j = 0 := by simp [shuOsherSpatialOp_def]

/-- Consistency and constant-state annihilation of `shuOsherSpatialOp`. -/
theorem shuOsherSpatialOp_const_of_consistent {E : Type*} [AddCommGroup E] [Module ℝ E]
    (k : ℕ) (h : ℝ) {numFlux : (Fin (2 * k) → E) → E} {f : E → E}
    (hcons : ∀ c, numFlux (fun _ ↦ c) = f c) (c : E) (j : ℤ) :
    numFlux (fun _ ↦ c) = f c ∧ shuOsherSpatialOp k h numFlux (fun _ ↦ c) j = 0 :=
  ⟨hcons c, shuOsherSpatialOp_const k h numFlux c j⟩

/-- Coupling `shuOsherSpatialOp` with 3-stage Shu–Osher RK3 preserves constant grid states. -/
theorem shuOsherRK3_shuOsherSpatialOp_const {E : Type*} [AddCommGroup E] [Module ℝ E]
    (k : ℕ) (h dt : ℝ) (numFlux : (Fin (2 * k) → E) → E) (c : E) :
    shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
      (shuOsherSpatialOp k h numFlux) dt (fun _ ↦ c) 3 = fun _ ↦ c := by
  set L := shuOsherSpatialOp k h numFlux; set vc : ℤ → E := fun _ ↦ c
  have hL : L vc = 0 := funext fun j ↦ shuOsherSpatialOp_const k h numFlux c j
  have hs1 : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt vc 1 = vc := by
    rw [shuOsherStages_succ, Fin.sum_univ_one, Fin.val_zero, shuOsherStages_zero, hL, smul_zero,
      add_zero]
    exact one_smul ℝ vc
  have hs2 : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L dt vc 2 = vc := by
    rw [shuOsherStages_succ, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, shuOsherStages_zero,
      hs1, hL, smul_zero, smul_zero, add_zero, add_zero]
    change (3 / 4 : ℝ) • vc + (1 / 4 : ℝ) • vc = vc; module
  rw [shuOsherStages_succ, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
    shuOsherStages_zero, hs1, hs2, hL, smul_zero, smul_zero, smul_zero, add_zero, add_zero,
    add_zero]
  change (1 / 3 : ℝ) • vc + (0 : ℝ) • vc + (2 / 3 : ℝ) • vc = vc; module

/-- Sampled 1D Shu–Osher operator on `EuclideanSpace ℝ (Fin 1) → ℝ` for `tvdrk3Step`. -/
def shuOsherSampledOp (k : ℕ) (h : ℝ) (numFlux : (Fin (2 * k) → ℝ) → ℝ)
    (u : EuclideanSpace ℝ (Fin 1) → ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  shuOsherSpatialOp k h numFlux (fun m ↦ u (coordUpdate x 0 (x 0 + (m : ℝ) * h))) 0

theorem shuOsherSampledOp_def (k : ℕ) (h : ℝ) (numFlux : (Fin (2 * k) → ℝ) → ℝ)
    (u : EuclideanSpace ℝ (Fin 1) → ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    shuOsherSampledOp k h numFlux u x =
      shuOsherSpatialOp k h numFlux (fun m ↦ u (coordUpdate x 0 (x 0 + (m : ℝ) * h))) 0 := by
  unfold shuOsherSampledOp; rfl

/-- `NumericalAnalysis.tvdrk3Step` coupled with `shuOsherSampledOp` preserves constant states. -/
theorem tvdrk3Step_shuOsherSampledOp_const (k : ℕ) (h dt c : ℝ)
    (numFlux : (Fin (2 * k) → ℝ) → ℝ) :
    NumericalAnalysis.tvdrk3Step (shuOsherSampledOp k h numFlux) dt (fun _ ↦ c) = fun _ ↦ c :=
  NumericalAnalysis.tvdrk3Step_const (funext fun _ ↦ by simp [shuOsherSampledOp_def]) dt

/-! ### 2. Scalar Flux Splitting and Fifth-Order Linear WENO5 Consistency -/

/-- Positive scalar flux splitting $f^+(u) = \frac{1}{2}(f(u) + \alpha u)$. -/
def fluxSplitPos (α : ℝ) (f : ℝ → ℝ) (u : ℝ) : ℝ := (1 / 2) * (f u + α * u)

/-- Negative scalar flux splitting $f^-(u) = \frac{1}{2}(f(u) - \alpha u)$. -/
def fluxSplitNeg (α : ℝ) (f : ℝ → ℝ) (u : ℝ) : ℝ := (1 / 2) * (f u - α * u)

theorem fluxSplitPos_def (α : ℝ) (f : ℝ → ℝ) (u : ℝ) :
    fluxSplitPos α f u = (1 / 2) * (f u + α * u) := by
  unfold fluxSplitPos; rfl

theorem fluxSplitNeg_def (α : ℝ) (f : ℝ → ℝ) (u : ℝ) :
    fluxSplitNeg α f u = (1 / 2) * (f u - α * u) := by
  unfold fluxSplitNeg; rfl

/-- Exact consistency of flux splitting: $f^+(u) + f^-(u) = f(u)$. -/
@[simp, grind =] theorem fluxSplitPos_add_fluxSplitNeg (α : ℝ) (f : ℝ → ℝ) (u : ℝ) :
    fluxSplitPos α f u + fluxSplitNeg α f u = f u := by
  rw [fluxSplitPos_def, fluxSplitNeg_def]; ring

/-- Bridge to `NumericalAnalysis.lfFluxPos` and `NumericalAnalysis.lfFluxNeg`. -/
theorem fluxSplit_eq_lfFlux (α : ℝ) (f : ℝ → ℝ) (u : ℝ) :
    fluxSplitPos α f u = NumericalAnalysis.lfFluxPos α (f u) u ∧
      fluxSplitNeg α f u = NumericalAnalysis.lfFluxNeg α (f u) u := by
  unfold fluxSplitPos fluxSplitNeg; exact ⟨rfl, rfl⟩

/-- Upwind wave-speed monotonicity: if $|f'(u)| \le \alpha$ everywhere, $f^+$ is monotone. -/
theorem monotone_fluxSplitPos {α : ℝ} {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hα : ∀ u, |deriv f u| ≤ α) : Monotone (fluxSplitPos α f) := by
  have hd : ∀ u, HasDerivAt (fluxSplitPos α f) ((1 / 2) * (deriv f u + α)) u := fun u ↦
    ((hf u).hasDerivAt.add (((hasDerivAt_id u).const_mul α).congr_deriv (mul_one α))).const_mul _
  refine monotone_of_deriv_nonneg (fun u ↦ (hd u).differentiableAt) fun u ↦ ?_
  rw [(hd u).deriv]; linarith [neg_le_of_abs_le (hα u)]

/-- Downwind wave-speed antitonicity: if $|f'(u)| \le \alpha$ everywhere, $f^-$ is antitone. -/
theorem antitone_fluxSplitNeg {α : ℝ} {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hα : ∀ u, |deriv f u| ≤ α) : Antitone (fluxSplitNeg α f) := by
  have hd : ∀ u, HasDerivAt (fluxSplitNeg α f) ((1 / 2) * (deriv f u - α)) u := fun u ↦
    ((hf u).hasDerivAt.sub (((hasDerivAt_id u).const_mul α).congr_deriv (mul_one α))).const_mul _
  refine antitone_of_deriv_nonpos (fun u ↦ (hd u).differentiableAt) fun u ↦ ?_
  rw [(hd u).deriv]; linarith [le_of_abs_le (hα u)]

/-- Fifth-order positive-wind linear WENO5 interface flux ($k = 3, r = 5$) on `w : Fin 6 → ℝ`. -/
def weno5LinearFluxPos (w : Fin 6 → ℝ) : ℝ :=
  (1 / 60) * (2 * w 0 - 13 * w 1 + 47 * w 2 + 27 * w 3 - 3 * w 4)

/-- Fifth-order negative-wind linear WENO5 interface flux ($k = 3, r = 5$) on `w : Fin 6 → ℝ`. -/
def weno5LinearFluxNeg (w : Fin 6 → ℝ) : ℝ :=
  (1 / 60) * (-3 * w 1 + 27 * w 2 + 47 * w 3 - 13 * w 4 + 2 * w 5)

/-- Fifth-order flux-split linear WENO5 numerical flux combining `f⁺` and `f⁻` reconstructions. -/
def weno5LinearSplitFlux (α : ℝ) (f : ℝ → ℝ) (u : Fin 6 → ℝ) : ℝ :=
  weno5LinearFluxPos (fun s ↦ fluxSplitPos α f (u s)) +
    weno5LinearFluxNeg (fun s ↦ fluxSplitNeg α f (u s))

theorem weno5LinearFluxPos_def (w : Fin 6 → ℝ) :
    weno5LinearFluxPos w = (1 / 60) * (2 * w 0 - 13 * w 1 + 47 * w 2 + 27 * w 3 - 3 * w 4) := by
  unfold weno5LinearFluxPos; rfl

theorem weno5LinearFluxNeg_def (w : Fin 6 → ℝ) :
    weno5LinearFluxNeg w = (1 / 60) * (-3 * w 1 + 27 * w 2 + 47 * w 3 - 13 * w 4 + 2 * w 5) := by
  unfold weno5LinearFluxNeg; rfl

theorem weno5LinearSplitFlux_def (α : ℝ) (f : ℝ → ℝ) (u : Fin 6 → ℝ) :
    weno5LinearSplitFlux α f u = weno5LinearFluxPos (fun s ↦ fluxSplitPos α f (u s)) +
      weno5LinearFluxNeg (fun s ↦ fluxSplitNeg α f (u s)) := by
  unfold weno5LinearSplitFlux; rfl

/-- Mirror symmetry between `weno5LinearFluxNeg` and `weno5LinearFluxPos` under `Fin.rev`. -/
theorem weno5LinearFluxNeg_eq_pos_rev (w : Fin 6 → ℝ) :
    weno5LinearFluxNeg w = weno5LinearFluxPos (fun s ↦ w s.rev) := by
  rw [weno5LinearFluxNeg_def, weno5LinearFluxPos_def]
  rw [show (0 : Fin 6).rev = 5 by decide, show (1 : Fin 6).rev = 4 by decide,
    show (2 : Fin 6).rev = 3 by decide, show (3 : Fin 6).rev = 2 by decide,
    show (4 : Fin 6).rev = 1 by decide]; ring

/-- Ideal Jiang–Shu substencil convex combination with optimal weights $(1/10, 3/5, 3/10)$. -/
theorem weno5LinearFluxPos_eq_substencil_comb (w : Fin 6 → ℝ) :
    weno5LinearFluxPos w =
      (1 / 10) * ((1 / 3) * w 0 - (7 / 6) * w 1 + (11 / 6) * w 2) +
        (3 / 5) * (-(1 / 6) * w 1 + (5 / 6) * w 2 + (1 / 3) * w 3) +
        (3 / 10) * ((1 / 3) * w 2 + (5 / 6) * w 3 - (1 / 6) * w 4) := by
  rw [weno5LinearFluxPos_def]; ring

/-- Additivity of `weno5LinearFluxPos`. -/
theorem weno5LinearFluxPos_add (w₁ w₂ : Fin 6 → ℝ) :
    weno5LinearFluxPos (w₁ + w₂) = weno5LinearFluxPos w₁ + weno5LinearFluxPos w₂ := by
  simp only [weno5LinearFluxPos_def, Pi.add_apply]; ring

/-- Additivity of `weno5LinearFluxNeg`. -/
theorem weno5LinearFluxNeg_add (w₁ w₂ : Fin 6 → ℝ) :
    weno5LinearFluxNeg (w₁ + w₂) = weno5LinearFluxNeg w₁ + weno5LinearFluxNeg w₂ := by
  simp only [weno5LinearFluxNeg_def, Pi.add_apply]; ring

/-- Constant consistency of `weno5LinearFluxPos`. -/
@[simp] theorem weno5LinearFluxPos_const (c : ℝ) : weno5LinearFluxPos (fun _ ↦ c) = c := by
  rw [weno5LinearFluxPos_def]; ring

/-- Constant consistency of `weno5LinearFluxNeg`. -/
@[simp] theorem weno5LinearFluxNeg_const (c : ℝ) : weno5LinearFluxNeg (fun _ ↦ c) = c := by
  rw [weno5LinearFluxNeg_def]; ring

/-- Constant flux consistency of `weno5LinearSplitFlux`: $\hat{f}(c, \dots, c) = f(c)$. -/
@[simp] theorem weno5LinearSplitFlux_const (α : ℝ) (f : ℝ → ℝ) (c : ℝ) :
    weno5LinearSplitFlux α f (fun _ ↦ c) = f c := by
  rw [weno5LinearSplitFlux_def, weno5LinearFluxPos_const, weno5LinearFluxNeg_const,
    fluxSplitPos_add_fluxSplitNeg]

private lemma polynomial_eval_and_deriv_of_degreeLE_five {p : Polynomial ℝ}
    (hp : p ∈ Polynomial.degreeLE ℝ 5) (y : ℝ) :
    p.eval y = p.coeff 0 + p.coeff 1 * y + p.coeff 2 * y ^ 2 + p.coeff 3 * y ^ 3 +
        p.coeff 4 * y ^ 4 + p.coeff 5 * y ^ 5 ∧
      deriv (fun x ↦ p.eval x) y = p.coeff 1 + 2 * p.coeff 2 * y + 3 * p.coeff 3 * y ^ 2 +
        4 * p.coeff 4 * y ^ 3 + 5 * p.coeff 5 * y ^ 4 := by
  have hdeg : p.natDegree < 6 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hp))
  have heval : ∀ x : ℝ, p.eval x = p.coeff 0 + p.coeff 1 * x + p.coeff 2 * x ^ 2 +
      p.coeff 3 * x ^ 3 + p.coeff 4 * x ^ 4 + p.coeff 5 * x ^ 5 := fun x ↦ by
    rw [Polynomial.eval_eq_sum_range' hdeg x]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring
  refine ⟨heval y, ?_⟩; rw [funext heval]
  have hd : HasDerivAt
      (fun x : ℝ ↦ p.coeff 0 + p.coeff 1 * x + p.coeff 2 * x ^ 2 + p.coeff 3 * x ^ 3 +
        p.coeff 4 * x ^ 4 + p.coeff 5 * x ^ 5)
      (0 + p.coeff 1 * 1 + p.coeff 2 * ((2 : ℕ) * y ^ (2 - 1)) +
        p.coeff 3 * ((3 : ℕ) * y ^ (3 - 1)) + p.coeff 4 * ((4 : ℕ) * y ^ (4 - 1)) +
        p.coeff 5 * ((5 : ℕ) * y ^ (5 - 1))) y :=
    ((((((hasDerivAt_const y (p.coeff 0)).add
      ((hasDerivAt_id y).const_mul (p.coeff 1))).add
      ((hasDerivAt_pow 2 y).const_mul (p.coeff 2))).add
      ((hasDerivAt_pow 3 y).const_mul (p.coeff 3))).add
      ((hasDerivAt_pow 4 y).const_mul (p.coeff 4))).add
      ((hasDerivAt_pow 5 y).const_mul (p.coeff 5)))
  rw [hd.deriv]; push_cast; ring

/-- Exact fifth-order polynomial derivative reproduction for `weno5LinearFluxPos`: for every
$p \in \mathbb{R}[X]$ of degree $\le 5$ and $0 < h$, the Shu–Osher WENO5 operator reproduces
$-p'(x_0 + j h)$ exactly. -/
theorem shuOsherSpatialOp_weno5LinearFluxPos_polynomial {p : Polynomial ℝ}
    (hp : p ∈ Polynomial.degreeLE ℝ 5) {h : ℝ} (hh : 0 < h) (x₀ : ℝ) (j : ℤ) :
    shuOsherSpatialOp 3 h weno5LinearFluxPos (fun m ↦ p.eval (x₀ + (m : ℝ) * h)) j =
      -deriv (fun x ↦ p.eval x) (x₀ + (j : ℝ) * h) := by
  have hd := (polynomial_eval_and_deriv_of_degreeLE_five hp (x₀ + (j : ℝ) * h)).2
  have he := fun m : ℤ ↦ (polynomial_eval_and_deriv_of_degreeLE_five hp (x₀ + (m : ℝ) * h)).1
  rw [hd, shuOsherSpatialOp_def, weno5LinearFluxPos_def, weno5LinearFluxPos_def]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 6) : ℕ) = 3 from rfl,
    show ((4 : Fin 6) : ℕ) = 4 from rfl, smul_eq_mul, he]
  push_cast; field_simp [hh.ne']; ring

/-- Exact fifth-order polynomial derivative reproduction for `weno5LinearFluxNeg`: for every
$p \in \mathbb{R}[X]$ of degree $\le 5$ and $0 < h$, the Shu–Osher WENO5 operator reproduces
$-p'(x_0 + j h)$ exactly. -/
theorem shuOsherSpatialOp_weno5LinearFluxNeg_polynomial {p : Polynomial ℝ}
    (hp : p ∈ Polynomial.degreeLE ℝ 5) {h : ℝ} (hh : 0 < h) (x₀ : ℝ) (j : ℤ) :
    shuOsherSpatialOp 3 h weno5LinearFluxNeg (fun m ↦ p.eval (x₀ + (m : ℝ) * h)) j =
      -deriv (fun x ↦ p.eval x) (x₀ + (j : ℝ) * h) := by
  have hd := (polynomial_eval_and_deriv_of_degreeLE_five hp (x₀ + (j : ℝ) * h)).2
  have he := fun m : ℤ ↦ (polynomial_eval_and_deriv_of_degreeLE_five hp (x₀ + (m : ℝ) * h)).1
  rw [hd, shuOsherSpatialOp_def, weno5LinearFluxNeg_def, weno5LinearFluxNeg_def]
  simp only [Fin.val_one, Fin.val_two, show ((3 : Fin 6) : ℕ) = 3 from rfl,
    show ((4 : Fin 6) : ℕ) = 4 from rfl, show ((5 : Fin 6) : ℕ) = 5 from rfl, smul_eq_mul, he]
  push_cast; field_simp [hh.ne']; ring

/-- Exact fifth-order polynomial derivative reproduction for `weno5LinearSplitFlux`: whenever both
$u(x) = q(x)$ and $f(u(x)) = p(x)$ have degree $\le 5$, the split Shu–Osher WENO5 operator
reproduces $-\partial_x f(u(x))$ exactly for every $\alpha \in \mathbb{R}$. -/
theorem shuOsherSpatialOp_weno5LinearSplitFlux_polynomial {p q : Polynomial ℝ}
    (hp : p ∈ Polynomial.degreeLE ℝ 5) (hq : q ∈ Polynomial.degreeLE ℝ 5)
    (α : ℝ) (f : ℝ → ℝ) (hf : ∀ x, f (q.eval x) = p.eval x)
    {h : ℝ} (hh : 0 < h) (x₀ : ℝ) (j : ℤ) :
    shuOsherSpatialOp 3 h (weno5LinearSplitFlux α f) (fun m ↦ q.eval (x₀ + (m : ℝ) * h)) j =
      -deriv (fun x ↦ f (q.eval x)) (x₀ + (j : ℝ) * h) := by
  let pPos : Polynomial ℝ := Polynomial.C (1 / 2) * (p + Polynomial.C α * q)
  let pNeg : Polynomial ℝ := Polynomial.C (1 / 2) * (p - Polynomial.C α * q)
  have hC_mem : ∀ c : ℝ, ∀ r : Polynomial ℝ, r ∈ Polynomial.degreeLE ℝ 5 →
      Polynomial.C c * r ∈ Polynomial.degreeLE ℝ 5 := fun c r hr ↦ by
    rw [Polynomial.mem_degreeLE] at hr ⊢
    exact (Polynomial.degree_mul_le _ _).trans
      ((add_le_add Polynomial.degree_C_le hr).trans_eq (zero_add _))
  have hpPos_mem : pPos ∈ Polynomial.degreeLE ℝ 5 :=
    hC_mem (1 / 2) _ (Submodule.add_mem _ hp (hC_mem α q hq))
  have hpNeg_mem : pNeg ∈ Polynomial.degreeLE ℝ 5 :=
    hC_mem (1 / 2) _ (Submodule.sub_mem _ hp (hC_mem α q hq))
  have heval_pos : ∀ x, fluxSplitPos α f (q.eval x) = pPos.eval x := fun x ↦ by
    simp [pPos, fluxSplitPos_def, hf x]
  have heval_neg : ∀ x, fluxSplitNeg α f (q.eval x) = pNeg.eval x := fun x ↦ by
    simp [pNeg, fluxSplitNeg_def, hf x]
  have hsplit_op :
      shuOsherSpatialOp 3 h (weno5LinearSplitFlux α f) (fun m ↦ q.eval (x₀ + (m : ℝ) * h)) j =
        shuOsherSpatialOp 3 h weno5LinearFluxPos (fun m ↦ pPos.eval (x₀ + (m : ℝ) * h)) j +
          shuOsherSpatialOp 3 h weno5LinearFluxNeg (fun m ↦ pNeg.eval (x₀ + (m : ℝ) * h)) j := by
    simp only [shuOsherSpatialOp_def, weno5LinearSplitFlux_def, heval_pos, heval_neg, smul_eq_mul]
    ring
  rw [hsplit_op, shuOsherSpatialOp_weno5LinearFluxPos_polynomial hpPos_mem hh x₀ j,
    shuOsherSpatialOp_weno5LinearFluxNeg_polynomial hpNeg_mem hh x₀ j, funext hf]
  have hp_sum : (fun x ↦ p.eval x) = fun x ↦ pPos.eval x + pNeg.eval x :=
    funext fun x ↦ by simp only [pPos, pNeg, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_C]; ring
  have hdPos := pPos.hasDerivAt (x₀ + (j : ℝ) * h)
  have hdNeg := pNeg.hasDerivAt (x₀ + (j : ℝ) * h)
  have hdSum : HasDerivAt (fun x ↦ pPos.eval x + pNeg.eval x)
      (deriv (fun x ↦ pPos.eval x) (x₀ + (j : ℝ) * h) +
        deriv (fun x ↦ pNeg.eval x) (x₀ + (j : ℝ) * h)) (x₀ + (j : ℝ) * h) := by
    rw [hdPos.deriv, hdNeg.deriv]; exact hdPos.add hdNeg
  rw [hp_sum, hdSum.deriv]; ring

/-- Order-5 sharpness witness: on $g(x) = x^6$ at $x_0 = 0$, the Shu–Osher WENO5 operator equals
$12 h^5 \ne 0$ for every $h > 0$. -/
theorem shuOsherSpatialOp_weno5LinearFluxPos_monomial_six {h : ℝ} (hh : 0 < h) :
    shuOsherSpatialOp 3 h weno5LinearFluxPos (fun m ↦ ((m : ℝ) * h) ^ 6) 0 = 12 * h ^ 5 := by
  rw [shuOsherSpatialOp_def, weno5LinearFluxPos_def, weno5LinearFluxPos_def]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 6) : ℕ) = 3 from rfl,
    show ((4 : Fin 6) : ℕ) = 4 from rfl, smul_eq_mul]
  push_cast; field_simp [hh.ne']; ring

private def taylorPoly5 (g : ℝ → ℝ) (x₀ : ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range 6,
    Polynomial.C (iteratedDeriv k g x₀ / (k ! : ℝ)) * (Polynomial.X - Polynomial.C x₀) ^ k

private lemma taylorPoly5_mem_degreeLE (g : ℝ → ℝ) (x₀ : ℝ) :
    taylorPoly5 g x₀ ∈ Polynomial.degreeLE ℝ 5 := by
  rw [taylorPoly5]; refine Submodule.sum_mem (Polynomial.degreeLE ℝ 5) fun k hk ↦ ?_
  rw [Finset.mem_range] at hk; rw [Polynomial.mem_degreeLE]
  have hX : (Polynomial.X - Polynomial.C x₀ : Polynomial ℝ).degree ≤ 1 :=
    (Polynomial.degree_sub_le _ _).trans
      (max_le Polynomial.degree_X_le (Polynomial.degree_C_le.trans (by norm_num)))
  calc (Polynomial.C (iteratedDeriv k g x₀ / (k ! : ℝ)) *
        (Polynomial.X - Polynomial.C x₀) ^ k).degree
      ≤ 0 + k • (1 : WithBot ℕ) := (Polynomial.degree_mul_le _ _).trans (add_le_add
          Polynomial.degree_C_le ((Polynomial.degree_pow_le _ k).trans (nsmul_le_nsmul_right hX k)))
    _ = (k : WithBot ℕ) := by simp
    _ ≤ 5 := by exact_mod_cast Nat.le_of_lt_succ hk

private lemma taylorPoly5_eval (g : ℝ → ℝ) (x₀ x : ℝ) :
    (taylorPoly5 g x₀).eval x =
      ∑ k ∈ Finset.range 6, (iteratedDeriv k g x₀ / (k ! : ℝ)) * (x - x₀) ^ k := by
  simp only [taylorPoly5, Finset.sum_range_succ, Finset.sum_range_zero, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_zero]

private lemma deriv_taylorPoly5_eval_self (g : ℝ → ℝ) (x₀ : ℝ) :
    deriv (fun x ↦ (taylorPoly5 g x₀).eval x) x₀ = deriv g x₀ := by
  have heq : (fun x ↦ (taylorPoly5 g x₀).eval x) =
      fun x ↦ iteratedDeriv 0 g x₀ + iteratedDeriv 1 g x₀ * (x - x₀) +
        (iteratedDeriv 2 g x₀ / 2) * (x - x₀) ^ 2 + (iteratedDeriv 3 g x₀ / 6) * (x - x₀) ^ 3 +
        (iteratedDeriv 4 g x₀ / 24) * (x - x₀) ^ 4 +
        (iteratedDeriv 5 g x₀ / 120) * (x - x₀) ^ 5 := by
    ext x; rw [taylorPoly5_eval]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; push_cast; ring
  rw [heq]; have hd_sub : HasDerivAt (fun x : ℝ ↦ x - x₀) 1 x₀ := (hasDerivAt_id x₀).sub_const x₀
  have h2 : HasDerivAt (fun x : ℝ ↦ (x - x₀) ^ 2) ((2 : ℕ) * (x₀ - x₀) ^ (2 - 1) * 1) x₀ :=
    hd_sub.pow 2
  have h3 : HasDerivAt (fun x : ℝ ↦ (x - x₀) ^ 3) ((3 : ℕ) * (x₀ - x₀) ^ (3 - 1) * 1) x₀ :=
    hd_sub.pow 3
  have h4 : HasDerivAt (fun x : ℝ ↦ (x - x₀) ^ 4) ((4 : ℕ) * (x₀ - x₀) ^ (4 - 1) * 1) x₀ :=
    hd_sub.pow 4
  have h5 : HasDerivAt (fun x : ℝ ↦ (x - x₀) ^ 5) ((5 : ℕ) * (x₀ - x₀) ^ (5 - 1) * 1) x₀ :=
    hd_sub.pow 5
  have hd : HasDerivAt
      (fun x ↦ iteratedDeriv 0 g x₀ + iteratedDeriv 1 g x₀ * (x - x₀) +
        (iteratedDeriv 2 g x₀ / 2) * (x - x₀) ^ 2 + (iteratedDeriv 3 g x₀ / 6) * (x - x₀) ^ 3 +
        (iteratedDeriv 4 g x₀ / 24) * (x - x₀) ^ 4 +
        (iteratedDeriv 5 g x₀ / 120) * (x - x₀) ^ 5)
      (0 + iteratedDeriv 1 g x₀ * 1 +
        (iteratedDeriv 2 g x₀ / 2) * ((2 : ℕ) * (x₀ - x₀) ^ (2 - 1) * 1) +
        (iteratedDeriv 3 g x₀ / 6) * ((3 : ℕ) * (x₀ - x₀) ^ (3 - 1) * 1) +
        (iteratedDeriv 4 g x₀ / 24) * ((4 : ℕ) * (x₀ - x₀) ^ (4 - 1) * 1) +
        (iteratedDeriv 5 g x₀ / 120) * ((5 : ℕ) * (x₀ - x₀) ^ (5 - 1) * 1)) x₀ :=
    ((((((hasDerivAt_const x₀ (iteratedDeriv 0 g x₀)).add
      (hd_sub.const_mul (iteratedDeriv 1 g x₀))).add
      (h2.const_mul (iteratedDeriv 2 g x₀ / 2))).add
      (h3.const_mul (iteratedDeriv 3 g x₀ / 6))).add
      (h4.const_mul (iteratedDeriv 4 g x₀ / 24))).add
      (h5.const_mul (iteratedDeriv 5 g x₀ / 120)))
  rw [hd.deriv, sub_self]; simp [iteratedDeriv_one]

private lemma abs_sub_taylorPoly5_le {g : ℝ → ℝ} (hg : ContDiff ℝ 6 g) {x₀ x M : ℝ}
    (hM : ∀ y ∈ Set.uIcc x₀ x, |iteratedDeriv 6 g y| ≤ M) :
    |g x - (taylorPoly5 g x₀).eval x| ≤ M * (x - x₀) ^ 6 / 720 := by
  by_cases hx : x₀ = x
  · subst hx; rw [taylorPoly5_eval]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, sub_self, iteratedDeriv_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one, zero_add]
    have hzero : ∀ k : ℕ, (0 : ℝ) ^ (k + 1) = 0 := fun k ↦ zero_pow (Nat.succ_ne_zero k)
    simp only [hzero, mul_zero, add_zero, sub_self, abs_zero, zero_div, le_refl]
  · have htw : taylorWithinEval g 5 (Set.uIcc x₀ x) x₀ x = (taylorPoly5 g x₀).eval x := by
      rw [taylor_within_apply, taylorPoly5_eval]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx)
        (hg.contDiffAt.of_le (by exact_mod_cast hk.le)) Set.left_mem_uIcc, smul_eq_mul]; ring
    obtain ⟨ξ, hξ, hlag⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 5) hx hg.contDiffOn
    rw [htw] at hlag; rw [hlag, show (5 + 1)! = 720 by decide, Nat.cast_ofNat, abs_div, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (x - x₀) ^ 6),
      abs_of_pos (by norm_num : (0 : ℝ) < 720)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hM ξ (Set.uIoo_subset_uIcc_self hξ)) (by positivity))
      (by norm_num)

/-- Quantitative fifth-order truncation error bound for `weno5LinearFluxPos` on `C^6` functions:
if $|g^{(6)}| \le M$ on $[x_0 - 3h, x_0 + 3h]$ ($h > 0$), then
$|L_{\mathrm{WENO5}^+}(g)(x_0) - (-g'(x_0))| \le \frac{1}{16} M h^5$. -/
theorem abs_shuOsherSpatialOp_weno5LinearFluxPos_sub_neg_deriv_le {g : ℝ → ℝ}
    (hg : ContDiff ℝ 6 g) {x₀ h M : ℝ} (hh : 0 < h)
    (hM : ∀ y ∈ Set.Icc (x₀ - 3 * h) (x₀ + 3 * h), |iteratedDeriv 6 g y| ≤ M) :
    |shuOsherSpatialOp 3 h weno5LinearFluxPos (fun m ↦ g (x₀ + (m : ℝ) * h)) 0 -
        (-deriv g x₀)| ≤ (1 / 16) * M * h ^ 5 := by
  let p := taylorPoly5 g x₀; let R : ℝ → ℝ := fun y ↦ g y - p.eval y
  have hg_decomp : (fun m : ℤ ↦ g (x₀ + (m : ℝ) * h)) =
      (fun m : ℤ ↦ p.eval (x₀ + (m : ℝ) * h)) + (fun m : ℤ ↦ R (x₀ + (m : ℝ) * h)) := by
    ext m; simp [R]
  rw [hg_decomp, shuOsherSpatialOp_add 3 h weno5LinearFluxPos_add _ _ 0,
    shuOsherSpatialOp_weno5LinearFluxPos_polynomial (taylorPoly5_mem_degreeLE g x₀) hh x₀ 0,
    Int.cast_zero, zero_mul, add_zero, deriv_taylorPoly5_eval_self g x₀, add_sub_cancel_left]
  have hR_bound : ∀ δ : ℝ, |δ| ≤ 3 * h → |R (x₀ + δ)| ≤ M * δ ^ 6 / 720 := fun δ hδ ↦ by
    have hsub : Set.uIcc x₀ (x₀ + δ) ⊆ Set.Icc (x₀ - 3 * h) (x₀ + 3 * h) := fun y hy ↦ by
      rw [Set.mem_uIcc] at hy; rw [Set.mem_Icc]; have hd := abs_le.mp hδ
      rcases hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ <;> constructor <;> linarith
    simpa [R] using abs_sub_taylorPoly5_le hg fun y hy ↦ hM y (hsub hy)
  have hR0 : R x₀ = 0 := by simp [R, p, taylorPoly5_eval, Finset.sum_range_succ, iteratedDeriv_zero]
  have hR_m3 : |R (x₀ - 3 * h)| ≤ (729 / 720) * M * h ^ 6 := by
    have hb := hR_bound (-3 * h) (by rw [abs_mul, abs_neg, abs_of_pos hh]; norm_num)
    rw [show x₀ + -3 * h = x₀ - 3 * h by ring] at hb; linarith [hb]
  have hR_m2 : |R (x₀ - 2 * h)| ≤ (64 / 720) * M * h ^ 6 := by
    have hb := hR_bound (-2 * h) (by rw [abs_mul, abs_neg, abs_of_pos hh]; norm_num; linarith)
    rw [show x₀ + -2 * h = x₀ - 2 * h by ring] at hb; linarith [hb]
  have hR_m1 : |R (x₀ - h)| ≤ (1 / 720) * M * h ^ 6 := by
    have hb := hR_bound (-h) (by rw [abs_neg, abs_of_pos hh]; linarith)
    rw [show x₀ + -h = x₀ - h by ring] at hb; linarith [hb]
  have hR_p1 : |R (x₀ + h)| ≤ (1 / 720) * M * h ^ 6 := by
    linarith [hR_bound h (by rw [abs_of_pos hh]; linarith)]
  have hR_p2 : |R (x₀ + 2 * h)| ≤ (64 / 720) * M * h ^ 6 := by
    linarith [hR_bound (2 * h) (by rw [abs_mul, abs_of_pos hh]; norm_num; linarith)]
  have hop_eq : shuOsherSpatialOp 3 h weno5LinearFluxPos (fun m ↦ R (x₀ + (m : ℝ) * h)) 0 =
      (2 * R (x₀ - 3 * h) - 15 * R (x₀ - 2 * h) + 60 * R (x₀ - h) -
        30 * R (x₀ + h) + 3 * R (x₀ + 2 * h)) / (60 * h) := by
    rw [shuOsherSpatialOp_def, weno5LinearFluxPos_def, weno5LinearFluxPos_def]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 6) : ℕ) = 3 from rfl,
      show ((4 : Fin 6) : ℕ) = 4 from rfl, smul_eq_mul]; push_cast
    rw [show x₀ + (-3 : ℝ) * h = x₀ - 3 * h by ring,
      show x₀ + (-2 : ℝ) * h = x₀ - 2 * h by ring,
      show x₀ + (-1 : ℝ) * h = x₀ - h by ring,
      show x₀ + (0 : ℝ) * h = x₀ by ring,
      show x₀ + (1 : ℝ) * h = x₀ + h by ring, hR0]
    field_simp [hh.ne']; ring
  rw [hop_eq, abs_div, abs_of_pos (by positivity : 0 < 60 * h),
    div_le_iff₀ (by positivity : 0 < 60 * h)]
  have htri : |2 * R (x₀ - 3 * h) - 15 * R (x₀ - 2 * h) + 60 * R (x₀ - h) -
        30 * R (x₀ + h) + 3 * R (x₀ + 2 * h)| ≤
      2 * |R (x₀ - 3 * h)| + 15 * |R (x₀ - 2 * h)| + 60 * |R (x₀ - h)| +
        30 * |R (x₀ + h)| + 3 * |R (x₀ + 2 * h)| := by
    set a := R (x₀ - 3 * h); set b := R (x₀ - 2 * h); set c := R (x₀ - h)
    set d := R (x₀ + h); set e := R (x₀ + 2 * h)
    calc |2 * a - 15 * b + 60 * c - 30 * d + 3 * e|
        = |(2 * a) + (-15 * b) + (60 * c) + (-30 * d) + (3 * e)| := by ring_nf
      _ ≤ |2 * a + (-15 * b) + 60 * c + (-30 * d)| + |3 * e| := abs_add_le _ _
      _ ≤ |2 * a + (-15 * b) + 60 * c| + |-30 * d| + |3 * e| := by gcongr; exact abs_add_le _ _
      _ ≤ |2 * a + (-15 * b)| + |60 * c| + |-30 * d| + |3 * e| := by gcongr; exact abs_add_le _ _
      _ ≤ |2 * a| + |-15 * b| + |60 * c| + |-30 * d| + |3 * e| := by gcongr; exact abs_add_le _ _
      _ = 2 * |a| + 15 * |b| + 60 * |c| + 30 * |d| + 3 * |e| := by
          simp only [abs_mul, abs_neg]; norm_num
  linarith

/-- Quantitative fifth-order truncation error bound for `weno5LinearFluxNeg` on `C^6` functions. -/
theorem abs_shuOsherSpatialOp_weno5LinearFluxNeg_sub_neg_deriv_le {g : ℝ → ℝ}
    (hg : ContDiff ℝ 6 g) {x₀ h M : ℝ} (hh : 0 < h)
    (hM : ∀ y ∈ Set.Icc (x₀ - 3 * h) (x₀ + 3 * h), |iteratedDeriv 6 g y| ≤ M) :
    |shuOsherSpatialOp 3 h weno5LinearFluxNeg (fun m ↦ g (x₀ + (m : ℝ) * h)) 0 -
        (-deriv g x₀)| ≤ (1 / 16) * M * h ^ 5 := by
  let gNeg : ℝ → ℝ := fun y ↦ g (-y)
  have hgNeg : ContDiff ℝ 6 gNeg := hg.comp contDiff_neg
  have hdNeg : deriv gNeg (-x₀) = -deriv g x₀ := by
    have hd := ((hg.differentiable (by norm_num) (-(-x₀))).hasDerivAt).comp (-x₀)
      (hasDerivAt_neg (-x₀))
    rw [neg_neg] at hd
    simpa [Function.comp_def, gNeg, mul_neg_one] using hd.deriv
  have hiter6 : ∀ y, iteratedDeriv 6 gNeg y = (-1 : ℝ) ^ 6 * iteratedDeriv 6 g (-y) := by
    intro y
    have hc := iteratedDeriv_comp_neg (f := g) 6 y
    simpa [gNeg] using hc
  have hM_neg : ∀ y ∈ Set.Icc ((-x₀) - 3 * h) ((-x₀) + 3 * h),
      |iteratedDeriv 6 gNeg y| ≤ M := fun y hy ↦ by
    rw [hiter6, show (-1 : ℝ) ^ 6 = 1 by norm_num, one_mul]
    exact hM (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have h_eq : shuOsherSpatialOp 3 h weno5LinearFluxNeg (fun m ↦ g (x₀ + (m : ℝ) * h)) 0 =
      -shuOsherSpatialOp 3 h weno5LinearFluxPos (fun m ↦ gNeg ((-x₀) + (m : ℝ) * h)) 0 := by
    rw [shuOsherSpatialOp_def, shuOsherSpatialOp_def, weno5LinearFluxNeg_eq_pos_rev,
      weno5LinearFluxNeg_eq_pos_rev]
    have hs1 : (fun s : Fin 6 ↦ g (x₀ + (((0 : ℤ) - (3 : ℕ) + 1 + (s.rev : ℤ) : ℤ) : ℝ) * h)) =
        fun s : Fin 6 ↦ gNeg ((-x₀) + (((0 : ℤ) - (3 : ℕ) + (s : ℤ) : ℤ) : ℝ) * h) := by
      ext s; simp only [gNeg]; congr 1
      have hsr : ((s.rev : ℕ) : ℝ) = 5 - ((s : ℕ) : ℝ) := by fin_cases s <;> norm_num
      push_cast; rw [hsr]; ring
    have hs0 : (fun s : Fin 6 ↦ g (x₀ + (((0 : ℤ) - (3 : ℕ) + (s.rev : ℤ) : ℤ) : ℝ) * h)) =
        fun s : Fin 6 ↦ gNeg ((-x₀) + (((0 : ℤ) - (3 : ℕ) + 1 + (s : ℤ) : ℤ) : ℝ) * h) := by
      ext s; simp only [gNeg]; congr 1
      have hsr : ((s.rev : ℕ) : ℝ) = 5 - ((s : ℕ) : ℝ) := by fin_cases s <;> norm_num
      push_cast; rw [hsr]; ring
    rw [hs1, hs0, smul_eq_mul, smul_eq_mul]; ring
  rw [h_eq, show -shuOsherSpatialOp 3 h weno5LinearFluxPos
      (fun m ↦ gNeg (-x₀ + (m : ℝ) * h)) 0 - (-deriv g x₀) =
    -(shuOsherSpatialOp 3 h weno5LinearFluxPos
      (fun m ↦ gNeg (-x₀ + (m : ℝ) * h)) 0 - (-deriv gNeg (-x₀))) by
      rw [hdNeg]; ring, abs_neg]
  exact abs_shuOsherSpatialOp_weno5LinearFluxPos_sub_neg_deriv_le hgNeg hh hM_neg

/-- Uniform compact-interval fifth-order $O(h^5)$ truncation error theorem for `weno5LinearFluxPos`
on any $g \in C^6(\mathbb{R})$ over $[a, b]$ for $h \in (0, 1)$. -/
theorem exists_weno5LinearFluxPos_truncation_bound_Icc {g : ℝ → ℝ} (hg : ContDiff ℝ 6 g)
    (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x₀ ∈ Set.Icc a b, ∀ h ∈ Set.Ioo (0 : ℝ) 1,
      |shuOsherSpatialOp 3 h weno5LinearFluxPos (fun m ↦ g (x₀ + (m : ℝ) * h)) 0 -
          (-deriv g x₀)| ≤ C * h ^ 5 := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (a - 3) (b + 3)) (hg.continuous_iteratedDeriv 6 le_rfl).continuousOn
  refine ⟨(1 / 16) * max B 0, by positivity, fun x₀ hx₀ h hh ↦ ?_⟩
  exact abs_shuOsherSpatialOp_weno5LinearFluxPos_sub_neg_deriv_le hg hh.1
    fun y hy ↦ (Real.norm_eq_abs _ ▸ hB y ⟨by linarith [hx₀.1, hy.1, hh.2],
      by linarith [hx₀.2, hy.2, hh.2]⟩).trans (le_max_left B 0)


end ShuOsherAndWeno5

end Papers.arxiv_2501_17590
