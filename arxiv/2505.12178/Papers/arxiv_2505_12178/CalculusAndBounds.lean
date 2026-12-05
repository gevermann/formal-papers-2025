module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Khaitan, Ishan Mata, Bhargav
   Narayanan, "Elementary symmetric polynomials under the fixed point measure",
   arXiv:2505.12178, https://arxiv.org/abs/2505.12178. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_12178.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Order.Filter.Extr

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Calculus, Partial Derivatives, and Compact-Domain Bounds for `diffFn`

Differential calculus and reduction-to-compactness results for
*Elementary symmetric polynomials under the fixed point measure* (`arXiv:2505.12178`):
coordinate-deletion operators `removeCoord` and `removeTwoCoords`, Fréchet derivatives and partial
derivative formulas for `fixedPointExpectation` ($L_n$), `sqrtPairExpectation` ($R_n$), and
`diffFn` ($f_n$), vanishing of $\nabla f_n(\mathbf{1})$, absence of critical points in
$(1, \infty)^n$ and $(0, 1)^n$, reduction to `compactDomain` ($\mathfrak{C}_n$), boundary
exclusion, and existence of an interior critical minimizer on $\mathfrak{C}_n$.

## Main declarations

- `Papers.arxiv_2505_12178.removeCoord`, `Papers.arxiv_2505_12178.removeTwoCoords`:
  one- and two-coordinate deletion operators on `Fin n → ℝ`.
- `Papers.arxiv_2505_12178.fixedPointExpectation_succ_update`,
  `Papers.arxiv_2505_12178.hasFDerivAt_fixedPointExpectation`,
  `Papers.arxiv_2505_12178.fderiv_fixedPointExpectation_apply_stdBasis`: affine-linear
  coordinate dependence and partial derivatives of $L_n$.
- `Papers.arxiv_2505_12178.hasFDerivAt_sqrtPairExpectation`,
  `Papers.arxiv_2505_12178.fderiv_sqrtPairExpectation_apply_stdBasis`,
  `Papers.arxiv_2505_12178.hasFDerivAt_diffFn`,
  `Papers.arxiv_2505_12178.fderiv_diffFn_apply_stdBasis`,
  `Papers.arxiv_2505_12178.fderiv_diffFn_ones`: differentiability and partial derivatives of $R_n$
  and $f_n$, and criticality at $\mathbf{1}$.
- `Papers.arxiv_2505_12178.pos_partial_diffFn_of_one_lt`,
  `Papers.arxiv_2505_12178.fderiv_diffFn_ne_zero_of_one_lt`: positivity of partials and absence
  of critical points on $(1, \infty)^n$.
- `Papers.arxiv_2505_12178.sum_partial_diffFn_lt_zero_of_mem_Ioo`,
  `Papers.arxiv_2505_12178.fderiv_diffFn_ne_zero_of_mem_Ioo`: negativity of the directional
  derivative along $\mathbf{1}$ and absence of critical points on $(0, 1)^n$.
- `Papers.arxiv_2505_12178.five_sixth_le_diffFn_of_six_mul_le`,
  `Papers.arxiv_2505_12178.diffFn_nonneg_iff_on_compactDomain`: reduction to $\mathfrak{C}_n$.
- `Papers.arxiv_2505_12178.diffFn_zero_gt_zero`,
  `Papers.arxiv_2505_12178.exists_ray_lt_diffFn_zero`,
  `Papers.arxiv_2505_12178.exists_basis_step_lt_of_coord_zero`,
  `Papers.arxiv_2505_12178.not_isMinOn_compactDomain_of_mem_frontier`,
  `Papers.arxiv_2505_12178.exists_interior_critical_isMinOn`: boundary exclusion and interior
  critical minimizer existence.

## Source correspondence

- `fixed_point_measures.tex`:
  - `\label{lem:compact}`: `five_sixth_le_diffFn_of_six_mul_le`,
    `diffFn_nonneg_iff_on_compactDomain`.
  - Section 2 boundary exclusion: `diffFn_zero_gt_zero`, `exists_ray_lt_diffFn_zero`,
    `exists_basis_step_lt_of_coord_zero`, `not_isMinOn_compactDomain_of_mem_frontier`,
    `exists_interior_critical_isMinOn`.
  - `\label{eq:partial_f}` and criticality at $\mathbf{1}$:
    `fderiv_fixedPointExpectation_apply_stdBasis`, `fderiv_sqrtPairExpectation_apply_stdBasis`,
    `fderiv_diffFn_apply_stdBasis`, `fderiv_diffFn_ones`.
  - `\label{all>1}`: `pos_partial_diffFn_of_one_lt`, `fderiv_diffFn_ne_zero_of_one_lt`.
  - `\label{all<1}`: `sum_partial_diffFn_lt_zero_of_mem_Ioo`, `fderiv_diffFn_ne_zero_of_mem_Ioo`.

## Formalization Notes

None in the content formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2505_12178

open Finset Equiv
open scoped Topology

noncomputable section

/-! ### Coordinate deletion operators -/

/-- Delete coordinate `i` from a vector `x : Fin (n + 1) → ℝ`. -/
def removeCoord {n : ℕ} (i : Fin (n + 1)) (x : Fin (n + 1) → ℝ) : Fin n → ℝ :=
  fun j ↦ x (i.succAbove j)

/-- Definitional unfolding of `removeCoord`. -/
theorem removeCoord_def {n : ℕ} (i : Fin (n + 1)) (x : Fin (n + 1) → ℝ) :
    removeCoord i x = fun j ↦ x (i.succAbove j) := rfl

/-- Evaluation of `removeCoord`. -/
@[simp, grind =]
theorem removeCoord_apply {n : ℕ} (i : Fin (n + 1)) (x : Fin (n + 1) → ℝ) (j : Fin n) :
    removeCoord i x j = x (i.succAbove j) := rfl

/-- `removeCoord` sends a constant vector to the corresponding constant vector. -/
@[simp]
theorem removeCoord_const (n : ℕ) (i : Fin (n + 1)) (a : ℝ) :
    removeCoord i (fun _ ↦ a) = fun _ ↦ a := rfl

/-- `removeCoord` preserves coordinatewise nonnegativity. -/
theorem removeCoord_nonneg {n : ℕ} (i : Fin (n + 1)) {x : Fin (n + 1) → ℝ} (hx : ∀ k, 0 ≤ x k) :
    ∀ j, 0 ≤ removeCoord i x j :=
  fun j ↦ hx (i.succAbove j)

/-- `removeCoord` preserves coordinatewise strict positivity. -/
theorem removeCoord_pos {n : ℕ} (i : Fin (n + 1)) {x : Fin (n + 1) → ℝ} (hx : ∀ k, 0 < x k) :
    ∀ j, 0 < removeCoord i x j :=
  fun j ↦ hx (i.succAbove j)

/-- `removeCoord` preserves coordinatewise lower bounds by $1$. -/
theorem removeCoord_one_le {n : ℕ} (i : Fin (n + 1)) {x : Fin (n + 1) → ℝ} (hx : ∀ k, 1 ≤ x k) :
    ∀ j, 1 ≤ removeCoord i x j :=
  fun j ↦ hx (i.succAbove j)

/-- `removeCoord` preserves membership in $[0, 1)$. -/
theorem removeCoord_mem_Ico {n : ℕ} (i : Fin (n + 1)) {x : Fin (n + 1) → ℝ}
    (hx0 : ∀ k, 0 ≤ x k) (hx1 : ∀ k, x k < 1) :
    ∀ j, 0 ≤ removeCoord i x j ∧ removeCoord i x j < 1 :=
  fun j ↦ ⟨hx0 (i.succAbove j), hx1 (i.succAbove j)⟩

/-- Updating coordinate `i` does not change `removeCoord i x`. -/
@[simp]
theorem removeCoord_update_self {n : ℕ} (i : Fin (n + 1)) (x : Fin (n + 1) → ℝ) (t : ℝ) :
    removeCoord i (Function.update x i t) = removeCoord i x := by
  ext j; simp [Fin.succAbove_ne]

/-- Delete two distinct coordinates `i ≠ j` from `x : Fin (n + 2) → ℝ` while preserving order. -/
def removeTwoCoords {n : ℕ} {i j : Fin (n + 2)} (hij : i ≠ j) (x : Fin (n + 2) → ℝ) :
    Fin n → ℝ :=
  removeCoord ((finSuccAboveEquiv i).symm ⟨j, hij.symm⟩) (removeCoord i x)

/-- Definitional unfolding of `removeTwoCoords`. -/
theorem removeTwoCoords_def {n : ℕ} {i j : Fin (n + 2)} (hij : i ≠ j) (x : Fin (n + 2) → ℝ) :
    removeTwoCoords hij x =
      removeCoord ((finSuccAboveEquiv i).symm ⟨j, hij.symm⟩) (removeCoord i x) := rfl

/-- Evaluation of `removeTwoCoords`. -/
theorem removeTwoCoords_apply {n : ℕ} {i j : Fin (n + 2)} (hij : i ≠ j)
    (x : Fin (n + 2) → ℝ) (k : Fin n) :
    removeTwoCoords hij x k =
      x (i.succAbove (((finSuccAboveEquiv i).symm ⟨j, hij.symm⟩).succAbove k)) := rfl

/-- `removeTwoCoords` is symmetric in the two deleted coordinates. -/
theorem removeTwoCoords_comm {n : ℕ} {i j : Fin (n + 2)} (hij : i ≠ j) (x : Fin (n + 2) → ℝ) :
    removeTwoCoords hij.symm x = removeTwoCoords hij x := by
  ext k
  rw [removeTwoCoords_apply, removeTwoCoords_apply]
  set j' : Fin (n + 1) := (finSuccAboveEquiv i).symm ⟨j, hij.symm⟩
  have hj' : i.succAbove j' = j :=
    congrArg Subtype.val ((finSuccAboveEquiv i).apply_symm_apply ⟨j, hij.symm⟩)
  have hs : j.succAbove (j'.predAbove i) = i := by
    rw [← hj']; exact Fin.succAbove_succAbove_predAbove i j'
  have hi' : (finSuccAboveEquiv j).symm ⟨i, hij⟩ = j'.predAbove i := by
    rw [Equiv.symm_apply_eq]
    exact Subtype.ext (by rw [finSuccAboveEquiv_apply]; exact hs.symm)
  rw [hi']
  exact congrArg x (by simpa [hj'] using Fin.succAbove_succAbove_succAbove_predAbove i j' k)

/-- `removeTwoCoords` sends a constant vector to the corresponding constant vector. -/
@[simp]
theorem removeTwoCoords_const {n : ℕ} {i j : Fin (n + 2)} (hij : i ≠ j) (a : ℝ) :
    removeTwoCoords hij (fun _ ↦ a) = fun _ ↦ a := rfl

/-- `removeTwoCoords` preserves coordinatewise nonnegativity. -/
theorem removeTwoCoords_nonneg {n : ℕ} {i j : Fin (n + 2)} (hij : i ≠ j) {x : Fin (n + 2) → ℝ}
    (hx : ∀ k, 0 ≤ x k) : ∀ k, 0 ≤ removeTwoCoords hij x k :=
  fun _ ↦ hx _

/-- `removeTwoCoords` preserves coordinatewise lower bounds by $1$. -/
theorem removeTwoCoords_one_le {n : ℕ} {i j : Fin (n + 2)} (hij : i ≠ j) {x : Fin (n + 2) → ℝ}
    (hx : ∀ k, 1 ≤ x k) : ∀ k, 1 ≤ removeTwoCoords hij x k :=
  fun _ ↦ hx _

/-! ### Gradient continuous linear maps and coordinate linearity of $L_n$ -/

/-- The continuous linear functional $\mathbf{v} \mapsto \sum_i g_i v_i$ on `Fin n → ℝ`. -/
def gradCLM {n : ℕ} (g : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin n, g i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i

/-- Definitional unfolding of `gradCLM`. -/
theorem gradCLM_def {n : ℕ} (g : Fin n → ℝ) :
    gradCLM g =
      ∑ i : Fin n, g i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i := rfl

/-- Evaluation of `gradCLM`. -/
@[simp, grind =]
theorem gradCLM_apply {n : ℕ} (g v : Fin n → ℝ) :
    gradCLM g v = ∑ i : Fin n, g i * v i := by simp [gradCLM_def]

/-- Evaluation of `gradCLM` on a standard basis vector `Pi.single i 1`. -/
theorem gradCLM_apply_single {n : ℕ} (g : Fin n → ℝ) (i : Fin n) :
    gradCLM g (Pi.single i 1) = g i := by simp [gradCLM_apply, Pi.single_apply]

/-- Every continuous linear functional on `Fin n → ℝ` is represented by `gradCLM`. -/
theorem continuousLinearMap_eq_gradCLM {n : ℕ} (L : (Fin n → ℝ) →L[ℝ] ℝ) :
    L = gradCLM fun i ↦ L (Pi.single i 1) := by
  ext v
  have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : ℝ) := by ext j; simp [Pi.single_apply]
  conv_lhs => rw [hv]
  simp [map_sum, map_smul, mul_comm]

/-- Coordinatewise affine-linear dependence of `fixedPointExpectation (n + 1)` on `x i`. -/
theorem fixedPointExpectation_succ_update (n : ℕ) (x : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) (t : ℝ) :
    fixedPointExpectation (n + 1) (Function.update x i t) =
      fixedPointExpectation (n + 1) (Function.update x i 0) +
        (t / ((n + 1 : ℕ) : ℝ)) * fixedPointExpectation n (removeCoord i x) := by
  rw [fixedPointExpectation_def, fixedPointExpectation_def, fixedPointExpectation_def]
  have hsplit (u : ℝ) :
      ∑ π : Equiv.Perm (Fin (n + 1)), ∏ j ∈ π.fixedPointFinset, Function.update x i u j =
        (∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (n + 1)) ↦ π i = i),
            ∏ j ∈ π.fixedPointFinset, Function.update x i u j) +
          ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (n + 1)) ↦ ¬(π i = i)),
            ∏ j ∈ π.fixedPointFinset, Function.update x i u j :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun π : Equiv.Perm (Fin (n + 1)) ↦ π i = i)
      (fun π ↦ ∏ j ∈ π.fixedPointFinset, Function.update x i u j)).symm
  rw [hsplit t, hsplit 0]
  have hne :
      ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (n + 1)) ↦ ¬(π i = i)),
          ∏ j ∈ π.fixedPointFinset, Function.update x i t j =
        ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (n + 1)) ↦ ¬(π i = i)),
          ∏ j ∈ π.fixedPointFinset, Function.update x i 0 j :=
    Finset.sum_congr rfl fun π hπ ↦ Finset.prod_congr rfl fun j hj ↦ by
      have hji : j ≠ i := fun h ↦
        (Finset.mem_filter.mp hπ).2 (h ▸ Equiv.Perm.mem_fixedPointFinset_iff.mp hj)
      simp [Function.update_of_ne hji]
  have hzero :
      ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (n + 1)) ↦ π i = i),
          ∏ j ∈ π.fixedPointFinset, Function.update x i 0 j = 0 :=
    Finset.sum_eq_zero fun π hπ ↦ Finset.prod_eq_zero
      (Equiv.Perm.mem_fixedPointFinset_iff.mpr (Finset.mem_filter.mp hπ).2)
      (Function.update_self i 0 x)
  have heq :
      ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (n + 1)) ↦ π i = i),
          ∏ j ∈ π.fixedPointFinset, Function.update x i t j =
        t * ∑ σ : Equiv.Perm (Fin n), ∏ j ∈ σ.fixedPointFinset, removeCoord i x j := by
    have hprod :
        ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (n + 1)) ↦ π i = i),
            ∏ j ∈ π.fixedPointFinset, Function.update x i t j =
          t * ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (n + 1)) ↦ π i = i),
              ∏ j ∈ π.fixedPointFinset.erase i, x j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun π hπ ↦ ?_
      have hi := Equiv.Perm.mem_fixedPointFinset_iff.mpr (Finset.mem_filter.mp hπ).2
      rw [← Finset.mul_prod_erase π.fixedPointFinset (Function.update x i t) hi,
        Function.update_self]
      exact congrArg (t * ·) (Finset.prod_congr rfl fun j hj ↦
        Function.update_of_ne (Finset.ne_of_mem_erase hj) t x)
    rw [hprod]; congr 1
    let e1 : Perm (Fin n) ≃ Perm {a : Fin (n + 1) // a ≠ i} :=
      Equiv.permCongr (finSuccAboveEquiv i)
    let e2 := Equiv.Perm.subtypeEquivSubtypePerm (fun a : Fin (n + 1) ↦ a ≠ i)
    let e3 : {π : Perm (Fin (n + 1)) // ∀ a : Fin (n + 1), ¬(a ≠ i) → π a = a} ≃
        {π : Perm (Fin (n + 1)) // π i = i} :=
      Equiv.subtypeEquivRight fun π ↦
        ⟨fun h ↦ h i (not_not.mpr rfl), fun h a ha ↦ by rw [not_not.mp ha]; exact h⟩
    let e : Perm (Fin n) ≃ {π : Perm (Fin (n + 1)) // π i = i} := (e1.trans e2).trans e3
    symm
    refine Finset.sum_bij (fun σ _ ↦ (e σ : Perm (Fin (n + 1))))
      (fun σ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e σ).2⟩)
      (fun _ _ _ _ h ↦ e.injective (Subtype.ext h))
      (fun π hπ ↦ ⟨e.symm ⟨π, (Finset.mem_filter.mp hπ).2⟩, Finset.mem_univ _,
        congrArg Subtype.val (e.apply_symm_apply ⟨π, (Finset.mem_filter.mp hπ).2⟩)⟩)
      fun σ _ ↦ ?_
    have he_apply : ∀ j : Fin n,
        (e σ : Perm (Fin (n + 1))) (i.succAbove j) = i.succAbove (σ j) := fun j ↦ by
      have hj : i.succAbove j ≠ i := Fin.succAbove_ne i j
      change (Equiv.Perm.ofSubtype (e1 σ) : Perm (Fin (n + 1))) (i.succAbove j) = i.succAbove (σ j)
      rw [Equiv.Perm.ofSubtype_apply_of_mem (e1 σ) hj]
      have h1 : (e1 σ) (finSuccAboveEquiv i j) = finSuccAboveEquiv i (σ j) := by
        simp [e1, Equiv.permCongr_apply]
      exact congrArg Subtype.val h1
    refine Finset.prod_bij (fun j _ ↦ i.succAbove j)
      (fun j hj ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne i j,
        Equiv.Perm.mem_fixedPointFinset_iff.mpr
          (by rw [he_apply, Equiv.Perm.mem_fixedPointFinset_iff.mp hj])⟩)
      (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)
      (fun k hk ↦ by
        rw [Finset.mem_erase, Equiv.Perm.mem_fixedPointFinset_iff] at hk
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk.1
        refine ⟨j, Equiv.Perm.mem_fixedPointFinset_iff.mpr ?_, rfl⟩
        exact Fin.succAbove_right_injective (p := i) ((he_apply j).symm.trans hk.2))
      fun _ _ ↦ rfl
  rw [hne, hzero, heq, Nat.factorial_succ]
  push_cast
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hnf : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp; ring

/-- Variation of `fixedPointExpectation (n + 1)` along a single coordinate direction
`Pi.single i 1`. -/
theorem fixedPointExpectation_add_smul_single (n : ℕ) (x : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) (t : ℝ) :
    fixedPointExpectation (n + 1) (x + t • Pi.single i 1) - fixedPointExpectation (n + 1) x =
      (t / ((n + 1 : ℕ) : ℝ)) * fixedPointExpectation n (removeCoord i x) := by
  have h1 : x + t • Pi.single i 1 = Function.update x i (x i + t) := by
    ext j; rcases eq_or_ne j i with rfl | hji <;> simp [Function.update, *]
  have h2 : x = Function.update x i (x i) := (Function.update_eq_self i x).symm
  have ha := fixedPointExpectation_succ_update n x i (x i + t)
  have hb := fixedPointExpectation_succ_update n x i (x i)
  rw [← h2] at hb
  rw [h1, ha, hb]; ring

/-- Explicit Fréchet derivative of `fixedPointExpectation n` at `x`. -/
def fixedPointFDeriv : (n : ℕ) → (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] ℝ)
  | 0, _ => 0
  | m + 1, x =>
      gradCLM fun i ↦ (1 / ((m + 1 : ℕ) : ℝ)) * fixedPointExpectation m (removeCoord i x)

/-- `fixedPointFDeriv 0 x` is zero. -/
@[simp]
theorem fixedPointFDeriv_zero (x : Fin 0 → ℝ) : fixedPointFDeriv 0 x = 0 := rfl

/-- Definitional expansion of `fixedPointFDeriv (n + 1) x`. -/
theorem fixedPointFDeriv_succ (n : ℕ) (x : Fin (n + 1) → ℝ) :
    fixedPointFDeriv (n + 1) x =
      gradCLM fun i ↦ (1 / ((n + 1 : ℕ) : ℝ)) * fixedPointExpectation n (removeCoord i x) := rfl

/-- `fixedPointExpectation n` is differentiable everywhere on `Fin n → ℝ`. -/
theorem differentiableAt_fixedPointExpectation (n : ℕ) (x : Fin n → ℝ) :
    DifferentiableAt ℝ (fixedPointExpectation n) x := by
  have hprod :
      ∀ π : Equiv.Perm (Fin n),
        HasFDerivAt (fun y : Fin n → ℝ ↦ ∏ j ∈ π.fixedPointFinset, y j)
          (∑ j ∈ π.fixedPointFinset, (∏ k ∈ π.fixedPointFinset.erase j, x k) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) x :=
    fun π ↦ hasFDerivAt_finsetProd
  have hsum :
      HasFDerivAt (fixedPointExpectation n)
        ((n.factorial : ℝ)⁻¹ • ∑ π : Equiv.Perm (Fin n), ∑ j ∈ π.fixedPointFinset,
          (∏ k ∈ π.fixedPointFinset.erase j, x k) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) x := by
    convert (HasFDerivAt.sum fun π _ ↦ hprod π).const_mul (n.factorial : ℝ)⁻¹ using 1
    ext y; simp [fixedPointExpectation_def, div_eq_inv_mul]
  exact hsum.differentiableAt

/-- Partial derivative formula for `fixedPointExpectation (n + 1)`. -/
theorem fderiv_fixedPointExpectation_apply_stdBasis (n : ℕ) (x : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) :
    fderiv ℝ (fixedPointExpectation (n + 1)) x (Pi.single i 1) =
      (1 / ((n + 1 : ℕ) : ℝ)) * fixedPointExpectation n (removeCoord i x) := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • Pi.single i 1) (Pi.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add x
  have hcomp :
      HasDerivAt (fun t : ℝ ↦ fixedPointExpectation (n + 1) (x + t • Pi.single i 1))
        (fderiv ℝ (fixedPointExpectation (n + 1)) x (Pi.single i 1)) 0 :=
    (differentiableAt_fixedPointExpectation (n + 1) x).hasFDerivAt.comp_hasDerivAt_of_eq 0
      hline (by simp)
  have haff :
      HasDerivAt (fun t : ℝ ↦ fixedPointExpectation (n + 1) x +
          (t / ((n + 1 : ℕ) : ℝ)) * fixedPointExpectation n (removeCoord i x))
        ((1 / ((n + 1 : ℕ) : ℝ)) * fixedPointExpectation n (removeCoord i x)) 0 := by
    simpa [div_eq_mul_inv] using
      (((hasDerivAt_id (0 : ℝ)).div_const ((n + 1 : ℕ) : ℝ)).mul_const
        (fixedPointExpectation n (removeCoord i x))).const_add (fixedPointExpectation (n + 1) x)
  have heqfun :
      (fun t : ℝ ↦ fixedPointExpectation (n + 1) (x + t • Pi.single i 1)) =
        (fun t : ℝ ↦ fixedPointExpectation (n + 1) x +
          (t / ((n + 1 : ℕ) : ℝ)) * fixedPointExpectation n (removeCoord i x)) := by
    ext t; linarith [fixedPointExpectation_add_smul_single n x i t]
  rw [heqfun] at hcomp
  exact hcomp.unique haff

/-- `fixedPointExpectation n` has Fréchet derivative `fixedPointFDeriv n x` at `x`. -/
theorem hasFDerivAt_fixedPointExpectation (n : ℕ) (x : Fin n → ℝ) :
    HasFDerivAt (fixedPointExpectation n) (fixedPointFDeriv n x) x := by
  cases n with
  | zero =>
    have heq : fixedPointExpectation 0 = fun _ ↦ 1 := by
      ext y; rw [fixedPointExpectation_def]; simp [Subsingleton.elim y (fun _ ↦ 1)]
    rw [heq, fixedPointFDeriv_zero]; exact hasFDerivAt_const 1 x
  | succ m =>
    have hf : fderiv ℝ (fixedPointExpectation (m + 1)) x = fixedPointFDeriv (m + 1) x := by
      rw [continuousLinearMap_eq_gradCLM (fderiv ℝ (fixedPointExpectation (m + 1)) x),
        fixedPointFDeriv_succ]
      exact congrArg gradCLM (funext fun i ↦ fderiv_fixedPointExpectation_apply_stdBasis m x i)
    rw [← hf]; exact (differentiableAt_fixedPointExpectation (m + 1) x).hasFDerivAt

/-! ### Fréchet derivatives of `sqrtPairExpectation` and `diffFn` -/

/-- Explicit Fréchet derivative of `sqrtPairExpectation n` on the positive orthant. -/
def sqrtPairFDeriv (n : ℕ) (x : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  gradCLM fun i ↦
    (1 / ((n * (n - 1) : ℕ) : ℝ)) * ∑ j ∈ Finset.univ.erase i, Real.sqrt (x j / x i)

/-- Definitional unfolding of `sqrtPairFDeriv`. -/
theorem sqrtPairFDeriv_def (n : ℕ) (x : Fin n → ℝ) :
    sqrtPairFDeriv n x =
      gradCLM fun i ↦
        (1 / ((n * (n - 1) : ℕ) : ℝ)) * ∑ j ∈ Finset.univ.erase i, Real.sqrt (x j / x i) := rfl

private lemma sqrtPairExpectation_eq_sum_erase_all {n : ℕ} (y : Fin n → ℝ) :
    sqrtPairExpectation n y =
      ((n * (n - 1) : ℕ) : ℝ)⁻¹ *
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, Real.sqrt (y i) * Real.sqrt (y j) := by
  rw [sqrtPairExpectation_def, normElemSymm_def, ← two_mul_elemSymm_two]
  have h2 : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
  rw [← h2]; push_cast; ring

/-- On the positive orthant $(0, \infty)^n$, `sqrtPairExpectation n` has Fréchet derivative
`sqrtPairFDeriv n x`. -/
theorem hasFDerivAt_sqrtPairExpectation {n : ℕ} {x : Fin n → ℝ} (hx : ∀ k, 0 < x k) :
    HasFDerivAt (sqrtPairExpectation n) (sqrtPairFDeriv n x) x := by
  let p : Fin n → (Fin n → ℝ) →L[ℝ] ℝ :=
    fun k ↦ (1 / (2 * Real.sqrt (x k))) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k
  have hsqrt : ∀ k : Fin n, HasFDerivAt (fun y : Fin n → ℝ ↦ Real.sqrt (y k)) (p k) x :=
    fun k ↦ (Real.hasDerivAt_sqrt (hx k).ne').comp_hasFDerivAt x (hasFDerivAt_apply k x)
  have hpair :
      ∀ i j : Fin n,
        HasFDerivAt (fun y : Fin n → ℝ ↦ Real.sqrt (y i) * Real.sqrt (y j))
          (Real.sqrt (x i) • p j + Real.sqrt (x j) • p i) x :=
    fun i j ↦ (hsqrt i).mul (hsqrt j)
  let c : ℝ := ((n * (n - 1) : ℕ) : ℝ)⁻¹
  let L : (Fin n → ℝ) →L[ℝ] ℝ :=
    c • ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (Real.sqrt (x i) • p j + Real.sqrt (x j) • p i)
  have hL : HasFDerivAt (sqrtPairExpectation n) L x := by
    rw [funext sqrtPairExpectation_eq_sum_erase_all]
    convert (HasFDerivAt.sum fun i _ ↦ HasFDerivAt.sum fun j _ ↦ hpair i j).const_mul c using 1
    ext y; simp only [Finset.sum_apply]; rfl
  have hLeq : L = sqrtPairFDeriv n x := by
    rw [continuousLinearMap_eq_gradCLM L, sqrtPairFDeriv_def]
    congr 1; ext k
    have hp_single : ∀ m : Fin n, p m (Pi.single k 1) =
        if m = k then 1 / (2 * Real.sqrt (x k)) else 0 := fun m ↦ by
      rcases eq_or_ne m k with rfl | hmk <;> simp [p, *]
    have hsum1 :
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, Real.sqrt (x i) * p j (Pi.single k 1) =
          ∑ j ∈ Finset.univ.erase k, Real.sqrt (x j) / (2 * Real.sqrt (x k)) := by
      have hinner : ∀ i : Fin n,
          ∑ j ∈ Finset.univ.erase i, Real.sqrt (x i) * p j (Pi.single k 1) =
            if i = k then 0 else Real.sqrt (x i) / (2 * Real.sqrt (x k)) := fun i ↦ by
        rcases eq_or_ne i k with rfl | hik
        · simp only [↓reduceIte]
          exact Finset.sum_eq_zero fun j hj ↦ by simp [hp_single, Finset.ne_of_mem_erase hj]
        · simp only [hik, ↓reduceIte]
          rw [Finset.sum_eq_single k]
          · simp [hp_single, div_eq_mul_inv]
          · exact fun j _ hjk ↦ by simp [hp_single, hjk]
          · exact fun hk_abs ↦
              False.elim (hk_abs (Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩))
      have herase : Finset.univ.erase k = Finset.univ.filter (fun i : Fin n ↦ ¬(i = k)) := by
        ext i; simp
      rw [Finset.sum_congr rfl fun i _ ↦ hinner i, herase, Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> rfl
    have hsum2 :
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, Real.sqrt (x j) * p i (Pi.single k 1) =
          ∑ j ∈ Finset.univ.erase k, Real.sqrt (x j) / (2 * Real.sqrt (x k)) := by
      rw [Finset.sum_eq_single k]
      · exact Finset.sum_congr rfl fun j _ ↦ by simp [hp_single, div_eq_mul_inv]
      · exact fun i _ hik ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hp_single, hik]
      · exact fun hk_abs ↦ False.elim (hk_abs (Finset.mem_univ k))
    have hLapply :
        L (Pi.single k 1) =
          c * ((∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, Real.sqrt (x i) * p j (Pi.single k 1)) +
            ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, Real.sqrt (x j) * p i (Pi.single k 1)) := by
      simp only [L, FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply,
        add_apply, smul_eq_mul, Finset.sum_add_distrib]
    rw [hLapply, hsum1, hsum2, ← two_mul, Finset.mul_sum]
    have hterm : ∀ j ∈ Finset.univ.erase k,
        2 * (Real.sqrt (x j) / (2 * Real.sqrt (x k))) = Real.sqrt (x j / x k) := fun j _ ↦ by
      rw [Real.sqrt_div (hx j).le]; ring
    rw [Finset.sum_congr rfl hterm, one_div]
  rw [← hLeq]; exact hL

/-- `sqrtPairExpectation n` is differentiable on the positive orthant $(0, \infty)^n$. -/
theorem differentiableAt_sqrtPairExpectation {n : ℕ} {x : Fin n → ℝ} (hx : ∀ k, 0 < x k) :
    DifferentiableAt ℝ (sqrtPairExpectation n) x :=
  (hasFDerivAt_sqrtPairExpectation hx).differentiableAt

/-- Partial derivative formula for `sqrtPairExpectation n` on the positive orthant. -/
theorem fderiv_sqrtPairExpectation_apply_stdBasis {n : ℕ} {x : Fin n → ℝ} (hx : ∀ k, 0 < x k)
    (i : Fin n) :
    fderiv ℝ (sqrtPairExpectation n) x (Pi.single i 1) =
      (1 / ((n * (n - 1) : ℕ) : ℝ)) * ∑ j ∈ Finset.univ.erase i, Real.sqrt (x j / x i) := by
  rw [(hasFDerivAt_sqrtPairExpectation hx).fderiv, sqrtPairFDeriv_def, gradCLM_apply_single]

/-- Explicit Fréchet derivative of `diffFn n` on the positive orthant. -/
def diffFnFDeriv (n : ℕ) (x : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  fixedPointFDeriv n x - sqrtPairFDeriv n x

/-- Definitional unfolding of `diffFnFDeriv`. -/
theorem diffFnFDeriv_def (n : ℕ) (x : Fin n → ℝ) :
    diffFnFDeriv n x = fixedPointFDeriv n x - sqrtPairFDeriv n x := rfl

/-- On the positive orthant $(0, \infty)^n$, `diffFn n` has Fréchet derivative
`diffFnFDeriv n x`. -/
theorem hasFDerivAt_diffFn {n : ℕ} {x : Fin n → ℝ} (hx : ∀ k, 0 < x k) :
    HasFDerivAt (diffFn n) (diffFnFDeriv n x) x := by
  have heq : diffFn n = fun y ↦ fixedPointExpectation n y - sqrtPairExpectation n y :=
    funext (diffFn_def n)
  rw [heq, diffFnFDeriv_def]
  exact (hasFDerivAt_fixedPointExpectation n x).sub (hasFDerivAt_sqrtPairExpectation hx)

/-- `diffFn n` is differentiable on the positive orthant $(0, \infty)^n$. -/
theorem differentiableAt_diffFn {n : ℕ} {x : Fin n → ℝ} (hx : ∀ k, 0 < x k) :
    DifferentiableAt ℝ (diffFn n) x :=
  (hasFDerivAt_diffFn hx).differentiableAt

/-- Partial derivative formula for `diffFn (n + 1)` on the positive orthant. -/
theorem fderiv_diffFn_apply_stdBasis {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : ∀ k, 0 < x k)
    (i : Fin (n + 1)) :
    fderiv ℝ (diffFn (n + 1)) x (Pi.single i 1) =
      (1 / ((n + 1 : ℕ) : ℝ)) * fixedPointExpectation n (removeCoord i x) -
        (1 / (((n + 1) * n : ℕ) : ℝ)) * ∑ j ∈ Finset.univ.erase i, Real.sqrt (x j / x i) := by
  rw [(hasFDerivAt_diffFn hx).fderiv, diffFnFDeriv_def,
    FunLike.coe_sub, Pi.sub_apply, fixedPointFDeriv_succ, sqrtPairFDeriv_def,
    gradCLM_apply_single, gradCLM_apply_single]
  simp

/-- The all-ones vector $\mathbf{1}$ is a critical point of `diffFn n` for $n \ge 2$. -/
theorem fderiv_diffFn_ones {n : ℕ} (hn : 2 ≤ n) :
    fderiv ℝ (diffFn n) (fun _ ↦ 1) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : ∀ k : Fin (m + 1), (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  rw [continuousLinearMap_eq_gradCLM (fderiv ℝ (diffFn (m + 1)) (fun _ ↦ 1))]
  have hz : (fun i : Fin (m + 1) ↦ fderiv ℝ (diffFn (m + 1)) (fun _ ↦ 1) (Pi.single i 1)) = 0 := by
    ext i
    rw [fderiv_diffFn_apply_stdBasis h1 i]
    simp only [removeCoord_const, fixedPointExpectation_ones, mul_one, div_one, Real.sqrt_one,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul, Pi.zero_apply]
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp; ring
  rw [hz]; ext v; simp [gradCLM_apply]

/-! ### Absence of critical points in $(1, \infty)^n$ and $(0, 1)^n$ -/

/-- On $(1, \infty)^n$ with $n \ge 2$, every partial derivative of `diffFn n` is strictly
positive. -/
theorem pos_partial_diffFn_of_one_lt {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ}
    (hx : ∀ i, 1 < x i) (i : Fin n) :
    0 < fderiv ℝ (diffFn n) x (Pi.single i 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let y : ℝ → Fin (m + 2) → ℝ := fun t k ↦ 1 + t * (x k - 1)
  have hy1 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, 1 ≤ y t k := fun t ht k ↦ by
    have hmul : 0 ≤ t * (x k - 1) := mul_nonneg ht.1 (sub_nonneg.mpr (hx k).le)
    linarith [show y t k = 1 + t * (x k - 1) from rfl]
  have hy0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ k, 0 < y t k :=
    fun t ht k ↦ lt_of_lt_of_le zero_lt_one (hy1 t ht k)
  let twoCoeff (j : Fin (m + 2)) (t : ℝ) : ℝ :=
    if hij : i = j then 0 else fixedPointExpectation m (removeTwoCoords hij (y t))
  let g : ℝ → ℝ := fun t ↦
    (1 / ((m + 2 : ℕ) : ℝ)) * fixedPointExpectation (m + 1) (removeCoord i (y t)) -
      (1 / (((m + 2) * (m + 1) : ℕ) : ℝ)) *
        ∑ j ∈ Finset.univ.erase i, Real.sqrt (y t j) / Real.sqrt (y t i)
  let g' : ℝ → ℝ := fun t ↦
    (1 / (((m + 2) * (m + 1) : ℕ) : ℝ)) *
      ((∑ j ∈ Finset.univ.erase i,
          (x j - 1) * (twoCoeff j t - 1 / (2 * Real.sqrt (y t j) * Real.sqrt (y t i)))) +
        (x i - 1) * ∑ j ∈ Finset.univ.erase i,
          Real.sqrt (y t j) / (2 * y t i * Real.sqrt (y t i)))
  have hhas : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := by
    intro t ht
    have hy_deriv : ∀ k : Fin (m + 2), HasDerivAt (fun s ↦ y s k) (x k - 1) t := fun k ↦ by
      simpa [y] using ((hasDerivAt_id t).mul_const (x k - 1)).const_add 1
    have hrem_deriv :
        HasDerivAt (fun s ↦ removeCoord i (y s)) (removeCoord i (fun k ↦ x k - 1)) t := by
      rw [hasDerivAt_pi]; exact fun j ↦ hy_deriv (i.succAbove j)
    have hL_comp :
        HasDerivAt (fixedPointExpectation (m + 1) ∘ fun s ↦ removeCoord i (y s))
          ((fixedPointFDeriv (m + 1) (removeCoord i (y t))) (removeCoord i (fun k ↦ x k - 1)))
          t :=
      (hasFDerivAt_fixedPointExpectation (m + 1) (removeCoord i (y t))).comp_hasDerivAt t
        hrem_deriv
    have hL_deriv := HasDerivAt.const_mul (1 / ((m + 2 : ℕ) : ℝ)) hL_comp
    have hL_eval :
        (1 / ((m + 2 : ℕ) : ℝ)) *
            (fixedPointFDeriv (m + 1) (removeCoord i (y t))
              (removeCoord i (fun k ↦ x k - 1))) =
          (1 / (((m + 2) * (m + 1) : ℕ) : ℝ)) *
            ∑ j ∈ Finset.univ.erase i, (x j - 1) * twoCoeff j t := by
      rw [fixedPointFDeriv_succ, gradCLM_apply, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_bij (fun j' _ ↦ i.succAbove j')
        (fun j' _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne i j', Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)
        (fun j hj ↦ by
          obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hj)
          exact ⟨j', Finset.mem_univ j', rfl⟩)
        fun j' _ ↦ ?_
      have hne : i ≠ i.succAbove j' := (Fin.succAbove_ne i j').symm
      have hj' : (finSuccAboveEquiv i).symm ⟨i.succAbove j', hne.symm⟩ = j' := by
        rw [Equiv.symm_apply_eq]; rfl
      have htwo : twoCoeff (i.succAbove j') t =
          fixedPointExpectation m (removeCoord j' (removeCoord i (y t))) := by
        simp [twoCoeff, hne, removeTwoCoords_def, hj']
      rw [htwo, removeCoord_apply]; push_cast
      have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
      have hm2 : ((m : ℝ) + 2) ≠ 0 := by positivity
      field_simp
    have hsqrt_div_deriv : ∀ j ∈ Finset.univ.erase i,
        HasDerivAt (fun s ↦ Real.sqrt (y s j) / Real.sqrt (y s i))
          ((x j - 1) / (2 * Real.sqrt (y t j) * Real.sqrt (y t i)) -
            (x i - 1) * Real.sqrt (y t j) / (2 * y t i * Real.sqrt (y t i))) t := by
      intro j _
      have hj_pos := hy0 t ht j
      have hi_pos := hy0 t ht i
      have hsj : HasDerivAt (fun s ↦ Real.sqrt (y s j))
          ((1 / (2 * Real.sqrt (y t j))) * (x j - 1)) t :=
        (Real.hasDerivAt_sqrt hj_pos.ne').comp t (hy_deriv j)
      have hsi : HasDerivAt (fun s ↦ Real.sqrt (y s i))
          ((1 / (2 * Real.sqrt (y t i))) * (x i - 1)) t :=
        (Real.hasDerivAt_sqrt hi_pos.ne').comp t (hy_deriv i)
      have hdiv :
          HasDerivAt (fun s ↦ Real.sqrt (y s j) / Real.sqrt (y s i))
            (((1 / (2 * Real.sqrt (y t j))) * (x j - 1) * Real.sqrt (y t i) -
              Real.sqrt (y t j) * ((1 / (2 * Real.sqrt (y t i))) * (x i - 1))) /
                Real.sqrt (y t i) ^ 2) t :=
        hsj.div hsi (Real.sqrt_pos.mpr hi_pos).ne'
      convert hdiv using 1
      have hsq : Real.sqrt (y t i) ^ 2 = y t i := Real.sq_sqrt hi_pos.le
      have hsr_j : Real.sqrt (y t j) ≠ 0 := (Real.sqrt_pos.mpr hj_pos).ne'
      have hsr_i : Real.sqrt (y t i) ≠ 0 := (Real.sqrt_pos.mpr hi_pos).ne'
      have hyi_ne : y t i ≠ 0 := hi_pos.ne'
      field_simp; rw [hsq]
    have hR_deriv :
        HasDerivAt
          (fun s ↦ (1 / (((m + 2) * (m + 1) : ℕ) : ℝ)) *
            ∑ j ∈ Finset.univ.erase i, Real.sqrt (y s j) / Real.sqrt (y s i))
          ((1 / (((m + 2) * (m + 1) : ℕ) : ℝ)) *
            ∑ j ∈ Finset.univ.erase i,
              ((x j - 1) / (2 * Real.sqrt (y t j) * Real.sqrt (y t i)) -
                (x i - 1) * Real.sqrt (y t j) / (2 * y t i * Real.sqrt (y t i)))) t := by
      convert (HasDerivAt.sum hsqrt_div_deriv).const_mul (1 / (((m + 2) * (m + 1) : ℕ) : ℝ))
        using 1
      ext s; simp
    convert hL_deriv.sub hR_deriv using 1
    · rfl
    · rw [hL_eval, ← mul_sub, ← Finset.sum_sub_distrib]
      dsimp only [g']
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by ring)
  have hcont : ContinuousOn g (Set.Icc 0 1) :=
    fun t ht ↦ (hhas t ht).continuousAt.continuousWithinAt
  have hderiv_within : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1),
      HasDerivWithinAt g (g' t) (interior (Set.Icc (0 : ℝ) 1)) t :=
    fun t ht ↦ (hhas t (interior_subset ht)).hasDerivWithinAt
  have hpos : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1), 0 < g' t := by
    intro t ht
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
    have hne_erase : (Finset.univ.erase i).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin]; omega
    have hsum1_pos :
        0 < ∑ j ∈ Finset.univ.erase i,
          (x j - 1) * (twoCoeff j t - 1 / (2 * Real.sqrt (y t j) * Real.sqrt (y t i))) := by
      refine Finset.sum_pos (fun j hj ↦ ?_) hne_erase
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      have htwo_ge : 1 ≤ twoCoeff j t := by
        simp only [twoCoeff, hij, ↓reduceDIte]
        exact fixedPointExpectation_ge_one_of_one_le (removeTwoCoords_one_le hij (hy1 t ht_icc))
      have hsj : 1 ≤ Real.sqrt (y t j) := Real.one_le_sqrt.mpr (hy1 t ht_icc j)
      have hsi : 1 ≤ Real.sqrt (y t i) := Real.one_le_sqrt.mpr (hy1 t ht_icc i)
      have hinv : 1 / (2 * Real.sqrt (y t j) * Real.sqrt (y t i)) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by nlinarith)
      exact mul_pos (sub_pos.mpr (hx j)) (by linarith)
    have hsum2_pos :
        0 < (x i - 1) * ∑ j ∈ Finset.univ.erase i,
          Real.sqrt (y t j) / (2 * y t i * Real.sqrt (y t i)) := by
      refine mul_pos (sub_pos.mpr (hx i)) (Finset.sum_pos (fun j _ ↦ ?_) hne_erase)
      have hj0 := hy0 t ht_icc j
      have hi0 := hy0 t ht_icc i
      positivity
    exact mul_pos (by positivity) (add_pos hsum1_pos hsum2_pos)
  have h01 : g 0 < g 1 :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 1) hcont hderiv_within hpos
      (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_lt_one
  have hg0 : g 0 = 0 := by
    have hy_zero : y 0 = fun _ ↦ 1 := by ext k; simp [y]
    simp only [g, hy_zero, removeCoord_const, fixedPointExpectation_ones, Real.sqrt_one, div_one,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
    field_simp; ring
  have hg1 : g 1 = fderiv ℝ (diffFn (m + 2)) x (Pi.single i 1) := by
    have hy_one : y 1 = x := by ext k; simp [y]
    have hx_pos : ∀ k, 0 < x k := fun k ↦ zero_lt_one.trans (hx k)
    rw [fderiv_diffFn_apply_stdBasis hx_pos i]
    simp only [g, hy_one]
    congr 2
    exact Finset.sum_congr rfl fun j _ ↦ (Real.sqrt_div (hx_pos j).le (x i)).symm
  linarith

/-- On $(1, \infty)^n$ with $n \ge 2$, `diffFn n` has no critical points. -/
theorem fderiv_diffFn_ne_zero_of_one_lt {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ}
    (hx : ∀ i, 1 < x i) :
    fderiv ℝ (diffFn n) x ≠ 0 := by
  intro h0
  have hpos := pos_partial_diffFn_of_one_lt hn hx ⟨0, by omega⟩
  rw [h0] at hpos; simp at hpos

/-- On $(0, 1)^n$ with $n \ge 2$, the directional derivative of `diffFn n` along $\mathbf{1}$ is
strictly negative. -/
theorem sum_partial_diffFn_lt_zero_of_mem_Ioo {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ}
    (hx0 : ∀ i, 0 < x i) (hx1 : ∀ i, x i < 1) :
    (∑ i : Fin n, fderiv ℝ (diffFn n) x (Pi.single i 1)) < 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hsum_eq :
      ∑ i : Fin (m + 1), fderiv ℝ (diffFn (m + 1)) x (Pi.single i 1) =
        (∑ i : Fin (m + 1), (1 / ((m + 1 : ℕ) : ℝ)) * fixedPointExpectation m (removeCoord i x)) -
          (1 / (((m + 1) * m : ℕ) : ℝ)) *
            ∑ i : Fin (m + 1), ∑ j ∈ Finset.univ.erase i, Real.sqrt (x j / x i) := by
    have hterm := fun i ↦ fderiv_diffFn_apply_stdBasis hx0 i
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_sub_distrib]
    congr 1; rw [← Finset.mul_sum]
  have hL_lt :
      (∑ i : Fin (m + 1),
        (1 / ((m + 1 : ℕ) : ℝ)) * fixedPointExpectation m (removeCoord i x)) < 1 := by
    have hlt_term : ∀ i ∈ (Finset.univ : Finset (Fin (m + 1))),
        (1 / ((m + 1 : ℕ) : ℝ)) * fixedPointExpectation m (removeCoord i x) <
          (1 / ((m + 1 : ℕ) : ℝ)) * 1 := fun i _ ↦
      mul_lt_mul_of_pos_left (fixedPointExpectation_lt_one_of_mem_Ioo (by omega)
        (removeCoord_mem_Ico i (fun k ↦ (hx0 k).le) hx1)) (by positivity)
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have h1 : (∑ _i : Fin (m + 1), (1 / ((m + 1 : ℕ) : ℝ)) * (1 : ℝ)) = 1 := by simp [hm1]
    calc
      ∑ i : Fin (m + 1), (1 / ((m + 1 : ℕ) : ℝ)) * fixedPointExpectation m (removeCoord i x)
          < ∑ _i : Fin (m + 1), (1 / ((m + 1 : ℕ) : ℝ)) * (1 : ℝ) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty hlt_term
      _ = 1 := h1
  have hR_ge :
      1 ≤ (1 / (((m + 1) * m : ℕ) : ℝ)) *
        ∑ i : Fin (m + 1), ∑ j ∈ Finset.univ.erase i, Real.sqrt (x j / x i) := by
    have hsymm :
        ∑ i : Fin (m + 1), ∑ j ∈ Finset.univ.erase i, Real.sqrt (x j / x i) =
          ∑ i : Fin (m + 1), ∑ j ∈ Finset.univ.erase i, Real.sqrt (x i / x j) := by
      have hite (f : Fin (m + 1) → Fin (m + 1) → ℝ) :
          ∑ i : Fin (m + 1), ∑ j ∈ Finset.univ.erase i, f i j =
            ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), if j ≠ i then f i j else 0 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_filter]; congr 1; ext j; simp
      rw [hite, hite, Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by simp [ne_comm]
    have hpair : ∀ i j : Fin (m + 1),
        2 ≤ Real.sqrt (x j / x i) + Real.sqrt (x i / x j) := fun i j ↦ by
      have h2le : 2 * (Real.sqrt (x j) * Real.sqrt (x i)) ≤ x j + x i := by
        linarith [sq_nonneg (Real.sqrt (x j) - Real.sqrt (x i)),
          Real.sq_sqrt (hx0 j).le, Real.sq_sqrt (hx0 i).le]
      have hpos_prod := mul_pos (Real.sqrt_pos.mpr (hx0 j)) (Real.sqrt_pos.mpr (hx0 i))
      rw [Real.sqrt_div (hx0 j).le, Real.sqrt_div (hx0 i).le]
      have hid :
          Real.sqrt (x j) / Real.sqrt (x i) + Real.sqrt (x i) / Real.sqrt (x j) =
            (x j + x i) / (Real.sqrt (x j) * Real.sqrt (x i)) := by
        have hsj : Real.sqrt (x j) ≠ 0 := (Real.sqrt_pos.mpr (hx0 j)).ne'
        have hsi : Real.sqrt (x i) ≠ 0 := (Real.sqrt_pos.mpr (hx0 i)).ne'
        field_simp; rw [Real.sq_sqrt (hx0 j).le, Real.sq_sqrt (hx0 i).le]
      rw [hid, le_div_iff₀ hpos_prod]; exact h2le
    have h2ge :
        2 * (((m + 1) * m : ℕ) : ℝ) ≤
          2 * ∑ i : Fin (m + 1), ∑ j ∈ Finset.univ.erase i, Real.sqrt (x j / x i) := by
      have hcard :
          ∑ _i : Fin (m + 1), ∑ _j ∈ Finset.univ.erase _i, (2 : ℝ) =
            2 * (((m + 1) * m : ℕ) : ℝ) := by
        have hinner : ∀ i : Fin (m + 1), ∑ _j ∈ Finset.univ.erase i, (2 : ℝ) = (m : ℝ) * 2 :=
          fun i ↦ by rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
        rw [Finset.sum_congr rfl fun i _ ↦ hinner i, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
      calc
        2 * (((m + 1) * m : ℕ) : ℝ)
            = ∑ i : Fin (m + 1), ∑ j ∈ Finset.univ.erase i, (2 : ℝ) := hcard.symm
        _ ≤ ∑ i : Fin (m + 1), ∑ j ∈ Finset.univ.erase i,
              (Real.sqrt (x j / x i) + Real.sqrt (x i / x j)) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpair i j
        _ = 2 * ∑ i : Fin (m + 1), ∑ j ∈ Finset.univ.erase i, Real.sqrt (x j / x i) := by
          simp only [Finset.sum_add_distrib, ← hsymm, two_mul]
    have hpos_den : (0 : ℝ) < (((m + 1) * m : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos (Nat.succ_pos m) (by omega))
    rw [one_div_mul_eq_div, le_div_iff₀ hpos_den, one_mul]; linarith
  linarith

/-- On $(0, 1)^n$ with $n \ge 2$, `diffFn n` has no critical points. -/
theorem fderiv_diffFn_ne_zero_of_mem_Ioo {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ}
    (hx0 : ∀ i, 0 < x i) (hx1 : ∀ i, x i < 1) :
    fderiv ℝ (diffFn n) x ≠ 0 := by
  intro h0
  have hlt := sum_partial_diffFn_lt_zero_of_mem_Ioo hn hx0 hx1
  rw [h0] at hlt; simp at hlt

/-! ### Reduction to the compact domain -/

/-- For $n \ge 4$, if $\mathbf{x} \in \mathbb{R}_{\ge 0}^n$ satisfies $\sum_i x_i \ge 6n$,
then $f_n(\mathbf{x}) \ge 5/6$. -/
theorem five_sixth_le_diffFn_of_six_mul_le {n : ℕ} (hn : 4 ≤ n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hsum : 6 * (n : ℝ) ≤ ∑ i, x i) :
    (5 : ℝ) / 6 ≤ diffFn n x := by
  rw [diffFn_def]
  have hL_exp :
      ((numDerangements n : ℝ) * elemSymm n 0 x +
        (numDerangements (n - 1) : ℝ) * elemSymm n 1 x +
        (numDerangements (n - 2) : ℝ) * elemSymm n 2 x) / (n.factorial : ℝ) ≤
          fixedPointExpectation n x := by
    rw [fixedPointExpectation_eq_sum_derangement_elemSymm]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have hsub : ({0, 1, 2} : Finset ℕ) ⊆ Finset.range (n + 1) := fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk; rw [Finset.mem_range]; omega
    have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun k ↦ (numDerangements (n - k) : ℝ) * elemSymm n k x)
      fun k _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (elemSymm_nonneg hx)
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      Nat.sub_zero] at hsum_le
    linarith
  have hc0 := factorial_div_three_le_numDerangements (by omega : 2 ≤ n)
  have hc1 := factorial_div_three_le_numDerangements (by omega : 2 ≤ n - 1)
  have hc2 := factorial_div_three_le_numDerangements (by omega : 2 ≤ n - 2)
  have he0 : elemSymm n 0 x = 1 := elemSymm_zero n x
  have he1 : elemSymm n 1 x = ∑ i, x i := elemSymm_one n x
  have he2_nonneg : 0 ≤ elemSymm n 2 x := elemSymm_nonneg hx
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hL_bound :
      (1 : ℝ) / 3 + (∑ i, x i) / (3 * (n : ℝ)) +
          elemSymm n 2 x / (6 * (n.choose 2 : ℝ)) ≤
        fixedPointExpectation n x := by
    have hfac1 : (n : ℝ) * ((n - 1).factorial : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast Nat.mul_factorial_pred (by omega)
    have hfac2 : (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2).factorial : ℝ) = (n.factorial : ℝ) := by
      have hs : n - 1 - 1 = n - 2 := by omega
      exact_mod_cast (show n * (n - 1) * (n - 2).factorial = n.factorial by
        rw [mul_assoc, ← hs, Nat.mul_factorial_pred (by omega), Nat.mul_factorial_pred (by omega)])
    have hchoose2 : 2 * (n.choose 2 : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 2 * n.choose 2 = n * (n - 1) by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd])
    have hsum1 : 0 ≤ ∑ i, x i := Finset.sum_nonneg fun i _ ↦ hx i
    have hnum_le :
        (n.factorial : ℝ) / 3 * 1 + ((n - 1).factorial : ℝ) / 3 * (∑ i, x i) +
            ((n - 2).factorial : ℝ) / 3 * elemSymm n 2 x ≤
          (numDerangements n : ℝ) * elemSymm n 0 x +
            (numDerangements (n - 1) : ℝ) * elemSymm n 1 x +
            (numDerangements (n - 2) : ℝ) * elemSymm n 2 x := by
      rw [he0, he1]; gcongr
    have hdiv_le := div_le_div_of_nonneg_right hnum_le hfac_pos.le
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hn1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hc2_ne : (n.choose 2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hnf_ne : (n.factorial : ℝ) ≠ 0 := hfac_pos.ne'
    have h1 : ((n - 1).factorial : ℝ) / (n.factorial : ℝ) = 1 / (n : ℝ) := by
      rw [← hfac1]; field_simp
    have h2 : ((n - 2).factorial : ℝ) / (n.factorial : ℝ) = 1 / (2 * (n.choose 2 : ℝ)) := by
      rw [← hfac2, hchoose2]; field_simp
    have hid :
        ((n.factorial : ℝ) / 3 * 1 + ((n - 1).factorial : ℝ) / 3 * (∑ i, x i) +
            ((n - 2).factorial : ℝ) / 3 * elemSymm n 2 x) / (n.factorial : ℝ) =
          1 / 3 + (∑ i, x i) / (3 * (n : ℝ)) + elemSymm n 2 x / (6 * (n.choose 2 : ℝ)) := by
      rw [add_div, add_div]
      calc
        ((n.factorial : ℝ) / 3 * 1) / (n.factorial : ℝ) +
            (((n - 1).factorial : ℝ) / 3 * ∑ i, x i) / (n.factorial : ℝ) +
            (((n - 2).factorial : ℝ) / 3 * elemSymm n 2 x) / (n.factorial : ℝ)
            = 1 / 3 + (((n - 1).factorial : ℝ) / (n.factorial : ℝ)) * (∑ i, x i) / 3 +
                (((n - 2).factorial : ℝ) / (n.factorial : ℝ)) * elemSymm n 2 x / 3 := by
              field_simp
        _ = 1 / 3 + (1 / (n : ℝ)) * (∑ i, x i) / 3 +
              (1 / (2 * (n.choose 2 : ℝ))) * elemSymm n 2 x / 3 := by rw [h1, h2]
        _ = 1 / 3 + (∑ i, x i) / (3 * (n : ℝ)) + elemSymm n 2 x / (6 * (n.choose 2 : ℝ)) := by
              ring
    linarith [hL_exp, hdiv_le, hid]
  have hsqrt_pair : ∀ y : ℝ, 0 ≤ y → (-3 : ℝ) / 2 ≤ y / 6 - Real.sqrt y := fun y hy ↦ by
    linarith [sq_nonneg (Real.sqrt y - 3), Real.sq_sqrt hy]
  have hdiff_pairs :
      (-3 : ℝ) / 2 ≤
        elemSymm n 2 x / (6 * (n.choose 2 : ℝ)) - sqrtPairExpectation n x := by
    rw [sqrtPairExpectation_eq_sum_lt hx, elemSymm_two]
    have hchoose_pos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hcount : ∑ _i : Fin n, ∑ _j ∈ Finset.Ioi _i, (1 : ℝ) = (n.choose 2 : ℝ) := by
      rw [← elemSymm_ones n 2, elemSymm_two]; simp
    have hsum_pair :
        (n.choose 2 : ℝ) * ((-3 : ℝ) / 2) ≤
          ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (x i * x j / 6 - Real.sqrt (x i * x j)) := by
      calc
        (n.choose 2 : ℝ) * ((-3 : ℝ) / 2)
            = ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ((-3 : ℝ) / 2) := by
          rw [← hcount, Finset.sum_mul, Finset.sum_congr rfl fun i _ ↦ Finset.sum_mul _ _ _]; simp
        _ ≤ ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (x i * x j / 6 - Real.sqrt (x i * x j)) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            hsqrt_pair (x i * x j) (mul_nonneg (hx i) (hx j))
    have h6 :
        (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, x i * x j) / (6 * (n.choose 2 : ℝ)) =
          (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, x i * x j / 6) / (n.choose 2 : ℝ) := by
      simp only [div_eq_mul_inv, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have heq_sub :
        (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, x i * x j) / (6 * (n.choose 2 : ℝ)) -
            (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, Real.sqrt (x i * x j)) / (n.choose 2 : ℝ) =
          (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, (x i * x j / 6 - Real.sqrt (x i * x j))) /
            (n.choose 2 : ℝ) := by
      rw [h6, ← sub_div]; simp_rw [Finset.sum_sub_distrib]
    rw [heq_sub, le_div_iff₀ hchoose_pos]; linarith
  have hsum_bound : (2 : ℝ) ≤ (∑ i, x i) / (3 * (n : ℝ)) := by
    have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
    rw [le_div_iff₀ (by positivity)]; linarith
  linarith

/-- For $n \ge 4$, `diffFn n` is nonnegative on $\mathbb{R}_{\ge 0}^n$ if and only if it is
nonnegative on `compactDomain n`. -/
theorem diffFn_nonneg_iff_on_compactDomain {n : ℕ} (hn : 4 ≤ n) :
    (∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → 0 ≤ diffFn n x) ↔
      (∀ x ∈ compactDomain n, 0 ≤ diffFn n x) := by
  refine ⟨fun h x hx ↦ h x (mem_compactDomain_iff.mp hx).1, fun h x hx ↦ ?_⟩
  rcases le_or_gt (∑ i, x i) (6 * (n : ℝ)) with hle | hgt
  · exact h x (mem_compactDomain_iff.mpr ⟨hx, hle⟩)
  · linarith [five_sixth_le_diffFn_of_six_mul_le hn hx hgt.le]

/-! ### Boundary exclusion and interior minimizer existence -/

/-- For $n \ge 2$, $f_n(\mathbf{0}) > 0$. -/
theorem diffFn_zero_gt_zero {n : ℕ} (hn : 2 ≤ n) : 0 < diffFn n 0 := by
  rw [diffFn_def]
  have hR : sqrtPairExpectation n 0 = 0 := by
    rw [sqrtPairExpectation_def, normElemSymm_def]
    have h0 : (fun _ : Fin n ↦ Real.sqrt (0 : ℝ)) = fun _ ↦ 0 := by ext _; simp
    change elemSymm n 2 (fun _ : Fin n ↦ Real.sqrt (0 : ℝ)) / (n.choose 2 : ℝ) = 0
    rw [h0, elemSymm_const]; simp
  have hL : (1 : ℝ) / 3 ≤ fixedPointExpectation n 0 := by
    change (1 : ℝ) / 3 ≤ fixedPointExpectation n (fun _ ↦ 0)
    rw [fixedPointExpectation_const_eq]
    have hsum :
        ∑ k ∈ Finset.range (n + 1), (n.rencontreNumber k : ℝ) * (0 : ℝ) ^ k =
          (numDerangements n : ℝ) := by
      rw [Finset.sum_eq_single 0]
      · simp
      · exact fun k _ hk0 ↦ by rw [zero_pow hk0, mul_zero]
      · exact fun h0 ↦ False.elim (h0 (Finset.mem_range.mpr (Nat.succ_pos n)))
    rw [hsum, le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n))]
    linarith [factorial_div_three_le_numDerangements hn]
  linarith

/-- For $n \ge 2$, along the diagonal ray $t \mathbf{1}$ near $t = 0$, $f_n(t \mathbf{1})$ lies
strictly below $f_n(\mathbf{0})$ inside `compactDomain n`. -/
theorem exists_ray_lt_diffFn_zero {n : ℕ} (hn : 2 ≤ n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo (0 : ℝ) δ,
      (fun _ : Fin n ↦ t) ∈ compactDomain n ∧ diffFn n (fun _ ↦ t) < diffFn n 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  let c : ℝ := 1 - (numDerangements (m + 1) : ℝ) / ((m + 1).factorial : ℝ)
  have hc_pos : 0 < c := by
    have hlt := numDerangements_lt_factorial (show 1 ≤ m + 1 by omega)
    have hdiv : (numDerangements (m + 1) : ℝ) / ((m + 1).factorial : ℝ) < 1 :=
      (div_lt_one (Nat.cast_pos.mpr (Nat.factorial_pos (m + 1)))).mpr hlt
    linarith
  refine ⟨min 1 c, lt_min zero_lt_one hc_pos, fun t ht ↦ ?_⟩
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := lt_of_lt_of_le ht.2 (min_le_left 1 c)
  have htc : t < c := lt_of_lt_of_le ht.2 (min_le_right 1 c)
  have hmem : (fun _ : Fin (m + 2) ↦ t) ∈ compactDomain (m + 2) := by
    rw [mem_compactDomain_iff]; refine ⟨fun _ ↦ ht0.le, ?_⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith [Nat.cast_nonneg (α := ℝ) (m + 2)]
  refine ⟨hmem, ?_⟩
  have h0_eq : diffFn (m + 2) 0 = (numDerangements (m + 2) : ℝ) / ((m + 2).factorial : ℝ) := by
    change diffFn (m + 2) (fun _ ↦ 0) = _
    rw [diffFn_def, fixedPointExpectation_const_eq, sqrtPairExpectation_const hn le_rfl, sub_zero]
    congr 1
    rw [Finset.sum_eq_single 0]
    · simp
    · exact fun k _ hk0 ↦ by rw [zero_pow hk0, mul_zero]
    · exact fun h0 ↦ False.elim (h0 (Finset.mem_range.mpr (Nat.succ_pos (m + 2))))
  rw [diffFn_def, fixedPointExpectation_const_eq, sqrtPairExpectation_const hn ht0.le]
  have hsplit :
      ∑ k ∈ Finset.range (m + 3), ((m + 2).rencontreNumber k : ℝ) * t ^ k =
        (numDerangements (m + 2) : ℝ) + ((m + 2).rencontreNumber 1 : ℝ) * t +
          ∑ k ∈ Finset.range (m + 1), ((m + 2).rencontreNumber (k + 2) : ℝ) * t ^ (k + 2) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']; simp [add_assoc, add_comm, add_left_comm]
  have hr1 :
      (((m + 2).rencontreNumber 1 : ℝ) * t) / ((m + 2).factorial : ℝ) =
        ((numDerangements (m + 1) : ℝ) / ((m + 1).factorial : ℝ)) * t := by
    rw [Nat.rencontreNumber_eq_choose_mul_numDerangements, Nat.choose_one_right, Nat.cast_mul,
      show m + 2 - 1 = m + 1 by omega, Nat.factorial_succ]
    push_cast
    have hm2 : ((m : ℝ) + 2) ≠ 0 := by positivity
    have hmf : ((m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
    field_simp; ring
  have hr2 :
      (∑ k ∈ Finset.range (m + 1), ((m + 2).rencontreNumber (k + 2) : ℝ) * t ^ (k + 2)) /
          ((m + 2).factorial : ℝ) ≤ t ^ 2 := by
    have hpow :
        ∑ k ∈ Finset.range (m + 1), ((m + 2).rencontreNumber (k + 2) : ℝ) * t ^ (k + 2) ≤
          ∑ k ∈ Finset.range (m + 1), ((m + 2).rencontreNumber (k + 2) : ℝ) * t ^ 2 :=
      Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one ht0.le ht1.le (by omega)) (Nat.cast_nonneg _)
    have htot :
        ∑ k ∈ Finset.range (m + 1), ((m + 2).rencontreNumber (k + 2) : ℝ) ≤
          ((m + 2).factorial : ℝ) := by
      have hsum_nat :
          ∑ k ∈ Finset.range (m + 3), ((m + 2).rencontreNumber k : ℝ) =
            ((m + 2).factorial : ℝ) := by
        exact_mod_cast Nat.sum_rencontreNumber (m + 2)
      rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hsum_nat
      linarith [show (0 : ℝ) ≤ ((m + 2).rencontreNumber 0 : ℝ) from Nat.cast_nonneg _,
        show (0 : ℝ) ≤ ((m + 2).rencontreNumber 1 : ℝ) from Nat.cast_nonneg _]
    have hfac_pos : (0 : ℝ) < ((m + 2).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos (m + 2))
    rw [← Finset.sum_mul] at hpow
    rw [div_le_iff₀ hfac_pos]
    linarith [mul_le_mul_of_nonneg_right htot (sq_nonneg t)]
  have hquad : t ^ 2 - c * t < 0 := by
    rw [show t ^ 2 - c * t = t * (t - c) by ring]
    exact mul_neg_of_pos_of_neg ht0 (sub_neg.mpr htc)
  rw [h0_eq, hsplit, add_div, add_div, hr1]
  linarith

/-- At a nonzero point `x ∈ compactDomain n` with $\sum_j x_j < 6n$ and some coordinate
`x i = 0`, moving along `Pi.single i 1` strictly decreases `diffFn n` within `compactDomain n`. -/
theorem exists_basis_step_lt_of_coord_zero {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ}
    (hx : x ∈ compactDomain n) (hx0 : x ≠ 0) (hsum : ∑ j, x j < 6 * (n : ℝ))
    {i : Fin n} (hi : x i = 0) :
    ∃ t : ℝ, 0 < t ∧ x + t • Pi.single i 1 ∈ compactDomain n ∧
      diffFn n (x + t • Pi.single i 1) < diffFn n x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hx_nonneg : ∀ k, 0 ≤ x k := (mem_compactDomain_iff.mp hx).1
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (m + 1), x j₀ ≠ 0 := by
    by_contra h; push Not at h; exact hx0 (funext h)
  have hj₀_pos : 0 < x j₀ := lt_of_le_of_ne (hx_nonneg j₀) hj₀.symm
  have hj₀_ne : j₀ ≠ i := fun h ↦ hj₀ (h ▸ hi)
  let A : ℝ := (1 / ((m + 1 : ℕ) : ℝ)) * fixedPointExpectation m (removeCoord i x)
  let B : ℝ :=
    (2 / (((m + 1) * m : ℕ) : ℝ)) * ∑ j ∈ Finset.univ.erase i, Real.sqrt (x j)
  have hA_nonneg : 0 ≤ A :=
    mul_nonneg (by positivity) (fixedPointExpectation_nonneg (removeCoord_nonneg i hx_nonneg))
  have hB_pos : 0 < B := by
    have hj₀_mem := Finset.mem_erase.mpr ⟨hj₀_ne, Finset.mem_univ j₀⟩
    have hsum_pos : 0 < ∑ j ∈ Finset.univ.erase i, Real.sqrt (x j) :=
      lt_of_lt_of_le (Real.sqrt_pos.mpr hj₀_pos)
        (Finset.single_le_sum (fun j _ ↦ Real.sqrt_nonneg (x j)) hj₀_mem)
    have hm1 : 1 ≤ m := by omega
    exact mul_pos (by positivity) hsum_pos
  let t₁ : ℝ := (6 * ((m + 1 : ℕ) : ℝ) - ∑ j, x j) / 2
  let t₂ : ℝ := (B / (2 * (A + 1))) ^ 2
  let t : ℝ := min t₁ t₂
  have ht₁_pos : 0 < t₁ := by dsimp only [t₁]; linarith
  have ht₂_pos : 0 < t₂ := sq_pos_of_pos (div_pos hB_pos (by linarith))
  have ht_pos : 0 < t := lt_min ht₁_pos ht₂_pos
  have ht_le_t₁ : t ≤ t₁ := min_le_left t₁ t₂
  have ht_le_t₂ : t ≤ t₂ := min_le_right t₁ t₂
  let y : Fin (m + 1) → ℝ := x + t • Pi.single i 1
  have hyi : y i = t := by simp [y, hi]
  have hy_ne : ∀ {k}, k ≠ i → y k = x k := fun hk ↦ by simp [y, hk]
  have hy_nonneg : ∀ k, 0 ≤ y k := fun k ↦ by
    rcases eq_or_ne k i with rfl | hki
    · rw [hyi]; exact ht_pos.le
    · rw [hy_ne hki]; exact hx_nonneg k
  have hy_mem : y ∈ compactDomain (m + 1) := by
    rw [mem_compactDomain_iff]
    refine ⟨hy_nonneg, ?_⟩
    have hsum_y : ∑ j : Fin (m + 1), y j = (∑ j : Fin (m + 1), x j) + t := by
      simp [y, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsum_ub : (∑ j : Fin (m + 1), x j) + t ≤ (∑ j : Fin (m + 1), x j) + t₁ := by linarith
    dsimp only [t₁] at hsum_ub; linarith
  have hL_diff :
      fixedPointExpectation (m + 1) y - fixedPointExpectation (m + 1) x = A * t := by
    dsimp only [y, A]; rw [fixedPointExpectation_add_smul_single]; ring
  have hR_diff :
      sqrtPairExpectation (m + 1) y - sqrtPairExpectation (m + 1) x = B * Real.sqrt t := by
    rw [sqrtPairExpectation_eq_sum_erase hy_nonneg, sqrtPairExpectation_eq_sum_erase hx_nonneg,
      Nat.add_sub_cancel, ← sub_div]
    have hsplit_y :
        ∑ p : Fin (m + 1), ∑ q ∈ Finset.univ.erase p, Real.sqrt (y p * y q) =
          (∑ q ∈ Finset.univ.erase i, Real.sqrt (t * x q)) +
            ∑ p ∈ Finset.univ.erase i,
              (Real.sqrt (x p * t) +
                ∑ q ∈ (Finset.univ.erase p).erase i, Real.sqrt (x p * x q)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      · exact Finset.sum_congr rfl fun q hq ↦ by rw [hyi, hy_ne (Finset.ne_of_mem_erase hq)]
      · refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hpi : p ≠ i := Finset.ne_of_mem_erase hp
        have hi_mem := Finset.mem_erase.mpr ⟨hpi.symm, Finset.mem_univ i⟩
        rw [← Finset.add_sum_erase _ _ hi_mem, hy_ne hpi, hyi]
        exact congrArg (_ + ·) (Finset.sum_congr rfl fun q hq ↦ by
          rw [hy_ne (Finset.ne_of_mem_erase hq)])
    have hsplit_x :
        ∑ p : Fin (m + 1), ∑ q ∈ Finset.univ.erase p, Real.sqrt (x p * x q) =
          ∑ p ∈ Finset.univ.erase i,
            ∑ q ∈ (Finset.univ.erase p).erase i, Real.sqrt (x p * x q) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hz1 : ∑ q ∈ Finset.univ.erase i, Real.sqrt (x i * x q) = 0 :=
        Finset.sum_eq_zero fun q _ ↦ by simp [hi]
      rw [hz1, zero_add]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hi_mem := Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hp).symm, Finset.mem_univ i⟩
      rw [← Finset.add_sum_erase _ _ hi_mem]; simp [hi]
    have hdiff_num :
        (∑ p : Fin (m + 1), ∑ q ∈ Finset.univ.erase p, Real.sqrt (y p * y q)) -
            (∑ p : Fin (m + 1), ∑ q ∈ Finset.univ.erase p, Real.sqrt (x p * x q)) =
          2 * (∑ j ∈ Finset.univ.erase i, Real.sqrt (x j)) * Real.sqrt t := by
      rw [hsplit_y, hsplit_x, Finset.sum_add_distrib]
      have h1 :
          ∑ q ∈ Finset.univ.erase i, Real.sqrt (t * x q) =
            (∑ j ∈ Finset.univ.erase i, Real.sqrt (x j)) * Real.sqrt t := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun q _ ↦ by rw [Real.sqrt_mul ht_pos.le, mul_comm]
      have h2 :
          ∑ p ∈ Finset.univ.erase i, Real.sqrt (x p * t) =
            (∑ j ∈ Finset.univ.erase i, Real.sqrt (x j)) * Real.sqrt t := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun p _ ↦ Real.sqrt_mul (hx_nonneg p) t
      linarith
    rw [hdiff_num]; dsimp only [B]; ring
  have hsqrt_le : Real.sqrt t ≤ B / (2 * (A + 1)) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ B / (2 * (A + 1)))]
    exact Real.sqrt_le_sqrt ht_le_t₂
  have hAt_lt : A * t < B * Real.sqrt t := by
    have hsr_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
    have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht_pos.le
    have hlt_B : A * Real.sqrt t < B := by
      calc
        A * Real.sqrt t ≤ A * (B / (2 * (A + 1))) := mul_le_mul_of_nonneg_left hsqrt_le hA_nonneg
        _ = (A / (2 * (A + 1))) * B := by ring
        _ < 1 * B := mul_lt_mul_of_pos_right (by rw [div_lt_one (by linarith)]; linarith) hB_pos
        _ = B := one_mul B
    calc
      A * t = A * (Real.sqrt t * Real.sqrt t) := by rw [hsq]
      _ = (A * Real.sqrt t) * Real.sqrt t := by ring
      _ < B * Real.sqrt t := mul_lt_mul_of_pos_right hlt_B hsr_pos
  refine ⟨t, ht_pos, hy_mem, ?_⟩
  change diffFn (m + 1) y < diffFn (m + 1) x
  rw [diffFn_def, diffFn_def]; linarith

/-- For $n \ge 4$, `diffFn n` does not attain its minimum on `compactDomain n` at any point of
`frontier (compactDomain n)`. -/
theorem not_isMinOn_compactDomain_of_mem_frontier {n : ℕ} (hn : 4 ≤ n) {x : Fin n → ℝ}
    (hx : x ∈ frontier (compactDomain n)) :
    ¬ IsMinOn (diffFn n) (compactDomain n) x := by
  intro hmin
  rw [frontier_compactDomain (by omega)] at hx
  rcases hx with ⟨hx_dom, hsum | ⟨i, hi⟩⟩
  · have h56 := five_sixth_le_diffFn_of_six_mul_le hn (mem_compactDomain_iff.mp hx_dom).1 hsum.ge
    have hle1 : diffFn n x ≤ diffFn n (fun _ ↦ 1) := hmin (ones_mem_compactDomain n)
    rw [diffFn_ones (by omega)] at hle1; linarith
  · rcases eq_or_ne x 0 with rfl | hx0
    · obtain ⟨δ, hδ_pos, hδ⟩ := exists_ray_lt_diffFn_zero (by omega : 2 ≤ n)
      obtain ⟨hdom_half, hlt_half⟩ := hδ (δ / 2) ⟨by linarith, by linarith⟩
      have hle_half : diffFn n 0 ≤ diffFn n (fun _ ↦ δ / 2) := hmin hdom_half
      linarith
    · rcases eq_or_lt_of_le (mem_compactDomain_iff.mp hx_dom).2 with hsum_eq | hsum_lt
      · have h56 :=
          five_sixth_le_diffFn_of_six_mul_le hn (mem_compactDomain_iff.mp hx_dom).1 hsum_eq.ge
        have hle1 : diffFn n x ≤ diffFn n (fun _ ↦ 1) := hmin (ones_mem_compactDomain n)
        rw [diffFn_ones (by omega)] at hle1; linarith
      · obtain ⟨t, _, ht_mem, hlt⟩ :=
          exists_basis_step_lt_of_coord_zero (by omega : 2 ≤ n) hx_dom hx0 hsum_lt hi
        have hle : diffFn n x ≤ diffFn n (x + t • Pi.single i 1) := hmin ht_mem
        linarith

/-- For $n \ge 4$, `diffFn n` attains its minimum on `compactDomain n` at an interior critical
point. -/
theorem exists_interior_critical_isMinOn {n : ℕ} (hn : 4 ≤ n) :
    ∃ x ∈ interior (compactDomain n),
      IsMinOn (diffFn n) (compactDomain n) x ∧ fderiv ℝ (diffFn n) x = 0 := by
  have hne : (compactDomain n).Nonempty := ⟨fun _ ↦ 1, ones_mem_compactDomain n⟩
  obtain ⟨x, hx_dom, hmin⟩ :=
    (isCompact_compactDomain n).exists_isMinOn hne (continuous_diffFn n).continuousOn
  have hx_int : x ∈ interior (compactDomain n) := by
    by_contra hx_not
    have hx_fr : x ∈ frontier (compactDomain n) := by
      rw [frontier, (isClosed_compactDomain n).closure_eq]
      exact ⟨hx_dom, hx_not⟩
    exact not_isMinOn_compactDomain_of_mem_frontier hn hx_fr hmin
  have hloc : IsLocalMin (diffFn n) x := by
    have hnhds : compactDomain n ∈ 𝓝 x :=
      Filter.mem_of_superset (isOpen_interior.mem_nhds hx_int) interior_subset
    exact Filter.Eventually.mono hnhds fun y hy ↦ hmin hy
  exact ⟨x, hx_int, hmin, hloc.fderiv_eq_zero⟩

end

end Papers.arxiv_2505_12178
