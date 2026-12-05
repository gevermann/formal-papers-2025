module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Al-Sulami, Hamza Fawzi, and Shengding
   Sun, "Exact algorithms for quadratic optimization over roots of unity", arXiv:2508.02006 (v1),
   https://arxiv.org/abs/2508.02006v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.Zonotope
public import Papers.arxiv_2508_02006.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Zonotope Reformulation of Quadratic Optimization over Even Roots of Unity

This module formalizes the zonotope representation of regular $m$-gons for even $m > 0$ and the
resulting binary quadratic reformulation of the generalized QUBO problem over $B_m^n$ using
$n(m/2)$ binary variables and $n$ convex total-variation inequality constraints.

## Main declarations

* `Papers.arxiv_2508_02006.zonotopeGen`, `Papers.arxiv_2508_02006.zonotopeMap`, and
  `Papers.arxiv_2508_02006.zonotopeMapReal`: the $m/2$ complex zonotope generators
  $T(e_k) = -i \sin(\pi / m) \exp((2k + 1)\pi i / m)$ and the induced $\mathbb{C}$-linear and
  $\mathbb{R}$-linear maps.
* `Papers.arxiv_2508_02006.tvBoundedHypercubeSet`, `Papers.arxiv_2508_02006.stepSignVec`, and
  `Papers.arxiv_2508_02006.mem_tvBoundedHypercubeSet_iff`: the subset of $\{-1, 1\}^p$ with
  adjacent total variation at most $2$, characterized as the signed step vectors $\pm w_k$.
* `Papers.arxiv_2508_02006.zonotopeMapReal_bijOn_rootsOfUnitySet`,
  `Papers.arxiv_2508_02006.rootsOfUnitySet_eq_image_tvBoundedHypercubeSet`, and
  `Papers.arxiv_2508_02006.rootsOfUnitySet_eq_image_zonotopeMap`: bijective identification of
  the total-variation-bounded hypercube vertices with $B_m$.
* `Papers.arxiv_2508_02006.zonotopeMapReal_image_unitCube_eq_convexHull` and
  `Papers.arxiv_2508_02006.convexHull_rootsOfUnitySet_eq_translate_zonotope`: proof that the
  regular $m$-gon $\mathrm{conv}(B_m)$ is the projection $T([-1, 1]^{m/2})$ and a translate of
  `Convex.zonotope`.
* `Papers.arxiv_2508_02006.regularPolygonVertices`,
  `Papers.arxiv_2508_02006.realInterleavedMatrix`,
  `Papers.arxiv_2508_02006.zonotopeProjMatrix`,
  `Papers.arxiv_2508_02006.zonotopeBlockProjMatrix`,
  `Papers.arxiv_2508_02006.zonotopeReformMatrix`,
  `Papers.arxiv_2508_02006.zonotopeReformMatrixFlat`,
  `Papers.arxiv_2508_02006.zonotopeFeasibleSet`, and
  `Papers.arxiv_2508_02006.zonotopeFeasibleSetFlat`: real-plane lift and Kronecker-block
  matrices $Q_R$, $A$, $I_n \otimes A$, and $\tilde{Q} = (I_n \otimes A)^T Q_R (I_n \otimes A)$.
* `Papers.arxiv_2508_02006.genQuboOptVal_eq_zonotopeReform`,
  `Papers.arxiv_2508_02006.genQuboOptVal_eq_zonotopeReformFlat`,
  `Papers.arxiv_2508_02006.isGreatest_zonotopeReformFlat`, and
  `Papers.arxiv_2508_02006.isGreatest_hermitianQuadForm_zonotopeReformFlat`: exactness and
  maximum attainment of the zonotope reformulation for even $m > 0$, together with symmetry of
  $\tilde{Q}$ and maximum attainment of the complex quadratic form $z^* Q z$ (`ComplexOrder`) when
  $Q$ is Hermitian.
* `Papers.arxiv_2508_02006.fig_zonotope_eight_discrepancy`: counterexample and repair for the
  $m = 8$ vertex `(o4)` label in Figure `fig:zonotope`.

## Source correspondence

Read against `draft.tex` (`arXiv:2508.02006v1`):

* Section 2.2 and Section 4.2 (regular $m$-gon as a zonotope):
  `zonotopeMapReal_image_unitCube_eq_convexHull`,
  `convexHull_rootsOfUnitySet_eq_translate_zonotope`.
* Section 4.2:
  `zonotopeGen`, `zonotopeMap`, `zonotopeMapReal`, `tvBoundedHypercubeSet`, `stepSignVec`,
  `mem_tvBoundedHypercubeSet_iff`, `sum_exp_odd_pi_div_left`, `sum_exp_odd_pi_div_right`,
  `zonotopeMapReal_stepSignVec`, `zonotopeMapReal_neg_stepSignVec`,
  `zonotopeMapReal_bijOn_rootsOfUnitySet`, `rootsOfUnitySet_eq_image_tvBoundedHypercubeSet`,
  `rootsOfUnitySet_eq_image_zonotopeMap`.
* Section 4.2:
  `regularPolygonVertices`, `realInterleavedMatrix`, `zonotopeProjMatrix`,
  `zonotopeBlockProjMatrix`, `zonotopeReformMatrix`, `zonotopeReformMatrixFlat`,
  `zonotopeFeasibleSet`, `zonotopeFeasibleSetFlat`, `genQuboOptVal_eq_zonotopeReform`,
  `genQuboOptVal_eq_zonotopeReformFlat`, `isGreatest_zonotopeReformFlat`,
  `isGreatest_hermitianQuadForm_zonotopeReformFlat`.
* Section 4.2: concrete $m = 6$ vertex, $m = 6, n = 2$ non-diagonal
  Hermitian witnesses, and `fig_zonotope_eight_discrepancy`.

## Formalization Notes

In `draft.tex` (`arXiv:2508.02006v1`, Figure `\label{fig:zonotope}`,
$m = 8$ octagon), vertex `(o4)` (`-1`) is labeled `$T(-1,-1,1,-1)$`. The vector `![-1, -1, 1, -1]`
has adjacent total variation `4 > 2` (outside `tvBoundedHypercubeSet 4`) and does not map to `-1`
(nor into `rootsOfUnitySet 8`) under `zonotopeMapReal 8`; the intended feasible preimage of `-1` is
`![-1, -1, -1, -1]`. See `fig_zonotope_eight_discrepancy` and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2508_02006

open scoped ComplexOrder Matrix

/-! ### Zonotope generators and linear maps -/

section ZonotopeMap

/-- The $k$-th complex zonotope generator
$-i \sin(\pi / m) \exp((2k + 1)\pi i / m)$ for `k : Fin (m / 2)`. -/
noncomputable def zonotopeGen (m : ℕ) (k : Fin (m / 2)) : ℂ :=
  -Complex.I * Real.sin (Real.pi / m) *
    Complex.exp ((2 * (k : ℕ) + 1 : ℂ) * Real.pi * Complex.I / m)

/-- Definitional unfolding of `zonotopeGen`. -/
theorem zonotopeGen_def (m : ℕ) (k : Fin (m / 2)) :
    zonotopeGen m k =
      -Complex.I * Real.sin (Real.pi / m) *
        Complex.exp ((2 * (k : ℕ) + 1 : ℂ) * Real.pi * Complex.I / m) := rfl

private lemma exp_odd_pi_div_eq (m : ℕ) (k : ℕ) :
    Complex.exp ((2 * (k : ℕ) + 1 : ℂ) * Real.pi * Complex.I / m) =
      Complex.exp (((2 * (k : ℕ) + 1 : ℝ) * Real.pi / m : ℝ) * Complex.I) := by
  congr 1
  push_cast
  ring

/-- Real part of `zonotopeGen m k`:
$\mathrm{Re}(T(e_k)) = \sin(\pi / m)\sin((2k + 1)\pi / m)$. -/
theorem zonotopeGen_re (m : ℕ) (k : Fin (m / 2)) :
    (zonotopeGen m k).re =
      Real.sin (Real.pi / m) * Real.sin ((2 * (k : ℕ) + 1 : ℝ) * Real.pi / m) := by
  rw [zonotopeGen, exp_odd_pi_div_eq, Complex.exp_ofReal_mul_I]
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im]
  ring

/-- Imaginary part of `zonotopeGen m k`:
$\mathrm{Im}(T(e_k)) = -\sin(\pi / m)\cos((2k + 1)\pi / m)$. -/
theorem zonotopeGen_im (m : ℕ) (k : Fin (m / 2)) :
    (zonotopeGen m k).im =
      -Real.sin (Real.pi / m) * Real.cos ((2 * (k : ℕ) + 1 : ℝ) * Real.pi / m) := by
  rw [zonotopeGen, exp_odd_pi_div_eq, Complex.exp_ofReal_mul_I]
  simp only [Complex.mul_im, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im]
  ring

/-- The $\mathbb{C}$-linear zonotope projection map $T : \mathbb{C}^{m/2} \to \mathbb{C}$ sending
$v \mapsto \sum_k v_k T(e_k)$. -/
noncomputable def zonotopeMap (m : ℕ) : (Fin (m / 2) → ℂ) →ₗ[ℂ] ℂ where
  toFun v := ∑ k : Fin (m / 2), v k * zonotopeGen m k
  map_add' u v := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

@[simp]
theorem zonotopeMap_apply (m : ℕ) (v : Fin (m / 2) → ℂ) :
    zonotopeMap m v = ∑ k : Fin (m / 2), v k * zonotopeGen m k := rfl

/-- Evaluating `zonotopeMap m` on the `k`-th standard basis vector yields `zonotopeGen m k`. -/
theorem zonotopeMap_single (m : ℕ) (k : Fin (m / 2)) :
    zonotopeMap m (Pi.single k 1) = zonotopeGen m k := by
  rw [zonotopeMap_apply, Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

/-- The $\mathbb{R}$-linear zonotope projection map $T : \mathbb{R}^{m/2} \to \mathbb{C}$ sending
$x \mapsto \sum_k x_k T(e_k)$. -/
noncomputable def zonotopeMapReal (m : ℕ) : (Fin (m / 2) → ℝ) →ₗ[ℝ] ℂ where
  toFun x := ∑ k : Fin (m / 2), (x k : ℂ) * zonotopeGen m k
  map_add' x y := by
    simp only [Pi.add_apply, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Complex.real_smul,
      Complex.ofReal_mul, Finset.mul_sum, mul_assoc]

@[simp]
theorem zonotopeMapReal_apply (m : ℕ) (x : Fin (m / 2) → ℝ) :
    zonotopeMapReal m x = ∑ k : Fin (m / 2), (x k : ℂ) * zonotopeGen m k := rfl

/-- Compatibility of `zonotopeMapReal` and `zonotopeMap` on real vectors cast to `ℂ`. -/
theorem zonotopeMap_ofReal (m : ℕ) (x : Fin (m / 2) → ℝ) :
    zonotopeMap m (fun k ↦ (x k : ℂ)) = zonotopeMapReal m x := rfl

end ZonotopeMap

/-! ### Total-variation-bounded hypercube vertices and step sign vectors -/

section TvBoundedHypercube

/-- The set of binary sign vectors $\varepsilon \in \{-1, 1\}^p$ whose adjacent total variation
$\sum_{j=0}^{p-2} |\varepsilon_j - \varepsilon_{j+1}|$ is at most $2$. -/
def tvBoundedHypercubeSet (p : ℕ) : Set (Fin p → ℝ) :=
  {ε | (∀ j, ε j = -1 ∨ ε j = 1) ∧
    ∑ j : Fin (p - 1), |ε ⟨j.val, by omega⟩ - ε ⟨j.val + 1, by omega⟩| ≤ 2}

/-- Definitional unfolding of `tvBoundedHypercubeSet`. -/
theorem tvBoundedHypercubeSet_def (p : ℕ) :
    tvBoundedHypercubeSet p =
      {ε | (∀ j, ε j = -1 ∨ ε j = 1) ∧
        ∑ j : Fin (p - 1), |ε ⟨j.val, by omega⟩ - ε ⟨j.val + 1, by omega⟩| ≤ 2} := rfl

/-- The step sign vector $w_{k+1} \in \{-1, 1\}^p$ having $-1$ in indices $0, \dots, k$ and
$+1$ in indices $k + 1, \dots, p - 1$. -/
def stepSignVec (p : ℕ) (k : Fin p) : Fin p → ℝ :=
  fun j ↦ if j.val ≤ k.val then -1 else 1

@[simp]
theorem stepSignVec_apply (p : ℕ) (k j : Fin p) :
    stepSignVec p k j = if j.val ≤ k.val then -1 else 1 := rfl

private lemma stepSignVec_mem_signs (p : ℕ) (k : Fin p) (j : Fin p) :
    stepSignVec p k j = -1 ∨ stepSignVec p k j = 1 := by
  simp only [stepSignVec_apply]
  split_ifs <;> simp

private lemma neg_mem_tvBoundedHypercubeSet {p : ℕ} {ε : Fin p → ℝ}
    (hε : ε ∈ tvBoundedHypercubeSet p) : -ε ∈ tvBoundedHypercubeSet p := by
  refine ⟨fun j ↦ ?_, ?_⟩
  · rcases hε.1 j with h | h <;> simp [h]
  · have hsum :
        (∑ j : Fin (p - 1), |(-ε) ⟨j.val, by omega⟩ - (-ε) ⟨j.val + 1, by omega⟩|) =
        ∑ j : Fin (p - 1), |ε ⟨j.val, by omega⟩ - ε ⟨j.val + 1, by omega⟩| := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Pi.neg_apply]
      rw [show -ε ⟨j.val, by omega⟩ - -ε ⟨j.val + 1, by omega⟩ =
        -(ε ⟨j.val, by omega⟩ - ε ⟨j.val + 1, by omega⟩) by ring, abs_neg]
    rw [hsum]
    exact hε.2

private lemma stepSignVec_mem_tvBoundedHypercubeSet (p : ℕ) (k : Fin p) :
    stepSignVec p k ∈ tvBoundedHypercubeSet p := by
  refine ⟨stepSignVec_mem_signs p k, ?_⟩
  by_cases hlast : k.val < p - 1
  · let k₀ : Fin (p - 1) := ⟨k.val, hlast⟩
    rw [Finset.sum_eq_single k₀]
    · simp [k₀, stepSignVec]
      norm_num
    · intro j _ hjk
      have hne : j.val ≠ k.val := fun h ↦ hjk (Fin.ext h)
      simp only [stepSignVec_apply]
      by_cases hlt : j.val < k.val
      · have h1 : j.val ≤ k.val := Nat.le_of_lt hlt
        have h2 : j.val + 1 ≤ k.val := hlt
        simp [h1, h2]
      · have h1 : ¬ j.val ≤ k.val := by omega
        have h2 : ¬ j.val + 1 ≤ k.val := by omega
        simp [h1, h2]
    · intro hk₀
      exact (hk₀ (Finset.mem_univ k₀)).elim
  · have hzero :
        (∑ j : Fin (p - 1),
          |stepSignVec p k ⟨j.val, by omega⟩ - stepSignVec p k ⟨j.val + 1, by omega⟩|) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have h1 : j.val ≤ k.val := by omega
      have h2 : j.val + 1 ≤ k.val := by omega
      simp [stepSignVec_apply, h1, h2]
    rw [hzero]
    norm_num

private lemma sign_diff_eq_zero_or_two {a b : ℝ} (ha : a = -1 ∨ a = 1) (hb : b = -1 ∨ b = 1) :
    (a = b ∧ |a - b| = 0) ∨ (a ≠ b ∧ |a - b| = 2) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · left; exact ⟨rfl, by norm_num⟩
  · right; exact ⟨by norm_num, by norm_num⟩
  · right; exact ⟨by norm_num, by norm_num⟩
  · left; exact ⟨rfl, by norm_num⟩

private lemma eq_stepSignVec_of_first_neg_one {p : ℕ} (hp : 0 < p) {ε : Fin p → ℝ}
    (hε : ε ∈ tvBoundedHypercubeSet p) (h0 : ε ⟨0, hp⟩ = -1) :
    ∃ k : Fin p, ε = stepSignVec p k := by
  let S : Finset (Fin (p - 1)) :=
    Finset.univ.filter fun j : Fin (p - 1) ↦
      ε ⟨j.val, by omega⟩ ≠ ε ⟨j.val + 1, by omega⟩
  have hsum_eq :
      (∑ j : Fin (p - 1), |ε ⟨j.val, by omega⟩ - ε ⟨j.val + 1, by omega⟩|) =
        2 * (S.card : ℝ) := by
    have hterm : ∀ j : Fin (p - 1),
        |ε ⟨j.val, by omega⟩ - ε ⟨j.val + 1, by omega⟩| = if j ∈ S then (2 : ℝ) else 0 := by
      intro j
      rcases sign_diff_eq_zero_or_two (hε.1 ⟨j.val, by omega⟩) (hε.1 ⟨j.val + 1, by omega⟩)
        with ⟨heq, _⟩ | ⟨hne, habs⟩
      · simp [S, heq]
      · simp [S, hne, habs]
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    ring
  have hcard_le : S.card ≤ 1 := by
    have h2 : (2 : ℝ) * (S.card : ℝ) ≤ 2 := hsum_eq ▸ hε.2
    have hnat : (S.card : ℝ) ≤ 1 := by linarith
    exact_mod_cast hnat
  have hconst_le : ∀ (a b : ℕ) (hb : b < p) (_hab : a ≤ b),
      (∀ t : Fin (p - 1), a ≤ t.val → t.val < b → t ∉ S) →
      ε ⟨a, by omega⟩ = ε ⟨b, hb⟩ := by
    intro a b hb hab hno
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0
      rfl
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · rfl
      · have hb' : b < p := by omega
        have h1 : ε ⟨a, by omega⟩ = ε ⟨b, hb'⟩ :=
          ih hb' (by omega) fun t ht1 ht2 ↦ hno t ht1 (by omega)
        let t₀ : Fin (p - 1) := ⟨b, by omega⟩
        have htnot : t₀ ∉ S :=
          hno t₀ (show a ≤ b by omega) (show b < b + 1 by omega)
        have h2 : ε ⟨b, hb'⟩ = ε ⟨b + 1, hb⟩ := by
          have hmem := Finset.mem_filter.not.mp htnot
          push Not at hmem
          exact hmem (Finset.mem_univ t₀)
        exact h1.trans h2
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard_le with hcard0 | hcard1
  · refine ⟨⟨p - 1, by omega⟩, funext fun j ↦ ?_⟩
    have hjle : j.val ≤ p - 1 := by omega
    simp only [stepSignVec_apply, hjle, ↓reduceIte]
    have hSempty : S = ∅ := Finset.card_eq_zero.mp hcard0
    rw [← h0]
    exact (hconst_le 0 j.val j.isLt (Nat.zero_le _) fun t _ _ ↦ by simp [hSempty]).symm
  · obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp hcard1
    have hk₀_mem : k₀ ∈ S := by rw [hk₀]; exact Finset.mem_singleton_self k₀
    have hk₀_ne : ε ⟨k₀.val, by omega⟩ ≠ ε ⟨k₀.val + 1, by omega⟩ :=
      (Finset.mem_filter.mp hk₀_mem).2
    have hleft : ∀ j : Fin p, j.val ≤ k₀.val → ε j = -1 := by
      intro j hj
      rw [← h0]
      refine (hconst_le 0 j.val j.isLt (Nat.zero_le _) fun t _ ht ↦ ?_).symm
      rw [hk₀, Finset.mem_singleton]
      rintro rfl
      omega
    have hfirst_pos : ε ⟨k₀.val + 1, by omega⟩ = 1 := by
      have hk_neg : ε ⟨k₀.val, by omega⟩ = -1 := hleft ⟨k₀.val, by omega⟩ le_rfl
      rcases hε.1 ⟨k₀.val + 1, by omega⟩ with h | h
      · exact (hk₀_ne (hk_neg.trans h.symm)).elim
      · exact h
    refine ⟨⟨k₀.val, by omega⟩, funext fun j ↦ ?_⟩
    simp only [stepSignVec_apply]
    split_ifs with hj
    · exact hleft j hj
    · rw [← hfirst_pos]
      refine (hconst_le (k₀.val + 1) j.val j.isLt (by omega) fun t ht _ ↦ ?_).symm
      rw [hk₀, Finset.mem_singleton]
      rintro rfl
      omega

/-- Characterization of `tvBoundedHypercubeSet p` for `0 < p`: a sign vector in `{-1, 1}^p` has
adjacent total variation at most `2` if and only if it is `± stepSignVec p k` for some `k`. -/
theorem mem_tvBoundedHypercubeSet_iff {p : ℕ} (hp : 0 < p) {ε : Fin p → ℝ} :
    ε ∈ tvBoundedHypercubeSet p ↔ ∃ k : Fin p, ε = stepSignVec p k ∨ ε = -stepSignVec p k := by
  constructor
  · intro hε
    rcases hε.1 ⟨0, hp⟩ with hneg | hpos
    · obtain ⟨k, rfl⟩ := eq_stepSignVec_of_first_neg_one hp hε hneg
      exact ⟨k, Or.inl rfl⟩
    · have hneg' : (-ε) ⟨0, hp⟩ = -1 := by simp [hpos]
      obtain ⟨k, hk⟩ := eq_stepSignVec_of_first_neg_one hp (neg_mem_tvBoundedHypercubeSet hε) hneg'
      refine ⟨k, Or.inr ?_⟩
      simpa using congrArg Neg.neg hk
  · rintro ⟨k, rfl | rfl⟩
    · exact stepSignVec_mem_tvBoundedHypercubeSet p k
    · exact neg_mem_tvBoundedHypercubeSet (stepSignVec_mem_tvBoundedHypercubeSet p k)

/-- For `0 < p`, `tvBoundedHypercubeSet p` is finite. -/
theorem tvBoundedHypercubeSet_finite {p : ℕ} (hp : 0 < p) :
    (tvBoundedHypercubeSet p).Finite := by
  have hsub : tvBoundedHypercubeSet p ⊆
      (Set.range (stepSignVec p)) ∪ (Set.range fun k ↦ -stepSignVec p k) := by
    intro ε hε
    obtain ⟨k, rfl | rfl⟩ := (mem_tvBoundedHypercubeSet_iff hp).mp hε
    · exact Or.inl ⟨k, rfl⟩
    · exact Or.inr ⟨k, rfl⟩
  exact ((Set.finite_range _).union (Set.finite_range _)).subset hsub

/-- For `0 < p`, `tvBoundedHypercubeSet p` is nonempty. -/
theorem tvBoundedHypercubeSet_nonempty {p : ℕ} (hp : 0 < p) :
    (tvBoundedHypercubeSet p).Nonempty :=
  ⟨stepSignVec p ⟨0, hp⟩, stepSignVec_mem_tvBoundedHypercubeSet p ⟨0, hp⟩⟩

end TvBoundedHypercube

/-! ### Trigonometric sum identities and the zonotope-map bijection (`B_m = T(S)`) -/

section ZonotopeBijection

private lemma two_I_mul_sin_eq_exp_sub (x : ℝ) :
    2 * Complex.I * (Real.sin x : ℂ) =
      Complex.exp ((x : ℂ) * Complex.I) - Complex.exp (-(x : ℂ) * Complex.I) := by
  rw [Complex.ofReal_sin, Complex.sin]
  have h2 : (-(x : ℂ) * Complex.I) = -((x : ℂ) * Complex.I) := by ring
  rw [h2]
  field_simp [Complex.I_ne_zero]
  rw [Complex.I_sq]
  ring

private lemma sin_pi_div_pos {m : ℕ} (hm : 0 < m) (heven : Even m) :
    0 < Real.sin (Real.pi / m) := by
  obtain ⟨r, hr⟩ := heven
  have hm2 : 2 ≤ m := by omega
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact div_pos Real.pi_pos (by exact_mod_cast hm)
  · have hm_ge : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have h1 : (1 : ℝ) < (m : ℝ) := by linarith
    exact (div_lt_iff₀ (by linarith : (0 : ℝ) < m)).mpr (by nlinarith [Real.pi_pos])

private lemma sum_exp_odd_pi_div_mul (m k : ℕ) :
    (2 * Complex.I * (Real.sin (Real.pi / m) : ℂ)) *
        (∑ j ∈ Finset.range k, Complex.exp ((2 * (j : ℕ) + 1 : ℂ) * Real.pi * Complex.I / m)) =
      Complex.exp (2 * Complex.I * (k : ℂ) * Real.pi / m) - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hstep :
        (2 * Complex.I * (Real.sin (Real.pi / m) : ℂ)) *
            Complex.exp ((2 * (k : ℕ) + 1 : ℂ) * Real.pi * Complex.I / m) =
          Complex.exp (2 * Complex.I * ((k + 1 : ℕ) : ℂ) * Real.pi / m) -
            Complex.exp (2 * Complex.I * (k : ℂ) * Real.pi / m) := by
      rw [two_I_mul_sin_eq_exp_sub (Real.pi / m), sub_mul, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      · congr 1
        push_cast
        ring
      · congr 1
        push_cast
        ring
    rw [hstep]
    ring

/-- Left geometric-series trigonometric identity:
$\sum_{j=0}^{k-1} \exp((2j + 1)\pi i / m) = (\exp(2ik\pi / m) - 1) / (2i\sin(\pi / m))$. -/
theorem sum_exp_odd_pi_div_left {m : ℕ} (hm : 0 < m) (heven : Even m) (k : ℕ) :
    (∑ j ∈ Finset.range k, Complex.exp ((2 * (j : ℕ) + 1 : ℂ) * Real.pi * Complex.I / m)) =
      (Complex.exp (2 * Complex.I * (k : ℂ) * Real.pi / m) - 1) /
        (2 * Complex.I * Real.sin (Real.pi / m)) := by
  have hsin_ne : (Real.sin (Real.pi / m) : ℂ) ≠ 0 := by
    exact_mod_cast (sin_pi_div_pos hm heven).ne'
  have hden : 2 * Complex.I * (Real.sin (Real.pi / m) : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hsin_ne
  exact eq_div_of_mul_eq hden (by rw [mul_comm]; exact sum_exp_odd_pi_div_mul m k)

/-- Right geometric-series trigonometric identity: for $k \le m / 2$,
$\sum_{j=k}^{m/2 - 1} \exp((2j + 1)\pi i / m) = -(\exp(2ik\pi / m) + 1) / (2i\sin(\pi / m))$. -/
theorem sum_exp_odd_pi_div_right {m : ℕ} (hm : 0 < m) (heven : Even m) {k : ℕ}
    (hk : k ≤ m / 2) :
    (∑ j ∈ Finset.Ico k (m / 2), Complex.exp ((2 * (j : ℕ) + 1 : ℂ) * Real.pi * Complex.I / m)) =
      -(Complex.exp (2 * Complex.I * (k : ℂ) * Real.pi / m) + 1) /
        (2 * Complex.I * Real.sin (Real.pi / m)) := by
  have hsplit := Finset.sum_range_add_sum_Ico
    (fun j : ℕ ↦ Complex.exp ((2 * (j : ℕ) + 1 : ℂ) * Real.pi * Complex.I / m)) hk
  have hfull :
      Complex.exp (2 * Complex.I * ((m / 2 : ℕ) : ℂ) * Real.pi / m) = -1 := by
    have h2 : 2 * (m / 2) = m := Nat.mul_div_cancel' (even_iff_two_dvd.mp heven)
    have h2c : (2 : ℂ) * ((m / 2 : ℕ) : ℂ) = (m : ℂ) := by exact_mod_cast h2
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hexp : 2 * Complex.I * ((m / 2 : ℕ) : ℂ) * Real.pi / m = Real.pi * Complex.I := by
      calc 2 * Complex.I * ((m / 2 : ℕ) : ℂ) * Real.pi / m
          = (2 * ((m / 2 : ℕ) : ℂ)) * (Real.pi * Complex.I) / m := by ring
        _ = (m : ℂ) * (Real.pi * Complex.I) / m := by rw [h2c]
        _ = Real.pi * Complex.I := mul_div_cancel_left₀ _ hm_ne
    rw [hexp, Complex.exp_pi_mul_I]
  have hsum_full := sum_exp_odd_pi_div_left hm heven (m / 2)
  rw [hfull] at hsum_full
  have hsum_left := sum_exp_odd_pi_div_left hm heven k
  have hsub :
      (∑ j ∈ Finset.Ico k (m / 2),
        Complex.exp ((2 * (j : ℕ) + 1 : ℂ) * Real.pi * Complex.I / m)) =
      (∑ j ∈ Finset.range (m / 2),
        Complex.exp ((2 * (j : ℕ) + 1 : ℂ) * Real.pi * Complex.I / m)) -
      (∑ j ∈ Finset.range k,
        Complex.exp ((2 * (j : ℕ) + 1 : ℂ) * Real.pi * Complex.I / m)) := by
    exact eq_sub_of_add_eq' hsplit
  rw [hsub, hsum_full, hsum_left]
  ring

/-- Image of a step sign vector under `zonotopeMapReal`:
$T(w_{k+1}) = \exp(2i(k + 1)\pi / m)$ for even $m > 0$ and `k : Fin (m / 2)`. -/
theorem zonotopeMapReal_stepSignVec {m : ℕ} (hm : 0 < m) (heven : Even m) (k : Fin (m / 2)) :
    zonotopeMapReal m (stepSignVec (m / 2) k) =
      Complex.exp (2 * Complex.I * (k.val + 1 : ℂ) * Real.pi / m) := by
  let f : ℕ → ℂ := fun j ↦ Complex.exp ((2 * (j : ℕ) + 1 : ℂ) * Real.pi * Complex.I / m)
  have hmap :
      zonotopeMapReal m (stepSignVec (m / 2) k) =
        (-Complex.I * Real.sin (Real.pi / m)) *
          (-(∑ j ∈ Finset.range (k.val + 1), f j) + ∑ j ∈ Finset.Ico (k.val + 1) (m / 2), f j) := by
    rw [zonotopeMapReal_apply]
    have hfactor :
        (∑ j : Fin (m / 2), (stepSignVec (m / 2) k j : ℂ) * zonotopeGen m j) =
          (-Complex.I * Real.sin (Real.pi / m)) *
            ∑ j : Fin (m / 2), (stepSignVec (m / 2) k j : ℂ) * f j.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [zonotopeGen, f]
      ring
    rw [hfactor]
    congr 1
    simp_rw [stepSignVec_apply, apply_ite Complex.ofReal, Complex.ofReal_neg, Complex.ofReal_one]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (if j ≤ k.val then (-1 : ℂ) else 1) * f j)]
    have hk_le : k.val + 1 ≤ m / 2 := k.isLt
    rw [← Finset.sum_range_add_sum_Ico _ hk_le]
    congr 1
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ k.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp [hjle]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjgt : ¬ j ≤ k.val := by
        have := (Finset.mem_Ico.mp hj).1
        omega
      simp [hjgt]
  rw [hmap]
  have hleft := sum_exp_odd_pi_div_left hm heven (k.val + 1)
  have hright := sum_exp_odd_pi_div_right hm heven (k := k.val + 1) k.isLt
  simp only [f] at hleft hright ⊢
  have hkcast : ((k.val + 1 : ℕ) : ℂ) = (k.val : ℂ) + 1 := Nat.cast_add_one k.val
  rw [hkcast] at hleft hright
  rw [hleft, hright]
  have hs : (Real.sin (Real.pi / m) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sin_pi_div_pos hm heven).ne'
  set s : ℂ := (Real.sin (Real.pi / m) : ℂ)
  field_simp [Complex.I_ne_zero, hs]
  ring

/-- Image of a negated step sign vector under `zonotopeMapReal`:
$T(-w_{k+1}) = -\exp(2i(k + 1)\pi / m) = \exp(2i(k + 1 + m/2)\pi / m)$. -/
theorem zonotopeMapReal_neg_stepSignVec {m : ℕ} (hm : 0 < m) (heven : Even m) (k : Fin (m / 2)) :
    zonotopeMapReal m (-stepSignVec (m / 2) k) =
      Complex.exp (2 * Complex.I * (k.val + 1 + (m / 2 : ℕ) : ℂ) * Real.pi / m) := by
  rw [map_neg, zonotopeMapReal_stepSignVec hm heven k]
  have h2 : 2 * (m / 2) = m := Nat.mul_div_cancel' (even_iff_two_dvd.mp heven)
  have h2c : (2 : ℂ) * ((m / 2 : ℕ) : ℂ) = (m : ℂ) := by exact_mod_cast h2
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hexp :
      2 * Complex.I * (k.val + 1 + (m / 2 : ℕ) : ℂ) * Real.pi / m =
        2 * Complex.I * (k.val + 1 : ℂ) * Real.pi / m + Real.pi * Complex.I := by
    calc 2 * Complex.I * (k.val + 1 + (m / 2 : ℕ) : ℂ) * Real.pi / m
        = 2 * Complex.I * (k.val + 1 : ℂ) * Real.pi / m +
            (2 * ((m / 2 : ℕ) : ℂ)) * (Real.pi * Complex.I) / m := by ring
      _ = 2 * Complex.I * (k.val + 1 : ℂ) * Real.pi / m +
            (m : ℂ) * (Real.pi * Complex.I) / m := by rw [h2c]
      _ = 2 * Complex.I * (k.val + 1 : ℂ) * Real.pi / m + Real.pi * Complex.I := by
            rw [mul_div_cancel_left₀ _ hm_ne]
  rw [hexp, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

private lemma exp_two_I_nat_eq_primitiveRoot_pow (m r : ℕ) :
    Complex.exp (2 * Complex.I * (r : ℂ) * Real.pi / m) = primitiveRoot m ^ r := by
  rw [primitiveRoot_pow_eq_exp]
  congr 1
  ring

private lemma stepSignVec_eq_iff {p : ℕ} {k₁ k₂ : Fin p} :
    stepSignVec p k₁ = stepSignVec p k₂ ↔ k₁ = k₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hval := congrFun h k₂
    have hnot : ¬ k₂.val ≤ k₁.val := by omega
    simp [stepSignVec_apply, hnot] at hval
    norm_num at hval
  · have hval := congrFun h k₁
    have hnot : ¬ k₁.val ≤ k₂.val := by omega
    simp [stepSignVec_apply, hnot] at hval
    norm_num at hval

private lemma stepSignVec_ne_neg_stepSignVec {p : ℕ} (hp : 0 < p) (k₁ k₂ : Fin p) :
    stepSignVec p k₁ ≠ -stepSignVec p k₂ := by
  intro h
  have hval := congrFun h ⟨0, hp⟩
  simp [stepSignVec_apply] at hval
  norm_num at hval

/-- `zonotopeMapReal m` restricts to a bijection from `tvBoundedHypercubeSet (m / 2)` onto
`rootsOfUnitySet m` for even `m > 0`. -/
theorem zonotopeMapReal_bijOn_rootsOfUnitySet {m : ℕ} (hm : 0 < m) (heven : Even m) :
    Set.BijOn (zonotopeMapReal m) (tvBoundedHypercubeSet (m / 2)) (rootsOfUnitySet m) := by
  have hm2 : 2 * (m / 2) = m := Nat.mul_div_cancel' (even_iff_two_dvd.mp heven)
  have hp : 0 < m / 2 := by omega
  have hmaps : Set.MapsTo (zonotopeMapReal m) (tvBoundedHypercubeSet (m / 2))
      (rootsOfUnitySet m) := by
    intro ε hε
    obtain ⟨k, rfl | rfl⟩ := (mem_tvBoundedHypercubeSet_iff hp).mp hε
    · rw [zonotopeMapReal_stepSignVec hm heven k]
      have hcast : (k.val + 1 : ℂ) = ((k.val + 1 : ℕ) : ℂ) := by push_cast; rfl
      rw [hcast, exp_two_I_nat_eq_primitiveRoot_pow]
      exact primitiveRoot_pow_mem_rootsOfUnitySet hm (k.val + 1)
    · rw [zonotopeMapReal_neg_stepSignVec hm heven k]
      have hcast : (k.val + 1 + (m / 2 : ℕ) : ℂ) = ((k.val + 1 + m / 2 : ℕ) : ℂ) := by
        push_cast; rfl
      rw [hcast, exp_two_I_nat_eq_primitiveRoot_pow]
      exact primitiveRoot_pow_mem_rootsOfUnitySet hm (k.val + 1 + m / 2)
  have hinj : Set.InjOn (zonotopeMapReal m) (tvBoundedHypercubeSet (m / 2)) := by
    intro ε₁ hε₁ ε₂ hε₂ heq
    obtain ⟨k₁, rfl | rfl⟩ := (mem_tvBoundedHypercubeSet_iff hp).mp hε₁ <;>
      obtain ⟨k₂, rfl | rfl⟩ := (mem_tvBoundedHypercubeSet_iff hp).mp hε₂
    · rw [zonotopeMapReal_stepSignVec hm heven k₁, zonotopeMapReal_stepSignVec hm heven k₂] at heq
      have h1 : (k₁.val + 1 : ℂ) = ((k₁.val + 1 : ℕ) : ℂ) := by push_cast; rfl
      have h2 : (k₂.val + 1 : ℂ) = ((k₂.val + 1 : ℕ) : ℂ) := by push_cast; rfl
      rw [h1, h2, exp_two_I_nat_eq_primitiveRoot_pow, exp_two_I_nat_eq_primitiveRoot_pow] at heq
      have hf := @primitiveRoot_pow_injective_fin m hm
        ⟨k₁.val + 1, by omega⟩ ⟨k₂.val + 1, by omega⟩ heq
      have hval : k₁.val + 1 = k₂.val + 1 := congrArg Fin.val hf
      have hk : k₁ = k₂ := Fin.ext (by omega)
      rw [hk]
    · rw [zonotopeMapReal_stepSignVec hm heven k₁,
        zonotopeMapReal_neg_stepSignVec hm heven k₂] at heq
      have h1 : (k₁.val + 1 : ℂ) = ((k₁.val + 1 : ℕ) : ℂ) := by push_cast; rfl
      have h2 : (k₂.val + 1 + (m / 2 : ℕ) : ℂ) = ((k₂.val + 1 + m / 2 : ℕ) : ℂ) := by
        push_cast; rfl
      rw [h1, h2, exp_two_I_nat_eq_primitiveRoot_pow, exp_two_I_nat_eq_primitiveRoot_pow,
        ← primitiveRoot_pow_mod hm (k₂.val + 1 + m / 2)] at heq
      have hf := @primitiveRoot_pow_injective_fin m hm
        ⟨k₁.val + 1, by omega⟩ ⟨(k₂.val + 1 + m / 2) % m, Nat.mod_lt _ hm⟩ heq
      have hval : k₁.val + 1 = (k₂.val + 1 + m / 2) % m := congrArg Fin.val hf
      have hmod : (k₂.val + 1 + m / 2) % m =
          if k₂.val + 1 < m / 2 then k₂.val + 1 + m / 2 else 0 := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt (by omega)
        · have : k₂.val + 1 + m / 2 = m := by omega
          rw [this, Nat.mod_self]
      rw [hmod] at hval
      split_ifs at hval
      omega
    · rw [zonotopeMapReal_neg_stepSignVec hm heven k₁,
        zonotopeMapReal_stepSignVec hm heven k₂] at heq
      have h1 : (k₁.val + 1 + (m / 2 : ℕ) : ℂ) = ((k₁.val + 1 + m / 2 : ℕ) : ℂ) := by
        push_cast; rfl
      have h2 : (k₂.val + 1 : ℂ) = ((k₂.val + 1 : ℕ) : ℂ) := by push_cast; rfl
      rw [h1, h2, exp_two_I_nat_eq_primitiveRoot_pow, exp_two_I_nat_eq_primitiveRoot_pow,
        ← primitiveRoot_pow_mod hm (k₁.val + 1 + m / 2)] at heq
      have hf := @primitiveRoot_pow_injective_fin m hm
        ⟨(k₁.val + 1 + m / 2) % m, Nat.mod_lt _ hm⟩ ⟨k₂.val + 1, by omega⟩ heq
      have hval : (k₁.val + 1 + m / 2) % m = k₂.val + 1 := congrArg Fin.val hf
      have hmod : (k₁.val + 1 + m / 2) % m =
          if k₁.val + 1 < m / 2 then k₁.val + 1 + m / 2 else 0 := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt (by omega)
        · have : k₁.val + 1 + m / 2 = m := by omega
          rw [this, Nat.mod_self]
      rw [hmod] at hval
      split_ifs at hval
      omega
    · rw [zonotopeMapReal_neg_stepSignVec hm heven k₁,
        zonotopeMapReal_neg_stepSignVec hm heven k₂] at heq
      have h1 : (k₁.val + 1 + (m / 2 : ℕ) : ℂ) = ((k₁.val + 1 + m / 2 : ℕ) : ℂ) := by
        push_cast; rfl
      have h2 : (k₂.val + 1 + (m / 2 : ℕ) : ℂ) = ((k₂.val + 1 + m / 2 : ℕ) : ℂ) := by
        push_cast; rfl
      rw [h1, h2, exp_two_I_nat_eq_primitiveRoot_pow, exp_two_I_nat_eq_primitiveRoot_pow,
        ← primitiveRoot_pow_mod hm (k₁.val + 1 + m / 2),
        ← primitiveRoot_pow_mod hm (k₂.val + 1 + m / 2)] at heq
      have hf := @primitiveRoot_pow_injective_fin m hm
        ⟨(k₁.val + 1 + m / 2) % m, Nat.mod_lt _ hm⟩
        ⟨(k₂.val + 1 + m / 2) % m, Nat.mod_lt _ hm⟩ heq
      have hval : (k₁.val + 1 + m / 2) % m = (k₂.val + 1 + m / 2) % m := congrArg Fin.val hf
      have hmod1 : (k₁.val + 1 + m / 2) % m =
          if k₁.val + 1 < m / 2 then k₁.val + 1 + m / 2 else 0 := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt (by omega)
        · have : k₁.val + 1 + m / 2 = m := by omega
          rw [this, Nat.mod_self]
      have hmod2 : (k₂.val + 1 + m / 2) % m =
          if k₂.val + 1 < m / 2 then k₂.val + 1 + m / 2 else 0 := by
        split_ifs with hlt
        · exact Nat.mod_eq_of_lt (by omega)
        · have : k₂.val + 1 + m / 2 = m := by omega
          rw [this, Nat.mod_self]
      rw [hmod1, hmod2] at hval
      have hk : k₁ = k₂ := by
        apply Fin.ext
        split_ifs at hval <;> omega
      rw [hk]
  have hsurj : Set.SurjOn (zonotopeMapReal m) (tvBoundedHypercubeSet (m / 2))
      (rootsOfUnitySet m) := by
    intro z hz
    rw [rootsOfUnitySet_eq_range_fin hm] at hz
    obtain ⟨r, rfl⟩ := hz
    by_cases hr0 : r.val = 0
    · refine ⟨-stepSignVec (m / 2) ⟨m / 2 - 1, by omega⟩,
        neg_mem_tvBoundedHypercubeSet (stepSignVec_mem_tvBoundedHypercubeSet _ _), ?_⟩
      rw [zonotopeMapReal_neg_stepSignVec hm heven ⟨m / 2 - 1, by omega⟩]
      have hcast : ((m / 2 - 1 : ℕ) + 1 + (m / 2 : ℕ) : ℂ) = ((m : ℕ) : ℂ) := by
        have : m / 2 - 1 + 1 + m / 2 = m := by omega
        exact_mod_cast this
      have hr_eq : r = ⟨0, hm⟩ := Fin.ext hr0
      subst hr_eq
      rw [hcast, exp_two_I_nat_eq_primitiveRoot_pow, primitiveRoot_pow_eq_one hm]
      simp
    · by_cases hrle : r.val ≤ m / 2
      · refine ⟨stepSignVec (m / 2) ⟨r.val - 1, by omega⟩,
          stepSignVec_mem_tvBoundedHypercubeSet _ _, ?_⟩
        rw [zonotopeMapReal_stepSignVec hm heven ⟨r.val - 1, by omega⟩]
        have hcast : ((r.val - 1 : ℕ) + 1 : ℂ) = ((r.val : ℕ) : ℂ) := by
          have : r.val - 1 + 1 = r.val := by omega
          exact_mod_cast this
        rw [hcast, exp_two_I_nat_eq_primitiveRoot_pow]
      · refine ⟨-stepSignVec (m / 2) ⟨r.val - m / 2 - 1, by omega⟩,
          neg_mem_tvBoundedHypercubeSet (stepSignVec_mem_tvBoundedHypercubeSet _ _), ?_⟩
        rw [zonotopeMapReal_neg_stepSignVec hm heven ⟨r.val - m / 2 - 1, by omega⟩]
        have hcast : ((r.val - m / 2 - 1 : ℕ) + 1 + (m / 2 : ℕ) : ℂ) = ((r.val : ℕ) : ℂ) := by
          have : r.val - m / 2 - 1 + 1 + m / 2 = r.val := by omega
          exact_mod_cast this
        rw [hcast, exp_two_I_nat_eq_primitiveRoot_pow]
  exact ⟨hmaps, hinj, hsurj⟩

/-- For even `m > 0`, `rootsOfUnitySet m` is the image of `tvBoundedHypercubeSet (m / 2)` under
`zonotopeMapReal m`. -/
theorem rootsOfUnitySet_eq_image_tvBoundedHypercubeSet {m : ℕ} (hm : 0 < m) (heven : Even m) :
    rootsOfUnitySet m = zonotopeMapReal m '' tvBoundedHypercubeSet (m / 2) :=
  (zonotopeMapReal_bijOn_rootsOfUnitySet hm heven).image_eq.symm

/-- Complex-vector form of the zonotope-map characterization: for even `m > 0`, `rootsOfUnitySet m`
is the image under `zonotopeMap m` of real total-variation-bounded sign vectors embedded into
`Fin (m / 2) → ℂ`. -/
theorem rootsOfUnitySet_eq_image_zonotopeMap {m : ℕ} (hm : 0 < m) (heven : Even m) :
    rootsOfUnitySet m =
      zonotopeMap m '' ((fun (ε : Fin (m / 2) → ℝ) k ↦ (ε k : ℂ)) ''
        tvBoundedHypercubeSet (m / 2)) := by
  rw [rootsOfUnitySet_eq_image_tvBoundedHypercubeSet hm heven, Set.image_image]
  rfl

end ZonotopeBijection

/-! ### Regular $m$-gon as a zonotope: $T([-1, 1]^{m/2}) = \mathrm{conv}(B_m)$ -/

section RegularPolygonZonotope

private lemma re_star_mul_zonotopeGen (m : ℕ) (u : ℂ) (k : Fin (m / 2)) :
    (star u * zonotopeGen m k).re =
      ‖u‖ * Real.sin (Real.pi / m) *
        Real.sin ((2 * (k : ℕ) + 1 : ℝ) * Real.pi / m - u.arg) := by
  rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    zonotopeGen_re, zonotopeGen_im]
  have hu_re : u.re = ‖u‖ * Real.cos u.arg := (Complex.norm_mul_cos_arg u).symm
  have hu_im : u.im = ‖u‖ * Real.sin u.arg := (Complex.norm_mul_sin_arg u).symm
  rw [hu_re, hu_im, Real.sin_sub]
  ring

private lemma exists_tvBounded_maximizing_linear {m : ℕ} (hm : 0 < m) (heven : Even m)
    (u : ℂ) :
    ∃ ε ∈ tvBoundedHypercubeSet (m / 2),
      ∀ x : Fin (m / 2) → ℝ, (∀ j, x j ∈ Set.Icc (-1 : ℝ) 1) →
        (star u * zonotopeMapReal m x).re ≤ (star u * zonotopeMapReal m ε).re := by
  have hm2 : 2 * (m / 2) = m := Nat.mul_div_cancel' (even_iff_two_dvd.mp heven)
  have hp : 0 < m / 2 := by omega
  have hsin_pos : 0 < Real.sin (Real.pi / m) := sin_pi_div_pos hm heven
  let a : Fin (m / 2) → ℝ := fun k ↦ (star u * zonotopeGen m k).re
  have hlin : ∀ x : Fin (m / 2) → ℝ,
      (star u * zonotopeMapReal m x).re = ∑ k : Fin (m / 2), x k * a k := by
    intro x
    rw [zonotopeMapReal_apply, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have : star u * ((x k : ℂ) * zonotopeGen m k) = (x k : ℂ) * (star u * zonotopeGen m k) := by
      ring
    rw [this, Complex.re_ofReal_mul]
  have hbound : ∀ ε : Fin (m / 2) → ℝ,
      (∀ k, (0 < a k → ε k = 1) ∧ (a k < 0 → ε k = -1)) →
      ∀ x : Fin (m / 2) → ℝ, (∀ j, x j ∈ Set.Icc (-1 : ℝ) 1) →
        (star u * zonotopeMapReal m x).re ≤ (star u * zonotopeMapReal m ε).re := by
    intro ε hsign x hx
    rw [hlin x, hlin ε]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rcases lt_trichotomy (a k) 0 with hneg | hzero | hpos
    · rw [(hsign k).2 hneg]
      nlinarith [(hx k).1]
    · simp [hzero]
    · rw [(hsign k).1 hpos]
      nlinarith [(hx k).2]
  by_cases hu : u = 0
  · refine ⟨stepSignVec (m / 2) ⟨0, hp⟩, stepSignVec_mem_tvBoundedHypercubeSet _ _, fun x _ ↦ ?_⟩
    simp [hu]
  · have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    let θ : Fin (m / 2) → ℝ := fun k ↦ (2 * (k : ℕ) + 1 : ℝ) * Real.pi / m
    have hθ_range : ∀ k : Fin (m / 2), 0 < θ k ∧ θ k < Real.pi := by
      intro k
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hnum_pos : (0 : ℝ) < 2 * (k.val : ℝ) + 1 := by positivity
      have hnum_lt : 2 * (k.val : ℝ) + 1 < (m : ℝ) := by
        have : 2 * k.val + 1 < m := by omega
        exact_mod_cast this
      refine ⟨div_pos (mul_pos hnum_pos Real.pi_pos) hm_pos, ?_⟩
      exact (div_lt_iff₀ hm_pos).mpr (by nlinarith [Real.pi_pos])
    have hθ_mono : ∀ k₁ k₂ : Fin (m / 2), k₁.val ≤ k₂.val → θ k₁ ≤ θ k₂ := by
      intro k₁ k₂ hle
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hle' : (k₁.val : ℝ) ≤ (k₂.val : ℝ) := by exact_mod_cast hle
      exact div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hm_pos.le
    have harg_bounds : -Real.pi < u.arg ∧ u.arg ≤ Real.pi :=
      ⟨Complex.neg_pi_lt_arg u, Complex.arg_le_pi u⟩
    have ha_sign : ∀ k : Fin (m / 2),
        (0 < a k ↔ 0 < Real.sin (θ k - u.arg)) ∧ (a k < 0 ↔ Real.sin (θ k - u.arg) < 0) := by
      intro k
      have hc : 0 < ‖u‖ * Real.sin (Real.pi / m) := mul_pos hnorm_pos hsin_pos
      have ha_eq : a k = ‖u‖ * Real.sin (Real.pi / m) * Real.sin (θ k - u.arg) :=
        re_star_mul_zonotopeGen m u k
      rw [ha_eq]
      exact ⟨mul_pos_iff_of_pos_left hc, ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hc h⟩⟩
    by_cases harg : 0 ≤ u.arg
    · let S : Finset (Fin (m / 2)) := Finset.univ.filter fun k ↦ θ k ≤ u.arg
      by_cases hS : S.Nonempty
      · let kmax : Fin (m / 2) := S.max' hS
        have hkmax_le : θ kmax ≤ u.arg := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
        refine ⟨stepSignVec (m / 2) kmax, stepSignVec_mem_tvBoundedHypercubeSet _ _,
          hbound _ fun k ↦ ?_⟩
        constructor
        · intro hpos
          have hsin := (ha_sign k).1.mp hpos
          have hgt : ¬ k.val ≤ kmax.val := by
            intro hle
            have hθle : θ k ≤ u.arg := (hθ_mono k kmax hle).trans hkmax_le
            have hneg_ge : -Real.pi < θ k - u.arg := by linarith [(hθ_range k).1, harg_bounds.2]
            have hsin_nonpos : Real.sin (θ k - u.arg) ≤ 0 := by
              rw [show θ k - u.arg = -(u.arg - θ k) by ring, Real.sin_neg]
              have hpos' : 0 ≤ Real.sin (u.arg - θ k) :=
                Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
              linarith
            linarith
          simp [stepSignVec_apply, hgt]
        · intro hneg
          have hsin := (ha_sign k).2.mp hneg
          have hle : k.val ≤ kmax.val := by
            by_contra hnot
            have hk_not : k ∉ S := fun hkS ↦ hnot (Finset.le_max' S k hkS)
            have hθgt : u.arg < θ k := by
              have := Finset.mem_filter.not.mp hk_not
              push Not at this
              exact this (Finset.mem_univ k)
            have hsin_pos' : 0 < Real.sin (θ k - u.arg) :=
              Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [(hθ_range k).2])
            linarith
          simp [stepSignVec_apply, hle]
      · refine ⟨-stepSignVec (m / 2) ⟨m / 2 - 1, by omega⟩,
          neg_mem_tvBoundedHypercubeSet (stepSignVec_mem_tvBoundedHypercubeSet _ _),
          hbound _ fun k ↦ ?_⟩
        have hθgt : u.arg < θ k := by
          have hk_not : k ∉ S := fun hkS ↦ hS ⟨k, hkS⟩
          have := Finset.mem_filter.not.mp hk_not
          push Not at this
          exact this (Finset.mem_univ k)
        have hsin_pos' : 0 < Real.sin (θ k - u.arg) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [(hθ_range k).2])
        have ha_pos : 0 < a k := (ha_sign k).1.mpr hsin_pos'
        refine ⟨fun _ ↦ ?_, fun hneg ↦ (lt_asymm ha_pos hneg).elim⟩
        have hle : k.val ≤ m / 2 - 1 := by omega
        simp [stepSignVec_apply, hle]
    · push Not at harg
      let S : Finset (Fin (m / 2)) := Finset.univ.filter fun k ↦ θ k ≤ u.arg + Real.pi
      by_cases hS : S.Nonempty
      · let kmax : Fin (m / 2) := S.max' hS
        have hkmax_le : θ kmax ≤ u.arg + Real.pi :=
          (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
        refine ⟨-stepSignVec (m / 2) kmax,
          neg_mem_tvBoundedHypercubeSet (stepSignVec_mem_tvBoundedHypercubeSet _ _),
          hbound _ fun k ↦ ?_⟩
        constructor
        · intro hpos
          have hsin := (ha_sign k).1.mp hpos
          have hle : k.val ≤ kmax.val := by
            by_contra hnot
            have hk_not : k ∉ S := fun hkS ↦ hnot (Finset.le_max' S k hkS)
            have hθgt : u.arg + Real.pi < θ k := by
              have := Finset.mem_filter.not.mp hk_not
              push Not at this
              exact this (Finset.mem_univ k)
            have hsin_neg : Real.sin (θ k - u.arg) < 0 := by
              rw [show θ k - u.arg = (θ k - u.arg - Real.pi) + Real.pi by ring,
                Real.sin_add_pi]
              have hpos' : 0 < Real.sin (θ k - u.arg - Real.pi) :=
                Real.sin_pos_of_pos_of_lt_pi (by linarith)
                  (by linarith [(hθ_range k).2, harg_bounds.1])
              linarith
            linarith
          simp [stepSignVec_apply, hle]
        · intro hneg
          have hsin := (ha_sign k).2.mp hneg
          have hgt : ¬ k.val ≤ kmax.val := by
            intro hle
            have hθle : θ k ≤ u.arg + Real.pi := (hθ_mono k kmax hle).trans hkmax_le
            have hsin_nonneg : 0 ≤ Real.sin (θ k - u.arg) :=
              Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [(hθ_range k).1]) (by linarith)
            linarith
          simp [stepSignVec_apply, hgt]
      · refine ⟨stepSignVec (m / 2) ⟨m / 2 - 1, by omega⟩,
          stepSignVec_mem_tvBoundedHypercubeSet _ _, hbound _ fun k ↦ ?_⟩
        have hθgt : u.arg + Real.pi < θ k := by
          have hk_not : k ∉ S := fun hkS ↦ hS ⟨k, hkS⟩
          have := Finset.mem_filter.not.mp hk_not
          push Not at this
          exact this (Finset.mem_univ k)
        have hsin_neg : Real.sin (θ k - u.arg) < 0 := by
          rw [show θ k - u.arg = (θ k - u.arg - Real.pi) + Real.pi by ring, Real.sin_add_pi]
          have hpos' : 0 < Real.sin (θ k - u.arg - Real.pi) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [(hθ_range k).2, harg_bounds.1])
          linarith
        have ha_neg : a k < 0 := (ha_sign k).2.mpr hsin_neg
        refine ⟨fun hpos ↦ (lt_asymm hpos ha_neg).elim, fun _ ↦ ?_⟩
        have hle : k.val ≤ m / 2 - 1 := by omega
        simp [stepSignVec_apply, hle]

/-- For even `m > 0`, the image of the closed hypercube $[-1, 1]^{m/2}$ under `zonotopeMapReal m`
equals the convex hull of the $m$-th roots of unity `rootsOfUnitySet m`. -/
theorem zonotopeMapReal_image_unitCube_eq_convexHull {m : ℕ} (hm : 0 < m) (heven : Even m) :
    zonotopeMapReal m '' {x : Fin (m / 2) → ℝ | ∀ j, x j ∈ Set.Icc (-1 : ℝ) 1} =
      convexHull ℝ (rootsOfUnitySet m) := by
  let C : Set (Fin (m / 2) → ℝ) := {x | ∀ j, x j ∈ Set.Icc (-1 : ℝ) 1}
  have hC_convex : Convex ℝ C := by
    intro x hx y hy a b ha hb hab j
    exact convex_Icc (-1 : ℝ) 1 (hx j) (hy j) ha hb hab
  refine Set.Subset.antisymm ?_ ?_
  · rintro z ⟨x, hx, rfl⟩
    by_contra hnot
    have hK_compact : IsCompact (convexHull ℝ (rootsOfUnitySet m)) :=
      (rootsOfUnitySet_finite hm).isCompact_convexHull ℝ
    have hK_closed : IsClosed (convexHull ℝ (rootsOfUnitySet m)) := hK_compact.isClosed
    have hK_convex : Convex ℝ (convexHull ℝ (rootsOfUnitySet m)) := convex_convexHull ℝ _
    obtain ⟨f, s, t, hfK, hst, hfz⟩ := geometric_hahn_banach_compact_closed
      (convex_singleton (zonotopeMapReal m x)) isCompact_singleton hK_convex hK_closed
      (Set.disjoint_singleton_left.mpr hnot)
    let u : ℂ := ⟨-(f 1), -(f Complex.I)⟩
    have hf_eq : ∀ w : ℂ, -f w = (star u * w).re := by
      intro w
      have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
        apply Complex.ext <;> simp [Complex.real_smul]
      conv_lhs => rw [hw]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      simp [u, Complex.mul_re]
      ring
    obtain ⟨ε, hε, hmax⟩ := exists_tvBounded_maximizing_linear hm heven u
    have hε_mem : zonotopeMapReal m ε ∈ convexHull ℝ (rootsOfUnitySet m) := by
      apply subset_convexHull ℝ (rootsOfUnitySet m)
      rw [rootsOfUnitySet_eq_image_tvBoundedHypercubeSet hm heven]
      exact ⟨ε, hε, rfl⟩
    have h1 : f (zonotopeMapReal m x) < s := hfK _ (Set.mem_singleton _)
    have h2 : t < f (zonotopeMapReal m ε) := hfz _ hε_mem
    have h3 : (star u * zonotopeMapReal m x).re ≤ (star u * zonotopeMapReal m ε).re :=
      hmax x hx
    rw [← hf_eq, ← hf_eq] at h3
    linarith
  · apply convexHull_min _ (hC_convex.linear_image (zonotopeMapReal m))
    rw [rootsOfUnitySet_eq_image_tvBoundedHypercubeSet hm heven]
    refine Set.image_mono fun ε hε j ↦ ?_
    rcases hε.1 j with h | h <;> simp [h]

/-- Connection to `Convex.zonotope`: for even `m > 0`, the regular $m$-gon
`convexHull ℝ (rootsOfUnitySet m)` is the translate by $-\sum_k T(e_k)$ of the `[0, 1]`-zonotope
generated by `fun k ↦ (2 : ℝ) • zonotopeGen m k`. -/
theorem convexHull_rootsOfUnitySet_eq_translate_zonotope {m : ℕ} (hm : 0 < m) (heven : Even m) :
    convexHull ℝ (rootsOfUnitySet m) =
      (fun z ↦ z - ∑ k : Fin (m / 2), zonotopeGen m k) ''
        Convex.zonotope Finset.univ (fun k : Fin (m / 2) ↦ (2 : ℝ) • zonotopeGen m k) := by
  rw [← zonotopeMapReal_image_unitCube_eq_convexHull hm heven]
  ext z
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_Icc, Convex.mem_zonotope_iff,
    Finset.mem_univ, true_implies]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨∑ k : Fin (m / 2), ((x k + 1) / 2) • ((2 : ℝ) • zonotopeGen m k),
      ⟨fun k ↦ (x k + 1) / 2, fun k ↦ ⟨by linarith [(hx k).1], by linarith [(hx k).2]⟩, rfl⟩, ?_⟩
    rw [zonotopeMapReal_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Complex.real_smul]
    push_cast
    ring
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    refine ⟨fun k ↦ 2 * c k - 1, fun k ↦ ⟨by linarith [(hc k).1], by linarith [(hc k).2]⟩, ?_⟩
    rw [zonotopeMapReal_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Complex.real_smul]
    push_cast
    ring

end RegularPolygonZonotope

/-! ### Real-plane reformulation and Kronecker-block matrices -/

section ZonotopeReformulation

/-- The vertex set
$P_m = \{(\cos(2k\pi / m), \sin(2k\pi / m)) : 0 \le k < m\} \subseteq \mathbb{R}^2$
of the regular $m$-gon in $\mathbb{R}^2$. -/
noncomputable def regularPolygonVertices (m : ℕ) : Set (Fin 2 → ℝ) :=
  {p | ∃ k : Fin m,
    p = ![Real.cos (2 * (k : ℕ) * Real.pi / m), Real.sin (2 * (k : ℕ) * Real.pi / m)]}

/-- Definitional unfolding of `regularPolygonVertices`. -/
theorem regularPolygonVertices_def (m : ℕ) :
    regularPolygonVertices m =
      {p | ∃ k : Fin m,
        p = ![Real.cos (2 * (k : ℕ) * Real.pi / m), Real.sin (2 * (k : ℕ) * Real.pi / m)]} :=
  rfl

/-- Real $2n \times 2n$ block matrix $Q_R$ associated with $Q \in \mathbb{C}^{n \times n}$, with
$2 \times 2$ blocks $\begin{bmatrix} \mathrm{Re}(Q_{ij}) & -\mathrm{Im}(Q_{ij}) \\
\mathrm{Im}(Q_{ij}) & \mathrm{Re}(Q_{ij}) \end{bmatrix}$. -/
def realInterleavedMatrix {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ :=
  Matrix.of fun p q ↦
    match p.2, q.2 with
    | ⟨0, _⟩, ⟨0, _⟩ => (Q p.1 q.1).re
    | ⟨0, _⟩, ⟨1, _⟩ => -(Q p.1 q.1).im
    | ⟨1, _⟩, ⟨0, _⟩ => (Q p.1 q.1).im
    | ⟨1, _⟩, ⟨1, _⟩ => (Q p.1 q.1).re

/-- Entry formula for the `(0, 0)` block entry of `realInterleavedMatrix Q`. -/
@[simp]
theorem realInterleavedMatrix_zero_zero {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    realInterleavedMatrix Q (i, 0) (j, 0) = (Q i j).re := rfl

/-- Entry formula for the `(0, 1)` block entry of `realInterleavedMatrix Q`. -/
@[simp]
theorem realInterleavedMatrix_zero_one {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    realInterleavedMatrix Q (i, 0) (j, 1) = -(Q i j).im := rfl

/-- Entry formula for the `(1, 0)` block entry of `realInterleavedMatrix Q`. -/
@[simp]
theorem realInterleavedMatrix_one_zero {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    realInterleavedMatrix Q (i, 1) (j, 0) = (Q i j).im := rfl

/-- Entry formula for the `(1, 1)` block entry of `realInterleavedMatrix Q`. -/
@[simp]
theorem realInterleavedMatrix_one_one {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    realInterleavedMatrix Q (i, 1) (j, 1) = (Q i j).re := rfl

/-- When `Q` is Hermitian, `realInterleavedMatrix Q` is symmetric. -/
theorem realInterleavedMatrix_isSymm {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q.IsHermitian) : (realInterleavedMatrix Q).IsSymm := by
  ext ⟨i, a⟩ ⟨j, b⟩
  have hij := hQ.apply i j
  have hre : (Q i j).re = (Q j i).re := by
    have := congrArg Complex.re hij
    simpa [Complex.star_def] using this.symm
  have him : (Q i j).im = -(Q j i).im := by
    have := congrArg Complex.im hij
    simpa [Complex.star_def] using this.symm
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.transpose_apply, hre, him]

/-- Pointwise quadratic-form identity between `realInterleavedMatrix Q` on interleaved real vectors
and `hermitianQuadFormReal Q` on complex vectors. -/
theorem dotProduct_realInterleavedMatrix_mulVec {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ)
    (x : Fin n × Fin 2 → ℝ) :
    x ⬝ᵥ realInterleavedMatrix Q *ᵥ x =
      hermitianQuadFormReal Q (fun i ↦ ⟨x (i, 0), x (i, 1)⟩) := by
  rw [hermitianQuadFormReal_def, hermitianQuadForm_eq_sum, Complex.re_sum]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Fintype.sum_prod_type, Fin.sum_univ_two,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [realInterleavedMatrix_zero_zero, realInterleavedMatrix_zero_one,
    realInterleavedMatrix_one_zero, realInterleavedMatrix_one_one, Complex.mul_re, Complex.mul_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- The $2 \times (m / 2)$ real projection matrix $A$ representing
$x \mapsto (\mathrm{Re}(T(x)), \mathrm{Im}(T(x)))$. -/
noncomputable def zonotopeProjMatrix (m : ℕ) : Matrix (Fin 2) (Fin (m / 2)) ℝ :=
  Matrix.of fun r k ↦
    match r with
    | ⟨0, _⟩ => Real.sin (Real.pi / m) * Real.sin ((2 * (k : ℕ) + 1 : ℝ) * Real.pi / m)
    | ⟨1, _⟩ => -Real.sin (Real.pi / m) * Real.cos ((2 * (k : ℕ) + 1 : ℝ) * Real.pi / m)

/-- First coordinate of `zonotopeProjMatrix m *ᵥ x` equals `(zonotopeMapReal m x).re`. -/
theorem zonotopeProjMatrix_mulVec_zero (m : ℕ) (x : Fin (m / 2) → ℝ) :
    (zonotopeProjMatrix m *ᵥ x) 0 = (zonotopeMapReal m x).re := by
  simp only [Matrix.mulVec, dotProduct, zonotopeProjMatrix, Matrix.of_apply, zonotopeMapReal_apply,
    Complex.re_sum, Complex.re_ofReal_mul, zonotopeGen_re]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Second coordinate of `zonotopeProjMatrix m *ᵥ x` equals `(zonotopeMapReal m x).im`. -/
theorem zonotopeProjMatrix_mulVec_one (m : ℕ) (x : Fin (m / 2) → ℝ) :
    (zonotopeProjMatrix m *ᵥ x) 1 = (zonotopeMapReal m x).im := by
  simp only [Matrix.mulVec, dotProduct, zonotopeProjMatrix, Matrix.of_apply, zonotopeMapReal_apply,
    Complex.im_sum, Complex.im_ofReal_mul, zonotopeGen_im]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Bijection between `tvBoundedHypercubeSet (m / 2)` and `regularPolygonVertices m` given by
multiplication by `zonotopeProjMatrix m` for even `m > 0`. -/
theorem zonotopeProjMatrix_bijOn_regularPolygonVertices {m : ℕ} (hm : 0 < m) (heven : Even m) :
    Set.BijOn (zonotopeProjMatrix m).mulVec (tvBoundedHypercubeSet (m / 2))
      (regularPolygonVertices m) := by
  have hbij := zonotopeMapReal_bijOn_rootsOfUnitySet hm heven
  have hroot_coord : ∀ k : Fin m,
      (primitiveRoot m ^ (k : ℕ)).re = Real.cos (2 * (k : ℕ) * Real.pi / m) ∧
      (primitiveRoot m ^ (k : ℕ)).im = Real.sin (2 * (k : ℕ) * Real.pi / m) := by
    intro k
    rw [primitiveRoot_pow_eq_exp]
    have harg : (2 * Real.pi * Complex.I * (k : ℕ) / m : ℂ) =
        (((2 * (k : ℕ) * Real.pi / m : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg]
    exact ⟨Complex.exp_ofReal_mul_I_re _, Complex.exp_ofReal_mul_I_im _⟩
  have hvec_eq : ∀ x : Fin (m / 2) → ℝ,
      zonotopeProjMatrix m *ᵥ x = ![(zonotopeMapReal m x).re, (zonotopeMapReal m x).im] := by
    intro x
    ext i
    fin_cases i
    · exact zonotopeProjMatrix_mulVec_zero m x
    · exact zonotopeProjMatrix_mulVec_one m x
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have hz : zonotopeMapReal m x ∈ rootsOfUnitySet m := hbij.mapsTo hx
    rw [rootsOfUnitySet_eq_range_fin hm] at hz
    obtain ⟨k, hk⟩ := hz
    refine ⟨k, ?_⟩
    rw [hvec_eq x, ← hk, (hroot_coord k).1, (hroot_coord k).2]
  · intro x hx y hy hxy
    apply hbij.injOn hx hy
    apply Complex.ext
    · rw [← zonotopeProjMatrix_mulVec_zero, ← zonotopeProjMatrix_mulVec_zero, hxy]
    · rw [← zonotopeProjMatrix_mulVec_one, ← zonotopeProjMatrix_mulVec_one, hxy]
  · rintro p ⟨k, rfl⟩
    have hz : primitiveRoot m ^ (k : ℕ) ∈ rootsOfUnitySet m :=
      primitiveRoot_pow_mem_rootsOfUnitySet hm k
    obtain ⟨x, hx, hzx⟩ := hbij.surjOn hz
    refine ⟨x, hx, ?_⟩
    rw [hvec_eq x, hzx, (hroot_coord k).1, (hroot_coord k).2]

/-- The block-diagonal Kronecker matrix $I_n \otimes A \in \mathbb{R}^{(n \times 2) \times
(n \times m/2)}$. -/
noncomputable def zonotopeBlockProjMatrix (m n : ℕ) :
    Matrix (Fin n × Fin 2) (Fin n × Fin (m / 2)) ℝ :=
  Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) ℝ) (zonotopeProjMatrix m)

private lemma zonotopeBlockProjMatrix_mulVec_apply {m n : ℕ}
    (x : Fin n × Fin (m / 2) → ℝ) (i : Fin n) (r : Fin 2) :
    (zonotopeBlockProjMatrix m n *ᵥ x) (i, r) =
      (zonotopeProjMatrix m *ᵥ fun k ↦ x (i, k)) r := by
  simp only [zonotopeBlockProjMatrix, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Ne.symm hji]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- The reformulated block quadratic-form matrix
$\tilde{Q} = (I_n \otimes A)^T Q_R (I_n \otimes A)$ indexed by `Fin n × Fin (m / 2)`. -/
noncomputable def zonotopeReformMatrix {n : ℕ} (m : ℕ) (Q : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n × Fin (m / 2)) (Fin n × Fin (m / 2)) ℝ :=
  (zonotopeBlockProjMatrix m n)ᵀ * realInterleavedMatrix Q * zonotopeBlockProjMatrix m n

/-- The flattened reformulated matrix
$\tilde{Q} \in \mathbb{R}^{(n \cdot m/2) \times (n \cdot m/2)}$ obtained by reindexing
`zonotopeReformMatrix m Q` via `finProdFinEquiv`. -/
noncomputable def zonotopeReformMatrixFlat {n : ℕ} (m : ℕ) (Q : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (n * (m / 2))) (Fin (n * (m / 2))) ℝ :=
  (zonotopeReformMatrix m Q).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

/-- For Hermitian `Q`, `zonotopeReformMatrix m Q` is symmetric. -/
theorem zonotopeReformMatrix_isSymm {n : ℕ} (m : ℕ) {Q : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q.IsHermitian) : (zonotopeReformMatrix m Q).IsSymm := by
  rw [Matrix.IsSymm, zonotopeReformMatrix, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, (realInterleavedMatrix_isSymm hQ).eq, Matrix.mul_assoc]

/-- For Hermitian `Q`, `zonotopeReformMatrixFlat m Q` is symmetric. -/
theorem zonotopeReformMatrixFlat_isSymm {n : ℕ} (m : ℕ) {Q : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q.IsHermitian) : (zonotopeReformMatrixFlat m Q).IsSymm := by
  rw [Matrix.IsSymm, zonotopeReformMatrixFlat, Matrix.transpose_submatrix,
    (zonotopeReformMatrix_isSymm m hQ).eq]

/-- Pointwise quadratic-form equality between `zonotopeReformMatrix m Q` and
`hermitianQuadFormReal Q` applied to the projected complex vector
`i ↦ zonotopeMapReal m (x (i, ·))`. -/
theorem dotProduct_zonotopeReformMatrix_mulVec {m n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ)
    (x : Fin n × Fin (m / 2) → ℝ) :
    x ⬝ᵥ zonotopeReformMatrix m Q *ᵥ x =
      hermitianQuadFormReal Q (fun i ↦ zonotopeMapReal m (fun k ↦ x (i, k))) := by
  have h1 : x ⬝ᵥ zonotopeReformMatrix m Q *ᵥ x =
      (zonotopeBlockProjMatrix m n *ᵥ x) ⬝ᵥ
        realInterleavedMatrix Q *ᵥ (zonotopeBlockProjMatrix m n *ᵥ x) := by
    rw [zonotopeReformMatrix, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [h1, dotProduct_realInterleavedMatrix_mulVec]
  congr 1
  funext i
  apply Complex.ext
  · simp [zonotopeBlockProjMatrix_mulVec_apply, zonotopeProjMatrix_mulVec_zero]
  · simp [zonotopeBlockProjMatrix_mulVec_apply, zonotopeProjMatrix_mulVec_one]

/-- The block-indexed feasible set $S^n \subseteq \{-1, 1\}^{n \times (m/2)}$ where each block
satisfies the total-variation constraint. -/
def zonotopeFeasibleSet (m n : ℕ) : Set (Fin n × Fin (m / 2) → ℝ) :=
  {x | ∀ i : Fin n, (fun k ↦ x (i, k)) ∈ tvBoundedHypercubeSet (m / 2)}

/-- Definitional unfolding of `zonotopeFeasibleSet`. -/
theorem zonotopeFeasibleSet_def (m n : ℕ) :
    zonotopeFeasibleSet m n =
      {x | ∀ i : Fin n, (fun k ↦ x (i, k)) ∈ tvBoundedHypercubeSet (m / 2)} := rfl

/-- The flat-indexed feasible set of sign vectors $x \in \{-1, 1\}^{n (m/2)}$ satisfying
$\sum_{k=0}^{m/2 - 2} |x_{i(m/2) + k} - x_{i(m/2) + k + 1}| \le 2$ for every
$i \in \mathrm{Fin}\ n$. -/
def zonotopeFeasibleSetFlat (m n : ℕ) : Set (Fin (n * (m / 2)) → ℝ) :=
  {x | (∀ p, x p = -1 ∨ x p = 1) ∧
    ∀ i : Fin n,
      ∑ k : Fin (m / 2 - 1),
        |x (finProdFinEquiv (i, ⟨k.val, by omega⟩)) -
          x (finProdFinEquiv (i, ⟨k.val + 1, by omega⟩))| ≤ 2}

/-- Definitional unfolding of `zonotopeFeasibleSetFlat`. -/
theorem zonotopeFeasibleSetFlat_def (m n : ℕ) :
    zonotopeFeasibleSetFlat m n =
      {x | (∀ p, x p = -1 ∨ x p = 1) ∧
        ∀ i : Fin n,
          ∑ k : Fin (m / 2 - 1),
            |x (finProdFinEquiv (i, ⟨k.val, by omega⟩)) -
              x (finProdFinEquiv (i, ⟨k.val + 1, by omega⟩))| ≤ 2} := rfl

private lemma zonotopeFeasibleSetFlat_iff_comp {m n : ℕ} (x : Fin (n * (m / 2)) → ℝ) :
    x ∈ zonotopeFeasibleSetFlat m n ↔ (x ∘ finProdFinEquiv) ∈ zonotopeFeasibleSet m n := by
  constructor
  · rintro ⟨hsign, htv⟩ i
    exact ⟨fun k ↦ hsign (finProdFinEquiv (i, k)), htv i⟩
  · intro hx
    refine ⟨fun p ↦ ?_, fun i ↦ (hx i).2⟩
    have h := (hx (finProdFinEquiv.symm p).1).1 (finProdFinEquiv.symm p).2
    simpa only [Function.comp_apply, Prod.mk.eta, Equiv.apply_symm_apply] using h

private lemma dotProduct_zonotopeReformMatrixFlat_mulVec {m n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℂ) (x : Fin (n * (m / 2)) → ℝ) :
    x ⬝ᵥ zonotopeReformMatrixFlat m Q *ᵥ x =
      (x ∘ finProdFinEquiv) ⬝ᵥ zonotopeReformMatrix m Q *ᵥ (x ∘ finProdFinEquiv) := by
  simp only [zonotopeReformMatrixFlat, dotProduct, Matrix.mulVec, Matrix.submatrix_apply,
    Function.comp_apply]
  rw [← finProdFinEquiv.sum_comp]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  congr 1
  rw [← finProdFinEquiv.sum_comp]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp

private lemma image_zonotopeReformMatrix_eq {m n : ℕ} (hm : 0 < m) (heven : Even m)
    (Q : Matrix (Fin n) (Fin n) ℂ) :
    (fun x ↦ x ⬝ᵥ zonotopeReformMatrix m Q *ᵥ x) '' zonotopeFeasibleSet m n =
      hermitianQuadFormReal Q '' rootsOfUnityVecSet m n := by
  have hbij := zonotopeMapReal_bijOn_rootsOfUnitySet hm heven
  ext v
  simp only [Set.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun i ↦ zonotopeMapReal m (fun k ↦ x (i, k)), fun i ↦ hbij.mapsTo (hx i), ?_⟩
    exact (dotProduct_zonotopeReformMatrix_mulVec Q x).symm
  · rintro ⟨z, hz, rfl⟩
    have hpick : ∀ i : Fin n, ∃ y ∈ tvBoundedHypercubeSet (m / 2), zonotopeMapReal m y = z i :=
      fun i ↦ hbij.surjOn (hz i)
    choose y hy hzy using hpick
    refine ⟨fun p ↦ y p.1 p.2, fun i ↦ hy i, ?_⟩
    rw [dotProduct_zonotopeReformMatrix_mulVec]
    congr 1
    funext i
    exact hzy i

private lemma image_zonotopeReformMatrixFlat_eq {m n : ℕ} (hm : 0 < m) (heven : Even m)
    (Q : Matrix (Fin n) (Fin n) ℂ) :
    (fun x ↦ x ⬝ᵥ zonotopeReformMatrixFlat m Q *ᵥ x) '' zonotopeFeasibleSetFlat m n =
      hermitianQuadFormReal Q '' rootsOfUnityVecSet m n := by
  rw [← image_zonotopeReformMatrix_eq hm heven Q]
  ext v
  simp only [Set.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x ∘ finProdFinEquiv, (zonotopeFeasibleSetFlat_iff_comp x).mp hx,
      (dotProduct_zonotopeReformMatrixFlat_mulVec Q x).symm⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y ∘ finProdFinEquiv.symm, (zonotopeFeasibleSetFlat_iff_comp _).mpr ?_, ?_⟩
    · convert hy using 1
      ext p
      simp
    · rw [dotProduct_zonotopeReformMatrixFlat_mulVec]
      have hcomp : (y ∘ finProdFinEquiv.symm) ∘ finProdFinEquiv = y := by
        ext p; simp
      rw [hcomp]

/-- Block-indexed zonotope reformulation of generalized QUBO: for even `m > 0`,
$\max_{z \in B_m^n} \mathrm{Re}(z^* Q z)$ equals the supremum of $x^T \tilde{Q} x$ over
`zonotopeFeasibleSet m n`. -/
theorem genQuboOptVal_eq_zonotopeReform {m n : ℕ} (hm : 0 < m) (heven : Even m)
    (Q : Matrix (Fin n) (Fin n) ℂ) :
    genQuboOptVal m Q =
      sSup ((fun x ↦ x ⬝ᵥ zonotopeReformMatrix m Q *ᵥ x) '' zonotopeFeasibleSet m n) := by
  rw [genQuboOptVal_def, image_zonotopeReformMatrix_eq hm heven Q]

/-- Flat-indexed zonotope reformulation of generalized QUBO: for even `m > 0`,
$\max_{z \in B_m^n} \mathrm{Re}(z^* Q z)$ equals the supremum of $x^T \tilde{Q} x$ over
`zonotopeFeasibleSetFlat m n`. -/
theorem genQuboOptVal_eq_zonotopeReformFlat {m n : ℕ} (hm : 0 < m) (heven : Even m)
    (Q : Matrix (Fin n) (Fin n) ℂ) :
    genQuboOptVal m Q =
      sSup ((fun x ↦ x ⬝ᵥ zonotopeReformMatrixFlat m Q *ᵥ x) '' zonotopeFeasibleSetFlat m n) := by
  rw [genQuboOptVal_def, image_zonotopeReformMatrixFlat_eq hm heven Q]

/-- Maximum attainment for the flat-indexed zonotope reformulation: for even `m > 0`,
`genQuboOptVal m Q` is the greatest element of the reformulated objective image on
`zonotopeFeasibleSetFlat m n`. -/
theorem isGreatest_zonotopeReformFlat {m n : ℕ} (hm : 0 < m) (heven : Even m)
    (Q : Matrix (Fin n) (Fin n) ℂ) :
    IsGreatest ((fun x ↦ x ⬝ᵥ zonotopeReformMatrixFlat m Q *ᵥ x) '' zonotopeFeasibleSetFlat m n)
      (genQuboOptVal m Q) := by
  rw [image_zonotopeReformMatrixFlat_eq hm heven Q]
  exact isGreatest_genQuboOptVal hm Q

/-- Complex-valued zonotope reformulation: for even `m > 0` and Hermitian `Q`, the flattened
reformulated matrix `zonotopeReformMatrixFlat m Q` is symmetric, and the complex quadratic form
`hermitianQuadForm Q` ($z^* Q z$, ordered via `ComplexOrder`) attains its greatest value over
`rootsOfUnityVecSet m n` at the real reformulated optimum cast to `ℂ`. -/
theorem isGreatest_hermitianQuadForm_zonotopeReformFlat {m n : ℕ} (hm : 0 < m) (heven : Even m)
    {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q.IsHermitian) :
    (zonotopeReformMatrixFlat m Q).IsSymm ∧
      IsGreatest (hermitianQuadForm Q '' rootsOfUnityVecSet m n)
        ((sSup ((fun x ↦ x ⬝ᵥ zonotopeReformMatrixFlat m Q *ᵥ x) ''
          zonotopeFeasibleSetFlat m n) : ℝ) : ℂ) := by
  refine ⟨zonotopeReformMatrixFlat_isSymm m hQ, ?_⟩
  rw [← genQuboOptVal_eq_zonotopeReformFlat hm heven Q]
  obtain ⟨⟨z, hz, hval⟩, hbound⟩ := isGreatest_genQuboOptVal hm Q
  refine ⟨⟨z, hz, ?_⟩, ?_⟩
  · rw [← ofReal_hermitianQuadFormReal hQ z, hval]
  · rintro _ ⟨w, hw, rfl⟩
    rw [← ofReal_hermitianQuadFormReal hQ w, Complex.real_le_real]
    exact hbound ⟨w, hw, rfl⟩

end ZonotopeReformulation

/-! ### Concrete non-vacuity witnesses ($m = 6$ and $m = 6, n = 2$) -/

section ConcreteWitnesses

/-- Concrete hexagon witness ($m = 6$): the sign vector `![-1, 1, 1]` maps under
`zonotopeMapReal 6` to $\exp(\pi i / 3)$. -/
theorem zonotopeMapReal_six_witness :
    zonotopeMapReal 6 ![-1, 1, 1] = Complex.exp (Real.pi * Complex.I / 3) := by
  have hvec : (![-1, 1, 1] : Fin (6 / 2) → ℝ) = stepSignVec (6 / 2) ⟨0, by decide⟩ := by
    ext j
    fin_cases j <;> simp [stepSignVec]
  rw [hvec, zonotopeMapReal_stepSignVec (by decide) ⟨3, rfl⟩ ⟨0, by decide⟩]
  congr 1
  norm_num
  ring

/-- Concrete non-membership witness ($m = 6$): the alternating sign vector `![1, -1, 1]` has
adjacent total variation `4 > 2` and therefore does not belong to `tvBoundedHypercubeSet 3`. -/
theorem alternating_not_mem_tvBoundedHypercubeSet_three :
    (![1, -1, 1] : Fin 3 → ℝ) ∉ tvBoundedHypercubeSet 3 := by
  rw [tvBoundedHypercubeSet_def]
  rintro ⟨_, htv⟩
  have htv' : ∑ j : Fin 2, |(![1, -1, 1] : Fin 3 → ℝ) ⟨j.val, by omega⟩ -
      (![1, -1, 1] : Fin 3 → ℝ) ⟨j.val + 1, by omega⟩| ≤ 2 := htv
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one] at htv'
  norm_num at htv'

/-- Concrete $2 \times 2$ non-diagonal Hermitian matrix with nonzero imaginary off-diagonal entry
used as a witness for the $m = 6, n = 2$ zonotope reformulation. -/
def witnessHermitianTwo : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => 1
    | ⟨0, _⟩, ⟨1, _⟩ => Complex.I
    | ⟨1, _⟩, ⟨0, _⟩ => -Complex.I
    | ⟨1, _⟩, ⟨1, _⟩ => 2

/-- `witnessHermitianTwo` is Hermitian. -/
theorem witnessHermitianTwo_isHermitian : witnessHermitianTwo.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessHermitianTwo, Matrix.conjTranspose_apply]

/-- Concrete $m = 6, n = 2$ application of the flat zonotope reformulation to the non-diagonal
Hermitian matrix `witnessHermitianTwo`. -/
theorem genQuboOptVal_six_witnessHermitianTwo :
    genQuboOptVal 6 witnessHermitianTwo =
      sSup ((fun x ↦ x ⬝ᵥ zonotopeReformMatrixFlat 6 witnessHermitianTwo *ᵥ x) ''
        zonotopeFeasibleSetFlat 6 2) :=
  genQuboOptVal_eq_zonotopeReformFlat (by decide) ⟨3, rfl⟩ witnessHermitianTwo

/-- Concrete $m = 6, n = 2$ application of `isGreatest_hermitianQuadForm_zonotopeReformFlat` to
`witnessHermitianTwo`. -/
theorem isGreatest_hermitianQuadForm_six_witnessHermitianTwo :
    (zonotopeReformMatrixFlat 6 witnessHermitianTwo).IsSymm ∧
      IsGreatest (hermitianQuadForm witnessHermitianTwo '' rootsOfUnityVecSet 6 2)
        ((sSup ((fun x ↦ x ⬝ᵥ zonotopeReformMatrixFlat 6 witnessHermitianTwo *ᵥ x) ''
          zonotopeFeasibleSetFlat 6 2) : ℝ) : ℂ) :=
  isGreatest_hermitianQuadForm_zonotopeReformFlat (by decide) ⟨3, rfl⟩
    witnessHermitianTwo_isHermitian

/-- Counterexample and sharp repair for Figure `fig:zonotope` ($m = 8$, vertex `(o4)` at `-1`) in
`draft.tex`: `![-1, -1, 1, -1]` violates the total-variation bound (`4 > 2`) and maps under
`zonotopeMapReal 8` neither to `-1` nor into `rootsOfUnitySet 8`, whereas `![-1, -1, -1, -1]` lies
in `tvBoundedHypercubeSet 4` and satisfies `zonotopeMapReal 8 ![-1, -1, -1, -1] = -1`. -/
theorem fig_zonotope_eight_discrepancy :
    ((![-1, -1, 1, -1] : Fin 4 → ℝ) ∉ tvBoundedHypercubeSet 4 ∧
      zonotopeMapReal 8 ![-1, -1, 1, -1] ≠ -1 ∧
      zonotopeMapReal 8 ![-1, -1, 1, -1] ∉ rootsOfUnitySet 8) ∧
    ((![-1, -1, -1, -1] : Fin 4 → ℝ) ∈ tvBoundedHypercubeSet 4 ∧
      zonotopeMapReal 8 ![-1, -1, -1, -1] = -1) := by
  have hev : Even 8 := ⟨4, rfl⟩
  have hstep : (![-1, -1, -1, -1] : Fin (8 / 2) → ℝ) = stepSignVec (8 / 2) ⟨3, by decide⟩ := by
    ext j; fin_cases j <;> simp [stepSignVec]
  have hmem_rep : (![-1, -1, -1, -1] : Fin 4 → ℝ) ∈ tvBoundedHypercubeSet 4 := by
    change (![-1, -1, -1, -1] : Fin (8 / 2) → ℝ) ∈ tvBoundedHypercubeSet (8 / 2)
    rw [hstep]
    exact stepSignVec_mem_tvBoundedHypercubeSet _ _
  have hmap_rep : zonotopeMapReal 8 ![-1, -1, -1, -1] = -1 := by
    have hexp : 2 * Complex.I * (((⟨3, by decide⟩ : Fin (8 / 2)).val : ℂ) + 1) * Real.pi /
        ((8 : ℕ) : ℂ) = Real.pi * Complex.I := by norm_num; ring
    change zonotopeMapReal 8 (![-1, -1, -1, -1] : Fin (8 / 2) → ℝ) = -1
    rw [hstep, zonotopeMapReal_stepSignVec (by decide) hev ⟨3, by decide⟩, hexp,
      Complex.exp_pi_mul_I]
  have hnot_mem : (![-1, -1, 1, -1] : Fin 4 → ℝ) ∉ tvBoundedHypercubeSet 4 := by
    rw [tvBoundedHypercubeSet_def]
    rintro ⟨_, htv⟩
    have htv' : ∑ j : Fin 3, |(![-1, -1, 1, -1] : Fin 4 → ℝ) ⟨j.val, by omega⟩ -
        (![-1, -1, 1, -1] : Fin 4 → ℝ) ⟨j.val + 1, by omega⟩| ≤ 2 := htv
    simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two] at htv'
    norm_num at htv'
  have hsplit : (![-1, -1, 1, -1] : Fin (8 / 2) → ℝ) =
      (![-1, -1, -1, -1] : Fin (8 / 2) → ℝ) + (2 : ℝ) • Pi.single ⟨2, by decide⟩ 1 := by
    ext j; fin_cases j <;> norm_num
  have hsingle : zonotopeMapReal 8 (Pi.single ⟨2, by decide⟩ (1 : ℝ)) =
      zonotopeGen 8 ⟨2, by decide⟩ := by
    rw [zonotopeMapReal_apply, Finset.sum_eq_single ⟨2, by decide⟩]
    · simp
    · intro k _ hk; rw [Pi.single_eq_of_ne hk, Complex.ofReal_zero, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hw_eq : zonotopeMapReal 8 ![-1, -1, 1, -1] =
      -1 + (2 : ℝ) • zonotopeGen 8 ⟨2, by decide⟩ := by
    rw [hsplit, map_add, map_smul, hmap_rep, hsingle]
  have hw_re : (zonotopeMapReal 8 ![-1, -1, 1, -1]).re =
      -1 + 2 * Real.sin (Real.pi / 8) * Real.sin (5 * Real.pi / 8) := by
    rw [hw_eq, Complex.add_re, Complex.neg_re, Complex.one_re, Complex.real_smul,
      Complex.re_ofReal_mul, zonotopeGen_re]
    norm_num; ring
  have hw_im : (zonotopeMapReal 8 ![-1, -1, 1, -1]).im =
      -2 * Real.sin (Real.pi / 8) * Real.cos (5 * Real.pi / 8) := by
    rw [hw_eq, Complex.add_im, Complex.neg_im, Complex.one_im, neg_zero, zero_add,
      Complex.real_smul, Complex.im_ofReal_mul, zonotopeGen_im]
    norm_num; ring
  have hsin1_pos : 0 < Real.sin (Real.pi / 8) := sin_pi_div_pos (by decide) hev
  have hsin1_lt : Real.sin (Real.pi / 8) < Real.sin (5 * Real.pi / 8) := by
    rw [show 5 * Real.pi / 8 = Real.pi - 3 * Real.pi / 8 by ring, Real.sin_pi_sub]
    exact Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      (by linarith [Real.pi_pos])
  have hne_neg_one : zonotopeMapReal 8 ![-1, -1, 1, -1] ≠ -1 := fun h ↦ by
    have hre := congrArg Complex.re h
    simp only [hw_re, Complex.neg_re, Complex.one_re] at hre
    nlinarith
  have hnot_root : zonotopeMapReal 8 ![-1, -1, 1, -1] ∉ rootsOfUnitySet 8 := by
    intro hw
    have hns := Complex.normSq_apply (zonotopeMapReal 8 ![-1, -1, 1, -1])
    rw [← Complex.sq_norm, norm_eq_one_of_mem_rootsOfUnitySet (by decide) hw, one_pow,
      ← sq, ← sq] at hns
    have hneg : 4 * Real.sin (Real.pi / 8) *
        (Real.sin (Real.pi / 8) - Real.sin (5 * Real.pi / 8)) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hsin1_lt)
    have hid : (zonotopeMapReal 8 ![-1, -1, 1, -1]).re ^ 2 +
        (zonotopeMapReal 8 ![-1, -1, 1, -1]).im ^ 2 =
        1 + 4 * Real.sin (Real.pi / 8) * (Real.sin (Real.pi / 8) - Real.sin (5 * Real.pi / 8)) +
          4 * Real.sin (Real.pi / 8) ^ 2 *
            (Real.sin (5 * Real.pi / 8) ^ 2 + Real.cos (5 * Real.pi / 8) ^ 2 - 1) := by
      rw [hw_re, hw_im]; ring
    rw [Real.sin_sq_add_cos_sq, sub_self, mul_zero, add_zero] at hid
    linarith
  exact ⟨⟨hnot_mem, hne_neg_one, hnot_root⟩, ⟨hmem_rep, hmap_rep⟩⟩

end ConcreteWitnesses

end Papers.arxiv_2508_02006
