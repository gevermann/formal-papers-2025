module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zichao Dong, Zijian Xu, "Large grid subsets
   without many cospherical points", arXiv:2506.18113, https://arxiv.org/abs/2506.18113.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Nice Polynomials, Lagrange Interpolation, and Cyclic-Bidiagonal Polynomial Systems

This module formalizes nice univariate polynomials (`coeff 1 = 0`), Vieta's vanishing reciprocal
root sum for nice polynomials, Lagrange node polynomials $g_j$, monic degree-$d$ interpolants
$f_i$, the cyclic-bidiagonal evaluation matrix $A$ with vanishing column sums of squares, and the
unperturbed polynomial system $(f_1, \dots, f_d, g, h)$ over $\mathbb{F}_p[t]$ ($p \equiv 1
\pmod{4}$, $p > (d + 1)!$) from Section 2 (`\label{sec:poly}`) of Zichao Dong and Zijian Xu,
*Large grid subsets without many cospherical points* (`arXiv:2506.18113v1`), under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2506.18113».IsNicePoly`: predicate $f.\mathrm{coeff}\ 1 = 0$ on univariate
  polynomials, together with algebraic closure lemmas and
  `IsNicePoly.sum_inv_eq_zero_of_eval_eq_zero`.
* `Papers.«arxiv-2506.18113».lagrangeNodePoly`, `Papers.«arxiv-2506.18113».interpDegPoly`:
  degree-$(d - 1)$ monic node polynomial $g_j(t) = \prod_{k \ne j} (t - \lambda_k)$ and degree-$d$
  monic interpolant $f_i(t)$ satisfying $f_i(\lambda_j) = A_{i, j}$.
* `Papers.«arxiv-2506.18113».exists_lagrangeNodePoly_notMem_span`: at least one $g_j$ lies outside
  the linear span of $f_1, \dots, f_d$.
* `Papers.«arxiv-2506.18113».linearIndependent_interpDegPoly_of_isUnit_det`: invertibility of $A$
  implies linear independence of $f_1, \dots, f_d$.
* `Papers.«arxiv-2506.18113».prod_X_sub_C_dvd_sum_sq_interpDegPoly`: if every column of $A$ has sum
  of squares equal to $0$, then $\prod_j (t - \lambda_j)$ divides $\sum_i f_i^2$.
* `Papers.«arxiv-2506.18113».bidiagRootMatrix`,
  `Papers.«arxiv-2506.18113».exists_ne_zero_lagrangeNodePoly_notMem_span_bidiagRootMatrix`,
  `Papers.«arxiv-2506.18113».not_isNicePoly_lagrangeNodePoly_natCast`: the cyclic-bidiagonal matrix
  $A$, existence of $j \ne 0$ with $g_j \notin \mathrm{span}\{f_1, \dots, f_d\}$, and non-niceness
  of $g_1, \dots, g_d$ when $p > (d + 1)!$.
* `Papers.«arxiv-2506.18113».exists_lagrange_polynomials`: existence of the unperturbed Lagrange
  system $(f_1, \dots, f_d, g, h)$ over $\mathbb{F}_p[t]$ satisfying $\sum_i f_i^2 = g h$, degrees
  $(d, \dots, d, d - 1, d + 1)$, linear independence, $g(0) = 0$, and $\neg \mathrm{IsNicePoly}\,g$.

## Source correspondence

* `ex_plane_sphere.tex`, Section 2 (`\label{sec:poly}`, lines
  210–314):
  * Nice polynomial definition (line 212): `IsNicePoly`.
  * Claim `\label{claim:g_indep}` (lines 242–248): `exists_lagrangeNodePoly_notMem_span`.
  * Claim `\label{claim:f_indep}` (lines 250–256): `linearIndependent_interpDegPoly_of_isUnit_det`.
  * Claim `\label{claim:division}` (lines 280–286): `prod_X_sub_C_dvd_sum_sq_interpDegPoly`.
  * Claim `\label{g_indep+}` (lines 305–311):
    `exists_ne_zero_lagrangeNodePoly_notMem_span_bidiagRootMatrix`.
  * Unperturbed Lagrange system (lines 232–293 and 313): `exists_lagrange_polynomials`.
-/

public section

namespace Papers.arxiv_2506_18113

open Polynomial

/-! ### Nice polynomials -/

section NicePoly

/-- A univariate polynomial is *nice* if its linear coefficient (`coeff 1`) vanishes. -/
def IsNicePoly {R : Type*} [Semiring R] (f : Polynomial R) : Prop :=
  f.coeff 1 = 0

/-- Unfolding characterization of `IsNicePoly`. -/
lemma isNicePoly_def {R : Type*} [Semiring R] (f : Polynomial R) :
    IsNicePoly f ↔ f.coeff 1 = 0 := by
  rfl

@[simp, grind =]
lemma isNicePoly_iff {R : Type*} [Semiring R] {f : Polynomial R} :
    IsNicePoly f ↔ f.coeff 1 = 0 := by
  rfl

/-- The zero polynomial is nice. -/
protected lemma IsNicePoly.zero {R : Type*} [Semiring R] :
    IsNicePoly (0 : Polynomial R) := by
  simp

/-- Every constant polynomial `C c` is nice. -/
protected lemma IsNicePoly.C {R : Type*} [Semiring R] (c : R) :
    IsNicePoly (Polynomial.C c) := by
  simp

/-- The constant polynomial `1` is nice. -/
protected lemma IsNicePoly.one {R : Type*} [Semiring R] :
    IsNicePoly (1 : Polynomial R) := by
  rw [isNicePoly_iff, ← C_1, coeff_C_succ]

/-- Every monomial `X ^ k` with `k ≠ 1` is nice. -/
protected lemma IsNicePoly.X_pow {R : Type*} [Semiring R] {k : ℕ} (hk : k ≠ 1) :
    IsNicePoly ((Polynomial.X : Polynomial R) ^ k) := by
  simp [coeff_X_pow, hk.symm]

/-- Nice polynomials are closed under addition. -/
protected lemma IsNicePoly.add {R : Type*} [Semiring R] {f g : Polynomial R}
    (hf : IsNicePoly f) (hg : IsNicePoly g) :
    IsNicePoly (f + g) := by
  rw [isNicePoly_iff, coeff_add, isNicePoly_iff.mp hf, isNicePoly_iff.mp hg, add_zero]

/-- Nice polynomials are closed under negation. -/
protected lemma IsNicePoly.neg {R : Type*} [Ring R] {f : Polynomial R}
    (hf : IsNicePoly f) :
    IsNicePoly (-f) := by
  rw [isNicePoly_iff, coeff_neg, isNicePoly_iff.mp hf, neg_zero]

/-- Nice polynomials are closed under subtraction. -/
protected lemma IsNicePoly.sub {R : Type*} [Ring R] {f g : Polynomial R}
    (hf : IsNicePoly f) (hg : IsNicePoly g) :
    IsNicePoly (f - g) := by
  rw [isNicePoly_iff, coeff_sub, isNicePoly_iff.mp hf, isNicePoly_iff.mp hg, sub_zero]

/-- Nice polynomials are closed under scalar multiplication. -/
protected lemma IsNicePoly.smul {S R : Type*} [Semiring S] [Semiring R] [Module S R]
    {f : Polynomial R} (c : S) (hf : IsNicePoly f) :
    IsNicePoly (c • f) := by
  rw [isNicePoly_iff] at hf ⊢
  change c • f.coeff 1 = 0
  rw [hf, smul_zero]

/-- Nice polynomials are closed under left multiplication by constants `C c`. -/
protected lemma IsNicePoly.C_mul {R : Type*} [Semiring R] {f : Polynomial R}
    (c : R) (hf : IsNicePoly f) :
    IsNicePoly (Polynomial.C c * f) := by
  rw [isNicePoly_iff, coeff_C_mul, isNicePoly_iff.mp hf, mul_zero]

/-- Nice polynomials are closed under finite sums. -/
protected lemma IsNicePoly.sum {ι R : Type*} [Semiring R] {s : Finset ι}
    {f : ι → Polynomial R} (hf : ∀ i ∈ s, IsNicePoly (f i)) :
    IsNicePoly (∑ i ∈ s, f i) := by
  rw [isNicePoly_iff, finsetSum_coeff]
  exact Finset.sum_eq_zero fun i hi ↦ isNicePoly_iff.mp (hf i hi)

/-- If a nonzero nice polynomial `P` over a field has `s.card` distinct nonzero roots in `s` and
`P.natDegree ≤ s.card`, then the sum of reciprocals of elements of `s` vanishes. -/
theorem IsNicePoly.sum_inv_eq_zero_of_eval_eq_zero {F : Type*} [Field F]
    {P : Polynomial F} (hP : P ≠ 0) (hnice : IsNicePoly P) {s : Finset F}
    (h0 : (0 : F) ∉ s) (hroots : ∀ t ∈ s, P.eval t = 0) (hdeg : P.natDegree ≤ s.card) :
    ∑ t ∈ s, t⁻¹ = 0 := by
  classical
  have hdvd : (∏ t ∈ s, (X - C t)) ∣ P := by
    refine Finset.prod_dvd_of_coprime (fun x _ y _ hxy ↦ ?_) fun t ht ↦ ?_
    · exact isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 _ (sub_ne_zero.mpr hxy))
    · exact dvd_iff_isRoot.mpr (hroots t ht)
  obtain ⟨Q, rfl⟩ := hdvd
  have hprod_monic : (∏ t ∈ s, (X - C t)).Monic :=
    monic_prod_of_monic _ _ fun t _ ↦ monic_X_sub_C t
  have hQ_ne : Q ≠ 0 := right_ne_zero_of_mul hP
  have hprod_deg : (∏ t ∈ s, (X - C t)).natDegree = s.card := by
    rw [natDegree_prod_of_monic _ _ fun t _ ↦ monic_X_sub_C t]
    simp
  have hQ_deg : Q.natDegree = 0 := by
    have hmul := natDegree_mul hprod_monic.ne_zero hQ_ne
    omega
  rw [eq_C_of_natDegree_eq_zero hQ_deg] at hQ_ne hnice
  set q := Q.coeff 0
  have hq : q ≠ 0 := by simpa [q] using hQ_ne
  have hderiv0 : (derivative ((∏ t ∈ s, (X - C t)) * C q)).eval 0 = 0 := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative]
    simpa using isNicePoly_iff.mp hnice
  rw [derivative_mul, derivative_C, mul_zero, add_zero, derivative_prod_finset, eval_mul, eval_C,
    eval_finsetSum] at hderiv0
  have hsum0 : ∑ t ∈ s, ∏ u ∈ s.erase t, (-u) = 0 := by
    rcases mul_eq_zero.mp hderiv0 with h1 | h1
    · simpa [eval_prod] using h1
    · exact absurd h1 hq
  have hterm : ∀ t ∈ s, (∏ u ∈ s.erase t, (-u)) / (∏ u ∈ s, (-u)) = -t⁻¹ := by
    intro t ht
    have hpe : (∏ u ∈ s.erase t, (-u)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun u hu ↦
        neg_ne_zero.mpr fun hu0 ↦ h0 (hu0 ▸ Finset.mem_of_mem_erase hu)
    rw [← Finset.mul_prod_erase s (fun u ↦ -u) ht, mul_comm (-t), ← div_div,
      div_self hpe, one_div, inv_neg]
  have hdiv0 : (∑ t ∈ s, ∏ u ∈ s.erase t, (-u)) / (∏ u ∈ s, (-u)) = 0 := by
    rw [hsum0, zero_div]
  rw [Finset.sum_div, Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, neg_eq_zero] at hdiv0
  exact hdiv0

end NicePoly

/-! ### Lagrange node polynomials and degree-`d` interpolants -/

section LagrangeInterpolation

/-- The monic degree-`(d - 1)` polynomial vanishing on `{nodes k | k ≠ j}`. -/
noncomputable def lagrangeNodePoly {F : Type*} [CommRing F] {d : ℕ}
    (nodes : Fin d → F) (j : Fin d) : Polynomial F :=
  ∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (nodes k))

/-- Unfolding equation for `lagrangeNodePoly`. -/
lemma lagrangeNodePoly_def {F : Type*} [CommRing F] {d : ℕ}
    (nodes : Fin d → F) (j : Fin d) :
    lagrangeNodePoly nodes j =
      ∏ k ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (nodes k)) := by
  rfl

/-- Every `lagrangeNodePoly nodes j` is monic. -/
theorem lagrangeNodePoly_monic {F : Type*} [CommRing F] {d : ℕ}
    (nodes : Fin d → F) (j : Fin d) :
    (lagrangeNodePoly nodes j).Monic :=
  monic_prod_of_monic _ _ fun k _ ↦ monic_X_sub_C (nodes k)

/-- Over a nontrivial commutative ring, `lagrangeNodePoly nodes j` has `natDegree = d - 1`. -/
@[simp]
theorem lagrangeNodePoly_natDegree {F : Type*} [CommRing F] [Nontrivial F] {d : ℕ}
    (nodes : Fin d → F) (j : Fin d) :
    (lagrangeNodePoly nodes j).natDegree = d - 1 := by
  rw [lagrangeNodePoly_def, natDegree_prod_of_monic _ _ fun k _ ↦ monic_X_sub_C (nodes k)]
  simp

/-- Over a nontrivial commutative ring, `lagrangeNodePoly nodes j` has degree `d - 1`. -/
@[simp]
theorem lagrangeNodePoly_degree {F : Type*} [CommRing F] [Nontrivial F] {d : ℕ}
    (nodes : Fin d → F) (j : Fin d) :
    (lagrangeNodePoly nodes j).degree = ((d - 1 : ℕ) : WithBot ℕ) := by
  rw [degree_eq_natDegree (lagrangeNodePoly_monic nodes j).ne_zero, lagrangeNodePoly_natDegree]

/-- `lagrangeNodePoly nodes j` vanishes at `nodes k` for all `k ≠ j`. -/
theorem lagrangeNodePoly_eval_of_ne {F : Type*} [CommRing F] {d : ℕ}
    (nodes : Fin d → F) {j k : Fin d} (hkj : k ≠ j) :
    (lagrangeNodePoly nodes j).eval (nodes k) = 0 := by
  rw [lagrangeNodePoly_def, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩) (by simp)

/-- For injective `nodes` over a domain, `lagrangeNodePoly nodes j` is nonzero at `nodes j`. -/
theorem lagrangeNodePoly_eval_same_ne_zero {F : Type*} [CommRing F] [IsDomain F] {d : ℕ}
    {nodes : Fin d → F} (hnodes : Function.Injective nodes) (j : Fin d) :
    (lagrangeNodePoly nodes j).eval (nodes j) ≠ 0 := by
  rw [lagrangeNodePoly_def, eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_
  rw [eval_sub, eval_X, eval_C, sub_ne_zero]
  exact hnodes.ne (Finset.mem_erase.mp hk).1.symm

/-- Over a nontrivial commutative ring, `lagrangeNodePoly nodes j` belongs to `degreeLT F d`. -/
theorem lagrangeNodePoly_mem_degreeLT {F : Type*} [CommRing F] [Nontrivial F] {d : ℕ}
    (nodes : Fin d → F) (j : Fin d) :
    lagrangeNodePoly nodes j ∈ Polynomial.degreeLT F d := by
  have hd : 0 < d := j.pos
  have hlt : d - 1 < d := by omega
  rw [Polynomial.mem_degreeLT, lagrangeNodePoly_degree]
  exact WithBot.coe_lt_coe.mpr hlt

/-- For injective `nodes` over a field, the family `lagrangeNodePoly nodes` is linearly
independent. -/
theorem linearIndependent_lagrangeNodePoly {F : Type*} [Field F] {d : ℕ}
    {nodes : Fin d → F} (hnodes : Function.Injective nodes) :
    LinearIndependent F (lagrangeNodePoly nodes) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have heval : (∑ k : Fin d, c k • lagrangeNodePoly nodes k).eval (nodes j) = 0 := by
    rw [hc, eval_zero]
  rw [eval_finsetSum, Finset.sum_eq_single j] at heval
  · rw [eval_smul, smul_eq_mul] at heval
    exact (mul_eq_zero.mp heval).resolve_right (lagrangeNodePoly_eval_same_ne_zero hnodes j)
  · intro k _ hkj
    simp [lagrangeNodePoly_eval_of_ne nodes hkj.symm]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Lagrange expansion of any polynomial in `degreeLT F d` along injective `nodes`. -/
theorem eq_sum_lagrangeNodePoly_of_mem_degreeLT {F : Type*} [Field F] {d : ℕ}
    {nodes : Fin d → F} (hnodes : Function.Injective nodes)
    {P : Polynomial F} (hP : P ∈ Polynomial.degreeLT F d) :
    P = ∑ k : Fin d,
      C (P.eval (nodes k) / (lagrangeNodePoly nodes k).eval (nodes k)) *
        lagrangeNodePoly nodes k := by
  classical
  let L : Polynomial F := ∑ k : Fin d,
    C (P.eval (nodes k) / (lagrangeNodePoly nodes k).eval (nodes k)) * lagrangeNodePoly nodes k
  have hL_deg : L ∈ Polynomial.degreeLT F d := by
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    rw [← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (lagrangeNodePoly_mem_degreeLT nodes k)
  let Q : Polynomial F := P - L
  have hQ_deg : Q ∈ Polynomial.degreeLT F d := Submodule.sub_mem _ hP hL_deg
  have hQ_eval : ∀ j : Fin d, Q.eval (nodes j) = 0 := fun j ↦ by
    rw [show Q = P - L from rfl, eval_sub, eval_finsetSum, Finset.sum_eq_single j]
    · simp only [eval_mul, eval_C]
      rw [div_mul_cancel₀ _ (lagrangeNodePoly_eval_same_ne_zero hnodes j), sub_self]
    · intro k _ hkj
      simp [lagrangeNodePoly_eval_of_ne nodes hkj.symm]
    · exact fun hj ↦ absurd (Finset.mem_univ j) hj
  have hdvd : (∏ j : Fin d, (X - C (nodes j))) ∣ Q := by
    refine Finset.prod_dvd_of_coprime (fun j _ k _ hjk ↦ ?_) fun j _ ↦ ?_
    · exact isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 _ (sub_ne_zero.mpr (hnodes.ne hjk)))
    · exact dvd_iff_isRoot.mpr (hQ_eval j)
  by_contra hne
  have hQ_ne : Q ≠ 0 := sub_ne_zero.mpr hne
  have hprod_monic : (∏ j : Fin d, (X - C (nodes j))).Monic :=
    monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (nodes j)
  have hprod_ndeg : (∏ j : Fin d, (X - C (nodes j))).natDegree = d := by
    rw [natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (nodes j)]; simp
  have hle : d ≤ Q.natDegree := hprod_ndeg ▸ Polynomial.natDegree_le_of_dvd hdvd hQ_ne
  have hlt : Q.degree < (d : WithBot ℕ) := Polynomial.mem_degreeLT.mp hQ_deg
  rw [degree_eq_natDegree hQ_ne] at hlt
  exact not_lt_of_ge hle (WithBot.coe_lt_coe.mp hlt)

/-- Monic degree-`d` polynomial interpolating row `i` of `A` along `nodes`. -/
noncomputable def interpDegPoly {F : Type*} [Field F] {d : ℕ}
    (nodes : Fin d → F) (A : Matrix (Fin d) (Fin d) F) (i : Fin d) : Polynomial F :=
  (∑ j : Fin d,
    Polynomial.C (A i j / (lagrangeNodePoly nodes j).eval (nodes j)) * lagrangeNodePoly nodes j) +
  ∏ j : Fin d, (Polynomial.X - Polynomial.C (nodes j))

/-- Unfolding equation for `interpDegPoly`. -/
lemma interpDegPoly_def {F : Type*} [Field F] {d : ℕ}
    (nodes : Fin d → F) (A : Matrix (Fin d) (Fin d) F) (i : Fin d) :
    interpDegPoly nodes A i =
      (∑ j : Fin d,
        Polynomial.C (A i j / (lagrangeNodePoly nodes j).eval (nodes j)) *
          lagrangeNodePoly nodes j) +
      ∏ j : Fin d, (Polynomial.X - Polynomial.C (nodes j)) := by
  rfl

/-- Evaluating `interpDegPoly nodes A i` at `nodes j` recovers `A i j`. -/
@[simp]
theorem interpDegPoly_eval {F : Type*} [Field F] {d : ℕ}
    {nodes : Fin d → F} (hnodes : Function.Injective nodes)
    (A : Matrix (Fin d) (Fin d) F) (i j : Fin d) :
    (interpDegPoly nodes A i).eval (nodes j) = A i j := by
  rw [interpDegPoly_def, eval_add, eval_finsetSum, eval_prod]
  have hprod : (∏ k : Fin d, (X - C (nodes k)).eval (nodes j)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  rw [hprod, add_zero, Finset.sum_eq_single j]
  · simp only [eval_mul, eval_C]
    exact div_mul_cancel₀ _ (lagrangeNodePoly_eval_same_ne_zero hnodes j)
  · intro k _ hkj
    simp [lagrangeNodePoly_eval_of_ne nodes hkj.symm]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma sum_lagrange_mem_degreeLT {F : Type*} [Field F] {d : ℕ}
    (nodes : Fin d → F) (A : Matrix (Fin d) (Fin d) F) (i : Fin d) :
    (∑ j : Fin d,
      Polynomial.C (A i j / (lagrangeNodePoly nodes j).eval (nodes j)) *
        lagrangeNodePoly nodes j) ∈ Polynomial.degreeLT F d := by
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rw [← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (lagrangeNodePoly_mem_degreeLT nodes j)

/-- Every `interpDegPoly nodes A i` is monic. -/
theorem interpDegPoly_monic {F : Type*} [Field F] {d : ℕ}
    (nodes : Fin d → F) (A : Matrix (Fin d) (Fin d) F) (i : Fin d) :
    (interpDegPoly nodes A i).Monic := by
  rw [interpDegPoly_def, add_comm]
  have hP_monic : (∏ j : Fin d, (X - C (nodes j))).Monic :=
    monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (nodes j)
  have hP_deg : (∏ j : Fin d, (X - C (nodes j))).degree = (d : WithBot ℕ) := by
    rw [degree_eq_natDegree hP_monic.ne_zero,
      natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (nodes j)]
    simp
  refine hP_monic.add_of_left ?_
  rw [hP_deg]
  exact Polynomial.mem_degreeLT.mp (sum_lagrange_mem_degreeLT nodes A i)

/-- Every `interpDegPoly nodes A i` has degree `d`. -/
@[simp]
theorem interpDegPoly_degree {F : Type*} [Field F] {d : ℕ}
    (nodes : Fin d → F) (A : Matrix (Fin d) (Fin d) F) (i : Fin d) :
    (interpDegPoly nodes A i).degree = (d : WithBot ℕ) := by
  rw [interpDegPoly_def]
  have hP_monic : (∏ j : Fin d, (X - C (nodes j))).Monic :=
    monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (nodes j)
  have hP_deg : (∏ j : Fin d, (X - C (nodes j))).degree = (d : WithBot ℕ) := by
    rw [degree_eq_natDegree hP_monic.ne_zero,
      natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (nodes j)]
    simp
  have hlt : (∑ j : Fin d,
      C (A i j / (lagrangeNodePoly nodes j).eval (nodes j)) * lagrangeNodePoly nodes j).degree <
      (∏ j : Fin d, (X - C (nodes j))).degree := by
    rw [hP_deg]
    exact Polynomial.mem_degreeLT.mp (sum_lagrange_mem_degreeLT nodes A i)
  rw [degree_add_eq_right_of_degree_lt hlt, hP_deg]

/-- Every `interpDegPoly nodes A i` has `natDegree = d`. -/
@[simp]
theorem interpDegPoly_natDegree {F : Type*} [Field F] {d : ℕ}
    (nodes : Fin d → F) (A : Matrix (Fin d) (Fin d) F) (i : Fin d) :
    (interpDegPoly nodes A i).natDegree = d :=
  natDegree_eq_of_degree_eq_some (interpDegPoly_degree nodes A i)

/-- Differences of two `interpDegPoly` polynomials have degree strictly less than `d`. -/
theorem interpDegPoly_sub_mem_degreeLT {F : Type*} [Field F] {d : ℕ}
    (nodes : Fin d → F) (A : Matrix (Fin d) (Fin d) F) (i₁ i₂ : Fin d) :
    interpDegPoly nodes A i₁ - interpDegPoly nodes A i₂ ∈ Polynomial.degreeLT F d := by
  rw [interpDegPoly_def, interpDegPoly_def, add_sub_add_right_eq_sub]
  exact Submodule.sub_mem _ (sum_lagrange_mem_degreeLT nodes A i₁)
    (sum_lagrange_mem_degreeLT nodes A i₂)

/-- At least one Lagrange node polynomial `lagrangeNodePoly nodes j` does not lie in the linear
span of `interpDegPoly nodes A`. -/
theorem exists_lagrangeNodePoly_notMem_span {F : Type*} [Field F] {d : ℕ} (hd : 1 ≤ d)
    {nodes : Fin d → F} (hnodes : Function.Injective nodes)
    (A : Matrix (Fin d) (Fin d) F) :
    ∃ j : Fin d,
      lagrangeNodePoly nodes j ∉ Submodule.span F (Set.range (interpDegPoly nodes A)) := by
  by_contra! hmem
  set W := Submodule.span F (Set.range (lagrangeNodePoly nodes))
  set V := Submodule.span F (Set.range (interpDegPoly nodes A))
  have hWV : W ≤ V := Submodule.span_le.mpr (Set.forall_mem_range.mpr hmem)
  have hfinV : FiniteDimensional F V :=
    Module.Finite.span_of_finite F (Set.finite_range _)
  have hrankV : Module.finrank F V ≤ d := by
    have hcard := finrank_range_le_card (R := F) (interpDegPoly nodes A)
    rw [Fintype.card_fin] at hcard
    exact hcard
  have hrankW : Module.finrank F W = d := by
    simpa [W] using finrank_span_eq_card (linearIndependent_lagrangeNodePoly hnodes)
  have hEq : W = V := Submodule.eq_of_le_of_finrank_le hWV (hrankV.trans hrankW.symm.le)
  let i₀ : Fin d := ⟨0, by omega⟩
  have hi₀_V : interpDegPoly nodes A i₀ ∈ V := Submodule.subset_span (Set.mem_range_self i₀)
  have hW_deg : W ≤ Polynomial.degreeLT F d :=
    Submodule.span_le.mpr (Set.forall_mem_range.mpr (lagrangeNodePoly_mem_degreeLT nodes))
  have hi₀_deg : (interpDegPoly nodes A i₀).degree < (d : WithBot ℕ) :=
    Polynomial.mem_degreeLT.mp (hW_deg (hEq.symm ▸ hi₀_V))
  rw [interpDegPoly_degree] at hi₀_deg
  exact lt_irrefl _ hi₀_deg

/-- If `A` has unit determinant, then `interpDegPoly nodes A` is linearly independent. -/
theorem linearIndependent_interpDegPoly_of_isUnit_det {F : Type*} [Field F] {d : ℕ}
    {nodes : Fin d → F} (hnodes : Function.Injective nodes)
    {A : Matrix (Fin d) (Fin d) F} (hA : IsUnit A.det) :
    LinearIndependent F (interpDegPoly nodes A) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hmul : (Matrix.transpose A).mulVec c = 0 := by
    ext j
    have heval : (∑ i : Fin d, c i • interpDegPoly nodes A i).eval (nodes j) = 0 := by
      rw [hc, eval_zero]
    rw [eval_finsetSum] at heval
    simpa [Matrix.mulVec, dotProduct, mul_comm, interpDegPoly_eval hnodes] using heval
  have hdetT : (Matrix.transpose A).det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact hA.ne_zero
  have hc0 : c = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdetT hmul
  intro i
  exact congrFun hc0 i

/-- If every column of `A` has sum of squares equal to `0`, then `∏ j, (X - C (nodes j))` divides
`∑ i, (interpDegPoly nodes A i) ^ 2`. -/
theorem prod_X_sub_C_dvd_sum_sq_interpDegPoly {F : Type*} [Field F] {d : ℕ}
    {nodes : Fin d → F} (hnodes : Function.Injective nodes)
    {A : Matrix (Fin d) (Fin d) F}
    (hcol : ∀ j : Fin d, ∑ i : Fin d, (A i j) ^ 2 = 0) :
    (∏ j : Fin d, (Polynomial.X - Polynomial.C (nodes j))) ∣
      ∑ i : Fin d, (interpDegPoly nodes A i) ^ 2 := by
  classical
  refine Finset.prod_dvd_of_coprime (fun j _ k _ hjk ↦ ?_) fun j _ ↦ ?_
  · exact isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 _ (sub_ne_zero.mpr (hnodes.ne hjk)))
  · rw [dvd_iff_isRoot, IsRoot.def, eval_finsetSum]
    simpa [eval_pow, interpDegPoly_eval hnodes] using hcol j

end LagrangeInterpolation

/-! ### Cyclic-bidiagonal evaluation matrix and refined span exclusion -/

section BidiagMatrix

/-- Cyclic-bidiagonal `d × d` matrix with `1` on the diagonal, `α` on the subdiagonal
`i = j + 1`, `s * α` in the top-right corner `(0, d - 1)`, and `0` elsewhere. -/
def bidiagRootMatrix {F : Type*} [Ring F] {d : ℕ} (α s : F) :
    Matrix (Fin d) (Fin d) F :=
  Matrix.of fun i j ↦
    if i = j then 1
    else if i.val = j.val + 1 then α
    else if i.val = 0 ∧ j.val + 1 = d then s * α
    else 0

/-- Unfolding equation for `bidiagRootMatrix`. -/
lemma bidiagRootMatrix_def {F : Type*} [Ring F] {d : ℕ} (α s : F) :
    bidiagRootMatrix (d := d) α s = Matrix.of fun i j ↦
      if i = j then 1
      else if i.val = j.val + 1 then α
      else if i.val = 0 ∧ j.val + 1 = d then s * α
      else 0 := by
  rfl

@[simp, grind =]
lemma bidiagRootMatrix_apply {F : Type*} [Ring F] {d : ℕ} (α s : F) (i j : Fin d) :
    bidiagRootMatrix α s i j =
      if i = j then 1
      else if i.val = j.val + 1 then α
      else if i.val = 0 ∧ j.val + 1 = d then s * α
      else 0 := by
  rfl

/-- For `2 ≤ d`, `α ^ 2 + 1 = 0`, and `s ^ 2 = 1`, every column of `bidiagRootMatrix α s` has
sum of squares equal to `0`. -/
theorem sum_sq_col_bidiagRootMatrix {F : Type*} [CommRing F] {d : ℕ} (hd : 2 ≤ d)
    {α s : F} (hα : α ^ 2 + 1 = 0) (hs : s ^ 2 = 1) (j : Fin d) :
    ∑ i : Fin d, (bidiagRootMatrix α s i j) ^ 2 = 0 := by
  classical
  by_cases hj : j.val + 1 < d
  · let i₂ : Fin d := ⟨j.val + 1, hj⟩
    have hji₂ : j ≠ i₂ := fun h ↦ by
      have hv : j.val = j.val + 1 := congrArg Fin.val h
      omega
    have hrest : ∀ i : Fin d, i ≠ j → i ≠ i₂ → (bidiagRootMatrix α s i j) ^ 2 = 0 := by
      intro i hij hii₂
      have hval : i.val ≠ j.val + 1 := fun hv ↦ hii₂ (Fin.ext hv)
      have hlast : j.val + 1 ≠ d := by omega
      simp [bidiagRootMatrix_apply, hij, hval, hlast]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hji₂.symm, Finset.mem_univ i₂⟩)]
    have hzero : ∑ i ∈ (Finset.univ.erase j).erase i₂, (bidiagRootMatrix α s i j) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rcases Finset.mem_erase.mp hi with ⟨hii₂, hi'⟩
      exact hrest i (Finset.mem_erase.mp hi').1 hii₂
    have hi₂_val : bidiagRootMatrix α s i₂ j = α := by
      have hv : i₂.val = j.val + 1 := rfl
      simp [bidiagRootMatrix_apply, hji₂.symm, hv]
    have hj_val : bidiagRootMatrix α s j j = 1 := by simp [bidiagRootMatrix_apply]
    rw [hzero, add_zero, hj_val, hi₂_val]
    linear_combination hα
  · have hlast : j.val + 1 = d := by omega
    let i₀ : Fin d := ⟨0, by omega⟩
    have hji₀ : j ≠ i₀ := fun h ↦ by
      have hv : j.val = 0 := congrArg Fin.val h
      omega
    have hrest : ∀ i : Fin d, i ≠ j → i ≠ i₀ → (bidiagRootMatrix α s i j) ^ 2 = 0 := by
      intro i hij hii₀
      have hval : i.val ≠ j.val + 1 := by omega
      have hv0 : i.val ≠ 0 := fun hv ↦ hii₀ (Fin.ext hv)
      simp [bidiagRootMatrix_apply, hij, hval, hv0]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hji₀.symm, Finset.mem_univ i₀⟩)]
    have hzero : ∑ i ∈ (Finset.univ.erase j).erase i₀, (bidiagRootMatrix α s i j) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rcases Finset.mem_erase.mp hi with ⟨hii₀, hi'⟩
      exact hrest i (Finset.mem_erase.mp hi').1 hii₀
    have hi₀_val : bidiagRootMatrix α s i₀ j = s * α := by
      have hv0 : i₀.val = 0 := rfl
      have hv1 : i₀.val ≠ j.val + 1 := by omega
      have hd0 : 0 ≠ d := by omega
      simp [bidiagRootMatrix_apply, hji₀.symm, hv0, hlast, hd0]
    have hj_val : bidiagRootMatrix α s j j = 1 := by simp [bidiagRootMatrix_apply]
    rw [hzero, add_zero, hj_val, hi₀_val, one_pow, mul_pow, hs, one_mul]
    linear_combination hα

/-- For `2 ≤ d`, the determinants of `bidiagRootMatrix α 1` and `bidiagRootMatrix α (-1)` sum
to `2`. -/
theorem det_bidiagRootMatrix_one_add_neg_one {F : Type*} [CommRing F] {d : ℕ} (hd : 2 ≤ d)
    (α : F) :
    (bidiagRootMatrix (d := d) α 1).det + (bidiagRootMatrix (d := d) α (-1)).det = 2 := by
  let i₀ : Fin d := ⟨0, by omega⟩
  set M₀ := bidiagRootMatrix (d := d) α 0
  have h1 : bidiagRootMatrix (d := d) α 1 =
      Matrix.updateRow M₀ i₀ (bidiagRootMatrix (d := d) α 1 i₀) := by
    ext i j
    by_cases hi : i = i₀
    · subst hi; simp
    · have hv : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
      simp [Matrix.updateRow_ne hi, M₀, bidiagRootMatrix_apply, hv]
  have hneg1 : bidiagRootMatrix (d := d) α (-1) =
      Matrix.updateRow M₀ i₀ (bidiagRootMatrix (d := d) α (-1) i₀) := by
    ext i j
    by_cases hi : i = i₀
    · subst hi; simp
    · have hv : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
      simp [Matrix.updateRow_ne hi, M₀, bidiagRootMatrix_apply, hv]
  have hrow_sum : bidiagRootMatrix (d := d) α 1 i₀ + bidiagRootMatrix (d := d) α (-1) i₀ =
      (2 : F) • M₀ i₀ := by
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, M₀, bidiagRootMatrix_apply]
    split_ifs <;> ring
  have hlow : M₀.IsLowerTriangular := by
    intro i j hij
    have hij_lt : i.val < j.val := hij
    have hne : i ≠ j := fun h ↦ by
      have := congrArg Fin.val h
      omega
    have hv : i.val ≠ j.val + 1 := by omega
    simp [M₀, bidiagRootMatrix_apply, hne, hv]
  have hdet0 : M₀.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular M₀ hlow]
    exact Finset.prod_eq_one fun i _ ↦ by simp [M₀, bidiagRootMatrix_apply]
  rw [h1, hneg1, ← Matrix.det_updateRow_add, hrow_sum, Matrix.det_updateRow_smul,
    Matrix.updateRow_eq_self, hdet0, mul_one]

/-- Over a field of characteristic not `2` with `2 ≤ d`, there exists `s ∈ {1, -1}` such that
`bidiagRootMatrix α s` has unit determinant. -/
theorem exists_sign_isUnit_det_bidiagRootMatrix {F : Type*} [Field F] {d : ℕ} (hd : 2 ≤ d)
    (h2 : (2 : F) ≠ 0) (α : F) :
    ∃ s : F, (s = 1 ∨ s = -1) ∧ IsUnit (bidiagRootMatrix (d := d) α s).det := by
  by_contra! hall
  have hd1 : (bidiagRootMatrix (d := d) α 1).det = 0 := by
    simpa [isUnit_iff_ne_zero] using hall 1 (Or.inl rfl)
  have hd2 : (bidiagRootMatrix (d := d) α (-1)).det = 0 := by
    simpa [isUnit_iff_ne_zero] using hall (-1) (Or.inr rfl)
  have hsum := det_bidiagRootMatrix_one_add_neg_one hd α
  rw [hd1, hd2, add_zero] at hsum
  exact h2 hsum.symm

/-- For `2 ≤ d`, `(2 : F) ≠ 0`, `α ^ 2 + 1 = 0`, and injective `nodes`, there exists `j : Fin d`
with `j.val ≠ 0` such that `lagrangeNodePoly nodes j` lies outside the linear span of
`interpDegPoly nodes (bidiagRootMatrix α s)`. -/
theorem exists_ne_zero_lagrangeNodePoly_notMem_span_bidiagRootMatrix
    {F : Type*} [Field F] {d : ℕ} (hd : 2 ≤ d) (h2 : (2 : F) ≠ 0)
    {α : F} (hα : α ^ 2 + 1 = 0) (s : F)
    {nodes : Fin d → F} (hnodes : Function.Injective nodes) :
    ∃ j : Fin d, j.val ≠ 0 ∧
      lagrangeNodePoly nodes j ∉
        Submodule.span F (Set.range (interpDegPoly nodes (bidiagRootMatrix α s))) := by
  classical
  by_contra! hmem
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hi₁₀ : i₁ ≠ i₀ := fun h ↦ by have hv : (1 : ℕ) = 0 := congrArg Fin.val h; omega
  set f := interpDegPoly nodes (bidiagRootMatrix α s)
  set V := Submodule.span F (Set.range f)
  have hα_ne_one : α - 1 ≠ 0 := fun hsub ↦ by
    rw [sub_eq_zero.mp hsub, one_pow, one_add_one_eq_two] at hα; exact h2 hα
  have hdiff_eval : (f i₁ - f i₀).eval (nodes i₀) = α - 1 := by
    rw [eval_sub, interpDegPoly_eval hnodes, interpDegPoly_eval hnodes]
    have hv : i₁.val = i₀.val + 1 := rfl
    simp [bidiagRootMatrix_apply, hi₁₀, hv]
  have hP_mem : f i₁ - f i₀ ∈ V := Submodule.sub_mem _
    (Submodule.subset_span (Set.mem_range_self i₁))
    (Submodule.subset_span (Set.mem_range_self i₀))
  have hexp := eq_sum_lagrangeNodePoly_of_mem_degreeLT hnodes
    (interpDegPoly_sub_mem_degreeLT nodes (bidiagRootMatrix α s) i₁ i₀)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hexp
  set c : Fin d → F := fun k ↦
    (f i₁ - f i₀).eval (nodes k) / (lagrangeNodePoly nodes k).eval (nodes k)
  have hrest_mem : (∑ k ∈ Finset.univ.erase i₀, C (c k) * lagrangeNodePoly nodes k) ∈ V := by
    refine Submodule.sum_mem _ fun k hk ↦ ?_
    have hkv : k.val ≠ 0 := fun hv ↦ (Finset.mem_erase.mp hk).1 (Fin.ext hv)
    rw [← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (hmem k hkv)
  have hc₀_smul : c i₀ • lagrangeNodePoly nodes i₀ ∈ V := by
    rw [smul_eq_C_mul, show C (c i₀) * lagrangeNodePoly nodes i₀ =
      (f i₁ - f i₀) - ∑ k ∈ Finset.univ.erase i₀, C (c k) * lagrangeNodePoly nodes k by
      linear_combination -hexp]
    exact Submodule.sub_mem _ hP_mem hrest_mem
  have hc₀_ne : c i₀ ≠ 0 := by
    dsimp only [c]; rw [hdiff_eval]
    exact div_ne_zero hα_ne_one (lagrangeNodePoly_eval_same_ne_zero hnodes i₀)
  have hg₀_mem : lagrangeNodePoly nodes i₀ ∈ V := by
    simpa [inv_smul_smul₀ hc₀_ne] using Submodule.smul_mem V (c i₀)⁻¹ hc₀_smul
  obtain ⟨j, hj_notMem⟩ := exists_lagrangeNodePoly_notMem_span (by omega : 1 ≤ d) hnodes
    (bidiagRootMatrix α s)
  by_cases hj0 : j = i₀
  · exact hj_notMem (hj0 ▸ hg₀_mem)
  · exact hj_notMem (hmem j fun hv ↦ hj0 (Fin.ext hv))

/-- For `2 ≤ d` and `(d + 1).factorial < p`, none of the node polynomials on `0, 1, ..., d - 1`
in `ZMod p` is nice. -/
theorem not_isNicePoly_lagrangeNodePoly_natCast {d p : ℕ} (hd : 2 ≤ d) [Fact p.Prime]
    (hp_gt : (d + 1).factorial < p) (j : Fin d) :
    ¬ IsNicePoly (lagrangeNodePoly (fun k : Fin d ↦ (k.val : ZMod p)) j) := by
  classical
  have hd_lt_p : d < p := by
    have h2 : d + 1 ≤ (d + 1).factorial := Nat.self_le_factorial (d + 1)
    omega
  set nodes : Fin d → ZMod p := fun k ↦ (k.val : ZMod p)
  have hnodes : Function.Injective nodes := by
    intro a b hab
    apply Fin.ext
    have ha : a.val < p := lt_trans a.isLt hd_lt_p
    have hb : b.val < p := lt_trans b.isLt hd_lt_p
    simpa [nodes, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using
      congrArg ZMod.val hab
  by_cases hj0 : j.val = 0
  · intro hnice
    let s : Finset (ZMod p) := (Finset.univ.erase j).image nodes
    have h0_not_mem : (0 : ZMod p) ∉ s := by
      simp only [s, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
      rintro ⟨k, hkj, hk0⟩
      have hkv_ne : k.val ≠ 0 := fun hv ↦ hkj (Fin.ext (hv.trans hj0.symm))
      have hkp : k.val < p := lt_trans k.isLt hd_lt_p
      have hdiv : p ∣ k.val := (ZMod.natCast_eq_zero_iff k.val p).mp hk0
      exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hkv_ne) hdiv) (by omega)
    have hroots : ∀ t ∈ s, (lagrangeNodePoly nodes j).eval t = 0 := by
      simp only [s, Finset.forall_mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
      exact fun k hkj ↦ lagrangeNodePoly_eval_of_ne nodes hkj
    have hs_card : s.card = d - 1 := by
      rw [Finset.card_image_of_injective _ hnodes]; simp
    have hdeg_le : (lagrangeNodePoly nodes j).natDegree ≤ s.card := by
      rw [lagrangeNodePoly_natDegree, hs_card]
    have hsum_inv := IsNicePoly.sum_inv_eq_zero_of_eval_eq_zero
      (lagrangeNodePoly_monic nodes j).ne_zero hnice h0_not_mem hroots hdeg_le
    rw [Finset.sum_image (fun a _ b _ hab ↦ hnodes hab)] at hsum_inv
    set F := (d - 1).factorial
    have hmul : (F : ZMod p) * ∑ k ∈ Finset.univ.erase j, (nodes k)⁻¹ = 0 := by
      rw [hsum_inv, mul_zero]
    rw [Finset.mul_sum] at hmul
    have hterm : ∀ k ∈ Finset.univ.erase j,
        (F : ZMod p) * (nodes k)⁻¹ = ((F / k.val : ℕ) : ZMod p) := by
      intro k hk
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hkv_ne : k.val ≠ 0 := fun hv ↦ hkj (Fin.ext (hv.trans hj0.symm))
      have hkv_pos : 0 < k.val := Nat.pos_of_ne_zero hkv_ne
      have hdvd : k.val ∣ F := Nat.dvd_factorial hkv_pos (by omega)
      have hkne0 : (k.val : ZMod p) ≠ 0 := fun hz ↦
        absurd (Nat.le_of_dvd hkv_pos ((ZMod.natCast_eq_zero_iff k.val p).mp hz))
          (not_le_of_gt (lt_trans k.isLt hd_lt_p))
      have hF : (F : ZMod p) = ((F / k.val : ℕ) : ZMod p) * (k.val : ZMod p) := by
        rw [← Nat.cast_mul, Nat.div_mul_cancel hdvd]
      simpa [nodes, hF] using mul_inv_cancel_right₀ hkne0 ((F / k.val : ℕ) : ZMod p)
    rw [Finset.sum_congr rfl hterm, ← Nat.cast_sum] at hmul
    set N := ∑ k ∈ Finset.univ.erase j, F / k.val
    have hN_pos : 0 < N := by
      let k₁ : Fin d := ⟨1, by omega⟩
      have hk₁_mem : k₁ ∈ Finset.univ.erase j := by
        refine Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ k₁⟩
        have hv : (1 : ℕ) = j.val := congrArg Fin.val h
        omega
      have hk₁_pos : 0 < F / k₁.val := by
        simpa [k₁] using Nat.factorial_pos (d - 1)
      have hle_N : F / k₁.val ≤ N :=
        Finset.single_le_sum (f := fun k : Fin d ↦ F / k.val) (fun _ _ ↦ Nat.zero_le _) hk₁_mem
      exact lt_of_lt_of_le hk₁_pos hle_N
    have hN_lt_p : N < p := by
      have hle1 : N ≤ (d - 1) * F := by
        simpa [Finset.card_erase_of_mem (Finset.mem_univ j)] using
          (Finset.sum_le_sum fun k (_ : k ∈ Finset.univ.erase j) ↦ Nat.div_le_self F k.val)
      have hle2 : (d - 1) * F ≤ d * F := Nat.mul_le_mul_right F (by omega)
      have hfac2 : d * F = d.factorial := by
        dsimp only [F]
        have hd_succ : d = (d - 1) + 1 := by omega
        conv_rhs => rw [hd_succ, Nat.factorial_succ]
        rw [← hd_succ]
      have hle3 : d.factorial ≤ (d + 1).factorial := Nat.factorial_le (by omega)
      exact lt_of_le_of_lt (hle1.trans ((hle2.trans_eq hfac2).trans hle3)) hp_gt
    exact absurd (Nat.le_of_dvd hN_pos ((ZMod.natCast_eq_zero_iff N p).mp hmul)) (by omega)
  · intro hnice
    let i₀ : Fin d := ⟨0, by omega⟩
    have hi₀_mem : i₀ ∈ Finset.univ.erase j := by
      refine Finset.mem_erase.mpr ⟨fun h ↦ hj0 ?_, Finset.mem_univ i₀⟩
      exact (congrArg Fin.val h).symm
    have hprod : lagrangeNodePoly nodes j =
        X * ∏ k ∈ (Finset.univ.erase j).erase i₀, (X - C (nodes k)) := by
      rw [lagrangeNodePoly_def, ← Finset.mul_prod_erase _ _ hi₀_mem]
      simp [nodes, i₀]
    have hcoeff1 : (lagrangeNodePoly nodes j).coeff 1 =
        (∏ k ∈ (Finset.univ.erase j).erase i₀, (X - C (nodes k))).eval 0 := by
      rw [hprod, coeff_X_mul, coeff_zero_eq_eval_zero]
    rw [isNicePoly_iff, hcoeff1, eval_prod] at hnice
    refine Finset.prod_ne_zero_iff.mpr (fun k hk ↦ ?_) hnice
    have hki₀ : k ≠ i₀ := (Finset.mem_erase.mp hk).1
    have hkv_ne : k.val ≠ 0 := fun hv ↦ hki₀ (Fin.ext hv)
    have hkv_pos : 0 < k.val := Nat.pos_of_ne_zero hkv_ne
    have hkv_lt : k.val < p := lt_trans k.isLt hd_lt_p
    simp only [eval_sub, eval_X, eval_C, zero_sub, neg_ne_zero, nodes]
    exact fun hz ↦ absurd (Nat.le_of_dvd hkv_pos ((ZMod.natCast_eq_zero_iff k.val p).mp hz))
      (by omega)

/-- **Unperturbed Lagrange polynomial system**: for every integer $d \ge 2$ and prime
$p \equiv 1 \pmod{4}$ with $(d + 1)! < p$, the cyclic-bidiagonal Lagrange interpolation
construction produces $f_1, \dots, f_d, g, h \in \mathbb{F}_p[t]$ satisfying
$\sum_i f_i^2 = g h$, degrees $(d, \dots, d, d - 1, d + 1)$, linear independence of
$(f_1, \dots, f_d, g, h)$, $g(0) = 0$, and $\neg \mathrm{IsNicePoly}\,g$. -/
theorem exists_lagrange_polynomials {d p : ℕ} (hd : 2 ≤ d) [Fact p.Prime]
    (hp_mod : p % 4 = 1) (hp_gt : (d + 1).factorial < p) :
    ∃ (f : Fin d → Polynomial (ZMod p)) (g h : Polynomial (ZMod p)),
      (∑ i : Fin d, (f i) ^ 2 = g * h) ∧
      (∀ i : Fin d, (f i).degree = (d : WithBot ℕ)) ∧
      g.degree = ((d - 1 : ℕ) : WithBot ℕ) ∧
      h.degree = ((d + 1 : ℕ) : WithBot ℕ) ∧
      LinearIndependent (ZMod p) (Fin.snoc (Fin.snoc f g) h) ∧
      g.eval 0 = 0 ∧
      ¬ IsNicePoly g := by
  classical
  have hd_lt_p : d < p := lt_of_le_of_lt (by
    have := Nat.self_le_factorial (d + 1); omega) hp_gt
  have h2 : (2 : ZMod p) ≠ 0 := fun hz ↦
    absurd (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast hz)))
      (by omega)
  obtain ⟨α, hα'⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
  have hα : α ^ 2 + 1 = 0 := by linear_combination -hα'
  obtain ⟨s, hs_or, hdet⟩ := exists_sign_isUnit_det_bidiagRootMatrix hd h2 α
  have hs_sq : s ^ 2 = 1 := by rcases hs_or with rfl | rfl <;> norm_num
  let nodes : Fin d → ZMod p := fun k ↦ (k.val : ZMod p)
  have hnodes : Function.Injective nodes := fun a b hab ↦ Fin.ext <| by
    have ha : a.val < p := lt_trans a.isLt hd_lt_p
    have hb : b.val < p := lt_trans b.isLt hd_lt_p
    simpa [nodes, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using
      congrArg ZMod.val hab
  let f : Fin d → Polynomial (ZMod p) := interpDegPoly nodes (bidiagRootMatrix α s)
  have hf_deg : ∀ i : Fin d, (f i).degree = (d : WithBot ℕ) :=
    interpDegPoly_degree nodes (bidiagRootMatrix α s)
  have hf_indep : LinearIndependent (ZMod p) f :=
    linearIndependent_interpDegPoly_of_isUnit_det hnodes hdet
  obtain ⟨j, hj_ne0, hg_not_mem⟩ :=
    exists_ne_zero_lagrangeNodePoly_notMem_span_bidiagRootMatrix hd h2 hα s hnodes
  let g : Polynomial (ZMod p) := lagrangeNodePoly nodes j
  have hg_deg : g.degree = ((d - 1 : ℕ) : WithBot ℕ) := lagrangeNodePoly_degree nodes j
  have hg_monic : g.Monic := lagrangeNodePoly_monic nodes j
  have hg_dvd_prod : g ∣ ∏ k : Fin d, (X - C (nodes k)) :=
    ⟨X - C (nodes j), (Finset.mul_prod_erase Finset.univ (fun k ↦ X - C (nodes k))
      (Finset.mem_univ j)).symm.trans (mul_comm _ _)⟩
  have hprod_dvd : (∏ k : Fin d, (X - C (nodes k))) ∣ ∑ i : Fin d, (f i) ^ 2 :=
    prod_X_sub_C_dvd_sum_sq_interpDegPoly hnodes (sum_sq_col_bidiagRootMatrix hd hα hs_sq)
  obtain ⟨h, hh_eq⟩ := hg_dvd_prod.trans hprod_dvd
  have hsq_monic : ∀ i : Fin d, ((f i) ^ 2).Monic :=
    fun i ↦ (interpDegPoly_monic nodes (bidiagRootMatrix α s) i).pow 2
  have hsq_ndeg : ∀ i : Fin d, ((f i) ^ 2).natDegree = 2 * d := fun i ↦ by
    rw [natDegree_pow' (by
      rw [(interpDegPoly_monic _ _ i).leadingCoeff, one_pow]; exact one_ne_zero),
      interpDegPoly_natDegree, mul_comm]
  have hsum_c2d : (∑ i : Fin d, (f i) ^ 2).coeff (2 * d) ≠ 0 := by
    rw [finsetSum_coeff]
    have hterm : ∀ i : Fin d, ((f i) ^ 2).coeff (2 * d) = 1 := fun i ↦ by
      rw [← hsq_ndeg i]; exact hsq_monic i
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_one]
    exact fun hdz ↦ absurd (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff d p).mp hdz))
      (by omega)
  have hsum_gt : ∀ m : ℕ, 2 * d < m → (∑ i : Fin d, (f i) ^ 2).coeff m = 0 := fun m hm ↦ by
    rw [finsetSum_coeff]
    exact Finset.sum_eq_zero fun i _ ↦ coeff_eq_zero_of_natDegree_lt (by rw [hsq_ndeg i]; omega)
  have hgh_deg : (g * h).degree = ((2 * d : ℕ) : WithBot ℕ) := by
    rw [← hh_eq]
    exact le_antisymm
      ((degree_le_iff_coeff_zero _ (2 * d)).mpr fun m hm ↦ hsum_gt m (WithBot.coe_lt_coe.mp hm))
      (le_degree_of_ne_zero hsum_c2d)
  have hh_deg : h.degree = ((d + 1 : ℕ) : WithBot ℕ) := by
    have hh_ne : h ≠ 0 := fun hz ↦ by
      rw [hz, mul_zero, degree_zero] at hgh_deg; exact WithBot.bot_ne_coe hgh_deg
    have hnat_gh : (g * h).natDegree = 2 * d := natDegree_eq_of_degree_eq_some hgh_deg
    have hnat_g : g.natDegree = d - 1 := natDegree_eq_of_degree_eq_some hg_deg
    rw [natDegree_mul hg_monic.ne_zero hh_ne, hnat_g] at hnat_gh
    rw [degree_eq_natDegree hh_ne, show h.natDegree = d + 1 by omega]
  have hfg_indep : LinearIndependent (ZMod p) (Fin.snoc f g) := hf_indep.finSnoc hg_not_mem
  have hh_not_mem : h ∉ Submodule.span (ZMod p) (Set.range (Fin.snoc f g)) := fun hh_mem ↦ by
    have hdegLE : Submodule.span (ZMod p) (Set.range (Fin.snoc f g)) ≤
        Polynomial.degreeLE (ZMod p) d := by
      refine Submodule.span_le.mpr (Set.forall_mem_range.mpr fun k ↦ ?_)
      change (Fin.snoc f g : Fin (d + 1) → Polynomial (ZMod p)) k ∈ Polynomial.degreeLE (ZMod p) d
      rw [Polynomial.mem_degreeLE]
      refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · rw [Fin.snoc_last, hg_deg]; exact WithBot.coe_le_coe.mpr (by omega : d - 1 ≤ d)
      · rw [Fin.snoc_castSucc]; exact (hf_deg i).le
    have hh_le : h.degree ≤ (d : WithBot ℕ) := Polynomial.mem_degreeLE.mp (hdegLE hh_mem)
    rw [hh_deg] at hh_le
    have hbad : d + 1 ≤ d := WithBot.coe_le_coe.mp hh_le
    omega
  have hg0 : g.eval 0 = 0 := by
    let i₀ : Fin d := ⟨0, by omega⟩
    have hi₀_ne : i₀ ≠ j := fun h ↦ hj_ne0 (congrArg Fin.val h).symm
    simpa [nodes, i₀] using lagrangeNodePoly_eval_of_ne nodes hi₀_ne
  exact ⟨f, g, h, hh_eq, hf_deg, hg_deg, hh_deg, hfg_indep.finSnoc hh_not_mem, hg0,
    not_isNicePoly_lagrangeNodePoly_natCast hd hp_gt j⟩

end BidiagMatrix

end Papers.arxiv_2506_18113

end
