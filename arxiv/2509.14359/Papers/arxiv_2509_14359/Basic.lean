module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hakop Hakopian, Anush Khachatryan, "On the extension of a class of Hermite multivariate
interpolation problems", arXiv:2509.14359, https://arxiv.org/abs/2509.14359. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.MvPolynomial.Basic
public import TauCeti.Algebra.MvPolynomial.HasseDeriv.Basic
public import TauCeti.RingTheory.MvPolynomial.OrderAt
public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

import PaperLib.Algebra.MvPolynomial.HasseDeriv
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Instances.Matrix

/-!
# Hermite Multivariate Interpolation: Foundations, Solvability, and Lifting

This module develops the foundational definitions and general results of Section 1.1 of
Hakopian and Khachatryan (*On the extension of a class of Hermite multivariate interpolation
problems*, `arXiv:2509.14359`): polynomial spaces $\Pi_n^k$, multi-index partial derivatives
$D^\alpha p$, Hermite interpolation schemes $\mathcal{N}$, $n$-solvability, $n$-independence and
the Lagrange interpolation formula, $n$-correctness, exact and $(<)$-schemes, extensions by simple
points avoiding a nonzero polynomial, and perturbation openness.

## Main declarations

* `Papers.arxiv_2509_14359.tri`, `Papers.arxiv_2509_14359.pointParamCount`,
  `Papers.arxiv_2509_14359.schemeCard`, `Papers.arxiv_2509_14359.schemeMult`: triangular numbers
  $\overline{n}$, per-point parameter counts $(n_i - 1)^{(k)}$, scheme cardinality
  $\mathcal{N}_\#^k$, and zero-padded multiplicities.
* `Papers.arxiv_2509_14359.multiPDeriv`,
  `Papers.arxiv_2509_14359.multiPDeriv_eq_smul_hasseDeriv`,
  `Papers.arxiv_2509_14359.forall_eval_multiPDeriv_eq_zero_iff_le_orderAt`: multi-index partial
  derivatives $D^\alpha$ on `MvPolynomial (Fin k) R` and order-of-vanishing equivalence over
  characteristic-zero fields.
* `Papers.arxiv_2509_14359.affinePullback`: algebra equivalence on `MvPolynomial (Fin k) K`
  induced by an affine equivalence of `Fin k → K`, preserving bounded total degree and vanishing
  orders.
* `Papers.arxiv_2509_14359.hermiteEvalMap`, `Papers.arxiv_2509_14359.IsNSolvable`,
  `Papers.arxiv_2509_14359.IsNFundamental`, `Papers.arxiv_2509_14359.IsNIndependent`,
  `Papers.arxiv_2509_14359.IsNCorrect`, `Papers.arxiv_2509_14359.IsRegular`: core Hermite
  interpolation predicates and evaluation linear map.
* `Papers.arxiv_2509_14359.lagrange_formula`,
  `Papers.arxiv_2509_14359.isNIndependent_iff_isNSolvable`,
  `Papers.arxiv_2509_14359.schemeCard_le_of_isNSolvable`,
  `Papers.arxiv_2509_14359.schemeCard_eq_of_isNCorrect`,
  `Papers.arxiv_2509_14359.isNCorrect_tfae_of_exact`,
  `Papers.arxiv_2509_14359.exists_ne_zero_vanish_of_lt`,
  `Papers.arxiv_2509_14359.exists_conic_through_five`,
  `Papers.arxiv_2509_14359.exists_exact_extension_avoiding`,
  `Papers.arxiv_2509_14359.exists_exact_extension_iff`,
  `Papers.arxiv_2509_14359.finrank_ker_hermiteEvalMap`,
  `Papers.arxiv_2509_14359.isNSolvable_perturb`: Section 1.1 propositions, corollaries, and
  perturbation remark (`\label{indep}` through `\label{rem:XX'}`(i)).

## Source correspondence

* `2n+2_journal.2.tex`:
  * `\eqref{choose}`, `\eqref{dim}` — `Papers.arxiv_2509_14359.finrank_restrictTotalDegree_fin`
  * `\label{indep}` — `Papers.arxiv_2509_14359.lagrange_formula`,
    `Papers.arxiv_2509_14359.isNIndependent_iff_isNSolvable`
  * `\eqref{|Nset|}`, `\eqref{exact}` — `Papers.arxiv_2509_14359.schemeCard`,
    `Papers.arxiv_2509_14359.schemeCard_le_of_isNSolvable`,
    `Papers.arxiv_2509_14359.schemeCard_eq_of_isNCorrect`
  * `\label{correct H}` — `Papers.arxiv_2509_14359.isNCorrect_tfae_of_exact`
  * `\label{prop:(<)}` — `Papers.arxiv_2509_14359.exists_ne_zero_vanish_of_lt`
  * `\label{lem:11111}` — `Papers.arxiv_2509_14359.exists_conic_through_five`
  * `\label{widehat}` — `Papers.arxiv_2509_14359.exists_exact_extension_iff`
  * `\label{dimNX}` — `Papers.arxiv_2509_14359.finrank_ker_hermiteEvalMap`
  * `\label{rem:XX'}` (i) — `Papers.arxiv_2509_14359.isNSolvable_perturb`

## Formalization notes

None in Section 1.1.
-/

@[expose] public section

namespace Papers.arxiv_2509_14359

open MvPolynomial

section Counts

/-- Triangular number $\overline{n} = n (n + 1) / 2 = 1 + \cdots + n$. -/
def tri (n : ℕ) : ℕ :=
  n * (n + 1) / 2

theorem tri_def (n : ℕ) : tri n = n * (n + 1) / 2 := rfl

@[simp]
theorem tri_zero : tri 0 = 0 := rfl

@[simp]
theorem tri_one : tri 1 = 1 := rfl

@[simp]
theorem tri_succ (n : ℕ) : tri (n + 1) = tri n + (n + 1) := by
  unfold tri
  have h : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by ring
  rw [h, Nat.add_mul_div_left _ _ (by norm_num)]

theorem tri_eq_choose (n : ℕ) : tri (n + 1) = (n + 2).choose 2 := by
  unfold tri
  rw [Nat.choose_two_right, show n + 2 - 1 = n + 1 by omega, mul_comm]

/-- Number of Hermite interpolation parameters at a single point of multiplicity `d` in
dimension `k`: equal to `(d - 1 + k).choose k` when `1 ≤ d`, and `0` when `d = 0`. -/
def pointParamCount (k d : ℕ) : ℕ :=
  if d = 0 then 0 else (d - 1 + k).choose k

theorem pointParamCount_def (k d : ℕ) :
    pointParamCount k d = if d = 0 then 0 else (d - 1 + k).choose k := rfl

@[simp]
theorem pointParamCount_zero_right (k : ℕ) : pointParamCount k 0 = 0 := rfl

@[simp]
theorem pointParamCount_one_right (k : ℕ) : pointParamCount k 1 = 1 := by
  simp [pointParamCount]

@[simp]
theorem pointParamCount_two (d : ℕ) : pointParamCount 2 d = tri d := by
  rcases d with _ | d
  · simp
  · simp [pointParamCount, ← tri_eq_choose]

theorem pointParamCount_succ_k (k d : ℕ) :
    pointParamCount (k + 1) d = ∑ j ∈ Finset.range d, pointParamCount k (j + 1) := by
  rcases d with _ | d
  · simp
  · simp only [pointParamCount, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ, ← ih, show d + 1 + (k + 1) = (d + (k + 1)) + 1 by omega,
        Nat.choose_succ_succ (d + (k + 1)) k, add_comm]
      congr 1
      congr 1
      omega

theorem pointParamCount_succ_sub_self (k d : ℕ) (hk : 1 ≤ k) :
    pointParamCount k (d + 1) = pointParamCount k d + pointParamCount (k - 1) (d + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [add_comm 1 k, Nat.add_sub_cancel]
  rcases d with _ | d
  · simp
  · simp only [pointParamCount, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    have h1 : d + 1 + (k + 1) = (d + 1 + k) + 1 := by omega
    rw [h1, Nat.choose_succ_succ (d + 1 + k) k, add_comm]
    congr 1
    congr 1
    omega

/-- Total number of Hermite interpolation conditions $\mathcal{N}_\#^k$ of a multiplicity
scheme `m : ι → ℕ` in dimension `k`. -/
def schemeCard (k : ℕ) {ι : Type*} [Fintype ι] (m : ι → ℕ) : ℕ :=
  ∑ i, pointParamCount k (m i)

theorem schemeCard_def (k : ℕ) {ι : Type*} [Fintype ι] (m : ι → ℕ) :
    schemeCard k m = ∑ i, pointParamCount k (m i) := rfl

@[simp]
theorem schemeCard_equiv (k : ℕ) {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι' ≃ ι) (m : ι → ℕ) :
    schemeCard k (m ∘ e) = schemeCard k m :=
  Fintype.sum_equiv e _ _ fun _ ↦ rfl

@[simp]
theorem schemeCard_sumElim (k : ℕ) {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (m₁ : ι₁ → ℕ) (m₂ : ι₂ → ℕ) :
    schemeCard k (Sum.elim m₁ m₂) = schemeCard k m₁ + schemeCard k m₂ := by
  simp [schemeCard]

theorem schemeCard_filter_pos (k : ℕ) {ι : Type*} [Fintype ι] (m : ι → ℕ) :
    schemeCard k (fun i : {i : ι // 0 < m i} ↦ m i.1) = schemeCard k m := by
  classical
  rw [schemeCard, schemeCard,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ 0 < m i)]
  have h0 : ∑ i ∈ Finset.univ.filter (fun i : ι ↦ ¬ 0 < m i), pointParamCount k (m i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hm0 : m i = 0 := by
        have := (Finset.mem_filter.mp hi).2
        omega
      simp [hm0]
  rw [h0, add_zero, ← Finset.sum_coe_sort (Finset.univ.filter fun i : ι ↦ 0 < m i)]
  refine Fintype.sum_equiv
    { toFun := fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      invFun := fun ⟨i, hi⟩ ↦ ⟨i, (Finset.mem_filter.mp hi).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl } _ _ fun _ ↦ rfl

/-- Zero-padded `j`-th multiplicity of a finite scheme `m : Fin s → ℕ`. -/
def schemeMult {s : ℕ} (m : Fin s → ℕ) (j : ℕ) : ℕ :=
  if h : j < s then m ⟨j, h⟩ else 0

theorem schemeMult_def {s : ℕ} (m : Fin s → ℕ) (j : ℕ) :
    schemeMult m j = if h : j < s then m ⟨j, h⟩ else 0 := rfl

@[simp]
theorem schemeMult_lt {s : ℕ} (m : Fin s → ℕ) {j : ℕ} (hj : j < s) :
    schemeMult m j = m ⟨j, hj⟩ := by
  simp [schemeMult, hj]

@[simp]
theorem schemeMult_of_le {s : ℕ} (m : Fin s → ℕ) {j : ℕ} (hj : s ≤ j) :
    schemeMult m j = 0 := by
  simp [schemeMult, not_lt.mpr hj]

/-- Dimension of the space $\Pi_n^k$ of polynomials in `k` variables of total degree at most `n`
(`\eqref{choose}`, `\eqref{dim}`). -/
theorem finrank_restrictTotalDegree_fin (k n : ℕ) (R : Type*) [CommSemiring R]
    [StrongRankCondition R] :
    Module.finrank R (MvPolynomial.restrictTotalDegree (Fin k) R n) = (n + k).choose k := by
  rw [TauCeti.finrank_restrictTotalDegree, Fintype.card_fin]

end Counts

section MultiPDeriv

/-- Multi-index partial derivative $D^\alpha = \partial^{|\alpha|} / (\partial x_1^{\alpha_1}
\cdots \partial x_k^{\alpha_k})$ as an `R`-linear endomorphism of `MvPolynomial (Fin k) R`. -/
noncomputable def multiPDeriv {k : ℕ} {R : Type*} [CommSemiring R] (α : Fin k →₀ ℕ) :
    MvPolynomial (Fin k) R →ₗ[R] MvPolynomial (Fin k) R :=
  (List.finRange k).foldr (fun i acc ↦ ((pderiv i).toLinearMap ^ α i).comp acc) LinearMap.id

theorem multiPDeriv_def {k : ℕ} {R : Type*} [CommSemiring R] (α : Fin k →₀ ℕ) :
    multiPDeriv α = ((List.finRange k).foldr
      (fun i acc ↦ ((pderiv i).toLinearMap ^ α i).comp acc) LinearMap.id :
      MvPolynomial (Fin k) R →ₗ[R] MvPolynomial (Fin k) R) :=
  rfl

private lemma pderiv_linearMap_pow_apply {k : ℕ} {R : Type*} [CommSemiring R]
    (i : Fin k) (m : ℕ) (p : MvPolynomial (Fin k) R) :
    ((pderiv i).toLinearMap ^ m) p = (pderiv i)^[m] p := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, Function.iterate_succ_apply']
    rfl

private lemma finset_sum_single_apply {k : ℕ} (s : Finset (Fin k)) (α : Fin k →₀ ℕ) (u : Fin k) :
    (∑ j ∈ s, Finsupp.single j (α j)) u = if u ∈ s then α u else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finsupp.add_apply, ih]
    by_cases hu : u = i
    · subst hu; simp [hi]
    · simp [hu]

private lemma foldr_eq_smul_hasseDeriv {k : ℕ} {R : Type*} [CommSemiring R]
    (α : Fin k →₀ ℕ) : ∀ l : List (Fin k), l.Nodup →
    ∀ p : MvPolynomial (Fin k) R,
      (l.foldr (fun i acc ↦ ((pderiv i).toLinearMap ^ α i).comp acc) LinearMap.id) p =
        (∏ i ∈ l.toFinset, (α i).factorial) •
          hasseDeriv (∑ i ∈ l.toFinset, Finsupp.single i (α i)) p
  | [], _, p => by simp
  | i :: l, hnd, p => by
    obtain ⟨hi, hnd'⟩ := List.nodup_cons.mp hnd
    have hi_fs : i ∉ l.toFinset := List.mem_toFinset.not.mpr hi
    have ih := foldr_eq_smul_hasseDeriv α l hnd' p
    rw [List.foldr_cons, LinearMap.comp_apply, ih, map_nsmul, pderiv_linearMap_pow_apply,
      ← factorial_smul_hasseDeriv_single]
    have hdisj : Disjoint (Finsupp.single i (α i)).support
        (∑ j ∈ l.toFinset, Finsupp.single j (α j)).support := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      have hui : u = i := Finsupp.support_single_subset hu1 |> Finset.mem_singleton.mp
      subst hui
      have hmem : (∑ j ∈ l.toFinset, Finsupp.single j (α j)) u ≠ 0 :=
        Finsupp.mem_support_iff.mp hu2
      have hzero : (∑ j ∈ l.toFinset, Finsupp.single j (α j)) u = 0 := by
        rw [finset_sum_single_apply, ite_eq_right (fun h ↦ absurd h hi_fs)]
      exact hmem hzero
    rw [hasseDeriv_apply_of_disjoint hdisj, smul_smul, List.toFinset_cons,
      Finset.prod_insert hi_fs, Finset.sum_insert hi_fs, mul_comm (α i).factorial]

/-- Over any commutative semiring, `multiPDeriv α p` equals `(∏ i, (α i)!) • hasseDeriv α p`. -/
theorem multiPDeriv_eq_smul_hasseDeriv {k : ℕ} {R : Type*} [CommSemiring R]
    (α : Fin k →₀ ℕ) (p : MvPolynomial (Fin k) R) :
    multiPDeriv α p = (∏ i : Fin k, (α i).factorial) • hasseDeriv α p := by
  have h := foldr_eq_smul_hasseDeriv α (List.finRange k) (List.nodup_finRange k) p
  have hfs : (List.finRange k).toFinset = (Finset.univ : Finset (Fin k)) :=
    List.toFinset_finRange k
  have hsum : (∑ i : Fin k, Finsupp.single i (α i)) = α := by
    ext j
    simp
  simpa [multiPDeriv, hfs, hsum] using h

@[simp]
theorem multiPDeriv_zero {k : ℕ} {R : Type*} [CommSemiring R]
    (p : MvPolynomial (Fin k) R) :
    multiPDeriv (0 : Fin k →₀ ℕ) p = p := by
  simp [multiPDeriv_eq_smul_hasseDeriv]

theorem multiPDeriv_single {k : ℕ} {R : Type*} [CommSemiring R]
    (i : Fin k) (m : ℕ) (p : MvPolynomial (Fin k) R) :
    multiPDeriv (Finsupp.single i m) p = (pderiv i)^[m] p := by
  rw [multiPDeriv_eq_smul_hasseDeriv, ← factorial_smul_hasseDeriv_single]
  congr 1
  rw [Finset.prod_eq_single i (fun j _ hji ↦ by simp [hji.symm]) (by simp)]
  simp

theorem multiPDeriv_add {k : ℕ} {R : Type*} [CommSemiring R]
    (α β : Fin k →₀ ℕ) (p : MvPolynomial (Fin k) R) :
    multiPDeriv (α + β) p = multiPDeriv α (multiPDeriv β p) := by
  rw [multiPDeriv_eq_smul_hasseDeriv, multiPDeriv_eq_smul_hasseDeriv,
    multiPDeriv_eq_smul_hasseDeriv, map_nsmul, smul_smul]
  have hcomp := LinearMap.congr_fun (hasseDeriv_comp (R := R) α β) p
  rw [LinearMap.comp_apply, LinearMap.smul_apply] at hcomp
  rw [hcomp, smul_smul]
  congr 1
  rw [← Finset.prod_mul_distrib, Finsupp.prod_fintype _ _ (fun _ ↦ by simp),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finsupp.add_apply]
  have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (α i) (β i))
  rw [Nat.add_sub_cancel_left] at hch
  rw [← hch]
  ring

theorem pderiv_multiPDeriv {k : ℕ} {R : Type*} [CommSemiring R]
    (i : Fin k) (α : Fin k →₀ ℕ) (p : MvPolynomial (Fin k) R) :
    pderiv i (multiPDeriv α p) = multiPDeriv (α + Finsupp.single i 1) p := by
  rw [add_comm, multiPDeriv_add, multiPDeriv_single, Function.iterate_one]

theorem totalDegree_multiPDeriv_le {k : ℕ} {R : Type*} [CommSemiring R]
    (α : Fin k →₀ ℕ) (p : MvPolynomial (Fin k) R) :
    (multiPDeriv α p).totalDegree ≤ p.totalDegree - α.degree := by
  rw [multiPDeriv_eq_smul_hasseDeriv]
  exact (totalDegree_smul_le _ _).trans (totalDegree_hasseDeriv_le α p)

theorem multiPDeriv_mem_restrictTotalDegree {k : ℕ} {R : Type*} [CommSemiring R]
    (α : Fin k →₀ ℕ) {n : ℕ} {p : MvPolynomial (Fin k) R}
    (hp : p ∈ restrictTotalDegree (Fin k) R n) :
    multiPDeriv α p ∈ restrictTotalDegree (Fin k) R (n - α.degree) := by
  rw [mem_restrictTotalDegree] at hp ⊢
  exact (totalDegree_multiPDeriv_le α p).trans (Nat.sub_le_sub_right hp _)

theorem eval_multiPDeriv_eq_mul_coeff_taylor {k : ℕ} {R : Type*} [CommSemiring R]
    (x : Fin k → R) (α : Fin k →₀ ℕ) (p : MvPolynomial (Fin k) R) :
    eval x (multiPDeriv α p) =
      ((∏ i : Fin k, (α i).factorial : ℕ) : R) * (taylor x p).coeff α := by
  rw [multiPDeriv_eq_smul_hasseDeriv, nsmul_eq_mul, map_mul, map_natCast, coeff_taylor]

/-- Over a characteristic-zero field, vanishing of all partial derivatives of order `< m` at `x`
is equivalent to `(m : ℕ∞) ≤ p.orderAt x`. -/
theorem forall_eval_multiPDeriv_eq_zero_iff_le_orderAt {k m : ℕ} {K : Type*} [Field K]
    [CharZero K] {x : Fin k → K} {p : MvPolynomial (Fin k) K} :
    (∀ α : Fin k →₀ ℕ, α.degree < m → eval x (multiPDeriv α p) = 0) ↔
      (m : ℕ∞) ≤ p.orderAt x := by
  rw [le_orderAt_iff]
  refine forall_congr' fun α ↦ ?_
  rw [Nat.cast_lt]
  refine forall_congr' fun _ ↦ ?_
  rw [eval_multiPDeriv_eq_mul_coeff_taylor]
  have hfac : ((∏ i : Fin k, (α i).factorial : ℕ) : K) ≠ 0 := by
    exact_mod_cast Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.factorial_ne_zero (α i)
  exact mul_eq_zero_iff_left hfac

/-- If `p` vanishes to order at least `r` at `x` and `q` vanishes to order at least `s` at `x`,
then all partial derivatives of `p * q` of order `< r + s` vanish at `x`. -/
theorem eval_multiPDeriv_mul_eq_zero_of_le_orderAt {k r s : ℕ} {K : Type*} [Field K]
    [CharZero K] {x : Fin k → K} {p q : MvPolynomial (Fin k) K}
    (hp : (r : ℕ∞) ≤ p.orderAt x) (hq : (s : ℕ∞) ≤ q.orderAt x)
    {α : Fin k →₀ ℕ} (hα : α.degree < r + s) :
    eval x (multiPDeriv α (p * q)) = 0 := by
  refine forall_eval_multiPDeriv_eq_zero_iff_le_orderAt.mpr ?_ α hα
  calc
    ((r + s : ℕ) : ℕ∞) = (r : ℕ∞) + (s : ℕ∞) := by push_cast; rfl
    _ ≤ p.orderAt x + q.orderAt x := add_le_add hp hq
    _ ≤ (p * q).orderAt x := le_orderAt_mul p q x

end MultiPDeriv

section AffinePullback

private lemma affineEquiv_apply_eq {k : ℕ} {K : Type*} [CommRing K]
    (e : (Fin k → K) ≃ᵃ[K] (Fin k → K)) (x : Fin k → K) :
    e x = e 0 + e.linear x := by
  have h := e.map_vadd (0 : Fin k → K) x
  simpa [vadd_eq_add, add_comm] using h

private lemma eval_affinePullbackHom_aux {k : ℕ} {K : Type*} [CommRing K]
    (e : (Fin k → K) ≃ᵃ[K] (Fin k → K)) (x : Fin k → K) (p : MvPolynomial (Fin k) K) :
    eval x (aeval (fun i ↦ C (e 0 i) + ∑ j : Fin k, C (e.linear (Pi.single j 1) i) * X j) p) =
      eval (e x) p := by
  have hcomp :
      (aeval x).comp
        (aeval fun i ↦ C (e 0 i) + ∑ j : Fin k, C (e.linear (Pi.single j 1) i) * X j) =
        aeval (e x) := by
    refine algHom_ext fun i ↦ ?_
    have hsum : ∑ j, x j • Pi.single (M := fun _ ↦ K) j (1 : K) = x := by
      ext m; simp [Finset.sum_apply, Pi.single_apply]
    simp only [AlgHom.comp_apply, aeval_X, map_add, map_sum, map_mul, aeval_C]
    conv_rhs => rw [affineEquiv_apply_eq e x, ← hsum, Pi.add_apply]
    simp [map_sum, map_smul, Finset.sum_apply, smul_eq_mul, mul_comm]
  simpa [aeval_eq_eval] using AlgHom.congr_fun hcomp p

private lemma affinePullbackHom_comp_aux {k : ℕ} {K : Type*} [CommRing K]
    (e f : (Fin k → K) ≃ᵃ[K] (Fin k → K)) :
    (aeval fun i ↦ C (f 0 i) + ∑ j : Fin k, C (f.linear (Pi.single j 1) i) * X j).comp
      (aeval fun i ↦ C (e 0 i) + ∑ j : Fin k, C (e.linear (Pi.single j 1) i) * X j) =
      aeval fun i ↦ C ((f.trans e) 0 i) +
        ∑ j : Fin k, C ((f.trans e).linear (Pi.single j 1) i) * X j := by
  refine algHom_ext fun i ↦ ?_
  have hlin (m : Fin k) :
      ∑ x, f.linear (Pi.single m 1) x * e.linear (Pi.single x 1) i =
        (f.trans e).linear (Pi.single m 1) i := by
    have hsum : ∑ x, f.linear (Pi.single m 1) x • Pi.single (M := fun _ ↦ K) x (1 : K) =
        f.linear (Pi.single m 1) := by
      ext r; simp [Finset.sum_apply, Pi.single_apply]
    have htl : (f.trans e).linear (Pi.single m 1) = e.linear (f.linear (Pi.single m 1)) := rfl
    rw [htl]
    conv_rhs => rw [← hsum]
    simp [map_sum, map_smul, Finset.sum_apply, smul_eq_mul]
  have h0 :
      (e 0 i + ∑ x, e.linear (Pi.single x 1) i * f 0 x) = (f.trans e) 0 i := by
    have hsum : ∑ x, f 0 x • Pi.single (M := fun _ ↦ K) x (1 : K) = f 0 := by
      ext r; simp [Finset.sum_apply, Pi.single_apply]
    rw [AffineEquiv.coe_trans, Function.comp_apply, affineEquiv_apply_eq e (f 0), Pi.add_apply]
    conv_rhs => rw [← hsum]
    simp [map_sum, map_smul, Finset.sum_apply, smul_eq_mul, mul_comm]
  simp only [AlgHom.comp_apply, aeval_X, map_add, map_sum, map_mul, aeval_C]
  have hswap :
      (∑ x, (algebraMap K (MvPolynomial (Fin k) K)) (e.linear (Pi.single x 1) i) *
        (C (f 0 x) + ∑ j, C (f.linear (Pi.single j 1) x) * X j)) =
      (∑ x, C (e.linear (Pi.single x 1) i) * C (f 0 x)) +
        ∑ j, C ((f.trans e).linear (Pi.single j 1) i) * X j := by
    simp_rw [algebraMap_eq, mul_add, Finset.sum_add_distrib]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← hlin m, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_mul]
    ring
  rw [hswap, ← add_assoc, ← h0]
  simp [map_add, map_sum, map_mul, algebraMap_eq]

/-- Algebra equivalence on `MvPolynomial (Fin k) K` induced by an affine equivalence
`e : (Fin k → K) ≃ᵃ[K] (Fin k → K)`, acting on evaluations as `p ↦ (x ↦ p (e x))`. -/
noncomputable def affinePullback {k : ℕ} {K : Type*} [CommRing K]
    (e : (Fin k → K) ≃ᵃ[K] (Fin k → K)) :
    MvPolynomial (Fin k) K ≃ₐ[K] MvPolynomial (Fin k) K :=
  AlgEquiv.ofAlgHom
    (aeval fun i ↦ C (e 0 i) + ∑ j : Fin k, C (e.linear (Pi.single j 1) i) * X j)
    (aeval fun i ↦ C (e.symm 0 i) + ∑ j : Fin k, C (e.symm.linear (Pi.single j 1) i) * X j)
    (by
      rw [affinePullbackHom_comp_aux, AffineEquiv.self_trans_symm]
      refine algHom_ext fun i ↦ ?_
      simp [Pi.single_apply])
    (by
      rw [affinePullbackHom_comp_aux, AffineEquiv.symm_trans_self]
      refine algHom_ext fun i ↦ ?_
      simp [Pi.single_apply])

@[simp, grind =]
theorem eval_affinePullback {k : ℕ} {K : Type*} [CommRing K]
    (e : (Fin k → K) ≃ᵃ[K] (Fin k → K)) (x : Fin k → K) (p : MvPolynomial (Fin k) K) :
    eval x (affinePullback e p) = eval (e x) p :=
  eval_affinePullbackHom_aux e x p

@[simp]
theorem affinePullback_symm {k : ℕ} {K : Type*} [CommRing K]
    (e : (Fin k → K) ≃ᵃ[K] (Fin k → K)) :
    (affinePullback e).symm = affinePullback e.symm :=
  AlgEquiv.ext fun _ ↦ rfl

theorem affinePullback_mem_restrictTotalDegree {k n : ℕ} {K : Type*} [CommRing K]
    (e : (Fin k → K) ≃ᵃ[K] (Fin k → K)) {p : MvPolynomial (Fin k) K}
    (hp : p ∈ restrictTotalDegree (Fin k) K n) :
    affinePullback e p ∈ restrictTotalDegree (Fin k) K n := by
  change aeval (fun i ↦ C (e 0 i) + ∑ j : Fin k, C (e.linear (Pi.single j 1) i) * X j) p ∈ _
  refine aeval_mem_restrictTotalDegree (fun i ↦ ?_) hp
  refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ ↦ ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, X]
  exact (totalDegree_monomial_le _ _).trans_eq (by simp)

@[simp]
theorem totalDegree_affinePullback {k : ℕ} {K : Type*} [CommRing K]
    (e : (Fin k → K) ≃ᵃ[K] (Fin k → K)) (p : MvPolynomial (Fin k) K) :
    (affinePullback e p).totalDegree = p.totalDegree := by
  refine le_antisymm ?_ ?_
  · exact (mem_restrictTotalDegree _ _ _).mp
      (affinePullback_mem_restrictTotalDegree e ((mem_restrictTotalDegree _ _ _).mpr le_rfl))
  · have hp : p = affinePullback e.symm (affinePullback e p) := by
      rw [← affinePullback_symm]
      exact (AlgEquiv.symm_apply_apply (affinePullback e) p).symm
    conv_lhs => rw [hp]
    exact (mem_restrictTotalDegree _ _ _).mp
      (affinePullback_mem_restrictTotalDegree e.symm ((mem_restrictTotalDegree _ _ _).mpr le_rfl))

theorem orderAt_affinePullback {k : ℕ} {K : Type*} [CommRing K]
    (e : (Fin k → K) ≃ᵃ[K] (Fin k → K)) (x : Fin k → K) (p : MvPolynomial (Fin k) K) :
    (affinePullback e p).orderAt x = p.orderAt (e x) := by
  have hle (f : (Fin k → K) ≃ᵃ[K] (Fin k → K)) (y : Fin k → K) (q : MvPolynomial (Fin k) K) :
      q.orderAt (f y) ≤ (affinePullback f q).orderAt y := by
    have hcomp :
        (fun i ↦ eval y (C (f 0 i) + ∑ j, C (f.linear (Pi.single j 1) i) * X j)) = f y := by
      ext i
      simpa using eval_affinePullbackHom_aux f y (X i)
    change q.orderAt (f y) ≤
      (aeval (fun i ↦ C (f 0 i) + ∑ j : Fin k, C (f.linear (Pi.single j 1) i) * X j) q).orderAt y
    rw [← hcomp]
    exact orderAt_le_orderAt_aeval
      (fun i ↦ C (f 0 i) + ∑ j, C (f.linear (Pi.single j 1) i) * X j) y q
  refine le_antisymm ?_ (hle e x p)
  have h1 := hle e.symm (e x) (affinePullback e p)
  rw [e.symm_apply_apply, ← affinePullback_symm, AlgEquiv.symm_apply_apply] at h1
  exact h1

end AffinePullback

section InterpolationProblem

/-- Index type of Hermite interpolation parameters `(i, α)` with `α.degree < m i`. -/
abbrev Param (k : ℕ) {ι : Type*} (m : ι → ℕ) : Type _ :=
  (i : ι) × {α : Fin k →₀ ℕ // α.degree < m i}

/-- Scoped `Fintype` instance for multi-indices in `Fin k →₀ ℕ` of total degree `< d`. -/
noncomputable scoped instance instFintypeBoundedDegree (k d : ℕ) :
    Fintype {α : Fin k →₀ ℕ // α.degree < d} :=
  let degLt : Finset (Fin k →₀ ℕ) :=
    (Finset.range d).biUnion fun r ↦ (Finset.univ : Finset (Fin k)).finsuppAntidiag r
  Fintype.ofEquiv (↥degLt)
    { toFun := fun α ↦ ⟨α.1, by
        have h := α.2
        simp only [degLt, Finset.mem_biUnion, Finset.mem_range, Finset.mem_finsuppAntidiag] at h
        rcases h with ⟨r, hr, hdeg, _⟩
        simpa [Finsupp.degree_eq_sum, hdeg] using hr⟩
      invFun := fun α ↦ ⟨α.1, by
        simp only [degLt, Finset.mem_biUnion, Finset.mem_range, Finset.mem_finsuppAntidiag]
        exact ⟨α.1.degree, α.2, by simp [Finsupp.degree_eq_sum], fun _ _ ↦ Finset.mem_univ _⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Scoped `Fintype` instance for Hermite interpolation parameter indices `Param k m`. -/
noncomputable scoped instance instFintypeParam (k : ℕ) {ι : Type*} [Fintype ι] (m : ι → ℕ) :
    Fintype (Param k m) :=
  Sigma.instFintype

theorem card_param (k : ℕ) {ι : Type*} [Fintype ι] (m : ι → ℕ) :
    Fintype.card (Param k m) = schemeCard k m := by
  classical
  change Fintype.card ((i : ι) × {α : Fin k →₀ ℕ // α.degree < m i}) = _
  rw [Fintype.card_sigma, schemeCard]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let degLt (d : ℕ) : Finset (Fin k →₀ ℕ) :=
    (Finset.range d).biUnion fun r ↦ (Finset.univ : Finset (Fin k)).finsuppAntidiag r
  have heqv : {α : Fin k →₀ ℕ // α.degree < m i} ≃ ↥(degLt (m i)) :=
    { toFun := fun α ↦ ⟨α.1, by
        simp only [degLt, Finset.mem_biUnion, Finset.mem_range, Finset.mem_finsuppAntidiag]
        exact ⟨α.1.degree, α.2, by simp [Finsupp.degree_eq_sum], fun _ _ ↦ Finset.mem_univ _⟩⟩
      invFun := fun α ↦ ⟨α.1, by
        have h := α.2
        simp only [degLt, Finset.mem_biUnion, Finset.mem_range, Finset.mem_finsuppAntidiag] at h
        rcases h with ⟨r, hr, hdeg, _⟩
        simpa [Finsupp.degree_eq_sum, hdeg] using hr⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr heqv, Fintype.card_coe, Finset.card_biUnion]
  · simp_rw [Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_fin]
    rcases m i with _ | d
    · simp
    · simp only [pointParamCount, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      rw [Nat.sum_range_multichoose]
  · intro r _ s _ hrs
    refine Finset.disjoint_left.mpr fun α hr hs ↦ hrs ?_
    simp only [Finset.mem_finsuppAntidiag] at hr hs
    exact hr.1.symm.trans hs.1

/-- Linear map evaluating a polynomial $p \in \Pi_n^k$ on all Hermite interpolation parameters
of $(\mathcal{N}, \mathcal{X})^k$. -/
noncomputable def hermiteEvalMap (k n : ℕ) {ι K : Type*} [CommSemiring K]
    (m : ι → ℕ) (x : ι → (Fin k → K)) :
    MvPolynomial.restrictTotalDegree (Fin k) K n →ₗ[K] (Param k m → K) where
  toFun p param := eval (x param.1) (multiPDeriv param.2.1 p.1)
  map_add' p q := by
    ext param
    simp [map_add]
  map_smul' c p := by
    ext param
    simp [map_smul]

@[simp, grind =]
theorem hermiteEvalMap_apply (k n : ℕ) {ι K : Type*} [CommSemiring K]
    (m : ι → ℕ) (x : ι → (Fin k → K)) (p : MvPolynomial.restrictTotalDegree (Fin k) K n)
    (param : Param k m) :
    hermiteEvalMap k n m x p param = eval (x param.1) (multiPDeriv param.2.1 p.1) := rfl

/-- A Hermite problem $(\mathcal{N}, \mathcal{X})^k$ is $n$-solvable if every data assignment
is interpolated by some polynomial $p \in \Pi_n^k$. -/
def IsNSolvable (k n : ℕ) {ι K : Type*} [CommSemiring K]
    (m : ι → ℕ) (x : ι → (Fin k → K)) : Prop :=
  Function.Surjective (hermiteEvalMap k n m x)

theorem isNSolvable_iff (k n : ℕ) {ι K : Type*} [CommSemiring K]
    (m : ι → ℕ) (x : ι → (Fin k → K)) :
    IsNSolvable k n m x ↔
      ∀ (Λ : (i : ι) → (α : Fin k →₀ ℕ) → α.degree < m i → K),
        ∃ p ∈ restrictTotalDegree (Fin k) K n,
          ∀ i (α : Fin k →₀ ℕ) (hα : α.degree < m i),
            eval (x i) (multiPDeriv α p) = Λ i α hα := by
  constructor
  · intro h Λ
    obtain ⟨p, hp⟩ := h fun param ↦ Λ param.1 param.2.1 param.2.2
    exact ⟨p.1, p.2, fun i α hα ↦ congr_fun hp ⟨i, ⟨α, hα⟩⟩⟩
  · intro h Λ
    obtain ⟨p, hp_deg, hp⟩ := h fun i α hα ↦ Λ ⟨i, ⟨α, hα⟩⟩
    exact ⟨⟨p, hp_deg⟩, funext fun ⟨i, ⟨α, hα⟩⟩ ↦ hp i α hα⟩

/-- A polynomial $p \in \Pi_n^k$ is $n$-fundamental for parameter $(j, \beta)$ if it evaluates
to $1$ at $D^\beta p(x^{(j)})$ and to $0$ on all other interpolation parameters. -/
def IsNFundamental (k n : ℕ) {ι K : Type*} [CommSemiring K]
    (m : ι → ℕ) (x : ι → (Fin k → K)) (j : ι) (β : Fin k →₀ ℕ) (_hβ : β.degree < m j)
    (p : MvPolynomial (Fin k) K) : Prop :=
  p ∈ restrictTotalDegree (Fin k) K n ∧
    ∀ i (α : Fin k →₀ ℕ), α.degree < m i →
      eval (x i) (multiPDeriv α p) = by classical exact if i = j ∧ α = β then 1 else 0

/-- A Hermite problem $(\mathcal{N}, \mathcal{X})^k$ is $n$-independent if every interpolation
parameter admits an $n$-fundamental polynomial. -/
def IsNIndependent (k n : ℕ) {ι K : Type*} [CommSemiring K]
    (m : ι → ℕ) (x : ι → (Fin k → K)) : Prop :=
  ∀ j (β : Fin k →₀ ℕ) (hβ : β.degree < m j), ∃ p, IsNFundamental k n m x j β hβ p

/-- A Hermite problem $(\mathcal{N}, \mathcal{X})^k$ is $n$-correct if every data assignment
admits a unique interpolating polynomial $p \in \Pi_n^k$. -/
def IsNCorrect (k n : ℕ) {ι K : Type*} [CommSemiring K]
    (m : ι → ℕ) (x : ι → (Fin k → K)) : Prop :=
  Function.Bijective (hermiteEvalMap k n m x)

theorem isNCorrect_iff (k n : ℕ) {ι K : Type*} [CommSemiring K]
    (m : ι → ℕ) (x : ι → (Fin k → K)) :
    IsNCorrect k n m x ↔
      ∀ (Λ : (i : ι) → (α : Fin k →₀ ℕ) → α.degree < m i → K),
        ∃! p, p ∈ restrictTotalDegree (Fin k) K n ∧
          ∀ i (α : Fin k →₀ ℕ) (hα : α.degree < m i),
            eval (x i) (multiPDeriv α p) = Λ i α hα := by
  constructor
  · intro h Λ
    obtain ⟨p, hp, huniq⟩ := h.existsUnique fun param ↦ Λ param.1 param.2.1 param.2.2
    refine ⟨p.1, ⟨p.2, fun i α hα ↦ congr_fun hp ⟨i, ⟨α, hα⟩⟩⟩, ?_⟩
    rintro q ⟨hq_deg, hq⟩
    exact congrArg Subtype.val (huniq ⟨q, hq_deg⟩ (funext fun ⟨i, ⟨α, hα⟩⟩ ↦ hq i α hα))
  · intro h
    rw [IsNCorrect, Function.bijective_iff_existsUnique]
    intro Λ
    obtain ⟨p, ⟨hp_deg, hp⟩, huniq⟩ := h fun i α hα ↦ Λ ⟨i, ⟨α, hα⟩⟩
    exact ⟨⟨p, hp_deg⟩, funext fun ⟨i, ⟨α, hα⟩⟩ ↦ hp i α hα,
      fun q hq ↦ Subtype.ext (huniq q.1 ⟨q.2, fun i α hα ↦ congr_fun hq ⟨i, ⟨α, hα⟩⟩⟩)⟩

/-- A bivariate scheme $\mathcal{N}^2$ is regular over `K` if there exists a set of distinct
points $\mathcal{X}$ such that $(\mathcal{N}, \mathcal{X})^2$ is $n$-independent. -/
def IsRegular (K : Type*) [CommSemiring K] (n : ℕ) {ι : Type*}
    (m : ι → ℕ) : Prop :=
  ∃ x : ι → (Fin 2 → K), Function.Injective x ∧ IsNIndependent 2 n m x

theorem isNSolvable_congr_equiv {k n : ℕ} {ι ι' K : Type*} [CommSemiring K]
    (e : ι' ≃ ι) (m : ι → ℕ) (x : ι → (Fin k → K)) :
    IsNSolvable k n (m ∘ e) (x ∘ e) ↔ IsNSolvable k n m x := by
  classical
  simp only [isNSolvable_iff]
  constructor
  · intro h Λ
    obtain ⟨p, hp_deg, hp⟩ := h fun i' α hα ↦ Λ (e i') α hα
    refine ⟨p, hp_deg, fun i α hα ↦ ?_⟩
    simpa [e.apply_symm_apply] using hp (e.symm i) α (by simpa using hα)
  · intro h Λ
    obtain ⟨p, hp_deg, hp⟩ := h fun i α hα ↦ Λ (e.symm i) α (by simpa using hα)
    refine ⟨p, hp_deg, fun i' α hα ↦ ?_⟩
    simpa using hp (e i') α hα

theorem isNSolvable_mono_mult {k n : ℕ} {ι K : Type*} [CommSemiring K]
    {m m' : ι → ℕ} (hm : ∀ i, m' i ≤ m i) {x : ι → (Fin k → K)}
    (hsol : IsNSolvable k n m x) : IsNSolvable k n m' x := by
  classical
  rw [isNSolvable_iff] at hsol ⊢
  intro Λ
  obtain ⟨p, hp_deg, hp⟩ := hsol fun i α hα ↦ if h : α.degree < m' i then Λ i α h else 0
  refine ⟨p, hp_deg, fun i α hα ↦ ?_⟩
  simpa [hα] using hp i α (lt_of_lt_of_le hα (hm i))

theorem isNSolvable_restrict_subtype {k n : ℕ} {ι K : Type*} [CommSemiring K]
    {m : ι → ℕ} {x : ι → (Fin k → K)} (p_pred : ι → Prop)
    (hsol : IsNSolvable k n m x) :
    IsNSolvable k n (fun i : Subtype p_pred ↦ m i.1) (fun i : Subtype p_pred ↦ x i.1) := by
  classical
  rw [isNSolvable_iff] at hsol ⊢
  intro Λ
  obtain ⟨p, hp_deg, hp⟩ := hsol fun i α hα ↦ if h : p_pred i then Λ ⟨i, h⟩ α hα else 0
  refine ⟨p, hp_deg, fun ⟨i, hi⟩ α hα ↦ ?_⟩
  simpa [hi] using hp i α hα

theorem isNSolvable_filter_pos {k n : ℕ} {ι K : Type*} [CommSemiring K]
    (m : ι → ℕ) (x : ι → (Fin k → K)) :
    IsNSolvable k n (fun i : {i : ι // 0 < m i} ↦ m i.1) (fun i : {i : ι // 0 < m i} ↦ x i.1) ↔
      IsNSolvable k n m x := by
  refine ⟨fun h ↦ ?_, isNSolvable_restrict_subtype (fun i ↦ 0 < m i)⟩
  rw [isNSolvable_iff] at h ⊢
  intro Λ
  obtain ⟨p, hp_deg, hp⟩ := h fun ⟨i, _⟩ α hα ↦ Λ i α hα
  refine ⟨p, hp_deg, fun i α hα ↦ ?_⟩
  exact hp ⟨i, lt_of_le_of_lt (Nat.zero_le _) hα⟩ α hα

theorem isNSolvable_affineEquiv {k n : ℕ} {ι K : Type*} [Finite ι] [Field K]
    (e : (Fin k → K) ≃ᵃ[K] (Fin k → K)) (m : ι → ℕ) (x : ι → (Fin k → K))
    [CharZero K] :
    IsNSolvable k n m (e ∘ x) ↔ IsNSolvable k n m x := by
  have he (f : (Fin k → K) ≃ᵃ[K] (Fin k → K)) (y : ι → (Fin k → K)) :
      IsNSolvable k n m (f ∘ y) → IsNSolvable k n m y := by
    classical
    have := Fintype.ofFinite ι
    intro hsol
    have hker :
        Module.finrank K (LinearMap.ker (hermiteEvalMap k n m y)) =
          Module.finrank K (LinearMap.ker (hermiteEvalMap k n m (f ∘ y))) := by
      let Φ : restrictTotalDegree (Fin k) K n ≃ₗ[K] restrictTotalDegree (Fin k) K n :=
        { toFun := fun p ↦ ⟨affinePullback f p.1, affinePullback_mem_restrictTotalDegree f p.2⟩
          invFun := fun p ↦ ⟨affinePullback f.symm p.1,
            affinePullback_mem_restrictTotalDegree f.symm p.2⟩
          left_inv := fun p ↦ Subtype.ext (by
            change affinePullback f.symm (affinePullback f p.1) = p.1
            rw [← affinePullback_symm, AlgEquiv.symm_apply_apply])
          right_inv := fun p ↦ Subtype.ext (by
            change affinePullback f (affinePullback f.symm p.1) = p.1
            rw [← affinePullback_symm, AlgEquiv.apply_symm_apply])
          map_add' := fun p q ↦ Subtype.ext (map_add _ _ _)
          map_smul' := fun c p ↦ Subtype.ext (by simp) }
      have hmap :
          Submodule.map Φ.toLinearMap (LinearMap.ker (hermiteEvalMap k n m (f ∘ y))) =
            LinearMap.ker (hermiteEvalMap k n m y) := by
        ext p
        simp only [Submodule.mem_map, LinearMap.mem_ker, LinearEquiv.coe_coe]
        constructor
        · rintro ⟨q, hq, rfl⟩
          ext ⟨i, α, hα⟩
          rw [hermiteEvalMap_apply, Pi.zero_apply]
          refine forall_eval_multiPDeriv_eq_zero_iff_le_orderAt.mpr ?_ α hα
          change ((m i : ℕ) : ℕ∞) ≤ (affinePullback f q.1).orderAt (y i)
          rw [orderAt_affinePullback]
          exact forall_eval_multiPDeriv_eq_zero_iff_le_orderAt.mp fun β hβ ↦ by
            have := congr_fun hq ⟨i, β, hβ⟩
            simpa [hermiteEvalMap_apply] using this
        · intro hp
          refine ⟨Φ.symm p, ?_, Φ.apply_symm_apply p⟩
          ext ⟨i, β, hβ⟩
          rw [hermiteEvalMap_apply, Pi.zero_apply]
          refine forall_eval_multiPDeriv_eq_zero_iff_le_orderAt.mpr ?_ β hβ
          change ((m i : ℕ) : ℕ∞) ≤ (affinePullback f.symm p.1).orderAt (f (y i))
          rw [orderAt_affinePullback, f.symm_apply_apply]
          exact forall_eval_multiPDeriv_eq_zero_iff_le_orderAt.mp fun α hα ↦ by
            have := congr_fun hp ⟨i, α, hα⟩
            simpa [hermiteEvalMap_apply] using this
      rw [← hmap]
      exact (Submodule.equivMapOfInjective _ Φ.injective _).symm.finrank_eq
    have hsurj : Function.Surjective (hermiteEvalMap k n m (f ∘ y)) := hsol
    have hfin1 := LinearMap.finrank_range_add_finrank_ker (hermiteEvalMap k n m (f ∘ y))
    have hfin2 := LinearMap.finrank_range_add_finrank_ker (hermiteEvalMap k n m y)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hfin1
    have hle : Module.finrank K (LinearMap.range (hermiteEvalMap k n m y)) =
        Module.finrank K (Param k m → K) := by
      omega
    have hr := Submodule.eq_top_of_finrank_eq hle
    exact (LinearMap.range_eq_top.mp hr)
  refine ⟨he e x, fun h ↦ he e.symm (e ∘ x) ?_⟩
  simpa [Function.comp_def] using h

/-- **Lagrange interpolation formula**: if `p i α` are $n$-fundamental polynomials for `(i, α)`,
then `∑ i α, Λ i α * p i α` solves the interpolation problem with data `Λ`. -/
theorem lagrange_formula {k n : ℕ} {ι K : Type*} [Fintype ι] [CommSemiring K]
    (m : ι → ℕ) (x : ι → (Fin k → K))
    (pfun : (param : Param k m) → MvPolynomial (Fin k) K)
    (hpfun : ∀ param, IsNFundamental k n m x param.1 param.2.1 param.2.2 (pfun param))
    (Λ : Param k m → K) :
    (∑ param : Param k m, C (Λ param) * pfun param) ∈ restrictTotalDegree (Fin k) K n ∧
      ∀ i (α : Fin k →₀ ℕ) (hα : α.degree < m i),
        eval (x i) (multiPDeriv α (∑ param : Param k m, C (Λ param) * pfun param)) =
          Λ ⟨i, ⟨α, hα⟩⟩ := by
  classical
  refine ⟨Submodule.sum_mem _ fun param _ ↦ ?_, ?_⟩
  · simpa [smul_eq_C_mul] using Submodule.smul_mem _ (Λ param) (hpfun param).1
  intro i α hα
  simp_rw [← smul_eq_C_mul, map_sum, LinearMap.map_smul, smul_eq_C_mul, map_mul, eval_C]
  have hterm : ∀ param : Param k m,
      Λ param * eval (x i) (multiPDeriv α (pfun param)) =
        if param = ⟨i, ⟨α, hα⟩⟩ then Λ param else 0 := by
    intro param
    rw [(hpfun param).2 i α hα]
    by_cases hp : param = ⟨i, ⟨α, hα⟩⟩
    · subst hp; simp
    · have hne : ¬ (i = param.1 ∧ α = param.2.1) := by
        rintro ⟨rfl, h2⟩
        apply hp
        exact Sigma.ext rfl (heq_of_eq (Subtype.ext h2.symm))
      simp [hp, hne]
  simp_rw [hterm]
  simp

/-- **Proposition 1.3**: a Hermite interpolation problem is $n$-independent if
and only if it is $n$-solvable. -/
theorem isNIndependent_iff_isNSolvable {k n : ℕ} {ι K : Type*} [Finite ι] [CommSemiring K]
    (m : ι → ℕ) (x : ι → (Fin k → K)) :
    IsNIndependent k n m x ↔ IsNSolvable k n m x := by
  classical
  have := Fintype.ofFinite ι
  constructor
  · intro hind
    choose pfun hpfun using fun param : Param k m ↦ hind param.1 param.2.1 param.2.2
    rw [isNSolvable_iff]
    intro Λ
    have hlag := lagrange_formula m x pfun hpfun fun param ↦ Λ param.1 param.2.1 param.2.2
    exact ⟨_, hlag.1, hlag.2⟩
  · intro hsol j β hβ
    rw [isNSolvable_iff] at hsol
    obtain ⟨p, hp_deg, hp⟩ := hsol fun i α _ ↦ if i = j ∧ α = β then 1 else 0
    exact ⟨p, hp_deg, fun i α hα ↦ by simpa using hp i α hα⟩

/-- Necessary condition for $n$-solvability: $\mathcal{N}_\#^k \le n^{(k)}$. -/
theorem schemeCard_le_of_isNSolvable {k n : ℕ} {ι K : Type*} [Fintype ι] [Field K]
    (m : ι → ℕ) (x : ι → (Fin k → K)) (hsol : IsNSolvable k n m x) :
    schemeCard k m ≤ (n + k).choose k := by
  have h1 : Module.finrank K (Param k m → K) ≤
      Module.finrank K (restrictTotalDegree (Fin k) K n) :=
    LinearMap.finrank_le_finrank_of_surjective hsol
  rw [Module.finrank_fintype_fun_eq_card, card_param, finrank_restrictTotalDegree_fin] at h1
  exact h1

/-- Necessary condition for $n$-correctness: $\mathcal{N}_\#^k = n^{(k)}$ (`\eqref{exact}`). -/
theorem schemeCard_eq_of_isNCorrect {k n : ℕ} {ι K : Type*} [Fintype ι] [Field K]
    (m : ι → ℕ) (x : ι → (Fin k → K)) (hcorr : IsNCorrect k n m x) :
    schemeCard k m = (n + k).choose k := by
  have h1 := (LinearEquiv.ofBijective (hermiteEvalMap k n m x) hcorr).finrank_eq.symm
  rw [Module.finrank_fintype_fun_eq_card, card_param, finrank_restrictTotalDegree_fin] at h1
  exact h1

/-- **Proposition 1.5**: for an exact scheme ($\mathcal{N}_\#^k = n^{(k)}$),
$n$-correctness, $n$-solvability, and triviality of the homogeneous kernel are equivalent. -/
theorem isNCorrect_tfae_of_exact {k n : ℕ} {ι K : Type*} [Fintype ι] [Field K]
    (m : ι → ℕ) (x : ι → (Fin k → K)) (hexact : schemeCard k m = (n + k).choose k) :
    List.TFAE [
      IsNCorrect k n m x,
      IsNSolvable k n m x,
      ∀ p ∈ restrictTotalDegree (Fin k) K n,
        (∀ i (α : Fin k →₀ ℕ), α.degree < m i → eval (x i) (multiPDeriv α p) = 0) → p = 0
    ] := by
  have hdim :
      Module.finrank K (restrictTotalDegree (Fin k) K n) =
        Module.finrank K (Param k m → K) := by
    rw [finrank_restrictTotalDegree_fin, Module.finrank_fintype_fun_eq_card, card_param, hexact]
  have hsurj_inj := LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
    (f := hermiteEvalMap k n m x)
  have hinj_iff :
      Function.Injective (hermiteEvalMap k n m x) ↔
        ∀ p ∈ restrictTotalDegree (Fin k) K n,
          (∀ i (α : Fin k →₀ ℕ), α.degree < m i → eval (x i) (multiPDeriv α p) = 0) → p = 0 := by
    rw [injective_iff_map_eq_zero]
    constructor
    · intro h p hp_deg hp
      exact congrArg Subtype.val (h ⟨p, hp_deg⟩ (funext fun ⟨i, α, hα⟩ ↦ hp i α hα))
    · intro h ⟨p, hp_deg⟩ hp
      exact Subtype.ext (h p hp_deg fun i α hα ↦ congr_fun hp ⟨i, α, hα⟩)
  tfae_have 1 → 2 := fun h ↦ h.surjective
  tfae_have 2 → 3 := fun h ↦ hinj_iff.mp ((hsurj_inj).mpr h)
  tfae_have 3 → 1 := fun h ↦
    ⟨hinj_iff.mpr h, (hsurj_inj).mp (hinj_iff.mpr h)⟩
  tfae_finish

/-- **Proposition 1.6**: for a $(<)$-scheme ($\mathcal{N}_\#^k < n^{(k)}$),
there exists a nonzero polynomial $p \in \Pi_n^k$ vanishing on all interpolation parameters. -/
theorem exists_ne_zero_vanish_of_lt {k n : ℕ} {ι K : Type*} [Fintype ι] [Field K]
    (m : ι → ℕ) (x : ι → (Fin k → K)) (hlt : schemeCard k m < (n + k).choose k) :
    ∃ p ∈ restrictTotalDegree (Fin k) K n, p ≠ 0 ∧
      ∀ i (α : Fin k →₀ ℕ), α.degree < m i → eval (x i) (multiPDeriv α p) = 0 := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (hermiteEvalMap k n m x)
  have hle : Module.finrank K (LinearMap.range (hermiteEvalMap k n m x)) ≤ schemeCard k m := by
    calc
      Module.finrank K (LinearMap.range (hermiteEvalMap k n m x))
          ≤ Module.finrank K (Param k m → K) := Submodule.finrank_le _
      _ = schemeCard k m := by rw [Module.finrank_fintype_fun_eq_card, card_param]
  rw [finrank_restrictTotalDegree_fin] at hrk
  have hker_pos : 0 < Module.finrank K (LinearMap.ker (hermiteEvalMap k n m x)) := by omega
  have hnt : Nontrivial (LinearMap.ker (hermiteEvalMap k n m x)) :=
    Module.finrank_pos_iff.mp hker_pos
  obtain ⟨⟨⟨p, hp_deg⟩, hp_ker⟩, hp_ne⟩ := exists_ne (0 : LinearMap.ker (hermiteEvalMap k n m x))
  refine ⟨p, hp_deg, fun hp0 ↦ hp_ne (Subtype.ext (Subtype.ext hp0)), fun i α hα ↦ ?_⟩
  exact congr_fun (LinearMap.mem_ker.mp hp_ker) ⟨i, α, hα⟩

/-- **Corollary 1.7**: through any five points in the plane, there exists
a conic (a bivariate polynomial of total degree $2$) vanishing at all five points. -/
theorem exists_conic_through_five {K : Type*} [Field K] (x : Fin 5 → (Fin 2 → K)) :
    ∃ β : MvPolynomial (Fin 2) K, β.totalDegree = 2 ∧ ∀ i, eval (x i) β = 0 := by
  have hlt : schemeCard 2 (fun _ : Fin 5 ↦ 1) < (2 + 2).choose 2 := by
    simp only [schemeCard, pointParamCount_one_right, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    decide
  obtain ⟨p, hp_deg, hp_ne, hp_van⟩ :=
    exists_ne_zero_vanish_of_lt (fun _ : Fin 5 ↦ 1) x hlt
  have hle2 : p.totalDegree ≤ 2 := (mem_restrictTotalDegree _ _ _).mp hp_deg
  have hp_pos : 0 < p.totalDegree := by
    by_contra h0
    rw [Nat.not_lt, Nat.le_zero, totalDegree_eq_zero_iff_eq_C] at h0
    have hc : p.coeff 0 = 0 := by
      have hv := hp_van 0 0 (by simp)
      conv_lhs at hv => rw [h0]
      simpa using hv
    exact hp_ne (by rw [h0, hc, map_zero])
  rcases Nat.lt_or_eq_of_le hle2 with h1 | h2
  · have hdeg1 : p.totalDegree = 1 := by omega
    refine ⟨X 0 * p, ?_, fun i ↦ ?_⟩
    · rw [totalDegree_mul_of_isDomain (X_ne_zero 0) hp_ne, totalDegree_X, hdeg1]
    · have hv := hp_van i 0 (by simp)
      simp only [multiPDeriv_zero] at hv
      simp [hv]
  · exact ⟨p, h2, fun i ↦ by simpa using hp_van i 0 (by simp)⟩

private lemma exists_eval_mul_ne_zero {k : ℕ} {K : Type*} [Field K] [Infinite K]
    {p g : MvPolynomial (Fin k) K} (hp : p ≠ 0) (hg : g ≠ 0) :
    ∃ y : Fin k → K, eval y p ≠ 0 ∧ eval y g ≠ 0 := by
  have hne : p * g ≠ 0 := mul_ne_zero hp hg
  have hfun : ¬ ∀ y : Fin k → K, eval y (p * g) = 0 := fun h ↦ hne (MvPolynomial.funext h)
  push Not at hfun
  obtain ⟨y, hy⟩ := hfun
  rw [map_mul, mul_ne_zero_iff] at hy
  exact ⟨y, hy⟩

/-- Extension lemma with polynomial avoidance: in dimension `k ≥ 1`, $(\mathcal{N}, \mathcal{X})^k$
is $n$-solvable if and only if there exist `r = n^{(k)} - \mathcal{N}_\#^k` simple points `S`
disjoint from $\mathcal{X}$ and from the zero set of a given nonzero polynomial `g` such that the
exact extension is $n$-correct. -/
theorem exists_exact_extension_avoiding {k n : ℕ} (hk : 1 ≤ k) {ι K : Type*} [Fintype ι]
    [Field K] [CharZero K] (m : ι → ℕ) (x : ι → (Fin k → K)) (hx : Function.Injective x)
    {g : MvPolynomial (Fin k) K} (hg : g ≠ 0) :
    IsNSolvable k n m x ↔
      ∃ S : Fin ((n + k).choose k - schemeCard k m) → (Fin k → K),
        Function.Injective (Sum.elim x S) ∧ (∀ j, eval (S j) g ≠ 0) ∧
          IsNCorrect k n (Sum.elim m (fun _ ↦ 1)) (Sum.elim x S) := by
  classical
  constructor
  · intro hsol
    have hcard_le : schemeCard k m ≤ (n + k).choose k := schemeCard_le_of_isNSolvable m x hsol
    set r := (n + k).choose k - schemeCard k m
    have hstep : ∀ t ≤ r,
        ∃ S : Fin t → (Fin k → K),
          Function.Injective (Sum.elim x S) ∧ (∀ j, eval (S j) g ≠ 0) ∧
            IsNSolvable k n (Sum.elim m (fun _ : Fin t ↦ 1)) (Sum.elim x S) := by
      intro t
      induction t with
      | zero =>
        intro _
        refine ⟨Fin.elim0, ?_, fun j ↦ j.elim0, ?_⟩
        · rintro (a | a) (b | b) hab
          · exact congrArg Sum.inl (hx hab)
          · exact b.elim0
          · exact a.elim0
          · exact a.elim0
        · rw [isNSolvable_iff]
          rw [isNSolvable_iff] at hsol
          intro Λ
          obtain ⟨p, hp_deg, hp⟩ := hsol fun i α hα ↦ Λ (Sum.inl i) α hα
          refine ⟨p, hp_deg, ?_⟩
          rintro (i | j) α hα
          · exact hp i α hα
          · exact j.elim0
      | succ t ih =>
        intro ht
        obtain ⟨S, hS_inj, hS_g, hS_sol⟩ := ih (Nat.le_of_succ_le ht)
        have hcard_t : schemeCard k (Sum.elim m (fun _ : Fin t ↦ 1)) = schemeCard k m + t := by
          rw [schemeCard_sumElim]
          simp [schemeCard]
        have hlt : schemeCard k (Sum.elim m (fun _ : Fin t ↦ 1)) < (n + k).choose k := by
          rw [hcard_t]
          omega
        obtain ⟨p, hp_deg, hp_ne, hp_van⟩ :=
          exists_ne_zero_vanish_of_lt (Sum.elim m (fun _ : Fin t ↦ 1)) (Sum.elim x S) hlt
        let i0 : Fin k := ⟨0, Nat.pos_of_ne_zero (by omega)⟩
        have hlin_ne (c : K) : (X i0 - C c : MvPolynomial (Fin k) K) ≠ 0 := by
          intro h0
          have hcf := congrArg (fun f : MvPolynomial (Fin k) K ↦ f.coeff (Finsupp.single i0 1)) h0
          have hne : (0 : Fin k →₀ ℕ) ≠ Finsupp.single i0 1 := by
            intro h
            have h01 := congrArg (fun u : Fin k →₀ ℕ ↦ u i0) h
            simp at h01
          simp [hne] at hcf
        let qx : MvPolynomial (Fin k) K := ∏ i : ι, (X i0 - C (x i i0))
        let qs : MvPolynomial (Fin k) K := ∏ j : Fin t, (X i0 - C (S j i0))
        have hqx : qx ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hlin_ne _
        have hqs : qs ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hlin_ne _
        obtain ⟨y, hy_p, hy_rest⟩ :=
          exists_eval_mul_ne_zero hp_ne (mul_ne_zero hg (mul_ne_zero hqx hqs))
        rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff] at hy_rest
        have hy_x : ∀ i, y ≠ x i := fun i hi ↦ by
          apply hy_rest.2.1
          dsimp only [qx]
          rw [map_prod]
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
        have hy_S : ∀ j, y ≠ S j := fun j hj ↦ by
          apply hy_rest.2.2
          dsimp only [qs]
          rw [map_prod]
          exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])
        let S' : Fin (t + 1) → (Fin k → K) := Fin.snoc S y
        refine ⟨S', ?_, ?_, ?_⟩
        · rintro (a | a) (b | b) hab
          · exact congrArg Sum.inl (hx hab)
          · cases b using Fin.lastCases with
            | last => exact (hy_x a (by simpa [S'] using hab.symm)).elim
            | cast b' =>
              have heq := hS_inj (by simpa [S', Fin.snoc_castSucc] using hab :
                Sum.elim x S (Sum.inl a) = Sum.elim x S (Sum.inr b'))
              cases heq
          · cases a using Fin.lastCases with
            | last => exact (hy_x b (by simpa [S'] using hab)).elim
            | cast a' =>
              have heq := hS_inj (by simpa [S', Fin.snoc_castSucc] using hab :
                Sum.elim x S (Sum.inr a') = Sum.elim x S (Sum.inl b))
              cases heq
          · cases a using Fin.lastCases with
            | last =>
              cases b using Fin.lastCases with
              | last => rfl
              | cast b' =>
                exact (hy_S b' (by simpa [S', Fin.snoc_castSucc] using hab)).elim
            | cast a' =>
              cases b using Fin.lastCases with
              | last => exact (hy_S a' (by simpa [S', Fin.snoc_castSucc] using hab.symm)).elim
              | cast b' =>
                have heq := hS_inj (by simpa [S', Fin.snoc_castSucc] using hab :
                  Sum.elim x S (Sum.inr a') = Sum.elim x S (Sum.inr b'))
                cases heq
                rfl
        · intro j
          cases j using Fin.lastCases with
          | last => simpa [S'] using hy_rest.1
          | cast j' => simpa [S', Fin.snoc_castSucc] using hS_g j'
        · rw [isNSolvable_iff]
          rw [isNSolvable_iff] at hS_sol
          intro Λ
          let Λ0 (u : ι ⊕ Fin t) (α : Fin k →₀ ℕ) (hα : α.degree < Sum.elim m (fun _ ↦ 1) u) :
              K :=
            match u with
            | Sum.inl i => Λ (Sum.inl i) α hα
            | Sum.inr j => Λ (Sum.inr j.castSucc) α hα
          obtain ⟨q, hq_deg, hq⟩ := hS_sol Λ0
          have h0_deg :
              (0 : Fin k →₀ ℕ).degree < Sum.elim m (fun _ ↦ 1) (Sum.inr (Fin.last t)) := by
            simp
          let c : K := (Λ (Sum.inr (Fin.last t)) 0 h0_deg - eval y q) / eval y p
          have hcp : C c * p ∈ restrictTotalDegree (Fin k) K n := by
            rw [← smul_eq_C_mul]
            exact Submodule.smul_mem (restrictTotalDegree (Fin k) K n) c hp_deg
          refine ⟨q + C c * p, add_mem hq_deg hcp, ?_⟩
          rintro (i | j) α hα
          · have hpi := hp_van (Sum.inl i) α hα
            have hqi := hq (Sum.inl i) α hα
            rw [← smul_eq_C_mul, map_add, LinearMap.map_smul, smul_eq_C_mul, map_add, map_mul,
              eval_C]
            simp only [Sum.elim_inl] at hpi hqi ⊢
            rw [hpi, mul_zero, add_zero]
            exact hqi
          · cases j using Fin.lastCases with
            | last =>
              have hα0 : α = 0 := Finsupp.ext fun u ↦
                Nat.eq_zero_of_le_zero ((Finsupp.le_degree u α).trans
                  (Nat.lt_one_iff.mp (by simpa using hα)).le)
              subst hα0
              simp only [multiPDeriv_zero, eval_add, eval_mul, eval_C, S', Sum.elim_inr,
                Fin.snoc_last, c]
              rw [div_mul_cancel₀ _ hy_p]
              ring
            | cast j' =>
              have hpj := hp_van (Sum.inr j') α hα
              have hqj := hq (Sum.inr j') α hα
              rw [← smul_eq_C_mul, map_add, LinearMap.map_smul, smul_eq_C_mul]
              simp only [S', Sum.elim_inr, Fin.snoc_castSucc, map_add, map_mul, eval_C]
              simp only [Sum.elim_inr] at hpj hqj
              rw [hpj, mul_zero, add_zero]
              exact hqj
    obtain ⟨S, hS_inj, hS_g, hS_sol⟩ := hstep r le_rfl
    refine ⟨S, hS_inj, hS_g, ?_⟩
    have hexact : schemeCard k (Sum.elim m (fun _ : Fin r ↦ 1)) = (n + k).choose k := by
      rw [schemeCard_sumElim]
      have hsr : schemeCard k (fun _ : Fin r ↦ 1) = r := by
        simp [schemeCard]
      rw [hsr]
      omega
    exact ((isNCorrect_tfae_of_exact _ _ hexact).out 1 2).mpr hS_sol
  · intro ⟨S, _, _, hcorr⟩
    rw [isNSolvable_iff]
    have hsol : IsNSolvable k n (Sum.elim m (fun _ ↦ 1)) (Sum.elim x S) :=
      ((isNCorrect_tfae_of_exact _ _ (schemeCard_eq_of_isNCorrect _ _ hcorr)).out 1 2).mp hcorr
    rw [isNSolvable_iff] at hsol
    intro Λ
    obtain ⟨p, hp_deg, hp⟩ := hsol fun u α hα ↦
      match u with
      | Sum.inl i => Λ i α hα
      | Sum.inr _ => 0
    exact ⟨p, hp_deg, fun i α hα ↦ hp (Sum.inl i) α hα⟩

/-- **Proposition 1.8**: in dimension `k ≥ 1`, $(\mathcal{N}, \mathcal{X})^k$
is $n$-solvable if and only if some extension by `n^{(k)} - \mathcal{N}_\#^k` distinct simple
points is $n$-correct. -/
theorem exists_exact_extension_iff {k n : ℕ} (hk : 1 ≤ k) {ι K : Type*} [Fintype ι] [Field K]
    [CharZero K] (m : ι → ℕ) (x : ι → (Fin k → K)) (hx : Function.Injective x) :
    IsNSolvable k n m x ↔
      ∃ S : Fin ((n + k).choose k - schemeCard k m) → (Fin k → K),
        Function.Injective (Sum.elim x S) ∧
          IsNCorrect k n (Sum.elim m (fun _ ↦ 1)) (Sum.elim x S) := by
  rw [exists_exact_extension_avoiding hk m x hx (g := 1) one_ne_zero]
  constructor
  · rintro ⟨S, hS_inj, _, hcorr⟩; exact ⟨S, hS_inj, hcorr⟩
  · rintro ⟨S, hS_inj, hcorr⟩; exact ⟨S, hS_inj, fun _ ↦ by simp, hcorr⟩

/-- **Corollary 1.9**: if $(\mathcal{N}, \mathcal{X})^k$ is $n$-solvable, then
the subspace $\Pi_{\mathcal{N}\mathcal{X}}^k$ of polynomials in $\Pi_n^k$ vanishing on
$(\mathcal{N}, \mathcal{X})^k$ has dimension $n^{(k)} - \mathcal{N}_\#^k$. -/
theorem finrank_ker_hermiteEvalMap {k n : ℕ} {ι K : Type*} [Fintype ι] [Field K]
    (m : ι → ℕ) (x : ι → (Fin k → K)) (hsol : IsNSolvable k n m x) :
    Module.finrank K (LinearMap.ker (hermiteEvalMap k n m x)) =
      (n + k).choose k - schemeCard k m := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (hermiteEvalMap k n m x)
  rw [LinearMap.range_eq_top.mpr hsol, finrank_top, Module.finrank_fintype_fun_eq_card, card_param,
    finrank_restrictTotalDegree_fin] at hrk
  omega

/-- **Remark 1.10(i)**: $n$-solvability is stable under sufficiently small
perturbations of the interpolation points $\mathcal{X}$. -/
theorem isNSolvable_perturb {k n : ℕ} {ι K : Type*} [Finite ι]
    [NontriviallyNormedField K] (m : ι → ℕ) (x : ι → (Fin k → K))
    (hsol : IsNSolvable k n m x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x' : ι → (Fin k → K),
      (∀ i j, ‖x' i j - x i j‖ < δ) → IsNSolvable k n m x' := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨r, hr⟩ := LinearMap.exists_rightInverse_of_surjective (hermiteEvalMap k n m x)
    (LinearMap.range_eq_top.mpr hsol)
  let A (x' : ι → (Fin k → K)) : Matrix (Param k m) (Param k m) K :=
    LinearMap.toMatrix (Pi.basisFun K (Param k m)) (Pi.basisFun K (Param k m))
      ((hermiteEvalMap k n m x').comp r)
  have hAx : A x = 1 := by
    simp [A, hr]
  have hcont_eval (p : MvPolynomial (Fin k) K) (i : ι) :
      Continuous (fun x' : ι → (Fin k → K) ↦ eval (x' i) p) := by
    induction p using MvPolynomial.induction_on with
    | C a => simpa using continuous_const
    | add p q hp hq =>
      simp_rw [map_add]
      exact hp.add hq
    | mul_X p j hp =>
      simp_rw [map_mul, eval_X]
      exact hp.mul ((continuous_apply j).comp (continuous_apply i))
  have hcont_det : Continuous (fun x' : ι → (Fin k → K) ↦ (A x').det) := by
    refine Continuous.matrix_det (continuous_pi fun u ↦ continuous_pi fun v ↦ ?_)
    simpa [A, LinearMap.toMatrix_apply] using
      hcont_eval (multiPDeriv u.2.1 (r (Pi.basisFun K (Param k m) v)).1) u.1
  have hmem : {x' : ι → (Fin k → K) | (A x').det ≠ 0} ∈ nhds x :=
    (isOpen_ne.preimage hcont_det).mem_nhds (by simp [hAx])
  rw [Metric.mem_nhds_iff] at hmem
  obtain ⟨δ, hδ_pos, hball⟩ := hmem
  refine ⟨δ, hδ_pos, fun x' hx' ↦ ?_⟩
  have hdist : dist x' x < δ := by
    rw [dist_pi_lt_iff hδ_pos]
    intro i
    rw [dist_pi_lt_iff hδ_pos]
    intro j
    simpa [dist_eq_norm] using hx' i j
  have hdet_ne : (A x').det ≠ 0 := hball hdist
  set e := LinearMap.toMatrix (Pi.basisFun K (Param k m)) (Pi.basisFun K (Param k m))
  have hcomp_eq : ((hermiteEvalMap k n m x').comp r).comp (e.symm (A x')⁻¹) = LinearMap.id := by
    apply e.injective
    rw [LinearMap.toMatrix_comp (Pi.basisFun K (Param k m)) (Pi.basisFun K (Param k m))
      (Pi.basisFun K (Param k m)), e.apply_symm_apply, LinearMap.toMatrix_id]
    exact Matrix.mul_nonsing_inv (A x') hdet_ne.isUnit
  intro Λ
  exact ⟨r (e.symm (A x')⁻¹ Λ), congrArg (· Λ) hcomp_eq⟩

end InterpolationProblem

end Papers.arxiv_2509_14359



