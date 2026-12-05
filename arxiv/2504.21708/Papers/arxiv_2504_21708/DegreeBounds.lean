module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thi Xuan Vu, "Computing Polynomial
   Representation in Subrings of Multivariate Polynomial Rings", arXiv:2504.21708 (v1),
   https://arxiv.org/abs/2504.21708. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Invariant.ChevalleyShephardTodd
public import PaperLib.RingTheory.Invariant.ReflectionInvariants
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Papers.arxiv_2504_21708.Representation
public import Papers.arxiv_2504_21708.StraightLineProgram
public import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# Degree Bounds for Subring Polynomial Representations and Invariant Rings

This file formalizes Section 4 (*Some degree bounds*) of Thi Xuan Vu,
*Computing Polynomial Representation in Subrings of Multivariate Polynomial Rings*
(`arXiv:2504.21708v1`). The concrete worked examples (Examples 4.1, 4.3, 4.6, and 4.7) are
formalized in `Papers.«arxiv-2504.21708».DegreeBoundsExamples`.

Given an algebraically independent generating tuple $g = (g_1, \dots, g_n)$ of a subalgebra
$\mathcal{S} = \mathbb{K}[g_1, \dots, g_n] \subseteq \mathbb{K}[x_1, \dots, x_n]$ and a polynomial
$h = f(g_1, \dots, g_n) \in \mathcal{S}$, the complexity of computing the representing polynomial
$f \in \mathbb{K}[u_1, \dots, u_n]$ depends on $\deg(f)$. When $g_1, \dots, g_n$ are weighted
homogeneous (or homogeneous basic invariants of a finite pseudo-reflection group), the weighted
degree and standard total degree of $f$ are controlled directly by the degree of $h$.

## Main declarations

* `Papers.«arxiv-2504.21708».scaleExponent` and `Papers.«arxiv-2504.21708».weightedHomMap`:
  the monomial exponent scaling map $s \mapsto (w_1 s_1, \dots, w_n s_n)$ and the substitution
  homomorphism $\mathrm{hom}_W(g) := g(x_1^{w_1}, \dots, x_n^{w_n})$.
* `Papers.«arxiv-2504.21708».isWeightedHomogeneous_iff_isHomogeneous_weightedHomMap` and
  `Papers.«arxiv-2504.21708».totalDegree_weightedHomMap_eq_weightedTotalDegree`: characterization
  of $W$-homogeneity and $W$-total degree via ordinary homogeneity and total degree of
  $\mathrm{hom}_W(g)$ for positive weights $W \in \mathbb{N}_{>0}^n$.
* `Papers.«arxiv-2504.21708».totalDegree_le_weightedTotalDegree`: for positive weights
  $W \in \mathbb{N}_{>0}^n$, $\deg(f) \le \deg_W(f)$.
* `Papers.«arxiv-2504.21708».generatorWeights`,
  `Papers.«arxiv-2504.21708».weightedTotalDegree_aeval_le`,
  `Papers.«arxiv-2504.21708».weightedTotalDegree_aeval_eq`, and
  `Papers.«arxiv-2504.21708».weightedTotalDegree_representationPoly_eq`: for algebraically
  independent $W$-homogeneous polynomials $g_1, \dots, g_n$ and
  $W' = (\deg_W(g_1), \dots, \deg_W(g_n))$, the unique representing polynomial $f$ of
  $h = f(g_1, \dots, g_n)$ satisfies $\deg_{W'}(f) = \deg_W(h)$.
* `Papers.«arxiv-2504.21708».isPseudoReflection_iff_charpoly_of_isOfFinOrder`,
  `Papers.«arxiv-2504.21708».isPseudoReflection_iff_charpoly_of_mem_finite`, and
  `Papers.«arxiv-2504.21708».isPseudoReflection_iff_rootMultiplicity_of_mem_finite`:
  characteristic-zero eigenvalue and characteristic-polynomial characterization of finite-order
  pseudo-reflections ($\chi_A(X) = (X - 1)^{n - 1} (X - \zeta)$ with $\zeta \neq 1$).
* `Papers.«arxiv-2504.21708».theorem_4_4_chevalley_shephard_todd` and
  `Papers.«arxiv-2504.21708».theorem_4_4_chevalley_shephard_todd_row`: full characteristic-zero
  Chevalley–Shephard–Todd theorem for arbitrary finite subgroups $\mathcal{G} \le
  \mathrm{GL}_n(\mathbb{K})$ in both column-action (`FixedPoints.subalgebra`) and row-substitution
  ($h(A \cdot \mathbf{x}) = h(\mathbf{x})$) forms, together with the characteristic-free special
  cases `chevalley_shephard_todd_bot_generatedSubalgebra`,
  `chevalley_shephard_todd_fin_zero_generatedSubalgebra`, and
  `chevalley_shephard_todd_negOneSubgroupRat_generatedSubalgebra`.
* `Papers.«arxiv-2504.21708».totalDegree_pos_of_algebraicIndependent`,
  `Papers.«arxiv-2504.21708».totalDegreeWeights`,
  `Papers.«arxiv-2504.21708».weightedTotalDegree_eq_totalDegree_aeval`,
  `Papers.«arxiv-2504.21708».totalDegree_le_totalDegree_aeval`, and
  `Papers.«arxiv-2504.21708».weightedTotalDegree_representationPoly_eq_totalDegree_and_le`: for
  algebraically independent homogeneous generators $g_1, \dots, g_n$ and
  $W' = (\deg(g_1), \dots, \deg(g_n))$, $\deg_{W'}(f) = \deg(h)$ and $\deg(f) \le \deg(h)$.
* `Papers.«arxiv-2504.21708».existsUnique_representation_pseudoReflectionGroup_degree_le`,
  `Papers.«arxiv-2504.21708».exists_basicInvariants_and_representation_degree_le`,
  `Papers.«arxiv-2504.21708».representationAlg_pseudoReflectionGroup_eq_and_cost`,
  `Papers.«arxiv-2504.21708».theorem_4_8_pseudoReflectionGroup`,
  `Papers.«arxiv-2504.21708».theorem_4_8_pseudoReflectionGroup_row`,
  `Papers.«arxiv-2504.21708».theorem_4_8_of_isPseudoReflectionGroup`, and
  `Papers.«arxiv-2504.21708».theorem_4_8_of_isPseudoReflectionGroup_row`: degree, Monte Carlo,
  concrete $O(n L_1 + n^4)$ Newton–Hensel step SLP realization, and uniform
  $\tilde{O}((n L_1 + n^4 + L_2) \mathcal{M}(\max(1, \deg(h)), n))$ complexity specialization
  (`representationTotalCost` and `representationCircuitTotalCost` with `c = 22`) for invariants of
  arbitrary finite pseudo-reflection groups in characteristic zero (column-action and
  row-substitution forms).

## Source correspondence

* Weighted degrees and $\mathrm{hom}_W(g)$: Section 4, lines 734–743.
* Lemma 4.2: Section 4, lines 750–791.
* Pseudo-reflection eigenvalue characterization (`main.tex:810`), Theorem 4.4
  (Chevalley–Shephard–Todd), Lemma 4.5, and Theorem 4.8 (column and row
  forms): Section 4, lines 798–873.
-/

public section

namespace Papers.arxiv_2504_21708

/-! ### 1. Weighted Homogeneous Polynomials and the Substitution Map $\mathrm{hom}_W(g)$ -/

/-- Scales each coordinate $s_i$ of a multi-index $s : \mathrm{Fin}\, n \to_0 \mathbb{N}$ by the
weight $w_i$, sending $s$ to $\sum_i (w_i s_i) e_i$. -/
noncomputable def scaleExponent {n : ℕ} (w : Fin n → ℕ) (s : Fin n →₀ ℕ) : Fin n →₀ ℕ :=
  s.sum fun i k ↦ Finsupp.single i (w i * k)

/-- Definitional unfolding of `scaleExponent`. -/
theorem scaleExponent_def {n : ℕ} (w : Fin n → ℕ) (s : Fin n →₀ ℕ) :
    scaleExponent w s = s.sum fun i k ↦ Finsupp.single i (w i * k) := by rfl

/-- `scaleExponent w` maps the zero multi-index to zero. -/
@[simp]
theorem scaleExponent_zero {n : ℕ} (w : Fin n → ℕ) :
    scaleExponent w 0 = 0 :=
  Finsupp.sum_zero_index

/-- `scaleExponent w` scales a single-variable exponent `Finsupp.single i k` to
`Finsupp.single i (w i * k)`. -/
@[simp]
theorem scaleExponent_single {n : ℕ} (w : Fin n → ℕ) (i : Fin n) (k : ℕ) :
    scaleExponent w (Finsupp.single i k) = Finsupp.single i (w i * k) :=
  Finsupp.sum_single_index (by simp)

/-- `scaleExponent w` is additive on multi-indices. -/
theorem scaleExponent_add {n : ℕ} (w : Fin n → ℕ) (s₁ s₂ : Fin n →₀ ℕ) :
    scaleExponent w (s₁ + s₂) = scaleExponent w s₁ + scaleExponent w s₂ :=
  Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [mul_add, Finsupp.single_add])

/-- Pointwise evaluation of `scaleExponent w s` at coordinate $i$ equals $w_i s_i$. -/
@[simp]
theorem scaleExponent_apply {n : ℕ} (w : Fin n → ℕ) (s : Fin n →₀ ℕ) (i : Fin n) :
    scaleExponent w s i = w i * s i := by
  induction s using Finsupp.induction with
  | zero => simp
  | single_add j k f hj hk ih =>
    rw [scaleExponent_add, scaleExponent_single, Finsupp.add_apply, Finsupp.add_apply, ih,
      Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with hji
    · subst hji; ring
    · ring

/-- The ordinary degree of `scaleExponent w s` equals the $w$-weighted degree
`Finsupp.weight w s`. -/
@[simp]
theorem degree_scaleExponent {n : ℕ} (w : Fin n → ℕ) (s : Fin n →₀ ℕ) :
    (scaleExponent w s).degree = Finsupp.weight w s := by
  induction s using Finsupp.induction with
  | zero => simp
  | single_add i k f hi hk ih =>
    have hsingle : Finsupp.weight w (Finsupp.single i k) = w i * k := by
      rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), smul_eq_mul, mul_comm]
    rw [scaleExponent_add, map_add, map_add, ih, scaleExponent_single, Finsupp.degree_single,
      hsingle]

/-- When all weights $w_i$ are strictly positive, `scaleExponent w` is injective. -/
theorem scaleExponent_injective {n : ℕ} {w : Fin n → ℕ} (hw : ∀ i : Fin n, 0 < w i) :
    Function.Injective (scaleExponent w) := by
  intro s₁ s₂ h
  ext i
  have hi := congrArg (fun s : Fin n →₀ ℕ ↦ s i) h
  simp only [scaleExponent_apply] at hi
  exact Nat.eq_of_mul_eq_mul_left (hw i) hi

/-- The weighted homogenization substitution map
$\mathrm{hom}_W(g) := g(x_1^{w_1}, \dots, x_n^{w_n})$ on $\mathbb{K}[x_1, \dots, x_n]$. -/
noncomputable def weightedHomMap {K : Type*} [CommSemiring K] {n : ℕ} (w : Fin n → ℕ) :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  MvPolynomial.aeval (fun i ↦ MvPolynomial.X i ^ w i)

/-- Definitional unfolding of `weightedHomMap`. -/
theorem weightedHomMap_def {K : Type*} [CommSemiring K] {n : ℕ} (w : Fin n → ℕ) :
    weightedHomMap (K := K) w = MvPolynomial.aeval (fun i ↦ MvPolynomial.X i ^ w i) := by rfl

/-- `weightedHomMap w` sends the $i$-th coordinate variable $X_i$ to $X_i^{w_i}$. -/
@[simp]
theorem weightedHomMap_X {K : Type*} [CommSemiring K] {n : ℕ} (w : Fin n → ℕ) (i : Fin n) :
    weightedHomMap (K := K) w (MvPolynomial.X i) = MvPolynomial.X i ^ w i :=
  MvPolynomial.aeval_X (fun j ↦ MvPolynomial.X (R := K) j ^ w j) i

/-- `weightedHomMap w` fixes constant polynomials `MvPolynomial.C c`. -/
theorem weightedHomMap_C {K : Type*} [CommSemiring K] {n : ℕ} (w : Fin n → ℕ) (c : K) :
    weightedHomMap w (MvPolynomial.C c) = MvPolynomial.C c :=
  MvPolynomial.aeval_C (fun j ↦ MvPolynomial.X (R := K) j ^ w j) c

/-- `weightedHomMap w` acts on a monomial `monomial s c` by scaling its exponent vector via
`scaleExponent w`. -/
@[simp]
theorem weightedHomMap_monomial {K : Type*} [CommSemiring K] {n : ℕ} (w : Fin n → ℕ)
    (s : Fin n →₀ ℕ) (c : K) :
    weightedHomMap w (MvPolynomial.monomial s c) =
      MvPolynomial.monomial (scaleExponent w s) c := by
  induction s using Finsupp.induction with
  | zero =>
    rw [scaleExponent_zero, ← MvPolynomial.C_apply, weightedHomMap_C]
  | single_add i k f hi hk ih =>
    have hsplit : MvPolynomial.monomial (Finsupp.single i k + f) c =
        MvPolynomial.X i ^ k * MvPolynomial.monomial f c := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    rw [hsplit, map_mul, map_pow, weightedHomMap_X, ih, ← pow_mul,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul,
      scaleExponent_add, scaleExponent_single]

/-- For positive weights $w_i > 0$, the coefficient of `scaleExponent w s` in
`weightedHomMap w g` equals `g.coeff s`. -/
theorem coeff_weightedHomMap_scaleExponent {K : Type*} [CommSemiring K] {n : ℕ}
    {w : Fin n → ℕ} (hw : ∀ i : Fin n, 0 < w i) (g : MvPolynomial (Fin n) K)
    (s : Fin n →₀ ℕ) :
    (weightedHomMap w g).coeff (scaleExponent w s) = g.coeff s := by
  classical
  conv_lhs => rw [g.as_sum, map_sum]
  simp only [weightedHomMap_monomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hs : s ∈ g.support
  · rw [Finset.sum_eq_single s]
    · simp
    · intro d _ hds
      exact ite_eq_right_iff.mpr fun h ↦ (hds (scaleExponent_injective hw h)).elim
    · intro hnot
      exact (hnot hs).elim
  · rw [MvPolynomial.notMem_support_iff.mp hs]
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    refine ite_eq_right_iff.mpr fun h ↦ ?_
    exact (hs (scaleExponent_injective hw h ▸ hd)).elim

/-- For positive weights $w_i > 0$, the substitution homomorphism `weightedHomMap w` is
injective. -/
theorem weightedHomMap_injective {K : Type*} [CommSemiring K] {n : ℕ}
    {w : Fin n → ℕ} (hw : ∀ i : Fin n, 0 < w i) :
    Function.Injective (weightedHomMap (K := K) w) := by
  intro g₁ g₂ h
  ext s
  rw [← coeff_weightedHomMap_scaleExponent hw g₁ s,
    ← coeff_weightedHomMap_scaleExponent hw g₂ s, h]

/-- Each monomial $X_i^{w_i}$ is homogeneous of degree $w_i$. -/
private theorem isHomogeneous_X_pow_weight {K : Type*} [CommSemiring K] {n : ℕ}
    (w : Fin n → ℕ) (i : Fin n) :
    (MvPolynomial.X i ^ w i : MvPolynomial (Fin n) K).IsHomogeneous (w i) := by
  simpa using (MvPolynomial.isHomogeneous_X K i).pow (w i)

/-- If $g$ is $w$-weighted homogeneous of degree $d$, then $\mathrm{hom}_w(g)$ is homogeneous of
degree $d$. -/
theorem isHomogeneous_weightedHomMap_of_isWeightedHomogeneous {K : Type*} [CommSemiring K]
    {n : ℕ} (w : Fin n → ℕ) {g : MvPolynomial (Fin n) K} {d : ℕ}
    (hg : g.IsWeightedHomogeneous w d) :
    (weightedHomMap w g).IsHomogeneous d :=
  hg.aeval (isHomogeneous_X_pow_weight w)

/-- For positive weights $W = (w_1, \dots, w_n) \in \mathbb{N}_{>0}^n$, a polynomial $g$ is
$W$-weighted homogeneous of $W$-degree $d$ if and only if
$\mathrm{hom}_W(g) = g(x_1^{w_1}, \dots, x_n^{w_n})$ is homogeneous of degree $d$. -/
theorem isWeightedHomogeneous_iff_isHomogeneous_weightedHomMap {K : Type*} [CommSemiring K]
    {n : ℕ} {w : Fin n → ℕ} (hw : ∀ i : Fin n, 0 < w i)
    (g : MvPolynomial (Fin n) K) (d : ℕ) :
    g.IsWeightedHomogeneous w d ↔ (weightedHomMap w g).IsHomogeneous d :=
  ⟨isHomogeneous_weightedHomMap_of_isWeightedHomogeneous w,
    MvPolynomial.isWeightedHomogeneous_of_isHomogeneous_aeval
      (isHomogeneous_X_pow_weight w) (weightedHomMap_injective hw)⟩

/-- For any weights $w$, the total degree of $\mathrm{hom}_w(g)$ is at most the $w$-weighted total
degree of $g$. -/
theorem totalDegree_weightedHomMap_le_weightedTotalDegree {K : Type*} [CommSemiring K]
    {n : ℕ} (w : Fin n → ℕ) (g : MvPolynomial (Fin n) K) :
    (weightedHomMap w g).totalDegree ≤ g.weightedTotalDegree w := by
  classical
  conv_lhs => rw [g.as_sum, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  rw [weightedHomMap_monomial]
  refine (MvPolynomial.totalDegree_monomial_le (scaleExponent w s) (g.coeff s)).trans ?_
  change (scaleExponent w s).degree ≤ g.weightedTotalDegree w
  rw [degree_scaleExponent]
  exact MvPolynomial.le_weightedTotalDegree w hs

/-- For positive weights $W \in \mathbb{N}_{>0}^n$, the ordinary total degree of
$\mathrm{hom}_W(g)$ equals the $W$-weighted total degree of $g$. -/
theorem totalDegree_weightedHomMap_eq_weightedTotalDegree {K : Type*} [CommSemiring K]
    {n : ℕ} {w : Fin n → ℕ} (hw : ∀ i : Fin n, 0 < w i) (g : MvPolynomial (Fin n) K) :
    (weightedHomMap w g).totalDegree = g.weightedTotalDegree w := by
  refine le_antisymm (totalDegree_weightedHomMap_le_weightedTotalDegree w g) ?_
  refine Finset.sup_le fun s hs ↦ ?_
  have hmem : scaleExponent w s ∈ (weightedHomMap w g).support := by
    rw [MvPolynomial.mem_support_iff, coeff_weightedHomMap_scaleExponent hw]
    exact MvPolynomial.mem_support_iff.mp hs
  rw [← degree_scaleExponent w s]
  exact MvPolynomial.le_totalDegree hmem

/-- For positive weights $W = (w_1, \dots, w_n) \in \mathbb{N}_{>0}^n$, the standard total degree
of any polynomial $f$ is bounded above by its $W$-weighted total degree:
$\deg(f) \le \deg_W(f)$. -/
theorem totalDegree_le_weightedTotalDegree {K : Type*} [CommSemiring K] {n : ℕ}
    {w : Fin n → ℕ} (hw : ∀ i : Fin n, 0 < w i) (f : MvPolynomial (Fin n) K) :
    f.totalDegree ≤ f.weightedTotalDegree w := by
  refine Finset.sup_le fun s hs ↦ ?_
  have hle : (s.sum fun _ e ↦ e) ≤ Finsupp.weight w s := by
    rw [Finsupp.weight_apply]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    dsimp only
    rw [smul_eq_mul]
    exact Nat.le_mul_of_pos_right (s i) (hw i)
  exact hle.trans (MvPolynomial.le_weightedTotalDegree w hs)

/-- A nonzero $w$-weighted homogeneous polynomial of degree $d$ has $w$-weighted total degree
equal to $d$. -/
theorem weightedTotalDegree_of_isWeightedHomogeneous {K : Type*} [CommSemiring K] {n : ℕ}
    {w : Fin n → ℕ} {p : MvPolynomial (Fin n) K} {d : ℕ}
    (hp : p.IsWeightedHomogeneous w d) (hne : p ≠ 0) :
    p.weightedTotalDegree w = d := by
  have hcoe := MvPolynomial.weightedTotalDegree_coe w p hne
  rw [hp.weighted_total_degree hne] at hcoe
  exact WithBot.coe_inj.mp hcoe.symm

/-- The $w$-weighted total degree of a coordinate variable $X_i$ over a nontrivial semiring is
$w_i$. -/
theorem weightedTotalDegree_X {K : Type*} [CommSemiring K] [Nontrivial K] {n : ℕ}
    (w : Fin n → ℕ) (i : Fin n) :
    (MvPolynomial.X i : MvPolynomial (Fin n) K).weightedTotalDegree w = w i :=
  weightedTotalDegree_of_isWeightedHomogeneous (MvPolynomial.isWeightedHomogeneous_X K w i)
    (MvPolynomial.X_ne_zero i)

/-- The $w$-weighted total degree of a constant polynomial `MvPolynomial.C c` is $0$. -/
theorem weightedTotalDegree_C {K : Type*} [CommSemiring K] {n : ℕ}
    (w : Fin n → ℕ) (c : K) :
    (MvPolynomial.C c : MvPolynomial (Fin n) K).weightedTotalDegree w = 0 :=
  (MvPolynomial.isWeightedHomogeneous_zero_iff_weightedTotalDegree_eq_zero).mp
    (MvPolynomial.isWeightedHomogeneous_C w c)

/-- The $w$-weighted total degree of a power $p^k$ is bounded above by $k \cdot \deg_w(p)$. -/
theorem weightedTotalDegree_pow_le {K : Type*} [CommSemiring K] {n : ℕ}
    (w : Fin n → ℕ) (p : MvPolynomial (Fin n) K) (k : ℕ) :
    (p ^ k).weightedTotalDegree w ≤ k * p.weightedTotalDegree w := by
  induction k with
  | zero =>
    rw [pow_zero, zero_mul, ← MvPolynomial.C_1, weightedTotalDegree_C]
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (MvPolynomial.weightedTotalDegree_mul_le w (p ^ k) p).trans (Nat.add_le_add_right ih _)

/-- The $w$-weighted total degree of a finite sum is bounded by the supremum of the $w$-weighted
total degrees of the summands. -/
theorem weightedTotalDegree_finset_sum_le {K ι : Type*} [CommSemiring K] {n : ℕ}
    (w : Fin n → ℕ) (S : Finset ι) (F : ι → MvPolynomial (Fin n) K) :
    (∑ x ∈ S, F x).weightedTotalDegree w ≤ S.sup fun x ↦ (F x).weightedTotalDegree w := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [MvPolynomial.weightedTotalDegree_zero]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (MvPolynomial.weightedTotalDegree_add_le w (F a) _).trans (sup_le_sup_left ih _)

/-- The $w$-weighted total degree of a finite product is bounded by the sum of the $w$-weighted
total degrees of the factors. -/
theorem weightedTotalDegree_finset_prod_le {K ι : Type*} [CommSemiring K] {n : ℕ}
    (w : Fin n → ℕ) (S : Finset ι) (F : ι → MvPolynomial (Fin n) K) :
    (∏ x ∈ S, F x).weightedTotalDegree w ≤ ∑ x ∈ S, (F x).weightedTotalDegree w := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, ← MvPolynomial.C_1, weightedTotalDegree_C]
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.weightedTotalDegree_mul_le w (F a) _).trans (Nat.add_le_add_left ih _)

/-- If $p$ is $w$-weighted homogeneous of degree $d$ with $p \neq 0$ and $\deg_w(q) < d$, then
$\deg_w(p + q) = d$. -/
theorem weightedTotalDegree_add_eq_left_of_isWeightedHomogeneous {K : Type*} [CommRing K]
    {n : ℕ} {w : Fin n → ℕ} {p q : MvPolynomial (Fin n) K} {d : ℕ}
    (hp : p.IsWeightedHomogeneous w d) (hp_ne : p ≠ 0) (hq : q.weightedTotalDegree w < d) :
    (p + q).weightedTotalDegree w = d := by
  have hp_deg : p.weightedTotalDegree w = d := weightedTotalDegree_of_isWeightedHomogeneous hp hp_ne
  refine le_antisymm ?_ ?_
  · refine (MvPolynomial.weightedTotalDegree_add_le w p q).trans ?_
    rw [hp_deg, sup_eq_left.mpr hq.le]
  · by_contra hnot
    have hlt : (p + q).weightedTotalDegree w < d := Nat.lt_of_not_ge hnot
    have hcomp : MvPolynomial.weightedHomogeneousComponent w d (p + q) = 0 :=
      MvPolynomial.weightedHomogeneousComponent_eq_zero d (p + q) hlt
    rw [map_add, hp.weightedHomogeneousComponent_same,
      MvPolynomial.weightedHomogeneousComponent_eq_zero d q hq, add_zero] at hcomp
    exact hp_ne hcomp

/-- If $p$ is $w$-weighted homogeneous of degree $d$ with $p \neq 0$ and $\deg_w(q) < d$, then
$\deg_w(p - q) = d$. -/
theorem weightedTotalDegree_sub_eq_left_of_isWeightedHomogeneous {K : Type*} [CommRing K]
    {n : ℕ} {w : Fin n → ℕ} {p q : MvPolynomial (Fin n) K} {d : ℕ}
    (hp : p.IsWeightedHomogeneous w d) (hp_ne : p ≠ 0) (hq : q.weightedTotalDegree w < d) :
    (p - q).weightedTotalDegree w = d := by
  rw [sub_eq_add_neg]
  have hneg : (-q).weightedTotalDegree w < d := by
    simpa [MvPolynomial.weightedTotalDegree] using hq
  exact weightedTotalDegree_add_eq_left_of_isWeightedHomogeneous hp hp_ne hneg

/-! ### 2. Exact Weighted Degree of Subring Representations -/

/-- The induced generator weight tuple $W' = (\deg_W(g_1), \dots, \deg_W(g_n))$ associated to a
weight vector $W$ and a polynomial family $g = (g_1, \dots, g_n)$. -/
noncomputable def generatorWeights {K : Type*} [CommSemiring K] {n : ℕ}
    (w : Fin n → ℕ) (g : Fin n → MvPolynomial (Fin n) K) : Fin n → ℕ :=
  fun i ↦ (g i).weightedTotalDegree w

/-- Definitional unfolding of `generatorWeights`. -/
theorem generatorWeights_def {K : Type*} [CommSemiring K] {n : ℕ}
    (w : Fin n → ℕ) (g : Fin n → MvPolynomial (Fin n) K) :
    generatorWeights w g = fun i ↦ (g i).weightedTotalDegree w := by rfl

/-- Applying `generatorWeights w g` at index $i$ returns `(g i).weightedTotalDegree w`. -/
@[simp]
theorem generatorWeights_apply {K : Type*} [CommSemiring K] {n : ℕ}
    (w : Fin n → ℕ) (g : Fin n → MvPolynomial (Fin n) K) (i : Fin n) :
    generatorWeights w g i = (g i).weightedTotalDegree w := by rfl

/-- For any polynomials $g_1, \dots, g_n$ and $f$, the $W$-weighted total degree of
$f(g_1, \dots, g_n)$ is bounded above by the $W'$-weighted total degree of $f$, where
$W' = (\deg_W(g_1), \dots, \deg_W(g_n))$. -/
theorem weightedTotalDegree_aeval_le {K : Type*} [CommSemiring K] {n : ℕ}
    (w : Fin n → ℕ) (g : Fin n → MvPolynomial (Fin n) K) (f : MvPolynomial (Fin n) K) :
    (MvPolynomial.aeval g f).weightedTotalDegree w ≤
      f.weightedTotalDegree (generatorWeights w g) := by
  classical
  conv_lhs => rw [f.as_sum, map_sum]
  refine (weightedTotalDegree_finset_sum_le w f.support _).trans (Finset.sup_le fun s hs ↦ ?_)
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  refine (MvPolynomial.weightedTotalDegree_mul_le w _ _).trans ?_
  rw [weightedTotalDegree_C, zero_add]
  refine (weightedTotalDegree_finset_prod_le w s.support _).trans ?_
  have hsum : (∑ i ∈ s.support, (g i ^ s i).weightedTotalDegree w) ≤
      Finsupp.weight (generatorWeights w g) s := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [smul_eq_mul, generatorWeights_apply]
    exact weightedTotalDegree_pow_le w (g i) (s i)
  exact hsum.trans (MvPolynomial.le_weightedTotalDegree (generatorWeights w g) hs)

/-- **Weighted degree identity for algebraically independent weighted homogeneous generators**:
if $g_1, \dots, g_n$ are $W$-weighted homogeneous and algebraically independent over $\mathbb{K}$,
then for every polynomial $f \in \mathbb{K}[u_1, \dots, u_n]$,
$\deg_W(f(g_1, \dots, g_n)) = \deg_{W'}(f)$ where $W' = (\deg_W(g_1), \dots, \deg_W(g_n))$. -/
theorem weightedTotalDegree_aeval_eq {K : Type*} [CommRing K] {n : ℕ}
    (w : Fin n → ℕ) {g : Fin n → MvPolynomial (Fin n) K}
    (hg_hom : ∀ i : Fin n, (g i).IsWeightedHomogeneous w ((g i).weightedTotalDegree w))
    (hg_ind : AlgebraicIndependent K g) (f : MvPolynomial (Fin n) K) :
    (MvPolynomial.aeval g f).weightedTotalDegree w =
      f.weightedTotalDegree (generatorWeights w g) := by
  let w' : Fin n → ℕ := generatorWeights w g
  have hg_hom' : ∀ i : Fin n, (g i).IsWeightedHomogeneous w (w' i) := hg_hom
  refine le_antisymm (weightedTotalDegree_aeval_le w g f) ?_
  refine Finset.sup_le fun s hs ↦ ?_
  by_contra hnot
  have hlt : (MvPolynomial.aeval g f).weightedTotalDegree w < Finsupp.weight w' s :=
    Nat.lt_of_not_ge hnot
  have hzero : MvPolynomial.weightedHomogeneousComponent w (Finsupp.weight w' s)
      (MvPolynomial.aeval g f) = 0 :=
    MvPolynomial.weightedHomogeneousComponent_eq_zero (Finsupp.weight w' s)
      (MvPolynomial.aeval g f) hlt
  rw [MvPolynomial.weightedHomogeneousComponent_aeval hg_hom' f (Finsupp.weight w' s)] at hzero
  have hcomp : MvPolynomial.weightedHomogeneousComponent w' (Finsupp.weight w' s) f = 0 :=
    algebraicIndependent_iff_injective_aeval.mp hg_ind (hzero.trans (map_zero _).symm)
  have hcoeff := congrArg (fun q : MvPolynomial (Fin n) K ↦ q.coeff s) hcomp
  rw [MvPolynomial.coeff_weightedHomogeneousComponent, ite_eq_left rfl] at hcoeff
  exact MvPolynomial.mem_support_iff.mp hs (by simpa using hcoeff)

/-- Subalgebra representation form of the weighted degree identity: for any
$h \in \mathcal{S} = \mathbb{K}[g_1, \dots, g_n]$ where $g_1, \dots, g_n$ are $W$-weighted
homogeneous and algebraically independent, the unique representing polynomial
$f = \mathrm{representationPoly}\, hg_{\mathrm{ind}}\, h$ satisfies
$\deg_{W'}(f) = \deg_W(h)$. -/
theorem weightedTotalDegree_representationPoly_eq {K : Type*} [CommRing K] {n : ℕ}
    (w : Fin n → ℕ) {g : Fin n → MvPolynomial (Fin n) K}
    (hg_hom : ∀ i : Fin n, (g i).IsWeightedHomogeneous w ((g i).weightedTotalDegree w))
    (hg_ind : AlgebraicIndependent K g) (h : generatedSubalgebra g) :
    (representationPoly hg_ind h).weightedTotalDegree (generatorWeights w g) =
      (h : MvPolynomial (Fin n) K).weightedTotalDegree w := by
  rw [← weightedTotalDegree_aeval_eq w hg_hom hg_ind (representationPoly hg_ind h),
    aeval_representationPoly]

/-- Existential uniqueness form of the weighted degree identity for
$h \in \mathcal{S} = \mathbb{K}[g_1, \dots, g_n]$: there exists a unique
$f \in \mathbb{K}[u_1, \dots, u_n]$ such that $h = f(g_1, \dots, g_n)$, and it satisfies
$\deg_{W'}(f) = \deg_W(h)$. -/
theorem existsUnique_representation_weightedTotalDegree_eq {K : Type*} [CommRing K] {n : ℕ}
    (w : Fin n → ℕ) {g : Fin n → MvPolynomial (Fin n) K}
    (hg_hom : ∀ i : Fin n, (g i).IsWeightedHomogeneous w ((g i).weightedTotalDegree w))
    (hg_ind : AlgebraicIndependent K g) {h : MvPolynomial (Fin n) K}
    (hh : h ∈ generatedSubalgebra g) :
    ∃! f : MvPolynomial (Fin n) K,
      MvPolynomial.aeval g f = h ∧
        f.weightedTotalDegree (generatorWeights w g) = h.weightedTotalDegree w := by
  refine ⟨representationPoly hg_ind ⟨h, hh⟩,
    ⟨aeval_representationPoly hg_ind ⟨h, hh⟩,
      weightedTotalDegree_representationPoly_eq w hg_hom hg_ind ⟨h, hh⟩⟩, ?_⟩
  rintro f ⟨hf, -⟩
  exact (eq_representationPoly_iff hg_ind ⟨h, hh⟩ f).mpr hf

/-! ### 3. Finite Pseudo-Reflection Group Invariants and Standard Degree Bounds -/

private theorem rank_sub_one_add_rootMultiplicity_one_charpoly_eq
    {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin n) K) (hfin : IsOfFinOrder A) :
    ((A : Matrix (Fin n) (Fin n) K) - 1).rank +
      (A : Matrix (Fin n) (Fin n) K).charpoly.rootMultiplicity 1 = n := by
  let M : Matrix (Fin n) (Fin n) K := (A : Matrix (Fin n) (Fin n) K)
  let T : Module.End K (Fin n → K) := M.mulVecLin
  obtain ⟨m, hm, hAm⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have hMm : M ^ m = 1 := by
    change (A : Matrix (Fin n) (Fin n) K) ^ m = 1
    rw [← Units.val_pow_eq_pow_val, hAm, Units.val_one]
  have hmulVecPow : ∀ k : ℕ, (M ^ k).mulVecLin = T ^ k := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, pow_zero, Matrix.mulVecLin_one]
      rfl
    | succ k ih =>
      rw [pow_succ, pow_succ, Matrix.mulVecLin_mul, ih]
      rfl
  have hTm : T ^ m = 1 := by
    rw [← hmulVecPow m, hMm, Matrix.mulVecLin_one]
    rfl
  have hTss : T.IsFinitelySemisimple := by
    have hmK : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hsep : (Polynomial.X ^ m - 1 : Polynomial K).Separable := by
      simpa only [map_one] using Polynomial.separable_X_pow_sub_C (1 : K) hmK one_ne_zero
    have haeval : Polynomial.aeval T (Polynomial.X ^ m - 1 : Polynomial K) = 0 := by
      simp [hTm]
    exact (Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsep.squarefree
      haeval).isFinitelySemisimple
  have heig : T.eigenspace 1 = LinearMap.ker (M - 1).mulVecLin := by
    ext v
    rw [Module.End.mem_eigenspace_iff, one_smul, LinearMap.mem_ker]
    change M.mulVec v = v ↔ (M - 1).mulVec v = 0
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
  have hmult : M.charpoly.rootMultiplicity 1 = Module.finrank K (T.eigenspace 1) := by
    rw [← Matrix.charpoly_mulVecLin M, ← LinearMap.finrank_maxGenEigenspace_eq T 1,
      hTss.maxGenEigenspace_eq_eigenspace 1]
  have hrk : (M - 1).rank + Module.finrank K (LinearMap.ker (M - 1).mulVecLin) = n := by
    simpa [Matrix.rank, Module.finrank_fin_fun] using
      LinearMap.finrank_range_add_finrank_ker (M - 1).mulVecLin
  rwa [← heig, ← hmult] at hrk

/-- **Eigenvalue and characteristic-polynomial characterization of finite-order pseudo-reflections
(`main.tex:810`)**: over a field $\mathbb{K}$ of characteristic zero, an element
$A \in \mathrm{GL}_n(\mathbb{K})$ of finite order is a pseudo-reflection
($\mathrm{rk}(A - I_n) = 1$) if and only if $n > 0$ and there exists $\zeta \in \mathbb{K}$ with
$\zeta \neq 1$ such that $\chi_A(X) = (X - 1)^{n - 1} (X - \zeta)$. -/
theorem isPseudoReflection_iff_charpoly_of_isOfFinOrder
    {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (A : Matrix.GeneralLinearGroup (Fin n) K) (hfin : IsOfFinOrder A) :
    Matrix.GeneralLinearGroup.IsPseudoReflection A ↔
      0 < n ∧ ∃ ζ : K, ζ ≠ 1 ∧
        (A : Matrix (Fin n) (Fin n) K).charpoly =
          (Polynomial.X - 1) ^ (n - 1) * (Polynomial.X - Polynomial.C ζ) := by
  classical
  let M : Matrix (Fin n) (Fin n) K := (A : Matrix (Fin n) (Fin n) K)
  have hsum : (M - 1).rank + M.charpoly.rootMultiplicity 1 = n :=
    rank_sub_one_add_rootMultiplicity_one_charpoly_eq A hfin
  constructor
  · intro hpr
    have hrk : (M - 1).rank = 1 := (Matrix.GeneralLinearGroup.isPseudoReflection_iff A).mp hpr
    have hn : 0 < n := by omega
    have hmult : M.charpoly.rootMultiplicity 1 = n - 1 := by omega
    have hdvd : (Polynomial.X - 1 : Polynomial K) ^ (n - 1) ∣ M.charpoly := by
      simpa only [map_one] using
        hmult ▸ Polynomial.pow_rootMultiplicity_dvd M.charpoly (1 : K)
    obtain ⟨S, hS⟩ := hdvd
    have hpow_monic : ((Polynomial.X - 1 : Polynomial K) ^ (n - 1)).Monic := by
      simpa only [map_one] using (Polynomial.monic_X_sub_C (1 : K)).pow (n - 1)
    have hSmonic : S.Monic := hpow_monic.of_mul_monic_left (hS ▸ M.charpoly_monic)
    have hSdeg : S.natDegree = 1 := by
      have hdeg := congrArg Polynomial.natDegree hS
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
        hpow_monic.natDegree_mul' hSmonic.ne_zero, Polynomial.natDegree_pow,
        show (Polynomial.X - 1 : Polynomial K).natDegree = 1 by
          simpa only [map_one] using Polynomial.natDegree_X_sub_C (1 : K),
        mul_one] at hdeg
      omega
    let ζ : K := -S.coeff 0
    have hSX : S = Polynomial.X - Polynomial.C ζ := by
      rw [hSmonic.eq_X_add_C hSdeg, sub_eq_add_neg, ← Polynomial.C_neg]
      simp [ζ]
    refine ⟨hn, ζ, ?_, ?_⟩
    · intro hζ1
      have hpow_n : M.charpoly = (Polynomial.X - 1 : Polynomial K) ^ n := by
        rw [hS, hSX, hζ1, map_one, ← pow_succ, Nat.sub_add_cancel hn]
      have hmult_n : M.charpoly.rootMultiplicity 1 = n := by
        rw [hpow_n]
        simpa only [map_one] using Polynomial.rootMultiplicity_X_sub_C_pow (1 : K) n
      omega
    · rwa [← hSX]
  · rintro ⟨hn, ζ, hζ1, hchar⟩
    have hne_mul :
        ((Polynomial.X - 1 : Polynomial K) ^ (n - 1)) * (Polynomial.X - Polynomial.C ζ) ≠ 0 :=
      mul_ne_zero (by simpa only [map_one] using
        ((Polynomial.monic_X_sub_C (1 : K)).pow (n - 1)).ne_zero)
        (Polynomial.monic_X_sub_C ζ).ne_zero
    have hmult : M.charpoly.rootMultiplicity 1 = n - 1 := by
      rw [hchar, Polynomial.rootMultiplicity_mul hne_mul,
        show ((Polynomial.X - 1 : Polynomial K) ^ (n - 1)).rootMultiplicity 1 = n - 1 by
          simpa only [map_one] using Polynomial.rootMultiplicity_X_sub_C_pow (1 : K) (n - 1),
        Polynomial.rootMultiplicity_X_sub_C,
        ite_eq_right_iff.mpr fun h ↦ absurd h hζ1.symm, add_zero]
    rw [Matrix.GeneralLinearGroup.isPseudoReflection_iff]
    change (M - 1).rank = 1
    omega

/-- **Characteristic-polynomial characterization of pseudo-reflections in finite subgroups
(`main.tex:810`)**: over a field $\mathbb{K}$ of characteristic zero, an element $A \in \mathcal{G}$
of a finite subgroup $\mathcal{G} \le \mathrm{GL}_n(\mathbb{K})$ is a pseudo-reflection if and only
if $n > 0$ and $\chi_A(X) = (X - 1)^{n - 1} (X - \zeta)$ for some $\zeta \in \mathbb{K}$ with
$\zeta \neq 1$. -/
theorem isPseudoReflection_iff_charpoly_of_mem_finite
    {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) [Finite G]
    {A : Matrix.GeneralLinearGroup (Fin n) K} (hA : A ∈ G) :
    Matrix.GeneralLinearGroup.IsPseudoReflection A ↔
      0 < n ∧ ∃ ζ : K, ζ ≠ 1 ∧
        (A : Matrix (Fin n) (Fin n) K).charpoly =
          (Polynomial.X - 1) ^ (n - 1) * (Polynomial.X - Polynomial.C ζ) :=
  isPseudoReflection_iff_charpoly_of_isOfFinOrder A
    (G.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨A, hA⟩ : G)))

/-- **Eigenvalue-multiplicity characterization of pseudo-reflections in finite subgroups
(`main.tex:810`)**: over a field $\mathbb{K}$ of characteristic zero, an element $A \in \mathcal{G}$
of a finite subgroup $\mathcal{G} \le \mathrm{GL}_n(\mathbb{K})$ is a pseudo-reflection if and only
if $n > 0$, eigenvalue $1$ has algebraic multiplicity $n - 1$ in $\chi_A(X)$, and there exists an
eigenvalue $\zeta \neq 1$ of $\chi_A(X)$ with algebraic multiplicity $1$. -/
theorem isPseudoReflection_iff_rootMultiplicity_of_mem_finite
    {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) [Finite G]
    {A : Matrix.GeneralLinearGroup (Fin n) K} (hA : A ∈ G) :
    Matrix.GeneralLinearGroup.IsPseudoReflection A ↔
      0 < n ∧
        (A : Matrix (Fin n) (Fin n) K).charpoly.rootMultiplicity 1 = n - 1 ∧
        ∃ ζ : K, ζ ≠ 1 ∧
          (A : Matrix (Fin n) (Fin n) K).charpoly.rootMultiplicity ζ = 1 := by
  classical
  have hfin : IsOfFinOrder A := G.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨A, hA⟩ : G))
  have hsum := rank_sub_one_add_rootMultiplicity_one_charpoly_eq A hfin
  constructor
  · intro hpr
    obtain ⟨hn, ζ, hζ1, hchar⟩ :=
      (isPseudoReflection_iff_charpoly_of_isOfFinOrder A hfin).mp hpr
    have hrk : ((A : Matrix (Fin n) (Fin n) K) - 1).rank = 1 :=
      (Matrix.GeneralLinearGroup.isPseudoReflection_iff A).mp hpr
    have hne_mul :
        ((Polynomial.X - 1 : Polynomial K) ^ (n - 1)) * (Polynomial.X - Polynomial.C ζ) ≠ 0 :=
      mul_ne_zero (by simpa only [map_one] using
        ((Polynomial.monic_X_sub_C (1 : K)).pow (n - 1)).ne_zero)
        (Polynomial.monic_X_sub_C ζ).ne_zero
    have hnot_root : ¬ Polynomial.IsRoot ((Polynomial.X - 1 : Polynomial K) ^ (n - 1)) ζ := by
      rw [Polynomial.IsRoot, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_one]
      exact pow_ne_zero (n - 1) (sub_ne_zero.mpr hζ1)
    refine ⟨hn, by omega, ζ, hζ1, ?_⟩
    rw [hchar, Polynomial.rootMultiplicity_mul hne_mul,
      Polynomial.rootMultiplicity_eq_zero hnot_root, Polynomial.rootMultiplicity_X_sub_C_self,
      zero_add]
  · rintro ⟨hn, hmult1, -⟩
    rw [Matrix.GeneralLinearGroup.isPseudoReflection_iff]
    omega

/-- **Theorem 4.4 (`main.tex:813–815`, Chevalley–Shephard–Todd theorem in characteristic zero)**:
for any finite subgroup $\mathcal{G} \le \mathrm{GL}_n(\mathbb{K})$ over a field $\mathbb{K}$ of
characteristic zero, the invariant subalgebra $\mathbb{K}[x_1, \dots, x_n]^{\mathcal{G}}$ equals
$\mathbb{K}[g_1, \dots, g_n]$ for $n$ algebraically independent homogeneous polynomials
$g_1, \dots, g_n$ if and only if $\mathcal{G}$ is generated by pseudo-reflections. -/
theorem theorem_4_4_chevalley_shephard_todd {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) [Finite G] :
    (∃ g : Fin n → MvPolynomial (Fin n) K,
      AlgebraicIndependent K g ∧
      (∀ i : Fin n, (g i).IsHomogeneous (g i).totalDegree) ∧
      FixedPoints.subalgebra K (MvPolynomial (Fin n) K) G = generatedSubalgebra g) ↔
      Matrix.GeneralLinearGroup.IsPseudoReflectionGroup G := by
  simpa only [generatedSubalgebra_def] using
    Matrix.GeneralLinearGroup.chevalley_shephard_todd G

/-- **Row-substitution form of Theorem 4.4 (`main.tex:803, 813–815`)**: for any finite subgroup
$\mathcal{G} \le \mathrm{GL}_n(\mathbb{K})$ over a field $\mathbb{K}$ of characteristic zero, the
subalgebra of polynomials invariant under linear row substitution
$h(\mathbf{x}) = h(A \cdot \mathbf{x})$ for all $A \in \mathcal{G}$ is generated by $n$
algebraically independent homogeneous polynomials if and only if $\mathcal{G}$ is generated by
pseudo-reflections. -/
theorem theorem_4_4_chevalley_shephard_todd_row {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) [Finite G] :
    (∃ g : Fin n → MvPolynomial (Fin n) K,
      AlgebraicIndependent K g ∧
      (∀ i : Fin n, (g i).IsHomogeneous (g i).totalDegree) ∧
      ∀ h : MvPolynomial (Fin n) K,
        (∀ A ∈ G, MvPolynomial.generalLinearRowAlgHom A h = h) ↔
          h ∈ generatedSubalgebra g) ↔
      Matrix.GeneralLinearGroup.IsPseudoReflectionGroup G := by
  simpa only [generatedSubalgebra_def] using
    Matrix.GeneralLinearGroup.chevalley_shephard_todd_row G

/-- **Chevalley–Shephard–Todd equivalence for the trivial subgroup** in terms of
`generatedSubalgebra`: over any field $\mathbb{K}$, the invariant subalgebra
$\mathbb{K}[x_1, \dots, x_n]^\bot$ equals $\mathbb{K}[g_1, \dots, g_n]$ for $n$ algebraically
independent homogeneous polynomials $g_1, \dots, g_n$ if and only if
$\bot \le \mathrm{GL}_n(\mathbb{K})$ is a pseudo-reflection group. -/
theorem chevalley_shephard_todd_bot_generatedSubalgebra {K : Type*} [Field K] {n : ℕ} :
    (∃ g : Fin n → MvPolynomial (Fin n) K,
      AlgebraicIndependent K g ∧
      (∀ i : Fin n, (g i).IsHomogeneous (g i).totalDegree) ∧
      FixedPoints.subalgebra K (MvPolynomial (Fin n) K)
        (⊥ : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) = generatedSubalgebra g) ↔
      Matrix.GeneralLinearGroup.IsPseudoReflectionGroup
        (⊥ : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) := by
  simpa only [generatedSubalgebra_def] using
    (Matrix.GeneralLinearGroup.chevalley_shephard_todd_bot (n := n) (K := K))

/-- **Chevalley–Shephard–Todd equivalence in dimension $n = 0$** in terms of `generatedSubalgebra`:
for any subgroup $\mathcal{G} \le \mathrm{GL}_0(\mathbb{K})$, the invariant subalgebra equals
`generatedSubalgebra g` for an algebraically independent homogeneous family $g$ if and only if
$\mathcal{G}$ is a pseudo-reflection group. -/
theorem chevalley_shephard_todd_fin_zero_generatedSubalgebra {K : Type*} [Field K]
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin 0) K)) :
    (∃ g : Fin 0 → MvPolynomial (Fin 0) K,
      AlgebraicIndependent K g ∧
      (∀ i : Fin 0, (g i).IsHomogeneous (g i).totalDegree) ∧
      FixedPoints.subalgebra K (MvPolynomial (Fin 0) K) G = generatedSubalgebra g) ↔
      Matrix.GeneralLinearGroup.IsPseudoReflectionGroup G := by
  simpa only [generatedSubalgebra_def] using
    Matrix.GeneralLinearGroup.chevalley_shephard_todd_fin_zero G

/-- **Chevalley–Shephard–Todd equivalence for the non-reflection group
$\mathcal{G} = \{\pm I_2\} \le \mathrm{GL}_2(\mathbb{Q})$** in terms of `generatedSubalgebra`:
both existence of two algebraically independent homogeneous basic invariants and the
pseudo-reflection group condition fail unconditionally. -/
theorem chevalley_shephard_todd_negOneSubgroupRat_generatedSubalgebra :
    (∃ g : Fin 2 → MvPolynomial (Fin 2) ℚ,
      AlgebraicIndependent ℚ g ∧
      (∀ i : Fin 2, (g i).IsHomogeneous (g i).totalDegree) ∧
      FixedPoints.subalgebra ℚ (MvPolynomial (Fin 2) ℚ)
        Matrix.GeneralLinearGroup.negOneSubgroupRat = generatedSubalgebra g) ↔
      Matrix.GeneralLinearGroup.IsPseudoReflectionGroup
        Matrix.GeneralLinearGroup.negOneSubgroupRat := by
  simpa only [generatedSubalgebra_def] using
    Matrix.GeneralLinearGroup.chevalley_shephard_todd_negOneSubgroupRat

/-- Every polynomial in an algebraically independent family over a nontrivial commutative ring has
strictly positive total degree. -/
theorem totalDegree_pos_of_algebraicIndependent {K : Type*} [CommRing K] [Nontrivial K] {n : ℕ}
    {g : Fin n → MvPolynomial (Fin n) K} (hg_ind : AlgebraicIndependent K g) (i : Fin n) :
    0 < (g i).totalDegree := by
  by_contra hnot
  have hdeg0 : (g i).totalDegree = 0 := Nat.eq_zero_of_not_pos hnot
  have hC : g i = MvPolynomial.C ((g i).constantCoeff) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
  let P : MvPolynomial (Fin n) K := MvPolynomial.X i - MvPolynomial.C ((g i).constantCoeff)
  have haeval : MvPolynomial.aeval g P = MvPolynomial.aeval g (0 : MvPolynomial (Fin n) K) := by
    rw [map_zero, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, ← hC, sub_self]
  have hP0 : P = 0 := algebraicIndependent_iff_injective_aeval.mp hg_ind haeval
  have hcoeff := congrArg (fun q : MvPolynomial (Fin n) K ↦ q.coeff (Finsupp.single i 1)) hP0
  have hne : (Finsupp.single i 1 : Fin n →₀ ℕ) ≠ 0 :=
    Finsupp.single_ne_zero.mpr one_ne_zero
  simp [P, MvPolynomial.coeff_X, MvPolynomial.coeff_C, hne.symm] at hcoeff

/-- The weight vector $W' = (\deg(g_1), \dots, \deg(g_n))$ of standard total degrees of a family of
generators $g = (g_1, \dots, g_n)$. -/
noncomputable def totalDegreeWeights {K : Type*} [CommSemiring K] {n : ℕ}
    (g : Fin n → MvPolynomial (Fin n) K) : Fin n → ℕ :=
  fun i ↦ (g i).totalDegree

/-- Definitional unfolding of `totalDegreeWeights`. -/
theorem totalDegreeWeights_def {K : Type*} [CommSemiring K] {n : ℕ}
    (g : Fin n → MvPolynomial (Fin n) K) :
    totalDegreeWeights g = fun i ↦ (g i).totalDegree := by rfl

/-- Applying `totalDegreeWeights g` at index $i$ returns `(g i).totalDegree`. -/
@[simp]
theorem totalDegreeWeights_apply {K : Type*} [CommSemiring K] {n : ℕ}
    (g : Fin n → MvPolynomial (Fin n) K) (i : Fin n) :
    totalDegreeWeights g i = (g i).totalDegree := by rfl

/-- `generatorWeights (fun _ ↦ 1) g` coincides with `totalDegreeWeights g`. -/
@[simp]
theorem generatorWeights_one_eq_totalDegreeWeights {K : Type*} [CommSemiring K] {n : ℕ}
    (g : Fin n → MvPolynomial (Fin n) K) :
    generatorWeights (fun _ ↦ 1) g = totalDegreeWeights g := by
  ext i
  exact MvPolynomial.weightedTotalDegree_one (g i)

/-- For algebraically independent homogeneous polynomials $g_1, \dots, g_n$ and
$W' = (\deg(g_1), \dots, \deg(g_n))$, every polynomial $f \in \mathbb{K}[u_1, \dots, u_n]$
satisfies $\deg_{W'}(f) = \deg(f(g_1, \dots, g_n))$. -/
theorem weightedTotalDegree_eq_totalDegree_aeval {K : Type*} [CommRing K] {n : ℕ}
    {g : Fin n → MvPolynomial (Fin n) K} (hg_ind : AlgebraicIndependent K g)
    (hg_hom : ∀ i : Fin n, (g i).IsHomogeneous (g i).totalDegree)
    (f : MvPolynomial (Fin n) K) :
    f.weightedTotalDegree (totalDegreeWeights g) = (MvPolynomial.aeval g f).totalDegree := by
  have hg_whom : ∀ i : Fin n,
      (g i).IsWeightedHomogeneous (fun _ ↦ 1) ((g i).weightedTotalDegree (fun _ ↦ 1)) := by
    intro i
    change (g i).IsHomogeneous ((g i).weightedTotalDegree 1)
    rw [MvPolynomial.weightedTotalDegree_one]
    exact hg_hom i
  have h1 : (MvPolynomial.aeval g f).weightedTotalDegree (fun _ ↦ 1) =
      (MvPolynomial.aeval g f).totalDegree :=
    MvPolynomial.weightedTotalDegree_one (MvPolynomial.aeval g f)
  rw [← h1, weightedTotalDegree_aeval_eq (fun _ ↦ 1) hg_whom hg_ind f,
    generatorWeights_one_eq_totalDegreeWeights]

/-- For algebraically independent homogeneous polynomials $g_1, \dots, g_n$ over a nontrivial
commutative ring, the representing polynomial $f$ of $h = f(g_1, \dots, g_n)$ satisfies the
degree upper bound $\deg(f) \le \deg(f(g_1, \dots, g_n))$. -/
theorem totalDegree_le_totalDegree_aeval {K : Type*} [CommRing K] [Nontrivial K] {n : ℕ}
    {g : Fin n → MvPolynomial (Fin n) K} (hg_ind : AlgebraicIndependent K g)
    (hg_hom : ∀ i : Fin n, (g i).IsHomogeneous (g i).totalDegree)
    (f : MvPolynomial (Fin n) K) :
    f.totalDegree ≤ (MvPolynomial.aeval g f).totalDegree := by
  rw [← weightedTotalDegree_eq_totalDegree_aeval hg_ind hg_hom f]
  exact totalDegree_le_weightedTotalDegree (totalDegree_pos_of_algebraicIndependent hg_ind) f

/-- Subring representation degree bounds for algebraically independent homogeneous generators
$g_1, \dots, g_n$: for every $h \in \mathbb{K}[g_1, \dots, g_n]$, the unique representing
polynomial $f = \mathrm{representationPoly}\, hg_{\mathrm{ind}}\, h$ satisfies
$\deg_{W'}(f) = \deg(h)$ and $\deg(f) \le \deg(h)$, where
$W' = (\deg(g_1), \dots, \deg(g_n))$. -/
theorem weightedTotalDegree_representationPoly_eq_totalDegree_and_le {K : Type*} [CommRing K]
    [Nontrivial K] {n : ℕ} {g : Fin n → MvPolynomial (Fin n) K}
    (hg_ind : AlgebraicIndependent K g)
    (hg_hom : ∀ i : Fin n, (g i).IsHomogeneous (g i).totalDegree)
    (h : generatedSubalgebra g) :
    (representationPoly hg_ind h).weightedTotalDegree (totalDegreeWeights g) =
        (h : MvPolynomial (Fin n) K).totalDegree ∧
      (representationPoly hg_ind h).totalDegree ≤
        (h : MvPolynomial (Fin n) K).totalDegree := by
  refine ⟨?_, ?_⟩
  · rw [weightedTotalDegree_eq_totalDegree_aeval hg_ind hg_hom, aeval_representationPoly]
  · rw [← aeval_representationPoly hg_ind h]
    exact totalDegree_le_totalDegree_aeval hg_ind hg_hom (representationPoly hg_ind h)

/-! ### 4. Representation Degree and Cost Bound for Pseudo-Reflection Group Invariants -/

/-- **Degree and series-multiplication cost bound for invariants of a pseudo-reflection group**:
let $\mathbb{K}$ be a field of characteristic zero, $\mathcal{G} \le \mathrm{GL}_n(\mathbb{K})$ be
a subgroup, and $g_1, \dots, g_n$ be algebraically independent homogeneous polynomials such that
$\mathbb{K}[x_1, \dots, x_n]^{\mathcal{G}} = \mathbb{K}[g_1, \dots, g_n]$. Then for every invariant
polynomial $h \in \mathbb{K}[x_1, \dots, x_n]^{\mathcal{G}}$ and every series multiplication cost
model `model : SeriesMulCostModel`, there exists a unique polynomial
$f \in \mathbb{K}[u_1, \dots, u_n]$ such that $h = f(g_1, \dots, g_n)$, and it satisfies
$\deg_{W'}(f) = \deg(h)$, $\deg(f) \le \deg(h)$, and
$\mathcal{M}(\deg(f), n) \le \mathcal{M}(\deg(h), n)$. -/
theorem existsUnique_representation_pseudoReflectionGroup_degree_le
    {K : Type*} [Field K] {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))
    {g : Fin n → MvPolynomial (Fin n) K}
    (hg_ind : AlgebraicIndependent K g)
    (hg_hom : ∀ i : Fin n, (g i).IsHomogeneous (g i).totalDegree)
    (hG_eq : FixedPoints.subalgebra K (MvPolynomial (Fin n) K) G = generatedSubalgebra g)
    {h : MvPolynomial (Fin n) K}
    (hh : h ∈ FixedPoints.subalgebra K (MvPolynomial (Fin n) K) G)
    (model : SeriesMulCostModel) :
    ∃! f : MvPolynomial (Fin n) K,
      MvPolynomial.aeval g f = h ∧
        f.weightedTotalDegree (totalDegreeWeights g) = h.totalDegree ∧
        f.totalDegree ≤ h.totalDegree ∧
        model.M f.totalDegree n ≤ model.M h.totalDegree n := by
  have hh_gen : h ∈ generatedSubalgebra g := hG_eq ▸ hh
  let f₀ : MvPolynomial (Fin n) K := representationPoly hg_ind ⟨h, hh_gen⟩
  have hf₀_aeval : MvPolynomial.aeval g f₀ = h :=
    aeval_representationPoly hg_ind ⟨h, hh_gen⟩
  obtain ⟨hf₀_wdeg, hf₀_deg⟩ :=
    weightedTotalDegree_representationPoly_eq_totalDegree_and_le hg_ind hg_hom ⟨h, hh_gen⟩
  refine ⟨f₀, ⟨hf₀_aeval, hf₀_wdeg, hf₀_deg, model.mono_deg n hf₀_deg⟩, ?_⟩
  rintro f ⟨hf, -, -, -⟩
  exact (eq_representationPoly_iff hg_ind ⟨h, hh_gen⟩ f).mpr hf

/-- **General Chevalley–Shephard–Todd + degree bound (Theorem 4.4 + Lemma 4.5)**: for ANY finite
pseudo-reflection group $\mathcal{G} \le \mathrm{GL}_n(\mathbb{K})$ over a field $\mathbb{K}$ of
characteristic zero, there exist $n$ algebraically independent homogeneous basic invariants
$g_1, \dots, g_n$ generating $\mathbb{K}[x_1, \dots, x_n]^{\mathcal{G}}$ such that every invariant
polynomial $h \in \mathbb{K}[x_1, \dots, x_n]^{\mathcal{G}}$ has a unique representing polynomial
$f \in \mathbb{K}[u_1, \dots, u_n]$ with $h = f(g_1, \dots, g_n)$, $\deg_{W'}(f) = \deg(h)$,
$\deg(f) \le \deg(h)$, and $\mathcal{M}(\deg(f), n) \le \mathcal{M}(\deg(h), n)$. -/
theorem exists_basicInvariants_and_representation_degree_le
    {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) [Finite G]
    (hG : Matrix.GeneralLinearGroup.IsPseudoReflectionGroup G)
    (model : SeriesMulCostModel) :
    ∃ g : Fin n → MvPolynomial (Fin n) K,
      AlgebraicIndependent K g ∧
      (∀ i : Fin n, (g i).IsHomogeneous (g i).totalDegree) ∧
      FixedPoints.subalgebra K (MvPolynomial (Fin n) K) G = generatedSubalgebra g ∧
      ∀ h ∈ FixedPoints.subalgebra K (MvPolynomial (Fin n) K) G,
        ∃! f : MvPolynomial (Fin n) K,
          MvPolynomial.aeval g f = h ∧
            f.weightedTotalDegree (totalDegreeWeights g) = h.totalDegree ∧
            f.totalDegree ≤ h.totalDegree ∧
            model.M f.totalDegree n ≤ model.M h.totalDegree n := by
  obtain ⟨g, hg_ind, hg_hom, hG_eq⟩ := (theorem_4_4_chevalley_shephard_todd G).mpr hG
  refine ⟨g, hg_ind, hg_hom, hG_eq, fun h hh ↦ ?_⟩
  exact existsUnique_representation_pseudoReflectionGroup_degree_le
    G hg_ind hg_hom hG_eq hh model

/-- Combining the trivial-subgroup Chevalley–Shephard–Todd equivalence with the homogeneous
representation degree bound: for $\bot \le \mathrm{GL}_n(\mathbb{K})$ over any field $\mathbb{K}$,
there exist $n$ algebraically independent homogeneous basic invariants $g_1, \dots, g_n$ generating
$\mathbb{K}[x_1, \dots, x_n]^\bot$ such that every $h \in \mathbb{K}[x_1, \dots, x_n]^\bot$ has a
unique representing polynomial $f \in \mathbb{K}[u_1, \dots, u_n]$ with $h = f(g_1, \dots, g_n)$,
$\deg_{W'}(f) = \deg(h)$, $\deg(f) \le \deg(h)$, and
$\mathcal{M}(\deg(f), n) \le \mathcal{M}(\deg(h), n)$. -/
theorem exists_basicInvariants_and_representation_degree_le_bot
    {K : Type*} [Field K] {n : ℕ}
    (model : SeriesMulCostModel) :
    ∃ g : Fin n → MvPolynomial (Fin n) K,
      AlgebraicIndependent K g ∧
      (∀ i : Fin n, (g i).IsHomogeneous (g i).totalDegree) ∧
      FixedPoints.subalgebra K (MvPolynomial (Fin n) K)
        (⊥ : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) = generatedSubalgebra g ∧
      ∀ h ∈ FixedPoints.subalgebra K (MvPolynomial (Fin n) K)
        (⊥ : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)),
        ∃! f : MvPolynomial (Fin n) K,
          MvPolynomial.aeval g f = h ∧
            f.weightedTotalDegree (totalDegreeWeights g) = h.totalDegree ∧
            f.totalDegree ≤ h.totalDegree ∧
            model.M f.totalDegree n ≤ model.M h.totalDegree n := by
  obtain ⟨g, hg_ind, hg_hom, hG_eq⟩ :=
    (chevalley_shephard_todd_bot_generatedSubalgebra (K := K) (n := n)).mpr
      Matrix.GeneralLinearGroup.isPseudoReflectionGroup_bot
  refine ⟨g, hg_ind, hg_hom, hG_eq, fun h hh ↦ ?_⟩
  exact existsUnique_representation_pseudoReflectionGroup_degree_le
    ⊥ hg_ind hg_hom hG_eq hh model

/-- **Algorithmic specialization for pseudo-reflection group invariants (Theorem 4.8)**:
let $\mathbb{K}$ be a field of characteristic zero, $\mathcal{G} \le \mathrm{GL}_n(\mathbb{K})$ be
a subgroup, and $g_1, \dots, g_n$ be algebraically independent homogeneous
polynomials such that $\mathbb{K}[x_1, \dots, x_n]^{\mathcal{G}} = \mathbb{K}[g_1, \dots, g_n]$.
Then `fullRankLocus g` is nonempty, and for any invariant
$h \in \mathbb{K}[x_1, \dots, x_n]^{\mathcal{G}}$ of degree $d = \deg(h)$, any straight-line
programs $\gamma_1$ of length $L_1$ computing $g$ and $\gamma_2$ of length $L_2$ computing $h$,
any series multiplication cost model `model : SeriesMulCostModel`, and any generic point
$\alpha \in \mathrm{fullRankLocus}\, g$:
1. Evaluating $\gamma_1$ at $\alpha$ computes the shifts $g_i(\alpha)$ and evaluating $\gamma_2$
   at the lifted series $\mathbf{v}^{(\lceil \log_2(d + 1) \rceil)}$ computes the shifted
   polynomial $\ell = \mathrm{representationShiftedPoly}\, g\, h\, \alpha\, d$;
2. Algorithm 2 at precision $d = \deg(h)$ returns the unique representing polynomial
   $f = \mathrm{representationAlg}\, g\, h\, \alpha\, (\deg(h))$ satisfying
   $f(g_1, \dots, g_n) = h$, $\deg_{W'}(f) = d$, and $\deg(f) \le d$; and
3. The total operation count is bounded by $\tilde{O}((n L_1 + n^4 + L_2) \mathcal{M}(d, n))$. -/
theorem representationAlg_pseudoReflectionGroup_eq_and_cost
    {K : Type*} [Field K] [CharZero K] {n L₁ L₂ : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K))
    {g : Fin n → MvPolynomial (Fin n) K}
    (hg_ind : AlgebraicIndependent K g)
    (hg_hom : ∀ i : Fin n, (g i).IsHomogeneous (g i).totalDegree)
    (hG_eq : FixedPoints.subalgebra K (MvPolynomial (Fin n) K) G = generatedSubalgebra g)
    {h : MvPolynomial (Fin n) K}
    (hh : h ∈ FixedPoints.subalgebra K (MvPolynomial (Fin n) K) G)
    {γ₁ : StraightLineProgram K n L₁} (hγ₁ : γ₁.ComputesFamily g)
    {γ₂ : StraightLineProgram K n L₂} (hγ₂ : γ₂.ComputesPoly h)
    (model : SeriesMulCostModel) :
    (fullRankLocus g).Nonempty ∧
      (∀ α ∈ fullRankLocus g,
        (∀ i : Fin n, ∃ idx₁ : Fin (n + L₁), γ₁.evalNodes α idx₁ = MvPolynomial.eval α (g i)) ∧
        (∃ idx₂ : Fin (n + L₂),
          MvPowerSeries.truncTotal (h.totalDegree + 1)
            (γ₂.evalNodes
              (newtonLiftSeq (shiftedPolySystem g α) α (Nat.clog 2 (h.totalDegree + 1))) idx₂) =
            representationShiftedPoly g h α h.totalDegree) ∧
        let f := representationAlg g h α h.totalDegree
        MvPolynomial.aeval g f = h ∧
          f.weightedTotalDegree (totalDegreeWeights g) = h.totalDegree ∧
          f.totalDegree ≤ h.totalDegree ∧
          (∀ f' : MvPolynomial (Fin n) K, MvPolynomial.aeval g f' = h → f' = f)) ∧
      (0 < n →
        representationTotalCost n L₁ L₂ model.M h.totalDegree ≤
          (Nat.clog 2 (h.totalDegree + 1) + 4) *
            ((n * L₁ + n ^ 4 + L₂ + n + 1) *
              max 1 (model.M (max 1 h.totalDegree) n))) := by
  have hh_gen : h ∈ generatedSubalgebra g := hG_eq ▸ hh
  let f₀ : MvPolynomial (Fin n) K := representationPoly hg_ind ⟨h, hh_gen⟩
  obtain ⟨hf₀_wdeg, hf₀_deg⟩ :=
    weightedTotalDegree_representationPoly_eq_totalDegree_and_le hg_ind hg_hom ⟨h, hh_gen⟩
  refine ⟨nonempty_fullRankLocus_of_algebraicIndependent hg_ind, fun α hα ↦ ?_, fun hn ↦ ?_⟩
  · refine ⟨fun i ↦ ?_, ?_, ?_⟩
    · obtain ⟨idx₁, hidx₁⟩ :=
        (γ₁.computesPoly_iff (g i)).mp ((γ₁.computesFamily_iff g).mp hγ₁ i)
      exact ⟨idx₁, by rw [γ₁.evalNodes_eq_eval_polyNodes, hidx₁]⟩
    · obtain ⟨idx₂, hidx₂⟩ := (γ₂.computesPoly_iff h).mp hγ₂
      refine ⟨idx₂, ?_⟩
      rw [γ₂.evalNodes_eq_aeval_polyNodes, hidx₂, representationShiftedPoly_def]
    · dsimp only
      have halg : representationAlg g h α h.totalDegree = f₀ :=
        representationAlg_eq_representationPoly hg_ind hα ⟨h, hh_gen⟩ hf₀_deg
      rw [halg]
      refine ⟨aeval_representationPoly hg_ind ⟨h, hh_gen⟩, hf₀_wdeg, hf₀_deg, fun f' hf' ↦ ?_⟩
      exact (eq_representationPoly_iff hg_ind ⟨h, hh_gen⟩ f').mpr hf'
  · exact representationTotalCost_le_of_monotone n L₁ L₂ model.M h.totalDegree hn
      (fun hd ↦ model.mono_deg n hd)

/-- **Theorem 4.8 (`main.tex:862–873`) — full `IsSoftONat`, concrete circuit,
and Chevalley–Shephard–Todd form**: let $\mathbb{K}$ be a field of characteristic zero, $n > 0$,
$\mathcal{G} \le \mathrm{GL}_n(\mathbb{K})$ be a finite subgroup, and $g_1, \dots, g_n$ be
algebraically independent homogeneous polynomials generating
$\mathbb{K}[x_1, \dots, x_n]^{\mathcal{G}}$ (which by Theorem 4.4 holds if and only if
$\mathcal{G}$ is a pseudo-reflection group). Then $\mathcal{G}$ is a pseudo-reflection group,
`fullRankLocus g` is nonempty with Monte Carlo success probability $> 1/2$, Algorithm 2 at
precision $d = \deg(h)$ together with a concrete division-free Newton–Hensel step SLP of length
$L_{\mathrm{step}} \le 22 (n L_1 + n^4)$ recovers the unique $f$ with $f(g_1, \dots, g_n) = h$,
$\deg_{W'}(f) = \deg(h)$, and $\deg(f) \le \deg(h)$, and both `representationTotalCost` and
`representationCircuitTotalCost` (`c = 22`) lie in
$\tilde{O}((n' L_1' + n'^4 + L_2') \mathcal{M}(\max(1, d'), n'))$ uniformly over all
$(n', L_1', L_2', d')$ with $n' > 0$. -/
theorem theorem_4_8_pseudoReflectionGroup
    {K : Type*} [Field K] [CharZero K] [DecidableEq K] {n L₁ L₂ : ℕ} (hn : 0 < n)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) [Finite G]
    {g : Fin n → MvPolynomial (Fin n) K}
    (hg_ind : AlgebraicIndependent K g)
    (hg_hom : ∀ i : Fin n, (g i).IsHomogeneous (g i).totalDegree)
    (hG_eq : FixedPoints.subalgebra K (MvPolynomial (Fin n) K) G = generatedSubalgebra g)
    {h : MvPolynomial (Fin n) K}
    (hh : h ∈ FixedPoints.subalgebra K (MvPolynomial (Fin n) K) G)
    {γ₁ : StraightLineProgram K n L₁} (hγ₁ : γ₁.ComputesFamily g)
    {γ₂ : StraightLineProgram K n L₂} (hγ₂ : γ₂.ComputesPoly h)
    (model : SeriesMulCostModel)
    (hlin : ∀ d n' : ℕ, 0 < n' → d ≤ model.M d n') :
    Matrix.GeneralLinearGroup.IsPseudoReflectionGroup G ∧
      (fullRankLocus g).Nonempty ∧
      (∀ S : Finset K, 2 * (MvPolynomial.jacobianMatrix g).det.totalDegree < S.card →
        S.card ^ n <
          2 * (Finset.univ.filter
            (fun α : Fin n → S ↦ (fun i ↦ (α i : K)) ∈ fullRankLocus g)).card) ∧
      (∀ (α : Fin n → K) (hα : α ∈ fullRankLocus g),
        (∀ i : Fin n, ∃ idx₁ : Fin (n + L₁), γ₁.evalNodes α idx₁ = MvPolynomial.eval α (g i)) ∧
        (∃ idx₂ : Fin (n + L₂),
          MvPowerSeries.truncTotal (h.totalDegree + 1)
            (γ₂.evalNodes
              (newtonLiftSeq (shiftedPolySystem g α) α (Nat.clog 2 (h.totalDegree + 1))) idx₂) =
            representationShiftedPoly g h α h.totalDegree) ∧
        (let f := representationAlg g h α h.totalDegree
        MvPolynomial.aeval g f = h ∧
          f.weightedTotalDegree (totalDegreeWeights g) = h.totalDegree ∧
          f.totalDegree ≤ h.totalDegree ∧
          (∀ f' : MvPolynomial (Fin n) K, MvPolynomial.aeval g f' = h → f' = f)) ∧
        (∃ (L_step : ℕ) (_ : L_step ≤ 22 * (n * L₁ + n ^ 4))
          (γ_step : StraightLineProgram K (n + n) L_step) (detIdx : Fin (n + n + L_step))
          (adjMulIdx : Fin n → Fin (n + n + L_step)),
          (∀ w : Fin n → MvPowerSeries (Fin n) K,
            γ_step.evalNodes (seriesInputVec w) detIdx =
              (jacobianXSeries (shiftedPolySystem g α) w).det ∧
            (∀ i : Fin n, γ_step.evalNodes (seriesInputVec w) (adjMulIdx i) =
              (Matrix.mulVec (jacobianXSeries (shiftedPolySystem g α) w).adjugate
                (evalSeriesVec (shiftedPolySystem g α) w)) i) ∧
            (∀ (hUnit : IsUnit (jacobianXSeries (shiftedPolySystem g α) w).det) (i : Fin n),
              newtonHenselStep (shiftedPolySystem g α) w i = w i -
                ((hUnit.unit⁻¹ : (MvPowerSeries (Fin n) K)ˣ) : MvPowerSeries (Fin n) K) *
                  γ_step.evalNodes (seriesInputVec w) (adjMulIdx i))) ∧
          (∀ k : ℕ, IsUnit (jacobianXSeries (shiftedPolySystem g α)
            (newtonLiftSeq (shiftedPolySystem g α) α k)).det) ∧
          (∀ (k : ℕ) (i : Fin n),
            let hUnit : IsUnit (jacobianXSeries (shiftedPolySystem g α)
                (newtonLiftSeq (shiftedPolySystem g α) α k)).det :=
              isUnit_det_jacobianXSeries_newtonLiftSeq (evalAtZeroU_shiftedPolySystem_self g α)
                (by rw [jacobianXAtZero_shiftedPolySystem]
                    exact isUnit_det_jacobiMatrixAt_of_mem_fullRankLocus hα) k
            newtonLiftSeq (shiftedPolySystem g α) α (k + 1) i =
              newtonLiftSeq (shiftedPolySystem g α) α k i -
                ((hUnit.unit⁻¹ : (MvPowerSeries (Fin n) K)ˣ) : MvPowerSeries (Fin n) K) *
                  γ_step.evalNodes (seriesInputVec (newtonLiftSeq (shiftedPolySystem g α) α k))
                    (adjMulIdx i)) ∧
          representationCircuitTotalCost n L_step L₁ L₂ model.M h.totalDegree ≤
            22 * representationTotalCost n L₁ L₂ model.M h.totalDegree)) ∧
      IsSoftONat
        (fun p : ℕ+ × ℕ × ℕ × ℕ ↦ representationTotalCost p.1.val p.2.1 p.2.2.1 model.M p.2.2.2)
        (fun p : ℕ+ × ℕ × ℕ × ℕ ↦
          (p.1.val * p.2.1 + p.1.val ^ 4 + p.2.2.1) * model.M (max 1 p.2.2.2) p.1.val) ∧
      IsSoftONat
        (fun p : { q : ℕ+ × ℕ × ℕ × ℕ × ℕ // q.2.2.2.1 ≤ 22 * (q.1.val * q.2.1 + q.1.val ^ 4) } ↦
          representationCircuitTotalCost p.1.1.val p.1.2.2.2.1 p.1.2.1 p.1.2.2.1 model.M
            p.1.2.2.2.2)
        (fun p : { q : ℕ+ × ℕ × ℕ × ℕ × ℕ // q.2.2.2.1 ≤ 22 * (q.1.val * q.2.1 + q.1.val ^ 4) } ↦
          (p.1.1.val * p.1.2.1 + p.1.1.val ^ 4 + p.1.2.2.1) *
            model.M (max 1 p.1.2.2.2.2) p.1.1.val) := by
  have hG : Matrix.GeneralLinearGroup.IsPseudoReflectionGroup G :=
    (theorem_4_4_chevalley_shephard_todd G).mp ⟨g, hg_ind, hg_hom, hG_eq⟩
  have hh_gen : h ∈ generatedSubalgebra g := hG_eq ▸ hh
  obtain ⟨hf₀_wdeg, hf₀_deg⟩ :=
    weightedTotalDegree_representationPoly_eq_totalDegree_and_le hg_ind hg_hom ⟨h, hh_gen⟩
  obtain ⟨hne, hsz, halg_all, hsoft, hsoft_circ⟩ :=
    theorem_1_1_and_3_4 hn hg_ind hh_gen hf₀_deg hγ₁ hγ₂ model hlin
  refine ⟨hG, hne, hsz, fun α hα ↦ ?_, hsoft, hsoft_circ⟩
  obtain ⟨h1, h2, halg_eq, haeval, huniq, hcirc⟩ := halg_all α hα
  exact ⟨h1, h2, ⟨haeval, by rw [halg_eq]; exact hf₀_wdeg,
    by rw [halg_eq]; exact hf₀_deg, huniq⟩, hcirc⟩

/-- **Row-substitution Theorem 4.8 (`main.tex:803, 862–873`)**: full
algorithmic, concrete $O(n L_1 + n^4)$ Newton–Hensel circuit, Monte Carlo, and uniform
`IsSoftONat` specialization of Algorithm 2 for polynomials invariant under linear row substitution
$h(\mathbf{x}) = h(A \cdot \mathbf{x})$ for all $A \in \mathcal{G}$. -/
theorem theorem_4_8_pseudoReflectionGroup_row
    {K : Type*} [Field K] [CharZero K] [DecidableEq K] {n L₁ L₂ : ℕ} (hn : 0 < n)
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) [Finite G]
    {g : Fin n → MvPolynomial (Fin n) K}
    (hg_ind : AlgebraicIndependent K g)
    (hg_hom : ∀ i : Fin n, (g i).IsHomogeneous (g i).totalDegree)
    (hG_row : ∀ q : MvPolynomial (Fin n) K,
      (∀ A ∈ G, MvPolynomial.generalLinearRowAlgHom A q = q) ↔ q ∈ generatedSubalgebra g)
    {h : MvPolynomial (Fin n) K}
    (hh : ∀ A ∈ G, MvPolynomial.generalLinearRowAlgHom A h = h)
    {γ₁ : StraightLineProgram K n L₁} (hγ₁ : γ₁.ComputesFamily g)
    {γ₂ : StraightLineProgram K n L₂} (hγ₂ : γ₂.ComputesPoly h)
    (model : SeriesMulCostModel)
    (hlin : ∀ d n' : ℕ, 0 < n' → d ≤ model.M d n') :
    Matrix.GeneralLinearGroup.IsPseudoReflectionGroup G ∧
      (fullRankLocus g).Nonempty ∧
      (∀ S : Finset K, 2 * (MvPolynomial.jacobianMatrix g).det.totalDegree < S.card →
        S.card ^ n <
          2 * (Finset.univ.filter
            (fun α : Fin n → S ↦ (fun i ↦ (α i : K)) ∈ fullRankLocus g)).card) ∧
      (∀ (α : Fin n → K) (hα : α ∈ fullRankLocus g),
        (∀ i : Fin n, ∃ idx₁ : Fin (n + L₁), γ₁.evalNodes α idx₁ = MvPolynomial.eval α (g i)) ∧
        (∃ idx₂ : Fin (n + L₂),
          MvPowerSeries.truncTotal (h.totalDegree + 1)
            (γ₂.evalNodes
              (newtonLiftSeq (shiftedPolySystem g α) α (Nat.clog 2 (h.totalDegree + 1))) idx₂) =
            representationShiftedPoly g h α h.totalDegree) ∧
        (let f := representationAlg g h α h.totalDegree
        MvPolynomial.aeval g f = h ∧
          f.weightedTotalDegree (totalDegreeWeights g) = h.totalDegree ∧
          f.totalDegree ≤ h.totalDegree ∧
          (∀ f' : MvPolynomial (Fin n) K, MvPolynomial.aeval g f' = h → f' = f)) ∧
        (∃ (L_step : ℕ) (_ : L_step ≤ 22 * (n * L₁ + n ^ 4))
          (γ_step : StraightLineProgram K (n + n) L_step) (detIdx : Fin (n + n + L_step))
          (adjMulIdx : Fin n → Fin (n + n + L_step)),
          (∀ w : Fin n → MvPowerSeries (Fin n) K,
            γ_step.evalNodes (seriesInputVec w) detIdx =
              (jacobianXSeries (shiftedPolySystem g α) w).det ∧
            (∀ i : Fin n, γ_step.evalNodes (seriesInputVec w) (adjMulIdx i) =
              (Matrix.mulVec (jacobianXSeries (shiftedPolySystem g α) w).adjugate
                (evalSeriesVec (shiftedPolySystem g α) w)) i) ∧
            (∀ (hUnit : IsUnit (jacobianXSeries (shiftedPolySystem g α) w).det) (i : Fin n),
              newtonHenselStep (shiftedPolySystem g α) w i = w i -
                ((hUnit.unit⁻¹ : (MvPowerSeries (Fin n) K)ˣ) : MvPowerSeries (Fin n) K) *
                  γ_step.evalNodes (seriesInputVec w) (adjMulIdx i))) ∧
          (∀ k : ℕ, IsUnit (jacobianXSeries (shiftedPolySystem g α)
            (newtonLiftSeq (shiftedPolySystem g α) α k)).det) ∧
          (∀ (k : ℕ) (i : Fin n),
            let hUnit : IsUnit (jacobianXSeries (shiftedPolySystem g α)
                (newtonLiftSeq (shiftedPolySystem g α) α k)).det :=
              isUnit_det_jacobianXSeries_newtonLiftSeq (evalAtZeroU_shiftedPolySystem_self g α)
                (by rw [jacobianXAtZero_shiftedPolySystem]
                    exact isUnit_det_jacobiMatrixAt_of_mem_fullRankLocus hα) k
            newtonLiftSeq (shiftedPolySystem g α) α (k + 1) i =
              newtonLiftSeq (shiftedPolySystem g α) α k i -
                ((hUnit.unit⁻¹ : (MvPowerSeries (Fin n) K)ˣ) : MvPowerSeries (Fin n) K) *
                  γ_step.evalNodes (seriesInputVec (newtonLiftSeq (shiftedPolySystem g α) α k))
                    (adjMulIdx i)) ∧
          representationCircuitTotalCost n L_step L₁ L₂ model.M h.totalDegree ≤
            22 * representationTotalCost n L₁ L₂ model.M h.totalDegree)) ∧
      IsSoftONat
        (fun p : ℕ+ × ℕ × ℕ × ℕ ↦ representationTotalCost p.1.val p.2.1 p.2.2.1 model.M p.2.2.2)
        (fun p : ℕ+ × ℕ × ℕ × ℕ ↦
          (p.1.val * p.2.1 + p.1.val ^ 4 + p.2.2.1) * model.M (max 1 p.2.2.2) p.1.val) ∧
      IsSoftONat
        (fun p : { q : ℕ+ × ℕ × ℕ × ℕ × ℕ // q.2.2.2.1 ≤ 22 * (q.1.val * q.2.1 + q.1.val ^ 4) } ↦
          representationCircuitTotalCost p.1.1.val p.1.2.2.2.1 p.1.2.1 p.1.2.2.1 model.M
            p.1.2.2.2.2)
        (fun p : { q : ℕ+ × ℕ × ℕ × ℕ × ℕ // q.2.2.2.1 ≤ 22 * (q.1.val * q.2.1 + q.1.val ^ 4) } ↦
          (p.1.1.val * p.1.2.1 + p.1.1.val ^ 4 + p.1.2.2.1) *
            model.M (max 1 p.1.2.2.2.2) p.1.1.val) := by
  have hG : Matrix.GeneralLinearGroup.IsPseudoReflectionGroup G :=
    (theorem_4_4_chevalley_shephard_todd_row G).mp ⟨g, hg_ind, hg_hom, hG_row⟩
  have hh_gen : h ∈ generatedSubalgebra g := (hG_row h).mp hh
  obtain ⟨hf₀_wdeg, hf₀_deg⟩ :=
    weightedTotalDegree_representationPoly_eq_totalDegree_and_le hg_ind hg_hom ⟨h, hh_gen⟩
  obtain ⟨hne, hsz, halg_all, hsoft, hsoft_circ⟩ :=
    theorem_1_1_and_3_4 hn hg_ind hh_gen hf₀_deg hγ₁ hγ₂ model hlin
  refine ⟨hG, hne, hsz, fun α hα ↦ ?_, hsoft, hsoft_circ⟩
  obtain ⟨h1, h2, halg_eq, haeval, huniq, hcirc⟩ := halg_all α hα
  exact ⟨h1, h2, ⟨haeval, by rw [halg_eq]; exact hf₀_wdeg,
    by rw [halg_eq]; exact hf₀_deg, huniq⟩, hcirc⟩

/-- **Existential Theorem 4.8 from `IsPseudoReflectionGroup G`**: for any finite pseudo-reflection
subgroup $\mathcal{G} \le \mathrm{GL}_n(\mathbb{K})$ over a field $\mathbb{K}$ of characteristic
zero, Theorem 4.4 guarantees algebraically independent homogeneous basic invariants
$g_1, \dots, g_n$ generating $\mathbb{K}[x_1, \dots, x_n]^{\mathcal{G}}$ such that
`fullRankLocus g` is nonempty, and for every invariant $h \in
\mathbb{K}[x_1, \dots, x_n]^{\mathcal{G}}$ and generic $\alpha \in \mathrm{fullRankLocus}\, g$,
Algorithm 2 at precision $d = \deg(h)$ recovers the unique $f$ with $f(g) = h$,
$\deg_{W'}(f) = \deg(h)$, and $\deg(f) \le \deg(h)$, with uniform
$\tilde{O}((n' L_1' + n'^4 + L_2') \mathcal{M}(\max(1, d'), n'))$ complexity over all
$(n', L_1', L_2', d')$ with $n' > 0$. -/
theorem theorem_4_8_of_isPseudoReflectionGroup
    {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) [Finite G]
    (hG : Matrix.GeneralLinearGroup.IsPseudoReflectionGroup G)
    (model : SeriesMulCostModel)
    (hlin : ∀ d n' : ℕ, 0 < n' → d ≤ model.M d n') :
    ∃ g : Fin n → MvPolynomial (Fin n) K,
      AlgebraicIndependent K g ∧
      (∀ i : Fin n, (g i).IsHomogeneous (g i).totalDegree) ∧
      FixedPoints.subalgebra K (MvPolynomial (Fin n) K) G = generatedSubalgebra g ∧
      (fullRankLocus g).Nonempty ∧
      (∀ h ∈ FixedPoints.subalgebra K (MvPolynomial (Fin n) K) G,
        ∀ α ∈ fullRankLocus g,
          let f := representationAlg g h α h.totalDegree
          MvPolynomial.aeval g f = h ∧
            f.weightedTotalDegree (totalDegreeWeights g) = h.totalDegree ∧
            f.totalDegree ≤ h.totalDegree ∧
            (∀ f' : MvPolynomial (Fin n) K, MvPolynomial.aeval g f' = h → f' = f)) ∧
      IsSoftONat
        (fun p : ℕ+ × ℕ × ℕ × ℕ ↦ representationTotalCost p.1.val p.2.1 p.2.2.1 model.M p.2.2.2)
        (fun p : ℕ+ × ℕ × ℕ × ℕ ↦
          (p.1.val * p.2.1 + p.1.val ^ 4 + p.2.2.1) * model.M (max 1 p.2.2.2) p.1.val) := by
  obtain ⟨g, hg_ind, hg_hom, hG_eq⟩ := (theorem_4_4_chevalley_shephard_todd G).mpr hG
  refine ⟨g, hg_ind, hg_hom, hG_eq, nonempty_fullRankLocus_of_algebraicIndependent hg_ind,
    fun h hh α hα ↦ ?_,
    isSoftONat_representationTotalCost model.M (fun n' {_ _} hd ↦ model.mono_deg n' hd) hlin⟩
  have hh_gen : h ∈ generatedSubalgebra g := hG_eq ▸ hh
  let f₀ : MvPolynomial (Fin n) K := representationPoly hg_ind ⟨h, hh_gen⟩
  obtain ⟨hf₀_wdeg, hf₀_deg⟩ :=
    weightedTotalDegree_representationPoly_eq_totalDegree_and_le hg_ind hg_hom ⟨h, hh_gen⟩
  dsimp only
  have halg : representationAlg g h α h.totalDegree = f₀ :=
    representationAlg_eq_representationPoly hg_ind hα ⟨h, hh_gen⟩ hf₀_deg
  rw [halg]
  exact ⟨aeval_representationPoly hg_ind ⟨h, hh_gen⟩, hf₀_wdeg, hf₀_deg,
    fun f' hf' ↦ (eq_representationPoly_iff hg_ind ⟨h, hh_gen⟩ f').mpr hf'⟩

/-- **Row-substitution form of Theorem 4.8 (`main.tex:803, 862–873`)**: for any finite
pseudo-reflection subgroup $\mathcal{G} \le \mathrm{GL}_n(\mathbb{K})$ over a field $\mathbb{K}$ of
characteristic zero, there exist $n$ algebraically independent homogeneous basic invariants
$g_1, \dots, g_n$ generating the ring of polynomials invariant under row substitution
$h(A \cdot \mathbf{x}) = h(\mathbf{x})$ for all $A \in \mathcal{G}$, such that `fullRankLocus g`
is nonempty, Algorithm 2 at precision $d = \deg(h)$ recovers the unique representing polynomial
$f$ with $f(g) = h$, $\deg_{W'}(f) = \deg(h)$, and $\deg(f) \le \deg(h)$ for every row-invariant
$h$ and $\alpha \in \mathrm{fullRankLocus}\, g$, and the total operation count lies in
$\tilde{O}((n' L_1' + n'^4 + L_2') \mathcal{M}(\max(1, d'), n'))$ uniformly over all
$(n', L_1', L_2', d')$ with $n' > 0$. -/
theorem theorem_4_8_of_isPseudoReflectionGroup_row
    {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)) [Finite G]
    (hG : Matrix.GeneralLinearGroup.IsPseudoReflectionGroup G)
    (model : SeriesMulCostModel)
    (hlin : ∀ d n' : ℕ, 0 < n' → d ≤ model.M d n') :
    ∃ g : Fin n → MvPolynomial (Fin n) K,
      AlgebraicIndependent K g ∧
      (∀ i : Fin n, (g i).IsHomogeneous (g i).totalDegree) ∧
      (∀ h : MvPolynomial (Fin n) K,
        (∀ A ∈ G, MvPolynomial.generalLinearRowAlgHom A h = h) ↔
          h ∈ generatedSubalgebra g) ∧
      (fullRankLocus g).Nonempty ∧
      (∀ h : MvPolynomial (Fin n) K,
        (∀ A ∈ G, MvPolynomial.generalLinearRowAlgHom A h = h) →
        ∀ α ∈ fullRankLocus g,
          let f := representationAlg g h α h.totalDegree
          MvPolynomial.aeval g f = h ∧
            f.weightedTotalDegree (totalDegreeWeights g) = h.totalDegree ∧
            f.totalDegree ≤ h.totalDegree ∧
            (∀ f' : MvPolynomial (Fin n) K, MvPolynomial.aeval g f' = h → f' = f)) ∧
      IsSoftONat
        (fun p : ℕ+ × ℕ × ℕ × ℕ ↦ representationTotalCost p.1.val p.2.1 p.2.2.1 model.M p.2.2.2)
        (fun p : ℕ+ × ℕ × ℕ × ℕ ↦
          (p.1.val * p.2.1 + p.1.val ^ 4 + p.2.2.1) * model.M (max 1 p.2.2.2) p.1.val) := by
  obtain ⟨g, hg_ind, hg_hom, hG_row⟩ := (theorem_4_4_chevalley_shephard_todd_row G).mpr hG
  refine ⟨g, hg_ind, hg_hom, hG_row, nonempty_fullRankLocus_of_algebraicIndependent hg_ind,
    fun h hh α hα ↦ ?_,
    isSoftONat_representationTotalCost model.M (fun n' {_ _} hd ↦ model.mono_deg n' hd) hlin⟩
  have hh_gen : h ∈ generatedSubalgebra g := (hG_row h).mp hh
  let f₀ : MvPolynomial (Fin n) K := representationPoly hg_ind ⟨h, hh_gen⟩
  obtain ⟨hf₀_wdeg, hf₀_deg⟩ :=
    weightedTotalDegree_representationPoly_eq_totalDegree_and_le hg_ind hg_hom ⟨h, hh_gen⟩
  dsimp only
  have halg : representationAlg g h α h.totalDegree = f₀ :=
    representationAlg_eq_representationPoly hg_ind hα ⟨h, hh_gen⟩ hf₀_deg
  rw [halg]
  exact ⟨aeval_representationPoly hg_ind ⟨h, hh_gen⟩, hf₀_wdeg, hf₀_deg,
    fun f' hf' ↦ (eq_representationPoly_iff hg_ind ⟨h, hh_gen⟩ f').mpr hf'⟩

end Papers.arxiv_2504_21708
