module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Bertsimas, Dick den Hertog,
   Thodoris Koukouvinos, "A novel exact approach to polynomial optimization", arXiv:2507.02120,
   https://arxiv.org/abs/2507.02120v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02120.Defs
public import Mathlib.Algebra.MvPolynomial.Basic

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Sum-of-Linear-Times-Convex (SLC) Decompositions for Degree-3 Polynomials

This module formalizes Section 2 of Dimitris Bertsimas, Dick den Hertog, and Thodoris Koukouvinos,
*"A novel exact approach to polynomial optimization"* (`arXiv:2507.02120`):

1. **Generic degree-3 polynomial representation**: `poly3Eval` evaluating tensor-quadratic-linear
   coefficients $(c^3, c^2, c^1, c^0)$ on $\mathbb{R}^n$, together with an exact coefficient
   extraction bridge `poly3Eval_mvPoly_eq_eval` for any `p : MvPolynomial (Fin n) ℝ` of
   `p.totalDegree ≤ 3`.
2. **Existence of degree-3 SLC decompositions**: constructive Gershgorin diagonal-dominance proof
   `exists_slc_decomp_degree3` (`\label{thm:exist_degree3}`), the $\beta_2$-free variant
   `exists_slc_decomp_degree3_without_beta` for $1 \le n$ (Remark 1), and the explicit bivariate
   $\mathbb{R}^2$ polynomial construction `example_bivariate_degree3` (Example 1).
3. **Tightest SLC decomposition as an SDP**: coefficient space `SlcParams3`, linear-conic
   validity `IsValidSlc3`, RPT objective `rptObj3`, dual SDP system `IsDualFeasible3`, inner
   strong duality `inner_max_eq_sdp_dual_degree3`, and minimax-to-SDP reformulation
   `reformulation_degree3` (`\label{thm:reformulation_degree3}`).
4. **Redundancy of extra linear inequalities**: `extra_linear_ineq_class_equiv_degree3`
   showing that adding $(d - c^T x) z_2(x)$ with a convex quadratic $z_2$ reduces to an
   equivalent standard SLC decomposition.

## Main declarations

- `Papers.«arxiv-2507.02120».poly3Eval`, `Papers.«arxiv-2507.02120».poly3Eval_mvPoly_eq_eval`.
- `Papers.«arxiv-2507.02120».exists_slc_decomp_degree3`,
  `Papers.«arxiv-2507.02120».exists_slc_decomp_mvPoly_degree3`,
  `Papers.«arxiv-2507.02120».exists_slc_decomp_degree3_without_beta`,
  `Papers.«arxiv-2507.02120».example_bivariate_degree3`.
- `Papers.«arxiv-2507.02120».SlcParams3`, `Papers.«arxiv-2507.02120».IsValidSlc3`,
  `Papers.«arxiv-2507.02120».IsStrictValidSlc3`, `Papers.«arxiv-2507.02120».rptObj3`,
  `Papers.«arxiv-2507.02120».IsDualFeasible3`,
  `Papers.«arxiv-2507.02120».inner_max_eq_sdp_dual_degree3`,
  `Papers.«arxiv-2507.02120».reformulation_degree3`.
- `Papers.«arxiv-2507.02120».extra_linear_ineq_class_equiv_degree3`.

## Source correspondence

- `RPT_paper1.tex`, Section 2.1 (`\label{thm:exist_degree3}`,
  Remark 1, Example 1) and Section 2.2 (`\label{thm:reformulation_degree3}` and the extra linear
  inequality theorem).
-/

public section

namespace Papers.arxiv_2507_02120

open Matrix

/-! ### Generic degree-3 polynomial evaluation and `MvPolynomial` bridge -/

/-- Evaluation of a generic degree-3 polynomial
$p_3(x) = \sum_{i \le j \le k} c^3_{ijk} x_i x_j x_k + x^T c^2 x + (c^1)^T x + c^0$
on $\mathbb{R}^n$. -/
@[expose] def poly3Eval {n : ℕ} (c3 : Fin n → Fin n → Fin n → ℝ)
    (c2 : Matrix (Fin n) (Fin n) ℝ) (c1 : Fin n → ℝ) (c0 : ℝ) (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      if i ≤ j ∧ j ≤ k then c3 i j k * x i * x j * x k else 0) +
    dotProduct x (c2 *ᵥ x) + dotProduct c1 x + c0

/-- Definitional expansion of `poly3Eval`. -/
lemma poly3Eval_def {n : ℕ} (c3 : Fin n → Fin n → Fin n → ℝ)
    (c2 : Matrix (Fin n) (Fin n) ℝ) (c1 : Fin n → ℝ) (c0 : ℝ) (x : Fin n → ℝ) :
    poly3Eval c3 c2 c1 c0 x =
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          if i ≤ j ∧ j ≤ k then c3 i j k * x i * x j * x k else 0) +
        dotProduct x (c2 *ᵥ x) + dotProduct c1 x + c0 := rfl

/-- Cubic tensor coefficients extracted from `p : MvPolynomial (Fin n) ℝ` at `i ≤ j ≤ k`. -/
@[expose] noncomputable def mvPolyCoeff3 {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (i j k : Fin n) : ℝ :=
  p.coeff (Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1)

/-- Upper-triangular quadratic matrix extracted from `p : MvPolynomial (Fin n) ℝ` at `i ≤ j`. -/
@[expose] noncomputable def mvPolyCoeff2 {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i ≤ j then p.coeff (Finsupp.single i 1 + Finsupp.single j 1) else 0

/-- Linear coefficient vector extracted from `p : MvPolynomial (Fin n) ℝ`. -/
@[expose] noncomputable def mvPolyCoeff1 {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (i : Fin n) : ℝ :=
  p.coeff (Finsupp.single i 1)

/-- Constant coefficient extracted from `p : MvPolynomial (Fin n) ℝ`. -/
@[expose] noncomputable def mvPolyCoeff0 {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : ℝ := p.coeff 0

private lemma monomial_eval_single_one {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    (∏ a : Fin n, x a ^ ((Finsupp.single i 1 : Fin n →₀ ℕ) a)) = x i := by
  rw [Finset.prod_eq_single i]
  · simp
  · intro b _ hbi; simp [Ne.symm hbi]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

private lemma monomial_eval_add {n : ℕ} (u v : Fin n →₀ ℕ) (x : Fin n → ℝ) :
    (∏ a : Fin n, x a ^ ((u + v) a)) = (∏ a : Fin n, x a ^ u a) * ∏ a : Fin n, x a ^ v a := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun a _ ↦ by rw [Finsupp.add_apply, pow_add]

private lemma monomial_eval_pair {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) :
    (∏ a : Fin n, x a ^ ((Finsupp.single i 1 + Finsupp.single j 1 : Fin n →₀ ℕ) a)) =
      x i * x j := by
  rw [monomial_eval_add, monomial_eval_single_one, monomial_eval_single_one]

private lemma monomial_eval_triple {n : ℕ} (i j k : Fin n) (x : Fin n → ℝ) :
    (∏ a : Fin n, x a ^ ((Finsupp.single i 1 + Finsupp.single j 1 +
      Finsupp.single k 1 : Fin n →₀ ℕ) a)) = x i * x j * x k := by
  rw [monomial_eval_add, monomial_eval_pair, monomial_eval_single_one]

private lemma pair_inj_of_le {n : ℕ} {i₁ j₁ i₂ j₂ : Fin n}
    (h₁ : i₁ ≤ j₁) (h₂ : i₂ ≤ j₂)
    (heq : (Finsupp.single i₁ 1 + Finsupp.single j₁ 1 : Fin n →₀ ℕ) =
      Finsupp.single i₂ 1 + Finsupp.single j₂ 1) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hi₁_le : i₂ ≤ i₁ := by
    have hp := congrFun (congrArg DFunLike.coe heq) i₁
    simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte] at hp; split_ifs at hp <;> omega
  have hi₂_le : i₁ ≤ i₂ := by
    have hp := congrFun (congrArg DFunLike.coe heq) i₂
    simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte] at hp; split_ifs at hp <;> omega
  obtain rfl : i₁ = i₂ := le_antisymm hi₂_le hi₁_le
  have hp := congrFun (congrArg DFunLike.coe (add_left_cancel heq)) j₁
  simp only [Finsupp.single_apply, ↓reduceIte] at hp; split_ifs at hp with hj
  exact ⟨rfl, hj.symm⟩

private lemma triple_inj_of_le {n : ℕ} {i₁ j₁ k₁ i₂ j₂ k₂ : Fin n}
    (hij₁ : i₁ ≤ j₁) (hjk₁ : j₁ ≤ k₁) (hij₂ : i₂ ≤ j₂) (hjk₂ : j₂ ≤ k₂)
    (heq : (Finsupp.single i₁ 1 + Finsupp.single j₁ 1 + Finsupp.single k₁ 1 : Fin n →₀ ℕ) =
      Finsupp.single i₂ 1 + Finsupp.single j₂ 1 + Finsupp.single k₂ 1) :
    i₁ = i₂ ∧ j₁ = j₂ ∧ k₁ = k₂ := by
  have hi₁_le : i₂ ≤ i₁ := by
    have hp := congrFun (congrArg DFunLike.coe heq) i₁
    simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte] at hp; split_ifs at hp <;> omega
  have hi₂_le : i₁ ≤ i₂ := by
    have hp := congrFun (congrArg DFunLike.coe heq) i₂
    simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte] at hp; split_ifs at hp <;> omega
  obtain rfl : i₁ = i₂ := le_antisymm hi₂_le hi₁_le
  have heq' : (Finsupp.single j₁ 1 + Finsupp.single k₁ 1 : Fin n →₀ ℕ) =
      Finsupp.single j₂ 1 + Finsupp.single k₂ 1 := by
    rw [add_assoc, add_assoc] at heq; exact add_left_cancel heq
  obtain ⟨hj, hk⟩ := pair_inj_of_le hjk₁ hjk₂ heq'; exact ⟨rfl, hj, hk⟩

private lemma finsupp_eq_zero_of_degree_eq_zero {n : ℕ} {m : Fin n →₀ ℕ} (hm : m.degree = 0) :
    m = 0 := by
  ext a
  have ha : m a ≤ m.degree := Finsupp.le_degree a m
  simp only [Finsupp.coe_zero, Pi.zero_apply]; omega

private lemma peel_min_single {n : ℕ} {m : Fin n →₀ ℕ} (hm : 0 < m.degree) :
    ∃ (i : Fin n) (m' : Fin n →₀ ℕ),
      m = Finsupp.single i 1 + m' ∧ m.degree = m'.degree + 1 ∧
      ∀ a : Fin n, 1 ≤ m' a → i ≤ a := by
  have hsupp : m.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    change 0 < ∑ i ∈ m.support, m i at hm; rw [hemp, Finset.sum_empty] at hm; exact lt_irrefl 0 hm
  let i : Fin n := m.support.min' hsupp
  have hi : 1 ≤ m i :=
    Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (Finset.min'_mem m.support hsupp))
  refine ⟨i, m - Finsupp.single i 1, ?_, ?_, ?_⟩
  · ext a; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with h <;> simp_all
  · have hdeg : (m - Finsupp.single i 1 + Finsupp.single i 1).degree = m.degree := by
      congr 1; ext a; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with h <;> simp_all
    rw [← hdeg]
    change (m - Finsupp.single i 1 + Finsupp.single i 1).sum (fun _ k ↦ k) =
      (m - Finsupp.single i 1).sum (fun _ k ↦ k) + 1
    rw [Finsupp.sum_add_index (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
  · intro a ha
    have hma : m a ≠ 0 := by
      simp only [Finsupp.tsub_apply, Finsupp.single_apply] at ha; split_ifs at ha <;> omega
    exact Finset.min'_le m.support a (Finsupp.mem_support_iff.mpr hma)

private lemma finsupp_decomp_le_three {n : ℕ} {m : Fin n →₀ ℕ} (hm : m.degree ≤ 3) :
    m = 0 ∨
    (∃ i : Fin n, m = Finsupp.single i 1) ∨
    (∃ i j : Fin n, i ≤ j ∧ m = Finsupp.single i 1 + Finsupp.single j 1) ∨
    (∃ i j k : Fin n, i ≤ j ∧ j ≤ k ∧
      m = Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1) := by
  have hcases : m.degree = 0 ∨ m.degree = 1 ∨ m.degree = 2 ∨ m.degree = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · exact Or.inl (finsupp_eq_zero_of_degree_eq_zero h0)
  · obtain ⟨i, m₁, rfl, hd₁, _⟩ := peel_min_single (by rw [h1]; exact zero_lt_one)
    have hm₁ : m₁.degree = 0 := Nat.succ_inj.mp (hd₁.symm.trans h1)
    exact Or.inr (Or.inl ⟨i, by simp [finsupp_eq_zero_of_degree_eq_zero hm₁]⟩)
  · obtain ⟨i, m₁, rfl, hd₁, hmin₁⟩ := peel_min_single (by rw [h2]; exact zero_lt_two)
    have hm₁ : m₁.degree = 1 := Nat.succ_inj.mp (hd₁.symm.trans h2)
    obtain ⟨j, m₂, rfl, hd₂, _⟩ := peel_min_single (by rw [hm₁]; exact zero_lt_one)
    have hm₂ : m₂.degree = 0 := Nat.succ_inj.mp (hd₂.symm.trans hm₁)
    have hm₂0 := finsupp_eq_zero_of_degree_eq_zero hm₂
    refine Or.inr (Or.inr (Or.inl ⟨i, j, hmin₁ j (by simp [hm₂0]), by simp [hm₂0]⟩))
  · obtain ⟨i, m₁, rfl, hd₁, hmin₁⟩ := peel_min_single (by rw [h3]; decide)
    have hm₁ : m₁.degree = 2 := Nat.succ_inj.mp (hd₁.symm.trans h3)
    obtain ⟨j, m₂, rfl, hd₂, hmin₂⟩ := peel_min_single (by rw [hm₁]; exact zero_lt_two)
    have hm₂ : m₂.degree = 1 := Nat.succ_inj.mp (hd₂.symm.trans hm₁)
    obtain ⟨k, m₃, rfl, hd₃, _⟩ := peel_min_single (by rw [hm₂]; exact zero_lt_one)
    have hm₃ : m₃.degree = 0 := Nat.succ_inj.mp (hd₃.symm.trans hm₂)
    have hm₃0 := finsupp_eq_zero_of_degree_eq_zero hm₃
    have hjk : j ≤ k := hmin₂ k (by simp [hm₃0])
    have hij : i ≤ j := hmin₁ j (by simp [hm₃0])
    exact Or.inr (Or.inr (Or.inr ⟨i, j, k, hij, hjk, by simp [hm₃0, add_assoc]⟩))

/-- Exact representation of any `p : MvPolynomial (Fin n) ℝ` of `totalDegree ≤ 3` via `poly3Eval`.
-/
theorem poly3Eval_mvPoly_eq_eval {n : ℕ} {p : MvPolynomial (Fin n) ℝ} (hp : p.totalDegree ≤ 3)
    (x : Fin n → ℝ) :
    poly3Eval (mvPolyCoeff3 p) (mvPolyCoeff2 p) (mvPolyCoeff1 p) (mvPolyCoeff0 p) x =
      MvPolynomial.eval x p := by
  classical
  let term (m : Fin n →₀ ℕ) : ℝ := p.coeff m * ∏ a : Fin n, x a ^ m a
  let S0 : Finset (Fin n →₀ ℕ) := {0}
  let S1 : Finset (Fin n →₀ ℕ) := Finset.univ.image fun i : Fin n ↦ Finsupp.single i 1
  let S2 : Finset (Fin n →₀ ℕ) :=
    (Finset.univ.filter fun q : Fin n × Fin n ↦ q.1 ≤ q.2).image
      fun q ↦ Finsupp.single q.1 1 + Finsupp.single q.2 1
  let S3 : Finset (Fin n →₀ ℕ) :=
    (Finset.univ.filter fun t : Fin n × Fin n × Fin n ↦ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2).image
      fun t ↦ Finsupp.single t.1 1 + Finsupp.single t.2.1 1 + Finsupp.single t.2.2 1
  have hdeg0 : ∀ m ∈ S0, m.degree = 0 := fun m hm ↦ by rw [Finset.mem_singleton.mp hm]; rfl
  have hdeg1 : ∀ m ∈ S1, m.degree = 1 := by
    rintro _ hm; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
    change (Finsupp.single i 1).sum (fun _ k ↦ k) = 1; rw [Finsupp.sum_single_index rfl]
  have hdeg2 : ∀ m ∈ S2, m.degree = 2 := by
    rintro _ hm; obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hm
    change (Finsupp.single q.1 1 + Finsupp.single q.2 1).sum (fun _ k ↦ k) = 2
    rw [Finsupp.sum_add_index (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
  have hdeg3 : ∀ m ∈ S3, m.degree = 3 := by
    rintro _ hm; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hm
    change (Finsupp.single t.1 1 + Finsupp.single t.2.1 1 + Finsupp.single t.2.2 1).sum
      (fun _ k ↦ k) = 3
    rw [Finsupp.sum_add_index (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl),
      Finsupp.sum_add_index (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
  have hdisj01 : Disjoint S0 S1 := Finset.disjoint_left.mpr fun m h0 h1 ↦ by
    have := hdeg0 m h0; have := hdeg1 m h1; omega
  have hdisj01_2 : Disjoint (S0 ∪ S1) S2 := Finset.disjoint_left.mpr fun m h01 h2 ↦ by
    have := hdeg2 m h2
    rcases Finset.mem_union.mp h01 with h0 | h1
    · have := hdeg0 m h0; omega
    · have := hdeg1 m h1; omega
  have hdisj012_3 : Disjoint (S0 ∪ S1 ∪ S2) S3 := Finset.disjoint_left.mpr fun m h012 h3 ↦ by
    have := hdeg3 m h3
    rcases Finset.mem_union.mp h012 with h01 | h2
    · rcases Finset.mem_union.mp h01 with h0 | h1
      · have := hdeg0 m h0; omega
      · have := hdeg1 m h1; omega
    · have := hdeg2 m h2; omega
  have hsub : p.support ⊆ S0 ∪ S1 ∪ S2 ∪ S3 := by
    intro m hm
    rcases finsupp_decomp_le_three ((MvPolynomial.le_totalDegree hm).trans hp) with
      rfl | ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, k, hij, hjk, rfl⟩
    · simp [S0]
    · simp only [Finset.mem_union]; left; left; right
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    · simp only [Finset.mem_union]; left; right
      exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩
    · simp only [Finset.mem_union]; right
      exact Finset.mem_image.mpr
        ⟨(i, j, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hjk⟩, rfl⟩
  have heval : MvPolynomial.eval x p = ∑ m ∈ S0 ∪ S1 ∪ S2 ∪ S3, term m := by
    rw [MvPolynomial.eval_eq']
    exact Finset.sum_subset hsub fun m _ hnot ↦ by simp [MvPolynomial.notMem_support_iff.mp hnot]
  have hsum0 : (∑ m ∈ S0, term m) = mvPolyCoeff0 p := by simp [S0, term, mvPolyCoeff0]
  have hsum1 : (∑ m ∈ S1, term m) = dotProduct (mvPolyCoeff1 p) x := by
    rw [Finset.sum_image (fun i _ j _ hij ↦ Finsupp.single_left_injective (by decide) hij)]
    simp [term, mvPolyCoeff1, dotProduct, monomial_eval_single_one]
  have hsum2 : (∑ m ∈ S2, term m) = dotProduct x ((mvPolyCoeff2 p) *ᵥ x) := by
    rw [Finset.sum_image]
    · simp only [term, monomial_eval_pair, Finset.sum_filter, dotProduct, mulVec, mvPolyCoeff2,
        Matrix.of_apply, Finset.mul_sum]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    · intro q₁ hq₁ q₂ hq₂ heq
      obtain ⟨hi, hj⟩ := pair_inj_of_le
        (Finset.mem_filter.mp hq₁).2 (Finset.mem_filter.mp hq₂).2 heq
      exact Prod.ext hi hj
  have hsum3 : (∑ m ∈ S3, term m) = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      if i ≤ j ∧ j ≤ k then mvPolyCoeff3 p i j k * x i * x j * x k else 0 := by
    rw [Finset.sum_image]
    · simp only [term, monomial_eval_triple, Finset.sum_filter, mvPolyCoeff3]
      rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring
    · intro t₁ ht₁ t₂ ht₂ heq
      obtain ⟨_, h1a, h1b⟩ := Finset.mem_filter.mp ht₁
      obtain ⟨_, h2a, h2b⟩ := Finset.mem_filter.mp ht₂
      obtain ⟨hi, hj, hk⟩ := triple_inj_of_le h1a h1b h2a h2b heq
      exact Prod.ext hi (Prod.ext hj hk)
  rw [heval, Finset.sum_union hdisj012_3, Finset.sum_union hdisj01_2, Finset.sum_union hdisj01,
    hsum0, hsum1, hsum2, hsum3, poly3Eval_def]; ring

/-! ### Existence of degree-3 SLC decompositions (Theorem 1, Remark 1, Example 1) -/

/-- Symmetric matrix slice $\boldsymbol{F}^i$ representing
$\sum_{j \le k,\ i \le j} c^3_{ijk} x_j x_k$ for each index $i \in \mathrm{Fin}\,n$. -/
@[expose] noncomputable def cubicSliceMat {n : ℕ} (c3 : Fin n → Fin n → Fin n → ℝ) (i : Fin n) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k ↦
    if i ≤ j ∧ j = k then c3 i j k
    else if i ≤ j ∧ j < k then c3 i j k / 2
    else if i ≤ k ∧ k < j then c3 i k j / 2
    else 0

private lemma cubicSliceMat_isSymm {n : ℕ} (c3 : Fin n → Fin n → Fin n → ℝ) (i : Fin n) :
    (cubicSliceMat c3 i).IsSymm := by
  ext j k; simp only [Matrix.transpose_apply, cubicSliceMat, Matrix.of_apply]
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · simp [hjk.ne, hjk.ne', hjk, not_lt.mpr hjk.le]
  · simp
  · simp [hkj.ne, hkj.ne', hkj, not_lt.mpr hkj.le]

private lemma dotProduct_cubicSliceMat_mulVec {n : ℕ} (c3 : Fin n → Fin n → Fin n → ℝ)
    (i : Fin n) (x : Fin n → ℝ) :
    dotProduct x ((cubicSliceMat c3 i) *ᵥ x) =
      ∑ j : Fin n, ∑ k : Fin n, if i ≤ j ∧ j ≤ k then c3 i j k * x j * x k else 0 := by
  simp only [dotProduct, mulVec, cubicSliceMat, Matrix.of_apply, Finset.mul_sum]
  have hsplit : ∀ j k : Fin n,
      x j * ((if i ≤ j ∧ j = k then c3 i j k
        else if i ≤ j ∧ j < k then c3 i j k / 2
        else if i ≤ k ∧ k < j then c3 i k j / 2
        else 0) * x k) =
      (if i ≤ j ∧ j = k then c3 i j k * x j * x k else 0) +
      (if i ≤ j ∧ j < k then c3 i j k * x j * x k / 2 else 0) +
      (if i ≤ k ∧ k < j then c3 i k j * x k * x j / 2 else 0) := by
    intro j k; rcases lt_trichotomy j k with hjk | rfl | hkj
    · have h1 : ¬ (i ≤ j ∧ j = k) := fun h ↦ hjk.ne h.2
      have h3 : ¬ (i ≤ k ∧ k < j) := fun h ↦ not_lt.mpr hjk.le h.2
      simp only [h1, h3, ↓reduceIte]; split_ifs <;> ring
    · simp only [lt_self_iff_false, and_false, ↓reduceIte, add_zero]; split_ifs <;> ring
    · have h1 : ¬ (i ≤ j ∧ j = k) := fun h ↦ hkj.ne' h.2
      have h2 : ¬ (i ≤ j ∧ j < k) := fun h ↦ not_lt.mpr hkj.le h.2
      simp only [h1, h2, ↓reduceIte]; split_ifs <;> ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun j k ↦ if i ≤ k ∧ k < j then c3 i k j * x k * x j / 2 else 0)]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · have h1 : ¬ (i ≤ j ∧ j = k) := fun h ↦ hjk.ne h.2
    simp only [h1, hjk, hjk.le, and_true, ↓reduceIte]; split_ifs <;> ring
  · simp
  · have h1 : ¬ (i ≤ j ∧ j = k) := fun h ↦ hkj.ne' h.2
    have h2 : ¬ (i ≤ j ∧ j < k) := fun h ↦ not_lt.mpr hkj.le h.2
    have h3 : ¬ (i ≤ j ∧ j ≤ k) := fun h ↦ not_le.mpr hkj h.2
    simp [h1, h2, h3]

private lemma symmPart_isSymm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ((1 / 2 : ℝ) • (M + Mᵀ)).IsSymm := by
  ext i j; simp [Matrix.transpose_apply]; ring

private lemma dotProduct_symmPart_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    dotProduct x (((1 / 2 : ℝ) • (M + Mᵀ)) *ᵥ x) = dotProduct x (M *ᵥ x) := by
  simp only [dotProduct, mulVec, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
    smul_eq_mul, Finset.mul_sum]
  have h1 : (∑ i : Fin n, ∑ j : Fin n, x i * (M i j * x j)) =
      ∑ i : Fin n, ∑ j : Fin n, x i * (M j i * x j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  calc
    (∑ i : Fin n, ∑ j : Fin n, x i * (1 / 2 * (M i j + M j i) * x j))
      = (1 / 2 : ℝ) * ((∑ i : Fin n, ∑ j : Fin n, x i * (M i j * x j)) +
          (∑ i : Fin n, ∑ j : Fin n, x i * (M j i * x j))) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ i : Fin n, ∑ j : Fin n, x i * (M i j * x j) := by rw [← h1]; ring

private lemma le_fold_max {ι : Type*} (s : Finset ι) (f : ι → ℝ) {i : ι} (hi : i ∈ s) :
    f i ≤ s.fold max 0 f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.notMem_empty i hi)
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]; rcases Finset.mem_insert.mp hi with rfl | his
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih his)

private lemma sum_slc_diag_shift_cancel {n : ℕ} (α c : ℝ) (x : Fin n → ℝ) :
    (∑ i : Fin n, x i * (α * quadNormSq x - α * c * x i)) +
      (∑ i : Fin n, (1 - x i) * (α * quadNormSq x)) = α * ((n : ℝ) - c) * quadNormSq x := by
  have hsum1 : (∑ i : Fin n, x i * (α * quadNormSq x - α * c * x i)) =
      α * quadNormSq x * (∑ i : Fin n, x i) - α * c * quadNormSq x := by
    have ht : ∀ i : Fin n, x i * (α * quadNormSq x - α * c * x i) =
        α * quadNormSq x * x i - α * c * x i ^ 2 := fun i ↦ by ring
    simp_rw [ht, Finset.sum_sub_distrib, ← Finset.mul_sum, ← quadNormSq_eq_sum]
  have hsum2 : (∑ i : Fin n, (1 - x i) * (α * quadNormSq x)) =
      α * (n : ℝ) * quadNormSq x - α * quadNormSq x * (∑ i : Fin n, x i) := by
    have ht : ∀ i : Fin n, (1 - x i) * (α * quadNormSq x) =
        α * quadNormSq x - α * quadNormSq x * x i := fun i ↦ by ring
    simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]; ring
  rw [hsum1, hsum2]; ring

/-- **Existence of SLC decomposition for degree-3 polynomials** (`\label{thm:exist_degree3}`):
every degree-3 polynomial on $\mathbb{R}^n$ decomposes as
$\sum_{i=1}^n x_i p_2^i(x) + \sum_{i=1}^n (1 - x_i) q_2^i(x) + \beta_2(x)$
with convex quadratic forms $p_2^i, q_2^i, \beta_2$ having symmetric positive semidefinite
Hessians constructed via Gershgorin diagonal shifts. -/
theorem exists_slc_decomp_degree3 {n : ℕ} (c3 : Fin n → Fin n → Fin n → ℝ)
    (c2 : Matrix (Fin n) (Fin n) ℝ) (c1 : Fin n → ℝ) (c0 : ℝ) :
    ∃ (P Q : Fin n → Matrix (Fin n) (Fin n) ℝ) (P' : Matrix (Fin n) (Fin n) ℝ)
      (r f : Fin n → Fin n → ℝ) (r' : Fin n → ℝ) (w g : Fin n → ℝ) (w' : ℝ),
      (∀ i, (P i).IsSymm ∧ (P i).PosSemidef) ∧
      (∀ i, (Q i).IsSymm ∧ (Q i).PosSemidef) ∧
      P'.IsSymm ∧ P'.PosSemidef ∧
      (∀ i, ConvexOn ℝ Set.univ (quadEval (P i) (r i) (w i))) ∧
      (∀ i, ConvexOn ℝ Set.univ (quadEval (Q i) (f i) (g i))) ∧
      ConvexOn ℝ Set.univ (quadEval P' r' w') ∧
      ∀ x : Fin n → ℝ,
        (∑ i : Fin n, x i * quadEval (P i) (r i) (w i) x) +
          (∑ i : Fin n, (1 - x i) * quadEval (Q i) (f i) (g i) x) +
          quadEval P' r' w' x =
        poly3Eval c3 c2 c1 c0 x := by
  let F : Fin n → Matrix (Fin n) (Fin n) ℝ := cubicSliceMat c3
  let B : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (c2 + c2ᵀ)
  let α : ℝ := max (gershgorinShift B)
    ((Finset.univ : Finset (Fin n)).fold max 0 fun i ↦ gershgorinShift (F i))
  have hα0 : 0 ≤ α := (zero_le_gershgorinShift B).trans (le_max_left _ _)
  have hαF : ∀ i : Fin n, gershgorinShift (F i) ≤ α := fun i ↦
    (le_fold_max Finset.univ (fun i ↦ gershgorinShift (F i)) (Finset.mem_univ i)).trans
      (le_max_right _ _)
  let P : Fin n → Matrix (Fin n) (Fin n) ℝ := fun i ↦ F i + α • 1
  let Q : Fin n → Matrix (Fin n) (Fin n) ℝ := fun _ ↦ α • 1
  let P' : Matrix (Fin n) (Fin n) ℝ := B + α • 1
  let r : Fin n → Fin n → ℝ := fun i ↦ -((α * ((n : ℝ) + 1)) • Pi.single i 1)
  have hP_psd : ∀ i, (P i).PosSemidef := fun i ↦
    posSemidef_add_smul_one_of_gershgorinShift_le (cubicSliceMat_isSymm c3 i) (hαF i)
  have hQ_psd : ∀ i, (Q i).PosSemidef := fun _ ↦ Matrix.PosSemidef.one.smul hα0
  have hP'_psd : P'.PosSemidef :=
    posSemidef_add_smul_one_of_gershgorinShift_le (symmPart_isSymm c2) (le_max_left _ _)
  refine ⟨P, Q, P', r, fun _ ↦ 0, c1, fun _ ↦ 0, fun _ ↦ 0, c0,
    fun i ↦ ⟨(cubicSliceMat_isSymm c3 i).add (Matrix.isSymm_one.smul α), hP_psd i⟩,
    fun i ↦ ⟨Matrix.isSymm_one.smul α, hQ_psd i⟩,
    (symmPart_isSymm c2).add (Matrix.isSymm_one.smul α), hP'_psd,
    fun i ↦ convexOn_quadEval_of_posSemidef (hP_psd i) (r i) 0,
    fun i ↦ convexOn_quadEval_of_posSemidef (hQ_psd i) 0 0,
    convexOn_quadEval_of_posSemidef hP'_psd c1 c0, fun x ↦ ?_⟩
  have hp_eq : ∀ i : Fin n, quadEval (P i) (r i) 0 x =
      dotProduct x (F i *ᵥ x) + (α * quadNormSq x - α * ((n : ℝ) + 1) * x i) := by
    intro i
    have hsplit : quadEval (P i) (r i) 0 x =
        quadEval (F i) 0 0 x + quadEval (α • 1) (r i) 0 x := by
      simpa [P] using quadEval_add (F i) (α • 1) 0 (r i) 0 0 x
    rw [hsplit, quadEval_diag_shift_eq]; simp [quadEval_def]
  have hq_eq : ∀ i : Fin n, quadEval (Q i) 0 0 x = α * quadNormSq x := fun i ↦ by
    simpa [Q] using quadEval_diag_shift_eq α 0 i x
  have hβ_eq : quadEval P' c1 c0 x =
      dotProduct x (c2 *ᵥ x) + dotProduct c1 x + c0 + α * quadNormSq x := by
    have hsplit : quadEval P' c1 c0 x = quadEval B c1 c0 x + quadEval (α • 1) 0 0 x := by
      simpa [P'] using quadEval_add B (α • 1) c1 0 c0 0 x
    have hdiag0 : quadEval (α • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 0 x = α * quadNormSq x := by
      simp only [quadEval_def, quadNormSq_eq_sum, dotProduct, mulVec, Matrix.smul_apply,
        Matrix.one_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp; ring
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    rw [hsplit, hdiag0]
    simp only [quadEval_def, B, dotProduct_symmPart_mulVec]
  have hcub : (∑ i : Fin n, x i * dotProduct x (F i *ᵥ x)) = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      if i ≤ j ∧ j ≤ k then c3 i j k * x i * x j * x k else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dotProduct_cubicSliceMat_mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
  simp_rw [hp_eq, hq_eq, mul_add, Finset.sum_add_distrib]
  rw [hβ_eq, hcub, poly3Eval_def]
  have hcancel := sum_slc_diag_shift_cancel α ((n : ℝ) + 1) x
  have hsum_eq : (∑ i : Fin n, x i * (α * quadNormSq x - (α * (n : ℝ) + α * 1) * x i)) =
      ∑ i : Fin n, x i * (α * quadNormSq x - α * ((n : ℝ) + 1) * x i) :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum_eq]; linarith

/-- Existence of a convex SLC decomposition for any `p : MvPolynomial (Fin n) ℝ` of
`p.totalDegree ≤ 3`. -/
theorem exists_slc_decomp_mvPoly_degree3 {n : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.totalDegree ≤ 3) :
    ∃ (P Q : Fin n → Matrix (Fin n) (Fin n) ℝ) (P' : Matrix (Fin n) (Fin n) ℝ)
      (r f : Fin n → Fin n → ℝ) (r' : Fin n → ℝ) (w g : Fin n → ℝ) (w' : ℝ),
      (∀ i, (P i).IsSymm ∧ (P i).PosSemidef) ∧ (∀ i, (Q i).IsSymm ∧ (Q i).PosSemidef) ∧
      P'.IsSymm ∧ P'.PosSemidef ∧
      (∀ i, ConvexOn ℝ Set.univ (quadEval (P i) (r i) (w i))) ∧
      (∀ i, ConvexOn ℝ Set.univ (quadEval (Q i) (f i) (g i))) ∧
      ConvexOn ℝ Set.univ (quadEval P' r' w') ∧
      ∀ x : Fin n → ℝ,
        (∑ i : Fin n, x i * quadEval (P i) (r i) (w i) x) +
          (∑ i : Fin n, (1 - x i) * quadEval (Q i) (f i) (g i) x) +
          quadEval P' r' w' x = MvPolynomial.eval x p := by
  obtain ⟨P, Q, P', r, f, r', w, g, w', hP, hQ, hP's, hP'p, hcP, hcQ, hcβ, heq⟩ :=
    exists_slc_decomp_degree3 (mvPolyCoeff3 p) (mvPolyCoeff2 p) (mvPolyCoeff1 p) (mvPolyCoeff0 p)
  exact ⟨P, Q, P', r, f, r', w, g, w', hP, hQ, hP's, hP'p, hcP, hcQ, hcβ,
    fun x ↦ (heq x).trans (poly3Eval_mvPoly_eq_eval hp x)⟩

/-- **Remark 1 (`\label{thm:exist_degree3}` without $\beta_2$)**: for $1 \le n$, every degree-3
polynomial decomposes using only the linear factors $x_i$ and $1 - x_i$ (absorbing $\beta_2$ into
$x_0 p_2^0 + (1 - x_0) q_2^0$). -/
theorem exists_slc_decomp_degree3_without_beta {n : ℕ} (hn : 1 ≤ n)
    (c3 : Fin n → Fin n → Fin n → ℝ) (c2 : Matrix (Fin n) (Fin n) ℝ) (c1 : Fin n → ℝ) (c0 : ℝ) :
    ∃ (P Q : Fin n → Matrix (Fin n) (Fin n) ℝ)
      (r f : Fin n → Fin n → ℝ) (w g : Fin n → ℝ),
      (∀ i, (P i).IsSymm ∧ (P i).PosSemidef) ∧ (∀ i, (Q i).IsSymm ∧ (Q i).PosSemidef) ∧
      (∀ i, ConvexOn ℝ Set.univ (quadEval (P i) (r i) (w i))) ∧
      (∀ i, ConvexOn ℝ Set.univ (quadEval (Q i) (f i) (g i))) ∧
      ∀ x : Fin n → ℝ,
        (∑ i : Fin n, x i * quadEval (P i) (r i) (w i) x) +
          (∑ i : Fin n, (1 - x i) * quadEval (Q i) (f i) (g i) x) = poly3Eval c3 c2 c1 c0 x := by
  obtain ⟨P, Q, P', r, f, r', w, g, w', hP, hQ, hP's, hP'p, _, _, _, heq⟩ :=
    exists_slc_decomp_degree3 c3 c2 c1 c0
  let i₀ : Fin n := ⟨0, hn⟩
  let Ptilde (i : Fin n) := if i = i₀ then P i + P' else P i
  let Qtilde (i : Fin n) := if i = i₀ then Q i + P' else Q i
  let rtilde (i : Fin n) := if i = i₀ then r i + r' else r i
  let ftilde (i : Fin n) := if i = i₀ then f i + r' else f i
  let wtilde (i : Fin n) := if i = i₀ then w i + w' else w i
  let gtilde (i : Fin n) := if i = i₀ then g i + w' else g i
  have hPt : ∀ i, (Ptilde i).IsSymm ∧ (Ptilde i).PosSemidef := fun i ↦ by
    dsimp [Ptilde]; split_ifs; · exact ⟨(hP i).1.add hP's, (hP i).2.add hP'p⟩
    · exact hP i
  have hQt : ∀ i, (Qtilde i).IsSymm ∧ (Qtilde i).PosSemidef := fun i ↦ by
    dsimp [Qtilde]; split_ifs; · exact ⟨(hQ i).1.add hP's, (hQ i).2.add hP'p⟩
    · exact hQ i
  refine ⟨Ptilde, Qtilde, rtilde, ftilde, wtilde, gtilde, hPt, hQt,
    fun i ↦ convexOn_quadEval_of_posSemidef (hPt i).2 (rtilde i) (wtilde i),
    fun i ↦ convexOn_quadEval_of_posSemidef (hQt i).2 (ftilde i) (gtilde i), fun x ↦ ?_⟩
  have hsumP : (∑ i : Fin n, x i * quadEval (Ptilde i) (rtilde i) (wtilde i) x) =
      (∑ i : Fin n, x i * quadEval (P i) (r i) (w i) x) + x i₀ * quadEval P' r' w' x := by
    have hdiff : ∀ i : Fin n, x i * quadEval (Ptilde i) (rtilde i) (wtilde i) x =
        x i * quadEval (P i) (r i) (w i) x + if i = i₀ then x i₀ * quadEval P' r' w' x else 0 := by
      intro i; dsimp [Ptilde, rtilde, wtilde]; split_ifs with h; · subst h; rw [quadEval_add]; ring
      · ring
    simp [hdiff, Finset.sum_add_distrib]
  have hsumQ : (∑ i : Fin n, (1 - x i) * quadEval (Qtilde i) (ftilde i) (gtilde i) x) =
      (∑ i : Fin n, (1 - x i) * quadEval (Q i) (f i) (g i) x) +
        (1 - x i₀) * quadEval P' r' w' x := by
    have hdiff : ∀ i : Fin n, (1 - x i) * quadEval (Qtilde i) (ftilde i) (gtilde i) x =
        (1 - x i) * quadEval (Q i) (f i) (g i) x +
          if i = i₀ then (1 - x i₀) * quadEval P' r' w' x else 0 := by
      intro i; dsimp [Qtilde, ftilde, gtilde]; split_ifs with h; · subst h; rw [quadEval_add]; ring
      · ring
    simp [hdiff, Finset.sum_add_distrib]
  rw [hsumP, hsumQ, ← heq x]; ring

/-- Generic bivariate degree-3 polynomial on $\mathbb{R}^2$ in Example 1:
$a_1 x_1^3 + a_2 x_2^3 + a_3 x_1^2 x_2 + a_4 x_1 x_2^2 + a_5 x_1^2 + a_6 x_2^2 + a_7 x_1 x_2 +
a_8 x_1 + a_9 x_2$. -/
@[expose] def bivariatePoly3 (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  a₁ * x 0 ^ 3 + a₂ * x 1 ^ 3 + a₃ * x 0 ^ 2 * x 1 + a₄ * x 0 * x 1 ^ 2 +
    a₅ * x 0 ^ 2 + a₆ * x 1 ^ 2 + a₇ * x 0 * x 1 + a₈ * x 0 + a₉ * x 1

/-- **Example 1 (bivariate degree-3 SLC construction on $\mathbb{R}^2$)**:
exhibits the explicit quadratic forms $p_2^1, p_2^2$ satisfying
$x_1 p_2^1(x) + x_2 p_2^2(x) = p_3(x)$ and convexifies them via
$\alpha \|x\|_2^2 - 3 \alpha x_i$ with $\alpha = \max(\alpha_p^1, \alpha_p^2)$. -/
theorem example_bivariate_degree3 (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ : ℝ) :
    let P₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      match i, j with | 0, 0 => a₁ | 0, 1 => a₃ / 2 | 1, 0 => a₃ / 2 | 1, 1 => a₄
    let r₁ : Fin 2 → ℝ := fun i ↦ match i with | 0 => a₅ | 1 => a₇
    let P₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      match i, j with | 0, 0 => 0 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => a₂
    let r₂ : Fin 2 → ℝ := fun i ↦ match i with | 0 => 0 | 1 => a₆
    let α : ℝ := max (gershgorinShift P₁) (gershgorinShift P₂)
    let p₂ : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i x ↦
      (if i = 0 then quadEval P₁ r₁ a₈ x else quadEval P₂ r₂ a₉ x) +
        α * quadNormSq x - 3 * α * x i
    let q₂ : Fin 2 → (Fin 2 → ℝ) → ℝ := fun _ x ↦ α * quadNormSq x
    let β₂ : (Fin 2 → ℝ) → ℝ := fun x ↦ α * quadNormSq x
    (∀ x : Fin 2 → ℝ,
      quadEval P₁ r₁ a₈ x =
        a₁ * x 0 ^ 2 + a₃ * x 0 * x 1 + a₄ * x 1 ^ 2 + a₅ * x 0 + a₇ * x 1 + a₈ ∧
      quadEval P₂ r₂ a₉ x = a₂ * x 1 ^ 2 + a₆ * x 1 + a₉ ∧
      x 0 * quadEval P₁ r₁ a₈ x + x 1 * quadEval P₂ r₂ a₉ x =
        bivariatePoly3 a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ x) ∧
    (∀ i : Fin 2, ConvexOn ℝ Set.univ (p₂ i)) ∧
    (∀ i : Fin 2, ConvexOn ℝ Set.univ (q₂ i)) ∧
    ConvexOn ℝ Set.univ β₂ ∧
    ∀ x : Fin 2 → ℝ,
      (∑ i : Fin 2, x i * p₂ i x) + (∑ i : Fin 2, (1 - x i) * q₂ i x) + β₂ x =
        bivariatePoly3 a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ x := by
  intro P₁ r₁ P₂ r₂ α p₂ q₂ β₂
  have hP₁_symm : P₁.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hP₂_symm : P₂.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hα0 : 0 ≤ α := (zero_le_gershgorinShift P₁).trans (le_max_left _ _)
  have hP₁_psd : (P₁ + α • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
    posSemidef_add_smul_one_of_gershgorinShift_le hP₁_symm (le_max_left _ _)
  have hP₂_psd : (P₂ + α • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
    posSemidef_add_smul_one_of_gershgorinShift_le hP₂_symm (le_max_right _ _)
  have hαI_psd : (α • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := Matrix.PosSemidef.one.smul hα0
  have hraw : ∀ x : Fin 2 → ℝ,
      quadEval P₁ r₁ a₈ x =
        a₁ * x 0 ^ 2 + a₃ * x 0 * x 1 + a₄ * x 1 ^ 2 + a₅ * x 0 + a₇ * x 1 + a₈ ∧
      quadEval P₂ r₂ a₉ x = a₂ * x 1 ^ 2 + a₆ * x 1 + a₉ ∧
      x 0 * quadEval P₁ r₁ a₈ x + x 1 * quadEval P₂ r₂ a₉ x =
        bivariatePoly3 a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ x := by
    intro x
    have hq1 : quadEval P₁ r₁ a₈ x =
        a₁ * x 0 ^ 2 + a₃ * x 0 * x 1 + a₄ * x 1 ^ 2 + a₅ * x 0 + a₇ * x 1 + a₈ := by
      simp [quadEval_def, dotProduct, mulVec, Fin.sum_univ_two, P₁, r₁]; ring
    have hq2 : quadEval P₂ r₂ a₉ x = a₂ * x 1 ^ 2 + a₆ * x 1 + a₉ := by
      simp [quadEval_def, dotProduct, mulVec, Fin.sum_univ_two, P₂, r₂]; ring
    exact ⟨hq1, hq2, by rw [hq1, hq2, bivariatePoly3]; ring⟩
  have hp_conv : ∀ i : Fin 2, ConvexOn ℝ Set.univ (p₂ i) := by
    intro i; fin_cases i <;> dsimp only
    · change ConvexOn ℝ Set.univ (p₂ 0)
      have heq : p₂ 0 =
          quadEval (P₁ + α • (1 : Matrix (Fin 2) (Fin 2) ℝ))
            (r₁ + -((3 * α) • Pi.single 0 1)) a₈ := by
        ext x
        have h1 := quadEval_add P₁ (α • (1 : Matrix (Fin 2) (Fin 2) ℝ))
          r₁ (-((3 * α) • Pi.single 0 1)) a₈ 0 x
        rw [quadEval_diag_shift_eq, add_zero] at h1
        simp only [p₂, ite_true, h1]; ring
      rw [heq]; exact convexOn_quadEval_of_posSemidef hP₁_psd _ _
    · change ConvexOn ℝ Set.univ (p₂ 1)
      have heq : p₂ 1 =
          quadEval (P₂ + α • (1 : Matrix (Fin 2) (Fin 2) ℝ))
            (r₂ + -((3 * α) • Pi.single 1 1)) a₉ := by
        ext x
        have h1 := quadEval_add P₂ (α • (1 : Matrix (Fin 2) (Fin 2) ℝ))
          r₂ (-((3 * α) • Pi.single 1 1)) a₉ 0 x
        rw [quadEval_diag_shift_eq, add_zero] at h1
        simp only [p₂, show (1 : Fin 2) ≠ 0 by decide, ite_false, h1]; ring
      rw [heq]; exact convexOn_quadEval_of_posSemidef hP₂_psd _ _
  have hα_conv : ConvexOn ℝ Set.univ (fun x : Fin 2 → ℝ ↦ α * quadNormSq x) := by
    have heq : (fun x : Fin 2 → ℝ ↦ α * quadNormSq x) =
        quadEval (α • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 0 := by
      ext x; simpa using (quadEval_diag_shift_eq α 0 0 x).symm
    rw [heq]; exact convexOn_quadEval_of_posSemidef hαI_psd 0 0
  refine ⟨hraw, hp_conv, fun _ ↦ hα_conv, hα_conv, fun x ↦ ?_⟩
  obtain ⟨_, _, hsum_raw⟩ := hraw x
  simp only [Fin.sum_univ_two, p₂, q₂, β₂, show (1 : Fin 2) ≠ 0 by decide, ite_true, ite_false,
    quadNormSq_eq_sum]
  linarith

/-! ### Best SLC decomposition via conic SDP duality (Theorem 2) -/

/-- Parameter space $\boldsymbol{Z} = (\boldsymbol{P}^i, \boldsymbol{Q}^i, \boldsymbol{r}^i,
\boldsymbol{f}^i, w^i, g^i, \boldsymbol{P}', \boldsymbol{r}', w')$ of degree-3 SLC
decompositions. -/
@[ext] structure SlcParams3 (n : ℕ) where
  /-- Symmetric quadratic matrices $\boldsymbol{P}^i, \boldsymbol{Q}^i \in \mathbb{S}^n$. -/
  (P Q : Fin n → Matrix.SymmFrobenius (Fin n))
  /-- Linear coefficient vectors $\boldsymbol{r}^i, \boldsymbol{f}^i \in \mathbb{R}^n$. -/
  (r f : Fin n → Fin n → ℝ)
  /-- Constant terms $w^i, g^i \in \mathbb{R}$. -/
  (w g : Fin n → ℝ)
  /-- Symmetric quadratic matrix $\boldsymbol{P}' \in \mathbb{S}^n$ in $\beta_2$. -/
  P' : Matrix.SymmFrobenius (Fin n)
  /-- Linear coefficient vector $\boldsymbol{r}' \in \mathbb{R}^n$ in $\beta_2$. -/
  r' : Fin n → ℝ
  /-- Constant term $w' \in \mathbb{R}$ in $\beta_2$. -/
  w' : ℝ

/-- Left-hand side of the $j$-th linear coefficient-matching constraint in $\mathcal{Z}$. -/
@[expose] noncomputable def slcEqLhs3 {n : ℕ}
    (A B : Fin n → Matrix.SymmFrobenius (Fin n))
    (Xi : Matrix.SymmFrobenius (Fin n))
    (c d : Fin n → Fin n → ℝ) (omega : Fin n → ℝ)
    (mu nu : Fin n → ℝ) (gamma : ℝ) (Z : SlcParams3 n) : ℝ :=
  (∑ i : Fin n, (inner ℝ (A i) (Z.P i) + inner ℝ (B i) (Z.Q i) + dotProduct (c i) (Z.r i) +
    dotProduct (d i) (Z.f i) + mu i * Z.w i + nu i * Z.g i)) +
    inner ℝ Xi Z.P' + dotProduct omega Z.r' + gamma * Z.w'

/-- Membership $\boldsymbol{Z} \in \mathcal{Z}$ in the feasible set of valid PSD degree-3 SLC
decompositions. -/
@[expose] def IsValidSlc3 {n m : ℕ}
    (A B : Fin m → Fin n → Matrix.SymmFrobenius (Fin n))
    (Xi : Fin m → Matrix.SymmFrobenius (Fin n))
    (c d : Fin m → Fin n → Fin n → ℝ) (omega : Fin m → Fin n → ℝ)
    (mu nu : Fin m → Fin n → ℝ) (gamma s : Fin m → ℝ)
    (Z : SlcParams3 n) : Prop :=
  (∀ j, slcEqLhs3 (A j) (B j) (Xi j) (c j) (d j) (omega j) (mu j) (nu j) (gamma j) Z = s j) ∧
  (∀ i : Fin n, (Z.P i).toMatrix.PosSemidef) ∧
  (∀ i : Fin n, (Z.Q i).toMatrix.PosSemidef) ∧
  Z.P'.toMatrix.PosSemidef

/-- Strict Slater feasibility for $\mathcal{Z}$. -/
def IsStrictValidSlc3 {n m : ℕ}
    (A B : Fin m → Fin n → Matrix.SymmFrobenius (Fin n))
    (Xi : Fin m → Matrix.SymmFrobenius (Fin n))
    (c d : Fin m → Fin n → Fin n → ℝ) (omega : Fin m → Fin n → ℝ)
    (mu nu : Fin m → Fin n → ℝ) (gamma s : Fin m → ℝ)
    (Z : SlcParams3 n) : Prop :=
  (∀ j, slcEqLhs3 (A j) (B j) (Xi j) (c j) (d j) (omega j) (mu j) (nu j) (gamma j) Z = s j) ∧
  (∀ i : Fin n, (Z.P i).toMatrix.PosDef) ∧
  (∀ i : Fin n, (Z.Q i).toMatrix.PosDef) ∧
  Z.P'.toMatrix.PosDef

/-- Definitional expansion of `IsStrictValidSlc3`. -/
lemma IsStrictValidSlc3_def {n m : ℕ}
    (A B : Fin m → Fin n → Matrix.SymmFrobenius (Fin n))
    (Xi : Fin m → Matrix.SymmFrobenius (Fin n))
    (c d : Fin m → Fin n → Fin n → ℝ) (omega : Fin m → Fin n → ℝ)
    (mu nu : Fin m → Fin n → ℝ) (gamma s : Fin m → ℝ)
    (Z : SlcParams3 n) :
    IsStrictValidSlc3 A B Xi c d omega mu nu gamma s Z ↔
      (∀ j, slcEqLhs3 (A j) (B j) (Xi j) (c j) (d j) (omega j) (mu j) (nu j) (gamma j) Z = s j) ∧
      (∀ i : Fin n, (Z.P i).toMatrix.PosDef) ∧
      (∀ i : Fin n, (Z.Q i).toMatrix.PosDef) ∧ Z.P'.toMatrix.PosDef := Iff.rfl

/-- RPT relaxation objective $g_3(\boldsymbol{x}, \boldsymbol{U}, \boldsymbol{Z})$. -/
@[expose] noncomputable def rptObj3 {n : ℕ} (x : Fin n → ℝ) (U : Fin n → Fin n → ℝ)
    (Z : SlcParams3 n) : ℝ :=
  (∑ i : Fin n, ((x i)⁻¹ * dotProduct (U i) ((Z.P i).toMatrix *ᵥ U i) + dotProduct (U i) (Z.r i) +
    Z.w i * x i + (1 - x i)⁻¹ * dotProduct (x - U i) ((Z.Q i).toMatrix *ᵥ (x - U i)) +
    dotProduct (x - U i) (Z.f i) + (1 - x i) * Z.g i)) +
    dotProduct x (Z.P'.toMatrix *ᵥ x) + dotProduct x Z.r' + Z.w'

/-- Dual SDP feasibility system `(7a)–(7l)` for $(\boldsymbol{x}, \boldsymbol{U})$. -/
def IsDualFeasible3 {n m : ℕ}
    (A B : Fin m → Fin n → Matrix.SymmFrobenius (Fin n))
    (Xi : Fin m → Matrix.SymmFrobenius (Fin n))
    (c d : Fin m → Fin n → Fin n → ℝ) (omega : Fin m → Fin n → ℝ)
    (mu nu : Fin m → Fin n → ℝ) (gamma : Fin m → ℝ)
    (x : Fin n → ℝ) (U : Fin n → Fin n → ℝ)
    (Y R : Fin n → Matrix.SymmFrobenius (Fin n))
    (Y' : Matrix.SymmFrobenius (Fin n)) (lam : Fin m → ℝ) : Prop :=
  (∀ i, (-(Y i + ∑ j, lam j • A j i)).toMatrix.PosSemidef) ∧
  (∀ i, (-(R i + ∑ j, lam j • B j i)).toMatrix.PosSemidef) ∧
  (-(Y' + ∑ j, lam j • Xi j)).toMatrix.PosSemidef ∧
  (∀ i, U i + ∑ j, lam j • c j i = 0) ∧ (∀ i, (x - U i) + ∑ j, lam j • d j i = 0) ∧
  (x + ∑ j, lam j • omega j = 0) ∧ (∀ i, x i + ∑ j, lam j • mu j i = 0) ∧
  (∀ i, (1 - x i) + ∑ j, lam j • nu j i = 0) ∧ (1 + ∑ j, lam j * gamma j = 0) ∧
  (∀ i, (arrowBlock (Y i).toMatrix (U i) (x i)).PosSemidef) ∧
  (∀ i, (arrowBlock (R i).toMatrix (x - U i) (1 - x i)).PosSemidef) ∧
  (arrowBlock Y'.toMatrix x 1).PosSemidef

/-- Definitional expansion of `IsDualFeasible3`. -/
lemma IsDualFeasible3_def {n m : ℕ}
    (A B : Fin m → Fin n → Matrix.SymmFrobenius (Fin n))
    (Xi : Fin m → Matrix.SymmFrobenius (Fin n))
    (c d : Fin m → Fin n → Fin n → ℝ) (omega : Fin m → Fin n → ℝ)
    (mu nu : Fin m → Fin n → ℝ) (gamma : Fin m → ℝ)
    (x : Fin n → ℝ) (U : Fin n → Fin n → ℝ)
    (Y R : Fin n → Matrix.SymmFrobenius (Fin n))
    (Y' : Matrix.SymmFrobenius (Fin n)) (lam : Fin m → ℝ) :
    IsDualFeasible3 A B Xi c d omega mu nu gamma x U Y R Y' lam ↔
      (∀ i, (-(Y i + ∑ j, lam j • A j i)).toMatrix.PosSemidef) ∧
      (∀ i, (-(R i + ∑ j, lam j • B j i)).toMatrix.PosSemidef) ∧
      (-(Y' + ∑ j, lam j • Xi j)).toMatrix.PosSemidef ∧
      (∀ i, U i + ∑ j, lam j • c j i = 0) ∧ (∀ i, (x - U i) + ∑ j, lam j • d j i = 0) ∧
      (x + ∑ j, lam j • omega j = 0) ∧ (∀ i, x i + ∑ j, lam j • mu j i = 0) ∧
      (∀ i, (1 - x i) + ∑ j, lam j • nu j i = 0) ∧ (1 + ∑ j, lam j * gamma j = 0) ∧
      (∀ i, (arrowBlock (Y i).toMatrix (U i) (x i)).PosSemidef) ∧
      (∀ i, (arrowBlock (R i).toMatrix (x - U i) (1 - x i)).PosSemidef) ∧
      (arrowBlock Y'.toMatrix x 1).PosSemidef := Iff.rfl

/-- Inner worst-case RPT value $\sup_{\boldsymbol{Z} \in \mathcal{Z}}
g_3(\boldsymbol{x}, \boldsymbol{U}, \boldsymbol{Z})$. -/
@[expose] noncomputable def innerMax3 {n m : ℕ}
    (A B : Fin m → Fin n → Matrix.SymmFrobenius (Fin n))
    (Xi : Fin m → Matrix.SymmFrobenius (Fin n))
    (c d : Fin m → Fin n → Fin n → ℝ) (omega : Fin m → Fin n → ℝ)
    (mu nu : Fin m → Fin n → ℝ) (gamma s : Fin m → ℝ)
    (x : Fin n → ℝ) (U : Fin n → Fin n → ℝ) : ℝ :=
  sSup {rptObj3 x U Z | (Z : SlcParams3 n) (_ : IsValidSlc3 A B Xi c d omega mu nu gamma s Z)}

/-- Optimality of $(\boldsymbol{x}, \boldsymbol{U}) \in \overline{\mathcal{X}}$ for the
minimax problem `\eqref{eq:minmaxproblem_degree3}`. -/
@[expose] def IsMinimaxOptimal3 {n m : ℕ}
    (Xbar : Set ((Fin n → ℝ) × (Fin n → Fin n → ℝ)))
    (A B : Fin m → Fin n → Matrix.SymmFrobenius (Fin n))
    (Xi : Fin m → Matrix.SymmFrobenius (Fin n))
    (c d : Fin m → Fin n → Fin n → ℝ) (omega : Fin m → Fin n → ℝ)
    (mu nu : Fin m → Fin n → ℝ) (gamma s : Fin m → ℝ)
    (x : Fin n → ℝ) (U : Fin n → Fin n → ℝ) : Prop :=
  (x, U) ∈ Xbar ∧ ∀ x' U', (x', U') ∈ Xbar →
    innerMax3 A B Xi c d omega mu nu gamma s x U ≤ innerMax3 A B Xi c d omega mu nu gamma s x' U'

/-- Optimality of $(\boldsymbol{x}, \boldsymbol{U}, \boldsymbol{Y}, \boldsymbol{R},
\boldsymbol{Y}^{n+1}, \boldsymbol{\lambda})$ for the joint SDP `(7a)–(7m)`. -/
@[expose] def IsSdpOptimal3 {n m : ℕ}
    (Xbar : Set ((Fin n → ℝ) × (Fin n → Fin n → ℝ)))
    (A B : Fin m → Fin n → Matrix.SymmFrobenius (Fin n))
    (Xi : Fin m → Matrix.SymmFrobenius (Fin n))
    (c d : Fin m → Fin n → Fin n → ℝ) (omega : Fin m → Fin n → ℝ)
    (mu nu : Fin m → Fin n → ℝ) (gamma s : Fin m → ℝ)
    (x : Fin n → ℝ) (U : Fin n → Fin n → ℝ)
    (Y R : Fin n → Matrix.SymmFrobenius (Fin n))
    (Y' : Matrix.SymmFrobenius (Fin n)) (lam : Fin m → ℝ) : Prop :=
  (x, U) ∈ Xbar ∧ IsDualFeasible3 A B Xi c d omega mu nu gamma x U Y R Y' lam ∧
  ∀ x' U' Y₀ R₀ Y'₀ lam₀, (x', U') ∈ Xbar →
    IsDualFeasible3 A B Xi c d omega mu nu gamma x' U' Y₀ R₀ Y'₀ lam₀ →
    -∑ j : Fin m, lam j * s j ≤ -∑ j : Fin m, lam₀ j * s j

private noncomputable def symmOuter {n : ℕ} (u : Fin n → ℝ) : Matrix.SymmFrobenius (Fin n) :=
  Matrix.SymmFrobenius.ofIsSymm (Matrix.vecMulVec u u)
    (by ext i j; simp [Matrix.vecMulVec_apply]; ring)

private lemma toMatrix_symmOuter {n : ℕ} (u : Fin n → ℝ) :
    (symmOuter u).toMatrix = Matrix.vecMulVec u u := Matrix.SymmFrobenius.toMatrix_ofIsSymm _ _

private lemma inner_symmOuter_eq {n : ℕ} (u : Fin n → ℝ) (P : Matrix.SymmFrobenius (Fin n)) :
    inner ℝ (symmOuter u) P = dotProduct u (P.toMatrix *ᵥ u) := by
  rw [Matrix.SymmFrobenius.inner_eq_trace_mul, toMatrix_symmOuter]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hsym : P.toMatrix j i = P.toMatrix i j := congrFun (congrFun P.isSymm_toMatrix i) j
  rw [hsym]; ring

private lemma arrow_lmi_elim_iff {n m : ℕ}
    (A : Fin m → Matrix.SymmFrobenius (Fin n)) (lam : Fin m → ℝ)
    (u : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t) (hu0 : t = 0 → u = 0) :
    (∃ Y : Matrix.SymmFrobenius (Fin n),
      (-(Y + ∑ j : Fin m, lam j • A j)).toMatrix.PosSemidef ∧
      (arrowBlock Y.toMatrix u t).PosSemidef) ↔
    (-(t⁻¹ • symmOuter u + ∑ j : Fin m, lam j • A j)).toMatrix.PosSemidef := by
  have hnegSymm : (-(t⁻¹ • symmOuter u + ∑ j : Fin m, lam j • A j)).toMatrix.IsSymm :=
    (-(t⁻¹ • symmOuter u + ∑ j : Fin m, lam j • A j)).isSymm_toMatrix
  constructor
  · rintro ⟨Y, hYA, hArr⟩
    rw [hnegSymm.posSemidef_iff_forall_trace_mul_nonneg]
    intro P hP
    have h1 : 0 ≤ (P * (Y.toMatrix - t⁻¹ • Matrix.vecMulVec u u)).trace :=
      (arrowBlock_posSemidef_iff_forall_trace_nonneg Y.isSymm_toMatrix ht hu0).mp hArr P hP
    have h2 : 0 ≤ (P * (-(Y + ∑ j : Fin m, lam j • A j)).toMatrix).trace :=
      hP.trace_mul_nonneg hYA
    have hsum : (P * (Y.toMatrix - t⁻¹ • Matrix.vecMulVec u u)).trace +
        (P * (-(Y + ∑ j : Fin m, lam j • A j)).toMatrix).trace =
        (P * (-(t⁻¹ • symmOuter u + ∑ j : Fin m, lam j • A j)).toMatrix).trace := by
      rw [← Matrix.trace_add, ← Matrix.mul_add]
      congr 2; simp only [map_neg, map_add, map_smul, toMatrix_symmOuter]; abel_nf
    rw [Matrix.trace_mul_comm P _, Matrix.trace_mul_comm P _, Matrix.trace_mul_comm P _] at hsum
    rw [Matrix.trace_mul_comm P _] at h1 h2
    linarith
  · intro hpsd
    refine ⟨-∑ j : Fin m, lam j • A j, by simp [Matrix.PosSemidef.zero], ?_⟩
    rw [arrowBlock_posSemidef_iff_forall_trace_nonneg
      (-∑ j : Fin m, lam j • A j).isSymm_toMatrix ht hu0]
    intro P hP
    convert hP.trace_mul_nonneg hpsd using 2
    simp only [map_neg, map_add, map_smul, toMatrix_symmOuter]; abel_nf

private def piCone {ι : Type*} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : ι → ProperCone ℝ H) : ProperCone ℝ (PiLp 2 (fun _ : ι ↦ H)) where
  carrier := {x | ∀ i, x.ofLp i ∈ K i}
  add_mem' ha hb i := (K i).add_mem (ha i) (hb i)
  zero_mem' i := (K i).zero_mem
  smul_mem' c _ ha i := (K i).smul_mem (ha i) c.2
  isClosed' := by
    have heq : {x : PiLp 2 (fun _ : ι ↦ H) | ∀ i, x.ofLp i ∈ K i} =
        ⋂ i : ι, (fun x : PiLp 2 (fun _ : ι ↦ H) ↦ x.ofLp i) ⁻¹' (K i : Set H) := by ext x; simp
    rw [heq]
    exact isClosed_iInter fun i ↦
      (K i).isClosed.preimage ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _))

private lemma mem_piCone_iff {ι : Type*} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K : ι → ProperCone ℝ H} {x : PiLp 2 (fun _ : ι ↦ H)} :
    x ∈ piCone K ↔ ∀ i, x.ofLp i ∈ K i := .rfl

private lemma mem_interior_piCone_iff {ι : Type*} [Finite ι] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K : ι → ProperCone ℝ H} {x : PiLp 2 (fun _ : ι ↦ H)} :
    x ∈ interior (piCone K : Set (PiLp 2 (fun _ : ι ↦ H))) ↔
      ∀ i, x.ofLp i ∈ interior (K i : Set H) := by
  let e : PiLp 2 (fun _ : ι ↦ H) ≃ₜ (∀ i : ι, H) := PiLp.homeomorph 2 (fun _ : ι ↦ H)
  have hpre : (piCone K : Set (PiLp 2 (fun _ : ι ↦ H))) =
      e ⁻¹' Set.pi Set.univ (fun i ↦ (K i : Set H)) := by
    ext z; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, e,
      PiLp.homeomorph]; exact Iff.rfl
  rw [hpre, ← e.preimage_interior, Set.mem_preimage, interior_pi_set Set.finite_univ]
  simp [e, PiLp.homeomorph]

private lemma innerDual_piCone {ι : Type*} [Fintype ι] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (K : ι → ProperCone ℝ H) :
    ProperCone.innerDual (piCone K : Set (PiLp 2 (fun _ : ι ↦ H))) =
      piCone (fun i ↦ ProperCone.innerDual (K i : Set H)) := by
  classical
  ext y
  simp only [ProperCone.mem_innerDual, SetLike.mem_coe, mem_piCone_iff]
  refine ⟨fun h i x hx ↦ ?_, fun h w hw ↦ ?_⟩
  · have h₀ := h (x := WithLp.toLp 2 (Pi.single (M := fun _ : ι ↦ H) i x)) fun j ↦ by
      by_cases hji : j = i
      · subst hji; simpa using hx
      · change Pi.single (M := fun _ : ι ↦ H) i x j ∈ K j
        simp [hji]
    rw [PiLp.inner_apply, Finset.sum_eq_single i] at h₀
    · simpa using h₀
    · intro j _ hji; simp [hji]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  · change 0 ≤ inner ℝ w y
    rw [PiLp.inner_apply]
    exact Finset.sum_nonneg fun i _ ↦ h i (hw i)

private abbrev SymmBlk (n : ℕ) := PiLp 2 (fun _ : Fin n ↦ Matrix.SymmFrobenius (Fin n))
private abbrev VecBlk (n : ℕ) := PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin n))
private abbrev ScalBlk (n : ℕ) := PiLp 2 (fun _ : Fin n ↦ ℝ)
private abbrev UnconSpace3 (n : ℕ) :=
  WithLp 2 (WithLp 2 (VecBlk n × VecBlk n) ×
    WithLp 2 (WithLp 2 (ScalBlk n × ScalBlk n) × WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ)))
private abbrev SlcSpace3 (n : ℕ) :=
  WithLp 2 (WithLp 2 (WithLp 2 (SymmBlk n × SymmBlk n) × Matrix.SymmFrobenius (Fin n)) ×
    UnconSpace3 n)

private noncomputable def slcCone3 (n : ℕ) : ProperCone ℝ (SlcSpace3 n) :=
  let psdBlk : ProperCone ℝ (SymmBlk n) := piCone fun _ ↦ ProperCone.psdCone (Fin n)
  ((psdBlk.prodLp psdBlk).prodLp (ProperCone.psdCone (Fin n))).prodLp
    (⊤ : ProperCone ℝ (UnconSpace3 n))

private noncomputable def toSlcSpace3 {n : ℕ} (Z : SlcParams3 n) : SlcSpace3 n :=
  WithLp.toLp 2 (WithLp.toLp 2 (WithLp.toLp 2
      ((WithLp.equiv 2 (Fin n → Matrix.SymmFrobenius (Fin n))).symm Z.P,
       (WithLp.equiv 2 (Fin n → Matrix.SymmFrobenius (Fin n))).symm Z.Q), Z.P'),
    WithLp.toLp 2 (WithLp.toLp 2
      ((WithLp.equiv 2 (Fin n → EuclideanSpace ℝ (Fin n))).symm
        (fun i ↦ (WithLp.equiv 2 (Fin n → ℝ)).symm (Z.r i)),
       (WithLp.equiv 2 (Fin n → EuclideanSpace ℝ (Fin n))).symm
        (fun i ↦ (WithLp.equiv 2 (Fin n → ℝ)).symm (Z.f i))),
      WithLp.toLp 2 (WithLp.toLp 2
        ((WithLp.equiv 2 (Fin n → ℝ)).symm Z.w, (WithLp.equiv 2 (Fin n → ℝ)).symm Z.g),
        WithLp.toLp 2 ((WithLp.equiv 2 (Fin n → ℝ)).symm Z.r', Z.w'))))

private def ofSlcSpace3 {n : ℕ} (z : SlcSpace3 n) : SlcParams3 n where
  P i := z.fst.fst.fst.ofLp i
  Q i := z.fst.fst.snd.ofLp i
  r i k := (z.snd.fst.fst.ofLp i).ofLp k
  f i k := (z.snd.fst.snd.ofLp i).ofLp k
  w i := z.snd.snd.fst.fst.ofLp i
  g i := z.snd.snd.fst.snd.ofLp i
  P' := z.fst.snd
  r' k := z.snd.snd.snd.fst.ofLp k
  w' := z.snd.snd.snd.snd

private lemma ofSlcSpace3_toSlcSpace3 {n : ℕ} (Z : SlcParams3 n) :
    ofSlcSpace3 (toSlcSpace3 Z) = Z := by ext <;> rfl

private lemma ofSlcSpace3_add {n : ℕ} (z₁ z₂ : SlcSpace3 n) :
    ofSlcSpace3 (z₁ + z₂) =
      { P := fun i ↦ (ofSlcSpace3 z₁).P i + (ofSlcSpace3 z₂).P i
        Q := fun i ↦ (ofSlcSpace3 z₁).Q i + (ofSlcSpace3 z₂).Q i
        r := fun i ↦ (ofSlcSpace3 z₁).r i + (ofSlcSpace3 z₂).r i
        f := fun i ↦ (ofSlcSpace3 z₁).f i + (ofSlcSpace3 z₂).f i
        w := fun i ↦ (ofSlcSpace3 z₁).w i + (ofSlcSpace3 z₂).w i
        g := fun i ↦ (ofSlcSpace3 z₁).g i + (ofSlcSpace3 z₂).g i
        P' := (ofSlcSpace3 z₁).P' + (ofSlcSpace3 z₂).P'
        r' := (ofSlcSpace3 z₁).r' + (ofSlcSpace3 z₂).r'
        w' := (ofSlcSpace3 z₁).w' + (ofSlcSpace3 z₂).w' } := by ext <;> rfl

private lemma ofSlcSpace3_smul {n : ℕ} (r : ℝ) (z : SlcSpace3 n) :
    ofSlcSpace3 (r • z) =
      { P := fun i ↦ r • (ofSlcSpace3 z).P i, Q := fun i ↦ r • (ofSlcSpace3 z).Q i
        r := fun i ↦ r • (ofSlcSpace3 z).r i, f := fun i ↦ r • (ofSlcSpace3 z).f i
        w := fun i ↦ r • (ofSlcSpace3 z).w i, g := fun i ↦ r • (ofSlcSpace3 z).g i
        P' := r • (ofSlcSpace3 z).P', r' := r • (ofSlcSpace3 z).r'
        w' := r * (ofSlcSpace3 z).w' } := by ext <;> rfl

private lemma ofSlcSpace3_add_sum_smul {n m : ℕ} (z₀ : SlcSpace3 n)
    (lam : Fin m → ℝ) (z : Fin m → SlcSpace3 n) :
    ofSlcSpace3 (z₀ + ∑ j : Fin m, lam j • z j) =
      { P := fun i ↦ (ofSlcSpace3 z₀).P i + ∑ j : Fin m, lam j • (ofSlcSpace3 (z j)).P i
        Q := fun i ↦ (ofSlcSpace3 z₀).Q i + ∑ j : Fin m, lam j • (ofSlcSpace3 (z j)).Q i
        r := fun i ↦ (ofSlcSpace3 z₀).r i + ∑ j : Fin m, lam j • (ofSlcSpace3 (z j)).r i
        f := fun i ↦ (ofSlcSpace3 z₀).f i + ∑ j : Fin m, lam j • (ofSlcSpace3 (z j)).f i
        w := fun i ↦ (ofSlcSpace3 z₀).w i + ∑ j : Fin m, lam j • (ofSlcSpace3 (z j)).w i
        g := fun i ↦ (ofSlcSpace3 z₀).g i + ∑ j : Fin m, lam j • (ofSlcSpace3 (z j)).g i
        P' := (ofSlcSpace3 z₀).P' + ∑ j : Fin m, lam j • (ofSlcSpace3 (z j)).P'
        r' := (ofSlcSpace3 z₀).r' + ∑ j : Fin m, lam j • (ofSlcSpace3 (z j)).r'
        w' := (ofSlcSpace3 z₀).w' + ∑ j : Fin m, lam j * (ofSlcSpace3 (z j)).w' } := by
  suffices hsum : ∀ s : Finset (Fin m), ofSlcSpace3 (∑ j ∈ s, lam j • z j) =
      { P := fun i ↦ ∑ j ∈ s, lam j • (ofSlcSpace3 (z j)).P i
        Q := fun i ↦ ∑ j ∈ s, lam j • (ofSlcSpace3 (z j)).Q i
        r := fun i ↦ ∑ j ∈ s, lam j • (ofSlcSpace3 (z j)).r i
        f := fun i ↦ ∑ j ∈ s, lam j • (ofSlcSpace3 (z j)).f i
        w := fun i ↦ ∑ j ∈ s, lam j • (ofSlcSpace3 (z j)).w i
        g := fun i ↦ ∑ j ∈ s, lam j • (ofSlcSpace3 (z j)).g i
        P' := ∑ j ∈ s, lam j • (ofSlcSpace3 (z j)).P'
        r' := ∑ j ∈ s, lam j • (ofSlcSpace3 (z j)).r'
        w' := ∑ j ∈ s, lam j * (ofSlcSpace3 (z j)).w' } by
    rw [ofSlcSpace3_add, hsum Finset.univ]
  intro s; induction s using Finset.induction_on with
  | empty => ext <;> rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ofSlcSpace3_add, ofSlcSpace3_smul, ih]
    ext <;> simp [Finset.sum_insert ha, smul_eq_mul]

private lemma inner_slcSpace3_eq {n : ℕ} (z₁ z₂ : SlcSpace3 n) :
    inner ℝ z₁ z₂ =
      (∑ i : Fin n,
        (inner ℝ ((ofSlcSpace3 z₁).P i) ((ofSlcSpace3 z₂).P i) +
          inner ℝ ((ofSlcSpace3 z₁).Q i) ((ofSlcSpace3 z₂).Q i) +
          dotProduct ((ofSlcSpace3 z₁).r i) ((ofSlcSpace3 z₂).r i) +
          dotProduct ((ofSlcSpace3 z₁).f i) ((ofSlcSpace3 z₂).f i) +
          (ofSlcSpace3 z₁).w i * (ofSlcSpace3 z₂).w i +
          (ofSlcSpace3 z₁).g i * (ofSlcSpace3 z₂).g i)) +
        inner ℝ (ofSlcSpace3 z₁).P' (ofSlcSpace3 z₂).P' +
        dotProduct (ofSlcSpace3 z₁).r' (ofSlcSpace3 z₂).r' +
        (ofSlcSpace3 z₁).w' * (ofSlcSpace3 z₂).w' := by
  have hcomm : ∀ (a b : Fin n → ℝ), (∑ k : Fin n, b k * a k) = ∑ k : Fin n, a k * b k :=
    fun a b ↦ Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  simp only [WithLp.prod_inner_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    WithLp.fst, WithLp.snd, dotProduct, ofSlcSpace3, hcomm, Finset.sum_add_distrib]; ring

private lemma mem_slcCone3_iff {n : ℕ} (z : SlcSpace3 n) :
    z ∈ slcCone3 n ↔
      (∀ i : Fin n, ((ofSlcSpace3 z).P i).toMatrix.PosSemidef) ∧
      (∀ i : Fin n, ((ofSlcSpace3 z).Q i).toMatrix.PosSemidef) ∧
      (ofSlcSpace3 z).P'.toMatrix.PosSemidef := by
  simp only [slcCone3, ProperCone.mem_prodLp_iff, mem_piCone_iff, ProperCone.mem_psdCone_iff,
    ClosedSubmodule.mem_top, and_true, and_assoc, ofSlcSpace3]

private lemma mem_interior_slcCone3_iff {n : ℕ} (z : SlcSpace3 n) :
    z ∈ interior (slcCone3 n : Set (SlcSpace3 n)) ↔
      (∀ i : Fin n, ((ofSlcSpace3 z).P i).toMatrix.PosDef) ∧
      (∀ i : Fin n, ((ofSlcSpace3 z).Q i).toMatrix.PosDef) ∧
      (ofSlcSpace3 z).P'.toMatrix.PosDef := by
  simp only [slcCone3, ProperCone.mem_interior_prodLp_iff, mem_interior_piCone_iff,
    ProperCone.mem_interior_psdCone_iff, ClosedSubmodule.coe_top, interior_univ, Set.mem_univ,
    and_true, and_assoc, ofSlcSpace3]

private lemma mem_polar_slcCone3_iff {n : ℕ} (z : SlcSpace3 n) :
    z ∈ ProperCone.polar (slcCone3 n) ↔
      (∀ i : Fin n, (-((ofSlcSpace3 z).P i)).toMatrix.PosSemidef) ∧
      (∀ i : Fin n, (-((ofSlcSpace3 z).Q i)).toMatrix.PosSemidef) ∧
      (-((ofSlcSpace3 z).P')).toMatrix.PosSemidef ∧
      (∀ i : Fin n, (ofSlcSpace3 z).r i = 0) ∧
      (∀ i : Fin n, (ofSlcSpace3 z).f i = 0) ∧
      (ofSlcSpace3 z).r' = 0 ∧
      (∀ i : Fin n, (ofSlcSpace3 z).w i = 0) ∧
      (∀ i : Fin n, (ofSlcSpace3 z).g i = 0) ∧
      (ofSlcSpace3 z).w' = 0 := by
  rw [ProperCone.mem_polar_iff_neg_mem_innerDual]
  simp only [slcCone3, ProperCone.innerDual_prodLp, ProperCone.mem_prodLp_iff, innerDual_piCone,
    mem_piCone_iff, ProperCone.innerDual_psdCone, ProperCone.mem_psdCone_iff,
    innerDual_top_eq_bot, ProperCone.mem_bot]
  have hsnd : -WithLp.snd z = 0 ↔
      (∀ i : Fin n, (ofSlcSpace3 z).r i = 0) ∧ (∀ i : Fin n, (ofSlcSpace3 z).f i = 0) ∧
      (ofSlcSpace3 z).r' = 0 ∧ (∀ i : Fin n, (ofSlcSpace3 z).w i = 0) ∧
      (∀ i : Fin n, (ofSlcSpace3 z).g i = 0) ∧ (ofSlcSpace3 z).w' = 0 := by
    rw [neg_eq_zero]
    refine ⟨fun h ↦ ?_, fun ⟨hr, hf, hr', hw, hg, hw'⟩ ↦ ?_⟩
    · refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_, fun i ↦ ?_, fun i ↦ ?_, ?_⟩
      · ext k; exact congrFun (congrArg (fun u : UnconSpace3 n ↦ (u.fst.fst.ofLp i).ofLp) h) k
      · ext k; exact congrFun (congrArg (fun u : UnconSpace3 n ↦ (u.fst.snd.ofLp i).ofLp) h) k
      · ext k; exact congrFun (congrArg (fun u : UnconSpace3 n ↦ u.snd.snd.fst.ofLp) h) k
      · exact congrArg (fun u : UnconSpace3 n ↦ u.snd.fst.fst.ofLp i) h
      · exact congrArg (fun u : UnconSpace3 n ↦ u.snd.fst.snd.ofLp i) h
      · exact congrArg (fun u : UnconSpace3 n ↦ u.snd.snd.snd) h
    · apply WithLp.ofLp_injective (p := 2); ext1
      · apply WithLp.ofLp_injective (p := 2); ext1
        · apply WithLp.ofLp_injective (p := 2); ext i k; exact congrFun (hr i) k
        · apply WithLp.ofLp_injective (p := 2); ext i k; exact congrFun (hf i) k
      · apply WithLp.ofLp_injective (p := 2); ext1
        · apply WithLp.ofLp_injective (p := 2); ext1
          · apply WithLp.ofLp_injective (p := 2); ext i; exact hw i
          · apply WithLp.ofLp_injective (p := 2); ext i; exact hg i
        · apply WithLp.ofLp_injective (p := 2); ext1
          · apply WithLp.ofLp_injective (p := 2); ext k; exact congrFun hr' k
          · exact hw'
  simp only [WithLp.neg_fst, ofSlcSpace3]; tauto

/-- **Inner conic strong duality (`\label{thm:reformulation_degree3}`)**:
for every $(\boldsymbol{x}, \boldsymbol{U})$ satisfying the box and boundary conditions
$0 \le x_i \le 1$, $x_i = 0 \implies \boldsymbol{U}_i = \boldsymbol{0}$, and
$x_i = 1 \implies \boldsymbol{U}_i = \boldsymbol{x}$, under primal Slater strict feasibility
of $\mathcal{Z}$ and dual feasibility, the worst-case RPT objective over $\mathcal{Z}$ equals the
dual SDP infimum over `(7a)–(7l)`. -/
theorem inner_max_eq_sdp_dual_degree3 {n m : ℕ}
    (A B : Fin m → Fin n → Matrix.SymmFrobenius (Fin n))
    (Xi : Fin m → Matrix.SymmFrobenius (Fin n))
    (c d : Fin m → Fin n → Fin n → ℝ) (omega : Fin m → Fin n → ℝ)
    (mu nu : Fin m → Fin n → ℝ) (gamma s : Fin m → ℝ)
    (x : Fin n → ℝ) (U : Fin n → Fin n → ℝ)
    (hbox : ∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 1 ∧ (x i = 0 → U i = 0) ∧ (x i = 1 → U i = x))
    (hSlater : ∃ Z : SlcParams3 n, IsStrictValidSlc3 A B Xi c d omega mu nu gamma s Z)
    (hDualFeas : ∃ Y R Y' lam, IsDualFeasible3 A B Xi c d omega mu nu gamma x U Y R Y' lam) :
    ∃ YStar RStar Y'Star lamStar,
      IsDualFeasible3 A B Xi c d omega mu nu gamma x U YStar RStar Y'Star lamStar ∧
      innerMax3 A B Xi c d omega mu nu gamma s x U = -∑ j : Fin m, lamStar j * s j ∧
      sInf {-∑ j : Fin m, lam j * s j | (Y) (R) (Y') (lam)
        (_ : IsDualFeasible3 A B Xi c d omega mu nu gamma x U Y R Y' lam)} =
        -∑ j : Fin m, lamStar j * s j := by
  let A_lin : SlcSpace3 n →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    { toFun z := (WithLp.equiv 2 (Fin m → ℝ)).symm fun j ↦
        slcEqLhs3 (A j) (B j) (Xi j) (c j) (d j) (omega j) (mu j) (nu j) (gamma j) (ofSlcSpace3 z)
      map_add' z₁ z₂ := by
        apply (WithLp.equiv 2 (Fin m → ℝ)).injective; ext j
        change slcEqLhs3 (A j) (B j) (Xi j) (c j) (d j) (omega j) (mu j) (nu j) (gamma j)
            (ofSlcSpace3 (z₁ + z₂)) =
          slcEqLhs3 (A j) (B j) (Xi j) (c j) (d j) (omega j) (mu j) (nu j) (gamma j)
            (ofSlcSpace3 z₁) +
          slcEqLhs3 (A j) (B j) (Xi j) (c j) (d j) (omega j) (mu j) (nu j) (gamma j)
            (ofSlcSpace3 z₂)
        simp only [ofSlcSpace3_add, slcEqLhs3, inner_add_right, dotProduct_add, mul_add,
          Finset.sum_add_distrib]; ring
      map_smul' r z := by
        apply (WithLp.equiv 2 (Fin m → ℝ)).injective; ext j
        change slcEqLhs3 (A j) (B j) (Xi j) (c j) (d j) (omega j) (mu j) (nu j) (gamma j)
            (ofSlcSpace3 (r • z)) =
          r * slcEqLhs3 (A j) (B j) (Xi j) (c j) (d j) (omega j) (mu j) (nu j) (gamma j)
            (ofSlcSpace3 z)
        simp only [ofSlcSpace3_smul, slcEqLhs3, inner_smul_right, dotProduct_smul, smul_eq_mul,
          mul_add, Finset.mul_sum, mul_left_comm] }
  let Aop : SlcSpace3 n →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    { toLinearMap := A_lin, cont := LinearMap.continuous_of_finiteDimensional A_lin }
  let bop : EuclideanSpace ℝ (Fin m) := (WithLp.equiv 2 (Fin m → ℝ)).symm s
  let Zc : SlcParams3 n :=
    { P := fun i ↦ (x i)⁻¹ • symmOuter (U i), Q := fun i ↦ (1 - x i)⁻¹ • symmOuter (x - U i)
      r := U, f := fun i ↦ x - U i, w := x, g := fun i ↦ 1 - x i
      P' := symmOuter x, r' := x, w' := 1 }
  let cop : SlcSpace3 n := toSlcSpace3 Zc
  have hobj_eq : ∀ z : SlcSpace3 n, inner ℝ cop z = rptObj3 x U (ofSlcSpace3 z) := by
    intro z; rw [inner_slcSpace3_eq]
    simp only [cop, ofSlcSpace3_toSlcSpace3, Zc, rptObj3, inner_smul_left, RCLike.conj_to_real,
      inner_symmOuter_eq, one_mul]
    congr 3; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hadj_j : ∀ (j : Fin m) (z : SlcSpace3 n),
      inner ℝ (Aop.adjoint (EuclideanSpace.single j 1)) z =
        slcEqLhs3 (A j) (B j) (Xi j) (c j) (d j) (omega j) (mu j) (nu j) (gamma j)
          (ofSlcSpace3 z) := by
    intro j z; rw [ContinuousLinearMap.adjoint_inner_left]
    simp only [Aop, A_lin, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, EuclideanSpace.single]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  have hadj_of : ∀ j : Fin m, ofSlcSpace3 (Aop.adjoint (EuclideanSpace.single j 1)) =
      { P := A j, Q := B j, r := c j, f := d j, w := mu j, g := nu j,
        P' := Xi j, r' := omega j, w' := gamma j } := by
    intro j
    let Zj : SlcParams3 n :=
      { P := A j, Q := B j, r := c j, f := d j, w := mu j, g := nu j,
        P' := Xi j, r' := omega j, w' := gamma j }
    have heq : Aop.adjoint (EuclideanSpace.single j 1) = toSlcSpace3 Zj :=
      ext_inner_right ℝ fun z ↦ by rw [hadj_j, inner_slcSpace3_eq, ofSlcSpace3_toSlcSpace3]; rfl
    rw [heq, ofSlcSpace3_toSlcSpace3]
  have hPolarIff : ∀ lam : Fin m → ℝ,
      (cop + ∑ j : Fin m, lam j • Aop.adjoint (EuclideanSpace.single j 1) ∈
        ProperCone.polar (slcCone3 n)) ↔
      ∃ Y R Y', IsDualFeasible3 A B Xi c d omega mu nu gamma x U Y R Y' lam := by
    intro lam; rw [mem_polar_slcCone3_iff]
    have hsum := ofSlcSpace3_add_sum_smul cop lam
      (fun j ↦ Aop.adjoint (EuclideanSpace.single j 1))
    simp only [cop, ofSlcSpace3_toSlcSpace3, hadj_of] at hsum
    rw [hsum]; dsimp [Zc]
    have hP_iff : (∀ i : Fin n,
        (-((x i)⁻¹ • symmOuter (U i) + ∑ j : Fin m, lam j • A j i)).toMatrix.PosSemidef) ↔
        ∃ Y : Fin n → Matrix.SymmFrobenius (Fin n),
          (∀ i, (-(Y i + ∑ j : Fin m, lam j • A j i)).toMatrix.PosSemidef) ∧
          (∀ i, (arrowBlock (Y i).toMatrix (U i) (x i)).PosSemidef) := by
      refine ⟨fun h ↦ ?_, fun ⟨Y, h1, h2⟩ i ↦ ?_⟩
      · choose Y hY using fun i ↦
          (arrow_lmi_elim_iff (fun j ↦ A j i) lam (U i) (hbox i).1 (hbox i).2.2.1).mpr (h i)
        exact ⟨Y, fun i ↦ (hY i).1, fun i ↦ (hY i).2⟩
      · exact (arrow_lmi_elim_iff (fun j ↦ A j i) lam (U i) (hbox i).1 (hbox i).2.2.1).mp
          ⟨Y i, h1 i, h2 i⟩
    have hQ_iff : (∀ i : Fin n,
        (-((1 - x i)⁻¹ • symmOuter (x - U i) + ∑ j : Fin m, lam j • B j i)).toMatrix.PosSemidef) ↔
        ∃ R : Fin n → Matrix.SymmFrobenius (Fin n),
          (∀ i, (-(R i + ∑ j : Fin m, lam j • B j i)).toMatrix.PosSemidef) ∧
          (∀ i, (arrowBlock (R i).toMatrix (x - U i) (1 - x i)).PosSemidef) := by
      refine ⟨fun h ↦ ?_, fun ⟨R, h1, h2⟩ i ↦ ?_⟩
      · choose R hR using fun i ↦ (arrow_lmi_elim_iff (fun j ↦ B j i) lam (x - U i)
          (sub_nonneg.mpr (hbox i).2.1)
          (fun h1 ↦ sub_eq_zero.mpr ((hbox i).2.2.2 (sub_eq_zero.mp h1).symm).symm)).mpr (h i)
        exact ⟨R, fun i ↦ (hR i).1, fun i ↦ (hR i).2⟩
      · exact (arrow_lmi_elim_iff (fun j ↦ B j i) lam (x - U i) (sub_nonneg.mpr (hbox i).2.1)
          (fun h1 ↦ sub_eq_zero.mpr ((hbox i).2.2.2 (sub_eq_zero.mp h1).symm).symm)).mp
          ⟨R i, h1 i, h2 i⟩
    have hP'_iff : (-(symmOuter x + ∑ j : Fin m, lam j • Xi j)).toMatrix.PosSemidef ↔
        ∃ Y' : Matrix.SymmFrobenius (Fin n),
          (-(Y' + ∑ j : Fin m, lam j • Xi j)).toMatrix.PosSemidef ∧
          (arrowBlock Y'.toMatrix x 1).PosSemidef := by
      have h1 : (-(symmOuter x + ∑ j : Fin m, lam j • Xi j)) =
          -((1 : ℝ)⁻¹ • symmOuter x + ∑ j : Fin m, lam j • Xi j) := by simp
      rw [h1]; exact (arrow_lmi_elim_iff Xi lam x zero_le_one (fun h ↦ absurd h one_ne_zero)).symm
    rw [hP_iff, hQ_iff, hP'_iff]
    constructor
    · rintro ⟨⟨Y, hYA, hYArr⟩, ⟨R, hRB, hRArr⟩, ⟨Y', hY'Xi, hY'Arr⟩,
        hcd, hdd, hom, hmu, hnu, hgam⟩
      exact ⟨Y, R, Y', hYA, hRB, hY'Xi, hcd, hdd, hom, hmu, hnu, hgam, hYArr, hRArr, hY'Arr⟩
    · rintro ⟨Y, R, Y', hYA, hRB, hY'Xi, hcd, hdd, hom, hmu, hnu, hgam, hYArr, hRArr, hY'Arr⟩
      exact ⟨⟨Y, hYA, hYArr⟩, ⟨R, hRB, hRArr⟩, ⟨Y', hY'Xi, hY'Arr⟩,
        hcd, hdd, hom, hmu, hnu, hgam⟩
  have hConeSlater : (slcCone3 n).HasPrimalSlater Aop bop := by
    obtain ⟨Z₀, hZ₀eq, hZ₀P, hZ₀Q, hZ₀P'⟩ := hSlater
    refine ⟨toSlcSpace3 Z₀, ?_, ?_⟩
    · rw [mem_interior_slcCone3_iff, ofSlcSpace3_toSlcSpace3]; exact ⟨hZ₀P, hZ₀Q, hZ₀P'⟩
    · apply (WithLp.equiv 2 (Fin m → ℝ)).injective; ext j
      simp [Aop, A_lin, bop, ofSlcSpace3_toSlcSpace3, hZ₀eq j]
  have hConeDualNonempty : ∃ lam : Fin m → ℝ,
      cop + ∑ j : Fin m, lam j • Aop.adjoint (EuclideanSpace.single j 1) ∈
        ProperCone.polar (slcCone3 n) := by
    obtain ⟨Y₀, R₀, Y'₀, lam₀, hfeas₀⟩ := hDualFeas
    exact ⟨lam₀, (hPolarIff lam₀).mpr ⟨Y₀, R₀, Y'₀, hfeas₀⟩⟩
  obtain ⟨lamStar, hlamStarPolar, hsSupEq, hsInfEq⟩ :=
    conic_max_sSup_eq_dual_sInf (slcCone3 n) Aop bop cop hConeSlater hConeDualNonempty
  obtain ⟨YStar, RStar, Y'Star, hStarFeas⟩ := (hPolarIff lamStar).mp hlamStarPolar
  have hPrimalSetEq :
      {inner ℝ cop z | (z : SlcSpace3 n) (_ : z ∈ slcCone3 n) (_ : Aop z = bop)} =
      {rptObj3 x U Z | (Z : SlcParams3 n) (_ : IsValidSlc3 A B Xi c d omega mu nu gamma s Z)} := by
    ext v; refine ⟨?_, ?_⟩
    · rintro ⟨z, hzK, hzA, rfl⟩
      refine ⟨ofSlcSpace3 z, ⟨fun j ↦ ?_, (mem_slcCone3_iff z).mp hzK⟩, (hobj_eq z).symm⟩
      exact congrFun (congrArg WithLp.ofLp hzA) j
    · rintro ⟨Z, ⟨hZeq, hZcone⟩, rfl⟩
      refine ⟨toSlcSpace3 Z, ?_, ?_, hobj_eq (toSlcSpace3 Z)⟩
      · rw [mem_slcCone3_iff, ofSlcSpace3_toSlcSpace3]; exact hZcone
      · apply (WithLp.equiv 2 (Fin m → ℝ)).injective; ext j
        simp [Aop, A_lin, bop, ofSlcSpace3_toSlcSpace3, hZeq j]
  have hDualSetEq :
      {-∑ j : Fin m, lam j * bop.ofLp j | (lam : Fin m → ℝ)
        (_ : cop + ∑ j : Fin m, lam j • Aop.adjoint (EuclideanSpace.single j 1) ∈
          ProperCone.polar (slcCone3 n))} =
      {-∑ j : Fin m, lam j * s j | (Y) (R) (Y') (lam)
        (_ : IsDualFeasible3 A B Xi c d omega mu nu gamma x U Y R Y' lam)} := by
    ext v; refine ⟨?_, ?_⟩
    · rintro ⟨lam, hlam, rfl⟩; obtain ⟨Y, R, Y', hfeas⟩ := (hPolarIff lam).mp hlam
      exact ⟨Y, R, Y', lam, hfeas, rfl⟩
    · rintro ⟨Y, R, Y', lam, hfeas, rfl⟩; exact ⟨lam, (hPolarIff lam).mpr ⟨Y, R, Y', hfeas⟩, rfl⟩
  have hbop : ∀ j : Fin m, bop.ofLp j = s j := fun _ ↦ rfl
  simp_rw [hbop] at hsSupEq hsInfEq
  rw [innerMax3, ← hPrimalSetEq]
  refine ⟨YStar, RStar, Y'Star, lamStar, hStarFeas, hsSupEq, ?_⟩
  rw [← hDualSetEq]; exact hsInfEq

/-- **SDP reformulation of the best degree-3 SLC decomposition
(`\label{thm:reformulation_degree3}`)**: $(\boldsymbol{x}, \boldsymbol{U}) \in
\overline{\mathcal{X}}$ is optimal for the minimax problem `\eqref{eq:minmaxproblem_degree3}` if
and only if there exist $(\boldsymbol{Y}, \boldsymbol{R}, \boldsymbol{Y}^{n+1},
\boldsymbol{\lambda})$ such that $(\boldsymbol{x}, \boldsymbol{U}, \boldsymbol{Y},
\boldsymbol{R}, \boldsymbol{Y}^{n+1}, \boldsymbol{\lambda})$ is optimal for the joint SDP
`(7a)–(7m)`. -/
theorem reformulation_degree3 {n m : ℕ}
    (Xbar : Set ((Fin n → ℝ) × (Fin n → Fin n → ℝ)))
    (A B : Fin m → Fin n → Matrix.SymmFrobenius (Fin n))
    (Xi : Fin m → Matrix.SymmFrobenius (Fin n))
    (c d : Fin m → Fin n → Fin n → ℝ) (omega : Fin m → Fin n → ℝ)
    (mu nu : Fin m → Fin n → ℝ) (gamma s : Fin m → ℝ)
    (hbox : ∀ x U, (x, U) ∈ Xbar →
      ∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 1 ∧ (x i = 0 → U i = 0) ∧ (x i = 1 → U i = x))
    (hSlater : ∃ Z : SlcParams3 n, IsStrictValidSlc3 A B Xi c d omega mu nu gamma s Z)
    (hDualFeas : ∀ x U, (x, U) ∈ Xbar →
      ∃ Y R Y' lam, IsDualFeasible3 A B Xi c d omega mu nu gamma x U Y R Y' lam)
    (x : Fin n → ℝ) (U : Fin n → Fin n → ℝ) :
    IsMinimaxOptimal3 Xbar A B Xi c d omega mu nu gamma s x U ↔
      ∃ Y R Y' lam, IsSdpOptimal3 Xbar A B Xi c d omega mu nu gamma s x U Y R Y' lam := by
  obtain ⟨Z₀, hZ₀eq, hZ₀P, hZ₀Q, hZ₀P'⟩ := hSlater
  have hZ₀valid : IsValidSlc3 A B Xi c d omega mu nu gamma s Z₀ :=
    ⟨hZ₀eq, fun i ↦ (hZ₀P i).posSemidef, fun i ↦ (hZ₀Q i).posSemidef, hZ₀P'.posSemidef⟩
  have hweak : ∀ x₀ U₀, (x₀, U₀) ∈ Xbar →
      ∀ Y₁ R₁ Y'₁ lam₁, IsDualFeasible3 A B Xi c d omega mu nu gamma x₀ U₀ Y₁ R₁ Y'₁ lam₁ →
        rptObj3 x₀ U₀ Z₀ ≤ -∑ j : Fin m, lam₁ j * s j := by
    intro x₀ U₀ hx₀ Y₁ R₁ Y'₁ lam₁
      ⟨hYA, hRB, hY'Xi, hcd, hdd, hom, hmu, hnu, hgam, hYArr, hRArr, hY'Arr⟩
    obtain ⟨_, hP0, hQ0, hP'0⟩ := hZ₀valid
    have hsum_lam : (∑ j : Fin m, lam₁ j * s j) = ∑ j : Fin m, lam₁ j *
        slcEqLhs3 (A j) (B j) (Xi j) (c j) (d j) (omega j) (mu j) (nu j) (gamma j) Z₀ :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hZ₀eq j]
    have htrP : ∀ i : Fin n, 0 ≤ ((Z₀.P i).toMatrix *
        (-((x₀ i)⁻¹ • symmOuter (U₀ i) + ∑ j : Fin m, lam₁ j • A j i)).toMatrix).trace := by
      intro i; obtain ⟨hx0, _, hUx0, _⟩ := hbox x₀ U₀ hx₀ i
      exact (hP0 i).trace_mul_nonneg ((arrow_lmi_elim_iff (fun j ↦ A j i) lam₁ (U₀ i) hx0 hUx0).mp
        ⟨Y₁ i, hYA i, hYArr i⟩)
    have htrQ : ∀ i : Fin n, 0 ≤ ((Z₀.Q i).toMatrix *
        (-((1 - x₀ i)⁻¹ • symmOuter (x₀ - U₀ i) +
          ∑ j : Fin m, lam₁ j • B j i)).toMatrix).trace := by
      intro i; obtain ⟨_, hx1, _, hUx1⟩ := hbox x₀ U₀ hx₀ i
      exact (hQ0 i).trace_mul_nonneg ((arrow_lmi_elim_iff (fun j ↦ B j i) lam₁ (x₀ - U₀ i)
        (sub_nonneg.mpr hx1)
        fun h1 ↦ sub_eq_zero.mpr (hUx1 (sub_eq_zero.mp h1).symm).symm).mp ⟨R₁ i, hRB i, hRArr i⟩)
    have htrP' :
        0 ≤ (Z₀.P'.toMatrix * (-(symmOuter x₀ + ∑ j : Fin m, lam₁ j • Xi j)).toMatrix).trace := by
      have h1 : (-(symmOuter x₀ + ∑ j : Fin m, lam₁ j • Xi j)) =
          -((1 : ℝ)⁻¹ • symmOuter x₀ + ∑ j : Fin m, lam₁ j • Xi j) := by simp
      rw [h1]; exact hP'0.trace_mul_nonneg ((arrow_lmi_elim_iff Xi lam₁ x₀ zero_le_one
        (fun h ↦ absurd h one_ne_zero)).mp ⟨Y'₁, hY'Xi, hY'Arr⟩)
    have hP_id : ∀ i : Fin n, ((Z₀.P i).toMatrix *
        (-((x₀ i)⁻¹ • symmOuter (U₀ i) + ∑ j : Fin m, lam₁ j • A j i)).toMatrix).trace =
        -((x₀ i)⁻¹ * dotProduct (U₀ i) ((Z₀.P i).toMatrix *ᵥ U₀ i) +
          ∑ j : Fin m, lam₁ j * inner ℝ (A j i) (Z₀.P i)) := by
      intro i; rw [← Matrix.SymmFrobenius.inner_eq_trace_mul, real_inner_comm]
      simp only [inner_neg_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
        inner_symmOuter_eq, sum_inner]
    have hQ_id : ∀ i : Fin n, ((Z₀.Q i).toMatrix *
        (-((1 - x₀ i)⁻¹ • symmOuter (x₀ - U₀ i) +
          ∑ j : Fin m, lam₁ j • B j i)).toMatrix).trace =
        -((1 - x₀ i)⁻¹ * dotProduct (x₀ - U₀ i) ((Z₀.Q i).toMatrix *ᵥ (x₀ - U₀ i)) +
          ∑ j : Fin m, lam₁ j * inner ℝ (B j i) (Z₀.Q i)) := by
      intro i; rw [← Matrix.SymmFrobenius.inner_eq_trace_mul, real_inner_comm]
      simp only [inner_neg_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
        inner_symmOuter_eq, sum_inner]
    have hP'_id :
        (Z₀.P'.toMatrix * (-(symmOuter x₀ + ∑ j : Fin m, lam₁ j • Xi j)).toMatrix).trace =
        -(dotProduct x₀ (Z₀.P'.toMatrix *ᵥ x₀) + ∑ j : Fin m, lam₁ j * inner ℝ (Xi j) Z₀.P') := by
      rw [← Matrix.SymmFrobenius.inner_eq_trace_mul, real_inner_comm]
      simp only [inner_neg_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
        inner_symmOuter_eq, sum_inner]
    have hlin_r : ∀ i : Fin n,
        dotProduct (U₀ i) (Z₀.r i) + ∑ j : Fin m, lam₁ j * dotProduct (c j i) (Z₀.r i) = 0 := by
      intro i; have h0 := congrArg (dotProduct · (Z₀.r i)) (hcd i)
      simpa [add_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul] using h0
    have hlin_f : ∀ i : Fin n, dotProduct (x₀ - U₀ i) (Z₀.f i) +
        ∑ j : Fin m, lam₁ j * dotProduct (d j i) (Z₀.f i) = 0 := by
      intro i; have h0 := congrArg (dotProduct · (Z₀.f i)) (hdd i)
      simpa [add_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul] using h0
    have hlin_r' : dotProduct x₀ Z₀.r' + ∑ j : Fin m, lam₁ j * dotProduct (omega j) Z₀.r' = 0 := by
      have h0 := congrArg (dotProduct · Z₀.r') hom
      simpa [add_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul] using h0
    have hlin_w : ∀ i : Fin n, Z₀.w i * x₀ i + ∑ j : Fin m, lam₁ j * (mu j i * Z₀.w i) = 0 := by
      intro i; have h0 := congrArg (· * Z₀.w i) (hmu i)
      simp only [zero_mul, add_mul, Finset.sum_mul, smul_eq_mul, mul_assoc] at h0; linarith
    have hlin_g : ∀ i : Fin n,
        (1 - x₀ i) * Z₀.g i + ∑ j : Fin m, lam₁ j * (nu j i * Z₀.g i) = 0 := by
      intro i; have h0 := congrArg (· * Z₀.g i) (hnu i)
      simp only [zero_mul, add_mul, Finset.sum_mul, smul_eq_mul, mul_assoc] at h0; linarith
    have hlin_w' : Z₀.w' + ∑ j : Fin m, lam₁ j * (gamma j * Z₀.w') = 0 := by
      have h0 := congrArg (· * Z₀.w') hgam
      simp only [zero_mul, add_mul, one_mul, Finset.sum_mul, mul_assoc] at h0; linarith
    have htot := add_nonneg
      (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ add_nonneg (htrP i) (htrQ i)) htrP'
    simp_rw [hP_id, hQ_id] at htot; rw [hP'_id] at htot; rw [hsum_lam, rptObj3]
    simp only [slcEqLhs3, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun j i ↦ lam₁ j * inner ℝ (A j i) (Z₀.P i)),
      Finset.sum_comm (f := fun j i ↦ lam₁ j * inner ℝ (B j i) (Z₀.Q i)),
      Finset.sum_comm (f := fun j i ↦ lam₁ j * dotProduct (c j i) (Z₀.r i)),
      Finset.sum_comm (f := fun j i ↦ lam₁ j * dotProduct (d j i) (Z₀.f i)),
      Finset.sum_comm (f := fun j i ↦ lam₁ j * (mu j i * Z₀.w i)),
      Finset.sum_comm (f := fun j i ↦ lam₁ j * (nu j i * Z₀.g i))]
    have hlr_sum := Finset.sum_eq_zero (s := Finset.univ) fun i _ ↦ hlin_r i
    have hlf_sum := Finset.sum_eq_zero (s := Finset.univ) fun i _ ↦ hlin_f i
    have hlw_sum := Finset.sum_eq_zero (s := Finset.univ) fun i _ ↦ hlin_w i
    have hlg_sum := Finset.sum_eq_zero (s := Finset.univ) fun i _ ↦ hlin_g i
    simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, neg_add] at htot
    simp only [Finset.sum_add_distrib] at hlr_sum hlf_sum hlw_sum hlg_sum
    linarith
  have hinner_eq : ∀ x₀ U₀, (x₀, U₀) ∈ Xbar →
      ∃ Y₀ R₀ Y'₀ lam₀, IsDualFeasible3 A B Xi c d omega mu nu gamma x₀ U₀ Y₀ R₀ Y'₀ lam₀ ∧
        innerMax3 A B Xi c d omega mu nu gamma s x₀ U₀ = -∑ j : Fin m, lam₀ j * s j ∧
        ∀ Y₁ R₁ Y'₁ lam₁, IsDualFeasible3 A B Xi c d omega mu nu gamma x₀ U₀ Y₁ R₁ Y'₁ lam₁ →
          -∑ j : Fin m, lam₀ j * s j ≤ -∑ j : Fin m, lam₁ j * s j := by
    intro x₀ U₀ hx₀
    obtain ⟨YStar, RStar, Y'Star, lamStar, hStarFeas, hMaxEq, hInfEq⟩ :=
      inner_max_eq_sdp_dual_degree3 A B Xi c d omega mu nu gamma s x₀ U₀
        (hbox x₀ U₀ hx₀) ⟨Z₀, hZ₀eq, hZ₀P, hZ₀Q, hZ₀P'⟩ (hDualFeas x₀ U₀ hx₀)
    have hDualBdd : BddBelow {-∑ j : Fin m, lam j * s j | (Y) (R) (Y') (lam)
        (_ : IsDualFeasible3 A B Xi c d omega mu nu gamma x₀ U₀ Y R Y' lam)} :=
      ⟨rptObj3 x₀ U₀ Z₀, by
        rintro _ ⟨Y₁, R₁, Y'₁, lam₁, hfeas₁, rfl⟩; exact hweak x₀ U₀ hx₀ Y₁ R₁ Y'₁ lam₁ hfeas₁⟩
    refine ⟨YStar, RStar, Y'Star, lamStar, hStarFeas, hMaxEq, fun Y₁ R₁ Y'₁ lam₁ hfeas₁ ↦ ?_⟩
    rw [← hInfEq]; exact csInf_le hDualBdd ⟨Y₁, R₁, Y'₁, lam₁, hfeas₁, rfl⟩
  constructor
  · rintro ⟨hxU, hmin⟩
    obtain ⟨YStar, RStar, Y'Star, lamStar, hStarFeas, hStarVal, _⟩ := hinner_eq x U hxU
    refine ⟨YStar, RStar, Y'Star, lamStar, hxU, hStarFeas, ?_⟩
    intro x' U' Y₀ R₀ Y'₀ lam₀ hx'U' hfeas₀
    obtain ⟨Y₁, R₁, Y'₁, lam₁, _, hVal', hMin'⟩ := hinner_eq x' U' hx'U'
    have h1 := hmin x' U' hx'U'; have h2 := hMin' Y₀ R₀ Y'₀ lam₀ hfeas₀; linarith
  · rintro ⟨YStar, RStar, Y'Star, lamStar, hxU, hStarFeas, hsdpMin⟩
    obtain ⟨Y₀, R₀, Y'₀, lam₀, _, hVal₀, hMin₀⟩ := hinner_eq x U hxU
    refine ⟨hxU, fun x' U' hx'U' ↦ ?_⟩
    obtain ⟨Y', R', Y'', lam', hFeas', hVal', _⟩ := hinner_eq x' U' hx'U'
    have h0 := hMin₀ YStar RStar Y'Star lamStar hStarFeas
    have h2 := hsdpMin x' U' Y' R' Y'' lam' hx'U' hFeas'; linarith

/-! ### Redundancy of additional linear inequalities in degree-3 SLC (Theorem 3) -/

/-- **Redundancy of extra linear constraints (`Section 2.2`, unlabelled theorem)**:
adding an extra linear inequality term $(d - \boldsymbol{c}^T \boldsymbol{x}) z_2(\boldsymbol{x})$
with a convex quadratic $z_2$ to a degree-3 SLC decomposition produces an equivalent standard
SLC decomposition with convex quadratics (for $1 \le n$, and also for $n = 0$ when $0 \le d$). -/
theorem extra_linear_ineq_class_equiv_degree3 {n : ℕ}
    (P Q : Fin n → Matrix (Fin n) (Fin n) ℝ) (P' : Matrix (Fin n) (Fin n) ℝ)
    (r f : Fin n → Fin n → ℝ) (r' : Fin n → ℝ) (w g : Fin n → ℝ) (w' : ℝ)
    (Pz : Matrix (Fin n) (Fin n) ℝ) (rz : Fin n → ℝ) (wz : ℝ)
    (c : Fin n → ℝ) (d : ℝ) (hnd : 1 ≤ n ∨ 0 ≤ d)
    (hP : ∀ i, (P i).IsSymm ∧ (P i).PosSemidef) (hQ : ∀ i, (Q i).IsSymm ∧ (Q i).PosSemidef)
    (hP' : P'.IsSymm ∧ P'.PosSemidef) (hPz : Pz.IsSymm ∧ Pz.PosSemidef) :
    ∃ (Pbar Qbar : Fin n → Matrix (Fin n) (Fin n) ℝ) (Pbar' : Matrix (Fin n) (Fin n) ℝ)
      (rbar fbar : Fin n → Fin n → ℝ) (rbar' : Fin n → ℝ) (wbar gbar : Fin n → ℝ) (wbar' : ℝ),
      (∀ i, (Pbar i).IsSymm ∧ (Pbar i).PosSemidef) ∧ (∀ i, (Qbar i).IsSymm ∧ (Qbar i).PosSemidef) ∧
      Pbar'.IsSymm ∧ Pbar'.PosSemidef ∧
      (∀ i, ConvexOn ℝ Set.univ (quadEval (Pbar i) (rbar i) (wbar i))) ∧
      (∀ i, ConvexOn ℝ Set.univ (quadEval (Qbar i) (fbar i) (gbar i))) ∧
      ConvexOn ℝ Set.univ (quadEval Pbar' rbar' wbar') ∧
      ∀ x : Fin n → ℝ,
        (∑ i : Fin n, x i * quadEval (Pbar i) (rbar i) (wbar i) x) +
          (∑ i : Fin n, (1 - x i) * quadEval (Qbar i) (fbar i) (gbar i) x) +
          quadEval Pbar' rbar' wbar' x =
        (∑ i : Fin n, x i * quadEval (P i) (r i) (w i) x) +
          (∑ i : Fin n, (1 - x i) * quadEval (Q i) (f i) (g i) x) +
          quadEval P' r' w' x + (d - dotProduct c x) * quadEval Pz rz wz x := by
  by_cases hn : 1 ≤ n
  · let last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    let lam : Fin n → ℝ := fun i ↦ if i = last then -c i + d else -c i
    let theta : Fin n → ℝ := fun i ↦ if i = last then d else 0
    let Phat : Fin n → Matrix (Fin n) (Fin n) ℝ := fun i ↦ P i + lam i • Pz
    let rhat : Fin n → Fin n → ℝ := fun i ↦ r i + lam i • rz
    let what : Fin n → ℝ := fun i ↦ w i + lam i * wz
    let Qhat : Fin n → Matrix (Fin n) (Fin n) ℝ := fun i ↦ Q i + theta i • Pz
    let fhat : Fin n → Fin n → ℝ := fun i ↦ f i + theta i • rz
    let ghat : Fin n → ℝ := fun i ↦ g i + theta i * wz
    have hPhat_symm : ∀ i, (Phat i).IsSymm := fun i ↦ (hP i).1.add (hPz.1.smul (lam i))
    have hQhat_symm : ∀ i, (Qhat i).IsSymm := fun i ↦ (hQ i).1.add (hPz.1.smul (theta i))
    let α : ℝ := max ((Finset.univ : Finset (Fin n)).fold max 0 fun i ↦ gershgorinShift (Phat i))
      ((Finset.univ : Finset (Fin n)).fold max 0 fun i ↦ gershgorinShift (Qhat i))
    have hαP : ∀ i, gershgorinShift (Phat i) ≤ α := fun i ↦
      (le_fold_max Finset.univ (fun i ↦ gershgorinShift (Phat i)) (Finset.mem_univ i)).trans
        (le_max_left _ _)
    have hαQ : ∀ i, gershgorinShift (Qhat i) ≤ α := fun i ↦
      (le_fold_max Finset.univ (fun i ↦ gershgorinShift (Qhat i)) (Finset.mem_univ i)).trans
        (le_max_right _ _)
    let Pbar : Fin n → Matrix (Fin n) (Fin n) ℝ := fun i ↦ Phat i + α • 1
    let rbar : Fin n → Fin n → ℝ := fun i ↦ rhat i - (α * (n : ℝ)) • Pi.single i 1
    let Qbar : Fin n → Matrix (Fin n) (Fin n) ℝ := fun i ↦ Qhat i + α • 1
    have hPbar_psd : ∀ i, (Pbar i).PosSemidef := fun i ↦
      posSemidef_add_smul_one_of_gershgorinShift_le (hPhat_symm i) (hαP i)
    have hQbar_psd : ∀ i, (Qbar i).PosSemidef := fun i ↦
      posSemidef_add_smul_one_of_gershgorinShift_le (hQhat_symm i) (hαQ i)
    refine ⟨Pbar, Qbar, P', rbar, fhat, r', what, ghat, w',
      fun i ↦ ⟨(hPhat_symm i).add (Matrix.isSymm_one.smul α), hPbar_psd i⟩,
      fun i ↦ ⟨(hQhat_symm i).add (Matrix.isSymm_one.smul α), hQbar_psd i⟩,
      hP'.1, hP'.2, fun i ↦ convexOn_quadEval_of_posSemidef (hPbar_psd i) (rbar i) (what i),
      fun i ↦ convexOn_quadEval_of_posSemidef (hQbar_psd i) (fhat i) (ghat i),
      convexOn_quadEval_of_posSemidef hP'.2 r' w', fun x ↦ ?_⟩
    have hlin : (∑ i : Fin n, lam i * x i) + (∑ i : Fin n, theta i * (1 - x i)) =
        d - dotProduct c x := by
      have h1 : (∑ i : Fin n, lam i * x i) = (∑ i : Fin n, (-c i) * x i) + d * x last := by
        have ht : ∀ i : Fin n, lam i * x i = (-c i) * x i + if i = last then d * x last else 0 := by
          intro i; dsimp [lam]; split_ifs with h; · simp_all; ring
          · simp_all
        simp [ht, Finset.sum_add_distrib]
      have h2 : (∑ i : Fin n, theta i * (1 - x i)) = d * (1 - x last) := by
        have ht : ∀ i : Fin n, theta i * (1 - x i) = if i = last then d * (1 - x last) else 0 := by
          intro i; dsimp [theta]; split_ifs with h <;> simp_all
        simp [ht]
      rw [h1, h2]; simp only [dotProduct, Finset.sum_neg_distrib, neg_mul]; ring
    have hp_eval : ∀ i : Fin n, quadEval (Pbar i) (rbar i) (what i) x =
        quadEval (P i) (r i) (w i) x + lam i * quadEval Pz rz wz x +
          (α * quadNormSq x - α * (n : ℝ) * x i) := by
      intro i
      have h1 := quadEval_add (Phat i) (α • 1)
        (rhat i) (-((α * (n : ℝ)) • Pi.single i 1)) (what i) 0 x
      rw [quadEval_diag_shift_eq, add_zero] at h1
      have h2 := quadEval_add (P i) (lam i • Pz) (r i) (lam i • rz) (w i) (lam i * wz) x
      rw [quadEval_smul] at h2
      have hrbar : rbar i = rhat i + -((α * (n : ℝ)) • Pi.single i 1) := sub_eq_add_neg _ _
      dsimp only [Pbar]; change quadEval (Phat i + α • 1) (rbar i) (what i) x = _
      rw [hrbar, h1, h2]
    have hq_eval : ∀ i : Fin n, quadEval (Qbar i) (fhat i) (ghat i) x =
        quadEval (Q i) (f i) (g i) x + theta i * quadEval Pz rz wz x + α * quadNormSq x := by
      intro i
      have h1 := quadEval_add (Qhat i) (α • 1)
        (fhat i) (-((0 : ℝ) • Pi.single i 1)) (ghat i) 0 x
      rw [quadEval_diag_shift_eq, add_zero] at h1
      have h2 := quadEval_add (Q i) (theta i • Pz) (f i) (theta i • rz) (g i) (theta i * wz) x
      rw [quadEval_smul] at h2
      have hfhat : fhat i = fhat i + -((0 : ℝ) • Pi.single i 1) := by simp
      dsimp only [Qbar]; change quadEval (Qhat i + α • 1) (fhat i) (ghat i) x = _
      rw [hfhat, h1, h2]; ring
    simp_rw [hp_eval, hq_eval, mul_add, Finset.sum_add_distrib]
    have hcancel := sum_slc_diag_shift_cancel α (n : ℝ) x
    have hlam_z : (∑ i : Fin n, x i * (lam i * quadEval Pz rz wz x)) +
        (∑ i : Fin n, (1 - x i) * (theta i * quadEval Pz rz wz x)) =
        (d - dotProduct c x) * quadEval Pz rz wz x := by
      rw [← hlin, add_mul, Finset.sum_mul, Finset.sum_mul]
      congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  · have hd : 0 ≤ d := hnd.resolve_left hn
    have hempty : IsEmpty (Fin n) := ⟨fun i ↦ absurd i.2 (by omega)⟩
    refine ⟨P, Q, P' + d • Pz, r, f, r' + d • rz, w, g, w' + d * wz, hP, hQ,
      hP'.1.add (hPz.1.smul d), hP'.2.add (hPz.2.smul hd),
      fun i ↦ convexOn_quadEval_of_posSemidef (hP i).2 (r i) (w i),
      fun i ↦ convexOn_quadEval_of_posSemidef (hQ i).2 (f i) (g i),
      convexOn_quadEval_of_posSemidef (hP'.2.add (hPz.2.smul hd)) (r' + d • rz) (w' + d * wz),
      fun x ↦ ?_⟩
    have hβ : quadEval (P' + d • Pz) (r' + d • rz) (w' + d * wz) x =
        quadEval P' r' w' x + d * quadEval Pz rz wz x := by rw [quadEval_add, quadEval_smul]
    have h0 : ∀ g : Fin n → ℝ, ∑ i : Fin n, g i = 0 :=
      fun g ↦ Finset.sum_eq_zero fun i _ ↦ isEmptyElim i
    simp only [dotProduct, h0, hβ]; ring

end Papers.arxiv_2507_02120
