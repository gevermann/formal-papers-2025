module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna,
   "p-adic Delsarte-Goethals-Seidel-Kabatianskii-Levenshtein-Pfender Bound",
   arXiv:2503.05654 (v1), https://arxiv.org/abs/2503.05654. Original paper copyright (c) 2025
   K. Mahesh Krishna, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Analysis.NormedSpace.PadicHilbert
public import PaperLib.Geometry.Sphere.SphericalCode

import Mathlib.NumberTheory.Padics.Hensel

/-!
# Concrete Witnesses, Tightness, Ultrametric Separation, and Boundary Benchmarks

This module constructs explicit finite- and infinite-dimensional $p$-adic spherical code
configurations, proves joint satisfiability and exact tightness of the $p$-adic Pfender kissing
bound on `Fin d → ℚ_[p]` for every odd prime `p ≠ 2` and positive dimension `1 ≤ d` (specialized
concretely to `p = 3, d = 3, n = 6`), establishes the non-implication from norm separation to
inner-product separation in both dyadic (`ℚ_[2]`) and odd-prime (`ℚ_[5]`) coordinate spaces,
proves ultrametric cardinality obstructions at `p = 2` and for obtuse angular thresholds
`Real.cos θ < 1 / 2`, and records machine-checked witnesses for boundary and display conditions in
`arXiv:2503.05654v1`.

## Main declarations

* Odd-prime $p$-adic norms and finite-dimensional configurations:
  - `Papers.arxiv_2503_05654.padic_norm_two_eq_one_of_ne_two`,
    `Papers.arxiv_2503_05654.padic_norm_four_eq_one_of_ne_two`.
  - `Papers.arxiv_2503_05654.padicBasisCode` (`padicBasisCode_def`, `padicBasisCode_apply`,
    `norm_padicBasisCode`, `piPadicInner_padicBasisCode_self`,
    `piPadicInner_padicBasisCode_eq_zero_of_ne`,
    `norm_two_sub_two_mul_padicBasisCode_of_ne`, `padicBasisCode_kissing_code`).
  - `Papers.arxiv_2503_05654.padicCrossPolytopeCode` (`padicCrossPolytopeCode_def`,
    `norm_padicCrossPolytopeCode`, `piPadicInner_padicCrossPolytopeCode_self`,
    `piPadicInner_padicCrossPolytopeCode_of_ne`,
    `norm_two_sub_two_mul_padicCrossPolytopeCode_of_ne`,
    `norm_two_sub_two_mul_padicCrossPolytopeCode`, `padicCrossPolytopeCode_injective`,
    `padicCrossPolytopeCode_kissing_code`).
* Joint non-vacuity and exact tightness of the $p$-adic Pfender kissing bound:
  - `Papers.arxiv_2503_05654.padicCrossPolytopeTestFun` (`padicCrossPolytopeTestFun_def`,
    `padicCrossPolytopeTestFun_zero`, `padicCrossPolytopeTestFun_of_one_le`,
    `sum_padicCrossPolytopeTestFun_eq_zero`).
  - `Papers.arxiv_2503_05654.padicCrossPolytope_pfender_tight`,
    `Papers.arxiv_2503_05654.padicCrossPolytope_three_three_kissing_witness`.
* Infinite-dimensional $p$-adic Hilbert space kissing configurations:
  - `Papers.arxiv_2503_05654.c0BasisCode` (`c0BasisCode_def`, `norm_c0BasisCode`,
    `c0PadicInner_c0BasisCode_self`, `c0PadicInner_c0BasisCode_eq_zero_of_ne`,
    `norm_two_sub_two_mul_c0BasisCode_of_ne`, `c0BasisCode_kissing_code`).
* Separation of chordal norm distance from inner-product distance and ultrametric obstructions:
  - `Papers.arxiv_2503_05654.exists_padic_norm_sep_not_inner_sep_two`,
    `Papers.arxiv_2503_05654.exists_padic_norm_sep_not_inner_sep_five`.
  - `Papers.arxiv_2503_05654.norm_two_sub_two_mul_dyadic_lt_kissing`,
    `Papers.arxiv_2503_05654.not_exists_two_point_dyadic_kissing_code`,
    `Papers.arxiv_2503_05654.norm_two_sub_two_mul_lt_of_cos_lt_half`,
    `Papers.arxiv_2503_05654.not_exists_two_point_padic_code_of_cos_lt_half`.
* Boundary and display benchmarks:
  - `Papers.arxiv_2503_05654.not_forall_inner_eq_two_sub_norm_sub_sq_div_two`,
    `Papers.arxiv_2503_05654.sphericalGegenbauer_denom_eq_zero_at_one_two`,
    `Papers.arxiv_2503_05654.not_exists_gegenbauer_step_dim_one`,
    `Papers.arxiv_2503_05654.not_intervalIntegrable_gegenbauerWeight_dim_one`,
    `Papers.arxiv_2503_05654.not_eq_comp_psi_phi_witness`.

## Source correspondence

* `CODES.tex` (`arXiv:2503.05654v1`):
  - Section 1, line 100 (Euclidean polarization restricted to unit vectors):
    `Papers.arxiv_2503_05654.not_forall_inner_eq_two_sub_norm_sub_sq_div_two`.
  - Section 1, lines 118 and 122 (Gegenbauer recurrence denominator and weight integrability
    requiring parameter `≥ 2`):
    `Papers.arxiv_2503_05654.sphericalGegenbauer_denom_eq_zero_at_one_two`,
    `Papers.arxiv_2503_05654.not_exists_gegenbauer_step_dim_one`,
    `Papers.arxiv_2503_05654.not_intervalIntegrable_gegenbauerWeight_dim_one`.
  - Section 2, Definition 2.3 and Eq. (2) (lines 189–200):
    `Papers.arxiv_2503_05654.padicBasisCode`,
    `Papers.arxiv_2503_05654.padicBasisCode_kissing_code`,
    `Papers.arxiv_2503_05654.padicCrossPolytopeCode`,
    `Papers.arxiv_2503_05654.padicCrossPolytopeCode_kissing_code`,
    `Papers.arxiv_2503_05654.not_exists_two_point_dyadic_kissing_code`,
    `Papers.arxiv_2503_05654.not_exists_two_point_padic_code_of_cos_lt_half`.
  - Section 2, line 210 (non-reversibility of Eq. (3) vs. Eq. (2)):
    `Papers.arxiv_2503_05654.exists_padic_norm_sep_not_inner_sep_two`,
    `Papers.arxiv_2503_05654.exists_padic_norm_sep_not_inner_sep_five`.
  - Section 2, Theorem 2.4 (lines 212–240), Corollary 2.5 (lines 241–252), and
    Theorem 2.6 (lines 254–269):
    `Papers.arxiv_2503_05654.padicCrossPolytopeTestFun`,
    `Papers.arxiv_2503_05654.padicCrossPolytope_pfender_tight`,
    `Papers.arxiv_2503_05654.padicCrossPolytope_three_three_kissing_witness`,
    `Papers.arxiv_2503_05654.not_eq_comp_psi_phi_witness`.
  - Section 2, line 270 (replacement of `ℚ_[p]^d` by arbitrary $p$-adic Hilbert spaces):
    `Papers.arxiv_2503_05654.c0BasisCode`,
    `Papers.arxiv_2503_05654.c0BasisCode_kissing_code`.
-/

@[expose] public section

open scoped RealInnerProductSpace ZeroAtInfty

namespace Papers.arxiv_2503_05654

section PadicWitnesses

open NormedSpace

/-! ### 1. Odd-prime $p$-adic norms and basis / cross-polytope configurations in `Fin d → ℚ_[p]` -/

section OddPrimeNorms

/-- Arithmetic helper `2 * (1 - Real.cos (Real.pi / 3)) = 1`. -/
private lemma two_mul_one_sub_cos_pi_div_three :
    2 * (1 - Real.cos (Real.pi / 3)) = 1 := by
  rw [Real.cos_pi_div_three]
  norm_num

/-- Arithmetic helper `Real.sqrt (2 * (1 - Real.cos (Real.pi / 3))) = 1`. -/
private lemma sqrt_two_mul_one_sub_cos_pi_div_three :
    Real.sqrt (2 * (1 - Real.cos (Real.pi / 3))) = 1 := by
  rw [two_mul_one_sub_cos_pi_div_three, Real.sqrt_one]

/-- For every odd prime `p ≠ 2`, `‖(2 : ℚ_[p])‖ = 1`. -/
theorem padic_norm_two_eq_one_of_ne_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ‖(2 : ℚ_[p])‖ = 1 := by
  change ‖((2 : ℕ) : ℚ_[p])‖ = 1
  rw [Padic.norm_natCast_eq_one_iff, Nat.Prime.coprime_iff_not_dvd Fact.out,
    Nat.dvd_prime Nat.prime_two]
  exact fun h ↦ h.elim (Nat.Prime.ne_one Fact.out) hp2

/-- For every odd prime `p ≠ 2`, `‖(4 : ℚ_[p])‖ = 1`. -/
theorem padic_norm_four_eq_one_of_ne_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ‖(4 : ℚ_[p])‖ = 1 := by
  have h2 : ‖(2 : ℚ_[p])‖ = 1 := padic_norm_two_eq_one_of_ne_two hp2
  calc ‖(4 : ℚ_[p])‖ = ‖(2 : ℚ_[p]) * 2‖ := by norm_num
    _ = ‖(2 : ℚ_[p])‖ * ‖(2 : ℚ_[p])‖ := norm_mul _ _
    _ = 1 := by rw [h2, mul_one]

end OddPrimeNorms

section BasisAndCrossPolytope

private lemma norm_pi_single_one {p d : ℕ} [Fact p.Prime] (i : Fin d) :
    ‖(Pi.single i 1 : Fin d → ℚ_[p])‖ = 1 := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ ?_) ?_
  · rw [Pi.single_apply]
    split_ifs <;> simp
  · simpa using norm_le_pi_norm (Pi.single i 1 : Fin d → ℚ_[p]) i

/-- The standard coordinate basis family `j ↦ Pi.single j 1` of `d` vectors in the $p$-adic
Kalisch space `Fin d → ℚ_[p]`. -/
noncomputable def padicBasisCode (p d : ℕ) [Fact p.Prime] (j : Fin d) : Fin d → ℚ_[p] :=
  Pi.single j 1

/-- Definitional formula for `Papers.arxiv_2503_05654.padicBasisCode`. -/
theorem padicBasisCode_def (p d : ℕ) [Fact p.Prime] (j : Fin d) :
    padicBasisCode p d j = Pi.single j 1 :=
  rfl

@[simp, grind =]
theorem padicBasisCode_apply (p d : ℕ) [Fact p.Prime] (j i : Fin d) :
    padicBasisCode p d j i = if i = j then 1 else 0 :=
  Pi.single_apply j 1 i

@[simp, grind =]
theorem norm_padicBasisCode (p d : ℕ) [Fact p.Prime] (j : Fin d) :
    ‖padicBasisCode p d j‖ = 1 :=
  norm_pi_single_one j

@[simp, grind =]
theorem piPadicInner_padicBasisCode_self (p d : ℕ) [Fact p.Prime] (j : Fin d) :
    piPadicInner (padicBasisCode p d j) (padicBasisCode p d j) = 1 := by
  simp [padicBasisCode_def]

/-- Distinct vectors in `padicBasisCode p d` are mutually orthogonal under `piPadicInner`. -/
theorem piPadicInner_padicBasisCode_eq_zero_of_ne {p d : ℕ} [Fact p.Prime] {j k : Fin d}
    (hjk : j ≠ k) :
    piPadicInner (padicBasisCode p d j) (padicBasisCode p d k) = 0 := by
  rw [padicBasisCode_def, padicBasisCode_def, piPadicInner_single_left,
    Pi.single_eq_of_ne hjk, mul_zero]

/-- For every odd prime `p ≠ 2`, distinct entries of `padicBasisCode p d` satisfy
`‖(2 : ℚ_[p]) - 2 * piPadicInner (τ j) (τ k)‖ = 1`. -/
theorem norm_two_sub_two_mul_padicBasisCode_of_ne {p d : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {j k : Fin d} (hjk : j ≠ k) :
    ‖(2 : ℚ_[p]) - 2 * piPadicInner (padicBasisCode p d j) (padicBasisCode p d k)‖ = 1 := by
  rw [piPadicInner_padicBasisCode_eq_zero_of_ne hjk, mul_zero, sub_zero]
  exact padic_norm_two_eq_one_of_ne_two hp2

/-- For every odd prime `p ≠ 2` and dimension `d : ℕ`, `padicBasisCode p d` is a $p$-adic
kissing configuration (`θ = π / 3`) of size `d` in `Fin d → ℚ_[p]`. -/
theorem padicBasisCode_kissing_code {p d : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (∀ j : Fin d, ‖padicBasisCode p d j‖ = 1) ∧
    (∀ j : Fin d, piPadicInner (padicBasisCode p d j) (padicBasisCode p d j) = 1) ∧
    ∀ j k : Fin d, j ≠ k →
      2 * (1 - Real.cos (Real.pi / 3)) ≤
        ‖(2 : ℚ_[p]) - 2 * piPadicInner (padicBasisCode p d j) (padicBasisCode p d k)‖ :=
  ⟨norm_padicBasisCode p d, piPadicInner_padicBasisCode_self p d, fun _ _ hjk ↦ by
    rw [two_mul_one_sub_cos_pi_div_three, norm_two_sub_two_mul_padicBasisCode_of_ne hp2 hjk]⟩

/-- The signed cross-polytope configuration `{± e_i}_{i < d}` of `2 * d` vectors in the $p$-adic
Kalisch space `Fin d → ℚ_[p]`. -/
noncomputable def padicCrossPolytopeCode (p d : ℕ) [Fact p.Prime] (j : Fin (2 * d)) :
    Fin d → ℚ_[p] :=
  if h : (j : ℕ) < d then Pi.single ⟨j, h⟩ 1
  else -Pi.single ⟨(j : ℕ) - d, by omega⟩ 1

/-- Definitional formula for `Papers.arxiv_2503_05654.padicCrossPolytopeCode`. -/
theorem padicCrossPolytopeCode_def (p d : ℕ) [Fact p.Prime] (j : Fin (2 * d)) :
    padicCrossPolytopeCode p d j =
      if h : (j : ℕ) < d then Pi.single ⟨j, h⟩ 1
      else -Pi.single ⟨(j : ℕ) - d, by omega⟩ 1 :=
  rfl

@[simp, grind =]
theorem norm_padicCrossPolytopeCode (p d : ℕ) [Fact p.Prime] (j : Fin (2 * d)) :
    ‖padicCrossPolytopeCode p d j‖ = 1 := by
  rw [padicCrossPolytopeCode_def]
  split_ifs with hj
  · exact norm_pi_single_one ⟨j, hj⟩
  · rw [norm_neg]
    exact norm_pi_single_one ⟨(j : ℕ) - d, by omega⟩

@[simp, grind =]
theorem piPadicInner_padicCrossPolytopeCode_self (p d : ℕ) [Fact p.Prime] (j : Fin (2 * d)) :
    piPadicInner (padicCrossPolytopeCode p d j) (padicCrossPolytopeCode p d j) = 1 := by
  have hB := isPadicInnerProduct_padicPi p d
  rw [padicCrossPolytopeCode_def]
  split_ifs with hj
  · simp
  · rw [hB.neg_left, hB.neg_right, neg_neg]
    simp

/-- Distinct entries of `padicCrossPolytopeCode p d` have $p$-adic inner product either `0`
(orthogonal basis axes) or `-1` (antipodal pairs `± e_i`). -/
theorem piPadicInner_padicCrossPolytopeCode_of_ne {p d : ℕ} [Fact p.Prime] {j k : Fin (2 * d)}
    (hjk : j ≠ k) :
    piPadicInner (padicCrossPolytopeCode p d j) (padicCrossPolytopeCode p d k) = 0 ∨
      piPadicInner (padicCrossPolytopeCode p d j) (padicCrossPolytopeCode p d k) = -1 := by
  have hB := isPadicInnerProduct_padicPi p d
  have hval : (j : ℕ) ≠ (k : ℕ) := Fin.val_ne_of_ne hjk
  rw [padicCrossPolytopeCode_def, padicCrossPolytopeCode_def]
  split_ifs with hj hk hk
  · left
    have hne : (⟨(j : ℕ), hj⟩ : Fin d) ≠ ⟨(k : ℕ), hk⟩ := fun h ↦ hval (Fin.mk.inj h)
    rw [piPadicInner_single_left, Pi.single_eq_of_ne hne, mul_zero]
  · rw [hB.neg_right, piPadicInner_single_left, one_mul, Pi.single_apply]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl neg_zero
  · rw [hB.neg_left, piPadicInner_single_left, one_mul, Pi.single_apply]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl neg_zero
  · left
    have hne : (⟨(j : ℕ) - d, by omega⟩ : Fin d) ≠ ⟨(k : ℕ) - d, by omega⟩ := fun h ↦ by
      have := Fin.mk.inj h; omega
    rw [hB.neg_left, hB.neg_right, neg_neg, piPadicInner_single_left,
      Pi.single_eq_of_ne hne, mul_zero]

/-- For every odd prime `p ≠ 2`, distinct entries of `padicCrossPolytopeCode p d` satisfy the
exact unit chordal-valuation identity
`‖(2 : ℚ_[p]) - 2 * piPadicInner (τ j) (τ k)‖ = 1`, since both `2 - 0 = 2` and
`2 - 2 * (-1) = 4` are $p$-adic units. -/
theorem norm_two_sub_two_mul_padicCrossPolytopeCode_of_ne {p d : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {j k : Fin (2 * d)} (hjk : j ≠ k) :
    ‖(2 : ℚ_[p]) - 2 *
      piPadicInner (padicCrossPolytopeCode p d j) (padicCrossPolytopeCode p d k)‖ = 1 := by
  rcases piPadicInner_padicCrossPolytopeCode_of_ne (p := p) hjk with h0 | hm1
  · rw [h0, mul_zero, sub_zero]
    exact padic_norm_two_eq_one_of_ne_two hp2
  · rw [hm1, show (2 : ℚ_[p]) - 2 * (-1) = 4 by ring]
    exact padic_norm_four_eq_one_of_ne_two hp2

/-- Complete pairwise valuation table for `padicCrossPolytopeCode p d` when `p ≠ 2`:
`‖(2 : ℚ_[p]) - 2 * piPadicInner (τ j) (τ k)‖` equals `0` on the diagonal and `1` off the
diagonal. -/
theorem norm_two_sub_two_mul_padicCrossPolytopeCode {p d : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (j k : Fin (2 * d)) :
    ‖(2 : ℚ_[p]) - 2 *
      piPadicInner (padicCrossPolytopeCode p d j) (padicCrossPolytopeCode p d k)‖ =
      if j = k then 0 else 1 := by
  split_ifs with hjk
  · subst hjk
    rw [piPadicInner_padicCrossPolytopeCode_self, mul_one, sub_self, norm_zero]
  · exact norm_two_sub_two_mul_padicCrossPolytopeCode_of_ne hp2 hjk

/-- For every odd prime `p ≠ 2` and dimension `d : ℕ`, `padicCrossPolytopeCode p d` is injective. -/
theorem padicCrossPolytopeCode_injective {p d : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Function.Injective (padicCrossPolytopeCode p d) := by
  intro j k hjk
  by_contra hne
  have h1 := norm_two_sub_two_mul_padicCrossPolytopeCode_of_ne (p := p) hp2 hne
  rw [hjk, piPadicInner_padicCrossPolytopeCode_self, mul_one, sub_self, norm_zero] at h1
  exact zero_ne_one h1

/-- For every odd prime `p ≠ 2` and dimension `d : ℕ`, `padicCrossPolytopeCode p d` is a $p$-adic
kissing configuration (`θ = π / 3`) of size `2 * d` in `Fin d → ℚ_[p]`. -/
theorem padicCrossPolytopeCode_kissing_code {p d : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (∀ j : Fin (2 * d), ‖padicCrossPolytopeCode p d j‖ = 1) ∧
    (∀ j : Fin (2 * d),
      piPadicInner (padicCrossPolytopeCode p d j) (padicCrossPolytopeCode p d j) = 1) ∧
    ∀ j k : Fin (2 * d), j ≠ k →
      2 * (1 - Real.cos (Real.pi / 3)) ≤
        ‖(2 : ℚ_[p]) - 2 *
          piPadicInner (padicCrossPolytopeCode p d j) (padicCrossPolytopeCode p d k)‖ :=
  ⟨norm_padicCrossPolytopeCode p d, piPadicInner_padicCrossPolytopeCode_self p d, fun _ _ hjk ↦ by
    rw [two_mul_one_sub_cos_pi_div_three,
      norm_two_sub_two_mul_padicCrossPolytopeCode_of_ne hp2 hjk]⟩

end BasisAndCrossPolytope

/-! ### 2. Explicit tight Pfender test function and joint satisfiability on `Fin d → ℚ_[p]` -/

section TightPfenderWitness

/-- Explicit step test function certifying the upper bound `2 * d` with equality on
`padicCrossPolytopeCode p d` (`p ≠ 2`, `1 ≤ d`). -/
noncomputable def padicCrossPolytopeTestFun (d : ℕ) (r : ℝ) : ℝ :=
  if r < 1 then 1 - 1 / (2 * (d : ℝ)) else -(1 / (2 * (d : ℝ)))

/-- Definitional formula for `Papers.arxiv_2503_05654.padicCrossPolytopeTestFun`. -/
theorem padicCrossPolytopeTestFun_def (d : ℕ) (r : ℝ) :
    padicCrossPolytopeTestFun d r =
      if r < 1 then 1 - 1 / (2 * (d : ℝ)) else -(1 / (2 * (d : ℝ))) :=
  rfl

@[simp, grind =]
theorem padicCrossPolytopeTestFun_zero (d : ℕ) :
    padicCrossPolytopeTestFun d 0 = 1 - 1 / (2 * (d : ℝ)) := by
  simp [padicCrossPolytopeTestFun_def]

/-- For `1 ≤ r`, `padicCrossPolytopeTestFun d r = -(1 / (2 * d))`. -/
theorem padicCrossPolytopeTestFun_of_one_le (d : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    padicCrossPolytopeTestFun d r = -(1 / (2 * (d : ℝ))) := by
  rw [padicCrossPolytopeTestFun_def]
  split_ifs with hlt
  · exfalso; linarith
  · rfl

/-- Exact vanishing of the double sum of `padicCrossPolytopeTestFun d` on
`padicCrossPolytopeCode p d` for every odd prime `p ≠ 2` and positive dimension `1 ≤ d`. -/
theorem sum_padicCrossPolytopeTestFun_eq_zero {p d : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hd : 1 ≤ d) :
    (∑ j : Fin (2 * d), ∑ k : Fin (2 * d),
      padicCrossPolytopeTestFun d
        ‖(2 : ℚ_[p]) - 2 *
          piPadicInner (padicCrossPolytopeCode p d j) (padicCrossPolytopeCode p d k)‖) = 0 := by
  have hd_ne : (2 : ℝ) * (d : ℝ) ≠ 0 := by positivity
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  rw [piPadicInner_padicCrossPolytopeCode_self, mul_one, sub_self, norm_zero,
    padicCrossPolytopeTestFun_zero]
  have hoff :
      (∑ k ∈ Finset.univ.erase j,
        padicCrossPolytopeTestFun d
          ‖(2 : ℚ_[p]) - 2 *
            piPadicInner (padicCrossPolytopeCode p d j) (padicCrossPolytopeCode p d k)‖) =
        (((2 * d - 1 : ℕ) : ℝ)) * (-(1 / (2 * (d : ℝ)))) := by
    have hcongr :
        ∀ k ∈ (Finset.univ : Finset (Fin (2 * d))).erase j,
          padicCrossPolytopeTestFun d
            ‖(2 : ℚ_[p]) - 2 *
              piPadicInner (padicCrossPolytopeCode p d j) (padicCrossPolytopeCode p d k)‖ =
            -(1 / (2 * (d : ℝ))) := fun k hk ↦ by
      rw [norm_two_sub_two_mul_padicCrossPolytopeCode_of_ne hp2 (Finset.ne_of_mem_erase hk).symm,
        padicCrossPolytopeTestFun_of_one_le d le_rfl]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hoff, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  field_simp [hd_ne]
  ring

/-- **Joint satisfiability and exact tightness of the $p$-adic Pfender kissing bound**: for every
odd prime `p ≠ 2` and positive dimension `1 ≤ d`, the `2 * d`-vector cross-polytope configuration
`padicCrossPolytopeCode p d` in `Fin d → ℚ_[p]`, shift constant `c = 1 / (2 * d)`, and test
function `padicCrossPolytopeTestFun d` satisfy all hypotheses of the $p$-adic Pfender bound at
`θ = π / 3` simultaneously and achieve exact equality `(2 * d : ℝ) = (φ 0 + c) / c = 1 / c`. -/
theorem padicCrossPolytope_pfender_tight {p d : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hd : 1 ≤ d) :
    let τ := padicCrossPolytopeCode p d
    let c : ℝ := 1 / (2 * (d : ℝ))
    let φ := padicCrossPolytopeTestFun d
    (∀ j : Fin (2 * d), ‖τ j‖ = 1) ∧
    (∀ j : Fin (2 * d), piPadicInner (τ j) (τ j) = 1) ∧
    (∀ j k : Fin (2 * d), j ≠ k →
      2 * (1 - Real.cos (Real.pi / 3)) ≤ ‖(2 : ℚ_[p]) - 2 * piPadicInner (τ j) (τ k)‖) ∧
    0 < c ∧
    0 ≤ (∑ j : Fin (2 * d), ∑ k : Fin (2 * d),
      φ ‖(2 : ℚ_[p]) - 2 * piPadicInner (τ j) (τ k)‖) ∧
    (∀ r : ℝ, 2 * (1 - Real.cos (Real.pi / 3)) ≤ r → φ r + c ≤ 0) ∧
    φ 0 + c = 1 ∧
    ((2 * d : ℕ) : ℝ) = (φ 0 + c) / c ∧
    ((2 * d : ℕ) : ℝ) = 1 / c := by
  dsimp only
  have hcode := padicCrossPolytopeCode_kissing_code (p := p) (d := d) hp2
  have hc_pos : (0 : ℝ) < 1 / (2 * (d : ℝ)) := by positivity
  have hd_ne : (2 : ℝ) * (d : ℝ) ≠ 0 := by positivity
  refine ⟨hcode.1, hcode.2.1, hcode.2.2, hc_pos, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sum_padicCrossPolytopeTestFun_eq_zero hp2 hd]
  · intro r hr
    rw [two_mul_one_sub_cos_pi_div_three] at hr
    rw [padicCrossPolytopeTestFun_of_one_le d hr, neg_add_cancel]
  · rw [padicCrossPolytopeTestFun_zero, sub_add_cancel]
  · rw [padicCrossPolytopeTestFun_zero, sub_add_cancel, one_div_one_div, Nat.cast_mul,
      Nat.cast_ofNat]
  · rw [one_div_one_div, Nat.cast_mul, Nat.cast_ofNat]

/-- Local primality witness `Fact (Nat.Prime 3)` for concrete $3$-adic spherical code benchmarks. -/
local instance instFactPrimeThreeWitness : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- **Concrete $3$-adic `6`-point kissing witness in `Fin 3 → ℚ_[3]`**: `padicCrossPolytopeCode 3 3`
(`n = 6`), `c = 1 / 6`, and `padicCrossPolytopeTestFun 3` jointly satisfy every hypothesis of the
$p$-adic Pfender kissing bound and attain `(6 : ℝ) = (φ 0 + c) / c = 1 / c`. -/
theorem padicCrossPolytope_three_three_kissing_witness :
    ∃ (τ : Fin 6 → (Fin 3 → ℚ_[3])) (c : ℝ) (φ : ℝ → ℝ),
      Function.Injective τ ∧
      (∀ j : Fin 6, ‖τ j‖ = 1) ∧
      (∀ j : Fin 6, piPadicInner (τ j) (τ j) = 1) ∧
      (∀ j k : Fin 6, j ≠ k →
        2 * (1 - Real.cos (Real.pi / 3)) ≤ ‖(2 : ℚ_[3]) - 2 * piPadicInner (τ j) (τ k)‖) ∧
      0 < c ∧
      0 ≤ (∑ j : Fin 6, ∑ k : Fin 6, φ ‖(2 : ℚ_[3]) - 2 * piPadicInner (τ j) (τ k)‖) ∧
      (∀ r : ℝ, 2 * (1 - Real.cos (Real.pi / 3)) ≤ r → φ r + c ≤ 0) ∧
      φ 0 + c = 1 ∧
      (6 : ℝ) = (φ 0 + c) / c ∧
      (6 : ℝ) = 1 / c := by
  have hp3 : (3 : ℕ) ≠ 2 := by decide
  have hd3 : 1 ≤ (3 : ℕ) := by decide
  have htight := padicCrossPolytope_pfender_tight (p := 3) (d := 3) hp3 hd3
  refine ⟨padicCrossPolytopeCode 3 3, 1 / (2 * (3 : ℝ)), padicCrossPolytopeTestFun 3,
    padicCrossPolytopeCode_injective hp3, htight.1, htight.2.1, htight.2.2.1, htight.2.2.2.1,
    htight.2.2.2.2.1, htight.2.2.2.2.2.1, htight.2.2.2.2.2.2.1, ?_, ?_⟩
  · simpa using htight.2.2.2.2.2.2.2.1
  · simpa using htight.2.2.2.2.2.2.2.2

end TightPfenderWitness

/-! ### 3. Infinite-dimensional kissing configurations in `C₀(ℕ, ℚ_[p])` -/

section InfiniteDimensionalWitness

/-- Standard coordinate sequence family `j ↦ ZeroAtInftyContinuousMap.single j.1 1` of `n` vectors
in Kalisch's infinite-dimensional $p$-adic Hilbert space `C₀(ℕ, ℚ_[p])`. -/
noncomputable def c0BasisCode (p : ℕ) [Fact p.Prime] (n : ℕ) (j : Fin n) : C₀(ℕ, ℚ_[p]) :=
  ZeroAtInftyContinuousMap.single (j : ℕ) 1

/-- Definitional formula for `Papers.arxiv_2503_05654.c0BasisCode`. -/
theorem c0BasisCode_def (p : ℕ) [Fact p.Prime] (n : ℕ) (j : Fin n) :
    c0BasisCode p n j = ZeroAtInftyContinuousMap.single (j : ℕ) 1 :=
  rfl

@[simp, grind =]
theorem norm_c0BasisCode (p : ℕ) [Fact p.Prime] (n : ℕ) (j : Fin n) :
    ‖c0BasisCode p n j‖ = 1 := by
  simp [c0BasisCode_def]

@[simp, grind =]
theorem c0PadicInner_c0BasisCode_self (p : ℕ) [Fact p.Prime] (n : ℕ) (j : Fin n) :
    c0PadicInner (c0BasisCode p n j) (c0BasisCode p n j) = 1 := by
  simp [c0BasisCode_def]

/-- Distinct entries of `c0BasisCode p n` are orthogonal under `c0PadicInner`. -/
theorem c0PadicInner_c0BasisCode_eq_zero_of_ne {p : ℕ} [Fact p.Prime] {n : ℕ} {j k : Fin n}
    (hjk : j ≠ k) :
    c0PadicInner (c0BasisCode p n j) (c0BasisCode p n k) = 0 := by
  have hval : (j : ℕ) ≠ (k : ℕ) := Fin.val_ne_of_ne hjk
  rw [c0BasisCode_def, c0BasisCode_def, c0PadicInner_single_left,
    ZeroAtInftyContinuousMap.single_eq_of_ne hval, mul_zero]

/-- For every odd prime `p ≠ 2`, distinct entries of `c0BasisCode p n` satisfy
`‖(2 : ℚ_[p]) - 2 * c0PadicInner (τ j) (τ k)‖ = 1`. -/
theorem norm_two_sub_two_mul_c0BasisCode_of_ne {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {n : ℕ}
    {j k : Fin n} (hjk : j ≠ k) :
    ‖(2 : ℚ_[p]) - 2 * c0PadicInner (c0BasisCode p n j) (c0BasisCode p n k)‖ = 1 := by
  rw [c0PadicInner_c0BasisCode_eq_zero_of_ne hjk, mul_zero, sub_zero]
  exact padic_norm_two_eq_one_of_ne_two hp2

/-- In the infinite-dimensional $p$-adic Hilbert space `C₀(ℕ, ℚ_[p])` (`p ≠ 2`), `c0BasisCode p n`
provides an injective kissing configuration (`θ = π / 3`) of arbitrary finite cardinality `n`. -/
theorem c0BasisCode_kissing_code {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (n : ℕ) :
    Function.Injective (c0BasisCode p n) ∧
    (∀ j : Fin n, ‖c0BasisCode p n j‖ = 1) ∧
    (∀ j : Fin n, c0PadicInner (c0BasisCode p n j) (c0BasisCode p n j) = 1) ∧
    ∀ j k : Fin n, j ≠ k →
      2 * (1 - Real.cos (Real.pi / 3)) ≤
        ‖(2 : ℚ_[p]) - 2 * c0PadicInner (c0BasisCode p n j) (c0BasisCode p n k)‖ := by
  refine ⟨fun j k hjk ↦ ?_, norm_c0BasisCode p n, c0PadicInner_c0BasisCode_self p n,
    fun _ _ hjk ↦ ?_⟩
  · by_contra hne
    have h1 := norm_two_sub_two_mul_c0BasisCode_of_ne (p := p) hp2 hne
    rw [hjk, c0PadicInner_c0BasisCode_self, mul_one, sub_self, norm_zero] at h1
    exact zero_ne_one h1
  · rw [two_mul_one_sub_cos_pi_div_three, norm_two_sub_two_mul_c0BasisCode_of_ne hp2 hjk]

end InfiniteDimensionalWitness

/-! ### 4. Separation of norm threshold from inner-product threshold and ultrametric obstructions -/

section SeparationAndObstructions

/-- Local primality witness `Fact (Nat.Prime 2)` for $2$-adic spherical code separation and
obstruction theorems. -/
local instance instFactPrimeTwoWitness : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Local primality witness `Fact (Nat.Prime 5)` for the $5$-adic odd-prime separation witness. -/
local instance instFactPrimeFiveWitness : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- **Dyadic non-reversibility witness in `Fin 2 → ℚ_[2]`**: the standard basis pair
`τ = padicBasisCode 2 2` has unit norms, unit self-inner products, and satisfies the chordal
norm-separation inequality `Real.sqrt (2 * (1 - Real.cos (Real.pi / 3))) ≤ ‖τ j - τ k‖` for
`j ≠ k`, while failing the inner-product separation inequality
`2 * (1 - Real.cos (Real.pi / 3)) ≤ ‖(2 : ℚ_[2]) - 2 * piPadicInner (τ 0) (τ 1)‖`. -/
theorem exists_padic_norm_sep_not_inner_sep_two :
    ∃ τ : Fin 2 → (Fin 2 → ℚ_[2]),
      (∀ j : Fin 2, ‖τ j‖ = 1) ∧
      (∀ j : Fin 2, piPadicInner (τ j) (τ j) = 1) ∧
      (∀ j k : Fin 2, j ≠ k →
        Real.sqrt (2 * (1 - Real.cos (Real.pi / 3))) ≤ ‖τ j - τ k‖) ∧
      ‖(2 : ℚ_[2]) - 2 * piPadicInner (τ 0) (τ 1)‖ <
        2 * (1 - Real.cos (Real.pi / 3)) := by
  refine ⟨padicBasisCode 2 2, norm_padicBasisCode 2 2, piPadicInner_padicBasisCode_self 2 2,
    fun j k hjk ↦ ?_, ?_⟩
  · rw [sqrt_two_mul_one_sub_cos_pi_div_three]
    have heval : ‖(padicBasisCode 2 2 j - padicBasisCode 2 2 k) j‖ = 1 := by
      simp [padicBasisCode_apply, hjk]
    exact heval ▸ norm_le_pi_norm (padicBasisCode 2 2 j - padicBasisCode 2 2 k) j
  · have h01 : (0 : Fin 2) ≠ 1 := by decide
    rw [piPadicInner_padicBasisCode_eq_zero_of_ne h01, mul_zero, sub_zero,
      two_mul_one_sub_cos_pi_div_three]
    have hp2 : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using Padic.norm_p (p := 2)
    rw [hp2]
    norm_num

/-- **Odd-prime non-reversibility witness in `Fin 3 → ℚ_[5]`**: using a $5$-adic root `z ∈ ℤ_[5]`
of `z ^ 2 + 1 = 0`, the pair `τ₀ = ![1, 0, 0]` and `τ₁ = ![1, 1, z]` has unit supremum norms,
unit self-inner products, and supremum distance `‖τ j - τ k‖ = 1 ≥ √(2 * (1 - cos (π / 3)))` for
`j ≠ k`, while `piPadicInner τ₀ τ₁ = 1` so `‖(2 : ℚ_[5]) - 2 * piPadicInner τ₀ τ₁‖ = 0 < 1`. -/
theorem exists_padic_norm_sep_not_inner_sep_five :
    ∃ τ : Fin 2 → (Fin 3 → ℚ_[5]),
      (∀ j : Fin 2, ‖τ j‖ = 1) ∧
      (∀ j : Fin 2, piPadicInner (τ j) (τ j) = 1) ∧
      (∀ j k : Fin 2, j ≠ k →
        Real.sqrt (2 * (1 - Real.cos (Real.pi / 3))) ≤ ‖τ j - τ k‖) ∧
      ‖(2 : ℚ_[5]) - 2 * piPadicInner (τ 0) (τ 1)‖ <
        2 * (1 - Real.cos (Real.pi / 3)) := by
  let F : Polynomial ℤ_[5] := Polynomial.X ^ 2 + 1
  have haeval : F.aeval (2 : ℤ_[5]) = (5 : ℤ_[5]) := by
    simp only [F, map_add, map_pow, map_one, Polynomial.aeval_X]
    norm_num
  have hderiv : F.derivative.aeval (2 : ℤ_[5]) = (4 : ℤ_[5]) := by
    simp only [F, Polynomial.derivative_add, Polynomial.derivative_X_pow, Polynomial.derivative_one,
      add_zero, Nat.cast_ofNat, map_mul, Polynomial.aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply]
    norm_num
  have hnorm5 : ‖(5 : ℤ_[5])‖ = (5 : ℝ)⁻¹ := by
    change ‖((5 : ℤ_[5]) : ℚ_[5])‖ = (5 : ℝ)⁻¹
    exact_mod_cast Padic.norm_p (p := 5)
  have hnorm4 : ‖(4 : ℤ_[5])‖ = 1 := by
    change ‖((4 : ℕ) : ℚ_[5])‖ = 1
    rw [Padic.norm_natCast_eq_one_iff]
    decide
  have hhensel : ‖F.aeval (2 : ℤ_[5])‖ < ‖F.derivative.aeval (2 : ℤ_[5])‖ ^ 2 := by
    rw [haeval, hderiv, hnorm5, hnorm4]
    norm_num
  obtain ⟨z, hz, -, -, -⟩ := hensels_lemma hhensel
  have hz_sq : ((z : ℚ_[5]) ^ 2) + 1 = 0 := by
    have hz' : z ^ 2 + 1 = 0 := by
      simpa only [F, map_add, map_pow, map_one, Polynomial.aeval_X] using hz
    have hcast := congrArg ((↑) : ℤ_[5] → ℚ_[5]) hz'
    simpa only [PadicInt.coe_add, PadicInt.coe_pow, PadicInt.coe_one, PadicInt.coe_zero] using hcast
  have hz_norm : ‖(z : ℚ_[5])‖ ≤ 1 := by simpa using z.norm_le_one
  let τ₀ : Fin 3 → ℚ_[5] := ![1, 0, 0]
  let τ₁ : Fin 3 → ℚ_[5] := ![1, 1, (z : ℚ_[5])]
  let τ : Fin 2 → (Fin 3 → ℚ_[5]) := fun j ↦ if j = 0 then τ₀ else τ₁
  refine ⟨τ, ?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
      · fin_cases i <;> simp [τ, τ₀]
      · simpa [τ, τ₀] using norm_le_pi_norm τ₀ 0
    · refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
      · fin_cases i
        · simp [τ, τ₁]
        · simp [τ, τ₁]
        · simpa [τ, τ₁] using hz_norm
      · simpa [τ, τ₁] using norm_le_pi_norm τ₁ 0
  · intro j
    fin_cases j
    · change piPadicInner τ₀ τ₀ = 1
      rw [piPadicInner_def, Fin.sum_univ_three]
      simp [τ₀]
    · change piPadicInner τ₁ τ₁ = 1
      have hsum : piPadicInner τ₁ τ₁ = 1 + 1 + (z : ℚ_[5]) * (z : ℚ_[5]) := by
        rw [piPadicInner_def, Fin.sum_univ_three]
        simp [τ₁]
      rw [hsum]
      linear_combination hz_sq
  · intro j k hjk
    rw [sqrt_two_mul_one_sub_cos_pi_div_three]
    have hc1 : ‖(τ j - τ k) 1‖ = 1 := by
      fin_cases j <;> fin_cases k
      · exact (hjk rfl).elim
      · simp [τ, τ₀, τ₁]
      · simp [τ, τ₀, τ₁]
      · exact (hjk rfl).elim
    exact hc1 ▸ norm_le_pi_norm (τ j - τ k) 1
  · have dinner : piPadicInner (τ 0) (τ 1) = 1 := by
      change piPadicInner τ₀ τ₁ = 1
      rw [piPadicInner_def, Fin.sum_univ_three]
      simp [τ₀, τ₁]
    rw [dinner, mul_one, sub_self, norm_zero, two_mul_one_sub_cos_pi_div_three]
    exact zero_lt_one

/-- **Dyadic unit-ball kissing bound**: for every dimension `d : ℕ` and vectors
`x, y : Fin d → ℚ_[2]` in the closed unit ball, `‖(2 : ℚ_[2]) - 2 * piPadicInner x y‖ ≤ 1 / 2` and
hence strictly below the kissing threshold `2 * (1 - Real.cos (Real.pi / 3)) = 1`. -/
theorem norm_two_sub_two_mul_dyadic_lt_kissing {d : ℕ} {x y : Fin d → ℚ_[2]} (hx : ‖x‖ ≤ 1)
    (hy : ‖y‖ ≤ 1) :
    ‖(2 : ℚ_[2]) - 2 * piPadicInner x y‖ ≤ 1 / 2 ∧
      ‖(2 : ℚ_[2]) - 2 * piPadicInner x y‖ < 2 * (1 - Real.cos (Real.pi / 3)) := by
  have hle : ‖(2 : ℚ_[2]) - 2 * piPadicInner x y‖ ≤ (2 : ℝ)⁻¹ :=
    (isPadicInnerProduct_padicPi 2 d).norm_two_sub_two_mul_le_inv_two_padic_two hx hy
  refine ⟨by simpa [one_div] using hle, ?_⟩
  rw [two_mul_one_sub_cos_pi_div_three]
  linarith

/-- **Dyadic kissing-number collapse**: for every dimension `d : ℕ`, `Fin d → ℚ_[2]` admits no
`2`-element $2$-adic spherical code at the kissing angle `θ = π / 3`. -/
theorem not_exists_two_point_dyadic_kissing_code (d : ℕ) :
    ¬ ∃ τ : Fin 2 → (Fin d → ℚ_[2]),
      (∀ j : Fin 2, ‖τ j‖ = 1) ∧
      (∀ j : Fin 2, piPadicInner (τ j) (τ j) = 1) ∧
      ∀ j k : Fin 2, j ≠ k →
        2 * (1 - Real.cos (Real.pi / 3)) ≤
          ‖(2 : ℚ_[2]) - 2 * piPadicInner (τ j) (τ k)‖ := by
  rintro ⟨τ, hnorm, -, hsep⟩
  have hlt := (norm_two_sub_two_mul_dyadic_lt_kissing (hnorm 0).le (hnorm 1).le).2
  exact not_le_of_gt hlt (hsep 0 1 (by decide))

/-- **Ultrametric obtuse-angle bound**: for every prime `p`, dimension `d : ℕ`, angular parameter
`θ : ℝ` with `Real.cos θ < 1 / 2`, and closed-unit-ball vectors `x, y : Fin d → ℚ_[p]`,
`‖(2 : ℚ_[p]) - 2 * piPadicInner x y‖ < 2 * (1 - Real.cos θ)`. -/
theorem norm_two_sub_two_mul_lt_of_cos_lt_half {p d : ℕ} [Fact p.Prime] {θ : ℝ}
    (hcos : Real.cos θ < 1 / 2) {x y : Fin d → ℚ_[p]} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖(2 : ℚ_[p]) - 2 * piPadicInner x y‖ < 2 * (1 - Real.cos θ) := by
  have hle : ‖(2 : ℚ_[p]) - 2 * piPadicInner x y‖ ≤ 1 :=
    (isPadicInnerProduct_padicPi p d).norm_two_sub_two_mul_le_one hx hy
  linarith

/-- **Ultrametric obtuse-angle collapse**: for every prime `p`, dimension `d : ℕ`, and angle `θ`
with `Real.cos θ < 1 / 2`, `Fin d → ℚ_[p]` admits no `2`-element $p$-adic `(d, 2, θ)`-spherical
code. -/
theorem not_exists_two_point_padic_code_of_cos_lt_half (p d : ℕ) [Fact p.Prime] {θ : ℝ}
    (hcos : Real.cos θ < 1 / 2) :
    ¬ ∃ τ : Fin 2 → (Fin d → ℚ_[p]),
      (∀ j : Fin 2, ‖τ j‖ = 1) ∧
      (∀ j : Fin 2, piPadicInner (τ j) (τ j) = 1) ∧
      ∀ j k : Fin 2, j ≠ k →
        2 * (1 - Real.cos θ) ≤ ‖(2 : ℚ_[p]) - 2 * piPadicInner (τ j) (τ k)‖ := by
  rintro ⟨τ, hnorm, -, hsep⟩
  exact not_le_of_gt (norm_two_sub_two_mul_lt_of_cos_lt_half hcos (hnorm 0).le (hnorm 1).le)
    (hsep 0 1 (by decide))

end SeparationAndObstructions

/-! ### 5. Proof-display composition check on the tight $3$-adic cross-polytope witness -/

section ProofDisplayBenchmark

attribute [local instance] instFactPrimeThreeWitness

/-- On the tight `6`-point $3$-adic kissing witness `τ = padicCrossPolytopeCode 3 3` with
`φ = padicCrossPolytopeTestFun 3`, `c = 1 / 6`, and `ψ r = φ r + c`, off-diagonal values satisfy
`φ ‖(2 : ℚ_[3]) - 2 * piPadicInner (τ 0) (τ 1)‖ < 0` and the composed double sum
`∑ j, ∑ k, ψ (φ ‖2 - 2 * piPadicInner (τ j) (τ k)‖)` (`36`) differs strictly from the uncomposed
shifted sum `∑ j, ∑ k, (φ ‖2 - 2 * piPadicInner (τ j) (τ k)‖ + c)` (`6`). -/
theorem not_eq_comp_psi_phi_witness :
    let τ := padicCrossPolytopeCode 3 3
    let c : ℝ := 1 / 6
    let φ := padicCrossPolytopeTestFun 3
    let ψ : ℝ → ℝ := fun r ↦ φ r + c
    φ ‖(2 : ℚ_[3]) - 2 * piPadicInner (τ 0) (τ 1)‖ < 0 ∧
      (∑ j : Fin 6, ∑ k : Fin 6, ψ (φ ‖(2 : ℚ_[3]) - 2 * piPadicInner (τ j) (τ k)‖)) ≠
        ∑ j : Fin 6, ∑ k : Fin 6, (φ ‖(2 : ℚ_[3]) - 2 * piPadicInner (τ j) (τ k)‖ + c) := by
  dsimp only
  have hp3 : (3 : ℕ) ≠ 2 := by decide
  have h01 : (0 : Fin 6) ≠ 1 := by decide
  refine ⟨?_, ?_⟩
  · rw [norm_two_sub_two_mul_padicCrossPolytopeCode_of_ne (p := 3) (d := 3) hp3 h01,
      padicCrossPolytopeTestFun_of_one_le 3 le_rfl]
    norm_num
  · have hcomp_one (j k : Fin 6) :
        padicCrossPolytopeTestFun 3
          (padicCrossPolytopeTestFun 3
            ‖(2 : ℚ_[3]) - 2 *
              piPadicInner (padicCrossPolytopeCode 3 3 j) (padicCrossPolytopeCode 3 3 k)‖) +
          1 / 6 = 1 := by
      rw [norm_two_sub_two_mul_padicCrossPolytopeCode (p := 3) (d := 3) hp3 j k]
      split_ifs
      · rw [padicCrossPolytopeTestFun_zero, padicCrossPolytopeTestFun_def]
        norm_num
      · rw [padicCrossPolytopeTestFun_of_one_le 3 le_rfl, padicCrossPolytopeTestFun_def]
        norm_num
    have hlhs :
        (∑ j : Fin 6, ∑ k : Fin 6,
          (padicCrossPolytopeTestFun 3
            (padicCrossPolytopeTestFun 3
              ‖(2 : ℚ_[3]) - 2 *
                piPadicInner (padicCrossPolytopeCode 3 3 j) (padicCrossPolytopeCode 3 3 k)‖) +
            1 / 6)) = 36 := by
      simp_rw [hcomp_one]
      norm_num
    have hrhs :
        (∑ j : Fin 6, ∑ k : Fin 6,
          (padicCrossPolytopeTestFun 3
            ‖(2 : ℚ_[3]) - 2 *
              piPadicInner (padicCrossPolytopeCode 3 3 j) (padicCrossPolytopeCode 3 3 k)‖ +
            1 / 6)) = 6 := by
      simp_rw [Finset.sum_add_distrib]
      have hsum0 := sum_padicCrossPolytopeTestFun_eq_zero (p := 3) (d := 3) hp3 (by decide)
      rw [hsum0, zero_add]
      norm_num
    rw [hlhs, hrhs]
    norm_num

end ProofDisplayBenchmark

end PadicWitnesses

/-! ### 6. Euclidean polarization and Gegenbauer parameter `n = 1` boundary benchmarks -/

section EuclideanBenchmark

/-- Off the unit sphere in `EuclideanSpace ℝ (Fin d)` (`1 ≤ d`), the unit-sphere polarization
formula `⟪τ, ω⟫ = (2 - ‖τ - ω‖ ^ 2) / 2` does not hold for all `τ, ω`, witnessed by the nonzero
vector `τ = ω = EuclideanSpace.single ⟨0, _⟩ 2` where `⟪τ, τ⟫ = 4 ≠ 1`. -/
theorem not_forall_inner_eq_two_sub_norm_sub_sq_div_two {d : ℕ} (hd : 1 ≤ d) :
    ¬ ∀ τ ω : EuclideanSpace ℝ (Fin d), ⟪τ, ω⟫ = (2 - ‖τ - ω‖ ^ 2) / 2 := by
  intro h
  let v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ 2
  have hv := h v v
  have hnorm : ‖v‖ = 2 := by simp [v]
  have hinner : ⟪v, v⟫ = 4 := by
    rw [real_inner_self_eq_norm_sq, hnorm]
    norm_num
  rw [hinner, sub_self, norm_zero] at hv
  norm_num at hv

end EuclideanBenchmark

section GegenbauerBenchmarks

open Polynomial

/-- At parameter `n = 1` and degree `k = 2`, the Gegenbauer three-term recurrence denominator
`k + n - 3` equals `0`. -/
theorem sphericalGegenbauer_denom_eq_zero_at_one_two :
    ((2 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) - 3 = 0 := by
  norm_num

/-- At parameter `n = 1` and degree `k = 2`, no real-valued function `G₂` on `[-1, 1]` satisfies
the cleared-denominator Gegenbauer three-term recurrence
`(k + n - 3) * G₂ r = (2 * k + n - 4) * r * G₁(r) - (k - 1) * G₀(r)` starting from
`G₀ = sphericalGegenbauerPoly ℝ 1 0` and `G₁ = sphericalGegenbauerPoly ℝ 1 1`. -/
theorem not_exists_gegenbauer_step_dim_one :
    ¬ ∃ G₂ : ℝ → ℝ, ∀ r ∈ Set.Icc (-1 : ℝ) 1,
      (((2 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) - 3) * G₂ r =
        (2 * ((2 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) - 4) * r *
          (sphericalGegenbauerPoly ℝ 1 1).eval r -
        (((2 : ℕ) : ℝ) - 1) * (sphericalGegenbauerPoly ℝ 1 0).eval r := by
  rintro ⟨G₂, hG₂⟩
  have h0 := hG₂ 0 ⟨by norm_num, by norm_num⟩
  simp only [sphericalGegenbauerPoly_one, sphericalGegenbauerPoly_zero, eval_X, eval_one] at h0
  norm_num at h0

/-- At parameter `D = 1`, the Gegenbauer weight `r ↦ (1 - r ^ 2) ^ ((1 - 3) / 2) = (1 - r ^ 2)⁻¹`
is not interval-integrable on `[-1, 1]`, confirming sharpness of the hypothesis `2 ≤ D` in
`Polynomial.intervalIntegrable_sphericalGegenbauerWeight_mul`. -/
theorem not_intervalIntegrable_gegenbauerWeight_dim_one :
    ¬ IntervalIntegrable (fun r : ℝ ↦ (1 - r ^ 2) ^ (((1 : ℝ) - 3) / 2))
      MeasureTheory.volume (-1) 1 := by
  intro hint
  have hint01 : IntervalIntegrable (fun r : ℝ ↦ (1 - r ^ 2) ^ (((1 : ℝ) - 3) / 2))
      MeasureTheory.volume 0 1 :=
    hint.mono_set (by
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1), Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc (by norm_num) le_rfl)
  have hsub : IntervalIntegrable (fun u : ℝ ↦ (1 - (1 - u) ^ 2) ^ (-1 : ℝ))
      MeasureTheory.volume 0 1 := by
    have hcomp := hint01.comp_sub_left 1
    simpa [show ((1 : ℝ) - 3) / 2 = -1 by norm_num] using hcomp.symm
  have hint_ioo : MeasureTheory.IntegrableOn (fun u : ℝ ↦ (1 - (1 - u) ^ 2) ^ (-1 : ℝ))
      (Set.Ioo 0 1) MeasureTheory.volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hsub
  have hmeas : MeasureTheory.AEStronglyMeasurable (fun u : ℝ ↦ (2 : ℝ)⁻¹ * u ^ (-1 : ℝ))
      (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (((continuousOn_id' (Set.Ioo (0 : ℝ) 1)).rpow_const
      fun u hu ↦ Or.inl (ne_of_gt hu.1)).const_mul (2 : ℝ)⁻¹).aestronglyMeasurable
      measurableSet_Ioo
  have hdom : MeasureTheory.IntegrableOn (fun u : ℝ ↦ (2 : ℝ)⁻¹ * u ^ (-1 : ℝ))
      (Set.Ioo 0 1) MeasureTheory.volume := by
    refine hint_ioo.mono' hmeas
      ((MeasureTheory.ae_restrict_iff' measurableSet_Ioo).mpr <| Filter.Eventually.of_forall
        fun u hu ↦ ?_)
    have hu0 : 0 < u := hu.1
    have hu2 : 0 < 2 - u := by linarith [hu.2]
    have hprod_pos : 0 < 1 - (1 - u) ^ 2 := by
      rw [show 1 - (1 - u) ^ 2 = u * (2 - u) by ring]
      exact mul_pos hu0 hu2
    have hle : 1 - (1 - u) ^ 2 ≤ 2 * u := by nlinarith [sq_nonneg u]
    rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hu0.le _)),
      Real.rpow_neg_one, Real.rpow_neg_one, ← mul_inv]
    exact inv_anti₀ hprod_pos hle
  have hrpow : MeasureTheory.IntegrableOn (fun u : ℝ ↦ u ^ (-1 : ℝ))
      (Set.Ioo 0 1) MeasureTheory.volume := by
    have hfun : (fun u : ℝ ↦ (2 : ℝ) * ((2 : ℝ)⁻¹ * u ^ (-1 : ℝ))) =
        fun u : ℝ ↦ u ^ (-1 : ℝ) := by
      ext u
      ring
    exact hfun ▸ hdom.const_mul (2 : ℝ)
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one] at hrpow
  norm_num at hrpow

end GegenbauerBenchmarks

end Papers.arxiv_2503_05654
