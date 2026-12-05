/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun Gao, "Some results related to
   Macaulay's Theorem about Hilbert functions and applications", arXiv:2512.21590,
   https://arxiv.org/abs/2512.21590. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2512_21590/README.md.
-/

public import Papers.arxiv_2512_21590.BihomogeneousHermitian

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Sum of Norm Squares Multipliers, Signature Inequalities, and SOS Rank Bounds

This module formalizes Section 4 of Yun Gao, *Some results related to Macaulay's Theorem about
Hilbert functions and applications* (`arXiv:2512.21590v1`, CC0 1.0) under standard Lean axioms,
working directly on the canonical `PaperLib` carriers `MvPolynomial.normSqPoly`,
`MvPolynomial.hermitianSq`, `MvPolynomial.IsBihomogeneous`, `MvPolynomial.IsHermitianPoly`,
`MvPolynomial.IsHermitianSOS`, and `MvPolynomial.hermitianRank`:

1. **Positive-weight monomial expansion, automatic homogeneity, and SOS rank identity**:
   positive-weight expansion of `MvPolynomial.normSqPoly (n + 1) ^ l` and
   `MvPolynomial.hermitianSq f * MvPolynomial.normSqPoly (n + 1) ^ l` over degree-`l` monomials
   (`exists_pos_weights_normSqPoly_pow`, `exists_pos_weights_hermitianSq_mul_normSqPoly_pow`),
   automatic homogeneity of every component `h r` whenever `∑ r, MvPolynomial.hermitianSq (h r)`
   is `(D, D)`-bihomogeneous (`isHomogeneous_of_sum_hermitianSq_isBihomogeneous`), and equality of
   `MvPolynomial.hermitianRank (∑ r, MvPolynomial.hermitianSq (h r))` with the ideal Hilbert
   function $H_{I_h}(D)$ (`hermitianRank_sum_hermitianSq_eq_idealHilbertFun`).
2. **D'Angelo's ideal-piece containment**:
   if `(∑ i, |mPos i|² - ∑ j, |mNeg j|²) * ‖z‖^{2l} = ∑ r, |h r|²` with `mPos`, `mNeg`
   homogeneous of degree `d`, then in degree `d + l` one has $I_{m^-}(d + l) \subseteq
   I_{m^+}(d + l)$, $I_h(d + l) \subseteq I_{m^+}(d + l)$, $I_m(d + l) = I_{m^+}(d + l)$, and
   $I_{m^+}(d + l) \subseteq I_{m^-}(d + l) + I_h(d + l)$ (`dangelo_idealPiece_containment`).
3. **Degree-independent positive-signature lower bounds, negative-signature upper bounds, and
   SOS rank bounds**:
   lower bound $p \ge r_{(n)}|_0^l / \binom{n + l}{l}$
   (`hermitianSigPos_ge_div_choose_of_mul_normSqPoly_pow_sos`), negative-signature bound
   $q \le p \binom{n + l}{l} - p - p_{(n)}|_{-1}^{l - 1}$ for $l \ge 1$
   (`hermitianSigNeg_le_of_mul_normSqPoly_pow_sos`), two-sided SOS rank estimate
   $(p + q)_{(n)}|_0^l - q \binom{n + l}{l} \le R \le p \binom{n + l}{l}$
   (`sos_rank_bounds_of_mul_normSqPoly_pow_sos`), and a strictly indefinite witness achieving
   equality (`nonvacuous_indefinite_sos_witness`).

## Main declarations

* `Papers.arxiv_2512_21590.exists_pos_weights_normSqPoly_pow`,
  `exists_pos_weights_hermitianSq_mul_normSqPoly_pow`,
  `isHomogeneous_of_sum_hermitianSq_isBihomogeneous`,
  `hermitianRank_sum_hermitianSq_eq_idealHilbertFun`
* `Papers.arxiv_2512_21590.dangelo_idealPiece_containment`
* `Papers.arxiv_2512_21590.macaulayShift_hermitianRank_le_sigPos_mul_choose`,
  `hermitianSigPos_ge_div_choose_of_mul_normSqPoly_pow_sos`,
  `hermitianSigPos_ge_div_vars_of_mul_normSqPoly_sos`
* `Papers.arxiv_2512_21590.hermitianSigNeg_le_of_mul_normSqPoly_pow_sos`,
  `hermitianSigNeg_le_of_mul_normSqPoly_sos`,
  `hermitianSigNeg_le_of_mul_normSqPoly_sos_neg_one`,
  `counterexample_cor45_subscript_neg_l`, `counterexample_cor45_l_eq_zero`
* `Papers.arxiv_2512_21590.sos_rank_bounds_of_mul_normSqPoly_pow_eq_sum_hermitianSq`,
  `sos_rank_bounds_of_mul_normSqPoly_pow_sos`,
  `sos_rank_bounds_of_psd_mul_normSqPoly_pow_sos`,
  `sos_rank_bounds_of_isHermitianSOS_mul_normSqPoly_pow_sos`,
  `nonvacuous_indefinite_sos_witness`

## Source correspondence

* Yun Gao, *Some results related to Macaulay's Theorem about Hilbert functions and applications*,
  `arXiv:2512.21590v1` (`https://arxiv.org/abs/2512.21590`, CC0 1.0):
  * Section 4, Lemma 4.1 (`\label{contain}`, D'Angelo): `dangelo_idealPiece_containment`.
  * Section 4, Theorem 4.2: `macaulayShift_hermitianRank_le_sigPos_mul_choose`,
    `hermitianSigPos_ge_div_choose_of_mul_normSqPoly_pow_sos`,
    `hermitianSigPos_ge_div_vars_of_mul_normSqPoly_sos`.
  * Section 4, Propositions 4.3 and 4.4: proved in
    `Papers.arxiv_2512_21590.MacaulayOperators` (`macaulayShift_neg_one_pred_le_sub`,
    `macaulayShift_neg_one_mono`) and applied in `hermitianSigNeg_le_of_mul_normSqPoly_pow_sos`.
  * Section 4, Corollary 4.5: `hermitianSigNeg_le_of_mul_normSqPoly_pow_sos`,
    `hermitianSigNeg_le_of_mul_normSqPoly_sos`,
    `hermitianSigNeg_le_of_mul_normSqPoly_sos_neg_one`.
  * Section 4, Theorem 4.6 and positive semi-definite remark:
    `sos_rank_bounds_of_mul_normSqPoly_pow_eq_sum_hermitianSq`,
    `sos_rank_bounds_of_mul_normSqPoly_pow_sos`,
    `sos_rank_bounds_of_psd_mul_normSqPoly_pow_sos`,
    `sos_rank_bounds_of_isHermitianSOS_mul_normSqPoly_pow_sos`.

## Formalization Notes

* Section 4, Corollary 4.5 (`\label{Cor}`, lines 348--352 of `arXiv:2512.21590v1`):
  1. The displayed statement writes $p_{(n - 1)}|_{-l}^{l - 1}$ (and $p_{(n - 1)}|_{-l}^{-1}$ at
     $l = 1$) with lower shift $-l$, whereas the proof on line 357 derives
     $q \le p C_{n - 1 + l}^l - p - p_{(n - 1)}|_{-1}^{l - 1}$ with lower shift $-1$ via
     Propositions 4.3 and 4.4. On $\mathbb{C}^7$ ($n = 6$, $d = 1$, $l = 2$),
     $M(z, \bar{z}) = |z_0|^2 + |z_1|^2$ has $(p, q) = (2, 0)$ and $M \|z\|^4$ is a sum of
     squared norms, yet $2 \binom{8}{2} - 2 - 2_{(6)}|_{-2}^1 = 56 - 2 - 55 = -1 < 0 = q$
     (`counterexample_cor45_subscript_neg_l`).
  2. Corollary 4.5 omits the hypothesis $l \ge 1$ required by Proposition 4.3. On
     $\mathbb{C}^2$ ($n = 1$, $d = 1$, $l = 0$), $M(z, \bar{z}) = |z_0|^2$ has $(p, q) = (1, 0)$
     and $M \|z\|^0 = |z_0|^2$, yet $1 \binom{1}{0} - 1 - 1_{(1)}|_{-1}^{-1} = 1 - 1 - 1 = -1 <
     0 = q$ (`counterexample_cor45_l_eq_zero`).
  Formalized with lower shift `-1` and `1 ≤ l` in `hermitianSigNeg_le_of_mul_normSqPoly_pow_sos`,
  with the sharp $l = 1$ bound $q \le p n - p_{(n)}|_{-1}^0$
  (`hermitianSigNeg_le_of_mul_normSqPoly_sos`) and its corollary
  $q \le p n - p_{(n)}|_{-1}^{-1}$ (`hermitianSigNeg_le_of_mul_normSqPoly_sos_neg_one`); see
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2512_21590

open MvPolynomial Finset Matrix

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 1. Positive-weight monomial expansion, automatic homogeneity, and SOS rank identity -/

private lemma finsupp_degree_eq_zero_iff {n : ℕ} {α : Fin (n + 1) →₀ ℕ} :
    α.degree = 0 ↔ α = 0 := by
  rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply,
    Finsupp.sum_fintype _ _ fun _ ↦ zero_smul ℕ (1 : ℕ)]
  simp only [smul_eq_mul, mul_one, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies]
  exact ⟨fun h ↦ Finsupp.ext h, fun h j ↦ by simp [h]⟩

private lemma isBihomogeneous_normSqPoly_pow (n l : ℕ) :
    MvPolynomial.IsBihomogeneous l l (MvPolynomial.normSqPoly (n + 1) ^ l) := by
  induction l with
  | zero => simpa using MvPolynomial.isBihomogeneous_C (n + 1) (1 : ℂ)
  | succ l ih =>
    rw [pow_succ]
    exact ih.mul (MvPolynomial.isBihomogeneous_normSqPoly (n + 1))

private lemma isHermitianSOS_normSqPoly_pow (n l : ℕ) :
    MvPolynomial.IsHermitianSOS (MvPolynomial.normSqPoly (n + 1) ^ l) := by
  induction l with
  | zero => simpa using MvPolynomial.isHermitianSOS_one
  | succ l ih =>
    rw [pow_succ]
    exact ih.mul (MvPolynomial.isHermitianSOS_normSqPoly (n + 1))

private lemma normSqPoly_eq_sum_hermitianSq_X (n : ℕ) :
    MvPolynomial.normSqPoly (n + 1) =
      ∑ j : Fin (n + 1), MvPolynomial.hermitianSq (MvPolynomial.X j) := by
  rw [MvPolynomial.normSqPoly_def]
  simp_rw [← MvPolynomial.hermitianSq_X]

/-- **Positive-weight monomial expansion of `‖z‖^{2l}`**: for all `n, l : ℕ`,
`MvPolynomial.normSqPoly (n + 1) ^ l` expands with strictly positive real weights over
`{MvPolynomial.hermitianSq (monomial α.1 1) | α ∈ monomialExpFinset n l}`. -/
theorem exists_pos_weights_normSqPoly_pow (n l : ℕ) :
    ∃ w : monomialExpFinset n l → ℝ, (∀ α, 0 < w α) ∧
      MvPolynomial.normSqPoly (n + 1) ^ l =
        ∑ α : monomialExpFinset n l, (w α : ℂ) • MvPolynomial.hermitianSq (monomial α.1 1) := by
  classical
  induction l with
  | zero =>
    refine ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, ?_⟩
    have h0mem : (0 : Fin (n + 1) →₀ ℕ) ∈ monomialExpFinset n 0 :=
      mem_monomialExpFinset.mpr (map_zero _)
    rw [pow_zero, Finset.sum_eq_single ⟨0, h0mem⟩]
    · simp [MvPolynomial.hermitianSq_def]
    · intro α _ hne
      have hα0 : α.1 = 0 := finsupp_degree_eq_zero_iff.mp (mem_monomialExpFinset.mp α.2)
      exact (hne (Subtype.ext hα0)).elim
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  | succ l ih =>
    obtain ⟨w, hw_pos, hw_eq⟩ := ih
    let step : monomialExpFinset n l × Fin (n + 1) → monomialExpFinset n (l + 1) :=
      fun p ↦ ⟨p.1.1 + Finsupp.single p.2 1, mem_monomialExpFinset.mpr (by
        rw [map_add, mem_monomialExpFinset.mp p.1.2, Finsupp.degree_single])⟩
    let w' : monomialExpFinset n (l + 1) → ℝ := fun β ↦
      ∑ p ∈ Finset.univ.filter (fun p ↦ step p = β), w p.1
    refine ⟨w', fun β ↦ ?_, ?_⟩
    · have hβ_ne : β.1 ≠ 0 := by
        intro h0
        have hdeg := mem_monomialExpFinset.mp β.2
        rw [h0, map_zero] at hdeg
        omega
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (n + 1), β.1 j₀ ≠ 0 := by
        by_contra! hall
        exact hβ_ne (Finsupp.ext hall)
      let α₀_fun : Fin (n + 1) →₀ ℕ := β.1 - Finsupp.single j₀ 1
      have hle : Finsupp.single j₀ 1 ≤ β.1 := fun k ↦ by
        by_cases hk : j₀ = k
        · subst hk; simp; omega
        · simp [hk]
      have hadd : α₀_fun + Finsupp.single j₀ 1 = β.1 := tsub_add_cancel_of_le hle
      have hα₀_deg : α₀_fun.degree = l := by
        have h1 : (α₀_fun + Finsupp.single j₀ 1).degree = l + 1 := by
          rw [hadd]; exact mem_monomialExpFinset.mp β.2
        rw [map_add, Finsupp.degree_single] at h1
        omega
      let p₀ : monomialExpFinset n l × Fin (n + 1) :=
        ⟨⟨α₀_fun, mem_monomialExpFinset.mpr hα₀_deg⟩, j₀⟩
      have hp₀_mem : p₀ ∈ Finset.univ.filter (fun p ↦ step p = β) := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Subtype.ext hadd⟩
      exact Finset.sum_pos' (fun p _ ↦ (hw_pos p.1).le) ⟨p₀, hp₀_mem, hw_pos p₀.1⟩
    · rw [pow_succ, hw_eq, normSqPoly_eq_sum_hermitianSq_X, Finset.sum_mul]
      have hprod_sum :
          (∑ α : monomialExpFinset n l,
              ((w α : ℂ) • MvPolynomial.hermitianSq (monomial α.1 1)) *
                ∑ j : Fin (n + 1), MvPolynomial.hermitianSq (MvPolynomial.X j)) =
            ∑ p : monomialExpFinset n l × Fin (n + 1),
              (w p.1 : ℂ) • MvPolynomial.hermitianSq (monomial (step p).1 1) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_mul_assoc, ← MvPolynomial.hermitianSq_mul, MvPolynomial.X,
          monomial_mul_monomial, one_mul]
      rw [hprod_sum,
        ← Finset.sum_fiberwise_of_maps_to (g := step) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      have hcongr :
          (∑ p ∈ Finset.univ.filter (fun p ↦ step p = β),
              (w p.1 : ℂ) • MvPolynomial.hermitianSq (monomial (step p).1 1)) =
            ∑ p ∈ Finset.univ.filter (fun p ↦ step p = β),
              (w p.1 : ℂ) • MvPolynomial.hermitianSq (monomial β.1 1) :=
        Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
      rw [hcongr, ← Finset.sum_smul]
      simp [w']

/-- **Positive-weight monomial expansion**: for every holomorphic polynomial `f` and `l : ℕ`,
`MvPolynomial.hermitianSq f * MvPolynomial.normSqPoly (n + 1) ^ l` expands with strictly
positive real weights over `{monomial α.1 1 * f | α ∈ monomialExpFinset n l}`. -/
theorem exists_pos_weights_hermitianSq_mul_normSqPoly_pow (n l : ℕ)
    (f : MvPolynomial (Fin (n + 1)) ℂ) :
    ∃ w : monomialExpFinset n l → ℝ, (∀ α, 0 < w α) ∧
      MvPolynomial.hermitianSq f * MvPolynomial.normSqPoly (n + 1) ^ l =
        ∑ α : monomialExpFinset n l,
          (w α : ℂ) • MvPolynomial.hermitianSq (monomial α.1 1 * f) := by
  obtain ⟨w, hw_pos, hw_eq⟩ := exists_pos_weights_normSqPoly_pow n l
  refine ⟨w, hw_pos, ?_⟩
  rw [hw_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [mul_smul_comm, ← MvPolynomial.hermitianSq_mul, mul_comm f]

/-- **Automatic homogeneity of SOS components**: if
`∑ r : κ, MvPolynomial.hermitianSq (h r)` is bihomogeneous of bidegree `(D, D)`, then every
`h r` is homogeneous of degree `D`. -/
theorem isHomogeneous_of_sum_hermitianSq_isBihomogeneous {n D : ℕ} {κ : Type*} [Fintype κ]
    {h : κ → MvPolynomial (Fin (n + 1)) ℂ}
    (hBihom : MvPolynomial.IsBihomogeneous D D (∑ r : κ, MvPolynomial.hermitianSq (h r)))
    (r : κ) :
    (h r).IsHomogeneous D := by
  intro α hα
  have hdiag : (∑ s : κ, MvPolynomial.hermitianSq (h s)).coeff (α.sumElim α) =
      ((∑ s : κ, Complex.normSq ((h s).coeff α) : ℝ) : ℂ) := by
    rw [coeff_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [coeff_sumElim_hermitianSq]
    change starRingEnd ℂ ((h s).coeff α) * (h s).coeff α = _
    rw [mul_comm, Complex.mul_conj]
  have hpos : 0 < ∑ s : κ, Complex.normSq ((h s).coeff α) :=
    Finset.sum_pos' (fun s _ ↦ Complex.normSq_nonneg _)
      ⟨r, Finset.mem_univ r, Complex.normSq_pos.mpr hα⟩
  have hne : (∑ s : κ, MvPolynomial.hermitianSq (h s)).coeff (α.sumElim α) ≠ 0 := by
    rw [hdiag, Complex.ofReal_ne_zero]
    exact hpos.ne'
  have hdeg := (hBihom (α.sumElim α) (mem_support_iff.mpr hne)).1
  rw [MvPolynomial.holoDeg_def] at hdeg
  have hsum : ∑ j : Fin (n + 1), α j = D := by simpa using hdeg
  change Finsupp.weight (fun _ ↦ (1 : ℕ)) α = D
  rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum]
  exact hsum

private lemma idealPiece_span_self_eq_span {n D : ℕ} {κ : Type*}
    (h : κ → MvPolynomial (Fin (n + 1)) ℂ) (hh : ∀ r, (h r).IsHomogeneous D) :
    ((Ideal.span (Set.range h)).restrictScalars ℂ).comap
        (homogeneousSubmodule (Fin (n + 1)) ℂ D).subtype =
      Submodule.span ℂ
        (Set.range fun r : κ ↦ (⟨h r, hh r⟩ : homogeneousSubmodule (Fin (n + 1)) ℂ D)) := by
  have hpiece := idealPiece_span_eq_span_monomial_mul ℂ n D 0 h hh
  change ((Ideal.span (Set.range h)).restrictScalars ℂ).comap
      (homogeneousSubmodule (Fin (n + 1)) ℂ (D + 0)).subtype =
    Submodule.span ℂ
      (Set.range fun r : κ ↦ (⟨h r, hh r⟩ : homogeneousSubmodule (Fin (n + 1)) ℂ (D + 0)))
  rw [hpiece]
  congr 1
  ext x
  simp only [Set.mem_range, Prod.exists]
  constructor
  · rintro ⟨⟨α, hα⟩, r, rfl⟩
    have hα0 : α = 0 := finsupp_degree_eq_zero_iff.mp (mem_monomialExpFinset.mp hα)
    subst hα0
    exact ⟨r, Subtype.ext (by simp)⟩
  · rintro ⟨r, rfl⟩
    have h0mem : (0 : Fin (n + 1) →₀ ℕ) ∈ monomialExpFinset n 0 :=
      mem_monomialExpFinset.mpr (map_zero _)
    exact ⟨⟨0, h0mem⟩, r, Subtype.ext (by simp)⟩

/-- **Rank of a sum of Hermitian squares equals the ideal Hilbert function**: for a finite family
`h` of degree-`D` homogeneous polynomials,
`MvPolynomial.hermitianRank (∑ r, MvPolynomial.hermitianSq (h r))` equals both
`idealHilbertFun ℂ n (Ideal.span (Set.range h)) D` and
`Module.finrank ℂ (Submodule.span ℂ (Set.range h))`. -/
theorem hermitianRank_sum_hermitianSq_eq_idealHilbertFun {n D : ℕ} {κ : Type*} [Fintype κ]
    {h : κ → MvPolynomial (Fin (n + 1)) ℂ} (hh : ∀ r, (h r).IsHomogeneous D) :
    MvPolynomial.hermitianRank (∑ r, MvPolynomial.hermitianSq (h r)) =
        idealHilbertFun ℂ n (Ideal.span (Set.range h)) D ∧
      MvPolynomial.hermitianRank (∑ r, MvPolynomial.hermitianSq (h r)) =
        Module.finrank ℂ (Submodule.span ℂ (Set.range h)) := by
  let e := Fintype.equivFin κ
  let h' : Fin (Fintype.card κ) → MvPolynomial (Fin (n + 1)) ℂ := h ∘ e.symm
  have heq : ∑ r : κ, MvPolynomial.hermitianSq (h r) =
      ∑ i : Fin (Fintype.card κ), MvPolynomial.hermitianSq (h' i) :=
    Fintype.sum_equiv e _ _ fun r ↦ by simp [h']
  have hrange : Set.range h' = Set.range h := e.symm.surjective.range_comp h
  have hrank_span :
      MvPolynomial.hermitianRank (∑ r, MvPolynomial.hermitianSq (h r)) =
        Module.finrank ℂ (Submodule.span ℂ (Set.range h)) := by
    rw [MvPolynomial.hermitianRank_eq_finrank_span_of_sos heq, hrange]
  let subSpan : Submodule ℂ (homogeneousSubmodule (Fin (n + 1)) ℂ D) :=
    Submodule.span ℂ (Set.range fun r : κ ↦ ⟨h r, hh r⟩)
  have hmap_sub :
      Submodule.map (homogeneousSubmodule (Fin (n + 1)) ℂ D).subtype subSpan =
        Submodule.span ℂ (Set.range h) := by
    rw [LinearMap.map_span]
    congr 1
    ext p
    simp
  have hfin_sub :
      Module.finrank ℂ subSpan = Module.finrank ℂ (Submodule.span ℂ (Set.range h)) := by
    rw [← hmap_sub]
    exact (Submodule.equivMapOfInjective _
      (homogeneousSubmodule (Fin (n + 1)) ℂ D).subtype_injective subSpan).finrank_eq
  have hhilb_eq :
      idealHilbertFun ℂ n (Ideal.span (Set.range h)) D = Module.finrank ℂ subSpan := by
    rw [idealHilbertFun_def, idealPiece_span_self_eq_span h hh]
  refine ⟨?_, hrank_span⟩
  rw [hrank_span, ← hfin_sub, ← hhilb_eq]

/-! ### 2. D'Angelo's ideal-piece containment (Lemma 4.1) -/

/-- **D'Angelo's ideal-piece containment**: if degree-`d` homogeneous families `mPos` and `mNeg`
satisfy `(∑ i, |mPos i|² - ∑ j, |mNeg j|²) * ‖z‖^{2l} = ∑ r, |h r|²`, then in degree `d + l` the
homogeneous pieces of the generated ideals satisfy
$I_{m^-}(d + l) \subseteq I_{m^+}(d + l)$, $I_h(d + l) \subseteq I_{m^+}(d + l)$,
$I_m(d + l) = I_{m^+}(d + l)$, and $I_{m^+}(d + l) \subseteq I_{m^-}(d + l) + I_h(d + l)$. -/
theorem dangelo_idealPiece_containment {n d l p q : ℕ}
    {mPos : Fin p → MvPolynomial (Fin (n + 1)) ℂ} (hmPos : ∀ i, (mPos i).IsHomogeneous d)
    {mNeg : Fin q → MvPolynomial (Fin (n + 1)) ℂ} (hmNeg : ∀ j, (mNeg j).IsHomogeneous d)
    {κ : Type*} [Fintype κ] {h : κ → MvPolynomial (Fin (n + 1)) ℂ}
    (hsos :
      (∑ i, MvPolynomial.hermitianSq (mPos i) - ∑ j, MvPolynomial.hermitianSq (mNeg j)) *
          MvPolynomial.normSqPoly (n + 1) ^ l =
        ∑ r, MvPolynomial.hermitianSq (h r)) :
    let piece (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) :
      Submodule ℂ (homogeneousSubmodule (Fin (n + 1)) ℂ (d + l)) :=
      (I.restrictScalars ℂ).comap (homogeneousSubmodule (Fin (n + 1)) ℂ (d + l)).subtype
    piece (Ideal.span (Set.range mNeg)) ≤ piece (Ideal.span (Set.range mPos)) ∧
      piece (Ideal.span (Set.range h)) ≤ piece (Ideal.span (Set.range mPos)) ∧
      piece (Ideal.span (Set.range (Sum.elim mPos mNeg))) =
        piece (Ideal.span (Set.range mPos)) ∧
      piece (Ideal.span (Set.range mPos)) ≤
        piece (Ideal.span (Set.range mNeg)) ⊔ piece (Ideal.span (Set.range h)) := by
  intro piece
  have hmAll : ∀ k : Fin p ⊕ Fin q, (Sum.elim mPos mNeg k).IsHomogeneous d := fun k ↦
    match k with
    | Sum.inl i => hmPos i
    | Sum.inr j => hmNeg j
  have hh_hom : ∀ r : κ, (h r).IsHomogeneous (d + l) := by
    have hM_bi : MvPolynomial.IsBihomogeneous d d
        (∑ i, MvPolynomial.hermitianSq (mPos i) - ∑ j, MvPolynomial.hermitianSq (mNeg j)) := by
      rw [← MvPolynomial.mem_bihomogeneousSubmodule_iff]
      refine Submodule.sub_mem _ ?_ ?_
      · exact Submodule.sum_mem _ fun i _ ↦
          MvPolynomial.mem_bihomogeneousSubmodule_iff.mpr (hmPos i).isBihomogeneous_hermitianSq
      · exact Submodule.sum_mem _ fun j _ ↦
          MvPolynomial.mem_bihomogeneousSubmodule_iff.mpr (hmNeg j).isBihomogeneous_hermitianSq
    have hBihom : MvPolynomial.IsBihomogeneous (d + l) (d + l)
        (∑ r, MvPolynomial.hermitianSq (h r)) := by
      rw [← hsos]
      exact hM_bi.mul (isBihomogeneous_normSqPoly_pow n l)
    exact isHomogeneous_of_sum_hermitianSq_isBihomogeneous hBihom
  obtain ⟨w, hw_pos, hw_eq⟩ := exists_pos_weights_normSqPoly_pow n l
  let F_pos : monomialExpFinset n l × Fin p → MvPolynomial (Fin (n + 1)) ℂ :=
    fun t ↦ monomial t.1.1 1 * mPos t.2
  have hF_pos : ∀ t, (F_pos t).IsHomogeneous (d + l) := fun t ↦ by
    have hmon : (monomial t.1.1 (1 : ℂ)).IsHomogeneous l :=
      isHomogeneous_monomial 1 (mem_monomialExpFinset.mp t.1.2)
    simpa [F_pos, add_comm] using hmon.mul (hmPos t.2)
  let G_rhs : (monomialExpFinset n l × Fin q) ⊕ κ → MvPolynomial (Fin (n + 1)) ℂ :=
    Sum.elim (fun t ↦ monomial t.1.1 1 * mNeg t.2) h
  have hG_rhs : ∀ s, (G_rhs s).IsHomogeneous (d + l) := by
    rintro (t | r)
    · have hmon : (monomial t.1.1 (1 : ℂ)).IsHomogeneous l :=
        isHomogeneous_monomial 1 (mem_monomialExpFinset.mp t.1.2)
      simpa [G_rhs, add_comm] using hmon.mul (hmNeg t.2)
    · exact hh_hom r
  let u_pos : monomialExpFinset n l × Fin p → ℝ := fun t ↦ w t.1
  let v_rhs : (monomialExpFinset n l × Fin q) ⊕ κ → ℝ :=
    Sum.elim (fun t ↦ w t.1) (fun _ ↦ 1)
  have hu_pos : ∀ t, 0 < u_pos t := fun t ↦ hw_pos t.1
  have hv_rhs : ∀ s, 0 < v_rhs s := by
    rintro (t | _)
    · exact hw_pos t.1
    · exact zero_lt_one
  have hpoly_eq :
      ∑ t : monomialExpFinset n l × Fin p, (u_pos t : ℂ) • MvPolynomial.hermitianSq (F_pos t) =
        ∑ s : (monomialExpFinset n l × Fin q) ⊕ κ,
          (v_rhs s : ℂ) • MvPolynomial.hermitianSq (G_rhs s) := by
    have hexpand_pos :
        (∑ i : Fin p, MvPolynomial.hermitianSq (mPos i)) * MvPolynomial.normSqPoly (n + 1) ^ l =
          ∑ t : monomialExpFinset n l × Fin p,
            (u_pos t : ℂ) • MvPolynomial.hermitianSq (F_pos t) := by
      rw [hw_eq, Finset.sum_mul, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [mul_smul_comm, ← MvPolynomial.hermitianSq_mul, mul_comm (mPos i)]
    have hexpand_neg :
        (∑ j : Fin q, MvPolynomial.hermitianSq (mNeg j)) * MvPolynomial.normSqPoly (n + 1) ^ l =
          ∑ t : monomialExpFinset n l × Fin q, (w t.1 : ℂ) •
            MvPolynomial.hermitianSq (monomial t.1.1 1 * mNeg t.2) := by
      rw [hw_eq, Finset.sum_mul, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [mul_smul_comm, ← MvPolynomial.hermitianSq_mul, mul_comm (mNeg j)]
    have hbal :
        (∑ i : Fin p, MvPolynomial.hermitianSq (mPos i)) * MvPolynomial.normSqPoly (n + 1) ^ l =
          (∑ j : Fin q, MvPolynomial.hermitianSq (mNeg j)) * MvPolynomial.normSqPoly (n + 1) ^ l +
            ∑ r, MvPolynomial.hermitianSq (h r) := by
      rw [sub_mul] at hsos
      exact sub_eq_iff_eq_add'.mp hsos
    rw [← hexpand_pos, hbal, hexpand_neg, Fintype.sum_sum_type]
    congr 1
    exact Finset.sum_congr rfl fun r _ ↦ by simp [v_rhs, G_rhs]
  have hgram_eq :
      ∑ t : monomialExpFinset n l × Fin p, (u_pos t : ℂ) • rankOneGram n (d + l) (F_pos t) =
        ∑ s : (monomialExpFinset n l × Fin q) ⊕ κ,
          (v_rhs s : ℂ) • rankOneGram n (d + l) (G_rhs s) := by
    have hmat_lhs :
        bihomCoeffMatrix n (d + l)
          (∑ t : monomialExpFinset n l × Fin p,
            (u_pos t : ℂ) • MvPolynomial.hermitianSq (F_pos t)) =
          ∑ t : monomialExpFinset n l × Fin p,
            (u_pos t : ℂ) • rankOneGram n (d + l) (F_pos t) := by
      rw [bihomCoeffMatrix_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by
        rw [bihomCoeffMatrix_smul, bihomCoeffMatrix_hermitianSq]
    have hmat_rhs :
        bihomCoeffMatrix n (d + l)
          (∑ s : (monomialExpFinset n l × Fin q) ⊕ κ,
            (v_rhs s : ℂ) • MvPolynomial.hermitianSq (G_rhs s)) =
          ∑ s : (monomialExpFinset n l × Fin q) ⊕ κ,
            (v_rhs s : ℂ) • rankOneGram n (d + l) (G_rhs s) := by
      rw [bihomCoeffMatrix_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by
        rw [bihomCoeffMatrix_smul, bihomCoeffMatrix_hermitianSq]
    rw [← hmat_lhs, ← hmat_rhs, hpoly_eq]
  have hpiece_pos : piece (Ideal.span (Set.range mPos)) =
      Submodule.span ℂ (Set.range fun t ↦ ⟨F_pos t, hF_pos t⟩) :=
    idealPiece_span_eq_span_monomial_mul ℂ n d l mPos hmPos
  have hpiece_neg : piece (Ideal.span (Set.range mNeg)) =
      Submodule.span ℂ (Set.range fun t : monomialExpFinset n l × Fin q ↦
        ⟨monomial t.1.1 1 * mNeg t.2, hG_rhs (Sum.inl t)⟩) :=
    idealPiece_span_eq_span_monomial_mul ℂ n d l mNeg hmNeg
  have hpiece_h : piece (Ideal.span (Set.range h)) =
      Submodule.span ℂ (Set.range fun r : κ ↦ ⟨h r, hh_hom r⟩) :=
    idealPiece_span_self_eq_span h hh_hom
  have hneg_le : piece (Ideal.span (Set.range mNeg)) ≤ piece (Ideal.span (Set.range mPos)) := by
    rw [hpiece_neg, hpiece_pos, Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    exact mem_span_of_sum_smul_rankOneGram_eq hF_pos hG_rhs hv_rhs hgram_eq (Sum.inl t)
  have hh_le : piece (Ideal.span (Set.range h)) ≤ piece (Ideal.span (Set.range mPos)) := by
    rw [hpiece_h, hpiece_pos, Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    exact mem_span_of_sum_smul_rankOneGram_eq hF_pos hG_rhs hv_rhs hgram_eq (Sum.inr r)
  have hall_eq :
      piece (Ideal.span (Set.range (Sum.elim mPos mNeg))) =
        piece (Ideal.span (Set.range mPos)) := by
    refine le_antisymm ?_ fun x hx ↦ Ideal.span_mono (by
      rintro _ ⟨i, rfl⟩
      exact ⟨Sum.inl i, rfl⟩) hx
    have hpiece_all := idealPiece_span_eq_span_monomial_mul ℂ n d l
      (Sum.elim mPos mNeg) hmAll
    dsimp only [piece]
    rw [hpiece_all, Submodule.span_le]
    rintro _ ⟨⟨α, i | j⟩, rfl⟩
    · change monomial α.1 (1 : ℂ) * mPos i ∈ Ideal.span (Set.range mPos)
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    · apply hneg_le
      change monomial α.1 (1 : ℂ) * mNeg j ∈ Ideal.span (Set.range mNeg)
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  have hpos_le_sup :
      piece (Ideal.span (Set.range mPos)) ≤
        piece (Ideal.span (Set.range mNeg)) ⊔ piece (Ideal.span (Set.range h)) := by
    rw [hpiece_pos, Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    have hmem := mem_span_of_sum_smul_rankOneGram_eq hG_rhs hF_pos hu_pos hgram_eq.symm t
    refine (Submodule.span_le.mpr ?_) hmem
    rintro _ ⟨t' | r, rfl⟩
    · apply Submodule.mem_sup_left
      rw [hpiece_neg]
      exact Submodule.subset_span ⟨t', rfl⟩
    · apply Submodule.mem_sup_right
      rw [hpiece_h]
      exact Submodule.subset_span ⟨r, rfl⟩
  exact ⟨hneg_le, hh_le, hall_eq, hpos_le_sup⟩

private lemma exists_signed_dangelo_decomp {n d l : ℕ}
    {M : MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℂ}
    (hbi : MvPolynomial.IsBihomogeneous d d M) (hM : MvPolynomial.IsHermitianPoly M)
    {κ : Type*} [Fintype κ] {h : κ → MvPolynomial (Fin (n + 1)) ℂ}
    (hsos : M * MvPolynomial.normSqPoly (n + 1) ^ l = ∑ r, MvPolynomial.hermitianSq (h r)) :
    let p := hermitianSigPos hM
    let q := hermitianSigNeg hM
    let piece (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) :
      Submodule ℂ (homogeneousSubmodule (Fin (n + 1)) ℂ (d + l)) :=
      (I.restrictScalars ℂ).comap (homogeneousSubmodule (Fin (n + 1)) ℂ (d + l)).subtype
    ∃ (mPos : Fin p → MvPolynomial (Fin (n + 1)) ℂ)
      (mNeg : Fin q → MvPolynomial (Fin (n + 1)) ℂ),
      (∀ i, (mPos i).IsHomogeneous d) ∧ (∀ j, (mNeg j).IsHomogeneous d) ∧
      LinearIndependent ℂ (Sum.elim mPos mNeg) ∧
      piece (Ideal.span (Set.range mNeg)) ≤ piece (Ideal.span (Set.range mPos)) ∧
      piece (Ideal.span (Set.range h)) ≤ piece (Ideal.span (Set.range mPos)) ∧
      piece (Ideal.span (Set.range (Sum.elim mPos mNeg))) =
        piece (Ideal.span (Set.range mPos)) ∧
      piece (Ideal.span (Set.range mPos)) ≤
        piece (Ideal.span (Set.range mNeg)) ⊔ piece (Ideal.span (Set.range h)) := by
  intro p q piece
  obtain ⟨mPos, mNeg, hli, hmPos, hmNeg, hM_eq⟩ :=
    exists_homogeneous_signedSOS_of_signature hM hbi
  have hsos' :
      (∑ i, MvPolynomial.hermitianSq (mPos i) - ∑ j, MvPolynomial.hermitianSq (mNeg j)) *
          MvPolynomial.normSqPoly (n + 1) ^ l =
        ∑ r, MvPolynomial.hermitianSq (h r) := by
    rwa [← hM_eq]
  obtain ⟨h1, h2, h3, h4⟩ := dangelo_idealPiece_containment hmPos hmNeg hsos'
  exact ⟨mPos, mNeg, hmPos, hmNeg, hli, h1, h2, h3, h4⟩

/-! ### 3. Degree-independent positive-signature lower bounds (Theorem 4.2) -/

/-- **Integer Macaulay lower bound on the positive inertia index**: if
`MvPolynomial.IsHermitianSOS (M * MvPolynomial.normSqPoly (n + 1) ^ l)`, then
`macaulayShift n 0 l (MvPolynomial.hermitianRank M) ≤ hermitianSigPos hM * (n + l).choose l`. -/
theorem macaulayShift_hermitianRank_le_sigPos_mul_choose {n d l : ℕ}
    {M : MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℂ}
    (hbi : MvPolynomial.IsBihomogeneous d d M) (hM : MvPolynomial.IsHermitianPoly M)
    (hsos : MvPolynomial.IsHermitianSOS (M * MvPolynomial.normSqPoly (n + 1) ^ l)) :
    macaulayShift n 0 l (MvPolynomial.hermitianRank M) ≤
      hermitianSigPos hM * (n + l).choose l := by
  obtain ⟨p', h, hsos_eq⟩ := hsos
  obtain ⟨mPos, mNeg, hmPos, hmNeg, hli, -, -, hpiece_eq, -⟩ :=
    exists_signed_dangelo_decomp hbi hM hsos_eq
  dsimp only at hpiece_eq
  let mAll : Fin (hermitianSigPos hM) ⊕ Fin (hermitianSigNeg hM) → MvPolynomial (Fin (n + 1)) ℂ :=
    Sum.elim mPos mNeg
  have hmAll : ∀ k, (mAll k).IsHomogeneous d := fun k ↦ match k with
    | Sum.inl i => hmPos i
    | Sum.inr j => hmNeg j
  have hhilb_eq : idealHilbertFun ℂ n (Ideal.span (Set.range mAll)) (d + l) =
      idealHilbertFun ℂ n (Ideal.span (Set.range mPos)) (d + l) := by
    rw [idealHilbertFun_def, idealHilbertFun_def, hpiece_eq]
  have hhilb_d : idealHilbertFun ℂ n (Ideal.span (Set.range mAll)) d =
      MvPolynomial.hermitianRank M := by
    rw [idealHilbertFun_span_eq_card ℂ n d mAll hmAll hli, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin]
    exact hermitianSigPos_add_hermitianSigNeg hM
  have hmac := idealHilbertFun_add_ge_macaulayShift ℂ n (Ideal.span (Set.range mAll))
    (isHomogeneous_span_of_isHomogeneous fun _ ⟨k, hk⟩ ↦ hk ▸ hmAll k) d l
  have hub := idealHilbertFun_span_add_le ℂ n d l mPos hmPos
  rw [Fintype.card_fin] at hub
  rw [hhilb_d, hhilb_eq] at hmac
  exact hmac.trans hub

/-- **Degree-independent positive-signature lower bound**: if `M` is `(d, d)`-bihomogeneous and
Hermitian and `MvPolynomial.IsHermitianSOS (M * MvPolynomial.normSqPoly (n + 1) ^ l)`, then
`(macaulayShift n 0 l (MvPolynomial.hermitianRank M) : ℝ) / ((n + l).choose l : ℝ) ≤
hermitianSigPos hM`. -/
theorem hermitianSigPos_ge_div_choose_of_mul_normSqPoly_pow_sos {n d l : ℕ}
    {M : MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℂ}
    (hbi : MvPolynomial.IsBihomogeneous d d M) (hM : MvPolynomial.IsHermitianPoly M)
    (hsos : MvPolynomial.IsHermitianSOS (M * MvPolynomial.normSqPoly (n + 1) ^ l)) :
    (macaulayShift n 0 l (MvPolynomial.hermitianRank M) : ℝ) / ((n + l).choose l : ℝ) ≤
      (hermitianSigPos hM : ℝ) := by
  have hch_pos : (0 : ℝ) < ((n + l).choose l : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_left l n))
  rw [div_le_iff₀ hch_pos]
  exact_mod_cast macaulayShift_hermitianRank_le_sigPos_mul_choose hbi hM hsos

/-- Single-multiplier specialization (`l = 1`) of the positive-signature lower bound: when
`MvPolynomial.IsHermitianSOS (M * MvPolynomial.normSqPoly (n + 1))`,
`(macaulayShift n 0 1 (MvPolynomial.hermitianRank M) : ℝ) / (n + 1 : ℝ) ≤ hermitianSigPos hM`. -/
theorem hermitianSigPos_ge_div_vars_of_mul_normSqPoly_sos {n d : ℕ}
    {M : MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℂ}
    (hbi : MvPolynomial.IsBihomogeneous d d M) (hM : MvPolynomial.IsHermitianPoly M)
    (hsos : MvPolynomial.IsHermitianSOS (M * MvPolynomial.normSqPoly (n + 1))) :
    (macaulayShift n 0 1 (MvPolynomial.hermitianRank M) : ℝ) / (n + 1 : ℝ) ≤
      (hermitianSigPos hM : ℝ) := by
  have hsos1 : MvPolynomial.IsHermitianSOS (M * MvPolynomial.normSqPoly (n + 1) ^ 1) := by
    simpa using hsos
  have h := hermitianSigPos_ge_div_choose_of_mul_normSqPoly_pow_sos hbi hM hsos1
  rw [Nat.choose_one_right] at h
  push_cast at h
  exact h

/-! ### 4. Negative-signature upper bounds and errata counterexamples (Corollary 4.5) -/

private lemma hermitianSigNeg_eq_zero_of_sigPos_eq_zero_of_sos {n d l : ℕ}
    {M : MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℂ}
    (hbi : MvPolynomial.IsBihomogeneous d d M) (hM : MvPolynomial.IsHermitianPoly M)
    (hp0 : hermitianSigPos hM = 0)
    (hsos : MvPolynomial.IsHermitianSOS (M * MvPolynomial.normSqPoly (n + 1) ^ l)) :
    hermitianSigNeg hM = 0 := by
  let p := hermitianSigPos hM
  let q := hermitianSigNeg hM
  by_contra hq_ne
  have hq_pos : 0 < q := Nat.pos_of_ne_zero hq_ne
  obtain ⟨p', h, hsos_eq⟩ := hsos
  obtain ⟨mPos, mNeg, -, hmNeg, hli, hneg_le, -, -, -⟩ :=
    exists_signed_dangelo_decomp hbi hM hsos_eq
  dsimp only at hneg_le
  have hrange_empty : Set.range mPos = ∅ := by
    ext x; simp [hp0]
  let j₀ : Fin q := ⟨0, hq_pos⟩
  let α₀ : Fin (n + 1) →₀ ℕ := Finsupp.single 0 l
  have hα₀_hom : (monomial α₀ (1 : ℂ)).IsHomogeneous l :=
    isHomogeneous_monomial 1 (by simp [α₀])
  have hprod_hom : (monomial α₀ (1 : ℂ) * mNeg j₀).IsHomogeneous (d + l) := by
    simpa [add_comm] using hα₀_hom.mul (hmNeg j₀)
  have hmem_neg : (⟨monomial α₀ (1 : ℂ) * mNeg j₀, hprod_hom⟩ :
      homogeneousSubmodule (Fin (n + 1)) ℂ (d + l)) ∈
      ((Ideal.span (Set.range mNeg)).restrictScalars ℂ).comap
        (homogeneousSubmodule (Fin (n + 1)) ℂ (d + l)).subtype :=
    Ideal.mul_mem_left (Ideal.span (Set.range mNeg)) _ (Ideal.subset_span ⟨j₀, rfl⟩)
  have hmem_pos := hneg_le hmem_neg
  change monomial α₀ (1 : ℂ) * mNeg j₀ ∈ Ideal.span (Set.range mPos) at hmem_pos
  rw [hrange_empty, Ideal.span_empty, Ideal.mem_bot] at hmem_pos
  have hmon_ne : monomial α₀ (1 : ℂ) ≠ 0 := by
    intro h0
    have := congrArg (fun φ : MvPolynomial (Fin (n + 1)) ℂ ↦ φ.coeff α₀) h0
    simp at this
  have hm_zero : mNeg j₀ = 0 := (mul_eq_zero.mp hmem_pos).resolve_left hmon_ne
  exact hli.ne_zero (Sum.inr j₀) hm_zero

/-- **Negative-signature upper bound under Euclidean norm-power SOS**: for `1 ≤ l` and
`MvPolynomial.IsHermitianSOS (M * MvPolynomial.normSqPoly (n + 1) ^ l)`, the signature `(p, q)` of
`M` satisfies `q ≤ p * (n + l).choose l - p - macaulayShift n (-1) ((l : ℤ) - 1) p`. -/
theorem hermitianSigNeg_le_of_mul_normSqPoly_pow_sos {n d l : ℕ}
    {M : MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℂ}
    (hbi : MvPolynomial.IsBihomogeneous d d M) (hM : MvPolynomial.IsHermitianPoly M) (hl : 1 ≤ l)
    (hsos : MvPolynomial.IsHermitianSOS (M * MvPolynomial.normSqPoly (n + 1) ^ l)) :
    (hermitianSigNeg hM : ℤ) ≤
      (hermitianSigPos hM : ℤ) * ((n + l).choose l : ℤ) - (hermitianSigPos hM : ℤ) -
        (macaulayShift n (-1) ((l : ℤ) - 1) (hermitianSigPos hM) : ℤ) := by
  let p := hermitianSigPos hM
  let q := hermitianSigNeg hM
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.zero_add l, Nat.choose_self, Nat.cast_one, mul_one, sub_self,
      macaulayShift_zero_left, Nat.cast_zero, sub_zero]
    rcases Nat.eq_zero_or_pos p with hp0 | hp_pos
    · have hq0 := hermitianSigNeg_eq_zero_of_sigPos_eq_zero_of_sos hbi hM hp0 hsos
      simp [hq0]
    · have hcard : Fintype.card (monomialExpFinset 0 d) = 1 := by
        rw [Fintype.card_coe, card_monomialExpFinset, zero_add, Nat.choose_self]
      have hsum : p + q ≤ 1 := by
        dsimp only [p, q]
        rw [hermitianSigPos_add_hermitianSigNeg hM,
          ← rank_bihomCoeffMatrix_eq_hermitianRank hbi hM]
        exact (Matrix.rank_le_card_height (bihomCoeffMatrix 0 d M)).trans hcard.le
      have hq0 : hermitianSigNeg hM = 0 := by omega
      simp [hq0]
  · have hub := macaulayShift_hermitianRank_le_sigPos_mul_choose hbi hM hsos
    rw [← hermitianSigPos_add_hermitianSigNeg hM] at hub
    have hub_int : (macaulayShift n 0 l (p + q) : ℤ) ≤ (p : ℤ) * ((n + l).choose l : ℤ) := by
      exact_mod_cast hub
    have hb3 := macaulayShift_neg_one_pred_le_sub hn hl (p + q)
    have hb4 : (macaulayShift n (-1) ((l : ℤ) - 1) p : ℤ) ≤
        (macaulayShift n (-1) ((l : ℤ) - 1) (p + q) : ℤ) :=
      Nat.cast_le.mpr (macaulayShift_neg_one_mono n ((l : ℤ) - 1) (Nat.le_add_right p q))
    push_cast at hb3
    linarith

/-- Sharp single-multiplier (`l = 1`) negative-signature upper bound: when
`MvPolynomial.IsHermitianSOS (M * MvPolynomial.normSqPoly (n + 1))`,
`q ≤ p * n - macaulayShift n (-1) 0 p`. -/
theorem hermitianSigNeg_le_of_mul_normSqPoly_sos {n d : ℕ}
    {M : MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℂ}
    (hbi : MvPolynomial.IsBihomogeneous d d M) (hM : MvPolynomial.IsHermitianPoly M)
    (hsos : MvPolynomial.IsHermitianSOS (M * MvPolynomial.normSqPoly (n + 1))) :
    (hermitianSigNeg hM : ℤ) ≤
      (hermitianSigPos hM : ℤ) * (n : ℤ) -
        (macaulayShift n (-1) 0 (hermitianSigPos hM) : ℤ) := by
  have hsos1 : MvPolynomial.IsHermitianSOS (M * MvPolynomial.normSqPoly (n + 1) ^ 1) := by
    simpa using hsos
  have h := hermitianSigNeg_le_of_mul_normSqPoly_pow_sos hbi hM le_rfl hsos1
  rw [Nat.choose_one_right, Nat.cast_add, Nat.cast_one, sub_self] at h
  linarith

/-- Single-multiplier (`l = 1`) negative-signature upper bound with upper shift `-1`: when
`MvPolynomial.IsHermitianSOS (M * MvPolynomial.normSqPoly (n + 1))`,
`q ≤ p * n - macaulayShift n (-1) (-1) p`. -/
theorem hermitianSigNeg_le_of_mul_normSqPoly_sos_neg_one {n d : ℕ}
    {M : MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℂ}
    (hbi : MvPolynomial.IsBihomogeneous d d M) (hM : MvPolynomial.IsHermitianPoly M)
    (hsos : MvPolynomial.IsHermitianSOS (M * MvPolynomial.normSqPoly (n + 1))) :
    (hermitianSigNeg hM : ℤ) ≤
      (hermitianSigPos hM : ℤ) * (n : ℤ) -
        (macaulayShift n (-1) (-1) (hermitianSigPos hM) : ℤ) := by
  have h0 := hermitianSigNeg_le_of_mul_normSqPoly_sos hbi hM hsos
  have hmono : (macaulayShift n (-1) (-1) (hermitianSigPos hM) : ℤ) ≤
      (macaulayShift n (-1) 0 (hermitianSigPos hM) : ℤ) :=
    Nat.cast_le.mpr (macaulayShift_mono_top n (-1) (by omega) _)
  linarith

/-- **Counterexample to lower-shift `-l` in the negative-signature bound**: on `ℂ⁷` (`n = 6`,
`d = 1`, `l = 2`), `M = |z_0|² + |z_1|²` satisfies `IsHermitianSOS (M * ‖z‖⁴)` with signature
`(p, q) = (2, 0)`, yet `p * (6 + 2).choose 2 - p - macaulayShift 6 (-2) 1 p = -1 < q`. -/
theorem counterexample_cor45_subscript_neg_l :
    let M : MvPolynomial (Fin 7 ⊕ Fin 7) ℂ :=
      MvPolynomial.hermitianSq (MvPolynomial.X 0) +
        MvPolynomial.hermitianSq (MvPolynomial.X 1)
    ∃ (hM : MvPolynomial.IsHermitianPoly M),
      MvPolynomial.IsBihomogeneous 1 1 M ∧
      MvPolynomial.IsHermitianSOS (M * MvPolynomial.normSqPoly 7 ^ 2) ∧
      hermitianSigPos hM = 2 ∧ hermitianSigNeg hM = 0 ∧
      (hermitianSigPos hM : ℤ) * ((6 + 2).choose 2 : ℤ) - (hermitianSigPos hM : ℤ) -
        (macaulayShift 6 (-2) ((2 : ℤ) - 1) (hermitianSigPos hM) : ℤ) <
        (hermitianSigNeg hM : ℤ) := by
  intro M
  let m : Fin 2 → MvPolynomial (Fin 7) ℂ := ![MvPolynomial.X 0, MvPolynomial.X 1]
  have hli : LinearIndependent ℂ (Sum.elim m (Fin.elim0 : Fin 0 → MvPolynomial (Fin 7) ℂ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc x
    rcases x with i | j
    · have h0 : c (Sum.inl 0) = 0 := by
        simpa [Fintype.sum_sum_type, Fin.sum_univ_two, m, Pi.single_eq_same,
          Pi.single_eq_of_ne] using
          congrArg (MvPolynomial.eval (Pi.single (0 : Fin 7) (1 : ℂ))) hc
      have h1 : c (Sum.inl 1) = 0 := by
        simpa [Fintype.sum_sum_type, Fin.sum_univ_two, m, Pi.single_eq_same,
          Pi.single_eq_of_ne] using
          congrArg (MvPolynomial.eval (Pi.single (1 : Fin 7) (1 : ℂ))) hc
      fin_cases i <;> assumption
    · exact j.elim0
  have hM_bi : MvPolynomial.IsBihomogeneous 1 1 M := by
    rw [← MvPolynomial.mem_bihomogeneousSubmodule_iff]
    exact Submodule.add_mem _
      (MvPolynomial.mem_bihomogeneousSubmodule_iff.mpr
        (isHomogeneous_X ℂ 0).isBihomogeneous_hermitianSq)
      (MvPolynomial.mem_bihomogeneousSubmodule_iff.mpr
        (isHomogeneous_X ℂ 1).isBihomogeneous_hermitianSq)
  have hM_sos : MvPolynomial.IsHermitianSOS M :=
    (MvPolynomial.isHermitianSOS_hermitianSq (MvPolynomial.X 0)).add
      (MvPolynomial.isHermitianSOS_hermitianSq (MvPolynomial.X 1))
  have hM : MvPolynomial.IsHermitianPoly M := hM_sos.isHermitianPoly
  have hM_eq : M = ∑ i, MvPolynomial.hermitianSq (m i) -
      ∑ j : Fin 0, MvPolynomial.hermitianSq (Fin.elim0 j) := by
    simp [M, m, Fin.sum_univ_two]
  obtain ⟨hp, hq⟩ := hermitianSig_eq_of_signedSOS hM hli hM_eq
  have hsos : MvPolynomial.IsHermitianSOS (M * MvPolynomial.normSqPoly 7 ^ 2) :=
    hM_sos.mul (isHermitianSOS_normSqPoly_pow 6 2)
  have hshift : macaulayShift 6 (-2) ((2 : ℤ) - 1) 2 = 55 := by
    let a : Finset.Icc 5 6 → ℕ := fun j ↦ j.1
    have hval : ∑ j : Finset.Icc 5 6, (a j).choose j.1 = 2 := by decide
    rw [macaulayShift_eq_sum_activeRep (by omega) (by omega) (fun _ _ hlt ↦ hlt)
      (fun _ ↦ le_rfl) hval (-2) ((2 : ℤ) - 1)]
    decide
  refine ⟨hM, hM_bi, hsos, hp, hq, ?_⟩
  rw [hp, hq, hshift]
  decide

/-- **Counterexample at `l = 0` to the negative-signature bound without `1 ≤ l`**: on `ℂ²`
(`n = 1`, `d = 1`, `l = 0`), `M = |z_0|²` satisfies `IsHermitianSOS (M * ‖z‖⁰)` with signature
`(p, q) = (1, 0)`, yet `p * (1 + 0).choose 0 - p - macaulayShift 1 (-1) (-1) p = -1 < q`. -/
theorem counterexample_cor45_l_eq_zero :
    let M : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ :=
      MvPolynomial.hermitianSq (MvPolynomial.X 0)
    ∃ (hM : MvPolynomial.IsHermitianPoly M),
      MvPolynomial.IsBihomogeneous 1 1 M ∧
      MvPolynomial.IsHermitianSOS (M * MvPolynomial.normSqPoly 2 ^ 0) ∧
      hermitianSigPos hM = 1 ∧ hermitianSigNeg hM = 0 ∧
      (hermitianSigPos hM : ℤ) * ((1 + 0).choose 0 : ℤ) - (hermitianSigPos hM : ℤ) -
        (macaulayShift 1 (-1) ((0 : ℤ) - 1) (hermitianSigPos hM) : ℤ) <
        (hermitianSigNeg hM : ℤ) := by
  intro M
  let m : Fin 1 → MvPolynomial (Fin 2) ℂ := ![MvPolynomial.X 0]
  have hli : LinearIndependent ℂ (Sum.elim m (Fin.elim0 : Fin 0 → MvPolynomial (Fin 2) ℂ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc x
    rcases x with i | j
    · have h0 : c (Sum.inl 0) = 0 := by
        simpa [Fintype.sum_sum_type, Fin.sum_univ_one, m] using
          congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ℂ)) hc
      fin_cases i; exact h0
    · exact j.elim0
  have hM_bi : MvPolynomial.IsBihomogeneous 1 1 M :=
    (isHomogeneous_X ℂ 0).isBihomogeneous_hermitianSq
  have hM_sos : MvPolynomial.IsHermitianSOS M :=
    MvPolynomial.isHermitianSOS_hermitianSq (MvPolynomial.X 0)
  have hM : MvPolynomial.IsHermitianPoly M := hM_sos.isHermitianPoly
  have hM_eq : M = ∑ i, MvPolynomial.hermitianSq (m i) -
      ∑ j : Fin 0, MvPolynomial.hermitianSq (Fin.elim0 j) := by
    simp [M, m]
  obtain ⟨hp, hq⟩ := hermitianSig_eq_of_signedSOS hM hli hM_eq
  have hsos : MvPolynomial.IsHermitianSOS (M * MvPolynomial.normSqPoly 2 ^ 0) :=
    hM_sos.mul (isHermitianSOS_normSqPoly_pow 1 0)
  have hshift : macaulayShift 1 (-1) ((0 : ℤ) - 1) 1 = 1 := by
    have h := macaulayShift_choose (n := 1) (m := 1) le_rfl le_rfl (-1) ((0 : ℤ) - 1)
    rw [Nat.choose_self] at h
    rw [h]
    decide
  refine ⟨hM, hM_bi, hsos, hp, hq, ?_⟩
  rw [hp, hq, hshift]
  decide

/-! ### 5. Two-sided SOS rank bounds and joint indefinite witness (Theorem 4.6) -/

/-- **Two-sided rank bounds for explicit sum-of-norm-squares representations**: if `M` has
bidegree `(d, d)` and signature `(p, q)`, and
`M * MvPolynomial.normSqPoly (n + 1) ^ l = ∑ r : κ, MvPolynomial.hermitianSq (h r)`, then
`R = Module.finrank ℂ (Submodule.span ℂ (Set.range h))` satisfies
`(macaulayShift n 0 l (p + q) : ℤ) - q * (n + l).choose l ≤ R` and `R ≤ p * (n + l).choose l`. -/
theorem sos_rank_bounds_of_mul_normSqPoly_pow_eq_sum_hermitianSq {n d l : ℕ}
    {M : MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℂ}
    (hbi : MvPolynomial.IsBihomogeneous d d M) (hM : MvPolynomial.IsHermitianPoly M)
    {κ : Type*} [Fintype κ] {h : κ → MvPolynomial (Fin (n + 1)) ℂ}
    (hsos : M * MvPolynomial.normSqPoly (n + 1) ^ l = ∑ r, MvPolynomial.hermitianSq (h r)) :
    let p := hermitianSigPos hM
    let q := hermitianSigNeg hM
    let R := Module.finrank ℂ (Submodule.span ℂ (Set.range h))
    (macaulayShift n 0 l (p + q) : ℤ) - (q : ℤ) * ((n + l).choose l : ℤ) ≤ (R : ℤ) ∧
      R ≤ p * (n + l).choose l := by
  intro p q R
  have hh_hom : ∀ r : κ, (h r).IsHomogeneous (d + l) := by
    have hBihom : MvPolynomial.IsBihomogeneous (d + l) (d + l)
        (∑ r, MvPolynomial.hermitianSq (h r)) := by
      rw [← hsos]
      exact hbi.mul (isBihomogeneous_normSqPoly_pow n l)
    exact isHomogeneous_of_sum_hermitianSq_isBihomogeneous hBihom
  have hR_eq : R = idealHilbertFun ℂ n (Ideal.span (Set.range h)) (d + l) := by
    have hpair := hermitianRank_sum_hermitianSq_eq_idealHilbertFun hh_hom
    exact hpair.2.symm.trans hpair.1
  obtain ⟨mPos, mNeg, hmPos, hmNeg, hli, -, hh_le_pos, hpiece_eq, hpos_le_sup⟩ :=
    exists_signed_dangelo_decomp hbi hM hsos
  dsimp only at hh_le_pos hpiece_eq hpos_le_sup
  let mAll : Fin p ⊕ Fin q → MvPolynomial (Fin (n + 1)) ℂ := Sum.elim mPos mNeg
  have hmAll : ∀ k, (mAll k).IsHomogeneous d := fun k ↦ match k with
    | Sum.inl i => hmPos i
    | Sum.inr j => hmNeg j
  have : Module.Finite ℂ (homogeneousSubmodule (Fin (n + 1)) ℂ (d + l)) :=
    Module.finite_of_finrank_pos (by
      rw [finrank_homogeneousSubmodule]; exact Nat.choose_pos (by omega))
  have hR_le_pos : R ≤ idealHilbertFun ℂ n (Ideal.span (Set.range mPos)) (d + l) := by
    rw [hR_eq, idealHilbertFun_def, idealHilbertFun_def]
    exact Submodule.finrank_mono hh_le_pos
  have hub_pos : idealHilbertFun ℂ n (Ideal.span (Set.range mPos)) (d + l) ≤
      p * (n + l).choose l := by
    simpa using idealHilbertFun_span_add_le ℂ n d l mPos hmPos
  have hub_neg : idealHilbertFun ℂ n (Ideal.span (Set.range mNeg)) (d + l) ≤
      q * (n + l).choose l := by
    simpa using idealHilbertFun_span_add_le ℂ n d l mNeg hmNeg
  have hpos_le_sum :
      idealHilbertFun ℂ n (Ideal.span (Set.range mPos)) (d + l) ≤
        idealHilbertFun ℂ n (Ideal.span (Set.range mNeg)) (d + l) + R := by
    rw [hR_eq, idealHilbertFun_def, idealHilbertFun_def, idealHilbertFun_def]
    have hsup := Submodule.finrank_mono hpos_le_sup
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq
      (((Ideal.span (Set.range mNeg)).restrictScalars ℂ).comap
        (homogeneousSubmodule (Fin (n + 1)) ℂ (d + l)).subtype)
      (((Ideal.span (Set.range h)).restrictScalars ℂ).comap
        (homogeneousSubmodule (Fin (n + 1)) ℂ (d + l)).subtype)
    omega
  have hhilb_m : idealHilbertFun ℂ n (Ideal.span (Set.range mAll)) (d + l) =
      idealHilbertFun ℂ n (Ideal.span (Set.range mPos)) (d + l) := by
    rw [idealHilbertFun_def, idealHilbertFun_def, hpiece_eq]
  have hhilb_d : idealHilbertFun ℂ n (Ideal.span (Set.range mAll)) d = p + q := by
    simpa [Fintype.card_sum, Fintype.card_fin] using
      idealHilbertFun_span_eq_card ℂ n d mAll hmAll hli
  have hmac := idealHilbertFun_add_ge_macaulayShift ℂ n (Ideal.span (Set.range mAll))
    (isHomogeneous_span_of_isHomogeneous fun _ ⟨k, hk⟩ ↦ hk ▸ hmAll k) d l
  rw [hhilb_d, hhilb_m] at hmac
  refine ⟨?_, hR_le_pos.trans hub_pos⟩
  have hnat : macaulayShift n 0 l (p + q) ≤ q * (n + l).choose l + R := by omega
  have hint : (macaulayShift n 0 l (p + q) : ℤ) ≤
      ((q * (n + l).choose l + R : ℕ) : ℤ) := Nat.cast_le.mpr hnat
  push_cast at hint
  linarith

/-- **Two-sided SOS rank bounds**: if `M` has bidegree `(d, d)` and signature `(p, q)`, and
`MvPolynomial.IsHermitianSOS (M * MvPolynomial.normSqPoly (n + 1) ^ l)`, then
`R = MvPolynomial.hermitianRank (M * MvPolynomial.normSqPoly (n + 1) ^ l)` satisfies
`(macaulayShift n 0 l (p + q) : ℤ) - q * (n + l).choose l ≤ R` and `R ≤ p * (n + l).choose l`. -/
theorem sos_rank_bounds_of_mul_normSqPoly_pow_sos {n d l : ℕ}
    {M : MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℂ}
    (hbi : MvPolynomial.IsBihomogeneous d d M) (hM : MvPolynomial.IsHermitianPoly M)
    (hsos : MvPolynomial.IsHermitianSOS (M * MvPolynomial.normSqPoly (n + 1) ^ l)) :
    let p := hermitianSigPos hM
    let q := hermitianSigNeg hM
    let R := MvPolynomial.hermitianRank (M * MvPolynomial.normSqPoly (n + 1) ^ l)
    (macaulayShift n 0 l (p + q) : ℤ) - (q : ℤ) * ((n + l).choose l : ℤ) ≤ (R : ℤ) ∧
      R ≤ p * (n + l).choose l := by
  intro p q R
  obtain ⟨p', h, hsos_eq⟩ := hsos
  have hR_eq : R = Module.finrank ℂ (Submodule.span ℂ (Set.range h)) := by
    dsimp only [R]
    exact MvPolynomial.hermitianRank_eq_finrank_span_of_sos hsos_eq
  rw [hR_eq]
  exact sos_rank_bounds_of_mul_normSqPoly_pow_eq_sum_hermitianSq hbi hM hsos_eq

/-- Positive semi-definite specialization (`q = 0`) of the SOS rank bounds: when `M` has zero
negative inertia index and
`MvPolynomial.IsHermitianSOS (M * MvPolynomial.normSqPoly (n + 1) ^ l)`,
`macaulayShift n 0 l (hermitianSigPos hM) ≤ R ∧ R ≤ hermitianSigPos hM * (n + l).choose l`. -/
theorem sos_rank_bounds_of_psd_mul_normSqPoly_pow_sos {n d l : ℕ}
    {M : MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℂ}
    (hbi : MvPolynomial.IsBihomogeneous d d M) (hM : MvPolynomial.IsHermitianPoly M)
    (hq : hermitianSigNeg hM = 0)
    (hsos : MvPolynomial.IsHermitianSOS (M * MvPolynomial.normSqPoly (n + 1) ^ l)) :
    macaulayShift n 0 l (hermitianSigPos hM) ≤
        MvPolynomial.hermitianRank (M * MvPolynomial.normSqPoly (n + 1) ^ l) ∧
      MvPolynomial.hermitianRank (M * MvPolynomial.normSqPoly (n + 1) ^ l) ≤
        hermitianSigPos hM * (n + l).choose l := by
  obtain ⟨hlb, hub⟩ := sos_rank_bounds_of_mul_normSqPoly_pow_sos hbi hM hsos
  rw [hq, add_zero, Nat.cast_zero, zero_mul, sub_zero, Nat.cast_le] at hlb
  exact ⟨hlb, hub⟩

/-- Positive semi-definite specialization when `M` itself is a Hermitian SOS: if
`MvPolynomial.IsHermitianSOS M`, then
`macaulayShift n 0 l (MvPolynomial.hermitianRank M) ≤ R` and
`R ≤ MvPolynomial.hermitianRank M * (n + l).choose l`. -/
theorem sos_rank_bounds_of_isHermitianSOS_mul_normSqPoly_pow_sos {n d l : ℕ}
    {M : MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℂ}
    (hbi : MvPolynomial.IsBihomogeneous d d M) (hMsos : MvPolynomial.IsHermitianSOS M) :
    macaulayShift n 0 l (MvPolynomial.hermitianRank M) ≤
        MvPolynomial.hermitianRank (M * MvPolynomial.normSqPoly (n + 1) ^ l) ∧
      MvPolynomial.hermitianRank (M * MvPolynomial.normSqPoly (n + 1) ^ l) ≤
        MvPolynomial.hermitianRank M * (n + l).choose l := by
  have hM := hMsos.isHermitianPoly
  have hq := hermitianSigNeg_eq_zero_of_sos hM hMsos
  have hp := hermitianSigPos_eq_hermitianRank_of_sos hM hMsos
  have hsos := hMsos.mul (isHermitianSOS_normSqPoly_pow n l)
  rw [← hp]
  exact sos_rank_bounds_of_psd_mul_normSqPoly_pow_sos hbi hM hq hsos

/-- **Joint strictly indefinite SOS witness**: on `ℂ²` (`n = 1`, `d = 2`, `l = 1`),
$M(z, \bar{z}) = |z_0^2|^2 + |z_1^2|^2 - |z_0 z_1|^2$ is `(2, 2)`-bihomogeneous Hermitian of
strictly indefinite signature `(2, 1)`, satisfies
$M(z, \bar{z}) \|z\|^2 = |z_0^3|^2 + |z_1^3|^2$ of SOS rank `2`, and achieves equality in the
negative-signature upper bound (`q = 1 = 2 * 1 - 1`). -/
theorem nonvacuous_indefinite_sos_witness :
    let M : MvPolynomial (Fin 2 ⊕ Fin 2) ℂ :=
      MvPolynomial.hermitianSq (MvPolynomial.X 0 ^ 2) +
        MvPolynomial.hermitianSq (MvPolynomial.X 1 ^ 2) -
        MvPolynomial.hermitianSq (MvPolynomial.X 0 * MvPolynomial.X 1)
    let h : Fin 2 → MvPolynomial (Fin 2) ℂ := ![MvPolynomial.X 0 ^ 3, MvPolynomial.X 1 ^ 3]
    MvPolynomial.IsBihomogeneous 2 2 M ∧
      ∃ (hM : MvPolynomial.IsHermitianPoly M),
        hermitianSigPos hM = 2 ∧
        hermitianSigNeg hM = 1 ∧
        M * MvPolynomial.normSqPoly 2 ^ 1 = ∑ r, MvPolynomial.hermitianSq (h r) ∧
        MvPolynomial.IsHermitianSOS (M * MvPolynomial.normSqPoly 2 ^ 1) ∧
        MvPolynomial.hermitianRank (M * MvPolynomial.normSqPoly 2 ^ 1) = 2 := by
  intro M h
  let mPos : Fin 2 → MvPolynomial (Fin 2) ℂ := ![MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2]
  let mNeg : Fin 1 → MvPolynomial (Fin 2) ℂ := ![MvPolynomial.X 0 * MvPolynomial.X 1]
  have hmPos : ∀ i, (mPos i).IsHomogeneous 2 := fun i ↦ by
    fin_cases i
    · simpa [mPos, sq] using (isHomogeneous_X ℂ (0 : Fin 2)).mul (isHomogeneous_X ℂ 0)
    · simpa [mPos, sq] using (isHomogeneous_X ℂ (1 : Fin 2)).mul (isHomogeneous_X ℂ 1)
  have hmNeg : ∀ j, (mNeg j).IsHomogeneous 2 := fun j ↦ by
    fin_cases j
    simpa [mNeg] using (isHomogeneous_X ℂ (0 : Fin 2)).mul (isHomogeneous_X ℂ 1)
  have hbi : MvPolynomial.IsBihomogeneous 2 2 M := by
    rw [← MvPolynomial.mem_bihomogeneousSubmodule_iff]
    refine Submodule.sub_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact MvPolynomial.mem_bihomogeneousSubmodule_iff.mpr (hmPos 0).isBihomogeneous_hermitianSq
    · exact MvPolynomial.mem_bihomogeneousSubmodule_iff.mpr (hmPos 1).isBihomogeneous_hermitianSq
    · exact MvPolynomial.mem_bihomogeneousSubmodule_iff.mpr (hmNeg 0).isBihomogeneous_hermitianSq
  have hM : MvPolynomial.IsHermitianPoly M :=
    ((MvPolynomial.isHermitianPoly_hermitianSq _).add
      (MvPolynomial.isHermitianPoly_hermitianSq _)).sub
      (MvPolynomial.isHermitianPoly_hermitianSq _)
  have hli : LinearIndependent ℂ (Sum.elim mPos mNeg) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc x
    have h0 : c (Sum.inl 0) = 0 := by
      simpa [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one, mPos, mNeg] using
        congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ℂ)) hc
    have h1 : c (Sum.inl 1) = 0 := by
      simpa [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one, mPos, mNeg] using
        congrArg (MvPolynomial.eval (![0, 1] : Fin 2 → ℂ)) hc
    have h2 : c (Sum.inr 0) = 0 := by
      simpa [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one, mPos, mNeg, h0, h1] using
        congrArg (MvPolynomial.eval (![1, 1] : Fin 2 → ℂ)) hc
    rcases x with i | j
    · fin_cases i <;> assumption
    · fin_cases j; exact h2
  have hM_eq : M = ∑ i, MvPolynomial.hermitianSq (mPos i) -
      ∑ j, MvPolynomial.hermitianSq (mNeg j) := by
    simp [M, mPos, mNeg, Fin.sum_univ_two]
  obtain ⟨hp, hq⟩ := hermitianSig_eq_of_signedSOS hM hli hM_eq
  have hsos_eq : M * MvPolynomial.normSqPoly 2 ^ 1 = ∑ r, MvPolynomial.hermitianSq (h r) := by
    apply MvPolynomial.eq_of_forall_evalConj_eq
    intro z
    simp only [M, h, pow_one, map_mul, map_sub, map_add, MvPolynomial.evalConj_normSqPoly,
      MvPolynomial.evalConj_hermitianSq, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_pow, eval_X, Complex.ofReal_pow, Complex.ofReal_mul]
    ring
  have hsos : MvPolynomial.IsHermitianSOS (M * MvPolynomial.normSqPoly 2 ^ 1) :=
    ⟨2, h, hsos_eq⟩
  have hh_li : LinearIndependent ℂ h := by
    rw [Fintype.linearIndependent_iff]
    intro c hc r
    have h0 : c 0 = 0 := by
      simpa [Fin.sum_univ_two, h] using
        congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ℂ)) hc
    have h1 : c 1 = 0 := by
      simpa [Fin.sum_univ_two, h] using
        congrArg (MvPolynomial.eval (![0, 1] : Fin 2 → ℂ)) hc
    fin_cases r <;> assumption
  have hrank : MvPolynomial.hermitianRank (M * MvPolynomial.normSqPoly 2 ^ 1) = 2 := by
    rw [MvPolynomial.hermitianRank_eq_finrank_span_of_sos hsos_eq, finrank_span_eq_card hh_li,
      Fintype.card_fin]
  exact ⟨hbi, hM, hp, hq, hsos_eq, hsos, hrank⟩

end Papers.arxiv_2512_21590
