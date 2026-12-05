module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Shkolnikov, Peter Petrov, "$PSL_2$
   tropicalization and lines on surfaces", arXiv:2503.10182, https://arxiv.org/abs/2503.10182.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_10182.PencilWitness
public import Papers.arxiv_2503_10182.SegreQuadric

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Explicit Bihomogeneous Witnesses and Universal Discriminant Nonvanishing

This module constructs concrete bihomogeneous witnesses over $\mathbb{C}$ proving that every
resultant and discriminant polynomial entering the genericity locus of Section 6 ("Lines on
surfaces") of Shkolnikov–Petrov (`arXiv:2503.10182`) is a nonzero polynomial in the surface
coefficients:

- **Resultant & Squarefreeness Criteria** (`binFormRes_ne_zero_of_no_common_root`,
  `natDegree_and_squarefree_of_card_roots`, `squarefree_comp_X_pow`): algebraic criteria for
  nonvanishing of binary form resultants and discriminants over $\mathbb{C}$.
- **Explicit Bihomogeneous Witnesses**:
  - `exists_bihomog_vDisc_disc_ne_zero`: for every $m \ge 2$, a bidegree-`(m, m)` form whose
    vertical discriminant `bihomogVDisc` has nonzero homogeneous discriminant.
  - `exists_bihomog_vRes_disc_ne_zero`: for every $m_1, m_2 \ge 1$, bidegree forms whose vertical
    resultant `bihomogVRes` has nonzero homogeneous discriminant.
  - `exists_bihomog_vDisc_vRes_res_ne_zero` & `exists_bihomog_triple_vRes_res_ne_zero`: witnesses
    for disjointness of ramification and triple-intersection loci.
- **Universal Polynomial Nonvanishing** (`CoeffIdx`, `IsGenericBihomogTuple`, `genericDiscPoly`,
  `genericDiscPoly_ne_zero`, `aeval_genericDiscPoly_ne_zero_implies_isGeneric`): packages all
  genericity conditions for $d > 3$ ($n \ge 2$, $\delta \in \{0, 1\}$) into a single nonzero
  polynomial $\mathcal{D}_{n,\delta} \neq 0$.
-/

namespace Papers.arxiv_2503_10182

open Polynomial Matrix

public section

/-! ### Part 1: Resultant Converse and Squarefreeness Helpers over $\mathbb{C}$ -/

private theorem sq_sub_dvd_of_eval_and_deriv_eq_zero {K : Type*} [Field K] {p : K[X]} {r : K}
    (hp0 : p.eval r = 0) (hp'0 : p.derivative.eval r = 0) :
    (X - C r) ^ 2 ∣ p := by
  obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr hp0
  rw [derivative_mul, derivative_X_sub_C, one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C,
    sub_self, zero_mul, add_zero] at hp'0
  obtain ⟨q₁, rfl⟩ := dvd_iff_isRoot.mpr hp'0
  exact ⟨q₁, by ring⟩

private theorem eval_and_deriv_eq_zero_of_sq_sub_dvd {K : Type*} [Field K] {p : K[X]} {r : K}
    (hdvd : (X - C r) ^ 2 ∣ p) : p.eval r = 0 ∧ p.derivative.eval r = 0 := by
  rcases hdvd with ⟨q, rfl⟩
  refine ⟨by simp, ?_⟩
  rw [derivative_mul, derivative_pow, derivative_X_sub_C]
  simp

private theorem squarefree_of_roots_nodup_C {p : ℂ[X]} (hp : p ≠ 0) (hnodup : p.roots.Nodup) :
    Squarefree p := by
  by_contra hnsq
  unfold Squarefree at hnsq
  push Not at hnsq
  rcases hnsq with ⟨q, hqq, hnu⟩
  have hq0 : q ≠ 0 := fun h0 => hp (zero_dvd_iff.mp (by simpa [h0] using hqq))
  have hdeg_pos := Polynomial.degree_pos_of_ne_zero_of_nonunit hq0 hnu
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root q hdeg_pos.ne'
  obtain ⟨q₁, rfl⟩ := dvd_iff_isRoot.mpr hr
  have hsq : (X - C r) ^ 2 ∣ p := dvd_trans ⟨q₁ ^ 2, by ring⟩ hqq
  have h2 : 2 ≤ p.roots.count r := by
    rw [count_roots, Polynomial.le_rootMultiplicity_iff hp]
    exact hsq
  have h1 : p.roots.count r ≤ 1 := Multiset.nodup_iff_count_le_one.mp hnodup r
  lia

/-- If a polynomial $p \in \mathbb{C}[X]$ of degree at most $D$ has nonzero degree-$D$ coefficient
and vanishes on a finite set of cardinality $D$, then $p$ has degree $D$ and is squarefree. -/
theorem natDegree_and_squarefree_of_card_roots {D : ℕ} {p : ℂ[X]}
    (hle : p.natDegree ≤ D) (hcD : p.coeff D ≠ 0)
    (s : Finset ℂ) (hcard : s.card = D) (hroots : ∀ z ∈ s, p.eval z = 0) :
    p.natDegree = D ∧ Squarefree p := by
  have hp : p ≠ 0 := fun h0 => hcD (by simp [h0])
  have hdeg : p.natDegree = D := le_antisymm hle (le_natDegree_of_ne_zero hcD)
  refine ⟨hdeg, squarefree_of_roots_nodup_C hp ?_⟩
  have hsub : s ⊆ p.roots.toFinset := fun z hz =>
    Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (hroots z hz))
  have hle1 : D ≤ p.roots.toFinset.card := hcard ▸ Finset.card_le_card hsub
  have hcard_roots : p.roots.card = D :=
    (Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits p)).symm.trans hdeg
  have hle2 : p.roots.toFinset.card ≤ p.roots.card := Multiset.toFinset_card_le p.roots
  have heq_card : p.roots.dedup.card = p.roots.card := by
    rw [← Multiset.card_toFinset]; lia
  have hdedup : p.roots.dedup = p.roots :=
    Multiset.eq_of_le_of_card_le (Multiset.dedup_le p.roots) heq_card.ge
  rw [← hdedup]
  exact Multiset.nodup_dedup p.roots

/-- Composing a squarefree polynomial $p \in \mathbb{C}[X]$ satisfying $p(0) \neq 0$ with $X^m$
($m \ge 1$) multiplies its degree by $m$ and preserves squarefreeness. -/
theorem squarefree_comp_X_pow {p : ℂ[X]} {m : ℕ} (hm : 1 ≤ m)
    (hp : Squarefree p) (h0 : p.eval 0 ≠ 0) :
    (p.comp (X ^ m)).natDegree = m * p.natDegree ∧ Squarefree (p.comp (X ^ m)) := by
  have hp_ne : p ≠ 0 := hp.ne_zero
  have hdeg : (p.comp (X ^ m)).natDegree = m * p.natDegree := by
    rw [natDegree_comp, natDegree_X_pow, mul_comm]
  have hcomp_ne : p.comp (X ^ m) ≠ 0 := by
    by_cases hp_deg0 : p.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hp_deg0] at hp_ne ⊢
      simpa using hp_ne
    · intro hc0
      have hd := congrArg natDegree hc0
      rw [hdeg, natDegree_zero] at hd
      exact mul_ne_zero (by lia) hp_deg0 hd
  refine ⟨hdeg, ?_⟩
  by_contra hnsq
  unfold Squarefree at hnsq
  push Not at hnsq
  rcases hnsq with ⟨q, hqq, hnu⟩
  have hq0 : q ≠ 0 := fun hz => hcomp_ne (zero_dvd_iff.mp (by simpa [hz] using hqq))
  obtain ⟨r, hr⟩ :=
    IsAlgClosed.exists_root q (Polynomial.degree_pos_of_ne_zero_of_nonunit hq0 hnu).ne'
  obtain ⟨q₁, rfl⟩ := dvd_iff_isRoot.mpr hr
  have hsq : (X - C r) ^ 2 ∣ p.comp (X ^ m) := dvd_trans ⟨q₁ ^ 2, by ring⟩ hqq
  obtain ⟨hev0, hder0⟩ := eval_and_deriv_eq_zero_of_sq_sub_dvd hsq
  rw [eval_comp, eval_pow, eval_X] at hev0
  have hr_ne : r ≠ 0 := fun hr0 => h0 (by simpa [hr0, zero_pow (by lia : m ≠ 0)] using hev0)
  rw [derivative_comp, derivative_X_pow, eval_mul, eval_comp, eval_pow, eval_X,
    eval_mul, eval_C, eval_pow, eval_X] at hder0
  have hfac_ne : (m : ℂ) * r ^ (m - 1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by lia)) (pow_ne_zero _ hr_ne)
  have hp'_ev0 : p.derivative.eval (r ^ m) = 0 := (mul_eq_zero.mp hder0).resolve_left hfac_ne
  have hsq_rm := sq_sub_dvd_of_eval_and_deriv_eq_zero hev0 hp'_ev0
  rw [sq] at hsq_rm
  have hdeg_u := Polynomial.natDegree_eq_zero_of_isUnit (hp (X - C (r ^ m)) hsq_rm)
  rw [natDegree_X_sub_C] at hdeg_u
  exact one_ne_zero hdeg_u

/-- Converse to `binFormRes_ne_zero_implies_no_common_root` over $\mathbb{C}$: if two complex
binary forms have no common nonzero root in $\mathbb{C}^2$, then their resultant is nonzero. -/
theorem binFormRes_ne_zero_of_no_common_root {d₁ d₂ : ℕ}
    {H₁ : Fin (d₁ + 1) → ℂ} {H₂ : Fin (d₂ + 1) → ℂ}
    (hno : ∀ v₀ v₁ : ℂ, (v₀ ≠ 0 ∨ v₁ ≠ 0) →
      ¬ (binFormEval H₁ v₀ v₁ = 0 ∧ binFormEval H₂ v₀ v₁ = 0)) :
    binFormRes H₁ H₂ ≠ 0 := by
  set P₁ := toPoly H₁
  set P₂ := toPoly H₂
  have hle₁ : P₁.natDegree ≤ d₁ := natDegree_toPoly_le H₁
  have hle₂ : P₂.natDegree ≤ d₂ := natDegree_toPoly_le H₂
  have hcop : IsCoprime P₁ P₂ := by
    by_contra hncop
    by_cases hboth0 : P₁ = 0 ∧ P₂ = 0
    · have hH₁0 : H₁ = 0 := (toPoly_eq_zero_iff H₁).mp hboth0.1
      have hH₂0 : H₂ = 0 := (toPoly_eq_zero_iff H₂).mp hboth0.2
      exact hno 1 0 (Or.inl one_ne_zero)
        ⟨by simp [binFormEval_def, hH₁0], by simp [binFormEval_def, hH₂0]⟩
    · let g := EuclideanDomain.gcd P₁ P₂
      have hg1 : g ∣ P₁ := EuclideanDomain.gcd_dvd_left P₁ P₂
      have hg2 : g ∣ P₂ := EuclideanDomain.gcd_dvd_right P₁ P₂
      have hg_ne : g ≠ 0 := fun h0 => hboth0
        ⟨zero_dvd_iff.mp (h0 ▸ hg1), zero_dvd_iff.mp (h0 ▸ hg2)⟩
      have hg_nu : ¬ IsUnit g := by
        rintro ⟨u, hu⟩
        apply hncop
        refine ⟨↑u⁻¹ * EuclideanDomain.gcdA P₁ P₂, ↑u⁻¹ * EuclideanDomain.gcdB P₁ P₂, ?_⟩
        have hbez : g = P₁ * EuclideanDomain.gcdA P₁ P₂ + P₂ * EuclideanDomain.gcdB P₁ P₂ :=
          EuclideanDomain.gcd_eq_gcd_ab P₁ P₂
        calc ↑u⁻¹ * EuclideanDomain.gcdA P₁ P₂ * P₁ +
              ↑u⁻¹ * EuclideanDomain.gcdB P₁ P₂ * P₂
            = ↑u⁻¹ * (P₁ * EuclideanDomain.gcdA P₁ P₂ +
                P₂ * EuclideanDomain.gcdB P₁ P₂) := by ring
          _ = ↑u⁻¹ * (u : ℂ[X]) := by rw [← hbez, hu]
          _ = 1 := Units.inv_mul u
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root g
        (Polynomial.degree_pos_of_ne_zero_of_nonunit hg_ne hg_nu).ne'
      have hr1 : P₁.eval r = 0 := eval_eq_zero_of_dvd_of_eval_eq_zero hg1 hr
      have hr2 : P₂.eval r = 0 := eval_eq_zero_of_dvd_of_eval_eq_zero hg2 hr
      exact hno r 1 (Or.inr one_ne_zero)
        ⟨by rwa [binFormEval_one], by rwa [binFormEval_one]⟩
  have h10 := hno 1 0 (Or.inl one_ne_zero)
  rw [binFormEval_one_zero, binFormEval_one_zero, not_and_or] at h10
  rcases h10 with hc1 | hc2
  · have hP₁_c : P₁.coeff d₁ ≠ 0 := by
      have h := coeff_toPoly_fin H₁ (Fin.last d₁)
      simpa [P₁] using h.symm ▸ hc1
    have hP₁_ne : P₁ ≠ 0 := fun h0 => hP₁_c (by simp [h0])
    have hP₁_deg : P₁.natDegree = d₁ := le_antisymm hle₁ (le_natDegree_of_ne_zero hP₁_c)
    have hres : binFormRes H₁ H₂ =
        P₁.coeff d₁ ^ (d₂ - P₂.natDegree) * resultant P₁ P₂ P₁.natDegree P₂.natDegree := by
      rw [binFormRes_def]
      have h := resultant_add_right_deg P₁ P₂ d₁ P₂.natDegree (d₂ - P₂.natDegree) le_rfl
      rw [Nat.add_sub_of_le hle₂] at h
      rw [h]; congr 1; rw [hP₁_deg]
    simp [hres, hP₁_c, resultant_eq_zero_iff, hP₁_ne, hcop]
  · have hP₂_c : P₂.coeff d₂ ≠ 0 := by
      have h := coeff_toPoly_fin H₂ (Fin.last d₂)
      simpa [P₂] using h.symm ▸ hc2
    have hP₂_ne : P₂ ≠ 0 := fun h0 => hP₂_c (by simp [h0])
    have hP₂_deg : P₂.natDegree = d₂ := le_antisymm hle₂ (le_natDegree_of_ne_zero hP₂_c)
    have hres : binFormRes H₁ H₂ =
        (-1) ^ (d₂ * (d₁ - P₁.natDegree)) * P₂.coeff d₂ ^ (d₁ - P₁.natDegree) *
          resultant P₁ P₂ P₁.natDegree P₂.natDegree := by
      rw [binFormRes_def]
      have h := resultant_add_left_deg P₁ P₂ P₁.natDegree d₂ (d₁ - P₁.natDegree) le_rfl
      rw [Nat.add_sub_of_le hle₁] at h
      rw [h]; congr 1; rw [hP₂_deg]
    simp [hres, hP₂_c, resultant_eq_zero_iff, hP₂_ne, hcop]

/-! ### Part 2: Explicit Witness for `binFormDisc _ (bihomogVDisc G) ≠ 0` ($m \ge 2$) -/

private theorem squarefree_X_pow_sub_C {k : ℕ} (hk : 1 ≤ k) {c : ℂ} (hc : c ≠ 0) :
    (X ^ k - C c).natDegree = k ∧ Squarefree (X ^ k - C c) ∧
      (X ^ k - C c).roots.toFinset.card = k := by
  have hdeg : (X ^ k - C c).natDegree = k := by
    rw [natDegree_sub_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow k
    · rw [natDegree_C, natDegree_X_pow]; lia
  have hp_ne : X ^ k - C c ≠ 0 := by
    intro h0
    have hev := congrArg (eval 0) h0
    simp [zero_pow (by lia : k ≠ 0), hc] at hev
  have hsq : Squarefree (X ^ k - C c) := by
    by_contra hnsq
    unfold Squarefree at hnsq; push Not at hnsq
    rcases hnsq with ⟨q, hqq, hnu⟩
    have hq0 : q ≠ 0 := fun hz => hp_ne (zero_dvd_iff.mp (by simpa [hz] using hqq))
    obtain ⟨r, hr⟩ :=
      IsAlgClosed.exists_root q (Polynomial.degree_pos_of_ne_zero_of_nonunit hq0 hnu).ne'
    obtain ⟨q₁, rfl⟩ := dvd_iff_isRoot.mpr hr
    obtain ⟨hev0, hder0⟩ := eval_and_deriv_eq_zero_of_sq_sub_dvd
      (dvd_trans ⟨q₁ ^ 2, by ring⟩ hqq)
    rw [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hev0
    have hr_ne : r ≠ 0 := fun hr0 => hc (by simpa [hr0, zero_pow (by lia : k ≠ 0)] using hev0.symm)
    rw [derivative_sub, derivative_X_pow, derivative_C, sub_zero,
      eval_mul, eval_C, eval_pow, eval_X] at hder0
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by lia)) (pow_ne_zero _ hr_ne) hder0
  have hnodup : (X ^ k - C c).roots.Nodup :=
    Polynomial.nodup_roots (PerfectField.separable_iff_squarefree.mpr hsq)
  have hcard : (X ^ k - C c).roots.toFinset.card = k := by
    rw [Multiset.toFinset_card_of_nodup hnodup,
      ← Polynomial.Splits.natDegree_eq_card_roots (IsAlgClosed.splits _), hdeg]
  exact ⟨hdeg, hsq, hcard⟩

private def morseBihomogLin (m : ℕ) : Fin 2 → Fin (m + 1) → ℂ
  | 0, j => if j.1 = m then 1 else if j.1 = 1 then 1 else 0
  | 1, j => if j.1 = m - 1 then 1 else if j.1 = 0 then -1 else 0

private def morseBihomog (m : ℕ) : Fin (m + 1) → Fin (m + 1) → ℂ :=
  fun i j =>
    if i.1 = 0 then morseBihomogLin m 0 j
    else if i.1 = m then morseBihomogLin m 1 j
    else 0

private theorem toPoly_fiber_morseBihomogLin (m : ℕ) (hm : 2 ≤ m) (u₀ u₁ : ℂ) :
    toPoly (bihomogFiber (morseBihomogLin m) u₀ u₁) =
      C u₁ * (X ^ m + X) + C u₀ * (X ^ (m - 1) - 1) := by
  ext r
  rw [coeff_toPoly]
  have hr_rhs : (C u₁ * (X ^ m + X) + C u₀ * (X ^ (m - 1) - 1)).coeff r =
      u₁ * ((if r = m then 1 else 0) + (if r = 1 then 1 else 0)) +
        u₀ * ((if r = m - 1 then 1 else 0) - (if r = 0 then 1 else 0)) := by
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one,
      eq_comm (a := (1 : ℕ))]
  rw [hr_rhs]
  by_cases hr : r < m + 1
  · simp only [hr, ↓reduceDIte]
    rw [bihomogFiber_apply, binFormEval_def, Fin.sum_univ_two]
    change (if r = m then (1 : ℂ) else if r = 1 then 1 else 0) * u₀ ^ 0 * u₁ ^ (1 - 0) +
        (if r = m - 1 then (1 : ℂ) else if r = 0 then -1 else 0) * u₀ ^ 1 * u₁ ^ (1 - 1) = _
    split_ifs <;> first | (exfalso; lia) | ring
  · simp only [hr, ↓reduceDIte]
    split_ifs <;> first | (exfalso; lia) | ring

private theorem morseBihomogLin_disc_at_inf_and_zero {m : ℕ} (hm : 2 ≤ m) :
    binFormEval (bihomogVDisc (morseBihomogLin m)) 1 0 ≠ 0 ∧
      (toPoly (bihomogVDisc (morseBihomogLin m))).eval 0 ≠ 0 := by
  constructor
  · rw [binFormEval_bihomogVDisc, binFormDisc_def,
      homogDisc_ne_zero_iff hm (natDegree_toPoly_le _),
      toPoly_fiber_morseBihomogLin m hm 1 0]
    simp only [map_zero, zero_mul, zero_add, map_one, one_mul]
    obtain ⟨hdeg, hsq, _⟩ := squarefree_X_pow_sub_C (k := m - 1) (by lia) one_ne_zero
    rw [map_one] at hdeg hsq
    exact ⟨Or.inr hdeg, hsq⟩
  · rw [← binFormEval_one, binFormEval_bihomogVDisc, binFormDisc_def,
      homogDisc_ne_zero_iff hm (natDegree_toPoly_le _),
      toPoly_fiber_morseBihomogLin m hm 0 1]
    simp only [map_one, one_mul, map_zero, zero_mul, add_zero]
    have hdeg : (X ^ m + X : ℂ[X]).natDegree = m := by
      rw [natDegree_add_eq_left_of_natDegree_lt]
      · exact natDegree_X_pow m
      · rw [natDegree_X, natDegree_X_pow]; lia
    have hp_ne : (X ^ m + X : ℂ[X]) ≠ 0 := fun h0 => by
      have := congrArg natDegree h0; rw [hdeg, natDegree_zero] at this; lia
    refine ⟨Or.inl hdeg, ?_⟩
    by_contra hnsq
    unfold Squarefree at hnsq; push Not at hnsq
    rcases hnsq with ⟨q, hqq, hnu⟩
    have hq0 : q ≠ 0 := fun hz => hp_ne (zero_dvd_iff.mp (by simpa [hz] using hqq))
    obtain ⟨r, hr⟩ :=
      IsAlgClosed.exists_root q (Polynomial.degree_pos_of_ne_zero_of_nonunit hq0 hnu).ne'
    obtain ⟨q₁, rfl⟩ := dvd_iff_isRoot.mpr hr
    obtain ⟨hev0, hder0⟩ := eval_and_deriv_eq_zero_of_sq_sub_dvd
      (dvd_trans ⟨q₁ ^ 2, by ring⟩ hqq)
    rw [eval_add, eval_pow, eval_X] at hev0
    rw [derivative_add, derivative_X_pow, derivative_X,
      eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_one] at hder0
    by_cases hr0 : r = 0
    · simp [hr0, zero_pow (by lia : m - 1 ≠ 0)] at hder0
    · have hrm1 : r ^ (m - 1) = -1 := by
        have hfac : r * (r ^ (m - 1) + 1) = 0 := by
          have hpow : r * r ^ (m - 1) = r ^ m := by
            rw [← pow_succ', Nat.sub_add_cancel (by lia)]
          linear_combination hev0 + hpow
        exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfac).resolve_left hr0)
      rw [hrm1] at hder0
      have hm1 : (m : ℂ) = ((1 : ℕ) : ℂ) := by push_cast; linear_combination -hder0
      exact (by lia : m ≠ 1) (Nat.cast_injective hm1)

private theorem morseBihomogLin_wron_root {m : ℕ} (hm : 2 ≤ m) {Y : ℝ}
    (hY_ne : Y ≠ 0) (hY_quad : -Y ^ 2 + 2 * ((m - 1 : ℕ) : ℝ) * Y + 1 = 0)
    {x : ℂ} (hx_pow : x ^ (m - 1) = (Y : ℂ)) :
    let t := (x ^ m + x) / (-x ^ (m - 1) + 1)
    x ≠ 0 ∧ -x ^ (m - 1) + 1 ≠ 0 ∧
      t = x * (((Y : ℂ) + 1) / (-(Y : ℂ) + 1)) ∧
      (toPoly (bihomogVDisc (morseBihomogLin m))).eval t = 0 ∧
      ‖(((m - 1 : ℕ) : ℂ) * t)‖ ^ (m - 1) * |Y| ^ (m - 2) = |(m : ℝ) * Y + 1| ^ (m - 1) := by
  intro t
  set k : ℕ := m - 1
  have hk1 : 1 ≤ k := by lia
  have hmk : m = k + 1 := by lia
  have hYc_ne : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY_ne
  have hx_ne : x ≠ 0 := fun h0 =>
    hYc_ne (by simpa [h0, zero_pow (by lia : k ≠ 0)] using hx_pow.symm)
  have hY_ne1 : Y ≠ 1 := fun h1 => by rw [h1] at hY_quad; norm_num at hY_quad; lia
  have hden_ne : -(Y : ℂ) + 1 ≠ 0 := fun h0 => hY_ne1 (Complex.ofReal_injective (by
    have : (Y : ℂ) = (1 : ℝ) := by push_cast; linear_combination -h0
    exact this))
  have hden_x : -x ^ k + 1 ≠ 0 := by rwa [hx_pow]
  have hxm : x ^ m = (Y : ℂ) * x := by rw [hmk, pow_succ, hx_pow]
  have ht_lin : t = x * (((Y : ℂ) + 1) / (-(Y : ℂ) + 1)) := by
    dsimp [t]; rw [hxm, hx_pow]; ring
  have hY_quadC : -(Y : ℂ) ^ 2 + 2 * (k : ℂ) * (Y : ℂ) + 1 = 0 := by exact_mod_cast hY_quad
  have hxk_split : x * x ^ (k - 1) = (Y : ℂ) := by
    rw [← pow_succ', Nat.sub_add_cancel hk1, hx_pow]
  have ht_der : t * ((k : ℂ) * x ^ (k - 1)) = -((m : ℂ) * (Y : ℂ) + 1) := by
    dsimp [t]
    rw [hxm, hx_pow, div_mul_eq_mul_div, div_eq_iff hden_ne]
    have hmC : (m : ℂ) = (k : ℂ) + 1 := by exact_mod_cast hmk
    calc ((Y : ℂ) * x + x) * ((k : ℂ) * x ^ (k - 1))
        = (k : ℂ) * ((Y : ℂ) + 1) * (x * x ^ (k - 1)) := by ring
      _ = (k : ℂ) * ((Y : ℂ) + 1) * (Y : ℂ) := by rw [hxk_split]
      _ = -((m : ℂ) * (Y : ℂ) + 1) * (-(Y : ℂ) + 1) := by
          rw [hmC]; linear_combination hY_quadC
  have hev_disc : (toPoly (bihomogVDisc (morseBihomogLin m))).eval t = 0 := by
    rw [← binFormEval_one, binFormEval_bihomogVDisc, binFormDisc_def]
    by_contra hne
    have hsq := ((homogDisc_ne_zero_iff hm (natDegree_toPoly_le _)).mp hne).2
    rw [toPoly_fiber_morseBihomogLin m hm t 1] at hsq
    simp only [map_one, one_mul] at hsq
    set P : ℂ[X] := X ^ m + X + C t * (X ^ k - 1)
    have hP0 : P.eval x = 0 := by
      simp only [P, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_sub, eval_one]
      dsimp [t]
      have h1 : x ^ k - 1 = -(-x ^ k + 1) := by ring
      rw [h1, mul_neg, div_mul_cancel₀ _ hden_x, add_neg_cancel]
    have hP'0 : P.derivative.eval x = 0 := by
      have hd : P.derivative = C (m : ℂ) * X ^ k + 1 + C t * (C (k : ℂ) * X ^ (k - 1)) := by
        dsimp [P]
        rw [derivative_add, derivative_add, derivative_X_pow, derivative_X,
          derivative_C_mul, derivative_sub, derivative_X_pow, derivative_one, sub_zero, hmk,
          Nat.add_sub_cancel]
      rw [hd]
      simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_one]
      rw [hx_pow, ht_der]; ring
    have hdvd := sq_sub_dvd_of_eval_and_deriv_eq_zero hP0 hP'0
    rw [sq] at hdvd
    have hdeg_u := Polynomial.natDegree_eq_zero_of_isUnit (hsq (X - C x) hdvd)
    simp at hdeg_u
  have hnorm : ‖((k : ℂ) * t)‖ ^ k * |Y| ^ (k - 1) = |(m : ℝ) * Y + 1| ^ k := by
    have hktY : ((k : ℂ) * t) * (Y : ℂ) = -(((m : ℝ) * Y + 1 : ℝ) : ℂ) * x := by
      calc ((k : ℂ) * t) * (Y : ℂ)
          = ((k : ℂ) * t) * (x * x ^ (k - 1)) := by rw [hxk_split]
        _ = (t * ((k : ℂ) * x ^ (k - 1))) * x := by ring
        _ = -(((m : ℝ) * Y + 1 : ℝ) : ℂ) * x := by rw [ht_der]; push_cast; ring
    have hpowk := congrArg (fun z : ℂ => ‖z‖ ^ k) hktY
    rw [norm_mul (((k : ℂ) * t)) (Y : ℂ), mul_pow,
      norm_mul (-(((m : ℝ) * Y + 1 : ℝ) : ℂ)) x, mul_pow, ← norm_pow x k, hx_pow,
      norm_neg, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs] at hpowk
    have habs_pos : 0 < |Y| := abs_pos.mpr hY_ne
    have hk_split : |Y| ^ k = |Y| ^ (k - 1) * |Y| := by
      rw [← pow_succ, Nat.sub_add_cancel hk1]
    rw [hk_split, ← mul_assoc] at hpowk
    exact mul_right_cancel₀ (ne_of_gt habs_pos) hpowk
  have hkm2 : m - 2 = k - 1 := by lia
  exact ⟨hx_ne, hden_x, ht_lin, hev_disc, hkm2 ▸ hnorm⟩

/-- For every $m \ge 2$, there exists a bidegree-`(m, m)` form $G$ over $\mathbb{C}$ whose vertical
discriminant `bihomogVDisc G` has nonzero homogeneous discriminant. -/
theorem exists_bihomog_vDisc_disc_ne_zero (m : ℕ) (hm : 2 ≤ m) :
    ∃ G : Fin (m + 1) → Fin (m + 1) → ℂ,
      binFormDisc (m * (2 * m - 2)) (bihomogVDisc G) ≠ 0 := by
  set k : ℕ := m - 1
  have hk1 : 1 ≤ k := by lia
  have hmk : m = k + 1 := by lia
  have h2m2 : 2 * m - 2 = 2 * k := by lia
  obtain ⟨hinf, hzero⟩ := morseBihomogLin_disc_at_inf_and_zero hm
  set D₁ : ℂ[X] := toPoly (bihomogVDisc (morseBihomogLin m))
  have hD₁_le : D₁.natDegree ≤ 1 * (2 * m - 2) :=
    natDegree_toPoly_le (bihomogVDisc (morseBihomogLin m))
  rw [one_mul] at hD₁_le
  have hD₁_c : D₁.coeff (2 * m - 2) ≠ 0 := by
    rw [binFormEval_one_zero] at hinf
    have heq : D₁.coeff (2 * m - 2) =
        bihomogVDisc (morseBihomogLin m) (Fin.last (1 * (2 * m - 2))) :=
      (congrArg D₁.coeff (one_mul (2 * m - 2)).symm).trans
        (coeff_toPoly_fin (bihomogVDisc (morseBihomogLin m)) (Fin.last (1 * (2 * m - 2))))
    rwa [heq]
  let sR : ℝ := Real.sqrt ((k : ℝ) ^ 2 + 1)
  have hsR_sq : sR ^ 2 = (k : ℝ) ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hk_lt_sR : (k : ℝ) < sR := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg k)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have hsR_lt : sR < (k : ℝ) + 1 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    nlinarith
  let Y₁ : ℝ := (k : ℝ) + sR
  let Y₂ : ℝ := (k : ℝ) - sR
  have hY₁_gt2 : 2 < Y₁ := by
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    dsimp [Y₁]; linarith
  have hY₂_neg : Y₂ < 0 := by dsimp [Y₂]; linarith
  have hY₂_gt_m1 : -1 < Y₂ := by dsimp [Y₂]; linarith
  have hY_mul : Y₁ * Y₂ = -1 := by dsimp [Y₁, Y₂]; linear_combination -hsR_sq
  have hY₁_quad : -Y₁ ^ 2 + 2 * (k : ℝ) * Y₁ + 1 = 0 := by
    dsimp [Y₁]; linear_combination -hsR_sq
  have hY₂_quad : -Y₂ ^ 2 + 2 * (k : ℝ) * Y₂ + 1 = 0 := by
    dsimp [Y₂]; linear_combination -hsR_sq
  have hY₁c_ne : (Y₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hY₂c_ne : (Y₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  obtain ⟨_, _, hcard₁⟩ := squarefree_X_pow_sub_C hk1 hY₁c_ne
  obtain ⟨_, _, hcard₂⟩ := squarefree_X_pow_sub_C hk1 hY₂c_ne
  set R₁ := (X ^ k - C (Y₁ : ℂ)).roots.toFinset
  set R₂ := (X ^ k - C (Y₂ : ℂ)).roots.toFinset
  have hmem_R₁ : ∀ x ∈ R₁, x ^ k = (Y₁ : ℂ) := fun x hx => by
    have hr := (mem_roots (by
      intro h0; have := congrArg (eval 0) h0
      simp [zero_pow (by lia : k ≠ 0), hY₁c_ne] at this)).mp (Multiset.mem_toFinset.mp hx)
    rw [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hr
    exact hr
  have hmem_R₂ : ∀ x ∈ R₂, x ^ k = (Y₂ : ℂ) := fun x hx => by
    have hr := (mem_roots (by
      intro h0; have := congrArg (eval 0) h0
      simp [zero_pow (by lia : k ≠ 0), hY₂c_ne] at this)).mp (Multiset.mem_toFinset.mp hx)
    rw [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hr
    exact hr
  have hdisj : Disjoint R₁ R₂ := Finset.disjoint_left.mpr fun x hx1 hx2 => by
    have heq : Y₁ = Y₂ := Complex.ofReal_injective ((hmem_R₁ x hx1).symm.trans (hmem_R₂ x hx2))
    linarith
  let tOf : ℂ → ℂ := fun x => (x ^ m + x) / (-x ^ k + 1)
  have hinj : Set.InjOn tOf ((R₁ ∪ R₂ : Finset ℂ) : Set ℂ) := by
    intro x₁ hx₁ x₂ hx₂ ht_eq
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx₁ hx₂
    have hsame_Y : ∀ {Y : ℝ}, Y ≠ 0 → -1 < Y →
        -Y ^ 2 + 2 * (k : ℝ) * Y + 1 = 0 →
        x₁ ^ k = (Y : ℂ) → x₂ ^ k = (Y : ℂ) → x₁ = x₂ := by
      intro Y hY0 hYm1 hYq hp1 hp2
      obtain ⟨_, _, htl1, _, _⟩ := morseBihomogLin_wron_root hm hY0 hYq hp1
      obtain ⟨_, _, htl2, _, _⟩ := morseBihomogLin_wron_root hm hY0 hYq hp2
      have hnum_ne : (Y : ℂ) + 1 ≠ 0 := fun h0 => by
        have : Y + 1 = 0 := by exact_mod_cast h0
        linarith
      have hY_ne1 : Y ≠ 1 := fun h1 => by rw [h1] at hYq; norm_num at hYq; lia
      have hden_ne : -(Y : ℂ) + 1 ≠ 0 := fun h0 => hY_ne1 (Complex.ofReal_injective (by
        have : (Y : ℂ) = (1 : ℝ) := by push_cast; linear_combination -h0
        exact this))
      have hfac_ne : ((Y : ℂ) + 1) / (-(Y : ℂ) + 1) ≠ 0 := div_ne_zero hnum_ne hden_ne
      change tOf x₁ = _ at htl1
      change tOf x₂ = _ at htl2
      rw [htl1, htl2] at ht_eq
      exact mul_right_cancel₀ hfac_ne ht_eq
    have hdiff_Y : ∀ {z₁ z₂ : ℂ}, z₁ ∈ R₁ → z₂ ∈ R₂ → tOf z₁ ≠ tOf z₂ := by
      intro z₁ z₂ hz₁ hz₂ heq
      obtain ⟨_, _, _, _, hn1⟩ := morseBihomogLin_wron_root hm (by linarith) hY₁_quad
        (hmem_R₁ z₁ hz₁)
      obtain ⟨_, _, _, _, hn2⟩ := morseBihomogLin_wron_root hm (by linarith) hY₂_quad
        (hmem_R₂ z₂ hz₂)
      have hkm2 : m - 2 = k - 1 := by lia
      rw [hkm2] at hn1 hn2
      change ‖((k : ℂ) * tOf z₁)‖ ^ k * |Y₁| ^ (k - 1) = _ at hn1
      change ‖((k : ℂ) * tOf z₂)‖ ^ k * |Y₂| ^ (k - 1) = _ at hn2
      have hgt_mk : (m : ℝ) ^ k < ‖((k : ℂ) * tOf z₁)‖ ^ k := by
        have hY₁_pos : 0 < Y₁ := by linarith
        rw [abs_of_pos hY₁_pos, abs_of_pos (by positivity)] at hn1
        have hlt1 : ((m : ℝ) * Y₁) ^ k < ((m : ℝ) * Y₁ + 1) ^ k :=
          pow_lt_pow_left₀ (by linarith) (by positivity) (by lia)
        have hsplit : ((m : ℝ) * Y₁) ^ k = (m : ℝ) ^ k * Y₁ * Y₁ ^ (k - 1) := by
          rw [mul_pow, mul_assoc, ← pow_succ', Nat.sub_add_cancel hk1]
        have hgt2 : (m : ℝ) ^ k * Y₁ ^ (k - 1) < (m : ℝ) ^ k * Y₁ * Y₁ ^ (k - 1) := by
          calc (m : ℝ) ^ k * Y₁ ^ (k - 1)
              = 1 * ((m : ℝ) ^ k * Y₁ ^ (k - 1)) := (one_mul _).symm
            _ < Y₁ * ((m : ℝ) ^ k * Y₁ ^ (k - 1)) :=
                mul_lt_mul_of_pos_right (by linarith) (by positivity)
            _ = (m : ℝ) ^ k * Y₁ * Y₁ ^ (k - 1) := by ring
        have htot : (m : ℝ) ^ k * Y₁ ^ (k - 1) < ‖((k : ℂ) * tOf z₁)‖ ^ k * Y₁ ^ (k - 1) := by
          linarith
        exact lt_of_mul_lt_mul_right htot (by positivity)
      have hlt_mk : ‖((k : ℂ) * tOf z₂)‖ ^ k < (m : ℝ) ^ k := by
        have hY₁_absY₂ : Y₁ * |Y₂| = 1 := by rw [abs_of_neg hY₂_neg]; linarith
        have hmulY := congrArg (· * Y₁ ^ k) hn2
        have hlhs : ‖((k : ℂ) * tOf z₂)‖ ^ k * |Y₂| ^ (k - 1) * Y₁ ^ k =
            ‖((k : ℂ) * tOf z₂)‖ ^ k * Y₁ := by
          have hk_sp : Y₁ ^ k = Y₁ ^ (k - 1) * Y₁ := by
            rw [← pow_succ, Nat.sub_add_cancel hk1]
          calc ‖((k : ℂ) * tOf z₂)‖ ^ k * |Y₂| ^ (k - 1) * Y₁ ^ k
              = ‖((k : ℂ) * tOf z₂)‖ ^ k * ((Y₁ * |Y₂|) ^ (k - 1) * Y₁) := by
                rw [hk_sp, mul_pow]; ring
            _ = ‖((k : ℂ) * tOf z₂)‖ ^ k * Y₁ := by rw [hY₁_absY₂, one_pow, one_mul]
        have hsR1_pos : 0 < sR - 1 := by
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          linarith
        have hrhs : |(m : ℝ) * Y₂ + 1| ^ k * Y₁ ^ k = (sR - 1) ^ k := by
          have hY₁_pos : 0 < Y₁ := by linarith
          rw [← mul_pow, ← abs_of_pos hY₁_pos, ← abs_mul]
          have hinner : ((m : ℝ) * Y₂ + 1) * Y₁ = sR - 1 := by
            have hmR : (m : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hmk
            calc ((m : ℝ) * Y₂ + 1) * Y₁ = (m : ℝ) * (Y₁ * Y₂) + Y₁ := by ring
              _ = (k + 1) * (-1) + (k + sR) := by rw [hY_mul, hmR]
              _ = sR - 1 := by ring
          rw [hinner, abs_of_pos hsR1_pos]
        rw [hlhs, hrhs] at hmulY
        have hsR_lt_m : sR - 1 < (m : ℝ) := by
          have hmR : (m : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hmk
          linarith
        have hpow_lt : (sR - 1) ^ k < (m : ℝ) ^ k :=
          pow_lt_pow_left₀ hsR_lt_m hsR1_pos.le (by lia)
        have h1 : ‖((k : ℂ) * tOf z₂)‖ ^ k * Y₁ < (m : ℝ) ^ k * Y₁ := by
          have hm_pos : 0 < (m : ℝ) ^ k := by positivity
          nlinarith
        exact lt_of_mul_lt_mul_right h1 (by linarith)
      rw [heq] at hgt_mk
      linarith
    rcases hx₁ with h1 | h1 <;> rcases hx₂ with h2 | h2
    · exact hsame_Y (by linarith) (by linarith) hY₁_quad (hmem_R₁ x₁ h1) (hmem_R₁ x₂ h2)
    · exact absurd ht_eq (hdiff_Y h1 h2)
    · exact absurd ht_eq.symm (hdiff_Y h2 h1)
    · exact hsame_Y (by linarith) hY₂_gt_m1 hY₂_quad (hmem_R₂ x₁ h1) (hmem_R₂ x₂ h2)
  let S := (R₁ ∪ R₂).image tOf
  have hS_card : S.card = 2 * m - 2 := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_union_of_disjoint hdisj,
      hcard₁, hcard₂, h2m2, two_mul]
  have hS_roots : ∀ t ∈ S, D₁.eval t = 0 := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · exact (morseBihomogLin_wron_root hm (by linarith) hY₁_quad (hmem_R₁ x hx1)).2.2.2.1
    · exact (morseBihomogLin_wron_root hm (by linarith) hY₂_quad (hmem_R₂ x hx2)).2.2.2.1
  obtain ⟨hD₁_deg, hD₁_sq⟩ := natDegree_and_squarefree_of_card_roots hD₁_le hD₁_c S hS_card hS_roots
  obtain ⟨hcomp_deg, hcomp_sq⟩ := squarefree_comp_X_pow (m := m) (by lia) hD₁_sq hzero
  rw [hD₁_deg] at hcomp_deg
  have hGm_polyU : bihomogToPolyU (morseBihomog m) =
      (Polynomial.compRingHom (X ^ m : ℂ[X])) ∘ bihomogToPolyU (morseBihomogLin m) := by
    ext j
    have hsum : toPoly (fun i => morseBihomog m i j) =
        C (morseBihomogLin m 0 j) + C (morseBihomogLin m 1 j) * X ^ m := by
      rw [toPoly_def]
      have hpair : ({0, Fin.last m} : Finset (Fin (m + 1))) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hpair]
      · rw [Finset.sum_pair (fun h => by have := congrArg Fin.val h; simp at this; lia)]
        simp [morseBihomog, show m ≠ 0 by lia]
      · intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        have hi0 : i.1 ≠ 0 := fun h => hi.1 (Fin.ext h)
        have him : i.1 ≠ m := fun h => hi.2 (Fin.ext h)
        simp [morseBihomog, hi0, him]
    simp only [Function.comp_apply, bihomogToPolyU_apply, Polynomial.coe_compRingHom]
    rw [hsum, toPoly_def, Fin.sum_univ_two]
    simp
  have hDm_eq : toPoly (bihomogVDisc (morseBihomog m)) = D₁.comp (X ^ m) := by
    rw [toPoly_bihomogVDisc, hGm_polyU, ← binFormDisc_map, Polynomial.coe_compRingHom,
      ← toPoly_bihomogVDisc]
  refine ⟨morseBihomog m, ?_⟩
  have h2D : 2 ≤ m * (2 * m - 2) := by
    calc 2 ≤ 2 * (2 * 2 - 2) := by norm_num
      _ ≤ m * (2 * m - 2) := Nat.mul_le_mul hm (by lia)
  refine binFormDisc_ne_zero_of_natDegree_eq_of_squarefree h2D _ ?_ ?_
  · rw [hDm_eq]; exact hcomp_deg
  · rw [hDm_eq]; exact hcomp_sq

/-! ### Part 3: Explicit Witness for `binFormDisc _ (bihomogVRes G₁ G₂) ≠ 0` -/

private def polyUToBihomog (m d : ℕ) (P : Fin (d + 1) → ℂ[X]) :
    Fin (m + 1) → Fin (d + 1) → ℂ :=
  fun i j => polyToBinForm m (P j) i

private theorem bihomogToPolyU_polyUToBihomog {m d : ℕ} (P : Fin (d + 1) → ℂ[X])
    (hdeg : ∀ j : Fin (d + 1), (P j).natDegree ≤ m) :
    bihomogToPolyU (polyUToBihomog m d P) = P := by
  ext j r
  rw [bihomogToPolyU_apply]
  change (toPoly (polyToBinForm m (P j))).coeff r = (P j).coeff r
  rw [toPoly_polyToBinForm (hdeg j)]

private theorem coeff_natDegree_prod_le {ι : Type*} (s : Finset ι) (F : ι → (ℂ[X])[X])
    (hF : ∀ i ∈ s, ∀ r : ℕ, ((F i).coeff r).natDegree ≤ 1) :
    ∀ r : ℕ, ((∏ i ∈ s, F i).coeff r).natDegree ≤ s.card := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro r
    rw [Finset.prod_empty, Finset.card_empty, coeff_one]
    split_ifs <;> simp
  | insert a s ha ih =>
    intro r
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, coeff_mul]
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun x _ => ?_)
    refine natDegree_mul_le.trans ?_
    have h1 := hF a (Finset.mem_insert_self a s) x.1
    have h2 := ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)) x.2
    lia

private theorem nat_two_three_pow_inj {r₁ s₁ r₂ s₂ : ℕ}
    (h : 2 ^ r₁ * 3 ^ s₁ = 2 ^ r₂ * 3 ^ s₂) : r₁ = r₂ ∧ s₁ = s₂ := by
  have hcop1 : Nat.Coprime (2 ^ r₁) (3 ^ s₂) := (by norm_num : Nat.Coprime 2 3).pow r₁ s₂
  have hcop2 : Nat.Coprime (2 ^ r₂) (3 ^ s₁) := (by norm_num : Nat.Coprime 2 3).pow r₂ s₁
  have hdvd12 : 2 ^ r₁ ∣ 2 ^ r₂ := hcop1.dvd_of_dvd_mul_right ⟨3 ^ s₁, h.symm⟩
  have hdvd21 : 2 ^ r₂ ∣ 2 ^ r₁ := hcop2.dvd_of_dvd_mul_right ⟨3 ^ s₂, h⟩
  have heq2 : 2 ^ r₁ = 2 ^ r₂ := Nat.dvd_antisymm hdvd12 hdvd21
  have hr : r₁ = r₂ := (Nat.pow_right_injective (by norm_num : 2 ≤ 2)) heq2
  subst hr
  have heq3 : 3 ^ s₁ = 3 ^ s₂ := Nat.mul_left_cancel (by positivity : 0 < 2 ^ r₁) h
  exact ⟨rfl, (Nat.pow_right_injective (by norm_num : 2 ≤ 3)) heq3⟩


private theorem binFormRes_eq_zero_iff_exists_common_root {d₁ d₂ : ℕ}
    (hdeg : d₁ ≠ 0 ∨ d₂ ≠ 0) (H₁ : Fin (d₁ + 1) → ℂ) (H₂ : Fin (d₂ + 1) → ℂ) :
    binFormRes H₁ H₂ = 0 ↔
      ∃ v₀ v₁ : ℂ, (v₀ ≠ 0 ∨ v₁ ≠ 0) ∧
        binFormEval H₁ v₀ v₁ = 0 ∧ binFormEval H₂ v₀ v₁ = 0 := by
  constructor
  · intro h0
    by_contra hno
    push Not at hno
    exact binFormRes_ne_zero_of_no_common_root
      (fun v₀ v₁ hv ⟨h1, h2⟩ => hno v₀ v₁ hv h1 h2) h0
  · rintro ⟨v₀, v₁, hv, h1, h2⟩
    by_contra hne
    exact binFormRes_ne_zero_implies_no_common_root hdeg H₁ H₂ hne v₀ v₁ hv ⟨h1, h2⟩

private theorem coeff_mul_add_of_natDegree_le {R : Type*} [CommRing R] {k₁ k₂ : ℕ} {p q : R[X]}
    (hp : p.natDegree ≤ k₁) (hq : q.natDegree ≤ k₂) :
    (p * q).coeff (k₁ + k₂) = p.coeff k₁ * q.coeff k₂ := by
  rw [coeff_mul, Finset.sum_eq_single (k₁, k₂)]
  · intro x hx hne
    simp at hx
    by_cases hx1 : k₁ < x.1
    · rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt hx1), zero_mul]
    · have hx2 : k₂ < x.2 := by
        have : x.1 ≠ k₁ := fun h1 => hne (Prod.ext h1 (by lia))
        lia
      rw [coeff_eq_zero_of_natDegree_lt (hq.trans_lt hx2), mul_zero]
  · intro hnot
    simp at hnot

private theorem binFormEval_polyToBinForm_sum {ι : Type*} (s : Finset ι) (k : ℕ)
    (f : ι → ℂ[X]) (u₀ u₁ : ℂ) :
    binFormEval (polyToBinForm k (∑ i ∈ s, f i)) u₀ u₁ =
      ∑ i ∈ s, binFormEval (polyToBinForm k (f i)) u₀ u₁ := by
  simp only [binFormEval_def, polyToBinForm_apply]
  have h1 : ∀ r : Fin (k + 1), (∑ i ∈ s, f i).coeff r.1 * u₀ ^ r.1 * u₁ ^ (k - r.1) =
      ∑ i ∈ s, (f i).coeff r.1 * u₀ ^ r.1 * u₁ ^ (k - r.1) := fun r => by
    rw [← lcoeff_apply, map_sum, Finset.sum_mul, Finset.sum_mul]; rfl
  simp_rw [h1]
  exact Finset.sum_comm

private theorem binFormEval_polyToBinForm_mul {k₁ k₂ : ℕ} {p q : ℂ[X]}
    (hp : p.natDegree ≤ k₁) (hq : q.natDegree ≤ k₂) (u₀ u₁ : ℂ) :
    binFormEval (polyToBinForm (k₁ + k₂) (p * q)) u₀ u₁ =
      binFormEval (polyToBinForm k₁ p) u₀ u₁ * binFormEval (polyToBinForm k₂ q) u₀ u₁ := by
  have hpq : (p * q).natDegree ≤ k₁ + k₂ := natDegree_mul_le.trans (add_le_add hp hq)
  have hev : ∀ (k : ℕ) (f : ℂ[X]), f.natDegree ≤ k →
      binFormEval (polyToBinForm k f) u₀ u₁ =
        if u₁ = 0 then u₀ ^ k * f.coeff k else u₁ ^ k * f.eval (u₀ / u₁) := by
    intro k f hf
    split_ifs with hu₁
    · subst hu₁
      have h := binFormEval_smul (polyToBinForm k f) u₀ 1 0
      simpa using h
    · have h := binFormEval_smul (polyToBinForm k f) u₁ (u₀ / u₁) 1
      rwa [mul_div_cancel₀ _ hu₁, mul_one, binFormEval_one, toPoly_polyToBinForm hf] at h
  rw [hev _ _ hpq, hev _ _ hp, hev _ _ hq]
  split_ifs with hu₁
  · rw [coeff_mul_add_of_natDegree_le hp hq, pow_add]; ring
  · rw [eval_mul, pow_add]; ring

private noncomputable def evalBihomogPoly (m d : ℕ) (Q : (ℂ[X])[X]) (u₀ u₁ v₀ v₁ : ℂ) : ℂ :=
  binFormEval (fun j : Fin (d + 1) => binFormEval (polyToBinForm m (Q.coeff j.1)) u₀ u₁) v₀ v₁

private theorem evalBihomogPoly_mul {m₁ d₁ m₂ d₂ : ℕ} {Q₁ Q₂ : (ℂ[X])[X]}
    (hd₁ : Q₁.natDegree ≤ d₁) (hd₂ : Q₂.natDegree ≤ d₂)
    (hm₁ : ∀ r : ℕ, (Q₁.coeff r).natDegree ≤ m₁)
    (hm₂ : ∀ r : ℕ, (Q₂.coeff r).natDegree ≤ m₂) (u₀ u₁ v₀ v₁ : ℂ) :
    evalBihomogPoly (m₁ + m₂) (d₁ + d₂) (Q₁ * Q₂) u₀ u₁ v₀ v₁ =
      evalBihomogPoly m₁ d₁ Q₁ u₀ u₁ v₀ v₁ * evalBihomogPoly m₂ d₂ Q₂ u₀ u₁ v₀ v₁ := by
  let H₁ : Fin (d₁ + 1) → ℂ := fun j => binFormEval (polyToBinForm m₁ (Q₁.coeff j.1)) u₀ u₁
  let H₂ : Fin (d₂ + 1) → ℂ := fun j => binFormEval (polyToBinForm m₂ (Q₂.coeff j.1)) u₀ u₁
  let H : Fin (d₁ + d₂ + 1) → ℂ :=
    fun j => binFormEval (polyToBinForm (m₁ + m₂) ((Q₁ * Q₂).coeff j.1)) u₀ u₁
  have hto : toPoly H = toPoly H₁ * toPoly H₂ := by
    ext r
    rw [coeff_toPoly]
    split_ifs with hr
    · dsimp only [H]
      rw [coeff_mul, coeff_mul, binFormEval_polyToBinForm_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [binFormEval_polyToBinForm_mul (hm₁ x.1) (hm₂ x.2)]
      refine congr_arg₂ ((· * ·) : ℂ → ℂ → ℂ) ?_ ?_
      · rw [coeff_toPoly]; split_ifs with hx1
        · rfl
        · have h0 : Q₁.coeff x.1 = 0 := coeff_eq_zero_of_natDegree_lt (by lia)
          rw [h0]; simp [binFormEval_def, polyToBinForm_apply]
      · rw [coeff_toPoly]; split_ifs with hx2
        · rfl
        · have h0 : Q₂.coeff x.2 = 0 := coeff_eq_zero_of_natDegree_lt (by lia)
          rw [h0]; simp [binFormEval_def, polyToBinForm_apply]
    · symm
      refine coeff_eq_zero_of_natDegree_lt ?_
      have hle : (toPoly H₁ * toPoly H₂).natDegree ≤ d₁ + d₂ :=
        natDegree_mul_le.trans (add_le_add (natDegree_toPoly_le H₁) (natDegree_toPoly_le H₂))
      lia
  have hH_eq : H = polyToBinForm (d₁ + d₂) (toPoly H₁ * toPoly H₂) := by
    rw [← hto, polyToBinForm_toPoly]
  change binFormEval H v₀ v₁ = binFormEval H₁ v₀ v₁ * binFormEval H₂ v₀ v₁
  rw [hH_eq, binFormEval_polyToBinForm_mul (natDegree_toPoly_le H₁) (natDegree_toPoly_le H₂),
    polyToBinForm_toPoly, polyToBinForm_toPoly]

private noncomputable def bihomogLinFactor (a₁ b₁ a₀ b₀ : ℂ) : (ℂ[X])[X] :=
  C (C a₁ * (X : ℂ[X]) + C b₁) * X + C (C a₀ * (X : ℂ[X]) + C b₀)

private theorem bihomogLinFactor_props (a₁ b₁ a₀ b₀ : ℂ) :
    (bihomogLinFactor a₁ b₁ a₀ b₀).natDegree ≤ 1 ∧
      (∀ r : ℕ, ((bihomogLinFactor a₁ b₁ a₀ b₀).coeff r).natDegree ≤ 1) ∧
      ∀ u₀ u₁ v₀ v₁ : ℂ,
        evalBihomogPoly 1 1 (bihomogLinFactor a₁ b₁ a₀ b₀) u₀ u₁ v₀ v₁ =
          (a₁ * u₀ + b₁ * u₁) * v₀ + (a₀ * u₀ + b₀ * u₁) * v₁ := by
  have hc0 : (bihomogLinFactor a₁ b₁ a₀ b₀).coeff 0 = C a₀ * (X : ℂ[X]) + C b₀ := by
    unfold bihomogLinFactor
    rw [coeff_add, coeff_C_mul, coeff_X, coeff_C]; simp
  have hc1 : (bihomogLinFactor a₁ b₁ a₀ b₀).coeff 1 = C a₁ * (X : ℂ[X]) + C b₁ := by
    unfold bihomogLinFactor
    rw [coeff_add, coeff_C_mul, coeff_X, coeff_C]; simp
  refine ⟨?_, ?_, ?_⟩
  · unfold bihomogLinFactor
    refine (natDegree_add_le _ _).trans (max_le ?_ (by rw [natDegree_C]; lia))
    exact natDegree_mul_le.trans (by rw [natDegree_C, natDegree_X])
  · intro r
    rcases eq_or_ne r 0 with rfl | hr0
    · rw [hc0]
      exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by simp)) (by simp))
    · rcases eq_or_ne r 1 with rfl | hr1
      · rw [hc1]
        exact (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by simp)) (by simp))
      · unfold bihomogLinFactor
        rw [coeff_add, coeff_C_mul, coeff_X, coeff_C]
        have h1r : (1 : ℕ) ≠ r := hr1.symm
        simp [hr0, h1r]
  · intro u₀ u₁ v₀ v₁
    have hl : ∀ a b : ℂ,
        binFormEval (polyToBinForm 1 (C a * (X : ℂ[X]) + C b)) u₀ u₁ = a * u₀ + b * u₁ :=
      fun a b => by
        rw [binFormEval_def, Fin.sum_univ_two]
        simp only [Fin.val_zero, Fin.val_one, polyToBinForm_apply, pow_zero, pow_one,
          Nat.sub_zero, Nat.sub_self, coeff_add, coeff_C_mul, coeff_X, coeff_C]
        norm_num
        ring
    unfold evalBihomogPoly
    rw [binFormEval_def, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, hc0, hc1, pow_zero, pow_one,
      Nat.sub_zero, Nat.sub_self, hl]
    ring

private noncomputable def bihomogLinProd (d : ℕ) (a₁ b₁ a₀ b₀ : Fin d → ℂ) :
    Fin (d + 1) → Fin (d + 1) → ℂ :=
  polyUToBihomog d d fun j =>
    (∏ i : Fin d, bihomogLinFactor (a₁ i) (b₁ i) (a₀ i) (b₀ i)).coeff j.1

private theorem binFormEval_bihomogFiber_bihomogLinProd (d : ℕ) (a₁ b₁ a₀ b₀ : Fin d → ℂ)
    (u₀ u₁ v₀ v₁ : ℂ) :
    binFormEval (bihomogFiber (bihomogLinProd d a₁ b₁ a₀ b₀) u₀ u₁) v₀ v₁ =
      ∏ i : Fin d, ((a₁ i * u₀ + b₁ i * u₁) * v₀ + (a₀ i * u₀ + b₀ i * u₁) * v₁) := by
  have hgen : ∀ s : Finset (Fin d),
      (∏ i ∈ s, bihomogLinFactor (a₁ i) (b₁ i) (a₀ i) (b₀ i)).natDegree ≤ s.card ∧
      (∀ r : ℕ, ((∏ i ∈ s, bihomogLinFactor (a₁ i) (b₁ i) (a₀ i) (b₀ i)).coeff r).natDegree ≤
        s.card) ∧
      evalBihomogPoly s.card s.card
        (∏ i ∈ s, bihomogLinFactor (a₁ i) (b₁ i) (a₀ i) (b₀ i)) u₀ u₁ v₀ v₁ =
        ∏ i ∈ s, ((a₁ i * u₀ + b₁ i * u₁) * v₀ + (a₀ i * u₀ + b₀ i * u₁) * v₁) := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      refine ⟨by simp, fun r => ?_, ?_⟩
      · rw [Finset.prod_empty, Finset.card_empty, coeff_one]
        split_ifs <;> simp
      · simp [evalBihomogPoly, binFormEval_def, polyToBinForm_apply]
    | cons i s hi ih =>
      obtain ⟨hdeg1, hc1, hev1⟩ := bihomogLinFactor_props (a₁ i) (b₁ i) (a₀ i) (b₀ i)
      obtain ⟨hdegs, hcs, hevs⟩ := ih
      rw [Finset.prod_cons, Finset.card_cons, add_comm s.card 1]
      refine ⟨natDegree_mul_le.trans (add_le_add hdeg1 hdegs), ?_, ?_⟩
      · intro r
        have h := coeff_natDegree_prod_le (Finset.cons i s hi)
          (fun k => bihomogLinFactor (a₁ k) (b₁ k) (a₀ k) (b₀ k))
          (fun k _ => (bihomogLinFactor_props (a₁ k) (b₁ k) (a₀ k) (b₀ k)).2.1) r
        rwa [Finset.prod_cons, Finset.card_cons, add_comm s.card 1] at h
      · rw [evalBihomogPoly_mul hdeg1 hdegs hc1 hcs, hev1, hevs, Finset.prod_cons]
  have h := (hgen Finset.univ).2.2
  simp only [Finset.card_univ, Fintype.card_fin] at h
  have hfib : bihomogFiber (bihomogLinProd d a₁ b₁ a₀ b₀) u₀ u₁ =
      fun j : Fin (d + 1) => binFormEval (polyToBinForm d
        ((∏ i : Fin d, bihomogLinFactor (a₁ i) (b₁ i) (a₀ i) (b₀ i)).coeff j.1)) u₀ u₁ := by
    ext j; rw [bihomogFiber_apply]; rfl
  rw [hfib]
  exact h
/-- For every $m_1 \ge 1$ and $m_2 \ge 1$, there exist bidegree forms $G_1$ of bidegree
`(m₁, m₁)` and $G_2$ of bidegree `(m₂, m₂)` whose vertical resultant `bihomogVRes G₁ G₂` has
nonzero homogeneous discriminant. -/
theorem exists_bihomog_vRes_disc_ne_zero (m₁ m₂ : ℕ) (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) :
    ∃ (G₁ : Fin (m₁ + 1) → Fin (m₁ + 1) → ℂ) (G₂ : Fin (m₂ + 1) → Fin (m₂ + 1) → ℂ),
      binFormDisc (m₁ * m₂ + m₂ * m₁) (bihomogVRes G₁ G₂) ≠ 0 := by
  let G₁ := bihomogLinProd m₁ (fun _ => 0) (fun _ => 1)
    (fun r => -((2 : ℂ) ^ (r.1 + 1))) (fun _ => 0)
  let G₂ := bihomogLinProd m₂ (fun s => (3 : ℂ) ^ (s.1 + 1)) (fun _ => 0)
    (fun _ => 0) (fun _ => -1)
  refine ⟨G₁, G₂, ?_⟩
  set D := m₁ * m₂ + m₂ * m₁
  have h2D : 2 ≤ D := by
    have : 1 ≤ m₁ * m₂ := Nat.mul_pos hm₁ hm₂
    dsimp [D]; lia
  have hcD : (toPoly (bihomogVRes G₁ G₂)).coeff D ≠ 0 := by
    rw [show D = (Fin.last D).1 from (Fin.val_last D).symm,
      coeff_toPoly_fin (bihomogVRes G₁ G₂) (Fin.last D),
      ← binFormEval_one_zero (bihomogVRes G₁ G₂), binFormEval_bihomogVRes]
    apply binFormRes_ne_zero_of_no_common_root
    intro v₀ v₁ hv ⟨h1, h2⟩
    rw [binFormEval_bihomogFiber_bihomogLinProd, Finset.prod_eq_zero_iff] at h1 h2
    rcases h1 with ⟨r, _, hr0⟩
    rcases h2 with ⟨s, _, hs0⟩
    have hv₁ : v₁ = 0 := by
      have h2ne : -((2 : ℂ) ^ (r.1 + 1)) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ (by norm_num))
      exact (mul_eq_zero.mp (by linear_combination hr0)).resolve_left h2ne
    have hv₀ : v₀ = 0 := by
      have h3ne : ((3 : ℂ) ^ (s.1 + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
      exact (mul_eq_zero.mp (by linear_combination hs0)).resolve_left h3ne
    exact hv.elim (fun h => h hv₀) (fun h => h hv₁)
  let N : Fin m₁ → Fin m₂ → ℝ := fun r s => (2 : ℝ) ^ (r.1 + 1) * (3 : ℝ) ^ (s.1 + 1)
  have hN_pos : ∀ r s, 0 < N r s := fun r s => by dsimp [N]; positivity
  let ρ : Fin m₁ → Fin m₂ → ℝ := fun r s => (Real.sqrt (N r s))⁻¹
  have hρ_pos : ∀ r s, 0 < ρ r s := fun r s => inv_pos.mpr (Real.sqrt_pos.mpr (hN_pos r s))
  let rootOf : Bool × Fin m₁ × Fin m₂ → ℂ := fun t =>
    if t.1 then (ρ t.2.1 t.2.2 : ℂ) else -(ρ t.2.1 t.2.2 : ℂ)
  have hroot_inj : Function.Injective rootOf := by
    rintro ⟨b₁, r₁, s₁⟩ ⟨b₂, r₂, s₂⟩ heq
    have hre := congrArg Complex.re heq
    dsimp only [rootOf] at hre
    have hp1 := hρ_pos r₁ s₁
    have hp2 := hρ_pos r₂ s₂
    have hb : b₁ = b₂ := by
      cases b₁ <;> cases b₂
      · rfl
      · simp at hre; linarith
      · simp at hre; linarith
      · rfl
    subst hb
    have hρ_eq : ρ r₁ s₁ = ρ r₂ s₂ := by cases b₁ <;> simp at hre <;> linarith
    have hsq_eq : Real.sqrt (N r₁ s₁) = Real.sqrt (N r₂ s₂) := inv_inj.mp hρ_eq
    have hN_eq : N r₁ s₁ = N r₂ s₂ := by
      rw [← Real.sq_sqrt (hN_pos r₁ s₁).le, ← Real.sq_sqrt (hN_pos r₂ s₂).le, hsq_eq]
    have hcast : (((2 ^ (r₁.1 + 1) * 3 ^ (s₁.1 + 1) : ℕ) : ℝ)) =
        ((2 ^ (r₂.1 + 1) * 3 ^ (s₂.1 + 1) : ℕ) : ℝ) := by
      push_cast; exact hN_eq
    obtain ⟨hr, hs⟩ := nat_two_three_pow_inj (Nat.cast_injective hcast)
    exact Prod.ext rfl (Prod.ext (Fin.ext (Nat.succ.inj hr)) (Fin.ext (Nat.succ.inj hs)))
  let s_fin : Finset ℂ := (Finset.univ : Finset (Bool × Fin m₁ × Fin m₂)).image rootOf
  have hcard : s_fin.card = D := by
    rw [Finset.card_image_of_injective _ hroot_inj]
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    dsimp [D]; ring
  have hroots : ∀ z ∈ s_fin, (toPoly (bihomogVRes G₁ G₂)).eval z = 0 := by
    intro z hz
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hz
    rw [← binFormEval_one, binFormEval_bihomogVRes,
      binFormRes_eq_zero_iff_exists_common_root (Or.inl (by lia))]
    let r := t.2.1
    let s := t.2.2
    let a := rootOf t
    have ha_sq : a ^ 2 = (((2 : ℂ) ^ (r.1 + 1) * (3 : ℂ) ^ (s.1 + 1)))⁻¹ := by
      have hρ_sq : (ρ r s) ^ 2 = (N r s)⁻¹ := by rw [inv_pow, Real.sq_sqrt (hN_pos r s).le]
      have ha2 : a ^ 2 = (((ρ r s) ^ 2 : ℝ) : ℂ) := by
        dsimp [a, rootOf]; cases t.1 <;> simp <;> norm_cast
      rw [ha2, hρ_sq]; dsimp [N]; push_cast; rfl
    have hmul1 : (2 : ℂ) ^ (r.1 + 1) * (3 : ℂ) ^ (s.1 + 1) * a ^ 2 = 1 := by
      rw [ha_sq]
      exact mul_inv_cancel₀ (mul_ne_zero (pow_ne_zero _ (by norm_num))
        (pow_ne_zero _ (by norm_num)))
    refine ⟨(2 : ℂ) ^ (r.1 + 1) * a, 1, Or.inr one_ne_zero, ?_, ?_⟩
    · rw [binFormEval_bihomogFiber_bihomogLinProd]
      exact Finset.prod_eq_zero (Finset.mem_univ r) (by ring)
    · rw [binFormEval_bihomogFiber_bihomogLinProd]
      exact Finset.prod_eq_zero (Finset.mem_univ s) (by linear_combination hmul1)
  obtain ⟨hdeg, hsq⟩ := natDegree_and_squarefree_of_card_roots
    (natDegree_toPoly_le (bihomogVRes G₁ G₂)) hcD s_fin hcard hroots
  exact binFormDisc_ne_zero_of_natDegree_eq_of_squarefree h2D _ hdeg hsq

/-! ### Part 4: Disjointness Witnesses for Ramification and Triple-Intersection Loci -/

private theorem binFormEval_polyToBinForm_linear_pow (k : ℕ) (a b u₀ u₁ : ℂ) :
    binFormEval (polyToBinForm k ((C a * X + C b) ^ k)) u₀ u₁ = (a * u₀ + b * u₁) ^ k := by
  induction k with
  | zero => simp [binFormEval_def, polyToBinForm_apply]
  | succ k ih =>
    have hdeg1 : (C a * X + C b).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (by simp)) (by simp))
    have hdegk : ((C a * X + C b) ^ k).natDegree ≤ k :=
      (natDegree_pow_le.trans (Nat.mul_le_mul_left k hdeg1)).trans (by simp)
    rw [pow_succ', pow_succ', add_comm k 1, binFormEval_polyToBinForm_mul hdeg1 hdegk, ih]
    refine congr_arg₂ ((· * ·) : ℂ → ℂ → ℂ) ?_ rfl
    rw [binFormEval_def, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, polyToBinForm_apply, pow_zero, pow_one,
      Nat.sub_zero, Nat.sub_self, coeff_add, coeff_C_mul, coeff_X, coeff_C]
    norm_num
    ring

private noncomputable def binomBihomog (m : ℕ) (a b c d : ℂ) :
    Fin (m + 1) → Fin (m + 1) → ℂ :=
  polyUToBihomog m m fun j =>
    if j.1 = m then (C a * X + C b) ^ m
    else if j.1 = 0 then -((C c * X + C d) ^ m)
    else 0

private theorem binomBihomog_fiber_props {m : ℕ} (hm : 2 ≤ m) (a b c d u₀ u₁ : ℂ) :
    (∀ v₀ v₁ : ℂ, binFormEval (bihomogFiber (binomBihomog m a b c d) u₀ u₁) v₀ v₁ =
      (a * u₀ + b * u₁) ^ m * v₀ ^ m - (c * u₀ + d * u₁) ^ m * v₁ ^ m) ∧
    (binFormEval (bihomogVDisc (binomBihomog m a b c d)) u₀ u₁ = 0 →
      a * u₀ + b * u₁ = 0 ∨ c * u₀ + d * u₁ = 0) := by
  have hneg : ∀ p : ℂ[X],
      binFormEval (polyToBinForm m (-p)) u₀ u₁ = -binFormEval (polyToBinForm m p) u₀ u₁ :=
    fun p => by
      simp only [binFormEval_def, polyToBinForm_apply, coeff_neg, neg_mul, Finset.sum_neg_distrib]
  have hfib : ∀ j : Fin (m + 1), bihomogFiber (binomBihomog m a b c d) u₀ u₁ j =
      if j.1 = m then (a * u₀ + b * u₁) ^ m
      else if j.1 = 0 then -((c * u₀ + d * u₁) ^ m) else 0 := fun j => by
    rw [bihomogFiber_apply]
    have heq : (fun i => binomBihomog m a b c d i j) =
        polyToBinForm m (if j.1 = m then (C a * X + C b) ^ m
          else if j.1 = 0 then -((C c * X + C d) ^ m) else 0) := rfl
    rw [heq]
    split_ifs with hjm hj0
    · exact binFormEval_polyToBinForm_linear_pow m a b u₀ u₁
    · rw [hneg, binFormEval_polyToBinForm_linear_pow]
    · simp [binFormEval_def, polyToBinForm_apply]
  have hpair_sub : ({0, Fin.last m} : Finset (Fin (m + 1))) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hne_pair : (0 : Fin (m + 1)) ≠ Fin.last m := fun h => by
    have := congrArg Fin.val h; simp at this; lia
  constructor
  · intro v₀ v₁
    rw [binFormEval_def]
    simp_rw [hfib]
    rw [← Finset.sum_subset hpair_sub]
    · rw [Finset.sum_pair hne_pair]
      simp only [Fin.val_zero, Fin.val_last, show (0 : ℕ) ≠ m by lia, ↓reduceIte,
        pow_zero, mul_one, Nat.sub_zero, Nat.sub_self]
      ring
    · intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have hj0 : j.1 ≠ 0 := fun h => hj.1 (Fin.ext h)
      have hjm : j.1 ≠ m := fun h => hj.2 (Fin.ext h)
      simp [hj0, hjm]
  · intro hdisc0
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨hab, hcd⟩
    have hα : (a * u₀ + b * u₁) ^ m ≠ 0 := pow_ne_zero m hab
    have hβ : (c * u₀ + d * u₁) ^ m ≠ 0 := pow_ne_zero m hcd
    have hto : toPoly (bihomogFiber (binomBihomog m a b c d) u₀ u₁) =
        C ((a * u₀ + b * u₁) ^ m) * (X ^ m - C ((c * u₀ + d * u₁) ^ m /
          (a * u₀ + b * u₁) ^ m)) := by
      rw [toPoly_def]
      simp_rw [hfib]
      rw [← Finset.sum_subset hpair_sub]
      · rw [Finset.sum_pair hne_pair]
        simp only [Fin.val_zero, Fin.val_last, show (0 : ℕ) ≠ m by lia, ↓reduceIte,
          pow_zero, mul_one, map_neg]
        rw [mul_sub, ← map_mul, mul_div_cancel₀ _ hα]; ring
      · intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        have hj0 : j.1 ≠ 0 := fun h => hj.1 (Fin.ext h)
        have hjm : j.1 ≠ m := fun h => hj.2 (Fin.ext h)
        simp [hj0, hjm]
    obtain ⟨hdeg0, hsq0, _⟩ := squarefree_X_pow_sub_C (k := m) (by lia) (div_ne_zero hβ hα)
    have hdeg : (toPoly (bihomogFiber (binomBihomog m a b c d) u₀ u₁)).natDegree = m := by
      rw [hto, natDegree_C_mul hα, hdeg0]
    have hsq : Squarefree (toPoly (bihomogFiber (binomBihomog m a b c d) u₀ u₁)) := by
      rw [hto]
      intro x hx
      apply hsq0 x
      rcases hx with ⟨y, hy⟩
      refine ⟨C ((a * u₀ + b * u₁) ^ m)⁻¹ * y, ?_⟩
      calc X ^ m - C ((c * u₀ + d * u₁) ^ m / (a * u₀ + b * u₁) ^ m)
          = C ((a * u₀ + b * u₁) ^ m)⁻¹ *
              (C ((a * u₀ + b * u₁) ^ m) *
                (X ^ m - C ((c * u₀ + d * u₁) ^ m / (a * u₀ + b * u₁) ^ m))) := by
            rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hα, map_one, one_mul]
        _ = C ((a * u₀ + b * u₁) ^ m)⁻¹ * (x * x * y) := by rw [hy]
        _ = x * x * (C ((a * u₀ + b * u₁) ^ m)⁻¹ * y) := by ring
    rw [binFormEval_bihomogVDisc] at hdisc0
    exact binFormDisc_ne_zero_of_natDegree_eq_of_squarefree hm _ hdeg hsq hdisc0
/-- For every $m_1 \ge 2$ and $m_2 \ge 2$, there exist bidegree forms $G_1$ of bidegree
`(m₁, m₁)` and $G_2$ of bidegree `(m₂, m₂)` such that both resultants
`binFormRes (bihomogVDisc G₂) (bihomogVRes G₁ G₂)` and
`binFormRes (bihomogVDisc G₁) (bihomogVRes G₁ G₂)` are nonzero. -/
theorem exists_bihomog_vDisc_vRes_res_ne_zero (m₁ m₂ : ℕ) (hm₁ : 2 ≤ m₁) (hm₂ : 2 ≤ m₂) :
    ∃ (G₁ : Fin (m₁ + 1) → Fin (m₁ + 1) → ℂ) (G₂ : Fin (m₂ + 1) → Fin (m₂ + 1) → ℂ),
      binFormRes (bihomogVDisc G₂) (bihomogVRes G₁ G₂) ≠ 0 ∧
        binFormRes (bihomogVDisc G₁) (bihomogVRes G₁ G₂) ≠ 0 := by
  let G₁ := binomBihomog m₁ 1 1 1 2
  let G₂ := binomBihomog m₂ 1 0 0 1
  have hp₁ := fun u₀ u₁ => binomBihomog_fiber_props hm₁ 1 1 1 2 u₀ u₁
  have hp₂ := fun u₀ u₁ => binomBihomog_fiber_props hm₂ 1 0 0 1 u₀ u₁
  refine ⟨G₁, G₂, ?_, ?_⟩
  · apply binFormRes_ne_zero_of_no_common_root
    intro u₀ u₁ hu ⟨hd₂, hres⟩
    rw [binFormEval_bihomogVRes,
      binFormRes_eq_zero_iff_exists_common_root (Or.inl (by lia))] at hres
    rcases hres with ⟨v₀, v₁, hv, hf₁, hf₂⟩
    rw [(hp₁ u₀ u₁).1] at hf₁
    rw [(hp₂ u₀ u₁).1] at hf₂
    rcases (hp₂ u₀ u₁).2 hd₂ with hu₀0 | hu₁0
    · have hu₀ : u₀ = 0 := by linear_combination hu₀0
      subst hu₀
      have hu₁ : u₁ ≠ 0 := hu.resolve_left (not_not.mpr rfl)
      have hv₁ : v₁ = 0 := by
        have h : u₁ ^ m₂ * v₁ ^ m₂ = 0 := by
          simp only [mul_zero, add_zero, zero_add, zero_pow (by lia : m₂ ≠ 0), zero_mul,
            zero_sub, one_mul, neg_eq_zero] at hf₂
          exact hf₂
        exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_left (pow_ne_zero m₂ hu₁))
      subst hv₁
      have hv₀ : v₀ = 0 := by
        have h : u₁ ^ m₁ * v₀ ^ m₁ = 0 := by
          simp only [mul_zero, zero_add, one_mul, zero_pow (by lia : m₁ ≠ 0), sub_zero] at hf₁
          exact hf₁
        exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_left (pow_ne_zero m₁ hu₁))
      exact hv.elim (fun h => h hv₀) (fun h => h rfl)
    · have hu₁ : u₁ = 0 := by linear_combination hu₁0
      subst hu₁
      have hu₀ : u₀ ≠ 0 := hu.resolve_right (not_not.mpr rfl)
      have hv₀ : v₀ = 0 := by
        have h : u₀ ^ m₂ * v₀ ^ m₂ = 0 := by
          simp only [mul_zero, add_zero, one_mul, zero_pow (by lia : m₂ ≠ 0), zero_mul,
            sub_zero] at hf₂
          exact hf₂
        exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_left (pow_ne_zero m₂ hu₀))
      subst hv₀
      have hv₁ : v₁ = 0 := by
        have h : u₀ ^ m₁ * v₁ ^ m₁ = 0 := by
          simp only [mul_zero, add_zero, one_mul, zero_pow (by lia : m₁ ≠ 0), zero_sub,
            neg_eq_zero] at hf₁
          exact hf₁
        exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_left (pow_ne_zero m₁ hu₀))
      exact hv.elim (fun h => h rfl) (fun h => h hv₁)
  · apply binFormRes_ne_zero_of_no_common_root
    intro u₀ u₁ hu ⟨hd₁, hres⟩
    rw [binFormEval_bihomogVRes,
      binFormRes_eq_zero_iff_exists_common_root (Or.inl (by lia))] at hres
    rcases hres with ⟨v₀, v₁, hv, hf₁, hf₂⟩
    rw [(hp₁ u₀ u₁).1] at hf₁
    rw [(hp₂ u₀ u₁).1] at hf₂
    rcases (hp₁ u₀ u₁).2 hd₁ with hsum1 | hsum2
    · have hu₀_eq : u₀ = -u₁ := by linear_combination hsum1
      subst hu₀_eq
      have hu₁ : u₁ ≠ 0 := fun h0 => hu.elim (fun h => h (by simp [h0])) (fun h => h h0)
      have hv₁ : v₁ = 0 := by
        have h : u₁ ^ m₁ * v₁ ^ m₁ = 0 := by
          have h1 : (1 : ℂ) * (-u₁) + 1 * u₁ = 0 := by ring
          have h2 : (1 : ℂ) * (-u₁) + 2 * u₁ = u₁ := by ring
          rw [h1, h2, zero_pow (by lia : m₁ ≠ 0), zero_mul, zero_sub, neg_eq_zero] at hf₁
          exact hf₁
        exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_left (pow_ne_zero m₁ hu₁))
      subst hv₁
      have hv₀ : v₀ = 0 := by
        have h : (-u₁) ^ m₂ * v₀ ^ m₂ = 0 := by
          simp only [one_mul, zero_mul, add_zero, zero_add,
            zero_pow (by lia : m₂ ≠ 0), mul_zero, sub_zero] at hf₂
          exact hf₂
        exact eq_zero_of_pow_eq_zero
          ((mul_eq_zero.mp h).resolve_left (pow_ne_zero m₂ (neg_ne_zero.mpr hu₁)))
      exact hv.elim (fun h => h hv₀) (fun h => h rfl)
    · have hu₀_eq : u₀ = -2 * u₁ := by linear_combination hsum2
      subst hu₀_eq
      have hu₁ : u₁ ≠ 0 := fun h0 => hu.elim (fun h => h (by simp [h0])) (fun h => h h0)
      have hv₀ : v₀ = 0 := by
        have h : (-u₁) ^ m₁ * v₀ ^ m₁ = 0 := by
          have h1 : (1 : ℂ) * (-2 * u₁) + 1 * u₁ = -u₁ := by ring
          have h2 : (1 : ℂ) * (-2 * u₁) + 2 * u₁ = 0 := by ring
          rw [h1, h2, zero_pow (by lia : m₁ ≠ 0), zero_mul, sub_zero] at hf₁
          exact hf₁
        exact eq_zero_of_pow_eq_zero
          ((mul_eq_zero.mp h).resolve_left (pow_ne_zero m₁ (neg_ne_zero.mpr hu₁)))
      subst hv₀
      have hv₁ : v₁ = 0 := by
        have h : u₁ ^ m₂ * v₁ ^ m₂ = 0 := by
          simp only [one_mul, zero_mul, add_zero, zero_add,
            zero_pow (by lia : m₂ ≠ 0), mul_zero, zero_sub, neg_eq_zero] at hf₂
          exact hf₂
        exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_left (pow_ne_zero m₂ hu₁))
      exact hv.elim (fun h => h rfl) (fun h => h hv₁)

/-- For every $m_0, m_1, m_2 \ge 1$, there exist bidegree forms $G_0, G_1, G_2$ such that both
`binFormRes (bihomogVRes G₀ G₂) (bihomogVRes G₁ G₂)` and
`binFormRes (bihomogVRes G₀ G₁) (bihomogVRes G₁ G₂)` are nonzero. -/
theorem exists_bihomog_triple_vRes_res_ne_zero (m₀ m₁ m₂ : ℕ)
    (_hm₀ : 1 ≤ m₀) (hm₁ : 1 ≤ m₁) (_hm₂ : 1 ≤ m₂) :
    ∃ (G₀ : Fin (m₀ + 1) → Fin (m₀ + 1) → ℂ)
      (G₁ : Fin (m₁ + 1) → Fin (m₁ + 1) → ℂ)
      (G₂ : Fin (m₂ + 1) → Fin (m₂ + 1) → ℂ),
      binFormRes (bihomogVRes G₀ G₂) (bihomogVRes G₁ G₂) ≠ 0 ∧
        binFormRes (bihomogVRes G₀ G₁) (bihomogVRes G₁ G₂) ≠ 0 := by
  let G₀ := bihomogLinProd m₀ (fun _ => 1) (fun _ => 1) (fun _ => -1) (fun _ => 1)
  let G₁ := bihomogLinProd m₁ (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => -2)
  let G₂ := bihomogLinProd m₂ (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => -1)
  have h12_axes : ∀ u₀ u₁ : ℂ, (u₀ ≠ 0 ∨ u₁ ≠ 0) →
      binFormEval (bihomogVRes G₁ G₂) u₀ u₁ = 0 → u₀ = 0 ∨ u₁ = 0 := by
    intro u₀ u₁ hu hres
    rw [binFormEval_bihomogVRes,
      binFormRes_eq_zero_iff_exists_common_root (Or.inl (by lia))] at hres
    rcases hres with ⟨v₀, v₁, hv, hf₁, hf₂⟩
    rw [binFormEval_bihomogFiber_bihomogLinProd, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] at hf₁ hf₂
    have he1 : u₀ * v₀ - 2 * u₁ * v₁ = 0 := by linear_combination eq_zero_of_pow_eq_zero hf₁
    have he2 : u₀ * v₀ - u₁ * v₁ = 0 := by linear_combination eq_zero_of_pow_eq_zero hf₂
    have huv1 : u₁ * v₁ = 0 := by linear_combination he2 - he1
    have huv0 : u₀ * v₀ = 0 := by linear_combination he2 + huv1
    rcases mul_eq_zero.mp huv1 with hu₁ | hv₁
    · exact Or.inr hu₁
    · subst hv₁
      have hv₀ : v₀ ≠ 0 := hv.resolve_right (not_not.mpr rfl)
      exact Or.inl ((mul_eq_zero.mp huv0).resolve_right hv₀)
  refine ⟨G₀, G₁, G₂, ?_, ?_⟩
  · apply binFormRes_ne_zero_of_no_common_root
    intro u₀ u₁ hu ⟨h02, h12⟩
    rw [binFormEval_bihomogVRes,
      binFormRes_eq_zero_iff_exists_common_root (Or.inl (by lia))] at h02
    rcases h02 with ⟨w₀, w₁, hw, hf₀, hf₂⟩
    rw [binFormEval_bihomogFiber_bihomogLinProd, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] at hf₀ hf₂
    have he0 := eq_zero_of_pow_eq_zero hf₀
    have he2 := eq_zero_of_pow_eq_zero hf₂
    rcases h12_axes u₀ u₁ hu h12 with rfl | rfl
    · have hu₁ : u₁ ≠ 0 := hu.resolve_left (not_not.mpr rfl)
      have hw₁ : w₁ = 0 := (mul_eq_zero.mp (by linear_combination -he2)).resolve_left hu₁
      subst hw₁
      have hw₀ : w₀ ≠ 0 := hw.resolve_right (not_not.mpr rfl)
      exact mul_ne_zero hu₁ hw₀ (by linear_combination he0)
    · have hu₀ : u₀ ≠ 0 := hu.resolve_right (not_not.mpr rfl)
      have hw₀ : w₀ = 0 := (mul_eq_zero.mp (by linear_combination he2)).resolve_left hu₀
      subst hw₀
      have hw₁ : w₁ ≠ 0 := hw.resolve_left (not_not.mpr rfl)
      exact mul_ne_zero hu₀ hw₁ (by linear_combination -he0)
  · apply binFormRes_ne_zero_of_no_common_root
    intro u₀ u₁ hu ⟨h01, h12⟩
    rw [binFormEval_bihomogVRes,
      binFormRes_eq_zero_iff_exists_common_root (Or.inl (by lia))] at h01
    rcases h01 with ⟨w₀, w₁, hw, hf₀, hf₁⟩
    rw [binFormEval_bihomogFiber_bihomogLinProd, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] at hf₀ hf₁
    have he0 := eq_zero_of_pow_eq_zero hf₀
    have he1 := eq_zero_of_pow_eq_zero hf₁
    rcases h12_axes u₀ u₁ hu h12 with rfl | rfl
    · have hu₁ : u₁ ≠ 0 := hu.resolve_left (not_not.mpr rfl)
      have hw₁ : w₁ = 0 :=
        (mul_eq_zero.mp (by linear_combination -he1)).resolve_left
          (mul_ne_zero two_ne_zero hu₁)
      subst hw₁
      have hw₀ : w₀ ≠ 0 := hw.resolve_right (not_not.mpr rfl)
      exact mul_ne_zero hu₁ hw₀ (by linear_combination he0)
    · have hu₀ : u₀ ≠ 0 := hu.resolve_right (not_not.mpr rfl)
      have hw₀ : w₀ = 0 := (mul_eq_zero.mp (by linear_combination he1)).resolve_left hu₀
      subst hw₀
      have hw₁ : w₁ ≠ 0 := hw.resolve_left (not_not.mpr rfl)
      exact mul_ne_zero hu₀ hw₁ (by linear_combination -he0)
/-! ### Part 5: Universal Coefficient Space and Generic Discriminant Polynomial -/

/-- Index type for the coefficient space of a surface $S_d$ ($d = 2n + \delta$) in Theorems 3 and
4: pairs $\langle j, \alpha \rangle$ where $j \in \{0, \dots, n\}$ and
$\alpha \in \mathrm{Monom4}(2j + \delta)$. -/
abbrev CoeffIdx (n δ : ℕ) : Type := Σ j : Fin (n + 1), Monom4 (2 * j.1 + δ)

/-- Single-orientation genericity conditions on a tuple of bidegree `(2j + δ, 2j + δ)` forms
($j = 0, \dots, n$). -/
@[expose] def IsGenericOrientedTuple (n δ : ℕ)
    (G : (j : Fin (n + 1)) → Fin (2 * j.1 + δ + 1) → Fin (2 * j.1 + δ + 1) → ℂ) : Prop :=
  let j₂ : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  let j₁ : Fin (n + 1) := ⟨n - 1, by lia⟩
  let j₀ : Fin (n + 1) := ⟨n - 2, by lia⟩
  G 0 0 0 ≠ 0 ∧
  (∀ k : Fin n, binFormDisc ((2 * k.succ.1 + δ) * (2 * (2 * k.succ.1 + δ) - 2))
    (bihomogVDisc (G k.succ)) ≠ 0) ∧
  binFormDisc ((2 * j₁.1 + δ) * (2 * j₂.1 + δ) + (2 * j₂.1 + δ) * (2 * j₁.1 + δ))
    (bihomogVRes (G j₁) (G j₂)) ≠ 0 ∧
  binFormRes (bihomogVDisc (G j₂)) (bihomogVRes (G j₁) (G j₂)) ≠ 0 ∧
  binFormRes (bihomogVDisc (G j₁)) (bihomogVRes (G j₁) (G j₂)) ≠ 0 ∧
  (1 ≤ 2 * j₀.1 + δ →
    binFormRes (bihomogVRes (G j₀) (G j₂)) (bihomogVRes (G j₁) (G j₂)) ≠ 0 ∧
      binFormRes (bihomogVRes (G j₀) (G j₁)) (bihomogVRes (G j₁) (G j₂)) ≠ 0)

/-- Full genericity predicate on a tuple of bidegree `(2j + δ, 2j + δ)` forms ($j = 0, \dots, n$),
enforcing `IsGenericOrientedTuple` along both rulings of $Q(\mathbb{C}) \cong
\mathbb{C}P^1 \times \mathbb{C}P^1$. -/
@[expose] def IsGenericBihomogTuple (n δ : ℕ)
    (G : (j : Fin (n + 1)) → Fin (2 * j.1 + δ + 1) → Fin (2 * j.1 + δ + 1) → ℂ) : Prop :=
  IsGenericOrientedTuple n δ G ∧ IsGenericOrientedTuple n δ (fun j => transposeBihomog (G j))

/-- Universal Segre-pullback linear forms in `MvPolynomial (CoeffIdx n δ) ℂ`. -/
noncomputable def univBihomog (n δ : ℕ) (j : Fin (n + 1))
    (i r : Fin (2 * j.1 + δ + 1)) : MvPolynomial (CoeffIdx n δ) ℂ :=
  MvPolynomial.rename (fun α => (⟨j, α⟩ : CoeffIdx n δ)) (pullbackBihomogMv (2 * j.1 + δ) i r)

@[simp]
theorem aeval_univBihomog (n δ : ℕ) (c : CoeffIdx n δ → ℂ) (j : Fin (n + 1))
    (i r : Fin (2 * j.1 + δ + 1)) :
    MvPolynomial.aeval c (univBihomog n δ j i r) =
      pullbackBihomog (2 * j.1 + δ) (fun α => c ⟨j, α⟩) i r := by
  unfold univBihomog
  rw [MvPolynomial.aeval_rename]
  exact aeval_pullbackBihomogMv (2 * j.1 + δ) (fun α => c ⟨j, α⟩) i r

/-- Polymorphic product of all single-orientation resultant and discriminant factors. -/
noncomputable def orientedDiscVal {R : Type*} [CommRing R] (n δ : ℕ)
    (M : (j : Fin (n + 1)) → Fin (2 * j.1 + δ + 1) → Fin (2 * j.1 + δ + 1) → R) : R :=
  let j₂ : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  let j₁ : Fin (n + 1) := ⟨n - 1, by lia⟩
  let j₀ : Fin (n + 1) := ⟨n - 2, by lia⟩
  M 0 0 0 *
    (∏ k : Fin n, binFormDisc ((2 * k.succ.1 + δ) * (2 * (2 * k.succ.1 + δ) - 2))
      (bihomogVDisc (M k.succ))) *
    binFormDisc ((2 * j₁.1 + δ) * (2 * j₂.1 + δ) + (2 * j₂.1 + δ) * (2 * j₁.1 + δ))
      (bihomogVRes (M j₁) (M j₂)) *
    binFormRes (bihomogVDisc (M j₂)) (bihomogVRes (M j₁) (M j₂)) *
    binFormRes (bihomogVDisc (M j₁)) (bihomogVRes (M j₁) (M j₂)) *
    (if 1 ≤ 2 * j₀.1 + δ then
      binFormRes (bihomogVRes (M j₀) (M j₂)) (bihomogVRes (M j₁) (M j₂)) *
        binFormRes (bihomogVRes (M j₀) (M j₁)) (bihomogVRes (M j₁) (M j₂))
    else 1)

/-- Universal discriminant polynomial $\mathcal{D}_{n,\delta} \in
\mathbb{C}[\mathrm{CoeffIdx}(n, \delta)]$ cutting out the generic surface locus of Theorem 5. -/
noncomputable def genericDiscPoly (n δ : ℕ) : MvPolynomial (CoeffIdx n δ) ℂ :=
  orientedDiscVal n δ (univBihomog n δ) *
    orientedDiscVal n δ (fun j => transposeBihomog (univBihomog n δ j))

private theorem orientedDiscVal_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (n δ : ℕ) (M : (j : Fin (n + 1)) → Fin (2 * j.1 + δ + 1) → Fin (2 * j.1 + δ + 1) → R) :
    φ (orientedDiscVal n δ M) = orientedDiscVal n δ (fun j i r => φ (M j i r)) := by
  unfold orientedDiscVal
  dsimp only []
  simp only [map_mul, map_prod, binFormDisc_map, binFormRes_map, bihomogVDisc_map,
    bihomogVRes_map]
  congr 1
  split_ifs <;> simp only [map_mul, map_one, binFormRes_map, bihomogVRes_map]

private theorem eval_eq_aeval {σ : Type*} (c : σ → ℂ) (P : MvPolynomial σ ℂ) :
    MvPolynomial.eval c P = MvPolynomial.aeval c P := by
  rw [← MvPolynomial.coe_aeval_eq_eval]
  rfl

private theorem orientedDiscVal_ne_zero_iff (n δ : ℕ)
    (G : (j : Fin (n + 1)) → Fin (2 * j.1 + δ + 1) → Fin (2 * j.1 + δ + 1) → ℂ) :
    orientedDiscVal n δ G ≠ 0 ↔ IsGenericOrientedTuple n δ G := by
  unfold orientedDiscVal IsGenericOrientedTuple
  dsimp only []
  simp only [mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_true_left]
  split_ifs with h1
  · rw [mul_ne_zero_iff]
    exact ⟨fun ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩ => ⟨a, b, c, d, e, fun _ => f⟩,
      fun ⟨a, b, c, d, e, f⟩ => ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f h1⟩⟩
  · exact ⟨fun ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, _⟩ => ⟨a, b, c, d, e, fun h => (h1 h).elim⟩,
      fun ⟨a, b, c, d, e, _⟩ => ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, one_ne_zero⟩⟩

private theorem orientedDiscVal_ne_zero_of_surj (n δ : ℕ) (hn : 2 ≤ n)
    (M : (j : Fin (n + 1)) → Fin (2 * j.1 + δ + 1) → Fin (2 * j.1 + δ + 1) →
      MvPolynomial (CoeffIdx n δ) ℂ)
    (hsurj : ∀ W : (j : Fin (n + 1)) → Fin (2 * j.1 + δ + 1) → Fin (2 * j.1 + δ + 1) → ℂ,
      ∃ c : CoeffIdx n δ → ℂ, (fun j i r => MvPolynomial.eval c (M j i r)) = W) :
    orientedDiscVal n δ M ≠ 0 := by
  let j₂ : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  let j₁ : Fin (n + 1) := ⟨n - 1, by lia⟩
  let j₀ : Fin (n + 1) := ⟨n - 2, by lia⟩
  let Z : (j : Fin (n + 1)) → Fin (2 * j.1 + δ + 1) → Fin (2 * j.1 + δ + 1) → ℂ :=
    fun _ _ _ => 0
  have hj12 : j₁ ≠ j₂ := fun h => by have := congrArg Fin.val h; dsimp [j₁, j₂] at this; lia
  have hj01 : j₀ ≠ j₁ := fun h => by have := congrArg Fin.val h; dsimp [j₀, j₁] at this; lia
  have hj02 : j₀ ≠ j₂ := fun h => by have := congrArg Fin.val h; dsimp [j₀, j₂] at this; lia
  have heval_ne : ∀ {P : MvPolynomial (CoeffIdx n δ) ℂ}
      {W : (j : Fin (n + 1)) → Fin (2 * j.1 + δ + 1) → Fin (2 * j.1 + δ + 1) → ℂ},
      (∀ c : CoeffIdx n δ → ℂ,
        (fun j i r => MvPolynomial.eval c (M j i r)) = W → MvPolynomial.eval c P ≠ 0) →
      P ≠ 0 := fun h hP0 => by
    obtain ⟨c, hc⟩ := hsurj _
    exact h c hc (by simp [hP0])
  unfold orientedDiscVal
  dsimp only []
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_) ?_
  · exact heval_ne (W := fun _ _ _ => 1) fun c hc => by
      have := congrFun (congrFun (congrFun hc 0) 0) 0; simp [this]
  · rw [Finset.prod_ne_zero_iff]
    intro k _
    obtain ⟨Gk, hGk⟩ := exists_bihomog_vDisc_disc_ne_zero (2 * k.succ.1 + δ) (by lia)
    exact heval_ne (W := Function.update Z k.succ Gk) fun c hc => by
      rw [binFormDisc_map, bihomogVDisc_map, congrFun hc k.succ, Function.update_self]
      exact hGk
  · obtain ⟨G₁, G₂, hG12⟩ :=
      exists_bihomog_vRes_disc_ne_zero (2 * j₁.1 + δ) (2 * j₂.1 + δ)
        (by dsimp [j₁]; lia) (by dsimp [j₂]; lia)
    exact heval_ne (W := Function.update (Function.update Z j₁ G₁) j₂ G₂) fun c hc => by
      rw [binFormDisc_map, bihomogVRes_map, congrFun hc j₁, congrFun hc j₂]
      simpa [hj12] using hG12
  · obtain ⟨G₁, G₂, h4, _⟩ :=
      exists_bihomog_vDisc_vRes_res_ne_zero (2 * j₁.1 + δ) (2 * j₂.1 + δ)
        (by dsimp [j₁]; lia) (by dsimp [j₂]; lia)
    exact heval_ne (W := Function.update (Function.update Z j₁ G₁) j₂ G₂) fun c hc => by
      rw [binFormRes_map, bihomogVDisc_map, bihomogVRes_map, congrFun hc j₁, congrFun hc j₂]
      simpa [hj12] using h4
  · obtain ⟨G₁, G₂, _, h5⟩ :=
      exists_bihomog_vDisc_vRes_res_ne_zero (2 * j₁.1 + δ) (2 * j₂.1 + δ)
        (by dsimp [j₁]; lia) (by dsimp [j₂]; lia)
    exact heval_ne (W := Function.update (Function.update Z j₁ G₁) j₂ G₂) fun c hc => by
      rw [binFormRes_map, bihomogVDisc_map, bihomogVRes_map, congrFun hc j₁, congrFun hc j₂]
      simpa [hj12] using h5
  · split_ifs with hm₀
    · obtain ⟨G₀, G₁, G₂, h6a, h6b⟩ :=
        exists_bihomog_triple_vRes_res_ne_zero (2 * j₀.1 + δ) (2 * j₁.1 + δ) (2 * j₂.1 + δ)
          hm₀ (by dsimp [j₁]; lia) (by dsimp [j₂]; lia)
      let W := Function.update (Function.update (Function.update Z j₀ G₀) j₁ G₁) j₂ G₂
      refine mul_ne_zero ?_ ?_
      · exact heval_ne (W := W) fun c hc => by
          rw [binFormRes_map, bihomogVRes_map, bihomogVRes_map,
            congrFun hc j₀, congrFun hc j₁, congrFun hc j₂]
          simpa [W, hj12, hj01, hj02] using h6a
      · exact heval_ne (W := W) fun c hc => by
          rw [binFormRes_map, bihomogVRes_map, bihomogVRes_map,
            congrFun hc j₀, congrFun hc j₁, congrFun hc j₂]
          simpa [W, hj12, hj01, hj02] using h6b
    · exact one_ne_zero

/-- For every $n \ge 2$ and $\delta \in \mathbb{N}$, the universal discriminant polynomial
`genericDiscPoly n δ` is nonzero. -/
theorem genericDiscPoly_ne_zero (n δ : ℕ) (hn : 2 ≤ n) : genericDiscPoly n δ ≠ 0 := by
  unfold genericDiscPoly
  refine mul_ne_zero ?_ ?_
  · refine orientedDiscVal_ne_zero_of_surj n δ hn (univBihomog n δ) fun W => ?_
    refine ⟨fun x => pullbackBihomogSection (2 * x.1.1 + δ) (W x.1) x.2, ?_⟩
    ext j i r
    rw [eval_eq_aeval, aeval_univBihomog]
    dsimp only []
    rw [pullbackBihomog_section]
  · refine orientedDiscVal_ne_zero_of_surj n δ hn
      (fun j => transposeBihomog (univBihomog n δ j)) fun W => ?_
    refine ⟨fun x => pullbackBihomogSection (2 * x.1.1 + δ) (transposeBihomog (W x.1)) x.2, ?_⟩
    ext j i r
    rw [transposeBihomog_apply, eval_eq_aeval, aeval_univBihomog]
    dsimp only []
    rw [pullbackBihomog_section, transposeBihomog_apply]

/-- Evaluating `genericDiscPoly n δ` to a nonzero complex scalar guarantees
`IsGenericBihomogTuple` on the tuple of Segre pullbacks. -/
theorem aeval_genericDiscPoly_ne_zero_implies_isGeneric (n δ : ℕ) {c : CoeffIdx n δ → ℂ}
    (hc : MvPolynomial.aeval c (genericDiscPoly n δ) ≠ 0) :
    IsGenericBihomogTuple n δ
      (fun j => pullbackBihomog (2 * j.1 + δ) (fun α => c ⟨j, α⟩)) := by
  rw [← eval_eq_aeval] at hc
  unfold genericDiscPoly at hc
  rw [map_mul, mul_ne_zero_iff] at hc
  obtain ⟨hc1, hc2⟩ := hc
  have hm1 := orientedDiscVal_map (MvPolynomial.eval c) n δ (univBihomog n δ)
  have hm2 := orientedDiscVal_map (MvPolynomial.eval c) n δ
    (fun j => transposeBihomog (univBihomog n δ j))
  have hev1 : (fun j i r => MvPolynomial.eval c (univBihomog n δ j i r)) =
      fun j => pullbackBihomog (2 * j.1 + δ) (fun α => c ⟨j, α⟩) := by
    ext j i r; rw [eval_eq_aeval, aeval_univBihomog]
  have hev2 : (fun j i r => MvPolynomial.eval c (transposeBihomog (univBihomog n δ j) i r)) =
      fun j => transposeBihomog (pullbackBihomog (2 * j.1 + δ) (fun α => c ⟨j, α⟩)) := by
    ext j i r
    rw [transposeBihomog_apply, eval_eq_aeval, aeval_univBihomog, transposeBihomog_apply]
  rw [hm1, hev1, orientedDiscVal_ne_zero_iff] at hc1
  rw [hm2, hev2, orientedDiscVal_ne_zero_iff] at hc2
  exact ⟨hc1, hc2⟩

end

end Papers.arxiv_2503_10182
