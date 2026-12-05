module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ramya, Pratik Shastri, "On the Hardness
   of Order Finding and Equivalence Testing for ROABPs", arXiv:2509.13238,
   https://arxiv.org/abs/2509.13238. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_13238.AffineOrbits

import Mathlib.Algebra.Polynomial.Derivative

/-!
# Hajós Sparsity and Affine-Power Nisan Rank Lower Bounds (Section 4.1, Lemmas 4.1 & 4.2)

This module formalizes the univariate Hajós / Rolle sparsity lemma over characteristic-`0` integral
domains and Lemmas 4.1 and 4.2 (`\label{lem:support}`, `hardness.tex:24-43`)
of `arXiv:2509.13238`, together with a formal counterexample (`lemma42_literal_counterexample`)
showing that Lemma 4.2's literal hypothesis `support.card ≥ 2` fails for `ℓ = X 0 + 1` and proving
the sharp repaired version requiring at least two variables with nonzero linear coefficients.

## Main results

* `Papers.arxiv_2509_13238.support_pow_linear_mul_ge_univariate`: univariate Hajós lemma over
  any characteristic-`0` domain.
* `Papers.arxiv_2509_13238.support_pow_linear_mul_ge`: Lemma 4.1.
* `Papers.arxiv_2509_13238.lemma42_literal_counterexample`: refutation of literal
  `hardness.tex:33`.
* `Papers.arxiv_2509_13238.roWidthInOrder_pow_affine_mul_ge`: repaired Lemma 4.2.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2509_13238

open MvPolynomial Finset

/-! ### Univariate Hajós Lemma and Lemmas 4.1 & 4.2 -/

section HajosAndRank

/-- **Univariate Hajós / Rolle sparsity lemma** over an arbitrary integral domain `R` of
characteristic `0`: if `a ≠ 0`, `b ≠ 0`, and `g ≠ 0` in `R[X]`, then
`((C a * X + C b) ^ d * g).support.card ≥ d + 1`. -/
theorem support_pow_linear_mul_ge_univariate {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∀ (d : ℕ) (g : R[X]), g ≠ 0 →
      d + 1 ≤ ((Polynomial.C a * Polynomial.X + Polynomial.C b) ^ d * g).support.card
  | 0, g, hg => by
    rw [pow_zero, one_mul]
    exact Finset.card_pos.mpr (Polynomial.support_nonempty.mpr hg)
  | d + 1, g, hg => by
    let k := g.natTrailingDegree
    have hk_div : Polynomial.X ^ k ∣ g := Polynomial.X_pow_dvd_iff.mpr fun j hj =>
      Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hj
    obtain ⟨g₀, hg_eq⟩ := hk_div
    have hg0_ne : g₀ ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hg_eq; exact hg hg_eq
    have hg0_const : g₀.coeff 0 ≠ 0 := by
      have htk : g.coeff k ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hg
      rw [hg_eq, Polynomial.coeff_X_pow_mul'] at htk
      simpa using htk
    -- Shifting by `X ^ k` preserves support cardinality.
    let q : R[X] := (Polynomial.C a * Polynomial.X + Polynomial.C b) ^ (d + 1) * g₀
    have hshift : ((Polynomial.C a * Polynomial.X + Polynomial.C b) ^ (d + 1) * g).support.card =
        q.support.card := by
      have heq : (Polynomial.C a * Polynomial.X + Polynomial.C b) ^ (d + 1) * g =
          Polynomial.X ^ k * q := by
        rw [hg_eq]; dsimp only [q]; ring
      rw [heq]
      refine Finset.card_bij (fun j _ => j - k) ?_ ?_ ?_
      · intro j hj
        rw [Polynomial.mem_support_iff] at hj ⊢
        rw [Polynomial.coeff_X_pow_mul'] at hj
        split_ifs at hj with hjk
        · exact hj
        · exact absurd rfl hj
      · intro j₁ hj₁ j₂ hj₂ heq'
        have h1 : k ≤ j₁ := by
          by_contra hlt
          have := Polynomial.mem_support_iff.mp hj₁
          rw [Polynomial.coeff_X_pow_mul', ite_eq_right hlt] at this
          exact this rfl
        have h2 : k ≤ j₂ := by
          by_contra hlt
          have := Polynomial.mem_support_iff.mp hj₂
          rw [Polynomial.coeff_X_pow_mul', ite_eq_right hlt] at this
          exact this rfl
        omega
      · intro j hj
        refine ⟨j + k, ?_, Nat.add_sub_cancel j k⟩
        rw [Polynomial.mem_support_iff] at hj ⊢
        rwa [Polynomial.coeff_X_pow_mul]
    rw [hshift]
    -- `0 ∈ q.support` since `q.coeff 0 = b ^ (d + 1) * g₀.coeff 0 ≠ 0`.
    have h0_mem : 0 ∈ q.support := by
      rw [Polynomial.mem_support_iff]
      have hq0 : q.coeff 0 = b ^ (d + 1) * g₀.coeff 0 := by
        simp [q, Polynomial.coeff_zero_eq_eval_zero]
      rw [hq0]
      exact mul_ne_zero (pow_ne_zero _ hb) hg0_const
    -- Differentiate `q`: `q.derivative = (C a * X + C b)^d * h` with `h ≠ 0`.
    let h : R[X] :=
      Polynomial.C ((d + 1 : ℕ) * a) * g₀ +
        (Polynomial.C a * Polynomial.X + Polynomial.C b) * g₀.derivative
    have hderiv : q.derivative = (Polynomial.C a * Polynomial.X + Polynomial.C b) ^ d * h := by
      dsimp only [q, h]
      rw [Polynomial.derivative_mul, Polynomial.derivative_pow]
      have hlin_d : (Polynomial.C a * Polynomial.X + Polynomial.C b).derivative =
        Polynomial.C a := by
        simp
      rw [hlin_d, Polynomial.C_mul, Polynomial.C_eq_natCast]
      push_cast
      ring
    have hh_ne : h ≠ 0 := by
      set m := g₀.natDegree
      have hlead : g₀.coeff m ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg0_ne
      intro hh0
      have hm_coeff : h.coeff m = ((d + 1 + m : ℕ) : R) * a * g₀.coeff m := by
        dsimp only [h]
        rw [Polynomial.coeff_add, Polynomial.coeff_C_mul]
        have h2 : ((Polynomial.C a * Polynomial.X + Polynomial.C b) * g₀.derivative).coeff m =
            a * ((m : R) * g₀.coeff m) := by
          rw [add_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul,
            Polynomial.coeff_C_mul]
          have hdeg_d : g₀.derivative.coeff m = 0 := by
            rw [Polynomial.coeff_derivative]
            have : g₀.coeff (m + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            rw [this, zero_mul]
          rw [hdeg_d, mul_zero, add_zero]
          cases m with
          | zero => simp
          | succ m' =>
            rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
            push_cast; ring
        rw [h2]
        push_cast; ring
      rw [hh0, Polynomial.coeff_zero] at hm_coeff
      have hpos : ((d + 1 + m : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact mul_ne_zero (mul_ne_zero hpos ha) hlead hm_coeff.symm
    have hih := support_pow_linear_mul_ge_univariate ha hb d h hh_ne
    rw [← hderiv] at hih
    -- `q.derivative.support.image (· + 1) ⊆ q.support.erase 0`.
    have hsub : q.derivative.support.image (· + 1) ⊆ q.support.erase 0 := by
      intro j hj
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
      rw [Finset.mem_erase]
      refine ⟨Nat.succ_ne_zero r, Polynomial.mem_support_iff.mpr fun h0 => ?_⟩
      have hdr := Polynomial.mem_support_iff.mp hr
      rw [Polynomial.coeff_derivative, h0, zero_mul] at hdr
      exact hdr rfl
    have hcard_le : q.derivative.support.card ≤ (q.support.erase 0).card := by
      rw [← Finset.card_image_of_injective _ Nat.succ_injective]
      exact Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem h0_mem] at hcard_le
    have hpos_q : 1 ≤ q.support.card := Finset.card_pos.mpr ⟨0, h0_mem⟩
    omega

/-- **Bivariate top-degree sparsity lemma**: in characteristic `0`, if
`ℓ = C a₁ * X i₁ + C a₂ * X i₂ + ℓ'` with `i₁ ≠ i₂`, `a₁ ≠ 0`, `a₂ ≠ 0`, `ℓ'` independent of
`i₁, i₂`, and `h ≠ 0`, then setting `k = max_{m ∈ h.support} (m i₁ + m i₂)`, there are at least
`d + 1` distinct exponents `r ≤ d + k` for which `ℓ ^ d * h` contains a monomial `m` with
`m i₁ = r` and `m i₂ = d + k - r`, and every monomial in `ℓ ^ d * h` satisfies
`m i₁ + m i₂ ≤ d + k`. -/
private theorem exists_top_deg_pairs_pow_affine_mul {F : Type*} [Field F] [CharZero F] {n : ℕ}
    {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂) {a₁ a₂ : F} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    {ℓ' h : MvPolynomial (Fin n) F}
    (hℓ' : ∀ m ∈ ℓ'.support, m i₁ = 0 ∧ m i₂ = 0) (hh : h ≠ 0) (d : ℕ) :
    let ℓ : MvPolynomial (Fin n) F := C a₁ * X i₁ + C a₂ * X i₂ + ℓ'
    ∃ (k : ℕ) (P : Finset ℕ),
      d + 1 ≤ P.card ∧
      (∀ m ∈ (ℓ ^ d * h).support, m i₁ + m i₂ ≤ d + k) ∧
      (∀ r ∈ P, r ≤ d + k ∧
        ∃ m ∈ (ℓ ^ d * h).support, m i₁ = r ∧ m i₂ = d + k - r) := by
  classical
  intro ℓ
  -- Maximal `(i₁, i₂)`-degree `k` of `h`.
  let deg12 (m : Fin n →₀ ℕ) : ℕ := m i₁ + m i₂
  let k : ℕ := h.support.sup deg12
  have hk_le_h : ∀ m ∈ h.support, deg12 m ≤ k := fun m hm => Finset.le_sup hm
  have hk_att : ∃ m ∈ h.support, deg12 m = k := by
    obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup h.support
      (MvPolynomial.support_nonempty.mpr hh) deg12
    exact ⟨m, hm, hmax.symm⟩
  -- For any `p`, `deg12 ≤ D` is preserved under sums and products.
  have hdeg_add : ∀ (p q : MvPolynomial (Fin n) F) (D : ℕ),
      (∀ m ∈ p.support, deg12 m ≤ D) → (∀ m ∈ q.support, deg12 m ≤ D) →
      ∀ m ∈ (p + q).support, deg12 m ≤ D := fun p q D hp hq m hm => by
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
    · exact hp m h1
    · exact hq m h2
  have hdeg_mul : ∀ (p q : MvPolynomial (Fin n) F) (D₁ D₂ : ℕ),
      (∀ m ∈ p.support, deg12 m ≤ D₁) → (∀ m ∈ q.support, deg12 m ≤ D₂) →
      ∀ m ∈ (p * q).support, deg12 m ≤ D₁ + D₂ := fun p q D₁ D₂ hp hq m hm => by
    have hnz := mem_support_iff.mp hm
    rw [MvPolynomial.coeff_mul] at hnz
    obtain ⟨⟨u, v⟩, huv, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
    have hu := hp u (mem_support_iff.mpr (left_ne_zero_of_mul hterm))
    have hv := hq v (mem_support_iff.mpr (right_ne_zero_of_mul hterm))
    have hsum := Finset.mem_antidiagonal.mp huv
    rw [← hsum]
    dsimp only [deg12] at hu hv ⊢
    simp only [Finsupp.add_apply]
    omega
  have hdeg_ℓ : ∀ m ∈ ℓ.support, deg12 m ≤ 1 := by
    refine hdeg_add _ _ 1 (hdeg_add _ _ 1 ?_ ?_) (fun m hm => by
      have h0 := hℓ' m hm; dsimp only [deg12]; omega)
    · intro m hm
      have h1 : C a₁ * (X i₁ : MvPolynomial (Fin n) F) = monomial (Finsupp.single i₁ 1) a₁ := by
        rw [MvPolynomial.C_mul_X_eq_monomial]
      rw [h1] at hm
      have heq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
      subst heq; simp [deg12, hne]
    · intro m hm
      have h2 : C a₂ * (X i₂ : MvPolynomial (Fin n) F) = monomial (Finsupp.single i₂ 1) a₂ := by
        rw [MvPolynomial.C_mul_X_eq_monomial]
      rw [h2] at hm
      have heq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
      subst heq; simp [deg12, hne.symm]
  have hdeg_ℓpow : ∀ t : ℕ, ∀ m ∈ (ℓ ^ t).support, deg12 m ≤ t := by
    intro t
    induction t with
    | zero =>
      intro m hm
      rw [pow_zero] at hm
      have h1 : (1 : MvPolynomial (Fin n) F) = monomial 0 1 := by simp
      rw [h1] at hm
      have heq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
      subst heq; simp [deg12]
    | succ t ih =>
      rw [pow_succ]
      exact hdeg_mul _ _ t 1 ih hdeg_ℓ
  have hdeg_prod : ∀ m ∈ (ℓ ^ d * h).support, deg12 m ≤ d + k :=
    hdeg_mul _ _ d k (hdeg_ℓpow d) hk_le_h
  -- Extract the homogeneous `(i₁, i₂)`-degree-`k` component of `h` as a univariate polynomial in
  -- `R[T]`
  -- where `R = MvPolynomial (Fin n) F`.
  let clean (m : Fin n →₀ ℕ) : Fin n →₀ ℕ := m.filter fun j => j ≠ i₁ ∧ j ≠ i₂
  have hclean_split : ∀ m : Fin n →₀ ℕ,
      m = clean m + Finsupp.single i₁ (m i₁) + Finsupp.single i₂ (m i₂) := by
    intro m; ext j
    by_cases h1 : j = i₁
    · subst h1; simp [clean, hne]
    · by_cases h2 : j = i₂
      · subst h2; simp [clean, hne.symm]
      · simp [clean, h1, h2]
  -- Define `topPoly D f : (MvPolynomial (Fin n) F)[X]` whose `r`-th coeff is the sum of
  -- `monomial (clean m) (f.coeff m)` over `m ∈ f.support` with `m i₁ = r ∧ m i₂ = D - r` (and `r ≤
  -- D`).
  let topCoeff (D : ℕ) (f : MvPolynomial (Fin n) F) (r : ℕ) : MvPolynomial (Fin n) F :=
    if r ≤ D then
      ∑ m ∈ f.support.filter (fun m => m i₁ = r ∧ m i₂ = D - r),
        monomial (clean m) (f.coeff m)
    else 0
  let topPoly (D : ℕ) (f : MvPolynomial (Fin n) F) : (MvPolynomial (Fin n) F)[X] :=
    ∑ r ∈ Finset.range (D + 1), Polynomial.monomial r (topCoeff D f r)
  have htopPoly_coeff : ∀ D f r, (topPoly D f).coeff r = topCoeff D f r := by
    intro D f r
    dsimp only [topPoly]
    rw [Polynomial.finsetSum_coeff]
    by_cases hr : r ≤ D
    · rw [Finset.sum_eq_single r]
      · simp
      · intro j _ hjr; simp [Polynomial.coeff_monomial, hjr]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [Finset.sum_eq_zero]
      · dsimp only [topCoeff]; rw [ite_eq_right hr]
      · intro j hj
        have hne' : j ≠ r := by have := Finset.mem_range.mp hj; omega
        simp [Polynomial.coeff_monomial, hne']
  -- Multiplicativity of `topPoly` for polynomials bounded in `deg12`:
  have htop_mul : ∀ (p q : MvPolynomial (Fin n) F) (D₁ D₂ : ℕ),
      (∀ m ∈ p.support, deg12 m ≤ D₁) → (∀ m ∈ q.support, deg12 m ≤ D₂) →
      topPoly (D₁ + D₂) (p * q) = topPoly D₁ p * topPoly D₂ q := by
    intro p q D₁ D₂ hp hq
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro r
    change (topPoly (D₁ + D₂) (p * q)).coeff r = (topPoly D₁ p * topPoly D₂ q).coeff r
    rw [htopPoly_coeff, Polynomial.coeff_mul]
    simp only [htopPoly_coeff]
    apply MvPolynomial.ext
    intro μ
    -- Compare coefficient of `μ` on both sides.
    by_cases hμ : μ i₁ = 0 ∧ μ i₂ = 0
    · by_cases hr : r ≤ D₁ + D₂
      · -- LHS: coefficient of `μ + single i₁ r + single i₂ (D₁ + D₂ - r)` in `p * q`.
        have htop_eval : ∀ (D : ℕ) (f : MvPolynomial (Fin n) F) (s : ℕ),
            s ≤ D → (topCoeff D f s).coeff μ =
              f.coeff (μ + Finsupp.single i₁ s + Finsupp.single i₂ (D - s)) := by
          intro D f s hs
          dsimp only [topCoeff]
          rw [ite_eq_left hs, MvPolynomial.coeff_sum]
          let m₀ := μ + Finsupp.single i₁ s + Finsupp.single i₂ (D - s)
          have hm₀_1 : m₀ i₁ = s := by simp [m₀, hμ.1, hne]
          have hm₀_2 : m₀ i₂ = D - s := by simp [m₀, hμ.2, hne.symm]
          have hm₀_clean : clean m₀ = μ := by
            ext j
            by_cases h1 : j = i₁
            · subst h1; simp [clean, hμ.1]
            · by_cases h2 : j = i₂
              · subst h2; simp [clean, hμ.2]
              · simp [clean, m₀, h1, h2]
          by_cases hm₀ : m₀ ∈ f.support
          · rw [Finset.sum_eq_single m₀]
            · rw [MvPolynomial.coeff_monomial, ite_eq_left hm₀_clean]
            · intro m hm hne'
              rw [MvPolynomial.coeff_monomial, ite_eq_right]
              intro hcm
              apply hne'
              have hmf := (Finset.mem_filter.mp hm).2
              rw [hclean_split m, hcm, hmf.1, hmf.2]
            · intro hnot
              exact absurd (Finset.mem_filter.mpr ⟨hm₀, hm₀_1, hm₀_2⟩) hnot
          · rw [Finset.sum_eq_zero]
            · exact (MvPolynomial.notMem_support_iff.mp hm₀).symm
            · intro m hm
              rw [MvPolynomial.coeff_monomial, ite_eq_right]
              intro hcm
              have hmf := Finset.mem_filter.mp hm
              have hmeq : m = m₀ := by rw [hclean_split m, hcm, hmf.2.1, hmf.2.2]
              exact hm₀ (hmeq ▸ hmf.1)
        rw [htop_eval (D₁ + D₂) (p * q) r hr, MvPolynomial.coeff_mul]
        -- On RHS, `∑ (r₁, r₂) ∈ antidiagonal r, (topCoeff D₁ p r₁ * topCoeff D₂ q r₂).coeff μ`.
        rw [MvPolynomial.coeff_sum]
        have hrhs :
            (∑ x ∈ Finset.antidiagonal r, (topCoeff D₁ p x.1 * topCoeff D₂ q x.2).coeff μ) =
            ∑ x ∈ Finset.antidiagonal r,
              if x.1 ≤ D₁ ∧ x.2 ≤ D₂ then
                ∑ y ∈ Finset.antidiagonal μ,
                  p.coeff (y.1 + Finsupp.single i₁ x.1 + Finsupp.single i₂ (D₁ - x.1)) *
                  q.coeff (y.2 + Finsupp.single i₁ x.2 + Finsupp.single i₂ (D₂ - x.2))
              else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : x.1 ≤ D₁ ∧ x.2 ≤ D₂
          · rw [ite_eq_left hx, MvPolynomial.coeff_mul]
            refine Finset.sum_congr rfl fun y hy => ?_
            have hy_sum := Finset.mem_antidiagonal.mp hy
            have hy1 : y.1 i₁ = 0 ∧ y.1 i₂ = 0 := by
              have h1 := congrFun (congrArg DFunLike.coe hy_sum) i₁
              have h2 := congrFun (congrArg DFunLike.coe hy_sum) i₂
              simp only [Finsupp.add_apply] at h1 h2
              omega
            have hy2 : y.2 i₁ = 0 ∧ y.2 i₂ = 0 := by
              have h1 := congrFun (congrArg DFunLike.coe hy_sum) i₁
              have h2 := congrFun (congrArg DFunLike.coe hy_sum) i₂
              simp only [Finsupp.add_apply] at h1 h2
              omega
            have htop_y : ∀ (D : ℕ) (f : MvPolynomial (Fin n) F) (s : ℕ) (ν : Fin n →₀ ℕ),
                s ≤ D → ν i₁ = 0 ∧ ν i₂ = 0 →
                (topCoeff D f s).coeff ν =
                  f.coeff (ν + Finsupp.single i₁ s + Finsupp.single i₂ (D - s)) := by
              intro D f s ν hs hν
              dsimp only [topCoeff]
              rw [ite_eq_left hs, MvPolynomial.coeff_sum]
              let m₀ := ν + Finsupp.single i₁ s + Finsupp.single i₂ (D - s)
              have hm₀_1 : m₀ i₁ = s := by simp [m₀, hν.1, hne]
              have hm₀_2 : m₀ i₂ = D - s := by simp [m₀, hν.2, hne.symm]
              have hm₀_clean : clean m₀ = ν := by
                ext j
                by_cases h1 : j = i₁
                · subst h1; simp [clean, hν.1]
                · by_cases h2 : j = i₂
                  · subst h2; simp [clean, hν.2]
                  · simp [clean, m₀, h1, h2]
              by_cases hm₀ : m₀ ∈ f.support
              · rw [Finset.sum_eq_single m₀]
                · rw [MvPolynomial.coeff_monomial, ite_eq_left hm₀_clean]
                · intro m hm hne'
                  rw [MvPolynomial.coeff_monomial, ite_eq_right]
                  intro hcm
                  apply hne'
                  have hmf := (Finset.mem_filter.mp hm).2
                  rw [hclean_split m, hcm, hmf.1, hmf.2]
                · intro hnot
                  exact absurd (Finset.mem_filter.mpr ⟨hm₀, hm₀_1, hm₀_2⟩) hnot
              · rw [Finset.sum_eq_zero]
                · exact (MvPolynomial.notMem_support_iff.mp hm₀).symm
                · intro m hm
                  rw [MvPolynomial.coeff_monomial, ite_eq_right]
                  intro hcm
                  have hmf := Finset.mem_filter.mp hm
                  have hmeq : m = m₀ := by rw [hclean_split m, hcm, hmf.2.1, hmf.2.2]
                  exact hm₀ (hmeq ▸ hmf.1)
            rw [htop_y D₁ p x.1 y.1 hx.1 hy1, htop_y D₂ q x.2 y.2 hx.2 hy2]
          · rw [ite_eq_right hx]
            have : topCoeff D₁ p x.1 * topCoeff D₂ q x.2 = 0 := by
              by_cases h1 : x.1 ≤ D₁
              · have h2 : ¬ x.2 ≤ D₂ := fun h2 => hx ⟨h1, h2⟩
                dsimp only [topCoeff]; rw [ite_eq_right h2, mul_zero]
              · dsimp only [topCoeff]; rw [ite_eq_right h1, zero_mul]
            simp [this]
        rw [hrhs]
        -- Bijection between nonzero summands on LHS and nonzero summands on RHS.
        let mT := μ + Finsupp.single i₁ r + Finsupp.single i₂ (D₁ + D₂ - r)
        let S_L := (Finset.antidiagonal mT).filter fun uv =>
          uv.1 ∈ p.support ∧ uv.2 ∈ q.support
        let S_R := ((Finset.antidiagonal r).filter fun x => x.1 ≤ D₁ ∧ x.2 ≤ D₂) ×ˢ
          Finset.antidiagonal μ
        have hL_eq : (∑ uv ∈ Finset.antidiagonal mT, p.coeff uv.1 * q.coeff uv.2) =
            ∑ uv ∈ S_L, p.coeff uv.1 * q.coeff uv.2 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun uv _ => ?_
          by_cases h : uv.1 ∈ p.support ∧ uv.2 ∈ q.support
          · rw [ite_eq_left h]
          · rw [ite_eq_right h]
            by_cases h1 : uv.1 ∈ p.support
            · have h2 : uv.2 ∉ q.support := fun h2 => h ⟨h1, h2⟩
              rw [MvPolynomial.notMem_support_iff.mp h2, mul_zero]
            · rw [MvPolynomial.notMem_support_iff.mp h1, zero_mul]
        have hR_eq :
            (∑ x ∈ Finset.antidiagonal r,
              if x.1 ≤ D₁ ∧ x.2 ≤ D₂ then
                ∑ y ∈ Finset.antidiagonal μ,
                  p.coeff (y.1 + Finsupp.single i₁ x.1 + Finsupp.single i₂ (D₁ - x.1)) *
                  q.coeff (y.2 + Finsupp.single i₁ x.2 + Finsupp.single i₂ (D₂ - x.2))
              else 0) =
            ∑ xy ∈ S_R.filter (fun xy =>
              (xy.2.1 + Finsupp.single i₁ xy.1.1 + Finsupp.single i₂ (D₁ - xy.1.1)) ∈ p.support ∧
              (xy.2.2 + Finsupp.single i₁ xy.1.2 + Finsupp.single i₂ (D₂ - xy.1.2)) ∈ q.support),
              p.coeff (xy.2.1 + Finsupp.single i₁ xy.1.1 + Finsupp.single i₂ (D₁ - xy.1.1)) *
              q.coeff (xy.2.2 + Finsupp.single i₁ xy.1.2 + Finsupp.single i₂ (D₂ - xy.1.2)) := by
          rw [← Finset.sum_filter, ← Finset.sum_product']
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun xy _ => ?_
          by_cases h :
              (xy.2.1 + Finsupp.single i₁ xy.1.1 + Finsupp.single i₂ (D₁ - xy.1.1)) ∈ p.support ∧
              (xy.2.2 + Finsupp.single i₁ xy.1.2 + Finsupp.single i₂ (D₂ - xy.1.2)) ∈ q.support
          · rw [ite_eq_left h]
          · rw [ite_eq_right h]
            by_cases h1 :
                (xy.2.1 + Finsupp.single i₁ xy.1.1 + Finsupp.single i₂ (D₁ - xy.1.1)) ∈ p.support
            · have h2 : ¬ _ := fun h2 => h ⟨h1, h2⟩
              rw [MvPolynomial.notMem_support_iff.mp h2, mul_zero]
            · rw [MvPolynomial.notMem_support_iff.mp h1, zero_mul]
        rw [hL_eq, hR_eq]
        refine Finset.sum_bij (fun uv _ => ((uv.1 i₁, uv.2 i₁), (clean uv.1, clean uv.2)))
          ?_ ?_ ?_ ?_
        · intro uv huv
          have hmem := Finset.mem_filter.mp huv
          have hsum := Finset.mem_antidiagonal.mp hmem.1
          have hd1 := hp uv.1 hmem.2.1
          have hd2 := hq uv.2 hmem.2.2
          have hi1 : uv.1 i₁ + uv.2 i₁ = r := by
            have := congrFun (congrArg DFunLike.coe hsum) i₁
            simpa [mT, hμ.1, hne] using this
          have hi2 : uv.1 i₂ + uv.2 i₂ = D₁ + D₂ - r := by
            have := congrFun (congrArg DFunLike.coe hsum) i₂
            simpa [mT, hμ.2, hne.symm] using this
          have heq1 : uv.1 i₂ = D₁ - uv.1 i₁ := by dsimp only [deg12] at hd1 hd2; omega
          have heq2 : uv.2 i₂ = D₂ - uv.2 i₁ := by dsimp only [deg12] at hd1 hd2; omega
          have hcl : clean uv.1 + clean uv.2 = μ := by
            ext j
            by_cases h1 : j = i₁
            · subst h1; simp [clean, hμ.1]
            · by_cases h2 : j = i₂
              · subst h2; simp [clean, hμ.2]
              · have := congrFun (congrArg DFunLike.coe hsum) j
                simpa [clean, mT, h1, h2] using this
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_antidiagonal.mpr hi1, by dsimp only [deg12] at hd1 ⊢; omega,
              by dsimp only [deg12] at hd2 ⊢; omega⟩,
            Finset.mem_antidiagonal.mpr hcl⟩, ?_, ?_⟩
          · rw [← heq1, ← hclean_split uv.1]; exact hmem.2.1
          · rw [← heq2, ← hclean_split uv.2]; exact hmem.2.2
        · intro uv₁ huv₁ uv₂ huv₂ heq
          have h1 := Finset.mem_filter.mp huv₁
          have h2 := Finset.mem_filter.mp huv₂
          have hsum1 := Finset.mem_antidiagonal.mp h1.1
          have hsum2 := Finset.mem_antidiagonal.mp h2.1
          have hd11 := hp uv₁.1 h1.2.1; have hd12 := hq uv₁.2 h1.2.2
          have hd21 := hp uv₂.1 h2.2.1; have hd22 := hq uv₂.2 h2.2.2
          have hi1_1 : uv₁.1 i₁ + uv₁.2 i₁ = r := by
            have := congrFun (congrArg DFunLike.coe hsum1) i₁; simpa [mT, hμ.1, hne] using this
          have hi2_1 : uv₁.1 i₂ + uv₁.2 i₂ = D₁ + D₂ - r := by
            have := congrFun (congrArg DFunLike.coe hsum1) i₂; simpa [mT, hμ.2, hne.symm] using this
          have hi1_2 : uv₂.1 i₁ + uv₂.2 i₁ = r := by
            have := congrFun (congrArg DFunLike.coe hsum2) i₁; simpa [mT, hμ.1, hne] using this
          have hi2_2 : uv₂.1 i₂ + uv₂.2 i₂ = D₁ + D₂ - r := by
            have := congrFun (congrArg DFunLike.coe hsum2) i₂; simpa [mT, hμ.2, hne.symm] using this
          have hp1 : uv₁.1 i₁ = uv₂.1 i₁ := congrArg (fun z => z.1.1) heq
          have hp2 : uv₁.2 i₁ = uv₂.2 i₁ := congrArg (fun z => z.1.2) heq
          have hc1 : clean uv₁.1 = clean uv₂.1 := congrArg (fun z => z.2.1) heq
          have hc2 : clean uv₁.2 = clean uv₂.2 := congrArg (fun z => z.2.2) heq
          have hq1 : uv₁.1 i₂ = uv₂.1 i₂ := by dsimp only [deg12] at hd11 hd12 hd21 hd22; omega
          have hq2 : uv₁.2 i₂ = uv₂.2 i₂ := by dsimp only [deg12] at hd11 hd12 hd21 hd22; omega
          exact Prod.ext
            (by rw [hclean_split uv₁.1, hclean_split uv₂.1, hc1, hp1, hq1])
            (by rw [hclean_split uv₁.2, hclean_split uv₂.2, hc2, hp2, hq2])
        · intro xy hxy
          have hmf := Finset.mem_filter.mp hxy
          have hmp := Finset.mem_product.mp hmf.1
          have hxr := Finset.mem_filter.mp hmp.1
          have hxsum := Finset.mem_antidiagonal.mp hxr.1
          have hysum := Finset.mem_antidiagonal.mp hmp.2
          let u := xy.2.1 + Finsupp.single i₁ xy.1.1 + Finsupp.single i₂ (D₁ - xy.1.1)
          let v := xy.2.2 + Finsupp.single i₁ xy.1.2 + Finsupp.single i₂ (D₂ - xy.1.2)
          have hy1 : xy.2.1 i₁ = 0 ∧ xy.2.1 i₂ = 0 := by
            have h1 := congrFun (congrArg DFunLike.coe hysum) i₁
            have h2 := congrFun (congrArg DFunLike.coe hysum) i₂
            simp only [Finsupp.add_apply] at h1 h2; omega
          have hy2 : xy.2.2 i₁ = 0 ∧ xy.2.2 i₂ = 0 := by
            have h1 := congrFun (congrArg DFunLike.coe hysum) i₁
            have h2 := congrFun (congrArg DFunLike.coe hysum) i₂
            simp only [Finsupp.add_apply] at h1 h2; omega
          refine ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr ?_, hmf.2.1, hmf.2.2⟩,
            ?_⟩
          · ext j
            by_cases h1 : j = i₁
            · subst h1; simp [u, v, mT, hy1.1, hy2.1, hμ.1, hne, hxsum]
            · by_cases h2 : j = i₂
              · subst h2; simp only [u, v, mT, Finsupp.add_apply, Finsupp.single_apply,
                  hy1.2, hy2.2, hμ.2, hne, ↓reduceIte, zero_add]
                have := hxr.2.1; have := hxr.2.2; omega
              · have := congrFun (congrArg DFunLike.coe hysum) j
                simpa [u, v, mT, h1, h2] using this
          · refine Prod.ext (Prod.ext (by simp [u, hy1.1, hne]) (by simp [v, hy2.1, hne]))
              (Prod.ext ?_ ?_)
            · ext j
              by_cases h1 : j = i₁
              · subst h1; simp [clean, hy1.1]
              · by_cases h2 : j = i₂
                · subst h2; simp [clean, hy1.2]
                · simp [clean, u, h1, h2]
            · ext j
              by_cases h1 : j = i₁
              · subst h1; simp [clean, hy2.1]
              · by_cases h2 : j = i₂
                · subst h2; simp [clean, hy2.2]
                · simp [clean, v, h1, h2]
        · intro uv huv
          have hmem := Finset.mem_filter.mp huv
          have hsum := Finset.mem_antidiagonal.mp hmem.1
          have hd1 := hp uv.1 hmem.2.1; have hd2 := hq uv.2 hmem.2.2
          have hi1 : uv.1 i₁ + uv.2 i₁ = r := by
            have := congrFun (congrArg DFunLike.coe hsum) i₁; simpa [mT, hμ.1, hne] using this
          have hi2 : uv.1 i₂ + uv.2 i₂ = D₁ + D₂ - r := by
            have := congrFun (congrArg DFunLike.coe hsum) i₂; simpa [mT, hμ.2, hne.symm] using this
          have heq1 : D₁ - uv.1 i₁ = uv.1 i₂ := by dsimp only [deg12] at hd1 hd2; omega
          have heq2 : D₂ - uv.2 i₁ = uv.2 i₂ := by dsimp only [deg12] at hd1 hd2; omega
          rw [heq1, heq2, ← hclean_split uv.1, ← hclean_split uv.2]
      · -- `r > D₁ + D₂`: both sides vanish!
        dsimp only [topCoeff]
        rw [ite_eq_right hr, MvPolynomial.coeff_sum]
        simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        symm
        refine Finset.sum_eq_zero fun x hx => ?_
        have hxs := Finset.mem_antidiagonal.mp hx
        have hnot : ¬ x.1 ≤ D₁ ∨ ¬ x.2 ≤ D₂ := by omega
        rcases hnot with h1 | h2
        · simp [ite_eq_right h1]
        · simp [ite_eq_right h2]
    · -- `μ i₁ ≠ 0 ∨ μ i₂ ≠ 0`: both sides have coeff `0` at `μ`!
      have hzero_tc : ∀ (D : ℕ) (f : MvPolynomial (Fin n) F) (s : ℕ) (ν : Fin n →₀ ℕ),
          ¬ (ν i₁ = 0 ∧ ν i₂ = 0) → (topCoeff D f s).coeff ν = 0 := by
        intro D f s ν hν
        dsimp only [topCoeff]
        split_ifs
        · rw [MvPolynomial.coeff_sum]
          refine Finset.sum_eq_zero fun m _ => ?_
          rw [MvPolynomial.coeff_monomial, ite_eq_right]
          intro hcm; apply hν
          rw [← hcm]; simp [clean]
        · simp
      rw [hzero_tc _ _ _ _ hμ, MvPolynomial.coeff_sum]
      symm
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun y hy => ?_
      have hys := Finset.mem_antidiagonal.mp hy
      by_cases h1 : y.1 i₁ = 0 ∧ y.1 i₂ = 0
      · have h2 : ¬ (y.2 i₁ = 0 ∧ y.2 i₂ = 0) := by
          intro h2; apply hμ
          have e1 := congrFun (congrArg DFunLike.coe hys) i₁
          have e2 := congrFun (congrArg DFunLike.coe hys) i₂
          simp only [Finsupp.add_apply] at e1 e2; omega
        rw [hzero_tc _ _ _ _ h2, mul_zero]
      · rw [hzero_tc _ _ _ _ h1, zero_mul]
  -- Compute `topPoly 1 ℓ = Polynomial.C (C a₁) * Polynomial.X + Polynomial.C (C a₂)`.
  have htop_ℓ : topPoly 1 ℓ = Polynomial.C (C a₁) * Polynomial.X + Polynomial.C (C a₂) := by
    ext r
    rw [htopPoly_coeff]
    have hcoeff_ℓ : ∀ (s : ℕ), s ≤ 1 →
        topCoeff 1 ℓ s = if s = 1 then C a₁ else C a₂ := by
      intro s hs
      dsimp only [topCoeff]
      rw [ite_eq_left hs]
      ext μ
      rw [MvPolynomial.coeff_sum]
      by_cases hμ0 : μ = 0
      · subst hμ0
        have hℓ_s1 : ℓ.coeff (Finsupp.single i₁ 1) = a₁ := by
          dsimp only [ℓ]
          simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
            MvPolynomial.C_mul_X_eq_monomial,
            MvPolynomial.coeff_monomial, ↓reduceIte]
          have hne_s : Finsupp.single i₂ 1 ≠ Finsupp.single i₁ 1 := fun h => by
            have := congrFun (congrArg DFunLike.coe h) i₁; simp [hne] at this
          rw [ite_eq_right hne_s, add_zero]
          have h0 : ℓ'.coeff (Finsupp.single i₁ 1) = 0 := by
            by_contra hnz
            have := (hℓ' _ (mem_support_iff.mpr hnz)).1
            simp at this
          rw [h0, add_zero]
        have hℓ_s2 : ℓ.coeff (Finsupp.single i₂ 1) = a₂ := by
          dsimp only [ℓ]
          simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
            MvPolynomial.C_mul_X_eq_monomial,
            MvPolynomial.coeff_monomial, ↓reduceIte]
          have hne_s : Finsupp.single i₁ 1 ≠ Finsupp.single i₂ 1 := fun h => by
            have := congrFun (congrArg DFunLike.coe h) i₁; simp [hne] at this
          rw [ite_eq_right hne_s, zero_add]
          have h0 : ℓ'.coeff (Finsupp.single i₂ 1) = 0 := by
            by_contra hnz
            have := (hℓ' _ (mem_support_iff.mpr hnz)).2
            simp at this
          rw [h0, add_zero]
        have h1_or_0 : s = 1 ∨ s = 0 := by omega
        rcases h1_or_0 with rfl | rfl
        · rw [Finset.sum_eq_single (Finsupp.single i₁ 1)]
          · have hcl0 : clean (Finsupp.single i₁ 1) = 0 := by
              ext j; by_cases h : j = i₁ <;> simp [clean, h]
            rw [MvPolynomial.coeff_monomial, ite_eq_left hcl0, hℓ_s1, ite_eq_left rfl,
              MvPolynomial.coeff_C, ite_eq_left rfl]
          · intro m hm hne'
            rw [MvPolynomial.coeff_monomial, ite_eq_right]
            intro hcl; apply hne'
            have hmf := (Finset.mem_filter.mp hm).2
            rw [hclean_split m, hcl, hmf.1, hmf.2]; simp
          · intro hnot
            exact absurd (Finset.mem_filter.mpr ⟨mem_support_iff.mpr (by rw [hℓ_s1]; exact ha₁),
              by simp, by simp [hne.symm]⟩) hnot
        · rw [Finset.sum_eq_single (Finsupp.single i₂ 1)]
          · have hcl0 : clean (Finsupp.single i₂ 1) = 0 := by
              ext j; by_cases h : j = i₂ <;> simp [clean, h]
            rw [MvPolynomial.coeff_monomial, ite_eq_left hcl0, hℓ_s2,
              ite_eq_right (by omega : (0 : ℕ) ≠ 1), MvPolynomial.coeff_C, ite_eq_left rfl]
          · intro m hm hne'
            rw [MvPolynomial.coeff_monomial, ite_eq_right]
            intro hcl; apply hne'
            have hmf := (Finset.mem_filter.mp hm).2
            rw [hclean_split m, hcl, hmf.1, hmf.2]; simp
          · intro hnot
            exact absurd (Finset.mem_filter.mpr ⟨mem_support_iff.mpr (by rw [hℓ_s2]; exact ha₂),
              by simp [hne], by simp⟩) hnot
      · have hrhs0 : (if s = 1 then C a₁ else C a₂ : MvPolynomial (Fin n) F).coeff μ = 0 := by
          split_ifs <;> rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hμ0)]
        rw [hrhs0]
        refine Finset.sum_eq_zero fun m hm => ?_
        rw [MvPolynomial.coeff_monomial, ite_eq_right]
        intro hcm
        have hmf := Finset.mem_filter.mp hm
        have hnz := mem_support_iff.mp hmf.1
        have h10 : m i₁ = 1 ∨ m i₂ = 1 := by omega
        -- `m` cannot be in `ℓ'` (since `m i₁ + m i₂ = 1`), and cannot be `single i₁ 1` or `single
        -- i₂ 1`
        -- (since `clean m = μ ≠ 0`).
        have hnot1 : m ≠ Finsupp.single i₁ 1 := fun h => hμ0 (by
          rw [← hcm, h]; ext j; by_cases hj : j = i₁ <;> simp [clean, hj])
        have hnot2 : m ≠ Finsupp.single i₂ 1 := fun h => hμ0 (by
          rw [← hcm, h]; ext j; by_cases hj : j = i₂ <;> simp [clean, hj])
        have hℓ'_0 : ℓ'.coeff m = 0 := by
          by_contra hnz'
          have := hℓ' m (mem_support_iff.mpr hnz')
          omega
        dsimp only [ℓ] at hnz
        simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.C_mul_X_eq_monomial,
          MvPolynomial.coeff_monomial, ite_eq_right hnot1.symm, ite_eq_right hnot2.symm,
          hℓ'_0] at hnz
        simp at hnz
    match r with
    | 0 => simp [hcoeff_ℓ 0 (by omega)]
    | 1 => simp [hcoeff_ℓ 1 le_rfl]
    | r + 2 =>
      dsimp only [topCoeff]
      rw [ite_eq_right (by omega)]
      simp
  have htop_pow : ∀ d' : ℕ, topPoly d' (ℓ ^ d') = (topPoly 1 ℓ) ^ d' := by
    intro d'
    induction d' with
    | zero =>
      apply AddMonoidAlgebra.ext
      apply Finsupp.ext
      intro r
      change (topPoly 0 (ℓ ^ 0)).coeff r = ((topPoly 1 ℓ) ^ 0).coeff r
      rw [htopPoly_coeff, pow_zero, pow_zero]
      match r with
      | 0 =>
        dsimp only [topCoeff]
        rw [ite_eq_left le_rfl]
        have h1 : (1 : MvPolynomial (Fin n) F) = monomial 0 1 := by simp
        have hsupp1 : (1 : MvPolynomial (Fin n) F).support = {0} := by
          rw [h1]; simp
        rw [hsupp1, Finset.filter_singleton]
        simp [clean, MvPolynomial.coeff_one, Finsupp.filter_zero]
      | r + 1 =>
        dsimp only [topCoeff]
        rw [ite_eq_right (by omega)]
        simp [Polynomial.coeff_one]
    | succ t ih =>
      rw [pow_succ, pow_succ, htop_mul _ _ t 1 (hdeg_ℓpow t) hdeg_ℓ, ih]
  have htop_prod : topPoly (d + k) (ℓ ^ d * h) =
      (Polynomial.C (C a₁) * Polynomial.X + Polynomial.C (C a₂)) ^ d * topPoly k h := by
    rw [htop_mul _ _ d k (hdeg_ℓpow d) hk_le_h, htop_pow d, htop_ℓ]
  have htop_h_ne : topPoly k h ≠ 0 := by
    obtain ⟨m₀, hm₀, hm₀_deg⟩ := hk_att
    intro h0
    have hrc := congrArg
      (fun p : (MvPolynomial (Fin n) F)[X] => (p.coeff (m₀ i₁)).coeff (clean m₀)) h0
    rw [Polynomial.coeff_zero, htopPoly_coeff] at hrc
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hrc
    dsimp only [topCoeff] at hrc
    have hm1_le : m₀ i₁ ≤ k := by dsimp only [deg12] at hm₀_deg; omega
    have hm2_eq : m₀ i₂ = k - m₀ i₁ := by dsimp only [deg12] at hm₀_deg; omega
    rw [ite_eq_left hm1_le, MvPolynomial.coeff_sum] at hrc
    rw [Finset.sum_eq_single m₀] at hrc
    · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl] at hrc
      exact mem_support_iff.mp hm₀ hrc
    · intro m hm hne'
      rw [MvPolynomial.coeff_monomial, ite_eq_right]
      intro hcl; apply hne'
      have hmf := (Finset.mem_filter.mp hm).2
      rw [hclean_split m, hclean_split m₀, hcl, hmf.1, hmf.2, ← hm2_eq]
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨hm₀, rfl, hm2_eq⟩) hnot
  have hca1 : (C a₁ : MvPolynomial (Fin n) F) ≠ 0 := by simpa using ha₁
  have hca2 : (C a₂ : MvPolynomial (Fin n) F) ≠ 0 := by simpa using ha₂
  have : CharZero (MvPolynomial (Fin n) F) :=
    ⟨fun x y h => Nat.cast_injective (R := F)
      (MvPolynomial.C_injective (Fin n) F (by simpa [MvPolynomial.C_eq_natCast] using h))⟩
  have hsupp_ge := support_pow_linear_mul_ge_univariate hca1 hca2 d (topPoly k h) htop_h_ne
  rw [← htop_prod] at hsupp_ge
  refine ⟨k, (topPoly (d + k) (ℓ ^ d * h)).support, hsupp_ge, hdeg_prod, fun r hr => ?_⟩
  rw [Polynomial.mem_support_iff, htopPoly_coeff] at hr
  have hr_le : r ≤ d + k := by
    by_contra hgt
    dsimp only [topCoeff] at hr
    rw [ite_eq_right hgt] at hr
    exact hr rfl
  refine ⟨hr_le, ?_⟩
  dsimp only [topCoeff] at hr
  rw [ite_eq_left hr_le] at hr
  obtain ⟨m, hm, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hr
  have hmf := Finset.mem_filter.mp hm
  exact ⟨m, hmf.1, hmf.2.1, hmf.2.2⟩

/-- **Lemma 4.1 (`\label{lem:support}`, `hardness.tex:24-26`, Baraskar et al.)**: over a field of
characteristic `0`, if `ℓ ∈ F[x_1, …, x_n]` is a linear polynomial (`totalDegree ≤ 1`) with
`ℓ.support.card ≥ 2`, `h ≠ 0`, and `d : ℕ`, then `(ℓ ^ d * h).support.card ≥ d + 1`. -/
theorem support_pow_linear_mul_ge {F : Type*} [Field F] [CharZero F] {n : ℕ}
    {ℓ h : MvPolynomial (Fin n) F} (hlin : ℓ.totalDegree ≤ 1) (hsupp : 2 ≤ ℓ.support.card)
    (hh : h ≠ 0) (d : ℕ) :
    d + 1 ≤ (ℓ ^ d * h).support.card := by
  classical
  -- Every `m ∈ ℓ.support` is either `0` or `Finsupp.single i 1` for some `i : Fin n`.
  have hm_form : ∀ m ∈ ℓ.support, m = 0 ∨ ∃ i : Fin n, m = Finsupp.single i 1 := by
    intro m hm
    have hdeg : m.sum (fun _ e => e) ≤ 1 := (MvPolynomial.le_totalDegree hm).trans hlin
    by_cases h0 : m = 0
    · exact Or.inl h0
    · right
      obtain ⟨i, hi⟩ : ∃ i : Fin n, m i ≠ 0 := by
        by_contra hall; push Not at hall; exact h0 (Finsupp.ext hall)
      have hsum : m.sum (fun _ e => e) = ∑ j : Fin n, m j :=
        Finsupp.sum_fintype _ _ (fun _ => rfl)
      have hmi : m i = 1 := by
        have hle : m i ≤ ∑ j : Fin n, m j := Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
        omega
      have hother : ∀ j : Fin n, j ≠ i → m j = 0 := by
        intro j hji
        have h2 : m i + m j ≤ ∑ t : Fin n, m t := by
          have := Finset.sum_le_sum_of_subset (f := fun t => m t)
            (s := ({i, j} : Finset (Fin n))) (t := Finset.univ) (Finset.subset_univ _)
          rw [Finset.sum_pair hji.symm] at this
          exact this
        omega
      refine ⟨i, Finsupp.ext fun j => ?_⟩
      by_cases hj : j = i
      · subst hj; simp [hmi]
      · simp [hj, hother j hj]
  -- Pick two distinct monomials `m₁ ≠ m₂` in `ℓ.support`.
  obtain ⟨m₁, hm₁, m₂, hm₂, hmne⟩ := Finset.one_lt_card.mp (by omega : 1 < ℓ.support.card)
  -- Either two distinct variables appear in `ℓ`, or `ℓ = C a * X i + C b` (`a, b ≠ 0`).
  by_cases htwo : ∃ i₁ i₂ : Fin n, i₁ ≠ i₂ ∧
      Finsupp.single i₁ 1 ∈ ℓ.support ∧ Finsupp.single i₂ 1 ∈ ℓ.support
  · obtain ⟨i₁, i₂, hne, hi₁, hi₂⟩ := htwo
    let a₁ := ℓ.coeff (Finsupp.single i₁ 1)
    let a₂ := ℓ.coeff (Finsupp.single i₂ 1)
    have ha₁ : a₁ ≠ 0 := mem_support_iff.mp hi₁
    have ha₂ : a₂ ≠ 0 := mem_support_iff.mp hi₂
    let ℓ' := ℓ - (C a₁ * X i₁ + C a₂ * X i₂)
    have hℓ_eq : ℓ = C a₁ * X i₁ + C a₂ * X i₂ + ℓ' := by dsimp only [ℓ']; ring
    have hℓ' : ∀ m ∈ ℓ'.support, m i₁ = 0 ∧ m i₂ = 0 := by
      intro m hm
      have hnz := mem_support_iff.mp hm
      have hneq1 : m ≠ Finsupp.single i₁ 1 := by
        rintro rfl
        dsimp only [ℓ', a₁] at hnz
        simp only [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.sub_apply,
          Finsupp.add_apply, MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.coeff_monomial,
          ↓reduceIte] at hnz
        have hne12 : Finsupp.single i₂ 1 ≠ Finsupp.single i₁ 1 := fun h => by
          have := congrFun (congrArg DFunLike.coe h) i₁; simp [hne] at this
        rw [ite_eq_right hne12] at hnz
        simp at hnz
      have hneq2 : m ≠ Finsupp.single i₂ 1 := by
        rintro rfl
        dsimp only [ℓ', a₂] at hnz
        simp only [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.sub_apply,
          Finsupp.add_apply, MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.coeff_monomial,
          ↓reduceIte] at hnz
        have hne12 : Finsupp.single i₁ 1 ≠ Finsupp.single i₂ 1 := fun h => by
          have := congrFun (congrArg DFunLike.coe h) i₁; simp [hne] at this
        rw [ite_eq_right hne12] at hnz
        simp at hnz
      have hmℓ : m ∈ ℓ.support := by
        rw [mem_support_iff]
        intro h0
        dsimp only [ℓ'] at hnz
        simp only [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.sub_apply,
          Finsupp.add_apply, h0, MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.coeff_monomial,
          ite_eq_right hneq1.symm, ite_eq_right hneq2.symm] at hnz
        simp at hnz
      rcases hm_form m hmℓ with rfl | ⟨j, rfl⟩
      · simp
      · have hj1 : j ≠ i₁ := fun h => hneq1 (by rw [h])
        have hj2 : j ≠ i₂ := fun h => hneq2 (by rw [h])
        simp [hj1.symm, hj2.symm]
    obtain ⟨k, P, hPcard, _, hP⟩ :=
      exists_top_deg_pairs_pow_affine_mul hne ha₁ ha₂ hℓ' hh d
    rw [← hℓ_eq] at hP
    refine hPcard.trans ?_
    choose witness hwit using fun (r : P) => (hP r.1 r.2).2
    have hinj : Function.Injective (fun r : P => witness r) := by
      intro r₁ r₂ heq
      dsimp only at heq
      have h1 := (hwit r₁).2.1
      have h2 := (hwit r₂).2.1
      rw [heq] at h1
      exact Subtype.ext (h1.symm.trans h2)
    have hsub : Finset.univ.image (fun r : P => witness r) ⊆ (ℓ ^ d * h).support := by
      intro m hm
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hm
      exact (hwit r).1
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe] at hcard
    exact hcard
  · -- At most one variable appears in `ℓ`: since `ℓ.support.card ≥ 2`, `ℓ = C a * X i + C b`.
    push Not at htwo
    have hex_i : ∃ i : Fin n, Finsupp.single i 1 ∈ ℓ.support ∧ (0 : Fin n →₀ ℕ) ∈ ℓ.support := by
      rcases hm_form m₁ hm₁ with rfl | ⟨i₁, rfl⟩
      · rcases hm_form m₂ hm₂ with rfl | ⟨i₂, rfl⟩
        · exact absurd rfl hmne
        · exact ⟨i₂, hm₂, hm₁⟩
      · rcases hm_form m₂ hm₂ with rfl | ⟨i₂, rfl⟩
        · exact ⟨i₁, hm₁, hm₂⟩
        · have heq : i₁ = i₂ := by
            by_contra hne; exact htwo i₁ i₂ hne hm₁ hm₂
          subst heq; exact absurd rfl hmne
    obtain ⟨i, hi, h0⟩ := hex_i
    let a := ℓ.coeff (Finsupp.single i 1)
    let b := ℓ.coeff 0
    have ha : a ≠ 0 := mem_support_iff.mp hi
    have hb : b ≠ 0 := mem_support_iff.mp h0
    have hℓ_eq : ℓ = C a * X i + C b := by
      ext m
      by_cases hm0 : m = 0
      · subst hm0
        simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.C_mul_X_eq_monomial,
          MvPolynomial.coeff_monomial, ite_eq_right (Finsupp.single_ne_zero.mpr one_ne_zero),
          zero_add, MvPolynomial.coeff_C, ↓reduceIte]
        rfl
      · by_cases hmi : m = Finsupp.single i 1
        · subst hmi
          simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
            MvPolynomial.C_mul_X_eq_monomial,
            MvPolynomial.coeff_monomial, ↓reduceIte, MvPolynomial.coeff_C,
            ite_eq_right (Finsupp.single_ne_zero.mpr one_ne_zero).symm, add_zero]
          rfl
        · simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          MvPolynomial.C_mul_X_eq_monomial,
            MvPolynomial.coeff_monomial, ite_eq_right (Ne.symm hmi), MvPolynomial.coeff_C,
            ite_eq_right (Ne.symm hm0), add_zero]
          by_contra hnz
          rcases hm_form m (mem_support_iff.mpr hnz) with rfl | ⟨j, rfl⟩
          · exact hm0 rfl
          · have hji : j ≠ i := fun h => hmi (by rw [h])
            exact htwo i j hji.symm hi (mem_support_iff.mpr hnz)
    -- View `MvPolynomial (Fin n) F` as univariate in `X i` over `R = MvPolynomial (Fin n) F`
    -- via `toUni f = ∑ r ∈ range (f.degreeOf i + 1), Polynomial.monomial r (coeff_i f r)`.
    let cleanI (m : Fin n →₀ ℕ) : Fin n →₀ ℕ := m.filter (· ≠ i)
    have hsplitI : ∀ m : Fin n →₀ ℕ, m = cleanI m + Finsupp.single i (m i) := by
      intro m; ext j; by_cases h : j = i <;> simp [cleanI, h]
    let toUni (f : MvPolynomial (Fin n) F) : (MvPolynomial (Fin n) F)[X] :=
      ∑ m ∈ f.support, Polynomial.monomial (m i) (monomial (cleanI m) (f.coeff m))
    have htoUni_coeff : ∀ (f : MvPolynomial (Fin n) F) (r : ℕ) (μ : Fin n →₀ ℕ),
        ((toUni f).coeff r).coeff μ =
          if μ i = 0 then f.coeff (μ + Finsupp.single i r) else 0 := by
      intro f r μ
      dsimp only [toUni]
      rw [Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum]
      by_cases hμ : μ i = 0
      · rw [ite_eq_left hμ]
        let m₀ := μ + Finsupp.single i r
        have hm₀_i : m₀ i = r := by simp [m₀, hμ]
        have hm₀_cl : cleanI m₀ = μ := by
          ext j; by_cases h : j = i
          · subst h; simp [cleanI, hμ]
          · simp [cleanI, m₀, h]
        by_cases hm₀ : m₀ ∈ f.support
        · rw [Finset.sum_eq_single m₀]
          · rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_left hm₀_i,
              MvPolynomial.coeff_monomial, ite_eq_left hm₀_cl]
          · intro m _ hne'
            rw [Polynomial.coeff_monomial, Finsupp.single_apply]
            split_ifs with hmi
            · rw [MvPolynomial.coeff_monomial, ite_eq_right]
              intro hcl; apply hne'
              rw [hsplitI m, hcl, hmi]
            · simp
          · intro hnot; exact absurd hm₀ hnot
        · rw [Finset.sum_eq_zero]
          · exact (MvPolynomial.notMem_support_iff.mp hm₀).symm
          · intro m hm
            rw [Polynomial.coeff_monomial, Finsupp.single_apply]
            split_ifs with hmi
            · rw [MvPolynomial.coeff_monomial, ite_eq_right]
              intro hcl
              have hmeq : m = m₀ := by rw [hsplitI m, hcl, hmi]
              exact hm₀ (hmeq ▸ hm)
            · simp
      · rw [ite_eq_right hμ]
        refine Finset.sum_eq_zero fun m _ => ?_
        rw [Polynomial.coeff_monomial, Finsupp.single_apply]
        split_ifs
        · rw [MvPolynomial.coeff_monomial, ite_eq_right]
          intro hcl; apply hμ; rw [← hcl]; simp [cleanI]
        · simp
    have htoUni_mul : ∀ p q : MvPolynomial (Fin n) F, toUni (p * q) = toUni p * toUni q := by
      intro p q; ext r μ
      rw [htoUni_coeff, Polynomial.coeff_mul, MvPolynomial.coeff_sum]
      by_cases hμ : μ i = 0
      · rw [ite_eq_left hμ, MvPolynomial.coeff_mul]
        -- Same antidiagonal bijection splitting off coordinate `i`.
        let mT := μ + Finsupp.single i r
        have hR : (∑ x ∈ Finset.antidiagonal r,
          ((toUni p).coeff x.1 * (toUni q).coeff x.2).coeff μ) =
            ∑ xy ∈ Finset.antidiagonal r ×ˢ Finset.antidiagonal μ,
              p.coeff (xy.2.1 + Finsupp.single i xy.1.1) *
              q.coeff (xy.2.2 + Finsupp.single i xy.1.2) := by
          conv_rhs => rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [MvPolynomial.coeff_mul]
          refine Finset.sum_congr rfl fun y hy => ?_
          have hys := Finset.mem_antidiagonal.mp hy
          have hy1 : y.1 i = 0 := by
            have := congrFun (congrArg DFunLike.coe hys) i
            simp only [Finsupp.add_apply] at this; omega
          have hy2 : y.2 i = 0 := by
            have := congrFun (congrArg DFunLike.coe hys) i
            simp only [Finsupp.add_apply] at this; omega
          rw [htoUni_coeff p x.1 y.1, htoUni_coeff q x.2 y.2, ite_eq_left hy1, ite_eq_left hy2]
        rw [hR]
        refine Finset.sum_bij (fun uv _ => ((uv.1 i, uv.2 i), (cleanI uv.1,
          cleanI uv.2))) ?_ ?_ ?_ ?_
        · intro uv huv
          have hsum := Finset.mem_antidiagonal.mp huv
          refine Finset.mem_product.mpr ⟨Finset.mem_antidiagonal.mpr ?_,
            Finset.mem_antidiagonal.mpr ?_⟩
          · have := congrFun (congrArg DFunLike.coe hsum) i; simpa [mT, hμ] using this
          · ext j; by_cases hj : j = i
            · subst hj; simp [cleanI, hμ]
            · have := congrFun (congrArg DFunLike.coe hsum) j; simpa [cleanI, mT, hj] using this
        · intro uv₁ _ uv₂ _ heq
          have hi1 : uv₁.1 i = uv₂.1 i := congrArg (fun z => z.1.1) heq
          have hi2 : uv₁.2 i = uv₂.2 i := congrArg (fun z => z.1.2) heq
          have hc1 : cleanI uv₁.1 = cleanI uv₂.1 := congrArg (fun z => z.2.1) heq
          have hc2 : cleanI uv₁.2 = cleanI uv₂.2 := congrArg (fun z => z.2.2) heq
          exact Prod.ext
            (by rw [hsplitI uv₁.1, hsplitI uv₂.1, hc1, hi1])
            (by rw [hsplitI uv₁.2, hsplitI uv₂.2, hc2, hi2])
        · intro xy hxy
          have hmp := Finset.mem_product.mp hxy
          have hxsum := Finset.mem_antidiagonal.mp hmp.1
          have hysum := Finset.mem_antidiagonal.mp hmp.2
          have hy1 : xy.2.1 i = 0 := by
            have := congrFun (congrArg DFunLike.coe hysum) i
            simp only [Finsupp.add_apply] at this; omega
          have hy2 : xy.2.2 i = 0 := by
            have := congrFun (congrArg DFunLike.coe hysum) i
            simp only [Finsupp.add_apply] at this; omega
          refine ⟨(xy.2.1 + Finsupp.single i xy.1.1, xy.2.2 + Finsupp.single i xy.1.2),
            Finset.mem_antidiagonal.mpr ?_, ?_⟩
          · ext j; by_cases hj : j = i
            · subst hj; simp [hy1, hy2, hμ, hxsum]
            · have := congrFun (congrArg DFunLike.coe hysum) j; simpa [mT, hj] using this
          · refine Prod.ext (Prod.ext (by simp [hy1]) (by simp [hy2])) (Prod.ext ?_ ?_)
            · ext j; by_cases hj : j = i
              · subst hj; simp [cleanI, hy1]
              · simp [cleanI, hj]
            · ext j; by_cases hj : j = i
              · subst hj; simp [cleanI, hy2]
              · simp [cleanI, hj]
        · intro uv _
          rw [← hsplitI uv.1, ← hsplitI uv.2]
      · rw [ite_eq_right hμ]
        symm
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun y hy => ?_
        have hys := Finset.mem_antidiagonal.mp hy
        by_cases h1 : y.1 i = 0
        · have h2 : y.2 i ≠ 0 := by
            have := congrFun (congrArg DFunLike.coe hys) i
            simp only [Finsupp.add_apply] at this; omega
          rw [htoUni_coeff q x.2 y.2, ite_eq_right h2, mul_zero]
        · rw [htoUni_coeff p x.1 y.1, ite_eq_right h1, zero_mul]
    have htoUni_one : toUni (1 : MvPolynomial (Fin n) F) = 1 := by
      ext r μ
      rw [htoUni_coeff]
      by_cases hμ : μ i = 0
      · rw [ite_eq_left hμ]
        by_cases hr : r = 0
        · subst hr
          simp [MvPolynomial.coeff_one]
        · rw [Polynomial.coeff_one, ite_eq_right hr]
          have hne0 : μ + Finsupp.single i r ≠ 0 := fun h => by
            have := congrFun (congrArg DFunLike.coe h) i
            simp only [Finsupp.add_apply, Finsupp.single_eq_same, hμ, zero_add,
              Finsupp.coe_zero, Pi.zero_apply] at this
            exact hr this
          simp [MvPolynomial.coeff_one, hne0.symm]
      · rw [ite_eq_right hμ]
        by_cases hr : r = 0
        · subst hr
          have hne0 : μ ≠ 0 := fun h => hμ (by rw [h]; rfl)
          simp [MvPolynomial.coeff_one, Ne.symm hne0]
        · simp [Polynomial.coeff_one, hr]
    have htoUni_pow : ∀ p t, toUni (p ^ t) = (toUni p) ^ t := by
      intro p t
      induction t with
      | zero => rw [pow_zero, pow_zero, htoUni_one]
      | succ t ih => rw [pow_succ, pow_succ, htoUni_mul, ih]
    have htoUni_ℓ : toUni ℓ = Polynomial.C (C a) * Polynomial.X + Polynomial.C (C b) := by
      ext r μ
      rw [htoUni_coeff, hℓ_eq]
      by_cases hμ : μ i = 0
      · rw [ite_eq_left hμ]
        match r with
        | 0 =>
          have hne_s : Finsupp.single i 1 ≠ μ := fun h => by
            have := congrFun (congrArg DFunLike.coe h) i; simp [hμ] at this
          simp [MvPolynomial.C_mul_X_eq_monomial, hne_s]
        | 1 =>
          have hne0 : (0 : Fin n →₀ ℕ) ≠ μ + Finsupp.single i 1 := fun h => by
            have := congrFun (congrArg DFunLike.coe h) i; simp [hμ] at this
          by_cases hμ0 : μ = 0
          · subst hμ0
            simp only [zero_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
              MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.coeff_monomial, ↓reduceIte,
              MvPolynomial.coeff_C, ite_eq_right (Finsupp.single_ne_zero.mpr one_ne_zero).symm,
              add_zero, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
              mul_one, Polynomial.coeff_C_succ]
          · have hne1 : Finsupp.single i 1 ≠ μ + Finsupp.single i 1 := fun h => by
              apply hμ0; ext j
              have := congrFun (congrArg DFunLike.coe h) j
              simp only [Finsupp.add_apply] at this
              change μ j = 0
              omega
            simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
              MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.coeff_monomial, ite_eq_right hne1,
              MvPolynomial.coeff_C, ite_eq_right hne0,
              Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one, Polynomial.coeff_C_succ,
              add_zero, ite_eq_right (Ne.symm hμ0)]
        | r + 2 =>
          have hne1 : Finsupp.single i 1 ≠ μ + Finsupp.single i (r + 2) := fun h => by
            have := congrFun (congrArg DFunLike.coe h) i; simp [hμ] at this
          have hne0 : (0 : Fin n →₀ ℕ) ≠ μ + Finsupp.single i (r + 2) := fun h => by
            have := congrFun (congrArg DFunLike.coe h) i; simp [hμ] at this
          simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
            MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.coeff_monomial, ite_eq_right hne1,
            MvPolynomial.coeff_C, ite_eq_right hne0, zero_add,
            Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C,
            show (1 : ℕ) ≠ r + 2 by omega, show r + 2 ≠ 0 by omega, ↓reduceIte, mul_zero,
            AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      · rw [ite_eq_right hμ]
        have hμ0 : μ ≠ 0 := fun h => hμ (by rw [h]; rfl)
        match r with
        | 0 => simp [MvPolynomial.coeff_C, Ne.symm hμ0]
        | 1 => simp [MvPolynomial.coeff_C, Ne.symm hμ0]
        | r + 2 => simp
    have htoUni_h_ne : toUni h ≠ 0 := by
      obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hh
      intro h0
      have hc := congrArg
        (fun p : (MvPolynomial (Fin n) F)[X] => (p.coeff (m i)).coeff (cleanI m)) h0
      rw [Polynomial.coeff_zero, htoUni_coeff, ite_eq_left (by simp [cleanI]), ← hsplitI m] at hc
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
      exact mem_support_iff.mp hm hc
    have hca : (C a : MvPolynomial (Fin n) F) ≠ 0 := by simpa using ha
    have hcb : (C b : MvPolynomial (Fin n) F) ≠ 0 := by simpa using hb
    have : CharZero (MvPolynomial (Fin n) F) :=
      ⟨fun x y h => Nat.cast_injective (R := F)
        (MvPolynomial.C_injective (Fin n) F (by simpa [MvPolynomial.C_eq_natCast] using h))⟩
    have hge := support_pow_linear_mul_ge_univariate hca hcb d (toUni h) htoUni_h_ne
    rw [← htoUni_ℓ, ← htoUni_pow, ← htoUni_mul] at hge
    -- Each `r ∈ (toUni (ℓ ^ d * h)).support` yields a monomial `m ∈ (ℓ ^ d * h).support` with `m i
    -- = r`.
    have hex_m : ∀ r ∈ (toUni (ℓ ^ d * h)).support, ∃ m ∈ (ℓ ^ d * h).support, m i = r := by
      intro r hr
      rw [Polynomial.mem_support_iff] at hr
      obtain ⟨μ, hμ⟩ := MvPolynomial.support_nonempty.mpr hr
      rw [mem_support_iff, htoUni_coeff] at hμ
      split_ifs at hμ with hμi
      · exact ⟨μ + Finsupp.single i r, mem_support_iff.mpr hμ, by simp [hμi]⟩
      · exact absurd rfl hμ
    refine hge.trans ?_
    choose wit hwit using fun r : (toUni (ℓ ^ d * h)).support => hex_m r.1 r.2
    have hinj : Function.Injective wit := fun r₁ r₂ heq => Subtype.ext (by
      have h1 := (hwit r₁).2; have h2 := (hwit r₂).2; rw [heq] at h1; exact h1.symm.trans h2)
    have hsub : Finset.univ.image wit ⊆ (ℓ ^ d * h).support := by
      intro m hm; obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hm; exact (hwit r).1
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe] at hcard
    exact hcard

/-- **Counterexample to the literal hypothesis of Lemma 4.2 (`hardness.tex:33`)**:
`ℓ = X 0 + 1 ∈ F[x_0, x_1]` is a linear polynomial with `ℓ.support.card = 2`, and `h = 1 ≠ 0`,
yet for every `d ≥ 1` and every variable order `σ`, `roWidthInOrder σ (ℓ ^ d * h) = 1 < d + 1`. -/
theorem lemma42_literal_counterexample (F : Type*) [Field F] {d : ℕ} (hd : 1 ≤ d)
    (σ : Equiv.Perm (Fin 2)) :
    let ℓ : MvPolynomial (Fin 2) F := X 0 + 1
    ℓ.totalDegree ≤ 1 ∧ 2 ≤ ℓ.support.card ∧
      roWidthInOrder σ (ℓ ^ d * 1) = 1 ∧ roWidthInOrder σ (ℓ ^ d * 1) < d + 1 := by
  intro ℓ
  have h1 : (1 : MvPolynomial (Fin 2) F) = C 1 := rfl
  have hdeg : ℓ.totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
    simp
  have hsupp : 2 ≤ ℓ.support.card := by
    have hne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 :=
      (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    have h0 : (0 : Fin 2 →₀ ℕ) ∈ ℓ.support := by
      rw [mem_support_iff]; simp [ℓ, MvPolynomial.coeff_X]
    have hx : Finsupp.single (0 : Fin 2) 1 ∈ ℓ.support := by
      rw [mem_support_iff]
      simp [ℓ, MvPolynomial.coeff_X, MvPolynomial.coeff_one, hne]
    have hsub : ({0, Finsupp.single 0 1} : Finset _) ⊆ ℓ.support := by
      intro m hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> assumption
    have hc := Finset.card_le_card hsub
    rwa [Finset.card_pair hne] at hc
  have hne0 : ℓ ^ d * (1 : MvPolynomial (Fin 2) F) ≠ 0 := by
    rw [mul_one]
    intro h0
    have hev := congrArg (MvPolynomial.eval (0 : Fin 2 → F)) h0
    simp [ℓ] at hev
  have hrow : roWidthInOrder σ (ℓ ^ d * 1) = 1 := by
    rw [roWidthInOrder_eq_sup_nisanRank (by omega) hne0 σ]
    apply le_antisymm
    · refine Finset.sup_le fun k _ => ?_
      have hmem0 : ℓ ^ d * 1 ∈ supported F (({0} : Finset (Fin 2)) : Set (Fin 2)) := by
        rw [mul_one]
        exact Subalgebra.pow_mem _ (Subalgebra.add_mem _
          (MvPolynomial.X_mem_supported.mpr (by simp)) (Subalgebra.one_mem _)) _
      by_cases h0S : (0 : Fin 2) ∈ prefixSet σ k.val
      · have hsub0 : (({0} : Finset (Fin 2)) : Set (Fin 2)) ⊆ (prefixSet σ k.val : Set (Fin 2))
        := by
          intro x hx
          simp only [Finset.mem_coe, Finset.mem_singleton] at hx
          subst hx; exact h0S
        have hS : ℓ ^ d * 1 ∈ supported F (prefixSet σ k.val : Set (Fin 2)) :=
          MvPolynomial.supported_mono hsub0 hmem0
        simpa using nisanRank_mul_disjoint_le_one hS (Subalgebra.one_mem _)
      · have hsub0 : (({0} : Finset (Fin 2)) : Set (Fin 2)) ⊆
            (((prefixSet σ k.val)ᶜ : Finset (Fin 2)) : Set (Fin 2)) := by
          intro x hx
          simp only [Finset.mem_coe, Finset.mem_singleton] at hx
          subst hx; exact Finset.mem_compl.mpr h0S
        have hSc : ℓ ^ d * 1 ∈ supported F (((prefixSet σ k.val)ᶜ : Finset (Fin 2)) : Set (Fin 2))
          :=
          MvPolynomial.supported_mono hsub0 hmem0
        simpa using nisanRank_mul_disjoint_le_one (Subalgebra.one_mem _) hSc
    · exact (one_le_nisanRank_of_ne_zero hne0 _).trans
        (Finset.le_sup (f := fun k : Fin 3 => nisanRank (ℓ ^ d * 1) (prefixSet σ k.val))
          (b := (0 : Fin 3)) (Finset.mem_univ _))
  exact ⟨hdeg, hsupp, hrow, by omega⟩

/-- **Repaired Lemma 4.2 (`\label{lem:rank}`, `hardness.tex:31-43`)**: over a field of
characteristic `0`, if `ℓ = C a₁ * X i₁ + C a₂ * X i₂ + ℓ'` is an affine linear polynomial with
at least two distinct variables `i₁ ≠ i₂` having nonzero linear coefficients (`a₁, a₂ ≠ 0`, and
`ℓ'` independent of `i₁, i₂`) and `h ≠ 0`, then for every variable ordering `σ ∈ S_n`,
`roWidthInOrder σ (ℓ ^ d * h) ≥ d + 1`. -/
theorem roWidthInOrder_pow_affine_mul_ge {F : Type*} [Field F] [CharZero F] {n : ℕ}
    {i₁ i₂ : Fin n} (hne : i₁ ≠ i₂) {a₁ a₂ : F} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    {ℓ' h : MvPolynomial (Fin n) F}
    (hℓ' : ∀ m ∈ ℓ'.support, m i₁ = 0 ∧ m i₂ = 0) (hh : h ≠ 0) (d : ℕ)
    (σ : Equiv.Perm (Fin n)) :
    d + 1 ≤ roWidthInOrder σ ((C a₁ * X i₁ + C a₂ * X i₂ + ℓ') ^ d * h) := by
  classical
  have hn : 0 < n := i₁.pos
  -- Choose which of `i₁, i₂` appears earlier in `σ` so that a prefix `S` separates them.
  have hsep : ∀ {j₁ j₂ : Fin n} {b₁ b₂ : F} (_ : j₁ ≠ j₂) (_ : b₁ ≠ 0) (_ : b₂ ≠ 0)
      (_ : ∀ m ∈ ℓ'.support, m j₁ = 0 ∧ m j₂ = 0)
      (_ : (σ.symm j₁).val < (σ.symm j₂).val),
      d + 1 ≤ roWidthInOrder σ ((C b₁ * X j₁ + C b₂ * X j₂ + ℓ') ^ d * h) := by
    intro j₁ j₂ b₁ b₂ hne' hb₁ hb₂ hℓ'' hlt_pos
    let f := (C b₁ * X j₁ + C b₂ * X j₂ + ℓ') ^ d * h
    obtain ⟨k, P, hPcard, hmax_deg, hP⟩ :=
      exists_top_deg_pairs_pow_affine_mul hne' hb₁ hb₂ hℓ'' hh d
    have hf_ne : f ≠ 0 := by
      obtain ⟨r, hr⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
      obtain ⟨m, hm, _, _⟩ := (hP r hr).2
      intro h0
      dsimp only [f] at h0
      rw [h0, MvPolynomial.support_zero] at hm
      exact Finset.notMem_empty m hm
    let t : Fin (n + 1) := ⟨(σ.symm j₁).val + 1, by have := (σ.symm j₁).isLt; omega⟩
    let S := prefixSet σ t.val
    have hj1S : j₁ ∈ S := by simp [S, t]
    have hj2S : j₂ ∉ S := by simp [S, t]; omega
    -- Enumerate `P` in strictly increasing order `p_0 < p_1 < … < p_{|P|-1}`.
    let ord := P.orderEmbOfFin rfl
    choose mOf hmOf using fun idx : Fin P.card => (hP (ord idx) (P.orderEmbOfFin_mem rfl idx)).2
    let rMon : Fin P.card → Fin n →₀ ℕ := fun idx => splitLeft S (mOf idx)
    let cMon : Fin P.card → Fin n →₀ ℕ := fun idx => splitRight S (mOf idx)
    have hrk : P.card ≤ nisanRank f S := by
      refine card_le_nisanRank_of_upperTriangular f S rMon cMon
        (fun idx x hx => splitLeft_eq_zero_of_notMem S (mOf idx) hx)
        (fun idx x hx => splitRight_eq_zero_of_mem S (mOf idx) hx)
        ?_ ?_
      · intro a b hba
        by_contra hnz
        have hle := hmax_deg (rMon a + cMon b) (mem_support_iff.mpr hnz)
        have h1 : (rMon a + cMon b) j₁ = ord a := by
          simp only [rMon, cMon, Finsupp.add_apply, splitRight_eq_zero_of_mem S _ hj1S, add_zero]
          have hs := congrFun (congrArg DFunLike.coe (splitLeft_add_splitRight S (mOf a))) j₁
          simp only [Finsupp.add_apply, splitRight_eq_zero_of_mem S _ hj1S, add_zero] at hs
          rw [hs, (hmOf a).2.1]
        have h2 : (rMon a + cMon b) j₂ = d + k - ord b := by
          simp only [rMon, cMon, Finsupp.add_apply, splitLeft_eq_zero_of_notMem S _ hj2S, zero_add]
          have hs := congrFun (congrArg DFunLike.coe (splitLeft_add_splitRight S (mOf b))) j₂
          simp only [Finsupp.add_apply, splitLeft_eq_zero_of_notMem S _ hj2S, zero_add] at hs
          rw [hs, (hmOf b).2.2]
        have hord_lt : ord b < ord a := ord.strictMono hba
        have hord_le : ord b ≤ d + k := (hP (ord b) (P.orderEmbOfFin_mem rfl b)).1
        omega
      · intro a
        have heq : rMon a + cMon a = mOf a := splitLeft_add_splitRight S (mOf a)
        rw [heq]
        exact mem_support_iff.mp (hmOf a).1
    exact (hPcard.trans hrk).trans (nisanRank_le_roWidthInOrder hn hf_ne σ t)
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne (σ.symm.injective.ne hne)) with hlt | hgt
  · exact hsep hne ha₁ ha₂ hℓ' hlt
  · have hcomm : C a₁ * (X i₁ : MvPolynomial (Fin n) F) + C a₂ * X i₂ + ℓ' =
        C a₂ * X i₂ + C a₁ * X i₁ + ℓ' := by ring
    rw [hcomm]
    exact hsep hne.symm ha₂ ha₁ (fun m hm => (hℓ' m hm).symm) hgt

end HajosAndRank

end Papers.arxiv_2509_13238
