/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P\'eter P. Varj\'u, Max Wenqiang Xu, "A
   random polynomial with multiplicative coefficients is almost surely irreducible",
   arXiv:2511.04240 (v2), https://arxiv.org/abs/2511.04240 (DOI:
   https://doi.org/10.1093/imrn/rnag178). Original paper copyright (c) 2025-2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ClassFieldHecke.PrimeIdealWindow
public import Papers.arxiv_2511_04240.DiscriminantRoots

/-!
# Distinct Irreducible Factors of Integer Polynomials via Modular Root Counting

Modular-root / discriminant helpers (under standard Lean axioms), the repaired Proposition
`pr:number-distinct-factors` (both per-factor under `NumberField.RiemannHypothesis` and
specialized to `DedekindRiemannHypothesis`), its erratum disproof (under standard Lean axioms)
without `IsPrimitive`, and a joint intended-domain non-vacuity witness for Section 2 (`sc:PIT`) of
P\'eter P. Varj\'u and Max Wenqiang Xu, *A random polynomial with multiplicative coefficients is
almost surely irreducible* (`arXiv:2511.04240`,
`Fekete_Polynomial.tex`).

## Main declarations

* `Papers.arxiv_2511_04240.isPrimitive_ne_zero`,
  `Papers.arxiv_2511_04240.isPrimitive_map_zmod_ne_zero`,
  `rootsModCount_le_natDegree_of_isPrimitive`: non-vanishing modulo prime `q`
  and modular root count bound `B_P(q) ≤ P.natDegree` for primitive `P : ℤ[X]`.
* `Papers.arxiv_2511_04240.discr_squarefreeRadical_ne_zero`: non-vanishing of the discriminant of
  `squarefreeRadical P`.
* `Papers.arxiv_2511_04240.dyadicLogWindow_log_natCast_eq_zero_of_floor_lt`,
  `Papers.arxiv_2511_04240.card_badPrimes_dyadicWindow_le`: dyadic logarithmic window truncation and
  prime-divisor count bound `2 * log B / X` in `(X - log 2, X]`.
* `Papers.arxiv_2511_04240.exists_sum_rootsModCount_dyadicWindow_sub_card_distinctIrredFactors_le`,
  `dedekindRH_sum_rootsModCount_dyadicWindow_sub_card_distinctIrredFactors_le`:
  repaired Proposition `pr:number-distinct-factors` (requiring `P.IsPrimitive` and generalizing
  `M > 1` to `1 ≤ M`).
* `not_pr_number_distinct_factors_without_isPrimitive`: disproof (in Lean with
  standard axioms) of `pr:number-distinct-factors` when `P.IsPrimitive` is omitted (`P = C q` for
  large prime `q`).
* `distinctFactors_intended_domain_witness`: joint intended-domain non-vacuity
  witness at `P = X ^ 2 + 1`, `d = 2`, `M = 1`, `X = 2`.

## Source correspondence

Corresponds to `Fekete_Polynomial.tex`:
* Section 2 (`\label{pr:number-distinct-factors}`, lines 361–375 and proof lines 415–459):
  `Papers.arxiv_2511_04240.exists_sum_rootsModCount_dyadicWindow_sub_card_distinctIrredFactors_le`
  and
  `dedekindRH_sum_rootsModCount_dyadicWindow_sub_card_distinctIrredFactors_le`.
-/

@[expose] public section

open Polynomial
open scoped NumberField

namespace Papers.arxiv_2511_04240

/-! ### 1. Helpers (under standard Lean axioms) -/

section Helpers

/-- Any primitive polynomial `P : ℤ[X]` is nonzero. -/
theorem isPrimitive_ne_zero {P : ℤ[X]} (hP : P.IsPrimitive) : P ≠ 0 := by
  intro h0
  subst h0
  exact absurd ((Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hP) 0 (dvd_zero _))
    (by decide : ¬ IsUnit (0 : ℤ))

/-- If `P : ℤ[X]` is primitive and `q` is prime, then `P` does not vanish modulo `q`. -/
theorem isPrimitive_map_zmod_ne_zero {P : ℤ[X]} (hP : P.IsPrimitive) {q : ℕ} (hq : Nat.Prime q) :
    P.map (Int.castRingHom (ZMod q)) ≠ 0 := by
  intro h0
  have hdvd : Polynomial.C (q : ℤ) ∣ P :=
    (Polynomial.C_dvd_iff_dvd_coeff (q : ℤ) P).mpr fun i ↦
      (ZMod.intCast_zmod_eq_zero_iff_dvd (P.coeff i) q).mp (by
        simpa only [Polynomial.coeff_map, Polynomial.coeff_zero, Int.coe_castRingHom] using
          congrArg (fun f : (ZMod q)[X] ↦ f.coeff i) h0)
  have hu := Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hP (q : ℤ) hdvd
  rcases Int.isUnit_iff.mp hu with h1 | hm1
  · exact hq.ne_one (by omega)
  · omega

/-- If `P : ℤ[X]` is primitive and `q` is prime, then `rootsModCount P q ≤ P.natDegree`. -/
theorem rootsModCount_le_natDegree_of_isPrimitive {P : ℤ[X]} (hP : P.IsPrimitive) {q : ℕ}
    (hq : Nat.Prime q) : rootsModCount P q ≤ P.natDegree :=
  rootsModCount_le_natDegree_of_map_ne_zero hq (isPrimitive_map_zmod_ne_zero hP hq)

private lemma discr_map_rat_eq {R : ℤ[X]} (hdeg : 0 < R.natDegree) :
    (R.map (Int.castRingHom ℚ)).discr = (R.discr : ℚ) := by
  have hR : R ≠ 0 := fun h ↦ by simp [h] at hdeg
  have hlc : (Int.castRingHom ℚ) R.leadingCoeff ≠ 0 := by
    simpa using Polynomial.leadingCoeff_ne_zero.mpr hR
  have hm := Polynomial.natDegree_map_of_leadingCoeff_ne_zero (Int.castRingHom ℚ) hlc
  have h1 := Polynomial.resultant_deriv (f := R)
    (Polynomial.natDegree_pos_iff_degree_pos.mp hdeg)
  have h2 := Polynomial.resultant_deriv (f := R.map (Int.castRingHom ℚ))
    (Polynomial.natDegree_pos_iff_degree_pos.mp (hm ▸ hdeg))
  rw [hm, Polynomial.derivative_map, Polynomial.resultant_map_map, h1, map_mul, map_mul, map_pow,
    map_neg, map_one, Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hlc] at h2
  have h3 : (-1 : ℚ) ^ (R.natDegree * (R.natDegree - 1) / 2) *
      ((Int.castRingHom ℚ) R.leadingCoeff * (R.map (Int.castRingHom ℚ)).discr) =
      (-1 : ℚ) ^ (R.natDegree * (R.natDegree - 1) / 2) *
      ((Int.castRingHom ℚ) R.leadingCoeff * (Int.castRingHom ℚ) R.discr) := by
    rw [← mul_assoc, ← mul_assoc]; exact h2.symm
  exact mul_left_cancel₀ hlc
    (mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h3)

private lemma discr_ne_zero_of_isCoprime_deriv_rat {f : ℚ[X]} (hdeg : 0 < f.natDegree)
    (hcop : IsCoprime f f.derivative) : f.discr ≠ 0 := fun hd0 ↦ by
  have hf0 : f ≠ 0 := fun h ↦ by simp [h] at hdeg
  have h2 := Polynomial.resultant_add_right_deg f f.derivative f.natDegree
    f.derivative.natDegree (f.natDegree - 1 - f.derivative.natDegree) le_rfl
  rw [Nat.add_sub_cancel' (Polynomial.natDegree_derivative_le (p := f))] at h2
  have h3 := h2.symm.trans
    (Polynomial.resultant_deriv (Polynomial.natDegree_pos_iff_degree_pos.mp hdeg))
  rw [hd0, mul_zero] at h3
  exact Polynomial.resultant_ne_zero _ _ hcop
    (eq_zero_of_ne_zero_of_mul_left_eq_zero
      (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hf0)) h3)

/-- The discriminant of `squarefreeRadical P` is nonzero. -/
theorem discr_squarefreeRadical_ne_zero (P : ℤ[X]) :
    Polynomial.discr (squarefreeRadical P) ≠ 0 := by
  by_cases hdeg : 0 < (squarefreeRadical P).natDegree
  · set R := squarefreeRadical P
    let φ := Int.castRingHom ℚ
    have hcop_pair : ∀ Q₁ ∈ distinctIrredFactors P, ∀ Q₂ ∈ distinctIrredFactors P, Q₁ ≠ Q₂ →
        IsCoprime (Q₁.map φ) (Q₂.map φ) := fun Q₁ hQ₁ Q₂ hQ₂ hne ↦ by
      rcases (irreducible_map_rat_of_mem_distinctIrredFactors hQ₁).isCoprime_or_dvd (Q₂.map φ) with
        hcop | hdvd
      · exact hcop
      · exfalso
        have hdvd_Z : Q₁ ∣ Q₂ := (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast Q₁ Q₂
          (isPrimitive_of_mem_distinctIrredFactors hQ₁)).mpr hdvd
        have hQ₁_nf := (Finset.mem_filter.mp (distinctIrredFactors_def P ▸ hQ₁)).1
        have hQ₂_nf := (Finset.mem_filter.mp (distinctIrredFactors_def P ▸ hQ₂)).1
        have hQ₁_irr := irreducible_of_mem_distinctIrredFactors hQ₁
        have hQ₂_irr := irreducible_of_mem_distinctIrredFactors hQ₂
        obtain ⟨u, hu⟩ := hdvd_Z
        have hassoc : Associated Q₁ Q₂ := by
          rcases hQ₂_irr.isUnit_or_isUnit hu with hQ₁_unit | hu_unit
          · exact absurd hQ₁_unit hQ₁_irr.not_isUnit
          · obtain ⟨v, rfl⟩ := hu_unit
            exact ⟨v, hu.symm⟩
        exact hne (UniqueFactorizationMonoid.mem_normalizedFactors_eq_of_associated
          (Multiset.mem_toFinset.mp hQ₁_nf) (Multiset.mem_toFinset.mp hQ₂_nf) hassoc)
    have hsep_R : (R.map φ).Separable := by
      rw [show R = ∏ Q ∈ distinctIrredFactors P, Q from squarefreeRadical_def P,
        Polynomial.map_prod]
      exact Polynomial.separable_prod' hcop_pair fun Q hQ ↦
        (irreducible_map_rat_of_mem_distinctIrredFactors hQ).separable
    have hdeg_map : 0 < (R.map φ).natDegree := by
      rwa [Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int φ) R]
    have hdiscr_rat := discr_ne_zero_of_isCoprime_deriv_rat hdeg_map
      ((Polynomial.separable_def (R.map φ)).mp hsep_R)
    rw [discr_map_rat_eq hdeg] at hdiscr_rat
    exact_mod_cast hdiscr_rat
  · have hempty : distinctIrredFactors P = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun Q hQ ↦ by
      have hle := Finset.single_le_sum (f := fun Q : ℤ[X] ↦ Q.natDegree)
        (fun _ _ ↦ Nat.zero_le _) hQ
      rw [sum_natDegree_distinctIrredFactors] at hle
      have := natDegree_pos_of_mem_distinctIrredFactors hQ
      omega
    rw [squarefreeRadical_def, hempty, Finset.prod_empty, ← Polynomial.C_1, Polynomial.discr_C]
    exact one_ne_zero

/-- Outside the floor cutoff `q ≤ ⌊Real.exp X⌋₊`, `NumberField.dyadicLogWindow X (Real.log q)`
vanishes. -/
theorem dyadicLogWindow_log_natCast_eq_zero_of_floor_lt {X : ℝ} {q : ℕ}
    (hq : ⌊Real.exp X⌋₊ < q) : NumberField.dyadicLogWindow X (Real.log (q : ℝ)) = 0 := by
  have hexp_lt : Real.exp X < (q : ℝ) := Nat.lt_of_floor_lt hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := lt_trans (Real.exp_pos X) hexp_lt
  have hlog_gt : X < Real.log (q : ℝ) := (Real.lt_log_iff_exp_lt hq_pos).mpr hexp_lt
  exact NumberField.dyadicLogWindow_of_notMem fun hmem ↦ not_lt_of_ge hmem.2 hlog_gt

/-- Any set of primes `q` with `log q ∈ (X - log 2, X]` dividing a positive integer `B ≥ 1` has
cardinality at most `2 * log B / X` when `2 ≤ X`. -/
theorem card_badPrimes_dyadicWindow_le {X : ℝ} (hX : 2 ≤ X) {B : ℕ} (hB : 1 ≤ B)
    (S : Finset ℕ) (hS : ∀ q ∈ S, Nat.Prime q ∧ Real.log (q : ℝ) ∈ Set.Ioc (X - Real.log 2) X ∧
      q ∣ B) :
    (S.card : ℝ) ≤ 2 * Real.log (B : ℝ) / X := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hlogB_nn : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hB)
  by_cases hcard : S.card = 0
  · rw [hcard, Nat.cast_zero]; positivity
  · have hprod_dvd : ∏ q ∈ S, q ∣ B :=
      Finset.prod_primes_dvd B (fun q hq ↦ (hS q hq).1.prime) (fun q hq ↦ (hS q hq).2.2)
    have hprod_le : (∏ q ∈ S, (q : ℝ)) ≤ (B : ℝ) := by
      simpa only [Nat.cast_prod] using (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_dvd hB hprod_dvd)
    have hlog2_le_one : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hq_ge : ∀ q ∈ S, Real.exp (X / 2) ≤ (q : ℝ) := fun q hq ↦ by
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (hS q hq).1.pos
      have hlt : X / 2 ≤ Real.log (q : ℝ) := by linarith [(hS q hq).2.1.1]
      exact (Real.exp_le_exp.mpr hlt).trans_eq (Real.exp_log hq_pos)
    have hpow_le : (Real.exp (X / 2)) ^ S.card ≤ (B : ℝ) := by
      calc (Real.exp (X / 2)) ^ S.card
          = ∏ _q ∈ S, Real.exp (X / 2) := (Finset.prod_const _).symm
        _ ≤ ∏ q ∈ S, (q : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) hq_ge
        _ ≤ (B : ℝ) := hprod_le
    have hlog_pow : (S.card : ℝ) * (X / 2) ≤ Real.log (B : ℝ) := by
      have h1 := Real.log_le_log (pow_pos (Real.exp_pos (X / 2)) S.card) hpow_le
      rwa [Real.log_pow, Real.log_exp] at h1
    rw [le_div_iff₀ (by positivity : 0 < X)]
    linarith

end Helpers

/-! ### 2. Repaired Proposition `pr:number-distinct-factors` -/

section DistinctFactorsMain

private lemma exp_two_lt_eight : Real.exp 2 < 8 := by
  have h1 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; ring_nf
  have h2 := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  nlinarith

private lemma natCard_heightOneSpectrum_eq_primeIdealNormCount (K : Type*) [Field K]
    [NumberField K] (q : ℕ) :
    Nat.card {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) | Ideal.absNorm v.asIdeal = q} =
      NumberField.primeIdealNormCount K q := by
  rw [NumberField.primeIdealNormCount_def, Nat.card_coe_set_eq]

private lemma distinctFactors_small_X_bound {d M : ℕ} (hd : 2 ≤ d) (hM : 1 ≤ M)
    {P : ℤ[X]} (hP : P.IsPrimitive) (hdeg : P.natDegree ≤ d) {X : ℝ} (hX1 : 1 ≤ X)
    (hX2 : X < 2) :
    |(∑ q ∈ (Finset.Icc 1 ⌊Real.exp X⌋₊).filter Nat.Prime,
        (rootsModCount P q : ℝ) * Real.log (q : ℝ) *
          NumberField.dyadicLogWindow X (Real.log (q : ℝ))) -
        ((distinctIrredFactors P).card : ℝ)| ≤
      (56 * Real.exp 1) * (d : ℝ) ^ 2 * X ^ 2 * Real.log ((d : ℝ) * (M : ℝ)) *
        Real.exp (-X / 2) := by
  set S := (Finset.Icc 1 ⌊Real.exp X⌋₊).filter Nat.Prime
  have hsum_nn : 0 ≤ ∑ q ∈ S, (rootsModCount P q : ℝ) * Real.log (q : ℝ) *
      NumberField.dyadicLogWindow X (Real.log (q : ℝ)) :=
    Finset.sum_nonneg fun q hq ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (Nat.one_le_cast.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1)))
      (NumberField.dyadicLogWindow_nonneg _ _)
  have hterm_le : ∀ q ∈ S, (rootsModCount P q : ℝ) * Real.log (q : ℝ) *
      NumberField.dyadicLogWindow X (Real.log (q : ℝ)) ≤ 4 * (d : ℝ) := fun q hq ↦ by
    obtain ⟨hqIcc, hqp⟩ := Finset.mem_filter.mp hq
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hqIcc).1
    have hcnt : (rootsModCount P q : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast (rootsModCount_le_natDegree_of_isPrimitive hP hqp).trans hdeg
    have hlogq : Real.log (q : ℝ) ≤ 2 :=
      ((Real.log_le_log (by linarith) ((Nat.cast_le.mpr (Finset.mem_Icc.mp hqIcc).2).trans
        (Nat.floor_le (Real.exp_pos X).le))).trans_eq (Real.log_exp X)).trans hX2.le
    have hwin : NumberField.dyadicLogWindow X (Real.log (q : ℝ)) ≤ 2 :=
      (NumberField.dyadicLogWindow_le X _).trans
        (by linarith [Real.exp_le_one_iff.mpr (by linarith : -X ≤ 0)])
    exact (mul_le_mul (mul_le_mul hcnt hlogq (Real.log_nonneg hq1) (by positivity)) hwin
      (NumberField.dyadicLogWindow_nonneg _ _) (by positivity)).trans_eq (by ring)
  have hfl7 : ⌊Real.exp X⌋₊ ≤ 7 := by
    have hlt8 : Real.exp X < 8 := (Real.exp_le_exp.mpr hX2.le).trans_lt exp_two_lt_eight
    exact Nat.lt_succ_iff.mp ((Nat.floor_lt (Real.exp_pos X).le).mpr (by norm_num; exact hlt8))
  have hcardS : (S.card : ℝ) ≤ 7 := by
    exact_mod_cast ((Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)).trans hfl7
  have hsum_le : ∑ q ∈ S, (rootsModCount P q : ℝ) * Real.log (q : ℝ) *
      NumberField.dyadicLogWindow X (Real.log (q : ℝ)) ≤ 28 * (d : ℝ) := by
    refine (Finset.sum_le_sum hterm_le).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hcardS (by positivity)).trans_eq (by ring)
  have hcard_le : ((distinctIrredFactors P).card : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast (card_distinctIrredFactors_le_natDegree (isPrimitive_ne_zero hP)).trans hdeg
  have habs_le : |∑ q ∈ S, (rootsModCount P q : ℝ) * Real.log (q : ℝ) *
      NumberField.dyadicLogWindow X (Real.log (q : ℝ)) -
      ((distinctIrredFactors P).card : ℝ)| ≤ 28 * (d : ℝ) :=
    abs_sub_le_iff.mpr ⟨by linarith,
      by linarith [(Nat.cast_nonneg (distinctIrredFactors P).card : (0 : ℝ) ≤ _)]⟩
  have hd_le_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
    nlinarith
  have hX_sq : (1 : ℝ) ≤ X ^ 2 := by nlinarith
  have hdM_ge2 : (2 : ℝ) ≤ (d : ℝ) * (M : ℝ) := by
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    nlinarith
  have hlog_ge : 1 ≤ 2 * Real.log ((d : ℝ) * (M : ℝ)) := by
    have hlog2 := Real.log_two_gt_d9
    have hle := Real.log_le_log (by positivity) hdM_ge2
    linarith
  have hexp_ge : 1 ≤ Real.exp 1 * Real.exp (-X / 2) := by
    rw [← Real.exp_add]
    exact Real.one_le_exp (by linarith)
  have hlog_nn : 0 ≤ Real.log ((d : ℝ) * (M : ℝ)) := Real.log_nonneg (by linarith)
  calc |∑ q ∈ S, (rootsModCount P q : ℝ) * Real.log (q : ℝ) *
        NumberField.dyadicLogWindow X (Real.log (q : ℝ)) -
        ((distinctIrredFactors P).card : ℝ)|
      ≤ 28 * (d : ℝ) := habs_le
    _ ≤ 28 * (d : ℝ) ^ 2 := by nlinarith
    _ ≤ 28 * (d : ℝ) ^ 2 * X ^ 2 := le_mul_of_one_le_right (by positivity) hX_sq
    _ ≤ 28 * (d : ℝ) ^ 2 * X ^ 2 * (2 * Real.log ((d : ℝ) * (M : ℝ))) :=
        le_mul_of_one_le_right (by positivity) hlog_ge
    _ ≤ 28 * (d : ℝ) ^ 2 * X ^ 2 * (2 * Real.log ((d : ℝ) * (M : ℝ))) *
          (Real.exp 1 * Real.exp (-X / 2)) :=
        le_mul_of_one_le_right (by positivity) hexp_ge
    _ = (56 * Real.exp 1) * (d : ℝ) ^ 2 * X ^ 2 * Real.log ((d : ℝ) * (M : ℝ)) *
          Real.exp (-X / 2) := by ring

private lemma distinctFactors_large_X_bad_sum_bound {C_d : ℝ} (hCd : 0 < C_d)
    {d M : ℕ} (hd : 2 ≤ d) (hM : 1 ≤ M) {P : ℤ[X]} (hP : P.IsPrimitive) (hdeg : P.natDegree ≤ d)
    (hcoeff : ∀ i : ℕ, |P.coeff i| ≤ M)
    (hdiscr_log : Real.log (max ((Polynomial.discr (squarefreeRadical P)).natAbs : ℝ) 1) ≤
      C_d * (d : ℝ) * Real.log ((d : ℝ) * (M : ℝ)))
    {X : ℝ} (hX : 2 ≤ X) :
    |∑ q ∈ (Finset.Icc 1 ⌊Real.exp X⌋₊).filter Nat.Prime,
        ((rootsModCount P q : ℝ) -
          (∑ Q ∈ (distinctIrredFactors P).attach,
            have : Fact (Irreducible (Q.1.map (Int.castRingHom ℚ))) :=
              ⟨irreducible_map_rat_of_mem_distinctIrredFactors Q.2⟩
            (NumberField.primeIdealNormCount
              (AdjoinRoot (Q.1.map (Int.castRingHom ℚ))) q : ℝ))) *
          (Real.log (q : ℝ) * NumberField.dyadicLogWindow X (Real.log (q : ℝ)))| ≤
      (4 * (C_d + 1)) * (d : ℝ) ^ 2 * X ^ 2 * Real.log ((d : ℝ) * (M : ℝ)) *
        Real.exp (-X / 2) := by
  classical
  set S := (Finset.Icc 1 ⌊Real.exp X⌋₊).filter Nat.Prime
  set B : ℕ := P.leadingCoeff.natAbs * (Polynomial.discr (squarefreeRadical P)).natAbs
  have hP_ne : P ≠ 0 := isPrimitive_ne_zero hP
  have hB_pos : 1 ≤ B := Nat.mul_pos
    (Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP_ne))
    (Int.natAbs_pos.mpr (discr_squarefreeRadical_ne_zero P))
  set A : ℕ → ℝ := fun q ↦ ∑ Q ∈ (distinctIrredFactors P).attach,
    have : Fact (Irreducible (Q.1.map (Int.castRingHom ℚ))) :=
      ⟨irreducible_map_rat_of_mem_distinctIrredFactors Q.2⟩
    (NumberField.primeIdealNormCount (AdjoinRoot (Q.1.map (Int.castRingHom ℚ))) q : ℝ)
  set w : ℕ → ℝ := fun q ↦ Real.log (q : ℝ) * NumberField.dyadicLogWindow X (Real.log (q : ℝ))
  have hw_nn : ∀ q ∈ S, 0 ≤ w q := fun q hq ↦ mul_nonneg
    (Real.log_nonneg (Nat.one_le_cast.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1))
    (NumberField.dyadicLogWindow_nonneg _ _)
  set S_bad := S.filter fun q : ℕ ↦ Real.log (q : ℝ) ∈ Set.Ioc (X - Real.log 2) X ∧ q ∣ B
  have hsum_eq : ∑ q ∈ S, ((rootsModCount P q : ℝ) - A q) * w q =
      ∑ q ∈ S_bad, ((rootsModCount P q : ℝ) - A q) * w q := by
    conv_rhs => dsimp only [S_bad]; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    by_cases hbad : Real.log (q : ℝ) ∈ Set.Ioc (X - Real.log 2) X ∧ q ∣ B
    · simp [hbad]
    · simp only [hbad, ↓reduceIte]
      rcases not_and_or.mp hbad with hmem | hdvd
      · simp [w, NumberField.dyadicLogWindow_of_notMem hmem]
      · have hqp := (Finset.mem_filter.mp hq).2
        have hlc : ¬ (q : ℤ) ∣ P.leadingCoeff := fun hdvd_z ↦
          hdvd ((Int.natCast_dvd.mp hdvd_z).trans (Nat.dvd_mul_right _ _))
        have hdiscr : ¬ (q : ℤ) ∣ Polynomial.discr (squarefreeRadical P) := fun hdvd_z ↦
          hdvd ((Int.natCast_dvd.mp hdvd_z).trans (Nat.dvd_mul_left _ _))
        have hAB := rootsModCount_eq_sum_natCard_heightOneSpectrum hP_ne hqp hlc hdiscr
        have hA_eq : A q = (rootsModCount P q : ℝ) := by
          rw [hAB, Nat.cast_sum]
          refine Finset.sum_congr rfl fun Q _ ↦ ?_
          have : Fact (Irreducible (Q.1.map (Int.castRingHom ℚ))) :=
            ⟨irreducible_map_rat_of_mem_distinctIrredFactors Q.2⟩
          rw [natCard_heightOneSpectrum_eq_primeIdealNormCount]
        rw [hA_eq, sub_self, zero_mul]
  have hterm_bd : ∀ q ∈ S_bad, |((rootsModCount P q : ℝ) - A q) * w q| ≤
      2 * (d : ℝ) * X * Real.exp (-X) := fun q hq ↦ by
    have hq_mem : q ∈ S.filter fun q : ℕ ↦
        Real.log (q : ℝ) ∈ Set.Ioc (X - Real.log 2) X ∧ q ∣ B := hq
    obtain ⟨hqS, hq_win, _⟩ := Finset.mem_filter.mp hq_mem
    obtain ⟨hqIcc, hqp⟩ := Finset.mem_filter.mp hqS
    have hB_le : (rootsModCount P q : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast (rootsModCount_le_natDegree_of_isPrimitive hP hqp).trans hdeg
    have hA_nn : 0 ≤ A q := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hA_le : A q ≤ (d : ℝ) := by
      have h1 : A q ≤ ∑ Q ∈ (distinctIrredFactors P).attach, (Q.1.natDegree : ℝ) :=
        Finset.sum_le_sum fun Q _ ↦ by
          have : Fact (Irreducible (Q.1.map (Int.castRingHom ℚ))) :=
            ⟨irreducible_map_rat_of_mem_distinctIrredFactors Q.2⟩
          exact Nat.cast_le.mpr ((NumberField.primeIdealNormCount_prime_le_finrank
            (AdjoinRoot (Q.1.map (Int.castRingHom ℚ))) hqp).trans_eq (finrank_adjoinRoot Q.1))
      refine h1.trans ?_
      rw [← Nat.cast_sum, Finset.sum_attach (distinctIrredFactors P) (fun Q ↦ Q.natDegree),
        sum_natDegree_distinctIrredFactors]
      exact_mod_cast (natDegree_squarefreeRadical_le hP_ne).trans hdeg
    have hdiff : |(rootsModCount P q : ℝ) - A q| ≤ (d : ℝ) := by
      have hB_nn : (0 : ℝ) ≤ (rootsModCount P q : ℝ) := Nat.cast_nonneg _
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hlogq : Real.log (q : ℝ) ≤ X := hq_win.2
    have hwin : NumberField.dyadicLogWindow X (Real.log (q : ℝ)) ≤ 2 * Real.exp (-X) :=
      NumberField.dyadicLogWindow_le _ _
    have hw_le : w q ≤ 2 * X * Real.exp (-X) := by
      have hlogq_nn : 0 ≤ Real.log (q : ℝ) :=
        Real.log_nonneg (Nat.one_le_cast.mpr (Finset.mem_Icc.mp hqIcc).1)
      exact (mul_le_mul hlogq hwin (NumberField.dyadicLogWindow_nonneg _ _)
        (by positivity)).trans_eq (by ring)
    rw [abs_mul, abs_of_nonneg (hw_nn q hqS)]
    exact (mul_le_mul hdiff hw_le (hw_nn q hqS) (by positivity)).trans_eq (by ring)
  have hcard_bad : (S_bad.card : ℝ) ≤ 2 * Real.log (B : ℝ) / X :=
    card_badPrimes_dyadicWindow_le hX hB_pos S_bad fun q hq ↦ by
      have hq_mem : q ∈ S.filter fun q : ℕ ↦
          Real.log (q : ℝ) ∈ Set.Ioc (X - Real.log 2) X ∧ q ∣ B := hq
      obtain ⟨hqS, hq_win, hq_dvd⟩ := Finset.mem_filter.mp hq_mem
      exact ⟨(Finset.mem_filter.mp hqS).2, hq_win, hq_dvd⟩
  have hlogB_le : Real.log (B : ℝ) ≤ (C_d + 1) * (d : ℝ) * Real.log ((d : ℝ) * (M : ℝ)) := by
    have hlc_pos : (0 : ℝ) < (P.leadingCoeff.natAbs : ℝ) :=
      Nat.cast_pos.mpr (Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP_ne))
    have hdisc_pos : (0 : ℝ) < ((Polynomial.discr (squarefreeRadical P)).natAbs : ℝ) :=
      Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_squarefreeRadical_ne_zero P))
    have hlc_int : (P.leadingCoeff.natAbs : ℤ) ≤ (M : ℤ) := by
      rw [Int.natCast_natAbs, Polynomial.leadingCoeff]
      exact hcoeff P.natDegree
    have hlc_le_M : (P.leadingCoeff.natAbs : ℝ) ≤ (M : ℝ) := by exact_mod_cast hlc_int
    have hlc_le_dM : (P.leadingCoeff.natAbs : ℝ) ≤ (d : ℝ) * (M : ℝ) :=
      hlc_le_M.trans (le_mul_of_one_le_left (by positivity)
        (by exact_mod_cast (by omega : 1 ≤ d)))
    have hlog_lc : Real.log (P.leadingCoeff.natAbs : ℝ) ≤ Real.log ((d : ℝ) * (M : ℝ)) :=
      Real.log_le_log hlc_pos hlc_le_dM
    have hlog_disc : Real.log ((Polynomial.discr (squarefreeRadical P)).natAbs : ℝ) ≤
        C_d * (d : ℝ) * Real.log ((d : ℝ) * (M : ℝ)) :=
      (Real.log_le_log hdisc_pos (le_max_left _ 1)).trans hdiscr_log
    have hB_cast : (B : ℝ) =
        (P.leadingCoeff.natAbs : ℝ) * ((Polynomial.discr (squarefreeRadical P)).natAbs : ℝ) := by
      simp [B]
    rw [hB_cast, Real.log_mul hlc_pos.ne' hdisc_pos.ne']
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
    have hlog_dM_nn : 0 ≤ Real.log ((d : ℝ) * (M : ℝ)) :=
      Real.log_nonneg (by have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
                          have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
                          nlinarith)
    nlinarith
  have hsum_abs : |∑ q ∈ S, ((rootsModCount P q : ℝ) - A q) * w q| ≤
      (S_bad.card : ℝ) * (2 * (d : ℝ) * X * Real.exp (-X)) := by
    rw [hsum_eq]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum hterm_bd).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
  have hexp_le : Real.exp (-X) ≤ X ^ 2 * Real.exp (-X / 2) := by
    have h1 : Real.exp (-X) ≤ Real.exp (-X / 2) := Real.exp_le_exp.mpr (by linarith)
    have hX2 : 1 ≤ X ^ 2 := by nlinarith
    exact h1.trans (le_mul_of_one_le_left (Real.exp_pos _).le hX2)
  calc |∑ q ∈ S, ((rootsModCount P q : ℝ) - A q) * w q|
      ≤ (S_bad.card : ℝ) * (2 * (d : ℝ) * X * Real.exp (-X)) := hsum_abs
    _ ≤ (2 * Real.log (B : ℝ) / X) * (2 * (d : ℝ) * X * Real.exp (-X)) :=
        mul_le_mul_of_nonneg_right hcard_bad (by positivity)
    _ = 4 * Real.log (B : ℝ) * (d : ℝ) * Real.exp (-X) := by
        have hX0 : X ≠ 0 := by linarith
        field_simp [hX0]; ring
    _ ≤ 4 * ((C_d + 1) * (d : ℝ) * Real.log ((d : ℝ) * (M : ℝ))) * (d : ℝ) * Real.exp (-X) := by
        gcongr
    _ = (4 * (C_d + 1)) * (d : ℝ) ^ 2 * Real.log ((d : ℝ) * (M : ℝ)) * Real.exp (-X) := by ring
    _ ≤ (4 * (C_d + 1)) * (d : ℝ) ^ 2 * Real.log ((d : ℝ) * (M : ℝ)) *
          (X ^ 2 * Real.exp (-X / 2)) := by
        have hlog_dM_nn : 0 ≤ Real.log ((d : ℝ) * (M : ℝ)) :=
          Real.log_nonneg (by have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
                              have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
                              nlinarith)
        gcongr
    _ = (4 * (C_d + 1)) * (d : ℝ) ^ 2 * X ^ 2 * Real.log ((d : ℝ) * (M : ℝ)) *
          Real.exp (-X / 2) := by ring

/-- **Repaired Proposition `pr:number-distinct-factors` (per-factor RH form):** there exists an
absolute constant `C > 0` such that for all `d ≥ 2`, `M ≥ 1`, every primitive polynomial
`P : ℤ[X]` with `P.natDegree ≤ d` and coefficients bounded by `M` in absolute value, if
`NumberField.RiemannHypothesis (AdjoinRoot (Q.map (Int.castRingHom ℚ)))` holds for every
`Q ∈ distinctIrredFactors P`, then for all `X ≥ 1`,
$$\left|\sum_{q \text{ prime}} B_P(q)\log q\, h_X(\log q)
  - |\{\text{distinct irreducible factors of } P\}|\right|
  \le C d^2 X^2 \log(dM)\exp(-X/2).$$ -/
theorem exists_sum_rootsModCount_dyadicWindow_sub_card_distinctIrredFactors_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ (d M : ℕ), 2 ≤ d → 1 ≤ M →
        ∀ (P : ℤ[X]), P.IsPrimitive → P.natDegree ≤ d → (∀ i : ℕ, |P.coeff i| ≤ M) →
          (∀ Q ∈ distinctIrredFactors P,
            ∀ [Fact (Irreducible (Q.map (Int.castRingHom ℚ)))],
              NumberField.RiemannHypothesis (AdjoinRoot (Q.map (Int.castRingHom ℚ)))) →
          ∀ X : ℝ, 1 ≤ X →
            |(∑ q ∈ (Finset.Icc 1 ⌊Real.exp X⌋₊).filter Nat.Prime,
                (rootsModCount P q : ℝ) * Real.log (q : ℝ) *
                  NumberField.dyadicLogWindow X (Real.log (q : ℝ))) -
                ((distinctIrredFactors P).card : ℝ)| ≤
              C * (d : ℝ) ^ 2 * X ^ 2 * Real.log ((d : ℝ) * (M : ℝ)) * Real.exp (-X / 2) := by
  obtain ⟨C_pnt, hCpnt, hpnt⟩ := NumberField.exists_sum_primeIdealNormCount_dyadicWindow_le
  obtain ⟨C_d, hCd, hdiscr_log⟩ := exists_const_log_discr_le
  set C_small : ℝ := 56 * Real.exp 1
  set C_large : ℝ := 4 * (C_d + 1) + C_pnt * (C_d + 2)
  refine ⟨max C_small C_large, lt_of_lt_of_le (by positivity) (le_max_left _ _),
    fun d M hd hM P hP hdeg hcoeff hRH X hX1 ↦ ?_⟩
  have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hM_real : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hdM_ge2 : (2 : ℝ) ≤ (d : ℝ) * (M : ℝ) := by nlinarith
  have hlog_dM_ge : 1 ≤ 2 * Real.log ((d : ℝ) * (M : ℝ)) := by
    linarith [Real.log_two_gt_d9, Real.log_le_log (by positivity) hdM_ge2]
  have hlog_dM_nn : 0 ≤ Real.log ((d : ℝ) * (M : ℝ)) := by linarith
  have hfac_nn : 0 ≤ (d : ℝ) ^ 2 * X ^ 2 * Real.log ((d : ℝ) * (M : ℝ)) * Real.exp (-X / 2) := by
    positivity
  rcases lt_or_ge X 2 with hX2 | hX2
  · refine (distinctFactors_small_X_bound hd hM hP hdeg hX1 hX2).trans ?_
    calc (56 * Real.exp 1) * (d : ℝ) ^ 2 * X ^ 2 * Real.log ((d : ℝ) * (M : ℝ)) *
          Real.exp (-X / 2)
        = C_small * ((d : ℝ) ^ 2 * X ^ 2 * Real.log ((d : ℝ) * (M : ℝ)) * Real.exp (-X / 2)) := by
            dsimp [C_small]; ring
      _ ≤ max C_small C_large *
            ((d : ℝ) ^ 2 * X ^ 2 * Real.log ((d : ℝ) * (M : ℝ)) * Real.exp (-X / 2)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hfac_nn
      _ = max C_small C_large * (d : ℝ) ^ 2 * X ^ 2 * Real.log ((d : ℝ) * (M : ℝ)) *
            Real.exp (-X / 2) := by ring
  · have hP_ne : P ≠ 0 := isPrimitive_ne_zero hP
    obtain ⟨hdiscr_rad, hdiscr_fac⟩ := hdiscr_log P d M hP_ne hd hM hdeg hcoeff
    set S := (Finset.Icc 1 ⌊Real.exp X⌋₊).filter Nat.Prime
    set A : ℕ → ℝ := fun q ↦ ∑ Q ∈ (distinctIrredFactors P).attach,
      have : Fact (Irreducible (Q.1.map (Int.castRingHom ℚ))) :=
        ⟨irreducible_map_rat_of_mem_distinctIrredFactors Q.2⟩
      (NumberField.primeIdealNormCount (AdjoinRoot (Q.1.map (Int.castRingHom ℚ))) q : ℝ)
    set w : ℕ → ℝ := fun q ↦ Real.log (q : ℝ) * NumberField.dyadicLogWindow X (Real.log (q : ℝ))
    have hsplit : (∑ q ∈ S, (rootsModCount P q : ℝ) * w q) -
        ((distinctIrredFactors P).card : ℝ) =
        (∑ q ∈ S, ((rootsModCount P q : ℝ) - A q) * w q) +
          ∑ Q ∈ (distinctIrredFactors P).attach,
            ((∑ q ∈ S,
              have : Fact (Irreducible (Q.1.map (Int.castRingHom ℚ))) :=
                ⟨irreducible_map_rat_of_mem_distinctIrredFactors Q.2⟩
              (NumberField.primeIdealNormCount
                (AdjoinRoot (Q.1.map (Int.castRingHom ℚ))) q : ℝ) * w q) - 1) := by
      have hA_sum : ∑ q ∈ S, A q * w q = ∑ Q ∈ (distinctIrredFactors P).attach, ∑ q ∈ S,
          (have : Fact (Irreducible (Q.1.map (Int.castRingHom ℚ))) :=
            ⟨irreducible_map_rat_of_mem_distinctIrredFactors Q.2⟩
          (NumberField.primeIdealNormCount
            (AdjoinRoot (Q.1.map (Int.castRingHom ℚ))) q : ℝ) * w q) := by
        simp_rw [A, Finset.sum_mul]
        exact Finset.sum_comm
      have hcard_sum : ((distinctIrredFactors P).card : ℝ) =
          ∑ _Q ∈ (distinctIrredFactors P).attach, (1 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_attach]
      rw [Finset.sum_sub_distrib, hcard_sum, ← hA_sum]
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      ring
    have hbad_bd := distinctFactors_large_X_bad_sum_bound hCd hd hM hP hdeg hcoeff hdiscr_rad hX2
    have hgood_bd : ∑ Q ∈ (distinctIrredFactors P).attach,
        |(∑ q ∈ S,
            have : Fact (Irreducible (Q.1.map (Int.castRingHom ℚ))) :=
              ⟨irreducible_map_rat_of_mem_distinctIrredFactors Q.2⟩
            (NumberField.primeIdealNormCount
              (AdjoinRoot (Q.1.map (Int.castRingHom ℚ))) q : ℝ) * w q) - 1| ≤
        (C_pnt * (C_d + 2)) * (d : ℝ) ^ 2 * X ^ 2 * Real.log ((d : ℝ) * (M : ℝ)) *
          Real.exp (-X / 2) := by
      have hterm_Q : ∀ Q ∈ (distinctIrredFactors P).attach,
          |(∑ q ∈ S,
              have : Fact (Irreducible (Q.1.map (Int.castRingHom ℚ))) :=
                ⟨irreducible_map_rat_of_mem_distinctIrredFactors Q.2⟩
              (NumberField.primeIdealNormCount
                (AdjoinRoot (Q.1.map (Int.castRingHom ℚ))) q : ℝ) * w q) - 1| ≤
            C_pnt * (C_d + 2) * (Q.1.natDegree : ℝ) * X ^ 2 * Real.log ((d : ℝ) * (M : ℝ)) *
              Real.exp (-X / 2) := fun Q _ ↦ by
        have : Fact (Irreducible (Q.1.map (Int.castRingHom ℚ))) :=
          ⟨irreducible_map_rat_of_mem_distinctIrredFactors Q.2⟩
        let K := AdjoinRoot (Q.1.map (Int.castRingHom ℚ))
        have hpnt_Q := hpnt K (hRH Q.1 Q.2) X (by linarith)
        have hdiscr_K_pos : 0 < |(NumberField.discr K : ℝ)| :=
          abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K))
        have hlog_max : max (Real.log |(NumberField.discr K : ℝ)|) 1 ≤
            (C_d + 2) * (Q.1.natDegree : ℝ) * Real.log ((d : ℝ) * (M : ℝ)) := by
          have h1 : Real.log |(NumberField.discr K : ℝ)| ≤
              C_d * (Q.1.natDegree : ℝ) * Real.log ((d : ℝ) * (M : ℝ)) :=
            (Real.log_le_log hdiscr_K_pos (le_max_left _ 1)).trans (hdiscr_fac Q.1 Q.2)
          have hQ_deg1 : (1 : ℝ) ≤ (Q.1.natDegree : ℝ) := by
            exact_mod_cast natDegree_pos_of_mem_distinctIrredFactors Q.2
          have hQ_deg0 : (0 : ℝ) ≤ (Q.1.natDegree : ℝ) := zero_le_one.trans hQ_deg1
          have h2 : (1 : ℝ) ≤ 2 * (Q.1.natDegree : ℝ) * Real.log ((d : ℝ) * (M : ℝ)) :=
            hlog_dM_ge.trans (by nlinarith)
          refine max_le (h1.trans ?_) (h2.trans ?_)
          · nlinarith [mul_nonneg hQ_deg0 hlog_dM_nn]
          · nlinarith [mul_nonneg hQ_deg0 hlog_dM_nn]
        have hpnt_Q' : |(∑ q ∈ S,
            have : Fact (Irreducible (Q.1.map (Int.castRingHom ℚ))) :=
              ⟨irreducible_map_rat_of_mem_distinctIrredFactors Q.2⟩
            (NumberField.primeIdealNormCount
              (AdjoinRoot (Q.1.map (Int.castRingHom ℚ))) q : ℝ) * w q) - 1| ≤
            C_pnt * X ^ 2 * max (Real.log |(NumberField.discr K : ℝ)|) 1 * Real.exp (-X / 2) := by
          simpa only [w, ← mul_assoc] using hpnt_Q
        refine hpnt_Q'.trans ?_
        have hmul_nn : 0 ≤ C_pnt * X ^ 2 * Real.exp (-X / 2) := by positivity
        calc C_pnt * X ^ 2 * max (Real.log |(NumberField.discr K : ℝ)|) 1 * Real.exp (-X / 2)
            = max (Real.log |(NumberField.discr K : ℝ)|) 1 * (C_pnt * X ^ 2 * Real.exp (-X / 2)) :=
                by ring
          _ ≤ ((C_d + 2) * (Q.1.natDegree : ℝ) * Real.log ((d : ℝ) * (M : ℝ))) *
                (C_pnt * X ^ 2 * Real.exp (-X / 2)) :=
              mul_le_mul_of_nonneg_right hlog_max hmul_nn
          _ = C_pnt * (C_d + 2) * (Q.1.natDegree : ℝ) * X ^ 2 * Real.log ((d : ℝ) * (M : ℝ)) *
                Real.exp (-X / 2) := by ring
      have hsum_deg : ∑ Q ∈ (distinctIrredFactors P).attach, (Q.1.natDegree : ℝ) ≤ (d : ℝ) := by
        rw [← Nat.cast_sum, Finset.sum_attach (distinctIrredFactors P) (fun Q ↦ Q.natDegree),
          sum_natDegree_distinctIrredFactors]
        exact_mod_cast (natDegree_squarefreeRadical_le hP_ne).trans hdeg
      calc ∑ Q ∈ (distinctIrredFactors P).attach,
            |(∑ q ∈ S,
                have : Fact (Irreducible (Q.1.map (Int.castRingHom ℚ))) :=
                  ⟨irreducible_map_rat_of_mem_distinctIrredFactors Q.2⟩
                (NumberField.primeIdealNormCount
                  (AdjoinRoot (Q.1.map (Int.castRingHom ℚ))) q : ℝ) * w q) - 1|
          ≤ ∑ Q ∈ (distinctIrredFactors P).attach,
              (Q.1.natDegree : ℝ) *
                (C_pnt * (C_d + 2) * X ^ 2 * Real.log ((d : ℝ) * (M : ℝ)) *
                  Real.exp (-X / 2)) := by
            refine Finset.sum_le_sum fun Q hQ ↦ (hterm_Q Q hQ).trans_eq (by ring)
        _ = (∑ Q ∈ (distinctIrredFactors P).attach, (Q.1.natDegree : ℝ)) *
              (C_pnt * (C_d + 2) * X ^ 2 * Real.log ((d : ℝ) * (M : ℝ)) *
                Real.exp (-X / 2)) := (Finset.sum_mul _ _ _).symm
        _ ≤ (d : ℝ) * (C_pnt * (C_d + 2) * X ^ 2 * Real.log ((d : ℝ) * (M : ℝ)) *
              Real.exp (-X / 2)) := mul_le_mul_of_nonneg_right hsum_deg (by positivity)
        _ ≤ (d : ℝ) ^ 2 * (C_pnt * (C_d + 2) * X ^ 2 * Real.log ((d : ℝ) * (M : ℝ)) *
              Real.exp (-X / 2)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            nlinarith
        _ = (C_pnt * (C_d + 2)) * (d : ℝ) ^ 2 * X ^ 2 * Real.log ((d : ℝ) * (M : ℝ)) *
              Real.exp (-X / 2) := by ring
    have htri : |(∑ q ∈ S, (rootsModCount P q : ℝ) * w q) - ((distinctIrredFactors P).card : ℝ)| ≤
        |∑ q ∈ S, ((rootsModCount P q : ℝ) - A q) * w q| +
          ∑ Q ∈ (distinctIrredFactors P).attach,
            |(∑ q ∈ S,
                have : Fact (Irreducible (Q.1.map (Int.castRingHom ℚ))) :=
                  ⟨irreducible_map_rat_of_mem_distinctIrredFactors Q.2⟩
                (NumberField.primeIdealNormCount
                  (AdjoinRoot (Q.1.map (Int.castRingHom ℚ))) q : ℝ) * w q) - 1| := by
      rw [hsplit]
      exact (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
    simpa only [w, ← mul_assoc] using (htri.trans (add_le_add hbad_bd hgood_bd)).trans (by
      calc (4 * (C_d + 1)) * (d : ℝ) ^ 2 * X ^ 2 * Real.log ((d : ℝ) * (M : ℝ)) *
              Real.exp (-X / 2) +
            (C_pnt * (C_d + 2)) * (d : ℝ) ^ 2 * X ^ 2 * Real.log ((d : ℝ) * (M : ℝ)) *
              Real.exp (-X / 2)
          = C_large * ((d : ℝ) ^ 2 * X ^ 2 * Real.log ((d : ℝ) * (M : ℝ)) * Real.exp (-X / 2)) := by
              dsimp [C_large]; ring
        _ ≤ max C_small C_large *
              ((d : ℝ) ^ 2 * X ^ 2 * Real.log ((d : ℝ) * (M : ℝ)) * Real.exp (-X / 2)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hfac_nn
        _ = max C_small C_large * (d : ℝ) ^ 2 * X ^ 2 * Real.log ((d : ℝ) * (M : ℝ)) *
              Real.exp (-X / 2) := by ring)

/-- **Repaired Proposition `pr:number-distinct-factors` (under `DedekindRiemannHypothesis`):**
specialization of `exists_sum_rootsModCount_dyadicWindow_sub_card_distinctIrredFactors_le` assuming
`DedekindRiemannHypothesis`. -/
theorem dedekindRH_sum_rootsModCount_dyadicWindow_sub_card_distinctIrredFactors_le :
    ∃ C : ℝ, 0 < C ∧ (DedekindRiemannHypothesis →
      ∀ (d M : ℕ), 2 ≤ d → 1 ≤ M →
        ∀ (P : ℤ[X]), P.IsPrimitive → P.natDegree ≤ d → (∀ i : ℕ, |P.coeff i| ≤ M) →
          ∀ X : ℝ, 1 ≤ X →
            |(∑ q ∈ (Finset.Icc 1 ⌊Real.exp X⌋₊).filter Nat.Prime,
                (rootsModCount P q : ℝ) * Real.log (q : ℝ) *
                  NumberField.dyadicLogWindow X (Real.log (q : ℝ))) -
                ((distinctIrredFactors P).card : ℝ)| ≤
              C * (d : ℝ) ^ 2 * X ^ 2 * Real.log ((d : ℝ) * (M : ℝ)) * Real.exp (-X / 2)) := by
  obtain ⟨C, hC, hmain⟩ := exists_sum_rootsModCount_dyadicWindow_sub_card_distinctIrredFactors_le
  exact ⟨C, hC, fun hDRH d M hd hM P hP hdeg hcoeff X hX ↦
    hmain d M hd hM P hP hdeg hcoeff
      (fun Q _ _ ↦ hDRH.numberField (AdjoinRoot (Q.map (Int.castRingHom ℚ)))) X hX⟩

end DistinctFactorsMain

/-! ### 3. Erratum Disproof Without `P.IsPrimitive` -/

section ErrataDisproof

/-- **Erratum disproof (`pr:number-distinct-factors`):** without `P.IsPrimitive` (even requiring
`P ≠ 0` and `2 ≤ M`), for every constant `C : ℝ`, there exist `d, M ≥ 2`, a nonzero polynomial
`P : ℤ[X]` with `P.natDegree ≤ d` and `|P.coeff i| ≤ M` whose irreducible factors satisfy RH
vacuously, and `X ≥ 1` where the error bound of `pr:number-distinct-factors` fails (`P = C q` for
a sufficiently large prime `q` and `X = log q`). -/
theorem not_pr_number_distinct_factors_without_isPrimitive :
    ∀ C : ℝ, ∃ (d M : ℕ), 2 ≤ d ∧ 2 ≤ M ∧
      ∃ (P : ℤ[X]), P ≠ 0 ∧ P.natDegree ≤ d ∧ (∀ i : ℕ, |P.coeff i| ≤ M) ∧
        (∀ Q ∈ distinctIrredFactors P,
          ∀ [Fact (Irreducible (Q.map (Int.castRingHom ℚ)))],
            NumberField.RiemannHypothesis (AdjoinRoot (Q.map (Int.castRingHom ℚ)))) ∧
        ∃ X : ℝ, 1 ≤ X ∧
          C * (d : ℝ) ^ 2 * X ^ 2 * Real.log ((d : ℝ) * (M : ℝ)) * Real.exp (-X / 2) <
            |(∑ q ∈ (Finset.Icc 1 ⌊Real.exp X⌋₊).filter Nat.Prime,
                (rootsModCount P q : ℝ) * Real.log (q : ℝ) *
                  NumberField.dyadicLogWindow X (Real.log (q : ℝ))) -
                ((distinctIrredFactors P).card : ℝ)| := by
  intro C
  set K₀ : ℝ := max |C| 1
  have hK₀_ge1 : 1 ≤ K₀ := le_max_right _ _
  obtain ⟨q, hq_ge, hq_prime⟩ :=
    Nat.exists_infinite_primes (Nat.ceil (Real.exp (K₀ * 8 ^ 5 + 1)) + 3)
  have hq3 : 3 ≤ q := by omega
  have hq_exp : Real.exp (K₀ * 8 ^ 5 + 1) ≤ (q : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega :
      Nat.ceil (Real.exp (K₀ * 8 ^ 5 + 1)) ≤ q))
  let P : ℤ[X] := Polynomial.C (q : ℤ)
  have hP_ne : P ≠ 0 := Polynomial.C_ne_zero.mpr (by exact_mod_cast hq_prime.ne_zero)
  have hP_deg : P.natDegree = 0 := Polynomial.natDegree_C (q : ℤ)
  have hdistinct_empty : distinctIrredFactors P = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun Q hQ ↦ by
      have h1 := natDegree_pos_of_mem_distinctIrredFactors hQ
      have h2 := Polynomial.natDegree_le_of_dvd (mem_distinctIrredFactors_spec hQ).2.2.2 hP_ne
      omega
  set X : ℝ := Real.log (q : ℝ)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_prime.pos
  have hX_ge_K : K₀ * 8 ^ 5 + 1 ≤ X := by
    have h1 := Real.log_le_log (Real.exp_pos _) hq_exp
    rwa [Real.log_exp] at h1
  have hX_ge1 : 1 ≤ X := by
    have : 0 ≤ K₀ * 8 ^ 5 := by positivity
    linarith
  refine ⟨2, q, le_rfl, by omega, P, hP_ne, by omega, fun i ↦ ?_, fun Q hQ ↦ by
      rw [hdistinct_empty] at hQ; exact absurd hQ (Finset.notMem_empty _), X, hX_ge1, ?_⟩
  · by_cases hi : i = 0
    · subst hi; simp [P]
    · simp [P, hi]
  · have hfl : ⌊Real.exp X⌋₊ = q := by
      rw [show Real.exp X = (q : ℝ) from Real.exp_log hq_pos, Nat.floor_natCast]
    have hLHS_sum : ∑ p ∈ (Finset.Icc 1 ⌊Real.exp X⌋₊).filter Nat.Prime,
        (rootsModCount P p : ℝ) * Real.log (p : ℝ) *
          NumberField.dyadicLogWindow X (Real.log (p : ℝ)) = 2 * X := by
      rw [hfl, Finset.sum_eq_single q]
      · have : NeZero q := ⟨hq_prime.ne_zero⟩
        have hroots : rootsModCount P q = q := by
          rw [rootsModCount_def, Finset.filter_eq_self.mpr (fun a _ ↦ by simp [P]),
            Finset.card_univ, ZMod.card]
        have hwin : NumberField.dyadicLogWindow X (Real.log (q : ℝ)) = 2 * Real.exp (-X) :=
          NumberField.dyadicLogWindow_of_mem
            ⟨by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)], le_rfl⟩
        rw [hroots, hwin]
        calc (q : ℝ) * X * (2 * Real.exp (-X))
            = 2 * X * ((q : ℝ) * (Real.exp X)⁻¹) := by rw [Real.exp_neg]; ring
          _ = 2 * X * ((q : ℝ) * (q : ℝ)⁻¹) := by rw [Real.exp_log hq_pos]
          _ = 2 * X := by rw [mul_inv_cancel₀ hq_pos.ne', mul_one]
      · intro p hp hpq
        obtain ⟨hpIcc, hpp⟩ := Finset.mem_filter.mp hp
        have : NeZero p := ⟨hpp.ne_zero⟩
        have hnot_dvd : ¬ (p : ℤ) ∣ (q : ℤ) := fun hdvd ↦ by
          have hp_dvd_q : p ∣ q := Int.natCast_dvd.mp hdvd
          rcases hq_prime.eq_one_or_self_of_dvd p hp_dvd_q with h1 | hpeq
          · exact hpp.ne_one h1
          · exact hpq hpeq
        have hroots0 : rootsModCount P p = 0 := by
          rw [rootsModCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro a _
          dsimp only [P]
          rw [Polynomial.map_C, Polynomial.eval_C, Int.coe_castRingHom,
            ZMod.intCast_zmod_eq_zero_iff_dvd]
          exact hnot_dvd
        rw [hroots0, Nat.cast_zero, zero_mul, zero_mul]
      · intro hq_not
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq_prime.one_lt.le, le_rfl⟩,
          hq_prime⟩) hq_not
    rw [hLHS_sum, hdistinct_empty, Finset.card_empty, Nat.cast_zero, sub_zero,
      abs_of_nonneg (by positivity)]
    have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hlog_2q : Real.log ((2 : ℝ) * (q : ℝ)) ≤ 2 * X := by
      rw [Real.log_mul (by norm_num) hq_pos.ne']
      linarith
    have hexp_half : (X / 8) ^ 4 ≤ Real.exp (X / 2) := by
      have h1 : X / 8 ≤ Real.exp (X / 8) := by linarith [Real.add_one_le_exp (X / 8)]
      calc (X / 8) ^ 4
          ≤ (Real.exp (X / 8)) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
        _ = Real.exp (X / 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hexp_neg_le : Real.exp (-X / 2) ≤ 8 ^ 4 / X ^ 4 := by
      rw [show -X / 2 = -(X / 2) by ring, Real.exp_neg,
        show (8 : ℝ) ^ 4 / X ^ 4 = ((X / 8) ^ 4)⁻¹ by field_simp]
      exact inv_anti₀ (by positivity) hexp_half
    have hRHS_le : C * ((2 : ℕ) : ℝ) ^ 2 * X ^ 2 * Real.log (((2 : ℕ) : ℝ) * (q : ℝ)) *
        Real.exp (-X / 2) ≤ K₀ * 8 ^ 5 / X := by
      have hC_le : C ≤ K₀ := (le_abs_self C).trans (le_max_left _ _)
      have hlog_2q_nn : 0 ≤ Real.log ((2 : ℝ) * (q : ℝ)) :=
        Real.log_nonneg (by linarith [show (3 : ℝ) ≤ (q : ℝ) from by exact_mod_cast hq3])
      calc C * ((2 : ℕ) : ℝ) ^ 2 * X ^ 2 * Real.log (((2 : ℕ) : ℝ) * (q : ℝ)) * Real.exp (-X / 2)
          ≤ K₀ * 4 * X ^ 2 * (2 * X) * (8 ^ 4 / X ^ 4) := by
            push_cast
            gcongr
            norm_num
        _ = K₀ * 8 ^ 5 / X := by field_simp [show X ≠ 0 by linarith]; ring
    have hRHS_lt1 : K₀ * 8 ^ 5 / X < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    linarith

end ErrataDisproof

/-! ### 4. Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuityWitness

private lemma irreducible_X_sq_add_one_rat :
    Irreducible (((Polynomial.X ^ 2 + 1 : ℤ[X])).map (Int.castRingHom ℚ)) := by
  have hne : ((Polynomial.X ^ 2 + 1 : ℤ[X])).map (Int.castRingHom ℚ) ≠ 0 := by
    intro h0
    have := congrArg (fun f : ℚ[X] ↦ f.eval 0) h0
    norm_num at this
  have hdeg : (((Polynomial.X ^ 2 + 1 : ℤ[X])).map (Int.castRingHom ℚ)).natDegree = 2 := by
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
    compute_degree!
  refine ⟨fun hu ↦ by
      have := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega, fun a b hab ↦ ?_⟩
  have ha0 : a ≠ 0 := fun h ↦ hne (by rw [hab, h, zero_mul])
  have hb0 : b ≠ 0 := fun h ↦ hne (by rw [hab, h, mul_zero])
  have hsum : a.natDegree + b.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hdeg]
  by_contra hnot
  rcases not_or.mp hnot with ⟨hna, hnb⟩
  have ha_pos : 0 < a.natDegree := Nat.pos_of_ne_zero fun ha_deg0 ↦ by
    obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp ha_deg0
    exact hna (Polynomial.isUnit_C.mpr (Ne.isUnit (by simpa using ha0)))
  have hb_pos : 0 < b.natDegree := Nat.pos_of_ne_zero fun hb_deg0 ↦ by
    obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hb_deg0
    exact hnb (Polynomial.isUnit_C.mpr (Ne.isUnit (by simpa using hb0)))
  have ha1 : a.natDegree = 1 := by omega
  obtain ⟨r, hr⟩ := Polynomial.exists_root_of_degree_eq_one (Polynomial.degree_eq_iff_natDegree_eq
    ha0 |>.mpr ha1)
  have hev : (a * b).eval r = 0 := by rw [Polynomial.eval_mul, hr, zero_mul]
  rw [← hab] at hev
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
    Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at hev
  nlinarith [sq_nonneg r]

/-- Joint intended-domain non-vacuity witness for
`exists_sum_rootsModCount_dyadicWindow_sub_card_distinctIrredFactors_le`: at `P = X ^ 2 + 1`,
`d = 2`, `M = 1`, and `X = 2`, `P` is primitive of degree `2`, has coefficients bounded by `1`,
has `(distinctIrredFactors P).card = 1`, and satisfies the error bound under
`DedekindRiemannHypothesis`. -/
theorem distinctFactors_intended_domain_witness :
    (Polynomial.X ^ 2 + 1 : ℤ[X]).IsPrimitive ∧
      (Polynomial.X ^ 2 + 1 : ℤ[X]).natDegree ≤ 2 ∧
      (∀ i : ℕ, |(Polynomial.X ^ 2 + 1 : ℤ[X]).coeff i| ≤ (1 : ℕ)) ∧
      (distinctIrredFactors (Polynomial.X ^ 2 + 1 : ℤ[X])).card = 1 ∧
      (1 : ℝ) ≤ 2 ∧
      ∃ C : ℝ, 0 < C ∧ (DedekindRiemannHypothesis →
        |(∑ q ∈ (Finset.Icc 1 ⌊Real.exp 2⌋₊).filter Nat.Prime,
            (rootsModCount (Polynomial.X ^ 2 + 1 : ℤ[X]) q : ℝ) * Real.log (q : ℝ) *
              NumberField.dyadicLogWindow 2 (Real.log (q : ℝ))) -
            ((distinctIrredFactors (Polynomial.X ^ 2 + 1 : ℤ[X])).card : ℝ)| ≤
          C * (2 : ℝ) ^ 2 * (2 : ℝ) ^ 2 * Real.log ((2 : ℝ) * (1 : ℝ)) *
            Real.exp (-(2 : ℝ) / 2)) := by
  let P : ℤ[X] := Polynomial.X ^ 2 + 1
  have hP_monic : P.Monic := by
    dsimp [P]
    monicity!
  have hP_prim : P.IsPrimitive := hP_monic.isPrimitive
  have hP_deg : P.natDegree ≤ 2 := by
    dsimp [P]
    compute_degree!
  have hP_coeff : ∀ i : ℕ, |P.coeff i| ≤ (1 : ℕ) := fun i ↦ by
    dsimp [P]
    rcases i with _ | _ | _ | i <;> simp [Polynomial.coeff_one]
  have hP_irr : Irreducible P :=
    (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hP_prim).mpr
      irreducible_X_sq_add_one_rat
  have hcard1 : (distinctIrredFactors P).card = 1 := by
    have hP_ne : P ≠ 0 := isPrimitive_ne_zero hP_prim
    have hnf := UniqueFactorizationMonoid.normalizedFactors_irreducible hP_irr
    have hnorm_deg : 0 < (normalize P).natDegree := by
      have hdvd : P ∣ normalize P := Associated.dvd (associated_normalize P)
      have hP_deg_eq : P.natDegree = 2 := by
        dsimp [P]
        compute_degree!
      have hle := Polynomial.natDegree_le_of_dvd hdvd (mt normalize_eq_zero.mp hP_ne)
      omega
    rw [distinctIrredFactors_def, hnf, Multiset.toFinset_singleton, Finset.filter_singleton]
    simp [hnorm_deg]
  obtain ⟨C, hC, hmain⟩ :=
    dedekindRH_sum_rootsModCount_dyadicWindow_sub_card_distinctIrredFactors_le
  refine ⟨hP_prim, hP_deg, hP_coeff, hcard1, by norm_num, C, hC, fun hDRH ↦ ?_⟩
  simpa using hmain hDRH 2 1 le_rfl le_rfl P hP_prim hP_deg hP_coeff 2 (by norm_num)

end NonVacuityWitness

end Papers.arxiv_2511_04240
