module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. P. Starovoitov, I. V. Kruglikov, T. M.
   Osnach, "Consistent rational approximations of power series, trigonometric series and series
   of Chebyshev polynomials", arXiv:2507.15672v1, https://arxiv.org/abs/2507.15672v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15672.TrigonometricHermiteJacobiResidual

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Trigonometric Hermite–Jacobi Non-Coincidence and Theorem 4

Part 2 of Theorem 4 and the combined main theorem of Section 2.3 of Starovoitov,
Kruglikov, and Osnach (`arXiv:2507.15672`), proved under standard Lean axioms.

Shows that for `mVec ≠ 0` and `0 < λ_0 < ... < λ_{k-1}` and all sufficiently large `n ≥ n₀`,
no solution `(P', Q')` to the linear trigonometric Hermite–Padé Problem `A^t` agrees with
`(trigMLNumPoly, trigMLDenPoly)` as rational functions across all `j : Fin k`
(`trigML_hermitePade_ne_hermiteJacobi`, `theorem_t8`).

## Main declarations

* `trigML_hermitePade_ne_hermiteJacobi`: strict non-coincidence of trigonometric Hermite–Jacobi
  and Hermite–Padé approximations for `G_{k,\gamma}` when `mVec ≠ 0` and `0 < λ_0 < ... < λ_{k-1}`.
* `theorem_t8`: combined formalization of Theorem 4.
-/

public section

open Filter Polynomial PowerSeries
open scoped BigOperators ComplexConjugate LaurentPolynomial

namespace Papers.arxiv_2507_15672

/-! ### Section 6: Polynomial Shifts, Coprimality, Non-Coincidence, and Theorem 4 -/

section NonCoincidenceAndTheorem8

private noncomputable def shiftPoly (d : ℕ) (R : ℂ[T;T⁻¹]) : ℂ[X] :=
  ∑ i ∈ Finset.range (2 * d + 1), Polynomial.C (R.coeff ((i : ℤ) - d)) * Polynomial.X ^ i

private lemma natDegree_shiftPoly_le (d : ℕ) (R : ℂ[T;T⁻¹]) :
    (shiftPoly d R).natDegree ≤ 2 * d :=
  natDegree_sum_C_mul_X_pow_le (2 * d) _

private lemma coeff_shiftPoly (d : ℕ) (R : ℂ[T;T⁻¹]) (i : ℕ) :
    (shiftPoly d R).coeff i = if i ≤ 2 * d then R.coeff ((i : ℤ) - d) else 0 := by
  rw [shiftPoly, coeff_sum_C_mul_X_pow]; simp only [Nat.lt_succ_iff]

private lemma shiftPoly_eq_zero_iff {d : ℕ} {R : ℂ[T;T⁻¹]} (hR : TrigDegLE R d) :
    shiftPoly d R = 0 ↔ R = 0 := by
  constructor
  · intro h0; ext p
    by_cases hp : |p| ≤ (d : ℤ)
    · have hp' := abs_le.mp hp
      have hc := congrArg (fun q : ℂ[X] ↦ q.coeff (p + d).toNat) h0
      rw [coeff_shiftPoly, ite_eq_left_iff.mpr (by omega), Polynomial.coeff_zero,
        show ((p + d).toNat : ℤ) - d = p by omega] at hc
      exact hc
    · exact (trigDegLE_iff _ _).mp hR p (not_le.mp hp)
  · rintro rfl; ext i; rw [coeff_shiftPoly]; simp

private lemma eval_shiftPoly (d : ℕ) {R : ℂ[T;T⁻¹]} (hR : TrigDegLE R d) (x : ℝ) :
    (shiftPoly d R).eval (Complex.exp ((x : ℂ) * Complex.I)) =
      Complex.exp ((d : ℂ) * (x : ℂ) * Complex.I) * evalTrig R x := by
  rw [shiftPoly, Polynomial.eval_finsetSum, evalTrig_eq_sum_Icc hR x, Finset.mul_sum]
  refine Finset.sum_bij (fun i _ ↦ (i : ℤ) - d)
    (fun i hi ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hi; omega))
    (fun i₁ _ i₂ _ h ↦ by omega)
    (fun p hp ↦ ⟨(p + d).toNat, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hp; omega),
      by rw [Finset.mem_Icc] at hp; omega⟩)
    (fun i _ ↦ ?_)
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    ← Complex.exp_nat_mul]
  symm; rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring

private lemma poly_eq_zero_of_eval_exp_eq_zero {A P : ℂ[X]} (hA : A ≠ 0)
    (h : ∀ x : ℝ, A.eval (Complex.exp ((x : ℂ) * Complex.I)) ≠ 0 →
      P.eval (Complex.exp ((x : ℂ) * Complex.I)) = 0) : P = 0 := by
  by_contra hP
  let z : ℕ → ℂ := fun r ↦ Complex.exp (((1 / ((r + 2 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I)
  have hz_inj : Function.Injective z := by
    have him : ∀ r : ℕ, (z r).im = Real.sin (1 / ((r + 2 : ℕ) : ℝ)) := fun r ↦ by
      dsimp [z]; rw [Complex.exp_ofReal_mul_I_im]
    have hmem : ∀ r : ℕ, (1 / ((r + 2 : ℕ) : ℝ)) ∈
        Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := fun r ↦ by
      have hpos : (0 : ℝ) < 1 / ((r + 2 : ℕ) : ℝ) := by positivity
      have hle1 : 1 / ((r + 2 : ℕ) : ℝ) ≤ 1 :=
        div_le_one_of_le₀ (by norm_cast; omega) (by positivity)
      exact ⟨by linarith [Real.two_le_pi], hle1.trans (by linarith [Real.two_le_pi])⟩
    intro r₁ r₂ heq; by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hfrac : (1 / ((r₂ + 2 : ℕ) : ℝ)) < (1 / ((r₁ + 2 : ℕ) : ℝ)) :=
        one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.add_lt_add_right hlt 2)
      have hsin := Real.strictMonoOn_sin (hmem r₂) (hmem r₁) hfrac
      rw [← him r₂, ← him r₁, heq] at hsin; exact lt_irrefl _ hsin
    · have hfrac : (1 / ((r₁ + 2 : ℕ) : ℝ)) < (1 / ((r₂ + 2 : ℕ) : ℝ)) :=
        one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.add_lt_add_right hlt 2)
      have hsin := Real.strictMonoOn_sin (hmem r₁) (hmem r₂) hfrac
      rw [← him r₁, ← him r₂, heq] at hsin; exact lt_irrefl _ hsin
  let S : Finset ℂ := A.roots.toFinset ∪ P.roots.toFinset
  have hnot_sub : ¬ (Finset.range (S.card + 1)).image z ⊆ S := fun hsub ↦ by
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hz_inj, Finset.card_range] at hcard; omega
  obtain ⟨w, hw_im, hwS⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hw_im
  have hAr : A.eval (z r) ≠ 0 := fun h0 ↦
    hwS (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hA).mpr h0)))
  exact hwS (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr
    ((Polynomial.mem_roots hP).mpr (h (1 / ((r + 2 : ℕ) : ℝ)) hAr))))

private noncomputable def revPoly (d : ℕ) (P : ℂ[X]) : ℂ[X] :=
  ∑ i ∈ Finset.range (d + 1), Polynomial.C (P.coeff i) * Polynomial.X ^ (d - i)

private lemma natDegree_revPoly_le (d : ℕ) (P : ℂ[X]) : (revPoly d P).natDegree ≤ d := by
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  exact ⟨Nat.zero_le _, fun i _ ↦ (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le d i)⟩

private lemma coeff_revPoly_zero (d : ℕ) (P : ℂ[X]) : (revPoly d P).coeff 0 = P.coeff d := by
  rw [revPoly, Polynomial.finsetSum_coeff, Finset.sum_eq_single d]
  · simp
  · intro i hi hne; rw [Finset.mem_range] at hi
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr (by omega)]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) h

private lemma coeff_revPoly_top (d : ℕ) (P : ℂ[X]) : (revPoly d P).coeff d = P.coeff 0 := by
  rw [revPoly, Polynomial.finsetSum_coeff, Finset.sum_eq_single 0]
  · simp
  · intro i hi hne; rw [Finset.mem_range] at hi
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr (by omega)]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos d)) h

private lemma eval_revPoly {d : ℕ} {P : ℂ[X]} (hP : P.natDegree ≤ d) {z : ℂ} (hz : z ≠ 0) :
    (revPoly d P).eval z = z ^ d * P.eval z⁻¹ := by
  have hsum := Polynomial.as_sum_range_C_mul_X_pow' P (hP.trans_lt (Nat.lt_succ_self d))
  conv_rhs => rw [hsum, Polynomial.eval_finsetSum, Finset.mul_sum]
  rw [revPoly, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    inv_pow]
  rw [show z ^ d * (P.coeff i * (z ^ i)⁻¹) = P.coeff i * (z ^ d * (z ^ i)⁻¹) by ring]
  congr 1
  symm
  rw [mul_inv_eq_iff_eq_mul₀ (pow_ne_zero i hz), ← pow_add,
    Nat.sub_add_cancel (Nat.lt_succ_iff.mp hi)]

private lemma eval_revPoly_exp_ofReal {d : ℕ} {P : ℝ[X]} (hP : P.natDegree ≤ d) (x : ℝ) :
    (revPoly d (P.map Complex.ofRealHom)).eval (Complex.exp ((x : ℂ) * Complex.I)) =
      Complex.exp ((d : ℂ) * (x : ℂ) * Complex.I) *
        starRingEnd ℂ ((P.map Complex.ofRealHom).eval (Complex.exp ((x : ℂ) * Complex.I))) := by
  have hz : Complex.exp ((x : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hinv : (Complex.exp ((x : ℂ) * Complex.I))⁻¹ =
      starRingEnd ℂ (Complex.exp ((x : ℂ) * Complex.I)) := by
    rw [← Complex.exp_neg, ← Complex.exp_conj]; simp [Complex.conj_ofReal]
  have hconj : (P.map Complex.ofRealHom).eval
      (starRingEnd ℂ (Complex.exp ((x : ℂ) * Complex.I))) =
      starRingEnd ℂ ((P.map Complex.ofRealHom).eval (Complex.exp ((x : ℂ) * Complex.I))) := by
    have hsum := Polynomial.as_sum_range_C_mul_X_pow' P (hP.trans_lt (Nat.lt_succ_self d))
    conv_lhs => rw [hsum, Polynomial.eval_map, Polynomial.eval₂_finsetSum]
    conv_rhs => rw [hsum, Polynomial.eval_map, Polynomial.eval₂_finsetSum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Complex.conj_ofReal]
  rw [eval_revPoly (P.natDegree_map_le.trans hP) hz, hinv, hconj, ← Complex.exp_nat_mul]
  congr 2; ring

private lemma shiftPoly_trigMLDenPoly (γ : ℝ) (n : ℕ) {k : ℕ} (lam : Fin k → ℝ)
    (mVec : Fin k → ℕ) :
    shiftPoly (PowerSeries.multiIndexOrder mVec)
        (ofRealTrigPoly (trigMLDenPoly γ n lam mVec)) =
      aptekarevDenPoly γ n lam mVec *
        revPoly (PowerSeries.multiIndexOrder mVec) (aptekarevDenPoly γ n lam mVec) := by
  rw [← sub_eq_zero]
  refine poly_eq_zero_of_eval_exp_eq_zero one_ne_zero fun x _ ↦ ?_
  rw [Polynomial.eval_sub, eval_shiftPoly _ (trigDegLE_ofRealTrigPoly _),
    evalTrig_ofRealTrigPoly, trigMLDenPoly_eval_complex_eq, Polynomial.eval_mul,
    aptekarevDenPoly_def, eval_revPoly_exp_ofReal (natDegree_aptekarevDenPolyReal_le γ n lam mVec)]
  ring

private lemma shiftPoly_trigMLNumPoly {γ : ℝ} {n : ℕ} {k : ℕ} (lam : Fin k → ℝ)
    {mVec : Fin k → ℕ} (hn : ∀ i : Fin k, mVec i ≤ n) (j : Fin k) :
    (2 : ℂ) • shiftPoly (PowerSeries.hermiteNumDeg n mVec j)
        (ofRealTrigPoly (trigMLNumPoly γ n lam mVec j)) =
      aptekarevNumPoly γ n lam mVec j *
          (Polynomial.X ^ (PowerSeries.hermiteNumDeg n mVec j - PowerSeries.multiIndexOrder mVec) *
            revPoly (PowerSeries.multiIndexOrder mVec) (aptekarevDenPoly γ n lam mVec)) +
        revPoly (PowerSeries.hermiteNumDeg n mVec j) (aptekarevNumPoly γ n lam mVec j) *
          aptekarevDenPoly γ n lam mVec := by
  rw [← sub_eq_zero]
  refine poly_eq_zero_of_eval_exp_eq_zero one_ne_zero fun x _ ↦ ?_
  set m := PowerSeries.multiIndexOrder mVec
  set nj := PowerSeries.hermiteNumDeg n mVec j
  have hmnj : m ≤ nj := PowerSeries.multiIndexOrder_le_hermiteNumDeg hn j
  rw [Polynomial.eval_sub, Polynomial.eval_smul, smul_eq_mul,
    eval_shiftPoly _ (trigDegLE_ofRealTrigPoly _), evalTrig_ofRealTrigPoly,
    trigMLNumPoly_eval_eq hn j x]
  have htwo : (2 : ℂ) *
      (((aptekarevNumPoly γ n lam mVec j).eval (Complex.exp ((x : ℂ) * Complex.I)) *
        starRingEnd ℂ ((aptekarevDenPoly γ n lam mVec).eval
          (Complex.exp ((x : ℂ) * Complex.I)))).re : ℂ) =
      (aptekarevNumPoly γ n lam mVec j).eval (Complex.exp ((x : ℂ) * Complex.I)) *
        starRingEnd ℂ ((aptekarevDenPoly γ n lam mVec).eval
          (Complex.exp ((x : ℂ) * Complex.I))) +
      starRingEnd ℂ ((aptekarevNumPoly γ n lam mVec j).eval
        (Complex.exp ((x : ℂ) * Complex.I))) *
        (aptekarevDenPoly γ n lam mVec).eval (Complex.exp ((x : ℂ) * Complex.I)) := by
    have hc := (Complex.add_conj
      ((aptekarevNumPoly γ n lam mVec j).eval (Complex.exp ((x : ℂ) * Complex.I)) *
        starRingEnd ℂ ((aptekarevDenPoly γ n lam mVec).eval
          (Complex.exp ((x : ℂ) * Complex.I))))).symm
    push_cast at hc; simpa [map_mul, Complex.conj_conj, mul_comm (2 : ℂ)] using hc
  rw [mul_left_comm, htwo, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, aptekarevNumPoly_def,
    aptekarevDenPoly_def, eval_revPoly_exp_ofReal (natDegree_aptekarevDenPolyReal_le γ n lam mVec),
    eval_revPoly_exp_ofReal (natDegree_aptekarevNumPolyReal_le γ n lam mVec j),
    ← Complex.exp_nat_mul]
  have hexp_sum : Complex.exp (((nj - m : ℕ) : ℂ) * ((x : ℂ) * Complex.I)) *
      Complex.exp ((m : ℂ) * (x : ℂ) * Complex.I) =
      Complex.exp ((nj : ℂ) * (x : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast [hmnj]; ring
  dsimp only [m, nj] at hexp_sum ⊢
  rw [sub_eq_zero, ← hexp_sum]; ring

private lemma exists_bezout_gcd_fin_poly {SQ : ℂ[X]} (hSQ : SQ ≠ 0) {k : ℕ}
    (SP : Fin k → ℂ[X]) (SQ' : ℂ[X]) (hdiv : ∀ j : Fin k, SQ ∣ SP j * SQ') :
    ∃ G : ℂ[X], G ≠ 0 ∧ G ∣ SQ ∧ (∀ j : Fin k, G ∣ SP j) ∧ SQ ∣ G * SQ' := by
  classical
  have hind : ∀ t : Finset (Fin k),
      ∃ G : ℂ[X], G ≠ 0 ∧ G ∣ SQ ∧ (∀ j ∈ t, G ∣ SP j) ∧ SQ ∣ G * SQ' := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      exact ⟨SQ, hSQ, dvd_rfl, fun _ h ↦ absurd h (Finset.notMem_empty _), ⟨SQ', rfl⟩⟩
    | @insert a t hat ih =>
      rcases ih with ⟨G₀, hG₀_ne, hG₀Q, hG₀P, hG₀_div⟩
      let G₁ := EuclideanDomain.gcd G₀ (SP a)
      refine ⟨G₁, fun hg0 ↦ hG₀_ne (EuclideanDomain.gcd_eq_zero_iff.mp hg0).1,
        (EuclideanDomain.gcd_dvd_left G₀ (SP a)).trans hG₀Q, fun j hj ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp hj with rfl | hj_t
        · exact EuclideanDomain.gcd_dvd_right G₀ (SP j)
        · exact (EuclideanDomain.gcd_dvd_left G₀ (SP a)).trans (hG₀P j hj_t)
      · have hbez := EuclideanDomain.gcd_eq_gcd_ab G₀ (SP a)
        have hmul : G₁ * SQ' =
            (G₀ * SQ') * EuclideanDomain.gcdA G₀ (SP a) +
            (SP a * SQ') * EuclideanDomain.gcdB G₀ (SP a) := by
          calc G₁ * SQ' = (G₀ * EuclideanDomain.gcdA G₀ (SP a) +
                SP a * EuclideanDomain.gcdB G₀ (SP a)) * SQ' := by rw [← hbez]
            _ = _ := by ring
        rw [hmul]
        exact dvd_add (dvd_mul_of_dvd_left hG₀_div _) (dvd_mul_of_dvd_left (hdiv a) _)
  simpa using hind Finset.univ

private lemma shiftPoly_trigML_no_common_root {γ : ℝ} (hγ : NonNegIntFree γ) (n : ℕ) {k : ℕ}
    {lam : Fin k → ℝ} (hlam : ∀ p, lam p ≠ 0) (hinj : Function.Injective lam)
    {mVec : Fin k → ℕ} (hn : ∀ i : Fin k, mVec i ≤ n)
    (hQ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, (aptekarevDenPoly γ n lam mVec).eval z ≠ 0)
    (ζ : ℂ) :
    ¬ ((shiftPoly (PowerSeries.multiIndexOrder mVec)
          (ofRealTrigPoly (trigMLDenPoly γ n lam mVec))).eval ζ = 0 ∧
        ∀ j : Fin k, (shiftPoly (PowerSeries.hermiteNumDeg n mVec j)
          (ofRealTrigPoly (trigMLNumPoly γ n lam mVec j))).eval ζ = 0) := by
  rintro ⟨hSQ, hSP⟩
  set m := PowerSeries.multiIndexOrder mVec
  set Q_C := aptekarevDenPoly γ n lam mVec
  set P_C := aptekarevNumPoly γ n lam mVec
  have hmi1 : ∀ i : Fin k, mVec i ≤ n + 1 := fun i ↦ (hn i).trans (Nat.le_succ n)
  rw [shiftPoly_trigMLDenPoly, Polynomial.eval_mul] at hSQ
  have hbm_ne : Q_C.coeff m ≠ 0 := by
    dsimp [Q_C, m]
    rw [aptekarevDenPoly_def, Polynomial.coeff_map, Complex.ofRealHom_eq_coe,
      Complex.ofReal_eq_zero]
    rw [← natDegree_aptekarevDenPolyReal hγ n hlam mVec]
    exact Polynomial.leadingCoeff_ne_zero.mpr fun h0 ↦ zero_ne_one (by
      have h1 := eval_zero_aptekarevDenPolyReal γ n lam mVec; rwa [h0, Polynomial.eval_zero] at h1)
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    rw [eval_zero_aptekarevDenPoly, one_mul, ← Polynomial.coeff_zero_eq_eval_zero,
      coeff_revPoly_zero] at hSQ
    exact hbm_ne hSQ
  have hSP2 : ∀ j : Fin k,
      (P_C j).eval ζ * (ζ ^ (PowerSeries.hermiteNumDeg n mVec j - m) *
          (revPoly m Q_C).eval ζ) +
        (revPoly (PowerSeries.hermiteNumDeg n mVec j) (P_C j)).eval ζ * Q_C.eval ζ = 0 := fun j ↦ by
    have he := congrArg (Polynomial.eval ζ) (shiftPoly_trigMLNumPoly (γ := γ) lam hn j)
    rw [Polynomial.eval_smul, smul_eq_mul, hSP j, mul_zero, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X] at he
    simpa [P_C, Q_C, m] using he.symm
  rcases mul_eq_zero.mp hSQ with hQζ | hrevζ
  · have hnorm_gt : 1 < ‖ζ‖ := by
      by_contra hle
      exact hQ ζ (by simpa [Metric.mem_closedBall, dist_zero_right] using not_lt.mp hle) hQζ
    have hinv_ball : ζ⁻¹ ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_inv]
      exact (inv_lt_one_of_one_lt₀ hnorm_gt).le
    have hrev_ne : (revPoly m Q_C).eval ζ ≠ 0 := by
      rw [eval_revPoly (natDegree_aptekarevDenPoly_le γ n lam mVec) hζ0]
      exact mul_ne_zero (pow_ne_zero m hζ0) (hQ ζ⁻¹ hinv_ball)
    refine aptekarevDenPoly_numPoly_no_common_root hγ n hinj hlam mVec hmi1 ζ ⟨hQζ, fun j ↦ ?_⟩
    have hj := hSP2 j
    rw [hQζ, mul_zero, add_zero] at hj
    exact (mul_eq_zero.mp hj).resolve_right (mul_ne_zero (pow_ne_zero _ hζ0) hrev_ne)
  · have hQinv : Q_C.eval ζ⁻¹ = 0 := by
      rw [eval_revPoly (natDegree_aptekarevDenPoly_le γ n lam mVec) hζ0] at hrevζ
      exact (mul_eq_zero.mp hrevζ).resolve_left (pow_ne_zero m hζ0)
    have hnorm_gt : 1 < ‖ζ⁻¹‖ := by
      by_contra hle
      exact hQ ζ⁻¹ (by simpa [Metric.mem_closedBall, dist_zero_right] using not_lt.mp hle) hQinv
    have hζ_ball : ζ ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      rw [norm_inv] at hnorm_gt
      have hmul := mul_lt_mul_of_pos_right hnorm_gt (norm_pos_iff.mpr hζ0)
      rw [one_mul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hζ0)] at hmul
      exact hmul.le
    have hQζ_ne : Q_C.eval ζ ≠ 0 := hQ ζ hζ_ball
    refine aptekarevDenPoly_numPoly_no_common_root hγ n hinj hlam mVec hmi1 ζ⁻¹ ⟨hQinv, fun j ↦ ?_⟩
    have hj := hSP2 j
    rw [hrevζ, mul_zero, mul_zero, zero_add] at hj
    have hrevP := (mul_eq_zero.mp hj).resolve_right hQζ_ne
    rw [eval_revPoly (natDegree_aptekarevNumPoly_le γ n lam mVec j) hζ0] at hrevP
    exact (mul_eq_zero.mp hrevP).resolve_left (pow_ne_zero _ hζ0)

/-- **Theorem 4, Part 2 (Strict non-coincidence)**:
when `mVec ≠ 0`, `0 < λ_0 < ... < λ_{k-1}`, `∀ i, mVec i ≤ n`, `0 < n + γ`, and `Q_m ≠ 0` on
`closedBall 0 1`, NO solution `(P', Q')` to Problem `A^t` agrees with
`(trigMLNumPoly, trigMLDenPoly)` as rational functions across all `j : Fin k`. -/
theorem trigML_hermitePade_ne_hermiteJacobi {γ : ℝ} (hγ : NonNegIntFree γ) {n : ℕ}
    (hnγ : 0 < (n : ℝ) + γ) {k : ℕ} {lam : Fin k → ℝ} (hlam_pos : ∀ p, 0 < lam p)
    (hlam_mono : StrictMono lam) {mVec : Fin k → ℕ} (hm0 : mVec ≠ 0)
    (hn : ∀ i : Fin k, mVec i ≤ n)
    (hQ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, (aptekarevDenPoly γ n lam mVec).eval z ≠ 0)
    {P' : Fin k → ℂ[T;T⁻¹]} {Q' : ℂ[T;T⁻¹]}
    (hPQ' : IsTrigHermitePadeApprox (fun j ↦ (systemGSeries γ lam j).fourierCoeff) n mVec P' Q') :
    ∃ (j : Fin k) (x : ℝ), evalTrig Q' x ≠ 0 ∧
      evalTrig (P' j) x / evalTrig Q' x ≠
        ((trigMLNumPoly γ n lam mVec j).eval x / (trigMLDenPoly γ n lam mVec).eval x : ℂ) := by
  by_contra hnot; push Not at hnot
  set m := PowerSeries.multiIndexOrder mVec
  set Q_trig := ofRealTrigPoly (trigMLDenPoly γ n lam mVec)
  set P_trig := fun j ↦ ofRealTrigPoly (trigMLNumPoly γ n lam mVec j)
  set SQ := shiftPoly m Q_trig
  set SP := fun j ↦ shiftPoly (PowerSeries.hermiteNumDeg n mVec j) (P_trig j)
  set SQ' := shiftPoly m Q'
  set SP' := fun j ↦ shiftPoly (PowerSeries.hermiteNumDeg n mVec j) (P' j)
  have hQ_pos : ∀ x : ℝ, (trigMLDenPoly γ n lam mVec).eval x ≠ 0 := fun x ↦
    (trigMLDenPoly_eval_pos_of_ne_zero (hQ _ (by
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_exp_ofReal_mul_I]))).ne'
  rcases (isTrigHermitePadeApprox_iff _ _ _ _ _).mp hPQ' with ⟨hQ'0, hQ'deg, hP'deg, _⟩
  have hSQ'_ne : SQ' ≠ 0 := fun h0 ↦ hQ'0 ((shiftPoly_eq_zero_iff hQ'deg).mp h0)
  have hQ_C_deg : (aptekarevDenPoly γ n lam mVec).natDegree = m :=
    natDegree_aptekarevDenPoly hγ n (fun p ↦ (hlam_pos p).ne') mVec
  have hQ_C_ne : aptekarevDenPoly γ n lam mVec ≠ 0 := fun h0 ↦ by
    have h := eval_zero_aptekarevDenPoly γ n lam mVec
    rw [h0, Polynomial.eval_zero] at h
    exact zero_ne_one h
  have hrev_deg : (revPoly m (aptekarevDenPoly γ n lam mVec)).natDegree = m := by
    refine le_antisymm (natDegree_revPoly_le m _) (Polynomial.le_natDegree_of_ne_zero ?_)
    rw [coeff_revPoly_top, Polynomial.coeff_zero_eq_eval_zero, eval_zero_aptekarevDenPoly]
    exact one_ne_zero
  have hrev_ne : revPoly m (aptekarevDenPoly γ n lam mVec) ≠ 0 := fun h0 ↦
    one_ne_zero (by
      have h := coeff_revPoly_top m (aptekarevDenPoly γ n lam mVec)
      rw [h0, Polynomial.coeff_zero, Polynomial.coeff_zero_eq_eval_zero,
        eval_zero_aptekarevDenPoly] at h; exact h.symm)
  have hSQ_deg : SQ.natDegree = 2 * m := by
    dsimp [SQ]; rw [shiftPoly_trigMLDenPoly, Polynomial.natDegree_mul hQ_C_ne hrev_ne,
      hQ_C_deg, hrev_deg]; ring
  have hSQ_ne : SQ ≠ 0 := by
    dsimp [SQ]; rw [shiftPoly_trigMLDenPoly]; exact mul_ne_zero hQ_C_ne hrev_ne
  have hcross : ∀ j : Fin k, SP' j * SQ = SP j * SQ' := fun j ↦ by
    rw [← sub_eq_zero]
    refine poly_eq_zero_of_eval_exp_eq_zero hSQ'_ne fun x hx ↦ ?_
    have hQ'x : evalTrig Q' x ≠ 0 := fun h0 ↦ by
      apply hx; rw [eval_shiftPoly _ hQ'deg x, h0, mul_zero]
    have hag := hnot j x hQ'x
    rw [← evalTrig_ofRealTrigPoly (trigMLNumPoly γ n lam mVec j),
      ← evalTrig_ofRealTrigPoly (trigMLDenPoly γ n lam mVec)] at hag
    have hQt_ne : evalTrig Q_trig x ≠ 0 := by
      rw [evalTrig_ofRealTrigPoly]; exact Complex.ofReal_ne_zero.mpr (hQ_pos x)
    have hmul : evalTrig (P' j) x * evalTrig Q_trig x = evalTrig (P_trig j) x * evalTrig Q' x := by
      rw [div_eq_div_iff hQ'x hQt_ne] at hag; exact hag
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul]
    dsimp only [SP', SQ, SP, SQ']
    rw [eval_shiftPoly _ (hP'deg j),
      eval_shiftPoly _ (show TrigDegLE Q_trig m from trigDegLE_ofRealTrigPoly _),
      eval_shiftPoly _ (show TrigDegLE (P_trig j) _ from trigDegLE_ofRealTrigPoly _),
      eval_shiftPoly _ hQ'deg]
    calc (Complex.exp ((PowerSeries.hermiteNumDeg n mVec j : ℂ) * (x : ℂ) * Complex.I) *
            evalTrig (P' j) x) *
          (Complex.exp ((m : ℂ) * (x : ℂ) * Complex.I) * evalTrig Q_trig x) -
          (Complex.exp ((PowerSeries.hermiteNumDeg n mVec j : ℂ) * (x : ℂ) * Complex.I) *
            evalTrig (P_trig j) x) *
          (Complex.exp ((m : ℂ) * (x : ℂ) * Complex.I) * evalTrig Q' x)
        = (Complex.exp ((PowerSeries.hermiteNumDeg n mVec j : ℂ) * (x : ℂ) * Complex.I) *
            Complex.exp ((m : ℂ) * (x : ℂ) * Complex.I)) *
            (evalTrig (P' j) x * evalTrig Q_trig x -
              evalTrig (P_trig j) x * evalTrig Q' x) := by ring
      _ = 0 := by rw [hmul, sub_self, mul_zero]
  obtain ⟨G, hG_ne, hG_Q, hG_P, hSQ_div⟩ := exists_bezout_gcd_fin_poly hSQ_ne SP SQ'
    (fun j ↦ ⟨SP' j, (hcross j).symm.trans (mul_comm _ _)⟩)
  have hG_deg : G.degree = 0 := by
    by_contra hdeg
    obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root G hdeg
    exact shiftPoly_trigML_no_common_root hγ n (fun p ↦ (hlam_pos p).ne') hlam_mono.injective
      hn hQ ζ
      ⟨Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hG_Q hζ,
        fun j ↦ Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (hG_P j) hζ⟩
  have hG_unit : IsUnit G := by
    rw [Polynomial.eq_C_of_degree_eq_zero hG_deg, Polynomial.isUnit_C]
    exact isUnit_iff_ne_zero.mpr fun h0 ↦
      hG_ne (by rw [Polynomial.eq_C_of_degree_eq_zero hG_deg, h0, map_zero])
  have hdiv_Q : SQ ∣ SQ' := by
    rcases hG_unit with ⟨u, rfl⟩
    exact hSQ_div.trans
      ⟨(u⁻¹ : ℂ[X]ˣ), by rw [mul_right_comm, Units.mul_inv, one_mul]⟩
  rcases hdiv_Q with ⟨C, hC⟩
  have hC_ne : C ≠ 0 := fun h0 ↦ hSQ'_ne (by rw [hC, h0, mul_zero])
  have hC_deg : C.natDegree = 0 := by
    have hmul := Polynomial.natDegree_mul hSQ_ne hC_ne
    have hle : SQ'.natDegree ≤ 2 * m := natDegree_shiftPoly_le m Q'
    rw [← hC, hSQ_deg] at hmul; omega
  obtain ⟨μ, rfl⟩ := Polynomial.natDegree_eq_zero.mp hC_deg
  have hμ_ne : μ ≠ 0 := fun h0 ↦ hC_ne (by simp [h0])
  have hQ'_eq : Q' = LaurentPolynomial.C μ * Q_trig := by
    rw [← sub_eq_zero, sub_eq_add_neg, ← neg_mul, ← map_neg,
      ← shiftPoly_eq_zero_iff (trigDegLE_add hQ'deg (trigDegLE_C_mul (-μ)
        (trigDegLE_ofRealTrigPoly _)))]
    ext i
    rw [Polynomial.coeff_zero, coeff_shiftPoly]
    split_ifs with hi
    · rw [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, LaurentPolynomial.coeff_C_mul]
      have h1 := congrArg (fun p : ℂ[X] ↦ p.coeff i) hC
      rw [coeff_shiftPoly, ite_eq_left_iff.mpr (fun h ↦ absurd hi h), mul_comm,
        Polynomial.coeff_C_mul, coeff_shiftPoly,
        ite_eq_left_iff.mpr (fun h ↦ absurd hi h)] at h1
      rw [h1]; ring
    · rfl
  have hP'_eq : ∀ j : Fin k, P' j = LaurentPolynomial.C μ * P_trig j := fun j ↦ by
    have hSP_eq : SP' j = Polynomial.C μ * SP j := by
      have hc := hcross j
      rw [hC, show SP j * (SQ * Polynomial.C μ) = (Polynomial.C μ * SP j) * SQ by ring] at hc
      exact mul_right_cancel₀ hSQ_ne hc
    rw [← sub_eq_zero, sub_eq_add_neg, ← neg_mul, ← map_neg,
      ← shiftPoly_eq_zero_iff (trigDegLE_add (hP'deg j)
        (trigDegLE_C_mul (-μ) (trigDegLE_ofRealTrigPoly _)))]
    ext i
    rw [Polynomial.coeff_zero, coeff_shiftPoly]
    split_ifs with hi
    · rw [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, LaurentPolynomial.coeff_C_mul]
      have h1 := congrArg (fun p : ℂ[X] ↦ p.coeff i) hSP_eq
      rw [coeff_shiftPoly, ite_eq_left_iff.mpr (fun h ↦ absurd hi h),
        Polynomial.coeff_C_mul, coeff_shiftPoly,
        ite_eq_left_iff.mpr (fun h ↦ absurd hi h)] at h1
      rw [h1]; ring
    · rfl
  have hsmul := hPQ'.smul (inv_ne_zero hμ_ne)
  have hQ_back : LaurentPolynomial.C μ⁻¹ * Q' = Q_trig := by
    rw [hQ'_eq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hμ_ne, map_one, one_mul]
  have hP_back : (fun j ↦ LaurentPolynomial.C μ⁻¹ * P' j) = P_trig := funext fun j ↦ by
    rw [hP'_eq j, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hμ_ne, map_one, one_mul]
  rw [hQ_back, hP_back] at hsmul
  exact trigML_not_isTrigHermitePadeApprox hγ hnγ hlam_pos hlam_mono hm0 hn hQ hsmul

/-- **Theorem 4**: for `NonNegIntFree γ`, `mVec ≠ 0`, and sufficiently large
`n ≥ n₀`:
1. `(trigMLNumPoly, trigMLDenPoly)` is a real trigonometric Hermite–Jacobi approximation to
   `systemG γ lam`, with denominator `Q_m(e^{ix}) * conj(Q_m(e^{ix})) > 0` on `ℝ`;
2. when `0 < λ_0 < ... < λ_{k-1}`, no trigonometric Hermite–Padé solution to Problem `A^t` agrees
   with `(trigMLNumPoly, trigMLDenPoly)` as rational functions across all `j : Fin k`. -/
theorem theorem_t8 {γ : ℝ} (hγ : NonNegIntFree γ) {k : ℕ} {lam : Fin k → ℝ}
    (hlam_pos : ∀ p, 0 < lam p) (hlam_mono : StrictMono lam) {mVec : Fin k → ℕ}
    (hm0 : mVec ≠ 0) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (∀ i : Fin k, mVec i ≤ n) ∧
      IsTrigHermiteJacobiApprox (systemG γ lam) n mVec
        (fun j ↦ ofRealTrigPoly (trigMLNumPoly γ n lam mVec j))
        (ofRealTrigPoly (trigMLDenPoly γ n lam mVec)) ∧
      (∀ x : ℝ, ((trigMLDenPoly γ n lam mVec).eval x : ℂ) =
        (aptekarevDenPoly γ n lam mVec).eval (Complex.exp ((x : ℂ) * Complex.I)) *
          starRingEnd ℂ
            ((aptekarevDenPoly γ n lam mVec).eval (Complex.exp ((x : ℂ) * Complex.I)))) ∧
      ∀ (P' : Fin k → ℂ[T;T⁻¹]) (Q' : ℂ[T;T⁻¹]),
        IsTrigHermitePadeApprox (fun j ↦ (systemGSeries γ lam j).fourierCoeff) n mVec P' Q' →
        ∃ (j : Fin k) (x : ℝ), evalTrig Q' x ≠ 0 ∧
          evalTrig (P' j) x / evalTrig Q' x ≠
            ((trigMLNumPoly γ n lam mVec j).eval x /
              (trigMLDenPoly γ n lam mVec).eval x : ℂ) := by
  obtain ⟨n₀, hn₀⟩ := trigML_isTrigHermiteJacobiApprox hγ lam mVec
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨hmi, hnγ, hQ_ball, _, hHJ⟩ := hn₀ n hn
  exact ⟨hmi, hHJ, fun x ↦ trigMLDenPoly_eval_complex_eq γ n lam mVec x,
    fun P' Q' hPQ' ↦ trigML_hermitePade_ne_hermiteJacobi hγ (by linarith) hlam_pos hlam_mono hm0
      hmi hQ_ball hPQ'⟩

end NonCoincidenceAndTheorem8

end Papers.arxiv_2507_15672
