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

public import Papers.arxiv_2507_15672.ChebyshevSeries

import PaperLib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Linear Hermite–Chebyshev Approximations: Theorems, Symmetry, and Sharp Repair (Section 3.1)

Formalization of Section 3.1 (Eqs. (35)–(40), Theorem 5, Remark 5, Corollary 4 reality,
Corollary 5 sufficiency/repair, and Corollary 6)
of Starovoitov, Kruglikov, and Osnach (`arXiv:2507.15672`), proved under standard Lean axioms.

Shows both:
1. Under weak normality of `\tilde{f}^t = (f_j \circ \cos)`, the symmetric even-Laurent solutions
   `trigQPoly` and `trigPPoly` descend to real Chebyshev polynomials (Eqs. (38)–(40) and analytic
   continuation Remark 5), yielding uniqueness (Corollary 6) and real coefficients (Corollary 4).
2. The sharp necessary and sufficient criterion for uniqueness of Problem `A^{ch}` is full rank
   `(chebHMatrix f n mVec).rank = multiIndexOrder mVec`, accompanied by the direct Chebyshev
   determinantal solution `(chebPPoly, chebQPoly)` (counterexamples to the literal necessity of
   Theorem 5 and Corollary 5 appear in `LinearHermiteChebyshevErrata`).

## Main declarations

* `trigCofactor_conj_of_toTrigSeries`, `trigCofactor_rev_eq_of_toTrigSeries`,
  `trigRemDet_conj_of_toTrigSeries`, `trigRemDet_neg_eq_of_toTrigSeries`: reality and even
  symmetry of `trigCofactor` (`u_{-l} = u_l`) and `trigRemDet` (`d^j_{-p} = d^j_p`) for
  `ChebSeries`.
* `chebTrigQPolyReal`, `chebTrigQPoly`, `chebTrigPPolyReal`, `chebTrigPPoly`: Eqs. (38)–(39)
  polynomials from `trigQPoly` and `trigPPoly`, plus `hasSum_chebTrigQPoly_sub_chebTrigPPoly`
  (Eq. (40)).
* `chebDBordered`, `chebCofactorReal`, `chebCofactor`, `chebQPolyReal`, `chebQPoly`,
  `chebRemDetReal`, `chebRemDet`, `chebPPolyReal`, `chebPPoly`: direct Chebyshev determinantal
  apparatus from `chebHMatrix`.
* `hasUniqueChebHermitePade_iff_rank_chebHMatrix`,
  `isChebHermitePadeApprox_chebPPoly_chebQPoly_of_rank_eq`,
  `chebHermitePade_eq_smul_chebPPoly_chebQPoly_of_rank_eq`: sharp Theorem 5 criterion and unique
  determinantal solution.
* `hasUniqueChebHermitePade_of_isWeaklyNormal`, `chebTrig_analyticContinuation_unique`,
  `chebHermitePadeRatio_unique_of_isWeaklyNormal`, `chebHermitePadeRatio_unique_of_rank_eq`,
  `forall_hasUniqueChebHermitePade_of_isWeaklyPerfect`,
  `forall_hasUniqueChebHermitePade_iff_forall_rank_chebHMatrix`: Theorem 5 sufficiency, Corollaries
  4–6, and sharp characterization of all-index uniqueness.
-/

public section

open scoped Matrix Polynomial LaurentPolynomial BigOperators ComplexConjugate

namespace Papers.arxiv_2507_15672

open PowerSeries (multiIndexOrder hermiteNumDeg hermiteRowEquiv)
open Polynomial.Chebyshev (chebyshevReprCoeff)

section RealChebHelpers

private lemma map_chebyshevT_ofReal (l : ℕ) :
    (Polynomial.Chebyshev.T ℝ (l : ℤ)).map Complex.ofRealHom =
      Polynomial.Chebyshev.T ℂ (l : ℤ) := by
  induction l using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k _ ih1 =>
    have hR := Polynomial.Chebyshev.T_add_two ℝ (k : ℤ)
    have hC := Polynomial.Chebyshev.T_add_two ℂ (k : ℤ)
    have h1 : ((k : ℕ) : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    have h2 : ((k : ℕ) : ℤ) + 2 = ((k + 2 : ℕ) : ℤ) := by push_cast; ring
    rw [h1, h2] at hR hC
    rw [hR, hC, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_ofNat,
      Polynomial.map_X, ih1]
    have ih0 : (Polynomial.Chebyshev.T ℝ ((k : ℕ) : ℤ)).map Complex.ofRealHom =
        Polynomial.Chebyshev.T ℂ ((k : ℕ) : ℤ) := by assumption
    rw [ih0]

private lemma chebOfCoordVec_map_ofReal (d : ℕ) (u : Fin (d + 1) → ℝ) :
    (∑ p : Fin (d + 1), Polynomial.C (u p) * Polynomial.Chebyshev.T ℝ (p.1 : ℤ)).map
        Complex.ofRealHom =
      chebOfCoordVec d (fun p ↦ (u p : ℂ)) := by
  rw [chebOfCoordVec_def, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Complex.ofRealHom_eq_coe, map_chebyshevT_ofReal]

private lemma coeff_map_ofReal_im (P : ℝ[X]) (d : ℕ) :
    ((P.map Complex.ofRealHom).coeff d).im = 0 := by
  rw [Polynomial.coeff_map, Complex.ofRealHom_eq_coe, Complex.ofReal_im]

private lemma chebyshevReprCoeff_C_mul' (m : ℕ) (μ : ℂ) {Q : ℂ[X]}
    (hQ : Q ∈ Polynomial.degreeLE ℂ m) (hμQ : Polynomial.C μ * Q ∈ Polynomial.degreeLE ℂ m)
    (p : Fin (m + 1)) : chebyshevReprCoeff m (Polynomial.C μ * Q) hμQ p =
      μ * chebyshevReprCoeff m Q hQ p := by
  have hsmul : Polynomial.C μ * Q = μ • Q := (Polynomial.smul_eq_C_mul (a := μ) (p := Q)).symm
  simpa [hsmul] using Polynomial.Chebyshev.chebyshevReprCoeff_smul m μ hQ (hsmul ▸ hμQ) p

private lemma chebMulCoeff_congr (m : ℕ) {Q₁ Q₂ : ℂ[X]} (h : Q₁ = Q₂)
    (h₁ : Q₁ ∈ Polynomial.degreeLE ℂ m) (h₂ : Q₂ ∈ Polynomial.degreeLE ℂ m)
    (f : ChebSeries) (l : ℕ) : chebMulCoeff m Q₁ h₁ f l = chebMulCoeff m Q₂ h₂ f l := by
  subst h; rfl

end RealChebHelpers

section TrigSymmetryForCheb

private lemma toTrigCoeff_conj {k : ℕ} (f : Fin k → ChebSeries) (j : Fin k) (l : ℤ) :
    starRingEnd ℂ ((f j).toTrigSeries.fourierCoeff l) = (f j).toTrigSeries.fourierCoeff l := by
  rw [ChebSeries.fourierCoeff_toTrigSeries, Complex.conj_ofReal]

private lemma toTrigCoeff_neg {k : ℕ} (f : Fin k → ChebSeries) (j : Fin k) (l : ℤ) :
    (f j).toTrigSeries.fourierCoeff (-l) = (f j).toTrigSeries.fourierCoeff l := by
  rw [ChebSeries.fourierCoeff_toTrigSeries, ChebSeries.fourierCoeff_toTrigSeries,
    (f j).hcoeff_neg]

private lemma trigHMatrix_conj_toTrig {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ)
    (mVec : Fin k → ℕ) (i : Fin (2 * multiIndexOrder mVec))
    (col : Fin (2 * multiIndexOrder mVec + 1)) :
    starRingEnd ℂ (trigHMatrix (fun j ↦ (f j).toTrigSeries.fourierCoeff) n mVec i col) =
      trigHMatrix (fun j ↦ (f j).toTrigSeries.fourierCoeff) n mVec i col := by
  rw [trigHMatrix_apply]; exact toTrigCoeff_conj f _ _

/-- Reality of `trigCofactor` for pure-cosine series `toTrigSeries`. -/
theorem trigCofactor_conj_of_toTrigSeries {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ)
    (mVec : Fin k → ℕ) (col : Fin (2 * multiIndexOrder mVec + 1)) :
    starRingEnd ℂ (trigCofactor (fun j ↦ (f j).toTrigSeries.fourierCoeff) n mVec col) =
      trigCofactor (fun j ↦ (f j).toTrigSeries.fourierCoeff) n mVec col := by
  let M : Matrix (Fin (2 * multiIndexOrder mVec)) (Fin (2 * multiIndexOrder mVec)) ℂ :=
    fun i c₀ ↦ trigHMatrix (fun j ↦ (f j).toTrigSeries.fourierCoeff) n mVec i (col.succAbove c₀)
  rw [trigCofactor_def, map_mul, map_pow, map_neg, map_one]
  congr 1
  calc starRingEnd ℂ M.det = (RingHom.mapMatrix (starRingEnd ℂ) M).det := RingHom.map_det _ _
    _ = M.det := by
      congr 1; ext i c₀; exact trigHMatrix_conj_toTrig f n mVec i (col.succAbove c₀)

/-- Even symmetry `u_{-l} = u_l` (Eq. (35), L891) of `trigCofactor` for `toTrigSeries`. -/
theorem trigCofactor_rev_eq_of_toTrigSeries {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ)
    (mVec : Fin k → ℕ) (col : Fin (2 * multiIndexOrder mVec + 1)) :
    trigCofactor (fun j ↦ (f j).toTrigSeries.fourierCoeff) n mVec (Fin.rev col) =
      trigCofactor (fun j ↦ (f j).toTrigSeries.fourierCoeff) n mVec col := by
  rw [trigCofactor_rev_of_isHermitian (fun j ↦ (f j).toTrigSeries.isHermitianCoeff_fourierCoeff),
    trigCofactor_conj_of_toTrigSeries]

/-- Reality of `trigRemDet` (`d^j_l`) for `toTrigSeries`. -/
theorem trigRemDet_conj_of_toTrigSeries {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ)
    (mVec : Fin k → ℕ) (j : Fin k) (l : ℤ) :
    starRingEnd ℂ (trigRemDet (fun i ↦ (f i).toTrigSeries.fourierCoeff) n mVec j l) =
      trigRemDet (fun i ↦ (f i).toTrigSeries.fourierCoeff) n mVec j l := by
  let M := trigDBordered (RingHom.id ℂ) (fun i ↦ (f i).toTrigSeries.fourierCoeff) n mVec
    (fun col ↦ (f j).toTrigSeries.fourierCoeff (l - trigColExp (multiIndexOrder mVec) col))
  rw [trigRemDet_def]
  calc starRingEnd ℂ M.det = (RingHom.mapMatrix (starRingEnd ℂ) M).det := RingHom.map_det _ _
    _ = M.det := by
      congr 1; ext a b
      refine Fin.succAboveCases (trigMiddleIdx (multiIndexOrder mVec)) ?_ ?_ a
      · simp only [M, RingHom.mapMatrix_apply, Matrix.map_apply, trigDBordered_middle]
        exact toTrigCoeff_conj f j _
      · intro i₀
        simp only [M, RingHom.mapMatrix_apply, Matrix.map_apply, trigDBordered_succAbove,
          RingHom.id_apply]
        exact trigHMatrix_conj_toTrig f n mVec i₀ b

/-- Even symmetry `d^j_{-p} = d^j_p` (L891) of `trigRemDet` for `toTrigSeries`. -/
theorem trigRemDet_neg_eq_of_toTrigSeries {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ)
    (mVec : Fin k → ℕ) (j : Fin k) (l : ℤ) :
    trigRemDet (fun i ↦ (f i).toTrigSeries.fourierCoeff) n mVec j (-l) =
      trigRemDet (fun i ↦ (f i).toTrigSeries.fourierCoeff) n mVec j l := by
  rw [trigRemDet_neg_of_isHermitian (fun i ↦ (f i).toTrigSeries.isHermitianCoeff_fourierCoeff),
    trigRemDet_conj_of_toTrigSeries]

/-- Evenness `u_{-p} = u_p` and reality of `trigQPoly` coefficients for `toTrigSeries`. -/
theorem trigQPoly_coeff_neg_of_toTrigSeries {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ)
    (mVec : Fin k → ℕ) (p : ℤ) :
    (trigQPoly (fun j ↦ (f j).toTrigSeries.fourierCoeff) n mVec).coeff (-p) =
      (trigQPoly (fun j ↦ (f j).toTrigSeries.fourierCoeff) n mVec).coeff p ∧
      starRingEnd ℂ ((trigQPoly (fun j ↦ (f j).toTrigSeries.fourierCoeff) n mVec).coeff p) =
        (trigQPoly (fun j ↦ (f j).toTrigSeries.fourierCoeff) n mVec).coeff p := by
  set c := fun j ↦ (f j).toTrigSeries.fourierCoeff; set m := multiIndexOrder mVec
  by_cases hp : |p| ≤ (m : ℤ)
  · have hp' := abs_le.mp hp
    let col : Fin (2 * m + 1) := ⟨(p + (m : ℤ)).toNat, by omega⟩
    have hcol : trigColExp m col = p := by simp [col, trigColExp_def]; omega
    have hcol' : trigColExp m col.rev = -p := by rw [trigColExp_rev, hcol]
    rw [trigQPoly_eq_laurentOfKerVec, ← hcol', ← hcol, coeff_laurentOfKerVec,
      coeff_laurentOfKerVec]
    exact ⟨trigCofactor_rev_eq_of_toTrigSeries f n mVec col,
      trigCofactor_conj_of_toTrigSeries f n mVec col⟩
  · have hlt : (m : ℤ) < |p| := not_le.mp hp
    rw [(trigDegLE_iff _ _).mp (trigDegLE_trigQPoly c n mVec) (-p) (by simpa [abs_neg] using hlt),
      (trigDegLE_iff _ _).mp (trigDegLE_trigQPoly c n mVec) p hlt, map_zero]; exact ⟨rfl, rfl⟩

/-- Evenness and reality of `trigPPoly` coefficients for `toTrigSeries`. -/
theorem trigPPoly_coeff_neg_of_toTrigSeries {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ)
    (mVec : Fin k → ℕ) (j : Fin k) (p : ℤ) :
    (trigPPoly (fun i ↦ (f i).toTrigSeries.fourierCoeff) n mVec j).coeff (-p) =
      (trigPPoly (fun i ↦ (f i).toTrigSeries.fourierCoeff) n mVec j).coeff p ∧
      starRingEnd ℂ ((trigPPoly (fun i ↦ (f i).toTrigSeries.fourierCoeff) n mVec j).coeff p) =
        (trigPPoly (fun i ↦ (f i).toTrigSeries.fourierCoeff) n mVec j).coeff p := by
  set c := fun i ↦ (f i).toTrigSeries.fourierCoeff; set nj := hermiteNumDeg n mVec j
  by_cases hp : |p| ≤ (nj : ℤ)
  · rw [trigPPoly_def, coeff_laurentOfFun _ _ (by simpa [abs_neg] using hp),
      coeff_laurentOfFun _ _ hp]
    exact ⟨trigRemDet_neg_eq_of_toTrigSeries f n mVec j p,
      trigRemDet_conj_of_toTrigSeries f n mVec j p⟩
  · have hlt : (nj : ℤ) < |p| := not_le.mp hp
    rw [(trigDegLE_iff _ _).mp (trigDegLE_trigPPoly c n mVec j) (-p) (by simpa [abs_neg]),
      (trigDegLE_iff _ _).mp (trigDegLE_trigPPoly c n mVec j) p hlt, map_zero]; exact ⟨rfl, rfl⟩

/-- Real Chebyshev denominator polynomial from Eq. (38):
`Q^{ch}_m(x) = u_0 T_0(x) + ∑_{p=1}^m 2 u_p T_p(x)` obtained from `trigQPoly`. -/
noncomputable def chebTrigQPolyReal {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ) :
    ℝ[X] :=
  ∑ p : Fin (multiIndexOrder mVec + 1),
    Polynomial.C (if p.1 = 0 then
        ((trigQPoly (fun j ↦ (f j).toTrigSeries.fourierCoeff) n mVec).coeff 0).re
      else
        2 * ((trigQPoly (fun j ↦ (f j).toTrigSeries.fourierCoeff) n mVec).coeff (p.1 : ℤ)).re) *
      Polynomial.Chebyshev.T ℝ (p.1 : ℤ)

theorem chebTrigQPolyReal_def {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ) :
    chebTrigQPolyReal f n mVec = ∑ p : Fin (multiIndexOrder mVec + 1),
      Polynomial.C (if p.1 = 0 then
          ((trigQPoly (fun j ↦ (f j).toTrigSeries.fourierCoeff) n mVec).coeff 0).re
        else
          2 * ((trigQPoly (fun j ↦ (f j).toTrigSeries.fourierCoeff) n mVec).coeff (p.1 : ℤ)).re) *
        Polynomial.Chebyshev.T ℝ (p.1 : ℤ) := by rfl

/-- Complex Chebyshev denominator polynomial `evenLaurentToCheb m (trigQPoly ...)` (Eq. (38)). -/
noncomputable def chebTrigQPoly {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ) :
    ℂ[X] :=
  evenLaurentToCheb (multiIndexOrder mVec)
    (trigQPoly (fun j ↦ (f j).toTrigSeries.fourierCoeff) n mVec)

theorem chebTrigQPoly_def {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ) :
    chebTrigQPoly f n mVec = evenLaurentToCheb (multiIndexOrder mVec)
      (trigQPoly (fun j ↦ (f j).toTrigSeries.fourierCoeff) n mVec) := by rfl

theorem chebTrigQPoly_eq_map {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ) :
    chebTrigQPoly f n mVec = (chebTrigQPolyReal f n mVec).map Complex.ofRealHom := by
  rw [chebTrigQPolyReal_def, chebOfCoordVec_map_ofReal, chebTrigQPoly_def, evenLaurentToCheb_def,
    chebOfCoordVec_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_; congr 2
  have hreal : ∀ q : ℤ,
      (((trigQPoly (fun j ↦ (f j).toTrigSeries.fourierCoeff) n mVec).coeff q).re : ℂ) =
        (trigQPoly (fun j ↦ (f j).toTrigSeries.fourierCoeff) n mVec).coeff q := fun q ↦
    Complex.ext rfl
      (Complex.conj_eq_iff_im.mp (trigQPoly_coeff_neg_of_toTrigSeries f n mVec q).2).symm
  split_ifs <;> [exact (hreal 0).symm; (push_cast; rw [hreal (p.1 : ℤ)])]

/-- Real Chebyshev numerator polynomial `P^{ch}_j(x) = d^j_0 T_0 + ∑_{p=1}^{n_j} 2 d^j_p T_p`
(Eq. (39)). -/
noncomputable def chebTrigPPolyReal {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ)
    (j : Fin k) : ℝ[X] :=
  ∑ p : Fin (hermiteNumDeg n mVec j + 1),
    Polynomial.C (if p.1 = 0 then
        ((trigRemDet (fun i ↦ (f i).toTrigSeries.fourierCoeff) n mVec j 0).re)
      else
        2 * ((trigRemDet (fun i ↦ (f i).toTrigSeries.fourierCoeff) n mVec j (p.1 : ℤ)).re)) *
      Polynomial.Chebyshev.T ℝ (p.1 : ℤ)

theorem chebTrigPPolyReal_def {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ)
    (j : Fin k) : chebTrigPPolyReal f n mVec j = ∑ p : Fin (hermiteNumDeg n mVec j + 1),
      Polynomial.C (if p.1 = 0 then
          ((trigRemDet (fun i ↦ (f i).toTrigSeries.fourierCoeff) n mVec j 0).re)
        else
          2 * ((trigRemDet (fun i ↦ (f i).toTrigSeries.fourierCoeff) n mVec j (p.1 : ℤ)).re)) *
        Polynomial.Chebyshev.T ℝ (p.1 : ℤ) := by rfl

/-- Complex Chebyshev numerator polynomial `evenLaurentToCheb n_j (trigPPoly ... j)` (Eq. (39)). -/
noncomputable def chebTrigPPoly {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ)
    (j : Fin k) : ℂ[X] :=
  evenLaurentToCheb (hermiteNumDeg n mVec j)
    (trigPPoly (fun i ↦ (f i).toTrigSeries.fourierCoeff) n mVec j)

theorem chebTrigPPoly_def {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ) (j : Fin k) :
    chebTrigPPoly f n mVec j = evenLaurentToCheb (hermiteNumDeg n mVec j)
      (trigPPoly (fun i ↦ (f i).toTrigSeries.fourierCoeff) n mVec j) := by rfl

theorem chebTrigPPoly_eq_map {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ)
    (j : Fin k) :
    chebTrigPPoly f n mVec j = (chebTrigPPolyReal f n mVec j).map Complex.ofRealHom := by
  rw [chebTrigPPolyReal_def, chebOfCoordVec_map_ofReal, chebTrigPPoly_def, evenLaurentToCheb_def,
    chebOfCoordVec_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_; congr 2
  have hreal : ∀ q : ℤ,
      ((trigRemDet (fun i ↦ (f i).toTrigSeries.fourierCoeff) n mVec j q).re : ℂ) =
        trigRemDet (fun i ↦ (f i).toTrigSeries.fourierCoeff) n mVec j q := fun q ↦
    Complex.ext rfl
      (Complex.conj_eq_iff_im.mp (trigRemDet_conj_of_toTrigSeries f n mVec j q)).symm
  have hle : |(p.1 : ℤ)| ≤ (hermiteNumDeg n mVec j : ℤ) := by
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast Nat.lt_succ_iff.mp p.2
  rw [trigPPoly_def, coeff_laurentOfFun _ _ (by simp : |(0 : ℤ)| ≤ _),
    coeff_laurentOfFun _ _ hle]
  split_ifs <;> [exact (hreal 0).symm; (push_cast; rw [hreal (p.1 : ℤ)])]

/-- Eqs. (38) and (39) on `[-1, 1]` and trigonometric evaluation `Q^{ch}_m(\cos θ) = Q^t_m(θ)`. -/
theorem eval_chebTrig_eq_evalTrig {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ) :
    (∀ θ : ℝ, (chebTrigQPoly f n mVec).eval (Real.cos θ : ℂ) =
        evalTrig (trigQPoly (fun j ↦ (f j).toTrigSeries.fourierCoeff) n mVec) θ) ∧
      (∀ (j : Fin k) (θ : ℝ), (chebTrigPPoly f n mVec j).eval (Real.cos θ : ℂ) =
        evalTrig (trigPPoly (fun i ↦ (f i).toTrigSeries.fourierCoeff) n mVec j) θ) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, (chebTrigQPoly f n mVec).eval (x : ℂ) =
        trigDDet (fun j ↦ (f j).toTrigSeries.fourierCoeff) n mVec (Real.arccos x)) ∧
      (∀ (j : Fin k) (x : ℝ), x ∈ Set.Icc (-1 : ℝ) 1 → (chebTrigPPoly f n mVec j).eval (x : ℂ) =
        evalTrig (trigPPoly (fun i ↦ (f i).toTrigSeries.fourierCoeff) n mVec j)
          (Real.arccos x)) := by
  set c := fun j ↦ (f j).toTrigSeries.fourierCoeff
  have hQmem : chebTrigQPoly f n mVec ∈ Polynomial.degreeLE ℂ (multiIndexOrder mVec) := by
    rw [chebTrigQPoly_def]; exact evenLaurentToCheb_mem_degreeLE _ _
  have hPmem : ∀ j : Fin k, chebTrigPPoly f n mVec j ∈
      Polynomial.degreeLE ℂ (hermiteNumDeg n mVec j) := fun j ↦ by
    rw [chebTrigPPoly_def]; exact evenLaurentToCheb_mem_degreeLE _ _
  have hQeq : chebToEvenLaurent (multiIndexOrder mVec) (chebTrigQPoly f n mVec) hQmem =
      chebToEvenLaurent (multiIndexOrder mVec)
        (evenLaurentToCheb (multiIndexOrder mVec) (trigQPoly c n mVec))
        (evenLaurentToCheb_mem_degreeLE _ _) := rfl
  have hPeq : ∀ j : Fin k, chebToEvenLaurent (hermiteNumDeg n mVec j)
      (chebTrigPPoly f n mVec j) (hPmem j) = chebToEvenLaurent (hermiteNumDeg n mVec j)
        (evenLaurentToCheb (hermiteNumDeg n mVec j) (trigPPoly c n mVec j))
        (evenLaurentToCheb_mem_degreeLE _ _) := fun _ ↦ rfl
  have hQback : chebToEvenLaurent (multiIndexOrder mVec) (chebTrigQPoly f n mVec) hQmem =
      trigQPoly c n mVec :=
    hQeq.trans (chebToEvenLaurent_evenLaurentToCheb _ (trigDegLE_trigQPoly c n mVec)
      (fun p ↦ (trigQPoly_coeff_neg_of_toTrigSeries f n mVec p).1))
  have hPback : ∀ j : Fin k, chebToEvenLaurent (hermiteNumDeg n mVec j)
      (chebTrigPPoly f n mVec j) (hPmem j) = trigPPoly c n mVec j := fun j ↦
    (hPeq j).trans (chebToEvenLaurent_evenLaurentToCheb _ (trigDegLE_trigPPoly c n mVec j)
      (fun p ↦ (trigPPoly_coeff_neg_of_toTrigSeries f n mVec j p).1))
  refine ⟨fun θ ↦ ?_, fun j θ ↦ ?_, fun x hx ↦ ?_, fun j x hx ↦ ?_⟩
  · rw [← evalTrig_chebToEvenLaurent _ (chebTrigQPoly f n mVec) hQmem θ, hQback]
  · rw [← evalTrig_chebToEvenLaurent _ (chebTrigPPoly f n mVec j) (hPmem j) θ, hPback j]
  · conv_lhs => rw [← Real.cos_arccos hx.1 hx.2]
    rw [← evalTrig_chebToEvenLaurent _ (chebTrigQPoly f n mVec) hQmem (Real.arccos x),
      hQback, evalTrig_trigQPoly_eq_trigDDet]
  · conv_lhs => rw [← Real.cos_arccos hx.1 hx.2]
    rw [← evalTrig_chebToEvenLaurent _ (chebTrigPPoly f n mVec j) (hPmem j) (Real.arccos x),
      hPback j]

/-- Eq. (40): convergent Chebyshev residual expansion on `[-1, 1]` for `(chebTrigPPoly,
chebTrigQPoly)` when `f j` converges to `fn j` with `Summable |a_l|`. -/
theorem hasSum_chebTrigQPoly_sub_chebTrigPPoly {k : ℕ} (f : Fin k → ChebSeries)
    {fn : Fin k → ℝ → ℝ} (n : ℕ) (mVec : Fin k → ℕ) (j : Fin k)
    (hconv : (f j).ConvergesTo (fn j)) (habs : Summable (fun l : ℕ ↦ |(f j).a l|))
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun p : {p : ℕ // n + multiIndexOrder mVec + 1 ≤ p} ↦
        (2 * trigRemDet (fun i ↦ (f i).toTrigSeries.fourierCoeff) n mVec j (p.1 : ℤ)) *
          (Polynomial.Chebyshev.T ℂ (p.1 : ℤ)).eval (x : ℂ))
      ((chebTrigQPoly f n mVec).eval (x : ℂ) * (fn j x : ℂ) -
        (chebTrigPPoly f n mVec j).eval (x : ℂ)) := by
  set θ := Real.arccos x
  have hcos : Real.cos θ = x := Real.cos_arccos hx.1 hx.2
  have htrig := hasSum_evalTrig_trigQPoly_sub_trigPPoly (fun i ↦ (f i).toTrigSeries)
    (fn := fun i φ ↦ fn i (Real.cos φ)) n mVec j
    ((f j).toTrigSeries_convergesTo hconv) (by simpa using habs) θ
  have hval := eval_chebTrig_eq_evalTrig f n mVec
  have htrig' : HasSum (fun p : {p : ℕ // n + multiIndexOrder mVec + 1 ≤ p} ↦
      trigRemDet (fun i ↦ (f i).toTrigSeries.fourierCoeff) n mVec j (p.1 : ℤ) *
        Complex.exp ((p.1 : ℂ) * (θ : ℂ) * Complex.I) +
      trigRemDet (fun i ↦ (f i).toTrigSeries.fourierCoeff) n mVec j (-(p.1 : ℤ)) *
        Complex.exp (-(p.1 : ℂ) * (θ : ℂ) * Complex.I))
      (evalTrig (trigQPoly (fun i ↦ (f i).toTrigSeries.fourierCoeff) n mVec) θ *
        (fn j (Real.cos θ) : ℂ) -
        evalTrig (trigPPoly (fun i ↦ (f i).toTrigSeries.fourierCoeff) n mVec j) θ) := htrig
  rw [← hval.1 θ, ← hval.2.1 j θ, hcos] at htrig'
  refine htrig'.congr_fun fun p ↦ ?_
  have hrem := trigRemDet_neg_eq_of_toTrigSeries f n mVec j (p.1 : ℤ)
  have hT : (Polynomial.Chebyshev.T ℂ (p.1 : ℤ)).eval (x : ℂ) =
      (Complex.exp ((p.1 : ℂ) * (θ : ℂ) * Complex.I) +
        Complex.exp (-(p.1 : ℂ) * (θ : ℂ) * Complex.I)) / 2 := by
    have hcos_eq : (Polynomial.Chebyshev.T ℂ (p.1 : ℤ)).eval (x : ℂ) =
        Complex.cos ((p.1 : ℂ) * (θ : ℂ)) := by
      rw [← hcos, Complex.ofReal_cos]; simp [Polynomial.Chebyshev.T_complex_cos (θ : ℂ)]
    rw [hcos_eq, Complex.cos]
    have h1 : ((p.1 : ℂ) * (θ : ℂ)) * Complex.I = (p.1 : ℂ) * (θ : ℂ) * Complex.I := by ring
    have h2 : -((p.1 : ℂ) * (θ : ℂ)) * Complex.I = -(p.1 : ℂ) * (θ : ℂ) * Complex.I := by ring
    rw [h1, h2]
  rw [hrem, hT]; ring

end TrigSymmetryForCheb

section DirectChebDeterminants

/-- Bordered `(m + 1) × (m + 1)` matrix obtained by prepending `row` at row `0` of `chebHMatrix`. -/
noncomputable def chebDBordered {A : Type*} [CommRing A] (φ : ℂ →+* A) {k : ℕ}
    (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ)
    (row : Fin (multiIndexOrder mVec + 1) → A) :
    Matrix (Fin (multiIndexOrder mVec + 1)) (Fin (multiIndexOrder mVec + 1)) A :=
  Fin.insertNth 0 row fun i₀ q ↦ φ (chebHMatrix f n mVec i₀ q)

theorem chebDBordered_def {A : Type*} [CommRing A] (φ : ℂ →+* A) {k : ℕ}
    (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ)
    (row : Fin (multiIndexOrder mVec + 1) → A) :
    chebDBordered φ f n mVec row =
      Fin.insertNth 0 row fun i₀ q ↦ φ (chebHMatrix f n mVec i₀ q) := by rfl

@[simp] theorem chebDBordered_zero {A : Type*} [CommRing A] (φ : ℂ →+* A) {k : ℕ}
    (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ)
    (row : Fin (multiIndexOrder mVec + 1) → A) (q : Fin (multiIndexOrder mVec + 1)) :
    chebDBordered φ f n mVec row 0 q = row q := by simp [chebDBordered]

@[simp] theorem chebDBordered_succ {A : Type*} [CommRing A] (φ : ℂ →+* A) {k : ℕ}
    (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ)
    (row : Fin (multiIndexOrder mVec + 1) → A) (i₀ : Fin (multiIndexOrder mVec))
    (q : Fin (multiIndexOrder mVec + 1)) :
    chebDBordered φ f n mVec row i₀.succ q = φ (chebHMatrix f n mVec i₀ q) := by
  simp [chebDBordered]

/-- Real `m × (m + 1)` Chebyshev Toeplitz-plus-Hankel matrix. -/
noncomputable def chebHMatrixReal {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ) :
    Matrix (Fin (multiIndexOrder mVec)) (Fin (multiIndexOrder mVec + 1)) ℝ :=
  fun i q ↦ let idx := (hermiteRowEquiv mVec).symm i
    let l : ℤ := (hermiteNumDeg n mVec idx.1 : ℤ) + 1 + (idx.2.1 : ℤ)
    if q.1 = 0 then 2 * (f idx.1).hcoeff l
    else (f idx.1).hcoeff (l - (q.1 : ℤ)) + (f idx.1).hcoeff (l + (q.1 : ℤ))

theorem chebHMatrixReal_def {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ) :
    chebHMatrixReal f n mVec = fun i q ↦ let idx := (hermiteRowEquiv mVec).symm i
      let l : ℤ := (hermiteNumDeg n mVec idx.1 : ℤ) + 1 + (idx.2.1 : ℤ)
      if q.1 = 0 then 2 * (f idx.1).hcoeff l
      else (f idx.1).hcoeff (l - (q.1 : ℤ)) + (f idx.1).hcoeff (l + (q.1 : ℤ)) := by rfl

@[simp] theorem coe_chebHMatrixReal {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ)
    (i : Fin (multiIndexOrder mVec)) (q : Fin (multiIndexOrder mVec + 1)) :
    (chebHMatrixReal f n mVec i q : ℂ) = chebHMatrix f n mVec i q := by
  rw [chebHMatrixReal_def, chebHMatrix_apply]; dsimp only
  split_ifs <;> simp

/-- Real cofactor vector `chebCofactorReal` along row `0` of `chebDBordered`. -/
noncomputable def chebCofactorReal {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ)
    (q : Fin (multiIndexOrder mVec + 1)) : ℝ :=
  (-1 : ℝ) ^ q.1 * Matrix.det (fun (i₀ : Fin (multiIndexOrder mVec))
    (c₀ : Fin (multiIndexOrder mVec)) ↦ chebHMatrixReal f n mVec i₀ (q.succAbove c₀))

theorem chebCofactorReal_def {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ)
    (q : Fin (multiIndexOrder mVec + 1)) :
    chebCofactorReal f n mVec q = (-1 : ℝ) ^ q.1 * Matrix.det (fun
      (i₀ : Fin (multiIndexOrder mVec)) (c₀ : Fin (multiIndexOrder mVec)) ↦
        chebHMatrixReal f n mVec i₀ (q.succAbove c₀)) := by rfl

/-- Complex cofactor vector `chebCofactor` along row `0` of `chebDBordered`. -/
noncomputable def chebCofactor {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ)
    (q : Fin (multiIndexOrder mVec + 1)) : ℂ :=
  (-1 : ℂ) ^ q.1 * Matrix.det (fun (i₀ : Fin (multiIndexOrder mVec))
    (c₀ : Fin (multiIndexOrder mVec)) ↦ chebHMatrix f n mVec i₀ (q.succAbove c₀))

theorem chebCofactor_def {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ)
    (q : Fin (multiIndexOrder mVec + 1)) :
    chebCofactor f n mVec q = (-1 : ℂ) ^ q.1 * Matrix.det (fun
      (i₀ : Fin (multiIndexOrder mVec)) (c₀ : Fin (multiIndexOrder mVec)) ↦
        chebHMatrix f n mVec i₀ (q.succAbove c₀)) := by rfl

@[simp] theorem coe_chebCofactorReal {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ)
    (q : Fin (multiIndexOrder mVec + 1)) :
    (chebCofactorReal f n mVec q : ℂ) = chebCofactor f n mVec q := by
  let M : Matrix (Fin (multiIndexOrder mVec)) (Fin (multiIndexOrder mVec)) ℝ :=
    fun i₀ c₀ ↦ chebHMatrixReal f n mVec i₀ (q.succAbove c₀)
  rw [chebCofactorReal_def, chebCofactor_def]; push_cast
  rw [← Complex.ofRealHom_eq_coe,
    show Complex.ofRealHom M.det = (RingHom.mapMatrix Complex.ofRealHom M).det from
      RingHom.map_det _ _]
  congr 2; ext i₀ c₀
  change Complex.ofRealHom (chebHMatrixReal f n mVec i₀ (q.succAbove c₀)) =
    chebHMatrix f n mVec i₀ (q.succAbove c₀)
  rw [Complex.ofRealHom_eq_coe, coe_chebHMatrixReal]

theorem det_chebDBordered {A : Type*} [CommRing A] (φ : ℂ →+* A) {k : ℕ}
    (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ)
    (row : Fin (multiIndexOrder mVec + 1) → A) :
    (chebDBordered φ f n mVec row).det =
      ∑ q : Fin (multiIndexOrder mVec + 1), φ (chebCofactor f n mVec q) * row q := by
  rw [Matrix.det_succ_row_zero (chebDBordered φ f n mVec row)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  let M : Matrix (Fin (multiIndexOrder mVec)) (Fin (multiIndexOrder mVec)) ℂ :=
    fun i₀ c₀ ↦ chebHMatrix f n mVec i₀ (q.succAbove c₀)
  have hsub : (chebDBordered φ f n mVec row).submatrix Fin.succ q.succAbove =
      RingHom.mapMatrix φ M := by ext i₀ c₀; simp [M]; rfl
  rw [chebDBordered_zero, hsub, ← RingHom.map_det, chebCofactor_def]
  simp only [map_mul, map_pow, map_neg, map_one]; ring

/-- `chebCofactor f n mVec` always lies in `ker (chebHMatrix f n mVec).mulVecLin`. -/
theorem chebCofactor_mem_ker {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ) :
    chebCofactor f n mVec ∈ LinearMap.ker (chebHMatrix f n mVec).mulVecLin := by
  rw [LinearMap.mem_ker, funext_iff]; intro i
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply]
  have hdet := (det_chebDBordered (RingHom.id ℂ) f n mVec (fun q ↦ chebHMatrix f n mVec i q)).symm
  have hzero : (chebDBordered (RingHom.id ℂ) f n mVec
      (fun q ↦ chebHMatrix f n mVec i q)).det = 0 :=
    Matrix.det_zero_of_row_eq (i := (0 : Fin (multiIndexOrder mVec + 1))) (j := i.succ)
      (Fin.succ_ne_zero i).symm (by ext q; simp)
  simp only [RingHom.id_apply] at hdet; rw [hzero] at hdet; rw [← hdet]
  exact Finset.sum_congr rfl fun q _ ↦ mul_comm _ _

/-- Real direct determinantal denominator `chebQPolyReal : ℝ[X]` from `chebHMatrixReal`. -/
noncomputable def chebQPolyReal {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ) :
    ℝ[X] :=
  ∑ q : Fin (multiIndexOrder mVec + 1),
    Polynomial.C (chebCofactorReal f n mVec q) * Polynomial.Chebyshev.T ℝ (q.1 : ℤ)

theorem chebQPolyReal_def {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ) :
    chebQPolyReal f n mVec = ∑ q : Fin (multiIndexOrder mVec + 1),
      Polynomial.C (chebCofactorReal f n mVec q) * Polynomial.Chebyshev.T ℝ (q.1 : ℤ) := by rfl

/-- Complex direct determinantal denominator `chebQPoly : ℂ[X]` from `chebHMatrix`. -/
noncomputable def chebQPoly {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ) :
    ℂ[X] :=
  chebOfCoordVec (multiIndexOrder mVec) (chebCofactor f n mVec)

theorem chebQPoly_def {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ) :
    chebQPoly f n mVec = chebOfCoordVec (multiIndexOrder mVec) (chebCofactor f n mVec) := by rfl

theorem chebQPoly_eq_map {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ) :
    chebQPoly f n mVec = (chebQPolyReal f n mVec).map Complex.ofRealHom := by
  rw [chebQPolyReal_def, chebOfCoordVec_map_ofReal, chebQPoly_def]
  congr 1; funext q; exact (coe_chebCofactorReal f n mVec q).symm

theorem chebQPoly_mem_degreeLE {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ) :
    chebQPoly f n mVec ∈ Polynomial.degreeLE ℂ (multiIndexOrder mVec) :=
  chebOfCoordVec_mem_degreeLE _ _

/-- Bordered row vector realizing `chebMulCoeff _ _ _ f l` for all `l : ℕ`. -/
noncomputable def chebRowVecReal (f : ChebSeries) (l : ℕ) (m : ℕ) (q : Fin (m + 1)) : ℝ :=
  if l = 0 then f.hcoeff (q.1 : ℤ)
  else if q.1 = 0 then 2 * f.hcoeff (l : ℤ)
  else f.hcoeff ((l : ℤ) - (q.1 : ℤ)) + f.hcoeff ((l : ℤ) + (q.1 : ℤ))

theorem chebRowVecReal_def (f : ChebSeries) (l m : ℕ) (q : Fin (m + 1)) :
    chebRowVecReal f l m q = if l = 0 then f.hcoeff (q.1 : ℤ)
      else if q.1 = 0 then 2 * f.hcoeff (l : ℤ)
      else f.hcoeff ((l : ℤ) - (q.1 : ℤ)) + f.hcoeff ((l : ℤ) + (q.1 : ℤ)) := by rfl

/-- Real Chebyshev remainder determinant `d^{ch,j}_l`. -/
noncomputable def chebRemDetReal {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ)
    (j : Fin k) (l : ℕ) : ℝ :=
  ∑ q : Fin (multiIndexOrder mVec + 1),
    chebCofactorReal f n mVec q * chebRowVecReal (f j) l (multiIndexOrder mVec) q

theorem chebRemDetReal_def {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ)
    (j : Fin k) (l : ℕ) :
    chebRemDetReal f n mVec j l = ∑ q : Fin (multiIndexOrder mVec + 1),
      chebCofactorReal f n mVec q * chebRowVecReal (f j) l (multiIndexOrder mVec) q := by rfl

/-- Complex Chebyshev remainder determinant `d^{ch,j}_l = (chebDBordered ...).det`. -/
noncomputable def chebRemDet {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ)
    (j : Fin k) (l : ℕ) : ℂ :=
  (chebDBordered (RingHom.id ℂ) f n mVec
    (fun q ↦ (chebRowVecReal (f j) l (multiIndexOrder mVec) q : ℂ))).det

theorem chebRemDet_def {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ)
    (j : Fin k) (l : ℕ) :
    chebRemDet f n mVec j l = (chebDBordered (RingHom.id ℂ) f n mVec
      (fun q ↦ (chebRowVecReal (f j) l (multiIndexOrder mVec) q : ℂ))).det := by rfl

@[simp] theorem coe_chebRemDetReal {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ)
    (j : Fin k) (l : ℕ) :
    (chebRemDetReal f n mVec j l : ℂ) = chebRemDet f n mVec j l := by
  rw [chebRemDetReal_def, chebRemDet_def, det_chebDBordered]; push_cast
  refine Finset.sum_congr rfl fun q _ ↦ ?_; simp [coe_chebCofactorReal]

theorem chebRemDet_eq_chebMulCoeff {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ)
    (j : Fin k) (l : ℕ) :
    chebRemDet f n mVec j l =
      chebMulCoeff (multiIndexOrder mVec) (chebQPoly f n mVec)
        (chebQPoly_mem_degreeLE f n mVec) (f j) l := by
  rw [chebRemDet_def, det_chebDBordered, chebMulCoeff_def]
  simp only [RingHom.id_apply, chebQPoly_def, chebyshevReprCoeff_chebOfCoordVec]
  by_cases hl : l = 0
  · subst hl; simp only [↓reduceIte, chebRowVecReal_def]
  · simp only [hl, ↓reduceIte, chebRowVecReal_def, Fin.sum_univ_succ, Fin.val_zero,
      Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.cast_add, Nat.cast_one]
    congr 1; · push_cast; ring
    · exact Finset.sum_congr rfl fun q _ ↦ by push_cast; ring

theorem chebRemDet_eq_zero_of_lt_le {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ)
    (j : Fin k) {l : ℕ} (hlt : hermiteNumDeg n mVec j < l) (hle : l ≤ n + multiIndexOrder mVec) :
    chebRemDet f n mVec j l = 0 := by
  rw [chebRemDet_eq_chebMulCoeff,
    chebMulCoeff_congr _ (chebQPoly_def f n mVec) _ (chebOfCoordVec_mem_degreeLE _ _)]
  exact (mem_ker_chebHMatrix_iff f n mVec _).mp (chebCofactor_mem_ker f n mVec) j l hlt hle

/-- Real direct determinantal numerator `chebPPolyReal : ℝ[X]`. -/
noncomputable def chebPPolyReal {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ)
    (j : Fin k) : ℝ[X] :=
  ∑ l : Fin (hermiteNumDeg n mVec j + 1),
    Polynomial.C (chebRemDetReal f n mVec j l.1) * Polynomial.Chebyshev.T ℝ (l.1 : ℤ)

theorem chebPPolyReal_def {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ) (j : Fin k) :
    chebPPolyReal f n mVec j = ∑ l : Fin (hermiteNumDeg n mVec j + 1),
      Polynomial.C (chebRemDetReal f n mVec j l.1) * Polynomial.Chebyshev.T ℝ (l.1 : ℤ) := by rfl

/-- Complex direct determinantal numerator `chebPPoly : ℂ[X]`. -/
noncomputable def chebPPoly {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ)
    (j : Fin k) : ℂ[X] :=
  chebOfCoordVec (hermiteNumDeg n mVec j) fun l ↦ chebRemDet f n mVec j l.1

theorem chebPPoly_def {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ) (j : Fin k) :
    chebPPoly f n mVec j =
      chebOfCoordVec (hermiteNumDeg n mVec j) fun l ↦ chebRemDet f n mVec j l.1 := by rfl

theorem chebPPoly_eq_map {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ) (j : Fin k) :
    chebPPoly f n mVec j = (chebPPolyReal f n mVec j).map Complex.ofRealHom := by
  rw [chebPPolyReal_def, chebOfCoordVec_map_ofReal, chebPPoly_def]
  congr 1; funext l; exact (coe_chebRemDetReal f n mVec j l.1).symm

theorem chebPPoly_mem_degreeLE {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ) (mVec : Fin k → ℕ)
    (j : Fin k) : chebPPoly f n mVec j ∈ Polynomial.degreeLE ℂ (hermiteNumDeg n mVec j) :=
  chebOfCoordVec_mem_degreeLE _ _

private lemma exists_chebCofactor_ne_zero_of_rank_eq {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ)
    (mVec : Fin k → ℕ) (hrank : (chebHMatrix f n mVec).rank = multiIndexOrder mVec) :
    ∃ s : Fin (multiIndexOrder mVec + 1), chebCofactor f n mVec s ≠ 0 := by
  set m := multiIndexOrder mVec; set A := chebHMatrix f n mVec
  obtain ⟨rIdx, cIdx, hdet⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp hrank.ge
  let σr : Fin m ≃ Fin m :=
    Equiv.ofBijective rIdx ((Fintype.bijective_iff_injective_and_card rIdx).mpr
      ⟨rIdx.injective, rfl⟩)
  have hcard : (Finset.univ.map cIdx)ᶜ.card = 1 := by
    rw [Finset.card_compl, Finset.card_map, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    omega
  obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hcard
  have hrange : Set.range cIdx = Set.range s.succAbove := by
    have hmap : Finset.univ.map cIdx = Finset.univ.map s.succAboveEmb := by
      have hsub : Finset.univ.map s.succAboveEmb ⊆ Finset.univ.map cIdx := by
        intro x hx; rw [← compl_compl (Finset.univ.map cIdx), hs, Finset.mem_compl,
          Finset.mem_singleton]
        obtain ⟨k₀, -, rfl⟩ := Finset.mem_map.mp hx; exact Fin.succAbove_ne s k₀
      exact (Finset.eq_of_subset_of_card_le hsub (by simp)).symm
    simpa [Finset.coe_map] using
      congrArg (fun t : Finset (Fin (m + 1)) ↦ (t : Set (Fin (m + 1)))) hmap
  let ec : Fin m ≃ Set.range cIdx := Equiv.ofInjective cIdx cIdx.injective
  let es : Fin m ≃ Set.range s.succAbove :=
    Equiv.ofInjective s.succAbove (Fin.strictMono_succAbove s).injective
  let esub : Set.range cIdx ≃ Set.range s.succAbove :=
    ⟨fun y ↦ ⟨y.1, hrange ▸ y.2⟩, fun y ↦ ⟨y.1, hrange.symm ▸ y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let σc : Fin m ≃ Fin m := ec.trans (esub.trans es.symm)
  have hc_eq : (cIdx : Fin m → Fin (m + 1)) = s.succAbove ∘ σc := funext fun x ↦ by
    change cIdx x = (Subtype.val : Set.range s.succAbove → Fin (m + 1))
      (es (es.symm (esub (ec x))))
    rw [es.apply_symm_apply]; rfl
  let M : Matrix (Fin m) (Fin m) ℂ := fun i₀ c₀ ↦ A i₀ (s.succAbove c₀)
  have hsub : A.submatrix rIdx cIdx = M.submatrix σr σc := by
    ext i₀ c₀; dsimp [M, σr]; rw [hc_eq]; rfl
  have hMdet : M.det ≠ 0 := fun h0 ↦ ((Matrix.det_eq_zero_iff_rank_lt_card (A := M)).mp h0).ne
    (by rw [← Matrix.rank_submatrix M σr σc, ← hsub, Matrix.rank_of_det_ne_zero hdet])
  exact ⟨s, by rw [chebCofactor_def]; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hMdet⟩

/-- Explicit direct determinantal solution `(chebPPoly, chebQPoly)` when `rank chebHMatrix = m`. -/
theorem isChebHermitePadeApprox_chebPPoly_chebQPoly_of_rank_eq {k : ℕ} {f : Fin k → ChebSeries}
    {n : ℕ} {mVec : Fin k → ℕ}
    (hrank : (chebHMatrix f n mVec).rank = multiIndexOrder mVec) :
    chebQPoly f n mVec ≠ 0 ∧
      IsChebHermitePadeApprox f n mVec (chebPPoly f n mVec) (chebQPoly f n mVec) := by
  obtain ⟨s, hs⟩ := exists_chebCofactor_ne_zero_of_rank_eq f n mVec hrank
  have hsol := isChebHermitePadeApprox_of_mem_ker f n mVec (chebCofactor f n mVec)
    (fun h0 ↦ hs (congrFun h0 s)) (chebCofactor_mem_ker f n mVec)
  have hP : (fun j ↦ chebOfCoordVec (hermiteNumDeg n mVec j)
      fun l ↦ chebMulCoeff (multiIndexOrder mVec) (chebOfCoordVec (multiIndexOrder mVec)
        (chebCofactor f n mVec)) (chebOfCoordVec_mem_degreeLE _ _) (f j) l.1) =
      chebPPoly f n mVec := funext fun j ↦ by
    rw [chebPPoly_def]; congr 1; funext l
    rw [chebRemDet_eq_chebMulCoeff,
      chebMulCoeff_congr _ (chebQPoly_def f n mVec) _ (chebOfCoordVec_mem_degreeLE _ _)]
  have hsol' : IsChebHermitePadeApprox f n mVec (chebPPoly f n mVec) (chebQPoly f n mVec) := by
    change IsChebHermitePadeApprox f n mVec _ (chebOfCoordVec _ _) at hsol
    rwa [chebQPoly_def, ← hP]
  exact ⟨(isChebHermitePadeApprox_iff _ _ _ _ _).mp hsol' |>.1, hsol'⟩

/-- Uniqueness up to a nonzero scalar multiple of `(chebPPoly, chebQPoly)` when
`rank chebHMatrix = m`. -/
theorem chebHermitePade_eq_smul_chebPPoly_chebQPoly_of_rank_eq {k : ℕ} {f : Fin k → ChebSeries}
    {n : ℕ} {mVec : Fin k → ℕ}
    (hrank : (chebHMatrix f n mVec).rank = multiIndexOrder mVec)
    {P : Fin k → ℂ[X]} {Q : ℂ[X]} (hPQ : IsChebHermitePadeApprox f n mVec P Q) :
    ∃ μ : ℂ, μ ≠ 0 ∧ Q = Polynomial.C μ * chebQPoly f n mVec ∧
      ∀ j : Fin k, P j = Polynomial.C μ * chebPPoly f n mVec j := by
  rw [isChebHermitePadeApprox_iff] at hPQ; rcases hPQ with ⟨hQ0, hQmem, hPmem, hvan⟩
  set m := multiIndexOrder mVec; let u := chebCofactor f n mVec
  obtain ⟨s, hs⟩ := exists_chebCofactor_ne_zero_of_rank_eq f n mVec hrank
  have hu0 : u ≠ 0 := fun h0 ↦ hs (congrFun h0 s)
  let L := (chebHMatrix f n mVec).mulVecLin
  have hker_dim : Module.finrank ℂ L.ker = 1 := by
    have hbal := L.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hbal
    have hr : Module.finrank ℂ (LinearMap.range L) = m := hrank; omega
  have hspan_eq : Submodule.span ℂ ({u} : Set (Fin (m + 1) → ℂ)) = L.ker :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (chebCofactor_mem_ker f n mVec)))
      (by rw [finrank_span_singleton hu0, hker_dim])
  let v : Fin (m + 1) → ℂ := fun p ↦ chebyshevReprCoeff m Q hQmem p
  have hv_mem : v ∈ L.ker := by
    rw [mem_ker_chebHMatrix_iff]; intro j l hlt hle
    have hQeq : chebOfCoordVec m v = Q := by
      rw [chebOfCoordVec_def]
      exact (Polynomial.Chebyshev.eq_sum_chebyshevReprCoeff_mul_T hQmem).symm
    have hv' := hvan j l hle
    rw [chebPolyCoeff_of_lt _ _ _ hlt, sub_zero] at hv'
    rwa [show chebMulCoeff m (chebOfCoordVec m v) (chebOfCoordVec_mem_degreeLE m v) (f j) l =
        chebMulCoeff m Q hQmem (f j) l by congr 1]
  rw [← hspan_eq, Submodule.mem_span_singleton] at hv_mem; rcases hv_mem with ⟨μ, hμv⟩
  have hQ_eq : Q = Polynomial.C μ * chebQPoly f n mVec := by
    rw [chebQPoly_def, ← chebOfCoordVec_C_mul]
    rw [Polynomial.Chebyshev.eq_sum_chebyshevReprCoeff_mul_T hQmem, ← chebOfCoordVec_def]
    congr 1; exact funext fun p ↦ (congrFun hμv p).symm
  have hμ0 : μ ≠ 0 := fun h0 ↦ hQ0 (by rw [hQ_eq, h0, map_zero, zero_mul])
  have hP_eq : ∀ j : Fin k, P j = Polynomial.C μ * chebPPoly f n mVec j := fun j ↦ by
    rw [Polynomial.Chebyshev.eq_sum_chebyshevReprCoeff_mul_T (hPmem j), chebPPoly_def,
      ← chebOfCoordVec_C_mul, chebOfCoordVec_def]
    refine Finset.sum_congr rfl fun l _ ↦ ?_; congr 2
    have hl_le : l.1 ≤ n + m := (Nat.lt_succ_iff.mp l.2).trans (by
      rw [PowerSeries.hermiteNumDeg_def]; exact Nat.sub_le _ _)
    have h1 := sub_eq_zero.mp (hvan j l.1 hl_le)
    rw [chebPolyCoeff_of_le _ _ _ (Nat.lt_succ_iff.mp l.2)] at h1
    have hμQ : Polynomial.C μ * chebQPoly f n mVec ∈ Polynomial.degreeLE ℂ m := hQ_eq ▸ hQmem
    rw [← h1, show chebMulCoeff m Q hQmem (f j) l.1 =
        chebMulCoeff m (Polynomial.C μ * chebQPoly f n mVec) hμQ (f j) l.1 by congr 1,
      chebMulCoeff_C_mul _ μ (chebQPoly_mem_degreeLE f n mVec) hμQ,
      chebRemDet_eq_chebMulCoeff]
  exact ⟨μ, hμ0, hQ_eq, hP_eq⟩

/-- Analytic Chebyshev residual expansion on `[-1, 1]` for `(chebPPoly, chebQPoly)`. -/
theorem hasSum_chebQPoly_sub_chebPPoly {k : ℕ} (f : Fin k → ChebSeries) {fn : Fin k → ℝ → ℝ}
    (n : ℕ) (mVec : Fin k → ℕ) (j : Fin k) (hconv : (f j).ConvergesTo (fn j))
    (habs : Summable (fun l : ℕ ↦ |(f j).a l|)) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    HasSum (fun p : {p : ℕ // n + multiIndexOrder mVec + 1 ≤ p} ↦
        chebRemDet f n mVec j p.1 * (Polynomial.Chebyshev.T ℂ (p.1 : ℤ)).eval (x : ℂ))
      ((chebQPoly f n mVec).eval (x : ℂ) * (fn j x : ℂ) -
        (chebPPoly f n mVec j).eval (x : ℂ)) := by
  set m := multiIndexOrder mVec
  have hfull := hasSum_chebMulCoeff m (chebQPoly f n mVec) (chebQPoly_mem_degreeLE f n mVec)
    (f j) hconv habs hx
  let s : Finset ℕ := Finset.range (n + m + 1)
  have hPsum : (chebPPoly f n mVec j).eval (x : ℂ) = ∑ l ∈ s,
      chebMulCoeff m (chebQPoly f n mVec) (chebQPoly_mem_degreeLE f n mVec) (f j) l *
        (Polynomial.Chebyshev.T ℂ (l : ℤ)).eval (x : ℂ) := by
    rw [chebPPoly_def, chebOfCoordVec_def, Polynomial.eval_finsetSum,
      ← Finset.sum_subset (s₁ := Finset.range (hermiteNumDeg n mVec j + 1)) (s₂ := s)
        (fun l hl ↦ Finset.mem_range.mpr (by
          rw [Finset.mem_range] at hl; rw [PowerSeries.hermiteNumDeg_def] at hl; omega))
        (fun l hl hnot ↦ by
          rw [Finset.mem_range] at hl hnot
          rw [← chebRemDet_eq_chebMulCoeff, chebRemDet_eq_zero_of_lt_le f n mVec j
            (by omega) (by omega), zero_mul]),
      Finset.sum_range]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, chebRemDet_eq_chebMulCoeff]
  have hfull' : HasSum (fun l : ℕ ↦ chebMulCoeff m (chebQPoly f n mVec)
      (chebQPoly_mem_degreeLE f n mVec) (f j) l *
        (Polynomial.Chebyshev.T ℂ (l : ℤ)).eval (x : ℂ))
      (((chebQPoly f n mVec).eval (x : ℂ) * (fn j x : ℂ) -
        (chebPPoly f n mVec j).eval (x : ℂ)) +
        ∑ l ∈ s, chebMulCoeff m (chebQPoly f n mVec) (chebQPoly_mem_degreeLE f n mVec) (f j) l *
          (Polynomial.Chebyshev.T ℂ (l : ℤ)).eval (x : ℂ)) := by
    simpa [← hPsum] using hfull
  have hcompl := (Finset.hasSum_compl_iff s).mpr hfull'
  let e : {p : ℕ // n + m + 1 ≤ p} ≃ ↥(sᶜ : Set ℕ) :=
    { toFun := fun p ↦ ⟨p.1, by simp only [Set.mem_compl_iff, Finset.mem_coe, s,
        Finset.mem_range, not_lt]; exact p.2⟩
      invFun := fun p ↦ ⟨p.1, by have := p.2; simp only [Set.mem_compl_iff, Finset.mem_coe, s,
        Finset.mem_range, not_lt] at this; exact this⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine (e.hasSum_iff.mpr hcompl).congr_fun fun p ↦ ?_
  dsimp [e]; rw [chebRemDet_eq_chebMulCoeff]

end DirectChebDeterminants

section MainChebLinearTheorems

/-- **Sharp repair of Theorem 5**: for any `(n, mVec)`, Problem `A^{ch}` has a
unique solution (up to a nonzero complex scalar) iff `(chebHMatrix f n mVec).rank =
multiIndexOrder mVec`. -/
theorem hasUniqueChebHermitePade_iff_rank_chebHMatrix {k : ℕ} (f : Fin k → ChebSeries)
    (n : ℕ) (mVec : Fin k → ℕ) :
    HasUniqueChebHermitePade f n mVec ↔
      (chebHMatrix f n mVec).rank = multiIndexOrder mVec := by
  set m := multiIndexOrder mVec
  constructor
  · intro huniq; by_contra hne
    have hlt : (chebHMatrix f n mVec).rank < m :=
      lt_of_le_of_ne (chebHMatrix f n mVec).rank_le_height hne
    let L := (chebHMatrix f n mVec).mulVecLin
    have hbal := L.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hbal
    have hker_ge : 2 ≤ Module.finrank ℂ L.ker := by
      change Module.finrank ℂ (LinearMap.range L) < m at hlt; omega
    rw [hasUniqueChebHermitePade_iff] at huniq
    rcases huniq with ⟨Q₀, P₀, hPQ₀, hAll⟩
    have hQ₀mem := (isChebHermitePadeApprox_iff _ _ _ _ _).mp hPQ₀ |>.2.1
    let u₀ : Fin (m + 1) → ℂ := fun p ↦ chebyshevReprCoeff m Q₀ hQ₀mem p
    have hnot_le : ¬ L.ker ≤ Submodule.span ℂ ({u₀} : Set (Fin (m + 1) → ℂ)) := fun hsub ↦ by
      have hf := Submodule.finrank_mono hsub
      have hsp : Module.finrank ℂ (Submodule.span ℂ ({u₀} : Set (Fin (m + 1) → ℂ))) ≤ 1 := by
        by_cases hu : u₀ = 0
        · rw [hu, Submodule.span_eq_bot.mpr (by simp), finrank_bot]; exact Nat.zero_le 1
        · rw [finrank_span_singleton hu]
      have hcontra := hker_ge.trans (hf.trans hsp); omega
    obtain ⟨v, hvker, hvnot⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
    have hv0 : v ≠ 0 := fun h0 ↦ hvnot (h0 ▸ Submodule.zero_mem _)
    obtain ⟨μ, _, hQeq, _⟩ := hAll _ _ (isChebHermitePadeApprox_of_mem_ker f n mVec v hv0 hvker)
    apply hvnot; rw [Submodule.mem_span_singleton]; refine ⟨μ, ?_⟩; ext p
    have hμQ₀ : Polynomial.C μ * Q₀ ∈ Polynomial.degreeLE ℂ m :=
      hQeq ▸ chebOfCoordVec_mem_degreeLE m v
    have hcoeff_eq : ∀ {A B : ℂ[X]} (h : A = B) (hA : A ∈ Polynomial.degreeLE ℂ m)
        (hB : B ∈ Polynomial.degreeLE ℂ m),
        chebyshevReprCoeff m A hA p = chebyshevReprCoeff m B hB p := by
      rintro A _ rfl _ _; rfl
    have hc := hcoeff_eq hQeq (chebOfCoordVec_mem_degreeLE m v) hμQ₀
    rw [chebyshevReprCoeff_chebOfCoordVec, chebyshevReprCoeff_C_mul' m μ hQ₀mem hμQ₀] at hc
    exact hc.symm
  · intro hrank
    obtain ⟨_, hsol⟩ := isChebHermitePadeApprox_chebPPoly_chebQPoly_of_rank_eq hrank
    rw [hasUniqueChebHermitePade_iff]
    exact ⟨chebQPoly f n mVec, chebPPoly f n mVec, hsol,
      fun _ _ hPQ' ↦ chebHermitePade_eq_smul_chebPPoly_chebQPoly_of_rank_eq hrank hPQ'⟩

/-- **Theorem 5 sufficiency and Corollary 4**: if `(n, mVec)` is weakly normal for
`toTrigSeries`, then Problem `A^{ch}` has a unique solution, `(chebTrigPPoly, chebTrigQPoly)`
solves it (giving Eqs. (38)–(40)), every solution is a nonzero scalar multiple of it, and both
`(chebTrigPPoly, chebTrigQPoly)` and `(chebPPoly, chebQPoly)` have real coefficients. -/
theorem hasUniqueChebHermitePade_of_isWeaklyNormal {k : ℕ} {f : Fin k → ChebSeries} {n : ℕ}
    {mVec : Fin k → ℕ}
    (hwn : IsWeaklyNormal (fun j ↦ (f j).toTrigSeries.fourierCoeff) n mVec) :
    HasUniqueChebHermitePade f n mVec ∧
      IsChebHermitePadeApprox f n mVec (chebTrigPPoly f n mVec) (chebTrigQPoly f n mVec) ∧
      (chebTrigQPoly f n mVec = (chebTrigQPolyReal f n mVec).map Complex.ofRealHom ∧
        ∀ j : Fin k, chebTrigPPoly f n mVec j =
          (chebTrigPPolyReal f n mVec j).map Complex.ofRealHom) ∧
      (∀ d : ℕ, ((chebTrigQPoly f n mVec).coeff d).im = 0 ∧
        ∀ j : Fin k, ((chebTrigPPoly f n mVec j).coeff d).im = 0) ∧
      ∀ (P : Fin k → ℂ[X]) (Q : ℂ[X]), IsChebHermitePadeApprox f n mVec P Q →
        ∃ μ : ℂ, μ ≠ 0 ∧ Q = Polynomial.C μ * chebTrigQPoly f n mVec ∧
          ∀ j : Fin k, P j = Polynomial.C μ * chebTrigPPoly f n mVec j := by
  set c := fun j ↦ (f j).toTrigSeries.fourierCoeff
  have hrank : (chebHMatrix f n mVec).rank = multiIndexOrder mVec :=
    ((isWeaklyNormal_toTrigSeries_iff f n mVec).mp hwn).2.1
  have huniq := (hasUniqueChebHermitePade_iff_rank_chebHMatrix f n mVec).mpr hrank
  obtain ⟨_, hTsol⟩ := isTrigHermitePadeApprox_trigPPoly_trigQPoly_of_isWeaklyNormal hwn
  have hCsol : IsChebHermitePadeApprox f n mVec (chebTrigPPoly f n mVec)
      (chebTrigQPoly f n mVec) :=
    isChebHermitePadeApprox_evenLaurentToCheb hTsol
      (fun p ↦ (trigQPoly_coeff_neg_of_toTrigSeries f n mVec p).1)
  refine ⟨huniq, hCsol, ⟨chebTrigQPoly_eq_map f n mVec, fun j ↦ chebTrigPPoly_eq_map f n mVec j⟩,
    fun d ↦ ⟨by rw [chebTrigQPoly_eq_map]; exact coeff_map_ofReal_im _ d,
      fun j ↦ by rw [chebTrigPPoly_eq_map]; exact coeff_map_ofReal_im _ d⟩,
    fun P Q hPQ ↦ ?_⟩
  rw [hasUniqueChebHermitePade_iff] at huniq
  rcases huniq with ⟨Q₀, P₀, hPQ₀, hAll⟩
  rcases hAll _ _ hCsol with ⟨μ₁, hμ₁, hQ₁, hP₁⟩
  rcases hAll Q P hPQ with ⟨μ₂, hμ₂, hQ₂, hP₂⟩
  refine ⟨μ₂ / μ₁, div_ne_zero hμ₂ hμ₁, ?_, fun j ↦ ?_⟩
  · rw [hQ₂, hQ₁, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hμ₁]
  · rw [hP₂ j, hP₁ j, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hμ₁]

/-- **Corollary 6**: if `(n, mVec)` is weakly normal for `toTrigSeries`, then the
linear Hermite–Chebyshev approximations `chebHermitePadeRatio P Q j x` are uniquely determined. -/
theorem chebHermitePadeRatio_unique_of_isWeaklyNormal {k : ℕ} {f : Fin k → ChebSeries} {n : ℕ}
    {mVec : Fin k → ℕ}
    (hwn : IsWeaklyNormal (fun j ↦ (f j).toTrigSeries.fourierCoeff) n mVec)
    {P₁ P₂ : Fin k → ℂ[X]} {Q₁ Q₂ : ℂ[X]} (h₁ : IsChebHermitePadeApprox f n mVec P₁ Q₁)
    (h₂ : IsChebHermitePadeApprox f n mVec P₂ Q₂) (j : Fin k) (x : ℂ) :
    chebHermitePadeRatio P₁ Q₁ j x = chebHermitePadeRatio P₂ Q₂ j x :=
  chebHermitePadeRatio_unique (hasUniqueChebHermitePade_of_isWeaklyNormal hwn).1 h₁ h₂ j x

/-- Sharp version of Corollary 6: full rank of `chebHMatrix` suffices for
uniqueness of linear Hermite–Chebyshev rational approximations `chebHermitePadeRatio`. -/
theorem chebHermitePadeRatio_unique_of_rank_eq {k : ℕ} {f : Fin k → ChebSeries} {n : ℕ}
    {mVec : Fin k → ℕ} (hrank : (chebHMatrix f n mVec).rank = multiIndexOrder mVec)
    {P₁ P₂ : Fin k → ℂ[X]} {Q₁ Q₂ : ℂ[X]} (h₁ : IsChebHermitePadeApprox f n mVec P₁ Q₁)
    (h₂ : IsChebHermitePadeApprox f n mVec P₂ Q₂) (j : Fin k) (x : ℂ) :
    chebHermitePadeRatio P₁ Q₁ j x = chebHermitePadeRatio P₂ Q₂ j x :=
  chebHermitePadeRatio_unique
    ((hasUniqueChebHermitePade_iff_rank_chebHMatrix f n mVec).mpr hrank) h₁ h₂ j x

/-- **Corollary 5 sufficiency**: if `toTrigSeries` is weakly perfect, then Problem `A^{ch}` has a
unique solution for every multi-index `(n, mVec)`. -/
theorem forall_hasUniqueChebHermitePade_of_isWeaklyPerfect {k : ℕ} {f : Fin k → ChebSeries}
    (hwp : IsWeaklyPerfect (fun j ↦ (f j).toTrigSeries.fourierCoeff)) :
    ∀ (n : ℕ) (mVec : Fin k → ℕ), HasUniqueChebHermitePade f n mVec := fun n mVec ↦ by
  by_cases hm0 : mVec = 0
  · subst hm0; exact hasUniqueChebHermitePade_zero f n
  · exact (hasUniqueChebHermitePade_of_isWeaklyNormal
      ((isWeaklyPerfect_iff _).mp hwp n mVec hm0)).1

/-- **Sharp repair of Corollary 5**: Problem `A^{ch}` has a unique solution for every
`(n, mVec)` iff `(chebHMatrix f n mVec).rank = multiIndexOrder mVec` for every `(n, mVec)`. -/
theorem forall_hasUniqueChebHermitePade_iff_forall_rank_chebHMatrix {k : ℕ}
    (f : Fin k → ChebSeries) :
    (∀ (n : ℕ) (mVec : Fin k → ℕ), HasUniqueChebHermitePade f n mVec) ↔
      ∀ (n : ℕ) (mVec : Fin k → ℕ), (chebHMatrix f n mVec).rank = multiIndexOrder mVec :=
  forall₂_congr fun n mVec ↦ hasUniqueChebHermitePade_iff_rank_chebHMatrix f n mVec

/-- **Remark 5 (`L929–931`)**: polynomials matching the `arccos` formulas (38) and (39) on
`[-1, 1]` are uniquely determined on all of `ℂ` by analytic continuation (polynomial identity). -/
theorem chebTrig_analyticContinuation_unique {k : ℕ} (f : Fin k → ChebSeries) (n : ℕ)
    (mVec : Fin k → ℕ) {Q : ℂ[X]} {P : Fin k → ℂ[X]}
    (hQ : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      Q.eval (x : ℂ) = trigDDet (fun j ↦ (f j).toTrigSeries.fourierCoeff) n mVec (Real.arccos x))
    (hP : ∀ (j : Fin k) (x : ℝ), x ∈ Set.Icc (-1 : ℝ) 1 →
      (P j).eval (x : ℂ) =
        evalTrig (trigPPoly (fun i ↦ (f i).toTrigSeries.fourierCoeff) n mVec j)
          (Real.arccos x)) :
    Q = chebTrigQPoly f n mVec ∧ ∀ j : Fin k, P j = chebTrigPPoly f n mVec j := by
  have hval := eval_chebTrig_eq_evalTrig f n mVec
  have hinf : ((Set.Icc (-1 : ℝ) 1).image (fun x : ℝ ↦ (x : ℂ))).Infinite :=
    (Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).image fun _ _ _ _ h ↦ Complex.ofReal_injective h
  refine ⟨Polynomial.eq_of_infinite_eval_eq Q (chebTrigQPoly f n mVec) (hinf.mono ?_),
    fun j ↦ Polynomial.eq_of_infinite_eval_eq (P j) (chebTrigPPoly f n mVec j) (hinf.mono ?_)⟩
  · rintro _ ⟨x, hx, rfl⟩; exact (hQ x hx).trans (hval.2.2.1 x hx).symm
  · rintro _ ⟨x, hx, rfl⟩; exact (hP j x hx).trans (hval.2.2.2 j x hx).symm

end MainChebLinearTheorems

end Papers.arxiv_2507_15672
