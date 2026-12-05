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

public import PaperLib.Analysis.Fourier.TrigonometricPolynomial
public import Papers.arxiv_2507_15672.ChebyshevSeries
public import Papers.arxiv_2507_15672.TrigonometricHermiteJacobi

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Nonlinear Hermite–Chebyshev Approximations, `F_{k,γ}`, and Theorem 6 (Section 3.2)

Formalization of Section 3.2 (Definition 11, system `F_{k,\gamma}`, Theorem 6,
and the Chebyshev part of Remark 6) of Starovoitov, Kruglikov, and
Osnach (`arXiv:2507.15672`), proved under standard Lean axioms.

Includes sharp repairs and counterexamples for the two slips in line 1002 of Theorem 6:
* Integrand notation typo `T_γ(t)` vs. the Aptekarev weight `U_γ(t)` (`aptekarevWeight`).
* Domain restriction: the Laplace integral representation of `Q̂^{ch}_m(x; F_{k,γ})` holds on
  `0 < x ≤ 1` (`chebMLDenPoly_eq_laplace_integral`) and diverges on `-1 ≤ x ≤ 0` when
  `1 ≤ n + m + γ` (`not_integrableOn_chebML_laplace_of_nonpos`,
  `not_t10_laplace_integral_at_neg_one`).

## Main declarations

* `chebHermiteJacobiRatio`, `IsChebHermiteJacobiApprox`, `isChebHermiteJacobiApprox_of_realPoly`:
  Definition 11 nonlinear Hermite–Chebyshev approximations.
* `chebMittagLefflerSeries`, `chebMittagLefflerVal`, `systemFSeries`, `systemF`: Chebyshev
  Mittag–Leffler system `F_{k,\gamma}` and pointwise convergence on `[-1, 1]`.
* `chebMLDenPolyReal`, `chebMLDenPoly`, `chebMLNumPolyReal`, `chebMLNumPoly`,
  `chebMLNumPolyReal_eval_re`, `chebML_ratio_eq_re_div`: explicit algebraic Chebyshev
  approximants and Remark 6 (`L1014`).
* `chebMLDenPoly_eq_laplace_integral`, `not_integrableOn_chebML_laplace_of_nonpos`,
  `not_t10_laplace_integral_at_neg_one`: repaired Laplace formula on `0 < x ≤ 1` and divergence
  counterexample on `[-1, 0]`.
* `chebML_isChebHermiteJacobiApprox`, `chebML_hermitePade_ne_hermiteJacobi`, `theorem_t10`:
  existence, representation, and strict non-coincidence with linear Hermite–Chebyshev
  approximations (Theorem 6).
-/

public section

open Filter MeasureTheory Polynomial PowerSeries Set
open scoped BigOperators ComplexConjugate LaurentPolynomial Matrix Polynomial

namespace Papers.arxiv_2507_15672

/-! ### Section 1: Definition 11 -/

section Def12

/-- Nonlinear Hermite–Chebyshev rational fraction
`\widehat{\pi}^{ch}_j(x) = \widehat{P}_j(x) / \widehat{Q}_m(x)` (Definition 11). -/
noncomputable def chebHermiteJacobiRatio {k : ℕ} (P : Fin k → ℂ[X]) (Q : ℂ[X])
    (j : Fin k) (x : ℂ) : ℂ := (P j).eval x / Q.eval x

theorem chebHermiteJacobiRatio_def {k : ℕ} (P : Fin k → ℂ[X]) (Q : ℂ[X]) (j : Fin k) (x : ℂ) :
    chebHermiteJacobiRatio P Q j x = (P j).eval x / Q.eval x := by rfl

/-- Nonlinear Hermite–Chebyshev approximations (Definition 11): `Q ≠ 0`, degree bounds
`Q ∈ degreeLE m`, `P j ∈ degreeLE n_j`, `Q(x) ≠ 0` on `[-1, 1]`, each `P_j(x) / Q(x)` admits a
convergent Chebyshev series on `[-1, 1]`, and each remainder `fn j x - P_j(x) / Q(x)` expands as a
convergent Chebyshev series starting at `T_{n+m+1}(x)` on `[-1, 1]`. -/
def IsChebHermiteJacobiApprox {k : ℕ} (fn : Fin k → ℝ → ℝ) (n : ℕ) (mVec : Fin k → ℕ)
    (P : Fin k → ℂ[X]) (Q : ℂ[X]) : Prop :=
  Q ≠ 0 ∧ Q ∈ Polynomial.degreeLE ℂ (PowerSeries.multiIndexOrder mVec) ∧
    (∀ j : Fin k, P j ∈ Polynomial.degreeLE ℂ (PowerSeries.hermiteNumDeg n mVec j)) ∧
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, Q.eval (x : ℂ) ≠ 0) ∧
    (∀ j : Fin k, ∃ aPi : ℕ → ℂ, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      HasSum (fun l : ℕ ↦ aPi l * (Polynomial.Chebyshev.T ℂ (l : ℤ)).eval (x : ℂ))
        ((P j).eval (x : ℂ) / Q.eval (x : ℂ))) ∧
    ∀ j : Fin k, ∃ aR : ℕ → ℂ, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      HasSum (fun l : ℕ ↦ aR l *
          (Polynomial.Chebyshev.T ℂ
            ((n + PowerSeries.multiIndexOrder mVec + 1 + l : ℕ) : ℤ)).eval (x : ℂ))
        ((fn j x : ℂ) - (P j).eval (x : ℂ) / Q.eval (x : ℂ))

theorem isChebHermiteJacobiApprox_def {k : ℕ} (fn : Fin k → ℝ → ℝ) (n : ℕ) (mVec : Fin k → ℕ)
    (P : Fin k → ℂ[X]) (Q : ℂ[X]) :
    IsChebHermiteJacobiApprox fn n mVec P Q =
      (Q ≠ 0 ∧ Q ∈ Polynomial.degreeLE ℂ (PowerSeries.multiIndexOrder mVec) ∧
        (∀ j : Fin k, P j ∈ Polynomial.degreeLE ℂ (PowerSeries.hermiteNumDeg n mVec j)) ∧
        (∀ x ∈ Set.Icc (-1 : ℝ) 1, Q.eval (x : ℂ) ≠ 0) ∧
        (∀ j : Fin k, ∃ aPi : ℕ → ℂ, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
          HasSum (fun l : ℕ ↦ aPi l * (Polynomial.Chebyshev.T ℂ (l : ℤ)).eval (x : ℂ))
            ((P j).eval (x : ℂ) / Q.eval (x : ℂ))) ∧
        ∀ j : Fin k, ∃ aR : ℕ → ℂ, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
          HasSum (fun l : ℕ ↦ aR l *
              (Polynomial.Chebyshev.T ℂ
                ((n + PowerSeries.multiIndexOrder mVec + 1 + l : ℕ) : ℤ)).eval (x : ℂ))
            ((fn j x : ℂ) - (P j).eval (x : ℂ) / Q.eval (x : ℂ))) := by rfl

@[simp] theorem isChebHermiteJacobiApprox_iff {k : ℕ} (fn : Fin k → ℝ → ℝ) (n : ℕ)
    (mVec : Fin k → ℕ) (P : Fin k → ℂ[X]) (Q : ℂ[X]) :
    IsChebHermiteJacobiApprox fn n mVec P Q ↔
      Q ≠ 0 ∧ Q ∈ Polynomial.degreeLE ℂ (PowerSeries.multiIndexOrder mVec) ∧
        (∀ j : Fin k, P j ∈ Polynomial.degreeLE ℂ (PowerSeries.hermiteNumDeg n mVec j)) ∧
        (∀ x ∈ Set.Icc (-1 : ℝ) 1, Q.eval (x : ℂ) ≠ 0) ∧
        (∀ j : Fin k, ∃ aPi : ℕ → ℂ, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
          HasSum (fun l : ℕ ↦ aPi l * (Polynomial.Chebyshev.T ℂ (l : ℤ)).eval (x : ℂ))
            ((P j).eval (x : ℂ) / Q.eval (x : ℂ))) ∧
        ∀ j : Fin k, ∃ aR : ℕ → ℂ, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
          HasSum (fun l : ℕ ↦ aR l *
              (Polynomial.Chebyshev.T ℂ
                ((n + PowerSeries.multiIndexOrder mVec + 1 + l : ℕ) : ℤ)).eval (x : ℂ))
            ((fn j x : ℂ) - (P j).eval (x : ℂ) / Q.eval (x : ℂ)) := by rfl

private lemma ofReal_eval_chebyshevT (l : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (((Polynomial.Chebyshev.T ℝ (l : ℤ)).eval x : ℝ) : ℂ) =
      (Polynomial.Chebyshev.T ℂ (l : ℤ)).eval (x : ℂ) := by
  have hcos : Real.cos (Real.arccos x) = x := Real.cos_arccos hx.1 hx.2
  conv_lhs => rw [← hcos, Polynomial.Chebyshev.T_real_cos]
  conv_rhs => rw [← hcos, Complex.ofReal_cos, Polynomial.Chebyshev.T_complex_cos]
  rw [Complex.ofReal_cos]; push_cast; rfl

/-- Real `ℝ[X]` constructor for `IsChebHermiteJacobiApprox`. -/
theorem isChebHermiteJacobiApprox_of_realPoly {k : ℕ} (fn : Fin k → ℝ → ℝ) (n : ℕ)
    (mVec : Fin k → ℕ) (Pℝ : Fin k → ℝ[X]) (Qℝ : ℝ[X])
    (hQdeg : Qℝ.natDegree ≤ PowerSeries.multiIndexOrder mVec)
    (hPdeg : ∀ j : Fin k, (Pℝ j).natDegree ≤ PowerSeries.hermiteNumDeg n mVec j)
    (hQ : ∀ x ∈ Set.Icc (-1 : ℝ) 1, Qℝ.eval x ≠ 0)
    (hPi : ∀ j : Fin k, ∃ aPi : ℕ → ℝ, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      HasSum (fun l : ℕ ↦ aPi l * (Polynomial.Chebyshev.T ℝ (l : ℤ)).eval x)
        ((Pℝ j).eval x / Qℝ.eval x))
    (hRem : ∀ j : Fin k, ∃ aR : ℕ → ℝ, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      HasSum (fun l : ℕ ↦ aR l *
          (Polynomial.Chebyshev.T ℝ
            ((n + PowerSeries.multiIndexOrder mVec + 1 + l : ℕ) : ℤ)).eval x)
        (fn j x - (Pℝ j).eval x / Qℝ.eval x)) :
    IsChebHermiteJacobiApprox fn n mVec
      (fun j ↦ (Pℝ j).map Complex.ofRealHom) (Qℝ.map Complex.ofRealHom) := by
  have hmem : ∀ (d : ℕ) (R : ℝ[X]), R.natDegree ≤ d →
      R.map Complex.ofRealHom ∈ Polynomial.degreeLE ℂ d := fun d R hR ↦ by
    rw [Polynomial.mem_degreeLE]
    have hle : (R.map Complex.ofRealHom).natDegree ≤ d :=
      Polynomial.natDegree_map_le.trans hR
    exact Polynomial.degree_le_natDegree.trans (by exact_mod_cast hle)
  refine ⟨fun h0 ↦ hQ 0 (by simp) ?_, hmem _ Qℝ hQdeg, fun j ↦ hmem _ (Pℝ j) (hPdeg j),
    fun x hx ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · have h0' : Qℝ = 0 := Polynomial.map_injective Complex.ofRealHom Complex.ofRealHom.injective
      (by simpa using h0)
    rw [h0', Polynomial.eval_zero]
  · rw [← Complex.ofRealHom_eq_coe, Polynomial.eval_map_apply, Complex.ofRealHom_eq_coe]
    exact Complex.ofReal_ne_zero.mpr (hQ x hx)
  · rcases hPi j with ⟨aPi, hs⟩
    refine ⟨fun l ↦ (aPi l : ℂ), fun x hx ↦ ?_⟩
    have hc := Complex.ofRealCLM.hasSum (hs x hx)
    rw [Complex.ofRealCLM_apply, Complex.ofReal_div] at hc
    have hev : ∀ R : ℝ[X], (R.map Complex.ofRealHom).eval (x : ℂ) = (((R.eval x : ℝ) : ℂ)) :=
      fun R ↦ by rw [← Complex.ofRealHom_eq_coe, Polynomial.eval_map_apply]; rfl
    rw [hev (Pℝ j), hev Qℝ]
    refine hc.congr_fun fun l ↦ ?_
    rw [Complex.ofRealCLM_apply, Complex.ofReal_mul, ofReal_eval_chebyshevT l hx]
  · rcases hRem j with ⟨aR, hs⟩
    refine ⟨fun l ↦ (aR l : ℂ), fun x hx ↦ ?_⟩
    have hc := Complex.ofRealCLM.hasSum (hs x hx)
    rw [Complex.ofRealCLM_apply, Complex.ofReal_sub, Complex.ofReal_div] at hc
    have hev : ∀ R : ℝ[X], (R.map Complex.ofRealHom).eval (x : ℂ) = (((R.eval x : ℝ) : ℂ)) :=
      fun R ↦ by rw [← Complex.ofRealHom_eq_coe, Polynomial.eval_map_apply]; rfl
    rw [hev (Pℝ j), hev Qℝ]
    refine hc.congr_fun fun l ↦ ?_
    rw [Complex.ofRealCLM_apply, Complex.ofReal_mul,
      ofReal_eval_chebyshevT (n + PowerSeries.multiIndexOrder mVec + 1 + l) hx]

end Def12

/-! ### Section 2: System `F_{k,γ}` -/

section SystemF

/-- Chebyshev Mittag–Leffler series
`F_γ(x; λ) = ∑_{l=0}^∞ (λ^l / (γ)_l) T_l(x)`. -/
noncomputable def chebMittagLefflerSeries (γ lam : ℝ) : ChebSeries where
  a0 := 2
  a l := lam ^ l / (ascPochhammer ℝ l).eval γ

theorem chebMittagLefflerSeries_def (γ lam : ℝ) :
    chebMittagLefflerSeries γ lam = ⟨2, fun l ↦ lam ^ l / (ascPochhammer ℝ l).eval γ⟩ := by
  rfl

@[simp] theorem chebMittagLefflerSeries_a0 (γ lam : ℝ) :
    (chebMittagLefflerSeries γ lam).a0 = 2 := by rfl

@[simp] theorem chebMittagLefflerSeries_a (γ lam : ℝ) (l : ℕ) :
    (chebMittagLefflerSeries γ lam).a l = lam ^ l / (ascPochhammer ℝ l).eval γ := by rfl

@[simp] theorem chebMittagLefflerSeries_toTrigSeries (γ lam : ℝ) :
    (chebMittagLefflerSeries γ lam).toTrigSeries = trigMittagLefflerSeries γ lam := by
  ext <;> simp

theorem chebMittagLefflerSeries_term (γ lam x : ℝ) (l : ℕ) :
    (chebMittagLefflerSeries γ lam).term x l =
      (lam ^ l / (ascPochhammer ℝ l).eval γ) * (Polynomial.Chebyshev.T ℝ (l : ℤ)).eval x := by
  rw [ChebSeries.term_def]
  split_ifs with hl
  · subst hl; simp
  · simp

/-- Pointwise sum `F_γ(x; λ) = trigMittagLefflerVal γ lam (arccos x)` on `[-1, 1]`. -/
noncomputable def chebMittagLefflerVal (γ lam x : ℝ) : ℝ :=
  trigMittagLefflerVal γ lam (Real.arccos x)

theorem chebMittagLefflerVal_def (γ lam x : ℝ) :
    chebMittagLefflerVal γ lam x = trigMittagLefflerVal γ lam (Real.arccos x) := by rfl

theorem chebMittagLefflerSeries_abs_summable {γ : ℝ} (hγ : NonNegIntFree γ) (lam : ℝ) :
    Summable (fun l : ℕ ↦ |(chebMittagLefflerSeries γ lam).a l|) := by
  simpa using trigMittagLefflerSeries_abs_summable hγ lam

theorem chebMittagLefflerSeries_convergesTo {γ : ℝ} (hγ : NonNegIntFree γ) (lam : ℝ) :
    (chebMittagLefflerSeries γ lam).ConvergesTo (chebMittagLefflerVal γ lam) := by
  rw [ChebSeries.convergesTo_iff]; intro x hx
  have htrig := (TrigSeries.convergesTo_iff _ _).mp
    (trigMittagLefflerSeries_convergesTo hγ lam) (Real.arccos x)
  rw [← chebMittagLefflerSeries_toTrigSeries] at htrig
  refine htrig.congr_fun fun l ↦ ?_
  rw [ChebSeries.term_toTrigSeries, Real.cos_arccos hx.1 hx.2]

theorem chebMittagLefflerVal_cos {γ : ℝ} (hγ : NonNegIntFree γ) (lam θ : ℝ) :
    chebMittagLefflerVal γ lam (Real.cos θ) = trigMittagLefflerVal γ lam θ := by
  have h1 := (ChebSeries.convergesTo_iff _ _).mp
    (chebMittagLefflerSeries_convergesTo hγ lam) (Real.cos θ)
    ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
  have h3 := (TrigSeries.convergesTo_iff _ _).mp
    (trigMittagLefflerSeries_convergesTo hγ lam) θ
  rw [← chebMittagLefflerSeries_toTrigSeries] at h3
  have h3' : HasSum ((chebMittagLefflerSeries γ lam).term (Real.cos θ))
      (trigMittagLefflerVal γ lam θ) :=
    h3.congr_fun fun l ↦ (ChebSeries.term_toTrigSeries _ θ l).symm
  exact h1.unique h3'

/-- Chebyshev Mittag–Leffler series system `F_{k,γ} = {F_γ(x; λ_j)}_{j=1}^k`. -/
noncomputable def systemFSeries (γ : ℝ) {k : ℕ} (lam : Fin k → ℝ) : Fin k → ChebSeries :=
  fun j ↦ chebMittagLefflerSeries γ (lam j)

theorem systemFSeries_def (γ : ℝ) {k : ℕ} (lam : Fin k → ℝ) :
    systemFSeries γ lam = fun j ↦ chebMittagLefflerSeries γ (lam j) := by rfl

@[simp] theorem systemFSeries_apply (γ : ℝ) {k : ℕ} (lam : Fin k → ℝ) (j : Fin k) :
    systemFSeries γ lam j = chebMittagLefflerSeries γ (lam j) := by rfl

theorem systemFSeries_toTrigSeries_apply (γ : ℝ) {k : ℕ} (lam : Fin k → ℝ) (j : Fin k) :
    (systemFSeries γ lam j).toTrigSeries = systemGSeries γ lam j := by
  rw [systemFSeries_apply, systemGSeries_apply, chebMittagLefflerSeries_toTrigSeries]

theorem systemFSeries_toTrigSeries (γ : ℝ) {k : ℕ} (lam : Fin k → ℝ) :
    (fun j ↦ (systemFSeries γ lam j).toTrigSeries) = systemGSeries γ lam :=
  funext (systemFSeries_toTrigSeries_apply γ lam)

/-- Pointwise function system `F_{k,γ}(x) = {F_γ(x; λ_j)}_{j=1}^k`. -/
noncomputable def systemF (γ : ℝ) {k : ℕ} (lam : Fin k → ℝ) : Fin k → ℝ → ℝ :=
  fun j ↦ chebMittagLefflerVal γ (lam j)

theorem systemF_def (γ : ℝ) {k : ℕ} (lam : Fin k → ℝ) :
    systemF γ lam = fun j ↦ chebMittagLefflerVal γ (lam j) := by rfl

@[simp] theorem systemF_apply (γ : ℝ) {k : ℕ} (lam : Fin k → ℝ) (j : Fin k) :
    systemF γ lam j = chebMittagLefflerVal γ (lam j) := by rfl

theorem systemFSeries_abs_summable {γ : ℝ} (hγ : NonNegIntFree γ) {k : ℕ} (lam : Fin k → ℝ)
    (j : Fin k) : Summable (fun l : ℕ ↦ |(systemFSeries γ lam j).a l|) :=
  chebMittagLefflerSeries_abs_summable hγ (lam j)

theorem systemFSeries_convergesTo {γ : ℝ} (hγ : NonNegIntFree γ) {k : ℕ} (lam : Fin k → ℝ)
    (j : Fin k) : (systemFSeries γ lam j).ConvergesTo (systemF γ lam j) :=
  chebMittagLefflerSeries_convergesTo hγ (lam j)

end SystemF

/-! ### Section 3: Explicit Approximants, Remark 6, and Repaired Laplace Formula -/

section ChebMLApproxAndLaplace

/-- Explicit real Chebyshev denominator `\widehat{Q}^{ch}_m(x; F_{k,γ})` via
`Real.chebyshevFirstPoly`. -/
noncomputable def chebMLDenPolyReal (γ : ℝ) (n : ℕ) {k : ℕ} (lam : Fin k → ℝ)
    (mVec : Fin k → ℕ) : ℝ[X] :=
  Real.chebyshevFirstPoly
    (Real.circleProdCosCoeff (aptekarevDenPolyReal γ n lam mVec)
      (aptekarevDenPolyReal γ n lam mVec) (PowerSeries.multiIndexOrder mVec)
      (PowerSeries.multiIndexOrder mVec))

theorem chebMLDenPolyReal_def (γ : ℝ) (n : ℕ) {k : ℕ} (lam : Fin k → ℝ) (mVec : Fin k → ℕ) :
    chebMLDenPolyReal γ n lam mVec = Real.chebyshevFirstPoly
      (Real.circleProdCosCoeff (aptekarevDenPolyReal γ n lam mVec)
        (aptekarevDenPolyReal γ n lam mVec) (PowerSeries.multiIndexOrder mVec)
        (PowerSeries.multiIndexOrder mVec)) := by rfl

/-- Complex Chebyshev denominator `chebMLDenPoly : ℂ[X]`. -/
noncomputable def chebMLDenPoly (γ : ℝ) (n : ℕ) {k : ℕ} (lam : Fin k → ℝ)
    (mVec : Fin k → ℕ) : ℂ[X] :=
  (chebMLDenPolyReal γ n lam mVec).map Complex.ofRealHom

theorem chebMLDenPoly_def (γ : ℝ) (n : ℕ) {k : ℕ} (lam : Fin k → ℝ) (mVec : Fin k → ℕ) :
    chebMLDenPoly γ n lam mVec = (chebMLDenPolyReal γ n lam mVec).map Complex.ofRealHom := by
  rfl

/-- Explicit real Chebyshev numerator `\widehat{P}^{ch}_j(x; F_{k,γ})` (Remark 6, `L1014`). -/
noncomputable def chebMLNumPolyReal (γ : ℝ) (n : ℕ) {k : ℕ} (lam : Fin k → ℝ)
    (mVec : Fin k → ℕ) (j : Fin k) : ℝ[X] :=
  Real.chebyshevFirstPoly
    (Real.circleProdCosCoeff (aptekarevNumPolyReal γ n lam mVec j)
      (aptekarevDenPolyReal γ n lam mVec) (PowerSeries.hermiteNumDeg n mVec j)
      (PowerSeries.multiIndexOrder mVec))

theorem chebMLNumPolyReal_def (γ : ℝ) (n : ℕ) {k : ℕ} (lam : Fin k → ℝ) (mVec : Fin k → ℕ)
    (j : Fin k) :
    chebMLNumPolyReal γ n lam mVec j = Real.chebyshevFirstPoly
      (Real.circleProdCosCoeff (aptekarevNumPolyReal γ n lam mVec j)
        (aptekarevDenPolyReal γ n lam mVec) (PowerSeries.hermiteNumDeg n mVec j)
        (PowerSeries.multiIndexOrder mVec)) := by rfl

/-- Complex Chebyshev numerator `chebMLNumPoly : ℂ[X]`. -/
noncomputable def chebMLNumPoly (γ : ℝ) (n : ℕ) {k : ℕ} (lam : Fin k → ℝ)
    (mVec : Fin k → ℕ) (j : Fin k) : ℂ[X] :=
  (chebMLNumPolyReal γ n lam mVec j).map Complex.ofRealHom

theorem chebMLNumPoly_def (γ : ℝ) (n : ℕ) {k : ℕ} (lam : Fin k → ℝ) (mVec : Fin k → ℕ)
    (j : Fin k) :
    chebMLNumPoly γ n lam mVec j =
      (chebMLNumPolyReal γ n lam mVec j).map Complex.ofRealHom := by rfl

theorem natDegree_chebMLDenPolyReal_le (γ : ℝ) (n : ℕ) {k : ℕ} (lam : Fin k → ℝ)
    (mVec : Fin k → ℕ) :
    (chebMLDenPolyReal γ n lam mVec).natDegree ≤ PowerSeries.multiIndexOrder mVec :=
  Real.natDegree_chebyshevFirstPoly_le _

theorem natDegree_chebMLNumPolyReal_le (γ : ℝ) (n : ℕ) {k : ℕ} (lam : Fin k → ℝ)
    (mVec : Fin k → ℕ) (j : Fin k) :
    (chebMLNumPolyReal γ n lam mVec j).natDegree ≤ PowerSeries.hermiteNumDeg n mVec j :=
  Real.natDegree_chebyshevFirstPoly_le _

theorem chebMLDenPoly_mem_degreeLE (γ : ℝ) (n : ℕ) {k : ℕ} (lam : Fin k → ℝ)
    (mVec : Fin k → ℕ) :
    chebMLDenPoly γ n lam mVec ∈ Polynomial.degreeLE ℂ (PowerSeries.multiIndexOrder mVec) := by
  rw [Polynomial.mem_degreeLE, chebMLDenPoly_def]
  have hle : ((chebMLDenPolyReal γ n lam mVec).map Complex.ofRealHom).natDegree ≤
      PowerSeries.multiIndexOrder mVec :=
    Polynomial.natDegree_map_le.trans (natDegree_chebMLDenPolyReal_le γ n lam mVec)
  exact Polynomial.degree_le_natDegree.trans (by exact_mod_cast hle)

theorem chebMLNumPoly_mem_degreeLE (γ : ℝ) (n : ℕ) {k : ℕ} (lam : Fin k → ℝ)
    (mVec : Fin k → ℕ) (j : Fin k) :
    chebMLNumPoly γ n lam mVec j ∈ Polynomial.degreeLE ℂ (PowerSeries.hermiteNumDeg n mVec j) := by
  rw [Polynomial.mem_degreeLE, chebMLNumPoly_def]
  have hle : ((chebMLNumPolyReal γ n lam mVec j).map Complex.ofRealHom).natDegree ≤
      PowerSeries.hermiteNumDeg n mVec j :=
    Polynomial.natDegree_map_le.trans (natDegree_chebMLNumPolyReal_le γ n lam mVec j)
  exact Polynomial.degree_le_natDegree.trans (by exact_mod_cast hle)

private lemma eval_ofCosine_arccos_cos {d : ℕ} (a : Fin (d + 1) → ℝ) (θ : ℝ) :
    (Real.TrigPoly.ofCosine a).eval (Real.arccos (Real.cos θ)) =
      (Real.TrigPoly.ofCosine a).eval θ := by
  rw [Real.TrigPoly.eval_ofCosine, Real.TrigPoly.eval_ofCosine]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Real.cos_nat_mul_arccos l.1 ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩,
    Polynomial.Chebyshev.T_real_cos]
  simp

theorem chebMLDenPolyReal_eval_eq (γ : ℝ) (n : ℕ) {k : ℕ} (lam : Fin k → ℝ)
    (mVec : Fin k → ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (chebMLDenPolyReal γ n lam mVec).eval x =
      (trigMLDenPoly γ n lam mVec).eval (Real.arccos x) := by
  rw [chebMLDenPolyReal_def, Real.eval_chebyshevFirstPoly _ hx, ← trigMLDenPoly_def]

theorem chebMLDenPolyReal_eval_cos (γ : ℝ) (n : ℕ) {k : ℕ} (lam : Fin k → ℝ)
    (mVec : Fin k → ℕ) (θ : ℝ) :
    (chebMLDenPolyReal γ n lam mVec).eval (Real.cos θ) =
      (trigMLDenPoly γ n lam mVec).eval θ := by
  rw [chebMLDenPolyReal_eval_eq γ n lam mVec ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩,
    trigMLDenPoly_def, eval_ofCosine_arccos_cos]

theorem chebMLNumPolyReal_eval_eq (γ : ℝ) (n : ℕ) {k : ℕ} (lam : Fin k → ℝ)
    (mVec : Fin k → ℕ) (j : Fin k) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (chebMLNumPolyReal γ n lam mVec j).eval x =
      (trigMLNumPoly γ n lam mVec j).eval (Real.arccos x) := by
  rw [chebMLNumPolyReal_def, Real.eval_chebyshevFirstPoly _ hx, ← trigMLNumPoly_def]

theorem chebMLNumPolyReal_eval_cos (γ : ℝ) (n : ℕ) {k : ℕ} (lam : Fin k → ℝ)
    (mVec : Fin k → ℕ) (j : Fin k) (θ : ℝ) :
    (chebMLNumPolyReal γ n lam mVec j).eval (Real.cos θ) =
      (trigMLNumPoly γ n lam mVec j).eval θ := by
  rw [chebMLNumPolyReal_eval_eq γ n lam mVec j ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩,
    trigMLNumPoly_def, eval_ofCosine_arccos_cos]

/-- Denominator norm-squared identity on `[-1, 1]` (Theorem 6, `L999`):
`\widehat{Q}^{ch}_m(x) = Q_m(e^{i \arccos x}) \overline{Q_m(e^{i \arccos x})}`. -/
theorem chebMLDenPoly_eval_complex_eq (γ : ℝ) (n : ℕ) {k : ℕ} (lam : Fin k → ℝ)
    (mVec : Fin k → ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (((chebMLDenPolyReal γ n lam mVec).eval x : ℝ) : ℂ) =
      (aptekarevDenPoly γ n lam mVec).eval (Complex.exp ((Real.arccos x : ℂ) * Complex.I)) *
        starRingEnd ℂ
          ((aptekarevDenPoly γ n lam mVec).eval
            (Complex.exp ((Real.arccos x : ℂ) * Complex.I))) := by
  rw [chebMLDenPolyReal_eval_eq γ n lam mVec hx, trigMLDenPoly_eval_complex_eq]

/-- Chebyshev part of **Remark 6 (`L1014`)**: for `∀ i, mVec i ≤ n` and `x ∈ [-1, 1]`,
`\widehat{P}^{ch}_j(x) = Re(P^j_{n_j}(e^{i \arccos x}) \overline{Q_m(e^{i \arccos x})})`. -/
theorem chebMLNumPolyReal_eval_re {γ : ℝ} {n : ℕ} {k : ℕ} (lam : Fin k → ℝ)
    {mVec : Fin k → ℕ} (hn : ∀ i : Fin k, mVec i ≤ n) (j : Fin k)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (chebMLNumPolyReal γ n lam mVec j).eval x =
      ((aptekarevNumPoly γ n lam mVec j).eval (Complex.exp ((Real.arccos x : ℂ) * Complex.I)) *
        starRingEnd ℂ
          ((aptekarevDenPoly γ n lam mVec).eval
            (Complex.exp ((Real.arccos x : ℂ) * Complex.I)))).re := by
  rw [chebMLNumPolyReal_eval_eq γ n lam mVec j hx, trigMLNumPoly_eval_eq hn j (Real.arccos x)]

theorem chebML_ratio_eq_re_div {γ : ℝ} {n : ℕ} {k : ℕ} (lam : Fin k → ℝ) {mVec : Fin k → ℕ}
    (hn : ∀ i : Fin k, mVec i ≤ n) (j : Fin k) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (chebMLNumPolyReal γ n lam mVec j).eval x / (chebMLDenPolyReal γ n lam mVec).eval x =
      ((aptekarevNumPoly γ n lam mVec j).eval (Complex.exp ((Real.arccos x : ℂ) * Complex.I)) /
        (aptekarevDenPoly γ n lam mVec).eval
          (Complex.exp ((Real.arccos x : ℂ) * Complex.I))).re := by
  rw [chebMLNumPolyReal_eval_eq γ n lam mVec j hx, chebMLDenPolyReal_eval_eq γ n lam mVec hx,
    trigML_ratio_eq_re_div hn j (Real.arccos x)]

/-- **Sharp repair of Theorem 6 Laplace formula (`L1002`)**: using `U_γ` (`aptekarevWeight`,
not `T_γ`) and under the necessary domain hypothesis `x ∈ (0, 1]`, the Laplace integral formula
holds on `(0, 1]`. -/
theorem chebMLDenPoly_eq_laplace_integral {γ : ℝ} {n : ℕ} (hnγ : 0 < (n : ℝ) + γ) {k : ℕ}
    (lam : Fin k → ℝ) (mVec : Fin k → ℕ) {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    (chebMLDenPolyReal γ n lam mVec).eval x =
      (1 / (Real.Gamma ((n : ℝ) + (PowerSeries.multiIndexOrder mVec : ℝ) + γ)) ^ 2) *
        ‖∫ t in Set.Ioi (0 : ℝ), ((aptekarevWeight γ n lam mVec t : ℝ) : ℂ) *
          Complex.exp (-(t : ℂ) * ((x : ℂ) + Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ)))‖ ^ 2 := by
  have hxIcc : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
  have hcos : Real.cos (Real.arccos x) = x := Real.cos_arccos hxIcc.1 hxIcc.2
  have hsin : Real.sin (Real.arccos x) = Real.sqrt (1 - x ^ 2) := Real.sin_arccos x
  rw [chebMLDenPolyReal_eval_eq γ n lam mVec hxIcc,
    trigMLDenPoly_eq_laplace_integral hnγ lam mVec (by rw [hcos]; exact hx.1), hcos, hsin]

/-- Counterexample to the unrestricted Laplace integral in `L1002`: for `x ∈ [-1, 0]` and
`1 ≤ n + m + γ`, the Laplace integrand is not `IntegrableOn` `Set.Ioi 0`. -/
theorem not_integrableOn_chebML_laplace_of_nonpos {γ : ℝ} {n : ℕ} {k : ℕ}
    (lam : Fin k → ℝ) (mVec : Fin k → ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 0)
    (ha : 1 ≤ (n : ℝ) + (PowerSeries.multiIndexOrder mVec : ℝ) + γ) :
    ¬ IntegrableOn (fun t : ℝ ↦ ((aptekarevWeight γ n lam mVec t : ℝ) : ℂ) *
      Complex.exp (-(t : ℂ) * ((x : ℂ) + Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ))))
      (Set.Ioi (0 : ℝ)) := by
  have hxIcc : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨hx.1, hx.2.trans zero_le_one⟩
  have hcos : Real.cos (Real.arccos x) = x := Real.cos_arccos hxIcc.1 hxIcc.2
  have hsin : Real.sin (Real.arccos x) = Real.sqrt (1 - x ^ 2) := Real.sin_arccos x
  simpa [hcos, hsin] using
    not_integrableOn_trigML_laplace_of_cos_nonpos lam mVec (x := Real.arccos x)
      (by rw [hcos]; exact hx.2) ha

/-- Explicit refutation of Theorem 6's unrestricted Laplace integral at `x = -1` for all
sufficiently large `n`: the RHS Bochner integral vanishes while
`0 < chebMLDenPolyReal.eval (-1)`. -/
theorem not_t10_laplace_integral_at_neg_one (γ : ℝ) {k : ℕ} (lam : Fin k → ℝ)
    (mVec : Fin k → ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (chebMLDenPolyReal γ n lam mVec).eval (-1) ≠
        (1 / (Real.Gamma ((n : ℝ) + (PowerSeries.multiIndexOrder mVec : ℝ) + γ)) ^ 2) *
          ‖∫ t in Set.Ioi (0 : ℝ), ((aptekarevWeight γ n lam mVec t : ℝ) : ℂ) *
            Complex.exp (-(t : ℂ) *
              ((-1 : ℂ) + Complex.I * (Real.sqrt (1 - (-1 : ℝ) ^ 2) : ℂ)))‖ ^ 2 := by
  obtain ⟨n₀, hn₀⟩ := not_t8_laplace_integral_at_pi γ lam mVec
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have hm1 : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hL : (chebMLDenPolyReal γ n lam mVec).eval (-1) =
      (trigMLDenPoly γ n lam mVec).eval Real.pi := by
    rw [chebMLDenPolyReal_eval_eq γ n lam mVec hm1, Real.arccos_neg_one]
  have h0 : Real.sqrt (1 - (-1 : ℝ) ^ 2) = 0 := by norm_num
  rw [hL, h0]
  simpa [Real.cos_pi, Real.sin_pi] using hn₀ n hn

end ChebMLApproxAndLaplace

/-! ### Section 4: Theorem 6 — Existence and Non-Coincidence -/

section Theorem10

/-- **Theorem 6, Part 1 (Existence)**: for `NonNegIntFree γ`, there exists `n₀`
such that for all `n ≥ n₀`, `mVec i ≤ n`, `1 ≤ n + γ`, `chebMLDenPolyReal` is positive on
`[-1, 1]`, and `(chebMLNumPoly, chebMLDenPoly)` is a nonlinear Hermite–Chebyshev approximation to
`systemF γ lam`. -/
theorem chebML_isChebHermiteJacobiApprox {γ : ℝ} (hγ : NonNegIntFree γ) {k : ℕ}
    (lam : Fin k → ℝ) (mVec : Fin k → ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (∀ i : Fin k, mVec i ≤ n) ∧
      1 ≤ (n : ℝ) + γ ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) 1, (aptekarevDenPoly γ n lam mVec).eval z ≠ 0) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < (chebMLDenPolyReal γ n lam mVec).eval x) ∧
      IsChebHermiteJacobiApprox (systemF γ lam) n mVec
        (chebMLNumPoly γ n lam mVec) (chebMLDenPoly γ n lam mVec) := by
  obtain ⟨n₁, hn₁⟩ := aptekarev_closedBall_hasSum_remainder hγ lam mVec
  obtain ⟨n₂, hn₂⟩ := trigML_isTrigHermiteJacobiApprox hγ lam mVec
  refine ⟨max n₁ n₂, fun n hn ↦ ?_⟩
  obtain ⟨hmi1, hQ_ball, hRem_sum, _⟩ := hn₁ n ((le_max_left _ _).trans hn)
  obtain ⟨hmi, hnγ, _, hTrigPos, _⟩ := hn₂ n ((le_max_right _ _).trans hn)
  set m := PowerSeries.multiIndexOrder mVec
  have hQ_pos : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < (chebMLDenPolyReal γ n lam mVec).eval x :=
    fun x hx ↦ by
      rw [chebMLDenPolyReal_eval_eq γ n lam mVec hx]
      exact hTrigPos (Real.arccos x)
  have hHJ_pow := isHermiteJacobiApprox_aptekarev hγ n lam mVec hmi1
  refine ⟨hmi, hnγ, hQ_ball, hQ_pos, ?_⟩
  refine isChebHermiteJacobiApprox_of_realPoly (systemF γ lam) n mVec
    (chebMLNumPolyReal γ n lam mVec) (chebMLDenPolyReal γ n lam mVec)
    (natDegree_chebMLDenPolyReal_le γ n lam mVec)
    (natDegree_chebMLNumPolyReal_le γ n lam mVec)
    (fun x hx ↦ (hQ_pos x hx).ne') ?_ ?_
  · intro j
    let g_R : ℝ⟦X⟧ := (aptekarevNumPolyReal γ n lam mVec j : ℝ⟦X⟧) *
      (aptekarevDenPolyReal γ n lam mVec : ℝ⟦X⟧)⁻¹
    have hQ0 : PowerSeries.constantCoeff (aptekarevDenPolyReal γ n lam mVec : ℝ⟦X⟧) ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
        Polynomial.coeff_zero_eq_eval_zero, eval_zero_aptekarevDenPolyReal]
      exact one_ne_zero
    have hinv_map :
        (PowerSeries.map Complex.ofRealHom (aptekarevDenPolyReal γ n lam mVec : ℝ⟦X⟧))⁻¹ =
          PowerSeries.map Complex.ofRealHom ((aptekarevDenPolyReal γ n lam mVec : ℝ⟦X⟧)⁻¹) :=
      (PowerSeries.inv_eq_iff_mul_eq_one (by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
          PowerSeries.coeff_zero_eq_constantCoeff_apply]
        exact Complex.ofRealHom.injective.ne hQ0)).mpr
        (by rw [← map_mul, PowerSeries.inv_mul_cancel _ hQ0, map_one])
    have hg_map : PowerSeries.map Complex.ofRealHom g_R =
        (aptekarevNumPoly γ n lam mVec j : ℂ⟦X⟧) *
          (aptekarevDenPoly γ n lam mVec : ℂ⟦X⟧)⁻¹ := by
      dsimp [g_R]
      rw [map_mul, ← hinv_map, aptekarevNumPoly_def, aptekarevDenPoly_def,
        coe_poly_map_ofReal, coe_poly_map_ofReal]
    refine ⟨fun l ↦ PowerSeries.coeff l g_R, fun x hx ↦ ?_⟩
    set z : ℂ := Complex.exp ((Real.arccos x : ℂ) * Complex.I)
    have hz : z ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_exp_ofReal_mul_I]
    have hf_has : HasSum (fun l : ℕ ↦ (systemE γ lam j).coeff l * z ^ l)
        ((systemE γ lam j).evalSeries z) := by
      rw [PowerSeries.evalSeries_def, systemE_apply]
      exact (summable_mittagLefflerSeries hγ (lam j) z).hasSum
    have hr_full : HasSum (fun l : ℕ ↦
        (systemE γ lam j - (aptekarevNumPoly γ n lam mVec j : ℂ⟦X⟧) *
          (aptekarevDenPoly γ n lam mVec : ℂ⟦X⟧)⁻¹).coeff l * z ^ l)
        ((systemE γ lam j).evalSeries z -
          (aptekarevNumPoly γ n lam mVec j).eval z /
            (aptekarevDenPoly γ n lam mVec).eval z) := by
      refine (hasSum_nat_add_iff' (n + m + 1)).mp ?_
      rw [Finset.sum_eq_zero (fun l hl ↦ by
        rw [hHJ_pow.coeff_sub_mul_inv_eq_zero j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)),
          zero_mul]), sub_zero]
      exact (hRem_sum j z hz).1.congr_fun fun l ↦ by rw [add_comm l _]
    have hg_has : HasSum (fun l : ℕ ↦ ((PowerSeries.coeff l g_R : ℝ) : ℂ) * z ^ l)
        ((aptekarevNumPoly γ n lam mVec j).eval z /
          (aptekarevDenPoly γ n lam mVec).eval z) := by
      rw [← sub_sub_cancel ((systemE γ lam j).evalSeries z)
        ((aptekarevNumPoly γ n lam mVec j).eval z / (aptekarevDenPoly γ n lam mVec).eval z)]
      refine (hf_has.sub hr_full).congr_fun fun l ↦ ?_
      have hc : ((PowerSeries.coeff l g_R : ℝ) : ℂ) =
          ((aptekarevNumPoly γ n lam mVec j : ℂ⟦X⟧) *
            (aptekarevDenPoly γ n lam mVec : ℂ⟦X⟧)⁻¹).coeff l := by
        rw [← hg_map, PowerSeries.coeff_map, Complex.ofRealHom_eq_coe]
      rw [hc, map_sub]; ring
    have hre := Complex.reCLM.hasSum hg_has
    rw [Complex.reCLM_apply, ← chebML_ratio_eq_re_div lam hmi j hx] at hre
    refine hre.congr_fun fun l ↦ ?_
    rw [Complex.reCLM_apply, ← Real.cos_nat_mul_arccos l hx, ← Complex.exp_nat_mul,
      show (l : ℂ) * ((Real.arccos x : ℂ) * Complex.I) =
        (((l : ℝ) * Real.arccos x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  · intro j
    let r_R : ℝ⟦X⟧ := systemEReal γ lam j -
      (aptekarevNumPolyReal γ n lam mVec j : ℝ⟦X⟧) *
        (aptekarevDenPolyReal γ n lam mVec : ℝ⟦X⟧)⁻¹
    have hQ0 : PowerSeries.constantCoeff (aptekarevDenPolyReal γ n lam mVec : ℝ⟦X⟧) ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
        Polynomial.coeff_zero_eq_eval_zero, eval_zero_aptekarevDenPolyReal]
      exact one_ne_zero
    have hinv_map :
        (PowerSeries.map Complex.ofRealHom (aptekarevDenPolyReal γ n lam mVec : ℝ⟦X⟧))⁻¹ =
          PowerSeries.map Complex.ofRealHom ((aptekarevDenPolyReal γ n lam mVec : ℝ⟦X⟧)⁻¹) :=
      (PowerSeries.inv_eq_iff_mul_eq_one (by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
          PowerSeries.coeff_zero_eq_constantCoeff_apply]
        exact Complex.ofRealHom.injective.ne hQ0)).mpr
        (by rw [← map_mul, PowerSeries.inv_mul_cancel _ hQ0, map_one])
    have hr_map : PowerSeries.map Complex.ofRealHom r_R =
        systemE γ lam j - (aptekarevNumPoly γ n lam mVec j : ℂ⟦X⟧) *
          (aptekarevDenPoly γ n lam mVec : ℂ⟦X⟧)⁻¹ := by
      dsimp [r_R]
      rw [map_sub, map_systemEReal, map_mul, ← hinv_map, aptekarevNumPoly_def,
        aptekarevDenPoly_def, coe_poly_map_ofReal, coe_poly_map_ofReal]
    refine ⟨fun l ↦ PowerSeries.coeff (n + m + 1 + l) r_R, fun x hx ↦ ?_⟩
    set z : ℂ := Complex.exp ((Real.arccos x : ℂ) * Complex.I)
    have hz : z ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_exp_ofReal_mul_I]
    have hre := Complex.reCLM.hasSum (hRem_sum j z hz).1
    have hval : ((systemE γ lam j).evalSeries z -
        (aptekarevNumPoly γ n lam mVec j).eval z /
          (aptekarevDenPoly γ n lam mVec).eval z).re =
        systemF γ lam j x -
          (chebMLNumPolyReal γ n lam mVec j).eval x /
            (chebMLDenPolyReal γ n lam mVec).eval x := by
      rw [Complex.sub_re, systemE_apply, systemF_apply, chebMittagLefflerVal_def,
        ← trigMittagLefflerVal_eq_re, ← chebML_ratio_eq_re_div lam hmi j hx]
    rw [Complex.reCLM_apply, hval] at hre
    refine hre.congr_fun fun l ↦ ?_
    have hr_coeff : (systemE γ lam j - (aptekarevNumPoly γ n lam mVec j : ℂ⟦X⟧) *
        (aptekarevDenPoly γ n lam mVec : ℂ⟦X⟧)⁻¹).coeff (n + m + 1 + l) =
        ((PowerSeries.coeff (n + m + 1 + l) r_R : ℝ) : ℂ) := by
      dsimp [r_R]; rw [← hr_map, PowerSeries.coeff_map, Complex.ofRealHom_eq_coe]
    rw [hr_coeff, Complex.reCLM_apply, ← Real.cos_nat_mul_arccos _ hx, ← Complex.exp_nat_mul,
      show ((n + m + 1 + l : ℕ) : ℂ) * ((Real.arccos x : ℂ) * Complex.I) =
        (((n + m + 1 + l : ℕ) : ℝ) * Real.arccos x : ℝ) * Complex.I by push_cast; ring,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]

/-- **Theorem 6, Part 2 (Strict non-coincidence)**: when `mVec ≠ 0`,
`0 < λ_0 < ... < λ_{k-1}`, `∀ i, mVec i ≤ n`, `0 < n + γ`, and `Q_m ≠ 0` on `closedBall 0 1`,
NO linear Hermite–Chebyshev solution `(P', Q')` to Problem `A^{ch}` agrees with
`(chebMLNumPoly, chebMLDenPoly)` as rational functions on `[-1, 1]`. -/
theorem chebML_hermitePade_ne_hermiteJacobi {γ : ℝ} (hγ : NonNegIntFree γ) {n : ℕ}
    (hnγ : 0 < (n : ℝ) + γ) {k : ℕ} {lam : Fin k → ℝ} (hlam_pos : ∀ p, 0 < lam p)
    (hlam_mono : StrictMono lam) {mVec : Fin k → ℕ} (hm0 : mVec ≠ 0)
    (hn : ∀ i : Fin k, mVec i ≤ n)
    (hQ : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, (aptekarevDenPoly γ n lam mVec).eval z ≠ 0)
    {P' : Fin k → ℂ[X]} {Q' : ℂ[X]}
    (hPQ' : IsChebHermitePadeApprox (systemFSeries γ lam) n mVec P' Q') :
    ∃ (j : Fin k) (x : ℝ), x ∈ Set.Icc (-1 : ℝ) 1 ∧ Q'.eval (x : ℂ) ≠ 0 ∧
      chebHermitePadeRatio P' Q' j (x : ℂ) ≠
        (chebMLNumPoly γ n lam mVec j).eval (x : ℂ) /
          (chebMLDenPoly γ n lam mVec).eval (x : ℂ) := by
  obtain ⟨hQmem, hPmem, hT⟩ := isTrigHermitePadeApprox_chebToEvenLaurent hPQ'
  simp only [systemFSeries_toTrigSeries_apply] at hT
  obtain ⟨j, θ, hQθ, hne⟩ :=
    trigML_hermitePade_ne_hermiteJacobi hγ hnγ hlam_pos hlam_mono hm0 hn hQ hT
  refine ⟨j, Real.cos θ, ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩, ?_, ?_⟩
  · rwa [← evalTrig_chebToEvenLaurent _ Q' hQmem θ]
  · rw [chebHermitePadeRatio_def, ← evalTrig_chebToEvenLaurent _ (P' j) (hPmem j) θ,
      ← evalTrig_chebToEvenLaurent _ Q' hQmem θ, chebMLNumPoly_def, chebMLDenPoly_def,
      ← Complex.ofRealHom_eq_coe, Polynomial.eval_map_apply, Polynomial.eval_map_apply,
      Complex.ofRealHom_eq_coe, chebMLNumPolyReal_eval_cos, chebMLDenPolyReal_eval_cos]
    simpa [Complex.ofReal_div] using hne

/-- **Theorem 6**: for `NonNegIntFree γ`, `mVec ≠ 0`, and sufficiently large
`n ≥ n₀`:
1. `(chebMLNumPoly, chebMLDenPoly)` is a real nonlinear Hermite–Chebyshev approximation to
   `systemF γ lam`, with denominator `Q_m(e^{i arccos x}) * conj(Q_m(e^{i arccos x})) > 0` on
   `[-1, 1]` and repaired Laplace representation using `aptekarevWeight` on `0 < x ≤ 1`;
2. when `0 < λ_0 < ... < λ_{k-1}`, no linear Hermite–Chebyshev solution to Problem `A^{ch}`
   agrees with `(chebMLNumPoly, chebMLDenPoly)` as rational functions on `[-1, 1]`. -/
theorem theorem_t10 {γ : ℝ} (hγ : NonNegIntFree γ) {k : ℕ} {lam : Fin k → ℝ}
    (hlam_pos : ∀ p, 0 < lam p) (hlam_mono : StrictMono lam) {mVec : Fin k → ℕ}
    (hm0 : mVec ≠ 0) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (∀ i : Fin k, mVec i ≤ n) ∧
      IsChebHermiteJacobiApprox (systemF γ lam) n mVec
        (chebMLNumPoly γ n lam mVec) (chebMLDenPoly γ n lam mVec) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, (((chebMLDenPolyReal γ n lam mVec).eval x : ℝ) : ℂ) =
        (aptekarevDenPoly γ n lam mVec).eval (Complex.exp ((Real.arccos x : ℂ) * Complex.I)) *
          starRingEnd ℂ
            ((aptekarevDenPoly γ n lam mVec).eval
              (Complex.exp ((Real.arccos x : ℂ) * Complex.I)))) ∧
      (∀ x ∈ Set.Ioc (0 : ℝ) 1, (chebMLDenPolyReal γ n lam mVec).eval x =
        (1 / (Real.Gamma ((n : ℝ) + (PowerSeries.multiIndexOrder mVec : ℝ) + γ)) ^ 2) *
          ‖∫ t in Set.Ioi (0 : ℝ), ((aptekarevWeight γ n lam mVec t : ℝ) : ℂ) *
            Complex.exp (-(t : ℂ) *
              ((x : ℂ) + Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ)))‖ ^ 2) ∧
      ∀ (P' : Fin k → ℂ[X]) (Q' : ℂ[X]),
        IsChebHermitePadeApprox (systemFSeries γ lam) n mVec P' Q' →
        ∃ (j : Fin k) (x : ℝ), x ∈ Set.Icc (-1 : ℝ) 1 ∧ Q'.eval (x : ℂ) ≠ 0 ∧
          chebHermitePadeRatio P' Q' j (x : ℂ) ≠
            (chebMLNumPoly γ n lam mVec j).eval (x : ℂ) /
              (chebMLDenPoly γ n lam mVec).eval (x : ℂ) := by
  obtain ⟨n₀, hn₀⟩ := chebML_isChebHermiteJacobiApprox hγ lam mVec
  refine ⟨n₀, fun n hn ↦ ?_⟩
  obtain ⟨hmi, hnγ, hQ_ball, _, hHJ⟩ := hn₀ n hn
  exact ⟨hmi, hHJ, fun x hx ↦ chebMLDenPoly_eval_complex_eq γ n lam mVec hx,
    fun x hx ↦ chebMLDenPoly_eq_laplace_integral (by linarith) lam mVec hx,
    fun P' Q' hPQ' ↦ chebML_hermitePade_ne_hermiteJacobi hγ (by linarith) hlam_pos hlam_mono hm0
      hmi hQ_ball hPQ'⟩

end Theorem10

end Papers.arxiv_2507_15672
