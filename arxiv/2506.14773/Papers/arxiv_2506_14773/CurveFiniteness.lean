module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Colangelo, "Configurations in the
   Euclidean plane associated to a system of equations", arXiv:2506.14773,
   https://arxiv.org/abs/2506.14773. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Nullstellensatz
public import Papers.arxiv_2506_14773.Configuration
public import Papers.arxiv_2506_14773.Examples
public import Papers.arxiv_2506_14773.LinearRelations
public import Papers.arxiv_2506_14773.PlaneCurveBranches
import TauCeti.Algebra.Polynomial.Bivariate
import TauCeti.RingTheory.KrullDimension.FiniteType

open scoped Polynomial

/-!
# Curve-Branch Constancy of $\Gamma_T$ and Finiteness of Solutions to System (*)

This module formalizes Section 5 (Lemma 5.1 and Subsection 5.1: Lemmas 5.2–5.6 and Theorem 5.7)
and Main Theorem 1.1 of Francesco Colangelo, *"Configurations in the Euclidean plane associated to
a system of equations"* (`arXiv:2506.14773v1`).

## Main declarations

- `systemVariety_yProjection_subset_curve`, `systemVariety_yProjection_injOn`,
  `ringKrullDim_systemVariety_le_one`: Lemma 5.1, showing that the $Y$-projection maps
  `systemVariety P k` injectively into `clearedGammaDetPoly P k = 0` and that the coordinate ring
  of `systemVariety P k` has Krull dimension at most `1`.
- `curveDistSq`, `curveGammaDenom`, `curveGamma`, `curveGammaBar`: rational functions
  $\|Y - T\|^2$, $k_T \|Y - T\|^2 - 1$, $\Gamma_T(Y)$, and $\bar{\Gamma}_T(Y)$ in
  `PlaneCurveFunctionField f`.
- `curveDistSq_ne_zero`, `curveGammaDenom_ne_zero`: Lemma 5.2, non-vanishing of $\|Y - P_i\|^2$
  and $k_i \|Y - P_i\|^2 - 1$ on any curve component through a complex solution of System (*).
- `curveGamma_eq_zero_iff`, `curveGamma_ne_zero_of_zero`: Lemma 5.3, characterizing vanishing of
  $\Gamma_T(Y)$ on `f = 0` (and proving non-vanishing when $T = 0$ and $f \nmid \|Y\|^2$), with
  the explicit counterexample (`firstExampleCounterY`, `firstExampleCounterCirclePoly`) for
  $T \neq 0$.
- `ord_curveGamma_nonneg_of_isAffinePlace`: Lemma 5.4, showing $\Gamma_{P_i}(Y)$ has no poles at
  affine places under `NoThreeCollinear P` and `NoThreeCirclesCommonPoint P k`.
- `ord_curveGamma_nonneg_of_isPlaceAtInfinity`: Lemma 5.5, showing $\Gamma_{P_i}(Y)$ has no poles
  at places at infinity under `NoThreeCollinear P`.
- `exists_algebraMap_eq_curveGamma`: Lemma 5.6, concluding via Seidenberg's theorem that every
  $\Gamma_{P_i}(Y)$ is constant on `PlaneCurveFunctionField f`.
- `finite_complexSystemSolutions`, `finite_realSystemSolutions`: Theorem 5.7 and Main Theorem 1.1,
  proving finiteness of complex and real solutions of System (*).

## Source correspondence (`arXiv:2506.14773v1`, `main.tex`)

- Lemma 5.1 (`\label{lem071224}`, line 295): `systemVariety_yProjection_subset_curve`,
  `systemVariety_yProjection_injOn`, `ringKrullDim_systemVariety_le_one`.
- Lemma 5.2 (`\label{lem20apr}`, line 302): `curveDistSq_ne_zero`, `curveGammaDenom_ne_zero`.
- Lemma 5.3 (`\label{lemE071224}`, line 310): `curveGamma_eq_zero_iff`,
  `curveGamma_ne_zero_of_zero`, `firstExampleCounterY`, `firstExampleCounterCirclePoly`.
- Lemma 5.4 (`\label{lem17apr}`, line 315): `ord_curveGamma_nonneg_of_isAffinePlace`.
- Lemma 5.5 (`\label{lemH071224}`, line 356): `ord_curveGamma_nonneg_of_isPlaceAtInfinity`.
- Lemma 5.6 (`\label{prop19apr}`, line 422): `exists_algebraMap_eq_curveGamma`.
- Theorem 5.7 (`\label{prop081224}`, line 429) and Main Theorem 1.1 (`\label{main}`, line 94):
  `finite_complexSystemSolutions`, `finite_realSystemSolutions`.

## Formalization Notes

- **Zero-locus characterization in Lemma 5.3 (`arXiv:2506.14773v1`, Section 5.1
  `\label{lemE071224}`, lines 310–314)**: the proof asserts that $\Gamma_T(\gamma) = 0$ implies
  $\|Y - T\|^2 = 0$, omitting $-\|T\|^2$ in `\label{eq241}`. The exact condition is
  $(1 - k_T \|T\|^2)\|Y - T\|^2 + \|T\|^2 = 0$ (`curveGamma_eq_zero_iff`), which holds for
  $T = 0$ (`curveGamma_ne_zero_of_zero`) but fails for $A = (-1, -1), k_A = 11/10$ along
  `firstExampleCounterCirclePoly` (`firstExampleCounterY`).
- **Quadratic syzygy hypothesis in Lemma 5.4 (`arXiv:2506.14773v1`, Section 5.1 `\label{lem17apr}`,
  lines 315–355)**: the proof uses both `\label{eqE071224}` and `\label{eqG071224}`
  (`curveGammaQuadRel`), which hold on any curve component with infinitely many $Y$-projections
  of solutions of System (*) (line 301).
-/

@[expose] public section

namespace Papers.arxiv_2506_14773

/-! ### 1. Section 5, Lemma 5.1: $Y$-projection and Krull dimension of $\mathfrak{V}$ -/

section VarietyDimension
/-- The $Y$-projection `v ↦ ![v 2, v 3]` maps `systemVariety P k` into the zero locus of the
cleared-denominator planar curve polynomial `clearedGammaDetPoly P k`. -/
theorem systemVariety_yProjection_subset_curve
    {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} {k : Fin 4 → ℝ} :
    (fun v : Fin 4 → ℂ ↦ ![v 2, v 3]) '' systemVariety P k ⊆
      {Y : Fin 2 → ℂ | MvPolynomial.eval Y (clearedGammaDetPoly P k) = 0} := by
  rintro _ ⟨v, hv, rfl⟩; exact eval_clearedGammaDetPoly_eq_zero_of_mem_systemVariety hv
/-- Under `NoThreeCollinear P`, the $Y$-projection `v ↦ ![v 2, v 3]` is injective on
`systemVariety P k`. -/
theorem systemVariety_yProjection_injOn
    {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} {k : Fin 4 → ℝ} (hP : NoThreeCollinear P) :
    Set.InjOn (fun v : Fin 4 → ℂ ↦ ![v 2, v 3]) (systemVariety P k) := by
  have h012 : ¬ Collinear ℝ ({P 0, P 1, P 2} : Set (EuclideanSpace ℝ (Fin 2))) :=
    hP (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by decide)
  intro v₁ hv₁ v₂ hv₂ heq
  dsimp only at heq
  obtain ⟨hv₁0, hv₁1⟩ := coord_eq_cramer_of_mem_systemVariety hv₁ h012
  obtain ⟨hv₂0, hv₂1⟩ := coord_eq_cramer_of_mem_systemVariety hv₂ h012
  have h0 : v₁ 0 = v₂ 0 := hv₁0.trans (by rw [heq, ← hv₂0])
  have h1 : v₁ 1 = v₂ 1 := hv₁1.trans (by rw [heq, ← hv₂1])
  ext i; fin_cases i
  · exact h0
  · exact h1
  · exact congrFun heq 0
  · exact congrFun heq 1

private noncomputable def embedYVars : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.rename ![2, 3]

private lemma eval_embedYVars (v : Fin 4 → ℂ) (p : MvPolynomial (Fin 2) ℂ) :
    MvPolynomial.eval v (embedYVars p) = MvPolynomial.eval ![v 2, v 3] p := by
  have hcomp : v ∘ ![2, 3] = ![v 2, v 3] := by ext i; fin_cases i <;> rfl
  rw [embedYVars, MvPolynomial.eval_rename, hcomp]

private noncomputable def clearedCramerDenom2
    (P : Fin 4 → EuclideanSpace ℝ (Fin 2)) (k : Fin 4 → ℝ) : MvPolynomial (Fin 2) ℂ :=
  gammaDenomPoly2 (P 0) (k 0) * gammaDenomPoly2 (P 1) (k 1) * gammaDenomPoly2 (P 2) (k 2)

private noncomputable def clearedCramerNum0
    (P : Fin 4 → EuclideanSpace ℝ (Fin 2)) (k : Fin 4 → ℝ) : MvPolynomial (Fin 2) ℂ :=
  (gammaNumerPoly2 (P 1) (k 1) * gammaDenomPoly2 (P 0) (k 0) -
      gammaNumerPoly2 (P 0) (k 0) * gammaDenomPoly2 (P 1) (k 1)) *
    MvPolynomial.C ((P 0 1 - P 2 1 : ℝ) : ℂ) * gammaDenomPoly2 (P 2) (k 2) -
  MvPolynomial.C ((P 0 1 - P 1 1 : ℝ) : ℂ) *
    (gammaNumerPoly2 (P 2) (k 2) * gammaDenomPoly2 (P 0) (k 0) -
      gammaNumerPoly2 (P 0) (k 0) * gammaDenomPoly2 (P 2) (k 2)) * gammaDenomPoly2 (P 1) (k 1)

private noncomputable def clearedCramerNum1
    (P : Fin 4 → EuclideanSpace ℝ (Fin 2)) (k : Fin 4 → ℝ) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.C ((P 0 0 - P 1 0 : ℝ) : ℂ) *
    (gammaNumerPoly2 (P 2) (k 2) * gammaDenomPoly2 (P 0) (k 0) -
      gammaNumerPoly2 (P 0) (k 0) * gammaDenomPoly2 (P 2) (k 2)) * gammaDenomPoly2 (P 1) (k 1) -
  (gammaNumerPoly2 (P 1) (k 1) * gammaDenomPoly2 (P 0) (k 0) -
      gammaNumerPoly2 (P 0) (k 0) * gammaDenomPoly2 (P 1) (k 1)) *
    MvPolynomial.C ((P 0 0 - P 2 0 : ℝ) : ℂ) * gammaDenomPoly2 (P 2) (k 2)

private lemma eval_clearedCramer_rel {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} {k : Fin 4 → ℝ}
    {v : Fin 4 → ℂ} (hv : v ∈ systemVariety P k) :
    MvPolynomial.eval v (embedYVars (clearedCramerDenom2 P k)) *
        (2 * (planarDet (P 0) (P 1) (P 2) : ℂ) * v 0) =
      MvPolynomial.eval v (embedYVars (clearedCramerNum0 P k)) ∧
    MvPolynomial.eval v (embedYVars (clearedCramerDenom2 P k)) *
        (2 * (planarDet (P 0) (P 1) (P 2) : ℂ) * v 1) =
      MvPolynomial.eval v (embedYVars (clearedCramerNum1 P k)) := by
  have hd := mul_complexDistSq_sub_one_ne_zero_of_mem_systemVariety hv
  have hnum : ∀ j : Fin 4, MvPolynomial.eval ![v 2, v 3] (gammaNumerPoly2 (P j) (k j)) =
      gammaVal (P j) (k j) ![v 2, v 3] *
        ((k j : ℂ) * complexDistSq ![v 2, v 3] (embedRealPlane (P j)) - 1) := fun j ↦ by
    rw [eval_gammaNumerPoly2, gammaVal_def, sub_mul, div_mul_cancel₀ _ (hd j)]
  obtain ⟨hc0, hc1⟩ := two_planarDet_mul_coord_of_mem_systemVariety hv 0 1 2
  simp only [eval_embedYVars, hc0, hc1, clearedCramerDenom2, clearedCramerNum0, clearedCramerNum1,
    cramerDetX0_eq, cramerDetX1_eq, map_sub, map_mul, MvPolynomial.eval_C, hnum,
    eval_gammaDenomPoly2]
  exact ⟨by ring, by ring⟩

private def liftLTSeriesQuotient {A : Type*} [CommRing A] {q : Ideal A}
    (l : LTSeries (PrimeSpectrum A)) (hq : q ≤ l.head.asIdeal) :
    LTSeries (PrimeSpectrum (A ⧸ q)) where
  length := l.length
  toFun i := ⟨(l i).asIdeal.map (Ideal.Quotient.mk q),
    Ideal.isPrime_map_quotientMk_of_isPrime (hq.trans (l.head_le i))⟩
  step i := by
    change (l i.castSucc).asIdeal.map (Ideal.Quotient.mk q) <
      (l i.succ).asIdeal.map (Ideal.Quotient.mk q)
    refine lt_of_le_of_ne (Ideal.map_mono (le_of_lt (l.step i))) fun hmap ↦ ?_
    have hcomap := congrArg (Ideal.comap (Ideal.Quotient.mk q)) hmap
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective,
      Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective,
      Ideal.mk_ker,
      sup_eq_left.mpr (hq.trans (l.head_le i.castSucc)),
      sup_eq_left.mpr (hq.trans (l.head_le i.succ))] at hcomap
    exact (ne_of_lt (l.step i)) (PrimeSpectrum.ext hcomap)

private lemma krullDim_prime_quotient_le_one
    {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} {k : Fin 4 → ℝ}
    (hP : NoThreeCollinear P) (hk : ∀ i : Fin 4, k i ≠ 0)
    (D : Type) [CommRing D] [IsDomain D] [Algebra ℂ D] [Algebra.FiniteType ℂ D]
    (π : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] D) (hπ_surj : Function.Surjective π)
    (hπ_zero : ∀ g : MvPolynomial (Fin 4) ℂ,
      (∀ v ∈ systemVariety P k, MvPolynomial.eval v g = 0) → π g = 0) :
    ringKrullDim D ≤ 1 := by
  set K := FractionRing D
  have hπC : ∀ c : ℂ, π (MvPolynomial.C c) = algebraMap ℂ D c := fun c ↦ π.commutes c
  have h2det_ne : (2 * (planarDet (P 0) (P 1) (P 2) : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr
      (hP.planarDet_ne_zero (by decide) (by decide) (by decide)))
  set d : D := π (embedYVars (clearedCramerDenom2 P k))
  have hd_ne : d ≠ 0 := by
    intro hd0
    have hdK : algebraMap D K d = 0 := by rw [hd0, map_zero]
    have hfactor : ∀ j : Fin 4,
        algebraMap D K (π (embedYVars (gammaDenomPoly2 (P j) (k j)))) ≠ 0 := by
      intro j hj0
      have hsysK : algebraMap D K (π (systemPoly (P j) (k j))) = 0 := by
        rw [hπ_zero _ fun v hv ↦ hv j, map_zero]
      set qX := algebraMap D K (π ((MvPolynomial.X 0 - MvPolynomial.C (P j 0 : ℂ)) ^ 2 +
        (MvPolynomial.X 1 - MvPolynomial.C (P j 1 : ℂ)) ^ 2))
      set qY := algebraMap D K (π ((MvPolynomial.X 2 - MvPolynomial.C (P j 0 : ℂ)) ^ 2 +
        (MvPolynomial.X 3 - MvPolynomial.C (P j 1 : ℂ)) ^ 2))
      have hqY_rel : algebraMap D K (π (embedYVars (gammaDenomPoly2 (P j) (k j)))) =
          algebraMap ℂ K (k j : ℂ) * qY - 1 := by
        simp only [embedYVars, gammaDenomPoly2_def, distSqPoly2_def, map_sub, map_add, map_mul,
          map_pow, map_one, MvPolynomial.rename_X, MvPolynomial.rename_C, Matrix.cons_val_zero,
          Matrix.cons_val_one, hπC, ← IsScalarTower.algebraMap_apply ℂ D K, qY]
      have hsys_rel : algebraMap ℂ K (k j : ℂ) * qX * qY - qX - qY = 0 := by
        simpa only [systemPoly_def, map_sub, map_add, map_mul, map_pow,
          hπC, ← IsScalarTower.algebraMap_apply ℂ D K, qX, qY] using hsysK
      rw [hqY_rel] at hj0
      have hqY0 : qY = 0 := by linear_combination qX * hj0 - hsys_rel
      rw [hqY0, mul_zero, zero_sub] at hj0; exact neg_ne_zero.mpr one_ne_zero hj0
    simp only [d, clearedCramerDenom2, map_mul] at hdK
    exact mul_ne_zero (mul_ne_zero (hfactor 0) (hfactor 1)) (hfactor 2) hdK
  have hdimD : ringKrullDim (Localization.Away d) = ringKrullDim D :=
    TauCeti.ringKrullDim_localization_away ℂ hd_ne (Localization.Away d)
  set J₀ : Ideal (MvPolynomial (Fin 2) ℂ) := Ideal.span {clearedGammaDetPoly P k}
  set S₀ := MvPolynomial (Fin 2) ℂ ⧸ J₀
  set d₀ : S₀ := Ideal.Quotient.mk J₀ (clearedCramerDenom2 P k)
  have hkerJ₀ : J₀ ≤ RingHom.ker (π.comp embedYVars).toRingHom := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, AlgHom.comp_apply]
    refine hπ_zero _ fun v hv ↦ ?_
    rw [eval_embedYVars]; exact eval_clearedGammaDetPoly_eq_zero_of_mem_systemVariety hv
  let liftS₀ : S₀ →ₐ[ℂ] Localization.Away d :=
    (IsScalarTower.toAlgHom ℂ D (Localization.Away d)).comp
      (Ideal.Quotient.liftₐ J₀ (π.comp embedYVars) fun _ ha ↦ hkerJ₀ ha)
  have hd₀_unit : IsUnit (liftS₀ d₀) := IsLocalization.Away.algebraMap_isUnit d
  let ψ : Localization.Away d₀ →ₐ[ℂ] Localization.Away d :=
    IsLocalization.Away.liftAlgHom d₀ hd₀_unit
  have hψ_surj : Function.Surjective ψ := by
    let sub : Subalgebra ℂ (Localization.Away d) := ψ.range
    have hmem_poly : ∀ q : MvPolynomial (Fin 2) ℂ,
        algebraMap D (Localization.Away d) (π (embedYVars q)) ∈ sub := fun q ↦
      ⟨algebraMap S₀ (Localization.Away d₀) (Ideal.Quotient.mk J₀ q),
        IsLocalization.Away.lift_eq d₀ hd₀_unit _⟩
    have hinv_mem : IsLocalization.Away.invSelf (S := Localization.Away d) d ∈ sub := by
      refine ⟨IsLocalization.Away.invSelf (S := Localization.Away d₀) d₀, ?_⟩
      apply IsUnit.mul_left_cancel (IsLocalization.Away.algebraMap_isUnit d)
      have h1 : ψ (algebraMap S₀ (Localization.Away d₀) d₀) =
          algebraMap D (Localization.Away d) d := IsLocalization.Away.lift_eq d₀ hd₀_unit d₀
      calc algebraMap D (Localization.Away d) d *
            ψ (IsLocalization.Away.invSelf (S := Localization.Away d₀) d₀)
          = ψ (algebraMap S₀ (Localization.Away d₀) d₀ *
              IsLocalization.Away.invSelf (S := Localization.Away d₀) d₀) := by rw [map_mul, h1]
        _ = 1 := by rw [IsLocalization.Away.mul_invSelf, map_one]
        _ = algebraMap D (Localization.Away d) d *
              IsLocalization.Away.invSelf (S := Localization.Away d) d :=
            (IsLocalization.Away.mul_invSelf d).symm
    have hX_solve : ∀ (j : Fin 2) (num : MvPolynomial (Fin 2) ℂ),
        (∀ v ∈ systemVariety P k,
          MvPolynomial.eval v (embedYVars (clearedCramerDenom2 P k)) *
              (2 * (planarDet (P 0) (P 1) (P 2) : ℂ) * v (Fin.castAdd 2 j)) =
            MvPolynomial.eval v (embedYVars num)) →
        algebraMap D (Localization.Away d) (π (MvPolynomial.X (Fin.castAdd 2 j))) ∈ sub := by
      intro j num hrel
      have hrelD : π (embedYVars (clearedCramerDenom2 P k)) *
          (algebraMap ℂ D (2 * (planarDet (P 0) (P 1) (P 2) : ℂ)) *
            π (MvPolynomial.X (Fin.castAdd 2 j))) = π (embedYVars num) := by
        rw [← sub_eq_zero]
        have h0 := hπ_zero (embedYVars (clearedCramerDenom2 P k) *
          (MvPolynomial.C (2 * (planarDet (P 0) (P 1) (P 2) : ℂ)) *
            MvPolynomial.X (Fin.castAdd 2 j)) - embedYVars num) fun v hv ↦ by
          simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
          rw [hrel v hv, sub_self]
        simpa only [map_sub, map_mul, hπC] using h0
      have hrel' := congrArg (algebraMap D (Localization.Away d)) hrelD
      simp only [map_mul, ← IsScalarTower.algebraMap_apply ℂ D (Localization.Away d)] at hrel'
      have hc : algebraMap ℂ (Localization.Away d)
            (2 * (planarDet (P 0) (P 1) (P 2) : ℂ))⁻¹ *
          algebraMap ℂ (Localization.Away d) (2 * (planarDet (P 0) (P 1) (P 2) : ℂ)) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ h2det_ne, map_one]
      have hsolve : algebraMap D (Localization.Away d) (π (MvPolynomial.X (Fin.castAdd 2 j))) =
          algebraMap ℂ (Localization.Away d) (2 * (planarDet (P 0) (P 1) (P 2) : ℂ))⁻¹ *
            IsLocalization.Away.invSelf (S := Localization.Away d) d *
            algebraMap D (Localization.Away d) (π (embedYVars num)) := by
        have hd_inv : IsLocalization.Away.invSelf (S := Localization.Away d) d *
            algebraMap D (Localization.Away d) d = 1 := by
          rw [mul_comm, IsLocalization.Away.mul_invSelf]
        have hd_eq : algebraMap D (Localization.Away d) d =
            algebraMap D (Localization.Away d) (π (embedYVars (clearedCramerDenom2 P k))) := rfl
        calc algebraMap D (Localization.Away d) (π (MvPolynomial.X (Fin.castAdd 2 j)))
            = (algebraMap ℂ (Localization.Away d)
                  (2 * (planarDet (P 0) (P 1) (P 2) : ℂ))⁻¹ *
                algebraMap ℂ (Localization.Away d) (2 * (planarDet (P 0) (P 1) (P 2) : ℂ))) *
              ((IsLocalization.Away.invSelf (S := Localization.Away d) d *
                  algebraMap D (Localization.Away d) d) *
                algebraMap D (Localization.Away d) (π (MvPolynomial.X (Fin.castAdd 2 j)))) := by
              rw [hc, hd_inv, one_mul, one_mul]
          _ = algebraMap ℂ (Localization.Away d) (2 * (planarDet (P 0) (P 1) (P 2) : ℂ))⁻¹ *
                IsLocalization.Away.invSelf (S := Localization.Away d) d *
                (algebraMap D (Localization.Away d) (π (embedYVars (clearedCramerDenom2 P k))) *
                  (algebraMap ℂ (Localization.Away d) 2 *
                    algebraMap ℂ (Localization.Away d) (planarDet (P 0) (P 1) (P 2) : ℂ) *
                    algebraMap D (Localization.Away d)
                      (π (MvPolynomial.X (Fin.castAdd 2 j))))) := by
              rw [hd_eq, map_mul]; ring
          _ = _ := by rw [hrel']
      rw [hsolve]; exact sub.mul_mem (sub.mul_mem (sub.algebraMap_mem _) hinv_mem) (hmem_poly _)
    have hD_mem : ∀ r : D, algebraMap D (Localization.Away d) r ∈ sub := by
      intro r; obtain ⟨g, rfl⟩ := hπ_surj r
      induction g using MvPolynomial.induction_on with
      | C c =>
        rw [hπC, ← IsScalarTower.algebraMap_apply ℂ D (Localization.Away d)]
        exact sub.algebraMap_mem c
      | add g₁ g₂ hg₁ hg₂ => rw [map_add, map_add]; exact sub.add_mem hg₁ hg₂
      | mul_X g i hg =>
        rw [map_mul, map_mul]; refine sub.mul_mem hg ?_
        fin_cases i
        · exact hX_solve 0 (clearedCramerNum0 P k) fun _ hv ↦ (eval_clearedCramer_rel hv).1
        · exact hX_solve 1 (clearedCramerNum1 P k) fun _ hv ↦ (eval_clearedCramer_rel hv).2
        · simpa [embedYVars] using hmem_poly (MvPolynomial.X 0)
        · simpa [embedYVars] using hmem_poly (MvPolynomial.X 1)
    intro z
    obtain ⟨⟨r, ⟨_, n, rfl⟩⟩, hz⟩ := IsLocalization.surj (Submonoid.powers d) z
    have hpow : algebraMap D (Localization.Away d) (d ^ n) *
        IsLocalization.Away.invSelf (S := Localization.Away d) d ^ n = 1 := by
      rw [map_pow, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow]
    have hz_eq : z = algebraMap D (Localization.Away d) r *
        IsLocalization.Away.invSelf (S := Localization.Away d) d ^ n := by
      calc z = (z * algebraMap D (Localization.Away d) (d ^ n)) *
              IsLocalization.Away.invSelf (S := Localization.Away d) d ^ n := by
            rw [mul_assoc, hpow, mul_one]
        _ = _ := by rw [hz]
    rw [hz_eq]; exact sub.mul_mem (hD_mem r) (sub.pow_mem hinv_mem n)
  have hdim_loc₀ : ringKrullDim (Localization.Away d₀) ≤ 1 := by
    have : IsDomain (Localization.Away d) := IsLocalization.isDomain_localization
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr hd_ne))
    have : Nontrivial (Localization.Away d₀) := RingHom.domain_nontrivial ψ.toRingHom
    rw [ringKrullDim, Order.krullDim_eq_iSup_length, ← WithBot.coe_one, WithBot.coe_le_coe]
    refine iSup_le fun l₀ ↦ ?_
    let qMap : MvPolynomial (Fin 2) ℂ →+* Localization.Away d₀ :=
      (algebraMap S₀ (Localization.Away d₀)).comp (Ideal.Quotient.mk J₀)
    have hqMap_inj : Function.Injective (PrimeSpectrum.comap qMap) :=
      ((PrimeSpectrum.isClosedEmbedding_comap_of_surjective (MvPolynomial (Fin 2) ℂ ⧸ J₀)
          (Ideal.Quotient.mk J₀) Ideal.Quotient.mk_surjective).isEmbedding.injective).comp
        ((PrimeSpectrum.localization_away_isOpenEmbedding
          (R := S₀) (Localization.Away d₀) d₀).isEmbedding.injective)
    have hqMap_mono : StrictMono (PrimeSpectrum.comap qMap) := fun _ _ hlt ↦
      lt_of_le_of_ne (Ideal.comap_mono (le_of_lt hlt)) fun heq ↦ (ne_of_lt hlt) (hqMap_inj heq)
    let l₀' := l₀.map (PrimeSpectrum.comap qMap) hqMap_mono
    set q₀ : Ideal (MvPolynomial (Fin 2) ℂ) := l₀'.head.asIdeal
    have hq₀_prime : q₀.IsPrime := l₀'.head.isPrime
    have hdet_mem : clearedGammaDetPoly P k ∈ q₀ := by
      change qMap (clearedGammaDetPoly P k) ∈ l₀.head.asIdeal
      have h0 : qMap (clearedGammaDetPoly P k) = 0 := by
        simp [qMap, S₀, J₀,
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))]
      rw [h0]; exact l₀.head.asIdeal.zero_mem
    have hq₀_ne_bot : q₀ ≠ ⊥ := fun hbot ↦
      clearedGammaDetPoly_ne_zero hP hk (Ideal.mem_bot.mp (hbot ▸ hdet_mem))
    have hbot_prime : (⊥ : Ideal (MvPolynomial (Fin 2) ℂ)).IsPrime :=
      ⟨by simp, fun {a b} hab ↦ by simpa [mul_eq_zero] using hab⟩
    have hht_pos : (1 : ℕ∞) ≤ q₀.height := by
      have hbot_lt : (⟨⊥, hbot_prime⟩ : PrimeSpectrum (MvPolynomial (Fin 2) ℂ)) < ⟨q₀, hq₀_prime⟩ :=
        lt_of_le_of_ne bot_le fun h ↦ hq₀_ne_bot (congrArg PrimeSpectrum.asIdeal h).symm
      let pChain : LTSeries (PrimeSpectrum (MvPolynomial (Fin 2) ℂ)) :=
        { length := 1, toFun := ![⟨⊥, hbot_prime⟩, ⟨q₀, hq₀_prime⟩],
          step := fun i ↦ by fin_cases i; exact hbot_lt }
      have h1 :
          (1 : ℕ∞) ≤ Order.height (⟨q₀, hq₀_prime⟩ : PrimeSpectrum (MvPolynomial (Fin 2) ℂ)) :=
        @Order.length_le_height_last _ _ pChain
      rwa [← PrimeSpectrum.height_eq_orderHeight (p := ⟨q₀, hq₀_prime⟩)] at h1
    have hform := Ideal.height_add_ringKrullDim_quotient_of_finiteType ℂ q₀
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add, Nat.card_eq_fintype_card, Fintype.card_fin] at hform
    have hq₀_dim : ringKrullDim (MvPolynomial (Fin 2) ℂ ⧸ q₀) ≤ 1 := by
      have hle : ((1 : ℕ∞) : WithBot ℕ∞) + ringKrullDim (MvPolynomial (Fin 2) ℂ ⧸ q₀) ≤
          ((2 : ℕ∞) : WithBot ℕ∞) :=
        (add_le_add_left (WithBot.coe_le_coe.mpr hht_pos) _).trans_eq hform
      cases h : ringKrullDim (MvPolynomial (Fin 2) ℂ ⧸ q₀) using WithBot.recBotCoe with
      | bot => exact bot_le
      | coe d =>
        rw [h, ← WithBot.coe_add, WithBot.coe_le_coe] at hle
        change ((d : ℕ∞) : WithBot ℕ∞) ≤ ((1 : ℕ∞) : WithBot ℕ∞); rw [WithBot.coe_le_coe]
        cases d with | top => simp at hle | coe n => norm_cast at hle ⊢; omega
    rw [← WithBot.coe_le_coe, WithBot.coe_one]
    exact (Order.LTSeries.length_le_krullDim (liftLTSeriesQuotient l₀' le_rfl)).trans hq₀_dim
  calc ringKrullDim D = ringKrullDim (Localization.Away d) := hdimD.symm
    _ ≤ ringKrullDim (Localization.Away d₀) := ringKrullDim_le_of_surjective ψ.toRingHom hψ_surj
    _ ≤ 1 := hdim_loc₀
/-- Lemma 5.1 (`\label{lem071224}`): when `systemVariety P k` is non-empty, `NoThreeCollinear P`,
and `∀ i, k i ≠ 0`, the coordinate ring of `systemVariety P k` has Krull dimension at most `1`. -/
theorem ringKrullDim_systemVariety_le_one
    {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} {k : Fin 4 → ℝ}
    (hV : (systemVariety P k).Nonempty) (hP : NoThreeCollinear P)
    (hk : ∀ i : Fin 4, k i ≠ 0) :
    ringKrullDim
      (MvPolynomial (Fin 4) ℂ ⧸ MvPolynomial.vanishingIdeal ℂ (systemVariety P k)) ≤ 1 := by
  set I := MvPolynomial.vanishingIdeal ℂ (systemVariety P k)
  set R := MvPolynomial (Fin 4) ℂ ⧸ I
  obtain ⟨v₀, hv₀⟩ := hV
  have : Nontrivial R := Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ by
    have h1 : (1 : MvPolynomial (Fin 4) ℂ) ∈ I := htop ▸ Submodule.mem_top
    simpa using MvPolynomial.mem_vanishingIdeal_iff.mp h1 v₀ hv₀
  rw [ringKrullDim, Order.krullDim_eq_iSup_length, ← WithBot.coe_one, WithBot.coe_le_coe]
  refine iSup_le fun l ↦ ?_
  set p : Ideal R := l.head.asIdeal
  have : p.IsPrime := l.head.isPrime
  have : IsDomain (R ⧸ p) := (Ideal.Quotient.isDomain_iff_prime p).mpr ‹_›
  let π : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] R ⧸ p :=
    (Ideal.Quotient.mkₐ ℂ p).comp (Ideal.Quotient.mkₐ ℂ I)
  have hπ_surj : Function.Surjective π :=
    Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
  have hπ_zero : ∀ g : MvPolynomial (Fin 4) ℂ,
      (∀ v ∈ systemVariety P k, MvPolynomial.eval v g = 0) → π g = 0 := fun g hg ↦ by
    change (Ideal.Quotient.mkₐ ℂ p) (Ideal.Quotient.mk I g) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (MvPolynomial.mem_vanishingIdeal_iff.mpr hg), map_zero]
  have : Algebra.FiniteType ℂ (R ⧸ p) := Algebra.FiniteType.of_surjective π hπ_surj
  rw [← WithBot.coe_le_coe, WithBot.coe_one]
  exact (Order.LTSeries.length_le_krullDim (liftLTSeriesQuotient l le_rfl)).trans
    (krullDim_prime_quotient_le_one hP hk (R ⧸ p) π hπ_surj hπ_zero)

end VarietyDimension

/-! ### 2. Subsection 5.1: Plane curve rational functions -/

section CurveRationalFunctions

/-- Squared-distance polynomial `distSqPoly2 T` evaluated in `PlaneCurveFunctionField f`. -/
noncomputable def curveDistSq (f : MvPolynomial (Fin 2) ℂ)
    (T : EuclideanSpace ℝ (Fin 2)) : PlaneCurveFunctionField f :=
  planeCurveEval f (distSqPoly2 T)

theorem curveDistSq_def (f : MvPolynomial (Fin 2) ℂ) (T : EuclideanSpace ℝ (Fin 2)) :
    curveDistSq f T = planeCurveEval f (distSqPoly2 T) := rfl

/-- Expansion of `curveDistSq f T` in terms of the canonical coordinate functions `curveCoordY0 f`
and `curveCoordY1 f`. -/
theorem curveDistSq_eq_expand (f : MvPolynomial (Fin 2) ℂ) (T : EuclideanSpace ℝ (Fin 2)) :
    curveDistSq f T =
      (curveCoordY0 f - algebraMap ℂ _ (T 0 : ℂ)) ^ 2 +
        (curveCoordY1 f - algebraMap ℂ _ (T 1 : ℂ)) ^ 2 := by
  simp [curveDistSq_def, distSqPoly2_def]

/-- Denominator polynomial `gammaDenomPoly2 T kT` evaluated in `PlaneCurveFunctionField f`. -/
noncomputable def curveGammaDenom (f : MvPolynomial (Fin 2) ℂ)
    (T : EuclideanSpace ℝ (Fin 2)) (kT : ℝ) : PlaneCurveFunctionField f :=
  planeCurveEval f (gammaDenomPoly2 T kT)

theorem curveGammaDenom_def (f : MvPolynomial (Fin 2) ℂ)
    (T : EuclideanSpace ℝ (Fin 2)) (kT : ℝ) :
    curveGammaDenom f T kT = planeCurveEval f (gammaDenomPoly2 T kT) := rfl

@[simp, grind =]
theorem curveGammaDenom_eq (f : MvPolynomial (Fin 2) ℂ)
    (T : EuclideanSpace ℝ (Fin 2)) (kT : ℝ) :
    curveGammaDenom f T kT = algebraMap ℂ _ (kT : ℂ) * curveDistSq f T - 1 := by
  simp [curveGammaDenom_def, gammaDenomPoly2_def, curveDistSq_def]

/-- Rational function $\Gamma_T(Y) = \frac{\|Y - T\|^2}{k_T \|Y - T\|^2 - 1} - \|T\|^2$ in the
function field `PlaneCurveFunctionField f`. -/
noncomputable def curveGamma (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)]
    (T : EuclideanSpace ℝ (Fin 2)) (kT : ℝ) : PlaneCurveFunctionField f :=
  curveDistSq f T / curveGammaDenom f T kT - algebraMap ℂ _ ((‖T‖ ^ 2 : ℝ) : ℂ)

theorem curveGamma_def (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)]
    (T : EuclideanSpace ℝ (Fin 2)) (kT : ℝ) :
    curveGamma f T kT =
      curveDistSq f T / curveGammaDenom f T kT - algebraMap ℂ _ ((‖T‖ ^ 2 : ℝ) : ℂ) := rfl

/-- Shifted rational function $\bar{\Gamma}_T(Y) = \Gamma_T(Y) + \|T\|^2$ in the function field
`PlaneCurveFunctionField f`. -/
noncomputable def curveGammaBar (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)]
    (T : EuclideanSpace ℝ (Fin 2)) (kT : ℝ) : PlaneCurveFunctionField f :=
  curveGamma f T kT + algebraMap ℂ _ ((‖T‖ ^ 2 : ℝ) : ℂ)

theorem curveGammaBar_def (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)]
    (T : EuclideanSpace ℝ (Fin 2)) (kT : ℝ) :
    curveGammaBar f T kT = curveGamma f T kT + algebraMap ℂ _ ((‖T‖ ^ 2 : ℝ) : ℂ) := rfl

@[simp, grind =]
theorem curveGammaBar_eq (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)]
    (T : EuclideanSpace ℝ (Fin 2)) (kT : ℝ) :
    curveGammaBar f T kT = curveDistSq f T / curveGammaDenom f T kT :=
  sub_add_cancel _ _

/-- Expression of `curveGamma f T kT` as a single fraction
`planeCurveEval f (gammaNumerPoly2 T kT) / curveGammaDenom f T kT` when
`curveGammaDenom f T kT ≠ 0`. -/
theorem curveGamma_eq_div (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)]
    {T : EuclideanSpace ℝ (Fin 2)} {kT : ℝ} (hden : curveGammaDenom f T kT ≠ 0) :
    curveGamma f T kT =
      planeCurveEval f (gammaNumerPoly2 T kT) / curveGammaDenom f T kT := by
  rw [curveGamma_def, gammaNumerPoly2_def, map_sub, map_mul, planeCurveEval_C,
    ← curveDistSq_def, ← curveGammaDenom_def, sub_div, mul_div_cancel_right₀ _ hden]

end CurveRationalFunctions

/-! ### 3. Subsection 5.1, Lemmas 5.2 and 5.3 -/

section NonVanishingAndZeroLocus

private lemma planeCurveEval_ne_zero_of_eval_ne_zero {f g : MvPolynomial (Fin 2) ℂ}
    [Fact (Irreducible f)] {Y₀ : Fin 2 → ℂ} (hfY₀ : MvPolynomial.eval Y₀ f = 0)
    (hgY₀ : MvPolynomial.eval Y₀ g ≠ 0) :
    planeCurveEval f g ≠ 0 := by
  obtain ⟨γ, hγ⟩ := exists_place_isPlaceCenteredAtAffine f hfY₀
  have hval := hγ.valuation_planeCurveEval_eq_one_of_eval_ne_zero f hgY₀
  intro hzero
  rw [hzero, map_zero] at hval
  exact zero_ne_one hval

/-- Lemma 5.2 (`\label{lem20apr}`, first part): if `f = 0` passes through the $Y$-coordinate `Y₀`
of some complex solution `(X₀, Y₀)` of System (*), then `curveDistSq f (P i) ≠ 0` for all
`i : Fin 4`. -/
theorem curveDistSq_ne_zero (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)]
    {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} {k : Fin 4 → ℝ}
    (hex : ∃ X₀ Y₀, MvPolynomial.eval Y₀ f = 0 ∧ IsComplexSystemSolution P k X₀ Y₀)
    (i : Fin 4) :
    curveDistSq f (P i) ≠ 0 := by
  obtain ⟨_, Y₀, hfY₀, hsol⟩ := hex
  exact planeCurveEval_ne_zero_of_eval_ne_zero hfY₀ (by rw [eval_distSqPoly2]; exact (hsol i).2.1)

/-- Lemma 5.2 (`\label{lem20apr}`, second part): if `f = 0` passes through the $Y$-coordinate `Y₀`
of some complex solution `(X₀, Y₀)` of System (*), then `curveGammaDenom f (P i) (k i) ≠ 0` for
all `i : Fin 4`. -/
theorem curveGammaDenom_ne_zero (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)]
    {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} {k : Fin 4 → ℝ}
    (hex : ∃ X₀ Y₀, MvPolynomial.eval Y₀ f = 0 ∧ IsComplexSystemSolution P k X₀ Y₀)
    (i : Fin 4) :
    curveGammaDenom f (P i) (k i) ≠ 0 := by
  obtain ⟨_, Y₀, hfY₀, hsol⟩ := hex
  exact planeCurveEval_ne_zero_of_eval_ne_zero hfY₀
    (by rw [eval_gammaDenomPoly2]; exact hsol.mul_complexDistSq_sub_one_ne_zero i)

/-- Characterization of `curveGamma f T kT = 0` (when `curveGammaDenom f T kT ≠ 0`) as the
vanishing of `(1 - k_T \|T\|^2) \|Y - T\|^2 + \|T\|^2` in `PlaneCurveFunctionField f`. -/
theorem curveGamma_eq_zero_iff (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)]
    {T : EuclideanSpace ℝ (Fin 2)} {kT : ℝ} (hden : curveGammaDenom f T kT ≠ 0) :
    curveGamma f T kT = 0 ↔
      planeCurveEval f ((1 - MvPolynomial.C ((kT * ‖T‖ ^ 2 : ℝ) : ℂ)) * distSqPoly2 T +
        MvPolynomial.C ((‖T‖ ^ 2 : ℝ) : ℂ)) = 0 := by
  rw [curveGamma_eq_div f hden, div_eq_zero_iff, or_iff_left hden]
  have hpoly : gammaNumerPoly2 T kT =
      (1 - MvPolynomial.C ((kT * ‖T‖ ^ 2 : ℝ) : ℂ)) * distSqPoly2 T +
        MvPolynomial.C ((‖T‖ ^ 2 : ℝ) : ℂ) := by
    rw [gammaNumerPoly2_def, gammaDenomPoly2_def]
    simp only [map_mul, Complex.ofReal_mul]
    ring
  rw [hpoly]

/-- Lemma 5.3 (`\label{lemE071224}`, valid case `T = 0`): when `T = 0`,
`curveGammaDenom f 0 kT ≠ 0`, and `¬ f ∣ distSqPoly2 0`, the rational function `curveGamma f 0 kT`
does not vanish on `f = 0`. -/
theorem curveGamma_ne_zero_of_zero (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)]
    {kT : ℝ} (hden : curveGammaDenom f 0 kT ≠ 0) (hndvd : ¬ f ∣ distSqPoly2 0) :
    curveGamma f 0 kT ≠ 0 := by
  intro hzero
  rw [curveGamma_eq_zero_iff f hden] at hzero
  have hpoly : (1 - MvPolynomial.C ((kT * ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 : ℝ) : ℂ)) *
      distSqPoly2 0 + MvPolynomial.C ((‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 : ℝ) : ℂ) =
      distSqPoly2 0 := by
    simp
  rw [hpoly, planeCurveEval_eq_zero_iff_dvd Fact.out] at hzero
  exact hndvd hzero

/-- Explicit complex point `(-1 + √(5/3), -1)` witnessing that `gammaVal` can vanish for
`T = firstExamplePoints 0 = (-1, -1)` and `kT = firstExampleK 0 = 11/10` even when
`complexDistSq Y (embedRealPlane T) ≠ 0` (counterexample to line 313 of `main.tex`). -/
noncomputable def firstExampleCounterY : Fin 2 → ℂ :=
  ![-1 + (Real.sqrt (5 / 3) : ℂ), -1]

theorem firstExampleCounterY_def :
    firstExampleCounterY = ![-1 + (Real.sqrt (5 / 3) : ℂ), -1] :=
  rfl

private lemma complexDistSq_firstExampleCounterY_eq :
    complexDistSq firstExampleCounterY (embedRealPlane (firstExamplePoints 0)) = (5 / 3 : ℂ) := by
  have hsq : (Real.sqrt (5 / 3) : ℂ) ^ 2 = (5 / 3 : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
  rw [complexDistSq_def, firstExampleCounterY_def, embedRealPlane_apply, embedRealPlane_apply]
  simp only [firstExamplePoints_zero, firstExampleA_apply_zero, firstExampleA_apply_one,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast; linear_combination hsq

private lemma normSq_firstExamplePoints_zero : ‖firstExamplePoints 0‖ ^ 2 = 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp; norm_num

/-- At `firstExampleCounterY`, the squared distance to `firstExamplePoints 0 = (-1, -1)` is
`5 / 3 ≠ 0`. -/
theorem complexDistSq_firstExampleCounterY_ne_zero :
    complexDistSq firstExampleCounterY (embedRealPlane (firstExamplePoints 0)) ≠ 0 := by
  rw [complexDistSq_firstExampleCounterY_eq]; norm_num

/-- At `firstExampleCounterY`, `gammaVal (firstExamplePoints 0) (firstExampleK 0)` vanishes despite
`complexDistSq firstExampleCounterY (embedRealPlane (firstExamplePoints 0)) = 5 / 3 ≠ 0`. -/
theorem gammaVal_firstExampleCounterY_eq_zero :
    gammaVal (firstExamplePoints 0) (firstExampleK 0) firstExampleCounterY = 0 := by
  rw [gammaVal_def, complexDistSq_firstExampleCounterY_eq, normSq_firstExamplePoints_zero,
    firstExampleK_apply]
  norm_num

/-- Irreducible circle polynomial `(Y₀ + 1)² + (Y₁ + 1)² - 5/3` along which `curveGamma` vanishes
identically for `firstExamplePoints 0` and `firstExampleK 0` while `curveDistSq ≠ 0`. -/
noncomputable def firstExampleCounterCirclePoly : MvPolynomial (Fin 2) ℂ :=
  distSqPoly2 (firstExamplePoints 0) - MvPolynomial.C (5 / 3 : ℂ)

theorem firstExampleCounterCirclePoly_def :
    firstExampleCounterCirclePoly =
      distSqPoly2 (firstExamplePoints 0) - MvPolynomial.C (5 / 3 : ℂ) :=
  rfl

/-- `firstExampleCounterCirclePoly` is irreducible in `MvPolynomial (Fin 2) ℂ`. -/
theorem irreducible_firstExampleCounterCirclePoly :
    Irreducible firstExampleCounterCirclePoly := by
  let fwd : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.aeval ![MvPolynomial.X 0 - 1, MvPolynomial.X 1 - 1]
  let bwd : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.aeval ![MvPolynomial.X 0 + 1, MvPolynomial.X 1 + 1]
  let σ : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ := AlgEquiv.ofAlgHom fwd bwd
    (MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp [fwd, bwd])
    (MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp [fwd, bwd])
  let p : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - MvPolynomial.C (5 / 3 : ℂ)
  have hmap : σ firstExampleCounterCirclePoly = p := by
    change fwd firstExampleCounterCirclePoly = p
    rw [firstExampleCounterCirclePoly_def, distSqPoly2_def]; simp [fwd, p]
  let e := Polynomial.Bivariate.equivMvPolynomial ℂ
  set Q : Polynomial (Polynomial ℂ) :=
    Polynomial.X ^ 2 + Polynomial.C (Polynomial.X ^ 2 - Polynomial.C (5 / 3 : ℂ))
  have heQ : e Q = p := by
    simp only [Q, p, e, map_add, map_sub, map_pow, Polynomial.Bivariate.equivMvPolynomial_X,
      Polynomial.Bivariate.equivMvPolynomial_C_X, Polynomial.Bivariate.equivMvPolynomial_C_C]
    ring
  have hQ_monic : Q.Monic := Polynomial.monic_X_pow_add_C _ (by decide)
  have hQ_deg : Q.natDegree = 2 := Polynomial.natDegree_X_pow_add_C
  have hirrQ : Irreducible Q := by
    rw [irreducible_iff]
    refine ⟨fun hu ↦ ?_, fun A B hAB ↦ ?_⟩
    · have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
    · have hA0 : A ≠ 0 := fun h0 ↦ hQ_monic.ne_zero (by rw [hAB, h0, zero_mul])
      have hB0 : B ≠ 0 := fun h0 ↦ hQ_monic.ne_zero (by rw [hAB, h0, mul_zero])
      have hsum : A.natDegree + B.natDegree = 2 := by
        rw [← Polynomial.natDegree_mul hA0 hB0, ← hAB, hQ_deg]
      by_cases hAd : A.natDegree = 0
      · rw [Polynomial.eq_C_of_natDegree_eq_zero hAd]
        refine Or.inl (Polynomial.isUnit_C.mpr (IsUnit.of_mul_eq_one B.leadingCoeff ?_))
        have hlc := congr_arg Polynomial.leadingCoeff hAB
        rw [hQ_monic.leadingCoeff, Polynomial.leadingCoeff_mul,
          Polynomial.eq_C_of_natDegree_eq_zero hAd, Polynomial.leadingCoeff_C] at hlc
        exact hlc.symm
      · by_cases hBd : B.natDegree = 0
        · rw [Polynomial.eq_C_of_natDegree_eq_zero hBd]
          refine Or.inr (Polynomial.isUnit_C.mpr (IsUnit.of_mul_eq_one A.leadingCoeff ?_))
          have hlc := congr_arg Polynomial.leadingCoeff hAB
          rw [hQ_monic.leadingCoeff, Polynomial.leadingCoeff_mul,
            Polynomial.eq_C_of_natDegree_eq_zero hBd, Polynomial.leadingCoeff_C] at hlc
          exact mul_comm A.leadingCoeff _ ▸ hlc.symm
        · exfalso
          have hA1 : A = Polynomial.C (A.coeff 1) * Polynomial.X + Polynomial.C (A.coeff 0) :=
            Polynomial.eq_X_add_C_of_natDegree_le_one (by omega)
          have hB1 : B = Polynomial.C (B.coeff 1) * Polynomial.X + Polynomial.C (B.coeff 0) :=
            Polynomial.eq_X_add_C_of_natDegree_le_one (by omega)
          have hmulAB : A * B = Polynomial.C (A.coeff 1 * B.coeff 1) * Polynomial.X ^ 2 +
              Polynomial.C (A.coeff 1 * B.coeff 0 + A.coeff 0 * B.coeff 1) * Polynomial.X +
              Polynomial.C (A.coeff 0 * B.coeff 0) := by
            conv_lhs => rw [hA1, hB1]
            simp only [Polynomial.C_mul, Polynomial.C_add]; ring
          have hc2 : A.coeff 1 * B.coeff 1 = 1 := by
            have := congr_arg (fun f : Polynomial (Polynomial ℂ) ↦ f.coeff 2) hAB
            rw [hmulAB] at this
            simp only [Q, Polynomial.coeff_add, Polynomial.coeff_X_pow,
              Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at this
            norm_num at this; exact this.symm
          have hc1 : A.coeff 1 * B.coeff 0 + A.coeff 0 * B.coeff 1 = 0 := by
            have := congr_arg (fun f : Polynomial (Polynomial ℂ) ↦ f.coeff 1) hAB
            rw [hmulAB] at this
            simp only [Q, Polynomial.coeff_add, Polynomial.coeff_X_pow,
              Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at this
            norm_num at this; exact this.symm
          have hc0 : A.coeff 0 * B.coeff 0 = Polynomial.X ^ 2 - Polynomial.C (5 / 3 : ℂ) := by
            have := congr_arg (fun f : Polynomial (Polynomial ℂ) ↦ f.coeff 0) hAB
            rw [hmulAB] at this
            simp only [Q, Polynomial.coeff_add, Polynomial.coeff_X_pow,
              Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C] at this
            norm_num at this; exact this.symm
          set r : ℂ[X] := A.coeff 1 * B.coeff 0
          have hr_sq : r ^ 2 = Polynomial.C (5 / 3 : ℂ) - Polynomial.X ^ 2 := by
            have hA0_eq : A.coeff 0 = -(A.coeff 1 * r) := by
              linear_combination A.coeff 1 * hc1 - A.coeff 0 * hc2
            calc r ^ 2 = -(A.coeff 0 * B.coeff 0) := by rw [hA0_eq]; dsimp [r]; ring
              _ = Polynomial.C (5 / 3 : ℂ) - Polynomial.X ^ 2 := by rw [hc0]; ring
          have hr_ne : r ≠ 0 := fun hr0 ↦ by
            have := congr_arg (Polynomial.eval 0) hr_sq; rw [hr0] at this
            simp at this; norm_num at this
          have hr_deg : r.natDegree = 1 := by
            have hd2 : (r ^ 2).natDegree = 2 := by
              rw [hr_sq, Polynomial.natDegree_sub_eq_right_of_natDegree_lt (by simp),
                Polynomial.natDegree_X_pow]
            rw [Polynomial.natDegree_pow] at hd2; omega
          have hr1 : r = Polynomial.C (r.coeff 1) * Polynomial.X + Polynomial.C (r.coeff 0) :=
            Polynomial.eq_X_add_C_of_natDegree_le_one hr_deg.le
          have hev : ∀ x : ℂ, (r.coeff 1 * x + r.coeff 0) ^ 2 = 5 / 3 - x ^ 2 := fun x ↦ by
            have := congr_arg (Polynomial.eval x) hr_sq; rw [hr1] at this; simpa using this
          have h0 := hev 0; have h1 := hev 1; have hm1 := hev (-1)
          have hprod0 : r.coeff 1 * r.coeff 0 = 0 := by linear_combination (h1 - hm1) / 4
          rcases mul_eq_zero.mp hprod0 with hr10 | hr00
          · have : (0 : ℂ) = -1 := by
              linear_combination h1 - h0 - (r.coeff 1 + 2 * r.coeff 0) * hr10
            norm_num at this
          · rw [hr00] at h0; norm_num at h0
  have hirrp : Irreducible p := heQ ▸ (MulEquiv.irreducible_iff e.toMulEquiv).mpr hirrQ
  exact (MulEquiv.irreducible_iff σ.toMulEquiv).mp (hmap ▸ hirrp)

theorem fact_irreducible_firstExampleCounterCirclePoly :
    Fact (Irreducible firstExampleCounterCirclePoly) :=
  ⟨irreducible_firstExampleCounterCirclePoly⟩

/-- Along the irreducible circle `firstExampleCounterCirclePoly = 0`, `curveDistSq` equals
`5 / 3 ≠ 0` while `curveGamma` vanishes identically. -/
theorem curveDistSq_and_curveGamma_firstExampleCounterCircle :
    curveDistSq firstExampleCounterCirclePoly (firstExamplePoints 0) ≠ 0 ∧
      @curveGamma firstExampleCounterCirclePoly fact_irreducible_firstExampleCounterCirclePoly
        (firstExamplePoints 0) (firstExampleK 0) = 0 := by
  have : Fact (Irreducible firstExampleCounterCirclePoly) :=
    fact_irreducible_firstExampleCounterCirclePoly
  have hdist : curveDistSq firstExampleCounterCirclePoly (firstExamplePoints 0) =
      algebraMap ℂ _ (5 / 3 : ℂ) := by
    have h0 := planeCurveEval_self firstExampleCounterCirclePoly
    rw [firstExampleCounterCirclePoly_def, map_sub, planeCurveEval_C, ← curveDistSq_def,
      sub_eq_zero] at h0
    exact h0
  have hden : curveGammaDenom firstExampleCounterCirclePoly (firstExamplePoints 0)
      (firstExampleK 0) = algebraMap ℂ _ (5 / 6 : ℂ) := by
    rw [curveGammaDenom_eq, hdist, firstExampleK_apply]
    calc (algebraMap ℂ (PlaneCurveFunctionField firstExampleCounterCirclePoly) (11 / 10 : ℝ)) *
          (algebraMap ℂ _ (5 / 3 : ℂ)) - 1
        = algebraMap ℂ _ ((11 / 10 : ℂ) * (5 / 3) - 1) := by simp
      _ = algebraMap ℂ _ (5 / 6 : ℂ) := by norm_num
  refine ⟨?_, ?_⟩
  · rw [hdist]
    exact (map_ne_zero_iff _ (algebraMap ℂ _).injective).mpr (by norm_num)
  · change curveGamma firstExampleCounterCirclePoly (firstExamplePoints 0) (firstExampleK 0) = 0
    rw [curveGamma_def, hdist, hden, normSq_firstExamplePoints_zero]
    push_cast
    rw [← map_div₀, ← map_sub]
    have : (5 / 3 : ℂ) / (5 / 6 : ℂ) - 2 = 0 := by norm_num
    rw [this, map_zero]

end NonVanishingAndZeroLocus

/-! ### 4. Subsection 5.1, Lemmas 5.4, 5.5, and 5.6: Absence of poles and constancy on branches -/

section ConstancyOnBranches

/-- Quadratic compatibility expression `gammaQuadRel` evaluated on `curveGamma` in
`PlaneCurveFunctionField f`. -/
noncomputable def curveGammaQuadRel (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)]
    (P : Fin 4 → EuclideanSpace ℝ (Fin 2)) (k : Fin 4 → ℝ) (i₀ i₁ i₂ : Fin 4) :
    PlaneCurveFunctionField f :=
  let g₀ := curveGamma f (P i₀) (k i₀); let g₁ := curveGamma f (P i₁) (k i₁)
  let g₂ := curveGamma f (P i₂) (k i₂)
  let A := P i₀; let B := P i₁; let C := P i₂
  let Δ := algebraMap ℂ (PlaneCurveFunctionField f) (planarDet A B C : ℂ)
  let dX0 := (g₁ - g₀) * algebraMap ℂ _ ((A 1 - C 1 : ℝ) : ℂ) -
    algebraMap ℂ _ ((A 1 - B 1 : ℝ) : ℂ) * (g₂ - g₀)
  let dX1 := algebraMap ℂ _ ((A 0 - B 0 : ℝ) : ℂ) * (g₂ - g₀) -
    (g₁ - g₀) * algebraMap ℂ _ ((A 0 - C 0 : ℝ) : ℂ)
  (dX0 - 2 * Δ * algebraMap ℂ _ (A 0 : ℂ)) ^ 2 +
    (dX1 - 2 * Δ * algebraMap ℂ _ (A 1 : ℂ)) ^ 2 -
    4 * Δ ^ 2 * (g₀ + algebraMap ℂ _ ((‖A‖ ^ 2 : ℝ) : ℂ))

theorem curveGammaQuadRel_def (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)]
    (P : Fin 4 → EuclideanSpace ℝ (Fin 2)) (k : Fin 4 → ℝ) (i₀ i₁ i₂ : Fin 4) :
    curveGammaQuadRel f P k i₀ i₁ i₂ =
      let g₀ := curveGamma f (P i₀) (k i₀); let g₁ := curveGamma f (P i₁) (k i₁)
      let g₂ := curveGamma f (P i₂) (k i₂)
      let A := P i₀; let B := P i₁; let C := P i₂
      let Δ := algebraMap ℂ (PlaneCurveFunctionField f) (planarDet A B C : ℂ)
      let dX0 := (g₁ - g₀) * algebraMap ℂ _ ((A 1 - C 1 : ℝ) : ℂ) -
        algebraMap ℂ _ ((A 1 - B 1 : ℝ) : ℂ) * (g₂ - g₀)
      let dX1 := algebraMap ℂ _ ((A 0 - B 0 : ℝ) : ℂ) * (g₂ - g₀) -
        (g₁ - g₀) * algebraMap ℂ _ ((A 0 - C 0 : ℝ) : ℂ)
      (dX0 - 2 * Δ * algebraMap ℂ _ (A 0 : ℂ)) ^ 2 +
        (dX1 - 2 * Δ * algebraMap ℂ _ (A 1 : ℂ)) ^ 2 -
        4 * Δ ^ 2 * (g₀ + algebraMap ℂ _ ((‖A‖ ^ 2 : ℝ) : ℂ)) := rfl

private noncomputable def clearedGammaQuadPoly (P : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (k : Fin 4 → ℝ) (i₀ i₁ i₂ : Fin 4) : MvPolynomial (Fin 2) ℂ :=
  let A := P i₀; let B := P i₁; let C := P i₂
  let n₀ := gammaNumerPoly2 A (k i₀); let d₀ := gammaDenomPoly2 A (k i₀)
  let n₁ := gammaNumerPoly2 B (k i₁); let d₁ := gammaDenomPoly2 B (k i₁)
  let n₂ := gammaNumerPoly2 C (k i₂); let d₂ := gammaDenomPoly2 C (k i₂)
  let Δ := MvPolynomial.C (planarDet A B C : ℂ)
  let numX0 := (n₁ * d₀ - n₀ * d₁) * d₂ * MvPolynomial.C ((A 1 - C 1 : ℝ) : ℂ) -
    MvPolynomial.C ((A 1 - B 1 : ℝ) : ℂ) * (n₂ * d₀ - n₀ * d₂) * d₁
  let numX1 := MvPolynomial.C ((A 0 - B 0 : ℝ) : ℂ) * (n₂ * d₀ - n₀ * d₂) * d₁ -
    (n₁ * d₀ - n₀ * d₁) * d₂ * MvPolynomial.C ((A 0 - C 0 : ℝ) : ℂ)
  (numX0 - 2 * Δ * MvPolynomial.C (A 0 : ℂ) * (d₀ * d₁ * d₂)) ^ 2 +
    (numX1 - 2 * Δ * MvPolynomial.C (A 1 : ℂ) * (d₀ * d₁ * d₂)) ^ 2 -
    4 * Δ ^ 2 * (n₀ * d₁ * d₂ + MvPolynomial.C ((‖A‖ ^ 2 : ℝ) : ℂ) * (d₀ * d₁ * d₂)) *
      (d₀ * d₁ * d₂)

private lemma clearedQuad_ring_id {R : Type*} [CommRing R] (c : ℂ →+* R)
    (P : Fin 4 → EuclideanSpace ℝ (Fin 2)) (i₀ i₁ i₂ : Fin 4)
    (g₀ g₁ g₂ n₀ n₁ n₂ d₀ d₁ d₂ : R)
    (h₀ : g₀ * d₀ = n₀) (h₁ : g₁ * d₁ = n₁) (h₂ : g₂ * d₂ = n₂) :
    let A := P i₀; let B := P i₁; let C := P i₂
    let Δ := c (planarDet A B C : ℂ)
    let dX0 := (g₁ - g₀) * c ((A 1 - C 1 : ℝ) : ℂ) - c ((A 1 - B 1 : ℝ) : ℂ) * (g₂ - g₀)
    let dX1 := c ((A 0 - B 0 : ℝ) : ℂ) * (g₂ - g₀) - (g₁ - g₀) * c ((A 0 - C 0 : ℝ) : ℂ)
    let numX0 := (n₁ * d₀ - n₀ * d₁) * d₂ * c ((A 1 - C 1 : ℝ) : ℂ) -
      c ((A 1 - B 1 : ℝ) : ℂ) * (n₂ * d₀ - n₀ * d₂) * d₁
    let numX1 := c ((A 0 - B 0 : ℝ) : ℂ) * (n₂ * d₀ - n₀ * d₂) * d₁ -
      (n₁ * d₀ - n₀ * d₁) * d₂ * c ((A 0 - C 0 : ℝ) : ℂ)
    ((dX0 - 2 * Δ * c (A 0 : ℂ)) ^ 2 + (dX1 - 2 * Δ * c (A 1 : ℂ)) ^ 2 -
        4 * Δ ^ 2 * (g₀ + c ((‖A‖ ^ 2 : ℝ) : ℂ))) * (d₀ * d₁ * d₂) ^ 2 =
      (numX0 - 2 * Δ * c (A 0 : ℂ) * (d₀ * d₁ * d₂)) ^ 2 +
        (numX1 - 2 * Δ * c (A 1 : ℂ) * (d₀ * d₁ * d₂)) ^ 2 -
        4 * Δ ^ 2 * (n₀ * d₁ * d₂ + c ((‖A‖ ^ 2 : ℝ) : ℂ) * (d₀ * d₁ * d₂)) *
          (d₀ * d₁ * d₂) := by
  dsimp only
  rw [← h₀, ← h₁, ← h₂]
  ring

private lemma curveGammaQuadRel_eq_zero_of_infinite_solutions
    {f : MvPolynomial (Fin 2) ℂ} [Fact (Irreducible f)]
    {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} {k : Fin 4 → ℝ}
    (hinf : {Y : Fin 2 → ℂ |
      MvPolynomial.eval Y f = 0 ∧ ∃ X, IsComplexSystemSolution P k X Y}.Infinite)
    (i₀ i₁ i₂ : Fin 4) :
    curveGammaQuadRel f P k i₀ i₁ i₂ = 0 := by
  obtain ⟨Y₀, hfY₀, X₀, hsol₀⟩ := hinf.nonempty
  have hden : ∀ j : Fin 4, curveGammaDenom f (P j) (k j) ≠ 0 :=
    curveGammaDenom_ne_zero f ⟨X₀, Y₀, hfY₀, hsol₀⟩
  have hpoly_zero : planeCurveEval f (clearedGammaQuadPoly P k i₀ i₁ i₂) = 0 := by
    refine planeCurveEval_eq_zero_of_infinite_zeros f (hinf.mono ?_)
    rintro Y ⟨hfY, X, hsol⟩
    refine ⟨hfY, ?_⟩
    have hd : ∀ j : Fin 4, (k j : ℂ) * complexDistSq Y (embedRealPlane (P j)) - 1 ≠ 0 :=
      hsol.mul_complexDistSq_sub_one_ne_zero
    have hnum : ∀ j : Fin 4,
        gammaVal (P j) (k j) Y * MvPolynomial.eval Y (gammaDenomPoly2 (P j) (k j)) =
          MvPolynomial.eval Y (gammaNumerPoly2 (P j) (k j)) := fun j ↦ by
      rw [eval_gammaDenomPoly2, eval_gammaNumerPoly2, gammaVal_def, sub_mul,
        div_mul_cancel₀ _ (hd j)]
    have hid := clearedQuad_ring_id (RingHom.id ℂ) P i₀ i₁ i₂
      (gammaVal (P i₀) (k i₀) Y) (gammaVal (P i₁) (k i₁) Y) (gammaVal (P i₂) (k i₂) Y)
      (MvPolynomial.eval Y (gammaNumerPoly2 (P i₀) (k i₀)))
      (MvPolynomial.eval Y (gammaNumerPoly2 (P i₁) (k i₁)))
      (MvPolynomial.eval Y (gammaNumerPoly2 (P i₂) (k i₂)))
      (MvPolynomial.eval Y (gammaDenomPoly2 (P i₀) (k i₀)))
      (MvPolynomial.eval Y (gammaDenomPoly2 (P i₁) (k i₁)))
      (MvPolynomial.eval Y (gammaDenomPoly2 (P i₂) (k i₂)))
      (hnum i₀) (hnum i₁) (hnum i₂)
    have hq := hsol.gammaQuadRel_eq_zero i₀ i₁ i₂
    rw [gammaQuadRel_def, cramerDetX0_eq, cramerDetX1_eq] at hq
    dsimp only [RingHom.id_apply] at hid
    simp only [clearedGammaQuadPoly, map_sub, map_add, map_mul, map_pow, map_ofNat,
      MvPolynomial.eval_C]
    rw [← hid, hq, zero_mul]
  have hd₀ := hden i₀; have hd₁ := hden i₁; have hd₂ := hden i₂
  have hmul_num : ∀ j : Fin 4,
      curveGamma f (P j) (k j) * curveGammaDenom f (P j) (k j) =
        planeCurveEval f (gammaNumerPoly2 (P j) (k j)) := fun j ↦ by
    rw [curveGamma_eq_div f (hden j), div_mul_cancel₀ _ (hden j)]
  have hprod_ne : (curveGammaDenom f (P i₀) (k i₀) * curveGammaDenom f (P i₁) (k i₁) *
      curveGammaDenom f (P i₂) (k i₂)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hd₀ hd₁) hd₂)
  apply mul_right_cancel₀ hprod_ne
  rw [zero_mul, ← hpoly_zero]
  have hid := clearedQuad_ring_id (algebraMap ℂ (PlaneCurveFunctionField f)) P i₀ i₁ i₂
    (curveGamma f (P i₀) (k i₀)) (curveGamma f (P i₁) (k i₁)) (curveGamma f (P i₂) (k i₂))
    (planeCurveEval f (gammaNumerPoly2 (P i₀) (k i₀)))
    (planeCurveEval f (gammaNumerPoly2 (P i₁) (k i₁)))
    (planeCurveEval f (gammaNumerPoly2 (P i₂) (k i₂)))
    (curveGammaDenom f (P i₀) (k i₀))
    (curveGammaDenom f (P i₁) (k i₁))
    (curveGammaDenom f (P i₂) (k i₂))
    (hmul_num i₀) (hmul_num i₁) (hmul_num i₂)
  rw [curveGammaQuadRel_def, hid]
  simp only [clearedGammaQuadPoly, map_sub, map_add, map_mul, map_pow, map_ofNat,
    planeCurveEval_C, ← curveGammaDenom_def]

private lemma linear_syzygy_curveGamma
    {f : MvPolynomial (Fin 2) ℂ} [Fact (Irreducible f)]
    {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} {k : Fin 4 → ℝ}
    (hf_det : planeCurveEval f (clearedGammaDetPoly P k) = 0)
    (hf_den : ∀ j : Fin 4, curveGammaDenom f (P j) (k j) ≠ 0) :
    algebraMap ℂ (PlaneCurveFunctionField f) (planarDet (P 1) (P 2) (P 3) : ℂ) *
        curveGamma f (P 0) (k 0) -
      algebraMap ℂ (PlaneCurveFunctionField f) (planarDet (P 0) (P 2) (P 3) : ℂ) *
        curveGamma f (P 1) (k 1) +
      algebraMap ℂ (PlaneCurveFunctionField f) (planarDet (P 0) (P 1) (P 3) : ℂ) *
        curveGamma f (P 2) (k 2) -
      algebraMap ℂ (PlaneCurveFunctionField f) (planarDet (P 0) (P 1) (P 2) : ℂ) *
        curveGamma f (P 3) (k 3) = 0 := by
  have hd0 := hf_den 0; have hd1 := hf_den 1; have hd2 := hf_den 2; have hd3 := hf_den 3
  have hmul_num : ∀ j : Fin 4,
      curveGamma f (P j) (k j) * curveGammaDenom f (P j) (k j) =
        planeCurveEval f (gammaNumerPoly2 (P j) (k j)) := fun j ↦ by
    rw [curveGamma_eq_div f (hf_den j), div_mul_cancel₀ _ (hf_den j)]
  apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero hd0 hd1) hd2) hd3)
  rw [zero_mul, ← hf_det]
  simp only [clearedGammaDetPoly_def, map_sub, map_add, map_mul, planeCurveEval_C,
    ← curveGammaDenom_def, ← hmul_num]
  ring

private lemma val_const_le_one {f : MvPolynomial (Fin 2) ℂ} [Fact (Irreducible f)]
    (γ : TauCeti.Place ℂ (PlaneCurveFunctionField f)) (z : ℂ) :
    γ.valuation (algebraMap ℂ (PlaneCurveFunctionField f) z) ≤ 1 :=
  Valuation.IsTrivialOn.valuation_algebraMap_le_one γ.valuation z

private lemma val_const_eq_one {f : MvPolynomial (Fin 2) ℂ} [Fact (Irreducible f)]
    (γ : TauCeti.Place ℂ (PlaneCurveFunctionField f)) {z : ℂ} (hz : z ≠ 0) :
    γ.valuation (algebraMap ℂ (PlaneCurveFunctionField f) z) = 1 := by
  refine le_antisymm (val_const_le_one γ z) ?_
  have hmul1 : γ.valuation (algebraMap ℂ (PlaneCurveFunctionField f) z) *
      γ.valuation (algebraMap ℂ (PlaneCurveFunctionField f) z⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hz, map_one, map_one]
  calc (1 : WithZero (Multiplicative ℤ))
      = γ.valuation (algebraMap ℂ (PlaneCurveFunctionField f) z) *
          γ.valuation (algebraMap ℂ (PlaneCurveFunctionField f) z⁻¹) := hmul1.symm
    _ ≤ γ.valuation (algebraMap ℂ (PlaneCurveFunctionField f) z) * 1 :=
        mul_le_mul_right (val_const_le_one γ z⁻¹) _
    _ = γ.valuation (algebraMap ℂ (PlaneCurveFunctionField f) z) := mul_one _

private lemma val_mul_lt_one_of_le_of_lt {f : MvPolynomial (Fin 2) ℂ} [Fact (Irreducible f)]
    (γ : TauCeti.Place ℂ (PlaneCurveFunctionField f)) {x y : PlaneCurveFunctionField f}
    (hx : γ.valuation x ≤ 1) (hy : γ.valuation y < 1) :
    γ.valuation (x * y) < 1 := by
  rw [map_mul]
  exact (mul_le_mul_left hx _).trans_lt (by simpa using hy)

private lemma aeval_mvPoly_mem_integers
    {f : MvPolynomial (Fin 2) ℂ} [Fact (Irreducible f)]
    (γ : TauCeti.Place ℂ (PlaneCurveFunctionField f)) (p : MvPolynomial (Fin 2) ℂ)
    {x y : PlaneCurveFunctionField f} (hx : x ∈ γ.integers) (hy : y ∈ γ.integers) :
    MvPolynomial.aeval ![x, y] p ∈ γ.integers := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C]
    exact γ.mem_integers_iff.mpr (val_const_le_one γ c)
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.aeval_X]
    refine mul_mem hp ?_
    fin_cases i
    · exact hx
    · exact hy

private lemma exists_ne_ord_neg_of_syzygy
    {f : MvPolynomial (Fin 2) ℂ} [Fact (Irreducible f)]
    {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} {k : Fin 4 → ℝ}
    (hP : NoThreeCollinear P)
    (hf_det : planeCurveEval f (clearedGammaDetPoly P k) = 0)
    (hf_den : ∀ j : Fin 4, curveGammaDenom f (P j) (k j) ≠ 0)
    (γ : TauCeti.Place ℂ (PlaneCurveFunctionField f))
    {i : Fin 4} (hi : γ.ord (curveGamma f (P i) (k i)) < 0) :
    ∃ j : Fin 4, j ≠ i ∧ γ.ord (curveGamma f (P j) (k j)) < 0 := by
  by_contra! hall
  let g : Fin 4 → PlaneCurveFunctionField f := fun j ↦ curveGamma f (P j) (k j)
  let c : Fin 4 → PlaneCurveFunctionField f :=
    ![algebraMap ℂ _ (planarDet (P 1) (P 2) (P 3) : ℂ),
      -algebraMap ℂ _ (planarDet (P 0) (P 2) (P 3) : ℂ),
      algebraMap ℂ _ (planarDet (P 0) (P 1) (P 3) : ℂ),
      -algebraMap ℂ _ (planarDet (P 0) (P 1) (P 2) : ℂ)]
  have hc_val : ∀ j : Fin 4, γ.valuation (c j) = 1 := by
    intro j
    have hdet : ∀ a b d : Fin 4, a ≠ b → a ≠ d → b ≠ d →
        γ.valuation (algebraMap ℂ (PlaneCurveFunctionField f)
          (planarDet (P a) (P b) (P d) : ℂ)) = 1 :=
      fun _ _ _ hab had hbd ↦
        val_const_eq_one γ (Complex.ofReal_ne_zero.mpr (hP.planarDet_ne_zero hab had hbd))
    fin_cases j
    · exact hdet 1 2 3 (by decide) (by decide) (by decide)
    · dsimp [c]; rw [Valuation.map_neg]; exact hdet 0 2 3 (by decide) (by decide) (by decide)
    · exact hdet 0 1 3 (by decide) (by decide) (by decide)
    · dsimp [c]; rw [Valuation.map_neg]; exact hdet 0 1 2 (by decide) (by decide) (by decide)
  have hsum_zero : ∑ j : Fin 4, c j * g j = 0 := by
    rw [Fin.sum_univ_four]
    have hsyz := linear_syzygy_curveGamma hf_det hf_den
    dsimp [c, g]
    linear_combination hsyz
  have hgi_ne : g i ≠ 0 := by
    intro h0
    have h0' : curveGamma f (P i) (k i) = 0 := h0
    rw [h0', γ.ord_zero] at hi
    exact lt_irrefl 0 hi
  have hgi_gt : 1 < γ.valuation (g i) := by
    rw [γ.valuation_eq_exp_neg_ord hgi_ne]
    have hi' : γ.ord (g i) < 0 := hi
    exact WithZero.one_lt_exp_iff.mpr (by omega)
  have hci_gt : 1 < γ.valuation (c i * g i) := by
    rw [map_mul, hc_val i, one_mul]
    exact hgi_gt
  have hrest_le : γ.valuation (∑ j ∈ Finset.univ.erase i, c j * g j) ≤ 1 := by
    refine Valuation.map_sum_le γ.valuation fun j hj ↦ ?_
    have hgj_le : γ.valuation (g j) ≤ 1 :=
      γ.mem_integers_iff.mp (γ.mem_integers_iff_ord_nonneg.mpr (hall j (Finset.ne_of_mem_erase hj)))
    rw [map_mul, hc_val j, one_mul]
    exact hgj_le
  have htotal : ∑ j : Fin 4, c j * g j =
      c i * g i + ∑ j ∈ Finset.univ.erase i, c j * g j :=
    (Finset.add_sum_erase Finset.univ (fun j ↦ c j * g j) (Finset.mem_univ i)).symm
  have hval_eq : γ.valuation (∑ j : Fin 4, c j * g j) = γ.valuation (c i * g i) := by
    rw [htotal]
    exact Valuation.map_add_eq_of_lt_left γ.valuation (hrest_le.trans_lt hci_gt)
  rw [hsum_zero, map_zero] at hval_eq
  exact (zero_lt_one.trans hci_gt).ne hval_eq

/-- Lemma 5.4 (`\label{lem17apr}`): at any affine place `γ` of `f = 0`, `curveGamma f (P i) (k i)`
has non-negative order (`0 ≤ γ.ord (curveGamma f (P i) (k i))`) for every `i : Fin 4`. -/
theorem ord_curveGamma_nonneg_of_isAffinePlace
    (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)]
    {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} {k : Fin 4 → ℝ}
    (hP : NoThreeCollinear P) (hC : NoThreeCirclesCommonPoint P k)
    (hk : ∀ i : Fin 4, k i ≠ 0)
    (hf_det : planeCurveEval f (clearedGammaDetPoly P k) = 0)
    (hf_quad : ∀ i₀ i₁ i₂ : Fin 4, curveGammaQuadRel f P k i₀ i₁ i₂ = 0)
    (hf_den : ∀ i : Fin 4, curveGammaDenom f (P i) (k i) ≠ 0)
    {γ : TauCeti.Place ℂ (PlaneCurveFunctionField f)} (hγ : IsAffinePlace f γ)
    (i : Fin 4) :
    0 ≤ γ.ord (curveGamma f (P i) (k i)) := by
  by_contra! hi
  obtain ⟨η, hγη⟩ := hγ
  let g : Fin 4 → PlaneCurveFunctionField f := fun m ↦ curveGamma f (P m) (k m)
  have hpole_eval : ∀ m : Fin 4, γ.ord (g m) < 0 →
      complexDistSq η (embedRealPlane (P m)) = 1 / (k m : ℂ) := by
    intro m hm
    have hgm_ne : g m ≠ 0 := by rintro h0; rw [h0, γ.ord_zero] at hm; exact lt_irrefl 0 hm
    have hgm_gt : 1 < γ.valuation (g m) := by
      rw [γ.valuation_eq_exp_neg_ord hgm_ne]
      exact WithZero.one_lt_exp_iff.mpr (by omega)
    have hnum_le : γ.valuation (curveDistSq f (P m)) ≤ 1 :=
      hγη.valuation_planeCurveEval_le_one f (distSqPoly2 (P m))
    have hdiv_gt : 1 < γ.valuation (curveDistSq f (P m) / curveGammaDenom f (P m) (k m)) := by
      by_contra! hle
      exact not_lt_of_ge ((Valuation.map_sub _ _ _).trans (max_le hle (val_const_le_one γ _)))
        hgm_gt
    rw [map_div₀] at hdiv_gt
    have hden_ne_val : γ.valuation (curveGammaDenom f (P m) (k m)) ≠ 0 :=
      (Valuation.ne_zero_iff γ.valuation).mpr (hf_den m)
    have hden_lt : γ.valuation (curveGammaDenom f (P m) (k m)) < 1 := by
      rw [div_eq_mul_inv, lt_mul_inv_iff₀ (zero_lt_iff.mpr hden_ne_val), one_mul] at hdiv_gt
      exact hdiv_gt.trans_le hnum_le
    have hev0 : MvPolynomial.eval η (gammaDenomPoly2 (P m) (k m)) = 0 :=
      (hγη.valuation_planeCurveEval_lt_one_iff f (gammaDenomPoly2 (P m) (k m))).mp hden_lt
    rw [eval_gammaDenomPoly2, sub_eq_zero] at hev0
    exact eq_one_div_of_mul_eq_one_right hev0
  have hno_three_poles : ∀ m₁ m₂ m₃ : Fin 4, m₁ ≠ m₂ → m₁ ≠ m₃ → m₂ ≠ m₃ →
      γ.ord (g m₁) < 0 → γ.ord (g m₂) < 0 → γ.ord (g m₃) < 0 → False := by
    intro m₁ m₂ m₃ h12 h13 h23 hm1 hm2 hm3
    have he1 := hpole_eval m₁ hm1
    have he2 := hpole_eval m₂ hm2
    have he3 := hpole_eval m₃ hm3
    by_cases hreal : η ∈ Set.range embedRealPlane
    · obtain ⟨Q, rfl⟩ := hreal
      have hcirc : ∀ m : Fin 4, complexDistSq (embedRealPlane Q) (embedRealPlane (P m)) =
          1 / (k m : ℂ) → Q ∈ configCircle (P m) (k m) := by
        intro m hdm
        rw [complexDistSq_embedRealPlane] at hdm
        have hdmR : ‖Q - P m‖ ^ 2 = 1 / k m := Complex.ofReal_injective (by simpa using hdm)
        rw [mem_configCircle_iff, hdmR, mul_one_div_cancel (hk m)]
      exact hC.not_mem_three h12 h13 h23 (hcirc m₁ he1) (hcirc m₂ he2) (hcirc m₃ he3)
    · have him_eq : ∀ m : Fin 4, complexDistSq η (embedRealPlane (P m)) = 1 / (k m : ℂ) →
          (complexDistSq η (embedRealPlane (P m))).im = 0 := fun m hdm ↦ by
        rw [hdm]
        have : (1 / (k m : ℂ)) = (((1 / k m : ℝ)) : ℂ) := by push_cast; rfl
        rw [this, Complex.ofReal_im]
      exact hP h12 h13 h23
        (collinear_of_notMem_range_embedRealPlane_of_im_complexDistSq_eq_zero hreal
          (him_eq m₁ he1) (him_eq m₂ he2) (him_eq m₃ he3))
  obtain ⟨j, hji, hj⟩ := exists_ne_ord_neg_of_syzygy hP hf_det hf_den γ hi
  have hex_other : ∀ i j : Fin 4, j ≠ i →
      ∃ a b : Fin 4, a ≠ b ∧ a ≠ i ∧ a ≠ j ∧ b ≠ i ∧ b ≠ j := by
    decide
  obtain ⟨a, b, hab, hai, haj, hbi, hbj⟩ := hex_other i j hji
  have ha_nonneg : 0 ≤ γ.ord (g a) := by
    by_contra! ha
    exact hno_three_poles a i j hai haj hji.symm ha hi hj
  have hb_nonneg : 0 ≤ γ.ord (g b) := by
    by_contra! hb
    exact hno_three_poles b i j hbi hbj hji.symm hb hi hj
  have hmem_ga : g a ∈ γ.integers := γ.mem_integers_iff_ord_nonneg.mpr ha_nonneg
  have hmem_gb : g b ∈ γ.integers := γ.mem_integers_iff_ord_nonneg.mpr hb_nonneg
  have hgj_ne : g j ≠ 0 := by
    intro h0
    have h0' : curveGamma f (P j) (k j) = 0 := h0
    rw [h0', γ.ord_zero] at hj
    exact lt_irrefl 0 hj
  have hgj_gt : 1 < γ.valuation (g j) := by
    rw [γ.valuation_eq_exp_neg_ord hgj_ne]
    have hj' : γ.ord (g j) < 0 := hj
    exact WithZero.one_lt_exp_iff.mpr (by omega)
  let A := P a; let B := P b; let C := P j
  let Δ := algebraMap ℂ (PlaneCurveFunctionField f) (planarDet A B C : ℂ)
  let cLead := algebraMap ℂ (PlaneCurveFunctionField f)
    (((A 0 - B 0 : ℝ) : ℂ) ^ 2 + ((A 1 - B 1 : ℝ) : ℂ) ^ 2)
  let cLin := 2 * (-algebraMap ℂ (PlaneCurveFunctionField f) ((A 1 - B 1 : ℝ) : ℂ) *
      ((g b - g a) * algebraMap ℂ _ ((A 1 - C 1 : ℝ) : ℂ) +
        algebraMap ℂ _ ((A 1 - B 1 : ℝ) : ℂ) * g a -
        2 * Δ * algebraMap ℂ _ (A 0 : ℂ)) +
    algebraMap ℂ (PlaneCurveFunctionField f) ((A 0 - B 0 : ℝ) : ℂ) *
      (-algebraMap ℂ _ ((A 0 - B 0 : ℝ) : ℂ) * g a -
        (g b - g a) * algebraMap ℂ _ ((A 0 - C 0 : ℝ) : ℂ) -
        2 * Δ * algebraMap ℂ _ (A 1 : ℂ)))
  let cConst := ((g b - g a) * algebraMap ℂ (PlaneCurveFunctionField f) ((A 1 - C 1 : ℝ) : ℂ) +
      algebraMap ℂ _ ((A 1 - B 1 : ℝ) : ℂ) * g a -
      2 * Δ * algebraMap ℂ _ (A 0 : ℂ)) ^ 2 +
    (-algebraMap ℂ _ ((A 0 - B 0 : ℝ) : ℂ) * g a -
      (g b - g a) * algebraMap ℂ _ ((A 0 - C 0 : ℝ) : ℂ) -
      2 * Δ * algebraMap ℂ _ (A 1 : ℂ)) ^ 2 -
    4 * Δ ^ 2 * (g a + algebraMap ℂ _ ((‖A‖ ^ 2 : ℝ) : ℂ))
  have hquad_expand : cLead * (g j) ^ 2 + cLin * (g j) + cConst = 0 := by
    rw [← hf_quad a b j, curveGammaQuadRel_def]
    dsimp only [cLead, cLin, cConst, Δ, A, B, C, g]
    simp only [map_add, map_pow]
    ring
  have hcLead_val : γ.valuation cLead = 1 :=
    val_const_eq_one γ (mt gammaQuadLeadCoeff_eq_zero_iff.mp fun heq ↦ hab (hP.injective heq))
  have hcLin_le : γ.valuation cLin ≤ 1 := by
    let pLin : MvPolynomial (Fin 2) ℂ :=
      2 * (-MvPolynomial.C ((A 1 - B 1 : ℝ) : ℂ) *
          ((MvPolynomial.X 1 - MvPolynomial.X 0) * MvPolynomial.C ((A 1 - C 1 : ℝ) : ℂ) +
            MvPolynomial.C ((A 1 - B 1 : ℝ) : ℂ) * MvPolynomial.X 0 -
            2 * MvPolynomial.C (planarDet A B C : ℂ) * MvPolynomial.C (A 0 : ℂ)) +
        MvPolynomial.C ((A 0 - B 0 : ℝ) : ℂ) *
          (-MvPolynomial.C ((A 0 - B 0 : ℝ) : ℂ) * MvPolynomial.X 0 -
            (MvPolynomial.X 1 - MvPolynomial.X 0) * MvPolynomial.C ((A 0 - C 0 : ℝ) : ℂ) -
            2 * MvPolynomial.C (planarDet A B C : ℂ) * MvPolynomial.C (A 1 : ℂ)))
    have hp : cLin = MvPolynomial.aeval ![g a, g b] pLin := by simp [pLin, cLin, Δ]
    rw [hp, ← γ.mem_integers_iff]
    exact aeval_mvPoly_mem_integers γ pLin hmem_ga hmem_gb
  have hcConst_le : γ.valuation cConst ≤ 1 := by
    let pConst : MvPolynomial (Fin 2) ℂ :=
      ((MvPolynomial.X 1 - MvPolynomial.X 0) * MvPolynomial.C ((A 1 - C 1 : ℝ) : ℂ) +
          MvPolynomial.C ((A 1 - B 1 : ℝ) : ℂ) * MvPolynomial.X 0 -
          2 * MvPolynomial.C (planarDet A B C : ℂ) * MvPolynomial.C (A 0 : ℂ)) ^ 2 +
        (-MvPolynomial.C ((A 0 - B 0 : ℝ) : ℂ) * MvPolynomial.X 0 -
          (MvPolynomial.X 1 - MvPolynomial.X 0) * MvPolynomial.C ((A 0 - C 0 : ℝ) : ℂ) -
          2 * MvPolynomial.C (planarDet A B C : ℂ) * MvPolynomial.C (A 1 : ℂ)) ^ 2 -
        4 * MvPolynomial.C (planarDet A B C : ℂ) ^ 2 *
          (MvPolynomial.X 0 + MvPolynomial.C ((‖A‖ ^ 2 : ℝ) : ℂ))
    have hp : cConst = MvPolynomial.aeval ![g a, g b] pConst := by simp [pConst, cConst, Δ]
    rw [hp, ← γ.mem_integers_iff]
    exact aeval_mvPoly_mem_integers γ pConst hmem_ga hmem_gb
  have hlead_val : γ.valuation (cLead * (g j) ^ 2) = γ.valuation (g j) ^ 2 := by
    rw [map_mul, map_pow, hcLead_val, one_mul]
  have htail_lt : γ.valuation (cLin * (g j) + cConst) < γ.valuation (cLead * (g j) ^ 2) := by
    rw [hlead_val, sq]
    have hgj_pos : 0 < γ.valuation (g j) := zero_lt_one.trans hgj_gt
    have hlin_lt : γ.valuation (cLin * (g j)) < γ.valuation (g j) * γ.valuation (g j) := by
      rw [map_mul]
      calc γ.valuation cLin * γ.valuation (g j) ≤ 1 * γ.valuation (g j) :=
            mul_le_mul_left hcLin_le _
        _ < γ.valuation (g j) * γ.valuation (g j) := mul_lt_mul_of_pos_right hgj_gt hgj_pos
    have hconst_lt : γ.valuation cConst < γ.valuation (g j) * γ.valuation (g j) := by
      calc γ.valuation cConst ≤ 1 := hcConst_le
        _ < γ.valuation (g j) := hgj_gt
        _ = 1 * γ.valuation (g j) := (one_mul _).symm
        _ < γ.valuation (g j) * γ.valuation (g j) := mul_lt_mul_of_pos_right hgj_gt hgj_pos
    exact (Valuation.map_add _ _ _).trans_lt (max_lt hlin_lt hconst_lt)
  have hsum_val : γ.valuation (cLead * (g j) ^ 2 + cLin * (g j) + cConst) =
      γ.valuation (cLead * (g j) ^ 2) := by
    rw [add_assoc]
    exact Valuation.map_add_eq_of_lt_left γ.valuation htail_lt
  rw [hquad_expand, map_zero, hlead_val] at hsum_val
  exact (sq_pos_of_pos (zero_lt_one.trans hgj_gt)).ne hsum_val

/-- Lemma 5.5 (`\label{lemH071224}`): at any place `γ` at infinity of `f = 0`,
`curveGamma f (P i) (k i)` has non-negative order (`0 ≤ γ.ord (curveGamma f (P i) (k i))`) for
every `i : Fin 4`. -/
theorem ord_curveGamma_nonneg_of_isPlaceAtInfinity
    (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)]
    {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} {k : Fin 4 → ℝ}
    (hP : NoThreeCollinear P) (hk : ∀ i : Fin 4, k i ≠ 0)
    (hf_det : planeCurveEval f (clearedGammaDetPoly P k) = 0)
    (hf_den : ∀ i : Fin 4, curveGammaDenom f (P i) (k i) ≠ 0)
    {γ : TauCeti.Place ℂ (PlaneCurveFunctionField f)} (hγ : IsPlaceAtInfinity f γ)
    (i : Fin 4) :
    0 ≤ γ.ord (curveGamma f (P i) (k i)) := by
  by_contra! hi
  obtain ⟨u, η, hu_ne, hu_gt, hη_ne, h0, h1⟩ := hγ.exists_homogeneous_dir f
  let g : Fin 4 → PlaneCurveFunctionField f := fun m ↦ curveGamma f (P m) (k m)
  let w₀ : PlaneCurveFunctionField f := curveCoordY0 f / u
  let w₁ : PlaneCurveFunctionField f := curveCoordY1 f / u
  have hu_inv_lt : γ.valuation u⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hu_gt
  have hw₀_le : γ.valuation w₀ ≤ 1 := by
    rw [show w₀ = (w₀ - algebraMap ℂ _ (η 0)) + algebraMap ℂ _ (η 0) from (sub_add_cancel _ _).symm]
    exact (Valuation.map_add _ _ _).trans (max_le h0.le (val_const_le_one γ _))
  have hw₁_le : γ.valuation w₁ ≤ 1 := by
    rw [show w₁ = (w₁ - algebraMap ℂ _ (η 1)) + algebraMap ℂ _ (η 1) from (sub_add_cancel _ _).symm]
    exact (Valuation.map_add _ _ _).trans (max_le h1.le (val_const_le_one γ _))
  have h2_le : γ.valuation (2 : PlaneCurveFunctionField f) ≤ 1 := by
    rw [← map_ofNat (algebraMap ℂ (PlaneCurveFunctionField f)) 2]
    exact val_const_le_one γ 2
  have hpole_dist_val : ∀ m : Fin 4, γ.ord (g m) < 0 →
      γ.valuation (curveDistSq f (P m)) = 1 := by
    intro m hm
    have hgm_ne : g m ≠ 0 := by rintro h0'; rw [h0', γ.ord_zero] at hm; exact lt_irrefl 0 hm
    have hgm_gt : 1 < γ.valuation (g m) := by
      rw [γ.valuation_eq_exp_neg_ord hgm_ne]
      exact WithZero.one_lt_exp_iff.mpr (by omega)
    have hbar_gt : 1 < γ.valuation (curveGammaBar f (P m) (k m)) := by
      by_contra! hle
      have heq : g m = curveGammaBar f (P m) (k m) - algebraMap ℂ _ ((‖P m‖ ^ 2 : ℝ) : ℂ) := by
        rw [curveGammaBar_def, add_sub_cancel_right]
      have hgm_le : γ.valuation (g m) ≤ 1 := by
        rw [heq]
        exact (Valuation.map_sub _ _ _).trans (max_le hle (val_const_le_one γ _))
      exact not_lt_of_ge hgm_le hgm_gt
    have hdist_ne : curveDistSq f (P m) ≠ 0 := by
      intro hd0
      rw [curveGammaBar_eq, hd0, zero_div, map_zero] at hbar_gt
      exact not_lt_of_ge zero_le hbar_gt
    have hinv_lt : γ.valuation (curveGammaBar f (P m) (k m))⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ hbar_gt
    have hinv_eq : (curveGammaBar f (P m) (k m))⁻¹ =
        algebraMap ℂ _ (k m : ℂ) - (curveDistSq f (P m))⁻¹ := by
      rw [curveGammaBar_eq, inv_div, curveGammaDenom_eq, sub_div,
        mul_div_cancel_right₀ _ hdist_ne, one_div]
    have hkm_val : γ.valuation (algebraMap ℂ (PlaneCurveFunctionField f) (k m : ℂ)) = 1 :=
      val_const_eq_one γ (Complex.ofReal_ne_zero.mpr (hk m))
    have hinv_dist_val : γ.valuation (curveDistSq f (P m))⁻¹ = 1 := by
      have hdiff : (curveDistSq f (P m))⁻¹ =
          algebraMap ℂ _ (k m : ℂ) - (curveGammaBar f (P m) (k m))⁻¹ := by
        linear_combination hinv_eq
      rw [hdiff, Valuation.map_sub_eq_of_lt_left γ.valuation (hinv_lt.trans_eq hkm_val.symm),
        hkm_val]
    rw [map_inv₀] at hinv_dist_val
    exact inv_eq_one.mp hinv_dist_val
  have hnorm_sq : ∀ m : Fin 4, algebraMap ℂ (PlaneCurveFunctionField f)
      ((‖P m‖ ^ 2 : ℝ) : ℂ) =
      algebraMap ℂ _ ((P m 0 : ℝ) : ℂ) ^ 2 + algebraMap ℂ _ ((P m 1 : ℝ) : ℂ) ^ 2 := fun m ↦ by
    have hn : ‖P m‖ ^ 2 = P m 0 ^ 2 + P m 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rw [hn]
    simp only [Complex.ofReal_add, Complex.ofReal_pow, map_add, map_pow]
  have hy0 : curveCoordY0 f = u * w₀ := (mul_div_cancel₀ _ hu_ne).symm
  have hy1 : curveCoordY1 f = u * w₁ := (mul_div_cancel₀ _ hu_ne).symm
  have hdir_sq : η 0 ^ 2 + η 1 ^ 2 = 0 := by
    have hdiv_u2_lt : γ.valuation (curveDistSq f (P i) / u ^ 2) < 1 := by
      rw [map_div₀, map_pow, hpole_dist_val i hi, one_div, inv_lt_one_iff₀]
      exact Or.inr (one_lt_pow₀ hu_gt (by decide))
    have hdiff_lt : γ.valuation ((w₀ ^ 2 + w₁ ^ 2) -
        algebraMap ℂ _ (η 0 ^ 2 + η 1 ^ 2)) < 1 := by
      have halg : (w₀ ^ 2 + w₁ ^ 2) - algebraMap ℂ _ (η 0 ^ 2 + η 1 ^ 2) =
          (w₀ - algebraMap ℂ _ (η 0)) * (w₀ + algebraMap ℂ _ (η 0)) +
            (w₁ - algebraMap ℂ _ (η 1)) * (w₁ + algebraMap ℂ _ (η 1)) := by
        simp only [map_add, map_pow]
        ring
      rw [halg]
      have hsum0 : γ.valuation (w₀ + algebraMap ℂ _ (η 0)) ≤ 1 :=
        (Valuation.map_add _ _ _).trans (max_le hw₀_le (val_const_le_one γ _))
      have hsum1 : γ.valuation (w₁ + algebraMap ℂ _ (η 1)) ≤ 1 :=
        (Valuation.map_add _ _ _).trans (max_le hw₁_le (val_const_le_one γ _))
      refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
      · rw [mul_comm]
        exact val_mul_lt_one_of_le_of_lt γ hsum0 h0
      · rw [mul_comm]
        exact val_mul_lt_one_of_le_of_lt γ hsum1 h1
    have hdecomp : algebraMap ℂ (PlaneCurveFunctionField f) (η 0 ^ 2 + η 1 ^ 2) - 0 =
        (algebraMap ℂ _ (η 0 ^ 2 + η 1 ^ 2) - (w₀ ^ 2 + w₁ ^ 2)) +
          curveDistSq f (P i) / u ^ 2 +
          (2 * (algebraMap ℂ _ (P i 0 : ℂ) * w₀ +
            algebraMap ℂ _ (P i 1 : ℂ) * w₁)) * u⁻¹ -
          algebraMap ℂ _ ((‖P i‖ ^ 2 : ℝ) : ℂ) * (u⁻¹) ^ 2 := by
      rw [curveDistSq_eq_expand, hnorm_sq i, hy0, hy1]
      field_simp [hu_ne]
      ring
    have hlt_total : γ.valuation (0 - algebraMap ℂ (PlaneCurveFunctionField f)
        (η 0 ^ 2 + η 1 ^ 2)) < 1 := by
      rw [Valuation.map_sub_swap, hdecomp]
      have hlin_le : γ.valuation (2 * (algebraMap ℂ (PlaneCurveFunctionField f) (P i 0 : ℂ) * w₀ +
          algebraMap ℂ _ (P i 1 : ℂ) * w₁)) ≤ 1 := by
        rw [map_mul]
        refine mul_le_one' h2_le ((Valuation.map_add _ _ _).trans (max_le ?_ ?_))
        · rw [map_mul]; exact mul_le_one' (val_const_le_one γ _) hw₀_le
        · rw [map_mul]; exact mul_le_one' (val_const_le_one γ _) hw₁_le
      refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ ?_)
      · refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
        · refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ hdiv_u2_lt)
          rwa [Valuation.map_sub_swap]
        · exact val_mul_lt_one_of_le_of_lt γ hlin_le hu_inv_lt
      · exact val_mul_lt_one_of_le_of_lt γ (val_const_le_one γ _)
          (by rw [map_pow]; exact pow_lt_one₀ zero_le hu_inv_lt (by decide))
    have h0_lt : γ.valuation ((0 : PlaneCurveFunctionField f) - algebraMap ℂ _ 0) < 1 := by simp
    exact γ.eq_of_valuation_sub_lt_one hlt_total h0_lt
  let Z : PlaneCurveFunctionField f := u * (w₀ ^ 2 + w₁ ^ 2)
  have hpole_dot : ∀ m : Fin 4, γ.ord (g m) < 0 →
      γ.valuation (Z - algebraMap ℂ _
        (2 * ((P m 0 : ℂ) * η 0 + (P m 1 : ℂ) * η 1))) < 1 := by
    intro m hm
    have hdiv_u_lt : γ.valuation (curveDistSq f (P m) / u) < 1 := by
      rw [map_div₀, hpole_dist_val m hm, one_div]
      exact inv_lt_one_of_one_lt₀ hu_gt
    have hdecomp : Z - algebraMap ℂ (PlaneCurveFunctionField f)
        (2 * ((P m 0 : ℂ) * η 0 + (P m 1 : ℂ) * η 1)) =
        curveDistSq f (P m) / u +
          2 * (algebraMap ℂ _ (P m 0 : ℂ) * (w₀ - algebraMap ℂ _ (η 0)) +
            algebraMap ℂ _ (P m 1 : ℂ) * (w₁ - algebraMap ℂ _ (η 1))) -
          algebraMap ℂ _ ((‖P m‖ ^ 2 : ℝ) : ℂ) * u⁻¹ := by
      dsimp only [Z]
      rw [curveDistSq_eq_expand, hnorm_sq m, hy0, hy1]
      simp only [map_mul, map_add, map_ofNat]
      field_simp [hu_ne]
      ring
    rw [hdecomp]
    refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ ?_)
    · refine (Valuation.map_add _ _ _).trans_lt (max_lt hdiv_u_lt ?_)
      exact val_mul_lt_one_of_le_of_lt γ h2_le
        ((Valuation.map_add _ _ _).trans_lt (max_lt
          (val_mul_lt_one_of_le_of_lt γ (val_const_le_one γ _) h0)
          (val_mul_lt_one_of_le_of_lt γ (val_const_le_one γ _) h1)))
    · exact val_mul_lt_one_of_le_of_lt γ (val_const_le_one γ _) hu_inv_lt
  obtain ⟨j, hji, hj⟩ := exists_ne_ord_neg_of_syzygy hP hf_det hf_den γ hi
  have hdot_eq : 2 * ((P i 0 : ℂ) * η 0 + (P i 1 : ℂ) * η 1) =
      2 * ((P j 0 : ℂ) * η 0 + (P j 1 : ℂ) * η 1) :=
    γ.eq_of_valuation_sub_lt_one (hpole_dot i hi) (hpole_dot j hj)
  have hη0_ne : η 0 ≠ 0 := by
    intro hη0
    have hη1_sq : η 1 ^ 2 = 0 := by simpa [hη0] using hdir_sq
    apply hη_ne
    ext r
    fin_cases r
    · exact hη0
    · exact (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hη1_sq
  have hlin_zero : ((P i 0 - P j 0 : ℝ) : ℂ) * η 0 + ((P i 1 - P j 1 : ℝ) : ℂ) * η 1 = 0 := by
    push_cast
    linear_combination hdot_eq / 2
  have hsq_zero : (((P i 0 - P j 0 : ℝ) : ℂ) ^ 2 + ((P i 1 - P j 1 : ℝ) : ℂ) ^ 2) *
      η 0 ^ 2 = 0 := by
    linear_combination (((P i 0 - P j 0 : ℝ) : ℂ) * η 0 - ((P i 1 - P j 1 : ℝ) : ℂ) * η 1) *
        hlin_zero + ((P i 1 - P j 1 : ℝ) : ℂ) ^ 2 * hdir_sq
  have hlead_zero : (((P i 0 - P j 0 : ℝ) : ℂ) ^ 2 + ((P i 1 - P j 1 : ℝ) : ℂ) ^ 2) = 0 :=
    (mul_eq_zero.mp hsq_zero).resolve_right (pow_ne_zero 2 hη0_ne)
  rw [gammaQuadLeadCoeff_eq_zero_iff] at hlead_zero
  exact hji (hP.injective hlead_zero).symm

/-- Lemma 5.6 (`\label{prop19apr}`): on any irreducible curve component `f = 0` satisfying the
linear and quadratic $\Gamma$-syzygies with non-vanishing denominators, `curveGamma f (P i) (k i)`
is a constant in `ℂ` for every `i : Fin 4`. -/
theorem exists_algebraMap_eq_curveGamma
    (f : MvPolynomial (Fin 2) ℂ) [Fact (Irreducible f)]
    {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} {k : Fin 4 → ℝ}
    (hP : NoThreeCollinear P) (hC : NoThreeCirclesCommonPoint P k)
    (hk : ∀ i : Fin 4, k i ≠ 0)
    (hf_det : planeCurveEval f (clearedGammaDetPoly P k) = 0)
    (hf_quad : ∀ i₀ i₁ i₂ : Fin 4, curveGammaQuadRel f P k i₀ i₁ i₂ = 0)
    (hf_den : ∀ i : Fin 4, curveGammaDenom f (P i) (k i) ≠ 0)
    (i : Fin 4) :
    ∃ c : ℂ, curveGamma f (P i) (k i) = algebraMap ℂ (PlaneCurveFunctionField f) c := by
  have hord : ∀ γ : TauCeti.Place ℂ (PlaneCurveFunctionField f),
      0 ≤ γ.ord (curveGamma f (P i) (k i)) := by
    intro γ
    by_cases haff : IsAffinePlace f γ
    · exact ord_curveGamma_nonneg_of_isAffinePlace f hP hC hk hf_det hf_quad hf_den haff i
    · exact ord_curveGamma_nonneg_of_isPlaceAtInfinity f hP hk hf_det hf_den haff i
  obtain ⟨c, hc⟩ := (mem_range_algebraMap_iff_forall_ord_nonneg f _).mpr hord
  exact ⟨c, hc.symm⟩

end ConstancyOnBranches

/-! ### 5. Theorem 5.7 and Main Theorem 1.1: Finiteness of solutions to System (*) -/

section MainFiniteness

private lemma unique_point_of_const_complexDistSq {P : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    (hP : NoThreeCollinear P) {d : Fin 4 → ℂ} {Z₁ Z₂ : Fin 2 → ℂ}
    (hZ₁ : ∀ i : Fin 4, complexDistSq Z₁ (embedRealPlane (P i)) = d i)
    (hZ₂ : ∀ i : Fin 4, complexDistSq Z₂ (embedRealPlane (P i)) = d i) : Z₁ = Z₂ := by
  have h012 : ¬ Collinear ℝ ({P 0, P 1, P 2} : Set (EuclideanSpace ℝ (Fin 2))) :=
    hP (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by decide)
  have h2det : (2 * (planarDet (P 0) (P 1) (P 2) : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr (not_collinear_triple_iff_planarDet_ne_zero.mp h012))
  have hlin : ∀ (Z : Fin 2 → ℂ) (j : Fin 4),
      (∀ i : Fin 4, complexDistSq Z (embedRealPlane (P i)) = d i) →
      2 * (((P 0 0 - P j 0 : ℝ) : ℂ) * Z 0 + ((P 0 1 - P j 1 : ℝ) : ℂ) * Z 1) =
        (d j - ((‖P j‖ ^ 2 : ℝ) : ℂ)) - (d 0 - ((‖P 0‖ ^ 2 : ℝ) : ℂ)) := by
    intro Z j hZ
    have hsub := complexDistSq_sub_complexDistSq Z (embedRealPlane (P 0)) (embedRealPlane (P j))
    rw [hZ j, hZ 0, complexNormSq_embedRealPlane, complexNormSq_embedRealPlane] at hsub
    simp only [embedRealPlane_apply] at hsub; push_cast at hsub ⊢; linear_combination -hsub
  have h01_1 := hlin Z₁ 1 hZ₁; have h02_1 := hlin Z₁ 2 hZ₁
  have h01_2 := hlin Z₂ 1 hZ₂; have h02_2 := hlin Z₂ 2 hZ₂
  rw [planarDet_def] at h2det; push_cast at h01_1 h02_1 h01_2 h02_2 h2det
  have hcoord0 : 2 * (((P 0 0 : ℂ) - (P 1 0 : ℂ)) * ((P 0 1 : ℂ) - (P 2 1 : ℂ)) -
      ((P 0 1 : ℂ) - (P 1 1 : ℂ)) * ((P 0 0 : ℂ) - (P 2 0 : ℂ))) * (Z₁ 0 - Z₂ 0) = 0 := by
    linear_combination ((P 0 1 : ℂ) - (P 2 1 : ℂ)) * (h01_1 - h01_2) -
      ((P 0 1 : ℂ) - (P 1 1 : ℂ)) * (h02_1 - h02_2)
  have hcoord1 : 2 * (((P 0 0 : ℂ) - (P 1 0 : ℂ)) * ((P 0 1 : ℂ) - (P 2 1 : ℂ)) -
      ((P 0 1 : ℂ) - (P 1 1 : ℂ)) * ((P 0 0 : ℂ) - (P 2 0 : ℂ))) * (Z₁ 1 - Z₂ 1) = 0 := by
    linear_combination ((P 0 0 : ℂ) - (P 1 0 : ℂ)) * (h02_1 - h02_2) -
      ((P 0 0 : ℂ) - (P 2 0 : ℂ)) * (h01_1 - h01_2)
  ext r; fin_cases r
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hcoord0).resolve_left h2det)
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hcoord1).resolve_left h2det)

/-- Theorem 5.7 (`\label{prop081224}`) and Main Theorem 1.1 (`\label{main}`, complex solutions):
under `NoThreeCollinear P`, `NoThreeCirclesCommonPoint P k`, and `∀ i, k i ≠ 0`, System (*) has
finitely many complex solutions `(X, Y)`. -/
theorem finite_complexSystemSolutions
    {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} {k : Fin 4 → ℝ}
    (hP : NoThreeCollinear P) (hC : NoThreeCirclesCommonPoint P k)
    (hk : ∀ i : Fin 4, k i ≠ 0) :
    {XY : (Fin 2 → ℂ) × (Fin 2 → ℂ) | IsComplexSystemSolution P k XY.1 XY.2}.Finite := by
  by_contra hinf_sol; rw [Set.not_finite] at hinf_sol
  let Sol := {XY : (Fin 2 → ℂ) × (Fin 2 → ℂ) | IsComplexSystemSolution P k XY.1 XY.2}
  let SolY := {Y : Fin 2 → ℂ | ∃ X : Fin 2 → ℂ, IsComplexSystemSolution P k X Y}
  have hSolY_eq : SolY = Prod.snd '' Sol := by ext Y; simp [SolY, Sol]
  have hSolY_inf : SolY.Infinite := by
    rw [hSolY_eq]; refine hinf_sol.image fun XY₁ h₁ XY₂ h₂ heq ↦ ?_
    ext1; · exact eq_of_isComplexSystemSolution hP h₁ (heq ▸ h₂)
    · exact heq
  obtain ⟨f, hf_irr, hSf_inf⟩ := exists_irreducible_infinite_subset_of_eval_eq_zero
    (clearedGammaDetPoly_ne_zero hP hk) hSolY_inf
    (fun Y ⟨_, hsol⟩ ↦ hsol.eval_clearedGammaDetPoly_eq_zero)
  have : Fact (Irreducible f) := ⟨hf_irr⟩
  set Sf := {Y ∈ SolY | MvPolynomial.eval Y f = 0}
  obtain ⟨Y₀, ⟨X₀, hsol₀⟩, hfY₀⟩ := hSf_inf.nonempty
  have hden : ∀ i : Fin 4, curveGammaDenom f (P i) (k i) ≠ 0 :=
    curveGammaDenom_ne_zero f ⟨X₀, Y₀, hfY₀, hsol₀⟩
  have hSf_sol_inf : {Y : Fin 2 → ℂ |
      MvPolynomial.eval Y f = 0 ∧ ∃ X, IsComplexSystemSolution P k X Y}.Infinite := by
    refine hSf_inf.mono ?_; rintro Y ⟨hY, hfY⟩; exact ⟨hfY, hY⟩
  have hf_det : planeCurveEval f (clearedGammaDetPoly P k) = 0 := by
    refine planeCurveEval_eq_zero_of_infinite_zeros f (hSf_sol_inf.mono ?_)
    rintro Y ⟨hfY, _, hsol⟩; exact ⟨hfY, hsol.eval_clearedGammaDetPoly_eq_zero⟩
  have hf_quad : ∀ i₀ i₁ i₂ : Fin 4, curveGammaQuadRel f P k i₀ i₁ i₂ = 0 :=
    curveGammaQuadRel_eq_zero_of_infinite_solutions hSf_sol_inf
  choose c hc using fun i : Fin 4 ↦
    exists_algebraMap_eq_curveGamma f hP hC hk hf_det hf_quad hden i
  let d : Fin 4 → ℂ := fun i ↦ c i + ((‖P i‖ ^ 2 : ℝ) : ℂ)
  have hbar_const : ∀ i : Fin 4,
      curveGammaBar f (P i) (k i) = algebraMap ℂ (PlaneCurveFunctionField f) (d i) := fun i ↦ by
    rw [curveGammaBar_def, hc i, map_add]
  have hdvd : ∀ i : Fin 4,
      f ∣ distSqPoly2 (P i) - MvPolynomial.C (d i) * gammaDenomPoly2 (P i) (k i) := by
    intro i
    rw [← planeCurveEval_eq_zero_iff_dvd hf_irr, map_sub, map_mul, planeCurveEval_C,
      ← curveDistSq_def, ← curveGammaDenom_def]
    have hb := hbar_const i
    rw [curveGammaBar_eq, div_eq_iff (hden i)] at hb
    rw [hb, sub_self]
  have hX_dist : ∀ {X Y : Fin 2 → ℂ} (hsol : IsComplexSystemSolution P k X Y),
      MvPolynomial.eval Y f = 0 →
      ∀ i : Fin 4, complexDistSq X (embedRealPlane (P i)) = d i := by
    intro X Y hsol hfY i
    obtain ⟨q, hq⟩ := hdvd i
    have hev := congr_arg (MvPolynomial.eval Y) hq
    rw [map_mul, hfY, zero_mul, map_sub, map_mul, eval_distSqPoly2, MvPolynomial.eval_C,
      eval_gammaDenomPoly2, sub_eq_zero] at hev
    rw [hsol.complexDistSq_eq_gammaVal_add_normSq i, gammaVal_add_normSq]
    conv_lhs => arg 1; rw [hev]
    exact mul_div_cancel_right₀ _ (hsol.mul_complexDistSq_sub_one_ne_zero i)
  have hY_dist : ∀ {X Y : Fin 2 → ℂ} (hsol : IsComplexSystemSolution P k X Y),
      MvPolynomial.eval Y f = 0 →
      ∀ i : Fin 4, complexDistSq Y (embedRealPlane (P i)) = ((k i : ℂ) - 1 / d i)⁻¹ := by
    intro X Y hsol hfY i
    obtain ⟨_, _, heq⟩ := hsol i
    rw [hX_dist hsol hfY i] at heq
    have hinv : 1 / complexDistSq Y (embedRealPlane (P i)) = (k i : ℂ) - 1 / d i := by
      linear_combination heq
    rw [one_div, inv_eq_iff_eq_inv] at hinv
    exact hinv
  have hSf_sub : Sf.Subsingleton := by
    intro _ ⟨⟨_, hsol₁⟩, hfY₁⟩ _ ⟨⟨_, hsol₂⟩, hfY₂⟩
    exact unique_point_of_const_complexDistSq hP (hY_dist hsol₁ hfY₁) (hY_dist hsol₂ hfY₂)
  exact hSf_inf hSf_sub.finite

/-- Main Theorem 1.1 (`\label{main}`, real solutions): under `NoThreeCollinear P`,
`NoThreeCirclesCommonPoint P k`, and `∀ i, k i ≠ 0`, System (*) has finitely many real solutions
`(X, Y)`. -/
theorem finite_realSystemSolutions
    {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} {k : Fin 4 → ℝ}
    (hP : NoThreeCollinear P) (hC : NoThreeCirclesCommonPoint P k)
    (hk : ∀ i : Fin 4, k i ≠ 0) :
    {XY : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
      IsRealSystemSolution P k XY.1 XY.2}.Finite := by
  refine ((finite_complexSystemSolutions hP hC hk).preimage
    (Prod.map_injective.mpr ⟨embedRealPlane_injective, embedRealPlane_injective⟩).injOn).subset ?_
  exact fun _ hXY ↦ isComplexSystemSolution_embedRealPlane_iff.mpr hXY

end MainFiniteness

end Papers.arxiv_2506_14773
