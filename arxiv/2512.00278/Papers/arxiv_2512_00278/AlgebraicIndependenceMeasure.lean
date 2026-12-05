module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oluyinka Lindblad, Ezra Guerrero, "Simple
   Eigenvalues and Non-vanishing Eigenvectors of the Anderson Model", arXiv:2512.00278 (v1),
   https://arxiv.org/abs/2512.00278v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Defs

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Rat.Encodable
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Lebesgue Measure Zero of Algebraically Dependent Real Tuples

This module proves that the zero locus in $\mathbb{R}^n$ of any nonzero multivariate polynomial
over $\mathbb{Q}$ has $n$-dimensional Lebesgue measure zero, and deduces that the set of
algebraically dependent tuples $(x_1, \dots, x_n) \in \mathbb{R}^n$ over $\mathbb{Q}$ has
Lebesgue measure zero.

## Main declarations

- `Papers.arxiv_2512_00278.volume_setOf_mvPolynomial_aeval_fin_eq_zero`: Lebesgue measure zero
  of $\{x \in \mathbb{R}^n \mid P(x) = 0\}$ for any nonzero $P \in \mathbb{Q}[X_1, \dots, X_n]$.
- `Papers.arxiv_2512_00278.volume_setOf_mvPolynomial_aeval_eq_zero`: Lebesgue measure zero of
  $\{x \in \mathbb{R}^\iota \mid P(x) = 0\}$ for any finite index type $\iota$ and nonzero
  $P \in \mathbb{Q}[X_i : i \in \iota]$.
- `Papers.arxiv_2512_00278.volume_setOf_not_algebraicIndependent`: Lebesgue measure zero of the
  set of $\mathbb{Q}$-algebraically dependent families $x : n \to \mathbb{R}$ for any finite
  index type $n$.

## Source correspondence

- `Paper.tex` (`arXiv:2512.00278v1`):
  - Section 2.2, Lemma 2.6:
    `volume_setOf_mvPolynomial_aeval_fin_eq_zero`, `volume_setOf_mvPolynomial_aeval_eq_zero`,
    `volume_setOf_not_algebraicIndependent`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2512_00278

private lemma continuous_mvPolynomial_aeval {ι : Type*} (P : MvPolynomial ι ℚ) :
    Continuous (fun x : ι → ℝ ↦ MvPolynomial.aeval x P) := by
  induction P using MvPolynomial.induction_on with
  | C q =>
    simpa [MvPolynomial.aeval_C] using (continuous_const : Continuous fun _ : ι → ℝ ↦ (q : ℝ))
  | add p q hp hq =>
    have hsum : (fun x : ι → ℝ ↦ MvPolynomial.aeval x (p + q)) =
        (fun x ↦ MvPolynomial.aeval x p) + (fun x ↦ MvPolynomial.aeval x q) := by
      ext x
      simp [map_add]
    rw [hsum]
    exact hp.add hq
  | mul_X p i hp =>
    have hprod : (fun x : ι → ℝ ↦ MvPolynomial.aeval x (p * MvPolynomial.X i)) =
        (fun x ↦ MvPolynomial.aeval x p) * (fun x ↦ x i) := by
      ext x
      simp [map_mul, MvPolynomial.aeval_X]
    rw [hprod]
    exact hp.mul (continuous_apply i)

private lemma measurableSet_mvPolynomial_aeval_eq_zero {ι : Type*} [Countable ι]
    (P : MvPolynomial ι ℚ) :
    MeasurableSet {x : ι → ℝ | MvPolynomial.aeval x P = 0} :=
  (measurableSet_singleton (0 : ℝ)).preimage (continuous_mvPolynomial_aeval P).measurable

private lemma aeval_finCons_eq_eval_map_finSuccEquiv {n : ℕ} (t : ℝ) (y : Fin n → ℝ)
    (P : MvPolynomial (Fin (n + 1)) ℚ) :
    MvPolynomial.aeval (Fin.cons t y) P =
      Polynomial.eval t (Polynomial.map (MvPolynomial.aeval (R := ℚ) y).toRingHom
        (MvPolynomial.finSuccEquiv ℚ n P)) := by
  let φ : Polynomial (MvPolynomial (Fin n) ℚ) →ₐ[ℚ] Polynomial ℝ :=
    { Polynomial.mapRingHom (MvPolynomial.aeval (R := ℚ) y).toRingHom with
      commutes' := fun q ↦ by
        simp [Polynomial.coe_mapRingHom, Polynomial.map_C] }
  change MvPolynomial.aeval (Fin.cons t y) P =
    ((Polynomial.aeval t).restrictScalars ℚ).comp
      (φ.comp (MvPolynomial.finSuccEquiv ℚ n).toAlgHom) P
  congr 1
  apply MvPolynomial.algHom_ext
  intro i
  refine Fin.cases ?_ ?_ i
  · simp [φ, MvPolynomial.finSuccEquiv_X_zero]
  · intro j
    simp [φ, MvPolynomial.finSuccEquiv_X_succ]

private lemma finite_setOf_polynomial_eval_eq_zero {q : Polynomial ℝ} (hq : q ≠ 0) :
    {t : ℝ | q.eval t = 0}.Finite := by
  classical
  have heq : {t : ℝ | q.eval t = 0} = (q.roots.toFinset : Set ℝ) := by
    ext t
    simp [Polynomial.mem_roots hq, Polynomial.IsRoot]
  rw [heq]
  exact Finset.finite_toSet _

/-- For every `n : ℕ` and every nonzero multivariate polynomial `P : MvPolynomial (Fin n) ℚ`, the
zero set `{x : Fin n → ℝ | MvPolynomial.aeval x P = 0}` has `n`-dimensional Lebesgue measure
zero. -/
theorem volume_setOf_mvPolynomial_aeval_fin_eq_zero {n : ℕ} {P : MvPolynomial (Fin n) ℚ}
    (hP : P ≠ 0) :
    volume {x : Fin n → ℝ | MvPolynomial.aeval x P = 0} = 0 := by
  induction n with
  | zero =>
    have hconst : P = MvPolynomial.C (P.coeff 0) := by
      ext m
      have hm : m = 0 := Subsingleton.elim m 0
      subst hm
      simp
    have hc0 : P.coeff 0 ≠ 0 := by
      intro h0
      apply hP
      rw [hconst, h0, map_zero]
    have hempty : {x : Fin 0 → ℝ | MvPolynomial.aeval x P = 0} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rw [hconst, MvPolynomial.aeval_C]
      exact Rat.cast_ne_zero.mpr hc0
    rw [hempty, measure_empty]
  | succ n ih =>
    set Q : Polynomial (MvPolynomial (Fin n) ℚ) := MvPolynomial.finSuccEquiv ℚ n P
    have hQ : Q ≠ 0 := map_ne_zero_iff _ (MvPolynomial.finSuccEquiv ℚ n).injective |>.mpr hP
    set c : MvPolynomial (Fin n) ℚ := Q.leadingCoeff
    have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
    have hZc : volume {y : Fin n → ℝ | MvPolynomial.aeval y c = 0} = 0 := ih hc
    let Z : Set (Fin (n + 1) → ℝ) := {x : Fin (n + 1) → ℝ | MvPolynomial.aeval x P = 0}
    let e : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have he_mp : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have hZ_meas : MeasurableSet Z := measurableSet_mvPolynomial_aeval_eq_zero P
    have hZ_eq : volume Z = volume (e.symm ⁻¹' Z) := by
      rw [← he_mp.symm.measure_preimage hZ_meas.nullMeasurableSet]
    rw [hZ_eq, Measure.volume_eq_prod ℝ (Fin n → ℝ),
      Measure.prod_apply_symm (e.symm.measurable hZ_meas), lintegral_congr_ae ?_, lintegral_zero]
    filter_upwards [compl_mem_ae_iff.mpr hZc] with y hy
    simp only [mem_compl_iff, mem_ofPred_eq] at hy
    set qy : Polynomial ℝ :=
      Polynomial.map (MvPolynomial.aeval (R := ℚ) y).toRingHom Q
    have hqy_ne : qy ≠ 0 := by
      intro hqy0
      apply hy
      have hcoeff := congrArg (fun p : Polynomial ℝ ↦ p.coeff Q.natDegree) hqy0
      simpa [qy, c, Polynomial.coeff_map, Polynomial.coeff_natDegree] using hcoeff
    have hfiber : ((fun t : ℝ ↦ (t, y)) ⁻¹' (e.symm ⁻¹' Z)) = {t : ℝ | qy.eval t = 0} := by
      ext t
      have he_symm : e.symm (t, y) = Fin.cons t y := by
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero]
      simp [Z, qy, Q, he_symm, aeval_finCons_eq_eval_map_finSuccEquiv]
    rw [hfiber]
    exact (finite_setOf_polynomial_eval_eq_zero hqy_ne).measure_zero volume

/-- For any finite index type `ι` and any nonzero multivariate polynomial `P : MvPolynomial ι ℚ`,
the zero set `{x : ι → ℝ | MvPolynomial.aeval x P = 0}` has Lebesgue measure zero. -/
theorem volume_setOf_mvPolynomial_aeval_eq_zero {ι : Type*} [Fintype ι]
    {P : MvPolynomial ι ℚ} (hP : P ≠ 0) :
    volume {x : ι → ℝ | MvPolynomial.aeval x P = 0} = 0 := by
  let m := Fintype.card ι
  let σ : ι ≃ Fin m := Fintype.equivFin ι
  let e : (Fin m → ℝ) ≃ᵐ (ι → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) σ.symm
  have he_mp : MeasurePreserving e volume volume :=
    measurePreserving_piCongrLeft (fun _ : ι ↦ (volume : Measure ℝ)) σ.symm
  let Z : Set (ι → ℝ) := {x : ι → ℝ | MvPolynomial.aeval x P = 0}
  have hZ_meas : MeasurableSet Z := measurableSet_mvPolynomial_aeval_eq_zero P
  rw [← he_mp.measure_preimage hZ_meas.nullMeasurableSet]
  set P' : MvPolynomial (Fin m) ℚ := MvPolynomial.rename σ P
  have hP' : P' ≠ 0 :=
    map_ne_zero_iff _ (MvPolynomial.renameEquiv ℚ σ).injective |>.mpr hP
  have hpre : e ⁻¹' Z = {y : Fin m → ℝ | MvPolynomial.aeval y P' = 0} := by
    ext y
    have hey : e y = y ∘ σ := by
      ext i
      simpa [e, MeasurableEquiv.coe_piCongrLeft] using
        (Equiv.piCongrLeft_apply (fun _ : ι ↦ ℝ) σ.symm y i)
    have haeval : MvPolynomial.aeval (e y) P = MvPolynomial.aeval y P' := by
      rw [hey, ← MvPolynomial.aeval_rename]
    simp [Z, haeval]
  rw [hpre]
  exact volume_setOf_mvPolynomial_aeval_fin_eq_zero hP'

/-- For any finite index type `n`, the set `{x : n → ℝ | ¬ AlgebraicIndependent ℚ x}` of
algebraically dependent real tuples over `ℚ` has Lebesgue measure zero. -/
theorem volume_setOf_not_algebraicIndependent {n : Type*} [Fintype n] :
    volume {x : n → ℝ | ¬ AlgebraicIndependent ℚ x} = 0 := by
  have hunion : {x : n → ℝ | ¬ AlgebraicIndependent ℚ x} =
      ⋃ P : {P : MvPolynomial n ℚ // P ≠ 0}, {x : n → ℝ | MvPolynomial.aeval x P.1 = 0} := by
    ext x
    simp only [mem_ofPred_eq, algebraicIndependent_iff, not_forall, mem_iUnion, Subtype.exists,
      exists_prop]
    exact ⟨fun ⟨P, hP0, hPne⟩ ↦ ⟨P, hPne, hP0⟩, fun ⟨P, hPne, hP0⟩ ↦ ⟨P, hP0, hPne⟩⟩
  rw [hunion]
  let toF : MvPolynomial n ℚ → ((n →₀ ℕ) →₀ ℚ) := fun p ↦
    Finsupp.onFinset p.support (fun m ↦ p.coeff m) fun _ hm ↦ MvPolynomial.mem_support_iff.mpr hm
  have htoF : Function.Injective toF := fun p q h ↦
    MvPolynomial.ext _ _ fun m ↦ by simpa [toF] using DFunLike.congr_fun h m
  have : Countable (MvPolynomial n ℚ) := htoF.countable
  exact measure_iUnion_null fun P ↦ volume_setOf_mvPolynomial_aeval_eq_zero P.2

end Papers.arxiv_2512_00278
