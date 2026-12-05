module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Voalaza Mahavily Romuald Aubert, Benjamin
   Randrianirina, "Explicit Formulas and Combinatorial Interpretation of Triangular Arrays",
   arXiv:2511.18351, https://arxiv.org/abs/2511.18351. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18351.Defs
public import Papers.arxiv_2511_18351.LatticePaths
public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.LinearAlgebra.Basis.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

/-!
# Transition Matrix Characterization and Inversion for GKP Triangular Arrays

Formalization of Section 3 of Aubert and Randrianirina, *Explicit Formulas and Combinatorial
Interpretation of Triangular Arrays* (`arXiv:2511.18351`), characterizing unit-step GKP
triangular arrays $F(n, k)$ as transition matrices between generalized rising and shifted
generalized falling Pochhammer bases of $R[X]$ and establishing their two-sided inverse.
Pochhammer families and generalized Stirling numbers use the canonical
`degenerateDescPochhammer`, `degenerateDescFactorial`, and `Combinatorics.generalizedStirling`
carriers.

## Source correspondence

Source file:
`Explicit_Formulas_for_Triangular_Arrays_via_Weighted_Paths.tex`
(compiled lines 674--766):

- Remark (lines 744--747): `ascPochGenPolyBasis`, `descPochGenShiftedBasis`.
- `Theorem \ref{theopass}` / `\ref{key}` (`\eqref{equabase1}`): `theopass_poly`,
  `theopass_eval_of_rec`, `theopass_eval`, `gkpUnitArray_pochhammer_poly`,
  `gkpUnitArray_pochhammer_eval`.
- Section 3 Applications: `genStirling_pochhammer_poly`, `genStirling_pochhammer`,
  `rWhitneyFirst_pochhammer`
  (`\eqref{equamezo1}`), `rWhitneySecond_pochhammer` (repaired `\eqref{equamezo2}`),
  `lambdaMR_pochhammer` (`\eqref{equabase2}`), `capLambdaMRS_pochhammer`, `tauMR_pochhammer`
  (`\eqref{equabase3}`).
- `Theorem \ref{inverse}` (`\eqref{reps}`): `gkpUnitArray_inverse_poly`, `inverse_orthog_left`,
  `inverse_orthog_right`, `inverse_unique_iff`, `inverse_poly_iff`.
-/

public section

namespace Papers.arxiv_2511_18351

open Finset Polynomial

/-! ### 1. Generalized Pochhammer Polynomial Bases in `R[X]` -/

section PochhammerBases

private lemma prod_X_sub_C_coeff_self {R : Type*} [CommRing R] (f : ℕ → R) (n : ℕ) :
    (∏ i ∈ Finset.range n, (X - C (f i))).coeff n = 1 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · have hmon : (∏ i ∈ Finset.range n, (X - C (f i))).Monic :=
      monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
    have hdeg : (∏ i ∈ Finset.range n, (X - C (f i))).natDegree = n := by
      rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]
      simp
    simpa [hdeg] using hmon.coeff_natDegree

private lemma prod_X_sub_C_coeff_of_lt {R : Type*} [CommRing R] (f : ℕ → R) {n j : ℕ} (h : n < j) :
    (∏ i ∈ Finset.range n, (X - C (f i))).coeff j = 0 := by
  have hle : (∏ i ∈ Finset.range n, (X - C (f i))).natDegree ≤ n :=
    (natDegree_prod_le _ _).trans <| by
      simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.range n) ↦
        (by simp [natDegree_X_le] : (X - C (f i) : R[X]).natDegree ≤ 1)
  exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hle h)

private lemma linearIndependent_of_coeff_triangular {R : Type*} [CommRing R] (v : ℕ → R[X])
    (hdiag : ∀ i, (v i).coeff i = 1) (hgt : ∀ i j, i < j → (v i).coeff j = 0) :
    LinearIndependent R v := by
  refine linearIndependent_iff'.mpr fun s g hsum ↦ ?_
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h ↦ (hlt a h).false
    have hzero : (∑ j ∈ s, g j • v j).coeff a = 0 := by
      rw [finsetSum_coeff]
      exact Finset.sum_eq_zero fun j hj ↦ by
        rw [smul_eq_C_mul, coeff_C_mul, hgt j a (hlt j hj), mul_zero]
    have ha0 : g a = 0 := by
      have hc := congrArg (fun p : R[X] ↦ p.coeff a) hsum
      rwa [Finset.sum_insert ha, coeff_add, smul_eq_C_mul, coeff_C_mul, hdiag a, mul_one,
        hzero, add_zero, coeff_zero] at hc
    rw [Finset.sum_insert ha, ha0, zero_smul, zero_add] at hsum
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ha0
    · exact ih hsum i hi

private lemma span_of_coeff_triangular {R : Type*} [CommRing R] (v : ℕ → R[X])
    (hdiag : ∀ i, (v i).coeff i = 1) (hgt : ∀ i j, i < j → (v i).coeff j = 0) :
    Submodule.span R (Set.range v) = ⊤ := by
  have hpow : ∀ n : ℕ, (X : R[X]) ^ n ∈ Submodule.span R (Set.range v) := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hr : (X : R[X]) ^ n - v n =
          ∑ m ∈ Finset.range n, C (((X : R[X]) ^ n - v n).coeff m) * X ^ m := by
        ext j
        simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_range]
        split_ifs with hj
        · rfl
        · rw [coeff_sub, coeff_X_pow]
          rcases eq_or_lt_of_le (Nat.le_of_not_lt hj) with rfl | hlt
          · simp [hdiag]
          · simp [hlt.ne', hgt n j hlt]
      have hrem : (X : R[X]) ^ n - v n ∈ Submodule.span R (Set.range v) := by
        rw [hr]
        exact Submodule.sum_mem _ fun m hm ↦ by
          rw [← smul_eq_C_mul]
          exact Submodule.smul_mem _ _ (ih m (Finset.mem_range.mp hm))
      simpa using Submodule.add_mem _ hrem (Submodule.subset_span ⟨n, rfl⟩)
  rw [Submodule.eq_top_iff']
  exact fun p ↦ by
    rw [p.as_sum_support_C_mul_X_pow]
    exact Submodule.sum_mem _ fun n _ ↦ by
      rw [← smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (hpow n)

private lemma degenerateDescPochhammer_comp_X_sub_C_eq_prod {R : Type*} [CommRing R]
    (s c : R) (k : ℕ) :
    (degenerateDescPochhammer R c k).comp (X - C s) =
      ∏ i ∈ Finset.range k, (X - C (s + (i : R) * c)) := by
  rw [degenerateDescPochhammer_def, Polynomial.prod_comp]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [sub_comp, X_comp, C_comp, map_add, sub_sub]

private noncomputable def basisOfCoeffTriangular {R : Type*} [CommRing R] (v : ℕ → R[X])
    (hdiag : ∀ i, (v i).coeff i = 1) (hgt : ∀ i j, i < j → (v i).coeff j = 0) :
    Module.Basis ℕ R R[X] :=
  Module.Basis.mk (linearIndependent_of_coeff_triangular v hdiag hgt)
    (span_of_coeff_triangular v hdiag hgt).ge

/-- `Module.Basis ℕ R R[X]` formed by the shifted generalized falling Pochhammer polynomials
`(degenerateDescPochhammer R c k).comp (X - C s)`. -/
noncomputable def descPochGenShiftedBasis (R : Type*) [CommRing R] (s c : R) :
    Module.Basis ℕ R R[X] :=
  basisOfCoeffTriangular (fun k ↦ (degenerateDescPochhammer R c k).comp (X - C s))
    (fun k ↦ by
      rw [degenerateDescPochhammer_comp_X_sub_C_eq_prod]
      exact prod_X_sub_C_coeff_self (fun i ↦ s + (i : R) * c) k)
    (fun _ _ h ↦ by
      rw [degenerateDescPochhammer_comp_X_sub_C_eq_prod]
      exact prod_X_sub_C_coeff_of_lt (fun i ↦ s + (i : R) * c) h)

/-- Evaluation of `descPochGenShiftedBasis R s c` at `k` is
`(degenerateDescPochhammer R c k).comp (X - C s)`. -/
@[simp]
theorem descPochGenShiftedBasis_apply (R : Type*) [CommRing R] (s c : R) (k : ℕ) :
    descPochGenShiftedBasis R s c k = (degenerateDescPochhammer R c k).comp (X - C s) := by
  simp [descPochGenShiftedBasis, basisOfCoeffTriangular]

/-- `Module.Basis ℕ R R[X]` formed by the generalized rising Pochhammer polynomials
`degenerateDescPochhammer R (-c) n`. -/
noncomputable def ascPochGenPolyBasis (R : Type*) [CommRing R] (c : R) : Module.Basis ℕ R R[X] :=
  descPochGenShiftedBasis R 0 (-c)

/-- Evaluation of `ascPochGenPolyBasis R c` at `n` is `degenerateDescPochhammer R (-c) n`. -/
@[simp]
theorem ascPochGenPolyBasis_apply (R : Type*) [CommRing R] (c : R) (n : ℕ) :
    ascPochGenPolyBasis R c n = degenerateDescPochhammer R (-c) n := by
  simp [ascPochGenPolyBasis]

private lemma repr_sum_C_mul_basis {R : Type*} [CommRing R] (b : Module.Basis ℕ R R[X])
    (N : ℕ) (f : ℕ → R) (j : ℕ) :
    b.repr (∑ k ∈ Finset.range N, C (f k) * b k) j = if j < N then f j else 0 := by
  rw [← Module.Basis.coord_apply]
  simp only [← smul_eq_C_mul, map_sum, map_smul, Module.Basis.coord_apply,
    Module.Basis.repr_self, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_range]

end PochhammerBases

/-! ### 2. Transition Matrix Characterization (`theopass`) -/

section TransitionCharacterization

/-- Identification of `gkpUnitArray a₂ a₁ a₀` with the canonical
`Combinatorics.generalizedStirling (-a₂) a₁ (a₀ + a₂)`. -/
theorem gkpUnitArray_eq_generalizedStirling {R : Type*} [CommRing R] (a₂ a₁ a₀ : R) :
    gkpUnitArray a₂ a₁ a₀ = Combinatorics.generalizedStirling (-a₂) a₁ (a₀ + a₂) := by
  have h := generalizedStirling_eq_gkpUnitArray (-a₂) a₁ (a₀ + a₂)
  have hr : -a₂ + (a₀ + a₂) = a₀ := by ring
  simpa [neg_neg, hr] using h.symm

/-- Equivalence between `IsTriangularRec (gkpCoeff a₂ a₁ a₀) (fun _ _ ↦ 1) F` and the explicit
unit-step GKP triangular recurrence conditions. -/
theorem isTriangularRec_gkpUnit_iff {R : Type*} [CommRing R] {a₂ a₁ a₀ : R} {F : ℕ → ℕ → R} :
    IsTriangularRec (gkpCoeff a₂ a₁ a₀) (fun _ _ ↦ 1) F ↔
      IsTriangularInit F ∧
        (∀ n, F (n + 1) 0 = (a₂ * (n + 1 : R) + a₀) * F n 0) ∧
        (∀ n k, F (n + 1) (k + 1) =
          F n k + (a₂ * (n + 1 : R) + a₁ * (k + 1 : R) + a₀) * F n (k + 1)) := by
  rw [IsTriangularRec_def]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · constructor <;> (intro h n; simpa [gkpCoeff_apply, Nat.cast_add, Nat.cast_one] using h n)
  · constructor <;>
    · intro h n k
      have hnk := h n k
      simp only [gkpCoeff_apply, Nat.cast_add, Nat.cast_one, one_mul] at hnk ⊢
      rw [hnk, add_comm]

/-- Forward polynomial transition identity for `gkpUnitArray a₂ a₁ a₀` over any commutative ring
`R`. -/
theorem gkpUnitArray_pochhammer_poly {R : Type*} [CommRing R] (a₂ a₁ a₀ : R) (n : ℕ) :
    degenerateDescPochhammer R (-a₂) n =
      ∑ k ∈ Finset.range (n + 1),
        C (gkpUnitArray a₂ a₁ a₀ n k) *
          (degenerateDescPochhammer R a₁ k).comp (X - C (a₀ + a₂)) := by
  rw [gkpUnitArray_eq_generalizedStirling]
  exact Combinatorics.degenerateDescPochhammer_eq_sum_generalizedStirling (-a₂) a₁ (a₀ + a₂) n

/-- Forward scalar transition identity for `gkpUnitArray a₂ a₁ a₀` over any commutative ring `R`. -/
theorem gkpUnitArray_pochhammer_eval {R : Type*} [CommRing R] (a₂ a₁ a₀ : R) (n : ℕ) (x : R) :
    degenerateDescFactorial (-a₂) x n =
      ∑ k ∈ Finset.range (n + 1),
        gkpUnitArray a₂ a₁ a₀ n k * degenerateDescFactorial a₁ (x - a₀ - a₂) k := by
  rw [gkpUnitArray_eq_generalizedStirling, sub_sub]
  exact Combinatorics.degenerateDescFactorial_eq_sum_generalizedStirling (-a₂) a₁ (a₀ + a₂) x n

/-- Polynomial-ring transition-matrix characterization over any commutative ring `R`:
given `IsTriangularInit F`, the unit-step GKP recurrence holds if and only if
`degenerateDescPochhammer R (-a₂) n` expands with coefficients `F n k` in the shifted
generalized falling Pochhammer basis `(degenerateDescPochhammer R a₁ k).comp (X - C (a₀ + a₂))`. -/
theorem theopass_poly {R : Type*} [CommRing R] {a₂ a₁ a₀ : R} {F : ℕ → ℕ → R}
    (hInit : IsTriangularInit F) :
    ((∀ n, F (n + 1) 0 = (a₂ * (n + 1 : R) + a₀) * F n 0) ∧
      (∀ n k, F (n + 1) (k + 1) =
        F n k + (a₂ * (n + 1 : R) + a₁ * (k + 1 : R) + a₀) * F n (k + 1))) ↔
      ∀ n, degenerateDescPochhammer R (-a₂) n =
        ∑ k ∈ Finset.range (n + 1),
          C (F n k) * (degenerateDescPochhammer R a₁ k).comp (X - C (a₀ + a₂)) := by
  constructor
  · intro hrec n
    have hF : F = gkpUnitArray a₂ a₁ a₀ := funext₂ fun m k ↦ by
      rw [eq_triangularArray_of_rec (isTriangularRec_gkpUnit_iff.mpr ⟨hInit, hrec⟩) m k,
        ← gkpUnitArray_apply]
    rw [hF]
    exact gkpUnitArray_pochhammer_poly a₂ a₁ a₀ n
  · intro hexp
    rcases subsingleton_or_nontrivial R with _ | _
    · exact ⟨fun _ ↦ Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _⟩
    · have hF : F = gkpUnitArray a₂ a₁ a₀ := funext₂ fun n k ↦ by
        rcases le_or_gt k n with hkn | hnk
        · rw [gkpUnitArray_eq_generalizedStirling]
          exact Combinatorics.eq_generalizedStirling_of_degenerateDescPochhammer_eq
            (-a₂) a₁ (a₀ + a₂) n (F n) (hexp n) k hkn
        · rw [hInit.2 n k hnk, (gkpUnitArray_isTriangularRec a₂ a₁ a₀).1.2 n k hnk]
      rw [hF]
      exact (isTriangularRec_gkpUnit_iff.mp (gkpUnitArray_isTriangularRec a₂ a₁ a₀)).2

/-- Forward scalar transition identity from the unit-step GKP recurrence over any commutative
ring `R`. -/
theorem theopass_eval_of_rec {R : Type*} [CommRing R] {a₂ a₁ a₀ : R} {F : ℕ → ℕ → R}
    (hInit : IsTriangularInit F)
    (hrec : (∀ n, F (n + 1) 0 = (a₂ * (n + 1 : R) + a₀) * F n 0) ∧
      (∀ n k, F (n + 1) (k + 1) =
        F n k + (a₂ * (n + 1 : R) + a₁ * (k + 1 : R) + a₀) * F n (k + 1)))
    (n : ℕ) (x : R) :
    degenerateDescFactorial (-a₂) x n =
      ∑ k ∈ Finset.range (n + 1), F n k * degenerateDescFactorial a₁ (x - a₀ - a₂) k := by
  have hx := congrArg (Polynomial.eval x) ((theopass_poly hInit).mp hrec n)
  rw [eval_degenerateDescPochhammer, eval_finsetSum] at hx
  exact hx.trans (Finset.sum_congr rfl fun k _ ↦ by
    rw [eval_mul, eval_C, eval_comp, eval_sub, eval_X, eval_C, eval_degenerateDescPochhammer,
      sub_sub])

/-- Pointwise transition-matrix equivalence over any infinite integral domain `R`. -/
theorem theopass_eval {R : Type*} [CommRing R] [IsDomain R] [Infinite R]
    {a₂ a₁ a₀ : R} {F : ℕ → ℕ → R} (hInit : IsTriangularInit F) :
    ((∀ n, F (n + 1) 0 = (a₂ * (n + 1 : R) + a₀) * F n 0) ∧
      (∀ n k, F (n + 1) (k + 1) =
        F n k + (a₂ * (n + 1 : R) + a₁ * (k + 1 : R) + a₀) * F n (k + 1))) ↔
      ∀ n (x : R), degenerateDescFactorial (-a₂) x n =
        ∑ k ∈ Finset.range (n + 1), F n k * degenerateDescFactorial a₁ (x - a₀ - a₂) k := by
  refine ⟨fun hrec n x ↦ theopass_eval_of_rec hInit hrec n x, fun h ↦ ?_⟩
  rw [theopass_poly hInit]
  intro n
  refine Polynomial.funext fun x ↦ ?_
  rw [eval_degenerateDescPochhammer, eval_finsetSum, h n x]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [eval_mul, eval_C, eval_comp, eval_sub, eval_X, eval_C, eval_degenerateDescPochhammer,
      sub_sub]

/-- Basis coordinate of `degenerateDescPochhammer R (-a₂) n` in
`descPochGenShiftedBasis R (a₀ + a₂) a₁` is `gkpUnitArray a₂ a₁ a₀ n k`. -/
theorem descPochGenShiftedBasis_repr_ascPochGenPoly (R : Type*) [CommRing R] (a₂ a₁ a₀ : R)
    (n k : ℕ) :
    (descPochGenShiftedBasis R (a₀ + a₂) a₁).repr (degenerateDescPochhammer R (-a₂) n) k =
      gkpUnitArray a₂ a₁ a₀ n k := by
  have hexp : degenerateDescPochhammer R (-a₂) n =
      ∑ j ∈ Finset.range (n + 1),
        C (gkpUnitArray a₂ a₁ a₀ n j) * descPochGenShiftedBasis R (a₀ + a₂) a₁ j := by
    simp only [descPochGenShiftedBasis_apply]
    exact gkpUnitArray_pochhammer_poly a₂ a₁ a₀ n
  rw [hexp, repr_sum_C_mul_basis]
  split_ifs with hkn
  · rfl
  · exact ((gkpUnitArray_isTriangularRec a₂ a₁ a₀).1.2 n k (by omega)).symm

end TransitionCharacterization

/-! ### 3. Combinatorial Applications of the Transition Matrix Identity -/

section TransitionApplications

variable {R : Type*} [CommRing R]

/-- Polynomial transition identity for Hsu--Shiue generalized Stirling numbers
`Combinatorics.generalizedStirling α β r`. -/
theorem genStirling_pochhammer_poly (α β r : R) (n : ℕ) :
    degenerateDescPochhammer R α n =
      ∑ k ∈ Finset.range (n + 1),
        C (Combinatorics.generalizedStirling α β r n k) *
          (degenerateDescPochhammer R β k).comp (X - C r) := by
  rw [generalizedStirling_eq_gkpUnitArray]
  have h := gkpUnitArray_pochhammer_poly (-α) β (α + r) n
  have hr : α + r + -α = r := by ring
  rwa [neg_neg, hr] at h

/-- Scalar transition identity for Hsu--Shiue generalized Stirling numbers
`Combinatorics.generalizedStirling α β r`. -/
theorem genStirling_pochhammer (α β r : R) (n : ℕ) (x : R) :
    degenerateDescFactorial α x n =
      ∑ k ∈ Finset.range (n + 1),
        Combinatorics.generalizedStirling α β r n k * degenerateDescFactorial β (x - r) k := by
  rw [generalizedStirling_eq_gkpUnitArray]
  have h := gkpUnitArray_pochhammer_eval (-α) β (α + r) n x
  have hr : x - (α + r) - -α = x - r := by ring
  rwa [neg_neg, hr] at h

/-- Polynomial transition identity for signed $r$-Whitney numbers of the first kind
`rWhitneyFirst m r`. -/
theorem rWhitneyFirst_pochhammer_poly (m r : R) (n : ℕ) :
    degenerateDescPochhammer R m n =
      ∑ k ∈ Finset.range (n + 1), C (rWhitneyFirst m r n k) * (X + C r) ^ k :=
  (Combinatorics.degenerateDescPochhammer_eq_sum_generalizedStirling m (0 : R) (-r) n).trans
    (Finset.sum_congr rfl fun k _ ↦ by
      rw [rWhitneyFirst_eq_generalizedStirling, degenerateDescPochhammer_zero_left, pow_comp,
        map_neg, sub_neg_eq_add, X_comp])

/-- Scalar transition identity for signed $r$-Whitney numbers of the first kind
`rWhitneyFirst m r`. -/
theorem rWhitneyFirst_pochhammer (m r : R) (n : ℕ) (x : R) :
    degenerateDescFactorial m x n =
      ∑ k ∈ Finset.range (n + 1), rWhitneyFirst m r n k * (x + r) ^ k :=
  (Combinatorics.degenerateDescFactorial_eq_sum_generalizedStirling m (0 : R) (-r) x n).trans
    (Finset.sum_congr rfl fun k _ ↦ by
      rw [rWhitneyFirst_eq_generalizedStirling, degenerateDescFactorial_zero_left,
        sub_neg_eq_add])

/-- Repaired polynomial transition identity for $r$-Whitney numbers of the second kind
`rWhitneySecond m r`. -/
theorem rWhitneySecond_pochhammer_poly (m r : R) (n : ℕ) :
    (X : R[X]) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        C (rWhitneySecond m r n k) * (degenerateDescPochhammer R m k).comp (X - C r) := by
  simpa [rWhitneySecond_def, neg_zero, degenerateDescPochhammer_zero_left, add_zero] using
    gkpUnitArray_pochhammer_poly (0 : R) m r n

/-- Repaired scalar transition identity for $r$-Whitney numbers of the second kind
`rWhitneySecond m r`. -/
theorem rWhitneySecond_pochhammer (m r : R) (n : ℕ) (x : R) :
    x ^ n =
      ∑ k ∈ Finset.range (n + 1), rWhitneySecond m r n k * degenerateDescFactorial m (x - r) k := by
  simpa [rWhitneySecond_def, neg_zero, degenerateDescFactorial_zero_left, sub_zero] using
    gkpUnitArray_pochhammer_eval (0 : R) m r n x

/-- Polynomial transition identity for Randrianirina's generalized Lah sequence `lambdaMR m r`. -/
theorem lambdaMR_pochhammer_poly (m r : R) (n : ℕ) :
    degenerateDescPochhammer R (-m) n =
      ∑ k ∈ Finset.range (n + 1),
        C (lambdaMR m r n k) * (degenerateDescPochhammer R 1 k).comp (X - C r) := by
  have hr : -m + r + m = r := by ring
  simpa [lambdaMR_def, hr] using gkpUnitArray_pochhammer_poly m 1 (-m + r) n

/-- Scalar transition identity for Randrianirina's generalized Lah sequence `lambdaMR m r`. -/
theorem lambdaMR_pochhammer (m r : R) (n : ℕ) (x : R) :
    degenerateDescFactorial (-m) x n =
      ∑ k ∈ Finset.range (n + 1), lambdaMR m r n k * degenerateDescFactorial 1 (x - r) k := by
  have hr : x - (-m + r) - m = x - r := by ring
  simpa [lambdaMR_def, hr] using gkpUnitArray_pochhammer_eval m 1 (-m + r) n x

/-- Polynomial transition identity for generalized Lah numbers `capLambdaMRS m r s`. -/
theorem capLambdaMRS_pochhammer_poly (m r s : R) (n : ℕ) :
    degenerateDescPochhammer R (-m) n =
      ∑ k ∈ Finset.range (n + 1),
        C (capLambdaMRS m r s n k) *
          (degenerateDescPochhammer R m k).comp (X - C (r + s + m)) := by
  simpa [capLambdaMRS_def] using gkpUnitArray_pochhammer_poly m m (r + s) n

/-- Scalar transition identity for generalized Lah numbers `capLambdaMRS m r s`. -/
theorem capLambdaMRS_pochhammer (m r s : R) (n : ℕ) (x : R) :
    degenerateDescFactorial (-m) x n =
      ∑ k ∈ Finset.range (n + 1),
        capLambdaMRS m r s n k * degenerateDescFactorial m (x - r - s - m) k := by
  have hr : x - (r + s) - m = x - r - s - m := by ring
  simpa [capLambdaMRS_def, hr] using gkpUnitArray_pochhammer_eval m m (r + s) n x

/-- Polynomial transition identity for the sequence `tauMR m r`. -/
theorem tauMR_pochhammer_poly (m r : R) (n : ℕ) :
    degenerateDescPochhammer R (-m) n =
      ∑ k ∈ Finset.range (n + 1),
        C (tauMR m r n k) * (degenerateDescPochhammer R m k).comp (X - C (m * r + m)) := by
  simpa [tauMR_def] using gkpUnitArray_pochhammer_poly m m (m * r) n

/-- Scalar transition identity for the sequence `tauMR m r`. -/
theorem tauMR_pochhammer (m r : R) (n : ℕ) (x : R) :
    degenerateDescFactorial (-m) x n =
      ∑ k ∈ Finset.range (n + 1),
        tauMR m r n k * degenerateDescFactorial m (x - m * r - m) k := by
  simpa [tauMR_def] using gkpUnitArray_pochhammer_eval m m (m * r) n x

end TransitionApplications

/-! ### 4. Inverse Transition Matrix (`inverse`) -/

section InverseTransitionMatrix

section InverseExpansions

variable {R : Type*} [CommRing R]

private lemma comp_X_sub_C_neg_cancel (s : R) :
    (X - C (-s)).comp (X - C s) = X := by
  rw [sub_comp, X_comp, C_comp, map_neg, sub_neg_eq_add, sub_add_cancel]

/-- Inverse polynomial basis expansion expressing `(degenerateDescPochhammer R a₁ n).comp
(X - C (a₀ + a₂))` in the basis `degenerateDescPochhammer R (-a₂)`. -/
theorem gkpUnitArray_inverse_poly (a₂ a₁ a₀ : R) (n : ℕ) :
    (degenerateDescPochhammer R a₁ n).comp (X - C (a₀ + a₂)) =
      ∑ k ∈ Finset.range (n + 1),
        C (gkpUnitArray (-a₁) (-a₂) (a₁ - a₀ - a₂) n k) *
          degenerateDescPochhammer R (-a₂) k := by
  have h := congrArg (fun p : R[X] ↦ p.comp (X - C (a₀ + a₂)))
    (gkpUnitArray_pochhammer_poly (-a₁) (-a₂) (a₁ - a₀ - a₂) n)
  have hs : a₁ - a₀ - a₂ + -a₁ = -(a₀ + a₂) := by ring
  rw [neg_neg, Polynomial.sum_comp] at h
  exact h.trans (Finset.sum_congr rfl fun k _ ↦ by
    rw [mul_comp, C_comp, comp_assoc, hs, comp_X_sub_C_neg_cancel, comp_X])

/-- Scalar evaluation of the inverse transition expansion. -/
theorem gkpUnitArray_inverse_eval (a₂ a₁ a₀ : R) (n : ℕ) (x : R) :
    degenerateDescFactorial a₁ (x - a₀ - a₂) n =
      ∑ k ∈ Finset.range (n + 1),
        gkpUnitArray (-a₁) (-a₂) (a₁ - a₀ - a₂) n k * degenerateDescFactorial (-a₂) x k := by
  have h := congrArg (Polynomial.eval x) (gkpUnitArray_inverse_poly a₂ a₁ a₀ n)
  rw [eval_comp, eval_sub, eval_X, eval_C, eval_degenerateDescPochhammer, ← sub_sub,
    eval_finsetSum] at h
  exact h.trans (Finset.sum_congr rfl fun k _ ↦ by
    rw [eval_mul, eval_C, eval_degenerateDescPochhammer])

end InverseExpansions

/-- Basis coordinate of `(degenerateDescPochhammer R a₁ n).comp (X - C (a₀ + a₂))` in
`ascPochGenPolyBasis R a₂` is `gkpUnitArray (-a₁) (-a₂) (a₁ - a₀ - a₂) n k`. -/
theorem ascPochGenPolyBasis_repr_descPochGenShifted (R : Type*) [CommRing R] (a₂ a₁ a₀ : R)
    (n k : ℕ) :
    (ascPochGenPolyBasis R a₂).repr ((degenerateDescPochhammer R a₁ n).comp (X - C (a₀ + a₂))) k =
      gkpUnitArray (-a₁) (-a₂) (a₁ - a₀ - a₂) n k := by
  have hexp : (degenerateDescPochhammer R a₁ n).comp (X - C (a₀ + a₂)) =
      ∑ j ∈ Finset.range (n + 1),
        C (gkpUnitArray (-a₁) (-a₂) (a₁ - a₀ - a₂) n j) * ascPochGenPolyBasis R a₂ j := by
    simp only [ascPochGenPolyBasis_apply]
    exact gkpUnitArray_inverse_poly a₂ a₁ a₀ n
  rw [hexp, repr_sum_C_mul_basis]
  split_ifs with hkn
  · rfl
  · exact ((gkpUnitArray_isTriangularRec (-a₁) (-a₂) (a₁ - a₀ - a₂)).1.2 n k (by omega)).symm

section InverseOrthogonality

variable {R : Type*} [CommRing R]

/-- Left orthogonality of `F = gkpUnitArray a₂ a₁ a₀` and
`H = gkpUnitArray (-a₁) (-a₂) (a₁ - a₀ - a₂)` over `Finset.range (n + 1)`. -/
theorem inverse_orthog_left_range (a₂ a₁ a₀ : R) (n m : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
        gkpUnitArray a₂ a₁ a₀ n j * gkpUnitArray (-a₁) (-a₂) (a₁ - a₀ - a₂) j m =
      if n = m then 1 else 0 := by
  have hinv : gkpUnitArray (-a₁) (-a₂) (a₁ - a₀ - a₂) =
      Combinatorics.generalizedStirling a₁ (-a₂) (-(a₀ + a₂)) := by
    rw [gkpUnitArray_eq_generalizedStirling, neg_neg]
    congr 1; ring
  rw [gkpUnitArray_eq_generalizedStirling, hinv]
  exact Combinatorics.generalizedStirling_mul_inv (-a₂) a₁ (a₀ + a₂) n m

/-- Right orthogonality of `F = gkpUnitArray a₂ a₁ a₀` and
`H = gkpUnitArray (-a₁) (-a₂) (a₁ - a₀ - a₂)` over `Finset.range (n + 1)`. -/
theorem inverse_orthog_right_range (a₂ a₁ a₀ : R) (n m : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
        gkpUnitArray (-a₁) (-a₂) (a₁ - a₀ - a₂) n j * gkpUnitArray a₂ a₁ a₀ j m =
      if n = m then 1 else 0 := by
  have ha0 : -a₂ - (a₁ - a₀ - a₂) - -a₁ = a₀ := by ring
  simpa [neg_neg, ha0] using inverse_orthog_left_range (-a₁) (-a₂) (a₁ - a₀ - a₂) n m

private lemma sum_Icc_eq_sum_range_of_upper_zero {A B : ℕ → ℕ → R}
    (hB : ∀ j m, j < m → B j m = 0) (n m : ℕ) :
    ∑ j ∈ Finset.Icc m n, A n j * B j m = ∑ j ∈ Finset.range (n + 1), A n j * B j m := by
  rcases lt_or_ge n m with hnm | hmn
  · rw [Finset.Icc_eq_empty_of_lt hnm, Finset.sum_empty]
    exact (Finset.sum_eq_zero fun j hj ↦ by
      rw [hB j m (lt_of_lt_of_le (Finset.mem_range.mp hj) hnm), mul_zero]).symm
  · refine Finset.sum_subset (fun j hj ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Finset.mem_Icc.mp hj).2)) fun j hj1 hj2 ↦ ?_
    rw [Finset.mem_range] at hj1
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj2
    rw [hB j m (by omega), mul_zero]

/-- Left matrix-inverse orthogonality over `Finset.Icc m n`. -/
theorem inverse_orthog_left (a₂ a₁ a₀ : R) (n m : ℕ) :
    ∑ j ∈ Finset.Icc m n,
        gkpUnitArray a₂ a₁ a₀ n j * gkpUnitArray (-a₁) (-a₂) (a₁ - a₀ - a₂) j m =
      if n = m then 1 else 0 := by
  rw [sum_Icc_eq_sum_range_of_upper_zero
    (gkpUnitArray_isTriangularRec (-a₁) (-a₂) (a₁ - a₀ - a₂)).1.2]
  exact inverse_orthog_left_range a₂ a₁ a₀ n m

/-- Right matrix-inverse orthogonality over `Finset.Icc m n`. -/
theorem inverse_orthog_right (a₂ a₁ a₀ : R) (n m : ℕ) :
    ∑ j ∈ Finset.Icc m n,
        gkpUnitArray (-a₁) (-a₂) (a₁ - a₀ - a₂) n j * gkpUnitArray a₂ a₁ a₀ j m =
      if n = m then 1 else 0 := by
  rw [sum_Icc_eq_sum_range_of_upper_zero (gkpUnitArray_isTriangularRec a₂ a₁ a₀).1.2]
  exact inverse_orthog_right_range a₂ a₁ a₀ n m

private lemma triangular_inversion_imp {M : Type*} [AddCommGroup M] [Module R M]
    {A B : ℕ → ℕ → R} (hA : ∀ k j, k < j → A k j = 0)
    (hBA : ∀ n j, ∑ k ∈ Finset.range (n + 1), B n k * A k j = if n = j then 1 else 0)
    {f g : ℕ → M} (hg : ∀ n, g n = ∑ k ∈ Finset.range (n + 1), A n k • f k) (n : ℕ) :
    f n = ∑ k ∈ Finset.range (n + 1), B n k • g k := by
  symm
  calc
    ∑ k ∈ Finset.range (n + 1), B n k • g k
        = ∑ k ∈ Finset.range (n + 1), B n k • ∑ j ∈ Finset.range (n + 1), A k j • f j := by
          refine Finset.sum_congr rfl fun k hk ↦ congrArg (B n k • ·) ?_
          rw [hg k]
          refine Finset.sum_subset
            (Finset.range_mono (by have := Finset.mem_range.mp hk; omega)) fun j _ hj ↦ ?_
          rw [hA k j (by simp only [Finset.mem_range, not_lt] at hj; omega), zero_smul]
    _ = ∑ j ∈ Finset.range (n + 1), (∑ k ∈ Finset.range (n + 1), B n k * A k j) • f j := by
        simp_rw [Finset.smul_sum, smul_smul, Finset.sum_smul]; exact Finset.sum_comm
    _ = ∑ j ∈ Finset.range (n + 1), (if n = j then (1 : R) else 0) • f j := by simp_rw [hBA]
    _ = f n := by
        simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_range,
          Nat.lt_succ_self, ite_true]

/-- Bidirectional linear inversion between `F = gkpUnitArray a₂ a₁ a₀` and
`H = gkpUnitArray (-a₁) (-a₂) (a₁ - a₀ - a₂)` over any `R`-module `M`. -/
theorem gkpUnitArray_inversion_iff {M : Type*} [AddCommGroup M] [Module R M]
    (a₂ a₁ a₀ : R) (f g : ℕ → M) :
    (∀ n, g n = ∑ k ∈ Finset.range (n + 1), gkpUnitArray a₂ a₁ a₀ n k • f k) ↔
      (∀ n, f n =
        ∑ k ∈ Finset.range (n + 1),
          gkpUnitArray (-a₁) (-a₂) (a₁ - a₀ - a₂) n k • g k) :=
  ⟨triangular_inversion_imp (gkpUnitArray_isTriangularRec a₂ a₁ a₀).1.2
      (inverse_orthog_right_range a₂ a₁ a₀),
    triangular_inversion_imp (gkpUnitArray_isTriangularRec (-a₁) (-a₂) (a₁ - a₀ - a₂)).1.2
      (inverse_orthog_left_range a₂ a₁ a₀)⟩

private lemma triangular_mul_assoc {A B C : ℕ → ℕ → R} (hB : ∀ n j, n < j → B n j = 0)
    (k m : ℕ) :
    ∑ n ∈ Finset.range (k + 1), A k n * (∑ j ∈ Finset.range (n + 1), B n j * C j m) =
      ∑ j ∈ Finset.range (k + 1), (∑ n ∈ Finset.range (k + 1), A k n * B n j) * C j m := by
  calc
    ∑ n ∈ Finset.range (k + 1), A k n * (∑ j ∈ Finset.range (n + 1), B n j * C j m)
        = ∑ n ∈ Finset.range (k + 1), A k n * (∑ j ∈ Finset.range (k + 1), B n j * C j m) := by
          refine Finset.sum_congr rfl fun n hn ↦ congrArg (A k n * ·) ?_
          refine Finset.sum_subset
            (Finset.range_mono (by have := Finset.mem_range.mp hn; omega)) fun j _ hj ↦ ?_
          rw [hB n j (by simp only [Finset.mem_range, not_lt] at hj; omega), zero_mul]
    _ = ∑ j ∈ Finset.range (k + 1), (∑ n ∈ Finset.range (k + 1), A k n * B n j) * C j m := by
        simp_rw [Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm

/-- Any triangular array `H'` that is a left inverse of `F = gkpUnitArray a₂ a₁ a₀` equals
`gkpUnitArray (-a₁) (-a₂) (a₁ - a₀ - a₂)`. -/
theorem inverse_eq_of_orthog_left {a₂ a₁ a₀ : R} {H' : ℕ → ℕ → R} (hInit : IsTriangularInit H')
    (hL : ∀ n m, ∑ j ∈ Finset.Icc m n, gkpUnitArray a₂ a₁ a₀ n j * H' j m =
      if n = m then 1 else 0) (k m : ℕ) :
    H' k m = gkpUnitArray (-a₁) (-a₂) (a₁ - a₀ - a₂) k m := by
  have h := triangular_inversion_imp (gkpUnitArray_isTriangularRec a₂ a₁ a₀).1.2
    (inverse_orthog_right_range a₂ a₁ a₀)
    (f := fun n ↦ H' n m) (g := fun n ↦ if n = m then (1 : R) else 0)
    (fun n ↦ by
      simp only [smul_eq_mul, ← sum_Icc_eq_sum_range_of_upper_zero hInit.2 n m, hL n m]) k
  rcases lt_or_ge k m with hkm | hmk
  · rw [hInit.2 k m hkm, (gkpUnitArray_isTriangularRec (-a₁) (-a₂) (a₁ - a₀ - a₂)).1.2 k m hkm]
  · simpa [smul_eq_mul, Nat.lt_succ_of_le hmk] using h

/-- Any triangular array `H'` that is a right inverse of `F = gkpUnitArray a₂ a₁ a₀` equals
`gkpUnitArray (-a₁) (-a₂) (a₁ - a₀ - a₂)`. -/
theorem inverse_eq_of_orthog_right {a₂ a₁ a₀ : R} {H' : ℕ → ℕ → R} (hInit : IsTriangularInit H')
    (hR : ∀ n m, ∑ j ∈ Finset.Icc m n, H' n j * gkpUnitArray a₂ a₁ a₀ j m =
      if n = m then 1 else 0) (k m : ℕ) :
    H' k m = gkpUnitArray (-a₁) (-a₂) (a₁ - a₀ - a₂) k m := by
  rcases lt_or_ge k m with hkm | hmk
  · rw [hInit.2 k m hkm, (gkpUnitArray_isTriangularRec (-a₁) (-a₂) (a₁ - a₀ - a₂)).1.2 k m hkm]
  · have hassoc := triangular_mul_assoc (A := H') (B := gkpUnitArray a₂ a₁ a₀)
      (C := gkpUnitArray (-a₁) (-a₂) (a₁ - a₀ - a₂))
      (gkpUnitArray_isTriangularRec a₂ a₁ a₀).1.2 k m
    simp_rw [inverse_orthog_left_range a₂ a₁ a₀,
      ← sum_Icc_eq_sum_range_of_upper_zero (gkpUnitArray_isTriangularRec a₂ a₁ a₀).1.2,
        hR] at hassoc
    simpa [Nat.lt_succ_of_le hmk] using hassoc

/-- Uniqueness characterization of the inverse transition matrix: a triangular array `H'` with
`IsTriangularInit H'` satisfies two-sided matrix-inverse orthogonality with `gkpUnitArray a₂ a₁ a₀`
if and only if `H'` satisfies the inverse GKP recurrence. -/
theorem inverse_unique_iff {a₂ a₁ a₀ : R} {H' : ℕ → ℕ → R} (hInit : IsTriangularInit H') :
    ((∀ n m, ∑ j ∈ Finset.Icc m n, gkpUnitArray a₂ a₁ a₀ n j * H' j m =
        if n = m then 1 else 0) ∧
      (∀ n m, ∑ j ∈ Finset.Icc m n, H' n j * gkpUnitArray a₂ a₁ a₀ j m =
        if n = m then 1 else 0)) ↔
      IsTriangularRec (gkpCoeff (-a₁) (-a₂) (a₁ - a₀ - a₂)) (fun _ _ ↦ 1) H' := by
  constructor
  · rintro ⟨hL, _⟩
    have heq : H' = gkpUnitArray (-a₁) (-a₂) (a₁ - a₀ - a₂) :=
      funext₂ fun k m ↦ inverse_eq_of_orthog_left hInit hL k m
    rw [heq]
    exact gkpUnitArray_isTriangularRec (-a₁) (-a₂) (a₁ - a₀ - a₂)
  · intro hrec
    have heq : H' = gkpUnitArray (-a₁) (-a₂) (a₁ - a₀ - a₂) := funext₂ fun k m ↦ by
      rw [eq_triangularArray_of_rec hrec k m, ← gkpUnitArray_apply]
    rw [heq]
    exact ⟨inverse_orthog_left a₂ a₁ a₀, inverse_orthog_right a₂ a₁ a₀⟩

/-- Polynomial-expansion uniqueness characterization for the inverse transition matrix. -/
theorem inverse_poly_iff {a₂ a₁ a₀ : R} {H' : ℕ → ℕ → R} (hInit : IsTriangularInit H') :
    (∀ n, (degenerateDescPochhammer R a₁ n).comp (X - C (a₀ + a₂)) =
        ∑ k ∈ Finset.range (n + 1), C (H' n k) * degenerateDescPochhammer R (-a₂) k) ↔
      IsTriangularRec (gkpCoeff (-a₁) (-a₂) (a₁ - a₀ - a₂)) (fun _ _ ↦ 1) H' := by
  rw [isTriangularRec_gkpUnit_iff, and_iff_right hInit, theopass_poly hInit]
  have hs : a₁ - a₀ - a₂ + -a₁ = -(a₀ + a₂) := by ring
  constructor
  · intro hexp n
    have h := congrArg (fun p : R[X] ↦ p.comp (X - C (-(a₀ + a₂)))) (hexp n)
    have hcomp : (X - C (a₀ + a₂)).comp (X - C (-(a₀ + a₂))) = X := by
      simpa [neg_neg] using comp_X_sub_C_neg_cancel (-(a₀ + a₂))
    rw [comp_assoc, hcomp, comp_X, Polynomial.sum_comp] at h
    rw [neg_neg]
    exact h.trans (Finset.sum_congr rfl fun k _ ↦ by rw [mul_comp, C_comp, hs])
  · intro hexp n
    have h := congrArg (fun p : R[X] ↦ p.comp (X - C (a₀ + a₂))) (hexp n)
    rw [neg_neg, Polynomial.sum_comp] at h
    exact h.trans (Finset.sum_congr rfl fun k _ ↦ by
      rw [mul_comp, C_comp, comp_assoc, hs, comp_X_sub_C_neg_cancel, comp_X])

end InverseOrthogonality

end InverseTransitionMatrix

/-! ### 5. Counterexample and Concrete Non-Vacuity Witnesses -/

section ConcreteChecks

/-- Counterexample showing that taking the product upper bound $n - k$ in the printed formula
for $x^n$ in terms of $r$-Whitney numbers of the second kind fails at $n = 4, m = 1, r = 0, x = 2$
(`16 ≠ 14`), whereas the repaired identity `rWhitneySecond_pochhammer` holds. -/
theorem rWhitneySecond_equamezo2_counterexample :
    (2 : ℤ) ^ 4 ≠
      ∑ k ∈ Finset.range 5,
        rWhitneySecond (1 : ℤ) 0 4 k *
          ∏ i ∈ Finset.range (4 - k + 1), ((2 : ℤ) - 0 - (i : ℤ) * 1) := by
  simp [rWhitneySecond_apply, gkpUnitArray_apply, gkpCoeff_apply, Finset.sum_range_succ,
    Finset.prod_range_succ]

/-- Concrete non-vacuity witness on `ℤ` for `(a₂, a₁, a₀) = (3, 5, 2)`, jointly witnessing
`IsTriangularRec`, nontrivial array entries, `theopass_poly`, `theopass_eval`,
`inverse_unique_iff`, `inverse_poly_iff`, and two-sided matrix-inverse orthogonality of
`F = gkpUnitArray 3 5 2` and `H = gkpUnitArray (-5) (-3) 0`. -/
theorem gkpUnitArray_inverse_witness_3_5_2 :
    IsTriangularRec (gkpCoeff (3 : ℤ) 5 2) (fun _ _ ↦ 1) (gkpUnitArray (3 : ℤ) 5 2) ∧
      IsTriangularRec (gkpCoeff (-5 : ℤ) (-3 : ℤ) 0) (fun _ _ ↦ 1)
        (gkpUnitArray (-5 : ℤ) (-3 : ℤ) 0) ∧
      gkpUnitArray (3 : ℤ) 5 2 3 1 = 328 ∧
      gkpUnitArray (-5 : ℤ) (-3 : ℤ) 0 3 1 = 374 ∧
      (descPochGenShiftedBasis ℤ (2 + 3 : ℤ) 5).repr (degenerateDescPochhammer ℤ (-3 : ℤ) 3) 1 =
        328 ∧
      (∀ n (x : ℤ), degenerateDescFactorial (-3 : ℤ) x n =
        ∑ k ∈ Finset.range (n + 1),
          gkpUnitArray (3 : ℤ) 5 2 n k * degenerateDescFactorial (5 : ℤ) (x - 2 - 3) k) ∧
      (∀ n, (degenerateDescPochhammer ℤ (5 : ℤ) n).comp (X - C (2 + 3)) =
        ∑ k ∈ Finset.range (n + 1),
          C (gkpUnitArray (-5 : ℤ) (-3 : ℤ) 0 n k) * degenerateDescPochhammer ℤ (-3 : ℤ) k) ∧
      (∑ j ∈ Finset.Icc 1 3,
        gkpUnitArray (3 : ℤ) 5 2 3 j * gkpUnitArray (-5 : ℤ) (-3 : ℤ) 0 j 1 = 0) ∧
      (∑ j ∈ Finset.Icc 3 3,
        gkpUnitArray (3 : ℤ) 5 2 3 j * gkpUnitArray (-5 : ℤ) (-3 : ℤ) 0 j 3 = 1) ∧
      (∑ j ∈ Finset.Icc 1 3,
        gkpUnitArray (-5 : ℤ) (-3 : ℤ) 0 3 j * gkpUnitArray (3 : ℤ) 5 2 j 1 = 0) := by
  have hF : IsTriangularRec (gkpCoeff (3 : ℤ) 5 2) (fun _ _ ↦ 1) (gkpUnitArray (3 : ℤ) 5 2) :=
    gkpUnitArray_isTriangularRec 3 5 2
  have hH : IsTriangularRec (gkpCoeff (-5 : ℤ) (-3 : ℤ) (5 - 2 - 3)) (fun _ _ ↦ 1)
      (gkpUnitArray (-5 : ℤ) (-3 : ℤ) (5 - 2 - 3)) :=
    gkpUnitArray_isTriangularRec (-5) (-3) (5 - 2 - 3)
  have hH0 : gkpUnitArray (-5 : ℤ) (-3 : ℤ) (5 - 2 - 3) = gkpUnitArray (-5 : ℤ) (-3 : ℤ) 0 := by
    norm_num
  have h31 : gkpUnitArray (3 : ℤ) 5 2 3 1 = 328 := by simp [gkpUnitArray_apply, gkpCoeff_apply]
  refine ⟨hF, ?_, h31, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hH0] using hH
  · simp [gkpUnitArray_apply, gkpCoeff_apply]
  · rw [descPochGenShiftedBasis_repr_ascPochGenPoly, h31]
  · exact (theopass_eval hF.1).mp ((isTriangularRec_gkpUnit_iff (R := ℤ)).mp hF).2
  · have hpoly := (inverse_poly_iff (a₂ := (3 : ℤ)) (a₁ := 5) (a₀ := 2) hH.1).mpr hH
    simpa [hH0] using hpoly
  · simpa using inverse_orthog_left (3 : ℤ) 5 2 3 1
  · simp
  · simpa using inverse_orthog_right (3 : ℤ) 5 2 3 1

end ConcreteChecks

end Papers.arxiv_2511_18351
