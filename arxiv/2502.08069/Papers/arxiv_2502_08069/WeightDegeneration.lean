module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Da Silva, Emma Naguit, Jenna
   Rajchgot, "A note on toric ideals of graphs and Knutson-Miller-Yong decompositions",
   arXiv:2502.08069, https://arxiv.org/abs/2502.08069, DOI:
   https://doi.org/10.1142/s0219498828500727. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import TauCeti.RingTheory.MvPolynomial.Groebner.Basic
public import TauCeti.RingTheory.MvPolynomial.Initial.Ideal

/-!
# Weight Degenerations, Initial `y`-Forms, and `y`-Compatible Monomial Orders

This module formalizes the foundational weight-degeneration machinery from Section 1 of
`Arxiv_Manuscript.tex` (`arXiv:2502.08069`), inside
`namespace Papers.«arxiv-2502.08069»`:

1. **Initial `y`-forms, `y`-degree, `y`-leading coefficients, and `y`-initial ideals**:
   - `yWeight`, `yDegree`, `yInitForm`, `yLeadingCoeff`, `exists_yDegree_eq_zero_add_mul_X`,
     `exists_rename_eq_of_yDegree_eq_zero`, and `yInitIdeal`.
   - Basic API: evaluation at `X y = 1` (`aeval_one_self_yInitForm`), multiplicativity over
     rings without zero divisors (`yDegree_mul`, `yLeadingCoeff_mul`, `yInitForm_mul`), and
     membership/ideal monotonicity for `yInitIdeal`.
2. **`y`-compatible monomial orders and Gröbner bases of `y`-initial ideals**:
   - `IsYCompatible`, `isYCompatible_iff_leadingTerm_yInitForm`, weight refinement compatibility
     (`isYCompatible_weightRefinement`, `IsYCompatible.weightRefinement_le_iff`,
     `IsYCompatible.isGroebnerBasis_weightRefinement_iff`).
   - Over a field, for any `y`-compatible Gröbner basis `G` of `I`, `{yInitForm y g | g ∈ G}` is
     a Gröbner basis of `yInitIdeal y I` (`IsYCompatible.isGroebnerBasis_yInitIdeal`) and
     generates `yInitIdeal y I` (`IsYCompatible.yInitIdeal_eq_span`).

## Main declarations

* `yWeight`, `yDegree`, `yInitForm`, `yLeadingCoeff`, `exists_yDegree_eq_zero_add_mul_X`,
  `exists_rename_eq_of_yDegree_eq_zero`.
* `yInitIdeal`.
* `IsYCompatible`, `isYCompatible_iff_leadingTerm_yInitForm`,
  `IsYCompatible.isGroebnerBasis_yInitIdeal`, `IsYCompatible.yInitIdeal_eq_span`.

## Source correspondence

Corresponds to `Arxiv_Manuscript.tex` (`arXiv:2502.08069`),
lines 582–587:
* Section 1 preamble (lines 582–583): `yWeight`, `yDegree`, `yInitForm`, `yLeadingCoeff`,
  `yInitIdeal`, `IsYCompatible`, `isYCompatible_iff_leadingTerm_yInitForm`.
* `\label{def:KMYD}` (lines 584–587, `in_y(I)` Gröbner basis assertion of KMY Theorem 2.1):
  `IsYCompatible.isGroebnerBasis_yInitIdeal`, `IsYCompatible.yInitIdeal_eq_span`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2502_08069

open MvPolynomial
open scoped MonomialOrder

variable {σ R : Type*}

/-! ### 1. Initial `y`-forms, `y`-degree, and `y`-leading coefficients -/

/-- The weight vector assigning weight `1` to `y` and `0` to all other variables. -/
noncomputable def yWeight (y : σ) : σ → ℕ :=
  fun i ↦ by classical exact if i = y then 1 else 0

theorem yWeight_def (y : σ) :
    yWeight y = fun i ↦ @ite ℕ (i = y) (Classical.propDecidable (i = y)) 1 0 := by
  rfl

@[simp]
theorem yWeight_self (y : σ) : yWeight y y = 1 := by
  simp [yWeight_def]

@[simp]
theorem yWeight_of_ne {y i : σ} (h : i ≠ y) : yWeight y i = 0 := by
  simp [yWeight_def, h]

private lemma yWeight_eq_piSingle [DecidableEq σ] (y : σ) : yWeight y = Pi.single y 1 := by
  ext i
  by_cases h : i = y <;> simp [h]

@[simp]
theorem weight_yWeight (y : σ) (d : σ →₀ ℕ) : Finsupp.weight (yWeight y) d = d y := by
  classical
  rw [yWeight_eq_piSingle, Finsupp.weight_single_one_apply]

section CommSemiring

variable [CommSemiring R]

/-- The `y`-degree of a polynomial `f`, i.e., its weighted total degree with respect to
`yWeight y`. -/
noncomputable def yDegree (y : σ) (f : MvPolynomial σ R) : ℕ :=
  f.weightedTotalDegree (yWeight y)

theorem yDegree_def (y : σ) (f : MvPolynomial σ R) :
    yDegree y f = f.weightedTotalDegree (yWeight y) := by
  rfl

@[simp]
theorem yDegree_zero (y : σ) : yDegree y (0 : MvPolynomial σ R) = 0 := by
  rw [yDegree_def, weightedTotalDegree_zero]
  rfl

@[simp]
theorem yDegree_C (y : σ) (r : R) : yDegree y (C r : MvPolynomial σ R) = 0 := by
  rw [yDegree_def]
  exact isWeightedHomogeneous_zero_iff_weightedTotalDegree_eq_zero.mp
    (isWeightedHomogeneous_C (yWeight y) r)

@[simp]
theorem yDegree_one (y : σ) : yDegree y (1 : MvPolynomial σ R) = 0 := by
  simpa only [map_one] using yDegree_C (R := R) y 1

/-- The `y`-degree of `f` equals `f.degreeOf y`. -/
theorem yDegree_eq_degreeOf (y : σ) (f : MvPolynomial σ R) : yDegree y f = f.degreeOf y := by
  classical
  rw [yDegree_def, yWeight_eq_piSingle, weightedTotalDegree_piSingle]

@[simp]
theorem yDegree_X_self [Nontrivial R] (y : σ) :
    yDegree y (X y : MvPolynomial σ R) = 1 := by
  rw [yDegree_eq_degreeOf, degreeOf_X_self]

@[simp]
theorem yDegree_X_of_ne {y i : σ} (h : i ≠ y) :
    yDegree y (X i : MvPolynomial σ R) = 0 := by
  rw [yDegree_eq_degreeOf, degreeOf_X_of_ne h.symm]

/-- Any exponent in the support of `f` has `y`-exponent at most `yDegree y f`. -/
theorem le_yDegree {y : σ} {f : MvPolynomial σ R} {d : σ →₀ ℕ} (hd : d ∈ f.support) :
    d y ≤ yDegree y f := by
  simpa only [weight_yWeight, yDegree_def] using le_weightedTotalDegree (yWeight y) hd

theorem yDegree_eq_zero_iff (y : σ) (f : MvPolynomial σ R) :
    yDegree y f = 0 ↔ ∀ d ∈ f.support, d y = 0 := by
  refine ⟨fun h d hd ↦ Nat.eq_zero_of_le_zero (h ▸ le_yDegree hd), fun h ↦ ?_⟩
  rw [yDegree_def, weightedTotalDegree]
  exact Nat.eq_zero_of_le_zero (Finset.sup_le fun d hd ↦ by simpa [weight_yWeight] using h d hd)

theorem yDegree_eq_zero_iff_notMem_vars (y : σ) (f : MvPolynomial σ R) :
    yDegree y f = 0 ↔ y ∉ f.vars := by
  classical
  rw [yDegree_eq_zero_iff]
  simp only [mem_vars_iff_mem_support, not_exists, not_and, Finsupp.mem_support_iff, not_not]

/-- The initial `y`-form of `f`: the sum of all terms of `f` having maximal `y`-exponent. -/
noncomputable def yInitForm (y : σ) (f : MvPolynomial σ R) : MvPolynomial σ R :=
  weightInitialForm (yWeight y) f

theorem yInitForm_def (y : σ) (f : MvPolynomial σ R) :
    yInitForm y f = weightInitialForm (yWeight y) f := by
  rfl

theorem coeff_yInitForm (y : σ) (f : MvPolynomial σ R) (d : σ →₀ ℕ) :
    (yInitForm y f).coeff d = if d y = yDegree y f then f.coeff d else 0 := by
  rw [yInitForm_def, yDegree_def, coeff_weightInitialForm, weight_yWeight]

theorem support_yInitForm (y : σ) (f : MvPolynomial σ R) :
    (yInitForm y f).support = {d ∈ f.support | d y = yDegree y f} := by
  rw [yInitForm_def, yDegree_def, support_weightInitialForm]
  simp only [weight_yWeight]

theorem support_yInitForm_subset (y : σ) (f : MvPolynomial σ R) :
    (yInitForm y f).support ⊆ f.support :=
  support_weightInitialForm_subset (yWeight y) f

@[simp]
theorem yInitForm_zero (y : σ) : yInitForm y (0 : MvPolynomial σ R) = 0 :=
  weightInitialForm_zero (yWeight y)

@[simp]
theorem yInitForm_eq_zero_iff (y : σ) (f : MvPolynomial σ R) :
    yInitForm y f = 0 ↔ f = 0 :=
  weightInitialForm_eq_zero_iff (yWeight y) f

@[simp]
theorem yInitForm_yInitForm (y : σ) (f : MvPolynomial σ R) :
    yInitForm y (yInitForm y f) = yInitForm y f :=
  weightInitialForm_weightInitialForm (yWeight y) f

@[simp]
theorem yDegree_yInitForm (y : σ) (f : MvPolynomial σ R) :
    yDegree y (yInitForm y f) = yDegree y f :=
  weightedTotalDegree_weightInitialForm (yWeight y) f

@[simp]
theorem yInitForm_C (y : σ) (r : R) : yInitForm y (C r : MvPolynomial σ R) = C r :=
  weightInitialForm_C (yWeight y) r

@[simp]
theorem yInitForm_one (y : σ) : yInitForm y (1 : MvPolynomial σ R) = 1 :=
  weightInitialForm_one (yWeight y)

@[simp]
theorem yInitForm_X (y i : σ) : yInitForm y (X i : MvPolynomial σ R) = X i :=
  weightInitialForm_X (yWeight y) i

@[simp]
theorem yInitForm_monomial (y : σ) (d : σ →₀ ℕ) (r : R) :
    yInitForm y (monomial d r) = monomial d r :=
  weightInitialForm_monomial (yWeight y) d r

@[simp]
theorem yInitForm_mul [NoZeroDivisors R] (y : σ) (f g : MvPolynomial σ R) :
    yInitForm y (f * g) = yInitForm y f * yInitForm y g :=
  weightInitialForm_mul (yWeight y) f g

/-- The initial `y`-form of `f` is weighted homogeneous of weight `yDegree y f` with respect to
`yWeight y`. -/
theorem isWeightedHomogeneous_yInitForm (y : σ) (f : MvPolynomial σ R) :
    (yInitForm y f).IsWeightedHomogeneous (yWeight y) (yDegree y f) :=
  isWeightedHomogeneous_weightInitialForm (yWeight y) f

/-- A polynomial of `y`-degree `0` equals its own initial `y`-form. -/
theorem yInitForm_eq_self_of_yDegree_eq_zero {y : σ} {f : MvPolynomial σ R}
    (hf : yDegree y f = 0) : yInitForm y f = f := by
  have hhom : f.IsWeightedHomogeneous (yWeight y) 0 := fun d hd ↦ by
    simpa [weight_yWeight] using (yDegree_eq_zero_iff y f).mp hf d (mem_support_iff.mpr hd)
  exact hhom.weightInitialForm (yWeight y)

/-- The `y`-leading coefficient polynomial of `f`, i.e., the polynomial not involving `y`
obtained by dividing `yInitForm y f` by `X y ^ yDegree y f`. -/
noncomputable def yLeadingCoeff (y : σ) (f : MvPolynomial σ R) : MvPolynomial σ R := by
  classical
  exact ((yInitForm y f).support.image fun d ↦ d.erase y).sum fun d ↦
    monomial d ((yInitForm y f).coeff (d + Finsupp.single y (yDegree y f)))

theorem yLeadingCoeff_def (y : σ) (f : MvPolynomial σ R) :
    yLeadingCoeff y f =
      let _ := Classical.decEq σ
      ((yInitForm y f).support.image fun d ↦ d.erase y).sum fun d ↦
        monomial d ((yInitForm y f).coeff (d + Finsupp.single y (yDegree y f))) := by
  classical
  rfl

@[simp]
theorem coeff_yLeadingCoeff (y : σ) (f : MvPolynomial σ R) (d : σ →₀ ℕ) :
    (yLeadingCoeff y f).coeff d =
      if d y = 0 then (yInitForm y f).coeff (d + Finsupp.single y (yDegree y f)) else 0 := by
  classical
  rw [yLeadingCoeff_def]
  simp only [coeff_sum, coeff_monomial]
  by_cases hd0 : d y = 0
  · rw [ite_eq_left hd0]
    by_cases hmem : d ∈ ((yInitForm y f).support.image fun a ↦ a.erase y)
    · rw [Finset.sum_eq_single d]
      · simp
      · intro b _ hbd; exact ite_eq_right hbd
      · intro hnot; exact (hnot hmem).elim
    · rw [Finset.sum_eq_zero]
      · symm
        by_contra hne
        have hsupp : d + Finsupp.single y (yDegree y f) ∈ (yInitForm y f).support :=
          mem_support_iff.mpr hne
        refine hmem (Finset.mem_image.mpr ⟨d + Finsupp.single y (yDegree y f), hsupp, ?_⟩)
        ext i
        by_cases hi : i = y
        · subst hi; simp [hd0]
        · simp [Finsupp.erase_ne hi]
      · intro b _
        split_ifs with hbd
        · exfalso; exact hmem (hbd ▸ ‹_›)
        · rfl
  · rw [ite_eq_right hd0]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hb
    split_ifs with hba
    · exfalso; apply hd0; rw [← hba]; simp
    · rfl

theorem coeff_yLeadingCoeff_of_eq_zero {y : σ} {f : MvPolynomial σ R} {d : σ →₀ ℕ}
    (hd : d y = 0) :
    (yLeadingCoeff y f).coeff d = f.coeff (d + Finsupp.single y (yDegree y f)) := by
  rw [coeff_yLeadingCoeff, ite_eq_left hd, coeff_yInitForm, Finsupp.add_apply, hd,
    Finsupp.single_eq_same, zero_add, ite_eq_left rfl]

/-- The `y`-leading coefficient polynomial does not involve `y`. -/
theorem yDegree_yLeadingCoeff_eq_zero (y : σ) (f : MvPolynomial σ R) :
    yDegree y (yLeadingCoeff y f) = 0 := by
  rw [yDegree_eq_zero_iff]
  intro d hd
  rw [mem_support_iff, coeff_yLeadingCoeff] at hd
  by_contra hne
  exact hd (ite_eq_right hne)

/-- Factorization of the initial `y`-form as `X y ^ yDegree y f * yLeadingCoeff y f`. -/
theorem yInitForm_eq_X_pow_mul_yLeadingCoeff (y : σ) (f : MvPolynomial σ R) :
    yInitForm y f = X y ^ yDegree y f * yLeadingCoeff y f := by
  classical
  ext d
  rw [X_pow_eq_monomial, coeff_monomial_mul']
  by_cases hdy : d y = yDegree y f
  · have hle : Finsupp.single y (yDegree y f) ≤ d :=
      Finsupp.single_le_iff.mpr hdy.ge
    rw [ite_eq_left hle, one_mul, coeff_yLeadingCoeff, ite_eq_left (by simp [hdy])]
    have heq : d - Finsupp.single y (yDegree y f) + Finsupp.single y (yDegree y f) = d :=
      tsub_add_cancel_of_le hle
    rw [heq]
  · have hz : (yInitForm y f).coeff d = 0 := by
      rw [coeff_yInitForm, ite_eq_right hdy]
    rw [hz]
    symm
    split_ifs with hle
    · rw [one_mul, coeff_yLeadingCoeff, ite_eq_right]
      have hle' : yDegree y f ≤ d y := Finsupp.single_le_iff.mp hle
      simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same]
      omega
    · rfl

/-- Factorization of the initial `y`-form as `yLeadingCoeff y f * X y ^ yDegree y f`. -/
theorem yInitForm_eq_yLeadingCoeff_mul_X_pow (y : σ) (f : MvPolynomial σ R) :
    yInitForm y f = yLeadingCoeff y f * X y ^ yDegree y f := by
  rw [mul_comm, yInitForm_eq_X_pow_mul_yLeadingCoeff]

@[simp]
theorem yLeadingCoeff_zero (y : σ) : yLeadingCoeff y (0 : MvPolynomial σ R) = 0 := by
  ext d; simp [coeff_yLeadingCoeff]

@[simp]
theorem yLeadingCoeff_eq_zero_iff (y : σ) (f : MvPolynomial σ R) :
    yLeadingCoeff y f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rw [← yInitForm_eq_zero_iff y, yInitForm_eq_X_pow_mul_yLeadingCoeff, h, mul_zero]

@[simp]
theorem yLeadingCoeff_C (y : σ) (r : R) :
    yLeadingCoeff y (C r : MvPolynomial σ R) = C r := by
  classical
  ext d
  rw [coeff_yLeadingCoeff, yDegree_C, Finsupp.single_zero, add_zero, yInitForm_C, coeff_C]
  split_ifs with h1 h2 h2
  · rfl
  · rfl
  · exfalso; apply h1; rw [← h2]; simp
  · rfl

@[simp]
theorem yLeadingCoeff_one (y : σ) : yLeadingCoeff y (1 : MvPolynomial σ R) = 1 :=
  yLeadingCoeff_C y 1

@[simp]
theorem yLeadingCoeff_X_self [Nontrivial R] (y : σ) :
    yLeadingCoeff y (X y : MvPolynomial σ R) = 1 := by
  classical
  ext d
  rw [coeff_yLeadingCoeff, yDegree_X_self, yInitForm_X, coeff_one, coeff_X]
  by_cases h1 : d y = 0
  · rw [ite_eq_left h1]
    by_cases hd0 : d = 0
    · subst hd0; simp
    · rw [ite_eq_right (Ne.symm hd0)]
      refine ite_eq_right fun h ↦ hd0 ?_
      ext i
      by_cases hi : i = y
      · subst hi; exact h1
      · have h0 := congrArg (fun g : σ →₀ ℕ ↦ g i) h
        simpa [Finsupp.single_eq_of_ne (Ne.symm hi)] using h0.symm
  · rw [ite_eq_right h1, ite_eq_right]
    rintro rfl
    exact h1 rfl

@[simp]
theorem yLeadingCoeff_X_of_ne {y i : σ} (h : i ≠ y) :
    yLeadingCoeff y (X i : MvPolynomial σ R) = X i := by
  classical
  ext d
  rw [coeff_yLeadingCoeff, yDegree_X_of_ne h, Finsupp.single_zero, add_zero, yInitForm_X, coeff_X]
  by_cases h1 : d y = 0
  · rw [ite_eq_left h1]
  · rw [ite_eq_right h1, ite_eq_right]
    rintro rfl
    exact h1 (Finsupp.single_eq_of_ne h.symm)

/-- A polynomial of `y`-degree `0` equals its own `y`-leading coefficient. -/
theorem yLeadingCoeff_eq_self_of_yDegree_eq_zero {y : σ} {f : MvPolynomial σ R}
    (hf : yDegree y f = 0) : yLeadingCoeff y f = f := by
  have h := (yInitForm_eq_X_pow_mul_yLeadingCoeff y f).symm
  rwa [hf, pow_zero, one_mul, yInitForm_eq_self_of_yDegree_eq_zero hf] at h

@[simp]
theorem yLeadingCoeff_yLeadingCoeff (y : σ) (f : MvPolynomial σ R) :
    yLeadingCoeff y (yLeadingCoeff y f) = yLeadingCoeff y f :=
  yLeadingCoeff_eq_self_of_yDegree_eq_zero (yDegree_yLeadingCoeff_eq_zero y f)

@[simp]
theorem yInitForm_yLeadingCoeff (y : σ) (f : MvPolynomial σ R) :
    yInitForm y (yLeadingCoeff y f) = yLeadingCoeff y f :=
  yInitForm_eq_self_of_yDegree_eq_zero (yDegree_yLeadingCoeff_eq_zero y f)

/-- Additivity of `yDegree` on products of nonzero polynomials over rings without zero divisors. -/
theorem yDegree_mul [NoZeroDivisors R] {y : σ} {f g : MvPolynomial σ R}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    yDegree y (f * g) = yDegree y f + yDegree y g := by
  classical
  rw [← yDegree_yInitForm y (f * g), yInitForm_mul]
  rw [yInitForm_eq_X_pow_mul_yLeadingCoeff y f, yInitForm_eq_X_pow_mul_yLeadingCoeff y g]
  have hf' : yLeadingCoeff y f ≠ 0 := (yLeadingCoeff_eq_zero_iff y f).not.mpr hf
  have hg' : yLeadingCoeff y g ≠ 0 := (yLeadingCoeff_eq_zero_iff y g).not.mpr hg
  have hprod : yLeadingCoeff y f * yLeadingCoeff y g ≠ 0 := mul_ne_zero hf' hg'
  obtain ⟨d, hd⟩ := ne_zero_iff.mp hprod
  have hmul : X y ^ yDegree y f * yLeadingCoeff y f * (X y ^ yDegree y g * yLeadingCoeff y g) =
      X y ^ (yDegree y f + yDegree y g) * (yLeadingCoeff y f * yLeadingCoeff y g) := by ring
  rw [hmul]
  have hhom : (X y ^ (yDegree y f + yDegree y g) *
      (yLeadingCoeff y f * yLeadingCoeff y g)).IsWeightedHomogeneous
        (yWeight y) (yDegree y f + yDegree y g) := by
    have hX : (X y ^ (yDegree y f + yDegree y g) : MvPolynomial σ R).IsWeightedHomogeneous
        (yWeight y) (yDegree y f + yDegree y g) := by
      rw [X_pow_eq_monomial]
      exact isWeightedHomogeneous_monomial (yWeight y) _ _ (by simp)
    have hL : (yLeadingCoeff y f * yLeadingCoeff y g).IsWeightedHomogeneous (yWeight y) 0 := by
      have hL₁ : (yLeadingCoeff y f).IsWeightedHomogeneous (yWeight y) 0 := fun e he ↦ by
        simpa [weight_yWeight] using
          (yDegree_eq_zero_iff y _).mp (yDegree_yLeadingCoeff_eq_zero y f) e
            (mem_support_iff.mpr he)
      have hL₂ : (yLeadingCoeff y g).IsWeightedHomogeneous (yWeight y) 0 := fun e he ↦ by
        simpa [weight_yWeight] using
          (yDegree_eq_zero_iff y _).mp (yDegree_yLeadingCoeff_eq_zero y g) e
            (mem_support_iff.mpr he)
      simpa using hL₁.mul hL₂
    simpa using hX.mul hL
  have hne0 : X y ^ (yDegree y f + yDegree y g) * (yLeadingCoeff y f * yLeadingCoeff y g) ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : MvPolynomial σ R ↦
      p.coeff (Finsupp.single y (yDegree y f + yDegree y g) + d)) h0
    rw [X_pow_eq_monomial, coeff_monomial_mul, one_mul] at hc
    exact hd hc
  exact WithBot.coe_injective ((weightedTotalDegree_coe _ _ hne0).symm.trans
    (hhom.weighted_total_degree hne0))

/-- Multiplicativity of `yLeadingCoeff` over rings without zero divisors. -/
theorem yLeadingCoeff_mul [NoZeroDivisors R] (y : σ) (f g : MvPolynomial σ R) :
    yLeadingCoeff y (f * g) = yLeadingCoeff y f * yLeadingCoeff y g := by
  by_cases hf : f = 0
  · simp [hf]
  by_cases hg : g = 0
  · simp [hg]
  have h := yInitForm_mul y f g
  rw [yInitForm_eq_X_pow_mul_yLeadingCoeff y (f * g),
    yInitForm_eq_X_pow_mul_yLeadingCoeff y f,
    yInitForm_eq_X_pow_mul_yLeadingCoeff y g,
    yDegree_mul hf hg] at h
  have h' : X y ^ (yDegree y f + yDegree y g) * yLeadingCoeff y (f * g) =
      X y ^ (yDegree y f + yDegree y g) * (yLeadingCoeff y f * yLeadingCoeff y g) := by
    calc X y ^ (yDegree y f + yDegree y g) * yLeadingCoeff y (f * g)
        = X y ^ yDegree y f * yLeadingCoeff y f * (X y ^ yDegree y g * yLeadingCoeff y g) := h
      _ = X y ^ (yDegree y f + yDegree y g) * (yLeadingCoeff y f * yLeadingCoeff y g) := by ring
  ext d
  have hc := congrArg (fun p : MvPolynomial σ R ↦
    p.coeff (Finsupp.single y (yDegree y f + yDegree y g) + d)) h'
  simpa [X_pow_eq_monomial, coeff_monomial_mul] using hc

@[simp]
theorem yLeadingCoeff_C_mul [NoZeroDivisors R] (y : σ) (c : R) (f : MvPolynomial σ R) :
    yLeadingCoeff y (C c * f) = C c * yLeadingCoeff y f := by
  rw [yLeadingCoeff_mul, yLeadingCoeff_C]

/-- The `y`-degree of `X y ^ k * f` for nonzero `f` over a nontrivial ring without zero
divisors. -/
theorem yDegree_X_pow_mul [Nontrivial R] [NoZeroDivisors R] (y : σ) (k : ℕ)
    {f : MvPolynomial σ R} (hf : f ≠ 0) :
    yDegree y (X y ^ k * f) = k + yDegree y f := by
  have hXk : (X y ^ k : MvPolynomial σ R) ≠ 0 := pow_ne_zero k (X_ne_zero y)
  have hdegXk : yDegree y (X y ^ k : MvPolynomial σ R) = k := by
    classical
    rw [X_pow_eq_monomial, yDegree_def, weightedTotalDegree]
    have hsupp : (monomial (Finsupp.single y k) (1 : R)).support = {Finsupp.single y k} := by
      rw [support_monomial, ite_eq_right one_ne_zero]
    simp [hsupp]
  rw [yDegree_mul hXk hf, hdegXk]

@[simp]
theorem yLeadingCoeff_X_pow_mul [NoZeroDivisors R] (y : σ) (k : ℕ) (f : MvPolynomial σ R) :
    yLeadingCoeff y (X y ^ k * f) = yLeadingCoeff y f := by
  rw [yLeadingCoeff_mul]
  have hXk : yLeadingCoeff y (X y ^ k : MvPolynomial σ R) = 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rcases subsingleton_or_nontrivial R with hsub | _
      · exact Subsingleton.elim _ _
      · rw [pow_succ, yLeadingCoeff_mul, ih, yLeadingCoeff_X_self, one_mul]
  rw [hXk, one_mul]

/-- Evaluating `X y` to `1` in `yInitForm y f` recovers `yLeadingCoeff y f`. -/
theorem aeval_one_self_yInitForm (y : σ) (f : MvPolynomial σ R) :
    aeval (fun i ↦ by classical exact if i = y then (1 : MvPolynomial σ R) else X i)
      (yInitForm y f) = yLeadingCoeff y f := by
  classical
  let φ : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
    aeval (fun i ↦ if i = y then (1 : MvPolynomial σ R) else X i)
  have hφX : φ (X y) = 1 := by simp [φ]
  have hfix : ∀ g : MvPolynomial σ R, yDegree y g = 0 → φ g = g := fun g hg ↦ by
    conv_rhs => rw [← aeval_X_left_apply g]
    rw [g.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hiy : i ≠ y := fun h ↦ by
      have := (yDegree_eq_zero_iff y g).mp hg d hd
      subst h
      exact Finsupp.mem_support_iff.mp hi this
    simp [hiy]
  change φ (yInitForm y f) = yLeadingCoeff y f
  rw [yInitForm_eq_X_pow_mul_yLeadingCoeff, map_mul, map_pow, hφX, one_pow, one_mul,
    hfix _ (yDegree_yLeadingCoeff_eq_zero y f)]

/-- Every polynomial of `y`-degree `0` comes from a polynomial in the variables `{i // i ≠ y}`. -/
theorem exists_rename_eq_of_yDegree_eq_zero {y : σ} {f : MvPolynomial σ R}
    (hf : yDegree y f = 0) :
    ∃ g : MvPolynomial {i : σ // i ≠ y} R, rename Subtype.val g = f := by
  refine exists_rename_eq_of_vars_subset_range f Subtype.val Subtype.val_injective ?_
  intro i hi
  rw [SetLike.mem_coe, mem_vars_iff_mem_support] at hi
  obtain ⟨d, hd, hdi⟩ := hi
  rw [Subtype.range_coe_subtype]
  intro hiy
  subst hiy
  exact Finsupp.mem_support_iff.mp hdi ((yDegree_eq_zero_iff i f).mp hf d hd)

end CommSemiring

section CommRing

variable [CommRing R]

/-- Every polynomial decomposes modulo `X y` as a polynomial of `y`-degree `0` plus a multiple of
`X y`. -/
theorem exists_yDegree_eq_zero_add_mul_X {y : σ} (f : MvPolynomial σ R) :
    ∃ g q : MvPolynomial σ R, yDegree y g = 0 ∧ f = g + X y * q := by
  classical
  let φ : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
    aeval (fun i ↦ if i = y then (0 : MvPolynomial σ R) else X i)
  have hdeg : yDegree y (φ f) = 0 := by
    rw [yDegree_eq_zero_iff]
    intro d hd
    have hmem : (φ f).coeff d ≠ 0 := mem_support_iff.mp hd
    by_contra hdy
    suffices h0 : ∀ p : MvPolynomial σ R, (φ p).coeff d = 0 from absurd (h0 f) hmem
    intro p
    induction p using MvPolynomial.induction_on' with
    | monomial e r =>
      by_cases hey : e y = 0
      · have hφe : φ (monomial e r) = monomial e r := by
          rw [show monomial e r = C r * monomial e 1 by rw [C_mul_monomial, mul_one],
            map_mul, aeval_C, algebraMap_eq]
          congr 1
          rw [← prod_X_pow_eq_monomial]
          simp only [map_prod, map_pow]
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hiy : i ≠ y := fun h ↦ Finsupp.mem_support_iff.mp hi (h ▸ hey)
          simp [φ, hiy]
        rw [hφe, coeff_monomial]
        exact ite_eq_right fun he ↦ hdy (by rw [← he, hey])
      · have hφe : φ (monomial e r) = 0 := by
          rw [show monomial e r = C r * monomial e 1 by rw [C_mul_monomial, mul_one],
            map_mul, aeval_C, algebraMap_eq, ← prod_X_pow_eq_monomial, map_prod]
          have hprod0 : ∏ i ∈ e.support, φ (X i ^ e i) = 0 :=
            Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hey) (by simp [φ, hey])
          rw [hprod0, mul_zero]
        rw [hφe]
        rfl
    | add p q hp hq => simp [hp, hq]
  have hsub : f - φ f ∈ Ideal.span {X y} := by
    have hker : RingHom.ker φ.toRingHom = Ideal.span {X y} := by
      rw [show Ideal.span {X y} = Ideal.span (X '' ({y} : Set σ)) by simp,
        span_X_image_eq_ker_aeval_ite_mem]
      ext p
      simp [φ, Set.mem_compl_iff]
    rw [← hker, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub]
    have hcomp : φ.comp φ = φ := by
      ext i
      by_cases hi : i = y <;> simp [φ, hi]
    have hfix : φ (φ f) = φ f := DFunLike.congr_fun hcomp f
    rw [hfix, sub_self]
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hsub
  exact ⟨φ f, q, hdeg, by rw [← hq]; ring⟩

end CommRing

section YInitIdeal

open Ideal

variable {σ R : Type*} [CommSemiring R]

/-- The `y`-initial ideal of `I`, generated by the `y`-initial forms of all elements of `I`. -/
noncomputable def yInitIdeal (y : σ) (I : Ideal (MvPolynomial σ R)) : Ideal (MvPolynomial σ R) :=
  I.weightInitialIdeal (yWeight y)

theorem yInitIdeal_def (y : σ) (I : Ideal (MvPolynomial σ R)) :
    yInitIdeal y I = I.weightInitialIdeal (yWeight y) := by
  rfl

/-- Every element of `I` has its initial `y`-form in `yInitIdeal y I`. -/
theorem yInitForm_mem_yInitIdeal {y : σ} {I : Ideal (MvPolynomial σ R)}
    {f : MvPolynomial σ R} (hf : f ∈ I) : yInitForm y f ∈ yInitIdeal y I :=
  weightInitialForm_mem_weightInitialIdeal (yWeight y) hf

theorem yInitIdeal_le_iff {y : σ} {I J : Ideal (MvPolynomial σ R)} :
    yInitIdeal y I ≤ J ↔ ∀ f ∈ I, yInitForm y f ∈ J :=
  weightInitialIdeal_le_iff (yWeight y)

theorem yInitIdeal_mono {y : σ} {I J : Ideal (MvPolynomial σ R)} (h : I ≤ J) :
    yInitIdeal y I ≤ yInitIdeal y J :=
  weightInitialIdeal_mono h (yWeight y)

@[simp]
theorem yInitIdeal_bot (y : σ) : yInitIdeal y (⊥ : Ideal (MvPolynomial σ R)) = ⊥ :=
  weightInitialIdeal_bot (yWeight y)

@[simp]
theorem yInitIdeal_top (y : σ) : yInitIdeal y (⊤ : Ideal (MvPolynomial σ R)) = ⊤ :=
  weightInitialIdeal_top (yWeight y)

@[simp]
theorem yInitIdeal_yInitIdeal (y : σ) (I : Ideal (MvPolynomial σ R)) :
    yInitIdeal y (yInitIdeal y I) = yInitIdeal y I :=
  weightInitialIdeal_weightInitialIdeal I (yWeight y)

end YInitIdeal

/-! ### 2. `y`-compatible monomial orders, weight refinement, and Gröbner bases of `in_y(I)` -/

section YCompatible

open MonomialOrder

variable {σ : Type*}

/-- A monomial order `m` is `y`-compatible if strictly larger `y`-exponent implies strictly
larger monomial in `m`, i.e., `a y < b y → a ≺[m] b`. -/
def IsYCompatible (m : MonomialOrder σ) (y : σ) : Prop :=
  ∀ a b : σ →₀ ℕ, a y < b y → a ≺[m] b

theorem isYCompatible_def (m : MonomialOrder σ) (y : σ) :
    IsYCompatible m y ↔ ∀ a b : σ →₀ ℕ, a y < b y → a ≺[m] b :=
  Iff.rfl

@[grind =]
theorem isYCompatible_iff {m : MonomialOrder σ} {y : σ} :
    IsYCompatible m y ↔ ∀ a b : σ →₀ ℕ, a y < b y → a ≺[m] b :=
  Iff.rfl

/-- Refining any monomial order by `yWeight y` yields a `y`-compatible monomial order. -/
theorem isYCompatible_weightRefinement (m : MonomialOrder σ) (y : σ) :
    IsYCompatible (m.weightRefinement (yWeight y)) y := by
  intro a b hab
  exact m.weightRefinement_lt_of_weight_lt (yWeight y) (by simpa [weight_yWeight] using hab)

theorem IsYCompatible.y_le_of_le {m : MonomialOrder σ} {y : σ} (hm : IsYCompatible m y)
    {a b : σ →₀ ℕ} (h : a ≼[m] b) : a y ≤ b y := by
  by_contra! hlt
  exact (hm b a hlt).not_ge h

theorem IsYCompatible.weightRefinement_le_iff {m : MonomialOrder σ} {y : σ}
    (hm : IsYCompatible m y) {a b : σ →₀ ℕ} :
    a ≼[m.weightRefinement (yWeight y)] b ↔ a ≼[m] b := by
  rw [MonomialOrder.weightRefinement_le_iff, weight_yWeight, weight_yWeight]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with hlt | ⟨_, hle⟩
    · exact (hm a b hlt).le
    · exact hle
  · rcases lt_or_eq_of_le (hm.y_le_of_le h) with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, h⟩

theorem IsYCompatible.weightRefinement_lt_iff {m : MonomialOrder σ} {y : σ}
    (hm : IsYCompatible m y) {a b : σ →₀ ℕ} :
    a ≺[m.weightRefinement (yWeight y)] b ↔ a ≺[m] b := by
  rw [MonomialOrder.weightRefinement_lt_iff, weight_yWeight, weight_yWeight]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with hlt | ⟨_, hlt⟩
    · exact hm a b hlt
    · exact hlt
  · rcases lt_or_eq_of_le (hm.y_le_of_le h.le) with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, h⟩

section CommSemiring

variable {R : Type*} [CommSemiring R]

theorem IsYCompatible.degree_weightRefinement {m : MonomialOrder σ} {y : σ}
    (hm : IsYCompatible m y) (f : MvPolynomial σ R) :
    (m.weightRefinement (yWeight y)).degree f = m.degree f := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  refine m.degree_eq_of_forall_lt (m.weightRefinement (yWeight y)) f fun a ha hne ↦ ?_
  exact hm.weightRefinement_lt_iff.mpr
    (lt_of_le_of_ne (m.le_degree ha) (m.toSyn.injective.ne hne))

theorem IsYCompatible.leadingCoeff_weightRefinement {m : MonomialOrder σ} {y : σ}
    (hm : IsYCompatible m y) (f : MvPolynomial σ R) :
    (m.weightRefinement (yWeight y)).leadingCoeff f = m.leadingCoeff f := by
  rw [leadingCoeff, hm.degree_weightRefinement, leadingCoeff]

theorem IsYCompatible.leadingTerm_weightRefinement {m : MonomialOrder σ} {y : σ}
    (hm : IsYCompatible m y) (f : MvPolynomial σ R) :
    (m.weightRefinement (yWeight y)).leadingTerm f = m.leadingTerm f := by
  rw [leadingTerm, hm.degree_weightRefinement, hm.leadingCoeff_weightRefinement, leadingTerm]

/-- A `y`-compatible monomial order and its `yWeight y` refinement have the same Gröbner bases. -/
theorem IsYCompatible.isGroebnerBasis_weightRefinement_iff {m : MonomialOrder σ} {y : σ}
    (hm : IsYCompatible m y) {G : Set (MvPolynomial σ R)} {I : Ideal (MvPolynomial σ R)} :
    (m.weightRefinement (yWeight y)).IsGroebnerBasis G I ↔ m.IsGroebnerBasis G I := by
  simp only [isGroebnerBasis_iff, hm.leadingTerm_weightRefinement]

theorem IsYCompatible.degree_yInitForm {m : MonomialOrder σ} {y : σ}
    (hm : IsYCompatible m y) (f : MvPolynomial σ R) :
    m.degree (yInitForm y f) = m.degree f := by
  have h1 : (m.weightRefinement (yWeight y)).degree f = m.degree (yInitForm y f) := by
    rw [MonomialOrder.degree_weightRefinement, yInitForm_def, weightInitialForm_def]
  rw [← h1, hm.degree_weightRefinement]

theorem IsYCompatible.leadingCoeff_yInitForm {m : MonomialOrder σ} {y : σ}
    (hm : IsYCompatible m y) (f : MvPolynomial σ R) :
    m.leadingCoeff (yInitForm y f) = m.leadingCoeff f := by
  have h1 : (m.weightRefinement (yWeight y)).leadingCoeff f =
      m.leadingCoeff (yInitForm y f) := by
    rw [MonomialOrder.leadingCoeff_weightRefinement, yInitForm_def, weightInitialForm_def]
  rw [← h1, hm.leadingCoeff_weightRefinement]

theorem IsYCompatible.leadingTerm_yInitForm {m : MonomialOrder σ} {y : σ}
    (hm : IsYCompatible m y) (f : MvPolynomial σ R) :
    m.leadingTerm (yInitForm y f) = m.leadingTerm f := by
  rw [leadingTerm, hm.degree_yInitForm, hm.leadingCoeff_yInitForm, leadingTerm]

/-- Over a nontrivial commutative semiring, `m` is `y`-compatible if and only if taking the
leading term commutes with taking the initial `y`-form on every polynomial. -/
theorem isYCompatible_iff_leadingTerm_yInitForm [Nontrivial R] {m : MonomialOrder σ} {y : σ} :
    IsYCompatible m y ↔
      ∀ f : MvPolynomial σ R, m.leadingTerm f = m.leadingTerm (yInitForm y f) := by
  classical
  refine ⟨fun hm f ↦ (hm.leadingTerm_yInitForm f).symm, fun h a b hab ↦ ?_⟩
  by_contra! hle
  rcases eq_or_lt_of_le hle with heq | hba
  · have := m.toSyn.injective heq
    rw [this] at hab
    exact Nat.lt_irrefl _ hab
  · have hne : a ≠ b := fun he ↦ hba.ne (congrArg m.toSyn he.symm)
    let f : MvPolynomial σ R := monomial a 1 + monomial b 1
    have hdeg_f : m.degree f = a := by
      apply m.toSyn.injective
      refine le_antisymm (m.degree_le_iff.2 fun c hc ↦ ?_) (m.le_degree ?_)
      · rcases Finset.mem_union.1 (support_add hc) with hca | hcb
        · rw [Finset.mem_singleton.1 (support_monomial_subset hca)]
        · rw [Finset.mem_singleton.1 (support_monomial_subset hcb)]; exact hba.le
      · rw [mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial,
          coeff_monomial, ite_eq_left rfl, ite_eq_right hne.symm, add_zero]
        exact one_ne_zero
    have hdeg_y : yDegree y f = b y := by
      have hb_supp : b ∈ f.support := by
        rw [mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial,
          coeff_monomial, ite_eq_right hne, ite_eq_left rfl, zero_add]
        exact one_ne_zero
      rw [yDegree_def, weightedTotalDegree]
      refine le_antisymm (Finset.sup_le fun c hc ↦ ?_) ?_
      · rcases Finset.mem_union.1 (support_add hc) with hca | hcb
        · rw [Finset.mem_singleton.1 (support_monomial_subset hca), weight_yWeight]
          exact hab.le
        · rw [Finset.mem_singleton.1 (support_monomial_subset hcb), weight_yWeight]
      · simpa only [weight_yWeight] using
          Finset.le_sup (f := fun d ↦ Finsupp.weight (yWeight y) d) hb_supp
    have hy_eq : yInitForm y f = monomial b 1 := by
      ext d
      rw [coeff_yInitForm, hdeg_y, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        coeff_monomial, coeff_monomial]
      by_cases hdb : d = b
      · subst hdb; simp [hne]
      · rw [ite_eq_right (Ne.symm hdb)]
        split_ifs with hdy hda
        · subst hda; exact absurd hab hdy.not_lt
        · rw [add_zero]
        · rfl
    have hlt_eq := congrArg m.degree (h f)
    rw [hy_eq, m.degree_leadingTerm, m.degree_leadingTerm, hdeg_f, m.degree_monomial,
      ite_eq_right one_ne_zero] at hlt_eq
    exact hba.ne (congrArg m.toSyn hlt_eq.symm)

theorem degree_yInitForm_eq_add_degree_yLeadingCoeff (m : MonomialOrder σ) (y : σ)
    (f : MvPolynomial σ R) :
    m.degree (yInitForm y f) = Finsupp.single y (yDegree y f) + m.degree (yLeadingCoeff y f) := by
  rcases subsingleton_or_nontrivial R with hsub | _
  · simp [Subsingleton.elim f 0]
  rw [yInitForm_eq_X_pow_mul_yLeadingCoeff]
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  have hlc0 : yLeadingCoeff y f ≠ 0 := (yLeadingCoeff_eq_zero_iff y f).not.mpr hf
  have hdegXk : m.degree (X y ^ yDegree y f : MvPolynomial σ R) =
      Finsupp.single y (yDegree y f) := by
    classical
    rw [X_pow_eq_monomial, m.degree_monomial, ite_eq_right one_ne_zero]
  have hlc_Xk : m.leadingCoeff (X y ^ yDegree y f : MvPolynomial σ R) = 1 := by
    rw [X_pow_eq_monomial, m.leadingCoeff_monomial]
  rw [m.degree_mul_of_isRegular_left (hlc_Xk ▸ isRegular_one) hlc0, hdegXk]

theorem IsYCompatible.degree_yLeadingCoeff {m : MonomialOrder σ} {y : σ}
    (hm : IsYCompatible m y) (f : MvPolynomial σ R) :
    m.degree f = Finsupp.single y (yDegree y f) + m.degree (yLeadingCoeff y f) := by
  rw [← hm.degree_yInitForm, degree_yInitForm_eq_add_degree_yLeadingCoeff]

theorem IsYCompatible.yDegree_eq_degree_y {m : MonomialOrder σ} {y : σ}
    (hm : IsYCompatible m y) (f : MvPolynomial σ R) :
    yDegree y f = m.degree f y := by
  have h := congrArg (fun d : σ →₀ ℕ ↦ d y) (hm.degree_yLeadingCoeff f)
  rw [Finsupp.add_apply, Finsupp.single_eq_same] at h
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  have hlc_supp : m.degree (yLeadingCoeff y f) ∈ (yLeadingCoeff y f).support :=
    m.degree_mem_support ((yLeadingCoeff_eq_zero_iff y f).not.mpr hf)
  have h0 := (yDegree_eq_zero_iff y _).mp (yDegree_yLeadingCoeff_eq_zero y f) _ hlc_supp
  omega

theorem IsYCompatible.leadingCoeff_yLeadingCoeff {m : MonomialOrder σ} {y : σ}
    (hm : IsYCompatible m y) (f : MvPolynomial σ R) :
    m.leadingCoeff (yLeadingCoeff y f) = m.leadingCoeff f := by
  have hinit : m.leadingCoeff (X y ^ yDegree y f * yLeadingCoeff y f) = m.leadingCoeff f := by
    rw [← yInitForm_eq_X_pow_mul_yLeadingCoeff, hm.leadingCoeff_yInitForm]
  have hlc_Xk : m.leadingCoeff (X y ^ yDegree y f : MvPolynomial σ R) = 1 := by
    rw [X_pow_eq_monomial, m.leadingCoeff_monomial]
  have hreg : IsRegular (m.leadingCoeff (X y ^ yDegree y f : MvPolynomial σ R)) :=
    hlc_Xk ▸ isRegular_one
  rw [m.leadingCoeff_mul_of_isRegular_left hreg, hlc_Xk, one_mul] at hinit
  exact hinit

theorem IsYCompatible.leadingTerm_yInitForm_eq {m : MonomialOrder σ} {y : σ}
    (hm : IsYCompatible m y) (f : MvPolynomial σ R) :
    m.leadingTerm f = monomial (Finsupp.single y (yDegree y f)) 1 *
      m.leadingTerm (yLeadingCoeff y f) := by
  rw [leadingTerm, leadingTerm, monomial_mul_monomial, one_mul, hm.leadingCoeff_yLeadingCoeff,
    ← hm.degree_yLeadingCoeff]

end CommSemiring

section YInitGroebnerBasis

open Ideal

variable {σ K : Type*} [Field K] {m : MonomialOrder σ} {y : σ}
  {G : Set (MvPolynomial σ K)} {I : Ideal (MvPolynomial σ K)}

/-- Over a field, for a `y`-compatible Gröbner basis `G` of `I`, the initial forms
`{yInitForm y g | g ∈ G}` form a Gröbner basis of `yInitIdeal y I`, and in particular generate
`yInitIdeal y I`. -/
theorem IsYCompatible.isGroebnerBasis_yInitIdeal (hm : IsYCompatible m y)
    (hG : m.IsGroebnerBasis G I) :
    m.IsGroebnerBasis (yInitForm y '' G) (yInitIdeal y I) := by
  classical
  have hsub : yInitForm y '' G ⊆ (yInitIdeal y I : Set (MvPolynomial σ K)) := by
    rintro _ ⟨g, hg, rfl⟩
    exact yInitForm_mem_yInitIdeal (hG.subset hg)
  have hlt_eq : Ideal.span (m.leadingTerm '' (yInitIdeal y I : Set (MvPolynomial σ K))) =
      Ideal.span (m.leadingTerm '' (yInitForm y '' G)) := by
    refine le_antisymm ?_ (Ideal.span_mono (Set.image_mono hsub))
    rw [Ideal.span_le, Set.image_subset_iff]
    intro p hp
    rcases eq_or_ne p 0 with rfl | hp0
    · simp
    have hy0 : yInitForm y p ≠ 0 := (yInitForm_eq_zero_iff y p).not.mpr hp0
    have hspan_range : yInitIdeal y I =
        Ideal.span (Set.range fun g : I ↦ yInitForm y (g : MvPolynomial σ K)) := by
      rw [yInitIdeal_def, weightInitialIdeal_def]
      congr 1
      ext q
      simp [yInitForm_def]
    rw [hspan_range] at hp
    obtain ⟨h, hsum, hdeg⟩ := exists_finsupp_sum_mul_eq_weightedHomogeneousComponent
      (fun g : I ↦ isWeightedHomogeneous_yInitForm y (g : MvPolynomial σ K)) hp (yDegree y p)
    let f : MvPolynomial σ K := h.sum fun g q ↦ q * (g : MvPolynomial σ K)
    have hfI : f ∈ I := sum_mem fun g _ ↦ I.mul_mem_left _ g.2
    have hterm : ∀ g : I,
        weightedHomogeneousComponent (yWeight y) (yDegree y p) (h g * (g : MvPolynomial σ K)) =
          h g * yInitForm y (g : MvPolynomial σ K) ∧
        ((h g * (g : MvPolynomial σ K)).weightedTotalDegree (yWeight y) ≤ yDegree y p) := by
      intro g
      by_cases hg0 : h g = 0
      · simp [hg0, weightedTotalDegree_zero]
      obtain ⟨x, hx⟩ := support_nonempty.mpr hg0
      have hwx : Finsupp.weight (yWeight y) x + yDegree y (g : MvPolynomial σ K) =
          yDegree y p := hdeg g x hx
      have hle_g : yDegree y (g : MvPolynomial σ K) ≤ yDegree y p := by omega
      have hdeg_mul : (h g * (g : MvPolynomial σ K)).weightedTotalDegree (yWeight y) ≤
          yDegree y p := by
        refine (weightedTotalDegree_mul_le (yWeight y) (h g) (g : MvPolynomial σ K)).trans ?_
        have hdeg_hg : (h g).weightedTotalDegree (yWeight y) ≤
            yDegree y p - yDegree y (g : MvPolynomial σ K) := by
          rw [weightedTotalDegree]
          exact Finset.sup_le fun z hz ↦ by have hwz := hdeg g z hz; omega
        change (h g).weightedTotalDegree (yWeight y) + yDegree y (g : MvPolynomial σ K) ≤
          yDegree y p
        omega
      refine ⟨?_, hdeg_mul⟩
      ext d
      rw [coeff_weightedHomogeneousComponent, coeff_mul, coeff_mul]
      by_cases hd : Finsupp.weight (yWeight y) d = yDegree y p
      · rw [ite_eq_left hd]
        refine Finset.sum_congr rfl fun xy hxy ↦ ?_
        by_cases hc1 : (h g).coeff xy.1 = 0
        · simp [hc1]
        have h1 : Finsupp.weight (yWeight y) xy.1 + yDegree y (g : MvPolynomial σ K) =
            yDegree y p := hdeg g xy.1 (mem_support_iff.mpr hc1)
        have hadd : xy.1 + xy.2 = d := Finset.mem_antidiagonal.mp hxy
        have h2 : xy.2 y = yDegree y (g : MvPolynomial σ K) := by
          have hwt := congrArg (Finsupp.weight (yWeight y)) hadd
          rw [map_add, hd, weight_yWeight, weight_yWeight] at hwt
          rw [weight_yWeight] at h1
          omega
        rw [coeff_yInitForm, ite_eq_left h2]
      · rw [ite_eq_right hd]
        symm
        refine Finset.sum_eq_zero fun xy hxy ↦ ?_
        by_cases hc1 : (h g).coeff xy.1 = 0
        · simp [hc1]
        have h1 : Finsupp.weight (yWeight y) xy.1 + yDegree y (g : MvPolynomial σ K) =
            yDegree y p := hdeg g xy.1 (mem_support_iff.mpr hc1)
        rw [coeff_yInitForm]
        split_ifs with h2
        · exfalso
          apply hd
          have hadd := Finset.mem_antidiagonal.mp hxy
          have hwt := congrArg (Finsupp.weight (yWeight y)) hadd
          rw [map_add, weight_yWeight, weight_yWeight] at hwt
          rw [weight_yWeight] at h1
          rw [← hwt, h2, h1]
        · simp
    have hcomp_f : weightedHomogeneousComponent (yWeight y) (yDegree y p) f =
        yInitForm y p := by
      rw [yInitForm_def, weightInitialForm_def, ← yDegree_def, ← hsum]
      change weightedHomogeneousComponent (yWeight y) (yDegree y p)
        (∑ g ∈ h.support, h g * (g : MvPolynomial σ K)) =
        ∑ g ∈ h.support, h g * yInitForm y (g : MvPolynomial σ K)
      rw [map_sum]
      exact Finset.sum_congr rfl fun g _ ↦ (hterm g).1
    have hf_deg_le : f.weightedTotalDegree (yWeight y) ≤ yDegree y p := by
      change (∑ g ∈ h.support, h g * (g : MvPolynomial σ K)).weightedTotalDegree (yWeight y) ≤
        yDegree y p
      induction h.support using Finset.induction_on with
      | empty => simp [weightedTotalDegree_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (weightedTotalDegree_add_le (yWeight y) _ _).trans (max_le (hterm a).2 ih)
    have hy_deg_f : f.weightedTotalDegree (yWeight y) = yDegree y p := by
      refine le_antisymm hf_deg_le ?_
      by_contra! hlt
      have hzero := weightedHomogeneousComponent_eq_zero (w := yWeight y) (yDegree y p) f hlt
      rw [hcomp_f] at hzero
      exact hy0 hzero
    have hf_eq : yInitForm y f = yInitForm y p := by
      rw [yInitForm_def, weightInitialForm_def, hy_deg_f]
      exact hcomp_f
    have hlt_f : m.leadingTerm p = m.leadingTerm f := by
      rw [← hm.leadingTerm_yInitForm p, ← hf_eq, hm.leadingTerm_yInitForm f]
    have hmem_G : m.leadingTerm f ∈ Ideal.span (m.leadingTerm '' G) :=
      hG.span_leadingTerm_image ▸ Ideal.subset_span ⟨f, hfI, rfl⟩
    have hG_eq : Ideal.span (m.leadingTerm '' G) =
        Ideal.span (m.leadingTerm '' (yInitForm y '' G)) := by
      congr 1
      ext q
      simp only [Set.mem_image]
      exact ⟨fun ⟨g, hg, hq⟩ ↦ ⟨yInitForm y g, ⟨g, hg, rfl⟩,
          by rw [hm.leadingTerm_yInitForm, hq]⟩,
        fun ⟨_, ⟨g, hg, rfl⟩, hq⟩ ↦ ⟨g, hg, by rw [← hm.leadingTerm_yInitForm, hq]⟩⟩
    rw [Set.mem_preimage, SetLike.mem_coe, hlt_f, ← hG_eq]
    exact hmem_G
  exact .mk hsub hlt_eq

/-- Over a field, for a `y`-compatible Gröbner basis `G` of `I`, `{yInitForm y g | g ∈ G}`
generates `yInitIdeal y I`. -/
theorem IsYCompatible.yInitIdeal_eq_span (hm : IsYCompatible m y)
    (hG : m.IsGroebnerBasis G I) :
    yInitIdeal y I = Ideal.span (yInitForm y '' G) :=
  (hm.isGroebnerBasis_yInitIdeal hG).ideal_eq_span

end YInitGroebnerBasis

end YCompatible

end Papers.arxiv_2502_08069
