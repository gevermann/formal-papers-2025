module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dragan Stankov, "Approximation of the
   number of nonunimodular zeros of a self-reciprocal polynomial", arXiv:2509.01015,
   https://arxiv.org/abs/2509.01015. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import PaperLib.Algebra.Polynomial.SelfReciprocal
public import PaperLib.NumberTheory.AlgebraicIntegers.PisotSalem
public import TauCeti.Algebra.Polynomial.Reverse
public import TauCeti.NumberTheory.Pisot.Basic

/-!
# Univariate Root Counts and the Nonunimodular Zero Ratio

This module establishes the univariate root-counting definitions and basic properties from
Section 1 of Dragan Stankov's *Approximation of the number of nonunimodular zeros of a
self-reciprocal polynomial* (`arXiv:2509.01015`):

* Internal (`I(P)`), unimodular (`U(P)`), and external (`O(P)`) complex root counts (with
  multiplicities), their sum-to-degree and multiplicativity laws, and self-reciprocal root duality
  `I(P) = O(P)`.
* The nonunimodular zero ratio `C(P) = (I(P) + O(P)) / deg(P)`.
* Root-count characterizations of Pisot numbers (`TauCeti.IsPisot`) and Salem numbers
  (`Real.IsSalem`).

## Main declarations

* `internalRootCount`, `unimodularRootCount`, `externalRootCount`: root counts `I(P)`, `U(P)`,
  `O(P)` on `ℂ[X]`.
* `nonunimodularRatio`: ratio `C(P)` and its self-reciprocal and unimodular formulas.
* `isPisot_rootCounts`, `isPisot_iff_internalRootCount`, `pisot_one_add_sqrt_two_rootCounts`,
  `isSalem_rootCounts`, `isSalem_iff_rootCounts`, `salem_salemBeta1_rootCounts`: minimal-polynomial
  root-count characterizations and concrete witnesses for Pisot and Salem numbers.

## Source correspondence

* `ApproxMahlerCR.tex` (`arXiv:2509.01015`):
  * Section 1 (lines 218–256): `internalRootCount`, `unimodularRootCount`, `externalRootCount`,
    `internalRootCount_add_unimodularRootCount_add_externalRootCount`, `internalRootCount_mul`,
    `unimodularRootCount_mul`, `externalRootCount_mul`,
    `internalRootCount_eq_externalRootCount_of_isSelfReciprocal`, `nonunimodularRatio`,
    `nonunimodularRatio_eq_two_mul_externalRootCount`, `isPisot_rootCounts`,
    `isPisot_iff_internalRootCount`, `isSalem_rootCounts`, `isSalem_iff_rootCounts`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2509_01015

open Polynomial

section RootCounts

/-- The number `I(P)` of complex zeros of `P : ℂ[X]` with modulus strictly less than `1`, counted
with multiplicities. -/
noncomputable def internalRootCount (P : ℂ[X]) : ℕ := by
  classical exact P.roots.countP (fun z ↦ ‖z‖ < 1)

/-- The number `U(P)` of complex zeros of `P : ℂ[X]` with modulus equal to `1`, counted with
multiplicities. -/
noncomputable def unimodularRootCount (P : ℂ[X]) : ℕ := by
  classical exact P.roots.countP (fun z ↦ ‖z‖ = 1)

/-- The number `O(P)` of complex zeros of `P : ℂ[X]` with modulus strictly greater than `1`,
counted with multiplicities. -/
noncomputable def externalRootCount (P : ℂ[X]) : ℕ := by
  classical exact P.roots.countP (fun z ↦ 1 < ‖z‖)

/-- Unfolding identity for `internalRootCount`. -/
theorem internalRootCount_def (P : ℂ[X]) :
    internalRootCount P =
      @Multiset.countP ℂ (fun z ↦ ‖z‖ < 1) (Classical.decPred _) P.roots := by
  rfl

/-- Unfolding identity for `unimodularRootCount`. -/
theorem unimodularRootCount_def (P : ℂ[X]) :
    unimodularRootCount P =
      @Multiset.countP ℂ (fun z ↦ ‖z‖ = 1) (Classical.decPred _) P.roots := by
  rfl

/-- Unfolding identity for `externalRootCount`. -/
theorem externalRootCount_def (P : ℂ[X]) :
    externalRootCount P =
      @Multiset.countP ℂ (fun z ↦ 1 < ‖z‖) (Classical.decPred _) P.roots := by
  rfl

@[simp]
theorem internalRootCount_zero : internalRootCount 0 = 0 := by
  simp [internalRootCount]

@[simp]
theorem unimodularRootCount_zero : unimodularRootCount 0 = 0 := by
  simp [unimodularRootCount]

@[simp]
theorem externalRootCount_zero : externalRootCount 0 = 0 := by
  simp [externalRootCount]

@[simp]
theorem internalRootCount_C (c : ℂ) : internalRootCount (C c) = 0 := by
  simp [internalRootCount]

@[simp]
theorem unimodularRootCount_C (c : ℂ) : unimodularRootCount (C c) = 0 := by
  simp [unimodularRootCount]

@[simp]
theorem externalRootCount_C (c : ℂ) : externalRootCount (C c) = 0 := by
  simp [externalRootCount]

/-- Helper expressing `Multiset.countP` as a sum of counts over `toFinset`. -/
private lemma countP_eq_sum_count {α : Type*} (s : Multiset α) (p : α → Prop)
    [DecidableEq α] [DecidablePred p] :
    s.countP p = ∑ a ∈ s.toFinset with p a, s.count a := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases ha : a ∈ s
    · have hfin : (a ::ₘ s).toFinset = s.toFinset := by
        ext x; simp [ha]
      by_cases hp : p a
      · rw [Multiset.countP_cons_of_pos _ hp, ih, hfin]
        have hmem : a ∈ s.toFinset.filter p :=
          Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ha, hp⟩
        rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
        simp only [Multiset.count_cons_self]
        have hsum : ∑ x ∈ (s.toFinset.filter p).erase a, Multiset.count x (a ::ₘ s) =
            ∑ x ∈ (s.toFinset.filter p).erase a, Multiset.count x s := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hx)]
        rw [hsum]; omega
      · rw [Multiset.countP_cons_of_neg _ hp, ih, hfin]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hne : x ≠ a := fun h ↦ hp (h ▸ (Finset.mem_filter.mp hx).2)
        rw [Multiset.count_cons_of_ne hne]
    · have hfin : (a ::ₘ s).toFinset = insert a s.toFinset := by
        ext x; simp
      have ha_not : a ∉ s.toFinset := by simpa using ha
      by_cases hp : p a
      · have hfilt : (insert a s.toFinset).filter p = insert a (s.toFinset.filter p) := by
          rw [Finset.filter_insert]; simp [hp]
        rw [Multiset.countP_cons_of_pos _ hp, ih, hfin, hfilt,
          Finset.sum_insert (fun h ↦ ha_not (Finset.mem_filter.mp h).1)]
        have h0 : Multiset.count a (a ::ₘ s) = 1 := by
          rw [Multiset.count_cons_self, Multiset.count_eq_zero.mpr ha]
        rw [h0]
        have hsum : ∑ x ∈ s.toFinset.filter p, Multiset.count x (a ::ₘ s) =
            ∑ x ∈ s.toFinset.filter p, Multiset.count x s := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hne : x ≠ a := fun h ↦ ha_not (h ▸ (Finset.mem_filter.mp hx).1)
          rw [Multiset.count_cons_of_ne hne]
        rw [hsum, add_comm]
      · have hfilt : (insert a s.toFinset).filter p = s.toFinset.filter p := by
          rw [Finset.filter_insert]; simp [hp]
        rw [Multiset.countP_cons_of_neg _ hp, ih, hfin, hfilt]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hne : x ≠ a := fun h ↦ ha_not (h ▸ (Finset.mem_filter.mp hx).1)
        rw [Multiset.count_cons_of_ne hne]

/-- Expresses `internalRootCount P` as a sum of root multiplicities over internal roots. -/
theorem internalRootCount_eq_sum_rootMultiplicity (P : ℂ[X]) :
    internalRootCount P =
      ∑ z ∈ P.roots.toFinset with ‖z‖ < 1, P.rootMultiplicity z := by
  classical
  rw [internalRootCount, countP_eq_sum_count]
  refine Finset.sum_congr rfl fun z _ ↦ Polynomial.count_roots P

/-- Expresses `unimodularRootCount P` as a sum of root multiplicities over unimodular roots. -/
theorem unimodularRootCount_eq_sum_rootMultiplicity (P : ℂ[X]) :
    unimodularRootCount P =
      ∑ z ∈ P.roots.toFinset with ‖z‖ = 1, P.rootMultiplicity z := by
  classical
  rw [unimodularRootCount, countP_eq_sum_count]
  refine Finset.sum_congr rfl fun z _ ↦ Polynomial.count_roots P

/-- Expresses `externalRootCount P` as a sum of root multiplicities over external roots. -/
theorem externalRootCount_eq_sum_rootMultiplicity (P : ℂ[X]) :
    externalRootCount P =
      ∑ z ∈ P.roots.toFinset with 1 < ‖z‖, P.rootMultiplicity z := by
  classical
  rw [externalRootCount, countP_eq_sum_count]
  refine Finset.sum_congr rfl fun z _ ↦ Polynomial.count_roots P

/-- For every complex polynomial `P`, `I(P) + U(P) + O(P) = deg(P)`. -/
theorem internalRootCount_add_unimodularRootCount_add_externalRootCount (P : ℂ[X]) :
    internalRootCount P + unimodularRootCount P + externalRootCount P = P.natDegree := by
  classical
  have hcard : P.roots.card = P.natDegree := (IsAlgClosed.splits P).natDegree_eq_card_roots.symm
  rw [← hcard, internalRootCount, unimodularRootCount, externalRootCount]
  clear hcard
  induction P.roots using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    rcases lt_trichotomy ‖z‖ 1 with hlt | heq | hgt
    · have hne : ‖z‖ ≠ 1 := ne_of_lt hlt
      have hngt : ¬ (1 < ‖z‖) := not_lt.mpr hlt.le
      simp only [Multiset.countP_cons, hlt, hne, hngt, ↓reduceIte, Multiset.card_cons]
      omega
    · simp only [Multiset.countP_cons, heq, lt_irrefl, ↓reduceIte, Multiset.card_cons]
      omega
    · have hnlt : ¬ (‖z‖ < 1) := not_lt.mpr hgt.le
      have hne : ‖z‖ ≠ 1 := ne_of_gt hgt
      simp only [Multiset.countP_cons, hnlt, hne, hgt, ↓reduceIte, Multiset.card_cons]
      omega

/-- Additivity `I(P₁ P₂) = I(P₁) + I(P₂)` for nonzero polynomials. -/
theorem internalRootCount_mul {P₁ P₂ : ℂ[X]} (h₁ : P₁ ≠ 0) (h₂ : P₂ ≠ 0) :
    internalRootCount (P₁ * P₂) = internalRootCount P₁ + internalRootCount P₂ := by
  classical
  simp only [internalRootCount, Polynomial.roots_mul (mul_ne_zero h₁ h₂), Multiset.countP_add]

/-- Additivity `U(P₁ P₂) = U(P₁) + U(P₂)` for nonzero polynomials. -/
theorem unimodularRootCount_mul {P₁ P₂ : ℂ[X]} (h₁ : P₁ ≠ 0) (h₂ : P₂ ≠ 0) :
    unimodularRootCount (P₁ * P₂) = unimodularRootCount P₁ + unimodularRootCount P₂ := by
  classical
  simp only [unimodularRootCount, Polynomial.roots_mul (mul_ne_zero h₁ h₂), Multiset.countP_add]

/-- Additivity `O(P₁ P₂) = O(P₁) + O(P₂)` for nonzero polynomials. -/
theorem externalRootCount_mul {P₁ P₂ : ℂ[X]} (h₁ : P₁ ≠ 0) (h₂ : P₂ ≠ 0) :
    externalRootCount (P₁ * P₂) = externalRootCount P₁ + externalRootCount P₂ := by
  classical
  simp only [externalRootCount, Polynomial.roots_mul (mul_ne_zero h₁ h₂), Multiset.countP_add]

/-- Scaling by a nonzero constant preserves `internalRootCount`. -/
theorem internalRootCount_C_mul {c : ℂ} (hc : c ≠ 0) (P : ℂ[X]) :
    internalRootCount (C c * P) = internalRootCount P := by
  by_cases hP : P = 0
  · simp [hP]
  · rw [internalRootCount_mul (C_ne_zero.mpr hc) hP, internalRootCount_C, zero_add]

/-- Scaling by a nonzero constant preserves `unimodularRootCount`. -/
theorem unimodularRootCount_C_mul {c : ℂ} (hc : c ≠ 0) (P : ℂ[X]) :
    unimodularRootCount (C c * P) = unimodularRootCount P := by
  by_cases hP : P = 0
  · simp [hP]
  · rw [unimodularRootCount_mul (C_ne_zero.mpr hc) hP, unimodularRootCount_C, zero_add]

/-- Scaling by a nonzero constant preserves `externalRootCount`. -/
theorem externalRootCount_C_mul {c : ℂ} (hc : c ≠ 0) (P : ℂ[X]) :
    externalRootCount (C c * P) = externalRootCount P := by
  by_cases hP : P = 0
  · simp [hP]
  · rw [externalRootCount_mul (C_ne_zero.mpr hc) hP, externalRootCount_C, zero_add]

/-- For a nonzero self-reciprocal polynomial `P : ℂ[X]`, `z` and `z⁻¹` have the same root
multiplicity for every `z ≠ 0`. -/
theorem rootMultiplicity_inv_of_isSelfReciprocal {P : ℂ[X]} (hP : P.IsSelfReciprocal) {z : ℂ}
    (hz : z ≠ 0) : P.rootMultiplicity z⁻¹ = P.rootMultiplicity z := by
  conv_lhs => rw [← hP.reverse_eq]
  exact Polynomial.rootMultiplicity_reverse P hz

/-- For a nonzero self-reciprocal polynomial `P : ℂ[X]`, the number of internal roots equals the
number of external roots: `I(P) = O(P)`. -/
theorem internalRootCount_eq_externalRootCount_of_isSelfReciprocal {P : ℂ[X]}
    (hP : P.IsSelfReciprocal) (hP0 : P ≠ 0) :
    internalRootCount P = externalRootCount P := by
  classical
  rw [internalRootCount_eq_sum_rootMultiplicity, externalRootCount_eq_sum_rootMultiplicity]
  refine Finset.sum_nbij (fun z ↦ z⁻¹) ?_ ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hP0] at hz ⊢
    have hz0 : z ≠ 0 := by
      intro h; rw [h] at hz; exact hP.eval_zero_ne_zero hP0 hz.1
    refine ⟨(hP.isRoot_inv_iff hz0).mp hz.1, ?_⟩
    rw [norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.mpr hz0)).mpr hz.2
  · intro z₁ _ z₂ _ h
    exact inv_injective h
  · intro w hw
    simp only [Finset.mem_coe, Finset.mem_filter, Multiset.mem_toFinset,
      Polynomial.mem_roots hP0] at hw
    have hw0 : w ≠ 0 := by
      intro h; rw [h, norm_zero] at hw; linarith [hw.2]
    refine ⟨w⁻¹, ?_, inv_inv w⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hP0]
    refine ⟨(hP.isRoot_inv_iff hw0).mp hw.1, ?_⟩
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ hw.2
  · intro z hz
    simp only [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hP0] at hz
    have hz0 : z ≠ 0 := by
      intro h; rw [h] at hz; exact hP.eval_zero_ne_zero hP0 hz.1
    exact (rootMultiplicity_inv_of_isSelfReciprocal hP hz0).symm

/-- The ratio `C(P) = (I(P) + O(P)) / deg(P)` of the number of nonunimodular complex zeros of `P`
to its degree. -/
noncomputable def nonunimodularRatio (P : ℂ[X]) : ℝ :=
  ((internalRootCount P + externalRootCount P : ℕ) : ℝ) / (P.natDegree : ℝ)

/-- Unfolding identity for `nonunimodularRatio`. -/
theorem nonunimodularRatio_def (P : ℂ[X]) :
    nonunimodularRatio P =
      ((internalRootCount P + externalRootCount P : ℕ) : ℝ) / (P.natDegree : ℝ) := by
  rfl

/-- For a nonzero self-reciprocal polynomial `P`, `C(P) = 2 * O(P) / deg(P)`. -/
theorem nonunimodularRatio_eq_two_mul_externalRootCount {P : ℂ[X]} (hP : P.IsSelfReciprocal)
    (hP0 : P ≠ 0) :
    nonunimodularRatio P = 2 * (externalRootCount P : ℝ) / (P.natDegree : ℝ) := by
  rw [nonunimodularRatio_def, internalRootCount_eq_externalRootCount_of_isSelfReciprocal hP hP0]
  push_cast
  ring

/-- For a nonzero self-reciprocal polynomial `P`, `C(P) = 2 * I(P) / deg(P)`. -/
theorem nonunimodularRatio_eq_two_mul_internalRootCount {P : ℂ[X]} (hP : P.IsSelfReciprocal)
    (hP0 : P ≠ 0) :
    nonunimodularRatio P = 2 * (internalRootCount P : ℝ) / (P.natDegree : ℝ) := by
  rw [nonunimodularRatio_eq_two_mul_externalRootCount hP hP0,
    internalRootCount_eq_externalRootCount_of_isSelfReciprocal hP hP0]

/-- For a polynomial `P` of positive degree, `C(P) = 1 - U(P) / deg(P)`. -/
theorem nonunimodularRatio_eq_one_sub_unimodular {P : ℂ[X]} (hdeg : 0 < P.natDegree) :
    nonunimodularRatio P = 1 - (unimodularRootCount P : ℝ) / (P.natDegree : ℝ) := by
  have hsum := internalRootCount_add_unimodularRootCount_add_externalRootCount P
  have hd : (P.natDegree : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdeg)
  rw [nonunimodularRatio_def]
  have hcast : ((internalRootCount P + externalRootCount P : ℕ) : ℝ) =
      (P.natDegree : ℝ) - (unimodularRootCount P : ℝ) := by
    have : internalRootCount P + externalRootCount P + unimodularRootCount P = P.natDegree := by
      omega
    have h1 : ((internalRootCount P + externalRootCount P + unimodularRootCount P : ℕ) : ℝ) =
        (P.natDegree : ℝ) := by exact_mod_cast this
    push_cast at h1 ⊢
    linarith
  rw [hcast, sub_div, div_self hd]

/-- Non-negativity `0 ≤ C(P)`. -/
theorem nonunimodularRatio_nonneg (P : ℂ[X]) : 0 ≤ nonunimodularRatio P := by
  rw [nonunimodularRatio_def]
  positivity

/-- Upper bound `C(P) ≤ 1` for every polynomial `P`. -/
theorem nonunimodularRatio_le_one (P : ℂ[X]) : nonunimodularRatio P ≤ 1 := by
  by_cases hdeg : P.natDegree = 0
  · rw [nonunimodularRatio_def, hdeg]; simp
  · rw [nonunimodularRatio_eq_one_sub_unimodular (Nat.pos_of_ne_zero hdeg)]
    have : (0 : ℝ) ≤ (unimodularRootCount P : ℝ) / (P.natDegree : ℝ) := by positivity
    linarith

end RootCounts

section PisotSalem

/-- Helper: every root of a separable complex polynomial has multiplicity `1`. -/
private lemma rootMultiplicity_eq_one_of_separable {P : ℂ[X]} (hsep : P.Separable) {z : ℂ}
    (hz : z ∈ P.roots) : P.rootMultiplicity z = 1 := by
  rw [← Polynomial.count_roots]
  exact Multiset.count_eq_one_of_mem (Polynomial.nodup_roots hsep) hz

/-- Helper: evaluating a `ℚ[X]` polynomial at `(β : ℂ)` equals the cast of its real value. -/
private lemma eval₂_rat_complex_ofReal (p : ℚ[X]) (β : ℝ) :
    p.eval₂ (algebraMap ℚ ℂ) (β : ℂ) = ((aeval β p : ℝ) : ℂ) := by
  rw [Polynomial.aeval_def]
  have hcomp : Complex.ofRealHom.comp (algebraMap ℚ ℝ) = algebraMap ℚ ℂ :=
    RingHom.ext fun q ↦ by simp
  rw [← hcomp]
  exact (Polynomial.hom_eval₂ p (algebraMap ℚ ℝ) Complex.ofRealHom β).symm

/-- Every Pisot number `β` (`TauCeti.IsPisot β`) has minimal polynomial `P` over `ℚ` (mapped to
`ℂ`) of degree `d` satisfying `I(P) = d - 1`, `O(P) = 1`, and `U(P) = 0`. -/
theorem isPisot_rootCounts {β : ℝ} (hβ : TauCeti.IsPisot β) :
    let P : ℂ[X] := (minpoly ℚ β).map (algebraMap ℚ ℂ)
    internalRootCount P = (minpoly ℚ β).natDegree - 1 ∧
      externalRootCount P = 1 ∧ unimodularRootCount P = 0 := by
  classical
  intro P
  have hint : IsIntegral ℚ β := hβ.isIntegral.tower_top
  have hmon : (minpoly ℚ β).Monic := minpoly.monic hint
  have hPmon : P.Monic := hmon.map (algebraMap ℚ ℂ)
  have hP0 : P ≠ 0 := hPmon.ne_zero
  have hdeg : P.natDegree = (minpoly ℚ β).natDegree := hmon.natDegree_map (algebraMap ℚ ℂ)
  have hsep : P.Separable := (minpoly.irreducible hint).separable.map
  have hβ_root : (β : ℂ) ∈ P.roots := by
    rw [Polynomial.mem_roots hP0, Polynomial.IsRoot.def, Polynomial.eval_map,
      eval₂_rat_complex_ofReal, minpoly.aeval ℚ β, Complex.ofReal_zero]
  have hβ_norm : 1 < ‖(β : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_trans zero_lt_one hβ.one_lt)]
    exact hβ.one_lt
  have hothers : ∀ z ∈ P.roots, z ≠ (β : ℂ) → ‖z‖ < 1 := by
    intro z hz hne
    have hz' : z ∈ (minpoly ℚ β).aroots ℂ := hz
    exact ((TauCeti.isPisot_iff_minpoly_rat).mp hβ).2.2 z hz' hne
  have hO : externalRootCount P = 1 := by
    rw [externalRootCount_eq_sum_rootMultiplicity]
    have hfilt : P.roots.toFinset.filter (fun z ↦ 1 < ‖z‖) = {(β : ℂ)} := by
      ext z
      simp only [Finset.mem_filter, Multiset.mem_toFinset, Finset.mem_singleton]
      refine ⟨fun ⟨hz, hgt⟩ ↦ ?_, fun h ↦ h ▸ ⟨hβ_root, hβ_norm⟩⟩
      by_contra hne
      linarith [hothers z hz hne]
    rw [hfilt, Finset.sum_singleton]
    exact rootMultiplicity_eq_one_of_separable hsep hβ_root
  have hU : unimodularRootCount P = 0 := by
    rw [unimodularRootCount_eq_sum_rootMultiplicity]
    refine Finset.sum_eq_zero fun z hz ↦ ?_
    simp only [Finset.mem_filter, Multiset.mem_toFinset] at hz
    by_cases hne : z = (β : ℂ)
    · linarith [hne ▸ hz.2, hβ_norm]
    · linarith [hothers z hz.1 hne, hz.2]
  have hsum := internalRootCount_add_unimodularRootCount_add_externalRootCount P
  rw [hdeg, hO, hU] at hsum
  exact ⟨by omega, hO, hU⟩

/-- Every Salem number `β` (`Real.IsSalem β`) has minimal polynomial `P` over `ℚ` (mapped to `ℂ`)
of degree `d` that is self-reciprocal and satisfies `I(P) = 1`, `O(P) = 1`, and `U(P) = d - 2`. -/
theorem isSalem_rootCounts {β : ℝ} (hβ : β.IsSalem) :
    let P : ℂ[X] := (minpoly ℚ β).map (algebraMap ℚ ℂ)
    P.IsSelfReciprocal ∧ internalRootCount P = 1 ∧ externalRootCount P = 1 ∧
      unimodularRootCount P = (minpoly ℚ β).natDegree - 2 := by
  classical
  intro P
  have hint : IsIntegral ℚ β := hβ.isIntegral.tower_top
  have hmon : (minpoly ℚ β).Monic := minpoly.monic hint
  have hPmon : P.Monic := hmon.map (algebraMap ℚ ℂ)
  have hP0 : P ≠ 0 := hPmon.ne_zero
  have hdeg : P.natDegree = (minpoly ℚ β).natDegree := hmon.natDegree_map (algebraMap ℚ ℂ)
  have hsep : P.Separable := (minpoly.irreducible hint).separable.map
  have hβ_root : (β : ℂ) ∈ P.roots := by
    rw [Polynomial.mem_roots hP0, Polynomial.IsRoot.def, Polynomial.eval_map,
      eval₂_rat_complex_ofReal, minpoly.aeval ℚ β, Complex.ofReal_zero]
  have hβ_norm : 1 < ‖(β : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hβ.pos]; exact hβ.one_lt
  have hrootSet_eq : ∀ z : ℂ, z ∈ P.roots ↔ z ∈ (minpoly ℚ β).rootSet ℂ := by
    intro z
    rw [Polynomial.rootSet_def, Finset.mem_coe, Multiset.mem_toFinset]
  have hI : internalRootCount P = 1 := by
    rw [internalRootCount_eq_sum_rootMultiplicity]
    have hfilt : P.roots.toFinset.filter (fun z ↦ ‖z‖ < 1) = {(β : ℂ)⁻¹} := by
      ext z
      simp only [Finset.mem_filter, Multiset.mem_toFinset, Finset.mem_singleton, hrootSet_eq]
      exact hβ.mem_rootSet_minpoly_and_norm_lt_one_iff
    have hinv_root : (β : ℂ)⁻¹ ∈ P.roots := by
      rw [hrootSet_eq]
      exact (hβ.mem_rootSet_minpoly_and_norm_lt_one_iff.mpr rfl).1
    rw [hfilt, Finset.sum_singleton]
    exact rootMultiplicity_eq_one_of_separable hsep hinv_root
  have hO : externalRootCount P = 1 := by
    rw [externalRootCount_eq_sum_rootMultiplicity]
    have hfilt : P.roots.toFinset.filter (fun z ↦ 1 < ‖z‖) = {(β : ℂ)} := by
      ext z
      simp only [Finset.mem_filter, Multiset.mem_toFinset, Finset.mem_singleton]
      refine ⟨fun ⟨hz, hgt⟩ ↦ ?_, fun h ↦ h ▸ ⟨hβ_root, hβ_norm⟩⟩
      by_contra hne
      have hle := hβ.norm_le_one ((hrootSet_eq z).mp hz) hne
      linarith
    rw [hfilt, Finset.sum_singleton]
    exact rootMultiplicity_eq_one_of_separable hsep hβ_root
  have hself : P.IsSelfReciprocal := by
    rw [Polynomial.isSelfReciprocal_iff]
    obtain ⟨q, hq⟩ := hβ.minpoly_rat_dvd_reverse
    have hrev_deg : (minpoly ℚ β).reverse.natDegree ≤ (minpoly ℚ β).natDegree :=
      Polynomial.natDegree_reflect_le_of_natDegree_le le_rfl
    have hq0 : q ≠ 0 := by
      intro h; rw [h, mul_zero] at hq
      have hrev_ne : (minpoly ℚ β).reverse ≠ 0 := by
        intro hr
        have h0 := congr_arg (Polynomial.eval 0) hr
        rw [Polynomial.eval_zero_reverse, Polynomial.eval_zero, hmon.leadingCoeff] at h0
        exact one_ne_zero h0
      exact hrev_ne hq
    have hq_deg : q.natDegree = 0 := by
      have hmul := Polynomial.natDegree_mul (minpoly.ne_zero hint) hq0
      rw [← hq] at hmul
      omega
    have hqC : q = C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq_deg
    have hrev_eval1 : ((minpoly ℚ β).reverse).eval 1 = (minpoly ℚ β).eval 1 := by
      have := Polynomial.eval_reverse_of_ne_zero (minpoly ℚ β) (one_ne_zero (α := ℚ))
      simp [this]
    have heval1_ne : (minpoly ℚ β).eval 1 ≠ 0 := by
      intro h1
      have h1mem : (1 : ℂ) ∈ (minpoly ℚ β).rootSet ℂ := by
        rw [Polynomial.mem_rootSet_of_ne (minpoly.ne_zero hint), Polynomial.aeval_def]
        have hmap : (minpoly ℚ β).eval₂ (algebraMap ℚ ℂ) 1 =
            (algebraMap ℚ ℂ) ((minpoly ℚ β).eval 1) := by
          simp
        rw [hmap, h1, map_zero]
      have h1ne := hβ.ne_of_mem_rootSet_minpoly_of_le_one h1mem (q := 1) (by norm_num)
      exact h1ne (by simp)
    have hq1 : q.coeff 0 = 1 := by
      have h1 := congr_arg (Polynomial.eval 1) hq
      rw [hrev_eval1, hqC, Polynomial.eval_mul, Polynomial.eval_C] at h1
      exact mul_left_cancel₀ heval1_ne (by simpa [mul_comm] using h1.symm)
    have hrev_rat : (minpoly ℚ β).reverse = minpoly ℚ β := by
      rw [hq, hqC, hq1, C_1, mul_one]
    have hmap_rev : P.reverse = (minpoly ℚ β).reverse.map (algebraMap ℚ ℂ) := by
      ext k
      simp only [P, Polynomial.coeff_reverse, Polynomial.coeff_map, hdeg]
    rw [hmap_rev, hrev_rat]
  have hsum := internalRootCount_add_unimodularRootCount_add_externalRootCount P
  rw [hdeg, hI, hO] at hsum
  exact ⟨hself, hI, hO, by omega⟩

/-- Bidirectional root-count characterization of Pisot numbers (Section 1, lines 240–242):
`β : ℝ` is a Pisot number if and only if `1 < β`, `β` is an algebraic integer, and its minimal
polynomial `P` over `ℚ` (mapped to `ℂ`) of degree `d` satisfies `I(P) = d - 1`. -/
theorem isPisot_iff_internalRootCount {β : ℝ} :
    TauCeti.IsPisot β ↔
      1 < β ∧ IsIntegral ℤ β ∧
        internalRootCount ((minpoly ℚ β).map (algebraMap ℚ ℂ)) =
          (minpoly ℚ β).natDegree - 1 := by
  classical
  refine ⟨fun hβ ↦ ⟨hβ.one_lt, hβ.isIntegral, (isPisot_rootCounts hβ).1⟩, ?_⟩
  rintro ⟨h1, hintZ, hI⟩
  set P : ℂ[X] := (minpoly ℚ β).map (algebraMap ℚ ℂ)
  have hint : IsIntegral ℚ β := hintZ.tower_top
  have hmon : (minpoly ℚ β).Monic := minpoly.monic hint
  have hP0 : P ≠ 0 := (hmon.map (algebraMap ℚ ℂ)).ne_zero
  have hdeg : P.natDegree = (minpoly ℚ β).natDegree := hmon.natDegree_map (algebraMap ℚ ℂ)
  have hd_pos : 0 < (minpoly ℚ β).natDegree := minpoly.natDegree_pos hint
  have hβ_root : (β : ℂ) ∈ P.roots := by
    rw [Polynomial.mem_roots hP0, Polynomial.IsRoot.def, Polynomial.eval_map,
      eval₂_rat_complex_ofReal, minpoly.aeval ℚ β, Complex.ofReal_zero]
  have hβ_norm : 1 < ‖(β : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_trans zero_lt_one h1)]
    exact h1
  have hβ_mem : (β : ℂ) ∈ P.roots.toFinset.filter (fun z ↦ 1 < ‖z‖) :=
    Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hβ_root, hβ_norm⟩
  have hO_ge : 1 ≤ externalRootCount P := by
    rw [externalRootCount_eq_sum_rootMultiplicity]
    exact le_trans
      (Nat.succ_le_of_lt ((Polynomial.rootMultiplicity_pos hP0).mpr
        ((Polynomial.mem_roots hP0).mp hβ_root)))
      (Finset.single_le_sum (f := fun z ↦ P.rootMultiplicity z) (fun _ _ ↦ Nat.zero_le _) hβ_mem)
  have hsum := internalRootCount_add_unimodularRootCount_add_externalRootCount P
  have hO_eq : externalRootCount P = 1 := by omega
  have hU_eq : unimodularRootCount P = 0 := by omega
  refine TauCeti.isPisot_iff_rootSet_minpoly_rat.mpr ⟨h1, hintZ, fun γ hγ hne ↦ ?_⟩
  have hγ_root : γ ∈ P.roots := by
    rwa [Polynomial.rootSet_def, Finset.mem_coe, Multiset.mem_toFinset] at hγ
  by_contra hge
  push Not at hge
  rcases lt_or_eq_of_le hge with hgt | heq
  · have hγ_mem : γ ∈ P.roots.toFinset.filter (fun z ↦ 1 < ‖z‖) :=
      Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hγ_root, hgt⟩
    have hsub : ({(β : ℂ), γ} : Finset ℂ) ⊆ P.roots.toFinset.filter (fun z ↦ 1 < ‖z‖) :=
      fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hβ_mem
        · rcases Finset.mem_singleton.mp hz' with rfl
          exact hγ_mem
    have h2 : 2 ≤ externalRootCount P := by
      rw [externalRootCount_eq_sum_rootMultiplicity]
      calc 2 = ({(β : ℂ), γ} : Finset ℂ).card := (Finset.card_pair hne.symm).symm
        _ = ∑ _ ∈ ({(β : ℂ), γ} : Finset ℂ), 1 := by simp
        _ ≤ ∑ z ∈ ({(β : ℂ), γ} : Finset ℂ), P.rootMultiplicity z :=
            Finset.sum_le_sum fun z hz ↦ Nat.succ_le_of_lt
              ((Polynomial.rootMultiplicity_pos hP0).mpr
                ((Polynomial.mem_roots hP0).mp
                  (Multiset.mem_toFinset.mp (Finset.mem_filter.mp (hsub hz)).1)))
        _ ≤ _ := Finset.sum_le_sum_of_subset hsub
    omega
  · have hγ_mem : γ ∈ P.roots.toFinset.filter (fun z ↦ ‖z‖ = 1) :=
      Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hγ_root, heq.symm⟩
    have h1U : 1 ≤ unimodularRootCount P := by
      rw [unimodularRootCount_eq_sum_rootMultiplicity]
      exact le_trans
        (Nat.succ_le_of_lt ((Polynomial.rootMultiplicity_pos hP0).mpr
          ((Polynomial.mem_roots hP0).mp hγ_root)))
        (Finset.single_le_sum (f := fun z ↦ P.rootMultiplicity z) (fun _ _ ↦ Nat.zero_le _) hγ_mem)
    omega

/-- Bidirectional root-count characterization of Salem numbers (Section 1, lines 242–247):
`β : ℝ` is a Salem number if and only if `1 < β`, `β` is an algebraic integer, and its minimal
polynomial `P` over `ℚ` (mapped to `ℂ`) of degree `d` satisfies `0 < U(P)`, `I(P) = 1`, `O(P) = 1`,
and `U(P) = d - 2`. -/
theorem isSalem_iff_rootCounts {β : ℝ} :
    β.IsSalem ↔
      1 < β ∧ IsIntegral ℤ β ∧
        let P : ℂ[X] := (minpoly ℚ β).map (algebraMap ℚ ℂ)
        0 < unimodularRootCount P ∧ internalRootCount P = 1 ∧ externalRootCount P = 1 ∧
          unimodularRootCount P = (minpoly ℚ β).natDegree - 2 := by
  classical
  refine ⟨fun hβ ↦ ?_, ?_⟩
  · obtain ⟨_, hI, hO, hU⟩ := isSalem_rootCounts hβ
    have hd4 : 4 ≤ (minpoly ℚ β).natDegree := hβ.four_le_natDegree_minpoly
    exact ⟨hβ.one_lt, hβ.isIntegral, by omega, hI, hO, hU⟩
  · rintro ⟨h1, hintZ, hU_pos, _, hO, _⟩
    set P : ℂ[X] := (minpoly ℚ β).map (algebraMap ℚ ℂ)
    have hint : IsIntegral ℚ β := hintZ.tower_top
    have hmon : (minpoly ℚ β).Monic := minpoly.monic hint
    have hP0 : P ≠ 0 := (hmon.map (algebraMap ℚ ℂ)).ne_zero
    have hβ_root : (β : ℂ) ∈ P.roots := by
      rw [Polynomial.mem_roots hP0, Polynomial.IsRoot.def, Polynomial.eval_map,
        eval₂_rat_complex_ofReal, minpoly.aeval ℚ β, Complex.ofReal_zero]
    have hβ_norm : 1 < ‖(β : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (lt_trans zero_lt_one h1)]
      exact h1
    have hβ_mem : (β : ℂ) ∈ P.roots.toFinset.filter (fun z ↦ 1 < ‖z‖) :=
      Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hβ_root, hβ_norm⟩
    have hex_unit : ∃ γ ∈ (minpoly ℚ β).rootSet ℂ, ‖γ‖ = 1 := by
      rw [unimodularRootCount_eq_sum_rootMultiplicity] at hU_pos
      obtain ⟨γ, hγ_mem, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hU_pos.ne'
      obtain ⟨hγ_r, hγ_n⟩ := Finset.mem_filter.mp hγ_mem
      refine ⟨γ, ?_, hγ_n⟩
      rwa [Polynomial.rootSet_def, Finset.mem_coe]
    refine Real.isSalem_iff.mpr ⟨h1, ⟨hintZ, fun γ hγ hne ↦ ?_⟩, hex_unit⟩
    have hγ_root : γ ∈ P.roots := by
      rwa [Polynomial.rootSet_def, Finset.mem_coe, Multiset.mem_toFinset] at hγ
    by_contra hgt
    push Not at hgt
    have hγ_mem : γ ∈ P.roots.toFinset.filter (fun z ↦ 1 < ‖z‖) :=
      Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hγ_root, hgt⟩
    have hsub : ({(β : ℂ), γ} : Finset ℂ) ⊆ P.roots.toFinset.filter (fun z ↦ 1 < ‖z‖) :=
      fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hβ_mem
        · rcases Finset.mem_singleton.mp hz' with rfl
          exact hγ_mem
    have h2 : 2 ≤ externalRootCount P := by
      rw [externalRootCount_eq_sum_rootMultiplicity]
      calc 2 = ({(β : ℂ), γ} : Finset ℂ).card := (Finset.card_pair hne.symm).symm
        _ = ∑ _ ∈ ({(β : ℂ), γ} : Finset ℂ), 1 := by simp
        _ ≤ ∑ z ∈ ({(β : ℂ), γ} : Finset ℂ), P.rootMultiplicity z :=
            Finset.sum_le_sum fun z hz ↦ Nat.succ_le_of_lt
              ((Polynomial.rootMultiplicity_pos hP0).mpr
                ((Polynomial.mem_roots hP0).mp
                  (Multiset.mem_toFinset.mp (Finset.mem_filter.mp (hsub hz)).1)))
        _ ≤ _ := Finset.sum_le_sum_of_subset hsub
    omega

/-- Concrete non-vacuous Pisot witness: the quadratic Pisot unit `1 + √2` has minimal polynomial
of degree `2` with `I(P) = 1`, `O(P) = 1`, and `U(P) = 0`. -/
theorem pisot_one_add_sqrt_two_rootCounts :
    let P : ℂ[X] := (minpoly ℚ (1 + Real.sqrt 2)).map (algebraMap ℚ ℂ)
    internalRootCount P = 1 ∧ externalRootCount P = 1 ∧ unimodularRootCount P = 0 := by
  have h := isPisot_rootCounts TauCeti.isPisot_one_add_sqrt_two
  have hdeg : (minpoly ℚ (1 + Real.sqrt 2)).natDegree = 2 := by
    rw [TauCeti.isPisot_one_add_sqrt_two.isIntegral.natDegree_minpoly_rat_eq,
      minpoly_int_one_add_sqrt_two]
    compute_degree!
  dsimp only at h ⊢
  rw [hdeg] at h
  exact h

/-- Concrete non-vacuous Salem witness: the quartic Salem number `salemBeta1` (dominant root of
`X^4 - 4X^3 + 4X^2 - 4X + 1`) has self-reciprocal minimal polynomial with `I(P) = 1`, `O(P) = 1`,
and `U(P) = 2`. -/
theorem salem_salemBeta1_rootCounts :
    let P : ℂ[X] := (minpoly ℚ salemBeta1).map (algebraMap ℚ ℂ)
    P.IsSelfReciprocal ∧ internalRootCount P = 1 ∧ externalRootCount P = 1 ∧
      unimodularRootCount P = 2 := by
  have h := isSalem_rootCounts Real.isSalem_salemBeta1
  have hdeg : (minpoly ℚ salemBeta1).natDegree = 4 := by
    rw [Real.isSalem_salemBeta1.isIntegral.natDegree_minpoly_rat_eq, minpoly_int_salemBeta1,
      natDegree_salemQuarticPoly]
  dsimp only at h ⊢
  rw [hdeg] at h
  exact h

end PisotSalem

end Papers.arxiv_2509_01015
