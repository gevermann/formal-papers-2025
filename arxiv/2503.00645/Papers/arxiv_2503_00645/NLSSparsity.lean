module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jimmie Adriazola, Wei Zhu, Panayotis
   Kevrekidis, Alejandro Aceves, "Computer Assisted Discovery of Integrability via SILO: Sparse
   Identification of Lax Operators", arXiv:2503.00645 (v1), https://arxiv.org/abs/2503.00645v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00645.NLSLibraryDefs

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Sparsity Minimality of the Weak NLS Lax Pair in the 12-Matrix Library

Sparsity minimality proof (`thm:weakNLS2`, `main.tex:672-677, 790`) for Section 5 of Adriazola,
Zhu, Kevrekidis, and Aceves, *Computer Assisted Discovery of Integrability via SILO: Sparse
Identification of Lax Operators* (`arXiv:2503.00645v1`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`): Case (a) `L = 0`, Case (b) `P = 0`, Case (c)
`nlsLibraryLCount L = 1 ∧ nlsLibraryPCount P = 1`, and `nlsWeakTwo_sparsity_minimal`.

## Source correspondence

- `main.tex`, Section 5, line 790 (`thm:weakNLS2`).
-/

namespace Papers.arxiv_2503_00645

open scoped ContDiff SchwartzMap

public section
noncomputable section

private def bumpProfile : ℝ → ℂ :=
  fun x ↦ (((ContDiffBump.mk (c := (0 : ℝ)) 1 2 zero_lt_one one_lt_two) x : ℝ) : ℂ)

private lemma bumpProfile_contDiff : ContDiff ℝ ∞ bumpProfile :=
  Complex.ofRealCLM.contDiff.comp
    (ContDiffBump.mk (c := (0 : ℝ)) 1 2 zero_lt_one one_lt_two).contDiff

private lemma bumpProfile_hasCompactSupport : HasCompactSupport bumpProfile :=
  (ContDiffBump.mk (c := (0 : ℝ)) 1 2 zero_lt_one one_lt_two).hasCompactSupport.comp_left
    (g := Complex.ofReal) Complex.ofReal_zero

private lemma bumpProfile_eventuallyEq_one : bumpProfile =ᶠ[nhds 0] fun _ ↦ (1 : ℂ) := by
  filter_upwards [(ContDiffBump.mk (c := (0 : ℝ)) 1 2 zero_lt_one one_lt_two).eventuallyEq_one]
    with x hx; simp [bumpProfile, hx]

private lemma bumpProfile_zero : bumpProfile 0 = 1 := bumpProfile_eventuallyEq_one.eq_of_nhds

private lemma iteratedDeriv_two_bumpProfile_zero : iteratedDeriv 2 bumpProfile 0 = 0 := by
  rw [bumpProfile_eventuallyEq_one.iteratedDeriv_eq 2, iteratedDeriv_const]; simp

private def quadBumpProfile : ℝ → ℂ := fun x ↦ ((x : ℂ) ^ 2) * bumpProfile x

private lemma quadBumpProfile_contDiff : ContDiff ℝ ∞ quadBumpProfile :=
  ((Complex.ofRealCLM.contDiff).pow 2).mul bumpProfile_contDiff

private lemma quadBumpProfile_hasCompactSupport : HasCompactSupport quadBumpProfile :=
  bumpProfile_hasCompactSupport.mul_left

private lemma quadBumpProfile_zero : quadBumpProfile 0 = 0 := by simp [quadBumpProfile]

private lemma iteratedDeriv_two_quadBumpProfile_zero : iteratedDeriv 2 quadBumpProfile 0 = 2 := by
  have hev : quadBumpProfile =ᶠ[nhds 0] fun x : ℝ ↦ (x : ℂ) ^ 2 := by
    filter_upwards [bumpProfile_eventuallyEq_one] with x hx; simp [quadBumpProfile, hx]
  rw [hev.iteratedDeriv_eq 2, iteratedDeriv_succ, iteratedDeriv_one]
  have hd1 : deriv (fun x : ℝ ↦ (x : ℂ) ^ 2) = fun x : ℝ ↦ 2 * (x : ℂ) := funext fun x ↦ by
    simpa [two_mul] using ((Complex.ofRealCLM.hasDerivAt (x := x)).fun_pow 2).deriv
  rw [hd1]; simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul (2 : ℂ)).deriv

private lemma iteratedDeriv_two_zero_apply (x : ℝ) : iteratedDeriv 2 (0 : ℝ → ℂ) x = 0 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]; simp

/-- **Sparsity contradiction Case (a)** (`main.tex:790`): If `L = 0`, the weak Lax equation holds
identically for all fields and cannot reproduce the NLS equation. -/
theorem not_isWeakNLSLaxPair_of_lCount_zero {L : NLSLibraryL} {P : NLSLibraryP}
    (hL : nlsLibraryLCount L = 0) (β γ : ℝ) : ¬ IsWeakNLSLaxPair L P β γ := by
  intro hw; rw [isWeakNLSLaxPair_iff] at hw; simp only [nlsLibraryLCount_def] at hL
  have hL0 : ∀ φ w x i, nlsLibraryLOp L φ w x i = 0 := fun φ w x i ↦ by
    simp [nlsLibraryLOp_def, eq_zero_of_matNonzeroCount_eq_zero (M := L.σ₁) (by omega),
      eq_zero_of_matNonzeroCount_eq_zero (M := L.σ₂) (by omega),
      eq_zero_of_matNonzeroCount_eq_zero (M := L.σ₃) (by omega)]
  have hLDt0 : ∀ φ w x i, nlsLibraryLDtOp L φ w x i = 0 := fun φ w x i ↦ by
    simp [nlsLibraryLDtOp_def, eq_zero_of_matNonzeroCount_eq_zero (M := L.σ₂) (by omega),
      eq_zero_of_matNonzeroCount_eq_zero (M := L.σ₃) (by omega)]
  have hP0 : ∀ φ x i, nlsLibraryPOp P φ (fun _ _ ↦ 0) x i = 0 :=
    fun φ x i ↦ by simp [nlsLibraryPOp_def]
  have h0_eq := (hw bumpProfile 0 bumpProfile_contDiff bumpProfile_hasCompactSupport
    contDiff_const HasCompactSupport.zero |>.mp (fun u v i ↦ by simp [hLDt0, hL0, hP0])) 0
  have h1_eq := (hw bumpProfile bumpProfile bumpProfile_contDiff bumpProfile_hasCompactSupport
    bumpProfile_contDiff bumpProfile_hasCompactSupport |>.mp
    (fun u v i ↦ by simp [hLDt0, hL0, hP0])) 0
  simp only [Pi.zero_apply, mul_zero, bumpProfile_zero] at h0_eq h1_eq
  rw [← h0_eq] at h1_eq; simp at h1_eq

/-- **Sparsity contradiction Case (b)** (`main.tex:790`): If `P = 0`, then `[L, P] = 0`, so
`(ψ, 0)` trivially solves the weak Lax equation for every `ψ`, forcing `β = γ = 0`. -/
theorem not_isWeakNLSLaxPair_of_pCount_zero {L : NLSLibraryL} {P : NLSLibraryP}
    (hP : nlsLibraryPCount P = 0) {β γ : ℝ} (hne : β ≠ 0 ∨ γ ≠ 0) :
    ¬ IsWeakNLSLaxPair L P β γ := by
  intro hw; rw [isWeakNLSLaxPair_iff] at hw; simp only [nlsLibraryPCount_def] at hP
  have hPop0 : ∀ φ w x i, nlsLibraryPOp P φ w x i = 0 := fun φ w x i ↦ by
    simp [nlsLibraryPOp_def, eq_zero_of_matNonzeroCount_eq_zero (M := P.σ₄) (by omega),
      eq_zero_of_matNonzeroCount_eq_zero (M := P.σ₅) (by omega),
      eq_zero_of_matNonzeroCount_eq_zero (M := P.σ₆) (by omega),
      eq_zero_of_matNonzeroCount_eq_zero (M := P.σ₇) (by omega),
      eq_zero_of_matNonzeroCount_eq_zero (M := P.σ₈) (by omega),
      eq_zero_of_matNonzeroCount_eq_zero (M := P.σ₉) (by omega),
      eq_zero_of_matNonzeroCount_eq_zero (M := P.σ₁₀) (by omega),
      eq_zero_of_matNonzeroCount_eq_zero (M := P.σ₁₁) (by omega),
      eq_zero_of_matNonzeroCount_eq_zero (M := P.σ₁₂) (by omega)]
  have hL0 : ∀ φ x i, nlsLibraryLOp L φ (fun _ _ ↦ 0) x i = 0 :=
    fun φ x i ↦ by simp [nlsLibraryLOp_def, deriv_const]
  have hLDt0 : ∀ w x i, nlsLibraryLDtOp L 0 w x i = 0 := fun w x i ↦ by simp [nlsLibraryLDtOp_def]
  have hquad := (hw quadBumpProfile 0 quadBumpProfile_contDiff quadBumpProfile_hasCompactSupport
    contDiff_const HasCompactSupport.zero |>.mp (fun u v i ↦ by simp [hLDt0, hPop0, hL0])) 0
  simp only [Pi.zero_apply, mul_zero, quadBumpProfile_zero, Complex.normSq_zero,
    Complex.ofReal_zero, add_zero, iteratedDeriv_two_quadBumpProfile_zero] at hquad
  have hbump := (hw bumpProfile 0 bumpProfile_contDiff bumpProfile_hasCompactSupport
    contDiff_const HasCompactSupport.zero |>.mp (fun u v i ↦ by simp [hLDt0, hPop0, hL0])) 0
  simp only [Pi.zero_apply, mul_zero, iteratedDeriv_two_bumpProfile_zero,
    bumpProfile_zero, Complex.normSq_one, Complex.ofReal_one, mul_one, zero_add] at hbump
  rcases hne with h | h
  · exact h (by exact_mod_cast (by linear_combination -hquad / 2 : (β : ℂ) = 0))
  · exact h (by exact_mod_cast (by linear_combination -hbump : (γ : ℂ) = 0))

private lemma contDiff_normSq_complex {n : ℕ∞ω} {φ : ℝ → ℂ} (hφ : ContDiff ℝ n φ) :
    ContDiff ℝ n (fun x ↦ (Complex.normSq (φ x) : ℂ)) := by
  have heq : (fun x ↦ (Complex.normSq (φ x) : ℂ)) = fun x ↦ φ x * (starRingEnd ℂ ∘ φ) x :=
    funext fun x ↦ by rw [Complex.normSq_eq_conj_mul_self, mul_comm]; rfl
  rw [heq]; exact hφ.mul (Complex.conjCLE.contDiff.comp hφ)

private lemma contDiff_iteratedDeriv_infty (m : ℕ) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (iteratedDeriv m f) := by rw [iteratedDeriv_eq_iterate]; exact hf.iterate_deriv m

private lemma hasCompactSupport_iteratedDeriv (m : ℕ) {f : ℝ → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (iteratedDeriv m f) := by
  induction m with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ m ih => rw [iteratedDeriv_succ]; exact ih.deriv

private lemma integrable_nlsLibraryLDtOp (L : NLSLibraryL) {φ : ℝ → ℂ}
    (hφ_cd : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ) (u v : 𝓢(ℝ, ℂ)) (i : Fin 2) :
    MeasureTheory.Integrable (fun x ↦ nlsLibraryLDtOp L φ ![u, v] x i) MeasureTheory.volume := by
  have hc : Continuous (fun x ↦ nlsLibraryLDtOp L φ ![u, v] x i) := by
    simp only [nlsLibraryLDtOp_def, Fin.sum_univ_two]
    exact (((continuous_const.mul hφ_cd.continuous).mul (u.smooth (⊤ : ℕ∞)).continuous).add
      ((continuous_const.mul (Complex.conjCLE.contDiff.comp hφ_cd).continuous).mul
        (u.smooth (⊤ : ℕ∞)).continuous)).add
      (((continuous_const.mul hφ_cd.continuous).mul (v.smooth (⊤ : ℕ∞)).continuous).add
      ((continuous_const.mul (Complex.conjCLE.contDiff.comp hφ_cd).continuous).mul
        (v.smooth (⊤ : ℕ∞)).continuous))
  have hs : HasCompactSupport (fun x ↦ nlsLibraryLDtOp L φ ![u, v] x i) := by
    have hφs : HasCompactSupport (fun x ↦ star (φ x)) :=
      hφ_supp.comp_left (map_zero (starRingEnd ℂ))
    simp only [nlsLibraryLDtOp_def, Fin.sum_univ_two]
    exact (((hφ_supp.mul_left).mul_right).add ((hφs.mul_left).mul_right)).add
      (((hφ_supp.mul_left).mul_right).add ((hφs.mul_left).mul_right))
  exact hc.integrable_of_hasCompactSupport hs

private lemma integrable_nlsLibrary_comm (L : NLSLibraryL) (P : NLSLibraryP)
    (hσ₁ : L.σ₁ = fun _ _ ↦ 0)
    {φ : ℝ → ℂ} (hφ_cd : ContDiff ℝ ∞ φ) (hφ_supp : HasCompactSupport φ)
    (u v : 𝓢(ℝ, ℂ)) (i : Fin 2) :
    MeasureTheory.Integrable
      (fun x ↦ Complex.I *
        (nlsLibraryLOp L φ (fun j y ↦ nlsLibraryPOp P φ ![u, v] y j) x i -
          nlsLibraryPOp P φ (fun j y ↦ nlsLibraryLOp L φ ![u, v] y j) x i))
      MeasureTheory.volume := by
  have hw_cd : ∀ j : Fin 2, ContDiff ℝ ∞ ((![(u : ℝ → ℂ), (v : ℝ → ℂ)]) j) :=
    fun j ↦ by fin_cases j <;> exact SchwartzMap.smooth _ (⊤ : ℕ∞)
  have hφ_star_cd := Complex.conjCLE.contDiff.comp hφ_cd
  have hderiv_cont : ∀ {g : ℝ → ℂ}, ContDiff ℝ ∞ g → Continuous (deriv g) := fun hg ↦ by
    simpa [iteratedDeriv_one] using (contDiff_iteratedDeriv_infty 1 hg).continuous
  have hP_cont : ∀ {w : Fin 2 → ℝ → ℂ}, (∀ j, ContDiff ℝ ∞ (w j)) → ∀ k,
      Continuous (fun x ↦ nlsLibraryPOp P φ w x k) := fun {w} hw k ↦ by
    have hterm : ∀ j, Continuous (fun x ↦
        P.σ₄ k j * iteratedDeriv 2 (w j) x + P.σ₅ k j * deriv (w j) x +
        P.σ₆ k j * deriv φ x * w j x + P.σ₇ k j * deriv (starRingEnd ℂ ∘ φ) x * w j x +
        P.σ₈ k j * (Complex.normSq (φ x) : ℂ) * w j x + P.σ₉ k j * (φ x ^ 2) * w j x +
        P.σ₁₀ k j * (star (φ x) ^ 2) * w j x + P.σ₁₁ k j * φ x * w j x +
        P.σ₁₂ k j * star (φ x) * w j x) := fun j ↦
      ((((((((continuous_const.mul (contDiff_iteratedDeriv_infty 2 (hw j)).continuous).add
        (continuous_const.mul (hderiv_cont (hw j)))).add
        ((continuous_const.mul (hderiv_cont hφ_cd)).mul (hw j).continuous)).add
        ((continuous_const.mul (hderiv_cont hφ_star_cd)).mul (hw j).continuous)).add
        ((continuous_const.mul (contDiff_normSq_complex hφ_cd).continuous).mul
          (hw j).continuous)).add
        ((continuous_const.mul (hφ_cd.continuous.pow 2)).mul (hw j).continuous)).add
        ((continuous_const.mul (hφ_star_cd.continuous.pow 2)).mul (hw j).continuous)).add
        ((continuous_const.mul hφ_cd.continuous).mul (hw j).continuous)).add
        ((continuous_const.mul hφ_star_cd.continuous).mul (hw j).continuous)
    simp only [nlsLibraryPOp_def, Fin.sum_univ_two]; exact (hterm 0).add (hterm 1)
  have hL_cd : ∀ {w : Fin 2 → ℝ → ℂ}, (∀ j, ContDiff ℝ ∞ (w j)) → ∀ k,
      ContDiff ℝ ∞ (fun x ↦ nlsLibraryLOp L φ w x k) := fun {w} hw k ↦ by
    simp only [nlsLibraryLOp_def, hσ₁, zero_mul, zero_add, Fin.sum_univ_two]
    exact (((contDiff_const.mul hφ_cd).mul (hw 0)).add
      ((contDiff_const.mul hφ_star_cd).mul (hw 0))).add
      (((contDiff_const.mul hφ_cd).mul (hw 1)).add
      ((contDiff_const.mul hφ_star_cd).mul (hw 1)))
  have hL_supp : ∀ (w : Fin 2 → ℝ → ℂ) k,
      HasCompactSupport (fun x ↦ nlsLibraryLOp L φ w x k) := fun w k ↦ by
    have hφs : HasCompactSupport (fun x ↦ star (φ x)) :=
      hφ_supp.comp_left (map_zero (starRingEnd ℂ))
    simp only [nlsLibraryLOp_def, hσ₁, zero_mul, zero_add, Fin.sum_univ_two]
    exact (((hφ_supp.mul_left).mul_right).add ((hφs.mul_left).mul_right)).add
      (((hφ_supp.mul_left).mul_right).add ((hφs.mul_left).mul_right))
  have hLP_cont : Continuous
      (fun x ↦ nlsLibraryLOp L φ (fun j y ↦ nlsLibraryPOp P φ ![u, v] y j) x i) := by
    simp only [nlsLibraryLOp_def, hσ₁, zero_mul, zero_add, Fin.sum_univ_two]
    exact (((continuous_const.mul hφ_cd.continuous).mul (hP_cont hw_cd 0)).add
      ((continuous_const.mul hφ_star_cd.continuous).mul (hP_cont hw_cd 0))).add
      (((continuous_const.mul hφ_cd.continuous).mul (hP_cont hw_cd 1)).add
      ((continuous_const.mul hφ_star_cd.continuous).mul (hP_cont hw_cd 1)))
  have hPL_supp : HasCompactSupport
      (fun x ↦ nlsLibraryPOp P φ (fun j y ↦ nlsLibraryLOp L φ ![u, v] y j) x i) := by
    have hterm : ∀ j, HasCompactSupport (fun x ↦
        P.σ₄ i j * iteratedDeriv 2 (fun y ↦ nlsLibraryLOp L φ ![u, v] y j) x +
        P.σ₅ i j * deriv (fun y ↦ nlsLibraryLOp L φ ![u, v] y j) x +
        P.σ₆ i j * deriv φ x * nlsLibraryLOp L φ ![u, v] x j +
        P.σ₇ i j * deriv (starRingEnd ℂ ∘ φ) x * nlsLibraryLOp L φ ![u, v] x j +
        P.σ₈ i j * (Complex.normSq (φ x) : ℂ) * nlsLibraryLOp L φ ![u, v] x j +
        P.σ₉ i j * (φ x ^ 2) * nlsLibraryLOp L φ ![u, v] x j +
        P.σ₁₀ i j * (star (φ x) ^ 2) * nlsLibraryLOp L φ ![u, v] x j +
        P.σ₁₁ i j * φ x * nlsLibraryLOp L φ ![u, v] x j +
        P.σ₁₂ i j * star (φ x) * nlsLibraryLOp L φ ![u, v] x j) := fun j ↦
      (((((((((hasCompactSupport_iteratedDeriv 2 (hL_supp ![u, v] j)).mul_left).add
        ((hL_supp ![u, v] j).deriv.mul_left)).add ((hL_supp ![u, v] j).mul_left)).add
        ((hL_supp ![u, v] j).mul_left)).add ((hL_supp ![u, v] j).mul_left)).add
        ((hL_supp ![u, v] j).mul_left)).add ((hL_supp ![u, v] j).mul_left)).add
        ((hL_supp ![u, v] j).mul_left)).add ((hL_supp ![u, v] j).mul_left)
    simp only [nlsLibraryPOp_def, Fin.sum_univ_two]; exact (hterm 0).add (hterm 1)
  have hdiff_cont : Continuous (fun x ↦ Complex.I *
      (nlsLibraryLOp L φ (fun j y ↦ nlsLibraryPOp P φ ![u, v] y j) x i -
        nlsLibraryPOp P φ (fun j y ↦ nlsLibraryLOp L φ ![u, v] y j) x i)) :=
    continuous_const.mul (hLP_cont.sub (hP_cont (hL_cd hw_cd) i))
  exact hdiff_cont.integrable_of_hasCompactSupport (((hL_supp _ i).sub hPL_supp).mul_left)

private lemma nlsLibraryP_homog_of_count_one {P : NLSLibraryP} (hP : nlsLibraryPCount P = 1) :
    ∃ d : ℕ, d ≤ 2 ∧ ∀ (c : ℝ) (φ : ℝ → ℂ) (w : Fin 2 → ℝ → ℂ) (x : ℝ) (i : Fin 2),
      nlsLibraryPOp P (fun y ↦ (c : ℂ) * φ y) w x i =
        ((c : ℂ) ^ d) * nlsLibraryPOp P φ w x i := by
  simp only [nlsLibraryPCount_def] at hP
  by_cases h45 : matNonzeroCount P.σ₄ + matNonzeroCount P.σ₅ ≠ 0
  · exact ⟨0, by omega, fun c φ w x i ↦ by
      simp [nlsLibraryPOp_def, eq_zero_of_matNonzeroCount_eq_zero (M := P.σ₆) (by omega),
        eq_zero_of_matNonzeroCount_eq_zero (M := P.σ₇) (by omega),
        eq_zero_of_matNonzeroCount_eq_zero (M := P.σ₈) (by omega),
        eq_zero_of_matNonzeroCount_eq_zero (M := P.σ₉) (by omega),
        eq_zero_of_matNonzeroCount_eq_zero (M := P.σ₁₀) (by omega),
        eq_zero_of_matNonzeroCount_eq_zero (M := P.σ₁₁) (by omega),
        eq_zero_of_matNonzeroCount_eq_zero (M := P.σ₁₂) (by omega)]⟩
  · push Not at h45
    have h4 := eq_zero_of_matNonzeroCount_eq_zero (M := P.σ₄) (by omega)
    have h5 := eq_zero_of_matNonzeroCount_eq_zero (M := P.σ₅) (by omega)
    by_cases h8910 : matNonzeroCount P.σ₈ + matNonzeroCount P.σ₉ + matNonzeroCount P.σ₁₀ = 0
    · refine ⟨1, by omega, fun c φ w x i ↦ ?_⟩
      have hd1 : deriv (fun y ↦ (c : ℂ) * φ y) x = (c : ℂ) * deriv φ x := deriv_const_mul_field _
      have hd2 : deriv (starRingEnd ℂ ∘ fun y ↦ (c : ℂ) * φ y) x =
          (c : ℂ) * deriv (starRingEnd ℂ ∘ φ) x := by
        have heq : (starRingEnd ℂ ∘ fun y ↦ (c : ℂ) * φ y) =
            fun y ↦ (c : ℂ) * (starRingEnd ℂ ∘ φ) y := funext fun y ↦ by simp
        rw [heq]; exact deriv_const_mul_field _
      simp only [nlsLibraryPOp_def, h4, h5,
        eq_zero_of_matNonzeroCount_eq_zero (M := P.σ₈) (by omega),
        eq_zero_of_matNonzeroCount_eq_zero (M := P.σ₉) (by omega),
        eq_zero_of_matNonzeroCount_eq_zero (M := P.σ₁₀) (by omega), zero_mul, zero_add, add_zero,
        hd1, hd2, pow_one, star_mul, Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
      congr 1; ext j; ring
    · refine ⟨2, le_rfl, fun c φ w x i ↦ ?_⟩
      simp only [nlsLibraryPOp_def, h4, h5,
        eq_zero_of_matNonzeroCount_eq_zero (M := P.σ₆) (by omega),
        eq_zero_of_matNonzeroCount_eq_zero (M := P.σ₇) (by omega),
        eq_zero_of_matNonzeroCount_eq_zero (M := P.σ₁₁) (by omega),
        eq_zero_of_matNonzeroCount_eq_zero (M := P.σ₁₂) (by omega), zero_mul, zero_add, add_zero,
        map_mul, Complex.normSq_ofReal, Complex.ofReal_mul, star_mul, Complex.star_def,
        Complex.conj_ofReal, Finset.mul_sum]
      congr 1; ext j; ring

/-- **Sparsity contradiction Case (c)** (`main.tex:790`): A `(L, P)` pair with 1 nonzero entry in
`L` and 1 nonzero entry in `P` cannot reproduce the NLS equation when `β ≠ 0` and `γ ≠ 0`. -/
theorem not_isWeakNLSLaxPair_of_lCount_one_pCount_one {L : NLSLibraryL} {P : NLSLibraryP}
    (hL : nlsLibraryLCount L = 1) (hP : nlsLibraryPCount P = 1)
    {β γ : ℝ} (hβ : β ≠ 0) (hγ : γ ≠ 0) : ¬ IsWeakNLSLaxPair L P β γ := by
  intro hw; rw [isWeakNLSLaxPair_iff] at hw
  by_cases hσ₁ : matNonzeroCount L.σ₁ = 0
  · have hσ₁_eq := eq_zero_of_matNonzeroCount_eq_zero hσ₁
    have hL0_all : ∀ w x i, nlsLibraryLOp L 0 w x i = 0 :=
      fun w x i ↦ by simp [nlsLibraryLOp_def, hσ₁_eq]
    have hP0_zero : ∀ x i, nlsLibraryPOp P 0 (fun _ _ ↦ 0) x i = 0 :=
      fun x i ↦ by simp [nlsLibraryPOp_def, deriv_const]
    have hL_scale : ∀ (c : ℝ) (φ : ℝ → ℂ) (w : Fin 2 → ℝ → ℂ) (x : ℝ) (i : Fin 2),
        nlsLibraryLOp L (fun y ↦ (c : ℂ) * φ y) w x i = (c : ℂ) * nlsLibraryLOp L φ w x i :=
      fun c φ w x i ↦ by
        simp only [nlsLibraryLOp_def, hσ₁_eq, zero_mul, zero_add, star_mul, Complex.star_def,
          Complex.conj_ofReal, Finset.mul_sum]; congr 1; ext j; ring
    have hLDt_scale : ∀ (c : ℝ) (φ : ℝ → ℂ) (w : Fin 2 → ℝ → ℂ) (x : ℝ) (i : Fin 2),
        nlsLibraryLDtOp L (fun y ↦ (c : ℂ) * φ y) w x i = (c : ℂ) * nlsLibraryLDtOp L φ w x i :=
      fun c φ w x i ↦ by
        simp only [nlsLibraryLDtOp_def, star_mul, Complex.star_def, Complex.conj_ofReal,
          Finset.mul_sum]; congr 1; ext j; ring
    have hLDt_add : ∀ (φ₁ φ₂ : ℝ → ℂ) (w : Fin 2 → ℝ → ℂ) (x : ℝ) (i : Fin 2),
        nlsLibraryLDtOp L (fun y ↦ φ₁ y + φ₂ y) w x i =
          nlsLibraryLDtOp L φ₁ w x i + nlsLibraryLDtOp L φ₂ w x i := fun φ₁ φ₂ w x i ↦ by
      simp only [nlsLibraryLDtOp_def, star_add, ← Finset.sum_add_distrib]; congr 1; ext j; ring
    have hL_w_scale : ∀ (a : ℂ) (φ : ℝ → ℂ) (w : Fin 2 → ℝ → ℂ) (x : ℝ) (i : Fin 2),
        nlsLibraryLOp L φ (fun j y ↦ a * w j y) x i = a * nlsLibraryLOp L φ w x i :=
      fun a φ w x i ↦ by
        simp only [nlsLibraryLOp_def, hσ₁_eq, zero_mul, zero_add, Finset.mul_sum]
        congr 1; ext j; ring
    have hP_w_scale : ∀ (a : ℂ) (φ : ℝ → ℂ) (w : Fin 2 → ℝ → ℂ) (x : ℝ) (i : Fin 2),
        nlsLibraryPOp P φ (fun j y ↦ a * w j y) x i = a * nlsLibraryPOp P φ w x i :=
      fun a φ w x i ↦ by
        simp only [nlsLibraryPOp_def, deriv_const_mul_field, iteratedDeriv_const_mul_field,
          Finset.mul_sum]; congr 1; ext j; ring
    obtain ⟨d, hd_le, hP_scale⟩ := nlsLibraryP_homog_of_count_one hP
    have h_either : ∀ (φ : ℝ → ℂ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∀ (u v : 𝓢(ℝ, ℂ)) (i : Fin 2),
          ∫ x, nlsLibraryLDtOp L (fun y ↦ -Complex.I * ((β : ℂ) * iteratedDeriv 2 φ y))
            ![u, v] x i = 0) ∨
        (∀ (u v : 𝓢(ℝ, ℂ)) (i : Fin 2),
          ∫ x, nlsLibraryLDtOp L
            (fun y ↦ -Complex.I * ((γ : ℂ) * (Complex.normSq (φ y) : ℂ) * φ y))
            ![u, v] x i = 0) := by
      intro φ hφ_cd hφ_supp
      let Aφ : ℝ → ℂ := fun y ↦ -Complex.I * ((β : ℂ) * iteratedDeriv 2 φ y)
      let Bφ : ℝ → ℂ := fun y ↦ -Complex.I * ((γ : ℂ) * (Complex.normSq (φ y) : ℂ) * φ y)
      have hA_cd : ContDiff ℝ ∞ Aφ :=
        contDiff_const.mul (contDiff_const.mul (contDiff_iteratedDeriv_infty 2 hφ_cd))
      have hA_supp : HasCompactSupport Aφ :=
        ((hasCompactSupport_iteratedDeriv 2 hφ_supp).mul_left).mul_left
      have hB_cd : ContDiff ℝ ∞ Bφ :=
        contDiff_const.mul ((contDiff_const.mul (contDiff_normSq_complex hφ_cd)).mul hφ_cd)
      have hB_supp : HasCompactSupport Bφ := (hφ_supp.mul_left).mul_left
      have hpoly : ∀ (c : ℝ) (u v : 𝓢(ℝ, ℂ)) (i : Fin 2),
          (c : ℂ) * (∫ x, nlsLibraryLDtOp L Aφ ![u, v] x i) +
            ((c : ℂ) ^ 3) * (∫ x, nlsLibraryLDtOp L Bφ ![u, v] x i) -
            ((c : ℂ) ^ (d + 1)) * (∫ x, Complex.I *
              (nlsLibraryLOp L φ (fun j y ↦ nlsLibraryPOp P φ ![u, v] y j) x i -
                nlsLibraryPOp P φ (fun j y ↦ nlsLibraryLOp L φ ![u, v] y j) x i)) = 0 := by
        intro c u v i
        let ψc : ℝ → ℂ := fun y ↦ (c : ℂ) * φ y
        let ψtc : ℝ → ℂ := fun y ↦ (c : ℂ) * Aφ y + ((c : ℂ) ^ 3) * Bφ y
        have hnls_c : ∀ x, Complex.I * ψtc x =
            (β : ℂ) * iteratedDeriv 2 ψc x + (γ : ℂ) * (Complex.normSq (ψc x) : ℂ) * ψc x :=
          fun x ↦ by
            have hd2c : iteratedDeriv 2 ψc x = (c : ℂ) * iteratedDeriv 2 φ x :=
              iteratedDeriv_const_mul_field (n := 2) (c : ℂ) φ
            simp only [ψtc, Aφ, Bφ, ψc, hd2c, map_mul, Complex.normSq_ofReal, Complex.ofReal_mul]
            have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
            linear_combination -((c : ℂ) * (β : ℂ) * iteratedDeriv 2 φ x +
              (c : ℂ) ^ 3 * (γ : ℂ) * (Complex.normSq (φ x) : ℂ) * φ x) * hi2
        have hweak_c := (hw ψc ψtc (contDiff_const.mul hφ_cd) (hφ_supp.mul_left)
          ((contDiff_const.mul hA_cd).add (contDiff_const.mul hB_cd))
          ((hA_supp.mul_left).add (hB_supp.mul_left))).mpr hnls_c u v i
        have hterm : ∀ x,
            nlsLibraryLDtOp L ψtc ![u, v] x i -
              Complex.I * (nlsLibraryLOp L ψc (fun j y ↦ nlsLibraryPOp P ψc ![u, v] y j) x i -
                nlsLibraryPOp P ψc (fun j y ↦ nlsLibraryLOp L ψc ![u, v] y j) x i) =
            (c : ℂ) * nlsLibraryLDtOp L Aφ ![u, v] x i +
              ((c : ℂ) ^ 3) * nlsLibraryLDtOp L Bφ ![u, v] x i -
              ((c : ℂ) ^ (d + 1)) * (Complex.I *
                (nlsLibraryLOp L φ (fun j y ↦ nlsLibraryPOp P φ ![u, v] y j) x i -
                  nlsLibraryPOp P φ (fun j y ↦ nlsLibraryLOp L φ ![u, v] y j) x i)) := fun x ↦ by
          have h1 : nlsLibraryLDtOp L ψtc ![u, v] x i = (c : ℂ) * nlsLibraryLDtOp L Aφ ![u, v] x i +
              ((c : ℂ) ^ 3) * nlsLibraryLDtOp L Bφ ![u, v] x i := by
            have hfun : ψtc = fun y ↦ (c : ℂ) * Aφ y + (((c ^ 3 : ℝ) : ℂ)) * Bφ y :=
              funext fun y ↦ by simp only [ψtc, Complex.ofReal_pow]
            rw [hfun, hLDt_add, hLDt_scale c Aφ, hLDt_scale (c ^ 3) Bφ, Complex.ofReal_pow]
          have h2 : nlsLibraryLOp L ψc (fun j y ↦ nlsLibraryPOp P ψc ![u, v] y j) x i =
              ((c : ℂ) ^ (d + 1)) *
                nlsLibraryLOp L φ (fun j y ↦ nlsLibraryPOp P φ ![u, v] y j) x i := by
            have hin : (fun j y ↦ nlsLibraryPOp P ψc ![u, v] y j) =
                fun j y ↦ ((c : ℂ) ^ d) * nlsLibraryPOp P φ ![u, v] y j :=
              funext fun j ↦ funext fun y ↦ hP_scale c φ ![u, v] y j
            rw [hin, hL_scale, hL_w_scale]; ring
          have h3 : nlsLibraryPOp P ψc (fun j y ↦ nlsLibraryLOp L ψc ![u, v] y j) x i =
              ((c : ℂ) ^ (d + 1)) *
                nlsLibraryPOp P φ (fun j y ↦ nlsLibraryLOp L φ ![u, v] y j) x i := by
            have hin : (fun j y ↦ nlsLibraryLOp L ψc ![u, v] y j) =
                fun j y ↦ (c : ℂ) * nlsLibraryLOp L φ ![u, v] y j :=
              funext fun j ↦ funext fun y ↦ hL_scale c φ ![u, v] y j
            rw [hin, hP_scale, hP_w_scale]; ring
          rw [h1, h2, h3]; ring
        have hintA := integrable_nlsLibraryLDtOp L hA_cd hA_supp u v i
        have hintB := integrable_nlsLibraryLDtOp L hB_cd hB_supp u v i
        have hintC := integrable_nlsLibrary_comm L P hσ₁_eq hφ_cd hφ_supp u v i
        simp_rw [hterm] at hweak_c
        rw [MeasureTheory.integral_sub
              (f := fun x ↦ (c : ℂ) * nlsLibraryLDtOp L Aφ ![u, v] x i +
                (c : ℂ) ^ 3 * nlsLibraryLDtOp L Bφ ![u, v] x i)
              (g := fun x ↦ (c : ℂ) ^ (d + 1) * _)
              ((hintA.const_mul _).add (hintB.const_mul _)) (hintC.const_mul _),
          MeasureTheory.integral_add (f := fun x ↦ (c : ℂ) * _) (g := fun x ↦ (c : ℂ) ^ 3 * _)
            (hintA.const_mul _) (hintB.const_mul _),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
          MeasureTheory.integral_const_mul] at hweak_c
        exact hweak_c
      by_cases hd0 : d = 0
      · right; intro u v i
        have hp1 := hpoly 1 u v i; have hp2 := hpoly 2 u v i
        simp only [hd0, zero_add, Complex.ofReal_one, one_mul, Complex.ofReal_ofNat] at hp1 hp2
        linear_combination (hp2 - 2 * hp1) / 6
      · by_cases hd1 : d = 1
        · left; intro u v i
          have hp1 := hpoly 1 u v i; have hp2 := hpoly 2 u v i; have hp3 := hpoly 3 u v i
          simp only [hd1, Complex.ofReal_one, one_mul, Complex.ofReal_ofNat] at hp1 hp2 hp3
          linear_combination (2 * hp3 - 9 * hp2 + 18 * hp1) / 6
        · have hd2 : d = 2 := by omega
          left; intro u v i
          have hp1 := hpoly 1 u v i; have hp2 := hpoly 2 u v i
          simp only [hd2, Complex.ofReal_one, one_mul, Complex.ofReal_ofNat] at hp1 hp2
          linear_combination (8 * hp1 - hp2) / 6
    have hA_imp : ∀ {φ : ℝ → ℂ}, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        iteratedDeriv 2 φ 0 = 2 →
        (∀ (u v : 𝓢(ℝ, ℂ)) (i : Fin 2),
          ∫ x, nlsLibraryLDtOp L (fun y ↦ -Complex.I * ((β : ℂ) * iteratedDeriv 2 φ y))
            ![u, v] x i = 0) → False := by
      intro φ hφ_cd hφ_supp hd2 hA0
      let Aφ : ℝ → ℂ := fun y ↦ -Complex.I * ((β : ℂ) * iteratedDeriv 2 φ y)
      have heq := (hw 0 Aφ contDiff_const HasCompactSupport.zero
        (contDiff_const.mul (contDiff_const.mul (contDiff_iteratedDeriv_infty 2 hφ_cd)))
        (((hasCompactSupport_iteratedDeriv 2 hφ_supp).mul_left).mul_left) |>.mp
        (fun u v i ↦ by simpa [Aφ, hL0_all, hP0_zero] using hA0 u v i)) 0
      simp only [Aφ, Pi.zero_apply, iteratedDeriv_two_zero_apply, mul_zero, hd2,
        Complex.normSq_zero, Complex.ofReal_zero, add_zero] at heq
      have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
      exact hβ (by exact_mod_cast
        (by linear_combination (heq + (2 * (β : ℂ)) * hi2) / 2 : (β : ℂ) = 0))
    have hB_imp : ∀ {φ : ℝ → ℂ}, ContDiff ℝ ∞ φ → HasCompactSupport φ → φ 0 = 1 →
        (∀ (u v : 𝓢(ℝ, ℂ)) (i : Fin 2),
          ∫ x, nlsLibraryLDtOp L
            (fun y ↦ -Complex.I * ((γ : ℂ) * (Complex.normSq (φ y) : ℂ) * φ y))
            ![u, v] x i = 0) → False := by
      intro φ hφ_cd hφ_supp hφ0 hB0
      let Bφ : ℝ → ℂ := fun y ↦ -Complex.I * ((γ : ℂ) * (Complex.normSq (φ y) : ℂ) * φ y)
      have heq := (hw 0 Bφ contDiff_const HasCompactSupport.zero
        (contDiff_const.mul ((contDiff_const.mul (contDiff_normSq_complex hφ_cd)).mul hφ_cd))
        ((hφ_supp.mul_left).mul_left) |>.mp
        (fun u v i ↦ by simpa [Bφ, hL0_all, hP0_zero] using hB0 u v i)) 0
      simp only [Bφ, Pi.zero_apply, iteratedDeriv_two_zero_apply, mul_zero, hφ0,
        Complex.normSq_one, Complex.ofReal_one, mul_one, Complex.normSq_zero,
        Complex.ofReal_zero, add_zero] at heq
      have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
      exact hγ (by exact_mod_cast (by linear_combination heq + (γ : ℂ) * hi2 : (γ : ℂ) = 0))
    rcases h_either quadBumpProfile quadBumpProfile_contDiff
        quadBumpProfile_hasCompactSupport with hA0 | hB0
    · exact hA_imp quadBumpProfile_contDiff quadBumpProfile_hasCompactSupport
        iteratedDeriv_two_quadBumpProfile_zero hA0
    · rcases h_either bumpProfile bumpProfile_contDiff bumpProfile_hasCompactSupport with hA0 | hB0
      · have hsum_cd := bumpProfile_contDiff.add quadBumpProfile_contDiff
        have hsum_supp := bumpProfile_hasCompactSupport.add quadBumpProfile_hasCompactSupport
        rcases h_either (fun y ↦ bumpProfile y + quadBumpProfile y) hsum_cd hsum_supp with
          hAsum | hBsum
        · refine hA_imp hsum_cd hsum_supp ?_ hAsum
          rw [iteratedDeriv_fun_add (bumpProfile_contDiff.of_le (by simp)).contDiffAt
            (quadBumpProfile_contDiff.of_le (by simp)).contDiffAt,
            iteratedDeriv_two_bumpProfile_zero, iteratedDeriv_two_quadBumpProfile_zero, zero_add]
        · exact hB_imp hsum_cd hsum_supp (by simp [bumpProfile_zero, quadBumpProfile_zero]) hBsum
      · exact hB_imp bumpProfile_contDiff bumpProfile_hasCompactSupport bumpProfile_zero hB0
  · simp only [nlsLibraryLCount_def] at hL
    have hLDt0 : ∀ φ w x i, nlsLibraryLDtOp L φ w x i = 0 := fun φ w x i ↦ by
      simp [nlsLibraryLDtOp_def, eq_zero_of_matNonzeroCount_eq_zero (M := L.σ₂) (by omega),
        eq_zero_of_matNonzeroCount_eq_zero (M := L.σ₃) (by omega)]
    have h00 := (hw 0 0 contDiff_const HasCompactSupport.zero contDiff_const
      HasCompactSupport.zero).mpr (fun _ ↦ by simp)
    have heq := (hw 0 bumpProfile contDiff_const HasCompactSupport.zero
      bumpProfile_contDiff bumpProfile_hasCompactSupport |>.mp fun u v i ↦ by
      simpa [hLDt0] using h00 u v i) 0
    simp only [Pi.zero_apply, iteratedDeriv_two_zero_apply, mul_zero, bumpProfile_zero, mul_one,
      Complex.normSq_zero, Complex.ofReal_zero, add_zero] at heq
    exact Complex.I_ne_zero heq

/-- **Sparsity minimality theorem** (`main.tex:790`): Any weak Lax pair `(L, P)` in the
12-matrix operator library reproducing `i ψ_t = β ψ_{xx} + γ |ψ|^2 ψ` with `β ≠ 0` and `γ ≠ 0`
has at least `3` nonzero scalar entries. -/
theorem nlsWeakTwo_sparsity_minimal {L : NLSLibraryL} {P : NLSLibraryP}
    {β γ : ℝ} (hβ : β ≠ 0) (hγ : γ ≠ 0) (hw : IsWeakNLSLaxPair L P β γ) :
    3 ≤ nlsLibraryTotalCount L P := by
  by_contra hlt
  rw [nlsLibraryTotalCount_def] at hlt
  by_cases hL0 : nlsLibraryLCount L = 0
  · exact not_isWeakNLSLaxPair_of_lCount_zero hL0 β γ hw
  · by_cases hP0 : nlsLibraryPCount P = 0
    · exact not_isWeakNLSLaxPair_of_pCount_zero hP0 (Or.inl hβ) hw
    · exact not_isWeakNLSLaxPair_of_lCount_one_pCount_one (by omega) (by omega) hβ hγ hw

end
end
end Papers.arxiv_2503_00645
