module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinal Kanti Bose, Abhay Kumar Singh,
   "Weight distributions of two classes of linear codes with few weights derived from Weil
   sums", arXiv:2510.25578 (v2), https://arxiv.org/abs/2510.25578. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25578.CodeDu
public import Papers.arxiv_2510_25578.CodeDPrime

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Griesmer Optimality Corollary, Quadratic Bent Functions, and Explicit Examples

Formalizes the optimality corollary and explicit numerical code examples from Sections 3 and 4
of `main.tex`, together with the quadratic bent functions in
$\mathcal{RF}$ used to instantiate Section 4:

1. **Minimum Distance & Polynomial Assembly**:
   `hammingMinDist_of_weightDistribution_three`, `hammingMinDist_of_weightDistribution_four`,
   and internal polynomial-to-distribution assembly helpers.
2. **Griesmer Optimality Corollary (`main.tex:978–980`)**:
   `corollary1_optimal_two_weight_code` bundling length, dimension, minimum distance, Griesmer
   bound equality, two-weight count, weight polynomial, and weight enumerator in Case `(3)`.
3. **Section 3 Explicit Code Examples (`main.tex:955–984`)**:
   `example1_code_parameters`, `example2_code_parameters`, `example3_code_parameters`,
   `example4_code_parameters`, and `example5_code_parameters` over $\mathbb{F}_{5^2}$,
   $\mathbb{F}_{5^6}$, and $\mathbb{F}_{7^4}$.
4. **Quadratic Bent Functions & Section 4 Examples (`main.tex:1411–1421`)**:
   `isRF_trace_sq`, `isQuadraticDual_trace_sq`, `isRF_trace_prim_mul_sq`,
   `isQuadraticDual_trace_prim_mul_sq`, and `example6_code_parameters`,
   `example7_code_parameters`, `example8_code_parameters` over $\mathbb{F}_{3^6}$ and
   $\mathbb{F}_{5^2}$.

## Source correspondence

* `main.tex`:
  * Section 3 (`Sec3`):
    * Lines 955–957: `example1_code_parameters`.
    * Lines 959–961: `example2_code_parameters`.
    * Lines 967–969: `example3_code_parameters`.
    * Lines 971–973: `example4_code_parameters`.
    * Lines 978–980: `corollary1_optimal_two_weight_code`.
    * Lines 982–984: `example5_code_parameters`.
  * Section 4 (`sec4`):
    * Lines 1411–1413: `isRF_trace_sq`, `isQuadraticDual_trace_sq`, `example6_code_parameters`.
    * Lines 1415–1417: `isRF_trace_prim_mul_sq`, `isQuadraticDual_trace_prim_mul_sq`,
      `example7_code_parameters`.
    * Lines 1419–1421: `example8_code_parameters`.

## Formalization notes

* Examples 1 ($k = 1$, 3 weights), 4 ($e = 2$, 3 weights), 7 ($k = 1$, 7 weights), and 8
  ($k = 1$, 6 weights) witness fewer nonzero weights within the `"at most"` bounds of
  `Th1(2),(6)` and `Th2(3)`, refining the exact summary wording in the Abstract, Introduction,
  Table 7, and Concluding remarks.
-/

public section

namespace Papers.arxiv_2510_25578

open Finset

/-! ### 1. Minimum Distance and Weight-Polynomial Assembly Helpers -/

section MinDistHelpers

private lemma hammingMinDist_of_weightDistribution_fin {ι R : Type*} [Fintype ι] [AddGroup R]
    [Finite R] [DecidableEq R] (E : AddSubgroup (ι → R)) {n : ℕ} (hn : 0 < n)
    (wFun fFun : Fin n → ℕ)
    (hw : ∀ w : ℕ, (E : Set (ι → R)).weightDistribution w =
      (if w = 0 then 1 else 0) + ∑ i : Fin n, if w = wFun i then fFun i else 0)
    (hw_pos : 0 < wFun ⟨0, hn⟩) (hf_pos : 0 < fFun ⟨0, hn⟩)
    (hmono : ∀ i : Fin n, wFun ⟨0, hn⟩ ≤ wFun i) :
    (E : Set (ι → R)).hammingMinDist = wFun ⟨0, hn⟩ := by
  rw [Set.hammingMinDist_eq_sInf_weightDistribution (Set.toFinite _)]
  have hmem : wFun ⟨0, hn⟩ ∈ {w | 0 < w ∧ (E : Set (ι → R)).weightDistribution w ≠ 0} := by
    refine ⟨hw_pos, ?_⟩
    rw [hw (wFun ⟨0, hn⟩)]
    have hle : fFun ⟨0, hn⟩ ≤ ∑ i : Fin n, if wFun ⟨0, hn⟩ = wFun i then fFun i else 0 :=
      (Finset.single_le_sum (fun i _ ↦ by split_ifs <;> omega)
        (Finset.mem_univ ⟨0, hn⟩)).trans' (by simp)
    omega
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ fun w ⟨hw0, hwne⟩ ↦ ?_)
  rw [hw w, ite_eq_right_iff.mpr (fun h ↦ absurd h hw0.ne'), zero_add] at hwne
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hwne
  have heq : w = wFun i := by by_contra h'; simp [h'] at hi
  exact heq ▸ hmono i

/-- Minimum Hamming distance of a finite additive code whose weight distribution is supported on
three positive weights $w_1 \le w_2 \le w_3$ with $A_{w_1} > 0$. -/
theorem hammingMinDist_of_weightDistribution_three {ι R : Type*} [Fintype ι] [AddGroup R]
    [Finite R] [DecidableEq R] (E : AddSubgroup (ι → R)) {w₁ w₂ w₃ f₁ f₂ f₃ : ℕ}
    (hw : ∀ w : ℕ, (E : Set (ι → R)).weightDistribution w =
      (if w = 0 then 1 else 0) + (if w = w₁ then f₁ else 0) +
        (if w = w₂ then f₂ else 0) + (if w = w₃ then f₃ else 0))
    (hw₁ : 0 < w₁) (hf₁ : 0 < f₁) (h12 : w₁ ≤ w₂) (h13 : w₁ ≤ w₃) :
    (E : Set (ι → R)).hammingMinDist = w₁ :=
  hammingMinDist_of_weightDistribution_fin E (Nat.zero_lt_succ 2) ![w₁, w₂, w₃] ![f₁, f₂, f₃]
    (fun w ↦ by
      rw [hw w, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      by_cases h0 : w = 0 <;> by_cases h1 : w = w₁ <;> by_cases h2 : w = w₂ <;>
        by_cases h3 : w = w₃ <;> simp [h0, h1, h2, h3, add_assoc])
    hw₁ hf₁ (fun i ↦ by fin_cases i <;> simp [h12, h13])

/-- Minimum Hamming distance of a finite additive code whose weight distribution is supported on
four positive weights $w_1 \le w_2 \le w_3 \le w_4$ with $A_{w_1} > 0$. -/
theorem hammingMinDist_of_weightDistribution_four {ι R : Type*} [Fintype ι] [AddGroup R]
    [Finite R] [DecidableEq R] (E : AddSubgroup (ι → R)) {w₁ w₂ w₃ w₄ f₁ f₂ f₃ f₄ : ℕ}
    (hw : ∀ w : ℕ, (E : Set (ι → R)).weightDistribution w =
      (if w = 0 then 1 else 0) + (if w = w₁ then f₁ else 0) +
        (if w = w₂ then f₂ else 0) + (if w = w₃ then f₃ else 0) +
        (if w = w₄ then f₄ else 0))
    (hw₁ : 0 < w₁) (hf₁ : 0 < f₁) (h12 : w₁ ≤ w₂) (h13 : w₁ ≤ w₃) (h14 : w₁ ≤ w₄) :
    (E : Set (ι → R)).hammingMinDist = w₁ :=
  hammingMinDist_of_weightDistribution_fin E (Nat.zero_lt_succ 3) ![w₁, w₂, w₃, w₄]
    ![f₁, f₂, f₃, f₄]
    (fun w ↦ by
      rw [hw w, Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      by_cases h0 : w = 0 <;> by_cases h1 : w = w₁ <;> by_cases h2 : w = w₂ <;>
        by_cases h3 : w = w₃ <;> by_cases h4 : w = w₄ <;> simp [h0, h1, h2, h3, h4, add_assoc])
    hw₁ hf₁ (fun i ↦ by fin_cases i <;> simp [h12, h13, h14])

private lemma weightDistribution_of_weightPolynomial_fin {ι R : Type*} [Fintype ι] [Zero R]
    [DecidableEq R] (C : Set (ι → R)) {n : ℕ} (wFun fFun : Fin n → ℕ)
    (hpoly : C.weightPolynomial = 1 + ∑ i : Fin n, fFun i • Polynomial.X ^ wFun i) (w : ℕ) :
    C.weightDistribution w =
      (if w = 0 then 1 else 0) + ∑ i : Fin n, if w = wFun i then fFun i else 0 := by
  have hcoeff := congrArg (fun P : Polynomial ℤ ↦ P.coeff w) hpoly
  rw [Set.coeff_weightPolynomial, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
    Polynomial.coeff_one] at hcoeff
  simp_rw [nsmul_eq_mul, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow] at hcoeff
  exact_mod_cast (by
    simpa [mul_ite, mul_one, mul_zero, ← ite_and, eq_comm] using hcoeff :
    ((C.weightDistribution w : ℕ) : ℤ) =
      (((if w = 0 then 1 else 0) + ∑ i : Fin n, (if w = wFun i then fFun i else 0) : ℕ) : ℤ))

private lemma code_summary_of_weightPolynomial_fin {ι R : Type*} [Fintype ι] [Field R] [Finite R]
    [DecidableEq R] (C : TauCeti.LinearCode R ι) {n : ℕ} (hn : 0 < n) (wFun fFun : Fin n → ℕ)
    (hpoly : (C : Set (ι → R)).weightPolynomial =
      1 + ∑ i : Fin n, fFun i • Polynomial.X ^ wFun i)
    (hw_pos : ∀ i : Fin n, 0 < wFun i) (hw_le : ∀ i : Fin n, wFun i ≤ Fintype.card ι)
    (hf_pos : ∀ i : Fin n, 0 < fFun i) (hmono : ∀ i : Fin n, wFun ⟨0, hn⟩ ≤ wFun i)
    (hinj : Function.Injective wFun) :
    (C : Set (ι → R)).hammingMinDist = wFun ⟨0, hn⟩ ∧
      (C : Set (ι → R)).weightEnumerator = MvPolynomial.X 0 ^ Fintype.card ι +
        ∑ i : Fin n, fFun i •
          (MvPolynomial.X 0 ^ (Fintype.card ι - wFun i) * MvPolynomial.X 1 ^ wFun i) ∧
      #{w ∈ Finset.Icc 1 (Fintype.card ι) | (C : Set (ι → R)).weightDistribution w ≠ 0} = n := by
  have hw := weightDistribution_of_weightPolynomial_fin (C : Set (ι → R)) wFun fFun hpoly
  refine ⟨hammingMinDist_of_weightDistribution_fin C.toAddSubgroup hn wFun fFun hw
      (hw_pos ⟨0, hn⟩) (hf_pos ⟨0, hn⟩) hmono,
    weightEnumerator_of_weightPolynomial (C : Set (ι → R)) Finset.univ wFun fFun hpoly, ?_⟩
  exact (card_nonzero_weights_of_distinct (C : Set (ι → R)) (Fintype.card ι) Finset.univ
    wFun fFun hw (fun i _ ↦ hw_pos i) (fun i _ ↦ hw_le i) (fun i _ ↦ hf_pos i)
    (fun _ _ _ _ h ↦ hinj h)).trans (by simp)

private lemma sum_fin_six {M : Type*} [AddCommMonoid M] (f : Fin 6 → M) :
    ∑ i : Fin 6, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp [Fin.sum_univ_succ, add_assoc]

private lemma sum_fin_seven {M : Type*} [AddCommMonoid M] (f : Fin 7 → M) :
    ∑ i : Fin 7, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  simp [Fin.sum_univ_succ, add_assoc]

private lemma sum_fin_nine {M : Type*} [AddCommMonoid M] (f : Fin 9 → M) :
    ∑ i : Fin 9, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  simp [Fin.sum_univ_succ, add_assoc]

private lemma code_summary_of_card_eq {ι R : Type*} [Fintype ι] [Field R] [Finite R]
    [DecidableEq R] (C : TauCeti.LinearCode R ι) {n N : ℕ} (hn : 0 < n) (hN : Fintype.card ι = N)
    (wFun fFun : Fin n → ℕ)
    (hpoly : (C : Set (ι → R)).weightPolynomial =
      1 + ∑ i : Fin n, fFun i • Polynomial.X ^ wFun i)
    (hw_pos : ∀ i : Fin n, 0 < wFun i) (hw_le : ∀ i : Fin n, wFun i ≤ N)
    (hf_pos : ∀ i : Fin n, 0 < fFun i) (hmono : ∀ i : Fin n, wFun ⟨0, hn⟩ ≤ wFun i)
    (hinj : Function.Injective wFun) :
    (C : Set (ι → R)).hammingMinDist = wFun ⟨0, hn⟩ ∧
      (C : Set (ι → R)).weightEnumerator = MvPolynomial.X 0 ^ N +
        ∑ i : Fin n, fFun i • (MvPolynomial.X 0 ^ (N - wFun i) * MvPolynomial.X 1 ^ wFun i) ∧
      #{w ∈ Finset.Icc 1 N | (C : Set (ι → R)).weightDistribution w ≠ 0} = n := by
  subst hN
  exact code_summary_of_weightPolynomial_fin C hn wFun fFun hpoly hw_pos hw_le hf_pos hmono hinj

private lemma code_summary_of_fin_six {ι R : Type*} [Fintype ι] [Field R] [Finite R]
    [DecidableEq R] (C : TauCeti.LinearCode R ι) {N : ℕ} (hN : Fintype.card ι = N)
    (wts frs : Fin 6 → ℕ)
    (hpoly : (C : Set (ι → R)).weightPolynomial =
      1 + frs 0 • Polynomial.X ^ wts 0 + frs 1 • Polynomial.X ^ wts 1 +
        frs 2 • Polynomial.X ^ wts 2 + frs 3 • Polynomial.X ^ wts 3 +
        frs 4 • Polynomial.X ^ wts 4 + frs 5 • Polynomial.X ^ wts 5)
    (hw_pos : ∀ i : Fin 6, 0 < wts i) (hw_le : ∀ i : Fin 6, wts i ≤ N)
    (hf_pos : ∀ i : Fin 6, 0 < frs i) (hmono : ∀ i : Fin 6, wts 0 ≤ wts i)
    (hinj : Function.Injective wts) :
    (C : Set (ι → R)).hammingMinDist = wts 0 ∧
      (C : Set (ι → R)).weightEnumerator = MvPolynomial.X 0 ^ N +
        frs 0 • (MvPolynomial.X 0 ^ (N - wts 0) * MvPolynomial.X 1 ^ wts 0) +
        frs 1 • (MvPolynomial.X 0 ^ (N - wts 1) * MvPolynomial.X 1 ^ wts 1) +
        frs 2 • (MvPolynomial.X 0 ^ (N - wts 2) * MvPolynomial.X 1 ^ wts 2) +
        frs 3 • (MvPolynomial.X 0 ^ (N - wts 3) * MvPolynomial.X 1 ^ wts 3) +
        frs 4 • (MvPolynomial.X 0 ^ (N - wts 4) * MvPolynomial.X 1 ^ wts 4) +
        frs 5 • (MvPolynomial.X 0 ^ (N - wts 5) * MvPolynomial.X 1 ^ wts 5) ∧
      #{w ∈ Finset.Icc 1 N | (C : Set (ι → R)).weightDistribution w ≠ 0} = 6 := by
  have hpoly' : (C : Set (ι → R)).weightPolynomial =
      1 + ∑ i : Fin 6, frs i • Polynomial.X ^ wts i := by
    rw [hpoly, sum_fin_six]; simp only [add_assoc]
  obtain ⟨hd, henum, hcnt⟩ := code_summary_of_card_eq C (Nat.zero_lt_succ 5) hN wts frs hpoly'
    hw_pos hw_le hf_pos hmono hinj
  rw [sum_fin_six] at henum
  exact ⟨hd, by simpa only [add_assoc] using henum, hcnt⟩

end MinDistHelpers

/-! ### 2. Corollary 1: Optimal Two-Weight Codes Meeting the Griesmer Bound -/

section OptimalityCorollary

/-- Corollary 1 (`main.tex:978–980`): in Case `(3)`, $\mathcal{C}_{D_u}$ is an optimal
two-weight $[p^{2e-1}, 2e, p^{2e-2}(p-1)]$ linear code over $\mathbb{F}_p$ attaining the Griesmer
bound with equality and weight enumerator
$1 + (p^{2e} - p) z^{p^{2e-2}(p-1)} + (p - 1) z^{p^{2e-1}}$. -/
theorem corollary1_optimal_two_weight_code {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k) {u : ZMod p}
    (hu : u ≠ 0) (hu1 : u ^ 2 ≠ (eTot ℓ k : ZMod p) ^ 2)
    (hu2 : u ^ 2 ≠ ((ℓ ^ (k - 1) : ℕ) : ZMod p) ^ 2) :
    Fintype.card ↥(definingSetD1 p ℓ k (Fq := Fq) u) = p ^ (2 * eTot ℓ k - 1) ∧
      Module.finrank (ZMod p) (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u)) =
        2 * eTot ℓ k ∧
      (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u) :
          Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).hammingMinDist =
        p ^ (2 * eTot ℓ k - 2) * (p - 1) ∧
      TauCeti.griesmerBound (Fintype.card (ZMod p))
          (Module.finrank (ZMod p) (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u)))
          (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u) :
            Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).hammingMinDist =
        Fintype.card ↥(definingSetD1 p ℓ k (Fq := Fq) u) ∧
      #{w ∈ Finset.Icc 1 (p ^ (2 * eTot ℓ k - 1)) |
          (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u) :
            Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).weightDistribution w ≠ 0} = 2 ∧
      (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u) :
          Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).weightPolynomial =
        1 + (p - 1) • Polynomial.X ^ p ^ (2 * eTot ℓ k - 1) +
          (p ^ (2 * eTot ℓ k) - p) • Polynomial.X ^ (p ^ (2 * eTot ℓ k - 2) * (p - 1)) ∧
      (tracePairCode p (definingSetD1 p ℓ k (Fq := Fq) u) :
          Set (↥(definingSetD1 p ℓ k (Fq := Fq) u) → ZMod p)).weightEnumerator =
        MvPolynomial.X 0 ^ p ^ (2 * eTot ℓ k - 1) +
          (p - 1) • MvPolynomial.X 1 ^ p ^ (2 * eTot ℓ k - 1) +
          (p ^ (2 * eTot ℓ k) - p) •
            (MvPolynomial.X 0 ^ p ^ (2 * eTot ℓ k - 2) *
              MvPolynomial.X 1 ^ (p ^ (2 * eTot ℓ k - 2) * (p - 1))) :=
  ⟨card_coe_definingSetD1_ne_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hu,
    finrank_tracePairCode_definingSetD1 hp2 hℓ hℓ2 hpℓ hk hord hcard u,
    hammingMinDist_tracePairCode_definingSetD1_case3 hp2 hℓ hℓ2 hpℓ hk hord hcard hu hu1 hu2,
    griesmerBound_tracePairCode_definingSetD1_case3 hp2 hℓ hℓ2 hpℓ hk hord hcard hu hu1 hu2,
    card_nonzero_weights_tracePairCode_definingSetD1_case3 hp2 hℓ hℓ2 hpℓ hk hord hcard hu hu1
      hu2,
    weightPolynomial_tracePairCode_definingSetD1_case3 hp2 hℓ hℓ2 hpℓ hk hord hcard hu hu1 hu2,
    weightEnumerator_tracePairCode_definingSetD1_case3 hp2 hℓ hℓ2 hpℓ hk hord hcard hu hu1 hu2⟩

end OptimalityCorollary

/-! ### 3. Section 3 Explicit Code Examples (Examples 1–5) -/

section Section3Examples

private lemma eTot_three_one : eTot 3 1 = 2 := by
  rw [eTot_eq (by decide) one_pos]; decide

private lemma eHalf_three_one : eHalf 3 1 = 1 := by
  rw [eHalf_def, eTot_three_one]

private lemma expN_five_three_one : expN 5 3 1 = 4 := by
  rw [expN_def, eTot_three_one]; decide

private lemma sParam_five_three_one : sParam 5 3 1 = 1 := by
  rw [sParam_def, eHalf_three_one]; decide

private lemma spsDivP_five_three_one : spsDivP 5 3 1 = 1 := by
  rw [spsDivP_def, eHalf_three_one]; decide

private lemma eTot_three_two : eTot 3 2 = 6 := by
  rw [eTot_eq (by decide) (by decide : 0 < 2)]; decide

private lemma eHalf_three_two : eHalf 3 2 = 3 := by
  rw [eHalf_def, eTot_three_two]

private lemma expN_five_three_two : expN 5 3 2 = 868 := by
  rw [expN_def, eTot_three_two]; decide

private lemma sParam_five_three_two : sParam 5 3 2 = 7 := by
  rw [sParam_def, eHalf_three_two]; decide

private lemma eTot_five_one : eTot 5 1 = 4 := by
  rw [eTot_eq (by decide) one_pos]; decide

private lemma eHalf_five_one : eHalf 5 1 = 2 := by
  rw [eHalf_def, eTot_five_one]

private lemma expN_seven_five_one : expN 7 5 1 = 240 := by
  rw [expN_def, eTot_five_one]; decide

private lemma sParam_seven_five_one : sParam 7 5 1 = 5 := by
  rw [sParam_def, eHalf_five_one]; decide

private lemma orderOf_five_zmod_six : orderOf (5 : ZMod (2 * 3 ^ 1)) = eTot 3 1 := by
  rw [eTot_three_one, orderOf_eq_iff two_pos]
  refine ⟨by decide, fun m hm1 hm0 ↦ ?_⟩
  have hm : m = 1 := by omega
  subst hm
  decide

private lemma orderOf_five_zmod_eighteen : orderOf (5 : ZMod (2 * 3 ^ 2)) = eTot 3 2 := by
  rw [eTot_three_two]
  exact orderOf_eq_of_pow_and_pow_div_prime (n := 6) (by decide) fun q hq hdvd ↦ by
    rcases hq.dvd_mul.mp (show q ∣ 2 * 3 from hdvd) with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h]; decide
    · rw [(Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h]; decide

private lemma orderOf_seven_zmod_ten : orderOf (7 : ZMod (2 * 5 ^ 1)) = eTot 5 1 := by
  rw [eTot_five_one, orderOf_eq_iff (by decide : 0 < 4)]
  refine ⟨by decide, fun m hm1 hm0 ↦ ?_⟩
  rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl <;> decide

/-- Example 1 (`main.tex:955–957`): for $p = 5$, $\ell = 3$, $k = 1$, and $u = 0$,
$\mathcal{C}_{D_0}$ is a 3-weight $[124, 4, 95]$ code over $\mathbb{F}_5$ with weight enumerator
$1 + 96 z^{95} + 524 z^{100} + 4 z^{120}$. -/
theorem example1_code_parameters {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [Algebra (ZMod 5) Fq] (hcard : Fintype.card Fq = 5 ^ 2) :
    (definingSetD1 5 3 1 (Fq := Fq) 0).card = 124 ∧
      Module.finrank (ZMod 5) (tracePairCode 5 (definingSetD1 5 3 1 (Fq := Fq) 0)) = 4 ∧
      (tracePairCode 5 (definingSetD1 5 3 1 (Fq := Fq) 0) :
          Set (↥(definingSetD1 5 3 1 (Fq := Fq) 0) → ZMod 5)).hammingMinDist = 95 ∧
      (tracePairCode 5 (definingSetD1 5 3 1 (Fq := Fq) 0) :
          Set (↥(definingSetD1 5 3 1 (Fq := Fq) 0) → ZMod 5)).weightPolynomial =
        1 + 96 • Polynomial.X ^ 95 + 524 • Polynomial.X ^ 100 + 4 • Polynomial.X ^ 120 ∧
      (tracePairCode 5 (definingSetD1 5 3 1 (Fq := Fq) 0) :
          Set (↥(definingSetD1 5 3 1 (Fq := Fq) 0) → ZMod 5)).weightEnumerator =
        MvPolynomial.X 0 ^ 124 + 96 • (MvPolynomial.X 0 ^ 29 * MvPolynomial.X 1 ^ 95) +
          524 • (MvPolynomial.X 0 ^ 24 * MvPolynomial.X 1 ^ 100) +
          4 • (MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 120) ∧
      #{w ∈ Finset.Icc 1 124 |
          (tracePairCode 5 (definingSetD1 5 3 1 (Fq := Fq) 0) :
            Set (↥(definingSetD1 5 3 1 (Fq := Fq) 0) → ZMod 5)).weightDistribution w ≠ 0} = 3 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hℓ : Nat.Prime 3 := by decide
  have hcard' : Fintype.card Fq = 5 ^ eTot 3 1 := by rw [hcard, eTot_three_one]
  have hlen : (definingSetD1 5 3 1 (Fq := Fq) 0).card = 124 := by
    rw [card_definingSetD1_of_ord (by decide) hℓ (by decide) (by decide) one_pos
      orderOf_five_zmod_six hcard' 0, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), eTot_three_one]
    decide
  have hdim : Module.finrank (ZMod 5) (tracePairCode 5 (definingSetD1 5 3 1 (Fq := Fq) 0)) = 4 := by
    rw [finrank_tracePairCode_definingSetD1 (by decide) hℓ (by decide) (by decide) one_pos
      orderOf_five_zmod_six hcard' 0, eTot_three_one]
  have hpoly_raw := weightPolynomial_tracePairCode_definingSetD1_case2 (Fq := Fq) (by decide) hℓ
    (by decide) (by decide) one_pos orderOf_five_zmod_six hcard' (by decide)
  have hpoly : (tracePairCode 5 (definingSetD1 5 3 1 (Fq := Fq) 0) :
      Set (↥(definingSetD1 5 3 1 (Fq := Fq) 0) → ZMod 5)).weightPolynomial =
      1 + 96 • Polynomial.X ^ 95 + 524 • Polynomial.X ^ 100 + 4 • Polynomial.X ^ 120 := by
    rw [hpoly_raw, eTot_three_one, eHalf_three_one, expN_five_three_one, sParam_five_three_one]
    norm_num
    ring
  have hpoly_fin : (tracePairCode 5 (definingSetD1 5 3 1 (Fq := Fq) 0) :
      Set (↥(definingSetD1 5 3 1 (Fq := Fq) 0) → ZMod 5)).weightPolynomial =
      1 + ∑ i : Fin 3, (![96, 524, 4] i) • Polynomial.X ^ (![95, 100, 120] i) := by
    rw [hpoly]; simp [Fin.sum_univ_three, add_assoc]
  have hfc : Fintype.card ↥(definingSetD1 5 3 1 (Fq := Fq) 0) = 124 := by
    rw [Fintype.card_coe, hlen]
  obtain ⟨hd, henum, hcnt⟩ := code_summary_of_weightPolynomial_fin
    (tracePairCode 5 (definingSetD1 5 3 1 (Fq := Fq) 0)) (Nat.zero_lt_succ 2)
    ![95, 100, 120] ![96, 524, 4] hpoly_fin (fun i ↦ by fin_cases i <;> decide)
    (fun i ↦ by rw [hfc]; fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)
    (fun i ↦ by fin_cases i <;> simp)
    (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp at h ⊢)
  rw [hfc] at henum hcnt
  rw [Fin.sum_univ_three] at henum
  exact ⟨hlen, hdim, hd, hpoly, by simpa [add_assoc] using henum, hcnt⟩

/-- Example 2 (`main.tex:959–961`): for $p = 5$, $\ell = 3$, $k = 2$, and $u \in \{1, 4\}$,
$\mathcal{C}_{D_u}$ is a 4-weight $[48828125, 12, 38693750]$ code over $\mathbb{F}_5$ with weight
enumerator $1 + 3472 z^{38693750} + 244078124 z^{39062500} + 59024 z^{39084375} +
  4 z^{46115625}$. -/
theorem example2_code_parameters {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [Algebra (ZMod 5) Fq] (hcard : Fintype.card Fq = 5 ^ 6) {u : ZMod 5} (hu : u = 1 ∨ u = 4) :
    (definingSetD1 5 3 2 (Fq := Fq) u).card = 48828125 ∧
      Module.finrank (ZMod 5) (tracePairCode 5 (definingSetD1 5 3 2 (Fq := Fq) u)) = 12 ∧
      (tracePairCode 5 (definingSetD1 5 3 2 (Fq := Fq) u) :
          Set (↥(definingSetD1 5 3 2 (Fq := Fq) u) → ZMod 5)).hammingMinDist = 38693750 ∧
      (tracePairCode 5 (definingSetD1 5 3 2 (Fq := Fq) u) :
          Set (↥(definingSetD1 5 3 2 (Fq := Fq) u) → ZMod 5)).weightPolynomial =
        1 + 3472 • Polynomial.X ^ 38693750 + 244078124 • Polynomial.X ^ 39062500 +
          59024 • Polynomial.X ^ 39084375 + 4 • Polynomial.X ^ 46115625 ∧
      (tracePairCode 5 (definingSetD1 5 3 2 (Fq := Fq) u) :
          Set (↥(definingSetD1 5 3 2 (Fq := Fq) u) → ZMod 5)).weightEnumerator =
        MvPolynomial.X 0 ^ 48828125 +
          3472 • (MvPolynomial.X 0 ^ 10134375 * MvPolynomial.X 1 ^ 38693750) +
          244078124 • (MvPolynomial.X 0 ^ 9765625 * MvPolynomial.X 1 ^ 39062500) +
          59024 • (MvPolynomial.X 0 ^ 9743750 * MvPolynomial.X 1 ^ 39084375) +
          4 • (MvPolynomial.X 0 ^ 2712500 * MvPolynomial.X 1 ^ 46115625) ∧
      #{w ∈ Finset.Icc 1 48828125 |
          (tracePairCode 5 (definingSetD1 5 3 2 (Fq := Fq) u) :
            Set (↥(definingSetD1 5 3 2 (Fq := Fq) u) → ZMod 5)).weightDistribution w ≠ 0} = 4 := by
  have hu0 : u ≠ 0 := by rcases hu with rfl | rfl <;> decide
  have hu1 : u ^ 2 = (eTot 3 2 : ZMod 5) ^ 2 := by
    rw [eTot_three_two]; rcases hu with rfl | rfl <;> decide
  have hu2 : u ^ 2 ≠ ((3 ^ (2 - 1) : ℕ) : ZMod 5) ^ 2 := by rcases hu with rfl | rfl <;> decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hℓ : Nat.Prime 3 := by decide
  have hcard' : Fintype.card Fq = 5 ^ eTot 3 2 := by rw [hcard, eTot_three_two]
  have hlen : (definingSetD1 5 3 2 (Fq := Fq) u).card = 48828125 := by
    rw [← Fintype.card_coe, card_coe_definingSetD1_ne_zero (by decide) hℓ (by decide) (by decide)
      (by decide) orderOf_five_zmod_eighteen hcard' hu0, eTot_three_two]
    decide
  have hdim :
      Module.finrank (ZMod 5) (tracePairCode 5 (definingSetD1 5 3 2 (Fq := Fq) u)) = 12 := by
    rw [finrank_tracePairCode_definingSetD1 (by decide) hℓ (by decide) (by decide) (by decide)
      orderOf_five_zmod_eighteen hcard' u, eTot_three_two]
  have hpoly_raw := weightPolynomial_tracePairCode_definingSetD1_case4 (Fq := Fq) (by decide) hℓ
    (by decide) (by decide) (by decide) orderOf_five_zmod_eighteen hcard' hu0 hu1 hu2
  have hpoly : (tracePairCode 5 (definingSetD1 5 3 2 (Fq := Fq) u) :
      Set (↥(definingSetD1 5 3 2 (Fq := Fq) u) → ZMod 5)).weightPolynomial =
      1 + 3472 • Polynomial.X ^ 38693750 + 244078124 • Polynomial.X ^ 39062500 +
        59024 • Polynomial.X ^ 39084375 + 4 • Polynomial.X ^ 46115625 := by
    rw [hpoly_raw, eTot_three_two, eHalf_three_two, expN_five_three_two, sParam_five_three_two]
    norm_num
    ring
  have hpoly_fin : (tracePairCode 5 (definingSetD1 5 3 2 (Fq := Fq) u) :
      Set (↥(definingSetD1 5 3 2 (Fq := Fq) u) → ZMod 5)).weightPolynomial =
      1 + ∑ i : Fin 4, (![3472, 244078124, 59024, 4] i) •
        Polynomial.X ^ (![38693750, 39062500, 39084375, 46115625] i) := by
    rw [hpoly]; simp [Fin.sum_univ_four, add_assoc]
  have hfc : Fintype.card ↥(definingSetD1 5 3 2 (Fq := Fq) u) = 48828125 := by
    rw [Fintype.card_coe, hlen]
  obtain ⟨hd, henum, hcnt⟩ := code_summary_of_weightPolynomial_fin
    (tracePairCode 5 (definingSetD1 5 3 2 (Fq := Fq) u)) (Nat.zero_lt_succ 3)
    ![38693750, 39062500, 39084375, 46115625] ![3472, 244078124, 59024, 4] hpoly_fin
    (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by rw [hfc]; fin_cases i <;> decide)
    (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> simp)
    (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp at h ⊢)
  rw [hfc] at henum hcnt
  rw [Fin.sum_univ_four] at henum
  exact ⟨hlen, hdim, hd, hpoly, by simpa [add_assoc] using henum, hcnt⟩

/-- Example 3 (`main.tex:967–969`): for $p = 7$, $\ell = 5$, $k = 1$, and $u \in \{3, 4\}$,
$\mathcal{C}_{D_u}$ is a 4-weight $[823543, 8, 690802]$ code over $\mathbb{F}_7$ with weight
enumerator $1 + 1440 z^{690802} + 5750394 z^{705894} + 12960 z^{707609} + 6 z^{741223}$. -/
theorem example3_code_parameters {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [Algebra (ZMod 7) Fq] (hcard : Fintype.card Fq = 7 ^ 4) {u : ZMod 7} (hu : u = 3 ∨ u = 4) :
    (definingSetD1 7 5 1 (Fq := Fq) u).card = 823543 ∧
      Module.finrank (ZMod 7) (tracePairCode 7 (definingSetD1 7 5 1 (Fq := Fq) u)) = 8 ∧
      (tracePairCode 7 (definingSetD1 7 5 1 (Fq := Fq) u) :
          Set (↥(definingSetD1 7 5 1 (Fq := Fq) u) → ZMod 7)).hammingMinDist = 690802 ∧
      (tracePairCode 7 (definingSetD1 7 5 1 (Fq := Fq) u) :
          Set (↥(definingSetD1 7 5 1 (Fq := Fq) u) → ZMod 7)).weightPolynomial =
        1 + 1440 • Polynomial.X ^ 690802 + 5750394 • Polynomial.X ^ 705894 +
          12960 • Polynomial.X ^ 707609 + 6 • Polynomial.X ^ 741223 ∧
      (tracePairCode 7 (definingSetD1 7 5 1 (Fq := Fq) u) :
          Set (↥(definingSetD1 7 5 1 (Fq := Fq) u) → ZMod 7)).weightEnumerator =
        MvPolynomial.X 0 ^ 823543 +
          1440 • (MvPolynomial.X 0 ^ 132741 * MvPolynomial.X 1 ^ 690802) +
          5750394 • (MvPolynomial.X 0 ^ 117649 * MvPolynomial.X 1 ^ 705894) +
          12960 • (MvPolynomial.X 0 ^ 115934 * MvPolynomial.X 1 ^ 707609) +
          6 • (MvPolynomial.X 0 ^ 82320 * MvPolynomial.X 1 ^ 741223) ∧
      #{w ∈ Finset.Icc 1 823543 |
          (tracePairCode 7 (definingSetD1 7 5 1 (Fq := Fq) u) :
            Set (↥(definingSetD1 7 5 1 (Fq := Fq) u) → ZMod 7)).weightDistribution w ≠ 0} = 4 := by
  have hu0 : u ≠ 0 := by rcases hu with rfl | rfl <;> decide
  have hu1 : u ^ 2 = (eTot 5 1 : ZMod 7) ^ 2 := by
    rw [eTot_five_one]; rcases hu with rfl | rfl <;> decide
  have hu2 : u ^ 2 ≠ ((5 ^ (1 - 1) : ℕ) : ZMod 7) ^ 2 := by rcases hu with rfl | rfl <;> decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hℓ : Nat.Prime 5 := by decide
  have hcard' : Fintype.card Fq = 7 ^ eTot 5 1 := by rw [hcard, eTot_five_one]
  have hlen : (definingSetD1 7 5 1 (Fq := Fq) u).card = 823543 := by
    rw [← Fintype.card_coe, card_coe_definingSetD1_ne_zero (by decide) hℓ (by decide) (by decide)
      one_pos orderOf_seven_zmod_ten hcard' hu0, eTot_five_one]
    decide
  have hdim : Module.finrank (ZMod 7) (tracePairCode 7 (definingSetD1 7 5 1 (Fq := Fq) u)) = 8 := by
    rw [finrank_tracePairCode_definingSetD1 (by decide) hℓ (by decide) (by decide) one_pos
      orderOf_seven_zmod_ten hcard' u, eTot_five_one]
  have hpoly_raw := weightPolynomial_tracePairCode_definingSetD1_case4 (Fq := Fq) (by decide) hℓ
    (by decide) (by decide) one_pos orderOf_seven_zmod_ten hcard' hu0 hu1 hu2
  have hpoly : (tracePairCode 7 (definingSetD1 7 5 1 (Fq := Fq) u) :
      Set (↥(definingSetD1 7 5 1 (Fq := Fq) u) → ZMod 7)).weightPolynomial =
      1 + 1440 • Polynomial.X ^ 690802 + 5750394 • Polynomial.X ^ 705894 +
        12960 • Polynomial.X ^ 707609 + 6 • Polynomial.X ^ 741223 := by
    rw [hpoly_raw, eTot_five_one, eHalf_five_one, expN_seven_five_one, sParam_seven_five_one]
    norm_num
    ring
  have hpoly_fin : (tracePairCode 7 (definingSetD1 7 5 1 (Fq := Fq) u) :
      Set (↥(definingSetD1 7 5 1 (Fq := Fq) u) → ZMod 7)).weightPolynomial =
      1 + ∑ i : Fin 4, (![1440, 5750394, 12960, 6] i) •
        Polynomial.X ^ (![690802, 705894, 707609, 741223] i) := by
    rw [hpoly]; simp [Fin.sum_univ_four, add_assoc]
  have hfc : Fintype.card ↥(definingSetD1 7 5 1 (Fq := Fq) u) = 823543 := by
    rw [Fintype.card_coe, hlen]
  obtain ⟨hd, henum, hcnt⟩ := code_summary_of_weightPolynomial_fin
    (tracePairCode 7 (definingSetD1 7 5 1 (Fq := Fq) u)) (Nat.zero_lt_succ 3)
    ![690802, 705894, 707609, 741223] ![1440, 5750394, 12960, 6] hpoly_fin
    (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by rw [hfc]; fin_cases i <;> decide)
    (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> simp)
    (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp at h ⊢)
  rw [hfc] at henum hcnt
  rw [Fin.sum_univ_four] at henum
  exact ⟨hlen, hdim, hd, hpoly, by simpa [add_assoc] using henum, hcnt⟩

/-- Example 4 (`main.tex:971–973`): for $p = 5$, $\ell = 3$, $k = 1$, and $u \in \{1, 4\}$,
$\mathcal{C}_{D_u}$ is a 3-weight $[125, 4, 85]$ code over $\mathbb{F}_5$ with weight enumerator
$1 + 36 z^{85} + 524 z^{100} + 64 z^{110}$. -/
theorem example4_code_parameters {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [Algebra (ZMod 5) Fq] (hcard : Fintype.card Fq = 5 ^ 2) {u : ZMod 5} (hu : u = 1 ∨ u = 4) :
    (definingSetD1 5 3 1 (Fq := Fq) u).card = 125 ∧
      Module.finrank (ZMod 5) (tracePairCode 5 (definingSetD1 5 3 1 (Fq := Fq) u)) = 4 ∧
      (tracePairCode 5 (definingSetD1 5 3 1 (Fq := Fq) u) :
          Set (↥(definingSetD1 5 3 1 (Fq := Fq) u) → ZMod 5)).hammingMinDist = 85 ∧
      (tracePairCode 5 (definingSetD1 5 3 1 (Fq := Fq) u) :
          Set (↥(definingSetD1 5 3 1 (Fq := Fq) u) → ZMod 5)).weightPolynomial =
        1 + 36 • Polynomial.X ^ 85 + 524 • Polynomial.X ^ 100 + 64 • Polynomial.X ^ 110 ∧
      (tracePairCode 5 (definingSetD1 5 3 1 (Fq := Fq) u) :
          Set (↥(definingSetD1 5 3 1 (Fq := Fq) u) → ZMod 5)).weightEnumerator =
        MvPolynomial.X 0 ^ 125 + 36 • (MvPolynomial.X 0 ^ 40 * MvPolynomial.X 1 ^ 85) +
          524 • (MvPolynomial.X 0 ^ 25 * MvPolynomial.X 1 ^ 100) +
          64 • (MvPolynomial.X 0 ^ 15 * MvPolynomial.X 1 ^ 110) ∧
      #{w ∈ Finset.Icc 1 125 |
          (tracePairCode 5 (definingSetD1 5 3 1 (Fq := Fq) u) :
            Set (↥(definingSetD1 5 3 1 (Fq := Fq) u) → ZMod 5)).weightDistribution w ≠ 0} = 3 := by
  have hu0 : u ≠ 0 := by rcases hu with rfl | rfl <;> decide
  have hu1 : u ^ 2 ≠ (eTot 3 1 : ZMod 5) ^ 2 := by
    rw [eTot_three_one]; rcases hu with rfl | rfl <;> decide
  have hu2 : u ^ 2 = ((3 ^ (1 - 1) : ℕ) : ZMod 5) ^ 2 := by rcases hu with rfl | rfl <;> decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hℓ : Nat.Prime 3 := by decide
  have hcard' : Fintype.card Fq = 5 ^ eTot 3 1 := by rw [hcard, eTot_three_one]
  have hlen : (definingSetD1 5 3 1 (Fq := Fq) u).card = 125 := by
    rw [← Fintype.card_coe, card_coe_definingSetD1_ne_zero (by decide) hℓ (by decide) (by decide)
      one_pos orderOf_five_zmod_six hcard' hu0, eTot_three_one]
    decide
  have hdim : Module.finrank (ZMod 5) (tracePairCode 5 (definingSetD1 5 3 1 (Fq := Fq) u)) = 4 := by
    rw [finrank_tracePairCode_definingSetD1 (by decide) hℓ (by decide) (by decide) one_pos
      orderOf_five_zmod_six hcard' u, eTot_three_one]
  have hpoly_raw := weightPolynomial_tracePairCode_definingSetD1_case6 (Fq := Fq) (by decide) hℓ
    (by decide) (by decide) one_pos orderOf_five_zmod_six hcard' hu0 hu1 hu2
  have hpoly : (tracePairCode 5 (definingSetD1 5 3 1 (Fq := Fq) u) :
      Set (↥(definingSetD1 5 3 1 (Fq := Fq) u) → ZMod 5)).weightPolynomial =
      1 + 36 • Polynomial.X ^ 85 + 524 • Polynomial.X ^ 100 + 64 • Polynomial.X ^ 110 := by
    rw [hpoly_raw, eTot_three_one, eHalf_three_one, expN_five_three_one, sParam_five_three_one]
    norm_num
    ring
  have hpoly_fin : (tracePairCode 5 (definingSetD1 5 3 1 (Fq := Fq) u) :
      Set (↥(definingSetD1 5 3 1 (Fq := Fq) u) → ZMod 5)).weightPolynomial =
      1 + ∑ i : Fin 3, (![36, 524, 64] i) • Polynomial.X ^ (![85, 100, 110] i) := by
    rw [hpoly]; simp [Fin.sum_univ_three, add_assoc]
  have hfc : Fintype.card ↥(definingSetD1 5 3 1 (Fq := Fq) u) = 125 := by
    rw [Fintype.card_coe, hlen]
  obtain ⟨hd, henum, hcnt⟩ := code_summary_of_weightPolynomial_fin
    (tracePairCode 5 (definingSetD1 5 3 1 (Fq := Fq) u)) (Nat.zero_lt_succ 2)
    ![85, 100, 110] ![36, 524, 64] hpoly_fin (fun i ↦ by fin_cases i <;> decide)
    (fun i ↦ by rw [hfc]; fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)
    (fun i ↦ by fin_cases i <;> simp)
    (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp at h ⊢)
  rw [hfc] at henum hcnt
  rw [Fin.sum_univ_three] at henum
  exact ⟨hlen, hdim, hd, hpoly, by simpa [add_assoc] using henum, hcnt⟩

/-- Example 5 (`main.tex:982–984`): for $p = 7$, $\ell = 5$, $k = 1$, and $u \in \{2, 5\}$,
$\mathcal{C}_{D_u}$ is an optimal two-weight $[823543, 8, 705894]$ code over $\mathbb{F}_7$
attaining the Griesmer bound with weight enumerator
$1 + 5764794 z^{705894} + 6 z^{823543}$. -/
theorem example5_code_parameters {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [Algebra (ZMod 7) Fq] (hcard : Fintype.card Fq = 7 ^ 4) {u : ZMod 7} (hu : u = 2 ∨ u = 5) :
    (definingSetD1 7 5 1 (Fq := Fq) u).card = 823543 ∧
      Module.finrank (ZMod 7) (tracePairCode 7 (definingSetD1 7 5 1 (Fq := Fq) u)) = 8 ∧
      (tracePairCode 7 (definingSetD1 7 5 1 (Fq := Fq) u) :
          Set (↥(definingSetD1 7 5 1 (Fq := Fq) u) → ZMod 7)).hammingMinDist = 705894 ∧
      TauCeti.griesmerBound (Fintype.card (ZMod 7))
          (Module.finrank (ZMod 7) (tracePairCode 7 (definingSetD1 7 5 1 (Fq := Fq) u)))
          (tracePairCode 7 (definingSetD1 7 5 1 (Fq := Fq) u) :
            Set (↥(definingSetD1 7 5 1 (Fq := Fq) u) → ZMod 7)).hammingMinDist =
        Fintype.card ↥(definingSetD1 7 5 1 (Fq := Fq) u) ∧
      (tracePairCode 7 (definingSetD1 7 5 1 (Fq := Fq) u) :
          Set (↥(definingSetD1 7 5 1 (Fq := Fq) u) → ZMod 7)).weightPolynomial =
        1 + 5764794 • Polynomial.X ^ 705894 + 6 • Polynomial.X ^ 823543 ∧
      (tracePairCode 7 (definingSetD1 7 5 1 (Fq := Fq) u) :
          Set (↥(definingSetD1 7 5 1 (Fq := Fq) u) → ZMod 7)).weightEnumerator =
        MvPolynomial.X 0 ^ 823543 +
          5764794 • (MvPolynomial.X 0 ^ 117649 * MvPolynomial.X 1 ^ 705894) +
          6 • MvPolynomial.X 1 ^ 823543 ∧
      #{w ∈ Finset.Icc 1 823543 |
          (tracePairCode 7 (definingSetD1 7 5 1 (Fq := Fq) u) :
            Set (↥(definingSetD1 7 5 1 (Fq := Fq) u) → ZMod 7)).weightDistribution w ≠ 0} = 2 := by
  have hu0 : u ≠ 0 := by rcases hu with rfl | rfl <;> decide
  have hu1 : u ^ 2 ≠ (eTot 5 1 : ZMod 7) ^ 2 := by
    rw [eTot_five_one]; rcases hu with rfl | rfl <;> decide
  have hu2 : u ^ 2 ≠ ((5 ^ (1 - 1) : ℕ) : ZMod 7) ^ 2 := by rcases hu with rfl | rfl <;> decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hℓ : Nat.Prime 5 := by decide
  have hcard' : Fintype.card Fq = 7 ^ eTot 5 1 := by rw [hcard, eTot_five_one]
  obtain ⟨hlen_coe, hdim, hd, hgries, hcnt, hpoly, henum⟩ :=
    corollary1_optimal_two_weight_code (by decide) hℓ (by decide) (by decide) one_pos
      orderOf_seven_zmod_ten hcard' hu0 hu1 hu2
  rw [Fintype.card_coe, eTot_five_one] at hlen_coe
  rw [eTot_five_one] at hdim hd hcnt hpoly henum
  norm_num at hlen_coe hdim hd hcnt hpoly henum
  exact ⟨hlen_coe, hdim, hd, hgries, by rw [hpoly]; ring, by rw [henum]; ring, hcnt⟩

end Section3Examples

/-! ### 4. Quadratic Bent Functions in `RF` -/

section QuadraticBent

private lemma isRF_trace_mul_sq {p m : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hm : 2 ≤ m)
    (hme : Even m) {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq] [Algebra (ZMod p) Fq]
    (hcard : Fintype.card Fq = p ^ m) {a : Fq} (ha : a ≠ 0) :
    IsRF p (fun x : Fq ↦ Algebra.trace (ZMod p) Fq (a * x ^ 2))
      (fun lam : Fq ↦ Algebra.trace (ZMod p) Fq (-(lam ^ 2 / (4 * a))))
      (-quadraticChar Fq a) := by
  have : CharP Fq p := (Algebra.charP_iff (ZMod p) Fq p).mp inferInstance
  have hp : p.Prime := Fact.out
  have hfin : Module.finrank (ZMod p) Fq = m := by
    have hpow := FiniteField.pow_finrank_eq_card p Fq
    rw [hcard] at hpow
    exact Nat.pow_right_injective hp.one_lt hpow
  have hneg1 : (-1 : ℂ) ^ (m - 1) = -1 := by
    obtain ⟨r, rfl⟩ := hme
    have hr1 : 1 ≤ r := by omega
    exact (show Odd (r + r - 1) from ⟨r - 1, by omega⟩).neg_one_pow
  rw [isRF_def, isWeaklyRegularBent_def]
  refine ⟨⟨?_, fun lam ↦ ?_⟩, by simp, 2, two_pos, even_two, by simp, fun c _ x ↦ ?_⟩
  · rcases quadraticChar_dichotomy ha with h | h <;> rw [h] <;> decide
  · rw [walshTransform_def]
    have hsum : (∑ x : Fq, ZMod.stdAddChar
        (Algebra.trace (ZMod p) Fq (a * x ^ 2) - Algebra.trace (ZMod p) Fq (lam * x))) =
        ∑ x : Fq, AddChar.FiniteField.stdAddChar Fq (a * x ^ 2 + (-lam) * x + 0) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [stdAddChar_eq_zmod_trace, ← map_sub]
      congr 2
      ring
    rw [hsum, sum_quadratic_eq_paper hp2 ha (-lam) 0,
      gaussSum_quadraticChar_eq_paper hp2 hcard, hneg1, sqrtPStar_even_pow hme,
      stdAddChar_eq_zmod_trace, hfin, sqrtPStar_even_pow hme,
      show (0 : Fq) - (-lam) ^ 2 * (4 * a)⁻¹ = -(lam ^ 2 / (4 * a)) by
        rw [zero_sub, neg_sq, div_eq_mul_inv]]
    push_cast
    ring
  · have hsmul : a * (c • x) ^ 2 = (c ^ 2) • (a * x ^ 2) := by
      rw [Algebra.smul_def, Algebra.smul_def, map_pow]
      ring
    rw [hsmul, LinearMap.map_smul, smul_eq_mul]

private lemma isQuadraticDual_trace_mul_sq {p : ℕ} {Fq : Type*} [Field Fq] [Algebra (ZMod p) Fq]
    (a : Fq) :
    IsQuadraticDual p (fun lam : Fq ↦ Algebra.trace (ZMod p) Fq (-(lam ^ 2 / (4 * a)))) := by
  rw [isQuadraticDual_def]
  intro c _ lam
  have hsmul : -((c • lam) ^ 2 / (4 * a)) = (c ^ 2) • (-(lam ^ 2 / (4 * a))) := by
    rw [Algebra.smul_def, Algebra.smul_def, map_pow]
    ring
  rw [hsmul, LinearMap.map_smul, smul_eq_mul]

private lemma quadraticChar_primitive_eq_neg_one {p m : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hm : 2 ≤ m) {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (hcard : Fintype.card Fq = p ^ m) {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤) :
    quadraticChar Fq (α : Fq) = -1 := by
  have hp : p.Prime := Fact.out
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hpow_odd : p ^ m % 2 = 1 := Nat.odd_iff.mp (Odd.pow (Nat.odd_iff.mpr hp_odd))
  have hcard_u : Fintype.card Fqˣ = p ^ m - 1 := by rw [Fintype.card_units, hcard]
  have hord : orderOf α = p ^ m - 1 := by
    have h1 : Nat.card (Subgroup.zpowers α) = orderOf α := Nat.card_zpowers α
    have h2 : Nat.card (Subgroup.zpowers α) = Nat.card Fqˣ := by
      rw [hα]; exact Nat.card_congr (Equiv.Set.univ _)
    rw [← h1, h2, Nat.card_eq_fintype_card, hcard_u]
  refine quadraticChar_neg_one_iff_not_isSquare.mpr ?_
  rintro ⟨b, hb⟩
  have hb0 : b ≠ 0 := fun h0 ↦ α.ne_zero (by rw [hb, h0, mul_zero])
  let u : Fqˣ := Units.mk0 b hb0
  have hu2 : u ^ 2 = α := Units.ext (by simp [u, sq, hb])
  have hpow1 : α ^ ((p ^ m - 1) / 2) = 1 := by
    rw [← hu2, ← pow_mul, show 2 * ((p ^ m - 1) / 2) = p ^ m - 1 by omega,
      ← hcard_u, pow_card_eq_one]
  have hdvd := orderOf_dvd_of_pow_eq_one hpow1
  rw [hord] at hdvd
  have hpos : 0 < (p ^ m - 1) / 2 := by
    have h3 : 3 ≤ p ^ m := (by have := hp.two_le; omega : 3 ≤ p).trans
      ((pow_one p).symm.le.trans (Nat.pow_le_pow_right hp.pos (by omega)))
    omega
  have hle := Nat.le_of_dvd hpos hdvd
  omega

/-- The quadratic trace function $f(x) = \mathrm{Tr}_1^m(x^2)$ over $\mathbb{F}_{p^m}$ ($p$ odd,
$m \ge 2$ even) lies in $\mathcal{RF}$ with dual $f^*(\lambda) = \mathrm{Tr}_1^m(-\lambda^2 / 4)$
and sign $\varepsilon_f = -1$. -/
theorem isRF_trace_sq {p m : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hm : 2 ≤ m) (hme : Even m)
    {Fq : Type*} [Field Fq] [Fintype Fq] [Algebra (ZMod p) Fq]
    (hcard : Fintype.card Fq = p ^ m) :
    IsRF p (fun x : Fq ↦ Algebra.trace (ZMod p) Fq (x ^ 2))
      (fun lam : Fq ↦ Algebra.trace (ZMod p) Fq (-(lam ^ 2 / 4))) (-1) := by
  classical
  have h := isRF_trace_mul_sq hp2 hm hme hcard (one_ne_zero (α := Fq))
  simpa only [one_mul, mul_one, map_one] using h

/-- The dual $f^*(\lambda) = \mathrm{Tr}_1^m(-\lambda^2 / 4)$ of $x \mapsto \mathrm{Tr}_1^m(x^2)$
satisfies the quadratic-form homogeneity condition $f^*(c\lambda) = c^2 f^*(\lambda)$. -/
theorem isQuadraticDual_trace_sq {p : ℕ} {Fq : Type*} [Field Fq] [Algebra (ZMod p) Fq] :
    IsQuadraticDual p (fun lam : Fq ↦ Algebra.trace (ZMod p) Fq (-(lam ^ 2 / 4))) := by
  simpa only [mul_one] using isQuadraticDual_trace_mul_sq (p := p) (1 : Fq)

/-- For a primitive element $\alpha \in \mathbb{F}_{p^m}^*$ ($p$ odd, $m \ge 2$ even),
$f(x) = \mathrm{Tr}_1^m(\alpha x^2)$ lies in $\mathcal{RF}$ with dual
$f^*(\lambda) = \mathrm{Tr}_1^m(-\lambda^2 / (4\alpha))$ and sign $\varepsilon_f = 1$. -/
theorem isRF_trace_prim_mul_sq {p m : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hm : 2 ≤ m)
    (hme : Even m) {Fq : Type*} [Field Fq] [Fintype Fq] [Algebra (ZMod p) Fq]
    (hcard : Fintype.card Fq = p ^ m) {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤) :
    IsRF p (fun x : Fq ↦ Algebra.trace (ZMod p) Fq ((α : Fq) * x ^ 2))
      (fun lam : Fq ↦ Algebra.trace (ZMod p) Fq (-(lam ^ 2 / (4 * (α : Fq))))) 1 := by
  classical
  have h := isRF_trace_mul_sq hp2 hm hme hcard α.ne_zero
  rwa [quadraticChar_primitive_eq_neg_one hp2 hm hcard hα, neg_neg] at h

/-- The dual $f^*(\lambda) = \mathrm{Tr}_1^m(-\lambda^2 / (4\alpha))$ of
$x \mapsto \mathrm{Tr}_1^m(\alpha x^2)$ satisfies $f^*(c\lambda) = c^2 f^*(\lambda)$. -/
theorem isQuadraticDual_trace_prim_mul_sq {p : ℕ} {Fq : Type*} [Field Fq] [Algebra (ZMod p) Fq]
    {α : Fqˣ} :
    IsQuadraticDual p (fun lam : Fq ↦ Algebra.trace (ZMod p) Fq (-(lam ^ 2 / (4 * (α : Fq))))) :=
  isQuadraticDual_trace_mul_sq (α : Fq)

end QuadraticBent

/-! ### 5. Section 4 Explicit Code Examples (Examples 6–8) -/

section Section4Examples

private lemma eTot_seven_one : eTot 7 1 = 6 := by
  rw [eTot_eq (by decide) one_pos]; decide

private lemma eHalf_seven_one : eHalf 7 1 = 3 := by
  rw [eHalf_def, eTot_seven_one]

private lemma expN_three_seven_one : expN 3 7 1 = 52 := by
  rw [expN_def, eTot_seven_one]; decide

private lemma sParam_three_seven_one : sParam 3 7 1 = 2 := by
  rw [sParam_def, eHalf_seven_one]; decide

private lemma spsDivP_three_seven_one : spsDivP 3 7 1 = -9 := by
  rw [spsDivP_def, eHalf_seven_one]; decide

private lemma orderOf_three_zmod_fourteen : orderOf (3 : ZMod (2 * 7 ^ 1)) = eTot 7 1 := by
  rw [eTot_seven_one, orderOf_eq_iff (by decide : 0 < 6)]
  refine ⟨by decide, fun m hm1 hm0 ↦ ?_⟩
  rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5) with
    rfl | rfl | rfl | rfl | rfl <;> decide

private lemma not_isSquare_two_zmod_five : ¬IsSquare (2 : ZMod 5) := by
  rintro ⟨x, hx⟩
  fin_cases x <;> exact absurd (congrArg ZMod.val hx) (by decide)

private lemma case3Eta1_five_three_one (hp : Fact (Nat.Prime 5)) :
    @case3Eta1 5 3 1 hp = -1 := by
  rw [case3Eta1_def, eTot_three_one]
  exact quadraticChar_neg_one_iff_not_isSquare.mpr not_isSquare_two_zmod_five

private lemma case3Eta2_five_three_one (hp : Fact (Nat.Prime 5)) :
    @case3Eta2 5 3 1 hp = 1 := by
  rw [case3Eta2_def]
  simp

private lemma case3T_five_three_one (hp : Fact (Nat.Prime 5)) :
    @case3T 5 3 1 hp = 1 := by
  rw [case3T_def, ← case3Eta1_def, ← case3Eta2_def,
    case3Eta1_five_three_one hp, case3Eta2_five_three_one hp]
  norm_num

private lemma d2Case2Weight_three_seven_one :
    ∀ i : Fin 6, d2Case2Weight 3 7 1 (-1) i =
      (![(118098, 260), (115668, 162864), (115182, 27144),
        (114372, 468), (115344, 146016), (115830, 194688)] i).1 := by
  intro i
  simp only [d2Case2Weight_apply, d2Case2WeightInt_apply, eTot_seven_one, eHalf_seven_one,
    expN_three_seven_one, sParam_three_seven_one, spsDivP_three_seven_one]
  fin_cases i <;> decide

private lemma d2Case2Freq_three_seven_one :
    ∀ i : Fin 6, d2Case2Freq 3 7 1 (-1) i =
      (![(118098, 260), (115668, 162864), (115182, 27144),
        (114372, 468), (115344, 146016), (115830, 194688)] i).2 := by
  intro i
  simp only [d2Case2Freq_apply, d2Case2FreqInt_apply, eTot_seven_one, expN_three_seven_one,
    spsDivP_three_seven_one]
  fin_cases i <;> decide

/-- Example 6 (`main.tex:1411–1413`): for $p = 3$, $\ell = 7$, $k = 1$, and
$f(x) = \mathrm{Tr}_1^6(x^2)$ over $\mathbb{F}_{3^6}$, $\mathcal{C}_{D'}$ is a 6-weight
$[173420, 12, 114372]$ code over $\mathbb{F}_3$ with weight enumerator
$1 + 468 z^{114372} + 27144 z^{115182} + 146016 z^{115344} + 162864 z^{115668} +
194688 z^{115830} + 260 z^{118098}$. -/
theorem example6_code_parameters {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [Algebra (ZMod 3) Fq] (hcard : Fintype.card Fq = 3 ^ 6) :
    let f : Fq → ZMod 3 := fun x ↦ Algebra.trace (ZMod 3) Fq (x ^ 2)
    (definingSetD2 3 7 1 (Fq := Fq) f).card = 173420 ∧
      Module.finrank (ZMod 3) (tracePairCode 3 (definingSetD2 3 7 1 (Fq := Fq) f)) = 12 ∧
      (tracePairCode 3 (definingSetD2 3 7 1 (Fq := Fq) f) :
          Set (↥(definingSetD2 3 7 1 (Fq := Fq) f) → ZMod 3)).hammingMinDist = 114372 ∧
      (tracePairCode 3 (definingSetD2 3 7 1 (Fq := Fq) f) :
          Set (↥(definingSetD2 3 7 1 (Fq := Fq) f) → ZMod 3)).weightPolynomial =
        1 + 468 • Polynomial.X ^ 114372 + 27144 • Polynomial.X ^ 115182 +
          146016 • Polynomial.X ^ 115344 + 162864 • Polynomial.X ^ 115668 +
          194688 • Polynomial.X ^ 115830 + 260 • Polynomial.X ^ 118098 ∧
      (tracePairCode 3 (definingSetD2 3 7 1 (Fq := Fq) f) :
          Set (↥(definingSetD2 3 7 1 (Fq := Fq) f) → ZMod 3)).weightEnumerator =
        MvPolynomial.X 0 ^ 173420 +
          468 • (MvPolynomial.X 0 ^ 59048 * MvPolynomial.X 1 ^ 114372) +
          27144 • (MvPolynomial.X 0 ^ 58238 * MvPolynomial.X 1 ^ 115182) +
          146016 • (MvPolynomial.X 0 ^ 58076 * MvPolynomial.X 1 ^ 115344) +
          162864 • (MvPolynomial.X 0 ^ 57752 * MvPolynomial.X 1 ^ 115668) +
          194688 • (MvPolynomial.X 0 ^ 57590 * MvPolynomial.X 1 ^ 115830) +
          260 • (MvPolynomial.X 0 ^ 55322 * MvPolynomial.X 1 ^ 118098) ∧
      #{w ∈ Finset.Icc 1 173420 |
          (tracePairCode 3 (definingSetD2 3 7 1 (Fq := Fq) f) :
            Set (↥(definingSetD2 3 7 1 (Fq := Fq) f) → ZMod 3)).weightDistribution w ≠ 0} = 6 := by
  intro f
  have hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hch3 : CharP Fq 3 := (Algebra.charP_iff (ZMod 3) Fq 3).mp inferInstance
  have hℓ : Nat.Prime 7 := by decide
  have hcard' : Fintype.card Fq = 3 ^ eTot 7 1 := by rw [hcard, eTot_seven_one]
  have hf := isRF_trace_sq (p := 3) (m := 6) (by decide) (by omega) (by decide) hcard
  have hfq : IsQuadraticDual 3 (fun lam : Fq ↦ Algebra.trace (ZMod 3) Fq (-(lam ^ 2 / 4))) :=
    isQuadraticDual_trace_sq
  have hlen : (definingSetD2 3 7 1 (Fq := Fq) f).card = 173420 := by
    have hZ := card_definingSetD2 (by decide) hℓ (by decide) (by decide) one_pos
      orderOf_three_zmod_fourteen hcard' hf
    exact Nat.cast_injective (R := ℤ) (by
      rw [hZ, eTot_seven_one, spsDivP_three_seven_one, expN_three_seven_one]; decide)
  have hdim : Module.finrank (ZMod 3) (tracePairCode 3 (definingSetD2 3 7 1 (Fq :=
    Fq) f)) = 12 := by
    rw [finrank_tracePairCode_definingSetD2 (by decide) hℓ (by decide) (by decide) one_pos
      orderOf_three_zmod_fourteen hcard' hf hfq, eTot_seven_one]
  have hpoly_raw := weightPolynomial_definingSetD2_case2 (by decide) hℓ (by decide) one_pos
    orderOf_three_zmod_fourteen hcard' hf hfq (by decide) (by decide)
  have hpoly : (tracePairCode 3 (definingSetD2 3 7 1 (Fq := Fq) f) :
      Set (↥(definingSetD2 3 7 1 (Fq := Fq) f) → ZMod 3)).weightPolynomial =
      1 + 468 • Polynomial.X ^ 114372 + 27144 • Polynomial.X ^ 115182 +
        146016 • Polynomial.X ^ 115344 + 162864 • Polynomial.X ^ 115668 +
        194688 • Polynomial.X ^ 115830 + 260 • Polynomial.X ^ 118098 := by
    rw [hpoly_raw, sum_fin_six]
    simp_rw [d2Case2Weight_three_seven_one, d2Case2Freq_three_seven_one]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  obtain ⟨hd, henum, hcnt⟩ := code_summary_of_fin_six
    (tracePairCode 3 (definingSetD2 3 7 1 (Fq := Fq) f))
    (by rw [Fintype.card_coe, hlen])
    ![114372, 115182, 115344, 115668, 115830, 118098] ![468, 27144, 146016, 162864, 194688, 260]
    hpoly (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)
    (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> simp)
    (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp at h ⊢)
  exact ⟨hlen, hdim, hd, hpoly, by simpa [add_assoc] using henum, hcnt⟩

private lemma case3NegWeight_five_three_one_pos (hp : Fact (Nat.Prime 5)) :
    ∀ i : Fin 9, @case3NegWeight 5 3 1 hp 1 i =
      (![(100, 8), (80, 216), (60, 0), (72, 8), (88, 8),
        (78, 64), (88, 128), (82, 128), (92, 64)] i).1 := by
  intro i
  simp only [case3NegWeight_def, case3NegWeightInt_eq, case3Eta1_five_three_one hp,
    case3FStarZeroWeight_def, case3DeltaZeroWeight_def, case3NonzeroWeight_def,
    case3T_five_three_one hp, baseWeightD2_def, eTot_three_one, eHalf_three_one,
    expN_five_three_one, sParam_five_three_one]
  fin_cases i <;> decide

private lemma case3NegFreq_five_three_one_pos :
    ∀ i : Fin 9, case3NegFreq 5 3 1 1 i =
      (![(100, 8), (80, 216), (60, 0), (72, 8), (88, 8),
        (78, 64), (88, 128), (82, 128), (92, 64)] i).2 := by
  intro i
  simp only [case3NegFreq_def, case3NegFreqInt_eq, case3M1_def, case3M2_def,
    eTot_three_one, expN_five_three_one, spsDivP_five_three_one]
  fin_cases i <;> decide

/-- Example 7 (`main.tex:1415–1417`): for $p = 5$, $\ell = 3$, $k = 1$, a primitive element
$\alpha \in \mathbb{F}_{5^2}^*$, and $f(x) = \mathrm{Tr}_1^2(\alpha x^{5^2 + 1})$,
$\mathcal{C}_{D'}$ is a 7-weight $[104, 4, 72]$ code over $\mathbb{F}_5$ with weight enumerator
$1 + 8 z^{72} + 64 z^{78} + 216 z^{80} + 128 z^{82} + 136 z^{88} + 64 z^{92} + 8 z^{100}$. -/
theorem example7_code_parameters {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [Algebra (ZMod 5) Fq] (hcard : Fintype.card Fq = 5 ^ 2) {α : Fqˣ}
    (hα : Subgroup.zpowers α = ⊤) :
    let f : Fq → ZMod 5 := fun x ↦ Algebra.trace (ZMod 5) Fq ((α : Fq) * x ^ (5 ^ 2 + 1))
    (definingSetD2 5 3 1 (Fq := Fq) f).card = 104 ∧
      Module.finrank (ZMod 5) (tracePairCode 5 (definingSetD2 5 3 1 (Fq := Fq) f)) = 4 ∧
      (tracePairCode 5 (definingSetD2 5 3 1 (Fq := Fq) f) :
          Set (↥(definingSetD2 5 3 1 (Fq := Fq) f) → ZMod 5)).hammingMinDist = 72 ∧
      (tracePairCode 5 (definingSetD2 5 3 1 (Fq := Fq) f) :
          Set (↥(definingSetD2 5 3 1 (Fq := Fq) f) → ZMod 5)).weightPolynomial =
        1 + 8 • Polynomial.X ^ 72 + 64 • Polynomial.X ^ 78 + 216 • Polynomial.X ^ 80 +
          128 • Polynomial.X ^ 82 + 136 • Polynomial.X ^ 88 + 64 • Polynomial.X ^ 92 +
          8 • Polynomial.X ^ 100 ∧
      (tracePairCode 5 (definingSetD2 5 3 1 (Fq := Fq) f) :
          Set (↥(definingSetD2 5 3 1 (Fq := Fq) f) → ZMod 5)).weightEnumerator =
        MvPolynomial.X 0 ^ 104 + 8 • (MvPolynomial.X 0 ^ 32 * MvPolynomial.X 1 ^ 72) +
          64 • (MvPolynomial.X 0 ^ 26 * MvPolynomial.X 1 ^ 78) +
          216 • (MvPolynomial.X 0 ^ 24 * MvPolynomial.X 1 ^ 80) +
          128 • (MvPolynomial.X 0 ^ 22 * MvPolynomial.X 1 ^ 82) +
          136 • (MvPolynomial.X 0 ^ 16 * MvPolynomial.X 1 ^ 88) +
          64 • (MvPolynomial.X 0 ^ 12 * MvPolynomial.X 1 ^ 92) +
          8 • (MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 100) ∧
      #{w ∈ Finset.Icc 1 104 |
          (tracePairCode 5 (definingSetD2 5 3 1 (Fq := Fq) f) :
            Set (↥(definingSetD2 5 3 1 (Fq := Fq) f) → ZMod 5)).weightDistribution w ≠ 0} = 7 := by
  intro f
  have hf_eq : f = fun x : Fq ↦ Algebra.trace (ZMod 5) Fq ((α : Fq) * x ^ 2) := by
    ext x; dsimp only [f]; rw [pow_succ, ← hcard, FiniteField.pow_card, sq]
  rw [hf_eq]
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hch5 : CharP Fq 5 := (Algebra.charP_iff (ZMod 5) Fq 5).mp inferInstance
  have hℓ : Nat.Prime 3 := by decide
  have hcard' : Fintype.card Fq = 5 ^ eTot 3 1 := by rw [hcard, eTot_three_one]
  have hf := isRF_trace_prim_mul_sq (p := 5) (m := 2) (by decide) le_rfl even_two hcard hα
  have hfq : IsQuadraticDual 5
      (fun lam : Fq ↦ Algebra.trace (ZMod 5) Fq (-(lam ^ 2 / (4 * (α : Fq))))) :=
    isQuadraticDual_trace_prim_mul_sq
  have hη : case3Eta1 5 3 1 = -case3Eta2 5 3 1 := by
    rw [case3Eta1_five_three_one hp5, case3Eta2_five_three_one hp5]
  have hlen : (definingSetD2 5 3 1 (Fq := Fq)
      (fun x : Fq ↦ Algebra.trace (ZMod 5) Fq ((α : Fq) * x ^ 2))).card = 104 := by
    have hZ := card_definingSetD2 (by decide) hℓ (by decide) (by decide) one_pos
      orderOf_five_zmod_six hcard' hf
    exact Nat.cast_injective (R := ℤ) (by
      rw [hZ, eTot_three_one, spsDivP_five_three_one, expN_five_three_one]; decide)
  have hdim : Module.finrank (ZMod 5) (tracePairCode 5 (definingSetD2 5 3 1 (Fq := Fq)
      (fun x : Fq ↦ Algebra.trace (ZMod 5) Fq ((α : Fq) * x ^ 2)))) = 4 := by
    rw [finrank_tracePairCode_definingSetD2 (by decide) hℓ (by decide) (by decide) one_pos
      orderOf_five_zmod_six hcard' hf hfq, eTot_three_one]
  have hpoly_raw := weightPolynomial_definingSetD2_case3_neg (by decide) hℓ (by decide) (by decide)
    one_pos orderOf_five_zmod_six hcard' hf hfq (by decide) (by decide) hη
  have hpoly : (tracePairCode 5 (definingSetD2 5 3 1 (Fq := Fq)
      (fun x : Fq ↦ Algebra.trace (ZMod 5) Fq ((α : Fq) * x ^ 2))) :
      Set (↥(definingSetD2 5 3 1 (Fq := Fq)
        (fun x : Fq ↦ Algebra.trace (ZMod 5) Fq ((α : Fq) * x ^ 2))) → ZMod 5)).weightPolynomial =
      1 + 8 • Polynomial.X ^ 72 + 64 • Polynomial.X ^ 78 + 216 • Polynomial.X ^ 80 +
        128 • Polynomial.X ^ 82 + 136 • Polynomial.X ^ 88 + 64 • Polynomial.X ^ 92 +
        8 • Polynomial.X ^ 100 := by
    rw [hpoly_raw, sum_fin_nine]
    simp_rw [case3NegWeight_five_three_one_pos hp5, case3NegFreq_five_three_one_pos]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  obtain ⟨hd, henum, hcnt⟩ := code_summary_of_card_eq
    (tracePairCode 5 (definingSetD2 5 3 1 (Fq := Fq)
      (fun x : Fq ↦ Algebra.trace (ZMod 5) Fq ((α : Fq) * x ^ 2))))
    (Nat.zero_lt_succ 6) (by rw [Fintype.card_coe, hlen])
    ![72, 78, 80, 82, 88, 92, 100] ![8, 64, 216, 128, 136, 64, 8]
    (by rw [hpoly, sum_fin_seven]; simp [add_assoc])
    (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)
    (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> simp)
    (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp at h ⊢)
  rw [sum_fin_seven] at henum
  exact ⟨hlen, hdim, hd, hpoly, by simpa [add_assoc] using henum, hcnt⟩

private lemma case3NegWeight_five_three_one_neg (hp : Fact (Nat.Prime 5)) :
    ∀ i : Fin 9, @case3NegWeight 5 3 1 hp (-1) i =
      (![(100, 0), (120, 24), (140, 0), (128, 12), (112, 12),
        (122, 96), (112, 192), (118, 192), (108, 96)] i).1 := by
  intro i
  simp only [case3NegWeight_def, case3NegWeightInt_eq, case3Eta1_five_three_one hp,
    case3FStarZeroWeight_def, case3DeltaZeroWeight_def, case3NonzeroWeight_def,
    case3T_five_three_one hp, baseWeightD2_def, eTot_three_one, eHalf_three_one,
    expN_five_three_one, sParam_five_three_one]
  fin_cases i <;> decide

private lemma case3NegFreq_five_three_one_neg :
    ∀ i : Fin 9, case3NegFreq 5 3 1 (-1) i =
      (![(100, 0), (120, 24), (140, 0), (128, 12), (112, 12),
        (122, 96), (112, 192), (118, 192), (108, 96)] i).2 := by
  intro i
  simp only [case3NegFreq_def, case3NegFreqInt_eq, case3M1_def, case3M2_def,
    eTot_three_one, expN_five_three_one, spsDivP_five_three_one]
  fin_cases i <;> decide

/-- Example 8 (`main.tex:1419–1421`): for $p = 5$, $\ell = 3$, $k = 1$, and
$f(x) = \mathrm{Tr}_1^2(x^{5^2 + 1})$ over $\mathbb{F}_{5^2}$, $\mathcal{C}_{D'}$ is a 6-weight
$[144, 4, 108]$ code over $\mathbb{F}_5$ with weight enumerator
$1 + 96 z^{108} + 204 z^{112} + 192 z^{118} + 24 z^{120} + 96 z^{122} + 12 z^{128}$. -/
theorem example8_code_parameters {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [Algebra (ZMod 5) Fq] (hcard : Fintype.card Fq = 5 ^ 2) :
    let f : Fq → ZMod 5 := fun x ↦ Algebra.trace (ZMod 5) Fq (x ^ (5 ^ 2 + 1))
    (definingSetD2 5 3 1 (Fq := Fq) f).card = 144 ∧
      Module.finrank (ZMod 5) (tracePairCode 5 (definingSetD2 5 3 1 (Fq := Fq) f)) = 4 ∧
      (tracePairCode 5 (definingSetD2 5 3 1 (Fq := Fq) f) :
          Set (↥(definingSetD2 5 3 1 (Fq := Fq) f) → ZMod 5)).hammingMinDist = 108 ∧
      (tracePairCode 5 (definingSetD2 5 3 1 (Fq := Fq) f) :
          Set (↥(definingSetD2 5 3 1 (Fq := Fq) f) → ZMod 5)).weightPolynomial =
        1 + 96 • Polynomial.X ^ 108 + 204 • Polynomial.X ^ 112 + 192 • Polynomial.X ^ 118 +
          24 • Polynomial.X ^ 120 + 96 • Polynomial.X ^ 122 + 12 • Polynomial.X ^ 128 ∧
      (tracePairCode 5 (definingSetD2 5 3 1 (Fq := Fq) f) :
          Set (↥(definingSetD2 5 3 1 (Fq := Fq) f) → ZMod 5)).weightEnumerator =
        MvPolynomial.X 0 ^ 144 + 96 • (MvPolynomial.X 0 ^ 36 * MvPolynomial.X 1 ^ 108) +
          204 • (MvPolynomial.X 0 ^ 32 * MvPolynomial.X 1 ^ 112) +
          192 • (MvPolynomial.X 0 ^ 26 * MvPolynomial.X 1 ^ 118) +
          24 • (MvPolynomial.X 0 ^ 24 * MvPolynomial.X 1 ^ 120) +
          96 • (MvPolynomial.X 0 ^ 22 * MvPolynomial.X 1 ^ 122) +
          12 • (MvPolynomial.X 0 ^ 16 * MvPolynomial.X 1 ^ 128) ∧
      #{w ∈ Finset.Icc 1 144 |
          (tracePairCode 5 (definingSetD2 5 3 1 (Fq := Fq) f) :
            Set (↥(definingSetD2 5 3 1 (Fq := Fq) f) → ZMod 5)).weightDistribution w ≠ 0} = 6 := by
  intro f
  have hf_eq : f = fun x : Fq ↦ Algebra.trace (ZMod 5) Fq (x ^ 2) := by
    ext x; dsimp only [f]; rw [pow_succ, ← hcard, FiniteField.pow_card, sq]
  rw [hf_eq]
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hch5 : CharP Fq 5 := (Algebra.charP_iff (ZMod 5) Fq 5).mp inferInstance
  have hℓ : Nat.Prime 3 := by decide
  have hcard' : Fintype.card Fq = 5 ^ eTot 3 1 := by rw [hcard, eTot_three_one]
  have hf := isRF_trace_sq (p := 5) (m := 2) (by decide) le_rfl even_two hcard
  have hfq : IsQuadraticDual 5 (fun lam : Fq ↦ Algebra.trace (ZMod 5) Fq (-(lam ^ 2 / 4))) :=
    isQuadraticDual_trace_sq
  have hη : case3Eta1 5 3 1 = -case3Eta2 5 3 1 := by
    rw [case3Eta1_five_three_one hp5, case3Eta2_five_three_one hp5]
  have hlen : (definingSetD2 5 3 1 (Fq := Fq)
      (fun x : Fq ↦ Algebra.trace (ZMod 5) Fq (x ^ 2))).card = 144 := by
    have hZ := card_definingSetD2 (by decide) hℓ (by decide) (by decide) one_pos
      orderOf_five_zmod_six hcard' hf
    exact Nat.cast_injective (R := ℤ) (by
      rw [hZ, eTot_three_one, spsDivP_five_three_one, expN_five_three_one]; decide)
  have hdim : Module.finrank (ZMod 5) (tracePairCode 5 (definingSetD2 5 3 1 (Fq := Fq)
      (fun x : Fq ↦ Algebra.trace (ZMod 5) Fq (x ^ 2)))) = 4 := by
    rw [finrank_tracePairCode_definingSetD2 (by decide) hℓ (by decide) (by decide) one_pos
      orderOf_five_zmod_six hcard' hf hfq, eTot_three_one]
  have hpoly_raw := weightPolynomial_definingSetD2_case3_neg (by decide) hℓ (by decide) (by decide)
    one_pos orderOf_five_zmod_six hcard' hf hfq (by decide) (by decide) hη
  have hpoly : (tracePairCode 5 (definingSetD2 5 3 1 (Fq := Fq)
      (fun x : Fq ↦ Algebra.trace (ZMod 5) Fq (x ^ 2))) :
      Set (↥(definingSetD2 5 3 1 (Fq := Fq)
        (fun x : Fq ↦ Algebra.trace (ZMod 5) Fq (x ^ 2))) → ZMod 5)).weightPolynomial =
      1 + 96 • Polynomial.X ^ 108 + 204 • Polynomial.X ^ 112 + 192 • Polynomial.X ^ 118 +
        24 • Polynomial.X ^ 120 + 96 • Polynomial.X ^ 122 + 12 • Polynomial.X ^ 128 := by
    rw [hpoly_raw, sum_fin_nine]
    simp_rw [case3NegWeight_five_three_one_neg hp5, case3NegFreq_five_three_one_neg]
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  obtain ⟨hd, henum, hcnt⟩ := code_summary_of_fin_six
    (tracePairCode 5 (definingSetD2 5 3 1 (Fq := Fq)
      (fun x : Fq ↦ Algebra.trace (ZMod 5) Fq (x ^ 2))))
    (by rw [Fintype.card_coe, hlen])
    ![108, 112, 118, 120, 122, 128] ![96, 204, 192, 24, 96, 12]
    hpoly (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)
    (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> simp)
    (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp at h ⊢)
  exact ⟨hlen, hdim, hd, hpoly, by simpa [add_assoc] using henum, hcnt⟩

end Section4Examples

end Papers.arxiv_2510_25578
