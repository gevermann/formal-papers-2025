module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shan Jin, Yuhan Huang, Shaojun Wu, Guanyu
   Zhou, Chang-Ling Zou, Luyan Sun, Xiaoting Wang, "Fixed-point quantum continuous search
   algorithm with optimal query complexity", arXiv:2502.15556, https://arxiv.org/abs/2502.15556,
   DOI: https://doi.org/10.1007/s11433-024-2629-1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Cyclotomic Matrix Trace and Chebyshev Product Identities

This module provides the unconditional $2 \times 2$ matrix algebra underlying the fixed-point
quantum continuous search success-probability identity of Section 2.1 (`main.tex:200-204`) of
`arXiv:2502.15556`.

## Main definitions

- `matProdRight`: Ordered left-multiplying matrix product $\prod_{m=k-1}^0 F(m)$.
- `reflU0`, `diagS`, `unnormS`, `matZ`, `unnormProd`: $2 \times 2$ building blocks for the
  Yoder–Low–Chuang fixed-point search product.

## Main results

- `trace_matProdRight_add_rootOfUnity`: Cyclotomic matrix trace identity
  $\mathrm{tr}\big(\prod_{m=L-1}^0 (A + \omega^m B)\big) =
  \mathrm{tr}(A^L) + (-1)^{L-1}\mathrm{tr}(B^L)$.
- `trace_pow_eq_two_mul_chebyshevT`: Unimodular $2 \times 2$ Cayley–Hamilton Chebyshev trace
  formula $\mathrm{tr}(K^n) = 2 T_n(x)$ for $\det K = 1, \mathrm{tr}(K) = 2x$.
- `unnormProd_zero_zero`: Exact $(0, 0)$ entry identity
  $\cosh u \cdot (W_{2q}(b, a))_{0, 0} = \frac{(-1)^q}{2^{2q}} T_{2q+1}(b \cosh u)$.
- `prod_norm_cos_eq`: Exact denominator product
  $\prod_{m=1}^{2q} \|\cos(\frac{m\pi}{L} - iu)\| = \frac{\cosh(Lu)}{2^{2q}\cosh u}$.
-/

public section

namespace Papers.arxiv_2502_15556

open Complex Matrix Polynomial

section CyclotomicMatrixTrace

/-- Left-multiplying ordered product `F (k - 1) * ... * F 1 * F 0`. -/
def matProdRight (F : ℕ → Matrix (Fin 2) (Fin 2) ℂ) : ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | k + 1 => F k * matProdRight F k

/-- Base case `matProdRight F 0 = 1`. -/
@[simp]
theorem matProdRight_zero (F : ℕ → Matrix (Fin 2) (Fin 2) ℂ) : matProdRight F 0 = 1 := by
  rfl

/-- Inductive step `matProdRight F (k + 1) = F k * matProdRight F k`. -/
theorem matProdRight_succ (F : ℕ → Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ) :
    matProdRight F (k + 1) = F k * matProdRight F k := by
  rfl

/-- Word product of matrices chosen by a Boolean word `f : Fin k → Bool`. -/
private def wordMat (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ {k : ℕ}, (Fin k → Bool) → Matrix (Fin 2) (Fin 2) ℂ
  | 0, _ => 1
  | k + 1, f =>
    (if f ⟨k, Nat.lt_succ_self k⟩ then B else A) *
      wordMat A B (fun i : Fin k ↦ f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

/-- Root-of-unity scalar weight attached to a Boolean word `f : Fin k → Bool`. -/
private def wordWeight (ω : ℂ) {k : ℕ} (f : Fin k → Bool) : ℂ :=
  ∏ i : Fin k, if f i then ω ^ i.val else 1

/-- Expansion of $\prod_{m=k-1}^0 (A + \omega^m B)$ over Boolean words of length $k$. -/
private theorem matProdRight_add_smul (A B : Matrix (Fin 2) (Fin 2) ℂ) (ω : ℂ) (k : ℕ) :
    matProdRight (fun m ↦ A + ω ^ m • B) k =
      ∑ f : Fin k → Bool, wordWeight ω f • wordMat A B f := by
  induction k with
  | zero =>
    simp [matProdRight, wordMat, wordWeight]
  | succ k ih =>
    rw [matProdRight, ih, add_mul, Finset.mul_sum, Finset.mul_sum]
    let e : (Fin (k + 1) → Bool) ≃ (Fin k → Bool) × Bool :=
      { toFun := fun f ↦ (fun i ↦ f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, f ⟨k, Nat.lt_succ_self k⟩)
        invFun := fun p i ↦
          if h : i.val < k then p.1 ⟨i.val, h⟩ else p.2
        left_inv := fun f ↦ by
          funext i
          by_cases h : i.val < k
          · simp [h]
          · have hik : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp; have := i.isLt; omega)
            simp [hik]
        right_inv := fun p ↦ by
          ext i
          · simp [i.isLt]
          · simp }
    rw [Fintype.sum_equiv e _ (fun p ↦ wordWeight ω (e.symm p) • wordMat A B (e.symm p))
      (fun f ↦ by simp)]
    rw [Fintype.sum_prod_type_right, Fintype.sum_bool]
    conv_rhs => rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun g _ ↦ ?_
      have hlast : e.symm (g, false) ⟨k, Nat.lt_succ_self k⟩ = false := by simp [e]
      have hinit : (fun i : Fin k ↦ e.symm (g, false) ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = g := by
        funext i; simp [e, i.isLt]
      have hw : wordWeight ω (e.symm (g, false)) = wordWeight ω g := by
        unfold wordWeight
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        have hlast' : e.symm (g, false) (Fin.last k) = false := hlast
        rw [hlast']
        simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hi : e.symm (g, false) i.castSucc = g i := by simp [e, i.isLt]
        rw [hi]
      have hm : wordMat A B (e.symm (g, false)) = A * wordMat A B g := by
        simp [wordMat, hlast, hinit]
      rw [hw, hm, Matrix.mul_smul]
    · refine Finset.sum_congr rfl fun g _ ↦ ?_
      have hlast : e.symm (g, true) ⟨k, Nat.lt_succ_self k⟩ = true := by simp [e]
      have hinit : (fun i : Fin k ↦ e.symm (g, true) ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = g := by
        funext i; simp [e, i.isLt]
      have hw : wordWeight ω (e.symm (g, true)) = ω ^ k * wordWeight ω g := by
        unfold wordWeight
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        have hlast' : e.symm (g, true) (Fin.last k) = true := hlast
        rw [hlast']
        simp only [↓reduceIte]
        rw [mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hi : e.symm (g, true) i.castSucc = g i := by simp [e, i.isLt]
        rw [hi]
      have hm : wordMat A B (e.symm (g, true)) = B * wordMat A B g := by
        simp [wordMat, hlast, hinit]
      rw [hw, hm, smul_mul_assoc, Matrix.mul_smul, smul_smul]

/-- Cyclic shift on `Fin (k + 1)` moving index `i` to `(i + 1) % (k + 1)`. -/
private def finCycle (k : ℕ) : Fin (k + 1) ≃ Fin (k + 1) where
  toFun i := ⟨(i.val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
  invFun i := ⟨(i.val + k) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩
  left_inv i := by
    ext
    dsimp only
    rw [Nat.mod_add_mod, show i.val + 1 + k = i.val + (k + 1) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  right_inv i := by
    ext
    dsimp only
    rw [Nat.mod_add_mod, show i.val + k + 1 = i.val + (k + 1) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

/-- Expressing `wordMat` as a right-factor peel off index `0`. -/
private theorem wordMat_eq_tail_mul_head (A B : Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ)
    (f : Fin (k + 1) → Bool) :
    wordMat A B f =
      wordMat A B (fun i : Fin k ↦ f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) *
        (if f ⟨0, Nat.succ_pos k⟩ then B else A) := by
  induction k with
  | zero =>
    simp [wordMat]
  | succ k ih =>
    unfold wordMat
    have h1 := ih (fun i : Fin (k + 1) ↦ f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    rw [h1, Matrix.mul_assoc]

/-- Cyclic shift of a word preserves the trace of `wordMat`. -/
private theorem trace_wordMat_comp_finCycle (A B : Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ)
    (f : Fin (k + 1) → Bool) :
    (wordMat A B (f ∘ finCycle k)).trace = (wordMat A B f).trace := by
  have hlast : (f ∘ finCycle k) ⟨k, Nat.lt_succ_self k⟩ = f ⟨0, Nat.succ_pos k⟩ := by
    simp [finCycle]
  have hinit : (fun i : Fin k ↦ (f ∘ finCycle k) ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) =
      (fun i : Fin k ↦ f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := by
    funext i
    simp only [Function.comp_apply, finCycle, Equiv.coe_fn_mk]
    congr 1
    ext
    exact Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt)
  rw [wordMat, hlast, hinit, wordMat_eq_tail_mul_head, Matrix.trace_mul_comm]

/-- Weight scaling under cyclic shift when $\omega^{k+1} = 1$. -/
private theorem wordWeight_comp_finCycle {ω : ℂ} {k : ℕ} (hω : ω ^ (k + 1) = 1)
    (f : Fin (k + 1) → Bool) :
    ω ^ (Finset.univ.filter fun i : Fin (k + 1) ↦ f i = true).card *
        wordWeight ω (f ∘ finCycle k) = wordWeight ω f := by
  have hpow : ∀ i : Fin (k + 1), ω ^ (finCycle k i).val = ω * ω ^ i.val := by
    intro i
    by_cases h : i.val < k
    · have hval : (finCycle k i).val = i.val + 1 := Nat.mod_eq_of_lt (Nat.succ_lt_succ h)
      rw [hval, pow_succ']
    · have hi : i.val = k := by omega
      have hval : (finCycle k i).val = 0 := by simp [finCycle, hi]
      rw [hval, hi, pow_zero, ← pow_succ', hω]
  have hreindex : wordWeight ω f =
      ∏ i : Fin (k + 1), if (f ∘ finCycle k) i then ω ^ (finCycle k i).val else 1 := by
    unfold wordWeight
    exact (Fintype.prod_equiv (finCycle k) _ _ fun _ ↦ rfl).symm
  rw [hreindex]
  have hsplit : ∀ i : Fin (k + 1),
      (if (f ∘ finCycle k) i then ω ^ (finCycle k i).val else 1) =
        (if (f ∘ finCycle k) i then ω else 1) *
          (if (f ∘ finCycle k) i then ω ^ i.val else 1) := by
    intro i
    cases (f ∘ finCycle k) i
    · simp
    · simp [hpow i]
  simp_rw [hsplit, Finset.prod_mul_distrib]
  congr 1
  have hcard : (Finset.univ.filter fun i : Fin (k + 1) ↦ (f ∘ finCycle k) i = true).card =
      (Finset.univ.filter fun i : Fin (k + 1) ↦ f i = true).card := by
    refine Finset.card_bij (fun i _ ↦ finCycle k i) ?_ ?_ ?_
    · intro i hi
      simpa using hi
    · intro i₁ _ i₂ _ h
      exact (finCycle k).injective h
    · intro j hj
      refine ⟨(finCycle k).symm j, ?_, by simp⟩
      simpa using hj
  rw [← hcard, ← Finset.prod_filter, Finset.prod_const]

/-- Cyclotomic matrix trace identity: for any $L \ge 1$, $\omega = e^{2\pi i / L}$, and
$2 \times 2$ complex matrices $A, B$,
$\mathrm{tr}\big(\prod_{m=L-1}^0 (A + \omega^m B)\big) =
\mathrm{tr}(A^L) + (-1)^{L-1}\mathrm{tr}(B^L)$. -/
theorem trace_matProdRight_add_rootOfUnity (A B : Matrix (Fin 2) (Fin 2) ℂ) {L : ℕ} (hL : 0 < L) :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (L : ℂ))
    (matProdRight (fun m ↦ A + ω ^ m • B) L).trace =
      (A ^ L).trace + ((-1 : ℂ) ^ (L - 1)) * (B ^ L).trace := by
  intro ω
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  have hL_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hω_pow : ω ^ (k + 1) = 1 := by
    rw [← Complex.exp_nat_mul]
    have harg : ((k + 1 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / ((k + 1 : ℕ) : ℂ)) =
        2 * Real.pi * Complex.I := by
      field_simp [hL_ne]
    rw [harg, Complex.exp_two_pi_mul_I]
  rw [matProdRight_add_smul, Matrix.trace_sum]
  simp_rw [Matrix.trace_smul, smul_eq_mul]
  let wt : (Fin (k + 1) → Bool) → ℕ :=
    fun f ↦ (Finset.univ.filter fun i : Fin (k + 1) ↦ f i = true).card
  have hmaps : ∀ f ∈ (Finset.univ : Finset (Fin (k + 1) → Bool)),
      wt f ∈ Finset.range (k + 2) := by
    intro f _
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (by simp))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hmid : ∀ m ∈ Finset.range (k + 2), m ≠ 0 → m ≠ k + 1 →
      ∑ f ∈ Finset.univ.filter (fun f ↦ wt f = m),
        wordWeight ω f * (wordMat A B f).trace = 0 := by
    intro m hm hm0 hmtop
    have hm_lt : m < k + 1 := by
      have := Finset.mem_range.mp hm
      omega
    have hωm_ne : ω ^ m ≠ 1 := by
      rw [← Complex.exp_nat_mul]
      intro heq
      rw [Complex.exp_eq_one_iff] at heq
      obtain ⟨n, hn⟩ := heq
      have hre : (m : ℝ) / (k + 1 : ℝ) = (n : ℝ) := by
        have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        have hdiv : ((m : ℂ) / ((k + 1 : ℕ) : ℂ)) = (n : ℂ) := by
          have h1 : (m : ℂ) * (2 * ↑Real.pi * I / ↑(k + 1)) =
              ((m : ℂ) / ↑(k + 1)) * (2 * ↑Real.pi * I) := by ring
          rw [h1] at hn
          have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
            mul_ne_zero (mul_ne_zero two_ne_zero hpi) hI
          exact mul_right_cancel₀ h2piI hn
        exact Complex.ofReal_injective (by simpa using hdiv)
      have hpos : (0 : ℝ) < (m : ℝ) / (k + 1 : ℝ) := by positivity
      have hlt1 : (m : ℝ) / (k + 1 : ℝ) < 1 := by
        rw [div_lt_one (by positivity)]
        exact_mod_cast hm_lt
      have hn0 : (0 : ℝ) < (n : ℝ) := hre ▸ hpos
      have hn1 : (n : ℝ) < 1 := hre ▸ hlt1
      have hni0 : (0 : ℤ) < n := by exact_mod_cast hn0
      have hni1 : n < 1 := by exact_mod_cast hn1
      omega
    set S := ∑ f ∈ Finset.univ.filter (fun f ↦ wt f = m),
        wordWeight ω f * (wordMat A B f).trace
    have hS : S = ω ^ m * S := by
      have hbij : S = ∑ f ∈ Finset.univ.filter (fun f ↦ wt f = m),
          wordWeight ω (f ∘ finCycle k) * (wordMat A B (f ∘ finCycle k)).trace := by
        refine (Finset.sum_bij (fun f _ ↦ f ∘ finCycle k) ?_ ?_ ?_ ?_).symm
        · intro f hf
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
          rw [← hf]
          refine Finset.card_bij (fun i _ ↦ finCycle k i) (fun i hi ↦ by simpa using hi)
            (fun i₁ _ i₂ _ h ↦ (finCycle k).injective h)
            (fun j hj ↦ ⟨(finCycle k).symm j, by simpa using hj, by simp⟩)
        · intro f₁ _ f₂ _ h
          funext i
          have := congrFun h ((finCycle k).symm i)
          simpa using this
        · intro g hg
          refine ⟨g ∘ (finCycle k).symm, ?_, by funext i; simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
          rw [← hg]
          refine Finset.card_bij (fun i _ ↦ (finCycle k).symm i) (fun i hi ↦ by simpa using hi)
            (fun i₁ _ i₂ _ h ↦ (finCycle k).symm.injective h)
            (fun j hj ↦ ⟨finCycle k j, by simpa using hj, by simp⟩)
        · intro _ _
          rfl
      calc
        S = ∑ f ∈ Finset.univ.filter (fun f ↦ wt f = m),
              (ω ^ m * wordWeight ω (f ∘ finCycle k)) *
                (wordMat A B (f ∘ finCycle k)).trace := by
          refine Finset.sum_congr rfl fun f hf ↦ ?_
          have hwt : wt f = m := (Finset.mem_filter.mp hf).2
          rw [← hwt, wordWeight_comp_finCycle hω_pow, trace_wordMat_comp_finCycle]
        _ = ω ^ m * ∑ f ∈ Finset.univ.filter (fun f ↦ wt f = m),
              wordWeight ω (f ∘ finCycle k) * (wordMat A B (f ∘ finCycle k)).trace := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ω ^ m * S := by rw [← hbij]
    have hmul0 : (1 - ω ^ m) * S = 0 := by
      linear_combination hS
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hωm_ne.symm)
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have hmid_sum : ∑ i ∈ Finset.range k,
      ∑ f ∈ Finset.univ.filter (fun f ↦ wt f = i + 1),
        wordWeight ω f * (wordMat A B f).trace = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_lt : i < k := Finset.mem_range.mp hi
    exact hmid (i + 1) (Finset.mem_range.mpr (by omega)) (by omega) (by omega)
  rw [hmid_sum, zero_add]
  congr 1
  · have hfilt0 : Finset.univ.filter (fun f : Fin (k + 1) → Bool ↦ wt f = 0) =
        {fun _ ↦ false} := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, wt,
        Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      constructor
      · intro h
        funext i
        cases hfi : f i
        · rfl
        · exact absurd hfi (h (x := i) trivial)
      · rintro rfl i _
        simp
    rw [hfilt0, Finset.sum_singleton]
    have hw0 : wordWeight ω (fun _ : Fin (k + 1) ↦ false) = 1 := by
      simp [wordWeight]
    have hm0 : ∀ n : ℕ, wordMat A B (fun _ : Fin n ↦ false) = A ^ n := by
      intro n
      induction n with
      | zero => simp [wordMat]
      | succ n ihn => simp [wordMat, ihn, pow_succ']
    rw [hw0, one_mul, hm0]
  · have hfilt1 : Finset.univ.filter (fun f : Fin (k + 1) → Bool ↦ wt f = k + 1) =
        {fun _ ↦ true} := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, wt]
      constructor
      · intro h
        have hall : Finset.univ.filter (fun i : Fin (k + 1) ↦ f i = true) = Finset.univ := by
          refine Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) ?_
          simp [h]
        funext i
        have hi : i ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ f i = true) := by
          rw [hall]; exact Finset.mem_univ i
        exact (Finset.mem_filter.mp hi).2
      · rintro rfl
        simp
    rw [hfilt1, Finset.sum_singleton]
    have hm1 : ∀ n : ℕ, wordMat A B (fun _ : Fin n ↦ true) = B ^ n := by
      intro n
      induction n with
      | zero => simp [wordMat]
      | succ n ihn => simp [wordMat, ihn, pow_succ']
    have hw1 : wordWeight ω (fun _ : Fin (k + 1) ↦ true) = (-1 : ℂ) ^ k := by
      simp only [wordWeight, ↓reduceIte, Finset.prod_pow_eq_pow_sum]
      have hsum : ∑ i : Fin (k + 1), i.val = (k + 1) * k / 2 := by
        rw [Fin.sum_univ_eq_sum_range (fun j ↦ j) (k + 1), Finset.sum_range_id]
        simp [mul_comm]
      rw [hsum, ← Complex.exp_nat_mul]
      have hdvd : 2 ∣ (k + 1) * k := by
        rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · exact ⟨(r + r + 1) * r, by ring⟩
        · exact ⟨(r + 1) * (2 * r + 1), by ring⟩
      have harg : (((k + 1) * k / 2 : ℕ) : ℂ) *
          (2 * Real.pi * Complex.I / ((k + 1 : ℕ) : ℂ)) = (k : ℂ) * (Real.pi * Complex.I) := by
        have hcast : (2 : ℂ) * (((k + 1) * k / 2 : ℕ) : ℂ) = ((k + 1 : ℕ) : ℂ) * (k : ℂ) := by
          exact_mod_cast Nat.mul_div_cancel' hdvd
        field_simp [hL_ne]
        rw [mul_comm, hcast]
      rw [harg, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    rw [hw1, hm1]
    simp

/-- 2×2 Cayley–Hamilton identity: $K^2 = \mathrm{tr}(K) K - \det(K) I$. -/
private theorem mat2_sq_eq_trace_sub_det (K : Matrix (Fin 2) (Fin 2) ℂ) :
    K ^ 2 = K.trace • K - K.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two] <;> ring

/-- Chebyshev trace formula for $2 \times 2$ unimodular matrices: if $\det K = 1$ and
$\mathrm{tr}(K) = 2x$, then $\mathrm{tr}(K^n) = 2 T_n(x)$ for all $n \in \mathbb{N}$. -/
theorem trace_pow_eq_two_mul_chebyshevT (K : Matrix (Fin 2) (Fin 2) ℂ) (x : ℂ)
    (hdet : K.det = 1) (htr : K.trace = 2 * x) (n : ℕ) :
    (K ^ n).trace = 2 * (Chebyshev.T ℂ n).eval x := by
  have hstep : ∀ m : ℕ, (K ^ (m + 2)).trace = 2 * x * (K ^ (m + 1)).trace - (K ^ m).trace := by
    intro m
    have hpow : K ^ (m + 2) = (2 * x) • K ^ (m + 1) - K ^ m := by
      calc
        K ^ (m + 2) = K ^ 2 * K ^ m := by rw [← pow_add, add_comm]
        _ = (K.trace • K - K.det • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * K ^ m := by
          rw [mat2_sq_eq_trace_sub_det]
        _ = (2 * x) • (K * K ^ m) - K ^ m := by
          rw [htr, hdet, one_smul, sub_mul, smul_mul_assoc, one_mul]
        _ = (2 * x) • K ^ (m + 1) - K ^ m := by rw [pow_succ']
    rw [hpow, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      simp [Matrix.trace]
    | 1 =>
      simp [htr]
    | m + 2 =>
      rw [hstep m, ih (m + 1) (by omega), ih m (by omega)]
      have hT : Chebyshev.T ℂ ((m + 2 : ℕ) : ℤ) =
          2 * Polynomial.X * Chebyshev.T ℂ ((m + 1 : ℕ) : ℤ) - Chebyshev.T ℂ (m : ℤ) := by
        simp [Nat.cast_add]
      rw [hT]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      ring

end CyclotomicMatrixTrace

section UnnormChebyshevProduct

/-- Symmetric $2 \times 2$ reflection matrix
$U_0(b, a) = \begin{pmatrix} b & a \\ a & -b \end{pmatrix}$. -/
def reflU0 (b a : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => b
    | 0, 1 => a
    | 1, 0 => a
    | 1, 1 => -b

/-- Entry formulas for `reflU0`. -/
theorem reflU0_entries (b a : ℂ) :
    reflU0 b a 0 0 = b ∧ reflU0 b a 0 1 = a ∧ reflU0 b a 1 0 = a ∧ reflU0 b a 1 1 = -b := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Diagonal $SU(2)$ phase matrix $S(\theta) = \mathrm{diag}(e^{i\theta}, e^{-i\theta})$. -/
noncomputable def diagS (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Complex.exp (Complex.I * (θ : ℂ))
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => Complex.exp (-(Complex.I * (θ : ℂ)))

/-- Entry formulas for `diagS`. -/
theorem diagS_entries (θ : ℝ) :
    diagS θ 0 0 = Complex.exp (Complex.I * (θ : ℂ)) ∧ diagS θ 0 1 = 0 ∧
    diagS θ 1 0 = 0 ∧ diagS θ 1 1 = Complex.exp (-(Complex.I * (θ : ℂ))) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Unnormalized diagonal matrix
$\tilde S_m = \mathrm{diag}(\cos(\frac{m\pi}{L} - iu), -\cos(\frac{m\pi}{L} + iu))$. -/
noncomputable def unnormS (L : ℕ) (u : ℝ) (m : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Complex.cos (((m : ℝ) * Real.pi / (L : ℝ) : ℂ) - Complex.I * (u : ℂ))
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => -Complex.cos (((m : ℝ) * Real.pi / (L : ℝ) : ℂ) + Complex.I * (u : ℂ))

/-- Entry formulas for `unnormS`. -/
theorem unnormS_entries (L : ℕ) (u : ℝ) (m : ℕ) :
    unnormS L u m 0 0 =
      Complex.cos (((m : ℝ) * Real.pi / (L : ℝ) : ℂ) - Complex.I * (u : ℂ)) ∧
    unnormS L u m 0 1 = 0 ∧
    unnormS L u m 1 0 = 0 ∧
    unnormS L u m 1 1 =
      -Complex.cos (((m : ℝ) * Real.pi / (L : ℝ) : ℂ) + Complex.I * (u : ℂ)) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Pauli $Z = \mathrm{diag}(1, -1)$. -/
private def matZ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => -1

/-- Unnormalized alternating product $W_k = U_0 \tilde S_k U_0 \cdots U_0 \tilde S_1 U_0$. -/
noncomputable def unnormProd (b a : ℂ) (L : ℕ) (u : ℝ) : ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => reflU0 b a
  | k + 1 => reflU0 b a * unnormS L u (k + 1) * unnormProd b a L u k

/-- Base step of `unnormProd`. -/
@[simp]
theorem unnormProd_zero (b a : ℂ) (L : ℕ) (u : ℝ) :
    unnormProd b a L u 0 = reflU0 b a := by
  rfl

/-- Inductive step of `unnormProd`. -/
theorem unnormProd_succ (b a : ℂ) (L : ℕ) (u : ℝ) (k : ℕ) :
    unnormProd b a L u (k + 1) = reflU0 b a * unnormS L u (k + 1) * unnormProd b a L u k := by
  rfl

/-- Trace identity linking `unnormProd` to the cyclotomic product `matProdRight`:
for $L = 2q + 1$, $a^2 + b^2 = 1$,
$\cosh u \cdot \mathrm{tr}(W_{2q} Z) = \frac{(-1)^q}{2^{2q - 1}} T_{2q + 1}(b \cosh u)$. -/
private theorem trace_unnormProd_mul_Z (b a : ℂ) (hab : b ^ 2 + a ^ 2 = 1) (q : ℕ) (u : ℝ) :
    (Complex.cosh (u : ℂ)) * (unnormProd b a (2 * q + 1) u (2 * q) * matZ).trace =
      ((-1 : ℂ) ^ q / ((2 : ℂ) ^ (2 * (q : ℤ) - 1))) *
        (Chebyshev.T ℂ (2 * q + 1 : ℕ)).eval (b * Complex.cosh (u : ℂ)) := by
  set L : ℕ := 2 * q + 1
  let Bmat : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => b
    | 0, 1 => -Complex.I * a
    | 1, 0 => -Complex.I * a
    | 1, 1 => b
  let Dmat : ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun m ↦ Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Complex.cos (((m : ℝ) * Real.pi / (L : ℝ) : ℂ) - Complex.I * (u : ℂ))
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => Complex.cos (((m : ℝ) * Real.pi / (L : ℝ) : ℂ) + Complex.I * (u : ℂ))
  let R : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => -Complex.I
  let Rinv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => Complex.I
  have hRinvR : Rinv * R = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [R, Rinv, Matrix.mul_apply, Fin.sum_univ_two]
  have hstep_conj : ∀ m : ℕ, R * (reflU0 b a * unnormS L u m) * Rinv = Bmat * Dmat m := by
    intro m
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [R, Rinv, reflU0, unnormS, Bmat, Dmat, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf
    simp [Complex.I_sq]
  have hcosIu : Complex.cos (Complex.I * (u : ℂ)) = Complex.cosh (u : ℂ) := by
    rw [mul_comm, Complex.cos_mul_I]
  have hbase_conj : R * (Complex.cosh (u : ℂ) • (reflU0 b a * matZ)) * Rinv = Bmat * Dmat 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [R, Rinv, reflU0, matZ, Bmat, Dmat, Matrix.mul_apply, Fin.sum_univ_two,
        Complex.cos_neg, hcosIu] <;>
      ring_nf
    simp [Complex.I_sq]
  have hprod_conj : ∀ k : ℕ,
      R * (Complex.cosh (u : ℂ) • (unnormProd b a L u k * matZ)) * Rinv =
        matProdRight (fun m ↦ Bmat * Dmat m) (k + 1) := by
    intro k
    induction k with
    | zero =>
      simp only [unnormProd, matProdRight, Matrix.mul_one]
      exact hbase_conj
    | succ k ih =>
      rw [unnormProd, matProdRight, ← ih]
      calc
        R * (Complex.cosh (u : ℂ) •
              (reflU0 b a * unnormS L u (k + 1) * unnormProd b a L u k * matZ)) * Rinv
            = (R * (reflU0 b a * unnormS L u (k + 1)) * Rinv) *
                (R * (Complex.cosh (u : ℂ) • (unnormProd b a L u k * matZ)) * Rinv) := by
          simp only [Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul]
          rw [← Matrix.mul_assoc Rinv R, hRinvR, Matrix.one_mul]
        _ = (Bmat * Dmat (k + 1)) *
              (R * (Complex.cosh (u : ℂ) • (unnormProd b a L u k * matZ)) * Rinv) := by
          rw [hstep_conj (k + 1)]
  have htr_eq : Complex.cosh (u : ℂ) * (unnormProd b a L u (2 * q) * matZ).trace =
      (matProdRight (fun m ↦ Bmat * Dmat m) L).trace := by
    have h := congrArg Matrix.trace (hprod_conj (2 * q))
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hRinvR, Matrix.one_mul, Matrix.trace_smul,
      smul_eq_mul] at h
    exact h
  rw [htr_eq]
  let ζ : ℂ := Complex.exp (Complex.I * Real.pi / (L : ℂ))
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (L : ℂ))
  have hζ_sq : ζ ^ 2 = ω := by
    rw [sq, ← Complex.exp_add]
    congr 1
    ring
  let E₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Complex.exp (-(u : ℂ))
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => Complex.exp (u : ℂ)
  let E₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Complex.exp (u : ℂ)
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => Complex.exp (-(u : ℂ))
  have hBD : ∀ m : ℕ, Bmat * Dmat m =
      ((1 / 2 : ℂ) * ζ⁻¹ ^ m) • (Bmat * E₁ + ω ^ m • (Bmat * E₀)) := by
    intro m
    have hcos_sub : Complex.cos (((m : ℝ) * Real.pi / (L : ℝ) : ℂ) - Complex.I * (u : ℂ)) =
        (1 / 2 : ℂ) * ζ⁻¹ ^ m * (Complex.exp (-(u : ℂ)) + ω ^ m * Complex.exp (u : ℂ)) := by
      rw [Complex.cos]
      have hz1 : Complex.exp
            ((((m : ℝ) * Real.pi / (L : ℝ) : ℂ) - Complex.I * (u : ℂ)) * Complex.I) =
          ζ ^ m * Complex.exp (u : ℂ) := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1
        push_cast
        ring_nf
        rw [Complex.I_sq]
        ring
      have hz2 : Complex.exp
            (-(((m : ℝ) * Real.pi / (L : ℝ) : ℂ) - Complex.I * (u : ℂ)) * Complex.I) =
          ζ⁻¹ ^ m * Complex.exp (-(u : ℂ)) := by
        rw [← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1
        push_cast
        ring_nf
        rw [Complex.I_sq]
        ring
      have hζω : ζ⁻¹ ^ m * ω ^ m = ζ ^ m := by
        rw [← mul_pow, ← hζ_sq, sq, ← mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero _), one_mul]
      rw [hz1, hz2]
      linear_combination (1 / 2 : ℂ) * Complex.exp (u : ℂ) * hζω.symm
    have hcos_add : Complex.cos (((m : ℝ) * Real.pi / (L : ℝ) : ℂ) + Complex.I * (u : ℂ)) =
        (1 / 2 : ℂ) * ζ⁻¹ ^ m * (Complex.exp (u : ℂ) + ω ^ m * Complex.exp (-(u : ℂ))) := by
      rw [Complex.cos]
      have hz1 : Complex.exp
            ((((m : ℝ) * Real.pi / (L : ℝ) : ℂ) + Complex.I * (u : ℂ)) * Complex.I) =
          ζ ^ m * Complex.exp (-(u : ℂ)) := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1
        push_cast
        ring_nf
        rw [Complex.I_sq]
        ring
      have hz2 : Complex.exp
            (-(((m : ℝ) * Real.pi / (L : ℝ) : ℂ) + Complex.I * (u : ℂ)) * Complex.I) =
          ζ⁻¹ ^ m * Complex.exp (u : ℂ) := by
        rw [← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1
        push_cast
        ring_nf
        rw [Complex.I_sq]
        ring
      have hζω : ζ⁻¹ ^ m * ω ^ m = ζ ^ m := by
        rw [← mul_pow, ← hζ_sq, sq, ← mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero _), one_mul]
      rw [hz1, hz2]
      linear_combination (1 / 2 : ℂ) * Complex.exp (-(u : ℂ)) * hζω.symm
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Bmat, Dmat, E₁, E₀, Matrix.mul_apply, Matrix.smul_apply, Matrix.add_apply,
        Matrix.of_apply, Fin.sum_univ_two, smul_eq_mul, mul_zero, add_zero, zero_add,
        hcos_sub, hcos_add] <;> ring
  have hprod_smul : ∀ (s : ℕ → ℂ) (F : ℕ → Matrix (Fin 2) (Fin 2) ℂ) (k : ℕ),
      matProdRight (fun m ↦ s m • F m) k = (∏ m ∈ Finset.range k, s m) • matProdRight F k := by
    intro s F k
    induction k with
    | zero => simp [matProdRight]
    | succ k ih =>
      rw [matProdRight, ih, matProdRight, Finset.prod_range_succ, smul_mul_assoc,
        Matrix.mul_smul, smul_smul, mul_comm (s k)]
  have hfactor : matProdRight (fun m ↦ Bmat * Dmat m) L =
      (∏ m ∈ Finset.range L, ((1 / 2 : ℂ) * ζ⁻¹ ^ m)) •
        matProdRight (fun m ↦ Bmat * E₁ + ω ^ m • (Bmat * E₀)) L := by
    have hfun : (fun m ↦ Bmat * Dmat m) =
        fun m ↦ ((1 / 2 : ℂ) * ζ⁻¹ ^ m) • (Bmat * E₁ + ω ^ m • (Bmat * E₀)) := funext hBD
    rw [hfun, hprod_smul]
  rw [hfactor, Matrix.trace_smul, smul_eq_mul]
  have hcyc := trace_matProdRight_add_rootOfUnity (Bmat * E₁) (Bmat * E₀) (L := L) (by positivity)
  rw [hcyc]
  have hL_sub : L - 1 = 2 * q := by simp [L]
  have hneg1 : (-1 : ℂ) ^ (L - 1) = 1 := by
    rw [hL_sub, pow_mul]
    norm_num
  rw [hneg1, one_mul]
  have hdet1 : (Bmat * E₁).det = 1 := by
    simp only [Matrix.det_mul, Bmat, E₁, Matrix.det_fin_two, Matrix.of_apply]
    have hexp : Complex.exp (-(u : ℂ)) * Complex.exp (u : ℂ) = 1 := by
      rw [← Complex.exp_add]; simp
    have hB : b * b - (-Complex.I * a) * (-Complex.I * a) = 1 := by
      have : (-Complex.I * a) * (-Complex.I * a) = -(a ^ 2) := by
        ring_nf; rw [Complex.I_sq]; ring
      rw [this, sub_neg_eq_add, ← sq, hab]
    rw [hB, hexp]; ring
  have hdet0 : (Bmat * E₀).det = 1 := by
    simp only [Matrix.det_mul, Bmat, E₀, Matrix.det_fin_two, Matrix.of_apply]
    have hexp : Complex.exp (u : ℂ) * Complex.exp (-(u : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    have hB : b * b - (-Complex.I * a) * (-Complex.I * a) = 1 := by
      have : (-Complex.I * a) * (-Complex.I * a) = -(a ^ 2) := by
        ring_nf; rw [Complex.I_sq]; ring
      rw [this, sub_neg_eq_add, ← sq, hab]
    rw [hB, hexp]; ring
  have htr1 : (Bmat * E₁).trace = 2 * (b * Complex.cosh (u : ℂ)) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Bmat, E₁, Matrix.of_apply,
      Fin.sum_univ_two, mul_zero, add_zero, zero_add, Complex.cosh]
    ring
  have htr0 : (Bmat * E₀).trace = 2 * (b * Complex.cosh (u : ℂ)) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Bmat, E₀, Matrix.of_apply,
      Fin.sum_univ_two, mul_zero, add_zero, zero_add, Complex.cosh]
    ring
  rw [trace_pow_eq_two_mul_chebyshevT (Bmat * E₁) (b * Complex.cosh (u : ℂ)) hdet1 htr1 L,
    trace_pow_eq_two_mul_chebyshevT (Bmat * E₀) (b * Complex.cosh (u : ℂ)) hdet0 htr0 L]
  have hpref : ∏ m ∈ Finset.range L, ((1 / 2 : ℂ) * ζ⁻¹ ^ m) =
      (-1 : ℂ) ^ q / (2 : ℂ) ^ L := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      Finset.prod_pow_eq_pow_sum, Finset.sum_range_id]
    have hsum : L * (L - 1) / 2 = L * q := by
      rw [hL_sub]
      have : L * (2 * q) = 2 * (L * q) := by ring
      rw [this, Nat.mul_div_right _ (by norm_num)]
    rw [hsum, ← Complex.exp_neg, ← Complex.exp_nat_mul]
    have hLne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    have harg : ((L * q : ℕ) : ℂ) * -(Complex.I * Real.pi / (L : ℂ)) =
        (q : ℂ) * (-(Real.pi * Complex.I)) := by
      push_cast
      field_simp [hLne]
    rw [harg, Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    simp only [inv_neg, inv_one, div_eq_mul_inv, one_mul, inv_pow]
    ring
  rw [hpref]
  have hpow2 : (2 : ℂ) ^ L = 4 * (2 : ℂ) ^ (2 * (q : ℤ) - 1) := by
    have h2ne : (2 : ℂ) ≠ 0 := by norm_num
    have hLval : (L : ℤ) = (2 * (q : ℤ) - 1) + 2 := by simp [L]; ring
    rw [← zpow_natCast, hLval, zpow_add₀ h2ne]
    norm_num
    ring
  have h2ne : (2 : ℂ) ≠ 0 := by norm_num
  have hz_ne : (2 : ℂ) ^ (2 * (q : ℤ) - 1) ≠ 0 := zpow_ne_zero _ h2ne
  rw [hpow2]
  field_simp [hz_ne]
  ring

/-- Symmetry of `unnormProd`: $(W_{2q})_{1,1} = -(W_{2q})_{0,0}$, so
$\mathrm{tr}(W_{2q} Z) = 2 (W_{2q})_{0,0}$. -/
private theorem unnormProd_one_one_eq_neg_zero_zero (b a : ℂ) (q : ℕ) (u : ℝ) :
    unnormProd b a (2 * q + 1) u (2 * q) 1 1 = -unnormProd b a (2 * q + 1) u (2 * q) 0 0 := by
  set L : ℕ := 2 * q + 1
  let Y : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => -1
    | 1, 0 => 1
    | 1, 1 => 0
  have hYnegY : (-Y) * Y = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Y, Matrix.mul_apply, Fin.sum_univ_two]
  have hU0_conj : Y * (reflU0 b a)ᵀ * (-Y) = -reflU0 b a := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Y, reflU0, Matrix.mul_apply, Fin.sum_univ_two]
  have hS_conj : ∀ m : ℕ, m ≤ 2 * q →
      Y * (unnormS L u m)ᵀ * (-Y) = unnormS L u (L - m) := by
    intro m hm
    have hLsub : ((L - m : ℕ) : ℝ) * Real.pi / (L : ℝ) =
        Real.pi - (m : ℝ) * Real.pi / (L : ℝ) := by
      have hmL : m ≤ L := by omega
      rw [Nat.cast_sub hmL]
      have hLne : (L : ℝ) ≠ 0 := by positivity
      field_simp [hLne]
    have hcos1 : Complex.cos (((L - m : ℕ) : ℝ) * Real.pi / (L : ℝ) - Complex.I * (u : ℂ)) =
        -Complex.cos (((m : ℝ) * Real.pi / (L : ℝ) : ℂ) + Complex.I * (u : ℂ)) := by
      have hc : (((L - m : ℕ) : ℝ) * Real.pi / (L : ℝ) : ℂ) - Complex.I * (u : ℂ) =
          (Real.pi : ℂ) - (((m : ℝ) * Real.pi / (L : ℝ) : ℂ) + Complex.I * (u : ℂ)) := by
        have := congrArg Complex.ofReal hLsub
        push_cast at this ⊢
        linear_combination this
      rw [hc, Complex.cos_pi_sub]
    have hcos2 : -Complex.cos (((L - m : ℕ) : ℝ) * Real.pi / (L : ℝ) + Complex.I * (u : ℂ)) =
        Complex.cos (((m : ℝ) * Real.pi / (L : ℝ) : ℂ) - Complex.I * (u : ℂ)) := by
      have hc : (((L - m : ℕ) : ℝ) * Real.pi / (L : ℝ) : ℂ) + Complex.I * (u : ℂ) =
          (Real.pi : ℂ) - (((m : ℝ) * Real.pi / (L : ℝ) : ℂ) - Complex.I * (u : ℂ)) := by
        have := congrArg Complex.ofReal hLsub
        push_cast at this ⊢
        linear_combination this
      rw [hc, Complex.cos_pi_sub, neg_neg]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Y, unnormS, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.neg_apply, Matrix.of_apply, Fin.sum_univ_two, zero_mul, one_mul, mul_zero, mul_one,
        zero_add, add_zero, neg_mul, mul_neg, neg_neg, neg_zero]
    · exact hcos1.symm
    · exact hcos2.symm
  let Wshift : ℕ → ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun s ↦
    Nat.rec (reflU0 b a) (fun k prev ↦ reflU0 b a * unnormS L u (s + k + 1) * prev)
  have hWshift_zero : ∀ k, Wshift 0 k = unnormProd b a L u k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      change reflU0 b a * unnormS L u (0 + k + 1) * Wshift 0 k = _
      rw [zero_add, ih]
      rfl
  have hrev : ∀ k s, s + k ≤ 2 * q →
      Y * (Wshift s k)ᵀ * (-Y) = (-1 : ℂ) ^ (k + 1) • Wshift (2 * q - (s + k)) k := by
    intro k
    induction k with
    | zero =>
      intro s _
      change Y * (reflU0 b a)ᵀ * (-Y) = (-1 : ℂ) ^ 1 • reflU0 b a
      rw [hU0_conj]
      simp
    | succ k ih =>
      intro s hsk
      have hsplit : Wshift s (k + 1) =
          reflU0 b a * unnormS L u (s + k + 1) * Wshift s k := rfl
      have hright : ∀ (r t : ℕ),
          Wshift r (t + 1) = Wshift (r + 1) t * unnormS L u (r + 1) * reflU0 b a := by
        intro r t
        induction t with
        | zero =>
          change reflU0 b a * unnormS L u (r + 0 + 1) * reflU0 b a =
            reflU0 b a * unnormS L u (r + 1) * reflU0 b a
          simp
        | succ t iht =>
          change reflU0 b a * unnormS L u (r + (t + 1) + 1) * Wshift r (t + 1) =
            (reflU0 b a * unnormS L u (r + 1 + t + 1) * Wshift (r + 1) t) *
              unnormS L u (r + 1) * reflU0 b a
          rw [iht, show r + (t + 1) + 1 = r + 1 + t + 1 by omega]
          simp [Matrix.mul_assoc]
      rw [hsplit, Matrix.transpose_mul, Matrix.transpose_mul, hright]
      have h1 : Y * ((Wshift s k)ᵀ * ((unnormS L u (s + k + 1))ᵀ * (reflU0 b a)ᵀ)) * (-Y) =
          (Y * (Wshift s k)ᵀ * (-Y)) * (Y * (unnormS L u (s + k + 1))ᵀ * (-Y)) *
            (Y * (reflU0 b a)ᵀ * (-Y)) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (-Y) Y, hYnegY, Matrix.one_mul]
        rw [← Matrix.mul_assoc (-Y) Y, hYnegY, Matrix.one_mul]
      rw [h1, ih s (by omega), hS_conj (s + k + 1) (by omega), hU0_conj]
      have hid1 : 2 * q - (s + (k + 1)) + 1 = 2 * q - (s + k) := by omega
      have hid2 : L - (s + k + 1) = 2 * q - (s + (k + 1)) + 1 := by simp [L]; omega
      rw [hid2, hid1]
      simp only [Matrix.smul_mul, Matrix.mul_neg, ← neg_smul, pow_succ]
      congr 1
      ring
  have hmain := hrev (2 * q) 0 (by omega)
  simp only [zero_add, Nat.sub_self, hWshift_zero] at hmain
  have hneg1 : (-1 : ℂ) ^ (2 * q + 1) = -1 := by
    rw [pow_succ, pow_mul]
    norm_num
  rw [hneg1, neg_one_smul] at hmain
  have hentry := congrFun (congrFun hmain 0) 0
  simp only [Y, Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply,
    Fin.sum_univ_two, zero_mul, one_mul, mul_zero, mul_one, zero_add, neg_neg,
    neg_mul, mul_neg] at hentry
  exact hentry

/-- Exact closed form for the $(0, 0)$ entry of `unnormProd`:
$\cosh u \cdot (W_{2q}(b, a))_{0, 0} = \frac{(-1)^q}{2^{2q}} T_{2q+1}(b \cosh u)$. -/
theorem unnormProd_zero_zero (b a : ℂ) (hab : b ^ 2 + a ^ 2 = 1) (q : ℕ) (u : ℝ) :
    Complex.cosh (u : ℂ) * unnormProd b a (2 * q + 1) u (2 * q) 0 0 =
      ((-1 : ℂ) ^ q / (2 : ℂ) ^ (2 * q)) *
        (Chebyshev.T ℂ (2 * q + 1 : ℕ)).eval (b * Complex.cosh (u : ℂ)) := by
  have hsym := unnormProd_one_one_eq_neg_zero_zero b a q u
  have htr : (unnormProd b a (2 * q + 1) u (2 * q) * matZ).trace =
      2 * unnormProd b a (2 * q + 1) u (2 * q) 0 0 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, matZ, Matrix.of_apply, Fin.sum_univ_two,
      mul_zero, add_zero, zero_add, mul_one, mul_neg, hsym, neg_neg]
    ring
  have hmain := trace_unnormProd_mul_Z b a hab q u
  rw [htr] at hmain
  have hpow2 : (2 : ℂ) ^ (2 * (q : ℤ) - 1) * 2 = (2 : ℂ) ^ (2 * q) := by
    have h2ne : (2 : ℂ) ≠ 0 := by norm_num
    rw [← zpow_natCast, ← zpow_add_one₀ h2ne]
    congr 1
    omega
  have hdiv : ((-1 : ℂ) ^ q / (2 : ℂ) ^ (2 * (q : ℤ) - 1)) / 2 =
      (-1 : ℂ) ^ q / (2 : ℂ) ^ (2 * q) := by
    rw [div_div, hpow2]
  linear_combination hmain / 2 +
    (Chebyshev.T ℂ (2 * q + 1 : ℕ)).eval (b * Complex.cosh (u : ℂ)) * hdiv

/-- Exact product of denominators obtained as the $b = 1, a = 0$ specialization of
`unnormProd_zero_zero`:
$\prod_{m=1}^{2q} \|\cos(\frac{m\pi}{L} - iu)\| = \frac{\cosh(Lu)}{2^{2q}\cosh u}$. -/
theorem prod_norm_cos_eq (q : ℕ) (u : ℝ) :
    ∏ m ∈ Finset.Icc 1 (2 * q),
        ‖Complex.cos (((m : ℝ) * Real.pi / ((2 * q + 1 : ℕ) : ℝ) : ℂ) - Complex.I * (u : ℂ))‖ =
      Real.cosh (((2 * q + 1 : ℕ) : ℝ) * u) / ((2 : ℝ) ^ (2 * q) * Real.cosh u) := by
  set L : ℕ := 2 * q + 1
  have hdiag : ∀ k : ℕ, unnormProd 1 0 L u k 0 0 =
      ∏ m ∈ Finset.Icc 1 k,
        Complex.cos (((m : ℝ) * Real.pi / (L : ℝ) : ℂ) - Complex.I * (u : ℂ)) := by
    intro k
    induction k with
    | zero =>
      simp [unnormProd, reflU0]
    | succ k ih =>
      have h10 : ∀ m : ℕ, unnormProd 1 0 L u m 1 0 = 0 := by
        intro m
        induction m with
        | zero => simp [unnormProd, reflU0]
        | succ m ihm =>
          simp [unnormProd, reflU0, unnormS, Matrix.mul_apply, Fin.sum_univ_two, ihm]
      have hstep : unnormProd 1 0 L u (k + 1) 0 0 =
          Complex.cos ((((k + 1 : ℕ) : ℝ) * Real.pi / (L : ℝ) : ℂ) - Complex.I * (u : ℂ)) *
            unnormProd 1 0 L u k 0 0 := by
        simp [unnormProd, reflU0, unnormS, Matrix.mul_apply, Fin.sum_univ_two, h10 k]
      rw [hstep, ih]
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp)]
  have hval := unnormProd_zero_zero 1 0 (by norm_num) q u
  rw [hdiag (2 * q), one_mul, Chebyshev.T_complex_cosh] at hval
  have hnorm := congrArg norm hval
  simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_ofNat,
    one_div] at hnorm
  have hch_pos : 0 < Real.cosh u := Real.cosh_pos u
  have hchL_pos : 0 < Real.cosh ((L : ℝ) * u) := Real.cosh_pos _
  have hnorm_chu : ‖Complex.cosh (u : ℂ)‖ = Real.cosh u := by
    rw [← Complex.ofReal_cosh, Complex.norm_real, Real.norm_of_nonneg hch_pos.le]
  have hnorm_chLu : ‖Complex.cosh ((((2 * q + 1 : ℕ) : ℤ) : ℂ) * (u : ℂ))‖ =
      Real.cosh ((L : ℝ) * u) := by
    have harg : ((((2 * q + 1 : ℕ) : ℤ) : ℂ) * (u : ℂ)) = (((L : ℝ) * u : ℝ) : ℂ) := by
      simp [L]
    rw [harg, ← Complex.ofReal_cosh, Complex.norm_real, Real.norm_of_nonneg hchL_pos.le]
  rw [hnorm_chu, hnorm_chLu, norm_prod] at hnorm
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * q) := by positivity
  rw [eq_div_iff (mul_ne_zero h2pos.ne' hch_pos.ne')]
  have hnorm' : Real.cosh u * ∏ x ∈ Finset.Icc 1 (2 * q),
      ‖Complex.cos (((x : ℝ) * Real.pi / (L : ℝ) : ℂ) - Complex.I * (u : ℂ))‖ =
      ((2 : ℝ) ^ (2 * q))⁻¹ * Real.cosh ((L : ℝ) * u) := by
    simpa [norm_inv] using hnorm
  calc
    (∏ m ∈ Finset.Icc 1 (2 * q),
        ‖Complex.cos (((m : ℝ) * Real.pi / (L : ℝ) : ℂ) - Complex.I * (u : ℂ))‖) *
        ((2 : ℝ) ^ (2 * q) * Real.cosh u)
        = (2 : ℝ) ^ (2 * q) *
            (Real.cosh u * ∏ m ∈ Finset.Icc 1 (2 * q),
              ‖Complex.cos (((m : ℝ) * Real.pi / (L : ℝ) : ℂ) - Complex.I * (u : ℂ))‖) := by
      ring
    _ = (2 : ℝ) ^ (2 * q) * (((2 : ℝ) ^ (2 * q))⁻¹ * Real.cosh ((L : ℝ) * u)) := by
      rw [hnorm']
    _ = Real.cosh ((L : ℝ) * u) := by
      rw [← mul_assoc, mul_inv_cancel₀ h2pos.ne', one_mul]

end UnnormChebyshevProduct

end Papers.arxiv_2502_15556

end
