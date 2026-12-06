module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vsevolod Lev, Máté Matolcsi, Péter Pál Pach,
   Dániel Varga, "On the density of Kravitz sets", arXiv:2510.16522,
   https://arxiv.org/abs/2510.16522. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16522.LinearProgram
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fourier-Analytic Autocorrelation and Extended LP Constraints

This module formalizes Section 4 of *On the density of Kravitz sets* (`arXiv:2510.16522`):

1. **Autocorrelation and convolution**: For `A ⊆ ZMod n` (`n ≥ 1`), we define the autocorrelation
   density `autocorr A x = δ(A ∩ (A - x))`, verify `autocorr_nonneg`, `autocorr_le_one`,
   `autocorr_neg`, and prove the convolution identity
   `autocorr A x = (1 / n) * (1_A * 1_{-A})(x)` (`autocorr_eq_conv`).
2. **Cosine expansion with nonnegative coefficients**: For any odd `n ≥ 1`, we define the
   nonnegative Fourier weights `fourierWeight A m ≥ 0` (`fourierWeight_nonneg`) and prove the
   positive-definite cosine expansion
   `autocorr A x = δ(A)^2 + ∑_{m=1}^{(n-1)/2} κ_m cos(2π m x / n)` (`autocorr_eq_cosine_sum`).
3. **Extended LP coupling**: For any witness tuple `x : Fin m → ZMod n` and indices `i, j`, we
   prove `autocorr A (x i - x j) = aggregateDensity A x {i, j}` (`autocorr_sub_eq_aggregateDensity`)
   and deduce the coupled Fourier-LP constraint (`main.tex:367`, `fourier_lp_constraint`).

## Main declarations

- `Papers.arxiv_2510_16522.autocorr`
- `Papers.arxiv_2510_16522.autocorr_eq_conv`
- `Papers.arxiv_2510_16522.fourierWeight`
- `Papers.arxiv_2510_16522.fourierWeight_nonneg`
- `Papers.arxiv_2510_16522.autocorr_eq_cosine_sum`
- `Papers.arxiv_2510_16522.autocorr_sub_eq_aggregateDensity`
- `Papers.arxiv_2510_16522.fourier_lp_constraint`

## Source correspondence

- `main.tex:358-360`: `autocorr`, `autocorr_eq_conv`, `fourierWeight`, `fourierWeight_nonneg`,
  `autocorr_eq_cosine_sum`
- `main.tex:361-368` (Section 4, Eq. (8)): `autocorr_sub_eq_aggregateDensity`,
  `fourier_lp_constraint`

## Formalization Notes

None.
-/

public section

open Finset
open scoped BigOperators ComplexConjugate Pointwise

namespace Papers.arxiv_2510_16522

/-! ### 1. Autocorrelation Density and Convolution Identity -/

section Autocorrelation

/-- The autocorrelation density `f(x) = δ(A ∩ (A - x))` of a subset `A ⊆ ZMod n`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def autocorr {n : ℕ} (A : Finset (ZMod n)) (x : ZMod n) : ℝ :=
  density (A ∩ ((-x) +ᵥ A))

/-- Definitional unfolding of `autocorr`. -/
theorem autocorr_def {n : ℕ} (A : Finset (ZMod n)) (x : ZMod n) :
    autocorr A x = density (A ∩ ((-x) +ᵥ A)) :=
  rfl

theorem autocorr_nonneg {n : ℕ} (A : Finset (ZMod n)) (x : ZMod n) :
    0 ≤ autocorr A x := by
  rw [autocorr_def]
  exact density_nonneg _

theorem autocorr_le_one {n : ℕ} [NeZero n] (A : Finset (ZMod n)) (x : ZMod n) :
    autocorr A x ≤ 1 := by
  rw [autocorr_def]
  exact density_le_one _

@[simp]
theorem autocorr_neg {n : ℕ} (A : Finset (ZMod n)) (x : ZMod n) :
    autocorr A (-x) = autocorr A x := by
  rw [autocorr_def, autocorr_def, neg_neg, density_def, density_def]
  have hshift : (-x) +ᵥ (A ∩ (x +ᵥ A)) = A ∩ ((-x) +ᵥ A) := by
    ext y
    simp only [Finset.mem_vadd_finset, Finset.mem_inter, vadd_eq_add]
    constructor
    · rintro ⟨a, ⟨ha, ⟨b, hb, hba⟩⟩, rfl⟩
      refine ⟨?_, ⟨a, ha, rfl⟩⟩
      have hya : -x + a = b := by linear_combination -hba
      exact hya ▸ hb
    · rintro ⟨hyA, ⟨a, ha, hya⟩⟩
      refine ⟨a, ⟨ha, ⟨y, hyA, ?_⟩⟩, hya⟩
      linear_combination -hya
  rw [← hshift, Finset.card_vadd_finset]

/-- Convolution identity (`main.tex:358`):
`δ(A ∩ (A - x)) = (1 / n) * ∑ y, 1_A(y) * 1_{-A}(x - y)`. -/
theorem autocorr_eq_conv {n : ℕ} [NeZero n] (A : Finset (ZMod n)) (x : ZMod n) :
    autocorr A x =
      (1 / (n : ℝ)) *
        ∑ y : ZMod n,
          (A : Set (ZMod n)).indicator (fun _ ↦ (1 : ℝ)) y *
            ((-A : Finset (ZMod n)) : Set (ZMod n)).indicator (fun _ ↦ (1 : ℝ)) (x - y) := by
  classical
  have hsum : (∑ y : ZMod n,
      (A : Set (ZMod n)).indicator (fun _ ↦ (1 : ℝ)) y *
        ((-A : Finset (ZMod n)) : Set (ZMod n)).indicator (fun _ ↦ (1 : ℝ)) (x - y)) =
      (#(A ∩ (x +ᵥ A)) : ℝ) := by
    have hterm : ∀ y : ZMod n,
        (A : Set (ZMod n)).indicator (fun _ ↦ (1 : ℝ)) y *
          ((-A : Finset (ZMod n)) : Set (ZMod n)).indicator (fun _ ↦ (1 : ℝ)) (x - y) =
          if y ∈ A ∩ (x +ᵥ A) then (1 : ℝ) else 0 := by
      intro y
      have hneg_mem : x - y ∈ (-A : Finset (ZMod n)) ↔ y ∈ x +ᵥ A := by
        simp only [Finset.mem_neg, Finset.mem_vadd_finset, vadd_eq_add]
        constructor
        · rintro ⟨a, ha, haEq⟩
          exact ⟨a, ha, by linear_combination -haEq⟩
        · rintro ⟨a, ha, haEq⟩
          exact ⟨a, ha, by linear_combination -haEq⟩
      simp only [Set.indicator_apply, Finset.mem_coe, Finset.mem_inter, hneg_mem]
      by_cases hyA : y ∈ A <;> by_cases hyx : y ∈ x +ᵥ A <;> simp [hyA, hyx]
    simp_rw [hterm]
    simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hsum, ← autocorr_neg A x, autocorr_def, neg_neg, density_def]
  ring

end Autocorrelation

/-! ### 2. Positive-Definite Cosine Expansion and Extended LP Constraint -/

section CosineExpansion

/-- Nonnegative Fourier coefficient `\kappa_m = 2 |∑_{a ∈ A} e^{2π i m a / n}|^2 / n^2`
for frequency `m`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def fourierWeight {n : ℕ} [NeZero n] (A : Finset (ZMod n)) (m : ℕ) : ℝ :=
  2 * ‖∑ a ∈ A, ((AddChar.zmod n (m : ZMod n) a : Circle) : ℂ)‖ ^ 2 / (n : ℝ) ^ 2

/-- Definitional unfolding of `fourierWeight`. -/
theorem fourierWeight_def {n : ℕ} [NeZero n] (A : Finset (ZMod n)) (m : ℕ) :
    fourierWeight A m =
      2 * ‖∑ a ∈ A, ((AddChar.zmod n (m : ZMod n) a : Circle) : ℂ)‖ ^ 2 / (n : ℝ) ^ 2 :=
  rfl

theorem fourierWeight_nonneg {n : ℕ} [NeZero n] (A : Finset (ZMod n)) (m : ℕ) :
    0 ≤ fourierWeight A m := by
  rw [fourierWeight_def]
  positivity

private lemma zmod_char_comm {n : ℕ} [NeZero n] (x y : ZMod n) :
    AddChar.zmod n x y = AddChar.zmod n y x := by
  obtain ⟨x, rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨y, rfl⟩ := ZMod.intCast_surjective y
  rw [AddChar.zmod_intCast, AddChar.zmod_intCast]
  congr 1
  ring

private lemma sum_zmod_char_eq_ite {n : ℕ} [NeZero n] (z : ZMod n) :
    ∑ m : ZMod n, ((AddChar.zmod n z m : Circle) : ℂ) = if z = 0 then (n : ℂ) else 0 := by
  let ψ : AddChar (ZMod n) ℂ := AddChar.zmodAddEquiv z
  have hcoe : ∀ m : ZMod n, ((AddChar.zmod n z m : Circle) : ℂ) = ψ m := fun _ ↦ rfl
  simp_rw [hcoe]
  classical
  rw [AddChar.sum_eq_ite ψ]
  have hzero : ψ = 0 ↔ z = 0 := AddEquiv.map_eq_zero_iff AddChar.zmodAddEquiv
  by_cases hz : z = 0 <;> simp [hz, hzero, ZMod.card]

private lemma sum_zmod_odd_split {n : ℕ} [NeZero n] (hn : Odd n) (g : ZMod n → ℝ) :
    ∑ m : ZMod n, g m =
      g 0 + ∑ k ∈ Finset.Icc 1 ((n - 1) / 2), (g (k : ZMod n) + g (-(k : ZMod n))) := by
  rcases hn with ⟨k, rfl⟩
  have hdiv : (2 * k + 1 - 1) / 2 = k := by omega
  rw [hdiv]
  let S₀ : Finset (ZMod (2 * k + 1)) := {0}
  let S₁ : Finset (ZMod (2 * k + 1)) := (Finset.Icc 1 k).image ((↑) : ℕ → ZMod (2 * k + 1))
  let S₂ : Finset (ZMod (2 * k + 1)) :=
    (Finset.Icc 1 k).image (fun m ↦ -((m : ℕ) : ZMod (2 * k + 1)))
  have hinj1 : Set.InjOn ((↑) : ℕ → ZMod (2 * k + 1)) (Finset.Icc 1 k) := by
    intro a ha b hb hEq
    simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
    have hlt1 : a < 2 * k + 1 := by omega
    have hlt2 : b < 2 * k + 1 := by omega
    have hval := congrArg ZMod.val hEq
    rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
  have hinj2 : Set.InjOn (fun m ↦ -((m : ℕ) : ZMod (2 * k + 1))) (Finset.Icc 1 k) := by
    intro a ha b hb hEq
    exact hinj1 ha hb (neg_inj.mp hEq)
  have hd01 : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_singleton_left]
    simp only [S₁, Finset.mem_image, Finset.mem_Icc]
    rintro ⟨a, ha, h0⟩
    have hlt : a < 2 * k + 1 := by omega
    have hv := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
    omega
  have hd02 : Disjoint S₀ S₂ := by
    rw [Finset.disjoint_singleton_left]
    simp only [S₂, Finset.mem_image, Finset.mem_Icc]
    rintro ⟨a, ha, h0⟩
    have h0' : ((a : ℕ) : ZMod (2 * k + 1)) = 0 := neg_eq_zero.mp h0
    have hlt : a < 2 * k + 1 := by omega
    have hv := congrArg ZMod.val h0'
    rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
    omega
  have hd12 : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    simp only [S₁, S₂, Finset.mem_image, Finset.mem_Icc]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hEq⟩
    have hzero : (((a + b : ℕ) : ZMod (2 * k + 1))) = 0 := by
      push_cast
      linear_combination -hEq
    rw [ZMod.natCast_eq_zero_iff] at hzero
    have hle := Nat.le_of_dvd (by omega) hzero
    omega
  have hunion : S₀ ∪ S₁ ∪ S₂ = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
      Finset.card_union_of_disjoint hd01]
    simp only [S₀, S₁, S₂, Finset.card_singleton, Finset.card_image_of_injOn hinj1,
      Finset.card_image_of_injOn hinj2, Nat.card_Icc, ZMod.card]
    omega
  rw [← hunion, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
    Finset.sum_union hd01, Finset.sum_singleton, Finset.sum_image (by exact hinj1),
    Finset.sum_image (by exact hinj2)]
  rw [add_assoc, ← Finset.sum_add_distrib]

/-- **Positive-definite cosine expansion (`main.tex:359`)**: for any odd `n ≥ 1`, `A ⊆ ZMod n`,
and `x : ZMod n`,
`δ(A ∩ (A - x)) = δ(A)^2 + ∑_{m=1}^{(n-1)/2} \kappa_m \cos(2π m x.val / n)` with `\kappa_m ≥ 0`. -/
theorem autocorr_eq_cosine_sum {n : ℕ} [NeZero n] (hn : Odd n)
    (A : Finset (ZMod n)) (x : ZMod n) :
    autocorr A x =
      (density A) ^ 2 +
        ∑ m ∈ Finset.Icc 1 ((n - 1) / 2),
          fourierWeight A m * Real.cos (2 * Real.pi * m * x.val / n) := by
  let S : ZMod n → ℂ := fun m ↦ ∑ a ∈ A, ((AddChar.zmod n m a : Circle) : ℂ)
  have hS_conj : ∀ m : ZMod n, S (-m) = conj (S m) := by
    intro m
    simp only [S, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hneg : AddChar.zmod n (-m) a = (AddChar.zmod n m a)⁻¹ := by
      rw [zmod_char_comm (-m) a, AddChar.map_neg_eq_inv, zmod_char_comm a m]
    rw [hneg, Circle.coe_inv_eq_conj]
  have hS_norm : ∀ m : ZMod n, ‖S (-m)‖ = ‖S m‖ := by
    intro m
    rw [hS_conj m, Complex.norm_conj]
  have hparseval : (∑ m : ZMod n, (‖S m‖ ^ 2 : ℝ) *
      ((AddChar.zmod n m (-x) : Circle) : ℂ)) =
      (n : ℂ) * #(A ∩ (x +ᵥ A)) := by
    have hterm : ∀ m : ZMod n,
        ((‖S m‖ ^ 2 : ℝ) : ℂ) * ((AddChar.zmod n m (-x) : Circle) : ℂ) =
          ∑ a₁ ∈ A, ∑ a₂ ∈ A, ((AddChar.zmod n (a₁ - a₂ - x) m : Circle) : ℂ) := by
      intro m
      have hnorm : ((‖S m‖ ^ 2 : ℝ) : ℂ) = S m * conj (S m) := by
        push_cast
        exact (Complex.mul_conj' (S m)).symm
      rw [hnorm]
      have hconjS : conj (S m) = ∑ a₂ ∈ A, ((AddChar.zmod n m (-a₂) : Circle) : ℂ) := by
        simp only [S, map_sum]
        refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
        rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
      rw [hconjS]
      dsimp only [S]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
      have hadd : AddChar.zmod n m a₁ * AddChar.zmod n m (-a₂) * AddChar.zmod n m (-x) =
          AddChar.zmod n (a₁ - a₂ - x) m := by
        rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, zmod_char_comm m]
        congr 1
        ring
      rw [← hadd, Circle.coe_mul, Circle.coe_mul]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hswap : (∑ a₁ ∈ A, ∑ m : ZMod n, ∑ a₂ ∈ A,
        ((AddChar.zmod n (a₁ - a₂ - x) m : Circle) : ℂ)) =
        ∑ a₁ ∈ A, ∑ a₂ ∈ A, ∑ m : ZMod n,
          ((AddChar.zmod n (a₁ - a₂ - x) m : Circle) : ℂ) := by
      refine Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_comm
    rw [hswap]
    simp_rw [sum_zmod_char_eq_ite]
    have hcount : (∑ a₁ ∈ A, ∑ a₂ ∈ A,
        if a₁ - a₂ - x = 0 then (n : ℂ) else 0) = (n : ℂ) * #(A ∩ (x +ᵥ A)) := by
      have hsub : ∀ a₁ ∈ A, (∑ a₂ ∈ A, if a₁ - a₂ - x = 0 then (n : ℂ) else 0) =
          if a₁ ∈ A ∩ (x +ᵥ A) then (n : ℂ) else 0 := by
        intro a₁ ha₁
        by_cases hmem : a₁ ∈ A ∩ (x +ᵥ A)
        · simp only [hmem, ↓reduceIte]
          rcases (Finset.mem_inter.mp hmem).2 |> Finset.mem_vadd_finset.mp with ⟨a₂, ha₂, hEq⟩
          rw [Finset.sum_eq_single a₂]
          · have hz : a₁ - a₂ - x = 0 := by
              simp only [vadd_eq_add] at hEq
              linear_combination -hEq
            simp [hz]
          · intro b _ hbne
            have hbz : a₁ - b - x ≠ 0 := by
              intro h0
              apply hbne
              simp only [vadd_eq_add] at hEq
              linear_combination -h0 - hEq
            simp [hbz]
          · intro hna₂
            exact absurd ha₂ hna₂
        · simp only [hmem, ↓reduceIte]
          rw [Finset.sum_eq_zero]
          intro a₂ ha₂
          have hbz : a₁ - a₂ - x ≠ 0 := by
            intro h0
            apply hmem
            refine Finset.mem_inter.mpr ⟨ha₁, Finset.mem_vadd_finset.mpr ⟨a₂, ha₂, ?_⟩⟩
            simp only [vadd_eq_add]
            linear_combination -h0
          simp [hbz]
      have hsum1 : (∑ a₁ ∈ A, ∑ a₂ ∈ A, if a₁ - a₂ - x = 0 then (n : ℂ) else 0) =
          ∑ a₁ ∈ A, if a₁ ∈ A ∩ (x +ᵥ A) then (n : ℂ) else 0 :=
        Finset.sum_congr rfl hsub
      have hinter : A.filter (· ∈ A ∩ (x +ᵥ A)) = A ∩ (x +ᵥ A) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_inter]
        tauto
      rw [hsum1, ← Finset.sum_filter, hinter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    exact hcount
  have hre := congrArg Complex.re hparseval
  have hlhs : (∑ m : ZMod n, (‖S m‖ ^ 2 : ℝ) *
      ((AddChar.zmod n m (-x) : Circle) : ℂ)).re =
      ∑ m : ZMod n, ‖S m‖ ^ 2 * ((AddChar.zmod n m (-x) : Circle) : ℂ).re := by
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  have hrhs : ((n : ℂ) * #(A ∩ (x +ᵥ A))).re = (n : ℝ) * #(A ∩ (x +ᵥ A)) := by
    norm_cast
  rw [hlhs, hrhs] at hre
  rw [sum_zmod_odd_split hn] at hre
  have h0 : ‖S 0‖ ^ 2 * ((AddChar.zmod n 0 (-x) : Circle) : ℂ).re = (#A : ℝ) ^ 2 := by
    have hS0 : S 0 = (#A : ℂ) := by
      simp [S, AddChar.zmod_zero]
    rw [hS0, AddChar.zmod_zero]
    simp
  have hcos_pos : ∀ m : ℕ, ((AddChar.zmod n (m : ZMod n) x : Circle) : ℂ).re =
      Real.cos (2 * Real.pi * m * x.val / n) := by
    intro m
    have hx : x = ((x.val : ℤ) : ZMod n) := by simp
    have hm : (m : ZMod n) = ((m : ℤ) : ZMod n) := by simp
    conv_lhs => rw [hm, hx, AddChar.zmod_intCast, Circle.coe_exp]
    have harg : (2 * Real.pi * (((m : ℤ) : ℝ) * ((x.val : ℤ) : ℝ) / n) : ℝ) =
        2 * Real.pi * m * x.val / n := by
      simp only [Int.cast_natCast]
      ring
    rw [harg, Complex.exp_ofReal_mul_I_re]
  have hcos : ∀ m : ℕ, ((AddChar.zmod n (m : ZMod n) (-x) : Circle) : ℂ).re =
      Real.cos (2 * Real.pi * m * x.val / n) := by
    intro m
    have h1 : ((AddChar.zmod n (m : ZMod n) (-x) : Circle) : ℂ) =
        conj ((AddChar.zmod n (m : ZMod n) x : Circle) : ℂ) := by
      rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
    rw [h1, Complex.conj_re]
    exact hcos_pos m
  have hnegcos : ∀ m : ℕ, ((AddChar.zmod n (-(m : ZMod n)) (-x) : Circle) : ℂ).re =
      Real.cos (2 * Real.pi * m * x.val / n) := by
    intro m
    have hneg : AddChar.zmod n (-(m : ZMod n)) (-x) = AddChar.zmod n (m : ZMod n) x := by
      rw [AddChar.map_neg_eq_inv, zmod_char_comm (-(m : ZMod n)) x, AddChar.map_neg_eq_inv,
        inv_inv, zmod_char_comm x]
    rw [hneg]
    exact hcos_pos m
  have hpair : ∀ m ∈ Finset.Icc 1 ((n - 1) / 2),
      ‖S (m : ZMod n)‖ ^ 2 * ((AddChar.zmod n (m : ZMod n) (-x) : Circle) : ℂ).re +
        ‖S (-(m : ZMod n))‖ ^ 2 * ((AddChar.zmod n (-(m : ZMod n)) (-x) : Circle) : ℂ).re =
      2 * ‖S (m : ZMod n)‖ ^ 2 * Real.cos (2 * Real.pi * m * x.val / n) := by
    intro m _
    rw [hS_norm, hcos m, hnegcos m]
    ring
  rw [h0, Finset.sum_congr rfl hpair] at hre
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hdiv := congrArg (· / ((n : ℝ) ^ 2)) hre
  have hl : ((#A : ℝ) ^ 2 +
      ∑ m ∈ Finset.Icc 1 ((n - 1) / 2),
        2 * ‖S (m : ZMod n)‖ ^ 2 * Real.cos (2 * Real.pi * m * x.val / n)) / (n : ℝ) ^ 2 =
      (density A) ^ 2 +
        ∑ m ∈ Finset.Icc 1 ((n - 1) / 2),
          fourierWeight A m * Real.cos (2 * Real.pi * m * x.val / n) := by
    rw [add_div, Finset.sum_div, density_def, div_pow]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [fourierWeight_def]
    simp only [S]
    ring
  have hr : ((n : ℝ) * #(A ∩ (x +ᵥ A))) / (n : ℝ) ^ 2 = autocorr A x := by
    rw [← autocorr_neg A x, autocorr_def, neg_neg, density_def]
    field_simp [hn_pos.ne']
  linarith

/-- Autocorrelation at `x i - x j` equals the pairwise aggregate density
`\overline{a}_X({i, j})` (`main.tex:363`). -/
theorem autocorr_sub_eq_aggregateDensity {n m : ℕ} [NeZero n] (A : Finset (ZMod n))
    (x : Fin m → ZMod n) (i j : Fin m) :
    autocorr A (x i - x j) = aggregateDensity A x {i, j} := by
  rw [autocorr_def, density_def, aggregateDensity_eq_aggregateCount_div,
    aggregateCount_eq_card_filter]
  congr 1
  have hshift : (-x j) +ᵥ (A ∩ (-(x i - x j) +ᵥ A)) =
      Finset.univ.filter fun y : ZMod n ↦ ∀ k ∈ ({i, j} : Finset (Fin m)), y + x k ∈ A := by
    ext y
    simp only [Finset.mem_vadd_finset, Finset.mem_inter, vadd_eq_add, Finset.mem_filter,
      Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
      true_and]
    constructor
    · rintro ⟨a, ⟨ha, ⟨b, hb, hab⟩⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · have heq : -x j + a + x i = b := by linear_combination -hab
        exact heq ▸ hb
      · have heq : -x j + a + x j = a := by ring
        rw [heq]
        exact ha
    · rintro ⟨hyi, hyj⟩
      refine ⟨y + x j, ⟨hyj, ⟨y + x i, hyi, ?_⟩⟩, by ring⟩
      ring
  rw [← hshift, Finset.card_vadd_finset]

/-- **Coupled Fourier--LP constraint** (Eq. (8), `main.tex:367`): for any odd `n ≥ 1`,
`A ⊆ ZMod n`, witness tuple `x : Fin m → ZMod n`, and indices `i, j : Fin m`,
`δ(A)^2 + ∑_{k=1}^{(n-1)/2} \kappa_k \cos(2π k (x_i - x_j) / n) = \overline{a}_X({i, j})`. -/
theorem fourier_lp_constraint {n m : ℕ} [NeZero n] (hn : Odd n)
    (A : Finset (ZMod n)) (x : Fin m → ZMod n) (i j : Fin m) :
    (density A) ^ 2 +
      ∑ k ∈ Finset.Icc 1 ((n - 1) / 2),
        fourierWeight A k * Real.cos (2 * Real.pi * k * (x i - x j).val / n) =
      aggregateDensity A x {i, j} := by
  rw [← autocorr_eq_cosine_sum hn A (x i - x j), autocorr_sub_eq_aggregateDensity]

end CosineExpansion

end Papers.arxiv_2510_16522
