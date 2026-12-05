module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeganeh Alimohammadi, Kiana Asgari,
   "Mallows Model with Learned Distance Metrics: Sampling and Maximum Likelihood Estimation",
   arXiv:2507.08108, https://arxiv.org/abs/2507.08108. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Title: Mallows Model with Learned Distance Metrics: Sampling and Maximum Likelihood Estimation
Authors: Yeganeh Alimohammadi, Kiana Asgari
Source: arXiv:2507.08108 (v1), https://arxiv.org/abs/2507.08108
Copyright: Copyright © 2025 Yeganeh Alimohammadi, Kiana Asgari
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
  https://creativecommons.org/licenses/by/4.0/legalcode)
Disclaimer of warranties: Provided as-is without warranties (see CC BY 4.0 Section 5).
Adaptation notice: This Lean 4 module is an AI-generated formalization adapted from the source.
Non-endorsement notice: Neither the authors nor the licensor endorse this adaptation.
-/

public import «Papers».arxiv_2507_08108.IdentifiabilityJacobian

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# $S_6$ Uniform Marginals, Small-Exponent Sign, and Distance Dichotomy (`arXiv:2507.08108v1`)

This module establishes the 1-point and 2-point uniform permutation marginal identities on
`Equiv.Perm (Fin n)`, evaluates the limiting uniform cross-covariance determinant on
`Equiv.Perm (Fin 6)` as $\alpha_0 \to 0^+$ at $\beta_0 = 0$
(`exists_alpha_lt_one_det_mallowsAuxCrossCov_zero_neg`), and proves the low-distance permutation
dichotomy on `Equiv.Perm (Fin 6)` (`perm_six_dist_dichotomy`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2507.08108».mul_sum_perm_apply_eq`,
  `Papers.«arxiv-2507.08108».mul_sum_perm_apply_two_eq`.
* `Papers.«arxiv-2507.08108».exists_alpha_lt_one_det_mallowsAuxCrossCov_zero_neg`,
  `Papers.«arxiv-2507.08108».perm_six_dist_dichotomy`.

## Source correspondence

Supports the off-diagonal Jacobian singularity counterexample for Lemma B.2
(`\label{lem:local_invertibility}`, `text/appendix.tex` lines 489–576) in `Identifiability.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2507_08108

open scoped BigOperators ENNReal Matrix Topology
open Filter Finset MeasureTheory ProbabilityTheory Set

private lemma tendsto_sum_finset {α ι : Type*} {l : Filter α} (s : Finset ι) {f : ι → α → ℝ}
    {g : ι → ℝ} (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- One-point uniform permutation marginal: for `φ : Fin n → ℝ` and `i : Fin n`,
`n * ∑ σ : Perm (Fin n), φ (σ i) = n! * ∑ a : Fin n, φ a`. -/
theorem mul_sum_perm_apply_eq {n : ℕ} (φ : Fin n → ℝ) (i : Fin n) :
    (n : ℝ) * ∑ σ : Equiv.Perm (Fin n), φ (σ i) =
      (Nat.factorial n : ℝ) * ∑ a : Fin n, φ a := by
  have hconst : ∀ b : Fin n,
      (∑ σ : Equiv.Perm (Fin n), φ (σ b)) = ∑ σ : Equiv.Perm (Fin n), φ (σ i) := fun b ↦ by
    have heq := Equiv.sum_comp (Equiv.mulRight (Equiv.swap b i))
      fun σ : Equiv.Perm (Fin n) ↦ φ (σ b)
    simpa [Equiv.Perm.mul_apply] using heq.symm
  calc
    (n : ℝ) * ∑ σ : Equiv.Perm (Fin n), φ (σ i)
      = ∑ b : Fin n, ∑ σ : Equiv.Perm (Fin n), φ (σ b) := by
          simp_rw [hconst]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = ∑ σ : Equiv.Perm (Fin n), ∑ b : Fin n, φ (σ b) := Finset.sum_comm
    _ = ∑ _σ : Equiv.Perm (Fin n), ∑ a : Fin n, φ a :=
          Finset.sum_congr rfl fun σ _ ↦ Equiv.sum_comp σ φ
    _ = (Nat.factorial n : ℝ) * ∑ a : Fin n, φ a := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul]

/-- Two-point uniform permutation marginal: for `2 ≤ n`, `ψ : Fin n → Fin n → ℝ`, and distinct
`i ≠ j`, `n * (n - 1) * ∑ σ, ψ (σ i) (σ j) = n! * ∑ a, ∑ b ∈ univ.erase a, ψ a b`. -/
theorem mul_sum_perm_apply_two_eq {n : ℕ} (hn : 2 ≤ n) (ψ : Fin n → Fin n → ℝ)
    {i j : Fin n} (hij : i ≠ j) :
    ((n : ℝ) * ((n : ℝ) - 1)) * ∑ σ : Equiv.Perm (Fin n), ψ (σ i) (σ j) =
      (Nat.factorial n : ℝ) * ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, ψ a b := by
  have hconst : ∀ u : Fin n, ∀ v ∈ Finset.univ.erase u,
      (∑ σ : Equiv.Perm (Fin n), ψ (σ u) (σ v)) =
        ∑ σ : Equiv.Perm (Fin n), ψ (σ i) (σ j) := by
    intro u v hv
    have huv : u ≠ v := (Finset.mem_erase.mp hv).1.symm
    let τ₁ : Equiv.Perm (Fin n) := Equiv.swap u i
    have hv' : τ₁ v ≠ i := by
      intro heq
      have h1 : τ₁ u = i := Equiv.swap_apply_left u i
      exact huv (τ₁.injective (h1.trans heq.symm))
    let τ : Equiv.Perm (Fin n) := Equiv.swap (τ₁ v) j * τ₁
    have hτu : τ u = i := by
      simp [τ, τ₁, Equiv.swap_apply_of_ne_of_ne hv'.symm hij]
    have hτv : τ v = j := by simp [τ, τ₁]
    have heq := Equiv.sum_comp (Equiv.mulRight τ) fun σ : Equiv.Perm (Fin n) ↦ ψ (σ u) (σ v)
    simpa [Equiv.Perm.mul_apply, hτu, hτv] using heq.symm
  have hcard : ((n : ℝ) * ((n : ℝ) - 1)) =
      ∑ u : Fin n, ((Finset.univ.erase u).card : ℝ) := by
    have herase : ∀ u : Fin n, ((Finset.univ.erase u).card : ℝ) = (n : ℝ) - 1 := fun u ↦ by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub (by omega), Nat.cast_one]
    simp_rw [herase]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc
    ((n : ℝ) * ((n : ℝ) - 1)) * ∑ σ : Equiv.Perm (Fin n), ψ (σ i) (σ j)
      = ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, ∑ σ : Equiv.Perm (Fin n), ψ (σ u) (σ v) := by
          rw [hcard, Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_congr rfl fun v hv ↦ hconst u v hv, Finset.sum_const, nsmul_eq_mul]
    _ = ∑ σ : Equiv.Perm (Fin n), ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, ψ (σ u) (σ v) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
    _ = ∑ _σ : Equiv.Perm (Fin n), ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, ψ a b := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          have inner_eq : ∀ u : Fin n,
              ∑ v ∈ Finset.univ.erase u, ψ (σ u) (σ v) =
                ∑ b ∈ Finset.univ.erase (σ u), ψ (σ u) b := fun u ↦ by
            refine Finset.sum_bij (fun v _ ↦ σ v) (fun v hv ↦ ?_) (fun _ _ _ _ h ↦ σ.injective h)
              (fun b hb ↦ ⟨σ⁻¹ b, ?_, σ.apply_symm_apply b⟩) (fun _ _ ↦ rfl)
            · exact Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hv).1 (σ.injective h),
                Finset.mem_univ _⟩
            · exact Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hb).1
                (by simpa using congrArg σ h), Finset.mem_univ _⟩
          simp_rw [inner_eq]
          exact Equiv.sum_comp σ fun a ↦ ∑ b ∈ Finset.univ.erase a, ψ a b
    _ = (Nat.factorial n : ℝ) * ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, ψ a b := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul]

private def unifCov180Z (f g : Fin 6 → Fin 6 → ℤ) : ℤ :=
  36 * (∑ i : Fin 6, ∑ a : Fin 6, f i a * g i a) -
    6 * (∑ i : Fin 6, (∑ a : Fin 6, f i a) * (∑ b : Fin 6, g i b)) -
    6 * (∑ a : Fin 6, (∑ i : Fin 6, f i a) * (∑ j : Fin 6, g j a)) +
    (∑ i : Fin 6, ∑ a : Fin 6, f i a) * (∑ j : Fin 6, ∑ b : Fin 6, g j b)

private def unifCov180R (f g : Fin 6 → Fin 6 → ℝ) : ℝ :=
  36 * (∑ i : Fin 6, ∑ a : Fin 6, f i a * g i a) -
    6 * (∑ i : Fin 6, (∑ a : Fin 6, f i a) * (∑ b : Fin 6, g i b)) -
    6 * (∑ a : Fin 6, (∑ i : Fin 6, f i a) * (∑ j : Fin 6, g j a)) +
    (∑ i : Fin 6, ∑ a : Fin 6, f i a) * (∑ j : Fin 6, ∑ b : Fin 6, g j b)

private lemma unifCov180R_cast (p q : Fin 6 → Fin 6 → ℤ) :
    unifCov180R (fun i a ↦ (p i a : ℝ)) (fun i a ↦ (q i a : ℝ)) = (unifCov180Z p q : ℝ) := by
  dsimp only [unifCov180R, unifCov180Z]
  push_cast
  rfl

private lemma unifCov180R_add_left (f₁ f₂ g : Fin 6 → Fin 6 → ℝ) :
    unifCov180R (fun i a ↦ f₁ i a + f₂ i a) g = unifCov180R f₁ g + unifCov180R f₂ g := by
  dsimp only [unifCov180R]
  simp_rw [add_mul, Finset.sum_add_distrib, add_mul, Finset.sum_add_distrib]
  ring

private lemma unifCov180R_add_right (f g₁ g₂ : Fin 6 → Fin 6 → ℝ) :
    unifCov180R f (fun i a ↦ g₁ i a + g₂ i a) = unifCov180R f g₁ + unifCov180R f g₂ := by
  dsimp only [unifCov180R]
  simp_rw [mul_add, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
  ring

private lemma unifCov180R_mul_left (f g : Fin 6 → Fin 6 → ℝ) (c : ℝ) :
    unifCov180R (fun i a ↦ f i a * c) g = unifCov180R f g * c := by
  dsimp only [unifCov180R]
  have h1 : ∀ i a : Fin 6, f i a * c * g i a = (f i a * g i a) * c := fun _ _ ↦ by ring
  have h2 : ∀ (u v : Fin 6 → ℝ), (∑ x : Fin 6, u x) * c * (∑ y : Fin 6, v y) =
      ((∑ x : Fin 6, u x) * (∑ y : Fin 6, v y)) * c := fun _ _ ↦ by ring
  simp_rw [h1, ← Finset.sum_mul, h2, ← Finset.sum_mul]
  ring

private lemma unifCov180R_mul_right (f g : Fin 6 → Fin 6 → ℝ) (c : ℝ) :
    unifCov180R f (fun i a ↦ g i a * c) = unifCov180R f g * c := by
  dsimp only [unifCov180R]
  have h1 : ∀ i a : Fin 6, f i a * (g i a * c) = (f i a * g i a) * c := fun _ _ ↦ by ring
  have h2 : ∀ (u v : Fin 6 → ℝ), (∑ x : Fin 6, u x) * ((∑ y : Fin 6, v y) * c) =
      ((∑ x : Fin 6, u x) * (∑ y : Fin 6, v y)) * c := fun _ _ ↦ by ring
  simp_rw [h1, ← Finset.sum_mul, h2, ← Finset.sum_mul]
  ring

/-- Real uniform covariance identity on `Equiv.Perm (Fin 6)` under `mallowsMeasure 6 α₀ 0 1`. -/
private lemma mul_180_covariance_mallowsMeasure_six_zero (α₀ : ℝ) (f g : Fin 6 → Fin 6 → ℝ) :
    180 * ProbabilityTheory.covariance (fun π : Equiv.Perm (Fin 6) ↦ ∑ i : Fin 6, f i (π i))
      (fun π : Equiv.Perm (Fin 6) ↦ ∑ j : Fin 6, g j (π j)) (mallowsMeasure 6 α₀ 0 1) =
      unifCov180R f g := by
  have hw0 : ∀ π : Equiv.Perm (Fin 6), mallowsWeight α₀ 0 π 1 = 1 := fun π ↦ by
    simp [mallowsWeight_def]
  have hZ0 : mallowsPartition 6 α₀ 0 1 = 720 := by
    rw [mallowsPartition_def]
    simp_rw [hw0]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
    norm_num [Nat.factorial]
  have hint : ∀ h : Equiv.Perm (Fin 6) → ℝ,
      ∫ π, h π ∂mallowsMeasure 6 α₀ 0 1 = (720 : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin 6), h π := fun h ↦ by
    rw [integral_mallowsMeasure]
    simp_rw [hw0, hZ0, one_div, Finset.mul_sum]
  have h1_f : ∑ π : Equiv.Perm (Fin 6), ∑ i : Fin 6, f i (π i) =
      120 * ∑ i : Fin 6, ∑ a : Fin 6, f i a := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hm := mul_sum_perm_apply_eq (f i) i
    norm_num [Nat.factorial] at hm
    linarith
  have h1_g : ∑ π : Equiv.Perm (Fin 6), ∑ j : Fin 6, g j (π j) =
      120 * ∑ j : Fin 6, ∑ b : Fin 6, g j b := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hm := mul_sum_perm_apply_eq (g j) j
    norm_num [Nat.factorial] at hm
    linarith
  have h2_fg : ∑ π : Equiv.Perm (Fin 6), (∑ i : Fin 6, f i (π i)) * (∑ j : Fin 6, g j (π j)) =
      120 * (∑ i : Fin 6, ∑ a : Fin 6, f i a * g i a) +
        24 * (∑ i : Fin 6, ∑ j ∈ Finset.univ.erase i,
          ∑ a : Fin 6, ∑ b ∈ Finset.univ.erase a, f i a * g j b) := by
    have hexp : ∀ π : Equiv.Perm (Fin 6),
        (∑ i : Fin 6, f i (π i)) * (∑ j : Fin 6, g j (π j)) =
          (∑ i : Fin 6, f i (π i) * g i (π i)) +
            ∑ i : Fin 6, ∑ j ∈ Finset.univ.erase i, f i (π i) * g j (π j) := fun π ↦ by
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    simp_rw [hexp, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hm := mul_sum_perm_apply_eq (fun a ↦ f i a * g i a) i
      norm_num [Nat.factorial] at hm
      linarith
    · rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      have hm := mul_sum_perm_apply_two_eq (by decide : 2 ≤ 6) (fun a b ↦ f i a * g j b) hij
      have hfac : ((Nat.factorial 6 : ℕ) : ℝ) = 720 := by norm_num [Nat.factorial]
      have h65 : ((6 : ℕ) : ℝ) * (((6 : ℕ) : ℝ) - 1) = 30 := by norm_num
      rw [hfac, h65] at hm
      linarith
  have herase_expand :
      ∑ i : Fin 6, ∑ j ∈ Finset.univ.erase i,
        ∑ a : Fin 6, ∑ b ∈ Finset.univ.erase a, f i a * g j b =
        (∑ i : Fin 6, ∑ a : Fin 6, f i a) * (∑ j : Fin 6, ∑ b : Fin 6, g j b) -
          (∑ i : Fin 6, (∑ a : Fin 6, f i a) * (∑ b : Fin 6, g i b)) -
          (∑ a : Fin 6, (∑ i : Fin 6, f i a) * (∑ j : Fin 6, g j a)) +
          (∑ i : Fin 6, ∑ a : Fin 6, f i a * g i a) := by
    have hb_erase : ∀ (i j a : Fin 6),
        ∑ b ∈ Finset.univ.erase a, f i a * g j b =
          f i a * (∑ b : Fin 6, g j b) - f i a * g j a := fun i j a ↦ by
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      ring
    have hinner : ∀ i : Fin 6,
        ∑ j ∈ Finset.univ.erase i, ∑ a : Fin 6, ∑ b ∈ Finset.univ.erase a, f i a * g j b =
          ((∑ a : Fin 6, f i a) * (∑ j : Fin 6, ∑ b : Fin 6, g j b) -
            (∑ a : Fin 6, f i a) * (∑ b : Fin 6, g i b)) -
          ((∑ j : Fin 6, ∑ a : Fin 6, f i a * g j a) - ∑ a : Fin 6, f i a * g i a) := fun i ↦ by
      have hja : ∀ j : Fin 6, ∑ a : Fin 6, ∑ b ∈ Finset.univ.erase a, f i a * g j b =
          (∑ a : Fin 6, f i a) * (∑ b : Fin 6, g j b) - ∑ a : Fin 6, f i a * g j a := fun j ↦ by
        simp_rw [hb_erase]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      simp_rw [hja]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.add_sum_erase _ (fun j ↦ ∑ b : Fin 6, g j b) (Finset.mem_univ i),
        ← Finset.add_sum_erase _ (fun j ↦ ∑ a : Fin 6, f i a * g j a) (Finset.mem_univ i)]
      ring
    simp_rw [hinner]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hcol : ∑ x : Fin 6, ∑ j : Fin 6, ∑ a : Fin 6, f x a * g j a =
        ∑ a : Fin 6, (∑ i : Fin 6, f i a) * (∑ j : Fin 6, g j a) := by
      calc
        ∑ i : Fin 6, ∑ j : Fin 6, ∑ a : Fin 6, f i a * g j a
          = ∑ i : Fin 6, ∑ a : Fin 6, ∑ j : Fin 6, f i a * g j a :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ a : Fin 6, ∑ i : Fin 6, ∑ j : Fin 6, f i a * g j a := Finset.sum_comm
        _ = ∑ a : Fin 6, (∑ i : Fin 6, f i a) * (∑ j : Fin 6, g j a) := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hcol]
    ring
  rw [covariance_perm_eq_sub, hint, hint, hint, h1_f, h1_g, h2_fg, herase_expand, unifCov180R]
  ring

private def hZ6 (i a : Fin 6) : ℤ := if i = a then 0 else 1
private def d12Z6 (i a : Fin 6) : ℤ := ((i.val : ℤ) - (a.val : ℤ)).natAbs ^ 12
private def l2Z6 (i a : Fin 6) : ℤ :=
  let d := ((i.val : ℤ) - (a.val : ℤ)).natAbs
  if d = 2 then 1 else if d = 4 then 2 else 0
private def l3Z6 (i a : Fin 6) : ℤ :=
  if ((i.val : ℤ) - (a.val : ℤ)).natAbs = 3 then 1 else 0
private def l5Z6 (i a : Fin 6) : ℤ :=
  if ((i.val : ℤ) - (a.val : ℤ)).natAbs = 5 then 1 else 0
private def m2Z6 (i a : Fin 6) : ℤ := d12Z6 i a * l2Z6 i a
private def m3Z6 (i a : Fin 6) : ℤ := d12Z6 i a * l3Z6 i a
private def m5Z6 (i a : Fin 6) : ℤ := d12Z6 i a * l5Z6 i a

private lemma unifCov180Z_evals :
    unifCov180Z hZ6 d12Z6 = 3351669228 ∧
    unifCov180Z hZ6 m2Z6 = 805502976 ∧
    unifCov180Z hZ6 m3Z6 = 19131876 ∧
    unifCov180Z hZ6 m5Z6 = 2929687500 ∧
    unifCov180Z l2Z6 d12Z6 = -6326261664 ∧
    unifCov180Z l3Z6 d12Z6 = -3236877972 ∧
    unifCov180Z l5Z6 d12Z6 = 12420466980 ∧
    unifCov180Z l2Z6 m2Z6 = 6980042752 ∧
    unifCov180Z l2Z6 m3Z6 = -51018336 ∧
    unifCov180Z l2Z6 m5Z6 = -9765625000 ∧
    unifCov180Z l3Z6 m2Z6 = -805502976 ∧
    unifCov180Z l3Z6 m3Z6 = 95659380 ∧
    unifCov180Z l3Z6 m5Z6 = -2929687500 ∧
    unifCov180Z l5Z6 m2Z6 = -536903680 ∧
    unifCov180Z l5Z6 m3Z6 = -6377292 ∧
    unifCov180Z l5Z6 m5Z6 = 12695312500 := by
  decide

/-- As $\alpha_0 \to 0^+$ at $\beta_0 = 0$, the cross-covariance determinant
`(mallowsAuxCrossCov 6 12 α₀ 0).det` converges to a strictly negative limit, so there exists
$\alpha_0 \in (0, 1)$ with `(mallowsAuxCrossCov 6 12 α₀ 0).det < 0`. -/
theorem exists_alpha_lt_one_det_mallowsAuxCrossCov_zero_neg :
    ∃ α₀ : ℝ, 0 < α₀ ∧ α₀ < 1 ∧ (mallowsAuxCrossCov 6 12 α₀ 0).det < 0 := by
  let L2 : ℝ := Real.log 2
  let L3 : ℝ := Real.log 3
  let L5 : ℝ := Real.log 5
  have hL2_pos : 0 < L2 := Real.log_pos one_lt_two
  have hL4 : Real.log 4 = 2 * L2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    dsimp only [L2]
    norm_num
  have h32 : 3 * L2 < 2 * L3 := by
    have hlt : Real.log ((2 : ℝ) ^ (3 : ℕ)) < Real.log ((3 : ℝ) ^ (2 : ℕ)) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hlt
    dsimp only [L2, L3]
    norm_num at hlt
    linarith
  have h85 : 5 * L3 < 8 * L2 := by
    have hlt : Real.log ((3 : ℝ) ^ (5 : ℕ)) < Real.log ((2 : ℝ) ^ (8 : ℕ)) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hlt
    dsimp only [L2, L3]
    norm_num at hlt
    linarith
  have h94 : 9 * L2 < 4 * L5 := by
    have hlt : Real.log ((2 : ℝ) ^ (9 : ℕ)) < Real.log ((5 : ℝ) ^ (4 : ℕ)) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hlt
    dsimp only [L2, L5]
    norm_num at hlt
    linarith
  have h73 : 3 * L5 < 7 * L2 := by
    have hlt : Real.log ((5 : ℝ) ^ (3 : ℕ)) < Real.log ((2 : ℝ) ^ (7 : ℕ)) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hlt
    dsimp only [L2, L5]
    norm_num at hlt
    linarith
  let Hc : Fin 6 → Fin 6 → ℝ := fun i a ↦ (hZ6 i a : ℝ)
  let Dc : Fin 6 → Fin 6 → ℝ := fun i a ↦ (d12Z6 i a : ℝ)
  let Lc : Fin 6 → Fin 6 → ℝ := fun i a ↦
    (l2Z6 i a : ℝ) * L2 + (l3Z6 i a : ℝ) * L3 + (l5Z6 i a : ℝ) * L5
  let Mc : Fin 6 → Fin 6 → ℝ := fun i a ↦
    (m2Z6 i a : ℝ) * L2 + (m3Z6 i a : ℝ) * L3 + (m5Z6 i a : ℝ) * L5
  have hd12_eq : ∀ i a : Fin 6, mallowsCoordDist 12 a i = Dc i a := by
    intro i a
    have h12 : (12 : ℝ) = ((12 : ℕ) : ℝ) := by norm_num
    rw [mallowsCoordDist_def, coordAbsDiff_comm, coordAbsDiff_def, h12, Real.rpow_natCast]
    fin_cases i <;> fin_cases a <;> norm_num [Dc, d12Z6]
  have hdd12_eq : ∀ i a : Fin 6, mallowsDerivCoordDist 12 a i = Mc i a := by
    intro i a
    have h12 : (12 : ℝ) = ((12 : ℕ) : ℝ) := by norm_num
    rw [mallowsDerivCoordDist_def, coordAbsDiff_comm, coordAbsDiff_def, h12, Real.rpow_natCast]
    fin_cases i <;> fin_cases a <;>
      norm_num [Mc, m2Z6, m3Z6, m5Z6, d12Z6, l2Z6, l3Z6, l5Z6, L2, L3, L5, hL4] <;> ring
  have hLc_eq : ∀ i a : Fin 6, mallowsDerivCoordDist 0 a i = Lc i a := by
    intro i a
    rw [mallowsDerivCoordDist_def, coordAbsDiff_comm, coordAbsDiff_def, Real.rpow_zero]
    fin_cases i <;> fin_cases a <;>
      norm_num [Lc, l2Z6, l3Z6, l5Z6, L2, L3, L5, hL4]
  let Hfn : Equiv.Perm (Fin 6) → ℝ := fun π ↦ ∑ i : Fin 6, Hc i (π i)
  let Lfn : Equiv.Perm (Fin 6) → ℝ := fun π ↦ ∑ i : Fin 6, Lc i (π i)
  let c00 : ℝ := ProbabilityTheory.covariance Hfn (fun π ↦ mallowsDist 12 π 1)
    (mallowsMeasure 6 1 0 1)
  let c01 : ℝ := ProbabilityTheory.covariance Hfn (fun π ↦ mallowsDerivDist 12 π 1)
    (mallowsMeasure 6 1 0 1)
  let c10 : ℝ := ProbabilityTheory.covariance Lfn (fun π ↦ mallowsDist 12 π 1)
    (mallowsMeasure 6 1 0 1)
  let c11 : ℝ := ProbabilityTheory.covariance Lfn (fun π ↦ mallowsDerivDist 12 π 1)
    (mallowsMeasure 6 1 0 1)
  have hd12_fn : (fun π : Equiv.Perm (Fin 6) ↦ mallowsDist 12 π 1) =
      fun π ↦ ∑ i : Fin 6, Dc i (π i) := by
    ext π
    simp [mallowsDist_def, hd12_eq]
  have hdd12_fn : (fun π : Equiv.Perm (Fin 6) ↦ mallowsDerivDist 12 π 1) =
      fun π ↦ ∑ i : Fin 6, Mc i (π i) := by
    ext π
    simp [mallowsDerivDist_def, hdd12_eq]
  obtain ⟨ev00, ev01_2, ev01_3, ev01_5, ev10_2, ev10_3, ev10_5,
    ev22, ev23, ev25, ev32, ev33, ev35, ev52, ev53, ev55⟩ := unifCov180Z_evals
  have hc00 : 180 * c00 = 3351669228 := by
    dsimp only [c00, Hfn]
    rw [hd12_fn, mul_180_covariance_mallowsMeasure_six_zero 1 Hc Dc]
    dsimp only [Hc, Dc]
    rw [unifCov180R_cast, ev00]
    norm_num
  have hc01 : 180 * c01 = 805502976 * L2 + 19131876 * L3 + 2929687500 * L5 := by
    dsimp only [c01, Hfn]
    rw [hdd12_fn, mul_180_covariance_mallowsMeasure_six_zero 1 Hc Mc]
    dsimp only [Hc, Mc]
    simp only [unifCov180R_add_right, unifCov180R_mul_right, unifCov180R_cast,
      ev01_2, ev01_3, ev01_5]
    norm_num
  have hc10 : 180 * c10 = -6326261664 * L2 - 3236877972 * L3 + 12420466980 * L5 := by
    dsimp only [c10, Lfn]
    rw [hd12_fn, mul_180_covariance_mallowsMeasure_six_zero 1 Lc Dc]
    dsimp only [Lc, Dc]
    simp only [unifCov180R_add_left, unifCov180R_mul_left, unifCov180R_cast,
      ev10_2, ev10_3, ev10_5]
    norm_num
    ring
  have hc11 : 180 * c11 =
      6980042752 * L2 ^ 2 - 856521312 * (L2 * L3) - 10302528680 * (L2 * L5) +
        95659380 * L3 ^ 2 - 2936064792 * (L3 * L5) + 12695312500 * L5 ^ 2 := by
    dsimp only [c11, Lfn]
    rw [hdd12_fn, mul_180_covariance_mallowsMeasure_six_zero 1 Lc Mc]
    dsimp only [Lc, Mc]
    simp only [unifCov180R_add_left, unifCov180R_add_right, unifCov180R_mul_left,
      unifCov180R_mul_right, unifCov180R_cast,
      ev22, ev23, ev25, ev32, ev33, ev35, ev52, ev53, ev55]
    norm_num
    ring
  have hdet_neg : c00 * c11 - c01 * c10 < 0 := by
    have hscale : 180 ^ 2 * (c00 * c11 - c01 * c10) =
        (180 * c00) * (180 * c11) - (180 * c01) * (180 * c10) := by ring
    have hq1 : (2 * L3 - 3 * L2) * (5 * L3 - 8 * L2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have hq2 : (4 * L5 - 9 * L2) * (3 * L5 - 7 * L2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have hq3 : 0 ≤ (2 * L3 - 3 * L2) * (4 * L5 - 9 * L2) :=
      mul_nonneg (by linarith) (by linarith)
    have h180_neg : 180 ^ 2 * (c00 * c11 - c01 * c10) < 0 := by
      rw [hscale, hc00, hc01, hc10, hc11]
      nlinarith [sq_pos_of_pos hL2_pos]
    nlinarith
  let aseq : ℕ → ℝ := fun m ↦ ((m : ℝ) + 2)⁻¹
  have haseq_tend : Tendsto aseq atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine h.congr fun m ↦ ?_
    dsimp only [Function.comp_apply, aseq]
    push_cast
    rw [one_div]
    congr 1
    ring
  have haseq_pos : ∀ m : ℕ, 0 < aseq m := fun m ↦
    inv_pos.mpr (by positivity : (0 : ℝ) < (m : ℝ) + 2)
  have haseq_lt_one : ∀ m : ℕ, aseq m < 1 := fun m ↦
    inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hmeas_zero : ∀ α₀ : ℝ, mallowsMeasure 6 α₀ 0 1 = mallowsMeasure 6 1 0 1 := fun α₀ ↦ by
    refine Measure.ext_of_singleton fun π ↦ ?_
    simp [mallowsPMF_apply, mallowsWeight_def, mallowsPartition_def]
  have hd_tend : ∀ π : Equiv.Perm (Fin 6),
      Tendsto (fun m ↦ mallowsDist (aseq m) π 1) atTop (𝓝 (Hfn π)) := fun π ↦ by
    simp only [mallowsDist_def, Hfn, Equiv.Perm.one_apply]
    refine tendsto_sum_finset Finset.univ fun i _ ↦ ?_
    by_cases hia : π i = i
    · simp only [hia, Hc, hZ6, ↓reduceIte, Int.cast_zero]
      exact tendsto_const_nhds.congr' (Eventually.of_forall fun m ↦
        (mallowsCoordDist_self (haseq_pos m) i).symm)
    · have hpos : 0 < coordAbsDiff (π i) i := (coordAbsDiff_pos_iff (π i) i).mpr hia
      have hii : i ≠ π i := Ne.symm hia
      simp only [Hc, hZ6, hii, ↓reduceIte, Int.cast_one, mallowsCoordDist_def]
      simpa only [Function.comp_def, Real.rpow_zero] using
        ((Real.hasStrictDerivAt_const_rpow hpos 0).hasDerivAt.continuousAt.tendsto).comp haseq_tend
  have hdd_tend : ∀ π : Equiv.Perm (Fin 6),
      Tendsto (fun m ↦ mallowsDerivDist (aseq m) π 1) atTop (𝓝 (Lfn π)) := fun π ↦ by
    simp only [mallowsDerivDist_def, Lfn, ← hLc_eq, Equiv.Perm.one_apply]
    refine tendsto_sum_finset Finset.univ fun i _ ↦ ?_
    exact ((hasStrictDerivAt_mallowsDerivCoordDist 0 (π i) i).hasDerivAt.continuousAt.tendsto).comp
      haseq_tend
  have hcov_tend : ∀ (u : ℕ → Equiv.Perm (Fin 6) → ℝ) (u₀ v : Equiv.Perm (Fin 6) → ℝ),
      (∀ π, Tendsto (fun m ↦ u m π) atTop (𝓝 (u₀ π))) →
      Tendsto (fun m ↦ ProbabilityTheory.covariance (u m) v (mallowsMeasure 6 (aseq m) 0 1))
        atTop (𝓝 (ProbabilityTheory.covariance u₀ v (mallowsMeasure 6 1 0 1))) := by
    intro u u₀ v hu
    simp_rw [hmeas_zero, covariance_perm_eq_sub, integral_mallowsMeasure]
    exact ((tendsto_sum_finset Finset.univ fun π _ ↦
      ((hu π).mul tendsto_const_nhds).const_mul _).sub
      ((tendsto_sum_finset Finset.univ fun π _ ↦ (hu π).const_mul _).mul tendsto_const_nhds))
  have hdet_tend : Tendsto (fun m ↦ (mallowsAuxCrossCov 6 12 (aseq m) 0).det)
      atTop (𝓝 (c00 * c11 - c01 * c10)) := by
    simp_rw [mallowsAuxCrossCov_def, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact ((hcov_tend _ _ _ hd_tend).mul (hcov_tend _ _ _ hdd_tend)).sub
      ((hcov_tend _ _ _ hd_tend).mul (hcov_tend _ _ _ hdd_tend))
  obtain ⟨m, hm⟩ := (hdet_tend.eventually (gt_mem_nhds hdet_neg)).exists
  exact ⟨aseq m, haseq_pos m, haseq_lt_one m, hm⟩

/-- Classification of low-distance permutations on `Fin 6` for `α₀ > 0`: every
`π : Equiv.Perm (Fin 6)` is either `1`, an adjacent swap (`coordAbsDiff = 1`), a distance-2 swap
(`coordAbsDiff = 2`), or satisfies `min 4 (min (2 + 2 ^ α₀) (2 * 3 ^ α₀)) ≤ mallowsDist α₀ π 1`. -/
theorem perm_six_dist_dichotomy {α₀ : ℝ} (hα₀_pos : 0 < α₀) (π : Equiv.Perm (Fin 6)) :
    π = 1 ∨
      (∃ i j : Fin 6, i ≠ j ∧ coordAbsDiff i j = 1 ∧ π = Equiv.swap i j) ∨
      (∃ i j : Fin 6, i ≠ j ∧ coordAbsDiff i j = 2 ∧ π = Equiv.swap i j) ∨
      min 4 (min (2 + (2 : ℝ) ^ α₀) (2 * (3 : ℝ) ^ α₀)) ≤ mallowsDist α₀ π 1 := by
  let S : Finset (Fin 6) := Finset.univ.filter fun i ↦ π i ≠ i
  have hπ_mem : ∀ {i : Fin 6}, i ∈ S → π i ∈ S := fun {i} hi ↦ by
    have hne : π i ≠ i := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hne (π.injective h)⟩
  have hπ_inv_mem : ∀ {i : Fin 6}, i ∈ S → π⁻¹ i ∈ S := fun {i} hi ↦ by
    have hne : π i ≠ i := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ hne (by simpa using congrArg π h)⟩
  have hge_one : ∀ {i : Fin 6}, i ∈ S → 1 ≤ mallowsCoordDist α₀ (π i) i := fun {i} hi ↦ by
    have hne : π i ≠ i := (Finset.mem_filter.mp hi).2
    rcases coordAbsDiff_eq_zero_or_one_le (π i) i with h0 | h1
    · exact absurd ((coordAbsDiff_eq_zero_iff (π i) i).mp h0) hne
    · exact Real.one_le_rpow h1 hα₀_pos.le
  rcases eq_or_ne S.card 0 with hc0 | hc_pos
  · left
    refine Equiv.ext fun i ↦ ?_
    by_contra hne
    have hne' : π i ≠ i := hne
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne'⟩
    exact absurd (Finset.card_eq_zero.mp hc0 ▸ hiS) (Finset.notMem_empty i)
  rcases eq_or_ne S.card 1 with hc1 | hc_ne1
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc1
    have haS : a ∈ S := ha ▸ Finset.mem_singleton_self a
    have hπa : π a = a := Finset.mem_singleton.mp (ha ▸ hπ_mem haS)
    exact absurd hπa (Finset.mem_filter.mp haS).2
  rcases eq_or_ne S.card 2 with hc2 | hc_ge3
  · obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp hc2
    have haS : a ∈ S := hSab ▸ Finset.mem_insert_self a {b}
    have hbS : b ∈ S := hSab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
    have hπa_mem : π a ∈ ({a, b} : Finset (Fin 6)) := hSab ▸ hπ_mem haS
    have hπa : π a = b := by
      rcases Finset.mem_insert.mp hπa_mem with h | h
      · exact absurd h (Finset.mem_filter.mp haS).2
      · exact Finset.mem_singleton.mp h
    have hπb_mem : π b ∈ ({a, b} : Finset (Fin 6)) := hSab ▸ hπ_mem hbS
    have hπb : π b = a := by
      rcases Finset.mem_insert.mp hπb_mem with h | h
      · exact h
      · exact absurd (Finset.mem_singleton.mp h) (Finset.mem_filter.mp hbS).2
    have hswap : π = Equiv.swap a b := by
      ext k
      by_cases hka : k = a
      · rw [hka, hπa, Equiv.swap_apply_left]
      by_cases hkb : k = b
      · rw [hkb, hπb, Equiv.swap_apply_right]
      have hk_not : k ∉ S := by simp [hSab, hka, hkb]
      have hk_fix : π k = k := by
        by_contra hne
        exact hk_not (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
      rw [hk_fix, Equiv.swap_apply_of_ne_of_ne hka hkb]
    by_cases hd1 : coordAbsDiff a b = 1
    · exact Or.inr (Or.inl ⟨a, b, hab, hd1, hswap⟩)
    by_cases hd2 : coordAbsDiff a b = 2
    · exact Or.inr (Or.inr (Or.inl ⟨a, b, hab, hd2, hswap⟩))
    right; right; right
    have hd3 : 3 ≤ coordAbsDiff a b := by
      revert hab hd1 hd2
      fin_cases a <;> fin_cases b <;> norm_num [coordAbsDiff_def]
    rw [hswap, mallowsDist_swap_one hα₀_pos hab]
    have hrpow : (3 : ℝ) ^ α₀ ≤ (coordAbsDiff a b) ^ α₀ :=
      Real.rpow_le_rpow (by norm_num) hd3 hα₀_pos.le
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (by linarith))
  · right; right; right
    have hcard3 : 3 ≤ S.card := by omega
    by_cases hex2 : ∃ i₀ ∈ S, 2 ≤ coordAbsDiff (π i₀) i₀
    · obtain ⟨i₀, hi₀S, hi₀_ge⟩ := hex2
      have hcard_er : 2 ≤ (S.erase i₀).card := by
        rw [Finset.card_erase_of_mem hi₀S]; omega
      obtain ⟨i₁, hi₁_er, i₂, hi₂_er, hi₁₂⟩ :=
        Finset.one_lt_card.mp (by omega : 1 < (S.erase i₀).card)
      have hi₁S : i₁ ∈ S := Finset.mem_of_mem_erase hi₁_er
      have hi₂S : i₂ ∈ S := Finset.mem_of_mem_erase hi₂_er
      have hi₀₁ : i₀ ≠ i₁ := (Finset.mem_erase.mp hi₁_er).1.symm
      have hi₀₂ : i₀ ≠ i₂ := (Finset.mem_erase.mp hi₂_er).1.symm
      let T : Finset (Fin 6) := {i₀, i₁, i₂}
      have hT_sum : ∑ i ∈ T, mallowsCoordDist α₀ (π i) i =
          mallowsCoordDist α₀ (π i₀) i₀ + mallowsCoordDist α₀ (π i₁) i₁ +
            mallowsCoordDist α₀ (π i₂) i₂ := by
        simp [T, hi₀₁, hi₀₂, hi₁₂, add_assoc]
      have h0 : (2 : ℝ) ^ α₀ ≤ mallowsCoordDist α₀ (π i₀) i₀ :=
        Real.rpow_le_rpow zero_le_two hi₀_ge hα₀_pos.le
      have hsum_le : ∑ i ∈ T, mallowsCoordDist α₀ (π i) i ≤ mallowsDist α₀ π 1 := by
        rw [mallowsDist_def]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
          fun i _ _ ↦ mallowsCoordDist_nonneg α₀ (π i) i
      have hge : 2 + (2 : ℝ) ^ α₀ ≤ mallowsDist α₀ π 1 := by
        linarith [hT_sum, h0, hge_one hi₁S, hge_one hi₂S, hsum_le]
      exact (min_le_right _ _).trans ((min_le_left _ _).trans hge)
    · push Not at hex2
      have hadj_pair : ∀ a b : Fin 6, a ≠ b → coordAbsDiff a b < 2 → coordAbsDiff a b = 1 := by
        intro a b
        fin_cases a <;> fin_cases b <;> norm_num [coordAbsDiff_def]
      have hadj : ∀ i ∈ S, coordAbsDiff (π i) i = 1 := fun i hiS ↦
        hadj_pair (π i) i (Finset.mem_filter.mp hiS).2 (hex2 i hiS)
      have hcard_ne3 : S.card ≠ 3 := by
        intro hc3
        have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
        let m : Fin 6 := S.min' hS_ne
        have hmS : m ∈ S := Finset.min'_mem S hS_ne
        have hπm_ge : m ≤ π m := Finset.min'_le S (π m) (hπ_mem hmS)
        have hinv_ge : m ≤ π⁻¹ m := Finset.min'_le S (π⁻¹ m) (hπ_inv_mem hmS)
        have hd_m : coordAbsDiff (π m) m = 1 := hadj m hmS
        have hd_inv : coordAbsDiff m (π⁻¹ m) = 1 := by
          simpa using hadj (π⁻¹ m) (hπ_inv_mem hmS)
        have hval1 : ((π m).val : ℝ) - (m.val : ℝ) = 1 := by
          rw [coordAbsDiff_def, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hπm_ge))] at hd_m
          exact hd_m
        have hval2 : ((π⁻¹ m).val : ℝ) - (m.val : ℝ) = 1 := by
          rw [coordAbsDiff_comm, coordAbsDiff_def,
            abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hinv_ge))] at hd_inv
          exact hd_inv
        have heq_inv : π m = π⁻¹ m := by
          apply Fin.ext
          exact_mod_cast (by linarith : ((π m).val : ℝ) = ((π⁻¹ m).val : ℝ))
        have hππm : π (π m) = m := by
          simpa using congrArg π heq_inv
        have hcard_rem : ((S.erase m).erase (π m)).card = 1 := by
          have hπm_er : π m ∈ S.erase m :=
            Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hmS).2, hπ_mem hmS⟩
          rw [Finset.card_erase_of_mem hπm_er, Finset.card_erase_of_mem hmS, hc3]
        obtain ⟨c, hc_rem⟩ := Finset.card_eq_one.mp hcard_rem
        have hc_mem : c ∈ (S.erase m).erase (π m) := hc_rem ▸ Finset.mem_singleton_self c
        have hc_ne_πm : c ≠ π m := (Finset.mem_erase.mp hc_mem).1
        have hc_ne_m : c ≠ m := (Finset.mem_erase.mp (Finset.mem_erase.mp hc_mem).2).1
        have hcS : c ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc_mem)
        have hπc_ne_πm : π c ≠ π m := fun h ↦ hc_ne_m (π.injective h)
        have hπc_ne_m : π c ≠ m := fun h ↦ hc_ne_πm (π.injective (h.trans hππm.symm))
        have hπc_rem : π c ∈ (S.erase m).erase (π m) :=
          Finset.mem_erase.mpr ⟨hπc_ne_πm, Finset.mem_erase.mpr ⟨hπc_ne_m, hπ_mem hcS⟩⟩
        have hπc_eq : π c = c := Finset.mem_singleton.mp (hc_rem ▸ hπc_rem)
        exact (Finset.mem_filter.mp hcS).2 hπc_eq
      have hcard4 : 4 ≤ S.card := by omega
      have hsum_S : (4 : ℝ) ≤ mallowsDist α₀ π 1 := by
        calc
          (4 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hcard4
          _ = ∑ _i ∈ S, (1 : ℝ) := by simp
          _ ≤ ∑ i ∈ S, mallowsCoordDist α₀ (π i) i := Finset.sum_le_sum fun i hi ↦ hge_one hi
          _ ≤ mallowsDist α₀ π 1 := by
                rw [mallowsDist_def]
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
                  fun i _ _ ↦ mallowsCoordDist_nonneg α₀ (π i) i
      exact (min_le_left _ _).trans hsum_S

end Papers.arxiv_2507_08108

end
