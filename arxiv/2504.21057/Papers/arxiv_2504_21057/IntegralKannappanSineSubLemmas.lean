module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajebbar Omar, Elqorachi Elhoucien, Jafar
   Ahmed, "Integral Kannappan-Sine subtraction and addition law on semigroups", arXiv:2504.21057
   (v1), https://arxiv.org/abs/2504.21057. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_21057.KannappanMultiplicative

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Auxiliary Lemmas for the Integral Kannappan–Sine Subtraction Law

This module formalizes Lemma 3.2, Remark 3.3, Lemma 3.4, and
Lemma 3.5 from Section 3 of Ajebbar, Elqorachi, and Jafar (`arXiv:2504.21057v1`).

## Main declarations

- `Papers.arxiv_2504_21057.lemma_3_3`: vanishing of `\int_S f(t) \, d\mu(t)` for linearly
  independent solutions `(f, g)` of Eq. `1.7` (Lemma 3.2).
- `Papers.arxiv_2504_21057.remark_3_2`: vanishing of `\int_S f(t) \, d\mu(t)` on any monoid
  (Remark 3.3).
- `Papers.arxiv_2504_21057.lemma_3_4`: key bilinear relation connecting `(f, g)` to the
  classical sine subtraction law (Lemma 3.4).
- `Papers.arxiv_2504_21057.lemma_3_5`: non-vanishing of `\int_S g(s) \, d\mu(s)` and
  non-simultaneous vanishing of the double integrals of `g(\sigma(s)k)` and `f(\sigma(s)k)`
  (Lemma 3.5).

## Source correspondence

- Section 3, Lemma 3.2, Remark 3.3, Lemma 3.4, and
  Lemma 3.5, `integral_kannappan-sine.tex`
  (lines 194–294).
-/

public section

namespace Papers.arxiv_2504_21057

section Section3Lemmas

variable {S : Type*} [Semigroup S]

private theorem lemma_3_3_master_eq {σ : S ≃* S} (hσ : Function.Involutive σ) {μ : S →₀ ℂ}
    {f g : S → ℂ} (hfg : IsIntegralKannappanSineSub σ μ f g) (x y : S) :
    discreteIntegral μ f * (discreteIntegral μ (fun k ↦ g (x * σ y * k)) + g x * g y) =
      f x * (-discreteIntegral μ (fun k ↦ discreteIntegral μ (fun t ↦ g (y * σ k * t))) +
        g y * discreteIntegral μ g) := by
  have h1 :
      discreteIntegral μ (fun s ↦ discreteIntegral μ (fun k ↦
        discreteIntegral μ (fun t ↦ f (x * σ (y * σ s * k) * t)))) =
        f x * discreteIntegral μ (fun s ↦ discreteIntegral μ (fun k ↦ g (y * σ s * k))) -
          g x * (f y * discreteIntegral μ g - discreteIntegral μ f * g y) := by
    have hinner1 : ∀ s k : S,
        discreteIntegral μ (fun t ↦ f (x * σ (y * σ s * k) * t)) =
          f x * g (y * σ s * k) - f (y * σ s * k) * g x :=
      fun s k ↦ hfg x (y * σ s * k)
    have hinner2 : ∀ s : S,
        discreteIntegral μ (fun k ↦ f (y * σ s * k)) = f y * g s - f s * g y :=
      fun s ↦ hfg y s
    simp_rw [hinner1, discreteIntegral_sub_fun, discreteIntegral_const_mul,
      discreteIntegral_mul_const, hinner2, discreteIntegral_sub_fun,
      discreteIntegral_const_mul, discreteIntegral_mul_const]
    ring
  have h2 :
      discreteIntegral μ (fun s ↦ discreteIntegral μ (fun k ↦
        discreteIntegral μ (fun t ↦ f (x * σ (y * σ s * k) * t)))) =
        (f x * g y - f y * g x) * discreteIntegral μ g -
          discreteIntegral μ f * discreteIntegral μ (fun k ↦ g (x * σ y * k)) := by
    have hinner1 : ∀ s k : S,
        discreteIntegral μ (fun t ↦ f (x * σ (y * σ s * k) * t)) =
          f (x * σ (y * σ s)) * g k - f k * g (x * σ (y * σ s)) := by
      intro s k
      have heq : (fun t ↦ f (x * σ (y * σ s * k) * t)) =
          (fun t ↦ f (x * σ (y * σ s) * σ k * t)) := by
        funext t
        rw [map_mul, mul_assoc x (σ (y * σ s))]
      rw [heq]
      exact hfg (x * σ (y * σ s)) k
    have hinner2 : ∀ s : S, x * σ (y * σ s) = x * σ y * s := by
      intro s
      rw [map_mul, hσ s, mul_assoc x (σ y)]
    simp_rw [hinner1, discreteIntegral_sub_fun, discreteIntegral_const_mul,
      discreteIntegral_mul_const, hinner2]
    simp_rw [discreteIntegral_const_mul]
    rw [hfg x y]
  have heq := h1.symm.trans h2
  linear_combination heq

private theorem lemma_3_3_triple_g_zero {σ : S ≃* S} (hσ : Function.Involutive σ) {μ : S →₀ ℂ}
    {f g : S → ℂ} (hfg : IsIntegralKannappanSineSub σ μ f g) (hf_int : discreteIntegral μ f ≠ 0) :
    discreteIntegral μ (fun s ↦ discreteIntegral μ (fun r ↦
      discreteIntegral μ (fun k ↦ g (s * σ r * k)))) = 0 := by
  have hsum :
      discreteIntegral μ (fun s ↦ discreteIntegral μ (fun r ↦
        discreteIntegral μ f * (discreteIntegral μ (fun k ↦ g (s * σ r * k)) + g s * g r))) =
      discreteIntegral μ (fun s ↦ discreteIntegral μ (fun r ↦
        f s * (-discreteIntegral μ (fun k ↦ discreteIntegral μ (fun t ↦ g (r * σ k * t))) +
          g r * discreteIntegral μ g))) := by
    refine congr_arg (discreteIntegral μ) (funext fun s ↦ congr_arg (discreteIntegral μ) ?_)
    exact funext fun r ↦ lemma_3_3_master_eq hσ hfg s r
  simp_rw [discreteIntegral_const_mul, discreteIntegral_add_fun, discreteIntegral_neg_fun,
    discreteIntegral_const_mul] at hsum
  simp_rw [discreteIntegral_mul_const] at hsum
  set Tg : ℂ := discreteIntegral μ (fun s ↦ discreteIntegral μ (fun r ↦
    discreteIntegral μ (fun k ↦ g (s * σ r * k))))
  have h0 : discreteIntegral μ f * (2 * Tg) = 0 := by
    linear_combination hsum
  have h2Tg := (mul_eq_zero.mp h0).resolve_left hf_int
  exact (mul_eq_zero.mp h2Tg).resolve_left (by norm_num)

private theorem lemma_3_3_triple_f_zero {σ : S ≃* S} {μ : S →₀ ℂ}
    {f g : S → ℂ} (hfg : IsIntegralKannappanSineSub σ μ f g) :
    discreteIntegral μ (fun k ↦ discreteIntegral μ (fun s ↦
      discreteIntegral μ (fun t ↦ f (k * σ s * t)))) = 0 := by
  have hinner : ∀ k s : S,
      discreteIntegral μ (fun t ↦ f (k * σ s * t)) = f k * g s - f s * g k :=
    fun k s ↦ hfg k s
  simp_rw [hinner, discreteIntegral_sub_fun, discreteIntegral_const_mul,
    discreteIntegral_mul_const]
  simp_rw [discreteIntegral_const_mul]
  ring

/-- Lemma 3.2: If `f, g : S → ℂ` solve Eq. `1.7` and are linearly independent,
then `\int_S f(t) \, d\mu(t) = 0`. -/
theorem lemma_3_3 {σ : S ≃* S} (hσ : Function.Involutive σ) {μ : S →₀ ℂ}
    {f g : S → ℂ} (hfg : IsIntegralKannappanSineSub σ μ f g)
    (hind : LinearIndependent ℂ ![f, g]) :
    discreteIntegral μ f = 0 := by
  by_contra hf_int
  set If : ℂ := discreteIntegral μ f
  set Ig : ℂ := discreteIntegral μ g
  let h : S → ℂ := fun y ↦
    (-discreteIntegral μ (fun k ↦ discreteIntegral μ (fun t ↦ g (y * σ k * t))) + g y * Ig) / If
  have hn4 : ∀ x y : S, discreteIntegral μ (fun t ↦ g (x * σ y * t)) = f x * h y - g x * g y := by
    intro x y
    have hm : If * (discreteIntegral μ (fun t ↦ g (x * σ y * t)) + g x * g y) =
        f x * (-discreteIntegral μ (fun k ↦ discreteIntegral μ (fun t ↦ g (y * σ k * t))) +
          g y * Ig) :=
      lemma_3_3_master_eq hσ hfg x y
    dsimp [h]
    field_simp [hf_int]
    linear_combination hm
  set β : ℂ := 2 * Ig / If
  have hh_lin : ∀ y : S, h y = -(β ^ 2 / 4) * f y + β * g y := by
    have hh_raw : ∀ y : S, h y = (-discreteIntegral μ h / If) * f y + β * g y := by
      intro y
      have hinner : ∀ k : S,
          discreteIntegral μ (fun t ↦ g (y * σ k * t)) = f y * h k - g y * g k :=
        fun k ↦ hn4 y k
      have hy : h y * If = -discreteIntegral μ h * f y + 2 * Ig * g y := by
        dsimp [h]
        rw [div_mul_cancel₀ _ hf_int]
        simp_rw [hinner, discreteIntegral_sub_fun, discreteIntegral_const_mul]
        ring
      dsimp [β]
      field_simp [hf_int]
      linear_combination hy
    set α : ℂ := -discreteIntegral μ h / If
    have hint_h : discreteIntegral μ h = α * If + β * Ig := by
      have heq : discreteIntegral μ h = discreteIntegral μ (fun y ↦ α * f y + β * g y) :=
        congr_arg (discreteIntegral μ) (funext hh_raw)
      rw [heq, discreteIntegral_add_fun, discreteIntegral_const_mul, discreteIntegral_const_mul]
    have hα_val : α = -(β ^ 2 / 4) := by
      have h1 : α * If = -discreteIntegral μ h := by
        dsimp [α]; rw [div_mul_cancel₀ _ hf_int]
      have h2 : β * If = 2 * Ig := by
        dsimp [β]; rw [div_mul_cancel₀ _ hf_int]
      have h3 : If ^ 2 * (4 * α + β ^ 2) = 0 := by
        linear_combination 2 * If * (h1 - hint_h) + β * If * h2
      have h4 := (mul_eq_zero.mp h3).resolve_left (pow_ne_zero 2 hf_int)
      linear_combination h4 / 4
    intro y
    rw [hh_raw y, hα_val]
  let ψ : S → ℂ := fun x ↦ g x - (β / 2) * f x
  have hψ_mul : IsIntegralKannappanMul σ μ (fun x ↦ -ψ x) := by
    intro x y
    have heq : (fun t ↦ -ψ (x * σ y * t)) =
        (fun t ↦ -(g (x * σ y * t) - (β / 2) * f (x * σ y * t))) := rfl
    rw [heq, discreteIntegral_neg_fun, discreteIntegral_sub_fun, discreteIntegral_const_mul,
      hn4 x y, hh_lin y, hfg x y]
    dsimp [ψ]
    ring
  have hnegψ_ne : (fun x ↦ -ψ x) ≠ 0 := by
    intro h0
    have hg_eq : g = (β / 2) • f := funext fun x ↦ by
      have hx := congr_fun h0 x
      dsimp [ψ] at hx
      simp only [Pi.smul_apply, smul_eq_mul] at hx ⊢
      linear_combination -hx
    exact not_linearIndependent_pair_iff.mpr (Or.inr ⟨β / 2, hg_eq⟩) hind
  obtain ⟨χ, hχ_exp, hχ_inv, hχ_int_ne, hnegψ_eq⟩ :=
    proposition_3_1_b_ne_zero hσ hψ_mul hnegψ_ne
  have hψ_eq : ∀ x : S, ψ x = -discreteIntegral μ χ * χ x := by
    intro x
    have hx := congr_fun hnegψ_eq x
    linear_combination -hx
  have hTψ0 :
      discreteIntegral μ (fun k ↦ discreteIntegral μ (fun s ↦
        discreteIntegral μ (fun t ↦ ψ (k * σ s * t)))) = 0 := by
    have heq : (fun k ↦ discreteIntegral μ (fun s ↦
        discreteIntegral μ (fun t ↦ ψ (k * σ s * t)))) =
        fun k ↦ discreteIntegral μ (fun s ↦ discreteIntegral μ (fun t ↦ g (k * σ s * t))) -
          (β / 2) * discreteIntegral μ (fun s ↦ discreteIntegral μ (fun t ↦ f (k * σ s * t))) := by
      funext k
      simp_rw [show ∀ s t : S, ψ (k * σ s * t) = g (k * σ s * t) - (β / 2) * f (k * σ s * t)
        from fun _ _ ↦ rfl, discreteIntegral_sub_fun, discreteIntegral_const_mul]
    rw [heq, discreteIntegral_sub_fun, discreteIntegral_const_mul,
      lemma_3_3_triple_g_zero hσ hfg hf_int, lemma_3_3_triple_f_zero hfg]
    ring
  have hTψ_chi :
      discreteIntegral μ (fun k ↦ discreteIntegral μ (fun s ↦
        discreteIntegral μ (fun t ↦ ψ (k * σ s * t)))) = -(discreteIntegral μ χ) ^ 4 := by
    have heq : (fun k ↦ discreteIntegral μ (fun s ↦
        discreteIntegral μ (fun t ↦ ψ (k * σ s * t)))) =
        fun k ↦ (-discreteIntegral μ χ * χ k) *
          (discreteIntegral μ χ * discreteIntegral μ χ) := by
      funext k
      have h1 : ∀ s : S,
          discreteIntegral μ (fun t ↦ ψ (k * σ s * t)) =
            (-discreteIntegral μ χ * χ k * χ s) * discreteIntegral μ χ := by
        intro s
        have hσs : χ (σ s) = χ s := congr_fun hχ_inv s
        have h2 : (fun t ↦ ψ (k * σ s * t)) =
            fun t ↦ (-discreteIntegral μ χ * χ k * χ s) * χ t := by
          funext t
          rw [hψ_eq, hχ_exp.1, hχ_exp.1, hσs]
          ring
        rw [h2, discreteIntegral_const_mul]
      simp_rw [h1, discreteIntegral_mul_const, discreteIntegral_const_mul]
      ring
    rw [heq, discreteIntegral_mul_const, discreteIntegral_const_mul]
    ring
  rw [hTψ_chi] at hTψ0
  have hpow : (discreteIntegral μ χ) ^ 4 = 0 := by linear_combination -hTψ0
  exact pow_ne_zero 4 hχ_int_ne hpow

/-- Remark 3.3: On any monoid `S`, every solution `(f, g)` of Eq. `1.7` satisfies
`\int_S f(t) \, d\mu(t) = 0`. -/
theorem remark_3_2 {M : Type*} [Monoid M] {σ : M ≃* M} {μ : M →₀ ℂ}
    {f g : M → ℂ} (hfg : IsIntegralKannappanSineSub σ μ f g) :
    discreteIntegral μ f = 0 := by
  have h := hfg 1 1
  simpa using h

/-- Lemma 3.4: Bilinear relation for linearly independent solutions `(f, g)` of
Eq. `1.7` on a semigroup `S` with involutive automorphism `\sigma`. -/
theorem lemma_3_4 {σ : S ≃* S} (hσ : Function.Involutive σ) {μ : S →₀ ℂ}
    {f g : S → ℂ} (hfg : IsIntegralKannappanSineSub σ μ f g)
    (hind : LinearIndependent ℂ ![f, g]) (x y : S) :
    f (x * σ y) * discreteIntegral μ (fun s ↦ discreteIntegral μ (fun k ↦ g (σ s * k))) =
      (f x * g y - f y * g x) * discreteIntegral μ g +
        g (x * σ y) * discreteIntegral μ (fun s ↦ discreteIntegral μ (fun k ↦ f (σ s * k))) := by
  have hf0 := lemma_3_3 hσ hfg hind
  have h1 :
      discreteIntegral μ (fun k ↦ discreteIntegral μ (fun s ↦
        discreteIntegral μ (fun t ↦ f (x * σ (y * σ k) * σ s * t)))) =
        (f x * g y - f y * g x) * discreteIntegral μ g := by
    have hinner : ∀ k s : S,
        discreteIntegral μ (fun t ↦ f (x * σ (y * σ k) * σ s * t)) =
          f (x * σ y * k) * g s - f s * g (x * σ y * k) := by
      intro k s
      have heq : x * σ (y * σ k) = x * σ y * k := by
        rw [map_mul, hσ k, mul_assoc x (σ y)]
      rw [heq]
      exact hfg (x * σ y * k) s
    simp_rw [hinner, discreteIntegral_sub_fun, discreteIntegral_const_mul,
      discreteIntegral_mul_const, hf0]
    simp_rw [zero_mul, discreteIntegral_zero_fun, sub_zero]
    rw [hfg x y]
  have h2 :
      discreteIntegral μ (fun k ↦ discreteIntegral μ (fun s ↦
        discreteIntegral μ (fun t ↦ f (x * σ (y * σ k) * σ s * t)))) =
        f (x * σ y) * discreteIntegral μ (fun k ↦ discreteIntegral μ (fun s ↦ g (σ k * s))) -
          g (x * σ y) * discreteIntegral μ (fun k ↦ discreteIntegral μ (fun s ↦ f (σ k * s))) := by
    have hinner : ∀ k s : S,
        discreteIntegral μ (fun t ↦ f (x * σ (y * σ k) * σ s * t)) =
          f (x * σ y) * g (σ k * s) - f (σ k * s) * g (x * σ y) := by
      intro k s
      have heq : (fun t ↦ f (x * σ (y * σ k) * σ s * t)) =
          (fun t ↦ f (x * σ y * σ (σ k * s) * t)) := by
        funext t
        rw [map_mul, map_mul, hσ k, ← mul_assoc (x * σ y) k (σ s), mul_assoc x (σ y) k]
      rw [heq]
      exact hfg (x * σ y) (σ k * s)
    simp_rw [hinner, discreteIntegral_sub_fun, discreteIntegral_const_mul,
      discreteIntegral_mul_const]
    ring
  have heq := h1.symm.trans h2
  linear_combination -heq

/-- Lemma 3.5: For linearly independent solutions `(f, g)` of Eq. `1.7`,
`\int_S g(s) \, d\mu(s) \neq 0`, and if `\int_S \int_S g(\sigma(s)k) \, d\mu(k) \, d\mu(s) = 0`
then `\int_S \int_S f(\sigma(s)k) \, d\mu(k) \, d\mu(s) \neq 0`. -/
theorem lemma_3_5 {σ : S ≃* S} (hσ : Function.Involutive σ) {μ : S →₀ ℂ}
    {f g : S → ℂ} (hfg : IsIntegralKannappanSineSub σ μ f g)
    (hind : LinearIndependent ℂ ![f, g]) :
    discreteIntegral μ g ≠ 0 ∧
      (discreteIntegral μ (fun s ↦ discreteIntegral μ (fun k ↦ g (σ s * k))) = 0 →
        discreteIntegral μ (fun s ↦ discreteIntegral μ (fun k ↦ f (σ s * k))) ≠ 0) := by
  have hg_ne : discreteIntegral μ g ≠ 0 := by
    intro hg0
    have hf0 := lemma_3_3 hσ hfg hind
    have hlin : ∀ x y : S,
        discreteIntegral μ (fun k ↦ g (y * k)) * f x +
          (-discreteIntegral μ (fun k ↦ f (y * k))) * g x = 0 := by
      intro x y
      have h1 :
          discreteIntegral μ (fun k ↦ discreteIntegral μ (fun t ↦ f (x * σ (y * k) * t))) =
            f x * discreteIntegral μ (fun k ↦ g (y * k)) -
              g x * discreteIntegral μ (fun k ↦ f (y * k)) := by
        have hinner : ∀ k : S,
            discreteIntegral μ (fun t ↦ f (x * σ (y * k) * t)) =
              f x * g (y * k) - f (y * k) * g x :=
          fun k ↦ hfg x (y * k)
        simp_rw [hinner, discreteIntegral_sub_fun, discreteIntegral_const_mul,
          discreteIntegral_mul_const]
        ring
      have h2 :
          discreteIntegral μ (fun k ↦ discreteIntegral μ (fun t ↦ f (x * σ (y * k) * t))) = 0 := by
        have hinner : ∀ k : S,
            discreteIntegral μ (fun t ↦ f (x * σ (y * k) * t)) =
              f (x * σ y) * g k - f k * g (x * σ y) := by
          intro k
          have heq : (fun t ↦ f (x * σ (y * k) * t)) = (fun t ↦ f (x * σ y * σ k * t)) := by
            funext t
            rw [map_mul, mul_assoc x (σ y)]
          rw [heq]
          exact hfg (x * σ y) k
        simp_rw [hinner, discreteIntegral_sub_fun, discreteIntegral_const_mul,
          discreteIntegral_mul_const, hg0, hf0]
        ring
      linear_combination h1.symm.trans h2
    have hshift0 : ∀ y : S, discreteIntegral μ (fun k ↦ f (y * k)) = 0 := by
      intro y
      have h0 := (linearIndependent_pair_pointwise_iff.mp hind _ _ fun x ↦ hlin x y).2
      exact neg_eq_zero.mp h0
    have hdet0 : ∀ x y : S, f x * g y - f y * g x = 0 := by
      intro x y
      rw [← hfg x y]
      exact hshift0 (x * σ y)
    obtain ⟨x₀, hx₀⟩ := linearIndependent_exists_left_ne_zero hind
    have hg_dep : g = (g x₀ / f x₀) • f := funext fun y ↦ by
      have h := hdet0 x₀ y
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [hx₀]
      linear_combination h
    exact not_linearIndependent_pair_iff.mpr (Or.inr ⟨g x₀ / f x₀, hg_dep⟩) hind
  refine ⟨hg_ne, fun hg2 hf2 ↦ ?_⟩
  have hdet0 : ∀ x y : S, f x * g y - f y * g x = 0 := by
    intro x y
    have h := lemma_3_4 hσ hfg hind x y
    rw [hg2, hf2, mul_zero, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_right hg_ne
  obtain ⟨x₀, hx₀⟩ := linearIndependent_exists_left_ne_zero hind
  have hg_dep : g = (g x₀ / f x₀) • f := funext fun y ↦ by
    have h := hdet0 x₀ y
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp [hx₀]
    linear_combination h
  exact not_linearIndependent_pair_iff.mpr (Or.inr ⟨g x₀ / f x₀, hg_dep⟩) hind

end Section3Lemmas

end Papers.arxiv_2504_21057
