module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Caleb Koch, Jane Lange, Carmen
   Strassle, Li-Yang Tan, "The power of quantum circuits in sampling", arXiv:2510.03645,
   https://arxiv.org/abs/2510.03645. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03645.QuantumSamplerSemantics

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Measurement Bounds, Grover L² Approximation, and Fourier Duality for the YZ Sampler

This module establishes the analytical core of the Yamakawa–Zhandry quantum sampler analysis for
arbitrary input-length parameter `ℓ`:

1. **Measurement TV bound (`tvDist_measureOut_le_norm`)**: for unit quantum states `ψ, φ` and any
   classical readout `out`, `tvDist (measureOut ψ _ out) (measureOut φ _ out) ≤ ‖ψ - φ‖`.
2. **Exact uniform expectation (`unifExpect`)**: linearity, monotonicity, Markov's inequality,
   pullback along injections, and product factorization across independent coordinates.
3. **Grover L² error (`expect_norm_sq_grover_sub_ideal`)**: over independent uniform per-block
   oracles `H`, `𝔼[‖groverState n ℓ H - idealState n ℓ H‖²] ≤ n · 2^{-B_n}`.
4. **Fourier duality & exact Stage-5 target (`eval_yzStage2_idealState`,
   `eval_yzStage5_idealPreStage5`)**: exact Fourier amplitude covariance `unifExpect_hatPhi_mul`,
   double duality `sum_sign_yzDualEncode`, and the exact identity mapping `idealPreStage5` under
   Stage 5 onto the scaled uniform superposition `targetScaledState` over
   `nullCodewords (yzCode n) (O_bool ∘ yzSymEnc n)`.

## Main definitions

* `Papers.arxiv_2510_03645.unifExpect`: exact uniform expectation over a finite sample space.
* `Papers.arxiv_2510_03645.groverState`, `idealState`, `idealPreStage5`, `targetScaledState`:
  intermediate and target quantum states of the YZ sampler.
* `Papers.arxiv_2510_03645.hatPhi`, `yzFourierWeight`: Fourier-domain amplitudes and diagonal
  second-moment weights.

## Main results

* `Papers.arxiv_2510_03645.tvDist_measureOut_le_norm`: L²-to-TV bound for classical readouts.
* `Papers.arxiv_2510_03645.expect_norm_sq_grover_sub_ideal`: exact Grover L² approximation bound.
* `Papers.arxiv_2510_03645.unifExpect_hatPhi_mul`: exact Fourier-amplitude covariance identity.
* `Papers.arxiv_2510_03645.eval_yzStage2_idealState`,
  `Papers.arxiv_2510_03645.eval_yzStage5_idealPreStage5`: exact Stage 2 and Stage 5 transforms.
-/

public section

namespace Papers.arxiv_2510_03645

open Cslib Cslib.BitString Cslib.Quantum Cslib.Quantum.GateCode Cslib.Quantum.Reversible
open scoped Cslib.Probability.PMF

/-! ### 1. L²-to-TV measurement bound and uniform-expectation primitives -/

private theorem sum_mul_sq_le_sq_mul_sq {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    (∑ a : ι, u a * v a) ^ 2 ≤ (∑ a : ι, (u a) ^ 2) * (∑ a : ι, (v a) ^ 2) := by
  have h0 : (0 : ℝ) ≤ ∑ a : ι, ∑ b : ι, (u a * v b - u b * v a) ^ 2 :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
  have hexp : (∑ a : ι, ∑ b : ι, (u a * v b - u b * v a) ^ 2) =
      2 * ((∑ a : ι, (u a) ^ 2) * (∑ a : ι, (v a) ^ 2) - (∑ a : ι, u a * v a) ^ 2) := by
    have hterm : ∀ a b : ι, (u a * v b - u b * v a) ^ 2 =
        (u a) ^ 2 * (v b) ^ 2 + (u b) ^ 2 * (v a) ^ 2 - 2 * ((u a * v a) * (u b * v b)) := by
      intro a b; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    rw [← Finset.mul_sum]
    ring
  linarith

/-- Total variation distance between computational-basis measurements of two unit states is at
most their Euclidean distance. -/
theorem tvDist_measure_le_norm {ι : Type*} [Fintype ι]
    (ψ φ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    tvDist (measure ψ hψ) (measure φ hφ) ≤ ‖ψ - φ‖ := by
  rw [tvDist_eq]
  have h1 : ∀ a : ι,
      |(measure ψ hψ a).toReal - (measure φ hφ a).toReal| ≤
        ‖(ψ - φ).ofLp a‖ * (‖ψ.ofLp a‖ + ‖φ.ofLp a‖) := by
    intro a
    rw [measure_apply, measure_apply, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)]
    have hsq : ‖ψ.ofLp a‖ ^ 2 - ‖φ.ofLp a‖ ^ 2 =
        (‖ψ.ofLp a‖ - ‖φ.ofLp a‖) * (‖ψ.ofLp a‖ + ‖φ.ofLp a‖) := by ring
    rw [hsq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖ψ.ofLp a‖ + ‖φ.ofLp a‖)]
    have htri : |‖ψ.ofLp a‖ - ‖φ.ofLp a‖| ≤ ‖(ψ - φ).ofLp a‖ := by
      simpa using abs_norm_sub_norm_le (ψ.ofLp a) (φ.ofLp a)
    exact mul_le_mul_of_nonneg_right htri (by positivity)
  have hsum : (∑ a : ι, |(measure ψ hψ a).toReal - (measure φ hφ a).toReal|) ≤
      ∑ a : ι, ‖(ψ - φ).ofLp a‖ * (‖ψ.ofLp a‖ + ‖φ.ofLp a‖) :=
    Finset.sum_le_sum fun a _ => h1 a
  have hcs := sum_mul_sq_le_sq_mul_sq
    (fun a : ι => ‖(ψ - φ).ofLp a‖) (fun a : ι => ‖ψ.ofLp a‖ + ‖φ.ofLp a‖)
  have hA : ∑ a : ι, ‖(ψ - φ).ofLp a‖ ^ 2 = ‖ψ - φ‖ ^ 2 := (EuclideanSpace.norm_sq_eq _).symm
  have hB : ∑ a : ι, (‖ψ.ofLp a‖ + ‖φ.ofLp a‖) ^ 2 ≤ 4 := by
    calc ∑ a : ι, (‖ψ.ofLp a‖ + ‖φ.ofLp a‖) ^ 2
        ≤ ∑ a : ι, (2 * ‖ψ.ofLp a‖ ^ 2 + 2 * ‖φ.ofLp a‖ ^ 2) :=
          Finset.sum_le_sum fun a _ => by nlinarith [sq_nonneg (‖ψ.ofLp a‖ - ‖φ.ofLp a‖)]
      _ = 2 * (∑ a : ι, ‖ψ.ofLp a‖ ^ 2) + 2 * (∑ a : ι, ‖φ.ofLp a‖ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 2 * ‖ψ‖ ^ 2 + 2 * ‖φ‖ ^ 2 := by
          rw [← EuclideanSpace.norm_sq_eq ψ, ← EuclideanSpace.norm_sq_eq φ]
      _ = 4 := by rw [hψ, hφ]; norm_num
  have hsq_le : (∑ a : ι, ‖(ψ - φ).ofLp a‖ * (‖ψ.ofLp a‖ + ‖φ.ofLp a‖)) ^ 2 ≤
      (2 * ‖ψ - φ‖) ^ 2 := by
    calc (∑ a : ι, ‖(ψ - φ).ofLp a‖ * (‖ψ.ofLp a‖ + ‖φ.ofLp a‖)) ^ 2
        ≤ ‖ψ - φ‖ ^ 2 * 4 := by
          rw [← hA]
          exact hcs.trans (mul_le_mul_of_nonneg_left hB (by positivity))
      _ = (2 * ‖ψ - φ‖) ^ 2 := by ring
  have hle2 : (∑ a : ι, ‖(ψ - φ).ofLp a‖ * (‖ψ.ofLp a‖ + ‖φ.ofLp a‖)) ≤ 2 * ‖ψ - φ‖ := by
    have hnn1 : 0 ≤ ∑ a : ι, ‖(ψ - φ).ofLp a‖ * (‖ψ.ofLp a‖ + ‖φ.ofLp a‖) :=
      Finset.sum_nonneg fun a _ => by positivity
    have hnn2 : 0 ≤ 2 * ‖ψ - φ‖ := by positivity
    nlinarith
  linarith

/-- Total variation distance between any classical readout of two unit states is at most their
Euclidean distance. -/
theorem tvDist_measureOut_le_norm {ι β : Type*} [Fintype ι] [Fintype β]
    (ψ φ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) (out : ι → β) :
    tvDist (measureOut ψ hψ out) (measureOut φ hφ out) ≤ ‖ψ - φ‖ :=
  (Cslib.Probability.PMF.dist_map_le (measure ψ hψ) (measure φ hφ) out).trans
    (tvDist_measure_le_norm ψ φ hψ hφ)

/-- Exact uniform expectation of a real-valued function over a finite sample space `Ω`. -/
noncomputable def unifExpect {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (∑ ω : Ω, f ω) / (Fintype.card Ω : ℝ)

theorem unifExpect_eq {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) :
    unifExpect f = (∑ ω : Ω, f ω) / (Fintype.card Ω : ℝ) := by
  rfl

theorem unifExpect_const {Ω : Type*} [Fintype Ω] [Nonempty Ω] (c : ℝ) :
    unifExpect (fun _ : Ω => c) = c := by
  have hne : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [unifExpect, hne]

theorem unifExpect_add {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) :
    unifExpect (fun ω => f ω + g ω) = unifExpect f + unifExpect g := by
  simp [unifExpect, Finset.sum_add_distrib, add_div]

theorem unifExpect_sub {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) :
    unifExpect (fun ω => f ω - g ω) = unifExpect f - unifExpect g := by
  simp [unifExpect, Finset.sum_sub_distrib, sub_div]

theorem unifExpect_mul_left {Ω : Type*} [Fintype Ω] (c : ℝ) (f : Ω → ℝ) :
    unifExpect (fun ω => c * f ω) = c * unifExpect f := by
  simp [unifExpect, ← Finset.mul_sum, mul_div_assoc]

theorem unifExpect_sum {Ω ι : Type*} [Fintype Ω] (s : Finset ι) (f : ι → Ω → ℝ) :
    unifExpect (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, unifExpect (f i) := by
  rw [unifExpect_eq, Finset.sum_comm, Finset.sum_div]
  rfl

theorem unifExpect_mono {Ω : Type*} [Fintype Ω] {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    unifExpect f ≤ unifExpect g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => h ω) (Nat.cast_nonneg _)

/-- Markov's inequality for `unifProb` and `unifExpect`. -/
theorem unifProb_le_unifExpect_div {Ω : Type*} [Fintype Ω] {f : Ω → ℝ}
    (hf : ∀ ω, 0 ≤ f ω) {t : ℝ} (ht : 0 < t) [DecidablePred fun ω => t ≤ f ω] :
    unifProb (fun ω => t ≤ f ω) ≤ unifExpect f / t := by
  rw [unifProb_eq, unifExpect_eq, div_div, mul_comm (Fintype.card Ω : ℝ) t, ← div_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [le_div_iff₀ ht]
  calc ((Finset.univ.filter fun ω => t ≤ f ω).card : ℝ) * t
      = ∑ _ω ∈ Finset.univ.filter (fun ω => t ≤ f ω), t := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω => t ≤ f ω), f ω :=
          Finset.sum_le_sum fun ω hω => (Finset.mem_filter.mp hω).2
    _ ≤ ∑ ω : Ω, f ω :=
          Finset.sum_le_univ_sum_of_nonneg hf

/-- Pulling back a uniform random Boolean oracle along an injection preserves uniform
expectation. -/
theorem unifExpect_comp_injective {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {enc : ι → κ} (henc : Function.Injective enc) (g : (ι → Bool) → ℝ) :
    unifExpect (fun O : κ → Bool => g (O ∘ enc)) = unifExpect g := by
  classical
  let R := {k : κ // ∀ i : ι, enc i ≠ k}
  let e : (κ → Bool) ≃ (ι → Bool) × (R → Bool) :=
    { toFun := fun O => (O ∘ enc, fun r => O r.1)
      invFun := fun p k =>
        if h : ∃ i : ι, enc i = k then p.1 (Classical.choose h)
        else p.2 ⟨k, fun i hi => h ⟨i, hi⟩⟩
      left_inv := fun O => funext fun k => by
        by_cases h : ∃ i : ι, enc i = k
        · simp only [dite_eq_left h]
          exact congrArg O (Classical.choose_spec h)
        · simp only [dite_eq_right h]
      right_inv := fun p => Prod.ext
        (funext fun i => by
          have hex : ∃ j : ι, enc j = enc i := ⟨i, rfl⟩
          simp only [Function.comp_apply, dite_eq_left hex]
          exact congrArg p.1 (henc (Classical.choose_spec hex)))
        (funext fun r => by
          have hno : ¬∃ i : ι, enc i = r.1 := fun ⟨i, hi⟩ => r.2 i hi
          simp only [dite_eq_right hno]
          exact congrArg p.2 (Subtype.ext rfl)) }
  rw [unifExpect_eq, unifExpect_eq, ← e.symm.sum_comp, Fintype.card_congr e, Fintype.card_prod,
    Nat.cast_mul, Fintype.sum_prod_type]
  have hinner : ∀ H : ι → Bool, (∑ _r : R → Bool, g (e.symm (H, _r) ∘ enc)) =
      (Fintype.card (R → Bool) : ℝ) * g H := by
    intro H
    have hcomp : ∀ r : R → Bool, e.symm (H, r) ∘ enc = H := fun r =>
      congrArg Prod.fst (e.apply_symm_apply (H, r))
    simp_rw [hcomp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp_rw [hinner, ← Finset.mul_sum]
  have hR_ne : (Fintype.card (R → Bool) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mul_comm (Fintype.card (ι → Bool) : ℝ), mul_div_mul_left _ _ hR_ne]

/-- Expectation of a product of functions on independent coordinates equals the product of
expectations. -/
theorem unifExpect_prod {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (g : Fin n → (α → Bool) → ℝ) :
    unifExpect (fun H : Fin n → α → Bool => ∏ i : Fin n, g i (H i)) =
      ∏ i : Fin n, unifExpect (g i) := by
  simp only [unifExpect_eq, Finset.prod_div_distrib, Fintype.prod_sum]
  congr 1
  rw [Fintype.card_pi, Nat.cast_prod]

private theorem one_sub_mul_le_pow_real {x : ℝ} (hx1 : x ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have h1 : 0 ≤ 1 - x := by linarith
    have hmul := mul_le_mul_of_nonneg_right ih h1
    have hsq : 0 ≤ (n : ℝ) * x ^ 2 := by positivity
    nlinarith

/-- Squared Euclidean norm of a real-weighted sum of computational basis states at an injective
index map `f : α → ι`. -/
theorem norm_sq_sum_real_smul_ket {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (f : α → ι) (hf : Function.Injective f) (c : α → ℝ) :
    ‖∑ a : α, (c a : ℂ) • ket (f a)‖ ^ 2 = ∑ a : α, (c a) ^ 2 := by
  classical
  rw [EuclideanSpace.norm_sq_eq]
  have hval : ∀ y : ι,
      ‖(∑ a : α, (c a : ℂ) • ket (f a)).ofLp y‖ ^ 2 =
        if h : ∃ a : α, f a = y then (c (Classical.choose h)) ^ 2 else 0 := by
    intro y
    have hsum : (∑ a : α, (c a : ℂ) • ket (f a)).ofLp y =
        ∑ a : α, if y = f a then (c a : ℂ) else 0 := by
      simp [Finset.sum_apply]
    rw [hsum]
    by_cases h : ∃ a : α, f a = y
    · rw [dite_eq_left h]
      set a₀ := Classical.choose h
      have ha₀ : f a₀ = y := Classical.choose_spec h
      rw [Finset.sum_eq_single a₀]
      · simp [ha₀]
      · intro a _ hne
        have hny : y ≠ f a := fun heq => hne (hf (ha₀.trans heq)).symm
        simp [hny]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [dite_eq_right h]
      have h0 : (∑ a : α, if y = f a then (c a : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero fun a _ => by
          have hny : y ≠ f a := fun heq => h ⟨a, heq.symm⟩
          simp [hny]
      rw [h0]; simp
  simp_rw [hval]
  have hsub : (∑ y : ι, if h : ∃ a : α, f a = y then (c (Classical.choose h)) ^ 2 else 0) =
      ∑ y ∈ Finset.univ.image f,
        if h : ∃ a : α, f a = y then (c (Classical.choose h)) ^ 2 else 0 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
    have hno : ¬∃ a : α, f a = y := fun ⟨a, ha⟩ =>
      hy (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩)
    rw [dite_eq_right hno]
  rw [hsub, Finset.sum_image (fun a _ b _ hab => hf hab)]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hex : ∃ b : α, f b = f a := ⟨a, rfl⟩
  rw [dite_eq_left hex, hf (Classical.choose_spec hex)]

/-! ### 2. Single-block Grover and Fourier amplitude expectations -/

/-- Bit-level encoding `(i, xi) ↦ yzSymEnc n ⟨i, (yzBlockEquiv n).symm xi⟩`. -/
noncomputable def yzSymEncBits (n : ℕ) :
    Fin n × BitString (yzBlockBits n) → BitString (yzSymBits n) := fun p =>
  yzSymEnc n ⟨p.1, (yzBlockEquiv n).symm p.2⟩

theorem injective_yzSymEncBits (n : ℕ) : Function.Injective (yzSymEncBits n) := by
  rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ heq
  have hs := injective_yzSymEnc n heq
  have hi : i₁ = i₂ := congrArg Sigma.fst hs
  subst hi
  have hx := eq_of_heq (Sigma.mk.inj_iff.mp hs).2
  exact Prod.ext rfl ((yzBlockEquiv n).symm.injective hx)

/-- Pull back a uniform expectation over `O_bool : BitString (yzSymBits n) → Bool` to independent
per-block oracles `H : Fin n → BitString (yzBlockBits n) → Bool`. -/
theorem unifExpect_yzBlockOracle (n : ℕ)
    (g : (Fin n → BitString (yzBlockBits n) → Bool) → ℝ) :
    unifExpect (fun O_bool : BitString (yzSymBits n) → Bool => g (yzBlockOracle n O_bool)) =
      unifExpect g := by
  have h1 := unifExpect_comp_injective (injective_yzSymEncBits n) (fun f => g (Function.curry f))
  have h2 : (fun O_bool : BitString (yzSymBits n) → Bool => g (yzBlockOracle n O_bool)) =
      fun O_bool => g (Function.curry (O_bool ∘ yzSymEncBits n)) := by
    funext O_bool
    congr 1
    funext i xi
    exact yzBlockOracle_apply n O_bool i xi
  rw [h2, h1]
  let ec := Equiv.curry (Fin n) (BitString (yzBlockBits n)) Bool
  rw [unifExpect_eq, unifExpect_eq, ← ec.sum_comp, Fintype.card_congr ec]
  rfl

private noncomputable def blkNullFrac {B : ℕ} (h : BitString B → Bool) : ℝ :=
  ((Finset.univ.filter fun xi : BitString B => h xi = false).card : ℝ) / (2 : ℝ) ^ B

/-- Exact 1-step Grover amplitude on a single `B`-bit block `(xi, ai)` under oracle `h`. -/
noncomputable def blkGroverAmp {B : ℕ} (h : BitString B → Bool)
    (xi : BitString B) (ai : Bool) : ℝ :=
  let sB : ℝ := (Real.sqrt 2)⁻¹ ^ (B + 1)
  if h xi = false ∧ ai = false then -sB * (3 - 2 * blkNullFrac h)
  else -sB * (1 - 2 * blkNullFrac h)

/-- Ideal unnormalized block amplitude supported on `{xi | h xi = false} × {false}`. -/
noncomputable def blkIdealAmp {B : ℕ} (h : BitString B → Bool)
    (xi : BitString B) (ai : Bool) : ℝ :=
  if h xi = false ∧ ai = false then -(2 : ℝ) * (Real.sqrt 2)⁻¹ ^ (B + 1) else 0

private theorem sB_sq_real (B : ℕ) :
    ((Real.sqrt 2)⁻¹ ^ (B + 1)) ^ 2 = ((2 : ℝ) ^ (B + 1))⁻¹ := by
  rw [← pow_mul, mul_comm (B + 1) 2, pow_mul, inv_pow, Real.sq_sqrt (by norm_num), inv_pow]

private theorem blkGroverAmp_norm_sq {B : ℕ} (h : BitString B → Bool) :
    (∑ xi : BitString B, ∑ ai : Bool, (blkGroverAmp h xi ai) ^ 2) = 1 := by
  set M : ℝ := ((Finset.univ.filter fun xi : BitString B => h xi = false).card : ℝ)
  set p : ℝ := blkNullFrac h
  have h2B : (2 : ℝ) ^ B ≠ 0 := by positivity
  have hM : M = p * (2 : ℝ) ^ B := by
    dsimp only [p, blkNullFrac, M]; field_simp [h2B]
  have hsplit : ∀ xi : BitString B,
      (∑ ai : Bool, (blkGroverAmp h xi ai) ^ 2) =
        ((Real.sqrt 2)⁻¹ ^ (B + 1)) ^ 2 *
          ((if h xi = false then (3 - 2 * p) ^ 2 else (1 - 2 * p) ^ 2) + (1 - 2 * p) ^ 2) := by
    intro xi
    rw [Fintype.sum_bool]
    simp only [blkGroverAmp, p, Bool.true_eq_false, and_false, and_true, ↓reduceIte]
    split_ifs <;> ring
  simp_rw [hsplit, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    BitString.card, nsmul_eq_mul, sB_sq_real]
  push_cast
  have hite : (∑ xi : BitString B, if h xi = false then (3 - 2 * p) ^ 2 else (1 - 2 * p) ^ 2) =
      M * (3 - 2 * p) ^ 2 + ((2 : ℝ) ^ B - M) * (1 - 2 * p) ^ 2 := by
    have h1 : ∀ xi : BitString B,
        (if h xi = false then (3 - 2 * p) ^ 2 else (1 - 2 * p) ^ 2) =
          (1 - 2 * p) ^ 2 +
            if h xi = false then ((3 - 2 * p) ^ 2 - (1 - 2 * p) ^ 2) else 0 := by
      intro xi; split_ifs <;> ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, BitString.card,
      nsmul_eq_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    push_cast
    dsimp only [M]; ring
  rw [hite, hM, pow_succ]
  field_simp [h2B]
  ring

private theorem blkIdealAmp_norm_sq {B : ℕ} (h : BitString B → Bool) :
    (∑ xi : BitString B, ∑ ai : Bool, (blkIdealAmp h xi ai) ^ 2) = 2 * blkNullFrac h := by
  have hsplit : ∀ xi : BitString B,
      (∑ ai : Bool, (blkIdealAmp h xi ai) ^ 2) =
        if h xi = false then 4 * ((Real.sqrt 2)⁻¹ ^ (B + 1)) ^ 2 else 0 := by
    intro xi
    rw [Fintype.sum_bool]
    simp only [blkIdealAmp, Bool.true_eq_false, and_false, and_true, ↓reduceIte]
    split_ifs <;> ring
  simp_rw [hsplit, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, sB_sq_real]
  rw [blkNullFrac, pow_succ]
  have h2B : (2 : ℝ) ^ B ≠ 0 := by positivity
  field_simp [h2B]
  ring

private theorem blkGrover_mul_ideal {B : ℕ} (h : BitString B → Bool) :
    (∑ xi : BitString B, ∑ ai : Bool, blkGroverAmp h xi ai * blkIdealAmp h xi ai) =
      blkNullFrac h * (3 - 2 * blkNullFrac h) := by
  have hsplit : ∀ xi : BitString B,
      (∑ ai : Bool, blkGroverAmp h xi ai * blkIdealAmp h xi ai) =
        if h xi = false then 2 * ((Real.sqrt 2)⁻¹ ^ (B + 1)) ^ 2 * (3 - 2 * blkNullFrac h)
        else 0 := by
    intro xi
    rw [Fintype.sum_bool]
    simp only [blkGroverAmp, blkIdealAmp, Bool.true_eq_false, and_false, and_true, ↓reduceIte]
    split_ifs <;> ring
  simp_rw [hsplit, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, sB_sq_real]
  rw [blkNullFrac, pow_succ]
  have h2B : (2 : ℝ) ^ B ≠ 0 := by positivity
  field_simp [h2B]

private theorem unifExpect_blkSign {B : ℕ} (xi : BitString B) :
    unifExpect (fun h : BitString B → Bool => if h xi = false then (1 : ℝ) else -1) = 0 := by
  let flip : (BitString B → Bool) ≃ (BitString B → Bool) :=
    { toFun := fun h => Function.update h xi (!h xi)
      invFun := fun h => Function.update h xi (!h xi)
      left_inv := fun h => funext fun x => by by_cases hx : x = xi <;> simp [hx]
      right_inv := fun h => funext fun x => by by_cases hx : x = xi <;> simp [hx] }
  have hneg : ∀ h : BitString B → Bool,
      (if flip h xi = false then (1 : ℝ) else -1) = -(if h xi = false then (1 : ℝ) else -1) := by
    intro h
    have hf : flip h xi = !h xi := Function.update_self xi (!h xi) h
    rw [hf]; cases h xi <;> norm_num
  have hsum : (∑ h : BitString B → Bool, if h xi = false then (1 : ℝ) else -1) =
      -(∑ h : BitString B → Bool, if h xi = false then (1 : ℝ) else -1) := by
    conv_lhs => rw [← flip.sum_comp]
    simp_rw [hneg, Finset.sum_neg_distrib]
  rw [unifExpect_eq]
  have h0 : (∑ h : BitString B → Bool, if h xi = false then (1 : ℝ) else -1) = 0 := by linarith
  rw [h0, zero_div]

private theorem unifExpect_blkSign_mul {B : ℕ} (x₁ x₂ : BitString B) :
    unifExpect (fun h : BitString B → Bool =>
      (if h x₁ = false then (1 : ℝ) else -1) * (if h x₂ = false then (1 : ℝ) else -1)) =
      if x₁ = x₂ then 1 else 0 := by
  by_cases heq : x₁ = x₂
  · subst heq
    rw [ite_eq_left rfl]
    have h1 : ∀ h : BitString B → Bool,
        (if h x₁ = false then (1 : ℝ) else -1) *
          (if h x₁ = false then (1 : ℝ) else -1) = 1 := by
      intro h; split_ifs <;> norm_num
    simp_rw [h1]
    exact unifExpect_const 1
  · rw [ite_eq_right heq]
    let flip : (BitString B → Bool) ≃ (BitString B → Bool) :=
      { toFun := fun h => Function.update h x₁ (!h x₁)
        invFun := fun h => Function.update h x₁ (!h x₁)
        left_inv := fun h => funext fun x => by by_cases hx : x = x₁ <;> simp [hx]
        right_inv := fun h => funext fun x => by by_cases hx : x = x₁ <;> simp [hx] }
    have hneg : ∀ h : BitString B → Bool,
        (if flip h x₁ = false then (1 : ℝ) else -1) *
            (if flip h x₂ = false then (1 : ℝ) else -1) =
          -((if h x₁ = false then (1 : ℝ) else -1) *
            (if h x₂ = false then (1 : ℝ) else -1)) := by
      intro h
      have hf1 : flip h x₁ = !h x₁ := Function.update_self x₁ (!h x₁) h
      have hf2 : flip h x₂ = h x₂ := Function.update_of_ne (Ne.symm heq) (!h x₁) h
      rw [hf1, hf2]; cases h x₁ <;> cases h x₂ <;> norm_num
    have hsum : (∑ h : BitString B → Bool,
          (if h x₁ = false then (1 : ℝ) else -1) * (if h x₂ = false then (1 : ℝ) else -1)) =
        -(∑ h : BitString B → Bool,
          (if h x₁ = false then (1 : ℝ) else -1) * (if h x₂ = false then (1 : ℝ) else -1)) := by
      conv_lhs => rw [← flip.sum_comp]
      simp_rw [hneg, Finset.sum_neg_distrib]
    rw [unifExpect_eq]
    have h0 : (∑ h : BitString B → Bool,
        (if h x₁ = false then (1 : ℝ) else -1) * (if h x₂ = false then (1 : ℝ) else -1)) = 0 := by
      linarith
    rw [h0, zero_div]

private theorem blkNullFrac_eq_sum_sign {B : ℕ} (h : BitString B → Bool) :
    blkNullFrac h = ((2 : ℝ) ^ B)⁻¹ * ∑ xi : BitString B,
      (1 + if h xi = false then (1 : ℝ) else -1) / 2 := by
  rw [blkNullFrac, div_eq_inv_mul]
  congr 1
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun xi _ => by cases h xi <;> norm_num

private theorem unifExpect_blkNullFrac (B : ℕ) :
    unifExpect (fun h : BitString B → Bool => blkNullFrac h) = 1 / 2 := by
  simp_rw [blkNullFrac_eq_sum_sign]
  rw [unifExpect_mul_left, unifExpect_sum]
  have hterm : ∀ xi : BitString B,
      unifExpect (fun h : BitString B → Bool =>
        (1 + if h xi = false then (1 : ℝ) else -1) / 2) = 1 / 2 := by
    intro xi
    simp_rw [div_eq_inv_mul, unifExpect_mul_left, unifExpect_add, unifExpect_const,
      unifExpect_blkSign]
    norm_num
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, BitString.card, nsmul_eq_mul]
  push_cast
  have h2B : (2 : ℝ) ^ B ≠ 0 := by positivity
  field_simp [h2B]

private theorem unifExpect_blkNullFrac_sq (B : ℕ) :
    unifExpect (fun h : BitString B → Bool => (blkNullFrac h) ^ 2) =
      (1 + ((2 : ℝ) ^ B)⁻¹) / 4 := by
  have hrep : ∀ h : BitString B → Bool,
      (blkNullFrac h) ^ 2 = ((2 : ℝ) ^ B)⁻¹ ^ 2 *
        ∑ x₁ : BitString B, ∑ x₂ : BitString B,
          ((1 + if h x₁ = false then (1 : ℝ) else -1) / 2) *
          ((1 + if h x₂ = false then (1 : ℝ) else -1) / 2) := by
    intro h
    rw [blkNullFrac_eq_sum_sign, mul_pow]
    congr 1
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x₁ _ => Finset.mul_sum _ _ _
  simp_rw [hrep]
  rw [unifExpect_mul_left, unifExpect_sum]
  simp_rw [unifExpect_sum]
  have hterm : ∀ x₁ x₂ : BitString B,
      unifExpect (fun h : BitString B → Bool =>
        ((1 + if h x₁ = false then (1 : ℝ) else -1) / 2) *
        ((1 + if h x₂ = false then (1 : ℝ) else -1) / 2)) =
        (1 / 4 : ℝ) * (1 + if x₁ = x₂ then (1 : ℝ) else 0) := by
    intro x₁ x₂
    have hexp : ∀ h : BitString B → Bool,
        ((1 + if h x₁ = false then (1 : ℝ) else -1) / 2) *
        ((1 + if h x₂ = false then (1 : ℝ) else -1) / 2) =
        (1 / 4 : ℝ) * (1 + (if h x₁ = false then (1 : ℝ) else -1) +
          (if h x₂ = false then (1 : ℝ) else -1) +
          (if h x₁ = false then (1 : ℝ) else -1) * (if h x₂ = false then (1 : ℝ) else -1)) := by
      intro h; ring
    simp_rw [hexp, unifExpect_mul_left, unifExpect_add, unifExpect_const, unifExpect_blkSign,
      unifExpect_blkSign_mul]
    ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hdiag : ∀ x₁ : BitString B, (∑ x₂ : BitString B, if x₁ = x₂ then (1 : ℝ) else 0) = 1 := by
    intro x₁
    rw [Finset.sum_eq_single x₁]
    · simp
    · intro x₂ _ hne; simp [Ne.symm hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hdiag, Finset.sum_const, Finset.card_univ, BitString.card, nsmul_eq_mul]
  push_cast
  have h2B : (2 : ℝ) ^ B ≠ 0 := by positivity
  field_simp [h2B]

/-! ### 3. Grover state vs. ideal state L² error -/

/-- Exact Stage-1 1-step Grover product state on `(R_x, R_a)` for parameter `(n, ℓ)`. -/
noncomputable def groverState (n ℓ : ℕ)
    (H : Fin n → BitString (yzBlockBits n) → Bool) : Qubits (yzSampWidth n ℓ) :=
  ∑ x : BitString (yzOutBits n), ∑ a : Fin n → Bool,
    (∏ i : Fin n, (blkGroverAmp (H i) (yzBlockSlice n x i) (a i) : ℂ)) •
      ket (yzSampPack n ℓ x a 0)

/-- Ideal unnormalized product state on `R_x` with clean `R_a = 0, R_u = 0` for parameter
`(n, ℓ)`. -/
noncomputable def idealState (n ℓ : ℕ)
    (H : Fin n → BitString (yzBlockBits n) → Bool) : Qubits (yzSampWidth n ℓ) :=
  ∑ x : BitString (yzOutBits n),
    (∏ i : Fin n, (blkIdealAmp (H i) (yzBlockSlice n x i) false : ℂ)) •
      ket (yzSampPack n ℓ x (fun _ => false) 0)

theorem groverState_eq_stage1 (n ℓ : ℕ) (O_bool : BitString (yzSymBits n) → Bool) :
    groverState n ℓ (yzBlockOracle n O_bool) =
      ∑ x : BitString (yzOutBits n), ∑ a : Fin n → Bool,
        (∏ i : Fin n, yzGroverBlockAmp n O_bool i (yzBlockSlice n x i) (a i)) •
          ket (yzSampPack n ℓ x a 0) := by
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [yzGroverBlockAmp_eq]
  dsimp only [blkGroverAmp, blkNullFrac]
  rw [yzBlockNullFrac_eq]
  split_ifs <;> push_cast <;> rfl

/-- Expected squared L² distance between `groverState n ℓ H` and `idealState n ℓ H` is at most
`n · 2^{-B_n}`. -/
theorem expect_norm_sq_grover_sub_ideal (n ℓ : ℕ) :
    unifExpect (fun H : Fin n → BitString (yzBlockBits n) → Bool =>
      ‖groverState n ℓ H - idealState n ℓ H‖ ^ 2) ≤
      (n : ℝ) * ((2 : ℝ) ^ yzBlockBits n)⁻¹ := by
  let B := yzBlockBits n
  have hideal_sum (H : Fin n → BitString B → Bool) :
      idealState n ℓ H =
        ∑ x : BitString (yzOutBits n), ∑ a : Fin n → Bool,
          (∏ i : Fin n, (blkIdealAmp (H i) (yzBlockSlice n x i) (a i) : ℂ)) •
            ket (yzSampPack n ℓ x a 0) := by
    dsimp only [idealState]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (fun _ : Fin n => false)]
    · intro a _ hne
      have hex : ∃ i : Fin n, a i = true := by
        by_contra hall; push Not at hall
        exact hne (funext fun i => Bool.eq_false_iff.mpr (hall i))
      obtain ⟨i, hi⟩ := hex
      have h0 : blkIdealAmp (H i) (yzBlockSlice n x i) (a i) = 0 := by
        simp [blkIdealAmp, hi]
      have hp0 : (∏ j : Fin n, (blkIdealAmp (H j) (yzBlockSlice n x j) (a j) : ℂ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0])
      rw [hp0, zero_smul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hnorm_sq (H : Fin n → BitString B → Bool) :
      ‖groverState n ℓ H - idealState n ℓ H‖ ^ 2 =
        1 - 2 * (∏ i : Fin n, blkNullFrac (H i) * (3 - 2 * blkNullFrac (H i))) +
          ∏ i : Fin n, 2 * blkNullFrac (H i) := by
    rw [groverState, hideal_sum H, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib, ← sub_smul]
    rw [← Fintype.sum_prod_type (fun p : BitString (yzOutBits n) × (Fin n → Bool) =>
      ((∏ i : Fin n, (blkGroverAmp (H i) (yzBlockSlice n p.1 i) (p.2 i) : ℂ)) -
        (∏ i : Fin n, (blkIdealAmp (H i) (yzBlockSlice n p.1 i) (p.2 i) : ℂ))) •
        ket (yzSampPack n ℓ p.1 p.2 0))]
    have hcast : ∀ p : BitString (yzOutBits n) × (Fin n → Bool),
        ((∏ i : Fin n, (blkGroverAmp (H i) (yzBlockSlice n p.1 i) (p.2 i) : ℂ)) -
          (∏ i : Fin n, (blkIdealAmp (H i) (yzBlockSlice n p.1 i) (p.2 i) : ℂ))) =
        (((∏ i : Fin n, blkGroverAmp (H i) (yzBlockSlice n p.1 i) (p.2 i)) -
          (∏ i : Fin n, blkIdealAmp (H i) (yzBlockSlice n p.1 i) (p.2 i)) : ℝ) : ℂ) := by
      intro p; push_cast; rfl
    simp_rw [hcast]
    have hinj : Function.Injective fun p : BitString (yzOutBits n) × (Fin n → Bool) =>
        yzSampPack n ℓ p.1 p.2 0 := fun p₁ p₂ heq => by
      have h := yzSampPack_injective n ℓ (a₁ := (p₁.1, p₁.2, 0)) (a₂ := (p₂.1, p₂.2, 0)) heq
      exact Prod.ext (congrArg (fun t => t.1) h) (congrArg (fun t => t.2.1) h)
    rw [norm_sq_sum_real_smul_ket _ hinj]
    let eBlk : (Fin n → BitString B) ≃ BitString (yzOutBits n) :=
      { toFun := yzBlockUnpack n
        invFun := yzBlockSlice n
        left_inv := fun xs => funext fun i => yzBlockSlice_yzBlockUnpack n xs i
        right_inv := yzBlockUnpack_yzBlockSlice n }
    rw [Fintype.sum_prod_type, ← eBlk.sum_comp]
    simp_rw [show ∀ (xs : Fin n → BitString B) (i : Fin n),
        yzBlockSlice n (eBlk xs) i = xs i from yzBlockSlice_yzBlockUnpack n]
    have hexp : ∀ (xs : Fin n → BitString B) (a : Fin n → Bool),
        ((∏ i : Fin n, blkGroverAmp (H i) (xs i) (a i)) -
          (∏ i : Fin n, blkIdealAmp (H i) (xs i) (a i))) ^ 2 =
        (∏ i : Fin n, (blkGroverAmp (H i) (xs i) (a i)) ^ 2) -
          2 * (∏ i : Fin n, blkGroverAmp (H i) (xs i) (a i) * blkIdealAmp (H i) (xs i) (a i)) +
          (∏ i : Fin n, (blkIdealAmp (H i) (xs i) (a i)) ^ 2) := by
      intro xs a
      rw [sub_sq, Finset.prod_pow, Finset.prod_pow, Finset.prod_mul_distrib]
      ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hprod_sum : ∀ (f : Fin n → BitString B → Bool → ℝ),
        (∑ xs : Fin n → BitString B, ∑ a : Fin n → Bool, ∏ i : Fin n, f i (xs i) (a i)) =
        ∏ i : Fin n, ∑ xi : BitString B, ∑ ai : Bool, f i xi ai := by
      intro f
      let ePair : (Fin n → BitString B × Bool) ≃ (Fin n → BitString B) × (Fin n → Bool) :=
        { toFun := fun p => (fun i => (p i).1, fun i => (p i).2)
          invFun := fun q i => (q.1 i, q.2 i)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [← Fintype.sum_prod_type
        (fun q : (Fin n → BitString B) × (Fin n → Bool) => ∏ i : Fin n, f i (q.1 i) (q.2 i)),
        ← ePair.sum_comp]
      have h1 : (∑ p : Fin n → BitString B × Bool, ∏ i : Fin n, f i (p i).1 (p i).2) =
          ∏ i : Fin n, ∑ q : BitString B × Bool, f i q.1 q.2 :=
        (Fintype.prod_sum (fun i (q : BitString B × Bool) => f i q.1 q.2)).symm
      simpa [ePair, Fintype.sum_prod_type] using h1
    rw [hprod_sum (fun i xi ai => (blkGroverAmp (H i) xi ai) ^ 2),
      hprod_sum (fun i xi ai => blkGroverAmp (H i) xi ai * blkIdealAmp (H i) xi ai),
      hprod_sum (fun i xi ai => (blkIdealAmp (H i) xi ai) ^ 2)]
    simp_rw [blkGroverAmp_norm_sq, blkGrover_mul_ideal, blkIdealAmp_norm_sq, Finset.prod_const_one]
  simp_rw [hnorm_sq]
  rw [unifExpect_add, unifExpect_sub, unifExpect_const, unifExpect_mul_left,
    unifExpect_prod (fun (_ : Fin n) (h : BitString B → Bool) =>
      blkNullFrac h * (3 - 2 * blkNullFrac h)),
    unifExpect_prod (fun (_ : Fin n) (h : BitString B → Bool) => 2 * blkNullFrac h)]
  have hE1 : unifExpect (fun h : BitString B → Bool => 2 * blkNullFrac h) = 1 := by
    rw [unifExpect_mul_left, unifExpect_blkNullFrac]; norm_num
  have hE2 : unifExpect (fun h : BitString B → Bool => blkNullFrac h * (3 - 2 * blkNullFrac h)) =
      1 - ((2 : ℝ) ^ (B + 1))⁻¹ := by
    have hrew : ∀ h : BitString B → Bool,
        blkNullFrac h * (3 - 2 * blkNullFrac h) = 3 * blkNullFrac h - 2 * (blkNullFrac h) ^ 2 :=
      fun _ => by ring
    simp_rw [hrew]
    rw [unifExpect_sub, unifExpect_mul_left, unifExpect_mul_left, unifExpect_blkNullFrac,
      unifExpect_blkNullFrac_sq, pow_succ]
    have h2B : (2 : ℝ) ^ B ≠ 0 := by positivity
    field_simp [h2B]
    ring
  simp_rw [hE1, hE2, Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_pow]
  have hbern := one_sub_mul_le_pow_real (x := ((2 : ℝ) ^ (B + 1))⁻¹)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))) n
  have hpow : ((2 : ℝ) ^ (B + 1))⁻¹ = ((2 : ℝ) ^ B)⁻¹ / 2 := by
    rw [pow_succ]; ring
  dsimp only [B] at hbern hpow ⊢
  rw [hpow] at hbern ⊢
  linarith

/-! ### 4. Fourier transform of `idealState`, double duality, and exact Stage-5 target -/

/-- Single-block Fourier coefficient of `blkIdealAmp h · false`. -/
noncomputable def blkHatAmp {B : ℕ} (h : BitString B → Bool) (ei : BitString B) : ℝ :=
  (Real.sqrt 2)⁻¹ ^ B *
    ∑ xi : BitString B, (if xi ⬝ᵥ ei then (-1 : ℝ) else 1) * blkIdealAmp h xi false

/-- Diagonal second-moment weight `𝔼[blkHatAmp h ei ^ 2]`. -/
noncomputable def blkFourierWeight (B : ℕ) (ei : BitString B) : ℝ :=
  if ei = 0 then (1 / 2 : ℝ) + ((2 : ℝ) ^ (B + 1))⁻¹ else ((2 : ℝ) ^ (B + 1))⁻¹

theorem blkFourierWeight_eq (B : ℕ) (ei : BitString B) :
    blkFourierWeight B ei =
      if ei = 0 then (1 / 2 : ℝ) + ((2 : ℝ) ^ (B + 1))⁻¹ else ((2 : ℝ) ^ (B + 1))⁻¹ := by
  rfl

/-- Full `n`-block Fourier coefficient `∏ i, blkHatAmp (H i) (e_i)` of `idealState`. -/
noncomputable def hatPhi (n : ℕ)
    (H : Fin n → BitString (yzBlockBits n) → Bool) (e : BitString (yzOutBits n)) : ℝ :=
  ∏ i : Fin n, blkHatAmp (H i) (yzBlockSlice n e i)

/-- Full `n`-block Fourier weight `∏ i, blkFourierWeight (yzBlockBits n) (e_i)`. -/
noncomputable def yzFourierWeight (n : ℕ) (e : BitString (yzOutBits n)) : ℝ :=
  ∏ i : Fin n, blkFourierWeight (yzBlockBits n) (yzBlockSlice n e i)

theorem yzFourierWeight_eq (n : ℕ) (e : BitString (yzOutBits n)) :
    yzFourierWeight n e = ∏ i : Fin n, blkFourierWeight (yzBlockBits n) (yzBlockSlice n e i) := by
  rfl

private theorem sum_sign_dotProduct_bool_real {m : ℕ} (v : BitString m) :
    (∑ r : BitString m, if v ⬝ᵥ r then (-1 : ℝ) else 1) =
      if v = 0 then (2 : ℝ) ^ m else 0 := by
  have hc := sum_sign_dotProduct_bool v
  have hre := congrArg Complex.re hc
  have h2 : ((2 : ℂ) ^ m).re = (2 : ℝ) ^ m := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_pow, Complex.ofReal_re]
  simpa [apply_ite, h2] using hre

private theorem dotProduct_add_bool {m : ℕ} (a b r : BitString m) :
    (a + b) ⬝ᵥ r = ((a ⬝ᵥ r) ^^ (b ⬝ᵥ r)) := by
  rw [← Bool.add_eq_xor]
  simp only [dotProduct, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  cases a k <;> cases b k <;> cases r k <;> rfl

private theorem unifExpect_blkHatAmp_mul {B : ℕ} (e₁ e₂ : BitString B) :
    unifExpect (fun h : BitString B → Bool => blkHatAmp h e₁ * blkHatAmp h e₂) =
      if e₁ = e₂ then blkFourierWeight B e₁ else 0 := by
  set c : ℝ := (Real.sqrt 2)⁻¹ * ((2 : ℝ) ^ B)⁻¹
  have hc_sq : c ^ 2 = (2 : ℝ)⁻¹ * ((2 : ℝ) ^ B)⁻¹ ^ 2 := by
    dsimp only [c]; rw [mul_pow, inv_pow, Real.sq_sqrt (by norm_num)]
  have hhat : ∀ (h : BitString B → Bool) (e : BitString B),
      blkHatAmp h e =
        -(Real.sqrt 2)⁻¹ * (if e = 0 then 1 else 0) -
          c * ∑ xi : BitString B,
            (if xi ⬝ᵥ e then (-1 : ℝ) else 1) * (if h xi = false then (1 : ℝ) else -1) := by
    intro h e
    have hcoeff : (Real.sqrt 2)⁻¹ ^ B * (Real.sqrt 2)⁻¹ ^ (B + 1) = c := by
      dsimp only [c]
      rw [pow_succ, ← mul_assoc, ← mul_pow]
      have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
      rw [hsq, inv_pow, mul_comm]
    have hideal : ∀ xi : BitString B,
        blkIdealAmp h xi false =
          -((Real.sqrt 2)⁻¹ ^ (B + 1)) * (1 + if h xi = false then (1 : ℝ) else -1) := by
      intro xi; dsimp only [blkIdealAmp]; cases h xi <;> simp; ring
    have hterm : ∀ xi : BitString B,
        (if xi ⬝ᵥ e then (-1 : ℝ) else 1) * blkIdealAmp h xi false =
          -((Real.sqrt 2)⁻¹ ^ (B + 1)) *
            ((if xi ⬝ᵥ e then (-1 : ℝ) else 1) * (1 + if h xi = false then (1 : ℝ) else -1)) :=
      fun xi => by rw [hideal xi]; ring
    dsimp only [blkHatAmp]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [neg_mul, mul_neg, ← mul_assoc, hcoeff]
    have hsum1 : (∑ xi : BitString B,
        (if xi ⬝ᵥ e then (-1 : ℝ) else 1) * (1 + if h xi = false then (1 : ℝ) else -1)) =
        (if e = 0 then (2 : ℝ) ^ B else 0) +
          ∑ xi : BitString B,
            (if xi ⬝ᵥ e then (-1 : ℝ) else 1) * (if h xi = false then (1 : ℝ) else -1) := by
      have h1 : ∀ xi : BitString B,
          (if xi ⬝ᵥ e then (-1 : ℝ) else 1) * (1 + if h xi = false then (1 : ℝ) else -1) =
          (if e ⬝ᵥ xi then (-1 : ℝ) else 1) +
            (if xi ⬝ᵥ e then (-1 : ℝ) else 1) * (if h xi = false then (1 : ℝ) else -1) := by
        intro xi; rw [dotProduct_comm e xi]; ring
      simp_rw [h1, Finset.sum_add_distrib, sum_sign_dotProduct_bool_real]
    rw [hsum1]
    have h2B : (2 : ℝ) ^ B ≠ 0 := by positivity
    dsimp only [c]
    split_ifs <;> field_simp [h2B] <;> ring
  have hexp : ∀ h : BitString B → Bool,
      blkHatAmp h e₁ * blkHatAmp h e₂ =
        (2 : ℝ)⁻¹ * (if e₁ = 0 then 1 else 0) * (if e₂ = 0 then 1 else 0) +
        ((Real.sqrt 2)⁻¹ * (if e₁ = 0 then 1 else 0) * c) *
          (∑ xi : BitString B,
            (if xi ⬝ᵥ e₂ then (-1 : ℝ) else 1) * (if h xi = false then (1 : ℝ) else -1)) +
        ((Real.sqrt 2)⁻¹ * (if e₂ = 0 then 1 else 0) * c) *
          (∑ xi : BitString B,
            (if xi ⬝ᵥ e₁ then (-1 : ℝ) else 1) * (if h xi = false then (1 : ℝ) else -1)) +
        c ^ 2 * ∑ x₁ : BitString B, ∑ x₂ : BitString B,
          ((if x₁ ⬝ᵥ e₁ then (-1 : ℝ) else 1) * (if x₂ ⬝ᵥ e₂ then (-1 : ℝ) else 1)) *
            ((if h x₁ = false then (1 : ℝ) else -1) * (if h x₂ = false then (1 : ℝ) else -1)) := by
    intro h
    rw [hhat h e₁, hhat h e₂]
    have hsq2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    have hprod :
        (∑ x₁ : BitString B,
          (if x₁ ⬝ᵥ e₁ then (-1 : ℝ) else 1) * (if h x₁ = false then (1 : ℝ) else -1)) *
        (∑ x₂ : BitString B,
          (if x₂ ⬝ᵥ e₂ then (-1 : ℝ) else 1) * (if h x₂ = false then (1 : ℝ) else -1)) =
        ∑ x₁ : BitString B, ∑ x₂ : BitString B,
          ((if x₁ ⬝ᵥ e₁ then (-1 : ℝ) else 1) * (if x₂ ⬝ᵥ e₂ then (-1 : ℝ) else 1)) *
            ((if h x₁ = false then (1 : ℝ) else -1) * (if h x₂ = false then (1 : ℝ) else -1)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₂ _ => by ring
    linear_combination hprod * c ^ 2 +
      hsq2 * ((if e₁ = 0 then (1 : ℝ) else 0) * (if e₂ = 0 then (1 : ℝ) else 0))
  simp_rw [hexp]
  rw [unifExpect_add, unifExpect_add, unifExpect_add, unifExpect_const, unifExpect_mul_left,
    unifExpect_mul_left, unifExpect_mul_left, unifExpect_sum, unifExpect_sum, unifExpect_sum]
  simp_rw [unifExpect_sum, unifExpect_mul_left, unifExpect_blkSign, unifExpect_blkSign_mul,
    mul_zero, Finset.sum_const_zero, mul_zero, add_zero]
  have hdiag : ∀ x₁ : BitString B,
      (∑ x₂ : BitString B,
        ((if x₁ ⬝ᵥ e₁ then (-1 : ℝ) else 1) * (if x₂ ⬝ᵥ e₂ then (-1 : ℝ) else 1)) *
          (if x₁ = x₂ then (1 : ℝ) else 0)) =
        if (e₁ + e₂) ⬝ᵥ x₁ then (-1 : ℝ) else 1 := by
    intro x₁
    rw [Finset.sum_eq_single x₁]
    · simp only [↓reduceIte, mul_one, dotProduct_add_bool, dotProduct_comm e₁ x₁,
        dotProduct_comm e₂ x₁]
      cases (x₁ ⬝ᵥ e₁) <;> cases (x₁ ⬝ᵥ e₂) <;> norm_num
    · intro x₂ _ hne; simp [Ne.symm hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hdiag, sum_sign_dotProduct_bool_real, hc_sq]
  have hadd0 : e₁ + e₂ = 0 ↔ e₁ = e₂ := by
    constructor
    · intro h; funext k; have hk := congrFun h k
      simp only [Pi.add_apply, Pi.zero_apply, Bool.add_eq_xor] at hk
      cases h1 : e₁ k <;> cases h2 : e₂ k <;> simp_all
    · rintro rfl; funext k; exact Bool.xor_self (e₁ k)
  have h2B : (2 : ℝ) ^ B ≠ 0 := by positivity
  dsimp only [blkFourierWeight]
  by_cases heq : e₁ = e₂
  · subst heq
    rw [ite_eq_left rfl, ite_eq_left (hadd0.mpr rfl), pow_succ]
    by_cases h0 : e₁ = 0 <;> simp [h0] <;> field_simp [h2B] <;> ring
  · rw [ite_eq_right heq, ite_eq_right (fun h => heq (hadd0.mp h)), mul_zero, add_zero]
    by_cases h1 : e₁ = 0
    · have h2 : e₂ ≠ 0 := fun h => heq (h1.trans h.symm)
      simp [h1, h2]
    · simp [h1]

/-- Exact second-moment covariance of `hatPhi`: diagonal equals `yzFourierWeight n e₁`,
off-diagonal vanishes identically. -/
theorem unifExpect_hatPhi_mul (n : ℕ) (e₁ e₂ : BitString (yzOutBits n)) :
    unifExpect (fun H : Fin n → BitString (yzBlockBits n) → Bool =>
      hatPhi n H e₁ * hatPhi n H e₂) =
      if e₁ = e₂ then yzFourierWeight n e₁ else 0 := by
  have hmul : ∀ H : Fin n → BitString (yzBlockBits n) → Bool,
      hatPhi n H e₁ * hatPhi n H e₂ =
        ∏ i : Fin n, blkHatAmp (H i) (yzBlockSlice n e₁ i) *
          blkHatAmp (H i) (yzBlockSlice n e₂ i) := fun H => by
    dsimp only [hatPhi]; rw [Finset.prod_mul_distrib]
  simp_rw [hmul]
  rw [unifExpect_prod (fun (i : Fin n) (h : BitString (yzBlockBits n) → Bool) =>
    blkHatAmp h (yzBlockSlice n e₁ i) * blkHatAmp h (yzBlockSlice n e₂ i))]
  simp_rw [unifExpect_blkHatAmp_mul]
  by_cases heq : e₁ = e₂
  · subst heq
    simp [yzFourierWeight]
  · rw [ite_eq_right heq]
    have hex : ∃ i : Fin n, yzBlockSlice n e₁ i ≠ yzBlockSlice n e₂ i := by
      by_contra hall; push Not at hall
      have h1 : yzBlockUnpack n (yzBlockSlice n e₁) = yzBlockUnpack n (yzBlockSlice n e₂) :=
        congrArg (yzBlockUnpack n) (funext hall)
      rw [yzBlockUnpack_yzBlockSlice, yzBlockUnpack_yzBlockSlice] at h1
      exact heq h1
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- Per-block Fourier inversion for `blkHatAmp`. -/
private theorem blkHatAmp_fourier_inv {B : ℕ} (h : BitString B → Bool) (zi : BitString B) :
    (Real.sqrt 2)⁻¹ ^ B *
      ∑ ei : BitString B, (if ei ⬝ᵥ zi then (-1 : ℝ) else 1) * blkHatAmp h ei =
    blkIdealAmp h zi false := by
  dsimp only [blkHatAmp]
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hsq : (Real.sqrt 2)⁻¹ ^ B * (Real.sqrt 2)⁻¹ ^ B = ((2 : ℝ) ^ B)⁻¹ := by
    rw [← mul_pow, ← mul_inv, Real.mul_self_sqrt (by norm_num), inv_pow]
  have hinner : ∀ xi : BitString B,
      (∑ ei : BitString B,
        (Real.sqrt 2)⁻¹ ^ B *
          ((if ei ⬝ᵥ zi then (-1 : ℝ) else 1) *
            ((Real.sqrt 2)⁻¹ ^ B *
              ((if xi ⬝ᵥ ei then (-1 : ℝ) else 1) * blkIdealAmp h xi false)))) =
      (if xi = zi then (1 : ℝ) else 0) * blkIdealAmp h xi false := by
    intro xi
    have hrew : ∀ ei : BitString B,
        (Real.sqrt 2)⁻¹ ^ B *
          ((if ei ⬝ᵥ zi then (-1 : ℝ) else 1) *
            ((Real.sqrt 2)⁻¹ ^ B *
              ((if xi ⬝ᵥ ei then (-1 : ℝ) else 1) * blkIdealAmp h xi false))) =
        (((Real.sqrt 2)⁻¹ ^ B * (Real.sqrt 2)⁻¹ ^ B) * blkIdealAmp h xi false) *
          (if (xi + zi) ⬝ᵥ ei then (-1 : ℝ) else 1) := by
      intro ei
      rw [dotProduct_add_bool, dotProduct_comm zi ei]
      cases (xi ⬝ᵥ ei) <;> cases (ei ⬝ᵥ zi) <;> simp <;> ring
    simp_rw [hrew, ← Finset.mul_sum, sum_sign_dotProduct_bool_real, hsq]
    have hadd0 : xi + zi = 0 ↔ xi = zi := by
      constructor
      · intro h0; funext k; have hk := congrFun h0 k
        simp only [Pi.add_apply, Pi.zero_apply, Bool.add_eq_xor] at hk
        cases h1 : xi k <;> cases h2 : zi k <;> simp_all
      · rintro rfl; funext k; exact Bool.xor_self (xi k)
    have h2B : (2 : ℝ) ^ B ≠ 0 := by positivity
    by_cases hxz : xi = zi
    · rw [ite_eq_left hxz, ite_eq_left (hadd0.mpr hxz)]; field_simp [h2B]
    · rw [ite_eq_right hxz, ite_eq_right (fun h0 => hxz (hadd0.mp h0))]; ring
  simp_rw [hinner]
  rw [Finset.sum_eq_single zi]
  · simp
  · intro xi _ hne; simp [hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Exact dot-product factorization across the `n` blocks of `yzOutBits n`. -/
private theorem sign_dotProduct_block_prod (n : ℕ) (x e : BitString (yzOutBits n)) :
    (if x ⬝ᵥ e then (-1 : ℂ) else 1) =
      ∏ i : Fin n, if yzBlockSlice n x i ⬝ᵥ yzBlockSlice n e i then (-1 : ℂ) else 1 := by
  have hsum : x ⬝ᵥ e = ∑ i : Fin n, yzBlockSlice n x i ⬝ᵥ yzBlockSlice n e i := by
    simp only [dotProduct]
    rw [← Equiv.sum_comp (yzOutIdxEquiv n), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [yzBlockSlice_apply, yzBlockSlice_apply]
  rw [hsum]
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, ← ih]
    cases (yzBlockSlice n x i ⬝ᵥ yzBlockSlice n e i) <;>
      cases (∑ j ∈ s, yzBlockSlice n x j ⬝ᵥ yzBlockSlice n e j) <;>
      simp [Bool.add_eq_xor]

/-- Double duality for `yzCode n`: summing `(-1)^{⟨yzDualEncode n u, z⟩}` over `u` detects
membership `(yzCodewordEquiv n).symm z ∈ yzCode n` identically. -/
theorem sum_sign_yzDualEncode (n : ℕ) (z : BitString (yzOutBits n)) :
    (∑ u : BitString (yzDualBits n), if yzDualEncode n u ⬝ᵥ z then (-1 : ℂ) else 1) =
      if (yzCodewordEquiv n).symm z ∈ yzCode n then (2 : ℂ) ^ (yzDualBits n) else 0 := by
  classical
  let K := yzDualBits n
  let N := yzOutBits n
  let Wperp : Finset (BitString N) :=
    Finset.univ.filter fun w => ∀ u : BitString K, yzDualEncode n u ⬝ᵥ w = false
  have hchar : ∀ w : BitString N,
      (∑ u : BitString K, if yzDualEncode n u ⬝ᵥ w then (-1 : ℝ) else 1) =
        if w ∈ Wperp then (2 : ℝ) ^ K else 0 := by
    intro w
    by_cases hw : w ∈ Wperp
    · rw [ite_eq_left hw]
      have hall := (Finset.mem_filter.mp hw).2
      simp only [hall, Bool.false_eq_true, ↓reduceIte, Finset.sum_const, Finset.card_univ,
        BitString.card, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    · rw [ite_eq_right hw]
      have hex : ∃ u₀ : BitString K, yzDualEncode n u₀ ⬝ᵥ w = true := by
        by_contra hall; push Not at hall
        exact hw (Finset.mem_filter.mpr ⟨Finset.mem_univ w,
          fun u => Bool.eq_false_iff.mpr (hall u)⟩)
      obtain ⟨u₀, hu₀⟩ := hex
      let shift : BitString K ≃ BitString K :=
        { toFun := fun u => u + u₀
          invFun := fun u => u + u₀
          left_inv := fun u => funext fun j => by simp [Bool.add_eq_xor]
          right_inv := fun u => funext fun j => by simp [Bool.add_eq_xor] }
      have hneg : ∀ u : BitString K,
          (if yzDualEncode n (shift u) ⬝ᵥ w then (-1 : ℝ) else 1) =
            -(if yzDualEncode n u ⬝ᵥ w then (-1 : ℝ) else 1) := by
        intro u
        have hdot : yzDualEncode n (shift u) ⬝ᵥ w = !(yzDualEncode n u ⬝ᵥ w) := by
          simp only [shift, Equiv.coe_fn_mk]
          rw [yzDualEncode_add, dotProduct_add_bool, hu₀]
          cases (yzDualEncode n u ⬝ᵥ w) <;> rfl
        rw [hdot]; cases (yzDualEncode n u ⬝ᵥ w) <;> norm_num
      have hsum : (∑ u : BitString K, if yzDualEncode n u ⬝ᵥ w then (-1 : ℝ) else 1) =
          -(∑ u : BitString K, if yzDualEncode n u ⬝ᵥ w then (-1 : ℝ) else 1) := by
        conv_lhs => rw [← shift.sum_comp]
        simp_rw [hneg, Finset.sum_neg_distrib]
      linarith
  have hsum_Wperp : (Wperp.card : ℝ) * (2 : ℝ) ^ K = (2 : ℝ) ^ N := by
    have h1 : (∑ w : BitString N, ∑ u : BitString K,
        if yzDualEncode n u ⬝ᵥ w then (-1 : ℝ) else 1) = (Wperp.card : ℝ) * (2 : ℝ) ^ K := by
      simp_rw [hchar, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hflt : Finset.univ.filter (fun w : BitString N => w ∈ Wperp) = Wperp := by
        ext w; simp
      rw [hflt]
    have h2 : (∑ w : BitString N, ∑ u : BitString K,
        if yzDualEncode n u ⬝ᵥ w then (-1 : ℝ) else 1) = (2 : ℝ) ^ N := by
      rw [Finset.sum_comm]
      simp_rw [sum_sign_dotProduct_bool_real]
      rw [Finset.sum_eq_single (0 : BitString K)]
      · simp [yzDualEncode_zero]
      · intro u _ hu0
        have hne : yzDualEncode n u ≠ 0 := fun h0 =>
          hu0 (injective_yzDualEncode n (h0.trans (yzDualEncode_zero n).symm))
        simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    linarith
  let V : Finset (BitString N) := (yzCode n).image (yzCodewordEquiv n)
  have hV_sub : V ⊆ Wperp := by
    intro w hw
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u => ?_⟩
    rw [dotProduct_comm]
    exact (mem_yzDualCode.mp (yzDualEncode_mem_yzDualCode n u)) c hc
  have hV_card : V.card = 2 ^ (28 * n ^ 2 * yzFieldDeg n) := by
    rw [Finset.card_image_of_injective _ (yzCodewordEquiv n).injective, card_yzCode, ← pow_mul,
      yzDim_eq, mul_comm (yzFieldDeg n)]
  have hW_card_eq : Wperp.card = V.card := by
    have hN_eq : N = 28 * n ^ 2 * yzFieldDeg n + K := by
      dsimp only [N, K]
      rw [yzOutBits_eq, yzBlockBits_eq, yzFolding_eq, yzDualBits_eq, yzDualDim_eq]
      ring
    have hmul_eq : (Wperp.card : ℝ) * (2 : ℝ) ^ K = (V.card : ℝ) * (2 : ℝ) ^ K := by
      rw [hsum_Wperp, hV_card, hN_eq, pow_add]; push_cast; ring
    have h2K : (2 : ℝ) ^ K ≠ 0 := by positivity
    exact_mod_cast mul_right_cancel₀ h2K hmul_eq
  have hV_eq : V = Wperp := Finset.eq_of_subset_of_card_le hV_sub hW_card_eq.le
  have hmem_iff : z ∈ Wperp ↔ (yzCodewordEquiv n).symm z ∈ yzCode n := by
    rw [← hV_eq, Finset.mem_image]
    constructor
    · rintro ⟨c, hc, rfl⟩; simpa using hc
    · intro hz; exact ⟨(yzCodewordEquiv n).symm z, hz, Equiv.apply_symm_apply _ _⟩
  have hreal := hchar z
  simp only [hmem_iff] at hreal
  have hc := congrArg ((↑) : ℝ → ℂ) hreal
  push_cast at hc
  simpa [apply_ite] using hc

theorem yzBlockSlice_yzCodewordEquiv (n : ℕ)
    (c : Fin n → Fin (yzFolding n) → Cslib.BinaryField (yzFieldDeg n)) (i : Fin n) :
    yzBlockSlice n (yzCodewordEquiv n c) i = yzBlockEquiv n (c i) := by
  funext k
  rcases (yzBlockIdxEquiv n).surjective k with ⟨⟨j, u⟩, rfl⟩
  rw [yzBlockSlice_apply, yzCodewordEquiv_apply_idx]
  have hidx : yzBlockIdxEquiv n (j, u) =
      finCongr (yzBlockBits_eq n).symm (finProdFinEquiv (j, u)) := by
    apply Fin.ext
    rw [yzBlockIdxEquiv_val]
    simp [finProdFinEquiv]
    ring
  rw [hidx, yzBlockEquiv_apply]

/-- Target amplitude `(-1)^n · (√2)^{K + n} · (√2)^{-N}` appearing on every `c ∈ C_O`. -/
noncomputable def targetAmp (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * (Real.sqrt 2) ^ (yzDualBits n + n) * (Real.sqrt 2)⁻¹ ^ (yzOutBits n)

theorem targetAmp_eq (n : ℕ) :
    targetAmp n =
      (-1 : ℝ) ^ n * (Real.sqrt 2) ^ (yzDualBits n + n) * (Real.sqrt 2)⁻¹ ^ (yzOutBits n) := by
  rfl

/-- Ideal uncomputed state before Stage 5 for parameter `(n, ℓ)`. -/
noncomputable def idealPreStage5 (n ℓ : ℕ)
    (H : Fin n → BitString (yzBlockBits n) → Bool) : Qubits (yzSampWidth n ℓ) :=
  ∑ y : BitString (yzOutBits n),
    (∑ u : BitString (yzDualBits n),
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (yzDualBits n) *
        (hatPhi n H (y + yzDualEncode n u) : ℂ)) •
      ket (yzSampPack n ℓ y (fun _ => false) 0)

theorem idealPreStage5_eq (n ℓ : ℕ)
    (H : Fin n → BitString (yzBlockBits n) → Bool) :
    idealPreStage5 n ℓ H =
      ∑ y : BitString (yzOutBits n),
        (∑ u : BitString (yzDualBits n),
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (yzDualBits n) *
            (hatPhi n H (y + yzDualEncode n u) : ℂ)) •
          ket (yzSampPack n ℓ y (fun _ => false) 0) := by
  rfl

/-- Scaled target state `∑_{c ∈ C_O} targetAmp n • |yzSampOutPack n ℓ (yzCodewordEquiv n c)⟩`. -/
noncomputable def targetScaledState (n ℓ : ℕ)
    (O_bool : BitString (yzSymBits n) → Bool) : Qubits (yzSampWidth n ℓ) :=
  ∑ c ∈ nullCodewords (yzCode n) (O_bool ∘ yzSymEnc n),
    (targetAmp n : ℂ) • ket (yzSampOutPack n ℓ (yzCodewordEquiv n c))

theorem targetScaledState_eq (n ℓ : ℕ) (O_bool : BitString (yzSymBits n) → Bool) :
    targetScaledState n ℓ O_bool =
      ∑ c ∈ nullCodewords (yzCode n) (O_bool ∘ yzSymEnc n),
        (targetAmp n : ℂ) • ket (yzSampOutPack n ℓ (yzCodewordEquiv n c)) := by
  rfl

/-- Exact Stage-2 image of `idealState n ℓ H`. -/
theorem eval_yzStage2_idealState (n ℓ : ℕ)
    (H : Fin n → BitString (yzBlockBits n) → Bool) :
    Circuit.eval
      (Circuit.ofCodes (yzSampWidth n ℓ) (hadamardCodes (yzSampXStart n ℓ) (yzOutBits n)))
      (idealState n ℓ H) =
    ∑ e : BitString (yzOutBits n),
      (hatPhi n H e : ℂ) • ket (yzSampPack n ℓ e (fun _ => false) 0) := by
  dsimp only [idealState]
  rw [map_sum]
  simp_rw [map_smul, eval_yzStage2_ket, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  have hpow : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (yzOutBits n) =
      ∏ _i : Fin n, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (yzBlockBits n) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm, yzOutBits_eq]
  simp_rw [sign_dotProduct_block_prod, hpow, ← Finset.prod_mul_distrib]
  let eBlk : (Fin n → BitString (yzBlockBits n)) ≃ BitString (yzOutBits n) :=
    { toFun := yzBlockUnpack n
      invFun := yzBlockSlice n
      left_inv := fun xs => funext fun i => yzBlockSlice_yzBlockUnpack n xs i
      right_inv := yzBlockUnpack_yzBlockSlice n }
  have heBlk : ∀ (xs : Fin n → BitString (yzBlockBits n)) (i : Fin n),
      yzBlockSlice n (eBlk xs) i = xs i := yzBlockSlice_yzBlockUnpack n
  rw [← eBlk.sum_comp]
  have hre : ∀ xs : Fin n → BitString (yzBlockBits n),
      (∏ i : Fin n,
        (blkIdealAmp (H i) (yzBlockSlice n (eBlk xs) i) false : ℂ) *
          ((if yzBlockSlice n (eBlk xs) i ⬝ᵥ yzBlockSlice n e i then (-1 : ℂ) else 1) *
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (yzBlockBits n))) =
      ∏ i : Fin n,
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (yzBlockBits n) *
          ((if xs i ⬝ᵥ yzBlockSlice n e i then (-1 : ℂ) else 1) *
            (blkIdealAmp (H i) (xs i) false : ℂ)) := fun xs =>
    Finset.prod_congr rfl fun i _ => by rw [heBlk]; ring
  simp_rw [hre]
  rw [← Fintype.prod_sum (fun i xi =>
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (yzBlockBits n) *
      ((if xi ⬝ᵥ yzBlockSlice n e i then (-1 : ℂ) else 1) *
        (blkIdealAmp (H i) xi false : ℂ)))]
  dsimp only [hatPhi, blkHatAmp]
  push_cast
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun xi _ => by split_ifs <;> simp

/-- Exact Stage-5 image of `idealPreStage5`: equals `targetScaledState` identically. -/
theorem eval_yzStage5_idealPreStage5 (n ℓ : ℕ)
    (O_bool : BitString (yzSymBits n) → Bool) :
    Circuit.eval
      (Circuit.ofCodes (yzSampWidth n ℓ)
        (hadamardCodes (yzSampXStart n ℓ) (yzOutBits n) ++
          swapBlockCodes 0 (yzSampXStart n ℓ) (yzOutBits n)))
      (idealPreStage5 n ℓ (yzBlockOracle n O_bool)) =
    targetScaledState n ℓ O_bool := by
  let H := yzBlockOracle n O_bool
  let N := yzOutBits n
  let K := yzDualBits n
  let B := yzBlockBits n
  dsimp only [idealPreStage5]
  rw [map_sum]
  simp_rw [map_smul, eval_yzStage5_ket, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hcoeff : ∀ z : BitString N,
      (∑ y : BitString N,
        (∑ u : BitString K,
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ K * (hatPhi n H (y + yzDualEncode n u) : ℂ)) *
        ((if y ⬝ᵥ z then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ N)) =
      if (yzCodewordEquiv n).symm z ∈ nullCodewords (yzCode n) (O_bool ∘ yzSymEnc n) then
        (targetAmp n : ℂ)
      else 0 := by
    intro z
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hshift : ∀ u : BitString K,
        (∑ y : BitString N,
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ K * (hatPhi n H (y + yzDualEncode n u) : ℂ) *
            ((if y ⬝ᵥ z then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ N)) =
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ K *
          (if yzDualEncode n u ⬝ᵥ z then (-1 : ℂ) else 1)) *
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ N *
          ∑ e : BitString N, (if e ⬝ᵥ z then (-1 : ℂ) else 1) * (hatPhi n H e : ℂ)) := by
      intro u
      let sh : BitString N ≃ BitString N :=
        { toFun := fun e => e + yzDualEncode n u
          invFun := fun e => e + yzDualEncode n u
          left_inv := fun e => funext fun j => by simp [Bool.add_eq_xor]
          right_inv := fun e => funext fun j => by simp [Bool.add_eq_xor] }
      rw [← sh.sum_comp]
      conv_rhs => rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hadd : sh e + yzDualEncode n u = e := sh.left_inv e
      have hsign : (if sh e ⬝ᵥ z then (-1 : ℂ) else 1) =
          (if e ⬝ᵥ z then (-1 : ℂ) else 1) * (if yzDualEncode n u ⬝ᵥ z then (-1 : ℂ) else 1) := by
        simp only [sh, Equiv.coe_fn_mk, dotProduct_add_bool]
        cases (e ⬝ᵥ z) <;> cases (yzDualEncode n u ⬝ᵥ z) <;> simp
      rw [hadd, hsign]; ring
    simp_rw [hshift]
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_sign_yzDualEncode]
    have hfac2 :
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ N *
          ∑ e : BitString N, (if e ⬝ᵥ z then (-1 : ℂ) else 1) * (hatPhi n H e : ℂ) =
        ∏ i : Fin n, (blkIdealAmp (H i) (yzBlockSlice n z i) false : ℂ) := by
      have hpow : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ N =
          ∏ _i : Fin n, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ B := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
        dsimp only [N, B]
        rw [yzOutBits_eq]
      let eBlk : (Fin n → BitString B) ≃ BitString N :=
        { toFun := yzBlockUnpack n
          invFun := yzBlockSlice n
          left_inv := fun xs => funext fun i => yzBlockSlice_yzBlockUnpack n xs i
          right_inv := yzBlockUnpack_yzBlockSlice n }
      have heBlk : ∀ (xs : Fin n → BitString B) (i : Fin n),
          yzBlockSlice n (eBlk xs) i = xs i := yzBlockSlice_yzBlockUnpack n
      rw [← eBlk.sum_comp]
      have hre : ∀ xs : Fin n → BitString B,
          (if eBlk xs ⬝ᵥ z then (-1 : ℂ) else 1) * (hatPhi n H (eBlk xs) : ℂ) =
          ∏ i : Fin n, (if xs i ⬝ᵥ yzBlockSlice n z i then (-1 : ℂ) else 1) *
            (blkHatAmp (H i) (xs i) : ℂ) := fun xs => by
        rw [sign_dotProduct_block_prod]
        dsimp only [hatPhi]
        push_cast
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => by rw [heBlk]
      simp_rw [hre]
      rw [← Fintype.prod_sum (fun i xi =>
        (if xi ⬝ᵥ yzBlockSlice n z i then (-1 : ℂ) else 1) * (blkHatAmp (H i) xi : ℂ)),
        hpow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hinv := congrArg ((↑) : ℝ → ℂ) (blkHatAmp_fourier_inv (H i) (yzBlockSlice n z i))
      push_cast at hinv
      simpa [apply_ite] using hinv
    rw [hfac2]
    have hmem_null :
        (yzCodewordEquiv n).symm z ∈ nullCodewords (yzCode n) (O_bool ∘ yzSymEnc n) ↔
          (yzCodewordEquiv n).symm z ∈ yzCode n ∧
            ∀ i : Fin n, H i (yzBlockSlice n z i) = false := by
      rw [mem_nullCodewords]
      refine and_congr_right fun _ => forall_congr' fun i => ?_
      have hblk : yzBlockSlice n z i = yzBlockEquiv n ((yzCodewordEquiv n).symm z i) := by
        simpa using yzBlockSlice_yzCodewordEquiv n ((yzCodewordEquiv n).symm z) i
      simp only [H, yzBlockOracle_apply, hblk, Equiv.symm_apply_apply, Function.comp_apply]
    by_cases hnull :
        (yzCodewordEquiv n).symm z ∈ nullCodewords (yzCode n) (O_bool ∘ yzSymEnc n)
    · rw [ite_eq_left hnull]
      obtain ⟨hcode, hall⟩ := hmem_null.mp hnull
      rw [ite_eq_left hcode]
      have hprod : (∏ i : Fin n, (blkIdealAmp (H i) (yzBlockSlice n z i) false : ℂ)) =
          ((-2 : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹) ^ (yzBlockBits n + 1)) ^ n := by
        have ht : ∀ i : Fin n,
            (blkIdealAmp (H i) (yzBlockSlice n z i) false : ℂ) =
              (-2 : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹) ^ (yzBlockBits n + 1) := fun i => by
          simp [blkIdealAmp, hall i]
        simp_rw [ht, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hprod]
      dsimp only [targetAmp, K, N, B]
      push_cast
      have hsq2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      have hs_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
      have h1 : ((Real.sqrt 2 : ℂ)⁻¹) ^ (yzDualBits n) * (2 : ℂ) ^ (yzDualBits n) =
          (Real.sqrt 2 : ℂ) ^ (yzDualBits n) := by
        rw [← mul_pow]; congr 1
        rw [← hsq2]; field_simp [hs_ne]
      have h2 : ((-2 : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹) ^ (yzBlockBits n + 1)) ^ n =
          (-1 : ℂ) ^ n * (Real.sqrt 2 : ℂ) ^ n * ((Real.sqrt 2 : ℂ)⁻¹) ^ (yzOutBits n) := by
        have hstep : (-2 : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹) ^ (yzBlockBits n + 1) =
            (-1 : ℂ) * (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ)⁻¹) ^ (yzBlockBits n) := by
          rw [pow_succ, ← hsq2]; field_simp [hs_ne]
        rw [hstep, mul_pow, mul_pow, ← pow_mul, mul_comm (yzBlockBits n) n, yzOutBits_eq]
      rw [h1, h2, pow_add]; ring
    · rw [ite_eq_right hnull]
      by_cases hcode : (yzCodewordEquiv n).symm z ∈ yzCode n
      · rw [ite_eq_left hcode]
        have hex : ∃ i : Fin n, H i (yzBlockSlice n z i) = true := by
          by_contra hall; push Not at hall
          exact hnull (hmem_null.mpr ⟨hcode, fun i => Bool.eq_false_iff.mpr (hall i)⟩)
        obtain ⟨i, hi⟩ := hex
        have h0 : (blkIdealAmp (H i) (yzBlockSlice n z i) false : ℂ) = 0 := by
          simp [blkIdealAmp, hi]
        rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, mul_zero]
      · rw [ite_eq_right hcode, mul_zero, zero_mul]
  have hsum_eq :
      (∑ z : BitString N,
        (∑ y : BitString N,
          (∑ u : BitString K,
            (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ K * (hatPhi n H (y + yzDualEncode n u) : ℂ)) *
          ((if y ⬝ᵥ z then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ N)) •
        ket (yzSampOutPack n ℓ z)) =
      targetScaledState n ℓ O_bool := by
    simp_rw [hcoeff]
    dsimp only [targetScaledState]
    rw [← (yzCodewordEquiv n).sum_comp]
    simp_rw [Equiv.symm_apply_apply, ite_smul, zero_smul, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext c; simp
  simpa only [← Finset.sum_smul] using hsum_eq

end Papers.arxiv_2510_03645
