module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evripidis Bampis, Bruno Escoffier, Dimitris
   Fotakis, Panagiotis Patsilinakos, Michalis Xefteris, "Polynomial Time Learning-Augmented
   Algorithms for NP-hard Permutation Problems", arXiv:2502.00841,
   https://arxiv.org/abs/2502.00841. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00841.Defs
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.FineGrained
public import CslibFrontier.Computability.Complexity.FineGrained.PermutationIndependentSet
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import CslibFrontier.Computability.Complexity.FineGrained.Padding
import CslibFrontier.Computability.Complexity.FineGrained.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.1: Hardness of `O(log t)`-Position-Enhanced Permutation Clique

This module formalizes Section 4.1 (`sec:hardness`, Propositions 1–2) of Bampis et al.,
*Polynomial Time Learning-Augmented Algorithms for NP-hard Permutation Problems*
(`arXiv:2502.00841`), together with general fine-grained padding transfer theorems reused in
`HardnessTight`:

1. **General fine-grained padding transfers**:
   - `SolvableInPolyTimeOn`: polynomial-time solvability on a promise set `Promise`.
   - `decidableInSubexpTime_mul_log_of_expTime`: `2^{O(μ)}` time implies `2^{o(μ log μ)}` time.
   - `decidableInSubexpTime_of_polyTime_pad_family`: polynomial time on arbitrarily padded unary
     inputs `(a, 2 ^ (μ a / M + c₀))` implies `2^{o(μ)}` time.
2. **Proposition 1 (Section 4.1, Lokshtanov–Marx–Saurabh 2018)**:
   Polynomial-time reduction from `Cslib.Complexity.BipartitePermutationIndependentSet` to
   `PermutationClique`, yielding an unconditional subexponential-time transfer to `ThreeColoring`
   and the ETH lower bound `ETH → ¬DecidableInSubexpTime PermutationClique ... (t * log₂ t)`.
3. **Proposition 2 (Section 4.1)**:
   Diagonal-clique padding to size `t' = max t (2 ^ ⌈t / c⌉)` reduces `PermutationClique` to
   `(c log₂ t)`-Position-Enhanced Permutation Clique, yielding an unconditional transfer to
   `ThreeColoring` and the ETH lower bound ruling out polynomial-time algorithms for every `c > 0`.

## Main definitions

- `Papers.arxiv_2502_00841.SolvableInPolyTimeOn`: polynomial-time promise-problem solvability.
- `Papers.arxiv_2502_00841.PermutationCliqueInstance`, `encPermutationClique`,
  `PermutationClique`, `PositionEnhancedPermutationClique`, `PromisePermClique`.

## Main results

- `Papers.arxiv_2502_00841.decidableInSubexpTime_mul_log_of_expTime`
- `Papers.arxiv_2502_00841.decidableInSubexpTime_of_polyTime_pad_family`
- `Papers.arxiv_2502_00841.decidableInSubexpTime_threeColoring_of_permutationClique`
- `Papers.arxiv_2502_00841.prop_permutationClique_eth`: Section 4.1, Proposition 1.
- `Papers.arxiv_2502_00841.decidableInSubexpTime_threeColoring_of_posEnhancedPermClique`
- `Papers.arxiv_2502_00841.prop_posEnhancedPermClique_eth`: Section 4.1, Proposition 2.
-/

public section

namespace Papers.arxiv_2502_00841

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Promise-Problem Polynomial-Time Solvability and General Padding Transfers -/

/-- A promise problem `(Promise, Yes)` is solvable in polynomial time if some polynomial-time
Boolean algorithm decides `x ∈ Yes` on every instance `x ∈ Promise` (with arbitrary behavior
outside `Promise`). -/
def SolvableInPolyTimeOn {α : Type} (enc : α ↪ List Bool) (Promise Yes : Set α) : Prop :=
  ∃ alg : α → Bool, ComputableInPolyTime alg enc encBool ∧
    ∀ x ∈ Promise, x ∈ Yes ↔ alg x = true

/-- Characterization of `SolvableInPolyTimeOn`. -/
theorem solvableInPolyTimeOn_iff {α : Type} {enc : α ↪ List Bool} {Promise Yes : Set α} :
    SolvableInPolyTimeOn enc Promise Yes ↔
      ∃ alg : α → Bool, ComputableInPolyTime alg enc encBool ∧
        ∀ x ∈ Promise, x ∈ Yes ↔ alg x = true := by rfl

/-- Membership in `P enc` implies polynomial-time solvability on every promise set `Promise`. -/
theorem SolvableInPolyTimeOn.of_mem_P {α : Type} {enc : α ↪ List Bool} {Promise Yes : Set α}
    (h : Yes ∈ P enc) : SolvableInPolyTimeOn enc Promise Yes := by
  obtain ⟨alg, halg, hdec⟩ := h
  exact ⟨alg, halg, fun x _ ↦ hdec x⟩

/-- Any `2^{O(μ)}`-time algorithm automatically runs in `2^{o(μ log₂ μ)}` time. -/
theorem decidableInSubexpTime_mul_log_of_expTime {α : Type} {enc : α ↪ List Bool}
    {A : Set α} {μ : α → ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : DecidableInExpTime A enc μ δ) :
    DecidableInSubexpTime A enc (fun a ↦ μ a * Nat.log 2 (μ a)) := by
  intro ε hε
  obtain ⟨e, hdec⟩ := h
  obtain ⟨g, t, c, hg, hgA, ht⟩ := hdec.exists_computableInO
  set M : ℕ := Nat.ceil (δ / ε) + 1
  set K : ℝ := (2 : ℝ) ^ (δ * ((2 ^ M : ℕ) : ℝ))
  refine DecidableInExpTime.of_computableInO hg hgA (Nat.ceil (2 * (c : ℝ) * K) + 1) e fun a ↦ ?_
  have hpow_le : (2 : ℝ) ^ (δ * (μ a : ℝ)) ≤
      K * (2 : ℝ) ^ (ε * ((μ a * Nat.log 2 (μ a) : ℕ) : ℝ)) := by
    by_cases hlt : μ a < 2 ^ M
    · have h1 : (2 : ℝ) ^ (δ * (μ a : ℝ)) ≤ K := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hlt.le) hδ
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (ε * ((μ a * Nat.log 2 (μ a) : ℕ) : ℝ)) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      nlinarith [show (0 : ℝ) ≤ K by positivity]
    · have hge : 2 ^ M ≤ μ a := not_lt.mp hlt
      have hlog : M ≤ Nat.log 2 (μ a) := Nat.le_log_of_pow_le Nat.one_lt_two hge
      have hM_ge : δ / ε ≤ (M : ℝ) :=
        (Nat.le_ceil (δ / ε)).trans (by dsimp only [M]; push_cast; linarith)
      have hδ_le : δ ≤ ε * (Nat.log 2 (μ a) : ℝ) := by
        have h1 : δ ≤ ε * (M : ℝ) := (div_le_iff₀ hε).mp hM_ge |>.trans_eq (mul_comm _ _)
        have h2 : (M : ℝ) ≤ (Nat.log 2 (μ a) : ℝ) := by exact_mod_cast hlog
        exact h1.trans (mul_le_mul_of_nonneg_left h2 hε.le)
      have hexp : δ * (μ a : ℝ) ≤ ε * ((μ a * Nat.log 2 (μ a) : ℕ) : ℝ) := by
        push_cast
        have hmul := mul_le_mul_of_nonneg_right hδ_le (Nat.cast_nonneg (μ a))
        linarith
      have h1 : (2 : ℝ) ^ (δ * (μ a : ℝ)) ≤
          (2 : ℝ) ^ (ε * ((μ a * Nat.log 2 (μ a) : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      have hK1 : (1 : ℝ) ≤ K := Real.one_le_rpow (by norm_num) (by positivity)
      nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2)
        (ε * ((μ a * Nat.log 2 (μ a) : ℕ) : ℝ))]
  have hK_nn : (0 : ℝ) ≤ K := by positivity
  have hK1 : (1 : ℝ) ≤ K := Real.one_le_rpow (by norm_num) (by positivity)
  have hpoly1 : (1 : ℝ) ≤ (((enc a).length : ℝ) + 1) ^ e :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (enc a).length])
  have h2pow1 : (1 : ℝ) ≤ (2 : ℝ) ^ (δ * (μ a : ℝ)) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hht' : (t a : ℝ) ≤
      2 * (c : ℝ) * ((2 : ℝ) ^ (δ * (μ a : ℝ)) * (((enc a).length : ℝ) + 1) ^ e) := by
    have h1 := ht a
    have hprod1 : (1 : ℝ) ≤ (2 : ℝ) ^ (δ * (μ a : ℝ)) * (((enc a).length : ℝ) + 1) ^ e :=
      one_le_mul_of_one_le_of_one_le h2pow1 hpoly1
    nlinarith [Nat.cast_nonneg (α := ℝ) c]
  have hceil : 2 * (c : ℝ) * K ≤ ((Nat.ceil (2 * (c : ℝ) * K) + 1 : ℕ) : ℝ) := by
    have := Nat.le_ceil (2 * (c : ℝ) * K)
    push_cast; linarith
  calc (t a : ℝ)
      ≤ 2 * (c : ℝ) * ((2 : ℝ) ^ (δ * (μ a : ℝ)) * (((enc a).length : ℝ) + 1) ^ e) := hht'
    _ ≤ 2 * (c : ℝ) * ((K * (2 : ℝ) ^ (ε * ((μ a * Nat.log 2 (μ a) : ℕ) : ℝ))) *
          (((enc a).length : ℝ) + 1) ^ e) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le (by positivity))
          (by positivity)
    _ = (2 * (c : ℝ) * K) * ((2 : ℝ) ^ (ε * ((μ a * Nat.log 2 (μ a) : ℕ) : ℝ)) *
          (((enc a).length : ℝ) + 1) ^ e) := by ring
    _ ≤ ((Nat.ceil (2 * (c : ℝ) * K) + 1 : ℕ) : ℝ) *
          ((2 : ℝ) ^ (ε * ((μ a * Nat.log 2 (μ a) : ℕ) : ℝ)) *
            (((enc a).length : ℝ) + 1) ^ e) :=
        mul_le_mul_of_nonneg_right hceil (by positivity)

/-- **General unbounded-padding subexponential transfer**: if `Ψ : α × ℕ → Bool` runs in
polynomial time with unary padding `N`, `μ : α → ℕ` is computable in unary in polynomial time,
and for every `M ≥ 1` there exists a constant offset `c₀ : ℕ` such that
`a ∈ A ↔ Ψ (a, 2 ^ (μ a / M + c₀)) = true` for all `a`, then `A` is decidable in subexponential
time `2^{o(μ)}`. Crucially, the polynomial degree `d₂` of `Ψ` is extracted before choosing `M`,
eliminating any circularity between `M` and the padding degree. -/
theorem decidableInSubexpTime_of_polyTime_pad_family {α : Type} {enc : α ↪ List Bool}
    {A : Set α} {μ : α → ℕ} {Ψ : α × ℕ → Bool}
    (hΨ : ComputableInPolyTime Ψ (encPair enc encUnary) encBool)
    (hμ : ComputableInPolyTime μ enc encUnary)
    (hpad : ∀ M : ℕ, 0 < M → ∃ c₀ : ℕ, ∀ a : α, a ∈ A ↔ Ψ (a, 2 ^ (μ a / M + c₀)) = true) :
    DecidableInSubexpTime A enc μ := by
  obtain ⟨Tf, Sf, hTf, hSf, hfO⟩ := hΨ.exists_computableInO
  obtain ⟨c₂, d₂, h₂⟩ := hTf.exists_le
  set D : ℕ := max 2 d₂
  intro ε hε
  set M : ℕ := Nat.ceil ((D : ℝ) / ε) + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  obtain ⟨c₀, hA⟩ := hpad M hM_pos
  let ν : α → ℕ := fun a ↦ μ a / M + c₀
  have hν : ComputableInPolyTime ν enc encUnary := by
    have hdiv : ComputableInPolyTime (fun a ↦ μ a / M) enc encUnary :=
      (ComputableInPolyTime.unary_div_const M).comp hμ
    exact ComputableInPolyTime.unary_add' hdiv (ComputableInPolyTime.const c₀)
  obtain ⟨Tν, Sν, hTν, hSν, hνO⟩ := hν.exists_computableInO
  obtain ⟨c₁, d₁, h₁⟩ := hTν.exists_le
  have hcomp := hfO.comp
    ((ComputableInO.of_eq (f := fun a : α ↦ a) (encMid := enc) fun _ ↦ rfl).prod
      (ComputableInO.unary_two_pow.comp hνO))
  set E : ℕ := max 1 (max d₁ d₂)
  set K₀ : ℕ := 2 + c₁ + c₂ * 4 ^ d₂
  set K_off : ℕ := 2 ^ (D * c₀)
  refine DecidableInExpTime.of_computableInO hcomp hA (K₀ * K_off) E fun a ↦ ?_
  set L : ℕ := (enc a).length
  have hlen : (encPair enc encUnary (a, 2 ^ ν a)).length + 1 = 2 * L + 1 + 2 ^ ν a + 1 := by
    simp only [length_encPair, encUnary_apply, List.length_replicate, L]
  have hL1 : 1 ≤ L + 1 := Nat.succ_pos L
  have h2pow_ge1 : 1 ≤ 2 ^ ν a := Nat.one_le_two_pow
  have h2D_ge1 : 1 ≤ 2 ^ (D * ν a) := Nat.one_le_two_pow
  have hLE : L ≤ (L + 1) ^ E :=
    (Nat.le_succ L).trans (Nat.le_self_pow (by omega : E ≠ 0) (L + 1))
  have hL_d1 : (L + 1) ^ d₁ ≤ (L + 1) ^ E := Nat.pow_le_pow_right hL1 (by omega)
  have hL_d2 : (L + 1) ^ d₂ ≤ (L + 1) ^ E := Nat.pow_le_pow_right hL1 (by omega)
  have h2_d2 : 2 ^ (d₂ * ν a) ≤ 2 ^ (D * ν a) :=
    Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (le_max_right 2 d₂))
  have h2_2 : 2 ^ (2 * ν a) ≤ 2 ^ (D * ν a) :=
    Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (le_max_left 2 d₂))
  have hterm_L : L ≤ 2 ^ (D * ν a) * (L + 1) ^ E :=
    hLE.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hterm_1 : Tν a ≤ c₁ * (2 ^ (D * ν a) * (L + 1) ^ E) := by
    calc Tν a ≤ c₁ * (L + 1) ^ d₁ := h₁ a
      _ ≤ c₁ * (L + 1) ^ E := Nat.mul_le_mul_left c₁ hL_d1
      _ ≤ c₁ * (2 ^ (D * ν a) * (L + 1) ^ E) :=
          Nat.mul_le_mul_left c₁ (Nat.le_mul_of_pos_left _ (by omega))
  have hterm_e : (ν a + 1) * 2 ^ ν a ≤ 2 ^ (D * ν a) * (L + 1) ^ E := by
    have h1 : (ν a + 1) * 2 ^ ν a ≤ 2 ^ (2 * ν a) := by
      calc (ν a + 1) * 2 ^ ν a
          ≤ 2 ^ ν a * 2 ^ ν a := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (ν a).lt_two_pow_self)
        _ = 2 ^ (2 * ν a) := by rw [← pow_add, ← two_mul]
    exact (h1.trans h2_2).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow E _ hL1))
  have hterm_2 : Tf (a, 2 ^ ν a) ≤ (c₂ * 4 ^ d₂) * (2 ^ (D * ν a) * (L + 1) ^ E) := by
    have hpad_le : 2 * L + 1 + 2 ^ ν a + 1 ≤ 4 * (2 ^ ν a * (L + 1)) := by
      have hA1 : L + 1 ≤ 2 ^ ν a * (L + 1) := Nat.le_mul_of_pos_left _ h2pow_ge1
      have hA2 : 2 ^ ν a ≤ 2 ^ ν a * (L + 1) := Nat.le_mul_of_pos_right _ hL1
      omega
    calc Tf (a, 2 ^ ν a)
        ≤ c₂ * (2 * L + 1 + 2 ^ ν a + 1) ^ d₂ := hlen ▸ h₂ (a, 2 ^ ν a)
      _ ≤ c₂ * (4 * (2 ^ ν a * (L + 1))) ^ d₂ :=
          Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left hpad_le d₂)
      _ = (c₂ * 4 ^ d₂) * (2 ^ (d₂ * ν a) * (L + 1) ^ d₂) := by
          rw [mul_pow, mul_pow, ← pow_mul, mul_comm (ν a) d₂]; ring
      _ ≤ (c₂ * 4 ^ d₂) * (2 ^ (D * ν a) * (L + 1) ^ E) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul h2_d2 hL_d2)
  have hnat_sum : L + (Tν a + (ν a + 1) * 2 ^ ν a) + Tf (a, 2 ^ ν a) ≤
      K₀ * (2 ^ (D * ν a) * (L + 1) ^ E) := by
    dsimp only [K₀]
    linarith
  have hnat_real : ((L + (Tν a + (ν a + 1) * 2 ^ ν a) + Tf (a, 2 ^ ν a) : ℕ) : ℝ) ≤
      (K₀ : ℝ) * ((2 : ℝ) ^ (D * ν a) * ((L : ℝ) + 1) ^ E) := by
    exact_mod_cast hnat_sum
  have h2_bound : (2 : ℝ) ^ (D * ν a) ≤ (K_off : ℝ) * (2 : ℝ) ^ (ε * (μ a : ℝ)) := by
    have hsplit : (2 : ℝ) ^ (D * ν a) = (K_off : ℝ) * (2 : ℝ) ^ (D * (μ a / M)) := by
      dsimp only [ν, K_off]
      rw [mul_add, pow_add, mul_comm]
      push_cast; rfl
    rw [hsplit]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hD_le : (D : ℝ) ≤ ε * (M : ℝ) := by
      have h1 : (D : ℝ) / ε ≤ (M : ℝ) :=
        (Nat.le_ceil ((D : ℝ) / ε)).trans (by dsimp only [M]; push_cast; linarith)
      exact ((div_le_iff₀ hε).mp h1).trans_eq (mul_comm _ _)
    have hdiv_le : (M : ℝ) * ((μ a / M : ℕ) : ℝ) ≤ (μ a : ℝ) := by
      exact_mod_cast Nat.mul_div_le (μ a) M
    have hstep : ((D * (μ a / M) : ℕ) : ℝ) ≤ ε * ((M : ℝ) * ((μ a / M : ℕ) : ℝ)) := by
      push_cast
      have hmul := mul_le_mul_of_nonneg_right hD_le (Nat.cast_nonneg (μ a / M))
      linarith
    exact hstep.trans (mul_le_mul_of_nonneg_left hdiv_le hε.le)
  have hfinal : ((L + (Tν a + (ν a + 1) * 2 ^ ν a) + Tf (a, 2 ^ ν a) : ℕ) : ℝ) ≤
      ((K₀ * K_off : ℕ) : ℝ) * ((2 : ℝ) ^ (ε * (μ a : ℝ)) * ((L : ℝ) + 1) ^ E) := by
    have h1 := hnat_real.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h2_bound (by positivity)) (Nat.cast_nonneg K₀))
    push_cast at h1 ⊢
    linarith
  exact hfinal

/-! ### Reusable Polynomial-Time Cartesian Product & Grid Helpers -/

/-- Cartesian product of two lists. -/
private def listProd {α β : Type} (l₁ : List α) (l₂ : List β) : List (α × β) :=
  l₁.flatMap fun a ↦ l₂.map fun b ↦ (a, b)

private theorem mem_listProd {α β : Type} {l₁ : List α} {l₂ : List β} {p : α × β} :
    p ∈ listProd l₁ l₂ ↔ p.1 ∈ l₁ ∧ p.2 ∈ l₂ := by
  rcases p with ⟨a, b⟩
  simp [listProd]

private theorem computableInPolyTime_listProd {α β : Type}
    (encA : α ↪ List Bool) (encB : β ↪ List Bool) :
    ComputableInPolyTime (fun p : List α × List β ↦ listProd p.1 p.2)
      (encPair (encList encA) (encList encB)) (encList (encPair encA encB)) := by
  unfold listProd
  refine ComputableInPolyTime.flatMapWithInput
    (ComputableInPolyTime.fst (encList encA) (encList encB)) ?_
  refine ComputableInPolyTime.mapWithInput
    ((ComputableInPolyTime.snd (encList encA) (encList encB)).comp
      (ComputableInPolyTime.fst _ _)) ?_
  exact ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
    (ComputableInPolyTime.snd _ _)

/-- Grid vertices `[0, t) × [0, t)`. -/
private def gridVerts (t : ℕ) : List (ℕ × ℕ) :=
  listProd (List.range t) (List.range t)

private theorem mem_gridVerts {t : ℕ} {v : ℕ × ℕ} :
    v ∈ gridVerts t ↔ v.1 < t ∧ v.2 < t := by
  simp [gridVerts, mem_listProd]

private theorem computableInPolyTime_gridVerts :
    ComputableInPolyTime gridVerts encUnary (encList (encPair encUnary encUnary)) :=
  (computableInPolyTime_listProd encUnary encUnary).comp
    (ComputableInPolyTime.range.prod ComputableInPolyTime.range)

/-! ### Section 4.1: Permutation Clique and Position-Enhanced Permutation Clique -/

/-- An instance of **Permutation Clique** (`arXiv:2502.00841` Section 4.1):
an undirected graph on the `t × t` grid of vertices `{v_{i,j} : 0 ≤ i, j < t}`, represented by the
grid dimension `t` and a list of undirected edges between grid coordinates `(i, j)`. -/
@[ext]
structure PermutationCliqueInstance where
  /-- Grid dimension `t` (the graph has `n = t ^ 2` vertices). -/
  t : ℕ
  /-- Undirected edges between grid vertices `(i, j)`. -/
  edges : List ((ℕ × ℕ) × (ℕ × ℕ))
  deriving DecidableEq, Repr

/-- Underlying tuple representation of `PermutationCliqueInstance`. -/
private abbrev PCTuple := ℕ × List ((ℕ × ℕ) × (ℕ × ℕ))

/-- Encoding of `PCTuple` matching `encBipartitePermutationGraph` (unary dimension and
coordinates). -/
private def encPCTuple : PCTuple ↪ List Bool :=
  encPair encUnary (encList (encPair (encPair encUnary encUnary) (encPair encUnary encUnary)))

private def pcToTuple (G : PermutationCliqueInstance) : PCTuple := (G.t, G.edges)
private def pcOfTuple (p : PCTuple) : PermutationCliqueInstance := ⟨p.1, p.2⟩

private def pcEquiv : PermutationCliqueInstance ≃ PCTuple where
  toFun := pcToTuple
  invFun := pcOfTuple
  left_inv _ := rfl
  right_inv _ := rfl

/-- Standard unary grid encoding of `PermutationCliqueInstance`, matching
`Cslib.Complexity.encBipartitePermutationGraph`. -/
def encPermutationClique : PermutationCliqueInstance ↪ List Bool :=
  pcEquiv.toEmbedding.trans encPCTuple

private theorem computableInPolyTime_pcToTuple :
    ComputableInPolyTime pcToTuple encPermutationClique encPCTuple := by
  have hid : PolyBounded (fun a ↦ (encPermutationClique a).length)
      (fun a ↦ (encPermutationClique a).length) :=
    ⟨id, Cslib.polynomiallyBounded_iff_le.mpr ⟨1, 1, fun n ↦ by simp⟩, fun _ ↦ le_rfl⟩
  exact (ComputableInO.of_eq fun _ ↦ rfl).computableInPolyTime hid hid

private theorem computableInPolyTime_pcOfTuple :
    ComputableInPolyTime pcOfTuple encPCTuple encPermutationClique := by
  have hid : PolyBounded (fun a ↦ (encPCTuple a).length)
      (fun a ↦ (encPCTuple a).length) :=
    ⟨id, Cslib.polynomiallyBounded_iff_le.mpr ⟨1, 1, fun n ↦ by simp⟩, fun _ ↦ le_rfl⟩
  exact (ComputableInO.of_eq fun _ ↦ rfl).computableInPolyTime hid hid

private theorem computableInPolyTime_pc_t :
    ComputableInPolyTime PermutationCliqueInstance.t encPermutationClique encUnary :=
  (ComputableInPolyTime.fst encUnary _).comp computableInPolyTime_pcToTuple

private theorem computableInPolyTime_pc_edges :
    ComputableInPolyTime PermutationCliqueInstance.edges encPermutationClique
      (encList (encPair (encPair encUnary encUnary) (encPair encUnary encUnary))) :=
  (ComputableInPolyTime.snd encUnary _).comp computableInPolyTime_pcToTuple

namespace PermutationCliqueInstance

/-- Undirected adjacency in a `PermutationCliqueInstance`. -/
def adj (G : PermutationCliqueInstance) (u v : ℕ × ℕ) : Prop :=
  (u, v) ∈ G.edges ∨ (v, u) ∈ G.edges

/-- A permutation `σ : Equiv.Perm (Fin G.t)` induces a **permutation clique** if the `t` selected
vertices `{(i, σ i) : i < t}` are pairwise adjacent in `G`. -/
def IsPermClique (G : PermutationCliqueInstance) (σ : Equiv.Perm (Fin G.t)) : Prop :=
  ∀ i j : Fin G.t, i ≠ j → G.adj (i.val, (σ i).val) (j.val, (σ j).val)

end PermutationCliqueInstance

/-- The **Permutation Clique** decision problem (`arXiv:2502.00841` Section 4.1):
does there exist a permutation `σ` of `Fin G.t` such that `{v_{i, σ i} : i < G.t}` is a clique? -/
def PermutationClique : Set PermutationCliqueInstance :=
  {G | ∃ σ : Equiv.Perm (Fin G.t), G.IsPermClique σ}

/-- The **`(c log₂ t)`-Position-Enhanced Permutation Clique** decision problem
(`arXiv:2502.00841` Section 4.1, conditions (1)–(2)):
does there exist a permutation `σ` of `Fin G.t` such that
1. `|σ(i) - i| ≤ c * log₂ t` for all `i`, and
2. `{v_{i, σ i} : i < G.t}` is a clique in `G`? -/
def PositionEnhancedPermutationClique (c : ℝ) : Set PermutationCliqueInstance :=
  {G | ∃ σ : Equiv.Perm (Fin G.t),
    (∀ i : Fin G.t, (Int.natAbs (((σ i).val : ℤ) - (i.val : ℤ)) : ℝ) ≤
      c * Real.logb 2 (G.t : ℝ)) ∧
    G.IsPermClique σ}

/-- Promise variant of `(c log₂ t)`-Position-Enhanced Permutation Clique:
instances where any existing permutation clique is guaranteed to be `(c log₂ t)`-close. -/
def PromisePermClique (c : ℝ) : Set PermutationCliqueInstance :=
  {G | G ∈ PermutationClique → G ∈ PositionEnhancedPermutationClique c}

/-! ### Proposition 1 (Section 4.1): ETH Lower Bound for Permutation Clique -/

/-- Polynomial-time edge-complement reduction from `BipartitePermutationIndependentSet` (on a
`2n × 2n` grid) to `PermutationClique` (`t = 2n`). -/
def bpisToPermClique (G : BipartitePermutationGraph) : PermutationCliqueInstance :=
  let n := G.1
  let t := 2 * n
  let V := gridVerts t
  let edges :=
    (listProd V V).filter fun e ↦
      decide (e.1.1 < e.2.1) && decide (e.1.2 ≠ e.2.2) &&
        (decide (e.1.1 < n) == decide (e.1.2 < n)) &&
        (decide (e.2.1 < n) == decide (e.2.2 < n)) &&
        !(decide (e.1.1 < n) && decide (n ≤ e.2.1) &&
          decide (((e.1.1, e.1.2), (e.2.1 - n, e.2.2 - n)) ∈ G.2))
  ⟨t, edges⟩

private theorem mem_bpisToPermClique_edges (G : BipartitePermutationGraph)
    {r₁ c₁ r₂ c₂ : ℕ} :
    ((r₁, c₁), (r₂, c₂)) ∈ (bpisToPermClique G).edges ↔
      r₁ < 2 * G.1 ∧ c₁ < 2 * G.1 ∧ r₂ < 2 * G.1 ∧ c₂ < 2 * G.1 ∧
      r₁ < r₂ ∧ c₁ ≠ c₂ ∧
      (r₁ < G.1 ↔ c₁ < G.1) ∧ (r₂ < G.1 ↔ c₂ < G.1) ∧
      (r₁ < G.1 → G.1 ≤ r₂ → ((r₁, c₁), (r₂ - G.1, c₂ - G.1)) ∉ G.2) := by
  unfold bpisToPermClique
  simp only [List.mem_filter, mem_listProd, mem_gridVerts, Bool.and_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, beq_iff_eq, decide_eq_true_eq, decide_eq_false_iff_not,
    decide_eq_decide]
  constructor
  · rintro ⟨⟨⟨ha₁, ha₂⟩, ⟨hb₁, hb₂⟩⟩, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩⟩
    refine ⟨ha₁, ha₂, hb₁, hb₂, h1, h2, h3, h4, fun hr1 hr2 hbad ↦ ?_⟩
    rcases h5 with (h5a | h5b) | h5c
    · exact h5a hr1
    · exact h5b hr2
    · exact h5c hbad
  · rintro ⟨ha₁, ha₂, hb₁, hb₂, h1, h2, h3, h4, h5⟩
    refine ⟨⟨⟨ha₁, ha₂⟩, ⟨hb₁, hb₂⟩⟩, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ?_⟩⟩
    by_cases hr1 : r₁ < G.1
    · by_cases hr2 : G.1 ≤ r₂
      · exact Or.inr (h5 hr1 hr2)
      · exact Or.inl (Or.inr hr2)
    · exact Or.inl (Or.inl hr1)

/-- Correctness of the reduction `BipartitePermutationIndependentSet → PermutationClique`. -/
theorem bpisToPermClique_mem_iff (G : BipartitePermutationGraph) :
    bpisToPermClique G ∈ PermutationClique ↔ G ∈ BipartitePermutationIndependentSet := by
  rw [BipartitePermutationIndependentSet.mem_iff_exists_satisfiesUndirected]
  change (∃ σ : Equiv.Perm (Fin (2 * G.1)), (bpisToPermClique G).IsPermClique σ) ↔ _
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, ?_, ?_⟩
    · intro i
      by_cases hn : G.1 = 0
      · exact absurd i.isLt (by omega)
      · have hne_exists : ∃ j : Fin (2 * G.1), i ≠ j := by
          by_cases hi0 : i.val = 0
          · exact ⟨⟨1, by omega⟩, fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega⟩
          · exact ⟨⟨0, by omega⟩, fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega⟩
        obtain ⟨j, hij⟩ := hne_exists
        have hadj := hσ i j hij
        rcases hadj with h1 | h2
        · rw [mem_bpisToPermClique_edges] at h1; exact h1.2.2.2.2.2.2.1
        · rw [mem_bpisToPermClique_edges] at h2; exact h2.2.2.2.2.2.2.2.1
    · intro e he hu₁ hu₂ hv₁ hv₂ hπ1 hπ2
      let i : Fin (2 * G.1) := ⟨e.1.1, by omega⟩
      let j : Fin (2 * G.1) := ⟨G.1 + e.2.1, by omega⟩
      have hij : i ≠ j := fun h ↦ by have := congrArg Fin.val h; dsimp only [i, j] at this; omega
      have hadj := hσ i j hij
      rcases hadj with h1 | h2
      · rw [mem_bpisToPermClique_edges] at h1
        have hnot := h1.2.2.2.2.2.2.2.2 (by dsimp only [i]; omega) (by dsimp only [j]; omega)
        have heq : ((i.val, (σ i).val), (j.val - G.1, (σ j).val - G.1)) = e := by
          ext <;> simp [i, j, hπ1, hπ2]
        exact hnot (heq ▸ he)
      · rw [mem_bpisToPermClique_edges] at h2
        have : j.val < i.val := h2.2.2.2.2.1
        dsimp only [i, j] at this
        omega
  · rintro ⟨σ, hblk, hconf⟩
    refine ⟨σ, fun i j hij ↦ ?_⟩
    rcases lt_or_gt_of_ne (fun h ↦ hij (Fin.ext h)) with hlt | hgt
    · left
      rw [mem_bpisToPermClique_edges]
      refine ⟨i.isLt, (σ i).isLt, j.isLt, (σ j).isLt, hlt,
        fun h ↦ hij (σ.injective (Fin.ext h)), hblk i, hblk j, fun hi hj hmem ↦ ?_⟩
      have hσi : (σ i).val < G.1 := (hblk i).mp hi
      have hσj : G.1 ≤ (σ j).val := by have := (hblk j).not; omega
      have hj_lt : j.val - G.1 < G.1 := by
        have : j.val < 2 * G.1 := j.isLt
        omega
      have hσj_lt : (σ j).val - G.1 < G.1 := by
        have : (σ j).val < 2 * G.1 := (σ j).isLt
        omega
      have hbad := hconf ((i.val, (σ i).val), (j.val - G.1, (σ j).val - G.1)) hmem
        hi hσi hj_lt hσj_lt
      dsimp only at hbad
      have hi_eq : (⟨i.val, by omega⟩ : Fin (2 * G.1)) = i := Fin.ext rfl
      have hj_eq : (⟨G.1 + (j.val - G.1), by omega⟩ : Fin (2 * G.1)) = j :=
        Fin.ext (by dsimp only; omega)
      rw [hi_eq, hj_eq] at hbad
      exact hbad rfl (by omega)
    · right
      rw [mem_bpisToPermClique_edges]
      refine ⟨j.isLt, (σ j).isLt, i.isLt, (σ i).isLt, hgt,
        fun h ↦ hij (σ.injective (Fin.ext h)).symm, hblk j, hblk i, fun hj hi hmem ↦ ?_⟩
      have hσj : (σ j).val < G.1 := (hblk j).mp hj
      have hσi : G.1 ≤ (σ i).val := by have := (hblk i).not; omega
      have hi_lt : i.val - G.1 < G.1 := by
        have : i.val < 2 * G.1 := i.isLt
        omega
      have hσi_lt : (σ i).val - G.1 < G.1 := by
        have : (σ i).val < 2 * G.1 := (σ i).isLt
        omega
      have hbad := hconf ((j.val, (σ j).val), (i.val - G.1, (σ i).val - G.1)) hmem
        hj hσj hi_lt hσi_lt
      dsimp only at hbad
      have hj_eq : (⟨j.val, by omega⟩ : Fin (2 * G.1)) = j := Fin.ext rfl
      have hi_eq : (⟨G.1 + (i.val - G.1), by omega⟩ : Fin (2 * G.1)) = i :=
        Fin.ext (by dsimp only; omega)
      rw [hj_eq, hi_eq] at hbad
      exact hbad rfl (by omega)

/-- `bpisToPermClique` is computable in polynomial time. -/
theorem computableInPolyTime_bpisToPermClique :
    ComputableInPolyTime bpisToPermClique encBipartitePermutationGraph encPermutationClique := by
  let encV := encPair encUnary encUnary
  let encE := encPair encV encV
  have hG1 : ComputableInPolyTime (fun G : BipartitePermutationGraph ↦ G.1)
      encBipartitePermutationGraph encUnary :=
    ComputableInPolyTime.fst encUnary (encList encE)
  have hG2 : ComputableInPolyTime (fun G : BipartitePermutationGraph ↦ G.2)
      encBipartitePermutationGraph (encList encE) :=
    ComputableInPolyTime.snd encUnary (encList encE)
  have ht : ComputableInPolyTime (fun G : BipartitePermutationGraph ↦ 2 * G.1)
      encBipartitePermutationGraph encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hG1
  have hV : ComputableInPolyTime (fun G : BipartitePermutationGraph ↦ gridVerts (2 * G.1))
      encBipartitePermutationGraph (encList encV) :=
    computableInPolyTime_gridVerts.comp ht
  have hVV : ComputableInPolyTime
      (fun G : BipartitePermutationGraph ↦ listProd (gridVerts (2 * G.1)) (gridVerts (2 * G.1)))
      encBipartitePermutationGraph (encList encE) :=
    (computableInPolyTime_listProd encV encV).comp (hV.prod hV)
  have hedges : ComputableInPolyTime (fun G : BipartitePermutationGraph ↦
      (bpisToPermClique G).edges) encBipartitePermutationGraph (encList encE) := by
    unfold bpisToPermClique
    dsimp only
    refine ComputableInPolyTime.filterWithInput hVV ?_
    let encS := encPair encBipartitePermutationGraph encE
    have hpG : ComputableInPolyTime (fun x : BipartitePermutationGraph × ((ℕ × ℕ) × (ℕ × ℕ)) ↦ x.1)
        encS encBipartitePermutationGraph := ComputableInPolyTime.fst _ _
    have hpe : ComputableInPolyTime (fun x : BipartitePermutationGraph × ((ℕ × ℕ) × (ℕ × ℕ)) ↦ x.2)
        encS encE := ComputableInPolyTime.snd _ _
    have hn : ComputableInPolyTime (fun x : BipartitePermutationGraph × ((ℕ × ℕ) × (ℕ × ℕ)) ↦ x.1.1)
        encS encUnary := hG1.comp hpG
    have hlist : ComputableInPolyTime
        (fun x : BipartitePermutationGraph × ((ℕ × ℕ) × (ℕ × ℕ)) ↦ x.1.2)
        encS (encList encE) := hG2.comp hpG
    have he1 : ComputableInPolyTime
        (fun x : BipartitePermutationGraph × ((ℕ × ℕ) × (ℕ × ℕ)) ↦ x.2.1)
        encS encV := (ComputableInPolyTime.fst encV encV).comp hpe
    have he2 : ComputableInPolyTime
        (fun x : BipartitePermutationGraph × ((ℕ × ℕ) × (ℕ × ℕ)) ↦ x.2.2)
        encS encV := (ComputableInPolyTime.snd encV encV).comp hpe
    have hr₁ : ComputableInPolyTime
        (fun x : BipartitePermutationGraph × ((ℕ × ℕ) × (ℕ × ℕ)) ↦ x.2.1.1)
        encS encUnary := (ComputableInPolyTime.fst encUnary encUnary).comp he1
    have hc₁ : ComputableInPolyTime
        (fun x : BipartitePermutationGraph × ((ℕ × ℕ) × (ℕ × ℕ)) ↦ x.2.1.2)
        encS encUnary := (ComputableInPolyTime.snd encUnary encUnary).comp he1
    have hr₂ : ComputableInPolyTime
        (fun x : BipartitePermutationGraph × ((ℕ × ℕ) × (ℕ × ℕ)) ↦ x.2.2.1)
        encS encUnary := (ComputableInPolyTime.fst encUnary encUnary).comp he2
    have hc₂ : ComputableInPolyTime
        (fun x : BipartitePermutationGraph × ((ℕ × ℕ) × (ℕ × ℕ)) ↦ x.2.2.2)
        encS encUnary := (ComputableInPolyTime.snd encUnary encUnary).comp he2
    have h1 := ComputableInPolyTime.unary_lt' hr₁ hr₂
    have h2 := ComputableInPolyTime.decide_ne hc₁ hc₂
    have h3 := (ComputableInPolyTime.unary_lt' hr₁ hn).beq (ComputableInPolyTime.unary_lt' hc₁ hn)
    have h4 := (ComputableInPolyTime.unary_lt' hr₂ hn).beq (ComputableInPolyTime.unary_lt' hc₂ hn)
    have hpair : ComputableInPolyTime
        (fun x : BipartitePermutationGraph × ((ℕ × ℕ) × (ℕ × ℕ)) ↦
          ((x.2.1.1, x.2.1.2), (x.2.2.1 - x.1.1, x.2.2.2 - x.1.1))) encS encE :=
      (hr₁.prod hc₁).prod ((ComputableInPolyTime.unary_sub' hr₂ hn).prod
        (ComputableInPolyTime.unary_sub' hc₂ hn))
    have hmem := ComputableInPolyTime.decide_mem hlist hpair
    have h5 := ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.unary_lt' hr₁ hn)
          (ComputableInPolyTime.unary_le' hn hr₂)) hmem)
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and' h1 h2) h3) h4) h5
  exact computableInPolyTime_pcOfTuple.comp (ht.prod hedges)

/-- **Unconditional subexponential complexity transfer (Section 4.1, Proposition 1)**:
a `2^{o(t log₂ t)}`-time algorithm for `PermutationClique` yields a `2^{o(|V|)}`-time algorithm
for `ThreeColoring`. -/
theorem decidableInSubexpTime_threeColoring_of_permutationClique
    (h : DecidableInSubexpTime PermutationClique encPermutationClique
      (fun G ↦ G.t * Nat.log 2 G.t)) :
    DecidableInSubexpTime ThreeColoring encGraph (fun H ↦ H.vertices.length) := by
  have hbpis : DecidableInSubexpTime BipartitePermutationIndependentSet
      encBipartitePermutationGraph (fun G ↦ G.1 * Nat.log 2 G.1) := by
    refine h.of_reduction computableInPolyTime_bpisToPermClique
      (fun G ↦ (bpisToPermClique_mem_iff G).symm) (c := 4) fun G ↦ ?_
    change (2 * G.1) * Nat.log 2 (2 * G.1) ≤ 4 * (G.1 * Nat.log 2 G.1) + 4
    rcases le_or_gt G.1 1 with hG | hG
    · interval_cases G.1 <;> decide
    · have hlog : Nat.log 2 (2 * G.1) ≤ 2 * Nat.log 2 G.1 := by
        have h1 : Nat.log 2 (2 * G.1) = Nat.log 2 G.1 + 1 := by
          rw [Nat.mul_comm, Nat.log_mul_base Nat.one_lt_two (by omega)]
        have h2 : 1 ≤ Nat.log 2 G.1 := Nat.log_pos Nat.one_lt_two hG
        omega
      calc (2 * G.1) * Nat.log 2 (2 * G.1)
          ≤ (2 * G.1) * (2 * Nat.log 2 G.1) := Nat.mul_le_mul_left _ hlog
        _ ≤ 4 * (G.1 * Nat.log 2 G.1) + 4 := by
          rw [show (2 * G.1) * (2 * Nat.log 2 G.1) = 4 * (G.1 * Nat.log 2 G.1) by ring]; omega
  exact hbpis.threeColoring_of_bipartitePermutationIndependentSet

/-- **Section 4.1, Proposition 1 (`arXiv:2502.00841`, citing Lokshtanov–Marx–Saurabh 2018)**:
under ETH, `PermutationClique` is not solvable in time `2^{o(t log₂ t)}`. -/
theorem prop_permutationClique_eth (hETH : ETH) :
    ¬DecidableInSubexpTime PermutationClique encPermutationClique
      (fun G ↦ G.t * Nat.log 2 G.t) :=
  fun h ↦ hETH.not_decidableInSubexpTime_ThreeColoring_vertices
    (decidableInSubexpTime_threeColoring_of_permutationClique h)

/-! ### Proposition 2 (Section 4.1): Hardness of `(c log t)`-Position-Enhanced Permutation Clique -/

/-- Diagonal vertices `(t + d, t + d)` for `d ∈ [0, k)`. -/
private def diagVerts (t k : ℕ) : List (ℕ × ℕ) :=
  (List.range k).map fun d ↦ (t + d, t + d)

private theorem mem_diagVerts {t k : ℕ} {v : ℕ × ℕ} :
    v ∈ diagVerts t k ↔ t ≤ v.1 ∧ v.1 < t + k ∧ v.1 = v.2 := by
  simp only [diagVerts, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨d, hd, rfl⟩; exact ⟨Nat.le_add_right _ _, by omega, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨v.1 - t, by omega, by ext <;> dsimp only <;> omega⟩

private theorem computableInPolyTime_diagVerts :
    ComputableInPolyTime (fun p : ℕ × ℕ ↦ diagVerts p.1 p.2)
      (encPair encUnary encUnary) (encList (encPair encUnary encUnary)) := by
  unfold diagVerts
  refine ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.snd encUnary encUnary)) ?_
  have ht : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ ↦ x.1.1)
      (encPair (encPair encUnary encUnary) encUnary) encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp (ComputableInPolyTime.fst _ _)
  have hd : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ ↦ x.2)
      (encPair (encPair encUnary encUnary) encUnary) encUnary :=
    ComputableInPolyTime.snd _ _
  have hs := ComputableInPolyTime.unary_add' ht hd
  exact hs.prod hs

/-- Diagonal-clique padding of a `PermutationCliqueInstance` from grid size `t` to
`t' = max G.t N` (`arXiv:2502.00841` Section 4.1, proof of Proposition 2):
- preserves all edges of `G` inside `[0, t)^2`,
- connects every vertex `(i, j) ∈ [0, t)^2` to every diagonal vertex `(ℓ, ℓ)` with `t ≤ ℓ < t'`,
- connects every pair of distinct diagonal vertices `(ℓ₁, ℓ₁), (ℓ₂, ℓ₂)` with `t ≤ ℓ₁ < ℓ₂ < t'`. -/
def padPermClique (G : PermutationCliqueInstance) (N : ℕ) : PermutationCliqueInstance :=
  let t := G.t
  let t' := max t N
  let origEdges := G.edges.filter fun e ↦
    decide (e.1.1 < t) && decide (e.1.2 < t) && decide (e.2.1 < t) && decide (e.2.2 < t)
  let D := diagVerts t (t' - t)
  let crossEdges := listProd (gridVerts t) D
  let diagEdges := (listProd D D).filter fun e ↦ decide (e.1.1 < e.2.1)
  ⟨t', origEdges ++ (crossEdges ++ diagEdges)⟩

/-- Every endpoint of an edge in `padPermClique G N` is either inside `[0, G.t)^2` or on the
padded diagonal `(ℓ, ℓ)` with `G.t ≤ ℓ < max G.t N`. -/
private theorem padPermClique_adj_mem_allowed (G : PermutationCliqueInstance) (N : ℕ)
    {u v : ℕ × ℕ} (hadj : (padPermClique G N).adj u v) :
    (u.1 < G.t ∧ u.2 < G.t) ∨ (G.t ≤ u.1 ∧ u.1 = u.2) := by
  have hmem : ∀ a b : ℕ × ℕ, (a, b) ∈ (padPermClique G N).edges →
      ((a.1 < G.t ∧ a.2 < G.t) ∨ (G.t ≤ a.1 ∧ a.1 = a.2)) ∧
      ((b.1 < G.t ∧ b.2 < G.t) ∨ (G.t ≤ b.1 ∧ b.1 = b.2)) := by
    intro a b hab
    unfold padPermClique at hab
    simp only [List.mem_append, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
      mem_listProd, mem_gridVerts, mem_diagVerts] at hab
    rcases hab with ⟨_, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩ |
      ⟨⟨h1, h2⟩, ⟨h3, _, h4⟩⟩ | ⟨⟨⟨h1, _, h2⟩, ⟨h3, _, h4⟩⟩, _⟩
    · exact ⟨Or.inl ⟨h1, h2⟩, Or.inl ⟨h3, h4⟩⟩
    · exact ⟨Or.inl ⟨h1, h2⟩, Or.inr ⟨h3, h4⟩⟩
    · exact ⟨Or.inr ⟨h1, h2⟩, Or.inr ⟨h3, h4⟩⟩
  rcases hadj with h1 | h2
  · exact (hmem u v h1).1
  · exact (hmem v u h2).2

/-- Structural faithfulness of `padPermClique`: for any `N ≥ max G.t 2`:
1. Every permutation clique `σ'` in `padPermClique G N` fixes every `ℓ ≥ G.t`, maps `[0, G.t)`
   into `[0, G.t)`, and therefore satisfies `|σ'(r) - r| ≤ G.t` for all `r`.
2. `padPermClique G N` has a permutation clique iff `G` does. -/
theorem padPermClique_spec (G : PermutationCliqueInstance) {N : ℕ}
    (hNG : G.t ≤ N) (hN2 : 2 ≤ N) :
    (∀ σ' : Equiv.Perm (Fin (padPermClique G N).t), (padPermClique G N).IsPermClique σ' →
      ∀ r : Fin (padPermClique G N).t, Int.natAbs (((σ' r).val : ℤ) - (r.val : ℤ)) ≤ G.t) ∧
    (padPermClique G N ∈ PermutationClique ↔ G ∈ PermutationClique) := by
  have ht' : (padPermClique G N).t = N := by unfold padPermClique; dsimp only; omega
  have hdisp : ∀ σ' : Equiv.Perm (Fin (padPermClique G N).t),
      (padPermClique G N).IsPermClique σ' →
      (∀ r : Fin (padPermClique G N).t, G.t ≤ r.val → (σ' r).val = r.val) ∧
      (∀ r : Fin (padPermClique G N).t, r.val < G.t → (σ' r).val < G.t) := by
    intro σ' hσ'
    have hfix : ∀ r : Fin (padPermClique G N).t, G.t ≤ r.val → (σ' r).val = r.val := by
      intro r hr
      have hne_exists : ∃ r' : Fin (padPermClique G N).t, r ≠ r' := by
        by_cases h0 : r.val = 0
        · exact ⟨⟨1, by omega⟩, fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega⟩
        · exact ⟨⟨0, by omega⟩, fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega⟩
      obtain ⟨r', hrr'⟩ := hne_exists
      have hall := padPermClique_adj_mem_allowed G N (hσ' r r' hrr')
      rcases hall with ⟨hlt, _⟩ | ⟨_, heq⟩
      · omega
      · exact heq.symm
    refine ⟨hfix, fun r hr ↦ ?_⟩
    by_contra hge
    push Not at hge
    have hfix_img := hfix (σ' r) hge
    have h1 : σ' (σ' r) = σ' r := Fin.ext hfix_img
    have h2 : σ' r = r := σ'.injective h1
    omega
  refine ⟨fun σ' hσ' r ↦ ?_, ?_⟩
  · obtain ⟨hfix, hlt⟩ := hdisp σ' hσ'
    by_cases hr : r.val < G.t
    · have := hlt r hr; omega
    · have := hfix r (by omega); omega
  · constructor
    · rintro ⟨σ', hσ'⟩
      obtain ⟨hfix, hlt⟩ := hdisp σ' hσ'
      let f : Fin G.t → Fin G.t :=
        fun i ↦ ⟨(σ' ⟨i.val, by omega⟩).val, hlt ⟨i.val, by omega⟩ i.isLt⟩
      have hf_inj : Function.Injective f := fun i j hij ↦ by
        have hval : (f i).val = (f j).val := congrArg Fin.val hij
        have h1 : σ' ⟨i.val, by omega⟩ = σ' ⟨j.val, by omega⟩ := Fin.ext hval
        have h2 := σ'.injective h1
        have hv := congrArg Fin.val h2
        exact Fin.ext hv
      let σ : Equiv.Perm (Fin G.t) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
      refine ⟨σ, fun i j hij ↦ ?_⟩
      have hij' : (⟨i.val, by omega⟩ : Fin (padPermClique G N).t) ≠ ⟨j.val, by omega⟩ :=
        fun h ↦ hij (Fin.ext (by have hv := congrArg Fin.val h; exact hv))
      have hadj := hσ' ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij'
      have hσi : (σ i).val = (σ' ⟨i.val, by omega⟩).val := rfl
      have hσj : (σ j).val = (σ' ⟨j.val, by omega⟩).val := rfl
      rw [hσi, hσj]
      have hmem_orig : ∀ a b : ℕ × ℕ, a.1 < G.t → b.1 < G.t →
          (a, b) ∈ (padPermClique G N).edges → (a, b) ∈ G.edges := by
        intro a b ha hb hab
        unfold padPermClique at hab
        simp only [List.mem_append, List.mem_filter, mem_listProd, mem_gridVerts,
          mem_diagVerts] at hab
        rcases hab with ⟨he, _⟩ | ⟨_, ⟨hb_ge, _, _⟩⟩ | ⟨⟨⟨ha_ge, _, _⟩, _⟩, _⟩
        · exact he
        · omega
        · omega
      rcases hadj with h1 | h2
      · exact Or.inl (hmem_orig _ _ i.isLt j.isLt h1)
      · exact Or.inr (hmem_orig _ _ j.isLt i.isLt h2)
    · rintro ⟨σ, hσ⟩
      let f : Fin (padPermClique G N).t → Fin (padPermClique G N).t := fun r ↦
        if hr : r.val < G.t then ⟨(σ ⟨r.val, hr⟩).val, by omega⟩ else r
      have hf_inj : Function.Injective f := by
        intro r₁ r₂ heq
        have hval : (f r₁).val = (f r₂).val := congrArg Fin.val heq
        dsimp only [f] at hval
        split_ifs at hval with h1 h2 h2'
        · have hfin : (⟨r₁.val, h1⟩ : Fin G.t) = ⟨r₂.val, h2⟩ := σ.injective (Fin.ext hval)
          exact Fin.ext (by have hv := congrArg Fin.val hfin; exact hv)
        · dsimp only at hval; have := (σ ⟨r₁.val, h1⟩).isLt; omega
        · dsimp only at hval; have := (σ ⟨r₂.val, h2'⟩).isLt; omega
        · exact Fin.ext hval
      let σ' : Equiv.Perm (Fin (padPermClique G N).t) :=
        Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
      refine ⟨σ', fun r₁ r₂ hne ↦ ?_⟩
      change (padPermClique G N).adj (r₁.val, (f r₁).val) (r₂.val, (f r₂).val)
      have hmax : max G.t N = N := max_eq_right hNG
      have htN : (padPermClique G N).t = N := by unfold padPermClique; dsimp only; omega
      have hr₁N : r₁.val < N := by have := r₁.isLt; omega
      have hr₂N : r₂.val < N := by have := r₂.isLt; omega
      by_cases h1 : r₁.val < G.t <;> by_cases h2 : r₂.val < G.t
      · simp only [f, h1, h2, ↓reduceDIte]
        have hne' : (⟨r₁.val, h1⟩ : Fin G.t) ≠ ⟨r₂.val, h2⟩ :=
          fun h ↦ hne (Fin.ext (by have hv := congrArg Fin.val h; exact hv))
        have hadj := hσ ⟨r₁.val, h1⟩ ⟨r₂.val, h2⟩ hne'
        rcases hadj with ha | hb
        · left; unfold padPermClique
          refine List.mem_append_left _ (List.mem_filter.mpr ⟨ha, ?_⟩)
          simp [h1, h2, (σ ⟨r₁.val, h1⟩).isLt, (σ ⟨r₂.val, h2⟩).isLt]
        · right; unfold padPermClique
          refine List.mem_append_left _ (List.mem_filter.mpr ⟨hb, ?_⟩)
          simp [h1, h2, (σ ⟨r₁.val, h1⟩).isLt, (σ ⟨r₂.val, h2⟩).isLt]
      · simp only [f, h1, h2, ↓reduceDIte]
        left; unfold padPermClique
        refine List.mem_append_right _ (List.mem_append_left _ ?_)
        simp only [mem_listProd, mem_gridVerts, mem_diagVerts, hmax]
        exact ⟨⟨h1, (σ ⟨r₁.val, h1⟩).isLt⟩, ⟨by omega, by omega, trivial⟩⟩
      · simp only [f, h1, h2, ↓reduceDIte]
        right; unfold padPermClique
        refine List.mem_append_right _ (List.mem_append_left _ ?_)
        simp only [mem_listProd, mem_gridVerts, mem_diagVerts, hmax]
        exact ⟨⟨h2, (σ ⟨r₂.val, h2⟩).isLt⟩, ⟨by omega, by omega, trivial⟩⟩
      · simp only [f, h1, h2, ↓reduceDIte]
        rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
        · left; unfold padPermClique
          refine List.mem_append_right _ (List.mem_append_right _ ?_)
          simp only [List.mem_filter, mem_listProd, mem_diagVerts, hmax]
          exact ⟨⟨⟨by omega, by omega, trivial⟩, ⟨by omega, by omega, trivial⟩⟩, by simp [hlt]⟩
        · right; unfold padPermClique
          refine List.mem_append_right _ (List.mem_append_right _ ?_)
          simp only [List.mem_filter, mem_listProd, mem_diagVerts, hmax]
          exact ⟨⟨⟨by omega, by omega, trivial⟩, ⟨by omega, by omega, trivial⟩⟩, by simp [hgt]⟩

/-- `padPermClique` is computable in polynomial time when `N` is given in unary. -/
theorem computableInPolyTime_padPermClique :
    ComputableInPolyTime (fun p : PermutationCliqueInstance × ℕ ↦ padPermClique p.1 p.2)
      (encPair encPermutationClique encUnary) encPermutationClique := by
  let encV := encPair encUnary encUnary
  let encE := encPair encV encV
  let encIn := encPair encPermutationClique encUnary
  have hG : ComputableInPolyTime (fun p : PermutationCliqueInstance × ℕ ↦ p.1)
      encIn encPermutationClique := ComputableInPolyTime.fst encPermutationClique encUnary
  have hN : ComputableInPolyTime (fun p : PermutationCliqueInstance × ℕ ↦ p.2)
      encIn encUnary := ComputableInPolyTime.snd encPermutationClique encUnary
  have ht : ComputableInPolyTime (fun p : PermutationCliqueInstance × ℕ ↦ p.1.t)
      encIn encUnary := computableInPolyTime_pc_t.comp hG
  have hedges : ComputableInPolyTime (fun p : PermutationCliqueInstance × ℕ ↦ p.1.edges)
      encIn (encList encE) := computableInPolyTime_pc_edges.comp hG
  have ht' : ComputableInPolyTime (fun p : PermutationCliqueInstance × ℕ ↦ max p.1.t p.2)
      encIn encUnary := ComputableInPolyTime.unary_max.comp (ht.prod hN)
  have hdiff : ComputableInPolyTime (fun p : PermutationCliqueInstance × ℕ ↦ max p.1.t p.2 - p.1.t)
      encIn encUnary := ComputableInPolyTime.unary_sub' ht' ht
  have horig : ComputableInPolyTime (fun p : PermutationCliqueInstance × ℕ ↦
      p.1.edges.filter fun e ↦
        decide (e.1.1 < p.1.t) && decide (e.1.2 < p.1.t) &&
          decide (e.2.1 < p.1.t) && decide (e.2.2 < p.1.t))
      encIn (encList encE) := by
    refine ComputableInPolyTime.filterWithInput hedges ?_
    let encS := encPair encIn encE
    have hpt : ComputableInPolyTime (fun x : (PermutationCliqueInstance × ℕ) ×
        ((ℕ × ℕ) × (ℕ × ℕ)) ↦ x.1.1.t) encS encUnary :=
      ht.comp (ComputableInPolyTime.fst encIn encE)
    have hpe : ComputableInPolyTime (fun x : (PermutationCliqueInstance × ℕ) ×
        ((ℕ × ℕ) × (ℕ × ℕ)) ↦ x.2) encS encE := ComputableInPolyTime.snd encIn encE
    have he1 := (ComputableInPolyTime.fst encV encV).comp hpe
    have he2 := (ComputableInPolyTime.snd encV encV).comp hpe
    have he11 := (ComputableInPolyTime.fst encUnary encUnary).comp he1
    have he12 := (ComputableInPolyTime.snd encUnary encUnary).comp he1
    have he21 := (ComputableInPolyTime.fst encUnary encUnary).comp he2
    have he22 := (ComputableInPolyTime.snd encUnary encUnary).comp he2
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.unary_lt' he11 hpt)
          (ComputableInPolyTime.unary_lt' he12 hpt))
        (ComputableInPolyTime.unary_lt' he21 hpt))
      (ComputableInPolyTime.unary_lt' he22 hpt)
  have hD : ComputableInPolyTime (fun p : PermutationCliqueInstance × ℕ ↦
      diagVerts p.1.t (max p.1.t p.2 - p.1.t)) encIn (encList encV) :=
    computableInPolyTime_diagVerts.comp (ht.prod hdiff)
  have hcross : ComputableInPolyTime (fun p : PermutationCliqueInstance × ℕ ↦
      listProd (gridVerts p.1.t) (diagVerts p.1.t (max p.1.t p.2 - p.1.t)))
      encIn (encList encE) :=
    (computableInPolyTime_listProd encV encV).comp
      ((computableInPolyTime_gridVerts.comp ht).prod hD)
  have hdiag : ComputableInPolyTime (fun p : PermutationCliqueInstance × ℕ ↦
      (listProd (diagVerts p.1.t (max p.1.t p.2 - p.1.t))
        (diagVerts p.1.t (max p.1.t p.2 - p.1.t))).filter fun e ↦ decide (e.1.1 < e.2.1))
      encIn (encList encE) := by
    have hDD := (computableInPolyTime_listProd encV encV).comp (hD.prod hD)
    have hfilt : ComputableInPolyTime (List.filter fun e : (ℕ × ℕ) × (ℕ × ℕ) ↦
        decide (e.1.1 < e.2.1)) (encList encE) (encList encE) :=
      ComputableInPolyTime.filter <|
        ComputableInPolyTime.unary_lt'
          ((ComputableInPolyTime.fst encUnary encUnary).comp (ComputableInPolyTime.fst encV encV))
          ((ComputableInPolyTime.fst encUnary encUnary).comp (ComputableInPolyTime.snd encV encV))
    exact hfilt.comp hDD
  have hall : ComputableInPolyTime (fun p : PermutationCliqueInstance × ℕ ↦
      ((padPermClique p.1 p.2).t, (padPermClique p.1 p.2).edges)) encIn encPCTuple := by
    unfold padPermClique
    exact ht'.prod ((ComputableInPolyTime.listAppend encE).comp
      (horig.prod ((ComputableInPolyTime.listAppend encE).comp (hcross.prod hdiag))))
  exact computableInPolyTime_pcOfTuple.comp hall

/-- **Unconditional complexity transfer (Section 4.1, Proposition 2, promise form)**:
for any `c > 0`, if `(c log₂ t)`-Position-Enhanced Permutation Clique is solvable in polynomial
time (even merely on the promise set `PromisePermClique c`), then `ThreeColoring` is decidable in
subexponential time `2^{o(|V|)}`. -/
theorem decidableInSubexpTime_threeColoring_of_posEnhancedPermClique {c : ℝ} (hc : 0 < c)
    (hsol : SolvableInPolyTimeOn encPermutationClique (PromisePermClique c) PermutationClique) :
    DecidableInSubexpTime ThreeColoring encGraph (fun H ↦ H.vertices.length) := by
  obtain ⟨alg, halg, hdec⟩ := hsol
  set K_c : ℕ := Nat.ceil (1 / c) + 1
  let Ψ : PermutationCliqueInstance × ℕ → Bool := fun p ↦ alg (padPermClique p.1 p.2)
  have hΨ : ComputableInPolyTime Ψ (encPair encPermutationClique encUnary) encBool :=
    halg.comp computableInPolyTime_padPermClique
  let ν : PermutationCliqueInstance → ℕ := fun G ↦ K_c * G.t + 1
  have hν : ComputableInPolyTime ν encPermutationClique encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const K_c) computableInPolyTime_pc_t)
      (ComputableInPolyTime.const 1)
  have hA : ∀ G : PermutationCliqueInstance, G ∈ PermutationClique ↔ Ψ (G, 2 ^ ν G) = true := by
    intro G
    set N : ℕ := 2 ^ ν G
    have hKc1 : 1 ≤ K_c := Nat.succ_pos _
    have hNG : G.t ≤ N := by
      have h1 : G.t < 2 ^ G.t := Nat.lt_two_pow_self
      have h2 : 2 ^ G.t ≤ 2 ^ ν G := Nat.pow_le_pow_right (by omega) (by dsimp only [ν]; nlinarith)
      omega
    have hN2 : 2 ≤ N := by
      have : 1 ≤ ν G := by dsimp only [ν]; omega
      exact (show 2 = 2 ^ 1 by norm_num).le.trans (Nat.pow_le_pow_right (by omega) this)
    obtain ⟨hdisp, hiff⟩ := padPermClique_spec G hNG hN2
    have hprom : padPermClique G N ∈ PromisePermClique c := by
      intro hmem
      obtain ⟨σ', hσ'⟩ := hmem
      refine ⟨σ', fun r ↦ ?_, hσ'⟩
      have hd := hdisp σ' hσ' r
      have ht'_eq : ((padPermClique G N).t : ℝ) = (2 : ℝ) ^ (ν G : ℕ) := by
        have : (padPermClique G N).t = N := by unfold padPermClique; dsimp only; omega
        rw [this]; dsimp only [N]; push_cast; rfl
      have hlogb : Real.logb 2 ((padPermClique G N).t : ℝ) = (ν G : ℝ) := by
        rw [ht'_eq, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
      rw [hlogb]
      have hKc_ge : 1 / c ≤ (K_c : ℝ) :=
        (Nat.le_ceil (1 / c)).trans (by dsimp only [K_c]; push_cast; linarith)
      have hcK : (1 : ℝ) ≤ c * (K_c : ℝ) := by
        have := (div_le_iff₀ hc).mp hKc_ge
        linarith
      have hGt_le : (G.t : ℝ) ≤ c * (ν G : ℝ) := by
        dsimp only [ν]
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) G.t]
      exact (Nat.cast_le.mpr hd).trans hGt_le
    exact hiff.symm.trans (hdec (padPermClique G N) hprom)
  obtain ⟨δ, hδ_exp⟩ := DecidableInExpTime.of_computableInPolyTime_pad hΨ hν
    (μ := ν) (fun _ ↦ le_rfl) hA
  have hδ_nn : 0 ≤ max δ 0 := le_max_right δ 0
  have hδ'_exp : DecidableInExpTime PermutationClique encPermutationClique ν (max δ 0) :=
    hδ_exp.mono (le_max_left δ 0)
  have ht_exp : DecidableInExpTime PermutationClique encPermutationClique
      PermutationCliqueInstance.t ((K_c + 1 : ℕ) * max δ 0) :=
    hδ'_exp.mono_measure (c := K_c + 1) (fun G ↦ by dsimp only [ν]; nlinarith) hδ_nn
  have hsub := decidableInSubexpTime_mul_log_of_expTime (by positivity) ht_exp
  exact decidableInSubexpTime_threeColoring_of_permutationClique hsub

/-- **Section 4.1, Proposition 2 (`arXiv:2502.00841`, promise form)**:
under ETH, for every `c > 0`, `(c log₂ t)`-Position-Enhanced Permutation Clique is not solvable in
polynomial time (even on the promise set `PromisePermClique c`). -/
theorem prop_posEnhancedPermClique_promise_eth (hETH : ETH) {c : ℝ} (hc : 0 < c) :
    ¬SolvableInPolyTimeOn encPermutationClique (PromisePermClique c) PermutationClique :=
  fun h ↦ hETH.not_decidableInSubexpTime_ThreeColoring_vertices
    (decidableInSubexpTime_threeColoring_of_posEnhancedPermClique hc h)

/-- **Section 4.1, Proposition 2 (`arXiv:2502.00841`, decision-problem form)**:
under ETH, for every `c > 0`, `PositionEnhancedPermutationClique c ∉ P encPermutationClique`. -/
theorem prop_posEnhancedPermClique_eth (hETH : ETH) {c : ℝ} (hc : 0 < c) :
    PositionEnhancedPermutationClique c ∉ P encPermutationClique := by
  intro hP
  refine prop_posEnhancedPermClique_promise_eth hETH hc ?_
  obtain ⟨alg, halg, hdec⟩ := hP
  refine ⟨alg, halg, fun G hprom ↦ ?_⟩
  have hiff : G ∈ PermutationClique ↔ G ∈ PositionEnhancedPermutationClique c :=
    ⟨hprom, fun ⟨σ, _, hcl⟩ ↦ ⟨σ, hcl⟩⟩
  exact hiff.trans (hdec G)

/-! ### Non-Degenerate Intended-Domain Witness (`t = 4`, `σ ≠ 1`) -/

/-- Explicit non-degenerate `t = 4` witness (`σ = Equiv.swap 0 2 ≠ 1`, `c = 1`):
`G ∈ PermutationClique` and `G ∈ PositionEnhancedPermutationClique 1`. -/
theorem nondegenerate_witness_permClique :
    ∃ (G : PermutationCliqueInstance) (σ : Equiv.Perm (Fin G.t)),
      G.t = 4 ∧ σ ≠ 1 ∧ G.IsPermClique σ ∧ G ∈ PositionEnhancedPermutationClique 1 := by
  let σ₀ : Equiv.Perm (Fin 4) := Equiv.swap 0 2
  let E : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
    (List.finRange 4).flatMap fun i ↦
      (List.finRange 4).flatMap fun j ↦
        if i < j then [((i.val, (σ₀ i).val), (j.val, (σ₀ j).val))] else []
  let G : PermutationCliqueInstance := ⟨4, E⟩
  have hne : σ₀ ≠ 1 := by
    intro h
    have := congrArg (fun π : Equiv.Perm (Fin 4) ↦ π 0) h
    simp [σ₀] at this
  have hcl : G.IsPermClique σ₀ := by
    intro i j hij
    rcases lt_or_gt_of_ne (fun h ↦ hij (Fin.ext h)) with hlt | hgt
    · left
      change ((i.val, (σ₀ i).val), (j.val, (σ₀ j).val)) ∈ E
      simp only [E, List.mem_flatMap, List.mem_finRange, true_and]
      have hlt' : i < j := hlt
      exact ⟨i, j, by simp [hlt']⟩
    · right
      change ((j.val, (σ₀ j).val), (i.val, (σ₀ i).val)) ∈ E
      simp only [E, List.mem_flatMap, List.mem_finRange, true_and]
      have hgt' : j < i := hgt
      exact ⟨j, i, by simp [hgt']⟩
  have hdisp : ∀ i : Fin 4,
      (Int.natAbs (((σ₀ i).val : ℤ) - (i.val : ℤ)) : ℝ) ≤ 1 * Real.logb 2 (4 : ℝ) := by
    have hlog4 : Real.logb 2 (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      norm_num
    intro i
    rw [hlog4, one_mul]
    have hnat : Int.natAbs (((σ₀ i).val : ℤ) - (i.val : ℤ)) ≤ 2 := by
      fin_cases i <;> decide
    exact_mod_cast hnat
  exact ⟨G, σ₀, rfl, hne, hcl, ⟨σ₀, hdisp, hcl⟩⟩

end Papers.arxiv_2502_00841
