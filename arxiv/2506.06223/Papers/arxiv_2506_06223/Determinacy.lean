module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Berthon, Joost-Pieter Katoen, Zihan
   Zhou, "A Direct Reduction from Stochastic Parity Games to Simple Stochastic Games",
   arXiv:2506.06223, https://arxiv.org/abs/2506.06223. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_06223.GadgetBounds
public import Papers.arxiv_2506_06223.ParityMDP
public import Papers.arxiv_2506_06223.ReachabilityDeterminacy

import Mathlib.Data.Fintype.Prod

/-!
# Quantitative Gadget Corollaries and Pure Memoryless Determinacy for SPGs

This module formalizes:

1. **Corollaries `coro:actual-crosspath` and `coro:actual-wineven`** (Appendix A.5,
   `main.tex:1933–2008`): explicit lower bounds on `crossPathBound` and `winEvenBound` in terms
   of `α_0` and `α_{k+1} / α_k`, together with the general parameter arrangement bounds used both
   here and in Lemma `lm:ar-alpha`.
2. **Theorem 4 (`th:determinacy`)** and **Corollary 5 (`corollary:pms`)** for all finite-state
   stochastic parity games (SPGs) and stochastic reachability games (SRGs / SSGs), proved
   unconditionally under standard Lean axioms by combining SRG pure memoryless determinacy
   (`srg_pure_memoryless_determinacy`), the gadget interval bounds (`GadgetBounds`), and parity
   MDP pure memoryless best responses (`ParityMDP`).

## Main results

* `actual_crosspath_bound`, `actual_crosspath_of_le`, `actual_crosspath`: Corollary
  `coro:actual-crosspath`.
* `actual_wineven_bound`, `actual_wineven_even_of_le`, `actual_wineven_odd_of_le`,
  `actual_wineven_even`, `actual_wineven_odd`: Corollary `coro:actual-wineven`.
* `arrange_alpha_crosspath_bound`, `arrange_alpha_wineven_bound`: general threshold bounds for
  `α_0` and `α_{k+1} / α_k`.
* `gadget_order_preservation`: strict order preservation from SPG to gadget SSG across an `ε`-gap.
* `spg_pure_memoryless_determinacy`, `spg_determinacy`: Theorem 4 (`th:determinacy`) and
  Corollary 5 (`corollary:pms`) for finite-state SPGs.
-/

namespace Papers.arxiv_2506_06223

open MeasureTheory ProbabilityTheory

public section

section AlgebraicBounds

/-- Bernoulli's inequality in the form `1 - n * a ≤ (1 - a) ^ n` for `0 ≤ a ≤ 1`. -/
theorem one_sub_nat_mul_le_pow {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * a ≤ (1 - a) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1a : 0 ≤ 1 - a := sub_nonneg.mpr ha1
    calc 1 - ((k + 1 : ℕ) : ℝ) * a
        ≤ (1 - (k : ℝ) * a) * (1 - a) := by
          push_cast
          have hsq : 0 ≤ (k : ℝ) * (a * a) := mul_nonneg (Nat.cast_nonneg k) (mul_nonneg ha0 ha0)
          nlinarith
      _ ≤ (1 - a) ^ k * (1 - a) := mul_le_mul_of_nonneg_right ih h1a
      _ = (1 - a) ^ (k + 1) := by rw [pow_succ]

/-- For every `n ≥ 1` and `s ∈ [0, 1/2]`, `(n + 1) * s ^ n ≤ 1`. -/
theorem nat_add_one_mul_pow_le_one {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    ((n : ℝ) + 1) * s ^ n ≤ 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [Nat.zero_add, Nat.cast_one, pow_one]
      linarith
    | succ k =>
      have hk : ((k + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((k + 1 : ℕ) : ℝ) + 1 := by
        push_cast; linarith
      have ih' := ih (Nat.succ_le_succ (Nat.zero_le k))
      have hsm : 0 ≤ s ^ (k + 1) := pow_nonneg hs0 (k + 1)
      have hfac : (((k + 1 + 1 : ℕ) : ℝ) + 1) * s ≤ ((k + 1 : ℕ) : ℝ) + 1 := by
        push_cast
        have h1 : ((k : ℝ) + 1 + 1 + 1) * s ≤ ((k : ℝ) + 1 + 1 + 1) * (1 / 2) :=
          mul_le_mul_of_nonneg_left hs1 (by positivity)
        linarith
      calc (((k + 1 + 1 : ℕ) : ℝ) + 1) * s ^ (k + 1 + 1)
          = ((((k + 1 + 1 : ℕ) : ℝ) + 1) * s) * s ^ (k + 1) := by rw [pow_succ]; ring
        _ ≤ (((k + 1 : ℕ) : ℝ) + 1) * s ^ (k + 1) := mul_le_mul_of_nonneg_right hfac hsm
        _ ≤ 1 := ih'

/-- **Corollary `coro:actual-crosspath` (numeric form, `main.tex:1933–1950`)**:
For `n ≥ 1`, `s ∈ (0, 1/2]`, and `α₀ ∈ (0, 1)`,
`(s^n * (1 - α₀)^(n+1)) / (2 * α₀ + s^n * (1 - α₀)^(n+1)) < crossPathBound n s α₀`. -/
theorem actual_crosspath_bound {n : ℕ} (hn : 1 ≤ n) {s α₀ : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1 / 2) (hα0 : 0 < α₀) (hα1 : α₀ < 1) :
    (s ^ n * (1 - α₀) ^ (n + 1)) / (2 * α₀ + s ^ n * (1 - α₀) ^ (n + 1)) <
      crossPathBound n s α₀ := by
  rw [crossPathBound_eq_sinkLowerBound hn, sinkLowerBound_eq]
  dsimp only
  rw [sinkLowerBound_denom_eq]
  have hs_lt1 : s < 1 := by linarith
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs_lt1
  have h1a_pos : 0 < 1 - α₀ := sub_pos.mpr hα1
  let s₀ := s * (1 - α₀)
  have hs₀_pow : s₀ ^ (n - 1) * s₀ = s ^ n * (1 - α₀) ^ n := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
    dsimp only [s₀]
    rw [mul_pow]
  have hnum : (1 - s₀) * s₀ ^ (n - 1) * s₀ =
      (1 - s * (1 - α₀)) * (s ^ n * (1 - α₀) ^ n) := by
    rw [mul_assoc, hs₀_pow]
  have hden : α₀ * (1 - s₀ ^ (n - 1)) + (1 - s₀) * (1 - (1 - s) * (1 - α₀)) * s₀ ^ (n - 1) =
      α₀ + (1 - s) * s ^ n * (1 - α₀) ^ (n + 1) := by
    have hstep : (1 - s₀) * (1 - (1 - s) * (1 - α₀)) = α₀ + (1 - s) * (1 - α₀) * s₀ := by
      dsimp only [s₀]; ring
    rw [hstep]
    have hmul : (1 - s) * (1 - α₀) * s₀ * s₀ ^ (n - 1) =
        (1 - s) * s ^ n * (1 - α₀) ^ (n + 1) := by
      calc (1 - s) * (1 - α₀) * s₀ * s₀ ^ (n - 1)
          = (1 - s) * (1 - α₀) * (s₀ ^ (n - 1) * s₀) := by ring
        _ = (1 - s) * (1 - α₀) * (s ^ n * (1 - α₀) ^ n) := by rw [hs₀_pow]
        _ = (1 - s) * s ^ n * ((1 - α₀) ^ n * (1 - α₀)) := by ring
        _ = (1 - s) * s ^ n * (1 - α₀) ^ (n + 1) := by rw [pow_succ]
    linarith
  rw [hnum, hden]
  have hterm_pos : 0 < s ^ n * (1 - α₀) ^ (n + 1) :=
    mul_pos (pow_pos hs0 n) (pow_pos h1a_pos (n + 1))
  have hd1_pos : 0 < 2 * α₀ + s ^ n * (1 - α₀) ^ (n + 1) := by linarith
  have hd2_pos : 0 < α₀ + (1 - s) * s ^ n * (1 - α₀) ^ (n + 1) := by
    have : 0 < (1 - s) * (s ^ n * (1 - α₀) ^ (n + 1)) := mul_pos h1s_pos hterm_pos
    linarith
  have hstrict : (1 - s) * (1 - α₀) < 1 - s * (1 - α₀) := by linarith
  have hmid1 : ((1 - s) * s ^ n * (1 - α₀) ^ (n + 1)) /
      (α₀ + (1 - s) * s ^ n * (1 - α₀) ^ (n + 1)) <
      ((1 - s * (1 - α₀)) * (s ^ n * (1 - α₀) ^ n)) /
      (α₀ + (1 - s) * s ^ n * (1 - α₀) ^ (n + 1)) := by
    rw [div_lt_div_iff_of_pos_right hd2_pos]
    have h1 : (1 - s) * s ^ n * (1 - α₀) ^ (n + 1) =
        ((1 - s) * (1 - α₀)) * (s ^ n * (1 - α₀) ^ n) := by
      rw [pow_succ]; ring
    rw [h1]
    exact mul_lt_mul_of_pos_right hstrict (mul_pos (pow_pos hs0 n) (pow_pos h1a_pos n))
  have hmid2 : (s ^ n * (1 - α₀) ^ (n + 1)) / (2 * α₀ + s ^ n * (1 - α₀) ^ (n + 1)) ≤
      ((1 - s) * s ^ n * (1 - α₀) ^ (n + 1)) /
      (α₀ + (1 - s) * s ^ n * (1 - α₀) ^ (n + 1)) := by
    rw [div_le_div_iff₀ hd1_pos hd2_pos]
    have h2s : 1 ≤ 2 * (1 - s) := by linarith
    have hdiff : ((1 - s) * s ^ n * (1 - α₀) ^ (n + 1)) * (2 * α₀ + s ^ n * (1 - α₀) ^ (n + 1)) -
        (s ^ n * (1 - α₀) ^ (n + 1)) * (α₀ + (1 - s) * s ^ n * (1 - α₀) ^ (n + 1)) =
        (s ^ n * (1 - α₀) ^ (n + 1)) * α₀ * (2 * (1 - s) - 1) := by
      ring
    have hnn : 0 ≤ (s ^ n * (1 - α₀) ^ (n + 1)) * α₀ * (2 * (1 - s) - 1) :=
      mul_nonneg (mul_nonneg (le_of_lt hterm_pos) (le_of_lt hα0)) (by linarith)
    linarith
  exact lt_of_le_of_lt hmid2 hmid1

/-- **Corollary `coro:actual-crosspath`** for any lower bound `s ∈ (0, 1/2]` with `s ≤ δ_min`. -/
theorem actual_crosspath_of_le {V : Type*} [Fintype V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (G : StochasticArena V) (p : V → ℕ)
    (α : ℕ → ℝ) (hα0 : ∀ k, 0 < α k) (hα1 : ∀ k, α k < 1) (hα_anti : Antitone α)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 2) (hs_le : s ≤ deltaMin G)
    (σ : PureMemorylessEve G) (γ : PureMemorylessAdam G) (v : V) :
    (s ^ Fintype.card V * (1 - α 0) ^ (Fintype.card V + 1)) /
      (2 * α 0 + s ^ Fintype.card V * (1 - α 0) ^ (Fintype.card V + 1)) <
      reachProb (gadgetMC G p α hα0 hα1 σ γ) (pBSCC (bsccUnion (inducedMC G σ γ))) (.bar v) := by
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  exact lt_of_lt_of_le (actual_crosspath_bound hn1 hs0 hs1 (hα0 0) (hα1 0))
    (formal_crosspath_of_le G p α hα0 hα1 hα_anti hs0 (by linarith) hs_le σ γ v)

/-- **Corollary `coro:actual-crosspath` (`main.tex:1933–1938`)** specialized to `s = δ_min`. -/
theorem actual_crosspath {V : Type*} [Fintype V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (G : StochasticArena V) (p : V → ℕ) (α : ℕ → ℝ)
    (hα0 : ∀ k, 0 < α k) (hα1 : ∀ k, α k < 1) (hα_anti : Antitone α)
    (hδhalf : deltaMin G ≤ 1 / 2) (σ : PureMemorylessEve G) (γ : PureMemorylessAdam G) (v : V) :
    (deltaMin G ^ Fintype.card V * (1 - α 0) ^ (Fintype.card V + 1)) /
      (2 * α 0 + deltaMin G ^ Fintype.card V * (1 - α 0) ^ (Fintype.card V + 1)) <
      reachProb (gadgetMC G p α hα0 hα1 σ γ) (pBSCC (bsccUnion (inducedMC G σ γ))) (.bar v) :=
  actual_crosspath_of_le G p α hα0 hα1 hα_anti (deltaMin_pos G) hδhalf le_rfl σ γ v

/-- **Corollary `coro:actual-wineven` (numeric form, `main.tex:1986–2008`)**:
For `n ≥ 1`, `s ∈ (0, 1/2]`, and `0 < αkp ≤ αk < 1`,
`(s^n * (1 - s) - αkp / αk) / (s^n * (1 - s) + αkp / αk) < winEvenBound n s αk αkp`. -/
theorem actual_wineven_bound {n : ℕ} (hn : 1 ≤ n) {s αk αkp : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1 / 2) (hαkp0 : 0 < αkp) (hαle : αkp ≤ αk) (hαk1 : αk < 1) :
    (s ^ n * (1 - s) - αkp / αk) / (s ^ n * (1 - s) + αkp / αk) <
      winEvenBound n s αk αkp := by
  have hs_lt1 : s < 1 := by linarith
  have hαk0 : 0 < αk := lt_of_lt_of_le hαkp0 hαle
  have hαkp1 : αkp < 1 := lt_of_le_of_lt hαle hαk1
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs_lt1
  have h1akp_pos : 0 < 1 - αkp := sub_pos.mpr hαkp1
  let x₂ := s * (1 - αkp)
  let x₅ := s * (1 - αk) + (1 - s) * (1 - αkp)
  have hx₂0 : 0 < x₂ := mul_pos hs0 h1akp_pos
  have hx₂1 : x₂ < 1 := by
    dsimp only [x₂]; nlinarith
  have hx₅1 : x₅ < 1 := by
    dsimp only [x₅]
    have h1 : s * (1 - αk) < s := by nlinarith
    have h2 : (1 - s) * (1 - αkp) < 1 - s := by nlinarith
    linarith
  rw [winEvenBound_eq_sinkLowerBound hn]
  have hwb_pos : 0 < (1 - αkp) * sinkLowerBound (n - 1) αkp x₂ x₅ (s * αk) :=
    mul_pos h1akp_pos (sinkLowerBound_pos (n - 1) (le_of_lt hαkp0) hx₂0 hx₂1 hx₅1
      (mul_pos hs0 hαk0))
  have hE_pos : 0 < s ^ n * (1 - s) * αk := mul_pos (mul_pos (pow_pos hs0 n) h1s_pos) hαk0
  have hdenR_pos : 0 < s ^ n * (1 - s) + αkp / αk :=
    add_pos (mul_pos (pow_pos hs0 n) h1s_pos) (div_pos hαkp0 hαk0)
  by_cases hnumR : s ^ n * (1 - s) * αk ≤ αkp
  · have hle0 : (s ^ n * (1 - s) - αkp / αk) / (s ^ n * (1 - s) + αkp / αk) ≤ 0 := by
      refine div_nonpos_of_nonpos_of_nonneg ?_ (le_of_lt hdenR_pos)
      rw [sub_nonpos, le_div_iff₀ hαk0]
      linarith
    exact lt_of_le_of_lt hle0 hwb_pos
  · push Not at hnumR
    rw [sinkLowerBound_eq]
    dsimp only
    rw [sinkLowerBound_denom_eq]
    have hD_pos : 0 < αkp * (1 - x₂ ^ (n - 1)) + (1 - x₂) * (1 - x₅) * x₂ ^ (n - 1) := by
      have h := sinkLowerBound_denom_pos (n - 1) (le_of_lt hαkp0) hx₂0 hx₂1 hx₅1
      dsimp only at h
      rwa [sinkLowerBound_denom_eq] at h
    -- Upper bound on denominator `D`: `D < αkp + s^n * (1 - s) * αk`.
    have hD_lt : αkp * (1 - x₂ ^ (n - 1)) + (1 - x₂) * (1 - x₅) * x₂ ^ (n - 1) <
        αkp + s ^ n * (1 - s) * αk := by
      have hcoeff : (1 - x₂) * (1 - x₅) - αkp =
          s * (1 - s) * αk - αkp * (s * (1 - s * αk) + s * (1 - s) * (1 - αkp)) := by
        dsimp only [x₂, x₅]; ring
      have hQ_pos : 0 < αkp * (s * (1 - s * αk) + s * (1 - s) * (1 - αkp)) := by
        have h1 : 0 < 1 - s * αk := by nlinarith
        have h2 : 0 < s * (1 - s * αk) := mul_pos hs0 h1
        have h3 : 0 < s * (1 - s) * (1 - αkp) := mul_pos (mul_pos hs0 h1s_pos) h1akp_pos
        exact mul_pos hαkp0 (by linarith)
      have hx₂_pow_pos : 0 < x₂ ^ (n - 1) := pow_pos hx₂0 (n - 1)
      have hx₂_pow_le : x₂ ^ (n - 1) ≤ s ^ (n - 1) := by
        dsimp only [x₂]
        rw [mul_pow]
        have h1 : (1 - αkp) ^ (n - 1) ≤ 1 := pow_le_one₀ (le_of_lt h1akp_pos) (by linarith)
        have h2 : 0 ≤ s ^ (n - 1) := pow_nonneg (le_of_lt hs0) (n - 1)
        nlinarith
      have hstep : αkp * (1 - x₂ ^ (n - 1)) + (1 - x₂) * (1 - x₅) * x₂ ^ (n - 1) =
          αkp + ((1 - x₂) * (1 - x₅) - αkp) * x₂ ^ (n - 1) := by ring
      rw [hstep, hcoeff]
      have h1 : (s * (1 - s) * αk - αkp * (s * (1 - s * αk) + s * (1 - s) * (1 - αkp))) *
          x₂ ^ (n - 1) < (s * (1 - s) * αk) * x₂ ^ (n - 1) := by nlinarith
      have h2 : (s * (1 - s) * αk) * x₂ ^ (n - 1) ≤ (s * (1 - s) * αk) * s ^ (n - 1) :=
        mul_le_mul_of_nonneg_left hx₂_pow_le (le_of_lt (mul_pos (mul_pos hs0 h1s_pos) hαk0))
      have h3 : (s * (1 - s) * αk) * s ^ (n - 1) = s ^ n * (1 - s) * αk := by
        calc (s * (1 - s) * αk) * s ^ (n - 1)
            = (s ^ (n - 1) * s) * (1 - s) * αk := by ring
          _ = s ^ n * (1 - s) * αk := by rw [← pow_succ, Nat.sub_add_cancel hn]
      linarith
    -- Lower bound on numerator `N`: `s^n * (1 - s) * αk - αkp < N`.
    have hN_gt : s ^ n * (1 - s) * αk - αkp <
        (1 - αkp) * ((1 - x₂) * x₂ ^ (n - 1) * (s * αk)) := by
      have hN_eq : (1 - αkp) * ((1 - x₂) * x₂ ^ (n - 1) * (s * αk)) =
          (1 - s * (1 - αkp)) * (s ^ n * (1 - αkp) ^ n * αk) := by
        dsimp only [x₂]
        rw [mul_pow]
        have hsn : s ^ (n - 1) * s = s ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]
        have han : (1 - αkp) ^ (n - 1) * (1 - αkp) = (1 - αkp) ^ n := by
          rw [← pow_succ, Nat.sub_add_cancel hn]
        calc (1 - αkp) * ((1 - s * (1 - αkp)) * (s ^ (n - 1) * (1 - αkp) ^ (n - 1)) * (s * αk))
            = (1 - s * (1 - αkp)) *
                ((s ^ (n - 1) * s) * ((1 - αkp) ^ (n - 1) * (1 - αkp)) * αk) := by ring
          _ = (1 - s * (1 - αkp)) * (s ^ n * (1 - αkp) ^ n * αk) := by rw [hsn, han]
      rw [hN_eq]
      have h1 : (1 - s) * (1 - αkp) < 1 - s * (1 - αkp) := by linarith
      have hpos : 0 < s ^ n * (1 - αkp) ^ n * αk :=
        mul_pos (mul_pos (pow_pos hs0 n) (pow_pos h1akp_pos n)) hαk0
      have hgt1 : ((1 - s) * (1 - αkp)) * (s ^ n * (1 - αkp) ^ n * αk) <
          (1 - s * (1 - αkp)) * (s ^ n * (1 - αkp) ^ n * αk) :=
        mul_lt_mul_of_pos_right h1 hpos
      have hrew : ((1 - s) * (1 - αkp)) * (s ^ n * (1 - αkp) ^ n * αk) =
          s ^ n * (1 - s) * αk * (1 - αkp) ^ (n + 1) := by rw [pow_succ]; ring
      rw [hrew] at hgt1
      have hbern : 1 - ((n + 1 : ℕ) : ℝ) * αkp ≤ (1 - αkp) ^ (n + 1) :=
        one_sub_nat_mul_le_pow (le_of_lt hαkp0) (le_of_lt hαkp1) (n + 1)
      have hge2 : s ^ n * (1 - s) * αk * (1 - ((n + 1 : ℕ) : ℝ) * αkp) ≤
          s ^ n * (1 - s) * αk * (1 - αkp) ^ (n + 1) :=
        mul_le_mul_of_nonneg_left hbern (le_of_lt hE_pos)
      have hns1 : ((n : ℝ) + 1) * s ^ n ≤ 1 :=
        nat_add_one_mul_pow_le_one hn (le_of_lt hs0) hs1
      have hsmall : ((n + 1 : ℕ) : ℝ) * s ^ n * (1 - s) * αk < 1 := by
        push_cast
        have h1 : ((n : ℝ) + 1) * s ^ n * (1 - s) ≤ 1 - s := by nlinarith
        have h2 : (1 - s) * αk < 1 := by nlinarith
        nlinarith
      have hge3 : s ^ n * (1 - s) * αk - αkp <
          s ^ n * (1 - s) * αk * (1 - ((n + 1 : ℕ) : ℝ) * αkp) := by nlinarith
      linarith
    have hmul_div : (1 - αkp) * (((1 - x₂) * x₂ ^ (n - 1) * (s * αk)) /
        (αkp * (1 - x₂ ^ (n - 1)) + (1 - x₂) * (1 - x₅) * x₂ ^ (n - 1))) =
        ((1 - αkp) * ((1 - x₂) * x₂ ^ (n - 1) * (s * αk))) /
        (αkp * (1 - x₂ ^ (n - 1)) + (1 - x₂) * (1 - x₅) * x₂ ^ (n - 1)) := by ring
    rw [hmul_div]
    have hrewrite : (s ^ n * (1 - s) - αkp / αk) / (s ^ n * (1 - s) + αkp / αk) =
        (s ^ n * (1 - s) * αk - αkp) / (s ^ n * (1 - s) * αk + αkp) := by
      have hne : αk ≠ 0 := ne_of_gt hαk0
      field_simp [hne]
    rw [hrewrite, div_lt_div_iff₀ (by linarith) hD_pos]
    have hnum_pos : 0 < s ^ n * (1 - s) * αk - αkp := sub_pos.mpr hnumR
    nlinarith

/-- **Corollary `coro:actual-wineven` (even case)** for any `s ∈ (0, 1/2]` with `s ≤ δ_min`. -/
theorem actual_wineven_even_of_le {V : Type*} [Fintype V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (G : StochasticArena V) (p : V → ℕ)
    (α : ℕ → ℝ) (hα0 : ∀ k, 0 < α k) (hα1 : ∀ k, α k < 1) (hα_anti : Antitone α)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 2) (hs_le : s ≤ deltaMin G)
    (σ : PureMemorylessEve G) (γ : PureMemorylessAdam G)
    {C : Set V} (hC : IsBSCC (inducedMC G σ γ) C) {k : ℕ} (hke : Even k)
    (hk_mem : ∃ u ∈ C, p u = k) (hk_min : ∀ u ∈ C, k ≤ p u) :
    ∀ x ∈ pBSCC C,
      (s ^ Fintype.card V * (1 - s) - α (k + 1) / α k) /
        (s ^ Fintype.card V * (1 - s) + α (k + 1) / α k) <
        reachProb (gadgetMC G p α hα0 hα1 σ γ) {.win} x := by
  intro x hx
  have hn1 : 1 ≤ Fintype.card V := by
    obtain ⟨u, _, _⟩ := hk_mem
    exact Fintype.card_pos_iff.mpr ⟨u⟩
  exact lt_of_lt_of_le
    (actual_wineven_bound hn1 hs0 hs1 (hα0 (k + 1)) (hα_anti (Nat.le_succ k)) (hα1 k))
    (formal_wineven_even_of_le G p α hα0 hα1 hα_anti hs0 (by linarith) hs_le σ γ hC hke
      hk_mem hk_min x hx)

/-- **Corollary `coro:actual-wineven` (odd case)** for any `s ∈ (0, 1/2]` with `s ≤ δ_min`. -/
theorem actual_wineven_odd_of_le {V : Type*} [Fintype V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (G : StochasticArena V) (p : V → ℕ)
    (α : ℕ → ℝ) (hα0 : ∀ k, 0 < α k) (hα1 : ∀ k, α k < 1) (hα_anti : Antitone α)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 2) (hs_le : s ≤ deltaMin G)
    (σ : PureMemorylessEve G) (γ : PureMemorylessAdam G)
    {C : Set V} (hC : IsBSCC (inducedMC G σ γ) C) {k : ℕ} (hko : Odd k)
    (hk_mem : ∃ u ∈ C, p u = k) (hk_min : ∀ u ∈ C, k ≤ p u) :
    ∀ x ∈ pBSCC C,
      reachProb (gadgetMC G p α hα0 hα1 σ γ) {.win} x <
        1 - (s ^ Fintype.card V * (1 - s) - α (k + 1) / α k) /
          (s ^ Fintype.card V * (1 - s) + α (k + 1) / α k) := by
  intro x hx
  have hn1 : 1 ≤ Fintype.card V := by
    obtain ⟨u, _, _⟩ := hk_mem
    exact Fintype.card_pos_iff.mpr ⟨u⟩
  have h1 := actual_wineven_bound hn1 hs0 hs1 (hα0 (k + 1)) (hα_anti (Nat.le_succ k)) (hα1 k)
  have h2 := formal_wineven_odd_of_le G p α hα0 hα1 hα_anti hs0 (by linarith) hs_le σ γ hC hko
    hk_mem hk_min x hx
  linarith

/-- **Corollary `coro:actual-wineven` (`main.tex:1986–1991`, even case)** specialized to
`s = δ_min`. -/
theorem actual_wineven_even {V : Type*} [Fintype V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (G : StochasticArena V) (p : V → ℕ) (α : ℕ → ℝ)
    (hα0 : ∀ k, 0 < α k) (hα1 : ∀ k, α k < 1) (hα_anti : Antitone α)
    (hδhalf : deltaMin G ≤ 1 / 2) (σ : PureMemorylessEve G) (γ : PureMemorylessAdam G)
    {C : Set V} (hC : IsBSCC (inducedMC G σ γ) C) {k : ℕ} (hke : Even k)
    (hk_mem : ∃ u ∈ C, p u = k) (hk_min : ∀ u ∈ C, k ≤ p u) :
    ∀ x ∈ pBSCC C,
      (deltaMin G ^ Fintype.card V * (1 - deltaMin G) - α (k + 1) / α k) /
        (deltaMin G ^ Fintype.card V * (1 - deltaMin G) + α (k + 1) / α k) <
        reachProb (gadgetMC G p α hα0 hα1 σ γ) {.win} x :=
  actual_wineven_even_of_le G p α hα0 hα1 hα_anti (deltaMin_pos G) hδhalf le_rfl σ γ hC hke
    hk_mem hk_min

/-- **Corollary `coro:actual-wineven` (`main.tex:1986–1991`, odd case)** specialized to
`s = δ_min`. -/
theorem actual_wineven_odd {V : Type*} [Fintype V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (G : StochasticArena V) (p : V → ℕ) (α : ℕ → ℝ)
    (hα0 : ∀ k, 0 < α k) (hα1 : ∀ k, α k < 1) (hα_anti : Antitone α)
    (hδhalf : deltaMin G ≤ 1 / 2) (σ : PureMemorylessEve G) (γ : PureMemorylessAdam G)
    {C : Set V} (hC : IsBSCC (inducedMC G σ γ) C) {k : ℕ} (hko : Odd k)
    (hk_mem : ∃ u ∈ C, p u = k) (hk_min : ∀ u ∈ C, k ≤ p u) :
    ∀ x ∈ pBSCC C,
      reachProb (gadgetMC G p α hα0 hα1 σ γ) {.win} x <
        1 - (deltaMin G ^ Fintype.card V * (1 - deltaMin G) - α (k + 1) / α k) /
          (deltaMin G ^ Fintype.card V * (1 - deltaMin G) + α (k + 1) / α k) :=
  actual_wineven_odd_of_le G p α hα0 hα1 hα_anti (deltaMin_pos G) hδhalf le_rfl σ γ hC hko
    hk_mem hk_min

/-- General numeric core of Lemma `lm:ar-alpha` Part 1 (`main.tex:1953–1979`):
if `α₀ ≤ ε * s^n / 8`, then `(4 - ε) / 4 < crossPathBound n s α₀`. -/
theorem arrange_alpha_crosspath_bound {n : ℕ} (hn : 1 ≤ n) {s ε α₀ : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1 / 2) (hε0 : 0 < ε) (hα0 : 0 < α₀) (hα1 : α₀ < 1)
    (hα_le : α₀ ≤ ε * s ^ n / 8) :
    (4 - ε) / 4 < crossPathBound n s α₀ := by
  have h1 := actual_crosspath_bound hn hs0 hs1 hα0 hα1
  have hbern : 1 - ((n + 1 : ℕ) : ℝ) * α₀ ≤ (1 - α₀) ^ (n + 1) :=
    one_sub_nat_mul_le_pow (le_of_lt hα0) (le_of_lt hα1) (n + 1)
  have hns : ((n : ℝ) + 1) * s ^ n ≤ 1 := nat_add_one_mul_pow_le_one hn (le_of_lt hs0) hs1
  have hsn_pos : 0 < s ^ n := pow_pos hs0 n
  have hpow_pos : 0 < s ^ n * (1 - α₀) ^ (n + 1) :=
    mul_pos hsn_pos (pow_pos (sub_pos.mpr hα1) (n + 1))
  have hden_pos : 0 < 2 * α₀ + s ^ n * (1 - α₀) ^ (n + 1) := by linarith
  have hden_lb : α₀ + s ^ n ≤ 2 * α₀ + s ^ n * (1 - α₀) ^ (n + 1) := by
    have h2 : s ^ n * (1 - ((n + 1 : ℕ) : ℝ) * α₀) ≤ s ^ n * (1 - α₀) ^ (n + 1) :=
      mul_le_mul_of_nonneg_left hbern (le_of_lt hsn_pos)
    have h3 : 0 ≤ α₀ * (1 - ((n : ℝ) + 1) * s ^ n) :=
      mul_nonneg (le_of_lt hα0) (by linarith)
    push_cast at h2
    linarith
  have hfrac : (4 - ε) / 4 ≤
      (s ^ n * (1 - α₀) ^ (n + 1)) / (2 * α₀ + s ^ n * (1 - α₀) ^ (n + 1)) := by
    rw [div_le_div_iff₀ (by norm_num) hden_pos]
    have h8 : 8 * α₀ ≤ ε * (α₀ + s ^ n) := by nlinarith
    nlinarith
  exact lt_of_le_of_lt hfrac h1

/-- General numeric core of Lemma `lm:ar-alpha` Part 2 (`main.tex:2011–2035`):
if `αkp / αk ≤ ε * s^n * (1 - s) / (8 + ε)`, then `4 / (4 + ε) < winEvenBound n s αk αkp`. -/
theorem arrange_alpha_wineven_bound {n : ℕ} (hn : 1 ≤ n) {s ε αk αkp : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1 / 2) (hε0 : 0 < ε) (hαkp0 : 0 < αkp) (hαk0 : 0 < αk)
    (hαk1 : αk < 1) (hr_le : αkp / αk ≤ ε * s ^ n * (1 - s) / (8 + ε)) :
    4 / (4 + ε) < winEvenBound n s αk αkp := by
  have hs_lt1 : s < 1 := by linarith
  have hsn1s_pos : 0 < s ^ n * (1 - s) := mul_pos (pow_pos hs0 n) (sub_pos.mpr hs_lt1)
  have hsn1s_le1 : s ^ n * (1 - s) ≤ 1 := by
    have h1 : s ^ n ≤ 1 := pow_le_one₀ (le_of_lt hs0) (le_of_lt hs_lt1)
    nlinarith
  have hαle : αkp ≤ αk := by
    have hr1 : αkp / αk ≤ 1 := by
      have h1 : ε * s ^ n * (1 - s) / (8 + ε) ≤ 1 := by
        rw [div_le_one (by linarith)]
        nlinarith
      exact hr_le.trans h1
    exact (div_le_one hαk0).mp hr1
  have h1 := actual_wineven_bound hn hs0 hs1 hαkp0 hαle hαk1
  have hden_pos : 0 < s ^ n * (1 - s) + αkp / αk := add_pos hsn1s_pos (div_pos hαkp0 hαk0)
  have hfrac : 4 / (4 + ε) ≤
      (s ^ n * (1 - s) - αkp / αk) / (s ^ n * (1 - s) + αkp / αk) := by
    rw [div_le_div_iff₀ (by linarith) hden_pos]
    have hmul : (8 + ε) * (αkp / αk) ≤ ε * (s ^ n * (1 - s)) := by
      have := (le_div_iff₀ (show (0 : ℝ) < 8 + ε by linarith)).mp hr_le
      linarith
    linarith
  exact lt_of_le_of_lt hfrac h1

/-- Strict order preservation across the gadget interval (`main.tex:1096–1117`):
with `x = (4 - ε) / 4` and `y = 4 / (4 + ε)`, an `ε`-gap `p₁ + ε < p₂` between SPG winning
probabilities separates their enclosing gadget intervals strictly (`q₁ < q₂`). -/
theorem gadget_order_preservation {ε p₁ p₂ q₁ q₂ : ℝ} (hε0 : 0 < ε) (hp₁1 : p₁ ≤ 1)
    (hgap : p₁ + ε < p₂)
    (hq₁ : q₁ ≤ p₁ + 1 - ((4 - ε) / 4) * (4 / (4 + ε)))
    (hq₂ : (4 / (4 + ε)) * p₂ - 4 / (4 + ε) + ((4 - ε) / 4) * (4 / (4 + ε)) ≤ q₂) :
    q₁ < q₂ := by
  have h4ε : 0 < 4 + ε := by linarith
  have hy_pos : 0 < 4 / (4 + ε) := div_pos (by norm_num) h4ε
  have h1 : (4 / (4 + ε)) * (p₁ + ε) < (4 / (4 + ε)) * p₂ := mul_lt_mul_of_pos_left hgap hy_pos
  have hid : (4 / (4 + ε)) * (p₁ + ε) - 4 / (4 + ε) + ((4 - ε) / 4) * (4 / (4 + ε)) -
      (p₁ + 1 - ((4 - ε) / 4) * (4 / (4 + ε))) = (ε / (4 + ε)) * (1 - p₁) := by
    have hne : (4 + ε : ℝ) ≠ 0 := ne_of_gt h4ε
    field_simp [hne]
    ring
  have hnn : 0 ≤ (ε / (4 + ε)) * (1 - p₁) :=
    mul_nonneg (div_nonneg (le_of_lt hε0) (le_of_lt h4ε)) (sub_nonneg.mpr hp₁1)
  linarith

end AlgebraicBounds

section SPGDeterminacy

/-- Every vertex in `pBSCC (evenBSCCUnion P p)` satisfies the `winEven` lower bound when all
consecutive `α_{k+1} / α_k` satisfy the threshold for `ε`. -/
theorem gadget_even_bscc_lower {V : Type*} [Fintype V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (G : StochasticArena V) (p : V → ℕ)
    (α : ℕ → ℝ) (hα0 : ∀ k, 0 < α k) (hα1 : ∀ k, α k < 1) (hα_anti : Antitone α)
    {s ε : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 2) (hs_le : s ≤ deltaMin G) (hε0 : 0 < ε)
    (hr : ∀ k, α (k + 1) / α k ≤ ε * s ^ Fintype.card V * (1 - s) / (8 + ε))
    (σ : PureMemorylessEve G) (γ : PureMemorylessAdam G) :
    ∀ w ∈ pBSCC (evenBSCCUnion (inducedMC G σ γ) p),
      4 / (4 + ε) ≤ reachProb (gadgetMC G p α hα0 hα1 σ γ) {.win} w := by
  intro w hw
  obtain ⟨u, huE, hwu⟩ := mem_pBSCC_iff.mp hw
  obtain ⟨C, ⟨hC, k, hke, hk_mem, hk_min⟩, huC⟩ := (mem_evenBSCCUnion_iff _ p u).mp huE
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  have hwC : w ∈ pBSCC C := mem_pBSCC_iff.mpr ⟨u, huC, hwu⟩
  exact le_of_lt (lt_of_lt_of_le
    (arrange_alpha_wineven_bound hn1 hs0 hs1 hε0 (hα0 (k + 1)) (hα0 k) (hα1 k) (hr k))
    (formal_wineven_even_of_le G p α hα0 hα1 hα_anti hs0 (by linarith) hs_le σ γ hC hke
      hk_mem hk_min w hwC))

/-- Every vertex in `pBSCC (oddBSCCUnion P p)` satisfies the `winOdd` upper bound when all
consecutive `α_{k+1} / α_k` satisfy the threshold for `ε`. -/
theorem gadget_odd_bscc_upper {V : Type*} [Fintype V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (G : StochasticArena V) (p : V → ℕ)
    (α : ℕ → ℝ) (hα0 : ∀ k, 0 < α k) (hα1 : ∀ k, α k < 1) (hα_anti : Antitone α)
    {s ε : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 2) (hs_le : s ≤ deltaMin G) (hε0 : 0 < ε)
    (hr : ∀ k, α (k + 1) / α k ≤ ε * s ^ Fintype.card V * (1 - s) / (8 + ε))
    (σ : PureMemorylessEve G) (γ : PureMemorylessAdam G) :
    ∀ w ∈ pBSCC (oddBSCCUnion (inducedMC G σ γ) p),
      reachProb (gadgetMC G p α hα0 hα1 σ γ) {.win} w ≤ 1 - 4 / (4 + ε) := by
  intro w hw
  obtain ⟨u, huO, hwu⟩ := mem_pBSCC_iff.mp hw
  obtain ⟨C, ⟨hC, k, hko, hk_mem, hk_min⟩, huC⟩ := (mem_oddBSCCUnion_iff _ p u).mp huO
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  have hwC : w ∈ pBSCC C := mem_pBSCC_iff.mpr ⟨u, huC, hwu⟩
  have h1 := arrange_alpha_wineven_bound hn1 hs0 hs1 hε0 (hα0 (k + 1)) (hα0 k) (hα1 k) (hr k)
  have h2 := formal_wineven_odd_of_le G p α hα0 hα1 hα_anti hs0 (by linarith) hs_le σ γ hC hko
    hk_mem hk_min w hwC
  linarith

/-- **Pure Memoryless Determinacy for Finite-State SPGs** (saddle-point form):
For every finite stochastic arena `G` and priority function `p : V → ℕ`, there exist pure
memoryless strategies `σ* ∈ Σ_∃` and `γ* ∈ Σ_∀` forming a uniform saddle point over all general
history-dependent randomized strategies `Σ_∃^A × Σ_∀^A` from every starting vertex `v ∈ V`. -/
theorem spg_pure_memoryless_determinacy {V : Type*} [Finite V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (G : StochasticArena V) (p : V → ℕ) :
    ∃ (σStar : PureMemorylessEve G) (γStar : PureMemorylessAdam G),
      (∀ (v : V) (σ : EveStrategy G),
        winProb G σ γStar.toStrategy (parityObjective G p) v ≤
          winProb G σStar.toStrategy γStar.toStrategy (parityObjective G p) v) ∧
      (∀ (v : V) (γ : AdamStrategy G),
        winProb G σStar.toStrategy γStar.toStrategy (parityObjective G p) v ≤
          winProb G σStar.toStrategy γ (parityObjective G p) v) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  by_cases hV : IsEmpty V
  · refine ⟨⟨fun v => isEmptyElim v, fun v => isEmptyElim v⟩,
      ⟨fun v => isEmptyElim v, fun v => isEmptyElim v⟩,
      fun v => isEmptyElim v, fun v => isEmptyElim v⟩
  · have hneV : Nonempty V := not_isEmpty_iff.mp hV
    have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hneV
    -- Construct a positive gap `ε > 0` separating all distinct pure-memoryless parity win probs.
    have _ : Finite (PureMemorylessEve G) :=
      Finite.of_injective (fun σ : PureMemorylessEve G => σ.next) fun a b h => by
        cases a; cases b; congr
    have _ : Finite (PureMemorylessAdam G) :=
      Finite.of_injective (fun γ : PureMemorylessAdam G => γ.next) fun a b h => by
        cases a; cases b; congr
    have _ : Fintype (PureMemorylessEve G) := Fintype.ofFinite _
    have _ : Fintype (PureMemorylessAdam G) := Fintype.ofFinite _
    let valFn : PureMemorylessEve G × PureMemorylessAdam G × V → ℝ :=
      fun q => winProb G q.1.toStrategy q.2.1.toStrategy (parityObjective G p) q.2.2
    let D : Finset ℝ := Finset.univ.image valFn
    let diffs : Finset ℝ :=
      ((D ×ˢ D).filter fun ab => ab.1 < ab.2).image fun ab => ab.2 - ab.1
    let ε : ℝ := if h : diffs.Nonempty then min (diffs.min' h / 2) 1 else 1
    have hε0 : 0 < ε := by
      dsimp only [ε]
      split_ifs with h
      · obtain ⟨d, hd, hmin⟩ := Finset.exists_mem_eq_inf' h id
        have hd_pos : 0 < d := by
          obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp hd
          exact sub_pos.mpr (Finset.mem_filter.mp hab).2
        have hmin_pos : 0 < diffs.min' h := by
          change 0 < diffs.inf' h id
          rw [hmin]; exact hd_pos
        exact lt_min (by linarith) zero_lt_one
      · exact zero_lt_one
    have hε_gap : ∀ (σ₁ σ₂ : PureMemorylessEve G) (γ₁ γ₂ : PureMemorylessAdam G) (v : V),
        winProb G σ₁.toStrategy γ₁.toStrategy (parityObjective G p) v <
          winProb G σ₂.toStrategy γ₂.toStrategy (parityObjective G p) v →
        winProb G σ₁.toStrategy γ₁.toStrategy (parityObjective G p) v + ε <
          winProb G σ₂.toStrategy γ₂.toStrategy (parityObjective G p) v := by
      intro σ₁ σ₂ γ₁ γ₂ v hlt
      let a := winProb G σ₁.toStrategy γ₁.toStrategy (parityObjective G p) v
      let b := winProb G σ₂.toStrategy γ₂.toStrategy (parityObjective G p) v
      have haD : a ∈ D := Finset.mem_image.mpr ⟨(σ₁, γ₁, v), Finset.mem_univ _, rfl⟩
      have hbD : b ∈ D := Finset.mem_image.mpr ⟨(σ₂, γ₂, v), Finset.mem_univ _, rfl⟩
      have hba : b - a ∈ diffs :=
        Finset.mem_image.mpr ⟨(a, b),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haD, hbD⟩, hlt⟩, rfl⟩
      have hne : diffs.Nonempty := ⟨b - a, hba⟩
      have hle_diff : diffs.min' hne ≤ b - a := Finset.min'_le diffs (b - a) hba
      have hmin_pos : 0 < diffs.min' hne := by
        obtain ⟨d, hd, hmin⟩ := Finset.exists_mem_eq_inf' hne id
        have hd_pos : 0 < d := by
          obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp hd
          exact sub_pos.mpr (Finset.mem_filter.mp hab).2
        change 0 < diffs.inf' hne id
        rw [hmin]; exact hd_pos
      have hε_le : ε ≤ diffs.min' hne / 2 := by
        dsimp only [ε]
        simp only [hne, ↓reduceDIte]
        exact min_le_left _ _
      linarith
    -- Pick `s := min (deltaMin G) (1 / 2)` and a sufficiently fast decaying geometric `α`.
    let s : ℝ := min (deltaMin G) (1 / 2)
    have hs0 : 0 < s := lt_min (deltaMin_pos G) (by norm_num)
    have hs1 : s ≤ 1 / 2 := min_le_right _ _
    have hs_le : s ≤ deltaMin G := min_le_left _ _
    let n := Fintype.card V
    set B₀ : ℝ := max (8 / (ε * s ^ n)) ((8 + ε) / (ε * s ^ n * (1 - s)))
    set B : ℝ := B₀ + 2
    have hB_gt1 : 1 < B := by
      have h1 : 0 < 8 / (ε * s ^ n) := div_pos (by norm_num) (mul_pos hε0 (pow_pos hs0 n))
      have hle : 8 / (ε * s ^ n) ≤ B₀ := le_max_left _ _
      have hBdef : B = B₀ + 2 := rfl
      linarith
    have hB_pos : 0 < B := by linarith
    let α : ℕ → ℝ := fun k => (1 / B) ^ (k + 1)
    have h1B0 : 0 < 1 / B := div_pos zero_lt_one hB_pos
    have h1B1 : 1 / B < 1 := (div_lt_one hB_pos).mpr hB_gt1
    have hα0 : ∀ k, 0 < α k := fun k => pow_pos h1B0 (k + 1)
    have hα1 : ∀ k, α k < 1 := fun k => pow_lt_one₀ (le_of_lt h1B0) h1B1 (Nat.succ_ne_zero k)
    have hα_anti : Antitone α := fun i j hij =>
      pow_le_pow_of_le_one (le_of_lt h1B0) (le_of_lt h1B1) (Nat.succ_le_succ hij)
    have hα0_le : α 0 ≤ ε * s ^ n / 8 := by
      dsimp only [α]; rw [pow_one]
      have hB1 : 8 / (ε * s ^ n) ≤ B :=
        le_trans (le_max_left _ _) (show B₀ ≤ B from by dsimp only [B]; linarith)
      rw [div_le_iff₀ hB_pos]
      have hpos : 0 < ε * s ^ n := mul_pos hε0 (pow_pos hs0 n)
      have hmul := (div_le_iff₀ hpos).mp hB1
      rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
      linarith
    have hratio_le : ∀ k, α (k + 1) / α k ≤ ε * s ^ n * (1 - s) / (8 + ε) := by
      intro k
      have hdiv : α (k + 1) / α k = 1 / B := by
        dsimp only [α]
        rw [pow_succ, mul_div_cancel_left₀ _ (ne_of_gt (pow_pos h1B0 (k + 1)))]
      rw [hdiv, div_le_iff₀ hB_pos]
      have hB2 : (8 + ε) / (ε * s ^ n * (1 - s)) ≤ B :=
        le_trans (le_max_right _ _) (show B₀ ≤ B from by dsimp only [B]; linarith)
      have hpos : 0 < ε * s ^ n * (1 - s) := mul_pos (mul_pos hε0 (pow_pos hs0 n)) (by linarith)
      have hmul := (div_le_iff₀ hpos).mp hB2
      rw [div_mul_eq_mul_div, le_div_iff₀ (show (0 : ℝ) < 8 + ε by linarith)]
      linarith
    -- Solve the gadget SSG via `srg_pure_memoryless_determinacy`.
    let Gt := gadgetArena G p α hα0 hα1
    obtain ⟨σtStar, γtStar, hEve_t, hAdam_t⟩ :=
      srg_pure_memoryless_determinacy Gt ({.win} : Set (GadgetVertex V))
    let σStar : PureMemorylessEve G := (liftPureEve G p α hα0 hα1).symm σtStar
    let γStar : PureMemorylessAdam G := (liftPureAdam G p α hα0 hα1).symm γtStar
    have hσt_eq : liftPureEve G p α hα0 hα1 σStar = σtStar :=
      (liftPureEve G p α hα0 hα1).apply_symm_apply σtStar
    have hγt_eq : liftPureAdam G p α hα0 hα1 γStar = γtStar :=
      (liftPureAdam G p α hα0 hα1).apply_symm_apply γtStar
    -- Every pure-memoryless `(σ, γ)` satisfies the interval bounds for `x = (4-ε)/4, y = 4/(4+ε)`.
    have hint : ∀ (σ : PureMemorylessEve G) (γ : PureMemorylessAdam G) (v : V),
        (4 / (4 + ε)) * winProb G σ.toStrategy γ.toStrategy (parityObjective G p) v -
          4 / (4 + ε) + ((4 - ε) / 4) * (4 / (4 + ε)) ≤
            reachProb (gadgetMC G p α hα0 hα1 σ γ) {.win} (.bar v) ∧
        reachProb (gadgetMC G p α hα0 hα1 σ γ) {.win} (.bar v) ≤
          winProb G σ.toStrategy γ.toStrategy (parityObjective G p) v +
            1 - ((4 - ε) / 4) * (4 / (4 + ε)) := by
      intro σ γ v
      refine interval_bounds G p α hα0 hα1 σ γ v
        (div_nonneg (by norm_num) (by linarith))
        ((div_le_one (by linarith)).mpr (by linarith))
        (le_of_lt (lt_of_lt_of_le (arrange_alpha_crosspath_bound hn1 hs0 hs1 hε0 (hα0 0) (hα1 0)
          hα0_le) (formal_crosspath_of_le G p α hα0 hα1 hα_anti hs0 (by linarith) hs_le σ γ v)))
        (gadget_even_bscc_lower G p α hα0 hα1 hα_anti hs0 hs1 hs_le hε0 hratio_le σ γ)
        (gadget_odd_bscc_upper G p α hα0 hα1 hα_anti hs0 hs1 hs_le hε0 hratio_le σ γ)
    -- Pure-memoryless saddle point in `G`.
    have hPM_eve : ∀ (σ : PureMemorylessEve G) (v : V),
        winProb G σ.toStrategy γStar.toStrategy (parityObjective G p) v ≤
          winProb G σStar.toStrategy γStar.toStrategy (parityObjective G p) v := by
      intro σ v
      by_contra hlt
      push Not at hlt
      have hgap := hε_gap σStar σ γStar γStar v hlt
      have hq1 := (hint σStar γStar v).2
      have hq2 := (hint σ γStar v).1
      have hstrict := gadget_order_preservation hε0
        (winProb_le_one G σStar.toStrategy γStar.toStrategy (parityObjective G p) v) hgap hq1 hq2
      have hle_t := hEve_t (.bar v) (liftPureEve G p α hα0 hα1 σ).toStrategy
      rw [← hσt_eq, ← hγt_eq] at hle_t
      rw [winProb_reachObjective_pureMemoryless Gt (liftPureEve G p α hα0 hα1 σ)
            (liftPureAdam G p α hα0 hα1 γStar) {.win} (.bar v),
          winProb_reachObjective_pureMemoryless Gt (liftPureEve G p α hα0 hα1 σStar)
            (liftPureAdam G p α hα0 hα1 γStar) {.win} (.bar v),
          ← gadgetMC_eq G p α hα0 hα1 σ γStar, ← gadgetMC_eq G p α hα0 hα1 σStar γStar] at hle_t
      linarith
    have hPM_adam : ∀ (γ : PureMemorylessAdam G) (v : V),
        winProb G σStar.toStrategy γStar.toStrategy (parityObjective G p) v ≤
          winProb G σStar.toStrategy γ.toStrategy (parityObjective G p) v := by
      intro γ v
      by_contra hlt
      push Not at hlt
      have hgap := hε_gap σStar σStar γ γStar v hlt
      have hq1 := (hint σStar γ v).2
      have hq2 := (hint σStar γStar v).1
      have hstrict := gadget_order_preservation hε0
        (winProb_le_one G σStar.toStrategy γ.toStrategy (parityObjective G p) v) hgap hq1 hq2
      have hle_t := hAdam_t (.bar v) (liftPureAdam G p α hα0 hα1 γ).toStrategy
      rw [← hσt_eq, ← hγt_eq] at hle_t
      rw [winProb_reachObjective_pureMemoryless Gt (liftPureEve G p α hα0 hα1 σStar)
            (liftPureAdam G p α hα0 hα1 γStar) {.win} (.bar v),
          winProb_reachObjective_pureMemoryless Gt (liftPureEve G p α hα0 hα1 σStar)
            (liftPureAdam G p α hα0 hα1 γ) {.win} (.bar v),
          ← gadgetMC_eq G p α hα0 hα1 σStar γStar, ← gadgetMC_eq G p α hα0 hα1 σStar γ] at hle_t
      linarith
    -- Lift from pure memoryless to all general strategies via `ParityMDP` best responses.
    obtain ⟨σBR, hσBR⟩ := parity_best_response_eve G p γStar
    obtain ⟨γBR, hγBR⟩ := parity_best_response_adam G p σStar
    refine ⟨σStar, γStar, ?_, ?_⟩
    · intro v σ
      exact (hσBR σ v).trans (hPM_eve σBR v)
    · intro v γ
      exact (hPM_adam γBR v).trans (hγBR γ v)

/-- **Theorem 4 (`th:determinacy`, parity case)** and **Corollary 5 (`corollary:pms`, parity
case)** for finite-state stochastic parity games (SPGs). -/
theorem spg_determinacy {V : Type*} [Finite V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
    (G : StochasticArena V) (p : V → ℕ) :
    (∀ v : V, eveValue G (parityObjective G p) v + adamValue G (parityObjective G p) v = 1) ∧
    (∃ σ : PureMemorylessEve G, ∀ v : V, IsOptimalEve G (parityObjective G p) σ.toStrategy v) ∧
    (∃ γ : PureMemorylessAdam G, ∀ v : V, IsOptimalAdam G (parityObjective G p) γ.toStrategy v) ∧
    (∀ v : V, eveValue G (parityObjective G p) v =
      ⨆ σ : PureMemorylessEve G, ⨅ γ : PureMemorylessAdam G,
        reachProb (inducedMC G σ γ) (evenBSCCUnion (inducedMC G σ γ) p) v) := by
  obtain ⟨σStar, γStar, hEve, hAdam⟩ := spg_pure_memoryless_determinacy G p
  obtain ⟨_, hsum, hopt, hpms⟩ := determinacy_of_saddle_point G
    (measurableSet_parityObjective G p) (parityObjective_subset_playSet G p) σStar γStar hEve hAdam
  refine ⟨hsum, ⟨σStar, fun v => (hopt v).1⟩, ⟨γStar, fun v => (hopt v).2⟩, fun v => ?_⟩
  rw [hpms v]
  congr 1; funext σ; congr 1; funext γ
  exact winProb_parityObjective_pureMemoryless G σ γ p v

/-- Any optimal pure memoryless Eve strategy `σ` and optimal pure memoryless Adam strategy `γ`
in a determined game (reachability or parity) achieve `winProb G σ γ = eveValue G Φ`. -/
theorem winProb_eq_eveValue_of_isOptimal {V : Type*} [Finite V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (G : StochasticArena V) {Φ : Set (ℕ → V)}
    (hΦ : MeasurableSet Φ) (hΦsub : Φ ⊆ playSet G)
    (hdet : ∀ v : V, eveValue G Φ v + adamValue G Φ v = 1)
    {σ : EveStrategy G} {γ : AdamStrategy G}
    (hσ : ∀ v : V, IsOptimalEve G Φ σ v) (hγ : ∀ v : V, IsOptimalAdam G Φ γ v) (v : V) :
    winProb G σ γ Φ v = eveValue G Φ v := by
  have hbdd_g : BddBelow (Set.range fun γ' : AdamStrategy G => winProb G σ γ' Φ v) :=
    ⟨0, by rintro _ ⟨γ', rfl⟩; exact winProb_nonneg G σ γ' Φ v⟩
  have h1 : eveValue G Φ v ≤ winProb G σ γ Φ v := by
    rw [← (isOptimalEve_iff G Φ σ v).mp (hσ v)]
    exact ciInf_le hbdd_g γ
  have hbdd_s : BddBelow (Set.range fun σ' : EveStrategy G => winProb G σ' γ (playSet G \ Φ) v) :=
    ⟨0, by rintro _ ⟨σ', rfl⟩; exact winProb_nonneg G σ' γ (playSet G \ Φ) v⟩
  have h2 : adamValue G Φ v ≤ winProb G σ γ (playSet G \ Φ) v := by
    rw [← (isOptimalAdam_iff G Φ γ v).mp (hγ v)]
    exact ciInf_le hbdd_s σ
  rw [winProb_compl_playSet G σ γ hΦ hΦsub v] at h2
  linarith [hdet v]

end SPGDeterminacy

end

end Papers.arxiv_2506_06223
