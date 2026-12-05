module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eshan Chattopadhyay, Mohit Gurumukhani,
   Noam Ringach, Rocco A. Servedio, "Improved Bounds for Coin Flipping, Leader Election, and
   Random Selection", arXiv:2504.01856, https://arxiv.org/abs/2504.01856. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_01856.Defs
public import Papers.arxiv_2504_01856.FamilyBiasing
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.BooleanAnalysis.KahnKalaiLinial
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lower Bounds for 1-Bit-per-Round Collective Coin Flipping Protocols

This module formalizes the 1-bit-per-round protocol lower bounds of Section 4
(`sections/protocol_corruption.tex:1-205`) and Section 1 (`sections/introduction.tex:44-53`) of
Chattopadhyay–Gurumukhani–Ringach–Servedio (`arXiv:2504.01856`), together with the shared
delayed-commitment halving engine reused for longer-message protocols in `LongerMessages.lean`.

## Main definitions

* `Papers.arxiv_2504_01856.lastRoundBool`: induced last-round Boolean function given a prefix
  transcript.

## Main results

* `Papers.arxiv_2504_01856.kkl_biasing`, `Papers.arxiv_2504_01856.thm_kkl`: iterated KKL
  coalitional biasing for arbitrary (possibly non-monotone) Boolean functions (`thm: kkl`).
* `Papers.arxiv_2504_01856.step_1b_assertion`: reverse-Markov density lower bound in Step 1(b)
  of the protocol corruption algorithm (`claim: step 1b assertion`).
* `Papers.arxiv_2504_01856.delayed_commitment_step`: shared delayed-commitment inductive step
  for `(k + 1)`-round protocols.
* `Papers.arxiv_2504_01856.protocol_lb`, `Papers.arxiv_2504_01856.protocol_lb_intro`: main
  lower bound for `k`-round 1-bit-per-round coin flipping protocols (`thm: protocol lb`,
  `thm: intro protocol lb`).
* `Papers.arxiv_2504_01856.round_lb`: `log*(ℓ) - O(1)` round lower bound against linear-sized
  coalitions (`cor: round lb`).
-/

public section

namespace Papers.arxiv_2504_01856

open Finset Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators

/-! ### Iterated KKL coalitional biasing (`thm: kkl`) -/

/-- **Iterated KKL coalitional biasing** (`thm: kkl`, `sections/protocol_corruption.tex:28-30`)
for arbitrary Boolean functions `f : (Fin ℓ → Bool) → Bool` with `ℓ ≥ 2` and explicit constant `10`:
if `Pr[f = o] ≥ γ > 0`, there exists `B ⊆ Fin ℓ` of size at most `10 * ℓ / (γ * log₂ ℓ)` that
`(1 - γ)`-biases `f` towards `o`. -/
theorem kkl_biasing {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {γ : ℝ} (hγ0 : 0 < γ)
    (f : (Fin ℓ → Bool) → Bool) (o : Bool)
    (hf : γ ≤ 𝔼 x : Fin ℓ → Bool, if f x = o then (1 : ℝ) else 0) :
    ∃ B : Finset (Fin ℓ),
      (#B : ℝ) ≤ 10 * (ℓ : ℝ) / (γ * Real.logb 2 (ℓ : ℝ)) ∧
      CanBiasBool f B o (1 - γ) := by
  have hℓpos : 0 < ℓ := by omega
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogℓ_pos : 0 < Real.log (ℓ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < ℓ))
  have hlogb_pos : 0 < Real.logb 2 (ℓ : ℝ) := div_pos hlogℓ_pos hlog2_pos
  by_cases hγhalf : 1 / 2 < γ
  · refine ⟨∅, by simp only [card_empty, CharP.cast_eq_zero]; positivity,
      (canBiasBool_iff_expect_biasFunc _ _ _ _).mpr ?_⟩
    rw [expect_biasFunc_empty]
    linarith
  · push Not at hγhalf
    set step : ℝ := γ * Real.log (ℓ : ℝ) / (4 * (ℓ : ℝ))
    have hstep_pos : 0 < step := by positivity
    have : Nonempty (Fin ℓ) := ⟨⟨0, hℓpos⟩⟩
    let p (S : Finset (Fin ℓ)) : ℝ := 𝔼 x : Fin ℓ → Bool, if biasFunc f S o x = true then 1 else 0
    have hind : ∀ (m : ℕ) (S : Finset (Fin ℓ)), ℓ - #S ≤ m → γ ≤ p S →
        ∃ T : Finset (Fin ℓ), S ⊆ T ∧
          p S + (#(T \ S) : ℝ) * step ≤ p T ∧
          1 - γ ≤ p T := by
      intro m
      induction m with
      | zero =>
        intro S hS _
        have hcard : #S = ℓ := by
          have := (card_le_univ S).trans_eq (Fintype.card_fin ℓ); omega
        have hSuniv : S = univ := eq_univ_of_card S (by simpa using hcard)
        refine ⟨S, Subset.rfl, by simp, ?_⟩
        dsimp only [p]
        rw [hSuniv, expect_biasFunc_univ f o (hγ0.trans_le hf)]
        linarith
      | succ m ih =>
        intro S hS hlow
        by_cases hdone : 1 - γ ≤ p S
        · exact ⟨S, Subset.rfl, by simp, hdone⟩
        · push Not at hdone
          have hvar : 2 * γ ≤
              𝔼 x : Fin ℓ → Bool,
                (signVal (biasFunc f S o x) - 𝔼 y, signVal (biasFunc f S o y)) ^ 2 := by
            rw [expect_sub_expect_sq_signVal_eq_four_mul]
            change 2 * γ ≤ 4 * p S * (1 - p S)
            have h1 : 4 * γ * (1 - γ) ≤ 4 * p S * (1 - p S) := by nlinarith
            have h2 : 2 * γ ≤ 4 * γ * (1 - γ) := by nlinarith
            linarith
          obtain ⟨i, hi⟩ := exists_expect_sub_expect_sq_mul_log_card_div_le_influence
            (biasFunc f S o)
          rw [Fintype.card_fin] at hi
          have hinf_ge : 2 * step ≤ influence i (fun x => signVal (biasFunc f S o x)) := by
            have h1 : 2 * step = (2 * γ) * Real.log (ℓ : ℝ) / (4 * (ℓ : ℝ)) := by
              dsimp [step]; ring
            rw [h1]
            exact (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hvar hlogℓ_pos.le) (by positivity)).trans hi
          have hi_not : i ∉ S := by
            intro himem
            have h0 := influence_biasFunc_of_mem f himem o
            linarith
          have hins : p (insert i S) = p S +
              influence i (fun x => signVal (biasFunc f S o x)) / 2 :=
            expect_biasFunc_insert f S o i
          have hstep_le : p S + step ≤ p (insert i S) := by linarith
          have hcard' : ℓ - #(insert i S) ≤ m := by
            rw [card_insert_of_notMem hi_not]; omega
          obtain ⟨T, hsub, hgain, hfin⟩ := ih (insert i S) hcard' (by linarith)
          refine ⟨T, (subset_insert i S).trans hsub, ?_, hfin⟩
          have hdiff : #(T \ S) = #(T \ insert i S) + 1 := by
            have h1 := card_sdiff_add_card_eq_card ((subset_insert i S).trans hsub)
            have h2 := card_sdiff_add_card_eq_card hsub
            rw [card_insert_of_notMem hi_not] at h2
            omega
          rw [hdiff, Nat.cast_add, Nat.cast_one]
          linarith
    obtain ⟨B, -, hgain, hfin⟩ := hind ℓ ∅ (by simp)
      (by dsimp only [p]; rwa [expect_biasFunc_empty])
    have hle1 : p B ≤ 1 :=
      expect_le univ_nonempty fun _ _ => by split_ifs <;> norm_num
    have hBstep : (#B : ℝ) * step ≤ 1 := by
      rw [sdiff_empty] at hgain
      have h0 : 0 ≤ p ∅ := expect_nonneg fun _ _ => by split_ifs <;> norm_num
      linarith
    have hcard_le : (#B : ℝ) ≤ 10 * (ℓ : ℝ) / (γ * Real.logb 2 (ℓ : ℝ)) := by
      rw [le_div_iff₀ (mul_pos hγ0 hlogb_pos)]
      have hlog_eq : Real.log (ℓ : ℝ) = Real.logb 2 (ℓ : ℝ) * Real.log 2 :=
        (div_mul_cancel₀ _ hlog2_pos.ne').symm
      have h2lo : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have h1 : (#B : ℝ) * (γ * Real.log (ℓ : ℝ)) ≤ 4 * (ℓ : ℝ) := by
        dsimp [step] at hBstep
        rw [mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < 4 * ℓ)] at hBstep
        linarith
      rw [hlog_eq] at h1
      have hnn : 0 ≤ (#B : ℝ) * (γ * Real.logb 2 (ℓ : ℝ)) := by positivity
      nlinarith
    exact ⟨B, hcard_le, (canBiasBool_iff_expect_biasFunc _ _ _ _).mpr hfin⟩

/-- **KKL coalitional biasing theorem** (`thm: kkl`, `sections/protocol_corruption.tex:28-30`). -/
theorem thm_kkl :
    ∃ C : ℝ, C ≤ 10 ^ 7 ∧ ∀ {ℓ : ℕ}, 2 ≤ ℓ → ∀ {γ : ℝ}, 0 < γ →
      ∀ (f : (Fin ℓ → Bool) → Bool),
        (γ ≤ 𝔼 x : Fin ℓ → Bool, if f x = true then (1 : ℝ) else 0) →
        ∃ B : Finset (Fin ℓ),
          (#B : ℝ) ≤ C * (ℓ : ℝ) / (γ * Real.logb 2 (ℓ : ℝ)) ∧
          CanBiasBool f B true (1 - γ) :=
  ⟨10, by norm_num, fun {_} hℓ {_} hγ f hf => kkl_biasing hℓ hγ f true hf⟩

/-! ### Shared delayed-commitment halving engine for multi-round lower bounds -/

/-- Number of ceiling-halvings `m ↦ (m + 1) / 2` needed to shrink `m` down to `≤ c`. -/
private def halveSteps (c : ℕ) (m : ℕ) : ℕ :=
  if h : m ≤ c ∨ c = 0 then 0 else 1 + halveSteps c ((m + 1) / 2)
termination_by m
decreasing_by omega

private theorem halveSteps_le_of_le {c m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    halveSteps c m₁ ≤ halveSteps c m₂ := by
  induction m₂ using Nat.strongRecOn generalizing m₁ with
  | ind m₂ ih =>
    unfold halveSteps
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact Nat.zero_le _
    · exfalso; omega
    · exact Nat.add_le_add_left (ih ((m₂ + 1) / 2) (by omega) (by omega)) 1

private theorem halveSteps_pos_succ {c m : ℕ} (hc : 1 ≤ c) (hm : c < m) :
    halveSteps c m = 1 + halveSteps c ((m + 1) / 2) := by
  rw [halveSteps]
  have hnot : ¬(m ≤ c ∨ c = 0) := by omega
  simp [hnot]

private theorem mul_two_pow_halveSteps_le {c m : ℕ} (hc : 1 ≤ c) (hm : c < m) :
    c * 2 ^ halveSteps c m ≤ 4 * (m - 1) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rw [halveSteps_pos_succ hc hm, Nat.pow_add, Nat.pow_one]
    by_cases h' : (m + 1) / 2 ≤ c
    · have h0 : halveSteps c ((m + 1) / 2) = 0 := by rw [halveSteps]; simp [h']
      rw [h0, pow_zero, mul_one]
      omega
    · push Not at h'
      have hih := ih ((m + 1) / 2) (by omega) h'
      have hsub : 2 * ((m + 1) / 2 - 1) ≤ m - 1 := by omega
      calc c * (2 * 2 ^ halveSteps c ((m + 1) / 2))
          = 2 * (c * 2 ^ halveSteps c ((m + 1) / 2)) := by ring
        _ ≤ 2 * (4 * ((m + 1) / 2 - 1)) := Nat.mul_le_mul_left 2 hih
        _ = 4 * (2 * ((m + 1) / 2 - 1)) := by ring
        _ ≤ 4 * (m - 1) := Nat.mul_le_mul_left 4 hsub

private theorem halveSteps_le_logb {c N : ℕ} (hc : 1 ≤ c) (hN : c ≤ N) :
    (halveSteps c N : ℝ) ≤ Real.logb 2 (4 * (N : ℝ) / (c : ℝ)) := by
  have hcpos : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (hc.trans hN)
  have hpow : (2 : ℝ) ^ (halveSteps c N) ≤ 4 * (N : ℝ) / (c : ℝ) := by
    rw [le_div_iff₀ hcpos, mul_comm]
    rcases eq_or_lt_of_le hN with rfl | hlt
    · have h0 : halveSteps c c = 0 := by rw [halveSteps]; simp
      rw [h0, pow_zero, mul_one]; linarith
    · have h1 := mul_two_pow_halveSteps_le hc hlt
      have h2 : c * 2 ^ halveSteps c N ≤ 4 * N := h1.trans (Nat.mul_le_mul_left 4 (Nat.sub_le N 1))
      exact_mod_cast h2
  calc (halveSteps c N : ℝ) = Real.logb 2 ((2 : ℝ) ^ (halveSteps c N)) := by
        rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
    _ ≤ Real.logb 2 (4 * (N : ℝ) / (c : ℝ)) :=
        Real.logb_le_logb_of_le one_lt_two (by positivity) hpow

/-- Partition any finite set `S` into two disjoint subsets `A₁, A₂` each of size at most
`(#S + 1) / 2`. -/
private theorem exists_halving_partition {α : Type*} [DecidableEq α] (S : Finset α) :
    ∃ A₁ A₂ : Finset α, A₁ ∪ A₂ = S ∧ Disjoint A₁ A₂ ∧
      #A₁ ≤ (#S + 1) / 2 ∧ #A₂ ≤ (#S + 1) / 2 := by
  obtain ⟨A₁, hA₁sub, hA₁card⟩ := exists_subset_card_eq (Nat.div_le_self #S 2)
  refine ⟨A₁, S \ A₁, union_sdiff_of_subset hA₁sub, disjoint_sdiff, by omega, ?_⟩
  have h1 := card_sdiff_add_card_eq_card hA₁sub
  omega

/-- Embed any subset `S ⊆ Fin N` of size `#S ≤ h` into the image of a tuple `v : Fin h → Fin N`. -/
private theorem exists_tuple_covering {N h : ℕ} (hN : 0 < N) {S : Finset (Fin N)}
    (hSh : #S ≤ h) : ∃ v : Fin h → Fin N, S ⊆ univ.image v := by
  by_cases hne : S.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    let e : ↥S ≃ Fin #S := Fintype.equivFinOfCardEq (Fintype.card_coe S)
    let v : Fin h → Fin N := fun j =>
      if hj : j.1 < #S then (e.symm ⟨j.1, hj⟩).1 else x₀
    refine ⟨v, fun x hx => mem_image.mpr ?_⟩
    set k : Fin #S := e ⟨x, hx⟩
    refine ⟨⟨k.1, k.isLt.trans_le hSh⟩, mem_univ _, ?_⟩
    simp only [v, k.isLt, ↓reduceDIte]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
  · rw [not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨fun _ => ⟨0, hN⟩, empty_subset _⟩

/-- Induced round-`k` Boolean function on `Fin (ℓ * r (Fin.last k))` bits obtained by fixing the
first `k` rounds of a `(k + 1)`-round protocol `π` to transcript `α`. -/
def lastRoundBool {k ℓ : ℕ} {r : Fin (k + 1) → ℕ}
    (π : Protocol (k + 1) ℓ r Bool)
    (α : Transcript k ℓ (fun i => r i.castSucc)) :
    (Fin (ℓ * r (Fin.last k)) → Bool) → Bool :=
  fun z => π (Fin.snoc α (flattenRound.symm z))

/-- The average acceptance probability of `lastRoundBool π α` over prefix transcripts `α` equals
`unbiasedProb π {true}`. -/
private theorem expect_lastRoundBool_eq_unbiasedProb {k ℓ : ℕ} {r : Fin (k + 1) → ℕ}
    (π : Protocol (k + 1) ℓ r Bool) :
    (𝔼 α : Transcript k ℓ (fun i => r i.castSucc),
      𝔼 z : Fin (ℓ * r (Fin.last k)) → Bool,
        if lastRoundBool π α z = true then (1 : ℝ) else 0) =
      unbiasedProb π {true} := by
  rw [unbiasedProb_eq_expect]
  let e : Transcript (k + 1) ℓ r ≃
      Transcript k ℓ (fun i => r i.castSucc) × (Fin (ℓ * r (Fin.last k)) → Bool) :=
    { toFun := fun t => (fun i => t i.castSucc, flattenRound (t (Fin.last k)))
      invFun := fun p => Fin.snoc p.1 (flattenRound.symm p.2)
      left_inv := fun t => by
        simp only [Equiv.symm_apply_apply]
        exact Fin.snoc_init_self t
      right_inv := fun ⟨α, z⟩ => Prod.ext (funext fun i => by simp) (by simp) }
  rw [Fintype.expect_equiv e _
    (fun p => if lastRoundBool π p.1 p.2 = true then (1 : ℝ) else 0)
    fun t => by
      simp only [e, Equiv.coe_fn_mk, lastRoundBool, Equiv.symm_apply_apply]
      have hsnoc : Fin.snoc (fun i : Fin k => t i.castSucc) (t (Fin.last k)) = t :=
        Fin.snoc_init_self t
      rw [hsnoc]; rfl,
    Fintype.expect_prod_type]

/-- **Step 1(b) density assertion** (`claim: step 1b assertion`,
`sections/protocol_corruption.tex:151-154`): for any `(k + 1)`-round protocol `π` with
`Pr[π = true] ≥ γ` (`0 < γ < 1/4`), applying `most_functions_from_family_corrupted` to the family
`{π_α : Pr[π_α = true] ≥ γ / 2}` with `δ = 1 / 3` produces a common bit set `B_R` of size at most
`100 * N * log₂ 3 / ((γ / 2) * log₂ h)` such that at least a `γ / 6` fraction of prefix
transcripts `α` admit a heavy bit set `B_H` (`#B_H ≤ h`) with `B_R ∪ B_H` `(1 - γ / 2)`-biasing
`lastRoundBool π α` towards `true`. -/
theorem step_1b_assertion {k ℓ h : ℕ} {r : Fin (k + 1) → ℕ} {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 4)
    (hh8 : 8 ≤ h) (hhN : h ≤ ℓ * r (Fin.last k))
    (hh_bound : (h : ℝ) * Real.logb 2 ((h : ℝ) / 2) <
      40 * ((ℓ * r (Fin.last k) : ℕ) : ℝ) / (γ / 2))
    (π : Protocol (k + 1) ℓ r Bool) (hπ : γ ≤ unbiasedProb π {true}) :
    ∃ B_R : Finset (Fin (ℓ * r (Fin.last k))),
      (#B_R : ℝ) ≤ 100 * ((ℓ * r (Fin.last k) : ℕ) : ℝ) * Real.logb 2 3 /
        ((γ / 2) * Real.logb 2 (h : ℝ)) ∧
      γ / 6 ≤ 𝔼 α : Transcript k ℓ (fun i => r i.castSucc),
        Set.indicator
          {α | ∃ B_H : Finset (Fin (ℓ * r (Fin.last k))),
            #B_H ≤ h ∧ CanBiasBool (lastRoundBool π α) (B_R ∪ B_H) true (1 - γ / 2)}
          (fun _ => (1 : ℝ)) α := by
  classical
  set N := ℓ * r (Fin.last k)
  let p (α : Transcript k ℓ (fun i => r i.castSucc)) : ℝ :=
    𝔼 z : Fin N → Bool, if lastRoundBool π α z = true then (1 : ℝ) else 0
  have havg : γ ≤ 𝔼 α, p α := by
    rw [expect_lastRoundBool_eq_unbiasedProb]; exact hπ
  let Good₀ : Finset (Transcript k ℓ (fun i => r i.castSucc)) := univ.filter fun α => γ / 2 ≤ p α
  have hGood₀_dens : γ / 2 ≤ (#Good₀ : ℝ) /
      (Fintype.card (Transcript k ℓ (fun i => r i.castSucc)) : ℝ) := by
    have hpt (α : Transcript k ℓ (fun i => r i.castSucc)) :
        p α ≤ γ / 2 + (1 - γ / 2) * if α ∈ Good₀ then (1 : ℝ) else 0 := by
      have hp1 : p α ≤ 1 := expect_le univ_nonempty fun _ _ => by split_ifs <;> norm_num
      by_cases hα : α ∈ Good₀
      · simp only [hα, ↓reduceIte, mul_one]; linarith
      · simp only [hα, ↓reduceIte, mul_zero, add_zero]
        have hlt : p α < γ / 2 := not_le.mp (by simpa [Good₀] using hα)
        exact hlt.le
    have hexp := havg.trans (expect_le_expect fun α _ => hpt α)
    rw [expect_add_distrib, Fintype.expect_const, ← mul_expect] at hexp
    have hfrac : (𝔼 α, if α ∈ Good₀ then (1 : ℝ) else 0) =
        (#Good₀ : ℝ) / (Fintype.card (Transcript k ℓ (fun i => r i.castSucc)) : ℝ) := by
      have hsum_eq : (∑ α : Transcript k ℓ (fun i => r i.castSucc),
          if α ∈ Good₀ then (1 : ℝ) else 0) = (#Good₀ : ℝ) := by simp
      rw [expect_eq_sum_div_card, hsum_eq, card_univ]
    rw [hfrac] at hexp
    nlinarith [show (0 : ℝ) ≤ (#Good₀ : ℝ) /
      (Fintype.card (Transcript k ℓ (fun i => r i.castSucc)) : ℝ) by positivity]
  have hcard_pos : (0 : ℝ) < Fintype.card (Transcript k ℓ (fun i => r i.castSucc)) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hGood₀_pos : 0 < #Good₀ := by
    by_contra h0
    have h0' : #Good₀ = 0 := Nat.eq_zero_of_not_pos h0
    rw [h0', Nat.cast_zero, zero_div] at hGood₀_dens
    linarith
  have : Nonempty ↥Good₀ :=
    ⟨⟨(card_pos.mp hGood₀_pos).choose, (card_pos.mp hGood₀_pos).choose_spec⟩⟩
  obtain ⟨B_R, hB_R_card, hfam⟩ := most_functions_from_family_corrupted
    (ι := ↥Good₀) (ℓ := N) (h := h) (γ := γ / 2) (δ := 1 / 3)
    (by linarith) (by linarith) (by norm_num) (by norm_num) hh8 hhN hh_bound
    (fun a => lastRoundBool π a.1) (fun _ => true)
    (fun a => (mem_filter.mp a.2).2)
  rw [one_div_one_div] at hB_R_card
  simp only [Set.indicator_apply, Set.mem_ofPred_eq] at hfam
  refine ⟨B_R, hB_R_card, ?_⟩
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  let P (α : Transcript k ℓ (fun i => r i.castSucc)) : Prop :=
    ∃ B_H : Finset (Fin N), #B_H ≤ h ∧ CanBiasBool (lastRoundBool π α) (B_R ∪ B_H) true (1 - γ / 2)
  have hsum_ge :
      (2 / 3 : ℝ) * (#Good₀ : ℝ) ≤ ∑ α ∈ Good₀, if P α then (1 : ℝ) else 0 := by
    rw [expect_eq_sum_div_card, card_univ, Fintype.card_coe,
      le_div_iff₀ (Nat.cast_pos.mpr hGood₀_pos)] at hfam
    have hsub : (∑ a : ↥Good₀, if P a.1 then (1 : ℝ) else 0) =
        ∑ α ∈ Good₀, if P α then (1 : ℝ) else 0 :=
      sum_coe_sort Good₀ (fun α => if P α then (1 : ℝ) else 0)
    rw [hsub] at hfam
    linarith
  have hsum_all : (∑ α ∈ Good₀, if P α then (1 : ℝ) else 0) ≤
      ∑ α : Transcript k ℓ (fun i => r i.castSucc), if P α then (1 : ℝ) else 0 :=
    sum_le_univ_sum_of_nonneg fun α => by split_ifs <;> norm_num
  rw [expect_eq_sum_div_card, card_univ, le_div_iff₀ hcard_pos]
  rw [le_div_iff₀ hcard_pos] at hGood₀_dens
  nlinarith

/-- One-round `CanBiasBool` lifted to a 1-round `Protocol`. -/
theorem canBiasProtocol_one_round_of_canBiasBool {ℓ r₀ : ℕ}
    (π : Protocol 1 ℓ (fun _ => r₀) Bool) (S : Finset (Fin (ℓ * r₀))) (o : Bool) {p : ℝ}
    (hbias : CanBiasBool (fun z => π (fun _ => flattenRound.symm z)) S o p) :
    CanBiasProtocol π (playersOfBits S) o p := by
  classical
  set B := playersOfBits S
  obtain ⟨A, hA⟩ := exists_round_strategy_of_canBiasBool
    (fun x => π (fun _ => x)) S Subset.rfl o hbias
  let σ : Strategy 1 ℓ (fun _ => r₀) B := fun _ hist => A (hist ⟨0, Nat.zero_le _⟩)
  refine ⟨σ, ?_⟩
  rw [execProb_eq_expect]
  let e : GoodTranscript 1 ℓ (fun _ => r₀) B ≃ (↥Bᶜ → BitString r₀) :=
    { toFun := fun α => α 0
      invFun := fun y _ => y
      left_inv := fun α => funext fun i => by fin_cases i; rfl
      right_inv := fun _ => rfl }
  rw [Fintype.expect_equiv e _
    (fun y => if π (fun _ q => if h : q ∈ B then A y ⟨q, h⟩ else y ⟨q, mem_compl.mpr h⟩) = o
      then (1 : ℝ) else 0) fun α => by
        have htr : mergeTranscript B σ α =
            fun _ q => if h : q ∈ B then A (α 0) ⟨q, h⟩ else α 0 ⟨q, mem_compl.mpr h⟩ := by
          funext i q; fin_cases i; rfl
        rw [exec_apply_of_mergeTranscript_eq _ _ _ _ htr]; simp [e]]
  exact hA

/-- Trivial biasing by all players `B = univ` whenever `Pr[π = o] > 0`. -/
private theorem canBiasProtocol_univ {k ℓ : ℕ} {r : Fin k → ℕ}
    (π : Protocol k ℓ r Bool) (o : Bool)
    (hpos : 0 < unbiasedProb π {o}) : CanBiasProtocol π univ o 1 := by
  classical
  have hex : ∃ t : Transcript k ℓ r, π t = o := by
    by_contra hall
    push Not at hall
    rw [unbiasedProb_eq_expect] at hpos
    simp only [Set.mem_singleton_iff] at hpos
    have h0 : (𝔼 t : Transcript k ℓ r, if π t = o then (1 : ℝ) else 0) = 0 := by
      have : ∀ t, (if π t = o then (1 : ℝ) else 0) = 0 := fun t => ite_eq_right (hall t)
      simp [this]
    linarith
  obtain ⟨t₀, ht₀⟩ := hex
  let σ : Strategy k ℓ r univ := fun i _ p => t₀ i p.1
  refine ⟨σ, ?_⟩
  rw [execProb_eq_expect]
  have hconst (α : GoodTranscript k ℓ r univ) : exec π univ σ α = o := by
    have htr : mergeTranscript univ σ α = t₀ := by
      funext i p
      rw [mergeTranscript_apply_of_mem _ _ _ (mem_univ p)]
    rw [exec_apply_of_mergeTranscript_eq _ _ _ _ htr, ht₀]
  simp [hconst]

/-- **Shared delayed-commitment inductive step** for `(k + 1)`-round protocols: combines Step 1
(`step_1b_assertion` + first induction), Step 2 (deterministic halving loop + second induction),
Step 3 (third induction), and Step 4 (`protocol_bias_combine_last_round`). -/
theorem delayed_commitment_step {k ℓ h c : ℕ} {r : Fin (k + 1) → ℕ} {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1 / 4)
    (hh8 : 8 ≤ h) (hc1 : 1 ≤ c) (hcN : c ≤ ℓ * r (Fin.last k))
    (hhN : h ≤ ℓ * r (Fin.last k))
    (hh_bound : (h : ℝ) * Real.logb 2 ((h : ℝ) / 2) <
      40 * ((ℓ * r (Fin.last k) : ℕ) : ℝ) / (γ / 2))
    (π : Protocol (k + 1) ℓ r Bool) (hπ : γ ≤ unbiasedProb π {true})
    (ih_cost : ℝ → ℝ) (hcost_nn : ∀ γ', 0 < γ' → γ' < 1 / 4 → 0 ≤ ih_cost γ')
    (ih : ∀ (π' : Protocol k ℓ (fun i => r i.castSucc) Bool) (γ' : ℝ),
      γ / 6 ≤ γ' → γ' < 1 / 4 → γ' ≤ unbiasedProb π' {true} →
      ∃ B : Finset (Fin ℓ), (#B : ℝ) ≤ ih_cost γ' ∧ CanBiasProtocol π' B true (1 - γ')) :
    ∃ B : Finset (Fin ℓ),
      (#B : ℝ) ≤
        100 * ((ℓ * r (Fin.last k) : ℕ) : ℝ) * Real.logb 2 3 / ((γ / 2) * Real.logb 2 (h : ℝ)) +
        (h : ℝ) * (c : ℝ) +
        ih_cost (γ / 6) +
        (h : ℝ) * Real.logb 2 (4 * ((ℓ * r (Fin.last k) : ℕ) : ℝ) / (c : ℝ)) * ih_cost (1 / 5) +
        ih_cost (γ / 2) ∧
      CanBiasProtocol π B true (1 - γ) := by
  classical
  set r' : Fin k → ℕ := fun i => r i.castSucc
  set N : ℕ := ℓ * r (Fin.last k)
  have hNpos : 0 < N := by omega
  -- Step 1(a)–(b): common random bit-set `B_R_bits` and heavy-tuple function `g`.
  obtain ⟨B_R_bits, hBR_card, hdens⟩ :=
    step_1b_assertion hγ0 hγ1 hh8 hhN hh_bound π hπ
  let P (α : Transcript k ℓ r') : Prop :=
    ∃ B_H : Finset (Fin N), #B_H ≤ h ∧
      CanBiasBool (lastRoundBool π α) (B_R_bits ∪ B_H) true (1 - γ / 2)
  let g (α : Transcript k ℓ r') : Option (Fin h → Fin N) :=
    if hα : P α then
      some (exists_tuple_covering hNpos hα.choose_spec.1).choose
    else none
  have hg_spec (α : Transcript k ℓ r') (v : Fin h → Fin N) (hg : g α = some v) :
      CanBiasBool (lastRoundBool π α) (B_R_bits ∪ univ.image v) true (1 - γ / 2) := by
    by_cases hα : P α
    · simp only [g, hα, ↓reduceDIte, Option.some.injEq] at hg
      subst hg
      have hsub := (exists_tuple_covering hNpos hα.choose_spec.1).choose_spec
      have hbias := hα.choose_spec.2
      rw [canBiasBool_iff_expect_biasFunc] at hbias ⊢
      exact hbias.trans (expect_biasFunc_mono _ (union_subset_union_right hsub) true)
    · simp [g, hα] at hg
  -- Event `GoodSet C := {α | ∃ v, g α = some v ∧ ∀ j, v j ∈ C j}`.
  let GoodSet (C : Fin h → Finset (Fin N)) : Set (Transcript k ℓ r') :=
    {α | ∃ v : Fin h → Fin N, g α = some v ∧ ∀ j, v j ∈ C j}
  -- Step 1(c): first induction on `π₁ α := decide (α ∈ GoodSet (fun _ => univ))`.
  let π₁ : Protocol k ℓ r' Bool := fun α => decide (P α)
  have hπ₁ : γ / 6 ≤ unbiasedProb π₁ {true} := by
    rw [unbiasedProb_eq_expect]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq] at hdens
    refine hdens.trans_eq (expect_congr rfl fun α _ => ?_)
    simp only [π₁, Set.mem_singleton_iff, decide_eq_true_eq]
    rfl
  obtain ⟨B₁, hB₁_card, σ₁, hσ₁⟩ := ih π₁ (γ / 6) (by linarith) (by linarith) hπ₁
  have hσ₁_good : (3 / 4 : ℝ) ≤
    execProb (id : Protocol k ℓ r' _) B₁ σ₁ (GoodSet (fun _ => univ)) := by
    have heq : execProb π₁ B₁ σ₁ {true} =
        execProb (id : Protocol k ℓ r' _) B₁ σ₁ (GoodSet (fun _ => univ)) := by
      rw [execProb_eq_expect, execProb_eq_expect]
      refine expect_congr rfl fun α _ => ?_
      have hiff : π₁ (mergeTranscript B₁ σ₁ α) = true ↔
          mergeTranscript B₁ σ₁ α ∈ GoodSet (fun _ => univ) := by
        simp only [π₁, decide_eq_true_eq, GoodSet, Set.mem_ofPred_eq, g]
        constructor
        · intro hα
          exact ⟨(exists_tuple_covering hNpos hα.choose_spec.1).choose,
            by simp [hα], fun _ => mem_univ _⟩
        · rintro ⟨v, hv, -⟩
          by_contra hnot; simp [hnot] at hv
      exact if_congr hiff rfl rfl
    rw [← heq]
    linarith
  -- Step 2: halving loop shrinking all `C j` to `#(C j) ≤ c` by induction on `∑ j, halveSteps c #(C
  -- j)`.
  have hloop : ∀ (M : ℕ) (C : Fin h → Finset (Fin N)) (B_cur : Finset (Fin ℓ))
      (σ_cur : Strategy k ℓ r' B_cur),
      (∑ j : Fin h, halveSteps c #(C j)) ≤ M →
      (3 / 4 : ℝ) ≤ execProb (id : Protocol k ℓ r' _) B_cur σ_cur (GoodSet C) →
      ∃ (C' : Fin h → Finset (Fin N)) (B_fin : Finset (Fin ℓ)) (σ_fin : Strategy k ℓ r' B_fin),
        (∀ j, #(C' j) ≤ c) ∧
        (#B_fin : ℝ) ≤ (#B_cur : ℝ) + (M : ℝ) * ih_cost (1 / 5) ∧
        (3 / 4 : ℝ) ≤ execProb (id : Protocol k ℓ r' _) B_fin σ_fin (GoodSet C') := by
    intro M
    induction M with
    | zero =>
      intro C B_cur σ_cur hM hprob
      refine ⟨C, B_cur, σ_cur, fun j => ?_, by simp, hprob⟩
      have hj0 : halveSteps c #(C j) = 0 :=
        Nat.eq_zero_of_le_zero ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)).trans hM)
      by_contra hgt
      push Not at hgt
      rw [halveSteps_pos_succ hc1 hgt] at hj0
      omega
    | succ M ihM =>
      intro C B_cur σ_cur hM hprob
      by_cases hall : ∀ j : Fin h, #(C j) ≤ c
      · refine ⟨C, B_cur, σ_cur, hall, ?_, hprob⟩
        have hnn : 0 ≤ ((M + 1 : ℕ) : ℝ) * ih_cost (1 / 5) :=
          mul_nonneg (Nat.cast_nonneg _) (hcost_nn (1 / 5) (by norm_num) (by norm_num))
        linarith
      · push Not at hall
        obtain ⟨j₀, hj₀⟩ := hall
        obtain ⟨A₁, A₂, hunion, hdisj, hA₁, hA₂⟩ := exists_halving_partition (C j₀)
        let C₁ := Function.update C j₀ A₁
        let C₂ := Function.update C j₀ A₂
        have hadd :
            execProb (id : Protocol k ℓ r' _) B_cur σ_cur (GoodSet C) =
              execProb (id : Protocol k ℓ r' _) B_cur σ_cur (GoodSet C₁) +
              execProb (id : Protocol k ℓ r' _) B_cur σ_cur (GoodSet C₂) := by
          rw [execProb_eq_expect, execProb_eq_expect, execProb_eq_expect, ← expect_add_distrib]
          refine expect_congr rfl fun α _ => ?_
          set t := exec (id : Protocol k ℓ r' _) B_cur σ_cur α
          by_cases hC : t ∈ GoodSet C
          · have ⟨v, hv, hvm⟩ := hC
            have hvj : v j₀ ∈ A₁ ∪ A₂ := hunion.symm ▸ hvm j₀
            rcases mem_union.mp hvj with h1 | h2
            · have hm1 : t ∈ GoodSet C₁ := ⟨v, hv, fun j => by
                by_cases hj : j = j₀
                · subst hj; simpa [C₁] using h1
                · simpa [C₁, Function.update_of_ne hj] using hvm j⟩
              have hm2 : t ∉ GoodSet C₂ := by
                rintro ⟨v', hv', hvm'⟩
                have hvv : v' = v := Option.some.inj (hv'.symm.trans hv)
                rw [hvv] at hvm'
                have : v j₀ ∈ A₂ := by simpa [C₂] using hvm' j₀
                exact Finset.disjoint_left.mp hdisj h1 this
              rw [ite_eq_left hC, ite_eq_left hm1, ite_eq_right hm2, add_zero]
            · have hm2 : t ∈ GoodSet C₂ := ⟨v, hv, fun j => by
                by_cases hj : j = j₀
                · subst hj; simpa [C₂] using h2
                · simpa [C₂, Function.update_of_ne hj] using hvm j⟩
              have hm1 : t ∉ GoodSet C₁ := by
                rintro ⟨v', hv', hvm'⟩
                have hvv : v' = v := Option.some.inj (hv'.symm.trans hv)
                rw [hvv] at hvm'
                have : v j₀ ∈ A₁ := by simpa [C₁] using hvm' j₀
                exact Finset.disjoint_left.mp hdisj this h2
              rw [ite_eq_left hC, ite_eq_right hm1, ite_eq_left hm2, zero_add]
          · have hm1 : t ∉ GoodSet C₁ := fun ⟨v, hv, hvm⟩ => hC ⟨v, hv, fun j => by
              by_cases hj : j = j₀
              · subst hj; exact hunion ▸ mem_union_left A₂ (by simpa [C₁] using hvm j)
              · simpa [C₁, Function.update_of_ne hj] using hvm j⟩
            have hm2 : t ∉ GoodSet C₂ := fun ⟨v, hv, hvm⟩ => hC ⟨v, hv, fun j => by
              by_cases hj : j = j₀
              · subst hj; exact hunion ▸ mem_union_right A₁ (by simpa [C₂] using hvm j)
              · simpa [C₂, Function.update_of_ne hj] using hvm j⟩
            rw [ite_eq_right hC, ite_eq_right hm1, ite_eq_right hm2, add_zero]
        have hpick : ∃ A : Finset (Fin N), #A ≤ (#(C j₀) + 1) / 2 ∧
            (3 / 8 : ℝ) ≤ execProb (id : Protocol k ℓ r' _) B_cur σ_cur
              (GoodSet (Function.update C j₀ A)) := by
          by_cases h1 : (3 / 8 : ℝ) ≤ execProb (id : Protocol k ℓ r' _) B_cur σ_cur (GoodSet C₁)
          · exact ⟨A₁, hA₁, h1⟩
          · exact ⟨A₂, hA₂, by linarith⟩
        obtain ⟨A, hAcard, hAprob⟩ := hpick
        let C_next := Function.update C j₀ A
        let π_step : Protocol k ℓ r' Bool :=
          applyStrategy (fun α => decide (α ∈ GoodSet C_next)) B_cur σ_cur
        have hπ_step : (1 / 5 : ℝ) ≤ unbiasedProb π_step {true} := by
          rw [unbiasedProb_applyStrategy, execProb_decide_mem (GoodSet C_next)]
          linarith
        obtain ⟨B_step, hB_step_card, σ_step, hσ_step⟩ :=
          ih π_step (1 / 5) (by linarith) (by norm_num) hπ_step
        obtain ⟨σ_next, hσ_next⟩ := protocol_bias_compose
          (fun α => decide (α ∈ GoodSet C_next)) B_cur B_step σ_cur σ_step {true}
        have hnext_prob :
            (3 / 4 : ℝ) ≤ execProb (id : Protocol k ℓ r' _) (B_cur ∪ B_step) σ_next (GoodSet C_next)
              := by
          rw [← execProb_decide_mem (GoodSet C_next)]; linarith
        have hM_drop : (∑ j : Fin h, halveSteps c #(C_next j)) ≤ M := by
          have hsplit := (add_sum_erase univ (fun j => halveSteps c #(C j)) (mem_univ j₀)).symm
          have hsplit' :=
            (add_sum_erase univ (fun j => halveSteps c #(C_next j)) (mem_univ j₀)).symm
          have hother : ∑ j ∈ univ.erase j₀, halveSteps c #(C_next j) =
              ∑ j ∈ univ.erase j₀, halveSteps c #(C j) :=
            sum_congr rfl fun j hj => by
              have hne : j ≠ j₀ := (mem_erase.mp hj).1
              simp [C_next, Function.update_of_ne hne]
          have hdrop_j0 : halveSteps c #(C_next j₀) + 1 ≤ halveSteps c #(C j₀) := by
            rw [halveSteps_pos_succ hc1 hj₀]
            have : #(C_next j₀) = #A := by simp [C_next]
            rw [this]
            have := halveSteps_le_of_le (c := c) hAcard
            omega
          omega
        obtain ⟨C', B_fin, σ_fin, hC'card, hBfin_card, hfin_prob⟩ :=
          ihM C_next (B_cur ∪ B_step) σ_next hM_drop hnext_prob
        refine ⟨C', B_fin, σ_fin, hC'card, ?_, hfin_prob⟩
        have hunion_card : (#(B_cur ∪ B_step) : ℝ) ≤ (#B_cur : ℝ) + (#B_step : ℝ) := by
          exact_mod_cast card_union_le B_cur B_step
        rw [Nat.cast_add, Nat.cast_one]
        linarith
  set M₀ : ℕ := h * halveSteps c N
  have hM₀_eq : (∑ _j : Fin h, halveSteps c #(univ : Finset (Fin N))) ≤ M₀ := by
    simp [M₀, card_univ, Fintype.card_fin]
  obtain ⟨C_fin, B_loop, σ_loop, hC_fin_card, hB_loop_card, hσ_loop⟩ :=
    hloop M₀ (fun _ => univ) B₁ σ₁ hM₀_eq hσ₁_good
  -- Step 3: third induction to boost `GoodSet C_fin` from `3 / 4` to `1 - γ / 2`.
  let π₃ : Protocol k ℓ r' Bool :=
    applyStrategy (fun α => decide (α ∈ GoodSet C_fin)) B_loop σ_loop
  have hπ₃ : γ / 2 ≤ unbiasedProb π₃ {true} := by
    rw [unbiasedProb_applyStrategy, execProb_decide_mem (GoodSet C_fin)]
    linarith
  obtain ⟨B₃, hB₃_card, σ₃, hσ₃⟩ := ih π₃ (γ / 2) (by linarith) (by linarith) hπ₃
  set B_I := B_loop ∪ B₃
  obtain ⟨σ_I, hσ_I⟩ := protocol_bias_compose
    (fun α => decide (α ∈ GoodSet C_fin)) B_loop B₃ σ_loop σ₃ {true}
  have hI_prob : 1 - γ / 2 ≤ execProb (id : Protocol k ℓ r' _) B_I σ_I (GoodSet C_fin) := by
    exact hσ₃.trans (hσ_I.trans_eq (execProb_decide_mem (GoodSet C_fin) B_I σ_I))
  -- Step 4: combine `B_I` with `B_last := playersOfBits (B_R_bits ∪ ⋃ j, C_fin j)`.
  let B_H_bits : Finset (Fin N) := univ.biUnion C_fin
  let S_last : Finset (Fin N) := B_R_bits ∪ B_H_bits
  let B_last : Finset (Fin ℓ) := playersOfBits S_last
  have hlast : ∀ α ∈ GoodSet C_fin,
      ∃ A : (↥(B_I ∪ B_last)ᶜ → BitString (r (Fin.last k))) →
            (↥(B_I ∪ B_last) → BitString (r (Fin.last k))),
        1 - γ / 2 ≤ 𝔼 y : ↥(B_I ∪ B_last)ᶜ → BitString (r (Fin.last k)),
          if π (Fin.snoc α (fun q =>
              if h : q ∈ B_I ∪ B_last then A y ⟨q, h⟩ else y ⟨q, mem_compl.mpr h⟩)) = true
          then (1 : ℝ) else 0 := by
    rintro α ⟨v, hv, hvm⟩
    have hbias_v := hg_spec α v hv
    have hsub_v : B_R_bits ∪ univ.image v ⊆ S_last := by
      refine union_subset_union_right ?_
      intro x hx
      obtain ⟨j, -, rfl⟩ := mem_image.mp hx
      exact mem_biUnion.mpr ⟨j, mem_univ j, hvm j⟩
    have hbias_S : CanBiasBool (lastRoundBool π α) S_last true (1 - γ / 2) := by
      rw [canBiasBool_iff_expect_biasFunc] at hbias_v ⊢
      exact hbias_v.trans (expect_biasFunc_mono _ hsub_v true)
    exact exists_round_strategy_of_canBiasBool (fun x => π (Fin.snoc α x)) S_last
      (subset_union_right (s₁ := B_I) (s₂ := B_last)) true hbias_S
  have hcomb := protocol_bias_combine_last_round π (GoodSet C_fin) B_I B_last σ_I true
    (by linarith) hI_prob hlast
  refine ⟨B_I ∪ B_last, ?_, ?_⟩
  · -- Bound `#(B_I ∪ B_last)`.
    have hBH_card : (#B_H_bits : ℝ) ≤ (h : ℝ) * (c : ℝ) := by
      have h1 : #B_H_bits ≤ ∑ j : Fin h, #(C_fin j) := card_biUnion_le
      have h2 : ∑ j : Fin h, #(C_fin j) ≤ h * c := by
        calc ∑ j : Fin h, #(C_fin j) ≤ ∑ _j : Fin h, c := sum_le_sum fun j _ => hC_fin_card j
          _ = h * c := by simp
      exact_mod_cast h1.trans h2
    have hBlast_card : (#B_last : ℝ) ≤ (#B_R_bits : ℝ) + (h : ℝ) * (c : ℝ) := by
      have h1 : #B_last ≤ #S_last := card_playersOfBits_le S_last
      have h2 : #S_last ≤ #B_R_bits + #B_H_bits := card_union_le B_R_bits B_H_bits
      have h3 : (#B_last : ℝ) ≤ (#B_R_bits : ℝ) + (#B_H_bits : ℝ) := by
        exact_mod_cast h1.trans h2
      linarith
    have hM₀_le : (M₀ : ℝ) ≤ (h : ℝ) * Real.logb 2 (4 * (N : ℝ) / (c : ℝ)) := by
      rw [show (M₀ : ℝ) = (h : ℝ) * (halveSteps c N : ℝ) by simp [M₀]]
      exact mul_le_mul_of_nonneg_left (halveSteps_le_logb hc1 hcN) (Nat.cast_nonneg h)
    have hM₀_cost : (M₀ : ℝ) * ih_cost (1 / 5) ≤
        (h : ℝ) * Real.logb 2 (4 * (N : ℝ) / (c : ℝ)) * ih_cost (1 / 5) :=
      mul_le_mul_of_nonneg_right hM₀_le (hcost_nn (1 / 5) (by norm_num) (by norm_num))
    have htot1 : (#(B_I ∪ B_last) : ℝ) ≤ (#B_I : ℝ) + (#B_last : ℝ) := by
      exact_mod_cast card_union_le B_I B_last
    have htot2 : (#B_I : ℝ) ≤ (#B_loop : ℝ) + (#B₃ : ℝ) := by
      exact_mod_cast card_union_le B_loop B₃
    linarith
  · obtain ⟨σ, hσ⟩ := hcomb
    refine ⟨σ, ?_⟩
    have hsq : 1 - γ ≤ (1 - γ / 2) * (1 - γ / 2) := by nlinarith
    exact hsq.trans hσ

/-! ### Helper real-analysis inequalities for `2^x` and `log₂` -/

/-- Elementary polynomial lower bound on `2 ^ x`: for `x ≥ 0`, `x ^ 3 / 48 ≤ 2 ^ x`. -/
theorem cube_div_48_le_two_rpow {x : ℝ} (hx : 0 ≤ x) :
    x ^ 3 / 48 ≤ (2 : ℝ) ^ x := by
  rw [Real.rpow_def_of_pos two_pos]
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hnn : 0 ≤ Real.log 2 * x := mul_nonneg (by linarith) hx
  have hsum := Real.sum_le_exp_of_nonneg hnn 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
  norm_num at hsum
  have h3 : (Real.log 2 * x) ^ 3 / 6 ≤ Real.exp (Real.log 2 * x) := by
    have h1 : 0 ≤ Real.log 2 * x := hnn
    have h2 : 0 ≤ (Real.log 2 * x) ^ 2 / 2 := by positivity
    linarith
  have hlb : x ^ 3 / 48 ≤ (Real.log 2 * x) ^ 3 / 6 := by
    have : (x / 2) ^ 3 ≤ (Real.log 2 * x) ^ 3 :=
      pow_le_pow_left₀ (by linarith) (by nlinarith) 3
    linarith [show (x / 2) ^ 3 / 6 = x ^ 3 / 48 by ring]
  exact hlb.trans h3

/-- For `x > 0`, `Real.logb 2 x ≤ 4 * √x`. -/
theorem logb_two_le_four_sqrt {x : ℝ} (hx : 0 < x) :
    Real.logb 2 x ≤ 4 * √x := by
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hsq : x = (√x) ^ 2 := (Real.sq_sqrt hx.le).symm
  have hln : Real.log x ≤ 2 * √x := by
    conv_lhs => rw [hsq]
    rw [Real.log_pow]
    push_cast
    have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
    linarith
  rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]
  have hsqrt_nn : 0 ≤ √x := Real.sqrt_nonneg x
  nlinarith

/-- Base-2 logarithm of `3` is strictly less than `2`. -/
theorem logb_two_three_lt_two : Real.logb 2 3 < 2 := by
  calc Real.logb 2 3 < Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) :=
        Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)
    _ = 2 := by rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]; norm_num

/-- Helper avoiding literal evaluation of large `Nat.twoTower (n + 1)` powers. -/
theorem two_pow_le_twoTower_succ {m n : ℕ} (h : m ≤ Nat.twoTower n) :
    2 ^ m ≤ Nat.twoTower (n + 1) := by
  rw [Nat.twoTower_succ]
  exact Nat.pow_le_pow_right two_pos h

/-! ### Main lower bound for 1-bit-per-round protocols (`thm: protocol lb`, `cor: round lb`) -/

/-- **Core induction for `thm: protocol lb`**: for every `k ≥ 1`, `ℓ ≥ 2`, `0 < γ < 1 / 4`, if
`0 < iterLogReal k ℓ` and `π` is a `k`-round 1-bit-per-round protocol over `ℓ` players with
`Pr[π = true] ≥ γ`, then there exists `B ⊆ Fin ℓ` with `#B ≤ 10^7 * ℓ / (γ * iterLogReal k ℓ)`
such that `B` `(1 - γ)`-biases `π` towards `true`. -/
private theorem protocol_lb_aux : ∀ (k : ℕ), 1 ≤ k → ∀ {ℓ : ℕ}, 2 ≤ ℓ →
    ∀ {γ : ℝ}, 0 < γ → γ < 1 / 4 → 0 < iterLogReal k (ℓ : ℝ) →
    ∀ (π : UniformProtocol k ℓ 1 Bool), γ ≤ unbiasedProb π {true} →
      ∃ B : Finset (Fin ℓ),
        (#B : ℝ) ≤ (10 ^ 7 : ℝ) * (ℓ : ℝ) / (γ * iterLogReal k (ℓ : ℝ)) ∧
        CanBiasProtocol π B true (1 - γ)
  | 0, hk, _, _, _, _, _, _, _, _ => by omega
  | 1, _, ℓ, hℓ, γ, hγ0, _, hLpos, π, hπ => by
    have hL : iterLogReal 1 (ℓ : ℝ) = Real.logb 2 (ℓ : ℝ) :=
      iterLogReal_succ_of_one_lt (by rw [iterLogReal_zero]; exact_mod_cast (by omega : 1 < ℓ))
    let f : (Fin (ℓ * 1) → Bool) → Bool := fun z => π (fun _ => flattenRound.symm z)
    have hf : γ ≤ 𝔼 z : Fin (ℓ * 1) → Bool, if f z = true then (1 : ℝ) else 0 := by
      rw [unbiasedProb_eq_expect] at hπ
      let e : Transcript 1 ℓ (fun _ => 1) ≃ (Fin (ℓ * 1) → Bool) :=
        { toFun := fun t => flattenRound (t 0)
          invFun := fun z _ => flattenRound.symm z
          left_inv := fun t => funext fun i => by fin_cases i; simp
          right_inv := fun z => by simp }
      refine hπ.trans_eq (Fintype.expect_equiv e _ _ fun t => ?_)
      have harg : (fun _ : Fin 1 => flattenRound.symm (e t)) = t := by
        funext i; fin_cases i; simp [e]
      simp [f, harg]
    have hN2 : 2 ≤ ℓ * 1 := by omega
    obtain ⟨S, hScard, hSbias⟩ := kkl_biasing hN2 hγ0 f true hf
    refine ⟨playersOfBits S, ?_, canBiasProtocol_one_round_of_canBiasBool π S true hSbias⟩
    have h1 : (#(playersOfBits S) : ℝ) ≤ (#S : ℝ) := Nat.cast_le.mpr (card_playersOfBits_le S)
    have hScard' : (#S : ℝ) ≤ 10 * (ℓ : ℝ) / (γ * Real.logb 2 (ℓ : ℝ)) := by
      simpa [mul_one] using hScard
    rw [hL]
    have hlogb_pos : 0 < Real.logb 2 (ℓ : ℝ) := by linarith
    have h10 : (10 : ℝ) * (ℓ : ℝ) / (γ * Real.logb 2 (ℓ : ℝ)) ≤
        (10 ^ 7 : ℝ) * (ℓ : ℝ) / (γ * Real.logb 2 (ℓ : ℝ)) :=
      div_le_div_of_nonneg_right (by nlinarith [show (0 : ℝ) ≤ (ℓ : ℝ) by positivity])
        (mul_pos hγ0 hlogb_pos).le
    exact h1.trans (hScard'.trans h10)
  | k + 2, _, ℓ, hℓ, γ, hγ0, hγ1, hLpos, π, hπ => by
    set L : ℝ := iterLogReal (k + 2) (ℓ : ℝ)
    set M : ℝ := iterLogReal (k + 1) (ℓ : ℝ)
    have hMgt1 : 1 < M := one_lt_of_iterLogReal_succ_pos hLpos
    have hL_eq : L = Real.logb 2 M := iterLogReal_succ_of_one_lt hMgt1
    have hM_eq : (2 : ℝ) ^ L = M := two_rpow_iterLogReal_succ hLpos
    have hM_pos : 0 < M := by linarith
    by_cases hLsmall : L ≤ 10 ^ 7
    · -- When `log₂^(k+2) ℓ ≤ 10^7`, `B = univ` trivially satisfies `#B = ℓ ≤ 10^7 * ℓ / (γ * L)`.
      refine ⟨univ, ?_, ?_⟩
      · rw [card_univ, Fintype.card_fin, le_div_iff₀ (mul_pos hγ0 hLpos)]
        have h1 : γ * L ≤ 10 ^ 7 := by nlinarith
        nlinarith [show (0 : ℝ) ≤ (ℓ : ℝ) by positivity]
      · obtain ⟨σ, hσ⟩ := canBiasProtocol_univ π true (hγ0.trans_le hπ)
        exact ⟨σ, by linarith⟩
    · -- Large regime: `L > 10^7`, so `M = 2^L > 2^(10^7)`.
      push Not at hLsmall
      have hM_huge : L ^ 3 / 48 ≤ M := by
        rw [← hM_eq]; exact cube_div_48_le_two_rpow hLpos.le
      have hM_ge_1e18 : (10 ^ 18 : ℝ) ≤ M := by nlinarith [pow_pos hLpos 2]
      have hlogℓ_ge_M : M ≤ Real.logb 2 (ℓ : ℝ) := by
        have h1 := iterLogReal_anti (j := 1) (k := k + 1) (x := (ℓ : ℝ))
          (Nat.cast_nonneg ℓ) (by omega)
        rwa [iterLogReal_succ_of_one_lt (k := 0)
          (by rw [iterLogReal_zero]; exact_mod_cast (by omega : 1 < ℓ))] at h1
      have h2M_le_ℓ : (2 : ℝ) ^ M ≤ (ℓ : ℝ) := by
        calc (2 : ℝ) ^ M ≤ (2 : ℝ) ^ Real.logb 2 (ℓ : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two hlogℓ_ge_M
          _ = (ℓ : ℝ) := Real.rpow_logb two_pos one_lt_two.ne' (by positivity)
      have hM10_le_half_ℓ : 2 * M ^ 10 ≤ (ℓ : ℝ) := by
        have h10L : 10 * L + 1 ≤ M := by
          have : L ^ 2 ≥ 10 ^ 14 := by nlinarith
          nlinarith
        calc 2 * M ^ 10 = (2 : ℝ) ^ (1 : ℝ) * ((2 : ℝ) ^ L) ^ (10 : ℕ) := by
              rw [Real.rpow_one, hM_eq]
          _ = (2 : ℝ) ^ (10 * L + 1) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
              congr 1; push_cast; ring
          _ ≤ (2 : ℝ) ^ M := Real.rpow_le_rpow_of_exponent_le one_le_two h10L
          _ ≤ (ℓ : ℝ) := h2M_le_ℓ
      -- Set `h = ⌊M^(1/100)⌋` and `c = ⌊ℓ / M^10⌋`.
      set h : ℕ := Nat.floor (M ^ ((1 : ℝ) / 100))
      set c : ℕ := Nat.floor ((ℓ : ℝ) / M ^ 10)
      have hM100_eq : M ^ ((1 : ℝ) / 100) = (2 : ℝ) ^ (L / 100) := by
        rw [← hM_eq, ← Real.rpow_mul two_pos.le]; congr 1; ring
      have hM100_ge : (1000 : ℝ) ≤ M ^ ((1 : ℝ) / 100) := by
        rw [hM100_eq]
        have h1 := cube_div_48_le_two_rpow (x := L / 100) (by positivity)
        have hL100 : (10 ^ 5 : ℝ) ≤ L / 100 := by linarith
        nlinarith [sq_nonneg (L / 100)]
      have hh_lo : M ^ ((1 : ℝ) / 100) / 2 ≤ (h : ℝ) := by
        have hfl := Nat.sub_one_lt_floor (M ^ ((1 : ℝ) / 100))
        linarith
      have hh_hi : (h : ℝ) ≤ M ^ ((1 : ℝ) / 100) := Nat.floor_le (by positivity)
      have hh8 : 8 ≤ h := by
        have : (8 : ℝ) ≤ h := by linarith
        exact_mod_cast this
      have hc_lo : (ℓ : ℝ) / (2 * M ^ 10) ≤ (c : ℝ) := by
        have hdiv : (2 : ℝ) ≤ (ℓ : ℝ) / M ^ 10 := by
          rw [le_div_iff₀ (pow_pos hM_pos 10)]; linarith
        have hfl := Nat.sub_one_lt_floor ((ℓ : ℝ) / M ^ 10)
        have : (ℓ : ℝ) / (2 * M ^ 10) = ((ℓ : ℝ) / M ^ 10) / 2 := by ring
        linarith
      have hc_hi : (c : ℝ) ≤ (ℓ : ℝ) / M ^ 10 := Nat.floor_le (by positivity)
      have hc1 : 1 ≤ c := by
        have : (1 : ℝ) ≤ (ℓ : ℝ) / (2 * M ^ 10) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        have : (1 : ℝ) ≤ c := by linarith
        exact_mod_cast this
      have hcN : c ≤ ℓ * 1 := by
        rw [mul_one]
        have h1 : (c : ℝ) ≤ (ℓ : ℝ) := hc_hi.trans (div_le_self (Nat.cast_nonneg ℓ)
          (one_le_pow₀ hMgt1.le))
        exact_mod_cast h1
      have hM_le_ℓ : M ≤ (ℓ : ℝ) := by
        have h1 : M ≤ M ^ 10 := le_self_pow₀ hMgt1.le (by omega)
        linarith
      have hh_le_M : (h : ℝ) ≤ M :=
        hh_hi.trans (Real.rpow_le_self_of_one_le hMgt1.le (by norm_num))
      have hhN : h ≤ ℓ * 1 := by
        rw [mul_one]; exact_mod_cast (hh_le_M.trans hM_le_ℓ)
      have hh_bound : (h : ℝ) * Real.logb 2 ((h : ℝ) / 2) <
          40 * ((ℓ * 1 : ℕ) : ℝ) / (γ / 2) := by
        have hlogh : Real.logb 2 ((h : ℝ) / 2) ≤ (h : ℝ) :=
          (logb_two_le_self (by positivity)).trans
            (by linarith [show (0 : ℝ) ≤ (h : ℝ) by positivity])
        have hsq_le : (h : ℝ) * (h : ℝ) ≤ M := by
          calc (h : ℝ) * (h : ℝ) ≤ M ^ ((1 : ℝ) / 100) * M ^ ((1 : ℝ) / 100) :=
                mul_le_mul hh_hi hh_hi (Nat.cast_nonneg h) (by positivity)
            _ = M ^ ((2 : ℝ) / 100) := by rw [← Real.rpow_add hM_pos]; congr 1; ring
            _ ≤ M := Real.rpow_le_self_of_one_le hMgt1.le (by norm_num)
        have h1 : (h : ℝ) * Real.logb 2 ((h : ℝ) / 2) ≤ (ℓ : ℝ) :=
          (mul_le_mul_of_nonneg_left hlogh (Nat.cast_nonneg h)).trans (hsq_le.trans hM_le_ℓ)
        rw [mul_one, lt_div_iff₀ (by linarith)]
        nlinarith [show (0 : ℝ) < (ℓ : ℝ) by positivity]
      -- Invoke `delayed_commitment_step` using the induction hypothesis on `k + 1` rounds.
      let ih_cost (γ' : ℝ) : ℝ := (10 ^ 7 : ℝ) * (ℓ : ℝ) / (γ' * M)
      obtain ⟨B, hBcard, hBbias⟩ := delayed_commitment_step hγ0 hγ1 hh8 hc1 hcN hhN hh_bound π hπ
        ih_cost (fun γ' hγ'0 _ => by dsimp [ih_cost]; positivity)
        (fun π' γ' hγ'0 hγ'1 hπ' =>
          protocol_lb_aux (k + 1) (by omega) hℓ (by linarith) hγ'1 hM_pos π' hπ')
      refine ⟨B, hBcard.trans ?_, hBbias⟩
      -- Bound each of the 5 terms by a clean fraction of `10^7 * ℓ / (γ * L)`.
      have hlogh_lo : L / 200 ≤ Real.logb 2 (h : ℝ) := by
        have h1 : (2 : ℝ) ^ (L / 100 - 1) ≤ (h : ℝ) := by
          rw [Real.rpow_sub two_pos, Real.rpow_one, ← hM100_eq]; exact hh_lo
        calc L / 200 ≤ L / 100 - 1 := by linarith
          _ = Real.logb 2 ((2 : ℝ) ^ (L / 100 - 1)) := by
              rw [Real.logb_rpow two_pos one_lt_two.ne']
          _ ≤ Real.logb 2 (h : ℝ) := Real.logb_le_logb_of_le one_lt_two (by positivity) h1
      have hterm1 :
          100 * ((ℓ * 1 : ℕ) : ℝ) * Real.logb 2 3 / ((γ / 2) * Real.logb 2 (h : ℝ)) ≤
            (10 ^ 5 : ℝ) * (ℓ : ℝ) / (γ * L) := by
        rw [mul_one]
        have hnum : 100 * (ℓ : ℝ) * Real.logb 2 3 ≤ 200 * (ℓ : ℝ) := by
          nlinarith [logb_two_three_lt_two, show (0 : ℝ) ≤ (ℓ : ℝ) by positivity]
        have hden : (γ / 2) * (L / 200) ≤ (γ / 2) * Real.logb 2 (h : ℝ) :=
          mul_le_mul_of_nonneg_left hlogh_lo (by positivity)
        calc 100 * (ℓ : ℝ) * Real.logb 2 3 / ((γ / 2) * Real.logb 2 (h : ℝ))
            ≤ 200 * (ℓ : ℝ) / ((γ / 2) * (L / 200)) :=
              div_le_div₀ (by positivity) hnum (by positivity) hden
          _ = (80000 : ℝ) * (ℓ : ℝ) / (γ * L) := by field_simp; ring
          _ ≤ (10 ^ 5 : ℝ) * (ℓ : ℝ) / (γ * L) := by gcongr; norm_num
      have hL_div_M : L / M ≤ 1 / 10 ^ 6 := by
        rw [div_le_div_iff₀ hM_pos (by norm_num)]
        have hL2 : (10 ^ 14 : ℝ) ≤ L ^ 2 := by nlinarith only [hLsmall]
        nlinarith only [hM_huge, hL2, hLsmall]
      have hterm2 : (h : ℝ) * (c : ℝ) ≤ (10 ^ 5 : ℝ) * (ℓ : ℝ) / (γ * L) := by
        have hhc : (h : ℝ) * (c : ℝ) ≤ (ℓ : ℝ) / M := by
          have h1 : (h : ℝ) * (c : ℝ) ≤ M * ((ℓ : ℝ) / M ^ 10) :=
            mul_le_mul hh_le_M hc_hi (Nat.cast_nonneg c) hM_pos.le
          have h2 : M * ((ℓ : ℝ) / M ^ 10) = (ℓ : ℝ) / M ^ 9 := by
            field_simp [hM_pos.ne']
          have h3 : (ℓ : ℝ) / M ^ 9 ≤ (ℓ : ℝ) / M :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg ℓ) hM_pos (le_self_pow₀ hMgt1.le (by omega))
          linarith only [h1, h2, h3]
        have hγL_le_M : γ * L ≤ M := by
          have hL2 : (10 ^ 14 : ℝ) ≤ L ^ 2 := by nlinarith only [hLsmall]
          nlinarith only [hM_huge, hL2, hLsmall, hγ1]
        have h4 : (ℓ : ℝ) / M ≤ (ℓ : ℝ) / (γ * L) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg ℓ) (mul_pos hγ0 hLpos) hγL_le_M
        have h5 : (ℓ : ℝ) / (γ * L) ≤ (10 ^ 5 : ℝ) * (ℓ : ℝ) / (γ * L) := by
          rw [div_le_div_iff_of_pos_right (mul_pos hγ0 hLpos)]
          have hℓ0 : (0 : ℝ) ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
          linarith only [hℓ0]
        linarith only [hhc, h4, h5]
      have hterm3 : ih_cost (γ / 6) ≤ (10 ^ 6 : ℝ) * (ℓ : ℝ) / (γ * L) := by
        dsimp [ih_cost]
        have h1 : (10 ^ 7 : ℝ) * (ℓ : ℝ) / ((γ / 6) * M) =
            (6 * 10 ^ 7 : ℝ) * (L / M) * ((ℓ : ℝ) / (γ * L)) := by
          field_simp [hγ0.ne', hM_pos.ne', hLpos.ne']
        rw [h1, mul_div_assoc]
        gcongr
        linarith only [hL_div_M]
      have hterm5 : ih_cost (γ / 2) ≤ (10 ^ 6 : ℝ) * (ℓ : ℝ) / (γ * L) := by
        dsimp [ih_cost]
        have h1 : (10 ^ 7 : ℝ) * (ℓ : ℝ) / ((γ / 2) * M) =
            (2 * 10 ^ 7 : ℝ) * (L / M) * ((ℓ : ℝ) / (γ * L)) := by
          field_simp [hγ0.ne', hM_pos.ne', hLpos.ne']
        rw [h1, mul_div_assoc]
        gcongr
        linarith only [hL_div_M]
      have hterm4 :
          (h : ℝ) * Real.logb 2 (4 * ((ℓ * 1 : ℕ) : ℝ) / (c : ℝ)) * ih_cost (1 / 5) ≤
            (10 ^ 6 : ℝ) * (ℓ : ℝ) / (γ * L) := by
        rw [mul_one]
        have h4ℓc : 4 * (ℓ : ℝ) / (c : ℝ) ≤ 8 * M ^ 10 := by
          rw [div_le_iff₀ (Nat.cast_pos.mpr hc1)]
          have : 4 * (ℓ : ℝ) = (8 * M ^ 10) * ((ℓ : ℝ) / (2 * M ^ 10)) := by
            field_simp [hM_pos.ne']; ring
          rw [this]
          exact mul_le_mul_of_nonneg_left hc_lo (by positivity)
        have hlog4ℓc : Real.logb 2 (4 * (ℓ : ℝ) / (c : ℝ)) ≤ 11 * L := by
          calc Real.logb 2 (4 * (ℓ : ℝ) / (c : ℝ))
              ≤ Real.logb 2 (8 * M ^ 10) :=
                Real.logb_le_logb_of_le one_lt_two (by positivity) h4ℓc
            _ = Real.logb 2 ((2 : ℝ) ^ (3 : ℕ) * ((2 : ℝ) ^ L) ^ (10 : ℕ)) := by
                rw [hM_eq]; norm_num
            _ = 3 + 10 * L := by
                rw [Real.logb_mul (by positivity) (by positivity),
                  Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one one_lt_two,
                  Real.logb_rpow two_pos one_lt_two.ne']
                push_cast; ring
            _ ≤ 11 * L := by linarith
        have hM99 : (0.99 * L) ^ 3 / 48 ≤ M ^ ((99 : ℝ) / 100) := by
          have heq : M ^ ((99 : ℝ) / 100) = (2 : ℝ) ^ (0.99 * L) := by
            rw [← hM_eq, ← Real.rpow_mul two_pos.le]; congr 1; ring
          rw [heq]; exact cube_div_48_le_two_rpow (by positivity)
        have hMsplit : M ^ ((1 : ℝ) / 100) / M = 1 / M ^ ((99 : ℝ) / 100) := by
          rw [div_eq_div_iff hM_pos.ne' (Real.rpow_pos_of_pos hM_pos _).ne', one_mul,
            ← Real.rpow_add hM_pos]
          norm_num
        have hL2_div : L ^ 2 / M ^ ((99 : ℝ) / 100) ≤ 1 / 10 ^ 5 := by
          rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hM_pos _) (by norm_num)]
          have hL3 : (10 ^ 7 : ℝ) * L ^ 2 ≤ L ^ 3 := by
            nlinarith only [hLsmall, sq_nonneg L]
          nlinarith only [hM99, hL3]
        dsimp [ih_cost]
        have hstep1 :
            (h : ℝ) * Real.logb 2 (4 * (ℓ : ℝ) / (c : ℝ)) *
                ((10 ^ 7 : ℝ) * (ℓ : ℝ) / ((1 / 5) * M)) ≤
              M ^ ((1 : ℝ) / 100) * (11 * L) * ((5 * 10 ^ 7 : ℝ) * (ℓ : ℝ) / M) := by
          have h5 : (10 ^ 7 : ℝ) * (ℓ : ℝ) / ((1 / 5) * M) = (5 * 10 ^ 7 : ℝ) * (ℓ : ℝ) / M := by
            ring
          rw [h5]
          have h1 := mul_le_mul hh_hi hlog4ℓc
            (Real.logb_nonneg one_lt_two (by
              rw [one_le_div (Nat.cast_pos.mpr hc1)]
              have : (c : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : c ≤ ℓ)
              linarith))
            (by positivity)
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
        have hstep2 :
            M ^ ((1 : ℝ) / 100) * (11 * L) * ((5 * 10 ^ 7 : ℝ) * (ℓ : ℝ) / M) =
              (5.5 * 10 ^ 8 : ℝ) * (L ^ 2 / M ^ ((99 : ℝ) / 100)) * ((ℓ : ℝ) / L) := by
          have : M ^ ((1 : ℝ) / 100) / M = 1 / M ^ ((99 : ℝ) / 100) := hMsplit
          have hMne : M ≠ 0 := hM_pos.ne'
          have hLne : L ≠ 0 := hLpos.ne'
          have hM99ne : M ^ ((99 : ℝ) / 100) ≠ 0 := (Real.rpow_pos_of_pos hM_pos _).ne'
          calc M ^ ((1 : ℝ) / 100) * (11 * L) * ((5 * 10 ^ 7 : ℝ) * (ℓ : ℝ) / M)
              = (5.5 * 10 ^ 8 : ℝ) * (M ^ ((1 : ℝ) / 100) / M) * L * (ℓ : ℝ) := by ring
            _ = (5.5 * 10 ^ 8 : ℝ) * (1 / M ^ ((99 : ℝ) / 100)) * L * (ℓ : ℝ) := by rw [this]
            _ = (5.5 * 10 ^ 8 : ℝ) * (L ^ 2 / M ^ ((99 : ℝ) / 100)) * ((ℓ : ℝ) / L) := by
                field_simp [hLne, hM99ne]
        have hstep3 : (ℓ : ℝ) / L ≤ (ℓ : ℝ) / (γ * L) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg ℓ) (mul_pos hγ0 hLpos)
            (by nlinarith only [hγ1, hLpos])
        calc (h : ℝ) * Real.logb 2 (4 * (ℓ : ℝ) / (c : ℝ)) *
              ((10 ^ 7 : ℝ) * (ℓ : ℝ) / ((1 / 5) * M))
            ≤ (5.5 * 10 ^ 8 : ℝ) * (L ^ 2 / M ^ ((99 : ℝ) / 100)) * ((ℓ : ℝ) / L) :=
              hstep1.trans_eq hstep2
          _ ≤ (5.5 * 10 ^ 8 : ℝ) * (1 / 10 ^ 5) * ((ℓ : ℝ) / (γ * L)) := by
              have h1 := mul_le_mul_of_nonneg_left hL2_div (by positivity : (0 : ℝ) ≤ 5.5 * 10 ^ 8)
              exact mul_le_mul h1 hstep3 (by positivity) (by positivity)
          _ ≤ (10 ^ 6 : ℝ) * (ℓ : ℝ) / (γ * L) := by
              rw [mul_div_assoc]
              gcongr
              norm_num
      have hsum :
          (10 ^ 5 : ℝ) * (ℓ : ℝ) / (γ * L) + (10 ^ 5 : ℝ) * (ℓ : ℝ) / (γ * L) +
          (10 ^ 6 : ℝ) * (ℓ : ℝ) / (γ * L) + (10 ^ 6 : ℝ) * (ℓ : ℝ) / (γ * L) +
          (10 ^ 6 : ℝ) * (ℓ : ℝ) / (γ * L) ≤ (10 ^ 7 : ℝ) * (ℓ : ℝ) / (γ * L) := by
        have hnn : 0 ≤ (ℓ : ℝ) / (γ * L) := by positivity
        have : (10 ^ 5 : ℝ) * (ℓ : ℝ) / (γ * L) + (10 ^ 5 : ℝ) * (ℓ : ℝ) / (γ * L) +
            (10 ^ 6 : ℝ) * (ℓ : ℝ) / (γ * L) + (10 ^ 6 : ℝ) * (ℓ : ℝ) / (γ * L) +
            (10 ^ 6 : ℝ) * (ℓ : ℝ) / (γ * L) = (3.2 * 10 ^ 6 : ℝ) * ((ℓ : ℝ) / (γ * L)) := by ring
        rw [this, mul_div_assoc]
        nlinarith only [hnn]
      linarith only [hterm1, hterm2, hterm3, hterm4, hterm5, hsum]

/-- **Main lower bound for 1-bit-per-round coin flipping protocols** (`thm: protocol lb`,
`sections/protocol_corruption.tex:11-14`): with `C = 10^7` and `ℓ₀ = 2`, for every `k ≥ 1`,
`ℓ ≥ ℓ₀`, `0 < γ < 1/4` with `0 < log₂^(k)(ℓ)`, any `k`-round 1-bit-per-round protocol `π`
with `Pr[π = true] ≥ γ` can be `(1 - γ)`-biased towards `true` by a coalition `B` of size at most
`C * ℓ / (γ * log₂^(k)(ℓ))`. -/
theorem protocol_lb :
    ∃ ℓ₀ : ℕ, ∀ {k ℓ : ℕ}, 1 ≤ k → ℓ₀ ≤ ℓ → ∀ {γ : ℝ}, 0 < γ → γ < 1 / 4 →
      0 < iterLogReal k (ℓ : ℝ) →
      ∀ (π : UniformProtocol k ℓ 1 Bool), γ ≤ unbiasedProb π {true} →
        ∃ B : Finset (Fin ℓ),
          (#B : ℝ) ≤ (10 ^ 7 : ℝ) * (ℓ : ℝ) / (γ * iterLogReal k (ℓ : ℝ)) ∧
          CanBiasProtocol π B true (1 - γ) :=
  ⟨2, fun {_ _} hk hℓ {_} hγ0 hγ1 hL π hπ => protocol_lb_aux _ hk hℓ hγ0 hγ1 hL π hπ⟩

/-- **Two-sided 1-bit-per-round lower bound** (`thm: intro protocol lb`,
`sections/introduction.tex:44-46`): every `k`-round 1-bit-per-round protocol can be `0.99`-biased
towards some outcome `o : Bool` by a coalition of size `O(ℓ / log₂^(k)(ℓ))`. -/
theorem protocol_lb_intro :
    ∃ C : ℝ, 0 < C ∧ ∀ {k ℓ : ℕ}, 1 ≤ k → 2 ≤ ℓ → 0 < iterLogReal k (ℓ : ℝ) →
      ∀ (π : UniformProtocol k ℓ 1 Bool),
        ∃ (B : Finset (Fin ℓ)) (o : Bool),
          (#B : ℝ) ≤ C * (ℓ : ℝ) / iterLogReal k (ℓ : ℝ) ∧
          CanBiasProtocol π B o 0.99 := by
  refine ⟨10 ^ 9, by norm_num, fun {k ℓ} hk hℓ hL π => ?_⟩
  have hsum : unbiasedProb π {true} + unbiasedProb π {false} = 1 := by
    rw [unbiasedProb_eq_expect, unbiasedProb_eq_expect, ← expect_add_distrib]
    refine (expect_congr rfl fun t _ => ?_).trans (Fintype.expect_const 1)
    cases π t <;> norm_num
  by_cases ht : (0.01 : ℝ) ≤ unbiasedProb π {true}
  · obtain ⟨B, hBcard, hBbias⟩ :=
      protocol_lb_aux _ hk hℓ (γ := 0.01) (by norm_num) (by norm_num) hL π ht
    refine ⟨B, true, hBcard.trans ?_, ?_⟩
    · have : (10 ^ 7 : ℝ) * (ℓ : ℝ) / (0.01 * iterLogReal k (ℓ : ℝ)) =
          (10 ^ 9 : ℝ) * (ℓ : ℝ) / iterLogReal k (ℓ : ℝ) := by ring
      rw [this]
    · rwa [show (1 : ℝ) - 0.01 = 0.99 by norm_num] at hBbias
  · have hf : (0.01 : ℝ) ≤ unbiasedProb (fun t => !π t) {true} := by
      have heq : unbiasedProb (fun t => !π t) {true} = unbiasedProb π {false} := by
        rw [unbiasedProb_eq_expect, unbiasedProb_eq_expect]
        refine expect_congr rfl fun t _ => by cases π t <;> simp
      rw [heq]; linarith
    obtain ⟨B, hBcard, σ, hσ⟩ :=
      protocol_lb_aux _ hk hℓ (γ := 0.01) (by norm_num) (by norm_num) hL (fun t => !π t) hf
    refine ⟨B, false, hBcard.trans ?_, σ, ?_⟩
    · have : (10 ^ 7 : ℝ) * (ℓ : ℝ) / (0.01 * iterLogReal k (ℓ : ℝ)) =
          (10 ^ 9 : ℝ) * (ℓ : ℝ) / iterLogReal k (ℓ : ℝ) := by ring
      rw [this]
    · rw [← execProb_not_true π B σ]; linarith

/-- **Round lower bound against linear-sized coalitions** (`cor: round lb`,
`sections/protocol_corruption.tex:18-21`): there exist universal constants `ℓ₀, C` such that for
all `ℓ ≥ ℓ₀` and `1 ≤ k ≤ log*(ℓ) - C`, any `k`-round 1-bit-per-round protocol over `ℓ` players
can be `0.999`-biased towards some outcome `o : Bool` by a coalition of size at most `0.01 * ℓ`. -/
theorem round_lb :
    ∃ (ℓ₀ C : ℕ), ∀ {k ℓ : ℕ}, 1 ≤ k → ℓ₀ ≤ ℓ → k + C ≤ Nat.logStar ℓ →
      ∀ (π : UniformProtocol k ℓ 1 Bool),
        ∃ (B : Finset (Fin ℓ)) (o : Bool),
          (#B : ℝ) ≤ 0.01 * (ℓ : ℝ) ∧ CanBiasProtocol π B o 0.999 := by
  refine ⟨2, 6, fun {k ℓ} hk hℓ hkC π => ?_⟩
  -- `k + 5 + 1 ≤ logStar ℓ` implies `iterLogReal k ℓ > twoTower 5 = 2^65536 > 10^12`.
  have hLgt : (Nat.twoTower 5 : ℝ) < iterLogReal k (ℓ : ℝ) :=
    twoTower_lt_iterLogReal_of_logStar (by omega) hkC
  have htw4 : 50 ≤ Nat.twoTower 4 := by decide
  have htw5 : (2 : ℝ) ^ (50 : ℕ) ≤ (Nat.twoTower 5 : ℝ) := by
    exact_mod_cast two_pow_le_twoTower_succ htw4
  have hLge : (10 ^ 12 : ℝ) ≤ iterLogReal k (ℓ : ℝ) := by
    have h50 : (10 ^ 12 : ℝ) ≤ (2 : ℝ) ^ (50 : ℕ) := by norm_num
    linarith
  have hLpos : 0 < iterLogReal k (ℓ : ℝ) := by linarith
  have hsum : unbiasedProb π {true} + unbiasedProb π {false} = 1 := by
    rw [unbiasedProb_eq_expect, unbiasedProb_eq_expect, ← expect_add_distrib]
    refine (expect_congr rfl fun t _ => ?_).trans (Fintype.expect_const 1)
    cases π t <;> norm_num
  have hbound : (10 ^ 7 : ℝ) * (ℓ : ℝ) / (0.001 * iterLogReal k (ℓ : ℝ)) ≤ 0.01 * (ℓ : ℝ) := by
    rw [div_le_iff₀ (mul_pos (by norm_num) hLpos)]
    nlinarith [show (0 : ℝ) ≤ (ℓ : ℝ) by positivity]
  by_cases ht : (0.001 : ℝ) ≤ unbiasedProb π {true}
  · obtain ⟨B, hBcard, hBbias⟩ :=
      protocol_lb_aux _ hk hℓ (γ := 0.001) (by norm_num) (by norm_num) hLpos π ht
    exact ⟨B, true, hBcard.trans hbound,
      by rwa [show (1 : ℝ) - 0.001 = 0.999 by norm_num] at hBbias⟩
  · have hf : (0.001 : ℝ) ≤ unbiasedProb (fun t => !π t) {true} := by
      have heq : unbiasedProb (fun t => !π t) {true} = unbiasedProb π {false} := by
        rw [unbiasedProb_eq_expect, unbiasedProb_eq_expect]
        refine expect_congr rfl fun t _ => by cases π t <;> simp
      rw [heq]; linarith
    obtain ⟨B, hBcard, σ, hσ⟩ :=
      protocol_lb_aux _ hk hℓ (γ := 0.001) (by norm_num) (by norm_num) hLpos (fun t => !π t) hf
    refine ⟨B, false, hBcard.trans hbound, σ, ?_⟩
    rw [← execProb_not_true π B σ]; linarith

end Papers.arxiv_2504_01856
