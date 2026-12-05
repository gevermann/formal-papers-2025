module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Asadi, Léonard Brice, Krishnendu
   Chatterjee, K. S. Thejaswini, "ε-Stationary Nash Equilibria in Multi-player Stochastic Graph
   Games", arXiv:2508.15356v1, https://arxiv.org/abs/2508.15356v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15356.FloatPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import Mathlib.Tactic

/-!
# Polynomial-Time Fixed-Point Expected-Reward Evaluator

This module builds on `FloatPolyTime` (`fm13_thm4_polyTime`) to evaluate expected terminal rewards
of floating-point Markov chains to `2^{2ℓ}`-scaled fixed-point accuracy in polynomial time:

* `floatToFixed`, `floatToFixed_spec`, `computableInPolyTime_floatToFixed`: truncates any
  `x ∈ ℱ(ℓ)` with `x.val ≤ 2` to `⌊x * 2^ℓ⌋` within `2^{-ℓ}`.
* `approxPayoffScaled`, `computableInPolyTime_approxPayoffScaled`, `approxPayoffScaled_spec`:
  computes a `2^{2ℓ}`-scaled integer within `83 n^5 2^{-ℓ}` of `expectedReward`.
* `eightyThree_mul_pow_five_lt_half`: shows `83 n^5 2^{-ℓ} < 2^{-(κ + 1)}` whenever
  `1 ≤ n` and `1000 n^2 + κ ≤ ℓ`.
-/

public section

namespace Papers.arxiv_2508_15356

open Turing.MultiTapeTM

private theorem size_add_le_eval (a b : ℕ) : (a + b).size ≤ max a.size b.size + 1 := by
  rw [Nat.size_le]
  have ha : a < 2 ^ a.size := Nat.lt_size_self a
  have hb : b < 2 ^ b.size := Nat.lt_size_self b
  have h1 : a < 2 ^ max a.size b.size :=
    ha.trans_le (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have h2 : b < 2 ^ max a.size b.size :=
    hb.trans_le (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  rw [pow_succ]; omega

/-! ### Fixed-point `2^{2ℓ}`-scaled expected-reward evaluator -/

/-- Truncate a nonnegative `FloatNum` to a fixed-point binary natural `⌊x * 2^ℓ⌋` (clamped at
`2 * 2^ℓ` when `x.exp > 0`, and `0` when `x.exp < -2ℓ`). -/
@[expose] def floatToFixed (ℓ : ℕ) (x : FloatNum) : ℕ :=
  if x.mantissa = 0 then 0
  else if (0 : ℤ) < x.exp then 2 * 2 ^ ℓ
  else
    let s := (-x.exp).toNat
    if s ≤ ℓ then x.mantissa * 2 ^ (ℓ - toUnaryCapped s ℓ)
    else if s ≤ 2 * ℓ then x.mantissa / 2 ^ (toUnaryCapped s (2 * ℓ) - ℓ)
    else 0

theorem floatToFixed_spec (ℓ : ℕ) {x : FloatNum} (hxP : x.IsPrec ℓ) (hx2 : x.val ≤ 2) :
    (floatToFixed ℓ x : ℝ) / (2 : ℝ) ^ ℓ ≤ 2 ∧
    |(floatToFixed ℓ x : ℝ) / (2 : ℝ) ^ ℓ - x.val| ≤ (2 : ℝ) ^ (-(ℓ : ℤ)) := by
  by_cases hpos : (0 : ℤ) < x.exp ∧ x.mantissa ≠ 0
  · have h1 : (1 : ℝ) ≤ (x.mantissa : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hpos.2
    have h2 : (2 : ℝ) ^ (1 : ℤ) ≤ (2 : ℝ) ^ x.exp :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hval2 : x.val = 2 := by
      rw [FloatNum.val_eq_mul] at hx2 ⊢; rw [zpow_one] at h2; nlinarith
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
    unfold floatToFixed
    simp only [hpos.2, hpos.1, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow,
      mul_div_cancel_right₀ _ h2pos.ne', hval2, sub_self, abs_zero]
    exact ⟨le_rfl, (zpow_pos (by norm_num) _).le⟩
  · have h2pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
    unfold floatToFixed
    by_cases hm0 : x.mantissa = 0
    · simp only [hm0, ↓reduceIte, Nat.cast_zero, zero_div]
      rw [(x.val_eq_zero_iff).mpr hm0, sub_zero, abs_zero]
      exact ⟨by norm_num, (zpow_pos (by norm_num) _).le⟩
    · have hexp_le : ¬ (0 : ℤ) < x.exp := fun hp => hpos ⟨hp, hm0⟩
      simp only [hm0, hexp_le, ↓reduceIte]
      set s := (-x.exp).toNat
      have hs_eq : (s : ℤ) = -x.exp := Int.toNat_of_nonneg (by omega)
      have hx_eq : x.val = (x.mantissa : ℝ) / (2 : ℝ) ^ s := by
        rw [FloatNum.val_eq_mul]
        have he : x.exp = -(s : ℤ) := by omega
        rw [he, zpow_neg, zpow_natCast, div_eq_mul_inv]
      by_cases hs1 : s ≤ ℓ
      · simp only [hs1, ↓reduceIte, toUnaryCapped_eq_min, Nat.min_eq_left hs1]
        have hval_eq : ((x.mantissa * 2 ^ (ℓ - s) : ℕ) : ℝ) / (2 : ℝ) ^ ℓ = x.val := by
          rw [hx_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          have hpow : (2 : ℝ) ^ ℓ = (2 : ℝ) ^ (ℓ - s) * (2 : ℝ) ^ s := by
            rw [← pow_add]; congr 1; omega
          rw [hpow]; field_simp
        rw [hval_eq, sub_self, abs_zero]
        exact ⟨hx2, (zpow_pos (by norm_num) _).le⟩
      · simp only [hs1, ↓reduceIte]
        by_cases hs2 : s ≤ 2 * ℓ
        · simp only [hs2, ↓reduceIte, toUnaryCapped_eq_min, Nat.min_eq_left hs2]
          set k := s - ℓ
          have hpow : (2 : ℝ) ^ s = (2 : ℝ) ^ k * (2 : ℝ) ^ ℓ := by
            rw [← pow_add]; congr 1; omega
          have hdiv_le : ((x.mantissa / 2 ^ k : ℕ) : ℝ) * (2 : ℝ) ^ k ≤ (x.mantissa : ℝ) := by
            exact_mod_cast Nat.div_mul_le_self x.mantissa (2 ^ k)
          have hdiv_gt :
              (x.mantissa : ℝ) < (((x.mantissa / 2 ^ k : ℕ) : ℝ) + 1) * (2 : ℝ) ^ k := by
            have h := Nat.lt_div_mul_add (a := x.mantissa) (b := 2 ^ k) (Nat.two_pow_pos k)
            exact_mod_cast (show x.mantissa < (x.mantissa / 2 ^ k + 1) * 2 ^ k by linarith)
          have hq_le : ((x.mantissa / 2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ ℓ ≤ x.val := by
            rw [hx_eq, hpow, div_le_div_iff₀ h2pos (by positivity)]
            nlinarith
          have hx_le : x.val ≤ ((x.mantissa / 2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ ℓ +
              (2 : ℝ) ^ (-(ℓ : ℤ)) := by
            rw [hx_eq, hpow, zpow_neg, zpow_natCast, inv_eq_one_div,
              show ((x.mantissa / 2 ^ k : ℕ) : ℝ) / (2 : ℝ) ^ ℓ + 1 / (2 : ℝ) ^ ℓ =
                (((x.mantissa / 2 ^ k : ℕ) : ℝ) + 1) / (2 : ℝ) ^ ℓ by ring]
            rw [div_le_div_iff₀ (by positivity) h2pos]
            nlinarith
          refine ⟨hq_le.trans hx2, abs_le.mpr ⟨by linarith, by linarith⟩⟩
        · simp only [hs2, ↓reduceIte, Nat.cast_zero, zero_div, zero_sub, abs_neg,
            abs_of_nonneg (FloatNum.val_nonneg x)]
          refine ⟨by norm_num, ?_⟩
          rw [hx_eq, zpow_neg, zpow_natCast, inv_eq_one_div, div_le_div_iff₀ (by positivity) h2pos]
          have h1 : (x.mantissa : ℝ) * (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ ℓ * (2 : ℝ) ^ ℓ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hxP.le) h2pos.le
          have h2 : (2 : ℝ) ^ ℓ * (2 : ℝ) ^ ℓ = (2 : ℝ) ^ (2 * ℓ) := by
            rw [← pow_add]; congr 1; omega
          have h3 : (2 : ℝ) ^ (2 * ℓ) ≤ (2 : ℝ) ^ s :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          linarith

@[fun_prop]
theorem computableInPolyTime_floatToFixed {α : Type} {enc : α ↪ List Bool}
    {ℓ : α → ℕ} {x : α → FloatNum}
    (hℓ : ComputableInPolyTime ℓ enc encUnary)
    (hx : ComputableInPolyTime x enc encFloatNum) :
    ComputableInPolyTime (fun a => floatToFixed (ℓ a) (x a)) enc encNat := by
  unfold floatToFixed
  have hm := computableInPolyTime_floatNum_mantissa hx
  have he := computableInPolyTime_floatNum_exp hx
  have hm0 : ComputableInPolyTime (fun a => decide ((x a).mantissa = 0)) enc encBool := by fun_prop
  have hpos : ComputableInPolyTime (fun a => decide ((0 : ℤ) < (x a).exp)) enc encBool :=
    ComputableInPolyTime.intBin_lt' (ComputableInPolyTime.const 0) he
  have h2ℓ : ComputableInPolyTime (fun a => 2 ^ ℓ a) enc encNat :=
    ComputableInPolyTime.binary_two_pow.comp hℓ
  have htwo : ComputableInPolyTime (fun a => 2 * 2 ^ ℓ a) enc encNat :=
    ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod h2ℓ)
  have hs : ComputableInPolyTime (fun a => (-(x a).exp).toNat) enc encNat :=
    ComputableInPolyTime.intBin_toNat.comp (ComputableInPolyTime.intBin_neg.comp he)
  have hℓB : ComputableInPolyTime ℓ enc encNat := ComputableInPolyTime.unary_to_binary.comp hℓ
  have h2ℓU : ComputableInPolyTime (fun a => 2 * ℓ a) enc encUnary := by fun_prop
  have h2ℓB : ComputableInPolyTime (fun a => 2 * ℓ a) enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp h2ℓU
  have hsle1 : ComputableInPolyTime (fun a => decide ((-(x a).exp).toNat ≤ ℓ a)) enc encBool := by
    have hlt := ComputableInPolyTime.binary_lt' hℓB hs
    have hnot : ComputableInPolyTime (fun a => !decide (ℓ a < (-(x a).exp).toNat)) enc encBool := by
      fun_prop
    have heq_fn : (fun a => decide ((-(x a).exp).toNat ≤ ℓ a)) =
        (fun a => !decide (ℓ a < (-(x a).exp).toNat)) := funext fun a => by
      by_cases h : ℓ a < (-(x a).exp).toNat
      · simp [h, Nat.not_le.mpr h]
      · simp [h, Nat.le_of_not_lt h]
    exact heq_fn ▸ hnot
  have hsle2 : ComputableInPolyTime (fun a => decide ((-(x a).exp).toNat ≤ 2 * ℓ a))
      enc encBool := by
    have hlt := ComputableInPolyTime.binary_lt' h2ℓB hs
    have hnot : ComputableInPolyTime (fun a => !decide (2 * ℓ a < (-(x a).exp).toNat))
        enc encBool := by fun_prop
    have heq_fn : (fun a => decide ((-(x a).exp).toNat ≤ 2 * ℓ a)) =
        (fun a => !decide (2 * ℓ a < (-(x a).exp).toNat)) := funext fun a => by
      by_cases h : 2 * ℓ a < (-(x a).exp).toNat
      · simp [h, Nat.not_le.mpr h]
      · simp [h, Nat.le_of_not_lt h]
    exact heq_fn ▸ hnot
  have hcap1 := computableInPolyTime_toUnaryCapped hs hℓ
  have hcap2 := computableInPolyTime_toUnaryCapped hs h2ℓU
  have hbr1 : ComputableInPolyTime
      (fun a => (x a).mantissa * 2 ^ (ℓ a - toUnaryCapped (-(x a).exp).toNat (ℓ a))) enc encNat :=
    ComputableInPolyTime.binary_mul.comp (hm.prod
      (ComputableInPolyTime.binary_two_pow.comp (ComputableInPolyTime.unary_sub' hℓ hcap1)))
  have hbr2 : ComputableInPolyTime
      (fun a => (x a).mantissa / 2 ^ (toUnaryCapped (-(x a).exp).toNat (2 * ℓ a) - ℓ a))
      enc encNat :=
    ComputableInPolyTime.binary_div' hm
      (ComputableInPolyTime.binary_two_pow.comp (ComputableInPolyTime.unary_sub' hcap2 hℓ))
  have hmid2 := hsle2.ite hbr2 (ComputableInPolyTime.const 0)
  have hmid1 := hsle1.ite hbr1 hmid2
  simpa only [decide_eq_true_eq] using hm0.ite (ComputableInPolyTime.const 0)
    (hpos.ite htwo hmid1)

/-- Single terminal term `⌊μ(t) * 2^ℓ⌋ * ⌊approxReach(v, t) * 2^ℓ⌋` scaled by `2^{2ℓ}`. -/
@[expose] def approxPayoffTerm (ℓ n : ℕ) (W : FloatMat) (payoffs : List BinRat) (v t : ℕ) : ℕ :=
  let q := payoffs.getD t BinRat.zero
  let muScaled := (q.num * 2 ^ ℓ) / q.den
  let r := approxReachProbList ℓ n W ((List.range n).map fun x => decide (x = t)) v
  muScaled * floatToFixed ℓ r

/-- Polynomial-time `2^{2ℓ}`-scaled approximation of `expectedReward (matOfFloat W) T μ v`. -/
@[expose] def approxPayoffScaled (ℓ n : ℕ) (W : FloatMat) (isTerm : List Bool)
    (payoffs : List BinRat) (v : ℕ) : ℕ :=
  (((List.range n).filter fun t => isTerm.getD t false).map
    fun t => approxPayoffTerm ℓ n W payoffs v t).foldl (· + ·) 0

@[fun_prop]
theorem computableInPolyTime_approxPayoffTerm {α : Type} {enc : α ↪ List Bool}
    {ℓ n v t : α → ℕ} {W : α → FloatMat} {payoffs : α → List BinRat}
    (hℓ : ComputableInPolyTime ℓ enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary)
    (hW : ComputableInPolyTime W enc encFloatMat)
    (hpay : ComputableInPolyTime payoffs enc (encList encBinRat))
    (hv : ComputableInPolyTime v enc encUnary)
    (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun a => approxPayoffTerm (ℓ a) (n a) (W a) (payoffs a) (v a) (t a))
      enc encNat := by
  unfold approxPayoffTerm
  have hq : ComputableInPolyTime (fun a => (payoffs a).getD (t a) BinRat.zero) enc encBinRat :=
    ComputableInPolyTime.listGetDWithInput hpay ht BinRat.zero
  have h2ℓ : ComputableInPolyTime (fun a => 2 ^ ℓ a) enc encNat :=
    ComputableInPolyTime.binary_two_pow.comp hℓ
  have hmu : ComputableInPolyTime
      (fun a => (((payoffs a).getD (t a) BinRat.zero).num * 2 ^ ℓ a) /
        ((payoffs a).getD (t a) BinRat.zero).den) enc encNat :=
    ComputableInPolyTime.binary_div'
      (ComputableInPolyTime.binary_mul.comp ((computableInPolyTime_binRat_num hq).prod h2ℓ))
      (computableInPolyTime_binRat_den hq)
  have hisT : ComputableInPolyTime
      (fun a => (List.range (n a)).map fun x => decide (x = t a)) enc (encList encBool) :=
    ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encBool)
      (ComputableInPolyTime.range.comp hn) (by fun_prop)
  have hr := computableInPolyTime_approxReachProbList hℓ hn hW hisT hv
  have hfix := computableInPolyTime_floatToFixed hℓ hr
  exact ComputableInPolyTime.binary_mul.comp (hmu.prod hfix)

@[fun_prop]
theorem computableInPolyTime_approxPayoffScaled {α : Type} {enc : α ↪ List Bool}
    {ℓ n v : α → ℕ} {W : α → FloatMat} {isTerm : α → List Bool} {payoffs : α → List BinRat}
    (hℓ : ComputableInPolyTime ℓ enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary)
    (hW : ComputableInPolyTime W enc encFloatMat)
    (hisTerm : ComputableInPolyTime isTerm enc (encList encBool))
    (hpay : ComputableInPolyTime payoffs enc (encList encBinRat))
    (hv : ComputableInPolyTime v enc encUnary) :
    ComputableInPolyTime
      (fun a => approxPayoffScaled (ℓ a) (n a) (W a) (isTerm a) (payoffs a) (v a)) enc encNat := by
  unfold approxPayoffScaled
  have hterms : ComputableInPolyTime
      (fun a => ((List.range (n a)).filter fun t => (isTerm a).getD t false).map
        fun t => approxPayoffTerm (ℓ a) (n a) (W a) (payoffs a) (v a) t) enc (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encNat)
      (ComputableInPolyTime.filterWithInput (encA := encUnary)
        (ComputableInPolyTime.range.comp hn)
        (ComputableInPolyTime.listGetDWithInput
          (hisTerm.comp (ComputableInPolyTime.fst enc encUnary))
          (ComputableInPolyTime.snd enc encUnary) false)) ?_
    exact computableInPolyTime_approxPayoffTerm
      (hℓ.comp (ComputableInPolyTime.fst enc encUnary))
      (hn.comp (ComputableInPolyTime.fst enc encUnary))
      (hW.comp (ComputableInPolyTime.fst enc encUnary))
      (hpay.comp (ComputableInPolyTime.fst enc encUnary))
      (hv.comp (ComputableInPolyTime.fst enc encUnary))
      (ComputableInPolyTime.snd enc encUnary)
  refine ComputableInPolyTime.foldlWithInput_of_bounded_growth
    (encA := encNat) (encL := encList encNat) (encB := encNat)
    (list := fun a => ((List.range (n a)).filter fun t => (isTerm a).getD t false).map
      fun t => approxPayoffTerm (ℓ a) (n a) (W a) (payoffs a) (v a) t)
    (init := fun _ => 0) (step := fun _ acc x => acc + x)
    (ComputableInPolyTime.const 0)
    ⟨hterms, ComputableInPolyTime.binary_add'
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _), inferInstance, inferInstance⟩
    (growth := fun a => (encList encNat (((List.range (n a)).filter fun t =>
      (isTerm a).getD t false).map
      fun t => approxPayoffTerm (ℓ a) (n a) (W a) (payoffs a) (v a) t)).length + 1)
    ⟨hterms.polyBounded_length.add (.const 1), fun a acc x hx => ?_⟩
  have h1 := length_enc_le_encList_of_mem encNat hx
  have hsz := size_add_le_eval acc x
  simp only [encNat_apply, Nat.size_eq_bits_len] at h1 hsz ⊢
  omega

/-- Accuracy of `approxPayoffScaled` (`≤ 83 n^5 2^{-ℓ}`) for any `n`-state floating-point MC with
`ℓ ≥ 1000 n^2`, absorbing terminal set `T`, and terminal payoffs `μ(t) ∈ [0, 1]`. -/
theorem approxPayoffScaled_spec {n ℓ : ℕ} (hℓ : 1000 * n ^ 2 ≤ ℓ)
    (W : FloatMat) (T : Finset (Fin n)) (isTerm : List Bool) (payoffs : List BinRat)
    (hprec : ∀ i j : Fin n, (matToFin W i j).IsPrec ℓ)
    (hrowpos : ∀ i : Fin n, 0 < ∑ j : Fin n, (matToFin W i j).val)
    (hTabs : ∀ t ∈ T, matOfFloat (matToFin W) t t = 1)
    (hisTerm : ∀ x : Fin n, isTerm.getD x.1 false = decide (x ∈ T))
    (hpay_valid : ∀ t ∈ T, 0 < (payoffs.getD t.1 BinRat.zero).den ∧
      (payoffs.getD t.1 BinRat.zero).num ≤ (payoffs.getD t.1 BinRat.zero).den)
    (v : Fin n) :
    |(approxPayoffScaled ℓ n W isTerm payoffs v.1 : ℝ) / (2 : ℝ) ^ (2 * ℓ) -
      expectedReward (matOfFloat (matToFin W)) T
        (fun x => (payoffs.getD x.1 BinRat.zero).val) v| ≤
      83 * (n : ℝ) ^ 5 * (2 : ℝ) ^ (-(ℓ : ℤ)) := by
  have hn1 : 1 ≤ n := by have := v.2; omega
  have hP := matOfFloat_isStochastic hrowpos
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
  have h2neg_pos : (0 : ℝ) < (2 : ℝ) ^ (-(ℓ : ℤ)) := zpow_pos (by norm_num) _
  have hfold_sum : ∀ l : List ℕ, l.foldl (· + ·) 0 = l.sum := fun l => by
    suffices ∀ a, l.foldl (· + ·) a = a + l.sum by simpa using this 0
    induction l with
    | nil => intro a; simp
    | cons x xs ih => intro a; simp [ih, Nat.add_assoc]
  have hsum_eq : (approxPayoffScaled ℓ n W isTerm payoffs v.1 : ℝ) =
      ∑ t ∈ T, (approxPayoffTerm ℓ n W payoffs v.1 t.1 : ℝ) := by
    unfold approxPayoffScaled
    rw [hfold_sum, Nat.cast_list_sum]
    have hmap : (List.finRange n).map Fin.val = List.range n := list_map_val_finRange n
    rw [← hmap, List.filter_map, List.map_map, List.map_map]
    have hf : ((fun t => isTerm.getD t false) ∘ Fin.val) = fun t : Fin n => decide (t ∈ T) :=
      funext hisTerm
    rw [hf]
    have hnodup : ((List.finRange n).filter fun t => decide (t ∈ T)).Nodup :=
      (List.nodup_finRange n).filter _
    rw [← List.sum_toFinset _ hnodup]
    congr 1; ext t; simp
  have hexp_eq : expectedReward (matOfFloat (matToFin W)) T
      (fun x => (payoffs.getD x.1 BinRat.zero).val) v =
      ∑ t ∈ T, (payoffs.getD t.1 BinRat.zero).val *
        reachSetProb (matOfFloat (matToFin W)) {t} v := by
    rw [expectedReward_eq_sum_terminals]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [reachSetProb_eq_sum, Finset.sum_singleton, mul_comm]
  rw [hsum_eq, hexp_eq, Finset.sum_div, ← Finset.sum_sub_distrib]
  have hterm_bd : ∀ t ∈ T,
      |(approxPayoffTerm ℓ n W payoffs v.1 t.1 : ℝ) / (2 : ℝ) ^ (2 * ℓ) -
        (payoffs.getD t.1 BinRat.zero).val *
          reachSetProb (matOfFloat (matToFin W)) {t} v| ≤
        83 * (n : ℝ) ^ 4 * (2 : ℝ) ^ (-(ℓ : ℤ)) := by
    intro t ht
    unfold approxPayoffTerm
    set q := payoffs.getD t.1 BinRat.zero
    set r := approxReachProbList ℓ n W ((List.range n).map fun x => decide (x = t.1)) v.1
    have hq_den : 0 < q.den := (hpay_valid t ht).1
    have hq_le : q.num ≤ q.den := (hpay_valid t ht).2
    have hq_val_le : q.val ≤ 1 := BinRat.val_le_one hq_den hq_le
    have hq_val_nn : 0 ≤ q.val := BinRat.val_nonneg q
    have hr_spec : r.IsPrec ℓ ∧
        |r.val - reachSetProb (matOfFloat (matToFin W)) {t} v| ≤
          80 * (n : ℝ) ^ 4 * (2 : ℝ) ^ (-(ℓ : ℤ)) := by
      have hisSingle : ∀ x : Fin n,
          ((List.range n).map fun y => decide (y = t.1)).getD x.1 false =
            decide (x ∈ ({t} : Finset (Fin n))) := fun x => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range x.2]
        simp [Fin.ext_iff]
      have hTabs1 : ∀ u ∈ ({t} : Finset (Fin n)), matOfFloat (matToFin W) u u = 1 := by
        intro u hu; rw [Finset.mem_singleton.mp hu]; exact hTabs t ht
      exact fm13_thm4_polyTime.2 hℓ W {t} _ hprec hrowpos hTabs1 hisSingle v
    have hreach_le1 : reachSetProb (matOfFloat (matToFin W)) {t} v ≤ 1 := by
      rw [reachSetProb_eq_expectedReward]
      have hTabs1 : ∀ u ∈ ({t} : Finset (Fin n)), matOfFloat (matToFin W) u u = 1 := by
        intro u hu; rw [Finset.mem_singleton.mp hu]; exact hTabs t ht
      exact expectedReward_le_one hP hTabs1 (fun _ _ => le_rfl) v
    have h80_le1 : 80 * (n : ℝ) ^ 4 * (2 : ℝ) ^ (-(ℓ : ℤ)) ≤ 1 := by
      have hnat : 80 * n ^ 4 ≤ 2 ^ (1000 * n ^ 2) := by
        have h1 : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
        have h2 : n ^ 4 ≤ 2 ^ (4 * n) := by
          calc n ^ 4 ≤ (2 ^ n) ^ 4 := Nat.pow_le_pow_left h1 4
            _ = 2 ^ (4 * n) := by rw [← pow_mul, mul_comm]
        have h3 : 80 * n ^ 4 ≤ 2 ^ (7 + 4 * n) := by
          rw [pow_add]
          have : 80 ≤ 2 ^ 7 := by norm_num
          exact Nat.mul_le_mul this h2
        have h4 : 7 + 4 * n ≤ 1000 * n ^ 2 := by nlinarith
        exact h3.trans (Nat.pow_le_pow_right (by omega) h4)
      have hpow : (80 : ℝ) * (n : ℝ) ^ 4 ≤ (2 : ℝ) ^ ℓ := by
        have hle : 2 ^ (1000 * n ^ 2) ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by omega) hℓ
        exact_mod_cast hnat.trans hle
      rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_one h2pos]
      exact hpow
    have hr_le2 : r.val ≤ 2 := by
      have := (abs_le.mp hr_spec.2).2; linarith
    have hfix := floatToFixed_spec ℓ hr_spec.1 hr_le2
    have hmu_err : |(((q.num * 2 ^ ℓ) / q.den : ℕ) : ℝ) / (2 : ℝ) ^ ℓ - q.val| ≤
        (2 : ℝ) ^ (-(ℓ : ℤ)) := by
      have hd_pos : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr hq_den
      have hdiv_le : (((q.num * 2 ^ ℓ) / q.den : ℕ) : ℝ) * (q.den : ℝ) ≤
          (q.num : ℝ) * (2 : ℝ) ^ ℓ := by
        exact_mod_cast Nat.div_mul_le_self (q.num * 2 ^ ℓ) q.den
      have hdiv_gt : (q.num : ℝ) * (2 : ℝ) ^ ℓ <
          ((((q.num * 2 ^ ℓ) / q.den : ℕ) : ℝ) + 1) * (q.den : ℝ) := by
        have h := Nat.lt_div_mul_add (a := q.num * 2 ^ ℓ) (b := q.den) hq_den
        exact_mod_cast (show q.num * 2 ^ ℓ < ((q.num * 2 ^ ℓ) / q.den + 1) * q.den by linarith)
      have hle1 : (((q.num * 2 ^ ℓ) / q.den : ℕ) : ℝ) / (2 : ℝ) ^ ℓ ≤ q.val := by
        rw [BinRat.val_eq_div, div_le_div_iff₀ h2pos hd_pos]; linarith
      have hle2 : q.val ≤ (((q.num * 2 ^ ℓ) / q.den : ℕ) : ℝ) / (2 : ℝ) ^ ℓ +
          (2 : ℝ) ^ (-(ℓ : ℤ)) := by
        rw [BinRat.val_eq_div]
        rw [zpow_neg, zpow_natCast, inv_eq_one_div,
          show (((q.num * 2 ^ ℓ) / q.den : ℕ) : ℝ) / (2 : ℝ) ^ ℓ + 1 / (2 : ℝ) ^ ℓ =
            ((((q.num * 2 ^ ℓ) / q.den : ℕ) : ℝ) + 1) / (2 : ℝ) ^ ℓ by ring,
          div_le_div_iff₀ hd_pos h2pos]
        linarith
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hsplit : (((q.num * 2 ^ ℓ) / q.den * floatToFixed ℓ r : ℕ) : ℝ) / (2 : ℝ) ^ (2 * ℓ) =
        ((((q.num * 2 ^ ℓ) / q.den : ℕ) : ℝ) / (2 : ℝ) ^ ℓ) *
        ((floatToFixed ℓ r : ℝ) / (2 : ℝ) ^ ℓ) := by
      rw [Nat.cast_mul, show (2 : ℝ) ^ (2 * ℓ) = (2 : ℝ) ^ ℓ * (2 : ℝ) ^ ℓ by
        rw [← pow_add]; congr 1; omega]
      ring
    rw [hsplit]
    set a' := (((q.num * 2 ^ ℓ) / q.den : ℕ) : ℝ) / (2 : ℝ) ^ ℓ
    set b' := (floatToFixed ℓ r : ℝ) / (2 : ℝ) ^ ℓ
    set b0 := reachSetProb (matOfFloat (matToFin W)) {t} v
    have hb'_nn : 0 ≤ b' := by positivity
    have hdecomp : a' * b' - q.val * b0 =
        (a' - q.val) * b' + q.val * (b' - r.val) + q.val * (r.val - b0) := by ring
    rw [hdecomp]
    have htri : |(a' - q.val) * b' + q.val * (b' - r.val) + q.val * (r.val - b0)| ≤
        |(a' - q.val) * b'| + |q.val * (b' - r.val)| + |q.val * (r.val - b0)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have ht1 : |(a' - q.val) * b'| ≤ 2 * (2 : ℝ) ^ (-(ℓ : ℤ)) := by
      rw [abs_mul, abs_of_nonneg hb'_nn]
      exact (mul_le_mul hmu_err hfix.1 hb'_nn h2neg_pos.le).trans (by ring_nf; rfl)
    have ht2 : |q.val * (b' - r.val)| ≤ (2 : ℝ) ^ (-(ℓ : ℤ)) := by
      rw [abs_mul, abs_of_nonneg hq_val_nn]
      exact (mul_le_mul hq_val_le hfix.2 (abs_nonneg _) (by norm_num)).trans (by linarith)
    have ht3 : |q.val * (r.val - b0)| ≤ 80 * (n : ℝ) ^ 4 * (2 : ℝ) ^ (-(ℓ : ℤ)) := by
      rw [abs_mul, abs_of_nonneg hq_val_nn]
      exact (mul_le_mul hq_val_le hr_spec.2 (abs_nonneg _) (by norm_num)).trans (by linarith)
    have hn4 : (1 : ℝ) ≤ (n : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast hn1)
    have htot : 2 * (2 : ℝ) ^ (-(ℓ : ℤ)) + (2 : ℝ) ^ (-(ℓ : ℤ)) +
        80 * (n : ℝ) ^ 4 * (2 : ℝ) ^ (-(ℓ : ℤ)) ≤
        83 * (n : ℝ) ^ 4 * (2 : ℝ) ^ (-(ℓ : ℤ)) := by nlinarith
    exact htri.trans ((add_le_add (add_le_add ht1 ht2) ht3).trans htot)
  calc |∑ t ∈ T, _| ≤ ∑ t ∈ T, |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t ∈ T, (83 * (n : ℝ) ^ 4 * (2 : ℝ) ^ (-(ℓ : ℤ))) := Finset.sum_le_sum hterm_bd
    _ = (T.card : ℝ) * (83 * (n : ℝ) ^ 4 * (2 : ℝ) ^ (-(ℓ : ℤ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) * (83 * (n : ℝ) ^ 4 * (2 : ℝ) ^ (-(ℓ : ℤ))) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hcard : T.card ≤ n := (Finset.card_le_univ T).trans (by simp)
        exact_mod_cast hcard
    _ = 83 * (n : ℝ) ^ 5 * (2 : ℝ) ^ (-(ℓ : ℤ)) := by ring

/-- For all `1 ≤ n` and `1000 n^2 + κ ≤ ℓ`, the total fixed-point evaluation error `83 n^5 2^{-ℓ}`
is strictly less than `2^{-(κ + 1)} = (1/2) * 2^{-κ}`. -/
theorem eightyThree_mul_pow_five_lt_half {n κ ℓ : ℕ} (hn : 1 ≤ n)
    (hℓ : 1000 * n ^ 2 + κ ≤ ℓ) :
    83 * (n : ℝ) ^ 5 * (2 : ℝ) ^ (-(ℓ : ℤ)) < (2 : ℝ) ^ (-((κ + 1 : ℕ) : ℤ)) := by
  have hnat : 83 * n ^ 5 < 2 ^ (1000 * n ^ 2 - 1) := by
    have h1 : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
    have h2 : n ^ 5 ≤ 2 ^ (5 * n) := by
      calc n ^ 5 ≤ (2 ^ n) ^ 5 := Nat.pow_le_pow_left h1 5
        _ = 2 ^ (5 * n) := by rw [← pow_mul, mul_comm]
    have h3 : 83 * n ^ 5 < 2 ^ (7 + 5 * n) := by
      rw [pow_add]
      have : 83 < 2 ^ 7 := by norm_num
      have hpos : 0 < 2 ^ (5 * n) := Nat.two_pow_pos _
      calc 83 * n ^ 5 ≤ 83 * 2 ^ (5 * n) := Nat.mul_le_mul_left 83 h2
        _ < 2 ^ 7 * 2 ^ (5 * n) := Nat.mul_lt_mul_of_pos_right this hpos
    have h4' : 7 + 5 * n + 1 ≤ 1000 * n ^ 2 := by nlinarith
    have h4 : 7 + 5 * n ≤ 1000 * n ^ 2 - 1 := by omega
    exact h3.trans_le (Nat.pow_le_pow_right (by omega) h4)
  have h1000 : 1 ≤ 1000 * n ^ 2 := by nlinarith
  have hlt : 83 * (n : ℝ) ^ 5 < (2 : ℝ) ^ (ℓ - (κ + 1)) := by
    have hexp : 1000 * n ^ 2 - 1 ≤ ℓ - (κ + 1) := by omega
    exact_mod_cast hnat.trans_le (Nat.pow_le_pow_right (by omega) hexp)
  have hpow : (2 : ℝ) ^ (ℓ - (κ + 1)) * (2 : ℝ) ^ (-(ℓ : ℤ)) =
      (2 : ℝ) ^ (-((κ + 1 : ℕ) : ℤ)) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1; omega
  rw [← hpow]
  exact mul_lt_mul_of_pos_right hlt (zpow_pos (by norm_num) _)

end Papers.arxiv_2508_15356
