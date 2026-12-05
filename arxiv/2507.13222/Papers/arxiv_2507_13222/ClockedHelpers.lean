module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Caleb Koch, Carmen Strassle,
   Li-Yang Tan, "Computational-Statistical Tradeoffs from NP-hardness", arXiv:2507.13222,
   https://arxiv.org/abs/2507.13222. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13222.AMReduction

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clock Arithmetic, Head-Bit Extraction, and Marginalization Helpers

Auxiliary lemmas supporting the clocked Arthur–Merlin reduction in `ClockedReduction.lean`:
logarithmic clock bounds, polynomial-time clock (`computableInPolyTime_clockL`) and bit-reversal
(`computableInPolyTime_bitsRevNat`) maps, linear-time head-bit extraction, and exact cardinality
scaling when marginalizing over unused random bits.
-/

public section

namespace Papers.arxiv_2507_13222

open Cslib Cslib.BitString Cslib.Complexity Cslib.MachineLearning Cslib.Probability
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.Universal Finset

attribute [local irreducible] ComputableInPolyTime

theorem size_succ_eq_log_succ (b : ℕ) : Nat.size (b + 1) = Nat.log 2 (b + 1) + 1 := by
  have h1 : Nat.size (b + 1) ≤ Nat.log 2 (b + 1) + 1 := by
    rw [Nat.size_le]
    exact Nat.lt_pow_succ_log_self (by decide) (b + 1)
  have h2 : Nat.log 2 (b + 1) < Nat.size (b + 1) := by
    rw [Nat.lt_size]
    exact Nat.pow_log_le_self 2 (Nat.succ_ne_zero b)
  omega

theorem log_mul_le (a b : ℕ) :
    Nat.log 2 (a * b + 1) ≤ Nat.log 2 (a + 1) + Nat.log 2 (b + 1) + 1 := by
  have ha : a + 1 < 2 ^ (Nat.log 2 (a + 1) + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have hb : b + 1 < 2 ^ (Nat.log 2 (b + 1) + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have hmul : a * b + 1 < 2 ^ (Nat.log 2 (a + 1) + Nat.log 2 (b + 1) + 2) := by
    have h1 : a * b + 1 ≤ (a + 1) * (b + 1) := by nlinarith
    have h2 : (a + 1) * (b + 1) <
        2 ^ (Nat.log 2 (a + 1) + 1) * 2 ^ (Nat.log 2 (b + 1) + 1) :=
      Nat.mul_lt_mul_of_lt_of_lt ha hb
    rw [← pow_add] at h2
    have heq : Nat.log 2 (a + 1) + 1 + (Nat.log 2 (b + 1) + 1) =
        Nat.log 2 (a + 1) + Nat.log 2 (b + 1) + 2 := by omega
    rw [heq] at h2
    exact lt_of_le_of_lt h1 h2
  have hlt := Nat.log_lt_of_lt_pow (Nat.succ_ne_zero (a * b)) hmul
  rw [Nat.succ_eq_add_one] at hlt
  omega

theorem listMax_map_eBit_le_one (w : List Bool) : listMax id (w.map eBit) ≤ 1 := by
  induction w with
  | nil => simp [listMax]
  | cons b bs ih =>
    simp only [List.map_cons, listMax, id_eq]
    have hb : eBit b ≤ 1 := by cases b <;> decide
    exact max_le hb ih

theorem computableInPolyTime_clockL (C : ℕ) :
    ComputableInPolyTime (fun b : ℕ => C * (b + 1)) encNat encNat :=
  ComputableInPolyTime.binary_mul' (.const C) (ComputableInPolyTime.binary_add' .id' (.const 1))

theorem computableInPolyTime_clockE (C : ℕ) :
    ComputableInPolyTime (fun b : ℕ => C * ((b + 1) * Nat.size (b + 1) + 1)) encNat encNat := by
  have hb1 : ComputableInPolyTime (fun b : ℕ => b + 1) encNat encNat :=
    ComputableInPolyTime.binary_add' .id' (.const 1)
  have hsz : ComputableInPolyTime (fun b : ℕ => Nat.size (b + 1)) encNat encNat := by
    have hpoly : ComputableInPolyTime (fun b : ℕ => (encNat b).length) encNat encNat :=
      ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.encoding_length encNat)
    exact (hpoly.comp hb1).of_enc_eq fun b => by
      simp only [Function.comp_apply, encNat_apply, Nat.size_eq_bits_len]
  have hmul := ComputableInPolyTime.binary_mul' hb1 hsz
  exact ComputableInPolyTime.binary_mul' (.const C)
    (ComputableInPolyTime.binary_add' hmul (.const 1))

theorem computableInPolyTime_bitsRevNat :
    ComputableInPolyTime (fun b : ℕ => (encNat b).reverse) encNat encBits :=
  ComputableInPolyTime.bitsReverse.comp
    (ComputableInPolyTime.of_eq (f := encNat) (encIn := encNat) (encOut := encBits) fun _ => rfl)

theorem computableInO_headD_bits :
    ComputableInO (fun l : List Bool => l.headD false) encBits encBool
      (fun l => l.length) (fun l => l.length) := by
  have h := ((ComputableInDegree.listHeadD encBool false).comp
    ComputableInDegree.bitsToList).inO_one
  exact h.mono 1 (fun _ => by simp) (fun _ => by simp)

/-- Marginalization over unused middle random bits: if `s ≤ m`, pulling back a predicate on
`Fin (s * k + c) → Bool` to `Fin (m * k + c) → Bool` multiplies its filter cardinality by
`2 ^ ((m - s) * k)`. -/
theorem card_filter_marginal {s m k c : ℕ} (hsm : s ≤ m)
    (P : (Fin (s * k + c) → Bool) → Prop) [DecidablePred P] :
    #{ρ : Fin (m * k + c) → Bool |
      P fun i : Fin (s * k + c) =>
        if h : i.val < s * k then ρ ⟨i.val, by have := Nat.mul_le_mul_right k hsm; omega⟩
        else ρ ⟨m * k + (i.val - s * k), by omega⟩} =
      2 ^ ((m - s) * k) * #{ρ' : Fin (s * k + c) → Bool | P ρ'} := by
  classical
  have hmk : s * k ≤ m * k := Nat.mul_le_mul_right k hsm
  have hsub : m * k - s * k = (m - s) * k := (Nat.sub_mul m s k).symm
  let e : (Fin (m * k + c) → Bool) ≃
      (Fin (s * k + c) → Bool) × (Fin ((m - s) * k) → Bool) :=
    { toFun := fun ρ =>
        (fun i =>
          if h : i.val < s * k then ρ ⟨i.val, by omega⟩
          else ρ ⟨m * k + (i.val - s * k), by omega⟩,
         fun j => ρ ⟨s * k + j.val, by omega⟩)
      invFun := fun p i =>
        if h1 : i.val < s * k then p.1 ⟨i.val, by omega⟩
        else if h2 : i.val < m * k then p.2 ⟨i.val - s * k, by omega⟩
        else p.1 ⟨s * k + (i.val - m * k), by omega⟩
      left_inv := fun ρ => by
        funext i
        dsimp only
        split_ifs with h1 h2 h3
        · congr 1
        · congr 1; ext; dsimp; omega
        · omega
        · congr 1; ext; dsimp; omega
      right_inv := fun ⟨a, b⟩ => by
        ext i
        · dsimp only
          split_ifs with h1 h2 h3
          · rfl
          · omega
          · omega
          · congr 1; ext; dsimp; omega
        · dsimp only
          have hnot1 : ¬(s * k + i.val < s * k) := by omega
          have hlt2 : s * k + i.val < m * k := by omega
          simp only [hnot1, hlt2, ↓reduceDIte]
          congr 1; ext; dsimp; omega }
  calc #{ρ : Fin (m * k + c) → Bool |
        P fun i : Fin (s * k + c) =>
          if h : i.val < s * k then ρ ⟨i.val, by omega⟩
          else ρ ⟨m * k + (i.val - s * k), by omega⟩}
      = #{p : (Fin (s * k + c) → Bool) × (Fin ((m - s) * k) → Bool) | P p.1} :=
        Finset.card_equiv e fun ρ => by simp [e]
    _ = ((Finset.univ.filter P) ×ˢ (Finset.univ : Finset (Fin ((m - s) * k) → Bool))).card := by
        congr 1; ext ⟨a, b⟩; simp
    _ = 2 ^ ((m - s) * k) * #{ρ' : Fin (s * k + c) → Bool | P ρ'} := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, mul_comm]

/-- Encoded sample length bound for `xs.zip ys`. -/
theorem length_encSample_zip_le (xs : List (List Bool)) (ys : List Bool) :
    (encSample (xs.zip ys)).length ≤ 3 * (encList encBits xs).length + 6 * ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons b bs =>
      have hih := ih bs
      rw [List.zip_cons_cons, encSample_cons]
      simp only [encList_cons, encBits_apply, List.length_append, length_frame,
        length_encExample, List.length_cons]
      omega

/-- Two-run OR amplification boosting a perfect-soundness Arthur–Merlin protocol with completeness
`≥ 1 / 2` to completeness `≥ 3 / 4 ≥ 2 / 3` (`AMTIMEPerfectSoundness`) while doubling Merlin proof
length and Arthur coins. -/
theorem amtime_amplify_two {t p : ℕ → ℕ} {r q : List Bool → ℕ}
    {V : (List Bool × List Bool) × List Bool → Bool} {L : Set (List Bool)}
    {Tr Sr Tq Sq : List Bool → ℕ} {Tv Sv : (List Bool × List Bool) × List Bool → ℕ} {ct cp : ℕ}
    (hr : ComputableInO r encBits encUnary Tr Sr)
    (hq : ComputableInO q encBits encUnary Tq Sq)
    (hV : ComputableInO V (encPair (encPair encBits encBits) encBits) encBool Tv Sv)
    (hqp : ∀ a, q a ≤ cp * p a.length + cp)
    (htime : ∀ a ρ y, ρ.length = r a → y.length = q a →
      a.length + Tr a + Tq a + Tv ((a, ρ), y) ≤ ct * t a.length + ct)
    (hcomp : ∀ a ∈ L, 2 ^ r a ≤
      2 * #{ρ : Fin (r a) → Bool | ∃ y : Fin (q a) → Bool,
        V ((a, List.ofFn ρ), List.ofFn y) = true})
    (hsound : ∀ a ∉ L, ∀ (ρ : Fin (r a) → Bool) (y : Fin (q a) → Bool),
      V ((a, List.ofFn ρ), List.ofFn y) = false) :
    L ∈ AMTIMEPerfectSoundness encBits t p := by
  classical
  have hr' : ComputableInO r encBits encUnary Tr Tr := computableInO_space_le_time hr
  have hq' : ComputableInO q encBits encUnary Tq Tq := computableInO_space_le_time hq
  have hV' : ComputableInO V (encPair (encPair encBits encBits) encBits) encBool Tv Tv :=
    computableInO_space_le_time hV
  let r₂ (a : List Bool) : ℕ := r a + r a
  let q₂ (a : List Bool) : ℕ := q a + q a
  let EAM := encPair (encPair encBits encBits) encBits
  let V₂ (pIn : (List Bool × List Bool) × List Bool) : Bool :=
    V ((pIn.1.1, pIn.1.2.take (r pIn.1.1)), pIn.2.take (q pIn.1.1)) ||
      V ((pIn.1.1, pIn.1.2.drop (r pIn.1.1)), pIn.2.drop (q pIn.1.1))
  have hr₂ : ComputableInO r₂ encBits encUnary (fun a => Tr a) (fun a => Tr a) := by
    refine (hr'.append hr' (encOut := encUnary) (g := r₂) fun a => by
      simp only [r₂, encUnary_apply,
        List.replicate_add]).mono 2 (fun _ => by omega) (fun _ => by omega)
  have hq₂ : ComputableInO q₂ encBits encUnary (fun a => Tq a) (fun a => Tq a) := by
    refine (hq'.append hq' (encOut := encUnary) (g := q₂) fun a => by
      simp only [q₂, encUnary_apply,
        List.replicate_add]).mono 2 (fun _ => by omega) (fun _ => by omega)
  have hV₂ : ComputableInO V₂ EAM encBool
      (fun pIn => (EAM pIn).length + Tr pIn.1.1 + Tq pIn.1.1 +
        r pIn.1.1 + q pIn.1.1 +
        Tv ((pIn.1.1, pIn.1.2.take (r pIn.1.1)), pIn.2.take (q pIn.1.1)) +
        Tv ((pIn.1.1, pIn.1.2.drop (r pIn.1.1)), pIn.2.drop (q pIn.1.1)))
      (fun pIn => (EAM pIn).length + Tr pIn.1.1 + Tq pIn.1.1 +
        r pIn.1.1 + q pIn.1.1 +
        Tv ((pIn.1.1, pIn.1.2.take (r pIn.1.1)), pIn.2.take (q pIn.1.1)) +
        Tv ((pIn.1.1, pIn.1.2.drop (r pIn.1.1)), pIn.2.drop (q pIn.1.1))) := by
    have hz := (ComputableInO.fst encBits encBits).comp_linear
      (ComputableInO.fst (encPair encBits encBits) encBits)
    have hρ := (ComputableInO.snd encBits encBits).comp_linear
      (ComputableInO.fst (encPair encBits encBits) encBits)
    have hy := ComputableInO.snd (encPair encBits encBits) encBits
    have hrz := hr'.comp hz
    have hqz := hq'.comp hz
    have hρ1 := ComputableInDegree.bitsTake.inO_one.comp_linear (hρ.prod hrz)
    have hρ2 := ComputableInDegree.bitsDrop.inO_one.comp_linear (hρ.prod hrz)
    have hy1 := ComputableInDegree.bitsTake.inO_one.comp_linear (hy.prod hqz)
    have hy2 := ComputableInDegree.bitsDrop.inO_one.comp_linear (hy.prod hqz)
    have hv1 := hV'.comp ((hz.prod hρ1).prod hy1)
    have hv2 := hV'.comp ((hz.prod hρ2).prod hy2)
    have hor := (ComputableInDegree.of_finite (encIn := encPair encBool encBool) (encMid := encBool)
      (fun b : Bool × Bool => b.1 || b.2)).inO_one.comp_linear (hv1.prod hv2)
    refine hor.mono 16 (fun pIn => ?_) (fun pIn => ?_)
    all_goals
      simp only [Function.comp_apply, EAM, length_encPair, encBits_apply]
      omega
  obtain ⟨c_r, -, hlen_r⟩ := hr'
  obtain ⟨c_q, -, hlen_q⟩ := hq'
  refine ⟨r₂, q₂, V₂, _, _, _, _, _, _, 20 * (c_r + c_q + 2) * (ct + 1), 2 * cp, hr₂, hq₂, hV₂,
    fun a => by simp only [encBits_apply, q₂]; nlinarith only [hqp a], ?_, ?_, ?_⟩
  · intro a ρ y hρ hy
    have hρ1 : (ρ.take (r a)).length = r a := by rw [List.length_take, hρ]; dsimp only [r₂]; omega
    have hρ2 : (ρ.drop (r a)).length = r a := by rw [List.length_drop, hρ]; dsimp only [r₂]; omega
    have hy1 : (y.take (q a)).length = q a := by rw [List.length_take, hy]; dsimp only [q₂]; omega
    have hy2 : (y.drop (q a)).length = q a := by rw [List.length_drop, hy]; dsimp only [q₂]; omega
    have ht1 := htime a (ρ.take (r a)) (y.take (q a)) hρ1 hy1
    have ht2 := htime a (ρ.drop (r a)) (y.drop (q a)) hρ2 hy2
    have hr_le : r a ≤ c_r * (Tr a + 1) := by
      have := hlen_r a; simp only [encUnary_apply, List.length_replicate] at this; exact this
    have hq_le : q a ≤ c_q * (Tq a + 1) := by
      have := hlen_q a; simp only [encUnary_apply, List.length_replicate] at this; exact this
    have hEAM : (EAM ((a, ρ), y)).length ≤ 4 * a.length + 4 * r a + 2 * q a + 4 := by
      simp only [EAM, length_encPair, encBits_apply, hρ, hy, r₂, q₂]; omega
    have hTr_ct : Tr a + 1 ≤ (ct + 1) * (t a.length + 1) := by nlinarith only [ht1]
    have hTq_ct : Tq a + 1 ≤ (ct + 1) * (t a.length + 1) := by nlinarith only [ht1]
    have hrc : r a ≤ c_r * ((ct + 1) * (t a.length + 1)) :=
      hr_le.trans (Nat.mul_le_mul_left c_r hTr_ct)
    have hqc : q a ≤ c_q * ((ct + 1) * (t a.length + 1)) :=
      hq_le.trans (Nat.mul_le_mul_left c_q hTq_ct)
    have hRHS : 20 * (c_r + c_q + 2) * (ct + 1) * t a.length + 20 * (c_r + c_q + 2) * (ct + 1) =
        20 * (c_r * ((ct + 1) * (t a.length + 1))) +
        20 * (c_q * ((ct + 1) * (t a.length + 1))) +
        40 * ((ct + 1) * (t a.length + 1)) := by ring
    simp only [encBits_apply]
    nlinarith only [ht1, ht2, hrc, hqc, hEAM, hRHS]
  · intro a ha
    set Good₁ : (Fin (r a) → Bool) → Prop := fun ρ₁ =>
      ∃ y₁ : Fin (q a) → Bool, V ((a, List.ofFn ρ₁), List.ofFn y₁) = true
    set Good₂ : (Fin (r₂ a) → Bool) → Prop := fun ρ =>
      ∃ y : Fin (q₂ a) → Bool, V₂ ((a, List.ofFn ρ), List.ofFn y) = true
    have hbad1 : 2 * #{ρ₁ : Fin (r a) → Bool | ¬Good₁ ρ₁} ≤ 2 ^ r a := by
      have hc : 2 ^ r a ≤ 2 * #{ρ₁ : Fin (r a) → Bool | Good₁ ρ₁} := hcomp a ha
      have htot : #{ρ₁ : Fin (r a) → Bool | Good₁ ρ₁} +
          #{ρ₁ : Fin (r a) → Bool | ¬Good₁ ρ₁} = 2 ^ r a := by
        have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (p := fun ρ₁ : Fin (r a) → Bool => Good₁ ρ₁)
        simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
        exact h
      omega
    let e : (Fin (r₂ a) → Bool) ≃ (Fin (r a) → Bool) × (Fin (r a) → Bool) :=
      { toFun := fun ρ => (fun i => ρ ⟨i.val, by dsimp only [r₂]; omega⟩,
          fun i => ρ ⟨r a + i.val, by dsimp only [r₂]; omega⟩)
        invFun := fun p i => if h : i.val < r a then p.1 ⟨i.val, h⟩
          else p.2 ⟨i.val - r a, by have hi := i.isLt; dsimp only [r₂] at hi; omega⟩
        left_inv := fun ρ => by
          funext i; dsimp only; split_ifs with h
          · rfl
          · congr 1; ext; dsimp; omega
        right_inv := fun ⟨u, v⟩ => by
          ext i
          · dsimp only; simp [i.isLt]
          · dsimp only
            have hnot : ¬(r a + i.val < r a) := by omega
            simp only [hnot, ↓reduceDIte]; congr 1; ext; dsimp; omega }
    have hbad_sub : ∀ ρ : Fin (r₂ a) → Bool, ¬Good₂ ρ → ¬Good₁ (e ρ).1 ∧ ¬Good₁ (e ρ).2 := by
      intro ρ hnot
      have htake : (List.ofFn ρ).take (r a) = List.ofFn (e ρ).1 := by
        apply List.ext_getElem
        · rw [List.length_take, List.length_ofFn, List.length_ofFn]; dsimp only [r₂]; omega
        · intro i hi1 hi2; simp [e]
      have hdrop : (List.ofFn ρ).drop (r a) = List.ofFn (e ρ).2 := by
        apply List.ext_getElem
        · rw [List.length_drop, List.length_ofFn, List.length_ofFn]; dsimp only [r₂]; omega
        · intro i hi1 hi2; simp [e]
      constructor
      · rintro ⟨y₁, hy₁⟩
        apply hnot
        refine ⟨fun i => if h : i.val < q a then y₁ ⟨i.val, h⟩ else false, ?_⟩
        have hyt : (List.ofFn fun i : Fin (q₂ a) =>
            if h : i.val < q a then y₁ ⟨i.val, h⟩ else false).take (q a) = List.ofFn y₁ := by
          apply List.ext_getElem
          · rw [List.length_take, List.length_ofFn, List.length_ofFn]; dsimp only [q₂]; omega
          · intro i hi1 hi2
            rw [List.length_ofFn] at hi2
            simp [hi2]
        simp only [V₂, htake, hyt, hy₁, Bool.true_or]
      · rintro ⟨y₂, hy₂⟩
        apply hnot
        refine ⟨fun i => if h : i.val < q a then false else y₂ ⟨i.val -
          q a, by have hi := i.isLt; dsimp only [q₂] at hi; omega⟩,
          ?_⟩
        have hyd : (List.ofFn fun i : Fin (q₂ a) =>
            if h : i.val < q a then false
            else y₂ ⟨i.val - q a, by have hi := i.isLt; dsimp only [q₂] at hi; omega⟩).drop (q a) =
            List.ofFn y₂ := by
          apply List.ext_getElem
          · rw [List.length_drop, List.length_ofFn, List.length_ofFn]; dsimp only [q₂]; omega
          · intro i hi1 hi2
            simp only [List.getElem_drop, List.getElem_ofFn]
            have hnotq : ¬(q a + i < q a) := by omega
            simp only [hnotq, ↓reduceDIte]
            congr 1; ext; dsimp; omega
        simp only [V₂, hdrop, hyd, hy₂, Bool.or_true]
    have hbad2_le : #{ρ : Fin (r₂ a) → Bool | ¬Good₂ ρ} ≤
        #{ρ₁ : Fin (r a) → Bool | ¬Good₁ ρ₁} * #{ρ₁ : Fin (r a) → Bool | ¬Good₁ ρ₁} := by
      calc #{ρ : Fin (r₂ a) → Bool | ¬Good₂ ρ}
          ≤ #{ρ : Fin (r₂ a) → Bool | ¬Good₁ (e ρ).1 ∧ ¬Good₁ (e ρ).2} :=
            Finset.card_le_card fun ρ hρ => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
              exact hbad_sub ρ hρ
        _ = #{p : (Fin (r a) → Bool) × (Fin (r a) → Bool) | ¬Good₁ p.1 ∧ ¬Good₁ p.2} :=
            Finset.card_equiv e fun _ => by simp
        _ = ((Finset.univ.filter fun ρ₁ => ¬Good₁ ρ₁) ×ˢ
              (Finset.univ.filter fun ρ₁ => ¬Good₁ ρ₁)).card := by
            congr 1; ext ⟨u, v⟩; simp
        _ = #{ρ₁ : Fin (r a) → Bool | ¬Good₁ ρ₁} * #{ρ₁ : Fin (r a) → Bool | ¬Good₁ ρ₁} :=
            Finset.card_product ..
    have h4bad : 4 * #{ρ : Fin (r₂ a) → Bool | ¬Good₂ ρ} ≤ 2 ^ r₂ a := by
      have hsq := Nat.mul_le_mul hbad1 hbad1
      have hpow : 2 ^ r a * 2 ^ r a = 2 ^ r₂ a := (pow_add 2 (r a) (r a)).symm
      nlinarith only [hbad2_le, hsq, hpow]
    have htot2 : #{ρ : Fin (r₂ a) → Bool | Good₂ ρ} +
        #{ρ : Fin (r₂ a) → Bool | ¬Good₂ ρ} = 2 ^ r₂ a := by
      have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun ρ : Fin (r₂ a) → Bool => Good₂ ρ)
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
      exact h
    change 2 * 2 ^ r₂ a ≤ 3 * #{ρ : Fin (r₂ a) → Bool | Good₂ ρ}
    omega
  · intro a ha; simp only [↓reduceIte]; intro ρ y
    have h1 : V ((a, (List.ofFn ρ).take (r a)), (List.ofFn y).take (q a)) = false := by
      have htρ : (List.ofFn ρ).take (r a) =
          List.ofFn (fun i : Fin (r a) => ρ ⟨i.val, by dsimp only [r₂]; omega⟩) := by
        apply List.ext_getElem
        · rw [List.length_take, List.length_ofFn, List.length_ofFn]; dsimp only [r₂]; omega
        · intro i _ _; simp
      have hty : (List.ofFn y).take (q a) =
          List.ofFn (fun i : Fin (q a) => y ⟨i.val, by dsimp only [q₂]; omega⟩) := by
        apply List.ext_getElem
        · rw [List.length_take, List.length_ofFn, List.length_ofFn]; dsimp only [q₂]; omega
        · intro i _ _; simp
      rw [htρ, hty]; exact hsound a ha _ _
    have h2 : V ((a, (List.ofFn ρ).drop (r a)), (List.ofFn y).drop (q a)) = false := by
      have hdρ : (List.ofFn ρ).drop (r a) =
          List.ofFn (fun i : Fin (r a) => ρ ⟨r a + i.val, by dsimp only [r₂]; omega⟩) := by
        apply List.ext_getElem
        · rw [List.length_drop, List.length_ofFn, List.length_ofFn]; dsimp only [r₂]; omega
        · intro i _ _; simp
      have hdy : (List.ofFn y).drop (q a) =
          List.ofFn (fun i : Fin (q a) => y ⟨q a + i.val, by dsimp only [q₂]; omega⟩) := by
        apply List.ext_getElem
        · rw [List.length_drop, List.length_ofFn, List.length_ofFn]; dsimp only [q₂]; omega
        · intro i _ _; simp
      rw [hdρ, hdy]; exact hsound a ha _ _
    simp only [V₂, h1, h2, Bool.or_false]

end Papers.arxiv_2507_13222
