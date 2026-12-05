module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.ThresholdCatalytic
public import Papers.arxiv_2512_09374.LinearAlgebraAlg
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core `UniformTC1` Circuit Combinators and Logspace Arithmetic Primitives

Provides radix helpers (`mul_add_div_right`, `mul_add_mod_right`, `div_lt_of_lt_mul_right`),
logspace-certified number-theoretic helpers (`tc1IsPrimeBool`, `modInvNat`, `binomHalfNat`), and
the modular `LayeredBlock` calculus (`oneLayer`, `seq`, `iter`, `padRight`, `shift`, `parRep`,
`toCircuit`) used to build `UniformTC1Family` circuits for iterated matrix multiplication,
determinants, Pfaffians, and planar Kasteleyn orientations.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Complexity

/-! ### 1. Radix Helpers and `ComputableInSpace` Arithmetic Primitives -/

section SpaceArith

open Turing.MultiTapeTM.ComputableInSpace

theorem mul_add_div_right {a b c : ℕ} (hb : 0 < b) (hc : c < b) : (a * b + c) / b = a := by
  rw [mul_comm a b, Nat.mul_add_div hb, Nat.div_eq_of_lt hc, add_zero]

theorem mul_add_mod_right {a b c : ℕ} (hc : c < b) : (a * b + c) % b = c := by
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc]

/-- Trial-division primality test `tc1IsPrimeBool p`, matching `p.Prime`. -/
@[expose] def tc1IsPrimeBool (p : ℕ) : Bool :=
  if p < 2 then false
  else
    let st := (fun s : ℕ × ℕ × Bool =>
      (s.1, s.2.1 + 1, s.2.2 && decide (s.1 % s.2.1 ≠ 0)))^[p - 2] (p, 2, true)
    st.2.2

private theorem isPrimeStep_iter (p k : ℕ) :
    ((fun s : ℕ × ℕ × Bool =>
      (s.1, s.2.1 + 1, s.2.2 && decide (s.1 % s.2.1 ≠ 0)))^[k] (p, 2, true)) =
      (p, 2 + k, decide (∀ d < 2 + k, 2 ≤ d → p % d ≠ 0)) := by
  induction k with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    have htr : ∀ d < 2 + 0, 2 ≤ d → p % d ≠ 0 := fun d hd1 hd2 => by omega
    rw [decide_eq_true htr]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    dsimp only
    refine Prod.ext rfl (Prod.ext (by dsimp only; omega) ?_)
    by_cases h1 : ∀ d < 2 + k, 2 ≤ d → p % d ≠ 0
    · by_cases h2 : p % (2 + k) ≠ 0
      · have hall : ∀ d < 2 + (k + 1), 2 ≤ d → p % d ≠ 0 := fun d hd1 hd2 => by
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hd1) with hlt | rfl
          · exact h1 d hlt hd2
          · exact h2
        rw [decide_eq_true h1, decide_eq_true h2, decide_eq_true hall]; rfl
      · have hnot : ¬ ∀ d < 2 + (k + 1), 2 ≤ d → p % d ≠ 0 := fun hall =>
          h2 (hall (2 + k) (by omega) (by omega))
        rw [decide_eq_true h1, decide_eq_false h2, decide_eq_false hnot]; rfl
    · have hnot : ¬ ∀ d < 2 + (k + 1), 2 ≤ d → p % d ≠ 0 := fun hall =>
        h1 fun d hd1 hd2 => hall d (by omega) hd2
      rw [decide_eq_false h1, decide_eq_false hnot]; rfl

theorem tc1IsPrimeBool_eq_true_iff (p : ℕ) : tc1IsPrimeBool p = true ↔ p.Prime := by
  unfold tc1IsPrimeBool
  by_cases hp : p < 2
  · simp only [hp, ↓reduceIte, Bool.false_eq_true, false_iff]
    exact fun h => absurd h.two_le (by omega)
  · simp only [hp, ↓reduceIte, isPrimeStep_iter, decide_eq_true_eq]
    rw [show 2 + (p - 2) = p by omega]
    constructor
    · intro h
      rw [Nat.prime_def_lt']
      refine ⟨by omega, fun m hm1 hm2 hdvd => ?_⟩
      exact h m hm2 hm1 (Nat.mod_eq_zero_of_dvd hdvd)
    · intro h d hd1 hd2 hmod
      have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
      rcases h.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega

theorem budget_natLe {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {a b : α → ℕ} (ha : ComputableInSpace a encIn encNat Bs)
    (hb : ComputableInSpace b encIn encNat Bs) :
    ComputableInSpace (fun x => decide (a x ≤ b x)) encIn encBool Bs := by
  have h := budget_natLt hb ha
  refine (budget_ite h (budget_const (encB := encBool) false)
    (budget_const (encB := encBool) true)).of_enc_eq fun x => ?_
  by_cases hab : a x ≤ b x <;> simp [hab, show b x < a x ↔ ¬ a x ≤ b x by omega]

theorem budget_boolNot {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {c : α → Bool} (hc : ComputableInSpace c encIn encBool Bs) :
    ComputableInSpace (fun x => !c x) encIn encBool Bs :=
  (budget_ite hc (budget_const (encB := encBool) false)
    (budget_const (encB := encBool) true)).of_enc_eq fun x => by cases c x <;> rfl

theorem budget_boolAnd {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {a b : α → Bool} (ha : ComputableInSpace a encIn encBool Bs)
    (hb : ComputableInSpace b encIn encBool Bs) :
    ComputableInSpace (fun x => a x && b x) encIn encBool Bs :=
  (budget_ite ha hb (budget_const (encB := encBool) false)).of_enc_eq fun x => by
    cases a x <;> rfl

theorem budget_boolOr {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {a b : α → Bool} (ha : ComputableInSpace a encIn encBool Bs)
    (hb : ComputableInSpace b encIn encBool Bs) :
    ComputableInSpace (fun x => a x || b x) encIn encBool Bs :=
  (budget_ite ha (budget_const (encB := encBool) true) hb).of_enc_eq fun x => by
    cases a x <;> rfl

theorem budget_boolXor {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {a b : α → Bool} (ha : ComputableInSpace a encIn encBool Bs)
    (hb : ComputableInSpace b encIn encBool Bs) :
    ComputableInSpace (fun x => xor (a x) (b x)) encIn encBool Bs :=
  (budget_ite ha (budget_boolNot hb) hb).of_enc_eq fun x => by cases a x <;> cases b x <;> rfl

theorem budget_natMax {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {a b : α → ℕ} (ha : ComputableInSpace a encIn encNat Bs)
    (hb : ComputableInSpace b encIn encNat Bs) :
    ComputableInSpace (fun x => max (a x) (b x)) encIn encNat Bs :=
  (budget_ite (budget_natLe ha hb) hb ha).of_enc_eq fun x => by
    by_cases h : a x ≤ b x
    · simp [h]
    · have h' : b x ≤ a x := by omega
      simp [h, h']

theorem budget_natMin {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {a b : α → ℕ} (ha : ComputableInSpace a encIn encNat Bs)
    (hb : ComputableInSpace b encIn encNat Bs) :
    ComputableInSpace (fun x => min (a x) (b x)) encIn encNat Bs :=
  (budget_ite (budget_natLe ha hb) ha hb).of_enc_eq fun x => by
    by_cases h : a x ≤ b x
    · simp [h]
    · have h' : b x ≤ a x := by omega
      simp [h, h']

private theorem encNat_le_of_le {a b : ℕ} (h : a ≤ b) :
    (encNat a).length ≤ (encNat b).length := by
  simp only [encNat_apply, Nat.size_eq_bits_len]
  exact Nat.size_le_size h

private theorem encBool_length_eq (b : Bool) : (encBool b).length = 1 := by
  cases b <;> rfl

theorem budget_isPrimeBool {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {p : α → ℕ} (hp : ComputableInSpace p encIn encNat Bs)
    (hpB : (fun x => (encNat (p x)).length) ≼ Bs) :
    ComputableInSpace (fun x => tc1IsPrimeBool (p x)) encIn encBool Bs := by
  let encS : (ℕ × ℕ × Bool) ↪ List Bool := encPair encNat (encPair encNat encBool)
  let step : ℕ × ℕ × Bool → ℕ × ℕ × Bool :=
    fun s => (s.1, s.2.1 + 1, s.2.2 && decide (s.1 % s.2.1 ≠ 0))
  have hid : ComputableInSpace (id : (ℕ × ℕ × Bool) → (ℕ × ℕ × Bool)) encS encS
      (fun s => (encS s).length) :=
    ComputableInSpace.of_inO (ComputableInO.of_eq fun _ => rfl)
  have h1 : ComputableInSpace (fun s : ℕ × ℕ × Bool => s.1) encS encNat
      (fun s => (encS s).length) :=
    budget_comp_linear (ComputableInSpace.fst encNat (encPair encNat encBool)) hid
  have h23 : ComputableInSpace (fun s : ℕ × ℕ × Bool => s.2) encS (encPair encNat encBool)
      (fun s => (encS s).length) :=
    budget_comp_linear (ComputableInSpace.snd encNat (encPair encNat encBool)) hid
  have h2 : ComputableInSpace (fun s : ℕ × ℕ × Bool => s.2.1) encS encNat
      (fun s => (encS s).length) :=
    budget_comp_linear (ComputableInSpace.fst encNat encBool) h23
  have h3 : ComputableInSpace (fun s : ℕ × ℕ × Bool => s.2.2) encS encBool
      (fun s => (encS s).length) :=
    budget_comp_linear (ComputableInSpace.snd encNat encBool) h23
  have hstep : ComputableInSpace step encS encS (fun s => (encS s).length) :=
    budget_prod h1 (budget_prod (budget_natSucc h2)
      (budget_boolAnd h3 (budget_boolNot (budget_natIsZero (budget_natMod h1 h2)))))
  have hB : (fun x => 4 * (encNat (p x)).length + 20) ≼ Bs := by
    obtain ⟨c, hc⟩ := hpB
    exact ⟨4 * c + 20, fun x => by have := hc x; dsimp only; nlinarith⟩
  have hiter : ComputableInSpace (fun x => step^[p x - 2] (p x, 2, true)) encIn encS Bs :=
    budget_iterate (budget_natSub hp (budget_const 2))
      (budget_prod hp (budget_prod (budget_const 2) (budget_const true))) hstep
      (fun x k hk => by
        dsimp only [step]
        rw [isPrimeStep_iter]
        simp only [encS, length_encPair, encBool_length_eq]
        have hlen2 : (encNat (2 + k)).length ≤ (encNat (p x)).length + 4 := by
          by_cases hp2 : 2 ≤ p x
          · exact (encNat_le_of_le (by omega : 2 + k ≤ p x)).trans (by omega)
          · have hk0 : k = 0 := by omega
            subst hk0
            have h2len : (encNat (2 + 0)).length = 2 := by decide
            omega
        omega) hB
  have hout : ComputableInSpace (fun x => (step^[p x - 2] (p x, 2, true)).2.2) encIn encBool Bs :=
    budget_comp_linear (g := fun s : ℕ × ℕ × Bool => s.2.2) h3 hiter
  exact (budget_ite (budget_natLt hp (budget_const 2)) (budget_const false) hout).of_enc_eq fun x =>
    by unfold tc1IsPrimeBool; by_cases h : p x < 2 <;> simp [h, step]

/-- Modular inverse in `ℕ`: returns the least `b < p` with `(a * b) % p = 1`, or `0` if none. -/
@[expose] def modInvNat (p a : ℕ) : ℕ :=
  let st := (fun s : ℕ × ℕ × ℕ × ℕ =>
    let b := s.2.2.1
    let ans := s.2.2.2
    (s.1, s.2.1, b + 1, if ans = 0 ∧ (s.2.1 * b) % s.1 = 1 then b else ans))^[p] (p, a, 0, 0)
  st.2.2.2

private theorem modInvStep_iter (p a k : ℕ) :
    let st := (fun s : ℕ × ℕ × ℕ × ℕ =>
      (s.1, s.2.1, s.2.2.1 + 1,
        if s.2.2.2 = 0 ∧ (s.2.1 * s.2.2.1) % s.1 = 1 then s.2.2.1 else s.2.2.2))^[k] (p, a, 0, 0)
    st.1 = p ∧ st.2.1 = a ∧ st.2.2.1 = k ∧ st.2.2.2 ≤ k ∧
    (st.2.2.2 = 0 → ∀ b < k, (a * b) % p ≠ 1) ∧
    (st.2.2.2 ≠ 0 → st.2.2.2 < k ∧ (a * st.2.2.2) % p = 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨h1, h2, h3, h4, h5, h6⟩
    rw [Function.iterate_succ_apply']
    set st := (fun s : ℕ × ℕ × ℕ × ℕ =>
      (s.1, s.2.1, s.2.2.1 + 1,
        if s.2.2.2 = 0 ∧ (s.2.1 * s.2.2.1) % s.1 = 1 then s.2.2.1 else s.2.2.2))^[k] (p, a, 0, 0)
    dsimp only at h1 h2 h3 h4 h5 h6 ⊢
    rw [h1, h2, h3]
    refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
    · split_ifs <;> omega
    · intro hz b hb
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hb) with hlt | rfl
      · by_cases hs : st.2.2.2 = 0
        · exact h5 hs b hlt
        · rw [ite_eq_right (fun hc => hs hc.1)] at hz; exact absurd hz hs
      · by_cases hs : st.2.2.2 = 0
        · intro heq
          rw [ite_eq_left ⟨hs, heq⟩] at hz
          subst hz; simp at heq
        · rw [ite_eq_right (fun hc => hs hc.1)] at hz; exact absurd hz hs
    · intro hnz
      by_cases hc : st.2.2.2 = 0 ∧ (a * k) % p = 1
      · rw [ite_eq_left hc]; exact ⟨by omega, hc.2⟩
      · rw [ite_eq_right hc] at hnz ⊢
        have ⟨hlt, heq⟩ := h6 hnz
        exact ⟨by omega, heq⟩

theorem modInvNat_zero (a : ℕ) : modInvNat 0 a = 0 := rfl

theorem modInvNat_lt {p a : ℕ} (hp : 0 < p) : modInvNat p a < p := by
  unfold modInvNat
  obtain ⟨_, _, _, _, _, h6⟩ := modInvStep_iter p a p
  by_cases hz : ((fun s : ℕ × ℕ × ℕ × ℕ =>
      (s.1, s.2.1, s.2.2.1 + 1,
        if s.2.2.2 = 0 ∧ (s.2.1 * s.2.2.1) % s.1 = 1 then s.2.2.1 else s.2.2.2))^[p]
      (p, a, 0, 0)).2.2.2 = 0
  · rw [hz]; exact hp
  · exact (h6 hz).1

theorem modInvNat_cast_eq {p a : ℕ} [Fact p.Prime] :
    (modInvNat p a : ZMod p) = ((a : ZMod p))⁻¹ := by
  have hp : p.Prime := Fact.out
  by_cases ha : (a : ZMod p) = 0
  · rw [ha, inv_zero]
    have hdvd : p ∣ a := (ZMod.natCast_eq_zero_iff a p).mp ha
    have h0 : modInvNat p a = 0 := by
      unfold modInvNat
      obtain ⟨_, _, _, _, _, h6⟩ := modInvStep_iter p a p
      set ans := ((fun s : ℕ × ℕ × ℕ × ℕ =>
        (s.1, s.2.1, s.2.2.1 + 1,
          if s.2.2.2 = 0 ∧ (s.2.1 * s.2.2.1) % s.1 = 1 then s.2.2.1 else s.2.2.2))^[p]
        (p, a, 0, 0)).2.2.2
      by_contra hnz
      have hmod : (a * ans) % p = 1 := (h6 hnz).2
      have h1 : (a * ans) % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hdvd ans)
      omega
    simp [h0]
  · have hb_ex : ∃ b < p, (a * b) % p = 1 := by
      refine ⟨((a : ZMod p)⁻¹).val, ZMod.val_lt _, ?_⟩
      have hmul : ((a * ((a : ZMod p)⁻¹).val : ℕ) : ZMod p) = 1 := by
        push_cast; rw [ZMod.natCast_zmod_val, mul_inv_cancel₀ ha]
      have hval := congrArg ZMod.val hmul
      rw [ZMod.val_natCast, ZMod.val_one] at hval
      exact hval
    have hnz : modInvNat p a ≠ 0 := by
      unfold modInvNat
      obtain ⟨_, _, _, _, h5, _⟩ := modInvStep_iter p a p
      intro hz
      obtain ⟨b, hb, hmod⟩ := hb_ex
      exact h5 hz b hb hmod
    have hmod : (a * modInvNat p a) % p = 1 := by
      unfold modInvNat
      exact ((modInvStep_iter p a p).2.2.2.2.2 hnz).2
    have hmul : (a : ZMod p) * (modInvNat p a : ZMod p) = 1 := by
      have h1 : (((a * modInvNat p a) % p : ℕ) : ZMod p) = ((a * modInvNat p a : ℕ) : ZMod p) :=
        ZMod.natCast_mod (a * modInvNat p a) p
      rw [← Nat.cast_mul, ← h1, hmod]; simp
    exact eq_inv_of_mul_eq_one_right hmul

theorem budget_modInvNat {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {p a : α → ℕ} (hp : ComputableInSpace p encIn encNat Bs)
    (ha : ComputableInSpace a encIn encNat Bs)
    (hpB : (fun x => (encNat (p x)).length + (encNat (a x)).length) ≼ Bs) :
    ComputableInSpace (fun x => modInvNat (p x) (a x)) encIn encNat Bs := by
  let encS : (ℕ × ℕ × ℕ × ℕ) ↪ List Bool :=
    encPair encNat (encPair encNat (encPair encNat encNat))
  let step : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ := fun s =>
    (s.1, s.2.1, s.2.2.1 + 1,
      if s.2.2.2 = 0 ∧ (s.2.1 * s.2.2.1) % s.1 = 1 then s.2.2.1 else s.2.2.2)
  have hid : ComputableInSpace (id : (ℕ × ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ × ℕ)) encS encS
      (fun s => (encS s).length) :=
    ComputableInSpace.of_inO (ComputableInO.of_eq fun _ => rfl)
  have h1 := budget_comp_linear
    (ComputableInSpace.fst encNat (encPair encNat (encPair encNat encNat))) hid
  have h234 := budget_comp_linear
    (ComputableInSpace.snd encNat (encPair encNat (encPair encNat encNat))) hid
  have h2 := budget_comp_linear (ComputableInSpace.fst encNat (encPair encNat encNat)) h234
  have h34 := budget_comp_linear (ComputableInSpace.snd encNat (encPair encNat encNat)) h234
  have h3 := budget_comp_linear (ComputableInSpace.fst encNat encNat) h34
  have h4 := budget_comp_linear (ComputableInSpace.snd encNat encNat) h34
  have hcond := budget_boolAnd (budget_natIsZero h4)
    (budget_natEq (budget_natMod (budget_natMul h2 h3) h1) (budget_const 1))
  have hstep : ComputableInSpace step encS encS (fun s => (encS s).length) :=
    (budget_prod h1 (budget_prod h2 (budget_prod (budget_natSucc h3)
      (budget_ite hcond h3 h4)))).of_enc_eq fun s => congrArg encS <| by
        refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
        by_cases hc1 : s.2.2.2 = 0 <;> by_cases hc2 : s.2.1 * s.2.2.1 % s.1 = 1 <;>
          simp [step, hc1, hc2]
  have hB : (fun x => 8 * ((encNat (p x)).length + (encNat (a x)).length) + 20) ≼ Bs := by
    obtain ⟨c, hc⟩ := hpB
    exact ⟨8 * c + 20, fun x => by have := hc x; dsimp only; nlinarith⟩
  have hiter : ComputableInSpace (fun x => step^[p x] (p x, a x, 0, 0)) encIn encS Bs :=
    budget_iterate hp
      (budget_prod hp (budget_prod ha (budget_prod (budget_const 0) (budget_const 0))))
      hstep (fun x k hk => by
        obtain ⟨h1', h2', h3', h4', _, _⟩ := modInvStep_iter (p x) (a x) k
        dsimp only [step] at *
        simp only [encS, length_encPair]
        rw [h1', h2', h3']
        have hk_le := encNat_le_of_le hk
        have hans_le := encNat_le_of_le (h4'.trans hk)
        omega) hB
  exact budget_comp_linear (g := fun s : ℕ × ℕ × ℕ × ℕ => s.2.2.2) h4 hiter

/-- `Nat`-valued generalized binomial coefficient `C(1/2, j) mod p`, matching `binomHalfCoeff p j`.
-/
@[expose] def binomHalfNat (p j : ℕ) : ℕ :=
  let st := (fun s : ℕ × ℕ × ℕ =>
    let p0 := s.1
    let idx := s.2.1
    let b := s.2.2
    let num := (1 + p0 - (2 * idx) % p0) % p0
    let inv := modInvNat p0 ((2 * (idx + 1)) % p0)
    (p0, idx + 1, (((b * num) % p0) * inv) % p0))^[j] (p, 0, 1 % p)
  st.2.2

private theorem binomHalfStep_iter (p j : ℕ) :
    let st := (fun s : ℕ × ℕ × ℕ =>
      let p0 := s.1; let idx := s.2.1; let b := s.2.2
      (p0, idx + 1, (((b * ((1 + p0 - (2 * idx) % p0) % p0)) % p0) *
        modInvNat p0 ((2 * (idx + 1)) % p0)) % p0))^[j] (p, 0, 1 % p)
    st.1 = p ∧ st.2.1 = j ∧ (p = 0 → st.2.2 ≤ 1) ∧ (p ≠ 0 → st.2.2 < p) := by
  induction j with
  | zero =>
    refine ⟨rfl, rfl, fun hp0 => by simp [hp0], fun hp0 => Nat.mod_lt _ (Nat.pos_of_ne_zero hp0)⟩
  | succ j ih =>
    rcases ih with ⟨h1, h2, h3, h4⟩
    rw [Function.iterate_succ_apply']
    dsimp only at h1 h2 h3 h4 ⊢
    rw [h1, h2]
    refine ⟨rfl, rfl, fun hp0 => ?_, fun hp0 => Nat.mod_lt _ (Nat.pos_of_ne_zero hp0)⟩
    subst hp0
    simp [modInvNat_zero]

theorem binomHalfNat_cast_eq {p : ℕ} [Fact p.Prime] (j : ℕ) :
    (binomHalfNat p j : ZMod p) = binomHalfCoeff p j := by
  have hp : p.Prime := Fact.out
  have hp0 : 0 < p := hp.pos
  induction j with
  | zero =>
    unfold binomHalfNat; dsimp only [binomHalfCoeff_zero]
    simp [ZMod.natCast_mod]
  | succ j ih =>
    unfold binomHalfNat at ih ⊢
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2, _, _⟩ := binomHalfStep_iter p j
    dsimp only at h1 h2 ih ⊢
    rw [h1, h2]
    rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, ih,
      modInvNat_cast_eq, ZMod.natCast_mod, ZMod.natCast_mod]
    have hnum : ((1 + p - (2 * j) % p : ℕ) : ZMod p) = 1 - 2 * (j : ZMod p) := by
      have hle : (2 * j) % p ≤ 1 + p := by
        have := Nat.mod_lt (2 * j) hp0; omega
      rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_mod]
      push_cast; rfl
    rw [hnum]
    rfl

theorem budget_binomHalfNat {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {p j : α → ℕ} (hp : ComputableInSpace p encIn encNat Bs)
    (hj : ComputableInSpace j encIn encNat Bs)
    (hB0 : (fun x => (encNat (p x)).length + (encNat (j x)).length) ≼ Bs) :
    ComputableInSpace (fun x => binomHalfNat (p x) (j x)) encIn encNat Bs := by
  let encS : (ℕ × ℕ × ℕ) ↪ List Bool := encPair encNat (encPair encNat encNat)
  let step : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ := fun s =>
    let p0 := s.1; let idx := s.2.1; let b := s.2.2
    (p0, idx + 1, (((b * ((1 + p0 - (2 * idx) % p0) % p0)) % p0) *
      modInvNat p0 ((2 * (idx + 1)) % p0)) % p0)
  have hid : ComputableInSpace (id : (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ)) encS encS
      (fun s => (encS s).length) :=
    ComputableInSpace.of_inO (ComputableInO.of_eq fun _ => rfl)
  have h1 := budget_comp_linear (ComputableInSpace.fst encNat (encPair encNat encNat)) hid
  have h23 := budget_comp_linear (ComputableInSpace.snd encNat (encPair encNat encNat)) hid
  have h2 := budget_comp_linear (ComputableInSpace.fst encNat encNat) h23
  have h3 := budget_comp_linear (ComputableInSpace.snd encNat encNat) h23
  have hnum := budget_natMod
    (budget_natSub (budget_natAdd (budget_const 1) h1)
      (budget_natMod (budget_natMul (budget_const 2) h2) h1)) h1
  have hden := budget_natMod (budget_natMul (budget_const 2) (budget_natSucc h2)) h1
  have hinv : ComputableInSpace (fun s : ℕ × ℕ × ℕ => modInvNat s.1 ((2 * (s.2.1 + 1)) % s.1))
      encS encNat (fun s => (encS s).length) :=
    budget_modInvNat h1 hden ⟨8, fun s => by
      simp only [encS, length_encPair]
      have hle : (encNat ((2 * (s.2.1 + 1)) % s.1)).length ≤
          (encNat s.1).length + (encNat s.2.1).length + 4 := by
        by_cases h0 : s.1 = 0
        · rw [h0, Nat.mod_zero]
          have hlt : 2 * (s.2.1 + 1) < 2 ^ ((encNat s.2.1).length + 2) := by
            have hsz := Nat.lt_size_self s.2.1
            rw [encNat_apply, Nat.size_eq_bits_len, pow_add]
            have : 1 ≤ 2 ^ s.2.1.size := Nat.one_le_two_pow
            nlinarith
          have hlen := length_encNat_le_of_lt_two_pow hlt
          omega
        · exact (encNat_le_of_le (Nat.mod_lt _ (Nat.pos_of_ne_zero h0)).le).trans (by omega)
      omega⟩
  have hstep : ComputableInSpace step encS encS (fun s => (encS s).length) :=
    budget_prod h1 (budget_prod (budget_natSucc h2)
      (budget_natMod (budget_natMul (budget_natMod (budget_natMul h3 hnum) h1) hinv) h1))
  have hB : (fun x => 6 * ((encNat (p x)).length + (encNat (j x)).length) + 20) ≼ Bs := by
    obtain ⟨c, hc⟩ := hB0
    exact ⟨6 * c + 20, fun x => by have := hc x; dsimp only; nlinarith⟩
  have hiter : ComputableInSpace (fun x => step^[j x] (p x, 0, 1 % p x)) encIn encS Bs :=
    budget_iterate hj (budget_prod hp (budget_prod (budget_const 0)
      (budget_natMod (budget_const 1) hp))) hstep
      (fun x k hk => by
        obtain ⟨h1', h2', h3', h4'⟩ := binomHalfStep_iter (p x) k
        dsimp only [step] at *
        simp only [encS, length_encPair]
        rw [h1', h2']
        have hk_le := encNat_le_of_le hk
        have hb_le : (encNat (step^[k] (p x, 0, 1 % p x)).2.2).length ≤ (encNat (p x)).length + 4 :=
          by
            by_cases hp0 : p x = 0
            · have hle1 : (step^[k] (p x, 0, 1 % p x)).2.2 ≤ 1 := h3' hp0
              have h1len : (encNat 1).length = 1 := by decide
              exact (encNat_le_of_le hle1).trans (by omega)
            · exact (encNat_le_of_le (h4' hp0).le).trans (by omega)
        dsimp only [step] at hb_le
        omega) hB
  exact budget_comp_linear (g := fun s : ℕ × ℕ × ℕ => s.2.2) h3 hiter

end SpaceArith

/-! ### 2. Modular Layered Threshold Block Calculus (`LayeredBlock`) -/

section LayeredBlock

/-- A fixed-width `W` layered threshold block of depth `depth` mapping `Fin W → Bool` to
`Fin W → Bool`. -/
structure LayeredBlock (W : ℕ) where
  /-- Number of threshold layers in the block. -/
  depth : ℕ
  /-- Nonnegative integer wire weight from `src` to `dst` at layer `ℓ`. -/
  wireWeight : Fin depth → Fin W → Fin W → ℕ
  /-- Threshold value of gate `dst` at layer `ℓ`. -/
  thresh : Fin depth → Fin W → ℕ
  /-- Whether gate `dst` at layer `ℓ` outputs the negated threshold test. -/
  neg : Fin depth → Fin W → Bool
  /-- Uniform upper bound on the total incoming wire weight per gate. -/
  fanInBound : ℕ
  fanIn_le : ∀ ℓ dst, ∑ src : Fin W, wireWeight ℓ dst src ≤ fanInBound

namespace LayeredBlock

/-- Value of wire `r` at layer `ℓ` of block `B` starting from layer-0 wire vector `x`. -/
@[expose] def evalLayer {W : ℕ} (B : LayeredBlock W) (x : Fin W → Bool) :
    ℕ → Fin W → Bool
  | 0, r => x r
  | ℓ + 1, r =>
    if h : ℓ < B.depth then
      xor (B.neg ⟨ℓ, h⟩ r)
        (decide (B.thresh ⟨ℓ, h⟩ r ≤
          ∑ src : Fin W, B.wireWeight ⟨ℓ, h⟩ r src * (B.evalLayer x ℓ src).toNat))
    else false

/-- Final output vector at layer `B.depth`. -/
@[expose] def eval {W : ℕ} (B : LayeredBlock W) (x : Fin W → Bool) : Fin W → Bool :=
  B.evalLayer x B.depth

theorem evalLayer_zero {W : ℕ} (B : LayeredBlock W) (x : Fin W → Bool) :
    B.evalLayer x 0 = x := rfl

theorem evalLayer_succ {W : ℕ} (B : LayeredBlock W) (x : Fin W → Bool) {k : ℕ}
    (hk : k < B.depth) (r : Fin W) :
    B.evalLayer x (k + 1) r =
      xor (B.neg ⟨k, hk⟩ r)
        (decide (B.thresh ⟨k, hk⟩ r ≤
          ∑ src : Fin W, B.wireWeight ⟨k, hk⟩ r src * (B.evalLayer x k src).toNat)) := by
  simp [evalLayer, hk]

theorem evalLayer_succ_of_ge {W : ℕ} (B : LayeredBlock W) (x : Fin W → Bool) {k : ℕ}
    (hk : ¬ k < B.depth) (r : Fin W) :
    B.evalLayer x (k + 1) r = false := by
  simp [evalLayer, hk]

/-- Single-layer block from explicit `(wireWeight, thresh, neg)` functions. -/
@[expose] def oneLayer {W : ℕ} (ww : Fin W → Fin W → ℕ) (th : Fin W → ℕ) (ng : Fin W → Bool)
    (fb : ℕ) (hfb : ∀ dst, ∑ src : Fin W, ww dst src ≤ fb) : LayeredBlock W where
  depth := 1
  wireWeight := fun _ => ww
  thresh := fun _ => th
  neg := fun _ => ng
  fanInBound := fb
  fanIn_le := fun _ => hfb

@[simp]
theorem oneLayer_depth {W : ℕ} (ww : Fin W → Fin W → ℕ) (th : Fin W → ℕ) (ng : Fin W → Bool)
    (fb : ℕ) (hfb : ∀ dst, ∑ src : Fin W, ww dst src ≤ fb) :
    (oneLayer ww th ng fb hfb).depth = 1 := rfl

theorem eval_oneLayer {W : ℕ} (ww : Fin W → Fin W → ℕ) (th : Fin W → ℕ) (ng : Fin W → Bool)
    (fb : ℕ) (hfb : ∀ dst, ∑ src : Fin W, ww dst src ≤ fb) (x : Fin W → Bool) (r : Fin W) :
    (oneLayer ww th ng fb hfb).eval x r =
      xor (ng r) (decide (th r ≤ ∑ src : Fin W, ww r src * (x src).toNat)) := by
  change (oneLayer ww th ng fb hfb).evalLayer x 1 r = _
  rw [evalLayer_succ _ _ Nat.zero_lt_one]
  rfl

/-- Sequential composition of two width-`W` blocks (`B₁` followed by `B₂`). -/
@[expose] def seq {W : ℕ} (B₁ B₂ : LayeredBlock W) : LayeredBlock W where
  depth := B₁.depth + B₂.depth
  wireWeight ℓ dst src :=
    if h : ℓ.val < B₁.depth then B₁.wireWeight ⟨ℓ.val, h⟩ dst src
    else B₂.wireWeight ⟨ℓ.val - B₁.depth, by omega⟩ dst src
  thresh ℓ dst :=
    if h : ℓ.val < B₁.depth then B₁.thresh ⟨ℓ.val, h⟩ dst
    else B₂.thresh ⟨ℓ.val - B₁.depth, by omega⟩ dst
  neg ℓ dst :=
    if h : ℓ.val < B₁.depth then B₁.neg ⟨ℓ.val, h⟩ dst
    else B₂.neg ⟨ℓ.val - B₁.depth, by omega⟩ dst
  fanInBound := max B₁.fanInBound B₂.fanInBound
  fanIn_le ℓ dst := by
    by_cases h : ℓ.val < B₁.depth
    · simp only [h, ↓reduceDIte]
      exact (B₁.fanIn_le ⟨ℓ.val, h⟩ dst).trans (le_max_left _ _)
    · simp only [h, ↓reduceDIte]
      exact (B₂.fanIn_le ⟨ℓ.val - B₁.depth, by omega⟩ dst).trans (le_max_right _ _)

theorem evalLayer_seq_le {W : ℕ} (B₁ B₂ : LayeredBlock W) (x : Fin W → Bool) :
    ∀ k ≤ B₁.depth, (B₁.seq B₂).evalLayer x k = B₁.evalLayer x k
  | 0, _ => rfl
  | k + 1, hk => by
    funext r
    have hlt : k < B₁.depth := by omega
    have hlt2 : k < (B₁.seq B₂).depth := by dsimp [seq]; omega
    rw [evalLayer_succ (B₁.seq B₂) x hlt2 r, evalLayer_succ B₁ x hlt r,
      evalLayer_seq_le B₁ B₂ x k (by omega)]
    simp [seq, hlt]

theorem evalLayer_seq_add {W : ℕ} (B₁ B₂ : LayeredBlock W) (x : Fin W → Bool) :
    ∀ k ≤ B₂.depth, (B₁.seq B₂).evalLayer x (B₁.depth + k) = B₂.evalLayer (B₁.eval x) k
  | 0, _ => by
    rw [add_zero, evalLayer_zero]
    exact evalLayer_seq_le B₁ B₂ x B₁.depth le_rfl
  | k + 1, hk => by
    funext r
    have hlt : k < B₂.depth := by omega
    have hlt2 : B₁.depth + k < (B₁.seq B₂).depth := by dsimp [seq]; omega
    have hnot : ¬ B₁.depth + k < B₁.depth := by omega
    rw [show B₁.depth + (k + 1) = (B₁.depth + k) + 1 by omega,
      evalLayer_succ (B₁.seq B₂) x hlt2 r, evalLayer_succ B₂ (B₁.eval x) hlt r,
      evalLayer_seq_add B₁ B₂ x k (by omega)]
    have hsub : B₁.depth + k - B₁.depth = k := by omega
    simp [seq, hnot, hsub]

theorem eval_seq {W : ℕ} (B₁ B₂ : LayeredBlock W) (x : Fin W → Bool) :
    (B₁.seq B₂).eval x = B₂.eval (B₁.eval x) :=
  evalLayer_seq_add B₁ B₂ x B₂.depth le_rfl

/-- `k`-fold iteration of a width-`W` block `B`. -/
@[expose] def iter {W : ℕ} (B : LayeredBlock W) (k : ℕ) : LayeredBlock W where
  depth := k * B.depth
  wireWeight ℓ dst src :=
    if h : 0 < B.depth then B.wireWeight ⟨ℓ.val % B.depth, Nat.mod_lt _ h⟩ dst src else 0
  thresh ℓ dst :=
    if h : 0 < B.depth then B.thresh ⟨ℓ.val % B.depth, Nat.mod_lt _ h⟩ dst else 0
  neg ℓ dst :=
    if h : 0 < B.depth then B.neg ⟨ℓ.val % B.depth, Nat.mod_lt _ h⟩ dst else false
  fanInBound := B.fanInBound
  fanIn_le ℓ dst := by
    by_cases h : 0 < B.depth
    · simp only [h, ↓reduceDIte]; exact B.fanIn_le _ dst
    · simp [h]

theorem evalLayer_iter_add {W : ℕ} (B : LayeredBlock W) (k : ℕ) (x : Fin W → Bool) :
    ∀ t ≤ k, ∀ m ≤ B.depth, t * B.depth + m ≤ k * B.depth →
      (B.iter k).evalLayer x (t * B.depth + m) = B.evalLayer (B.eval^[t] x) m := by
  intro t
  induction t with
  | zero =>
    intro _ m hm _
    induction m with
    | zero => simp [evalLayer]
    | succ m ihm =>
      funext r
      have hpos : 0 < B.depth := by omega
      have hlt : m < B.depth := by omega
      have hlt2 : m < (B.iter k).depth := by
        dsimp [iter]
        have hkpos : 1 ≤ k := by
          by_contra hk0
          have : k = 0 := by omega
          subst this; omega
        have : B.depth ≤ k * B.depth := Nat.le_mul_of_pos_left _ (by omega)
        omega
      rw [zero_mul, zero_add] at *
      rw [evalLayer_succ (B.iter k) x hlt2 r, evalLayer_succ B (B.eval^[0] x) hlt r,
        ihm (by omega) (by omega)]
      have hmod : m % B.depth = m := Nat.mod_eq_of_lt hlt
      simp only [iter, hpos, ↓reduceDIte, hmod]
  | succ t iht =>
    intro ht m hm hle
    induction m with
    | zero =>
      rw [add_zero, show (t + 1) * B.depth = t * B.depth + B.depth by ring,
        iht (by omega) B.depth le_rfl (by nlinarith), Function.iterate_succ_apply']
      rfl
    | succ m ihm =>
      funext r
      have hpos : 0 < B.depth := by omega
      have hlt : m < B.depth := by omega
      have hlt2 : (t + 1) * B.depth + m < (B.iter k).depth := by dsimp [iter]; omega
      rw [show (t + 1) * B.depth + (m + 1) = ((t + 1) * B.depth + m) + 1 by omega,
        evalLayer_succ (B.iter k) x hlt2 r, evalLayer_succ B (B.eval^[t + 1] x) hlt r,
        ihm (by omega) (by omega)]
      have hmod : ((t + 1) * B.depth + m) % B.depth = m := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt]
      simp only [iter, hpos, ↓reduceDIte, hmod]

theorem eval_iter {W : ℕ} (B : LayeredBlock W) (k : ℕ) (x : Fin W → Bool) :
    (B.iter k).eval x = B.eval^[k] x := by
  have h := evalLayer_iter_add B k x k le_rfl 0 (Nat.zero_le _) (by omega)
  simpa [eval, iter, evalLayer] using h

/-- Pad a block `B : LayeredBlock W` to width `W' ≥ W` by passing wires `≥ W` through unchanged. -/
@[expose] def padRight {W W' : ℕ} (B : LayeredBlock W) (hW : W ≤ W') : LayeredBlock W' where
  depth := B.depth
  wireWeight ℓ dst src :=
    if hd : dst.val < W then
      if hs : src.val < W then B.wireWeight ℓ ⟨dst.val, hd⟩ ⟨src.val, hs⟩ else 0
    else if src = dst then 1 else 0
  thresh ℓ dst := if hd : dst.val < W then B.thresh ℓ ⟨dst.val, hd⟩ else 1
  neg ℓ dst := if hd : dst.val < W then B.neg ℓ ⟨dst.val, hd⟩ else false
  fanInBound := max B.fanInBound 1
  fanIn_le ℓ dst := by
    by_cases hd : dst.val < W
    · simp only [hd, ↓reduceDIte]
      have hsum : (∑ src : Fin W', if hs : src.val < W then
            B.wireWeight ℓ ⟨dst.val, hd⟩ ⟨src.val, hs⟩ else 0) =
          ∑ src : Fin W, B.wireWeight ℓ ⟨dst.val, hd⟩ src := by
        refine Finset.sum_bij_ne_zero (fun (src : Fin W') _ hnz => ⟨src.val, by
            by_contra h; exact hnz (by simp [h])⟩)
          (fun _ _ _ => Finset.mem_univ _)
          (fun a _ _ b _ _ h => Fin.ext (by
            have hv := congrArg Fin.val h; exact hv))
          (fun b _ hnz => ⟨⟨b.val, lt_of_lt_of_le b.isLt hW⟩, Finset.mem_univ _,
            by simp [b.isLt, hnz], Fin.ext rfl⟩)
          (fun a _ hnz => by
            have ha : a.val < W := by by_contra h; exact hnz (by simp [h])
            simp [ha])
      rw [hsum]
      exact (B.fanIn_le ℓ ⟨dst.val, hd⟩).trans (le_max_left _ _)
    · simp only [hd, ↓reduceDIte, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact le_max_right _ _

theorem evalLayer_padRight {W W' : ℕ} (B : LayeredBlock W) (hW : W ≤ W') (x : Fin W' → Bool) :
    ∀ k ≤ B.depth, ∀ r : Fin W',
      (B.padRight hW).evalLayer x k r =
        if hr : r.val < W then B.evalLayer (fun i => x ⟨i.val, lt_of_lt_of_le i.isLt hW⟩) k
          ⟨r.val, hr⟩
        else x r
  | 0, _, r => by by_cases hr : r.val < W <;> simp [evalLayer, hr]
  | k + 1, hk, r => by
    have hlt : k < B.depth := by omega
    have hlt2 : k < (B.padRight hW).depth := hlt
    have hih := evalLayer_padRight B hW x k (by omega)
    rw [evalLayer_succ (B.padRight hW) x hlt2 r]
    simp_rw [hih]
    by_cases hr : r.val < W
    · simp only [hr, ↓reduceDIte]
      rw [evalLayer_succ B _ hlt ⟨r.val, hr⟩]
      dsimp only [padRight]
      simp only [hr, ↓reduceDIte]
      have hsum : (∑ src : Fin W',
          (if hs : src.val < W then B.wireWeight ⟨k, hlt⟩ ⟨r.val, hr⟩ ⟨src.val, hs⟩ else 0) *
          (if hs : src.val < W then
            B.evalLayer (fun i => x ⟨i.val, lt_of_lt_of_le i.isLt hW⟩) k ⟨src.val, hs⟩
           else x src).toNat) =
          ∑ src : Fin W, B.wireWeight ⟨k, hlt⟩ ⟨r.val, hr⟩ src *
            (B.evalLayer (fun i => x ⟨i.val, lt_of_lt_of_le i.isLt hW⟩) k src).toNat := by
        refine Finset.sum_bij_ne_zero
          (fun (src : Fin W') _ hnz => ⟨src.val, by by_contra h; simp [h] at hnz⟩)
          (fun _ _ _ => Finset.mem_univ _)
          (fun a _ _ b _ _ h => Fin.ext (by
            have hv : a.val = b.val := congrArg (fun t : Fin W => t.val) h
            exact hv))
          (fun b _ hnz => ⟨⟨b.val, lt_of_lt_of_le b.isLt hW⟩, Finset.mem_univ _,
            by simpa [b.isLt] using hnz, Fin.ext rfl⟩)
          (fun a _ hnz => by
            have ha : a.val < W := by by_contra h; simp [h] at hnz
            simp [ha])
      rw [hsum]
    · simp only [hr, ↓reduceDIte]
      dsimp only [padRight]
      simp only [hr, ↓reduceDIte, Bool.false_xor]
      rw [Finset.sum_eq_single r]
      · simp only [↓reduceIte, hr, ↓reduceDIte, one_mul]
        cases x r <;> rfl
      · intro s _ hs; simp [hs]
      · intro h; exact absurd (Finset.mem_univ r) h

theorem eval_padRight {W W' : ℕ} (B : LayeredBlock W) (hW : W ≤ W') (x : Fin W' → Bool)
    (r : Fin W') :
    (B.padRight hW).eval x r =
      if hr : r.val < W then B.eval (fun i => x ⟨i.val, lt_of_lt_of_le i.isLt hW⟩) ⟨r.val, hr⟩
      else x r :=
  evalLayer_padRight B hW x B.depth le_rfl r

/-- Shift a width-`W` block by wire offset `off`, preserving wires `< off` unchanged. -/
@[expose] def shift {W : ℕ} (off : ℕ) (B : LayeredBlock W) : LayeredBlock (off + W) where
  depth := B.depth
  wireWeight ℓ dst src :=
    if hd : dst.val < off then if src = dst then 1 else 0
    else if hs : src.val < off then 0
    else B.wireWeight ℓ ⟨dst.val - off, by omega⟩ ⟨src.val - off, by omega⟩
  thresh ℓ dst := if hd : dst.val < off then 1 else B.thresh ℓ ⟨dst.val - off, by omega⟩
  neg ℓ dst := if hd : dst.val < off then false else B.neg ℓ ⟨dst.val - off, by omega⟩
  fanInBound := max B.fanInBound 1
  fanIn_le ℓ dst := by
    by_cases hd : dst.val < off
    · simp only [hd, ↓reduceDIte, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact le_max_right _ _
    · simp only [hd, ↓reduceDIte]
      have hsum : (∑ src : Fin (off + W), if hs : src.val < off then 0 else
            B.wireWeight ℓ ⟨dst.val - off, by omega⟩ ⟨src.val - off, by omega⟩) =
          ∑ src : Fin W, B.wireWeight ℓ ⟨dst.val - off, by omega⟩ src := by
        refine Finset.sum_bij_ne_zero (fun (src : Fin (off + W)) _ hnz => ⟨src.val - off, by
            have : ¬ src.val < off := fun h => hnz (by simp [h])
            omega⟩)
          (fun _ _ _ => Finset.mem_univ _)
          (fun a _ hna b _ hnb h => by
            have ha : ¬ a.val < off := fun hc => hna (by simp [hc])
            have hb : ¬ b.val < off := fun hc => hnb (by simp [hc])
            have hv := congrArg Fin.val h; dsimp only at hv
            exact Fin.ext (by omega))
          (fun b _ hnz => ⟨⟨off + b.val, by omega⟩, Finset.mem_univ _,
            by simp [show ¬ off + b.val < off by omega, hnz], Fin.ext (by dsimp; omega)⟩)
          (fun a _ hnz => by
            have ha : ¬ a.val < off := fun hc => hnz (by simp [hc])
            simp [ha])
      rw [hsum]
      exact (B.fanIn_le ℓ ⟨dst.val - off, by omega⟩).trans (le_max_left _ _)

theorem evalLayer_shift {W : ℕ} (off : ℕ) (B : LayeredBlock W) (x : Fin (off + W) → Bool) :
    ∀ k ≤ B.depth, ∀ r : Fin (off + W),
      (B.shift off).evalLayer x k r =
        if hr : r.val < off then x r
        else B.evalLayer (fun i => x ⟨off + i.val, by omega⟩) k ⟨r.val - off, by omega⟩
  | 0, _, r => by
    by_cases hr : r.val < off
    · simp [evalLayer, hr]
    · simp only [evalLayer, hr, ↓reduceDIte]
      exact congrArg x (Fin.ext (by dsimp; omega))
  | k + 1, hk, r => by
    have hlt : k < B.depth := by omega
    have hlt2 : k < (B.shift off).depth := hlt
    have hih := evalLayer_shift off B x k (by omega)
    rw [evalLayer_succ (B.shift off) x hlt2 r]
    simp_rw [hih]
    by_cases hr : r.val < off
    · simp only [hr, ↓reduceDIte]
      dsimp only [shift]
      simp only [hr, ↓reduceDIte, Bool.false_xor]
      rw [Finset.sum_eq_single r]
      · simp only [↓reduceIte, hr, ↓reduceDIte, one_mul]
        cases x r <;> rfl
      · intro s _ hs; simp [hs]
      · intro h; exact absurd (Finset.mem_univ r) h
    · simp only [hr, ↓reduceDIte]
      rw [evalLayer_succ B _ hlt ⟨r.val - off, by omega⟩]
      dsimp only [shift]
      simp only [hr, ↓reduceDIte]
      have hsum : (∑ src : Fin (off + W),
          (if hs : src.val < off then 0
           else B.wireWeight ⟨k, hlt⟩ ⟨r.val - off, by omega⟩ ⟨src.val - off, by omega⟩) *
          (if hs : src.val < off then x src
           else B.evalLayer (fun i => x ⟨off + i.val, by omega⟩) k
             ⟨src.val - off, by omega⟩).toNat) =
          ∑ src : Fin W, B.wireWeight ⟨k, hlt⟩ ⟨r.val - off, by omega⟩ src *
            (B.evalLayer (fun i => x ⟨off + i.val, by omega⟩) k src).toNat := by
        refine Finset.sum_bij_ne_zero
          (fun (src : Fin (off + W)) _ hnz => ⟨src.val - off, by
            have : ¬ src.val < off := fun h => by simp [h] at hnz
            omega⟩)
          (fun _ _ _ => Finset.mem_univ _)
          (fun a _ hna b _ hnb h => by
            have ha : ¬ a.val < off := fun hc => by simp [hc] at hna
            have hb : ¬ b.val < off := fun hc => by simp [hc] at hnb
            have hv := congrArg Fin.val h; dsimp only at hv
            exact Fin.ext (by omega))
          (fun b _ hnz => ⟨⟨off + b.val, by omega⟩, Finset.mem_univ _,
            by simpa [show ¬ off + b.val < off by omega] using hnz,
            Fin.ext (by dsimp; omega)⟩)
          (fun a _ hnz => by
            have ha : ¬ a.val < off := fun hc => by simp [hc] at hnz
            simp [ha])
      rw [hsum]

theorem eval_shift {W : ℕ} (off : ℕ) (B : LayeredBlock W) (x : Fin (off + W) → Bool)
    (r : Fin (off + W)) :
    (B.shift off).eval x r =
      if hr : r.val < off then x r
      else B.eval (fun i => x ⟨off + i.val, by omega⟩) ⟨r.val - off, by omega⟩ :=
  evalLayer_shift off B x B.depth le_rfl r

theorem div_lt_of_lt_mul_right {a K W : ℕ} (ha : a < K * W) : a / W < K :=
  Nat.div_lt_of_lt_mul (mul_comm K W ▸ ha)

theorem mul_add_lt_mul {q r K W : ℕ} (hq : q < K) (hr : r < W) : q * W + r < K * W := by
  have h1 : (q + 1) * W ≤ K * W := Nat.mul_le_mul_right W hq
  rw [Nat.add_mul, one_mul] at h1
  omega

/-- `K` parallel disjoint blocks of uniform depth `D` and width `W`, laid out contiguously on
`K * W` wires (`wire (q, r) = q * W + r`). -/
@[expose] def parRep {K W D : ℕ} (B : Fin K → LayeredBlock W) (hD : ∀ q, (B q).depth = D)
    (fb : ℕ) (hfb : ∀ q, (B q).fanInBound ≤ fb) : LayeredBlock (K * W) where
  depth := D
  wireWeight ℓ dst src :=
    if hW : 0 < W then
      if dst.val / W = src.val / W then
        (B ⟨dst.val / W, div_lt_of_lt_mul_right dst.isLt⟩).wireWeight
          ⟨ℓ.val, by rw [hD]; exact ℓ.isLt⟩
          ⟨dst.val % W, Nat.mod_lt _ hW⟩ ⟨src.val % W, Nat.mod_lt _ hW⟩
      else 0
    else 0
  thresh ℓ dst :=
    if hW : 0 < W then
      (B ⟨dst.val / W, div_lt_of_lt_mul_right dst.isLt⟩).thresh
        ⟨ℓ.val, by rw [hD]; exact ℓ.isLt⟩ ⟨dst.val % W, Nat.mod_lt _ hW⟩
    else 0
  neg ℓ dst :=
    if hW : 0 < W then
      (B ⟨dst.val / W, div_lt_of_lt_mul_right dst.isLt⟩).neg
        ⟨ℓ.val, by rw [hD]; exact ℓ.isLt⟩ ⟨dst.val % W, Nat.mod_lt _ hW⟩
    else false
  fanInBound := fb
  fanIn_le ℓ dst := by
    by_cases hW : 0 < W
    · simp only [hW, ↓reduceDIte]
      let q : Fin K := ⟨dst.val / W, div_lt_of_lt_mul_right dst.isLt⟩
      have hsum : (∑ src : Fin (K * W), if dst.val / W = src.val / W then
            (B q).wireWeight ⟨ℓ.val, by rw [hD]; exact ℓ.isLt⟩
              ⟨dst.val % W, Nat.mod_lt _ hW⟩ ⟨src.val % W, Nat.mod_lt _ hW⟩ else 0) =
          ∑ r : Fin W, (B q).wireWeight ⟨ℓ.val, by rw [hD]; exact ℓ.isLt⟩
            ⟨dst.val % W, Nat.mod_lt _ hW⟩ r := by
        refine Finset.sum_bij_ne_zero
          (fun (src : Fin (K * W)) _ _ => ⟨src.val % W, Nat.mod_lt _ hW⟩)
          (fun _ _ _ => Finset.mem_univ _)
          (fun a _ hna b _ hnb h => by
            have ha : dst.val / W = a.val / W := by by_contra hc; exact hna (by simp [hc])
            have hb : dst.val / W = b.val / W := by by_contra hc; exact hnb (by simp [hc])
            have hmod : a.val % W = b.val % W := congrArg Fin.val h
            have hda := Nat.div_add_mod a.val W
            have hdb := Nat.div_add_mod b.val W
            have hdiv_eq : a.val / W = b.val / W := ha.symm.trans hb
            exact Fin.ext (by rw [← hda, ← hdb, hdiv_eq, hmod]))
          (fun r _ hnz => by
            refine ⟨⟨q.val * W + r.val, mul_add_lt_mul q.isLt r.isLt⟩, Finset.mem_univ _, ?_, ?_⟩
            · have hdiv : (q.val * W + r.val) / W = q.val := mul_add_div_right hW r.isLt
              have hmod : (q.val * W + r.val) % W = r.val := mul_add_mod_right r.isLt
              have hqeq : dst.val / W = (q.val * W + r.val) / W := by rw [hdiv]
              simpa [hqeq, hmod] using hnz
            · exact Fin.ext (mul_add_mod_right r.isLt))
          (fun a _ hnz => by
            have ha : dst.val / W = a.val / W := by by_contra hc; exact hnz (by simp [hc])
            simp [ha])
      rw [hsum]
      exact ((B q).fanIn_le _ _).trans (hfb q)
    · simp [hW]

theorem evalLayer_parRep {K W D : ℕ} (B : Fin K → LayeredBlock W) (hD : ∀ q, (B q).depth = D)
    (fb : ℕ) (hfb : ∀ q, (B q).fanInBound ≤ fb) (x : Fin (K * W) → Bool) :
    ∀ k ≤ D, ∀ (q : Fin K) (r : Fin W),
      (parRep B hD fb hfb).evalLayer x k ⟨q.val * W + r.val, mul_add_lt_mul q.isLt r.isLt⟩ =
        (B q).evalLayer (fun i => x ⟨q.val * W + i.val, mul_add_lt_mul q.isLt i.isLt⟩) k r
  | 0, _, q, r => rfl
  | k + 1, hk, q, r => by
    have hW : 0 < W := Nat.pos_of_ne_zero fun h0 => by have := r.isLt; omega
    have hlt : k < D := by omega
    have hltq : k < (B q).depth := by rw [hD]; exact hlt
    have hdiv : (q.val * W + r.val) / W = q.val := mul_add_div_right hW r.isLt
    have hmod : (q.val * W + r.val) % W = r.val := mul_add_mod_right r.isLt
    have hih := evalLayer_parRep B hD fb hfb x k (by omega)
    rw [evalLayer_succ (parRep B hD fb hfb) x hlt, evalLayer_succ (B q) _ hltq r]
    have hih_src : ∀ src : Fin (K * W), (parRep B hD fb hfb).evalLayer x k src =
        (B ⟨src.val / W, div_lt_of_lt_mul_right src.isLt⟩).evalLayer
          (fun i => x ⟨src.val / W * W + i.val,
            mul_add_lt_mul (div_lt_of_lt_mul_right src.isLt) i.isLt⟩)
          k ⟨src.val % W, Nat.mod_lt _ hW⟩ := fun src => by
      have hsrc : src = ⟨src.val / W * W + src.val % W,
          mul_add_lt_mul (div_lt_of_lt_mul_right src.isLt) (Nat.mod_lt _ hW)⟩ :=
        Fin.ext (by dsimp; rw [mul_comm (src.val / W) W, Nat.div_add_mod])
      conv_lhs => rw [hsrc]
      exact hih ⟨src.val / W, div_lt_of_lt_mul_right src.isLt⟩ ⟨src.val % W, Nat.mod_lt _ hW⟩
    simp_rw [hih_src]
    dsimp only [parRep]
    simp only [hW, ↓reduceDIte, hdiv, hmod]
    have hsum : (∑ src : Fin (K * W),
        (if q.val = src.val / W then
          (B q).wireWeight ⟨k, hltq⟩ r ⟨src.val % W, Nat.mod_lt _ hW⟩
         else 0) *
        ((B ⟨src.val / W, div_lt_of_lt_mul_right src.isLt⟩).evalLayer
          (fun i => x ⟨src.val / W * W + i.val,
            mul_add_lt_mul (div_lt_of_lt_mul_right src.isLt) i.isLt⟩)
          k ⟨src.val % W, Nat.mod_lt _ hW⟩).toNat) =
        ∑ s : Fin W, (B q).wireWeight ⟨k, hltq⟩ r s *
          ((B q).evalLayer (fun i => x ⟨q.val * W + i.val, mul_add_lt_mul q.isLt i.isLt⟩)
            k s).toNat := by
      refine Finset.sum_bij_ne_zero
        (fun (src : Fin (K * W)) _ _ => ⟨src.val % W, Nat.mod_lt _ hW⟩)
        (fun _ _ _ => Finset.mem_univ _)
        (fun a _ hna b _ hnb h => by
          have ha : q.val = a.val / W := by by_contra hc; simp [hc] at hna
          have hb : q.val = b.val / W := by by_contra hc; simp [hc] at hnb
          have hmod' : a.val % W = b.val % W := congrArg (fun t : Fin W => t.val) h
          have hda := Nat.div_add_mod a.val W
          have hdb := Nat.div_add_mod b.val W
          have hdiv_eq : a.val / W = b.val / W := ha.symm.trans hb
          exact Fin.ext (by rw [← hda, ← hdb, hdiv_eq, hmod']))
        (fun s _ hnz => by
          refine ⟨⟨q.val * W + s.val, mul_add_lt_mul q.isLt s.isLt⟩, Finset.mem_univ _, ?_,
            Fin.ext (mul_add_mod_right s.isLt)⟩
          have hdiv_s : (q.val * W + s.val) / W = q.val := mul_add_div_right hW s.isLt
          have hmod_s : (q.val * W + s.val) % W = s.val := mul_add_mod_right s.isLt
          simpa only [hdiv_s, hmod_s, ↓reduceIte] using hnz)
        (fun a _ hnz => by
          have ha : q.val = a.val / W := by by_contra hc; simp [hc] at hnz
          have haq : a.val / W = q.val := ha.symm
          simp only [haq, ↓reduceIte])
    have hq_eq : (⟨(q.val * W + r.val) / W,
        div_lt_of_lt_mul_right (mul_add_lt_mul q.isLt r.isLt)⟩ : Fin K) = q := Fin.ext hdiv
    have hclose : ∀ q' : Fin K, q' = q →
        ((B q').neg ⟨k, by rw [hD]; exact hlt⟩ r ^^
          decide ((B q').thresh ⟨k, by rw [hD]; exact hlt⟩ r ≤
            ∑ src : Fin (K * W),
              (if q.val = src.val / W then
                (B q').wireWeight ⟨k, by rw [hD]; exact hlt⟩ r ⟨src.val % W, Nat.mod_lt _ hW⟩
               else 0) *
              ((B ⟨src.val / W, div_lt_of_lt_mul_right src.isLt⟩).evalLayer
                (fun i => x ⟨src.val / W * W + i.val,
                  mul_add_lt_mul (div_lt_of_lt_mul_right src.isLt) i.isLt⟩)
                k ⟨src.val % W, Nat.mod_lt _ hW⟩).toNat)) =
        ((B q).neg ⟨k, hltq⟩ r ^^
          decide ((B q).thresh ⟨k, hltq⟩ r ≤
            ∑ s : Fin W, (B q).wireWeight ⟨k, hltq⟩ r s *
              ((B q).evalLayer (fun i => x ⟨q.val * W + i.val, mul_add_lt_mul q.isLt i.isLt⟩)
                k s).toNat)) := by
      rintro q' rfl; rw [hsum]
    exact hclose _ hq_eq

theorem eval_parRep {K W D : ℕ} (B : Fin K → LayeredBlock W) (hD : ∀ q, (B q).depth = D)
    (fb : ℕ) (hfb : ∀ q, (B q).fanInBound ≤ fb) (x : Fin (K * W) → Bool)
    (q : Fin K) (r : Fin W) :
    (parRep B hD fb hfb).eval x ⟨q.val * W + r.val, mul_add_lt_mul q.isLt r.isLt⟩ =
      (B q).eval (fun i => x ⟨q.val * W + i.val, mul_add_lt_mul q.isLt i.isLt⟩) r := by
  have h := evalLayer_parRep B hD fb hfb x D le_rfl q r
  simpa [eval, parRep, hD q] using h

/-- Convert a `LayeredBlock W` with designated output wire `out` into a
`LayeredThresholdCircuit n`. -/
@[expose] def toCircuit {W : ℕ} (n : ℕ) (B : LayeredBlock W) (out : Fin W) :
    LayeredThresholdCircuit n where
  depth := B.depth
  width := W
  wireWeight := B.wireWeight
  thresh := B.thresh
  neg := B.neg
  outputGate := out
  fanInBound := B.fanInBound
  fanIn_le := B.fanIn_le

theorem eval_toCircuit {W : ℕ} (n : ℕ) (B : LayeredBlock W) (out : Fin W) (x : Fin n → Bool) :
    (B.toCircuit n out).eval x =
      B.eval (fun r => if h : r.val < n then x ⟨r.val, h⟩ else false) out := by
  let x0 : Fin W → Bool := fun r => if h : r.val < n then x ⟨r.val, h⟩ else false
  have hL : ∀ k (r : Fin W), (B.toCircuit n out).layerVal x k r = B.evalLayer x0 k r := by
    intro k
    induction k with
    | zero => intro r; rfl
    | succ k ih =>
      intro r
      by_cases h : k < B.depth
      · have h1 := LayeredThresholdCircuit.layerVal_succ_eq_gateFn (B.toCircuit n out) x ⟨k, h⟩ r
        rw [h1, evalLayer_succ B x0 h r]
        have hsum : (B.toCircuit n out).gateSum x ⟨k, h⟩ r =
            ∑ src : Fin W, B.wireWeight ⟨k, h⟩ r src * (B.evalLayer x0 k src).toNat :=
          (LayeredThresholdCircuit.gateSum_eq (B.toCircuit n out) x ⟨k, h⟩ r).trans
            (Finset.sum_congr rfl fun src _ => by rw [ih src]; rfl)
        rw [hsum]
        rfl
      · simp only [LayeredThresholdCircuit.layerVal_succ, evalLayer, toCircuit, h, ↓reduceDIte]
  exact hL B.depth out

@[simp]
theorem seq_depth {W : ℕ} (B₁ B₂ : LayeredBlock W) : (B₁.seq B₂).depth = B₁.depth + B₂.depth := rfl

@[simp]
theorem iter_depth {W : ℕ} (B : LayeredBlock W) (k : ℕ) : (B.iter k).depth = k * B.depth := rfl

@[simp]
theorem padRight_depth {W W' : ℕ} (B : LayeredBlock W) (hW : W ≤ W') :
    (B.padRight hW).depth = B.depth := rfl

@[simp]
theorem parRep_depth {K W D : ℕ} (B : Fin K → LayeredBlock W) (hD : ∀ q, (B q).depth = D)
    (fb : ℕ) (hfb : ∀ q, (B q).fanInBound ≤ fb) : (parRep B hD fb hfb).depth = D := rfl

theorem oneLayer_fanInBound {W : ℕ} (ww : Fin W → Fin W → ℕ) (th : Fin W → ℕ) (ng : Fin W → Bool)
    (fb : ℕ) (hfb : ∀ dst, ∑ src : Fin W, ww dst src ≤ fb) :
    (oneLayer ww th ng fb hfb).fanInBound = fb := rfl

theorem oneLayer_wireWeight {W : ℕ} (ww : Fin W → Fin W → ℕ) (th : Fin W → ℕ) (ng : Fin W → Bool)
    (fb : ℕ) (hfb : ∀ dst, ∑ src : Fin W, ww dst src ≤ fb) (ℓ : Fin 1) (dst src : Fin W) :
    (oneLayer ww th ng fb hfb).wireWeight ℓ dst src = ww dst src := rfl

theorem oneLayer_thresh {W : ℕ} (ww : Fin W → Fin W → ℕ) (th : Fin W → ℕ) (ng : Fin W → Bool)
    (fb : ℕ) (hfb : ∀ dst, ∑ src : Fin W, ww dst src ≤ fb) (ℓ : Fin 1) (dst : Fin W) :
    (oneLayer ww th ng fb hfb).thresh ℓ dst = th dst := rfl

theorem oneLayer_neg {W : ℕ} (ww : Fin W → Fin W → ℕ) (th : Fin W → ℕ) (ng : Fin W → Bool)
    (fb : ℕ) (hfb : ∀ dst, ∑ src : Fin W, ww dst src ≤ fb) (ℓ : Fin 1) (dst : Fin W) :
    (oneLayer ww th ng fb hfb).neg ℓ dst = ng dst := rfl

theorem seq_fanInBound {W : ℕ} (B₁ B₂ : LayeredBlock W) :
    (B₁.seq B₂).fanInBound = max B₁.fanInBound B₂.fanInBound := rfl

theorem seq_wireWeight {W : ℕ} (B₁ B₂ : LayeredBlock W) (ℓ : Fin (B₁.seq B₂).depth)
    (dst src : Fin W) :
    (B₁.seq B₂).wireWeight ℓ dst src =
      if h : ℓ.val < B₁.depth then B₁.wireWeight ⟨ℓ.val, h⟩ dst src
      else B₂.wireWeight ⟨ℓ.val - B₁.depth, by have := ℓ.isLt; dsimp only [seq] at this; omega⟩
        dst src := rfl

theorem seq_thresh {W : ℕ} (B₁ B₂ : LayeredBlock W) (ℓ : Fin (B₁.seq B₂).depth) (dst : Fin W) :
    (B₁.seq B₂).thresh ℓ dst =
      if h : ℓ.val < B₁.depth then B₁.thresh ⟨ℓ.val, h⟩ dst
      else B₂.thresh ⟨ℓ.val - B₁.depth, by have := ℓ.isLt; dsimp only [seq] at this; omega⟩ dst :=
  rfl

theorem seq_neg {W : ℕ} (B₁ B₂ : LayeredBlock W) (ℓ : Fin (B₁.seq B₂).depth) (dst : Fin W) :
    (B₁.seq B₂).neg ℓ dst =
      if h : ℓ.val < B₁.depth then B₁.neg ⟨ℓ.val, h⟩ dst
      else B₂.neg ⟨ℓ.val - B₁.depth, by have := ℓ.isLt; dsimp only [seq] at this; omega⟩ dst := rfl

theorem iter_fanInBound {W : ℕ} (B : LayeredBlock W) (k : ℕ) :
    (B.iter k).fanInBound = B.fanInBound := rfl

theorem iter_wireWeight {W : ℕ} (B : LayeredBlock W) (k : ℕ) (ℓ : Fin (B.iter k).depth)
    (dst src : Fin W) :
    (B.iter k).wireWeight ℓ dst src =
      if h : 0 < B.depth then B.wireWeight ⟨ℓ.val % B.depth, Nat.mod_lt _ h⟩ dst src
      else 0 := rfl

theorem iter_thresh {W : ℕ} (B : LayeredBlock W) (k : ℕ) (ℓ : Fin (B.iter k).depth) (dst : Fin W) :
    (B.iter k).thresh ℓ dst =
      if h : 0 < B.depth then B.thresh ⟨ℓ.val % B.depth, Nat.mod_lt _ h⟩ dst else 0 := rfl

theorem iter_neg {W : ℕ} (B : LayeredBlock W) (k : ℕ) (ℓ : Fin (B.iter k).depth) (dst : Fin W) :
    (B.iter k).neg ℓ dst =
      if h : 0 < B.depth then B.neg ⟨ℓ.val % B.depth, Nat.mod_lt _ h⟩ dst else false := rfl

theorem padRight_fanInBound {W W' : ℕ} (B : LayeredBlock W) (hW : W ≤ W') :
    (B.padRight hW).fanInBound = max B.fanInBound 1 := rfl

theorem padRight_wireWeight {W W' : ℕ} (B : LayeredBlock W) (hW : W ≤ W') (ℓ : Fin B.depth)
    (dst src : Fin W') :
    (B.padRight hW).wireWeight ℓ dst src =
      if hd : dst.val < W then
        if hs : src.val < W then B.wireWeight ℓ ⟨dst.val, hd⟩ ⟨src.val, hs⟩ else 0
      else if src = dst then 1 else 0 := rfl

theorem padRight_thresh {W W' : ℕ} (B : LayeredBlock W) (hW : W ≤ W') (ℓ : Fin B.depth)
    (dst : Fin W') :
    (B.padRight hW).thresh ℓ dst =
      if hd : dst.val < W then B.thresh ℓ ⟨dst.val, hd⟩ else 1 := rfl

theorem padRight_neg {W W' : ℕ} (B : LayeredBlock W) (hW : W ≤ W') (ℓ : Fin B.depth)
    (dst : Fin W') :
    (B.padRight hW).neg ℓ dst =
      if hd : dst.val < W then B.neg ℓ ⟨dst.val, hd⟩ else false := rfl

theorem shift_depth {W : ℕ} (off : ℕ) (B : LayeredBlock W) :
    (B.shift off).depth = B.depth := rfl

theorem shift_fanInBound {W : ℕ} (off : ℕ) (B : LayeredBlock W) :
    (B.shift off).fanInBound = max B.fanInBound 1 := rfl

theorem shift_wireWeight {W : ℕ} (off : ℕ) (B : LayeredBlock W) (ℓ : Fin B.depth)
    (dst src : Fin (off + W)) :
    (B.shift off).wireWeight ℓ dst src =
      if hd : dst.val < off then if src = dst then 1 else 0
      else if hs : src.val < off then 0
      else B.wireWeight ℓ ⟨dst.val - off, by omega⟩ ⟨src.val - off, by omega⟩ := rfl

theorem shift_thresh {W : ℕ} (off : ℕ) (B : LayeredBlock W) (ℓ : Fin B.depth)
    (dst : Fin (off + W)) :
    (B.shift off).thresh ℓ dst =
      if hd : dst.val < off then 1 else B.thresh ℓ ⟨dst.val - off, by omega⟩ := rfl

theorem shift_neg {W : ℕ} (off : ℕ) (B : LayeredBlock W) (ℓ : Fin B.depth)
    (dst : Fin (off + W)) :
    (B.shift off).neg ℓ dst =
      if hd : dst.val < off then false else B.neg ℓ ⟨dst.val - off, by omega⟩ := rfl

theorem parRep_fanInBound {K W D : ℕ} (B : Fin K → LayeredBlock W) (hD : ∀ q, (B q).depth = D)
    (fb : ℕ) (hfb : ∀ q, (B q).fanInBound ≤ fb) : (parRep B hD fb hfb).fanInBound = fb := rfl

theorem parRep_wireWeight {K W D : ℕ} (B : Fin K → LayeredBlock W) (hD : ∀ q, (B q).depth = D)
    (fb : ℕ) (hfb : ∀ q, (B q).fanInBound ≤ fb) (ℓ : Fin D) (dst src : Fin (K * W)) :
    (parRep B hD fb hfb).wireWeight ℓ dst src =
      if hW : 0 < W then
        if dst.val / W = src.val / W then
          (B ⟨dst.val / W, div_lt_of_lt_mul_right dst.isLt⟩).wireWeight
            ⟨ℓ.val, by rw [hD]; exact ℓ.isLt⟩
            ⟨dst.val % W, Nat.mod_lt _ hW⟩ ⟨src.val % W, Nat.mod_lt _ hW⟩
        else 0
      else 0 := rfl

theorem parRep_thresh {K W D : ℕ} (B : Fin K → LayeredBlock W) (hD : ∀ q, (B q).depth = D)
    (fb : ℕ) (hfb : ∀ q, (B q).fanInBound ≤ fb) (ℓ : Fin D) (dst : Fin (K * W)) :
    (parRep B hD fb hfb).thresh ℓ dst =
      if hW : 0 < W then
        (B ⟨dst.val / W, div_lt_of_lt_mul_right dst.isLt⟩).thresh
          ⟨ℓ.val, by rw [hD]; exact ℓ.isLt⟩ ⟨dst.val % W, Nat.mod_lt _ hW⟩
      else 0 := rfl

theorem parRep_neg {K W D : ℕ} (B : Fin K → LayeredBlock W) (hD : ∀ q, (B q).depth = D)
    (fb : ℕ) (hfb : ∀ q, (B q).fanInBound ≤ fb) (ℓ : Fin D) (dst : Fin (K * W)) :
    (parRep B hD fb hfb).neg ℓ dst =
      if hW : 0 < W then
        (B ⟨dst.val / W, div_lt_of_lt_mul_right dst.isLt⟩).neg
          ⟨ℓ.val, by rw [hD]; exact ℓ.isLt⟩ ⟨dst.val % W, Nat.mod_lt _ hW⟩
      else false := rfl

end LayeredBlock

end LayeredBlock

end Papers.arxiv_2512_09374
