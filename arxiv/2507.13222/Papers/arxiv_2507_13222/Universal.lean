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

public import Papers.arxiv_2507_13222.Complexity
public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.ShortDesc
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Machine

import CslibFrontier.Computability.Complexity.Classes.Hierarchy.TimePolylog
import CslibFrontier.Computability.Complexity.Classes.NP.Nondeterministic
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Transducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolynomialPadding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ReplayVerdict
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.BitLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Correct
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.WindowedComplexity
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Universal `NTIME(p(n) log p(n), p(n))` Language and Padded Reductions

Constructs the universal language `L* = universalNTIME p` and its deterministic verifier
`V* = universalVerifier p` for any time-constructible growth function `p(n) ≥ n`
(`NP-hardness.tex:118-131`):

* `unframeTail` and `computableInO_unframeTail`: linear-time tail extraction after a framed prefix.
* `universalVerifier` and `universalNTIME`: universal `O(p(n) log p(n))`-time verifier with exact
  certificate length `p(n)`, built on `Turing.MultiTapeTM.Universal.computableInO_universal_nlogn`.
* `universalNTIME_mem_NTIMEWithCert`: `L* ∈ NTIME(p(n) log p(n), p(n))`.
* `exists_padded_reduction_to_universalNTIME`: every `L ∈ NTIME(p(n))` reduces to `L*` via linear
  padding whenever `p` satisfies `∀ k, ∃ c, ∀ n, k * (p n + 1) ≤ p (c * n + c)`.
-/

public section

namespace Papers.arxiv_2507_13222

open Cslib Cslib.Complexity
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.Universal

/-! ### 1. Linear-time tail extraction after a framed prefix -/

/-- Drops the leading `frame u` prefix from `frame u ++ v`, returning `v`. -/
@[expose] def unframeTail : List Bool → List Bool
  | [] => []
  | false :: rest => rest
  | true :: [] => []
  | true :: _ :: rest => unframeTail rest

theorem unframeTail_frame_append (u v : List Bool) :
    unframeTail (frame u ++ v) = v := by
  induction u with
  | nil => rfl
  | cons b u ih => exact ih

theorem length_unframeTail_le (w : List Bool) : (unframeTail w).length ≤ w.length := by
  match w with
  | [] => simp [unframeTail]
  | false :: rest => simp [unframeTail]
  | true :: [] => simp [unframeTail]
  | true :: _ :: rest =>
    simp only [unframeTail, List.length_cons]
    have := length_unframeTail_le rest
    omega

/-- Finite-state transducer computing `unframeTail` in linear time and zero workspace. -/
private def unframeTailT : Transducer Bool (Bool × Bool) where
  q₀ := (false, false)
  step q b :=
    if q.1 then ((true, false), [b])
    else if q.2 then ((false, false), [])
    else if b then ((false, true), [])
    else ((true, false), [])
  final _ := []
  length_step_le q b := by cases q.1 <;> cases q.2 <;> cases b <;> simp
  length_final_le _ := by simp

private theorem run_unframeTailT_done (w : List Bool) :
    unframeTailT.run (true, false) w = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [Transducer.run_cons]
    exact congrArg (b :: ·) ih

private theorem run_unframeTailT (w : List Bool) :
    unframeTailT.run (false, false) w = unframeTail w := by
  match w with
  | [] => rfl
  | false :: rest =>
    rw [Transducer.run_cons]
    exact run_unframeTailT_done rest
  | true :: [] => rfl
  | true :: a :: rest =>
    rw [Transducer.run_cons, Transducer.run_cons]
    exact run_unframeTailT rest

/-- `unframeTail` is computable in linear time `O(|w|)`. -/
theorem computableInO_unframeTail :
    ComputableInO unframeTail encBits encBits (fun w => w.length) (fun w => w.length) := by
  refine ComputableInO.of_bounds
    (unframeTailT.computableInTimeAndSpace fun w => (run_unframeTailT w).symm) 12
    (fun w => by simp only [encBits_apply]; omega)
    (fun _ => Nat.zero_le _)
    (fun w => by simp only [encBits_apply]; have := length_unframeTail_le w; omega)

/-! ### 2. Universal verifier `V*` and language `L*` -/

/-- The universal verifier `V*` for a growth function `p(n) ≥ n` (`NP-hardness.tex:118-124`).
Given `z` of length `N` (parsed as `frame(descBits) ++ frame(x) ++ pad`) and certificate `w`
(parsed as `w' = unframe w`):
1. Checks `shortDesc z` (`2 ^ |unframe z| ≤ N`) and `(descLen d + 3) ^ 6 ≤ p N` where
   `d = decodeDesc (unframe z)`.
2. Simulates `d` on `(encPair encBits encBits (x, unframe w)).map eBit` for
   `tSim = p N / (descLen d + 3) ^ 6` steps via the `O(t log t)` universal machine.
3. Accepts iff the simulation halts with output `[eBit true]`. -/
@[expose] def universalVerifier (p : ℕ → ℕ) (zw : List Bool × List Bool) : Bool :=
  let z := zw.1
  let w := zw.2
  if Diagonal.shortDesc z then
    let d := decodeDesc (unframe z)
    let x := unframe (unframeTail z)
    let D6 := (descLen d + 3) ^ 6
    if decide (D6 ≤ p z.length) then
      let tSim := p z.length / D6
      let res := universal (d, (encPair encBits encBits (x, unframe w)).map eBit, tSim)
      res.2 && decide (res.1 = [eBit true])
    else false
  else false

/-- The universal language `L*` for a growth function `p(n) ≥ n`: inputs `z` for which some
certificate `w` of length `p |z|` is accepted by `universalVerifier p`. -/
@[expose] def universalNTIME (p : ℕ → ℕ) : Set (List Bool) :=
  {z | ∃ w : List Bool, w.length = p z.length ∧ universalVerifier p (z, w) = true}

theorem mem_universalNTIME_iff {p : ℕ → ℕ} {z : List Bool} :
    z ∈ universalNTIME p ↔
      ∃ w : List Bool, w.length = p z.length ∧ universalVerifier p (z, w) = true :=
  Iff.rfl

private def acceptVerdict (r : List ℕ × Bool) : Bool :=
  r.2 && decide (r.1 = [eBit true])

private theorem computableInO_acceptVerdict :
    ComputableInO acceptVerdict eOut encBool
      (fun r => (eOut r).length) (fun r => (eOut r).length) := by
  have hneg := (ComputableInDegree.of_finite (encIn := encBool) (encMid := encBool)
    Bool.not).inO_one.comp_linear Diagonal.computableInO_verdict_linear
  refine hneg.of_enc_eq fun r => ?_
  simp only [Function.comp_apply, Diagonal.verdict, acceptVerdict, Bool.not_not]

private theorem computableInPolyTime_pow6 :
    ComputableInPolyTime (fun d : ℕ => (d + 3) ^ 6) encNat encNat := by
  have h1 : ComputableInPolyTime (fun d : ℕ => d + 3) encNat encNat :=
    ComputableInPolyTime.binary_add' .id' (.const 3)
  have h2 : ComputableInPolyTime (fun d : ℕ => (d + 3) * (d + 3)) encNat encNat :=
    ComputableInPolyTime.binary_mul' h1 h1
  have h3 : ComputableInPolyTime (fun d : ℕ => (d + 3) * (d + 3) * (d + 3)) encNat encNat :=
    ComputableInPolyTime.binary_mul' h2 h1
  have h6 := ComputableInPolyTime.binary_mul' h3 h3
  exact h6.of_enc_eq fun d => congrArg encNat (by ring)

private theorem length_encNat_pow6_le (D : ℕ) :
    (encNat ((D + 3) ^ 6)).length ≤ 6 * ((encNat (D + 3)).length + 1) := by
  rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
  have h1 : D + 3 < 2 ^ (encNat (D + 3)).length := by
    rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.lt_size_self _
  calc (D + 3) ^ 6 < (2 ^ (encNat (D + 3)).length) ^ 6 := Nat.pow_lt_pow_left h1 (by omega)
    _ = 2 ^ ((encNat (D + 3)).length * 6) := (pow_mul ..).symm
    _ ≤ 2 ^ (6 * ((encNat (D + 3)).length + 1)) := Nat.pow_le_pow_right (by decide) (by omega)

/-- **Universal language membership (`NP-hardness.tex:123`)**: for every time-constructible
`p(n) ≥ n`, `universalNTIME p ∈ NTIME(p(n) log p(n), p(n))` with exact certificate length `p(n)`. -/
theorem universalNTIME_mem_NTIMEWithCert {p : ℕ → ℕ} (hp : TimeConstructible p)
    (hge : ∀ n, n ≤ p n) :
    IsBoundedCertVerifier encBits
      (fun n => (p n + 1) * (Nat.log 2 (p n + 1) + 1)) p p
      (universalVerifier p) (universalNTIME p) := by
  obtain ⟨dd, ed, hdec⟩ := exists_computableInDegree_decodeDesc
  obtain ⟨ce, hce⟩ := hdec.2
  obtain ⟨cA, hcA⟩ := PolynomiallyBounded.exists_le_mul_two_pow (p := fun u => (u + 1) ^ dd)
    (by fun_prop)
  have hp_un : ComputableInO (fun z : List Bool => p z.length) encBits encUnary
      (fun z => p z.length + p z.length) (fun z => p z.length + p z.length) :=
    ComputableInO.natToUnary.comp hp.computableInO
  have hz := ComputableInO.fst encBits encBits
  have hw := ComputableInO.snd encBits encBits
  have hshort := Diagonal.computableInO_shortDesc.comp_linear hz
  have hu := ComputableInO.unframe.comp hz
  have hdesc := hdec.inO.comp hu
  have hx := ComputableInO.unframe.comp (computableInO_unframeTail.comp_linear hz)
  have hwu := ComputableInO.unframe.comp hw
  have hxw := hx.prod hwu
  have hsym := Universal.computableInO_map_eBit.comp_linear
    ((ComputableInO.of_eq (f := encPair encBits encBits) (encMid := encBits)
      fun _ => rfl).comp_linear hxw)
  have hp_bin := hp.computableInO.comp hz
  have hdescLen := ComputableInO.lengthNat.comp_linear
    ((ComputableInO.of_eq (f := eDesc) (encMid := encBits) fun _ => rfl).comp_linear hdesc)
  obtain ⟨d6, _, hpow6_deg⟩ := computableInPolyTime_pow6.exists_degree
  obtain ⟨ddiv, _, hdiv_deg⟩ := ComputableInPolyTime.binary_div.exists_degree
  have hD6 := hpow6_deg.inO.comp hdescLen
  have hguard2 := (ComputableInDegree.natLe).inO_one.comp (hD6.prod hp_bin)
  have htSim := hdiv_deg.inO.comp (hp_bin.prod hD6)
  have hU := computableInO_universal_nlogn.comp (hdesc.prod (hsym.prod htSim))
  have hacc := computableInO_acceptVerdict.comp_linear hU
  have hinner := hguard2.ite hacc
    (ComputableInO.const (encIn := encPair encBits encBits) (encMid := encBool) false)
  have hfull := hshort.ite hinner
    (ComputableInO.const (encIn := encPair encBits encBits) (encMid := encBool) false)
  have hfull_eq : ComputableInO (universalVerifier p) (encPair encBits encBits) encBool _ _ :=
    hfull.of_enc_eq fun zw => by
      simp only [Function.comp_apply, universalVerifier, acceptVerdict, descLen]
  obtain ⟨C6, hC6⟩ := exists_pow_length_encNat_le d6
  obtain ⟨Cdiv, hCdiv⟩ := exists_pow_length_encNat_le ddiv
  obtain ⟨Ce, hCe⟩ := PolynomiallyBounded.exists_le_mul_two_pow (p := fun L => (L + 1) ^ ed)
    (by fun_prop)
  let M : ℕ := cA + ce * Ce + C6 + 10 ^ ddiv * (Cdiv + 1) + 10
  let K : ℕ := 200 * M * M
  refine ⟨_, _, _, _, K, 1, hp_un, hfull_eq, fun n => by omega, fun z w hw => ?_, fun _ => Iff.rfl⟩
  simp only [encBits_apply] at hw
  set N := z.length
  set P := p N
  set Y := (P + 1) * (Nat.log 2 (P + 1) + 1)
  have hNP : N ≤ P := hge N
  have hPY : P + 1 ≤ Y := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hM1 : 10 ≤ M := by dsimp only [M]; omega
  have hM2 : M ≤ M * M := Nat.le_mul_of_pos_left M (by omega)
  have hpair_zw : (encPair encBits encBits (z, w)).length = 2 * N + 1 + P := by
    simp only [length_encPair, encBits_apply, hw, N, P]
  have hpair_xw :
      (encPair encBits encBits (unframe (unframeTail z), unframe w)).length ≤ 2 * N + 1 + P := by
    have hx_le : (unframe (unframeTail z)).length ≤ N :=
      (length_unframe_le _).trans (length_unframeTail_le z)
    have hwu_le : (unframe w).length ≤ P := (length_unframe_le w).trans_eq hw
    simp only [length_encPair, encBits_apply]
    omega
  have hMY : M * (P + 1) ≤ M * M * Y := Nat.mul_le_mul hM2 hPY
  have hbase_le : N + (P + P) + (encPair encBits encBits (z, w)).length ≤ 8 * (P + 1) := by
    rw [hpair_zw]; omega
  by_cases hs : Diagonal.shortDesc z = true
  · have h2L : 2 ^ (unframe z).length ≤ N := of_decide_eq_true hs
    have hdec_time : ((unframe z).length + 1) ^ dd ≤ M * (P + 1) := by
      have h1 := (hcA (unframe z).length).trans (Nat.mul_le_mul_left cA (by omega : _ ≤ P + 1))
      exact h1.trans (Nat.mul_le_mul_right _ (by dsimp only [M]; omega))
    have hD_le : descLen (decodeDesc (unframe z)) ≤ ce * Ce * (P + 1) := by
      have h1 := hce (unframe z)
      have h2 := hCe (unframe z).length
      have h3 : 2 ^ (unframe z).length ≤ P + 1 := by omega
      calc descLen (decodeDesc (unframe z)) ≤ ce * ((unframe z).length + 1) ^ ed := h1
        _ ≤ ce * (Ce * 2 ^ (unframe z).length) := Nat.mul_le_mul_left ce h2
        _ = ce * Ce * 2 ^ (unframe z).length := (Nat.mul_assoc ..).symm
        _ ≤ ce * Ce * (P + 1) := Nat.mul_le_mul_left _ h3
    have hD_M : descLen (decodeDesc (unframe z)) ≤ M * (P + 1) :=
      hD_le.trans (Nat.mul_le_mul_right _ (by dsimp only [M]; omega))
    have hD6_time : ((encNat (descLen (decodeDesc (unframe z)))).length + 1) ^ d6 ≤
        M * M * Y := by
      have h1 : ((encNat (descLen (decodeDesc (unframe z)))).length + 1) ^ d6 ≤
          C6 * (descLen (decodeDesc (unframe z)) + 1) := hC6 _
      have h2 : descLen (decodeDesc (unframe z)) + 1 ≤ (ce * Ce + 1) * (P + 1) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      calc _ ≤ C6 * ((ce * Ce + 1) * (P + 1)) := h1.trans (Nat.mul_le_mul_left C6 h2)
        _ ≤ M * (M * Y) := Nat.mul_le_mul (by dsimp only [M]; omega)
            (Nat.mul_le_mul (by dsimp only [M]; omega) hPY)
        _ = M * M * Y := (Nat.mul_assoc ..).symm
    have hlen_D6_le : (encNat ((descLen (decodeDesc (unframe z)) + 3) ^ 6)).length ≤
        6 * ((encNat (ce * Ce * (P + 1) + 3)).length + 1) :=
      (length_encNat_pow6_le _).trans (Nat.mul_le_mul_left 6 (Nat.add_le_add_right
        (length_encNat_mono (by omega)) 1))
    set B := ce * Ce * (P + 1) + P + 3
    have hB_le : B + 1 ≤ M * (P + 1) := by
      have h1 : B + 1 ≤ (ce * Ce + 5) * (P + 1) := by
        dsimp only [B]; rw [Nat.add_mul]; omega
      exact h1.trans (Nat.mul_le_mul_right _ (by dsimp only [M]; omega))
    have hlen_B : (encNat B).length ≤ B := length_encNat_le B
    have hdiv_arg :
        (encPair encNat encNat (P, (descLen (decodeDesc (unframe z)) + 3) ^ 6)).length + 1 ≤
          10 * ((encNat B).length + 1) := by
      have h1 : (encNat P).length ≤ (encNat B).length :=
        length_encNat_mono (by dsimp only [B]; omega)
      have h2 : (encNat (ce * Ce * (P + 1) + 3)).length ≤ (encNat B).length :=
        length_encNat_mono (by dsimp only [B]; omega)
      simp only [length_encPair]; omega
    have hdiv_time :
        ((encPair encNat encNat
          (P, (descLen (decodeDesc (unframe z)) + 3) ^ 6)).length + 1) ^ ddiv ≤
          M * M * Y := by
      calc _ ≤ (10 * ((encNat B).length + 1)) ^ ddiv := Nat.pow_le_pow_left hdiv_arg ddiv
        _ = 10 ^ ddiv * ((encNat B).length + 1) ^ ddiv := mul_pow ..
        _ ≤ 10 ^ ddiv * (Cdiv * (B + 1)) := Nat.mul_le_mul_left _ (hCdiv B)
        _ = (10 ^ ddiv * Cdiv) * (B + 1) := (Nat.mul_assoc ..).symm
        _ ≤ M * (M * Y) := Nat.mul_le_mul (by
              have : 10 ^ ddiv * Cdiv ≤ 10 ^ ddiv * (Cdiv + 1) :=
                Nat.mul_le_mul_left _ (Nat.le_succ _)
              dsimp only [M]; omega)
            (hB_le.trans (Nat.mul_le_mul_left M hPY))
        _ = M * M * Y := (Nat.mul_assoc ..).symm
    have hguard2_time :
        (encPair encNat encNat ((descLen (decodeDesc (unframe z)) + 3) ^ 6, P)).length ≤
          14 * (M * (P + 1)) := by
      have h1 : (encNat P).length ≤ (encNat B).length :=
        length_encNat_mono (by dsimp only [B]; omega)
      have h2 : (encNat (ce * Ce * (P + 1) + 3)).length ≤ (encNat B).length :=
        length_encNat_mono (by dsimp only [B]; omega)
      simp only [length_encPair]; omega
    by_cases hg2 : (descLen (decodeDesc (unframe z)) + 3) ^ 6 ≤ P
    · set d := decodeDesc (unframe z)
      set D6 := (descLen d + 3) ^ 6
      set tSim := P / D6
      have htSim_le : tSim ≤ P := Nat.div_le_self P D6
      have hD6_mul : D6 * (tSim + 1) ≤ 2 * P := by
        rw [Nat.mul_add, Nat.mul_one]
        have := Nat.mul_div_le P D6
        dsimp only [tSim]
        omega
      have hlog_le : Nat.log 2 (tSim + 1) + 1 ≤ Nat.log 2 (P + 1) + 1 :=
        Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
      have hmax_le :
          listMax id
            ((encPair encBits encBits (unframe (unframeTail z), unframe w)).map eBit) ≤ 1 :=
        listMax_le fun s hs' => by
          obtain ⟨b, -, rfl⟩ := List.mem_map.mp hs'
          cases b <;> decide
      have hU_main : (descLen d + listMax id
          ((encPair encBits encBits (unframe (unframeTail z), unframe w)).map eBit) + 2) ^ 6 *
          ((tSim + 1) * (Nat.log 2 (tSim + 1) + 1)) ≤ 2 * Y := by
        have hbase : (descLen d + listMax id
            ((encPair encBits encBits (unframe (unframeTail z), unframe w)).map eBit) + 2) ^ 6 ≤
            D6 :=
          Nat.pow_le_pow_left (by omega) 6
        calc _ ≤ D6 * ((tSim + 1) * (Nat.log 2 (P + 1) + 1)) :=
                Nat.mul_le_mul hbase (Nat.mul_le_mul_left _ hlog_le)
          _ = D6 * (tSim + 1) * (Nat.log 2 (P + 1) + 1) := (Nat.mul_assoc ..).symm
          _ ≤ (2 * P) * (Nat.log 2 (P + 1) + 1) := Nat.mul_le_mul_right _ hD6_mul
          _ ≤ 2 * Y := by
              dsimp only [Y]; rw [Nat.mul_assoc]
              exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (Nat.le_succ P))
      have heIn_len :
          (eIn (d, (encPair encBits encBits (unframe (unframeTail z), unframe w)).map eBit,
            tSim)).length ≤ 2 * M * (P + 1) + 19 * P + 12 := by
        have h1 := length_encList_map_eBit_le
          (encPair encBits encBits (unframe (unframeTail z), unframe w))
        have h2 : (encNat tSim).length ≤ P := (length_encNat_le tSim).trans htSim_le
        simp only [eIn, length_encPair]
        change 2 * descLen d + 1 + _ ≤ _
        rw [Nat.mul_assoc 2 M (P + 1)]
        omega
      have hMMY : 10 * (P + 1) ≤ M * M * Y := by
        calc 10 * (P + 1) ≤ M * (P + 1) := Nat.mul_le_mul_right _ hM1
          _ ≤ M * M * Y := hMY
      have hK_eq : K * Y = 200 * (M * M * Y) := by dsimp only [K]; ring
      have hYk : Y ≤ M * M * Y := Nat.le_mul_of_pos_left Y (by omega)
      have hut : (unframeTail z).length ≤ N := length_unframeTail_le z
      have hg2_dec : decide (D6 ≤ P) = true := decide_eq_true hg2
      have h2M_eq : 2 * M * (P + 1) = 2 * (M * (P + 1)) := Nat.mul_assoc 2 M (P + 1)
      simp only [Function.comp_apply, encBits_apply, descLen, hs, ↓reduceIte,
        show z.length = N from rfl, show p N = P from rfl,
        show (P + 1) * (Nat.log 2 (P + 1) + 1) = Y from rfl, hw,
        show decodeDesc (unframe z) = d from rfl,
        show ((eDesc d).length + 3) ^ 6 = D6 from rfl,
        show P / D6 = tSim from rfl]
        at hdec_time hD_M hD6_time hdiv_time hguard2_time hU_main heIn_len ⊢
      simp only [hg2_dec, ↓reduceIte, hK_eq]
      rw [hpair_zw] at *
      have h1 : 1 ≤ M * M * Y := by
        have := Nat.succ_pos P; omega
      omega
    · have hMMY : 10 * (P + 1) ≤ M * M * Y := by
        calc 10 * (P + 1) ≤ M * (P + 1) := Nat.mul_le_mul_right _ hM1
          _ ≤ M * M * Y := hMY
      have hK_eq : K * Y = 200 * (M * M * Y) := by dsimp only [K]; ring
      have hg2_dec : decide (((eDesc (decodeDesc (unframe z))).length + 3) ^ 6 ≤ P) = false :=
        decide_eq_false hg2
      simp only [Function.comp_apply, encBits_apply, descLen, hs, ↓reduceIte,
        show z.length = N from rfl, show p N = P from rfl,
        show (P + 1) * (Nat.log 2 (P + 1) + 1) = Y from rfl, hg2_dec, Bool.false_eq_true]
        at hdec_time hD_M hD6_time hguard2_time ⊢
      rw [hpair_zw] at *
      omega
  · have hK_eq : K * Y = 200 * (M * M * Y) := by dsimp only [K]; ring
    have hMMY : 10 * (P + 1) ≤ M * M * Y := by
      calc 10 * (P + 1) ≤ M * (P + 1) := Nat.mul_le_mul_right _ hM1
        _ ≤ M * M * Y := hMY
    simp only [Function.comp_apply, encBits_apply, hs, Bool.false_eq_true, ↓reduceIte,
      show z.length = N from rfl, show p N = P from rfl,
      show (P + 1) * (Nat.log 2 (P + 1) + 1) = Y from rfl] at *
    rw [hpair_zw] at *
    omega

/-- **Padded reduction from any `L ∈ NTIME(p)` to `universalNTIME p`.**
For any language `L ∈ NTIME encBits p`, there exists a fixed machine description `d` and a fixed
constant `K ≥ 1` such that for every input `x` and padding `pad`, setting
`z = frame (eDesc d) ++ frame x ++ replicate pad true`, whenever `2 ^ |eDesc d| ≤ |z|` and
`K * (p |x| + 1) ≤ p |z|`, we have `x ∈ L ↔ z ∈ universalNTIME p`. -/
theorem exists_padded_reduction_to_universalNTIME {p : ℕ → ℕ} (hge : ∀ n, n ≤ p n)
    {L : Set (List Bool)} (hL : L ∈ NTIME encBits p) :
    ∃ (d : Desc) (K : ℕ), 1 ≤ K ∧
      ∀ (x : List Bool) (pad : ℕ),
        let z := frame (eDesc d) ++ frame x ++ List.replicate pad true
        2 ^ (eDesc d).length ≤ z.length →
        K * (p x.length + 1) ≤ p z.length →
        (x ∈ L ↔ z ∈ universalNTIME p) := by
  obtain ⟨c₁, c₂, kN, QN, hfinN, ntm, hdec⟩ := hL
  set M := Nat.card (Turing.Action kN Bool QN)
  set cV := M * (c₁ + c₂)
  have hV : ComputableInO (ntm.checkChoices encBits) (encPair encBits encBits) encBool
      (fun q => (encPair encBits encBits q).length)
      (fun q => (encPair encBits encBits q).length) :=
    MultiTapePTM.computableInO_decide_runClosedCoins ntm.choiceTable
  obtain ⟨cTM, ⟨k, State, hfin, tm, htm⟩, -⟩ := hV
  have : Fintype State := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  let d : Desc := desc eS eBit tm
  let D6 : ℕ := (descLen d + 3) ^ 6
  let K : ℕ := D6 * (cTM * (cV + 5) + 2 * cV + 6) + 1
  refine ⟨d, K, Nat.le_add_left 1 _, fun x pad hshort hpad => ?_⟩
  set z := frame (eDesc d) ++ frame x ++ List.replicate pad true
  have hunf1 : unframe z = eDesc d := by
    simp only [z, List.append_assoc, unframe_frame_append]
  have hdec1 : decodeDesc (unframe z) = d := by
    rw [hunf1, decodeDesc_eDesc]
  have htail1 : unframeTail z = frame x ++ List.replicate pad true := by
    simp only [z, List.append_assoc, unframeTail_frame_append]
  have hx1 : unframe (unframeTail z) = x := by
    rw [htail1, unframe_frame_append]
  have hs1 : Diagonal.shortDesc z = true := by
    simp only [Diagonal.shortDesc, hunf1, decide_eq_true_eq]
    exact hshort
  have hD6_pos : 1 ≤ D6 := Nat.one_le_pow _ _ (by omega)
  have hD6_le : D6 ≤ p z.length := by
    have h1 : D6 ≤ K := (Nat.le_mul_of_pos_right D6 (by omega)).trans (Nat.le_succ _)
    have h2 : K ≤ K * (p x.length + 1) := Nat.le_mul_of_pos_right K (Nat.succ_pos _)
    exact (h1.trans h2).trans hpad
  constructor
  · intro hxL
    set Lw : ℕ := cV * p x.length + cV
    have hLw_ge : M * (c₁ * p x.length + c₂) ≤ Lw := by
      have : Lw = M * (c₁ * p x.length + c₂) + M * (c₂ * p x.length + c₁) := by
        dsimp only [Lw, cV]; ring
      omega
    obtain ⟨w', hw'len, hw'acc⟩ :=
      (hdec.mem_iff_exists_checkChoices (a := x) (L := Lw) hLw_ge).mp hxL
    have hframe_le : (frame w').length ≤ p z.length := by
      rw [length_frame, hw'len]
      have h1 : 2 * Lw + 1 ≤ K * (p x.length + 1) := by
        have hLw_eq : 2 * Lw + 1 = (2 * cV) * (p x.length + 1) + 1 := by
          dsimp only [Lw]; ring
        have h2cV : 2 * cV + 1 ≤ K := by
          have hmul : 1 * (cTM * (cV + 5) + 2 * cV + 6) ≤ D6 * (cTM * (cV + 5) + 2 * cV + 6) :=
            Nat.mul_le_mul_right _ hD6_pos
          dsimp only [K]; omega
        have hprod := Nat.mul_le_mul_right (p x.length + 1) h2cV
        rw [Nat.add_mul, Nat.one_mul] at hprod
        omega
      exact h1.trans hpad
    let w : List Bool := frame w' ++ List.replicate (p z.length - (frame w').length) false
    have hw_len : w.length = p z.length := by
      simp only [w, List.length_append, List.length_replicate]; omega
    have hw_unf : unframe w = w' := by
      simp only [w, unframe_frame_append]
    refine ⟨w, hw_len, ?_⟩
    simp only [universalVerifier, hs1, ↓reduceIte, hdec1, hx1, hw_unf,
      show (descLen d + 3) ^ 6 = D6 from rfl, hD6_le, decide_true]
    have htime_le : cTM * ((encPair encBits encBits (x, w')).length + 1) ≤ p z.length / D6 := by
      have hpair_len : (encPair encBits encBits (x, w')).length = 2 * x.length + 1 + Lw := by
        simp only [length_encPair, encBits_apply, hw'len]
      have hx_le : x.length ≤ p x.length := hge x.length
      have hmul_le : D6 * (cTM * ((encPair encBits encBits (x, w')).length + 1)) ≤ p z.length := by
        have h1 : cTM * ((encPair encBits encBits (x, w')).length + 1) ≤
            (cTM * (cV + 5)) * (p x.length + 1) := by
          rw [hpair_len]
          have hinner : 2 * x.length + 1 + Lw + 1 ≤ (cV + 5) * (p x.length + 1) := by
            have : (cV + 5) * (p x.length + 1) = cV * p x.length + cV + 5 * p x.length + 5 := by
              ring
            dsimp only [Lw]; omega
          calc cTM * (2 * x.length + 1 + Lw + 1)
              ≤ cTM * ((cV + 5) * (p x.length + 1)) := Nat.mul_le_mul_left cTM hinner
            _ = (cTM * (cV + 5)) * (p x.length + 1) := (Nat.mul_assoc ..).symm
        have h2 : D6 * ((cTM * (cV + 5)) * (p x.length + 1)) ≤ K * (p x.length + 1) := by
          rw [← Nat.mul_assoc]
          refine Nat.mul_le_mul_right _ ?_
          have : D6 * (cTM * (cV + 5)) ≤ D6 * (cTM * (cV + 5) + 2 * cV + 6) :=
            Nat.mul_le_mul_left D6 (by omega)
          dsimp only [K]; omega
        exact (Nat.mul_le_mul_left D6 h1).trans (h2.trans hpad)
      exact (Nat.le_div_iff_mul_le hD6_pos).mpr (by simpa only [Nat.mul_comm] using hmul_le)
    obtain ⟨hhalt, hout⟩ := (htm (x, w')).runFrom_of_le htime_le
    rw [universal_desc, hout, hw'acc]
    simp only [encBool_apply, List.map_cons, List.map_nil, hhalt, Option.isNone_none,
      Bool.true_and, decide_true]
  · rintro ⟨w, hw_len, hacc⟩
    simp only [universalVerifier, hs1, ↓reduceIte, hdec1, hx1,
      show (descLen d + 3) ^ 6 = D6 from rfl, hD6_le, decide_true, Bool.and_eq_true,
      decide_eq_true_eq] at hacc
    rw [universal_desc] at hacc
    obtain ⟨hhalt_tSim, hout_tSim⟩ := hacc
    set u := unframe w
    set tSim := p z.length / D6
    set tFull := cTM * ((encPair encBits encBits (x, u)).length + 1)
    obtain ⟨hhalt_full, hout_full⟩ := (htm (x, u)).runFrom_of_le le_rfl
    have hhalt_tSim' :
        (tm.runFrom (tm.initCfg (encPair encBits encBits (x, u))) tSim).Halted :=
      Option.isNone_iff_eq_none.mp hhalt_tSim
    have hhalt_eq : (tm.runFrom (tm.initCfg (encPair encBits encBits (x, u))) tSim).output =
        (tm.runFrom (tm.initCfg (encPair encBits encBits (x, u))) tFull).output := by
      rcases le_total tSim tFull with hle | hle
      · rw [MultiTapeTM.runFrom_eq_of_halt tm _ hle hhalt_tSim']
      · rw [MultiTapeTM.runFrom_eq_of_halt tm _ hle hhalt_full]
    have hout_bool : (tm.runFrom (tm.initCfg (encPair encBits encBits (x, u))) tSim).output =
        [true] := by
      have hmap : (tm.runFrom (tm.initCfg (encPair encBits encBits (x, u))) tSim).output.map eBit =
          [true].map eBit := by simpa only [List.map_cons, List.map_nil] using hout_tSim
      exact List.map_injective_iff.mpr eBit.injective hmap
    rw [hout_full, hout_bool] at hhalt_eq
    have hchk : ntm.checkChoices encBits (x, u) = true := by
      have h1 : encBool (ntm.checkChoices encBits (x, u)) = [true] := hhalt_eq.symm
      simpa only [encBool_apply, List.cons.injEq, and_true] using h1
    exact ((hdec x).2).mpr
      (MultiTapeNTM.accepts_of_runClosedCoins_choiceTable (coins := u)
        (by simpa only [MultiTapeNTM.checkChoices, decide_eq_true_eq] using hchk))

/-- For every `p(n) ≥ n` and every `N` above a fixed constant threshold `N₀`, `universalNTIME p`
contains at least one string of length `N` (witnessed by the always-accepting `NTIME` language
`Set.univ`). -/
theorem exists_mem_universalNTIME_of_ge {p : ℕ → ℕ} (hge : ∀ n, n ≤ p n) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ z : List Bool, z.length = N ∧ z ∈ universalNTIME p := by
  have huniv : (Set.univ : Set (List Bool)) ∈ NTIME encBits p := by
    refine DTIME_subset_NTIME ?_
    have hset : (Set.univ : Set (List Bool)) = {a | true = true} := by ext; simp
    rw [hset]
    exact setOf_mem_DTIME_of_computableInO
      (f := fun _ : List Bool => true) (t := p)
      (ComputableInO.const (encIn := encBits) (encMid := encBool) true)
      (fun x => hge x.length)
  obtain ⟨d, K, -, hred⟩ := exists_padded_reduction_to_universalNTIME hge huniv
  refine ⟨max (2 ^ (eDesc d).length) (max (K * (p 0 + 1)) ((frame (eDesc d)).length + 1)),
    fun N hN => ?_⟩
  let pad := N - ((frame (eDesc d)).length + 1)
  let z := frame (eDesc d) ++ frame [] ++ List.replicate pad true
  have hnil : (frame []).length = 1 := rfl
  have hz_len : z.length = N := by
    simp only [z, pad, List.length_append, hnil, List.length_replicate]
    omega
  refine ⟨z, hz_len, (hred [] pad (by rw [hz_len]; omega) ?_).mp trivial⟩
  have h1 : K * (p 0 + 1) ≤ N := by omega
  exact h1.trans (hz_len ▸ hge z.length)

end Papers.arxiv_2507_13222
