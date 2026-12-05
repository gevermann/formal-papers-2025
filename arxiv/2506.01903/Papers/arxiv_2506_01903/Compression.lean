module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han-Hsuan Lin, Ronald de Wolf, "Getting
   almost all the bits from a quantum random access code", arXiv:2506.01903,
   https://arxiv.org/abs/2506.01903. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.StatisticalDistance
public import Papers.arxiv_2506_01903.Defs
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Papers.arxiv_2506_01903.MaxInfo

/-!
# One-Way Channel Message Compression by Max-Information

This module formalizes Theorem 1 (`\label{thm:max_capacity}`, `main.tex:471-499`) of Han-Hsuan
Lin and Ronald de Wolf, *Getting almost all the bits from a quantum random access code*
(`arXiv:2506.01903`), using rejection sampling over shared i.i.d. draws from a reference
distribution realizing `C_max(E)`.

## Main results

* `Papers.arxiv_2506_01903.channel_message_compression`,
  `Papers.arxiv_2506_01903.channel_message_compression_loglog`: Theorem 1
  (`\label{thm:max_capacity}`, `main.tex:471-499`), constructing a one-way protocol `proto` with
  trace-distance error `dist (proto.output x) (E x) ≤ η` for every `x` and worst-case message
  length `max_x T*_proto(x) ≤ C_max(E) + max 0 (log₂(ln(1/η))) + 1`
  (and `≤ C_max(E) + log₂(log₂(1/η)) + 1` for `0 < η ≤ 1/2`).
-/

public section

universe u v

namespace Papers.arxiv_2506_01903

open Finset
open scoped Cslib.Probability.PMF

/-! ### Binary bit-encoding helpers and rejection-sampling analysis -/

section Compression

private def encodeNatBits (L n : ℕ) : List Bool :=
  (List.range L).map fun j ↦ Nat.testBit n j

private def decodeNatBits (bs : List Bool) : ℕ :=
  bs.foldr (fun b acc ↦ 2 * acc + if b then 1 else 0) 0

private theorem encodeNatBits_length (L n : ℕ) : (encodeNatBits L n).length = L := by
  simp [encodeNatBits]

private theorem decodeNatBits_encodeNatBits (L n : ℕ) (hn : n < 2 ^ L) :
    decodeNatBits (encodeNatBits L n) = n := by
  induction L generalizing n with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hn
    subst hn
    rfl
  | succ L ih =>
    have hmap :
        encodeNatBits (L + 1) n =
          Nat.testBit n 0 :: encodeNatBits L (n / 2) := by
      simp only [encodeNatBits, List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      refine List.map_congr_left fun j _ ↦ ?_
      change Nat.testBit n (j + 1) = Nat.testBit (n / 2) j
      rw [Nat.testBit_succ]
    rw [hmap, decodeNatBits, List.foldr_cons]
    change 2 * decodeNatBits (encodeNatBits L (n / 2)) + (if Nat.testBit n 0 then 1 else 0) = n
    have hdiv : n / 2 < 2 ^ L := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]
      simpa [pow_succ] using hn
    rw [ih (n / 2) hdiv]
    have hbit : (if Nat.testBit n 0 then 1 else 0) = n % 2 := by
      simp only [Nat.testBit_zero, decide_eq_true_eq]
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
    rw [hbit]
    omega

/-- If `(1 - ε) * p(y) ≤ q(y)` pointwise for two PMFs `p, q` and `0 ≤ ε`, then `dist q p ≤ ε`. -/
private theorem dist_le_of_one_sub_mul_le {Y : Type*} [Fintype Y] (p q : PMF Y) {ε : ℝ}
    (hε0 : 0 ≤ ε) (h : ∀ y : Y, (1 - ε) * (p y).toReal ≤ (q y).toReal) :
    dist q p ≤ ε := by
  rw [Cslib.Probability.PMF.dist_eq]
  have hterm (y : Y) :
      |(q y).toReal - (p y).toReal| ≤
        ((q y).toReal - (1 - ε) * (p y).toReal) + ε * (p y).toReal := by
    have hr : 0 ≤ (q y).toReal - (1 - ε) * (p y).toReal := sub_nonneg.mpr (h y)
    have hpe : 0 ≤ ε * (p y).toReal := mul_nonneg hε0 ENNReal.toReal_nonneg
    have hsplit : (q y).toReal - (p y).toReal =
        ((q y).toReal - (1 - ε) * (p y).toReal) - ε * (p y).toReal := by ring
    rw [hsplit]
    calc
      |((q y).toReal - (1 - ε) * (p y).toReal) - ε * (p y).toReal|
          ≤ |(q y).toReal - (1 - ε) * (p y).toReal| + |ε * (p y).toReal| := abs_sub _ _
      _ = ((q y).toReal - (1 - ε) * (p y).toReal) + ε * (p y).toReal := by
            rw [abs_of_nonneg hr, abs_of_nonneg hpe]
  have hsum :
      ∑ y : Y, |(q y).toReal - (p y).toReal| ≤ 2 * ε := by
    calc
      ∑ y : Y, |(q y).toReal - (p y).toReal|
          ≤ ∑ y : Y, (((q y).toReal - (1 - ε) * (p y).toReal) + ε * (p y).toReal) :=
            Finset.sum_le_sum fun y _ ↦ hterm y
      _ = (∑ y : Y, (q y).toReal) - (1 - ε) * (∑ y : Y, (p y).toReal) +
            ε * (∑ y : Y, (p y).toReal) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = 2 * ε := by
            rw [Cslib.Probability.PMF.sum_toReal q, Cslib.Probability.PMF.sum_toReal p]
            ring
  linarith

/-- Rejection sampling loop over `K` i.i.d. proposals `Z_k ~ Z` and acceptance bits `χ_k`. -/
private noncomputable def rejSampleOut {Y : Type*} (Z : PMF Y) (r : Y → Set.Icc (0 : ℝ) 1)
    (y0 : Y) : ℕ → PMF Y
  | 0 => PMF.pure y0
  | K + 1 =>
    Z.bind fun z ↦
      (Cslib.Probability.PMF.coin (r z)).bind fun b ↦
        if b then PMF.pure z else rejSampleOut Z r y0 K

private theorem rejSampleOut_ge {Y : Type*} [Finite Y] (Z : PMF Y) (p : PMF Y)
    (r : Y → Set.Icc (0 : ℝ) 1) (y0 : Y) {q : ℝ} (hq1 : q ≤ 1)
    (hmatch : ∀ z : Y, (Z z).toReal * (r z : ℝ) = q * (p z).toReal) (K : ℕ) (z : Y) :
    (1 - (1 - q) ^ K) * (p z).toReal ≤ (rejSampleOut Z r y0 K z).toReal := by
  classical
  let _ := Fintype.ofFinite Y
  induction K with
  | zero =>
    simp [ENNReal.toReal_nonneg]
  | succ K ih =>
    have hstep :
        (rejSampleOut Z r y0 (K + 1) z).toReal =
          q * (p z).toReal + (1 - q) * (rejSampleOut Z r y0 K z).toReal := by
      have hbind1 :
          (rejSampleOut Z r y0 (K + 1) z).toReal =
            ∑ w : Y, (Z w).toReal *
              (((Cslib.Probability.PMF.coin (r w)).bind
                fun b ↦ if b then PMF.pure w else rejSampleOut Z r y0 K) z).toReal := by
        rw [rejSampleOut, Cslib.Probability.PMF.bind_apply_toReal]
      rw [hbind1]
      have hinner (w : Y) :
          (((Cslib.Probability.PMF.coin (r w)).bind
              fun b ↦ if b then PMF.pure w else rejSampleOut Z r y0 K) z).toReal =
            (r w : ℝ) * (if z = w then (1 : ℝ) else 0) +
              (1 - (r w : ℝ)) * (rejSampleOut Z r y0 K z).toReal := by
        rw [Cslib.Probability.PMF.bind_apply_toReal, Fintype.sum_bool]
        simp only [Cslib.Probability.PMF.coin_apply_toReal, ite_true, ite_false, Bool.false_eq_true,
          PMF.pure_apply]
        by_cases hzw : z = w
        · subst hzw; simp
        · simp [hzw]
      simp_rw [hinner, mul_add, Finset.sum_add_distrib]
      have hfirst :
          ∑ w : Y, (Z w).toReal * ((r w : ℝ) * (if z = w then (1 : ℝ) else 0)) =
            q * (p z).toReal := by
        rw [Finset.sum_eq_single z]
        · simp [hmatch z]
        · intro w _ hw; simp [Ne.symm hw]
        · simp
      have hsum_r : ∑ w : Y, (Z w).toReal * (r w : ℝ) = q := by
        simp_rw [hmatch]
        rw [← Finset.mul_sum, Cslib.Probability.PMF.sum_toReal p, mul_one]
      have hsecond :
          ∑ w : Y, (Z w).toReal * ((1 - (r w : ℝ)) * (rejSampleOut Z r y0 K z).toReal) =
            (1 - q) * (rejSampleOut Z r y0 K z).toReal := by
        calc
          ∑ w : Y, (Z w).toReal * ((1 - (r w : ℝ)) * (rejSampleOut Z r y0 K z).toReal)
              = (∑ w : Y, ((Z w).toReal - (Z w).toReal * (r w : ℝ))) *
                  (rejSampleOut Z r y0 K z).toReal := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun w _ ↦ by ring
          _ = (1 - q) * (rejSampleOut Z r y0 K z).toReal := by
                rw [Finset.sum_sub_distrib, Cslib.Probability.PMF.sum_toReal Z, hsum_r]
      rw [hfirst, hsecond]
    rw [hstep]
    have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
    calc
      (1 - (1 - q) ^ (K + 1)) * (p z).toReal
          = q * (p z).toReal + (1 - q) * ((1 - (1 - q) ^ K) * (p z).toReal) := by
            rw [pow_succ]; ring
      _ ≤ q * (p z).toReal + (1 - q) * (rejSampleOut Z r y0 K z).toReal := by
            gcongr

private def firstAcceptIdx {Y : Type*} :
    ∀ {K : ℕ}, (Fin K → Y) → (Fin K → Bool) → Option (Fin K)
  | 0, _, _ => none
  | _ + 1, zs, bs =>
    if bs 0 then some 0
    else (firstAcceptIdx (fun k ↦ zs k.succ) (fun k ↦ bs k.succ)).map Fin.succ

private theorem firstAcceptIdx_comp {Y Y' : Type*} (f : Y → Y') :
    ∀ {K : ℕ} (zs : Fin K → Y) (bs : Fin K → Bool),
      firstAcceptIdx (fun k ↦ f (zs k)) bs = firstAcceptIdx zs bs
  | 0, _, _ => rfl
  | _ + 1, zs, bs => by
    simp only [firstAcceptIdx]
    split_ifs
    · rfl
    · congr 1
      exact firstAcceptIdx_comp f (fun k ↦ zs k.succ) (fun k ↦ bs k.succ)

private def rejProtocolEval {Y : Type*} {K : ℕ} (y0 : Y) (zs : Fin K → Y) (bs : Fin K → Bool) : Y :=
  match firstAcceptIdx zs bs with
  | some k => zs k
  | none => y0

private theorem rejProtocol_pmf_eq {Y : Type*} [Finite Y] (Z : PMF Y)
    (r : Y → Set.Icc (0 : ℝ) 1) (y0 : Y) :
    ∀ K : ℕ,
      (Cslib.Probability.PMF.pi (fun _ : Fin K ↦ Z)).bind (fun zs ↦
        (Cslib.Probability.PMF.pi (fun k : Fin K ↦ Cslib.Probability.PMF.coin (r (zs k)))).map
          (fun bs ↦ rejProtocolEval y0 zs bs)) =
        rejSampleOut Z r y0 K
  | 0 => by
    ext y
    have h1 : Cslib.Probability.PMF.pi (fun _ : Fin 0 ↦ Z) = PMF.pure Fin.elim0 := by
      ext f
      have hf : f = Fin.elim0 := funext fun i ↦ i.elim0
      subst hf
      simp [Cslib.Probability.PMF.pi_apply]
    have h2 : ∀ zs : Fin 0 → Y,
        Cslib.Probability.PMF.pi (fun k : Fin 0 ↦ Cslib.Probability.PMF.coin (r (zs k))) =
          PMF.pure Fin.elim0 := fun zs ↦ by
      ext f
      have hf : f = Fin.elim0 := funext fun i ↦ i.elim0
      subst hf
      simp [Cslib.Probability.PMF.pi_apply]
    simp [h1, h2, rejProtocolEval, firstAcceptIdx, rejSampleOut]
  | K + 1 => by
    let eY : (Y × (Fin K → Y)) ≃ (Fin (K + 1) → Y) := Fin.consEquiv fun _ ↦ Y
    let eB : (Bool × (Fin K → Bool)) ≃ (Fin (K + 1) → Bool) := Fin.consEquiv fun _ ↦ Bool
    have hpiY :
        Cslib.Probability.PMF.pi (fun _ : Fin (K + 1) ↦ Z) =
          (Z.bind fun z ↦ (Cslib.Probability.PMF.pi (fun _ : Fin K ↦ Z)).map (z, ·)).map eY := by
      ext zs
      rw [Cslib.Probability.PMF.map_equiv_apply, Cslib.Probability.PMF.pi_apply,
        Fin.prod_univ_succ]
      have he : eY.symm zs = (zs 0, fun k ↦ zs k.succ) := by
        apply eY.injective
        rw [Equiv.apply_symm_apply]
        funext i
        refine Fin.cases rfl (fun k ↦ rfl) i
      rw [he, Cslib.Probability.PMF.bind_map_prodMk_apply, Cslib.Probability.PMF.pi_apply]
    have hpiB (z : Y) (zs : Fin K → Y) :
        Cslib.Probability.PMF.pi
            (fun k : Fin (K + 1) ↦ Cslib.Probability.PMF.coin (r (eY (z, zs) k))) =
          ((Cslib.Probability.PMF.coin (r z)).bind fun b ↦
            (Cslib.Probability.PMF.pi (fun k : Fin K ↦
              Cslib.Probability.PMF.coin (r (zs k)))).map (b, ·)).map eB := by
      ext bs
      rw [Cslib.Probability.PMF.map_equiv_apply, Cslib.Probability.PMF.pi_apply,
        Fin.prod_univ_succ]
      have he : eB.symm bs = (bs 0, fun k ↦ bs k.succ) := by
        apply eB.injective
        rw [Equiv.apply_symm_apply]
        funext i
        refine Fin.cases rfl (fun k ↦ rfl) i
      have h0 : eY (z, zs) 0 = z := rfl
      have hs (k : Fin K) : eY (z, zs) k.succ = zs k := rfl
      simp_rw [he, h0, hs, Cslib.Probability.PMF.bind_map_prodMk_apply,
        Cslib.Probability.PMF.pi_apply]
    rw [hpiY, PMF.bind_map]
    simp only [PMF.bind_bind, PMF.bind_map]
    rw [rejSampleOut]
    refine congrArg (Z.bind) (funext fun z ↦ ?_)
    have hswap :
        (Cslib.Probability.PMF.pi (fun _ : Fin K ↦ Z)).bind (fun zs ↦
          (Cslib.Probability.PMF.pi
            (fun k : Fin (K + 1) ↦ Cslib.Probability.PMF.coin (r (eY (z, zs) k)))).map
            (fun bs ↦ rejProtocolEval y0 (eY (z, zs)) bs)) =
        (Cslib.Probability.PMF.coin (r z)).bind fun b ↦
          if b then PMF.pure z else rejSampleOut Z r y0 K := by
      simp_rw [hpiB, PMF.map_comp, PMF.map_bind, PMF.map_comp]
      rw [PMF.bind_comm]
      refine congrArg ((Cslib.Probability.PMF.coin (r z)).bind) (funext fun b ↦ ?_)
      cases b
      · simp only [Bool.false_eq_true, ite_false]
        rw [← rejProtocol_pmf_eq Z r y0 K]
        refine congrArg ((Cslib.Probability.PMF.pi (fun _ : Fin K ↦ Z)).bind) (funext fun zs ↦ ?_)
        congr 1
        funext bs
        simp only [Function.comp_def, rejProtocolEval, firstAcceptIdx]
        have h0 : eB (false, bs) 0 = false := rfl
        have hsuccB : (fun k : Fin K ↦ eB (false, bs) k.succ) = bs := rfl
        have hsuccY : (fun k : Fin K ↦ eY (z, zs) k.succ) = zs := rfl
        rw [h0, hsuccB, hsuccY]
        simp only [Bool.false_eq_true, ite_false]
        cases hfa : firstAcceptIdx zs bs <;> rfl
      · simp only [ite_true]
        trans (Cslib.Probability.PMF.pi (fun _ : Fin K ↦ Z)).bind (fun _ ↦ PMF.pure z)
        · refine congrArg ((Cslib.Probability.PMF.pi (fun _ : Fin K ↦ Z)).bind) (funext fun zs ↦ ?_)
          have hfn : (((fun bs ↦ rejProtocolEval y0 (eY (z, zs)) bs) ∘ eB) ∘ Prod.mk true) =
              Function.const _ z := by
            funext bs
            simp only [Function.comp_def, rejProtocolEval, firstAcceptIdx, Function.const_apply]
            have h0 : eB (true, bs) 0 = true := rfl
            rw [h0]
            rfl
          rw [hfn, PMF.map_const]
        · exact PMF.bind_const _ _
    exact hswap

/-- **Theorem 1** (`\label{thm:max_capacity}`, `main.tex:471-499`, channel message compression by
max information): for every classical channel `E : X → PMF Y` and every `η > 0`, there exists a
one-way protocol `proto` with shared randomness whose output `proto.output x` satisfies
`dist (proto.output x) (E x) ≤ η` for every `x ∈ X`, and whose worst-case message length satisfies
`max_x T*_proto(x) ≤ C_max(E) + max 0 (log₂(ln(1 / η))) + 1`. -/
theorem channel_message_compression {X : Type u} {Y : Type v}
    [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (E : ClassicalChannel X Y) {η : ℝ} (hη : 0 < η) :
    ∃ proto : OneWayProtocol X Y,
      (∀ x : X, dist (proto.output x) (E x) ≤ η) ∧
      (proto.maxWorstCaseMsgLen : ℝ) ≤
        maxChannelCapacity E + max 0 (Real.logb 2 (Real.log (1 / η))) + 1 := by
  set c : ℝ := maxChannelCapacity E
  have hc0 : 0 ≤ c := maxChannelCapacity_nonneg E
  obtain ⟨y0⟩ := ‹Nonempty Y›
  by_cases hη1 : 1 ≤ η
  · let proto : OneWayProtocol X Y :=
      { SharedRand := PUnit
        sharedDist := PMF.pure PUnit.unit
        AliceRand := PUnit
        aliceDist := PMF.pure PUnit.unit
        BobRand := PUnit
        bobDist := PMF.pure PUnit.unit
        message := fun _ _ _ ↦ []
        decode := fun _ _ _ ↦ y0 }
    refine ⟨proto, fun x ↦ (Cslib.Probability.PMF.dist_le_one _ _).trans hη1, ?_⟩
    have hlen : proto.maxWorstCaseMsgLen = 0 := by
      rw [← Nat.le_zero, OneWayProtocol.maxWorstCaseMsgLen_le_iff]
      intro _ _ _; simp [proto]
    rw [hlen, Nat.cast_zero]
    linarith [le_max_left (0 : ℝ) (Real.logb 2 (Real.log (1 / η)))]
  push Not at hη1
  obtain ⟨Z, hZ⟩ := exists_refDist_maxChannelCapacity E
  have h2c_pos : (0 : ℝ) < (2 : ℝ) ^ c := Real.rpow_pos_of_pos (by norm_num) c
  have hln_pos : 0 < Real.log (1 / η) := Real.log_pos ((one_lt_div hη).mpr hη1)
  set M : ℝ := (2 : ℝ) ^ c * Real.log (1 / η)
  have hM_pos : 0 < M := mul_pos h2c_pos hln_pos
  set K : ℕ := Nat.ceil M
  have hK_pos : 0 < K := Nat.ceil_pos.mpr hM_pos
  set L : ℕ := Nat.clog 2 K
  let rFun (x : X) (y : Y) : Set.Icc (0 : ℝ) 1 :=
    ⟨if (Z y).toReal = 0 then 0 else (E x y).toReal / ((2 : ℝ) ^ c * (Z y).toReal), by
      split_ifs with hz
      · exact ⟨le_refl 0, zero_le_one⟩
      · have hZ_pos : 0 < (Z y).toReal :=
          lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hz)
        refine ⟨div_nonneg ENNReal.toReal_nonneg (by positivity), ?_⟩
        rw [div_le_one (by positivity)]
        exact hZ x y⟩
  have hr_match (x : X) (y : Y) :
      (Z y).toReal * (rFun x y : ℝ) = ((2 : ℝ) ^ c)⁻¹ * (E x y).toReal := by
    dsimp only [rFun]
    split_ifs with hz
    · have hE0 : (E x y).toReal = 0 := by
        have hle := hZ x y
        rw [hz, mul_zero] at hle
        exact le_antisymm hle ENNReal.toReal_nonneg
      simp [hz, hE0]
    · field_simp [hz, h2c_pos.ne']
  let pShared : PMF (ULift.{u} (Fin K → Y)) :=
    (Cslib.Probability.PMF.pi fun _ : Fin K ↦ Z).map ULift.up
  let pAlice : PMF (Fin K → X → Y → Bool) :=
    Cslib.Probability.PMF.pi fun _ : Fin K ↦
      Cslib.Probability.PMF.pi fun x : X ↦
        Cslib.Probability.PMF.pi fun y : Y ↦ Cslib.Probability.PMF.coin (rFun x y)
  let protoTight : OneWayProtocol X Y :=
    { SharedRand := ULift.{u} (Fin K → Y)
      sharedDist := pShared
      AliceRand := Fin K → X → Y → Bool
      aliceDist := pAlice
      BobRand := PUnit.{max u v + 1}
      bobDist := PMF.pure PUnit.unit
      message := fun x r rA ↦
        match firstAcceptIdx r.down (fun k ↦ rA k x (r.down k)) with
        | some k => encodeNatBits L k.val
        | none => encodeNatBits L 0
      decode := fun bs r _ ↦
        let idx := decodeNatBits bs
        if h : idx < K then r.down ⟨idx, h⟩ else y0 }
  refine ⟨protoTight, ?_, ?_⟩
  · intro x
    have hK_le : K ≤ 2 ^ L := Nat.le_pow_clog (by norm_num) K
    have hdecode_eq (zs : Fin K → Y) (bs : Fin K → Bool) :
        let msg := match firstAcceptIdx zs bs with
          | some k => encodeNatBits L k.val
          | none => encodeNatBits L 0
        (if h : decodeNatBits msg < K then zs ⟨decodeNatBits msg, h⟩ else y0) =
          match firstAcceptIdx zs bs with
          | some k => zs k
          | none => zs ⟨0, hK_pos⟩ := by
      dsimp only
      cases hfa : firstAcceptIdx zs bs with
      | none =>
        rw [decodeNatBits_encodeNatBits L 0 (Nat.pos_of_ne_zero (by positivity))]
        simp [hK_pos]
      | some k =>
        rw [decodeNatBits_encodeNatBits L k.val (lt_of_lt_of_le k.isLt hK_le)]
        simp [k.isLt]
    have hproj (zs : Fin K → Y) :
        pAlice.map (fun rA k ↦ rA k x (zs k)) =
          Cslib.Probability.PMF.pi fun k : Fin K ↦ Cslib.Probability.PMF.coin (rFun x (zs k)) := by
      have h1 :
          pAlice.map (fun rA k ↦ rA k x (zs k)) =
            Cslib.Probability.PMF.pi fun k : Fin K ↦
              (Cslib.Probability.PMF.pi fun x' : X ↦
                Cslib.Probability.PMF.pi fun y' : Y ↦ Cslib.Probability.PMF.coin (rFun x' y')).map
                (fun f ↦ f x (zs k)) :=
        (Cslib.Probability.PMF.pi_map
          (fun _ : Fin K ↦ Cslib.Probability.PMF.pi fun x' : X ↦
            Cslib.Probability.PMF.pi fun y' : Y ↦ Cslib.Probability.PMF.coin (rFun x' y'))
          (fun k f ↦ f x (zs k))).symm
      rw [h1]
      congr 1
      funext k
      have h2 :
          ((Cslib.Probability.PMF.pi fun x' : X ↦
              Cslib.Probability.PMF.pi fun y' : Y ↦ Cslib.Probability.PMF.coin (rFun x' y')).map
            (fun f ↦ f x (zs k))) =
          ((Cslib.Probability.PMF.pi fun x' : X ↦
              Cslib.Probability.PMF.pi fun y' : Y ↦ Cslib.Probability.PMF.coin (rFun x' y')).map
            (fun f ↦ f x)).map (fun g ↦ g (zs k)) := by
        rw [PMF.map_comp]; rfl
      rw [h2, Cslib.Probability.PMF.pi_map_eval, Cslib.Probability.PMF.pi_map_eval]
    have hout_eq :
        protoTight.output x =
          (Cslib.Probability.PMF.pi fun _ : Fin K ↦ Z).bind fun zs ↦
            (Cslib.Probability.PMF.pi fun k : Fin K ↦
              Cslib.Probability.PMF.coin (rFun x (zs k))).map fun bs ↦
                match firstAcceptIdx zs bs with
                | some k => zs k
                | none => zs ⟨0, hK_pos⟩ := by
      have hmap_pure (f : PUnit.{(max u v) + 1} → Y) :
          (PMF.pure PUnit.unit).map f = PMF.pure (f PUnit.unit) := by
        rw [PMF.map, PMF.pure_bind]
        rfl
      simp only [OneWayProtocol.output_eq_bind, protoTight, pShared, PMF.bind_map]
      refine congrArg ((Cslib.Probability.PMF.pi fun _ : Fin K ↦ Z).bind) (funext fun zs ↦ ?_)
      dsimp only [Function.comp_def]
      simp_rw [hmap_pure]
      rw [← hproj zs, PMF.map_comp]
      change pAlice.map _ = pAlice.map _
      congr 1
      funext rA
      exact hdecode_eq zs (fun k ↦ rA k x (zs k))
    set q : ℝ := ((2 : ℝ) ^ c)⁻¹
    have hq0 : 0 ≤ q := inv_nonneg.mpr h2c_pos.le
    have hq1 : q ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_rpow (by norm_num) hc0)
    have hge_acc (z : Y) :
        (1 - (1 - q) ^ K) * (E x z).toReal ≤ (protoTight.output x z).toReal := by
      let Zopt : PMF (Option Y) := Z.map some
      let rOpt : Option Y → Set.Icc (0 : ℝ) 1 := fun o ↦
        match o with
        | some y => rFun x y
        | none => ⟨0, le_refl 0, zero_le_one⟩
      let Eopt : PMF (Option Y) := (E x).map some
      have hmatchOpt (o : Option Y) :
          (Zopt o).toReal * (rOpt o : ℝ) = q * (Eopt o).toReal := by
        cases o with
        | none =>
          have hE0 : Eopt none = 0 := by
            rw [PMF.map_apply]
            simp
          simp [rOpt, hE0]
        | some y =>
          have hZsome : Zopt (some y) = Z y := by
            rw [PMF.map_apply, tsum_eq_single y]
            · simp
            · intro w hw; simp [hw.symm]
          have hEsome : Eopt (some y) = E x y := by
            rw [PMF.map_apply, tsum_eq_single y]
            · simp
            · intro w hw; simp [hw.symm]
          rw [hZsome, hEsome]
          exact hr_match x y
      have hopt := rejSampleOut_ge Zopt Eopt rOpt none hq1 hmatchOpt K (some z)
      have hEsome : Eopt (some z) = E x z := by
        rw [PMF.map_apply, tsum_eq_single z]
        · simp
        · intro w hw; simp [hw.symm]
      rw [hEsome] at hopt
      have hle_out :
          (rejSampleOut Zopt rOpt none K (some z)).toReal ≤ (protoTight.output x z).toReal := by
        rw [← rejProtocol_pmf_eq Zopt rOpt none K, hout_eq]
        refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
        have hZopt_pi :
            Cslib.Probability.PMF.pi (fun _ : Fin K ↦ Zopt) =
              (Cslib.Probability.PMF.pi fun _ : Fin K ↦ Z).map (fun zs k ↦ some (zs k)) :=
          Cslib.Probability.PMF.pi_map (fun _ : Fin K ↦ Z) (fun _ ↦ some)
        rw [hZopt_pi, PMF.bind_map, PMF.bind_apply, PMF.bind_apply]
        refine tsum_le_tsum fun zs ↦ ?_
        gcongr
        dsimp only [Function.comp_def]
        rw [PMF.map_apply, PMF.map_apply]
        refine tsum_le_tsum fun bs ↦ ?_
        simp only [rejProtocolEval, firstAcceptIdx_comp]
        cases firstAcceptIdx zs bs with
        | none => simp
        | some k => by_cases h : z = zs k <;> simp [rOpt, h]
      exact hopt.trans hle_out
    have hfail_le : (1 - q) ^ K ≤ η := by
      have h1 : 1 - q ≤ Real.exp (-q) := by
        have := Real.add_one_le_exp (-q)
        linarith
      have h2 : (1 - q) ^ K ≤ (Real.exp (-q)) ^ K :=
        pow_le_pow_left₀ (sub_nonneg.mpr hq1) h1 K
      rw [← Real.exp_nat_mul] at h2
      have hKM : M ≤ (K : ℝ) := Nat.le_ceil M
      have hexp : (K : ℝ) * (-q) ≤ -Real.log (1 / η) := by
        have hqM : M * q = Real.log (1 / η) := by
          dsimp only [M, q]
          field_simp [h2c_pos.ne']
        have hle : M * q ≤ (K : ℝ) * q := mul_le_mul_of_nonneg_right hKM hq0
        linarith
      calc
        (1 - q) ^ K ≤ Real.exp ((K : ℝ) * (-q)) := h2
        _ ≤ Real.exp (-Real.log (1 / η)) := Real.exp_le_exp.mpr hexp
        _ = η := by
              rw [Real.exp_neg, Real.exp_log (div_pos one_pos hη), one_div, inv_inv]
    have hdist_le := dist_le_of_one_sub_mul_le (E x) (protoTight.output x)
      (pow_nonneg (sub_nonneg.mpr hq1) K) hge_acc
    exact hdist_le.trans hfail_le
  · have hlen : protoTight.maxWorstCaseMsgLen ≤ L := by
      rw [OneWayProtocol.maxWorstCaseMsgLen_le_iff]
      intro x r rA
      dsimp only [protoTight]
      cases firstAcceptIdx r.down (fun k ↦ rA k x (r.down k)) <;>
        simp [encodeNatBits_length]
    have hL_le : (L : ℝ) ≤ c + max 0 (Real.logb 2 (Real.log (1 / η))) + 1 := by
      by_cases hK1 : K ≤ 1
      · have hL0 : L = 0 := by
          have : K = 1 := le_antisymm hK1 hK_pos
          simp [L, this]
        rw [hL0, Nat.cast_zero]
        linarith [le_max_left (0 : ℝ) (Real.logb 2 (Real.log (1 / η)))]
      · push Not at hK1
        have hL_pos : 0 < L := Nat.clog_pos (by norm_num) hK1
        have hpow_lt : 2 ^ (L - 1) < K := by
          by_contra hge
          push Not at hge
          have hle : L ≤ L - 1 := (Nat.clog_le_iff_le_pow (by norm_num)).mpr hge
          omega
        have hpow_le_pred : (2 ^ (L - 1) : ℕ) ≤ K - 1 := Nat.le_sub_one_of_lt hpow_lt
        have hpred_lt_M : ((K - 1 : ℕ) : ℝ) < M := by
          have h1 : (K - 1 : ℕ) < K := Nat.sub_lt hK_pos one_pos
          exact (Nat.lt_ceil (a := M) (n := K - 1)).mp h1
        have h2pow_lt : ((2 : ℝ) ^ (L - 1 : ℕ)) < M := by
          calc
            ((2 : ℝ) ^ (L - 1 : ℕ)) = ((2 ^ (L - 1) : ℕ) : ℝ) := by norm_cast
            _ ≤ ((K - 1 : ℕ) : ℝ) := by exact_mod_cast hpow_le_pred
            _ < M := hpred_lt_M
        have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) h2pow_lt
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
          Nat.cast_sub hL_pos, Nat.cast_one] at hlog
        have hlogM : Real.logb 2 M = c + Real.logb 2 (Real.log (1 / η)) := by
          dsimp only [M]
          rw [Real.logb_mul h2c_pos.ne' hln_pos.ne', Real.logb_rpow (by norm_num) (by norm_num)]
        rw [hlogM] at hlog
        linarith [le_max_right (0 : ℝ) (Real.logb 2 (Real.log (1 / η)))]
    exact (Nat.cast_le.mpr hlen).trans hL_le

/-- Corollary of Theorem 1 for `0 < η ≤ 1/2`: worst-case message length is at most
`C_max(E) + log₂(log₂(1 / η)) + 1` (`main.tex:474, 494`). -/
theorem channel_message_compression_loglog {X : Type u} {Y : Type v}
    [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (E : ClassicalChannel X Y) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) :
    ∃ proto : OneWayProtocol X Y,
      (∀ x : X, dist (proto.output x) (E x) ≤ η) ∧
      (proto.maxWorstCaseMsgLen : ℝ) ≤
        maxChannelCapacity E + Real.logb 2 (Real.logb 2 (1 / η)) + 1 := by
  obtain ⟨proto, hdist, hlen⟩ := channel_message_compression E hη0
  refine ⟨proto, hdist, hlen.trans ?_⟩
  have h2le : (2 : ℝ) ≤ 1 / η := by
    rw [le_div_iff₀ hη0]; linarith
  have hlog2_ge1 : 1 ≤ Real.logb 2 (1 / η) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (div_pos one_pos hη0), Real.rpow_one]
    exact h2le
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 :=
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)])
  have hln_pos : 0 < Real.log (1 / η) := Real.log_pos (lt_of_lt_of_le (by norm_num) h2le)
  have hln_le : Real.log (1 / η) ≤ Real.logb 2 (1 / η) := by
    rw [Real.logb, le_div_iff₀ hlog2_pos]
    nlinarith
  have hll_nonneg : 0 ≤ Real.logb 2 (Real.logb 2 (1 / η)) :=
    Real.logb_nonneg (by norm_num) hlog2_ge1
  have hll_le : Real.logb 2 (Real.log (1 / η)) ≤ Real.logb 2 (Real.logb 2 (1 / η)) :=
    Real.logb_le_logb_of_le (by norm_num) hln_pos hln_le
  linarith [max_le hll_nonneg hll_le]

end Compression

end Papers.arxiv_2506_01903
