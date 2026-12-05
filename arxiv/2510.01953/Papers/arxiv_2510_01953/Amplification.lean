module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harry Buhrman, Niklas Galke, Konstantinos
   Meichanetzidis, "Formal Framework for Quantum Advantage", arXiv:2510.01953,
   https://arxiv.org/abs/2510.01953. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01953.AmplificationSelector

import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Computability.Circuit.Quantum.Output
import CslibFrontier.Computability.Circuit.Quantum.Parallel
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theorem 1: Probability Amplification for `QC^{t,ε}`

This module completes the proof of **Theorem 1** (`thm:noepsilon`): for any fixed `ε > 0`, a
circuit producing `x` with probability at least `ε` can be amplified by parallel repetition and a
reversible empirical frequency selector (`pickTopJ`) to succeed with probability at least
`1 - r⁻¹ ^ N` (for an explicit base `r = r(ε) > 1` and `N = K(ε) * (|x| + 1)`), with at most
constant additive description overhead `c(ε)` and polynomial simulation overhead in the runtime.
-/

public section

namespace Papers.arxiv_2510_01953

open Cslib Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Cslib.Quantum Cslib.Complexity
open Cslib.Circuits Cslib.Circuits.Boolean
open Turing.MultiTapeTM Finset

private theorem polyEq {α β : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool}
    {f : α → β} (g : α → β) (hf : ComputableInPolyTime f ea eb) (h : ∀ x, f x = g x) :
    ComputableInPolyTime g ea eb := by
  rwa [← funext h]

/-! ### Reversible Selector Evaluation & Amplified Output Probability -/

private def toAmpBasis (N n w : ℕ) (code : List (Op × List ℕ) × List ℕ)
    (u : Fin N → Fin w → Bool) : Fin (ampWidth N n w code) → Bool := fun j =>
  let base := n + ampM N n code
  if h : base ≤ j.1 ∧ j.1 < base + N * w then
    let q := j.1 - base
    if hw : 0 < w then
      have hlt : q / w < N :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.sub_lt_left_of_lt_add h.1 h.2)
      u ⟨q / w, hlt⟩ ⟨q % w, Nat.mod_lt q hw⟩
    else false
  else false

private theorem toAmpBasis_comp_block {N n w : ℕ} (hw : 0 < w)
    (code : List (Op × List ℕ) × List ℕ) (u : Fin N → Fin w → Bool) (k : Fin N)
    (hblock : n + ampM N n code + k.1 * w + w ≤ ampWidth N n w code) :
    toAmpBasis N n w code u ∘ blockEmb (n + ampM N n code + k.1 * w) hblock = u k := by
  funext i
  dsimp only [Function.comp_apply, toAmpBasis]
  have hval : (blockEmb (n + ampM N n code + k.1 * w) hblock i).1 =
      n + ampM N n code + k.1 * w + i.1 := by
    simp [blockEmb_apply_val]; omega
  have hk_lt : k.1 * w + i.1 < N * w := by
    have := Nat.mul_le_mul_right w k.2
    linarith [i.2]
  have hband : n + ampM N n code ≤ (blockEmb (n + ampM N n code + k.1 * w) hblock i).1 ∧
      (blockEmb (n + ampM N n code + k.1 * w) hblock i).1 < n + ampM N n code + N * w := by
    rw [hval]
    exact ⟨by omega, by omega⟩
  rw [dite_eq_left hband, dite_eq_left hw]
  have hsub : (blockEmb (n + ampM N n code + k.1 * w) hblock i).1 - (n + ampM N n code) =
      w * k.1 + i.1 := by
    rw [hval]; ring_nf; omega
  have hdiv : ((blockEmb (n + ampM N n code + k.1 * w) hblock i).1 - (n + ampM N n code)) / w =
      k.1 := by
    rw [hsub, Nat.mul_add_div hw, Nat.div_eq_of_lt i.2, add_zero]
  have hmod : ((blockEmb (n + ampM N n code + k.1 * w) hblock i).1 - (n + ampM N n code)) % w =
      i.1 := by
    rw [hsub, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt i.2]
  congr 1 <;> exact Fin.ext (by first | exact hdiv | exact hmod)

private theorem readBit_toAmpBasis_lt (N n w : ℕ) (code : List (Op × List ℕ) × List ℕ)
    (u : Fin N → Fin w → Bool) {p : ℕ} (hp : p < n + ampM N n code) :
    readBit (toAmpBasis N n w code u) p = false := by
  rw [readBit_of_lt _ (by rw [ampWidth_eq]; omega)]
  dsimp only [toAmpBasis]
  rw [dite_eq_right (by omega)]

private theorem readBit_classicalRun_ampPostCodes {N n w : ℕ} (hnw : n ≤ w) (hw : 0 < w)
    (param : AmpParam) (hparam : param.1.1 = N ∧ param.1.2 = n)
    (u : Fin N → Fin w → Bool) (i : ℕ) (hi : i < n) :
    let code := ampPickCode param
    readBit (GateCode.classicalRun (ampPostCodes N n w code) (toAmpBasis N n w code u)) i =
      (pickTopJ N n param.2.1 param.2.2
        (List.ofFn fun k : Fin N => List.ofFn fun j : Fin n =>
          u k ⟨j.1, lt_of_lt_of_le j.2 hnw⟩).flatten).getD i false := by
  intro code
  set W := ampWidth N n w code
  set M := ampM N n code
  have hW_eq : W = n + M + N * w := rfl
  have hM_eq : M = N * n + code.1.length + 1 := rfl
  set copyOut : List GateCode := (List.range N).flatMap fun k =>
    (List.range n).map fun j => (false, n + k * n + j, [n + M + k * w + j])
  set revComp : List GateCode :=
    (Reversible.codes (N * n) (N * n + code.1.length) code.1).map (GateCode.shift n)
  set copyAns : List GateCode := (List.range n).map fun j =>
    (false, j, [n + Reversible.outQubit (N * n + code.1.length) (code.2.getD j 0)])
  set Y0 := toAmpBasis N n w code u
  set Y1 := GateCode.classicalRun copyOut Y0
  set Y2 := GateCode.classicalRun revComp Y1
  have hcopyOut_noread : ∀ g ∈ copyOut, ∀ g' ∈ copyOut,
      GateCode.target g ∉ GateCode.controls g' := by
    intro g hg g' hg'
    simp only [copyOut, List.mem_flatMap, List.mem_map, List.mem_range] at hg hg'
    obtain ⟨k, hk, j, hj, rfl⟩ := hg
    obtain ⟨k', _, j', _, rfl⟩ := hg'
    simp only [GateCode.target_mk, GateCode.controls_mk, List.mem_cons, List.not_mem_nil, or_false]
    have : k * n + j < N * n := by nlinarith
    omega
  let zvec : List Bool := (List.ofFn fun k : Fin N =>
    List.ofFn fun j : Fin n => u k ⟨j.1, lt_of_lt_of_le j.2 hnw⟩).flatten
  have hzvec_len : zvec.length = N * n := by
    rw [List.length_flatten, List.map_ofFn]
    simp only [Function.comp_def, List.length_ofFn, List.sum_ofFn, Finset.sum_const,
      Finset.card_fin, smul_eq_mul]
  have hY1_lt_n : ∀ q < n, readBit Y1 q = false := by
    intro q hq
    rw [GateCode.readBit_classicalRun_of_forall_ne (fun g hg => by
      simp only [copyOut, List.mem_flatMap, List.mem_map, List.mem_range] at hg
      obtain ⟨k, _, j, _, rfl⟩ := hg
      simp only [GateCode.target_mk]
      omega), readBit_toAmpBasis_lt _ _ _ _ _ (by omega)]
  have hY1_mid : ∀ p < M, readBit Y1 (p + n) = zvec.getD p false := by
    intro p hpM
    by_cases hp : p < N * n
    · have hn0 : n ≠ 0 := by rintro rfl; simp at hp
      set k₀ := p / n
      set j₀ := p % n
      have hk₀ : k₀ < N := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hj₀ : j₀ < n := Nat.mod_lt p (Nat.pos_of_ne_zero hn0)
      have hdm := Nat.div_add_mod p n
      rw [Nat.mul_comm n k₀] at hdm
      have hpn_eq : p + n = n + k₀ * n + j₀ := by omega
      set g : GateCode := (false, n + k₀ * n + j₀, [n + M + k₀ * w + j₀])
      have hg_mem : g ∈ copyOut := List.mem_flatMap.mpr ⟨k₀, List.mem_range.mpr hk₀,
        List.mem_map.mpr ⟨j₀, List.mem_range.mpr hj₀, rfl⟩⟩
      have hlt_all : ∀ g' ∈ copyOut, GateCode.target g' < W := by
        intro g' hg'
        simp only [copyOut, List.mem_flatMap, List.mem_map, List.mem_range] at hg'
        obtain ⟨k', hk', j', hj', rfl⟩ := hg'
        have : k' * n + j' < N * n := by nlinarith
        simp only [GateCode.target_mk]
        omega
      have hrun_mem := GateCode.readBit_classicalRun_of_mem hlt_all
        (nodup_targets_copyOut N n M w) hcopyOut_noread Y0 hg_mem
      have hg_tgt : GateCode.target g = p + n := hpn_eq.symm
      rw [hg_tgt] at hrun_mem
      rw [show Y1 = GateCode.classicalRun copyOut Y0 from rfl, hrun_mem,
        readBit_toAmpBasis_lt _ _ _ _ _ (by omega), Bool.false_xor]
      simp only [g, GateCode.controls_mk, List.all_cons, List.all_nil, Bool.and_true]
      have hread_Y0 : readBit Y0 (n + M + k₀ * w + j₀) =
          u ⟨k₀, hk₀⟩ ⟨j₀, lt_of_lt_of_le hj₀ hnw⟩ := by
        have hlt_W : n + M + k₀ * w + j₀ < W := by
          have : k₀ * w + w ≤ N * w := by have := Nat.mul_le_mul_right w hk₀; linarith
          have : j₀ < w := lt_of_lt_of_le hj₀ hnw
          omega
        rw [readBit_of_lt _ hlt_W]
        dsimp only [Y0, toAmpBasis]
        have hlt_sub : k₀ * w + j₀ < N * w := by
          have : k₀ * w + w ≤ N * w := by have := Nat.mul_le_mul_right w hk₀; linarith
          have : j₀ < w := lt_of_lt_of_le hj₀ hnw
          omega
        rw [dite_eq_left (by omega), dite_eq_left hw]
        have hsub : n + M + k₀ * w + j₀ - (n + ampM N n code) = w * k₀ + j₀ := by
          change n + M + k₀ * w + j₀ - (n + M) = w * k₀ + j₀
          ring_nf; omega
        have hdiv : (n + M + k₀ * w + j₀ - (n + ampM N n code)) / w = k₀ := by
          rw [hsub, Nat.mul_add_div hw, Nat.div_eq_of_lt (lt_of_lt_of_le hj₀ hnw), add_zero]
        have hmod : (n + M + k₀ * w + j₀ - (n + ampM N n code)) % w = j₀ := by
          rw [hsub, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (lt_of_lt_of_le hj₀ hnw)]
        congr 1 <;> exact Fin.ext (by first | exact hdiv | exact hmod)
      rw [hread_Y0]
      have hzget : zvec.getD p false = u ⟨k₀, hk₀⟩ ⟨j₀, lt_of_lt_of_le hj₀ hnw⟩ := by
        have hp_lt_zvec : p < zvec.length := by omega
        rw [List.getD_eq_getElem _ _ hp_lt_zvec]
        let F : Fin N → List Bool := fun k =>
          List.ofFn fun j : Fin n => u k ⟨j.1, lt_of_lt_of_le j.2 hnw⟩
        have hchunk : chunkBits N n zvec = List.ofFn F :=
          chunkBits_of_flatten (n := n) F fun _ => by simp [F]
        have htake : (zvec.drop (k₀ * n)).take n = F ⟨k₀, hk₀⟩ := by
          calc (zvec.drop (k₀ * n)).take n
              = (chunkBits N n zvec)[k₀]'(by
                  simp only [chunkBits_eq, List.length_map, List.length_range]; exact hk₀) := by
                simp only [chunkBits_eq, List.getElem_map, List.getElem_range]
            _ = (List.ofFn F)[k₀]'(by simp only [List.length_ofFn]; exact hk₀) := by
                simp only [hchunk]
            _ = F ⟨k₀, hk₀⟩ := by simp only [List.getElem_ofFn]
        have hdrop_get : zvec[p] =
            ((zvec.drop (k₀ * n)).take n)[j₀]'(by
              rw [htake]; simp only [F, List.length_ofFn]; exact hj₀) := by
          rw [List.getElem_take, List.getElem_drop]
          congr 1
          linarith
        rw [hdrop_get]
        simp only [htake, F, List.getElem_ofFn]
      exact hzget.symm
    · have hnone : zvec.getD p false = false := List.getD_eq_default zvec false (by omega)
      rw [hnone, show Y1 = GateCode.classicalRun copyOut Y0 from rfl,
        GateCode.readBit_classicalRun_of_forall_ne (fun g hg => by
          simp only [copyOut, List.mem_flatMap, List.mem_map, List.mem_range] at hg
          obtain ⟨k, hk, j, hj, rfl⟩ := hg
          have : k * n + j < N * n := by nlinarith
          simp only [GateCode.target_mk]
          omega), readBit_toAmpBasis_lt _ _ _ _ _ (by omega)]
  let Y1_sub : Fin M → Bool := fun p => readBit Y1 (p.1 + n)
  have hY1_sub_eq : ∀ p, readBit Y1_sub p = zvec.getD p false := by
    intro p
    by_cases hp : p < M
    · rw [readBit_of_lt _ hp]
      exact hY1_mid p hp
    · rw [readBit_of_le _ (not_lt.mp hp), List.getD_eq_default zvec false (by omega)]
  have hY2_lt_n : ∀ q < n, readBit Y2 q = false := by
    intro q hq
    rw [show Y2 = GateCode.classicalRun revComp Y1 from rfl,
      GateCode.readBit_classicalRun_of_forall_ne (fun g hg => by
        obtain ⟨g₀, _, rfl⟩ := List.mem_map.mp hg
        simp only [GateCode.shift, GateCode.target_mk]
        omega), hY1_lt_n q hq]
  have hY2_mid : ∀ p < M,
      readBit Y2 (p + n) = (evalCode interpretation false zvec code.1).getD p false := by
    intro p hpM
    have hrev_wf : ∀ g ∈ Reversible.codes (N * n) (N * n + code.1.length) code.1,
        g.WellFormed M := fun g hg =>
      (Reversible.isClassical_codes (W := M) (n := N * n) (z := N * n + code.1.length)
        (gates := code.1) le_rfl (by omega) g hg).2
    rw [show Y2 = GateCode.classicalRun revComp Y1 from rfl,
      readBit_classicalRun_shift_of_wellFormed (by omega) hrev_wf Y1 Y1_sub
        (fun q hq => by rw [readBit_of_lt _ hq]) hpM,
      Reversible.readBit_classicalRun_codes le_rfl (by omega) hzvec_len hY1_sub_eq p]
  have hrun_split : GateCode.classicalRun (ampPostCodes N n w code) (toAmpBasis N n w code u) =
      GateCode.classicalRun copyAns Y2 := by
    rw [ampPostCodes_eq, GateCode.classicalRun_append, GateCode.classicalRun_append]
  rw [hrun_split]
  set g_out : GateCode :=
    (false, i, [n + Reversible.outQubit (N * n + code.1.length) (code.2.getD i 0)])
  have hg_out_mem : g_out ∈ copyAns := List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  have hcopyAns_hlt : ∀ g' ∈ copyAns, GateCode.target g' < W := by
    intro g' hg'
    obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hg'
    have := List.mem_range.mp hj'
    simp only [GateCode.target_mk]
    omega
  have hcopyAns_nd : (copyAns.map GateCode.target).Nodup := by
    have : copyAns.map GateCode.target = List.range n := by
      simp [copyAns, List.map_map, Function.comp_def]
    rw [this]
    exact List.nodup_range
  have hcopyAns_noread : ∀ g₁ ∈ copyAns, ∀ g₂ ∈ copyAns,
      GateCode.target g₁ ∉ GateCode.controls g₂ := by
    intro g₁ hg₁ g₂ hg₂
    obtain ⟨j₁, hj₁, rfl⟩ := List.mem_map.mp hg₁
    obtain ⟨j₂, hj₂, rfl⟩ := List.mem_map.mp hg₂
    simp only [GateCode.target_mk, GateCode.controls_mk, List.mem_cons, List.not_mem_nil, or_false]
    have := List.mem_range.mp hj₁
    omega
  have hfin_out := GateCode.readBit_classicalRun_of_mem hcopyAns_hlt hcopyAns_nd hcopyAns_noread Y2
    hg_out_mem
  have ho_lt_M : Reversible.outQubit (N * n + code.1.length) (code.2.getD i 0) < M := by
    have : Reversible.outQubit (N * n + code.1.length) (code.2.getD i 0) ≤
        N * n + code.1.length := Nat.min_le_left _ _
    omega
  rw [show GateCode.target g_out = i from rfl] at hfin_out
  rw [hfin_out, hY2_lt_n i hi, Bool.false_xor]
  simp only [g_out, GateCode.controls_mk, List.all_cons, List.all_nil, Bool.and_true]
  rw [show n + Reversible.outQubit (N * n + code.1.length) (code.2.getD i 0) =
    Reversible.outQubit (N * n + code.1.length) (code.2.getD i 0) + n from Nat.add_comm _ _,
    hY2_mid _ ho_lt_M]
  have hout_eval : (evalCode interpretation false zvec code.1).getD
      (Reversible.outQubit (N * n + code.1.length) (code.2.getD i 0)) false =
      evalOutput zvec code.1 (code.2.getD i 0) := by
    unfold Reversible.outQubit evalOutput
    have helen : (evalCode interpretation false zvec code.1).length = N * n + code.1.length := by
      rw [length_evalCode, hzvec_len]
    rcases le_or_gt (N * n + code.1.length) (code.2.getD i 0) with hle | hlt
    · rw [min_eq_left hle, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by rw [helen]), List.getElem?_eq_none (by rw [helen]; exact hle)]
    · rw [min_eq_right hlt.le]
  rw [hout_eval]
  let y_in : Fin (param.1.1 * param.1.2) → Bool := fun idx =>
    zvec[idx.1]'(calc idx.1 < param.1.1 * param.1.2 := idx.2
      _ = N * n := by rw [hparam.1, hparam.2]
      _ = zvec.length := hzvec_len.symm)
  have hzvec_cast : List.ofFn y_in = zvec := by
    refine List.ext_getElem (by simp [hzvec_len, hparam.1, hparam.2]) fun q h₁ h₂ => by
      simp [y_in]
  have heval_circuit := ampPickCode_evalOutput param y_in ⟨i, by rw [hparam.2]; exact hi⟩
  rw [hzvec_cast] at heval_circuit
  dsimp only [code]
  rw [heval_circuit]
  change (pickTopJ param.1.1 param.1.2 param.2.1 param.2.2 zvec).getD i false = _
  simp only [hparam.1, hparam.2]
  rfl

private theorem sum_mul_prod_fiberwise' {α κ R : Type*} [Fintype α] [Fintype κ] [DecidableEq κ]
    [CommSemiring R] {k : ℕ} (φ : α → κ) (f : α → R) (G : (Fin k → κ) → R) :
    ∑ y : Fin k → α, G (fun j => φ (y j)) * ∏ j, f (y j) =
      ∑ b : Fin k → κ, G b * ∏ j, ∑ z ∈ Finset.univ.filter (fun z => φ z = b j), f z := by
  simp_rw [Finset.prod_univ_sum, Finset.mul_sum]
  rw [← Finset.sum_fiberwise Finset.univ (fun y : Fin k → α => fun j => φ (y j))]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hset : Fintype.piFinset (fun j => Finset.univ.filter fun z => φ z = b j) =
      Finset.univ.filter fun y : Fin k → α => (fun j => φ (y j)) = b := by
    ext y
    simp [Fintype.mem_piFinset, funext_iff]
  rw [hset]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [(Finset.mem_filter.mp hy).2]

private theorem outputProb_ampCodes_ge_of_tail {N n w : ℕ} (hnw : n ≤ w) (hw : 0 < w)
    (gs : List GateCode) (hgs : ∀ g ∈ gs, g.WellFormed w)
    (param : AmpParam) (hparam : param.1.1 = N ∧ param.1.2 = n)
    (x : List Bool) (hx : x.length = n)
    (L : Finset (Fin n → Bool)) (hj : param.2.1 = L.card)
    (thresh err : ℝ) (hthresh : 0 ≤ thresh)
    (x₀ : Fin n → Bool) (hx₀ : List.ofFn x₀ = x) (hxL : x₀ ∈ L)
    (ha_def : param.2.2 = (L.filter fun z =>
      Cslib.BitString.binaryValue (List.ofFn z) <
        Cslib.BitString.binaryValue (List.ofFn x₀)).card)
    (herr : ((Cslib.Probability.PMF.pi (fun _ : Fin N =>
        (Circuit.measure (Circuit.ofCodes w gs) (inputState w [])).map
          (fun y : Fin w → Bool =>
            fun j : Fin n => y ⟨j.1, lt_of_lt_of_le j.2 hnw⟩))).toOuterMeasure
      {ω : Fin N → Fin n → Bool |
        ¬ ((∀ z ∈ L, (N : ℝ) * thresh <
              ((Finset.univ.filter fun m => ω m = z).card : ℝ)) ∧
           (∀ z ∉ L, ((Finset.univ.filter fun m => ω m = z).card : ℝ) <
              (N : ℝ) * thresh))}).toReal ≤ err) :
    1 - err ≤ QuantumCircuitDesc.outputProb
      (ampWidth N n w (ampPickCode param), ampCodes N n w (ampPickCode param) gs) x := by
  set code := ampPickCode param
  set W := ampWidth N n w code
  set D : PMF (Fin n → Bool) := (Circuit.measure (Circuit.ofCodes w gs) (inputState w [])).map
    (fun y : Fin w → Bool => fun j : Fin n => y ⟨j.1, lt_of_lt_of_le j.2 hnw⟩)
  set P := Cslib.Probability.PMF.pi (fun _ : Fin N => D)
  let a (z : Fin w → Bool) : ℂ := (Circuit.run (Circuit.ofCodes w gs) (inputState w [])).ofLp z
  have hblocks_le (k : Fin N) : n + ampM N n code + k.1 * w + w ≤ W := by
    have : k.1 * w + w ≤ N * w := by have := Nat.mul_le_mul_right w k.2; linarith
    dsimp only [W]; rw [ampWidth_eq]
    omega
  let eBlock (k : Fin N) : Fin w ↪ Fin W :=
    blockEmb (n + ampM N n code + k.1 * w) (hblocks_le k)
  have hcopies : Circuit.ofCodes W (ampCopies N n w code gs) =
      ((List.finRange N).map eBlock).flatMap (Circuit.mapWires · (Circuit.ofCodes w gs)) := by
    rw [ampCopies_eq, Circuit.ofCodes_flatMap, ← List.map_coe_finRange_eq_range,
      List.flatMap_map, List.flatMap_map]
    congr 1 with k : 1
    exact Circuit.ofCodes_map_shift _ hgs
  have hdisj : ((List.finRange N).map eBlock).Pairwise fun e e' => ∀ i i', e i ≠ e' i' := by
    rw [List.pairwise_map]
    refine (List.nodup_finRange _).imp fun {k k'} hkk' i i' h => ?_
    have hval := congrArg Fin.val h
    simp only [eBlock, blockEmb_apply_val] at hval
    have hlt : k.1 = k'.1 := by
      rcases lt_trichotomy k.1 k'.1 with h1 | h1 | h1
      · have : k.1 * w + w ≤ k'.1 * w := by
          have := Nat.mul_le_mul_right w (show k.1 + 1 ≤ k'.1 by omega); linarith
        omega
      · exact h1
      · have : k'.1 * w + w ≤ k.1 * w := by
          have := Nat.mul_le_mul_right w (show k'.1 + 1 ≤ k.1 by omega); linarith
        omega
    exact hkk' (Fin.ext hlt)
  have hamp (Y : Fin W → Bool) :
      (Circuit.run (Circuit.ofCodes W (ampCopies N n w code gs)) (inputState W [])).ofLp Y =
        if ∀ p, (∀ e ∈ (List.finRange N).map eBlock, ∀ i, e i ≠ p) → Y p = false then
          ∏ k : Fin N, a (Y ∘ eBlock k) else 0 := by
    rw [Circuit.run, Circuit.eval_ket_apply, hcopies,
      Circuit.matrix_flatMap_mapWires _ _ hdisj, List.map_map, ← Fin.prod_univ_def]
    have hcond : (∀ p, (∀ e ∈ (List.finRange N).map eBlock, ∀ i, e i ≠ p) →
          Y p = inputState W [] p) ↔
        (∀ p, (∀ e ∈ (List.finRange N).map eBlock, ∀ i, e i ≠ p) → Y p = false) := by
      simp [inputState]
    refine if_congr hcond (Finset.prod_congr rfl fun k _ => ?_) rfl
    simp only [Function.comp_apply, a, Circuit.run, Circuit.eval_ket_apply]
    have hIn : inputState W [] ∘ eBlock k = inputState w [] := by
      funext i; simp [inputState]
    rw [hIn]
  have hequiv_cond (Y : Fin W → Bool) :
      (∀ p, (∀ e ∈ (List.finRange N).map eBlock, ∀ i, e i ≠ p) → Y p = false) ↔
        ∃ u : Fin N → Fin w → Bool, Y = toAmpBasis N n w code u := by
    constructor
    · intro hY
      refine ⟨fun k => Y ∘ eBlock k, funext fun j => ?_⟩
      dsimp only [toAmpBasis]
      by_cases hband : n + ampM N n code ≤ j.1 ∧ j.1 < n + ampM N n code + N * w
      · rw [dite_eq_left hband, dite_eq_left hw]
        set q := j.1 - (n + ampM N n code)
        have hq : q < N * w := by omega
        have hk : q / w < N := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hi : q % w < w := Nat.mod_lt q hw
        have hj_eq : j = eBlock ⟨q / w, hk⟩ ⟨q % w, hi⟩ := by
          apply Fin.ext
          dsimp only [eBlock, blockEmb_apply_val]
          have := Nat.div_add_mod q w
          rw [Nat.mul_comm w (q / w)] at this
          omega
        conv_lhs => rw [hj_eq]
        rfl
      · rw [dite_eq_right hband]
        refine hY j fun e he i => ?_
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp he
        intro hij
        have hval := congrArg Fin.val hij
        simp only [eBlock, blockEmb_apply_val] at hval
        have hlt : k.1 * w + i.1 < N * w := by
          have := Nat.mul_le_mul_right w k.2; linarith [i.2]
        omega
    · rintro ⟨u, rfl⟩ j hj
      dsimp only [toAmpBasis]
      by_cases hband : n + ampM N n code ≤ j.1 ∧ j.1 < n + ampM N n code + N * w
      · set q := j.1 - (n + ampM N n code)
        have hq : q < N * w := by omega
        have hk : q / w < N := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hi : q % w < w := Nat.mod_lt q hw
        have hne := hj (eBlock ⟨q / w, hk⟩) (List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩)
          ⟨q % w, hi⟩
        exfalso; apply hne
        apply Fin.ext
        dsimp only [eBlock, blockEmb_apply_val]
        have := Nat.div_add_mod q w
        rw [Nat.mul_comm w (q / w)] at this
        omega
      · rw [dite_eq_right hband]
  have hprob_eq : QuantumCircuitDesc.outputProb (W, ampCodes N n w code gs) x =
      ∑ u : Fin N → Fin w → Bool,
        (if GateCode.classicalRun (ampPostCodes N n w code) (toAmpBasis N n w code u) ∈
            patternAt W ((List.range x.length).zip x) then
          ∏ k : Fin N, ‖a (u k)‖ ^ 2 else 0) := by
    rw [QuantumCircuitDesc.outputProb_eq, patternProb, ampCodes_eq, Circuit.ofCodes_append,
      Circuit.run, Quantum.Circuit.eval_append,
      Circuit.measureProb_eval_ofCodes (isClassical_ampPostCodes N n w hnw code)]
    simp only [Circuit.run] at hamp
    rw [← Finset.sum_filter]
    have heq_sum :
        ∑ Y ∈ Finset.univ.filter (fun Y => GateCode.classicalRun (ampPostCodes N n w code) Y ∈
            patternAt W ((List.range x.length).zip x)),
          ‖(Circuit.eval (Circuit.ofCodes W (ampCopies N n w code gs))
            (ket (inputState W []))).ofLp Y‖ ^ 2 =
        ∑ Y ∈ Finset.univ.filter (fun Y : Fin W → Bool => ∃ u, Y = toAmpBasis N n w code u),
          (if GateCode.classicalRun (ampPostCodes N n w code) Y ∈
              patternAt W ((List.range x.length).zip x) then
            ‖(Circuit.eval (Circuit.ofCodes W (ampCopies N n w code gs))
              (ket (inputState W []))).ofLp Y‖ ^ 2
          else 0) := by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun Y _ => ?_
      have h1 := hamp Y
      simp only [hequiv_cond Y] at h1
      rw [h1]
      split_ifs <;> simp
    rw [heq_sum]
    refine Finset.sum_nbij'
      (fun (Y : Fin W → Bool) => fun k => Y ∘ eBlock k)
      (fun (u : Fin N → Fin w → Bool) => toAmpBasis N n w code u)
      (fun _ _ => Finset.mem_univ _)
      (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, rfl⟩⟩)
      (fun Y hY => by
        obtain ⟨u, rfl⟩ := (Finset.mem_filter.mp hY).2
        congr 1; funext k; exact toAmpBasis_comp_block hw code u k (hblocks_le k))
      (fun u _ => by funext k; exact toAmpBasis_comp_block hw code u k (hblocks_le k))
      (fun Y hY => by
        obtain ⟨u, rfl⟩ := (Finset.mem_filter.mp hY).2
        rw [hamp, ite_eq_left (hequiv_cond _ |>.mpr ⟨u, rfl⟩)]
        have hu_eq : (fun k => toAmpBasis N n w code u ∘ eBlock k) = u := by
          funext k; exact toAmpBasis_comp_block hw code u k (hblocks_le k)
        rw [hu_eq]
        split_ifs
        · simp only [norm_prod, ← Finset.prod_pow]
          refine Finset.prod_congr rfl fun k _ => ?_
          rw [toAmpBasis_comp_block hw code u k (hblocks_le k)]
        · rfl)
  let φ (y : Fin w → Bool) : Fin n → Bool := fun j => y ⟨j.1, lt_of_lt_of_le j.2 hnw⟩
  have hDa (b : Fin n → Bool) :
      (∑ z ∈ Finset.univ.filter (fun z : Fin w → Bool => φ z = b), ‖a z‖ ^ 2) = (D b).toReal := by
    have hD_apply : D b = ∑ z : Fin w → Bool,
        if φ z = b then Circuit.measure (Circuit.ofCodes w gs) (inputState w []) z else 0 := by
      rw [PMF.map_apply, tsum_fintype]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases h : φ z = b
      · rw [ite_eq_left h, ite_eq_left h.symm]
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    rw [hD_apply, ENNReal.toReal_sum (fun z _ => by
      split_ifs
      · exact PMF.apply_ne_top _ _
      · exact ENNReal.zero_ne_top), Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs with hz
    · simp only [Circuit.measure, Circuit.run, a]
      rw [Quantum.measure_apply, ENNReal.toReal_ofReal (sq_nonneg _)]
    · simp
  let Good (ω : Fin N → Fin n → Bool) : Prop :=
    (∀ z ∈ L, (N : ℝ) * thresh < ((Finset.univ.filter fun m => ω m = z).card : ℝ)) ∧
    (∀ z ∉ L, ((Finset.univ.filter fun m => ω m = z).card : ℝ) < (N : ℝ) * thresh)
  have hgood_pat (u : Fin N → Fin w → Bool) (hu : Good (fun k => φ (u k))) :
      GateCode.classicalRun (ampPostCodes N n w code) (toAmpBasis N n w code u) ∈
        patternAt W ((List.range x.length).zip x) := by
    rw [mem_patternAt_zip_iff (fun q hq => by
      have := List.mem_range.mp hq
      dsimp only [W]; rw [ampWidth_eq, ampM_eq]; omega) (by simp)]
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
    have hin : i < n := by simpa [hx] using hi₁
    simp only [List.getElem_map, List.getElem_range]
    rw [readBit_classicalRun_ampPostCodes hnw hw param hparam u i hin]
    have hpick := pickTopJ_eq_of_separated L hj thresh hthresh x₀ hxL ha_def
      (fun k => φ (u k)) hu.1 hu.2
    change (pickTopJ N n param.2.1 param.2.2 _).getD i false = _ at *
    rw [hpick, hx₀, List.getD_eq_getElem _ _ (by omega)]
  have hlower_sum :
      ∑ ω : Fin N → Fin n → Bool, (if Good ω then ∏ k : Fin N, (D (ω k)).toReal else 0) ≤
        QuantumCircuitDesc.outputProb (W, ampCodes N n w code gs) x := by
    rw [hprob_eq]
    have hfib := sum_mul_prod_fiberwise' (k := N) φ (fun z => ‖a z‖ ^ 2)
      fun ω => if Good ω then (1 : ℝ) else 0
    simp only [ite_mul, one_mul, zero_mul] at hfib
    calc ∑ ω : Fin N → Fin n → Bool, (if Good ω then ∏ k : Fin N, (D (ω k)).toReal else 0)
        = ∑ ω : Fin N → Fin n → Bool,
            if Good ω then
              ∏ k : Fin N, ∑ z ∈ Finset.univ.filter (fun z => φ z = ω k), ‖a z‖ ^ 2
            else 0 := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          split_ifs
          · exact Finset.prod_congr rfl fun k _ => (hDa (ω k)).symm
          · rfl
      _ = ∑ u : Fin N → Fin w → Bool,
            if Good (fun k => φ (u k)) then ∏ k : Fin N, ‖a (u k)‖ ^ 2 else 0 := hfib.symm
      _ ≤ ∑ u : Fin N → Fin w → Bool,
            if GateCode.classicalRun (ampPostCodes N n w code) (toAmpBasis N n w code u) ∈
                patternAt W ((List.range x.length).zip x) then
              ∏ k : Fin N, ‖a (u k)‖ ^ 2 else 0 := by
          refine Finset.sum_le_sum fun u _ => ?_
          split_ifs with hg hpat
          · exact le_rfl
          · exact absurd (hgood_pat u hg) hpat
          · positivity
          · exact le_rfl
  have hsum_P : (∑ ω : Fin N → Fin n → Bool, ∏ k : Fin N, (D (ω k)).toReal) = 1 := by
    have hsumD : ∑ z : Fin n → Bool, D z = 1 := by simpa using D.tsum_coe
    have hone : ∑ z : Fin n → Bool, (D z).toReal = 1 := by
      rw [← ENNReal.toReal_sum (fun z _ => PMF.apply_ne_top D z), hsumD, ENNReal.toReal_one]
    rw [← Fintype.sum_pow (fun z : Fin n → Bool => (D z).toReal) N, hone, one_pow]
  have hfail_sum : ∑ ω : Fin N → Fin n → Bool,
      (if ¬ Good ω then ∏ k : Fin N, (D (ω k)).toReal else 0) ≤ err := by
    refine le_trans (le_of_eq ?_) herr
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have hmem : ω ∈ {ω : Fin N → Fin n → Bool |
        ¬ ((∀ z ∈ L, (N : ℝ) * thresh <
              ((Finset.univ.filter fun m => ω m = z).card : ℝ)) ∧
           (∀ z ∉ L, ((Finset.univ.filter fun m => ω m = z).card : ℝ) <
              (N : ℝ) * thresh))} ↔ ¬ Good ω := Iff.rfl
    by_cases hω : Good ω
    · rw [ite_eq_right (not_not_intro hω), ite_eq_right fun h => (hmem.mp h) hω]
    · rw [ite_eq_left hω, ite_eq_left (hmem.mpr hω)]
      dsimp only [P]
      rw [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
  have hsplit : ∑ ω : Fin N → Fin n → Bool, ∏ k : Fin N, (D (ω k)).toReal =
      (∑ ω : Fin N → Fin n → Bool, if Good ω then ∏ k : Fin N, (D (ω k)).toReal else 0) +
      (∑ ω : Fin N → Fin n → Bool, if ¬ Good ω then ∏ k : Fin N, (D (ω k)).toReal else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hω : Good ω <;> simp [hω]
  linarith

/-! ### Polynomial-Time Compilation of the Amplified Circuit & Theorem 1 -/

private noncomputable def buildAmpQC (p : AmpParam × QuantumCircuitDesc) : QCOutputDesc :=
  let code := ampPickCode p.1
  (p.1.1.2, (ampWidth p.1.1.1 p.1.1.2 p.2.1 code, ampCodes p.1.1.1 p.1.1.2 p.2.1 code p.2.2))

@[fun_prop]
private theorem computableInPolyTime_ampPickCode_fst :
    ComputableInPolyTime (fun p : AmpParam × QuantumCircuitDesc => ampPickCode p.1)
      (encPair encAmpP encQuantumCircuit) encCode :=
  computableInPolyTime_ampPickCode.comp (ComputableInPolyTime.fst encAmpP encQuantumCircuit)

private theorem computableInPolyTime_ampM :
    ComputableInPolyTime
      (fun p : AmpParam × QuantumCircuitDesc => ampM p.1.1.1 p.1.1.2 (ampPickCode p.1))
      (encPair encAmpP encQuantumCircuit) encUnary := by
  simp_rw [ampM_eq]
  fun_prop

private theorem computableInPolyTime_ampCopies :
    ComputableInPolyTime
      (fun p : AmpParam × QuantumCircuitDesc =>
        ampCopies p.1.1.1 p.1.1.2 p.2.1 (ampPickCode p.1) p.2.2)
      (encPair encAmpP encQuantumCircuit) (encList encGateCode) := by
  let encIn := encPair encAmpP encQuantumCircuit
  have hinner : ComputableInPolyTime
      (fun q : (AmpParam × QuantumCircuitDesc) × ℕ =>
        q.1.2.2.map (GateCode.shift
          (q.1.1.1.2 + ampM q.1.1.1.1 q.1.1.1.2 (ampPickCode q.1.1) + q.2 * q.1.2.1)))
      (encPair encIn encUnary) (encList encGateCode) := by
    have hgs : ComputableInPolyTime (fun q : (AmpParam × QuantumCircuitDesc) × ℕ => q.1.2.2)
        (encPair encIn encUnary) (encList encGateCode) := by fun_prop
    have hm : ComputableInPolyTime
        (fun q : (AmpParam × QuantumCircuitDesc) × ℕ =>
          q.1.2.2.map fun g =>
            let off := q.1.1.1.2 + ampM q.1.1.1.1 q.1.1.1.2 (ampPickCode q.1.1) + q.2 * q.1.2.1
            (g.1, g.2.1 + off, g.2.2.map (· + off)))
        (encPair encIn encUnary) (encList encGateCode) := by
      refine ComputableInPolyTime.mapWithInput hgs ?_
      have hb : ComputableInPolyTime
          (fun r : ((AmpParam × QuantumCircuitDesc) × ℕ) × GateCode => r.2.1)
          (encPair (encPair encIn encUnary) encGateCode) encBool := by fun_prop
      have ho : ComputableInPolyTime
          (fun r : ((AmpParam × QuantumCircuitDesc) × ℕ) × GateCode =>
            r.1.1.1.1.2 + ampM r.1.1.1.1.1 r.1.1.1.1.2 (ampPickCode r.1.1.1) + r.1.2 * r.1.1.2.1)
          (encPair (encPair encIn encUnary) encGateCode) encUnary := by
        simp_rw [ampM_eq]
        fun_prop
      have ht : ComputableInPolyTime
          (fun r : ((AmpParam × QuantumCircuitDesc) × ℕ) × GateCode =>
            r.2.2.1 + (r.1.1.1.1.2 + ampM r.1.1.1.1.1 r.1.1.1.1.2 (ampPickCode r.1.1.1) +
              r.1.2 * r.1.1.2.1))
          (encPair (encPair encIn encUnary) encGateCode) encUnary :=
        ComputableInPolyTime.unary_add.comp ((by fun_prop : ComputableInPolyTime
          (fun r : ((AmpParam × QuantumCircuitDesc) × ℕ) × GateCode => r.2.2.1)
          (encPair (encPair encIn encUnary) encGateCode) encUnary).prod ho)
      have hc : ComputableInPolyTime
          (fun r : ((AmpParam × QuantumCircuitDesc) × ℕ) × GateCode =>
            r.2.2.2.map (· + (r.1.1.1.1.2 + ampM r.1.1.1.1.1 r.1.1.1.1.2 (ampPickCode r.1.1.1) +
              r.1.2 * r.1.1.2.1)))
          (encPair (encPair encIn encUnary) encGateCode) (encList encUnary) := by
        refine ComputableInPolyTime.mapWithInput (by fun_prop) ?_
        exact ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.snd (encPair (encPair encIn encUnary) encGateCode) encUnary).prod
            (ho.comp (ComputableInPolyTime.fst
              (encPair (encPair encIn encUnary) encGateCode) encUnary)))
      exact hb.prod (ht.prod hc)
    exact polyEq _ hm fun q => rfl
  exact ComputableInPolyTime.flatMapWithInput
    (ComputableInPolyTime.range.comp (by fun_prop)) hinner

private theorem computableInPolyTime_ampCopyIn :
    ComputableInPolyTime
      (fun p : AmpParam × QuantumCircuitDesc =>
        (List.range p.1.1.1).flatMap fun k =>
          (List.range p.1.1.2).map fun i =>
            ((false, p.1.1.2 + k * p.1.1.2 + i,
              [p.1.1.2 + ampM p.1.1.1 p.1.1.2 (ampPickCode p.1) + k * p.2.1 + i]) : GateCode))
      (encPair encAmpP encQuantumCircuit) (encList encGateCode) := by
  let encIn := encPair encAmpP encQuantumCircuit
  refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp (by fun_prop)) ?_
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp (by fun_prop)) ?_
  have hb : ComputableInPolyTime
      (fun _ : ((AmpParam × QuantumCircuitDesc) × ℕ) × ℕ => false)
      (encPair (encPair encIn encUnary) encUnary) encBool := .const false
  have ht : ComputableInPolyTime
      (fun r : ((AmpParam × QuantumCircuitDesc) × ℕ) × ℕ =>
        r.1.1.1.1.2 + r.1.2 * r.1.1.1.1.2 + r.2)
      (encPair (encPair encIn encUnary) encUnary) encUnary := by fun_prop
  have hM' : ComputableInPolyTime
      (fun r : ((AmpParam × QuantumCircuitDesc) × ℕ) × ℕ =>
        ampM r.1.1.1.1.1 r.1.1.1.1.2 (ampPickCode r.1.1.1))
      (encPair (encPair encIn encUnary) encUnary) encUnary :=
    computableInPolyTime_ampM.comp ((ComputableInPolyTime.fst encIn encUnary).comp
      (ComputableInPolyTime.fst (encPair encIn encUnary) encUnary))
  have ha : ComputableInPolyTime
      (fun r : ((AmpParam × QuantumCircuitDesc) × ℕ) × ℕ => r.1.1.1.1.2)
      (encPair (encPair encIn encUnary) encUnary) encUnary := by fun_prop
  have hmul : ComputableInPolyTime
      (fun r : ((AmpParam × QuantumCircuitDesc) × ℕ) × ℕ => r.1.2 * r.1.1.2.1)
      (encPair (encPair encIn encUnary) encUnary) encUnary := by fun_prop
  have hr2 : ComputableInPolyTime
      (fun r : ((AmpParam × QuantumCircuitDesc) × ℕ) × ℕ => r.2)
      (encPair (encPair encIn encUnary) encUnary) encUnary := by fun_prop
  have hcVal : ComputableInPolyTime
      (fun r : ((AmpParam × QuantumCircuitDesc) × ℕ) × ℕ =>
        r.1.1.1.1.2 + ampM r.1.1.1.1.1 r.1.1.1.1.2 (ampPickCode r.1.1.1) +
          r.1.2 * r.1.1.2.1 + r.2)
      (encPair (encPair encIn encUnary) encUnary) encUnary :=
    ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_add.comp
        ((ComputableInPolyTime.unary_add.comp (ha.prod hM')).prod hmul)).prod hr2)
  have hc : ComputableInPolyTime
      (fun r : ((AmpParam × QuantumCircuitDesc) × ℕ) × ℕ =>
        [r.1.1.1.1.2 + ampM r.1.1.1.1.1 r.1.1.1.1.2 (ampPickCode r.1.1.1) +
          r.1.2 * r.1.1.2.1 + r.2])
      (encPair (encPair encIn encUnary) encUnary) (encList encUnary) :=
    (ComputableInPolyTime.cons encUnary).comp (hcVal.prod (.const []))
  exact hb.prod (ht.prod hc)

private theorem computableInPolyTime_ampRev :
    ComputableInPolyTime
      (fun p : AmpParam × QuantumCircuitDesc =>
        (Reversible.codes (p.1.1.1 * p.1.1.2)
          (p.1.1.1 * p.1.1.2 + (ampPickCode p.1).1.length) (ampPickCode p.1).1).map
          (GateCode.shift p.1.1.2))
      (encPair encAmpP encQuantumCircuit) (encList encGateCode) := by
  let encIn := encPair encAmpP encQuantumCircuit
  have hc : ComputableInPolyTime
      (fun p : AmpParam × QuantumCircuitDesc =>
        Reversible.codes (p.1.1.1 * p.1.1.2)
          (p.1.1.1 * p.1.1.2 + (ampPickCode p.1).1.length) (ampPickCode p.1).1)
      encIn (encList encGateCode) :=
    Reversible.computableInPolyTime_codes (enc := encIn)
      (n := fun p : AmpParam × QuantumCircuitDesc => p.1.1.1 * p.1.1.2)
      (z := fun p : AmpParam × QuantumCircuitDesc =>
        p.1.1.1 * p.1.1.2 + (ampPickCode p.1).1.length)
      (gates := fun p : AmpParam × QuantumCircuitDesc => (ampPickCode p.1).1)
      (by fun_prop) (by fun_prop) (by fun_prop)
  have hm : ComputableInPolyTime
      (fun p : AmpParam × QuantumCircuitDesc =>
        (Reversible.codes (p.1.1.1 * p.1.1.2)
          (p.1.1.1 * p.1.1.2 + (ampPickCode p.1).1.length) (ampPickCode p.1).1).map
          fun g : GateCode => (g.1, g.2.1 + p.1.1.2, g.2.2.map (· + p.1.1.2)))
      encIn (encList encGateCode) := by
    refine ComputableInPolyTime.mapWithInput hc ?_
    have hb : ComputableInPolyTime
        (fun q : (AmpParam × QuantumCircuitDesc) × GateCode => q.2.1)
        (encPair encIn encGateCode) encBool := by fun_prop
    have ht : ComputableInPolyTime
        (fun q : (AmpParam × QuantumCircuitDesc) × GateCode => q.2.2.1 + q.1.1.1.2)
        (encPair encIn encGateCode) encUnary := by fun_prop
    have hcs : ComputableInPolyTime
        (fun q : (AmpParam × QuantumCircuitDesc) × GateCode => q.2.2.2.map (· + q.1.1.1.2))
        (encPair encIn encGateCode) (encList encUnary) :=
      ComputableInPolyTime.mapWithInput (by fun_prop) (by fun_prop)
    exact hb.prod (ht.prod hcs)
  exact polyEq _ hm fun _ => rfl

private theorem computableInPolyTime_ampCopyAns :
    ComputableInPolyTime
      (fun p : AmpParam × QuantumCircuitDesc =>
        (List.range p.1.1.2).map fun i =>
          ((false, i, [p.1.1.2 + Reversible.outQubit
            (p.1.1.1 * p.1.1.2 + (ampPickCode p.1).1.length)
            ((ampPickCode p.1).2.getD i 0)]) : GateCode))
      (encPair encAmpP encQuantumCircuit) (encList encGateCode) := by
  let encIn := encPair encAmpP encQuantumCircuit
  have houtQ : ComputableInPolyTime
      (fun q : (AmpParam × QuantumCircuitDesc) × ℕ =>
        Reversible.outQubit (q.1.1.1.1 * q.1.1.1.2 + (ampPickCode q.1.1).1.length)
          ((ampPickCode q.1.1).2.getD q.2 0))
      (encPair encIn encUnary) encUnary := by
    unfold Reversible.outQubit
    exact ComputableInPolyTime.binary_min_unary' (by fun_prop)
      (ComputableInPolyTime.listGetDWithInput (encA := encNat) (by fun_prop) (by fun_prop) 0)
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp (by fun_prop)) ?_
  have hb : ComputableInPolyTime (fun _ : (AmpParam × QuantumCircuitDesc) × ℕ => false)
      (encPair encIn encUnary) encBool := .const false
  have hsnd : ComputableInPolyTime (fun q : (AmpParam × QuantumCircuitDesc) × ℕ => q.2)
      (encPair encIn encUnary) encUnary := by fun_prop
  have hnQ : ComputableInPolyTime (fun q : (AmpParam × QuantumCircuitDesc) × ℕ => q.1.1.1.2)
      (encPair encIn encUnary) encUnary := by fun_prop
  have hrhsVal : ComputableInPolyTime
      (fun q : (AmpParam × QuantumCircuitDesc) × ℕ =>
        q.1.1.1.2 + Reversible.outQubit
          (q.1.1.1.1 * q.1.1.1.2 + (ampPickCode q.1.1).1.length)
          ((ampPickCode q.1.1).2.getD q.2 0))
      (encPair encIn encUnary) encUnary :=
    ComputableInPolyTime.unary_add.comp (hnQ.prod houtQ)
  have hrhs : ComputableInPolyTime
      (fun q : (AmpParam × QuantumCircuitDesc) × ℕ =>
        [q.1.1.1.2 + Reversible.outQubit
          (q.1.1.1.1 * q.1.1.1.2 + (ampPickCode q.1.1).1.length)
          ((ampPickCode q.1.1).2.getD q.2 0)])
      (encPair encIn encUnary) (encList encUnary) :=
    (ComputableInPolyTime.cons encUnary).comp (hrhsVal.prod (.const []))
  exact hb.prod (hsnd.prod hrhs)

private theorem ampPostCodes_eq_split (p : AmpParam × QuantumCircuitDesc) :
    ((List.range p.1.1.1).flatMap fun k =>
        (List.range p.1.1.2).map fun i =>
          ((false, p.1.1.2 + k * p.1.1.2 + i,
            [p.1.1.2 + ampM p.1.1.1 p.1.1.2 (ampPickCode p.1) + k * p.2.1 + i]) : GateCode)) ++
      (Reversible.codes (p.1.1.1 * p.1.1.2)
        (p.1.1.1 * p.1.1.2 + (ampPickCode p.1).1.length) (ampPickCode p.1).1).map
        (GateCode.shift p.1.1.2) ++
      ((List.range p.1.1.2).map fun i =>
        ((false, i, [p.1.1.2 + Reversible.outQubit
          (p.1.1.1 * p.1.1.2 + (ampPickCode p.1).1.length)
          ((ampPickCode p.1).2.getD i 0)]) : GateCode)) =
      ampPostCodes p.1.1.1 p.1.1.2 p.2.1 (ampPickCode p.1) := rfl

private theorem computableInPolyTime_buildAmpQC :
    ComputableInPolyTime buildAmpQC (encPair encAmpP encQuantumCircuit) encQCOutputDesc := by
  let encNN := encPair encUnary encUnary
  have hp11 := (ComputableInPolyTime.fst encNN encNN).comp
    (ComputableInPolyTime.fst encAmpP encQuantumCircuit)
  have hn := (ComputableInPolyTime.snd encUnary encUnary).comp hp11
  have hN := (ComputableInPolyTime.fst encUnary encUnary).comp hp11
  have hw := (ComputableInPolyTime.fst encUnary (encList encGateCode)).comp
    (ComputableInPolyTime.snd encAmpP encQuantumCircuit)
  have hW : ComputableInPolyTime
      (fun p : AmpParam × QuantumCircuitDesc => ampWidth p.1.1.1 p.1.1.2 p.2.1 (ampPickCode p.1))
      (encPair encAmpP encQuantumCircuit) encUnary :=
    ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_add.comp (hn.prod computableInPolyTime_ampM)).prod
        (ComputableInPolyTime.unary_mul.comp (hN.prod hw)))
  have hpost : ComputableInPolyTime
      (fun p : AmpParam × QuantumCircuitDesc =>
        ampPostCodes p.1.1.1 p.1.1.2 p.2.1 (ampPickCode p.1))
      (encPair encAmpP encQuantumCircuit) (encList encGateCode) := by
    rw [show (fun p : AmpParam × QuantumCircuitDesc =>
        ampPostCodes p.1.1.1 p.1.1.2 p.2.1 (ampPickCode p.1)) = _
      from (funext ampPostCodes_eq_split).symm]
    exact (ComputableInPolyTime.listAppend encGateCode).comp
      (((ComputableInPolyTime.listAppend encGateCode).comp
        (computableInPolyTime_ampCopyIn.prod computableInPolyTime_ampRev)).prod
          computableInPolyTime_ampCopyAns)
  have hcodes : ComputableInPolyTime
      (fun p : AmpParam × QuantumCircuitDesc =>
        ampCodes p.1.1.1 p.1.1.2 p.2.1 (ampPickCode p.1) p.2.2)
      (encPair encAmpP encQuantumCircuit) (encList encGateCode) :=
    (ComputableInPolyTime.listAppend encGateCode).comp (computableInPolyTime_ampCopies.prod hpost)
  unfold buildAmpQC
  exact hn.prod (hW.prod hcodes)

private abbrev encKJA : (ℕ × ℕ × ℕ) ↪ List Bool :=
  encPair encUnary (encPair encUnary encUnary)

private noncomputable def litAmpOutput (q : (ℕ × ℕ × ℕ) × List Bool) : QCOutputDesc :=
  match decodeQCOutputDesc? q.2 with
  | some (n, U) => buildAmpQC (((q.1.1 * (n + 1), n), (q.1.2.1, q.1.2.2)), U)
  | none => (0, (1, []))

private theorem computableInPolyTime_litAmpOutput :
    ComputableInPolyTime litAmpOutput (encPair encKJA encBits) encQCOutputDesc := by
  let encL := encPair encKJA encBits
  have hdec := computableInPolyTime_decodeQCOutputDesc?.comp
    (ComputableInPolyTime.snd encKJA encBits)
  have hfstL := ComputableInPolyTime.fst encL encQCOutputDesc
  have hsndL := ComputableInPolyTime.snd encL encQCOutputDesc
  have hKJA := (ComputableInPolyTime.fst encKJA encBits).comp hfstL
  have hK := (ComputableInPolyTime.fst encUnary (encPair encUnary encUnary)).comp hKJA
  have hJA := (ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).comp hKJA
  have hn := (ComputableInPolyTime.fst encUnary encQuantumCircuit).comp hsndL
  have hU := (ComputableInPolyTime.snd encUnary encQuantumCircuit).comp hsndL
  have hN := ComputableInPolyTime.unary_mul.comp
    (hK.prod (ComputableInPolyTime.unary_add.comp (hn.prod (.const 1))))
  have hsome := computableInPolyTime_buildAmpQC.comp (((hN.prod hn).prod hJA).prod hU)
  have hfn : (fun q : (ℕ × ℕ × ℕ) × List Bool =>
      Option.elim (decodeQCOutputDesc? q.2) (0, (1, []))
        (fun nu => buildAmpQC (((q.1.1 * (nu.1 + 1), nu.1), (q.1.2.1, q.1.2.2)), nu.2))) =
      litAmpOutput := by
    funext q
    cases h : decodeQCOutputDesc? q.2 <;> simp [litAmpOutput, h]
  rw [← hfn]
  exact ComputableInPolyTime.optionElimWithInput hdec (.const (0, (1, []))) hsome

private theorem outputProb_eq_pmfMap_apply {n w : ℕ} (hnw : n ≤ w) (gs : List GateCode)
    (x₀ : Fin n → Bool) :
    ((Circuit.measure (Circuit.ofCodes w gs) (inputState w [])).map
      (fun y : Fin w → Bool => fun j : Fin n => y ⟨j.1, lt_of_lt_of_le j.2 hnw⟩) x₀).toReal =
      QuantumCircuitDesc.outputProb (w, gs) (List.ofFn x₀) := by
  set D0 := Circuit.measure (Circuit.ofCodes w gs) (inputState w [])
  let φ (y : Fin w → Bool) : Fin n → Bool := fun j => y ⟨j.1, lt_of_lt_of_le j.2 hnw⟩
  have hD_apply : D0.map φ x₀ = ∑ y : Fin w → Bool, if φ y = x₀ then D0 y else 0 := by
    rw [PMF.map_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : φ y = x₀
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  rw [hD_apply, ENNReal.toReal_sum (fun y _ => by
      split_ifs
      · exact PMF.apply_ne_top _ _
      · exact ENNReal.zero_ne_top),
    QuantumCircuitDesc.outputProb_eq, patternProb, measureProb]
  have hmem (y : Fin w → Bool) :
      y ∈ patternAt w ((List.range (List.ofFn x₀).length).zip (List.ofFn x₀)) ↔
      φ y = x₀ := by
    rw [mem_patternAt_zip_iff (fun q hq => by
      have := List.mem_range.mp hq
      simp only [List.length_ofFn] at this
      exact lt_of_lt_of_le this hnw) (by simp)]
    constructor
    · intro h
      funext j
      dsimp only [φ]
      have hj : j.1 < n := j.2
      have hget := congrArg (·[j.1]?) h
      simp only [List.length_ofFn,
        List.getElem?_eq_getElem (show j.1 < ((List.range n).map (readBit y)).length by simp [hj]),
        List.getElem?_eq_getElem (show j.1 < (List.ofFn x₀).length by simp [hj]),
        List.getElem_map, List.getElem_range, List.getElem_ofFn, Option.some.injEq] at hget
      rwa [readBit_of_lt y (lt_of_lt_of_le hj hnw)] at hget
    · intro h
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
      have hin : i < n := by simpa using hi₁
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
        readBit_of_lt y (lt_of_lt_of_le hin hnw)]
      exact congrFun h ⟨i, hin⟩
  dsimp only
  rw [← Finset.univ_inter
    (patternAt w ((List.range (List.ofFn x₀).length).zip (List.ofFn x₀))),
    ← Finset.sum_ite_mem Finset.univ
      (patternAt w ((List.range (List.ofFn x₀).length).zip (List.ofFn x₀)))]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h1 : φ y = x₀
  · have h2 : y ∈ patternAt w ((List.range (List.ofFn x₀).length).zip (List.ofFn x₀)) :=
      (hmem y).mpr h1
    simp only [ite_eq_left h1, ite_eq_left h2, D0, Circuit.measure, Circuit.run]
    rw [Quantum.measure_apply, ENNReal.toReal_ofReal (sq_nonneg _)]
  · have h2 : y ∉ patternAt w ((List.range (List.ofFn x₀).length).zip (List.ofFn x₀)) :=
      fun h => h1 ((hmem y).mp h)
    simp only [ite_eq_right h1, ite_eq_right h2, ENNReal.toReal_zero]

private theorem amp_params_of_outputProb {n w : ℕ} (hn : 1 ≤ n) (hnw : n ≤ w)
    (gs : List GateCode) (hgs : ∀ g ∈ gs, g.WellFormed w)
    (x : List Bool) (hx : x.length = n) {ε : ℝ} (hε : 0 < ε)
    (hprob : ε ≤ QuantumCircuitDesc.outputProb (w, gs) x) (K : ℕ) (hK : 1 ≤ K) :
    let δ : ℝ := ε ^ 2 / (2 * (2 + ε))
    let N : ℕ := K * (n + 1)
    let J : ℕ := Nat.floor ((2 + ε) / ε ^ 2) + 1
    ∃ j a : ℕ, j ≤ J ∧ a ≤ J ∧
      1 - ((2 : ℝ) ^ n * Real.exp (-(N : ℝ) * δ ^ 2 / 2)) ≤
        QuantumCircuitDesc.outputProb
          (ampWidth N n w (ampPickCode ((N, n), (j, a))),
           ampCodes N n w (ampPickCode ((N, n), (j, a))) gs) x := by
  intro δ N J
  have hw : 0 < w := lt_of_lt_of_le hn hnw
  have hδ : 0 < δ := by positivity
  let D : PMF (Fin n → Bool) := (Circuit.measure (Circuit.ofCodes w gs) (inputState w [])).map
    (fun y : Fin w → Bool => fun j : Fin n => y ⟨j.1, lt_of_lt_of_le j.2 hnw⟩)
  let x₀ : Fin n → Bool := fun j => x[j.1]'(by omega)
  have hx₀ : List.ofFn x₀ = x := List.ext_getElem (by simp [hx]) fun i hi₁ _ => by simp [x₀]
  have hDx₀ : ε ≤ (D x₀).toReal := by
    rw [outputProb_eq_pmfMap_apply hnw gs x₀, hx₀]
    exact hprob
  let xs : List (Fin n → Bool) :=
    (Finset.univ : Finset (Fin n → Bool)).toList.insertionSort
      fun u v => decide ((D v).toReal ≤ (D u).toReal)
  have hperm_xs : xs.Perm (Finset.univ : Finset (Fin n → Bool)).toList :=
    List.perm_insertionSort _ _
  have hnd_xs : xs.Nodup := hperm_xs.nodup_iff.mpr (Finset.nodup_toList _)
  have hpw_xs : xs.Pairwise fun u v => (D v).toReal ≤ (D u).toReal :=
    (List.pairwise_insertionSort _ _).imp fun h => of_decide_eq_true h
  have hx₀_mem : x₀ ∈ xs := hperm_xs.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ _))
  obtain ⟨m, hm_lt, hm_eq⟩ := List.getElem_of_mem hx₀_mem
  let k := xs.length - m
  have hk_pos : 1 ≤ k := by omega
  let p : Fin (k + 1) → ℝ := fun i =>
    if hi : i.1 < k then (D (xs[m + i.1]'(by omega))).toReal else 0
  have hp_ant : Antitone p := by
    intro i₁ i₂ hle
    dsimp only [p]
    by_cases h1 : i₁.1 < k <;> by_cases h2 : i₂.1 < k
    · rw [dite_eq_left h1, dite_eq_left h2]
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · exact List.pairwise_iff_getElem.mp hpw_xs (m + i₁.1) (m + i₂.1)
          (by omega) (by omega) (by omega)
    · rw [dite_eq_left h1, dite_eq_right h2]
      exact ENNReal.toReal_nonneg
    · exact absurd (lt_of_le_of_lt (Fin.le_def.mp hle) h2) h1
    · rw [dite_eq_right h1, dite_eq_right h2]
  have hp_nonneg : ∀ i, 0 ≤ p i := fun i => by
    dsimp only [p]; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  have hp_last : p ⟨k, Nat.lt_succ_self k⟩ = 0 := by simp [p]
  have hp_sum : ∑ i : Fin k, p i.castSucc ≤ 1 := by
    have hsumD : ∑ z : Fin n → Bool, D z = 1 := by simpa using D.tsum_coe
    have hone : ∑ z : Fin n → Bool, (D z).toReal = 1 := by
      rw [← ENNReal.toReal_sum (fun z _ => PMF.apply_ne_top D z), hsumD, ENNReal.toReal_one]
    have hinj : Function.Injective (fun i : Fin k => xs[m + i.1]'(by omega)) := by
      intro i₁ i₂ heq
      have := hnd_xs.getElem_inj_iff.mp heq
      exact Fin.ext (by omega)
    calc ∑ i : Fin k, p i.castSucc
        = ∑ i : Fin k, (D (xs[m + i.1]'(by omega))).toReal := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [p, i.2]
      _ = ∑ z ∈ Finset.univ.image (fun i : Fin k => xs[m + i.1]'(by omega)), (D z).toReal := by
          rw [Finset.sum_image fun _ _ _ _ h => hinj h]
      _ ≤ ∑ z : Fin n → Bool, (D z).toReal :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
      _ = 1 := hone
  have hp0_eq : p 0 = (D x₀).toReal := by
    dsimp only [p]
    rw [dite_eq_left (show (0 : Fin (k + 1)).1 < k from hk_pos)]
    simp [hm_eq]
  have hp0 : ε ≤ p 0 := by linarith
  obtain ⟨i₀, hi₀⟩ := gap_lemma_of_le hk_pos p hp_ant hp_nonneg hp_last hp_sum hε hp0
  have hi₀_gap : 2 * δ ≤ p i₀.castSucc - p i₀.succ := by
    have h2δ : 2 * δ = ε ^ 2 / (2 + ε) := by dsimp only [δ]; field_simp
    linarith
  set thresh : ℝ := (p i₀.castSucc + p i₀.succ) / 2
  set L : Finset (Fin n → Bool) := Finset.univ.filter fun z => thresh < (D z).toReal
  have hthresh_lo : δ ≤ thresh := by
    have hnonneg : 0 ≤ p i₀.succ := hp_nonneg i₀.succ
    dsimp only [thresh]
    linarith
  have hi₀_hi : thresh + δ ≤ p i₀.castSucc := by dsimp only [thresh]; linarith
  have hi₀_lo : p i₀.succ ≤ thresh - δ := by dsimp only [thresh]; linarith
  have htop : thresh + δ ≤ 1 := by
    have hle1 : p i₀.castSucc ≤ 1 := by
      have : p i₀.castSucc ≤ ∑ i : Fin k, p i.castSucc :=
        Finset.single_le_sum (fun i _ => hp_nonneg i.castSucc) (Finset.mem_univ i₀)
      linarith
    linarith
  have hsucc_lt : ∀ hsuc : i₀.1 + 1 < k,
      p i₀.succ = (D (xs[m + (i₀.1 + 1)]'(by omega))).toReal := fun hsuc => by
    dsimp only [p]
    exact dite_eq_left (show i₀.succ.1 < k from hsuc)
  have hL_hi : ∀ z ∈ L, thresh + δ ≤ (D z).toReal := by
    intro z hz
    have htz : thresh < (D z).toReal := (Finset.mem_filter.mp hz).2
    have hz_xs : z ∈ xs := hperm_xs.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ _))
    obtain ⟨q, hq_lt, hq_eq⟩ := List.getElem_of_mem hz_xs
    have hpi : p i₀.castSucc = (D (xs[m + i₀.1]'(by omega))).toReal := by simp [p, i₀.2]
    by_cases hqm : q ≤ m + i₀.1
    · rcases eq_or_lt_of_le hqm with rfl | hlt
      · rw [← hq_eq, ← hpi]; exact hi₀_hi
      · have hrel := List.pairwise_iff_getElem.mp hpw_xs q (m + i₀.1) hq_lt (by omega) hlt
        rw [hq_eq] at hrel
        linarith
    · have hgt : m + i₀.1 + 1 ≤ q := by omega
      have hsuc : i₀.1 + 1 < k := by omega
      have hle_succ : (D z).toReal ≤ p i₀.succ := by
        rw [hsucc_lt hsuc]
        rcases eq_or_lt_of_le hgt with rfl | hlt
        · exact hq_eq ▸ le_rfl
        · have hrel := List.pairwise_iff_getElem.mp hpw_xs (m + (i₀.1 + 1)) q
            (by omega) hq_lt (by omega)
          rw [hq_eq] at hrel
          exact hrel
      linarith
  have hL_lo : ∀ z ∉ L, (D z).toReal ≤ thresh - δ := by
    intro z hz
    have hz_xs : z ∈ xs := hperm_xs.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ _))
    obtain ⟨q, hq_lt, hq_eq⟩ := List.getElem_of_mem hz_xs
    have hpi : p i₀.castSucc = (D (xs[m + i₀.1]'(by omega))).toReal := by simp [p, i₀.2]
    by_cases hqm : q ≤ m + i₀.1
    · have htz : (D z).toReal ≤ thresh := by
        simpa [L, Finset.mem_filter, not_lt] using hz
      have hge : p i₀.castSucc ≤ (D z).toReal := by
        rcases eq_or_lt_of_le hqm with rfl | hlt
        · rw [hpi, hq_eq]
        · have hrel := List.pairwise_iff_getElem.mp hpw_xs q (m + i₀.1) hq_lt (by omega) hlt
          rw [hq_eq] at hrel
          linarith
      linarith
    · have hgt : m + i₀.1 + 1 ≤ q := by omega
      have hsuc : i₀.1 + 1 < k := by omega
      have hle_s : (D z).toReal ≤ p i₀.succ := by
        rw [hsucc_lt hsuc]
        rcases eq_or_lt_of_le hgt with rfl | hlt
        · exact hq_eq ▸ le_rfl
        · have hrel := List.pairwise_iff_getElem.mp hpw_xs (m + (i₀.1 + 1)) q
            (by omega) hq_lt (by omega)
          rw [hq_eq] at hrel
          exact hrel
      linarith
  have hxL : x₀ ∈ L := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hle_p0 : p i₀.castSucc ≤ p 0 := hp_ant (Fin.zero_le _)
    linarith
  let j := L.card
  let a := (L.filter fun z =>
    Cslib.BitString.binaryValue (List.ofFn z) <
      Cslib.BitString.binaryValue (List.ofFn x₀)).card
  have hj_le : j ≤ J := by
    have hsumL : (j : ℝ) * (2 * δ) ≤ ∑ z ∈ L, (D z).toReal := by
      calc (j : ℝ) * (2 * δ) = ∑ _z ∈ L, (2 * δ) := by simp [j]
        _ ≤ ∑ z ∈ L, (D z).toReal := Finset.sum_le_sum fun z hz => by linarith [hL_hi z hz]
    have hsum1 : ∑ z ∈ L, (D z).toReal ≤ 1 := by
      have hsumD : ∑ z : Fin n → Bool, D z = 1 := by simpa using D.tsum_coe
      have hone : ∑ z : Fin n → Bool, (D z).toReal = 1 := by
        rw [← ENNReal.toReal_sum (fun z _ => PMF.apply_ne_top D z), hsumD, ENNReal.toReal_one]
      calc ∑ z ∈ L, (D z).toReal ≤ ∑ z : Fin n → Bool, (D z).toReal :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => ENNReal.toReal_nonneg
        _ = 1 := hone
    have hj_real : (j : ℝ) ≤ (2 + ε) / ε ^ 2 := by
      have h1 : (j : ℝ) * (2 * δ) ≤ 1 := hsumL.trans hsum1
      have h2 : (j : ℝ) ≤ 1 / (2 * δ) := (le_div_iff₀ (by positivity)).mpr h1
      have hinv : 1 / (2 * δ) = (2 + ε) / ε ^ 2 := by dsimp only [δ]; field_simp
      linarith
    have hj_floor : j ≤ Nat.floor ((2 + ε) / ε ^ 2) := Nat.le_floor hj_real
    dsimp only [J]
    omega
  have ha_le : a ≤ J := by
    have ha_lt : a ≤ j := Finset.card_filter_le _ _
    exact ha_lt.trans hj_le
  refine ⟨j, a, hj_le, ha_le, ?_⟩
  have hN_pos : 0 < N := Nat.mul_pos hK (Nat.succ_pos n)
  have htail := amplification_tail_bound D thresh δ hδ hthresh_lo htop L hL_hi hL_lo N hN_pos
  have hsupp_card : ((@Finset.filter _ (fun x : Fin n → Bool => x ∈ D.support) (Classical.decPred _)
      Finset.univ).card : ℝ) ≤ (2 : ℝ) ^ n := by
    have h1 : (@Finset.filter _ (fun x : Fin n → Bool => x ∈ D.support) (Classical.decPred _)
        Finset.univ).card ≤ Fintype.card (Fin n → Bool) := Finset.card_le_univ _
    have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
    exact_mod_cast h1.trans_eq hcard
  have herr_le : _ ≤ (2 : ℝ) ^ n * Real.exp (-(N : ℝ) * δ ^ 2 / 2) :=
    htail.trans (mul_le_mul_of_nonneg_right hsupp_card (Real.exp_pos _).le)
  exact outputProb_ampCodes_ge_of_tail hnw hw gs hgs ((N, n), (j, a)) ⟨rfl, rfl⟩
    x hx L rfl thresh ((2 : ℝ) ^ n * Real.exp (-(N : ℝ) * δ ^ 2 / 2))
    (hδ.le.trans hthresh_lo) x₀ hx₀ hxL rfl herr_le

private noncomputable def ampLoopStep (s : (ℕ × ℕ × ℕ) × (List Bool × ℕ)) :
    Option ((ℕ × ℕ × ℕ) × (List Bool × ℕ)) :=
  if (universalTMRunFor s.2.1 s.2.2).isSome then none else some (s.1, (s.2.1, s.2.2 + 1))

private noncomputable def ampLoopFin (s : (ℕ × ℕ × ℕ) × (List Bool × ℕ)) : QCOutputDesc :=
  litAmpOutput (s.1, (universalTMRunFor s.2.1 s.2.2).getD [])

private theorem exists_ampLoop_tm :
    ∃ (c d k : ℕ) (State : Type) (_ : Finite State)
      (tm : Turing.MultiTapeTM k Bool State),
      ∀ q : (ℕ × ℕ × ℕ) × List Bool,
        ∀ hq : ∃ s ≥ 1, (universalTMRunFor q.2 s).isSome,
          let s0 := Nat.find hq
          ∃ traj : ℕ → (ℕ × ℕ × ℕ) × (List Bool × ℕ),
            traj 0 = (q.1, (q.2, 1)) ∧
            (∀ m < s0 - 1, ampLoopStep (traj m) = some (traj (m + 1))) ∧
            ampLoopStep (traj (s0 - 1)) = none ∧
            tm.Computes (encPair encKJA encBits q)
              (encQCOutputDesc (ampLoopFin (traj (s0 - 1)))) ∧
            tm.RunsInTime (encPair encKJA encBits q)
              (c * ((s0 - 1) + 1) *
                ((2 * (encKJA q.1).length + 2 * q.2.length + s0 + 8) +
                  (encPair encKJA encBits q).length + 1) ^ d) := by
  classical
  let S := (ℕ × ℕ × ℕ) × (List Bool × ℕ)
  let encS : S ↪ List Bool := encPair encKJA (encPair encBits encUnary)
  let decS : Decoder encS :=
    Decoder.pair (Decoder.pair Decoder.unary (Decoder.pair Decoder.unary Decoder.unary))
      (Decoder.pair Decoder.bits Decoder.unary)
  let R : (ℕ × ℕ × ℕ) × List Bool → Prop := fun q => ∃ s ≥ 1, (universalTMRunFor q.2 s).isSome
  let initA : (ℕ × ℕ × ℕ) × List Bool → S := fun q => (q.1, (q.2, 1))
  have hinitA : ComputableInPolyTime initA (encPair encKJA encBits) encS := by fun_prop
  have hstepA : ComputableInPolyTime ampLoopStep encS (encOption encS) := by
    have hrun : ComputableInPolyTime (fun s : S => universalTMRunFor s.2.1 s.2.2)
        encS (encOption encBits) := computableInPolyTime_universalTMRunFor.comp (by fun_prop)
    have hcond : ComputableInPolyTime (fun s : S => (universalTMRunFor s.2.1 s.2.2).isSome)
        encS encBool := by fun_prop
    have hsuc : ComputableInPolyTime (fun s : S => some (s.1, (s.2.1, s.2.2 + 1)))
        encS (encOption encS) := by
      refine (ComputableInPolyTime.optionSome encS).comp ?_
      exact (ComputableInPolyTime.fst _ _).prod
        ((ComputableInPolyTime.fst _ _).comp (by fun_prop) |>.prod
          (ComputableInPolyTime.unary_add.comp
            (((ComputableInPolyTime.snd _ _).comp (by fun_prop)).prod (.const 1))))
    have hfn : (fun s : S =>
        if (universalTMRunFor s.2.1 s.2.2).isSome = true then (none : Option S)
        else some (s.1, (s.2.1, s.2.2 + 1))) = ampLoopStep := rfl
    rw [← hfn]
    exact ComputableInPolyTime.ite' hcond (.const none) hsuc
  have hfinA : ComputableInPolyTime ampLoopFin encS encQCOutputDesc :=
    computableInPolyTime_litAmpOutput.comp (by fun_prop)
  have htrajA : ∀ q, R q → ∃ traj : ℕ → S,
      traj 0 = initA q ∧
      (∀ m < (if h : R q then Nat.find h - 1 else 0),
        ampLoopStep (traj m) = some (traj (m + 1))) ∧
      ampLoopStep (traj (if h : R q then Nat.find h - 1 else 0)) = none ∧
      ∀ m ≤ (if h : R q then Nat.find h - 1 else 0),
        (encS (traj m)).length + 1 ≤
          (if h : R q then
            2 * (encKJA q.1).length + 2 * q.2.length + Nat.find h + 8 else 0) := by
    intro q hq
    have hfind := Nat.find_spec hq
    refine ⟨fun m => (q.1, (q.2, m + 1)), rfl, ?_, ?_, ?_⟩
    · intro m hm
      rw [dite_eq_left hq] at hm
      have hnot : ¬ (m + 1 ≥ 1 ∧ (universalTMRunFor q.2 (m + 1)).isSome = true) :=
        Nat.find_min hq (by omega)
      have hfalse : (universalTMRunFor q.2 (m + 1)).isSome = false := by
        cases hb : (universalTMRunFor q.2 (m + 1)).isSome
        · rfl
        · exact absurd ⟨by omega, hb⟩ hnot
      simp [ampLoopStep, hfalse]
    · dsimp only
      rw [dite_eq_left hq, Nat.sub_add_cancel hfind.1]
      simp [ampLoopStep, hfind.2]
    · intro m hm
      rw [dite_eq_left hq] at hm ⊢
      change (frame (encKJA q.1) ++ (frame q.2 ++ encUnary (m + 1))).length + 1 ≤
        2 * (encKJA q.1).length + 2 * q.2.length + Nat.find hq + 8
      simp only [List.length_append, length_frame, encUnary_apply, List.length_replicate]
      omega
  obtain ⟨c, d, k, St, hSt, tm, htm⟩ := exists_iterateWhile_option decS hinitA hstepA hfinA htrajA
  refine ⟨c, d, k, St, hSt, tm, fun q hq => ?_⟩
  have hres := htm q hq
  dsimp only [initA] at hres
  have hq' : R q := hq
  simp only [dite_eq_left hq'] at hres
  exact hres

/-- **Theorem 1 (`QC` probability amplification)**: for every `ε > 0`, there exist constants
`c, K, C, d` and `r > 1` such that for any time bound `t` and target string `x`,
`QC^{C (t + 1)^d, 1 - r⁻¹ ^ (K * (|x| + 1))}(x) ≤ QC^{t, ε}(x) + c`. -/
theorem QCTimeBounded_amplification {ε : ℝ} (hε : 0 < ε) :
    ∃ (c K C d : ℕ) (r : ℝ), 1 < r ∧
      ∀ (t : ℕ → ℕ) (x : List Bool),
        QCTimeBounded (fun n => C * (t n + 1) ^ d)
          (1 - r⁻¹ ^ (K * (x.length + 1))) x ≤ QCTimeBounded t ε x + c := by
  classical
  let δ : ℝ := ε ^ 2 / (2 * (2 + ε))
  have hδ : 0 < δ := by positivity
  let K : ℕ := Nat.ceil (4 / δ ^ 2) + 1
  have hK_pos : 1 ≤ K := Nat.le_add_left 1 _
  let r : ℝ := Real.exp (δ ^ 2 / 4)
  have hr : 1 < r := Real.one_lt_exp_iff.mpr (by positivity)
  let J : ℕ := Nat.floor ((2 + ε) / ε ^ 2) + 1
  let encBound : ℕ := ((Finset.range (J + 1) ×ˢ Finset.range (J + 1)).sup fun p =>
    (encKJA (K, p.1, p.2)).length) + 1
  obtain ⟨t_lit, s_lit, ht_lit, hs_lit, k_lit, St_lit, hfin_lit, tm_lit, htm_lit⟩ :=
    computableInPolyTime_litAmpOutput
  obtain ⟨c_lit, d_lit, hc_lit⟩ := Cslib.polynomiallyBounded_iff_le.mp ht_lit
  obtain ⟨c_simLit, ⟨SimLit⟩⟩ := DescriptionMethod.exists_simulation_ofMultiTapeTM tm_lit
  obtain ⟨t_nil, s_nil, ht_nil, hs_nil, k_nil, St_nil, hfin_nil, tm_nil, htm_nil⟩ :=
    (ComputableInPolyTime.const (encIn := encBits) (encOut := encQCOutputDesc)
      ((0, (1, [])) : QCOutputDesc))
  obtain ⟨c_nil_tm, d_nil_tm, hc_nil⟩ := Cslib.polynomiallyBounded_iff_le.mp ht_nil
  obtain ⟨c_simNil, ⟨SimNil⟩⟩ := DescriptionMethod.exists_simulation_ofMultiTapeTM tm_nil
  let P_nil : List Bool := SimNil.compile []
  obtain ⟨c_amp, d_amp, k_amp, St_amp, hfin_amp, tm_amp, htm_amp⟩ := exists_ampLoop_tm
  obtain ⟨c_simAmp, ⟨SimAmp⟩⟩ := DescriptionMethod.exists_simulation_ofMultiTapeTM tm_amp
  let c_max := max P_nil.length
    (max (2 * encBound + 2 + c_simLit) (2 * encBound + 2 + c_simAmp))
  let D_max := max d_lit (max d_nil_tm (d_amp + 1))
  let C_nil := c_nil_tm * (0 + 1) ^ d_nil_tm + 1
  let C_lit := c_lit * (2 * encBound + 3) ^ d_lit + 1
  let C_amp := c_amp * (4 * encBound + 12) ^ d_amp + 1
  let C_max := max C_nil (max C_lit C_amp)
  refine ⟨c_max, K, C_max, D_max, r, hr, fun t x => ?_⟩
  by_cases htop : QCTimeBounded t ε x = ⊤
  · simp [htop]
  · set k := (QCTimeBounded t ε x).toNat
    have hk_eq : QCTimeBounded t ε x = k := (ENat.natCast_toNat htop).symm
    obtain ⟨P, U, hPlen, hgen, hUprob⟩ := QCTimeBounded_le_natCast_iff.mp hk_eq.le
    obtain ⟨out, hout_run, hout_dec, hUwf⟩ := hgen
    have ht_pos : 1 ≤ t x.length := by
      by_contra! ht0
      have ht_eq0 : t x.length = 0 := by omega
      rw [ht_eq0, universalTMRunFor_zero] at hout_run
      cases hout_run
    rw [hk_eq]
    by_cases hxnil : x = []
    · subst hxnil
      have hmem_nil : encQCOutputDesc (0, (1, [])) ∈
          ((DescriptionMethod.ofMultiTapeTM tm_nil).run []).runFor
            (c_nil_tm * (0 + 1) ^ d_nil_tm) :=
        DescriptionMethod.mem_ofMultiTapeTM_runFor_iff.mpr
          ⟨(htm_nil []).2.1.mono (by simpa [encBits_apply] using hc_nil (([] : List Bool)).length),
           (htm_nil []).1⟩
      have hmem_sim : encQCOutputDesc (0, (1, [])) ∈
          (universalTM.run P_nil).runFor (C_max * (t ([] : List Bool).length + 1) ^ D_max) := by
        have hle : c_nil_tm * (0 + 1) ^ d_nil_tm ≤
            C_max * (t ([] : List Bool).length + 1) ^ D_max := by
          have h1 : c_nil_tm * (0 + 1) ^ d_nil_tm ≤ C_nil := by dsimp only [C_nil]; omega
          have h2 : C_nil ≤ C_max := le_max_left _ _
          have h3 : 1 ≤ (t ([] : List Bool).length + 1) ^ D_max :=
            Nat.one_le_pow _ _ (Nat.succ_pos _)
          nlinarith
        exact Computation.mem_runFor_of_le hle (SimNil.mem_runFor_compile hmem_nil)
      have hprob_nil : 1 - r⁻¹ ^ (K * (([] : List Bool).length + 1)) ≤
          QuantumCircuitDesc.outputProb (1, []) [] := by
        have hpos : 0 ≤ r⁻¹ ^ (K * (([] : List Bool).length + 1)) :=
          pow_nonneg (inv_nonneg.mpr (zero_le_one.trans hr.le)) _
        have h1 := outputProb_notTrueCodes []
        simp only [notTrueCodes_eq_flipCodes, GateCode.flipCodes, List.length_nil,
          List.range_zero, List.filter_nil, List.map_nil,
          max_eq_left (Nat.zero_le 1)] at h1
        linarith
      refine (QCTimeBounded_le_natCast_iff
        (t := fun n => C_max * (t n + 1) ^ D_max)
        (ε := 1 - r⁻¹ ^ (K * (([] : List Bool).length + 1)))
        (x := ([] : List Bool)) (k := P_nil.length)).mpr
        ⟨P_nil, (1, []), le_rfl,
          ⟨encQCOutputDesc (0, (1, [])), hmem_sim, decodeQCOutputDesc?_enc (0, (1, [])),
           ⟨Nat.zero_lt_one, Nat.zero_le _, fun _ h => by cases h⟩⟩,
          hprob_nil⟩ |>.trans ?_
      exact_mod_cast show P_nil.length ≤ k + c_max by dsimp only [c_max]; omega
    · have hn_pos : 1 ≤ x.length := List.length_pos_of_ne_nil hxnil
      have hout_len : out.length ≤ t x.length := length_mem_universalTMRunFor_le hout_run
      obtain ⟨j, a, hj_le, ha_le, hprob_amp⟩ := amp_params_of_outputProb hn_pos hUwf.2.1 U.2
        hUwf.2.2 x rfl hε hUprob K hK_pos
      have herr_r :
          (2 : ℝ) ^ x.length * Real.exp (-((K * (x.length + 1) : ℕ) : ℝ) * δ ^ 2 / 2) ≤
            r⁻¹ ^ (K * (x.length + 1)) := by
        have hlog2 : Real.log 2 ≤ 1 := by
          linarith [Real.log_le_sub_one_of_pos zero_lt_two]
        have hK_real : 4 ≤ (K : ℝ) * δ ^ 2 := by
          have hc : 4 / δ ^ 2 ≤ (K : ℝ) := by
            have := Nat.le_ceil (4 / δ ^ 2)
            dsimp only [K]
            push_cast
            linarith
          exact (div_le_iff₀ (by positivity)).mp hc
        have hpow_exp : (2 : ℝ) ^ x.length = Real.exp ((x.length : ℝ) * Real.log 2) := by
          conv_lhs => rw [← Real.exp_log zero_lt_two, ← Real.exp_nat_mul]
        have hr_pow : r⁻¹ ^ (K * (x.length + 1)) =
            Real.exp (-((K * (x.length + 1) : ℕ) : ℝ) * δ ^ 2 / 4) := by
          dsimp only [r]
          rw [← Real.exp_neg, ← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
        rw [hpow_exp, hr_pow, ← Real.exp_add, Real.exp_le_exp]
        have hxδ : (x.length : ℝ) * Real.log 2 ≤ (x.length : ℝ) + 1 := by
          nlinarith [show (0 : ℝ) ≤ x.length by exact_mod_cast Nat.zero_le _]
        have hxK : ((x.length : ℝ) + 1) * 4 ≤ ((K * (x.length + 1) : ℕ) : ℝ) * δ ^ 2 := by
          push_cast
          nlinarith [show (0 : ℝ) ≤ x.length + 1 by positivity]
        linarith
      let U_amp : QuantumCircuitDesc :=
        (ampWidth (K * (x.length + 1)) x.length U.1
            (ampPickCode ((K * (x.length + 1), x.length), (j, a))),
         ampCodes (K * (x.length + 1)) x.length U.1
            (ampPickCode ((K * (x.length + 1), x.length), (j, a))) U.2)
      have hprob_r : 1 - r⁻¹ ^ (K * (x.length + 1)) ≤ U_amp.outputProb x :=
        (sub_le_sub_left herr_r 1).trans hprob_amp
      have hUamp_wf : U_amp.WellFormed x.length :=
        wellFormed_ampCodes hUwf.2.1 hUwf.1 _ hUwf.2.2
      have hkja_len : (encKJA (K, j, a)).length ≤ encBound := by
        have hmem : (j, a) ∈ Finset.range (J + 1) ×ˢ Finset.range (J + 1) :=
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
        have hsup := Finset.le_sup (f := fun p : ℕ × ℕ => (encKJA (K, p.1, p.2)).length) hmem
        dsimp only at hsup
        dsimp only [encBound]
        omega
      by_cases hP_le : P.length ≤ t x.length
      · have hR : ∃ s ≥ 1, (universalTMRunFor P s).isSome :=
          ⟨t x.length, ht_pos, Option.isSome_iff_exists.mpr ⟨out, hout_run⟩⟩
        obtain ⟨traj, htraj0, htrajs, htrajDone, hcomp, htime⟩ := htm_amp ((K, j, a), P) hR
        have hfind := Nat.find_spec hR
        have hfind_le : Nat.find hR ≤ t x.length :=
          Nat.find_le ⟨ht_pos, Option.isSome_iff_exists.mpr ⟨out, hout_run⟩⟩
        have hfind_eq : (universalTMRunFor P (Nat.find hR)).getD [] = out := by
          obtain ⟨out', hout'⟩ := Option.isSome_iff_exists.mp hfind.2
          have hout'_t : out' ∈ universalTMRunFor P (t x.length) :=
            universalTMRunFor_mono P hfind_le hout'
          have huniq := Option.some.inj (hout'_t.symm.trans hout_run)
          rw [hout', huniq]
          rfl
        have htrajs' : ∀ m < Nat.find hR - 1, ampLoopStep (traj m) = some (traj (m + 1)) :=
          htrajs
        have htraj_step : ∀ m ≤ Nat.find hR - 1, traj m = ((K, j, a), (P, m + 1)) := by
          intro m hm
          induction m with
          | zero => exact htraj0
          | succ m ih =>
            have h1 := htrajs' m (by omega)
            have h2 := ih (by omega)
            have hnot : ¬ (m + 1 ≥ 1 ∧ (universalTMRunFor P (m + 1)).isSome = true) :=
              Nat.find_min hR (by omega)
            have hfalse : (universalTMRunFor P (m + 1)).isSome = false := by
              cases hb : (universalTMRunFor P (m + 1)).isSome
              · rfl
              · exact absurd ⟨by omega, hb⟩ hnot
            rw [h2] at h1
            simp only [ampLoopStep, hfalse, Bool.false_eq_true, ↓reduceIte,
              Option.some.injEq] at h1
            exact h1.symm
        have htraj_end : traj (Nat.find hR - 1) = ((K, j, a), (P, Nat.find hR)) := by
          have h1 := htraj_step _ le_rfl
          rw [h1, Nat.sub_add_cancel hfind.1]
        have hfin_val : ampLoopFin (traj (Nat.find hR - 1)) = (x.length, U_amp) := by
          rw [htraj_end]
          dsimp only [ampLoopFin]
          rw [hfind_eq]
          dsimp only [litAmpOutput]
          rw [hout_dec]
          rfl
        rw [hfin_val] at hcomp
        have hmem_ofM := DescriptionMethod.mem_ofMultiTapeTM_runFor_iff.mpr ⟨htime, hcomp⟩
        have hlen_in :
            (encPair encKJA encBits ((K, j, a), P)).length ≤ 2 * encBound + P.length + 2 := by
          rw [encPair_apply, List.length_append, length_frame, encBits_apply]
          dsimp only
          omega
        have hbound_amp :
            c_amp * ((Nat.find hR - 1) + 1) *
              ((2 * (encKJA (K, j, a)).length + 2 * P.length + Nat.find hR + 8) +
                (encPair encKJA encBits ((K, j, a), P)).length + 1) ^ d_amp ≤
              C_max * (t x.length + 1) ^ D_max := by
          rw [Nat.sub_add_cancel hfind.1]
          have h1 : Nat.find hR ≤ t x.length + 1 := by omega
          have h2 : 2 * (encKJA (K, j, a)).length + 2 * P.length + Nat.find hR + 8 +
              (encPair encKJA encBits ((K, j, a), P)).length + 1 ≤
              (4 * encBound + 12) * (t x.length + 1) := by
            nlinarith [ht_pos]
          have hpow := Nat.pow_le_pow_left h2 d_amp
          rw [Nat.mul_pow] at hpow
          have hc_le : c_amp * (4 * encBound + 12) ^ d_amp ≤ C_max := by
            have : c_amp * (4 * encBound + 12) ^ d_amp ≤ C_amp := by
              dsimp only [C_amp]; omega
            exact this.trans (le_trans (le_max_right _ _) (le_max_right _ _))
          have hd_pow : (t x.length + 1) ^ (d_amp + 1) ≤ (t x.length + 1) ^ D_max :=
            Nat.pow_le_pow_right (Nat.succ_pos _)
              (le_trans (le_max_right _ _) (le_max_right _ _))
          calc c_amp * Nat.find hR * _ ^ d_amp
              ≤ c_amp * (t x.length + 1) *
                  ((4 * encBound + 12) ^ d_amp * (t x.length + 1) ^ d_amp) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left c_amp h1) hpow
            _ = c_amp * (4 * encBound + 12) ^ d_amp *
                (t x.length + 1) ^ (d_amp + 1) := by ring
            _ ≤ C_max * (t x.length + 1) ^ D_max := Nat.mul_le_mul hc_le hd_pow
        have hmem_sim := Computation.mem_runFor_of_le hbound_amp
          (SimAmp.mem_runFor_compile hmem_ofM)
        have hlen_sim :
            (SimAmp.compile (encPair encKJA encBits ((K, j, a), P))).length ≤ k + c_max := by
          have hs := SimAmp.length_compile_le (encPair encKJA encBits ((K, j, a), P))
          have hc1 : 2 * encBound + 2 + c_simAmp ≤ c_max := by
            dsimp only [c_max]; omega
          omega
        refine (QCTimeBounded_le_natCast_iff
          (t := fun n => C_max * (t n + 1) ^ D_max)
          (ε := 1 - r⁻¹ ^ (K * (x.length + 1)))
          (x := x)
          (k := (SimAmp.compile (encPair encKJA encBits ((K, j, a), P))).length)).mpr
          ⟨SimAmp.compile (encPair encKJA encBits ((K, j, a), P)), U_amp, le_rfl,
            ⟨encQCOutputDesc (x.length, U_amp), hmem_sim,
              decodeQCOutputDesc?_enc (x.length, U_amp), hUamp_wf⟩, hprob_r⟩ |>.trans ?_
        exact_mod_cast hlen_sim
      · have hout_lt_P : out.length < P.length := by omega
        have hlit_val : litAmpOutput ((K, j, a), out) = (x.length, U_amp) := by
          dsimp only [litAmpOutput]
          rw [hout_dec]
          rfl
        have hcomp_lit := (htm_lit ((K, j, a), out)).1
        rw [hlit_val] at hcomp_lit
        have htime_lit := (htm_lit ((K, j, a), out)).2.1.mono (hc_lit _)
        have hmem_ofM := DescriptionMethod.mem_ofMultiTapeTM_runFor_iff.mpr
          ⟨htime_lit, hcomp_lit⟩
        have hlen_in :
            (encPair encKJA encBits ((K, j, a), out)).length ≤ 2 * encBound + t x.length + 2 := by
          rw [encPair_apply, List.length_append, length_frame, encBits_apply]
          dsimp only
          omega
        have hbound_lit : c_lit * ((encPair encKJA encBits ((K, j, a), out)).length + 1) ^ d_lit ≤
            C_max * (t x.length + 1) ^ D_max := by
          have hlen_mul : (encPair encKJA encBits ((K, j, a), out)).length + 1 ≤
              (2 * encBound + 3) * (t x.length + 1) := by
            nlinarith [ht_pos]
          have hpow := Nat.pow_le_pow_left hlen_mul d_lit
          rw [Nat.mul_pow] at hpow
          have hc_le : c_lit * (2 * encBound + 3) ^ d_lit ≤ C_max := by
            have : c_lit * (2 * encBound + 3) ^ d_lit ≤ C_lit := by dsimp only [C_lit]; omega
            exact this.trans (le_trans (le_max_left _ _) (le_max_right _ _))
          have hd_pow : (t x.length + 1) ^ d_lit ≤ (t x.length + 1) ^ D_max :=
            Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
          calc c_lit * ((encPair encKJA encBits ((K, j, a), out)).length + 1) ^ d_lit
              ≤ c_lit * ((2 * encBound + 3) ^ d_lit * (t x.length + 1) ^ d_lit) :=
                Nat.mul_le_mul_left c_lit hpow
            _ = c_lit * (2 * encBound + 3) ^ d_lit * (t x.length + 1) ^ d_lit := by ring
            _ ≤ C_max * (t x.length + 1) ^ D_max := Nat.mul_le_mul hc_le hd_pow
        have hmem_sim := Computation.mem_runFor_of_le hbound_lit
          (SimLit.mem_runFor_compile hmem_ofM)
        have hlen_sim :
            (SimLit.compile (encPair encKJA encBits ((K, j, a), out))).length ≤ k + c_max := by
          have hs := SimLit.length_compile_le (encPair encKJA encBits ((K, j, a), out))
          have hlen2 :
              (encPair encKJA encBits ((K, j, a), out)).length ≤ 2 * encBound + out.length + 2 := by
            rw [encPair_apply, List.length_append, length_frame, encBits_apply]
            dsimp only
            omega
          have hc1 : 2 * encBound + 2 + c_simLit ≤ c_max := by
            dsimp only [c_max]; omega
          omega
        refine (QCTimeBounded_le_natCast_iff
          (t := fun n => C_max * (t n + 1) ^ D_max)
          (ε := 1 - r⁻¹ ^ (K * (x.length + 1)))
          (x := x)
          (k := (SimLit.compile (encPair encKJA encBits ((K, j, a), out))).length)).mpr
          ⟨SimLit.compile (encPair encKJA encBits ((K, j, a), out)), U_amp, le_rfl,
            ⟨encQCOutputDesc (x.length, U_amp), hmem_sim,
              decodeQCOutputDesc?_enc (x.length, U_amp), hUamp_wf⟩, hprob_r⟩ |>.trans ?_
        exact_mod_cast hlen_sim

end Papers.arxiv_2510_01953
