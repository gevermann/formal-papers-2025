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

public import Papers.arxiv_2510_01953.UniversalQSimMain
public import CslibFrontier.Computability.Complexity.Classes.BQP.Amplification
public import CslibFrontier.Foundations.Combinatorics.MajorityVote.Weighted

import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Computability.Circuit.Quantum.Parallel
import CslibFrontier.Computability.Kolmogorov.Conditional
import CslibFrontier.Computability.Kolmogorov.TimeBounded
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gap Removal, General-Bias Amplification, and Parallel Simulator Layer Composition

This module provides core tools shared by Theorem 4 (`NP ⊈ BQP` and `QSETH` lower bounds):
1. **Constant-threshold gap removal** (`GeneratesCircuitWithinFor_unique`,
   `QicTimeBounded_le_natCast_iff_exists_gap`, `mem_BQP_of_QicTimeBounded_le_const`,
   `QicTimeBounded_gt_const_of_not_mem_BQP`).
2. **TM step-budget bounds on generated circuits** (`length_out_le_of_condUniversalTMRunFor`,
   `width_gates_le_of_generatesCircuitWithinFor`, `parseSimCircuit`).
3. **General-bias majority-vote amplification** (`sum_prod_le_of_card_filter_le_of_bias`,
   `one_sub_two_mul_sq_pow_le_inv_two_pow`, `one_sub_le_acceptProb_threshold_of_bias`,
   `acceptProb_threshold_le_of_bias`).
4. **Amplified universal simulator queries & parallel layer composition** (`simConfCodes`,
   `simAnsCodes`, `measureProb_parallel_copies`, `measureProb_append_parallel_good`).
-/

public section

namespace Papers.arxiv_2510_01953

open Cslib Cslib.Quantum Cslib.Complexity Cslib.Logic.PL Cslib.Kolmogorov.DescriptionMethod
open Turing.MultiTapeTM Turing.MultiTapeTM.Universal GateCode Finset

/-! ### Section 1: Determinism of `GeneratesCircuitWithinFor` & Output Bounds -/

/-- `GeneratesCircuitWithinFor` uniquely determines the generated circuit `U` because
`condUniversalTMRunFor` is deterministic (`Option (List Bool)`). -/
theorem GeneratesCircuitWithinFor_unique {P y : List Bool} {m r₁ r₂ : ℕ}
    {U₁ U₂ : QuantumCircuitDesc}
    (h1 : GeneratesCircuitWithinFor P y m U₁ r₁)
    (h2 : GeneratesCircuitWithinFor P y m U₂ r₂) : U₁ = U₂ := by
  obtain ⟨out1, hmem1, hdec1, _⟩ := h1
  obtain ⟨out2, hmem2, hdec2, _⟩ := h2
  rw [Option.mem_def] at hmem1 hmem2
  have hout : out1 = out2 := Option.some.inj (hmem1.symm.trans hmem2)
  rw [hout, hdec2] at hdec1
  exact Option.some.inj hdec1.symm

/-- Weakening `QuantumLConsistent` monotonically to any smaller bias `ε₁ ≤ ε₂`. -/
theorem QuantumLConsistent.mono_eps {L : Set (List Bool)} {t : ℕ → ℕ} {ε₁ ε₂ : ℝ}
    (hε₁ : 0 < ε₁) (h : ε₁ ≤ ε₂) {P : List Bool} (hP : QuantumLConsistent L t ε₂ P) :
    QuantumLConsistent L t ε₁ P := by
  intro y
  obtain ⟨U, hgen, h1, h2⟩ := hP y
  refine ⟨U, hgen, h1.imp (fun ht => by linarith) (fun hf => by linarith), fun ht => ?_⟩
  rcases h1 with h1t | h1f
  · exact lt_of_le_of_lt (by linarith) (h2 h1t)
  · obtain ⟨_, _, _, hwf⟩ := hgen
    have hsum := U.qubitProb_true_add_false y hwf.1
    linarith

private theorem length_simulate_fst_le (d : Desc) (x : List ℕ) (s : ℕ) :
    (simulate d x s).1.length ≤ s := by
  have hgen : ∀ k (c : SCfg × List ℕ), c.2.length = 0 →
      ((stepOut d x)^[k] c).2.length ≤ k := by
    intro k
    induction k with
    | zero => intro c hc; simp [hc]
    | succ k ih =>
      intro c hc
      rw [Function.iterate_succ_apply']
      have hk := ih c hc
      dsimp only [stepOut]
      rw [List.length_append]
      have ho : ((step d x ((stepOut d x)^[k] c).1).2.toList).length ≤ 1 := by
        cases (step d x ((stepOut d x)^[k] c).1).2 <;> simp
      omega
  exact hgen s (init d, []) rfl

/-- Any halted output of `condUniversalTMRunFor P y s` has length at most `s`. -/
theorem length_out_le_of_condUniversalTMRunFor {P y : List Bool} {s : ℕ} {out : List Bool}
    (h : out ∈ condUniversalTMRunFor P y s) : out.length ≤ s := by
  obtain ⟨xs, hxs, rfl⟩ := mem_universalTMRunFor_iff.mp h
  rw [List.length_map]
  exact (congrArg (fun p : List ℕ × Bool => p.1.length) hxs).symm.trans_le
    (length_simulate_fst_le _ _ s)

/-- Any circuit generated within `s` steps has width `≤ s` and gate count `≤ s`. -/
theorem width_gates_le_of_generatesCircuitWithinFor {P y : List Bool} {s req : ℕ}
    {U : QuantumCircuitDesc} (h : GeneratesCircuitWithinFor P y s U req) :
    U.1 ≤ s ∧ U.2.length ≤ s := by
  obtain ⟨out, hmem, hdec, _⟩ := h
  have hout_len := length_out_le_of_condUniversalTMRunFor hmem
  have heq := eq_encQuantumCircuit_of_decodeQuantumCircuit? hdec
  rw [heq, encQuantumCircuit_eq, encPair_apply, encUnary_apply] at hout_len
  simp only [List.length_append, length_frame, List.length_replicate] at hout_len
  have hgs := length_le_length_encList encGateCode U.2
  omega

/-- For any constant `c : ℕ`, `L`, and `t`, there is a single global gap `ε₀ > 0` such that
`QicTimeBounded L t x ≤ c` implies `QicTimeBoundedWithGap L t ε₀ x ≤ c` for all `x`. -/
theorem QicTimeBounded_le_natCast_iff_exists_gap (L : Set (List Bool)) (t : ℕ → ℕ) (c : ℕ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ x : List Bool,
      QicTimeBounded L t x ≤ c → QicTimeBoundedWithGap L t ε₀ x ≤ c := by
  classical
  let allP : Finset (List Bool) := (allBitsLe c).toFinset
  let validP : Finset (List Bool) :=
    allP.filter fun P => ∃ ε : ℝ, 0 < ε ∧ QuantumLConsistent L t ε P
  have hex : ∀ P ∈ validP, ∃ ε : ℝ, 0 < ε ∧ QuantumLConsistent L t ε P := fun P hP =>
    (Finset.mem_filter.mp hP).2
  by_cases hne : validP.Nonempty
  · choose gap hgap_pos hgap_cons using hex
    let epsOf : List Bool → ℝ := fun P => if hP : P ∈ validP then gap P hP else 1
    let vals : Finset ℝ := validP.image epsOf
    have hvals_ne : vals.Nonempty := hne.image epsOf
    let ε₀ : ℝ := vals.min' hvals_ne
    have hε₀_pos : 0 < ε₀ := by
      have hmem := Finset.min'_mem vals hvals_ne
      rw [Finset.mem_image] at hmem
      obtain ⟨P, hP, hPe⟩ := hmem
      dsimp only [ε₀]
      rw [← hPe]
      dsimp only [epsOf]
      rw [dite_eq_left hP]
      exact hgap_pos P hP
    refine ⟨ε₀, hε₀_pos, fun x hx => ?_⟩
    obtain ⟨P, ε, hlen, hε_pos, hcons, hdec⟩ := QicTimeBounded_le_natCast_iff.mp hx
    have hP_mem : P ∈ validP := Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr (mem_allBitsLe_of_length_le hlen), ε, hε_pos, hcons⟩
    have hε₀_le : ε₀ ≤ gap P hP_mem := by
      have hle := Finset.min'_le vals (epsOf P) (Finset.mem_image_of_mem epsOf hP_mem)
      simpa only [epsOf, dite_eq_left hP_mem] using hle
    have hcons' : QuantumLConsistent L t ε₀ P := (hgap_cons P hP_mem).mono_eps hε₀_pos hε₀_le
    have hdec' : QuantumDecides t ε₀ P x := by
      obtain ⟨U, hgenU, hUtrue⟩ := hdec
      obtain ⟨U', hgenU', hU'cons, _⟩ := hgap_cons P hP_mem x
      obtain rfl := GeneratesCircuitWithinFor_unique hgenU hgenU'
      rcases hU'cons with ht | hf
      · exact ⟨U, hgenU, lt_of_le_of_lt (by linarith) ht⟩
      · obtain ⟨_, _, _, hwf⟩ := hgenU
        have hsum := U.qubitProb_true_add_false x hwf.1
        have hgpos := hgap_pos P hP_mem
        linarith
    exact QicTimeBoundedWithGap_le_natCast_iff.mpr ⟨P, hlen, hcons', hdec'⟩
  · refine ⟨1, one_pos, fun x hx => ?_⟩
    obtain ⟨P, ε, hlen, hε_pos, hcons, _⟩ := QicTimeBounded_le_natCast_iff.mp hx
    exfalso
    exact hne ⟨P, Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr (mem_allBitsLe_of_length_le hlen), ε, hε_pos, hcons⟩⟩

/-- Safe parser running `condUniversalTMRunFor P y s` and checking `U.WellFormed req ∧ U.1 ≤ W ∧
U.2.length ≤ K`, falling back to the empty circuit `(max 2 W, [])`. -/
@[expose] def parseSimCircuit (P y : List Bool) (s req W K : ℕ) : QuantumCircuitDesc :=
  match condUniversalTMRunFor P y s with
  | none => (max 2 W, [])
  | some out =>
    match decodeQuantumCircuit? out with
    | none => (max 2 W, [])
    | some U =>
      if decide (U.WellFormed req ∧ U.1 ≤ W ∧ U.2.length ≤ K) then U else (max 2 W, [])

theorem parseSimCircuit_eq_of_generates {P y : List Bool} {s req W K : ℕ}
    {U : QuantumCircuitDesc} (hgen : GeneratesCircuitWithinFor P y s U req)
    (hUW : U.1 ≤ W) (hUK : U.2.length ≤ K) :
    parseSimCircuit P y s req W K = U := by
  obtain ⟨out, hmem, hdec, hwf⟩ := hgen
  rw [parseSimCircuit, Option.mem_def.mp hmem]
  dsimp only
  rw [hdec]
  dsimp only
  simp [hwf, hUW, hUK]

theorem parseSimCircuit_wellFormed (P y : List Bool) (s req W K : ℕ) :
    (parseSimCircuit P y s req W K).WellFormed (min req (max 2 W)) ∧
      (parseSimCircuit P y s req W K).1 ≤ max 2 W ∧
      (parseSimCircuit P y s req W K).2.length ≤ K := by
  unfold parseSimCircuit
  cases hrun : condUniversalTMRunFor P y s with
  | none =>
    dsimp only
    exact ⟨⟨by omega, min_le_right _ _, fun _ h => by cases h⟩, le_rfl, Nat.zero_le K⟩
  | some out =>
    dsimp only
    cases hdec : decodeQuantumCircuit? out with
    | none =>
      dsimp only
      exact ⟨⟨by omega, min_le_right _ _, fun _ h => by cases h⟩, le_rfl, Nat.zero_le K⟩
    | some U =>
      dsimp only
      split_ifs with h
      · have h' := of_decide_eq_true h
        exact ⟨⟨h'.1.1, (min_le_left _ _).trans h'.1.2.1, h'.1.2.2⟩,
          h'.2.1.trans (le_max_right _ _), h'.2.2⟩
      · exact ⟨⟨by omega, min_le_right _ _, fun _ hg => by cases hg⟩, le_rfl, Nat.zero_le K⟩

private def checkGateWF (m : ℕ) (g : GateCode) : Bool :=
  if g.1 then decide (g.2.1 < m) && decide (g.2.2 = [])
  else
    decide (g.2.1 < m) &&
      (decide (g.2.2.length ≤ 2) &&
        (!(g.2.2.any fun w => decide (w = g.2.1)) &&
          ((decide (g.2.2.length ≤ 1) ||
            decide (g.2.2.headD 0 ≠ g.2.2.tail.headD 0)) &&
            g.2.2.all (fun w => decide (w < m)))))

private theorem checkGateWF_eq (m : ℕ) (g : GateCode) :
    checkGateWF m g = decide (g.WellFormed m) := by
  rcases g with ⟨_ | _, tgt, cs⟩
  · rcases cs with _ | ⟨c₁, _ | ⟨c₂, _ | cs'⟩⟩ <;>
      simp only [checkGateWF, GateCode.WellFormed] <;> grind
  · by_cases h1 : tgt < m <;> by_cases h2 : cs =
    [] <;> simp [checkGateWF, GateCode.WellFormed, h1, h2]

private theorem computableInPolyTime_checkGateWF :
    ComputableInPolyTime (fun p : ℕ × GateCode => checkGateWF p.1 p.2)
      (encPair encUnary encGateCode) encBool := by
  let encP := encPair encUnary encGateCode
  have hm : ComputableInPolyTime (fun p : ℕ × GateCode => p.1) encP encUnary := .fst _ _
  have hg : ComputableInPolyTime (fun p : ℕ × GateCode => p.2) encP encGateCode := .snd _ _
  have hb : ComputableInPolyTime (fun p : ℕ × GateCode => p.2.1) encP encBool := hg.fst'
  have ht : ComputableInPolyTime (fun p : ℕ × GateCode => p.2.2.1) encP encUnary := hg.snd'.fst'
  have hcs : ComputableInPolyTime (fun p : ℕ × GateCode => p.2.2.2) encP (encList encUnary) :=
    hg.snd'.snd'
  have ht_lt : ComputableInPolyTime (fun p : ℕ × GateCode => decide (p.2.2.1 < p.1)) encP encBool :=
    ComputableInPolyTime.unary_lt.comp (ht.prod hm)
  have hnil : ComputableInPolyTime (fun p : ℕ × GateCode => decide (p.2.2.2 = [])) encP encBool :=
    hcs.decide_eq' (.const [])
  have hlen : ComputableInPolyTime (fun p : ℕ × GateCode => p.2.2.2.length) encP encUnary :=
    (ComputableInPolyTime.length_list encUnary).comp hcs
  have hle2 : ComputableInPolyTime (fun p : ℕ × GateCode => decide (p.2.2.2.length ≤ 2))
      encP encBool := ComputableInPolyTime.unary_le.comp (hlen.prod (.const 2))
  have hle1 : ComputableInPolyTime (fun p : ℕ × GateCode => decide (p.2.2.2.length ≤ 1))
      encP encBool := ComputableInPolyTime.unary_le.comp (hlen.prod (.const 1))
  have hh0 := ComputableInPolyTime.listHeadDWithInput hcs (.const 0)
  have hh1 := ComputableInPolyTime.listHeadDWithInput
    ((ComputableInPolyTime.listTail encUnary).comp hcs) (.const 0)
  have hne : ComputableInPolyTime
      (fun p : ℕ × GateCode => decide (p.2.2.2.headD 0 ≠ p.2.2.2.tail.headD 0)) encP encBool :=
    ComputableInPolyTime.bool_not.comp (hh0.decide_eq' hh1)
  have hnodup2 := ComputableInPolyTime.bool_or.comp (hle1.prod hne)
  have hany : ComputableInPolyTime
      (fun p : ℕ × GateCode => p.2.2.2.any fun w => decide (w = p.2.2.1)) encP encBool := by
    refine ComputableInPolyTime.anyWithInput hcs ?_
    exact (ComputableInPolyTime.snd encP encUnary).decide_eq' (ht.comp (.fst encP encUnary))
  have hnotmem := ComputableInPolyTime.bool_not.comp hany
  have hall : ComputableInPolyTime
      (fun p : ℕ × GateCode => p.2.2.2.all fun w => decide (w < p.1)) encP encBool := by
    refine ComputableInPolyTime.allWithInput hcs ?_
    exact ComputableInPolyTime.unary_lt.comp
      ((ComputableInPolyTime.snd encP encUnary).prod (hm.comp (.fst encP encUnary)))
  have hq := ComputableInPolyTime.bool_and.comp (ht_lt.prod hnil)
  have hc := ComputableInPolyTime.bool_and.comp (ht_lt.prod
    (ComputableInPolyTime.bool_and.comp (hle2.prod
      (ComputableInPolyTime.bool_and.comp (hnotmem.prod
        (ComputableInPolyTime.bool_and.comp (hnodup2.prod hall)))))))
  exact ComputableInPolyTime.ite' hb hq hc

private def parseSimCircuitAux (runRes : Option (List Bool)) (req W K : ℕ) : QuantumCircuitDesc :=
  match runRes with
  | none => (max 2 W, [])
  | some out =>
    match decodeQuantumCircuit? out with
    | none => (max 2 W, [])
    | some U =>
      if decide (U.WellFormed req ∧ U.1 ≤ W ∧ U.2.length ≤ K) then U else (max 2 W, [])

private theorem parseSimCircuitAux_cond (P y : List Bool) (s req W K : ℕ) :
    parseSimCircuitAux (condUniversalTMRunFor P y s) req W K = parseSimCircuit P y s req W K := by
  rfl

private theorem computableInPolyTime_parseSimCircuitCheck {α : Type} {enc : α ↪ List Bool}
    {req W K : α → ℕ}
    (hreq : ComputableInPolyTime req enc encUnary)
    (hW : ComputableInPolyTime W enc encUnary)
    (hK : ComputableInPolyTime K enc encUnary) :
    ComputableInPolyTime
      (fun q : (α × List Bool) × QuantumCircuitDesc =>
        decide (q.2.WellFormed (req q.1.1) ∧ q.2.1 ≤ W q.1.1 ∧ q.2.2.length ≤ K q.1.1))
      (encPair (encPair enc encBits) encQuantumCircuit) encBool := by
  let encQ := encPair (encPair enc encBits) encQuantumCircuit
  have ha : ComputableInPolyTime (fun q : (α × List Bool) × QuantumCircuitDesc => q.1.1)
      encQ enc := (ComputableInPolyTime.fst _ _).fst'
  have hU : ComputableInPolyTime (fun q : (α × List Bool) × QuantumCircuitDesc => q.2)
      encQ encQuantumCircuit := .snd _ _
  have hU1 : ComputableInPolyTime (fun q : (α × List Bool) × QuantumCircuitDesc => q.2.1)
      encQ encUnary := hU.fst'
  have hU2 : ComputableInPolyTime
      (fun q : (α × List Bool) × QuantumCircuitDesc => q.2.2) encQ (encList encGateCode) :=
    hU.snd'
  have h0lt : ComputableInPolyTime
      (fun q : (α × List Bool) × QuantumCircuitDesc => decide (0 < q.2.1)) encQ encBool :=
    ComputableInPolyTime.unary_lt.comp ((ComputableInPolyTime.const (encIn := encQ) 0).prod hU1)
  have hrle : ComputableInPolyTime
      (fun q : (α × List Bool) × QuantumCircuitDesc => decide (req q.1.1 ≤ q.2.1)) encQ encBool :=
    ComputableInPolyTime.unary_le.comp ((hreq.comp ha).prod hU1)
  have huw : ComputableInPolyTime
      (fun q : (α × List Bool) × QuantumCircuitDesc => decide (q.2.1 ≤ W q.1.1)) encQ encBool :=
    ComputableInPolyTime.unary_le.comp (hU1.prod (hW.comp ha))
  have huk : ComputableInPolyTime
      (fun q : (α × List Bool) × QuantumCircuitDesc => decide (q.2.2.length ≤ K q.1.1))
      encQ encBool :=
    ComputableInPolyTime.unary_le.comp
      (((ComputableInPolyTime.length_list _).comp hU2).prod (hK.comp ha))
  have hall_wf : ComputableInPolyTime
      (fun q : (α × List Bool) × QuantumCircuitDesc => q.2.2.all fun g => checkGateWF q.2.1 g)
      encQ encBool := by
    refine ComputableInPolyTime.allWithInput hU2 ?_
    exact computableInPolyTime_checkGateWF.comp
      ((hU1.comp (.fst encQ encGateCode)).prod (.snd encQ encGateCode))
  have h1 := ComputableInPolyTime.bool_and.comp (h0lt.prod hrle)
  have h2 := ComputableInPolyTime.bool_and.comp (h1.prod hall_wf)
  have h3 := ComputableInPolyTime.bool_and.comp (h2.prod huw)
  have h4 := ComputableInPolyTime.bool_and.comp (h3.prod huk)
  refine h4.of_enc_eq fun q => congrArg encBool ?_
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply, QuantumCircuitDesc.WellFormed_iff, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, checkGateWF_eq, and_assoc]

private theorem parseSimCircuitAux_eq (r : Option (List Bool)) (req W K : ℕ) :
    Option.elim r (max 2 W, ([] : List GateCode)) (fun out =>
      Option.elim (decodeQuantumCircuit? out) (max 2 W, ([] : List GateCode)) fun U =>
        if decide (U.WellFormed req ∧ U.1 ≤ W ∧ U.2.length ≤ K) = true then U
        else (max 2 W, ([] : List GateCode))) =
    parseSimCircuitAux r req W K := by
  have hdecEq : ∀ (md : Option QuantumCircuitDesc),
      (Option.elim md (max 2 W, ([] : List GateCode)) fun U =>
        if decide (U.WellFormed req ∧ U.1 ≤ W ∧ U.2.length ≤ K) = true then U
        else (max 2 W, ([] : List GateCode))) =
      (match md with
      | none => (max 2 W, ([] : List GateCode))
      | some U =>
        if decide (U.WellFormed req ∧ U.1 ≤ W ∧ U.2.length ≤ K) then U
        else (max 2 W, ([] : List GateCode))) := fun md => by
    cases md <;> rfl
  cases r with
  | none => rfl
  | some out => exact hdecEq (decodeQuantumCircuit? out)

private theorem computableInPolyTime_parseSimCircuitAux {α : Type} {enc : α ↪ List Bool}
    {runRes : α → Option (List Bool)} {req W K : α → ℕ}
    (hrun : ComputableInPolyTime runRes enc (encOption encBits))
    (hreq : ComputableInPolyTime req enc encUnary)
    (hW : ComputableInPolyTime W enc encUnary)
    (hK : ComputableInPolyTime K enc encUnary) :
    ComputableInPolyTime (fun a => parseSimCircuitAux (runRes a) (req a) (W a) (K a))
      enc encQuantumCircuit := by
  have hdef : ComputableInPolyTime (fun a => ((max 2 (W a), ([] : List GateCode)) :
      QuantumCircuitDesc)) enc encQuantumCircuit := by
    have hlt := ComputableInPolyTime.unary_lt.comp ((ComputableInPolyTime.const 2).prod hW)
    have h2W : ComputableInPolyTime (fun a => max 2 (W a)) enc encUnary :=
      (ComputableInPolyTime.ite' hlt hW (ComputableInPolyTime.const 2)).of_enc_eq fun a => by
        by_cases h : 2 < W a
        · simp [h, max_eq_right h.le]
        · simp [h, max_eq_left (Nat.le_of_not_lt h)]
    exact h2W.prod (ComputableInPolyTime.const ([] : List GateCode))
  have hdecU : ComputableInPolyTime (fun p : α × List Bool => decodeQuantumCircuit? p.2)
      (encPair enc encBits) (encOption encQuantumCircuit) :=
    computableInPolyTime_decodeQuantumCircuit?.comp (.snd _ _)
  have hcheck := computableInPolyTime_parseSimCircuitCheck hreq hW hK
  have hite0 := ComputableInPolyTime.ite' hcheck (.snd (encPair enc encBits) encQuantumCircuit)
    (hdef.comp ((ComputableInPolyTime.fst (encPair enc encBits) encQuantumCircuit).fst'))
  have hite : ComputableInPolyTime
      (fun q : (α × List Bool) × QuantumCircuitDesc =>
        if decide (q.2.WellFormed (req q.1.1) ∧ q.2.1 ≤ W q.1.1 ∧ q.2.2.length ≤ K q.1.1) = true
        then q.2 else (max 2 (W q.1.1), ([] : List GateCode)))
      (encPair (encPair enc encBits) encQuantumCircuit) encQuantumCircuit :=
    hite0.of_enc_eq fun _ => rfl
  have hinner := ComputableInPolyTime.optionElimWithInput
    (body := fun (p : α × List Bool) (U : QuantumCircuitDesc) =>
      if decide (U.WellFormed (req p.1) ∧ U.1 ≤ W p.1 ∧ U.2.length ≤ K p.1) = true
      then U else (max 2 (W p.1), ([] : List GateCode)))
    hdecU (hdef.comp (.fst enc encBits)) hite
  have houter := ComputableInPolyTime.optionElimWithInput
    (body := fun (a : α) (out : List Bool) =>
      Option.elim (decodeQuantumCircuit? out) (max 2 (W a), ([] : List GateCode)) fun U =>
        if decide (U.WellFormed (req a) ∧ U.1 ≤ W a ∧ U.2.length ≤ K a) = true then U
        else (max 2 (W a), ([] : List GateCode)))
    hrun hdef hinner
  exact houter.of_enc_eq fun a =>
    congrArg encQuantumCircuit (parseSimCircuitAux_eq (runRes a) (req a) (W a) (K a)).symm

theorem computableInPolyTime_parseSimCircuit {α : Type} {enc : α ↪ List Bool}
    {P y : α → List Bool} {s req W K : α → ℕ}
    (hP : ComputableInPolyTime P enc encBits)
    (hy : ComputableInPolyTime y enc encBits)
    (hs : ComputableInPolyTime s enc encUnary)
    (hreq : ComputableInPolyTime req enc encUnary)
    (hW : ComputableInPolyTime W enc encUnary)
    (hK : ComputableInPolyTime K enc encUnary) :
    ComputableInPolyTime (fun a => parseSimCircuit (P a) (y a) (s a) (req a) (W a) (K a))
      enc encQuantumCircuit := by
  have hrun0 := computableInPolyTime_condUniversalTMRunFor.comp (hP.prod (hy.prod hs))
  have hrun : ComputableInPolyTime (fun a => condUniversalTMRunFor (P a) (y a) (s a))
      enc (encOption encBits) :=
    hrun0.of_enc_eq fun _ => rfl
  exact (computableInPolyTime_parseSimCircuitAux hrun hreq hW hK).of_enc_eq fun a =>
    congrArg encQuantumCircuit (parseSimCircuitAux_cond (P a) (y a) (s a) (req a) (W a) (K a))

/-! ### Section 2: General-Bias Majority-Vote Amplification -/

private def voteWeightBias {Ω : Type*} [DecidableEq Ω] (δ₀ : ℝ) (G : Finset Ω) (a : Ω) : ℝ :=
  if a ∈ G then 1 - δ₀ else 1 + δ₀

private theorem voteWeightBias_nonneg {Ω : Type*} [DecidableEq Ω] {δ₀ : ℝ} (hδ0 : 0 < δ₀)
    (hδ1 : δ₀ ≤ 1 / 2) (G : Finset Ω) (a : Ω) : 0 ≤ voteWeightBias δ₀ G a := by
  unfold voteWeightBias
  split_ifs <;> linarith

private theorem voteWeightBias_lower {Ω : Type*} [DecidableEq Ω] {δ₀ : ℝ} (hδ0 : 0 < δ₀)
    (hδ1 : δ₀ ≤ 1 / 2) (G : Finset Ω) {r : ℕ} (ω : Fin (2 * r) → Ω)
    (hω : (univ.filter fun i => ω i ∈ G).card ≤ r) :
    (1 - δ₀ ^ 2) ^ r ≤ ∏ i, voteWeightBias δ₀ G (ω i) := by
  have hpart := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * r))))
    (fun i => ω i ∈ G)
  rw [card_univ, Fintype.card_fin] at hpart
  set kG := (univ.filter fun i => ω i ∈ G).card
  set kB := (univ.filter fun i => ¬ω i ∈ G).card
  have hkG : kG ≤ r := hω
  have hkB : r ≤ kB := by omega
  have hprod : ∏ i, voteWeightBias δ₀ G (ω i) = (1 - δ₀) ^ kG * (1 + δ₀) ^ kB := by
    simp only [voteWeightBias, prod_ite, prod_const]
    dsimp only [kG, kB]
  rw [hprod]
  have h1m_pos : 0 < 1 - δ₀ := by linarith
  have h1m_le1 : 1 - δ₀ ≤ 1 := by linarith
  have h1p_ge1 : 1 ≤ 1 + δ₀ := by linarith
  have hk1 : (1 - δ₀) ^ r ≤ (1 - δ₀) ^ kG :=
    pow_le_pow_of_le_one h1m_pos.le h1m_le1 hkG
  have hk2 : (1 + δ₀) ^ r ≤ (1 + δ₀) ^ kB :=
    pow_le_pow_right₀ h1p_ge1 hkB
  have hmul : (1 - δ₀) ^ r * (1 + δ₀) ^ r ≤ (1 - δ₀) ^ kG * (1 + δ₀) ^ kB :=
    mul_le_mul hk1 hk2 (pow_nonneg (by linarith) _) (pow_nonneg h1m_pos.le _)
  rw [← mul_pow] at hmul
  simpa only [show (1 - δ₀) * (1 + δ₀) = 1 - δ₀ ^ 2 by ring] using hmul

private theorem sum_mul_voteWeightBias_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (q : Ω → ℝ) (hsum : ∑ ω, q ω = 1) (G : Finset Ω) {δ₀ : ℝ} (hδ0 : 0 < δ₀)
    (hG : 1 / 2 + δ₀ ≤ ∑ ω ∈ G, q ω) :
    ∑ a, q a * voteWeightBias δ₀ G a ≤ 1 - 2 * δ₀ ^ 2 := by
  have hsplit := sum_filter_add_sum_filter_not (univ : Finset Ω) (fun a => a ∈ G)
    (fun a => q a * voteWeightBias δ₀ G a)
  have h1 : ∑ a ∈ univ with a ∈ G, q a * voteWeightBias δ₀ G a =
      (∑ a ∈ G, q a) * (1 - δ₀) := by
    rw [filter_mem_eq_inter, univ_inter, sum_mul]
    refine sum_congr rfl fun a ha => ?_
    simp [voteWeightBias, ha]
  have h2 : ∑ a ∈ univ with ¬a ∈ G, q a * voteWeightBias δ₀ G a =
      (1 - ∑ a ∈ G, q a) * (1 + δ₀) := by
    have hqsplit := sum_filter_add_sum_filter_not (univ : Finset Ω) (fun a => a ∈ G) q
    rw [filter_mem_eq_inter, univ_inter, hsum] at hqsplit
    have hcong : ∑ x with ¬x ∈ G, q x * voteWeightBias δ₀ G x =
        ∑ x with ¬x ∈ G, q x * (1 + δ₀) :=
      sum_congr rfl fun a ha => by simp [voteWeightBias, (mem_filter.mp ha).2]
    rw [hcong, ← sum_mul]
    have hsum_not : ∑ x with ¬x ∈ G, q x = 1 - ∑ a ∈ G, q a := by linarith
    rw [hsum_not]
  rw [← hsplit, h1, h2]
  nlinarith

/-- **General-bias majority-vote bound**: if each trial succeeds with probability `≥ 1 / 2 + δ₀`
(`0 < δ₀ ≤ 1 / 2`), then at most `r` of `2 * r` independent trials succeed with probability at most
`(1 - 2 * δ₀ ^ 2) ^ r`. -/
theorem sum_prod_le_of_card_filter_le_of_bias {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (q : Ω → ℝ) (hq : ∀ ω, 0 ≤ q ω) (hsum : ∑ ω, q ω = 1) (G : Finset Ω) {δ₀ : ℝ}
    (hδ0 : 0 < δ₀) (hδ1 : δ₀ ≤ 1 / 2) (hG : 1 / 2 + δ₀ ≤ ∑ ω ∈ G, q ω) (r : ℕ) :
    ∑ ω : Fin (2 * r) → Ω with (univ.filter fun i => ω i ∈ G).card ≤ r, ∏ i, q (ω i) ≤
      (1 - 2 * δ₀ ^ 2) ^ r := by
  have hmean0 : 0 ≤ ∑ a, q a * voteWeightBias δ₀ G a :=
    sum_nonneg fun a _ => mul_nonneg (hq a) (voteWeightBias_nonneg hδ0 hδ1 G a)
  have h1u_pos : 0 < 1 - δ₀ ^ 2 := by nlinarith
  have h12u_nn : 0 ≤ 1 - 2 * δ₀ ^ 2 := by nlinarith
  have hpow_pos : 0 < (1 - δ₀ ^ 2) ^ r := pow_pos h1u_pos r
  rw [← mul_le_mul_iff_of_pos_left hpow_pos]
  calc (1 - δ₀ ^ 2) ^ r *
        ∑ ω : Fin (2 * r) → Ω with (univ.filter fun i => ω i ∈ G).card ≤ r, ∏ i, q (ω i)
      ≤ ∑ ω : Fin (2 * r) → Ω with (univ.filter fun i => ω i ∈ G).card ≤ r,
          ∏ i, (q (ω i) * voteWeightBias δ₀ G (ω i)) := by
        rw [mul_sum]
        refine sum_le_sum fun ω hω => ?_
        rw [prod_mul_distrib, mul_comm]
        exact mul_le_mul_of_nonneg_left (voteWeightBias_lower hδ0 hδ1 G ω (mem_filter.mp hω).2)
          (prod_nonneg fun i _ => hq _)
    _ ≤ ∑ ω : Fin (2 * r) → Ω, ∏ i, (q (ω i) * voteWeightBias δ₀ G (ω i)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω _ _ =>
          prod_nonneg fun i _ => mul_nonneg (hq _) (voteWeightBias_nonneg hδ0 hδ1 G _)
    _ = (∑ a, q a * voteWeightBias δ₀ G a) ^ (2 * r) :=
        (Fintype.sum_pow (fun a => q a * voteWeightBias δ₀ G a) (2 * r)).symm
    _ ≤ (1 - 2 * δ₀ ^ 2) ^ (2 * r) :=
        pow_le_pow_left₀ hmean0 (sum_mul_voteWeightBias_le q hsum G hδ0 hG) _
    _ = ((1 - 2 * δ₀ ^ 2) ^ 2) ^ r := by rw [← pow_mul, mul_comm 2 r, pow_mul]
    _ ≤ ((1 - δ₀ ^ 2) * (1 - 2 * δ₀ ^ 2)) ^ r :=
        pow_le_pow_left₀ (by positivity) (by nlinarith) r
    _ = (1 - δ₀ ^ 2) ^ r * (1 - 2 * δ₀ ^ 2) ^ r := mul_pow _ _ r

/-- Elementary exponential error decay: repeating `Nat.ceil (1 / (2 * δ₀ ^ 2)) * m` times pushes
`(1 - 2 * δ₀ ^ 2) ^ r` down to at most `2 ^ (-m)`. -/
theorem one_sub_two_mul_sq_pow_le_inv_two_pow {δ₀ : ℝ} (hδ0 : 0 < δ₀) (hδ1 : δ₀ ≤ 1 / 2) (m : ℕ) :
    (1 - 2 * δ₀ ^ 2) ^ (Nat.ceil (1 / (2 * δ₀ ^ 2)) * m) ≤ ((2 : ℝ) ^ m)⁻¹ := by
  set x := 2 * δ₀ ^ 2
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 / 2 := by dsimp [x]; nlinarith
  let K := Nat.ceil (1 / x)
  have hKx : 1 ≤ (K : ℝ) * x :=
    (div_le_iff₀ hx0).mp (by simpa [one_div, K] using Nat.le_ceil (1 / x))
  have h2le : (2 : ℝ) ≤ (1 + x) ^ K := by
    have hbern := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ x) K
    linarith
  have hprod_le1 : (1 - x) ^ K * (1 + x) ^ K ≤ 1 := by
    rw [← mul_pow, show (1 - x) * (1 + x) = 1 - x ^ 2 by ring]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have hblock : (1 - x) ^ K ≤ (2 : ℝ)⁻¹ := by
    have h1 : (1 - x) ^ K * 2 ≤ (1 - x) ^ K * (1 + x) ^ K :=
      mul_le_mul_of_nonneg_left h2le (pow_nonneg (by linarith) K)
    linarith [h1.trans hprod_le1]
  rw [pow_mul, ← inv_pow]
  exact pow_le_pow_left₀ (pow_nonneg (by linarith) K) hblock m

private theorem sum_bernoulli_gc (p : ℝ) : ∑ c : Bool, (if c then p else 1 - p) = 1 := by simp

theorem one_sub_le_acceptProb_threshold_of_bias {n w r : ℕ} {gs : List GateCode}
    (hw : 0 < w) (hn : n ≤ w) (hgs : ∀ g ∈ gs, WellFormed w g) {x : List Bool}
    (hx : x.length = n) {δ₀ : ℝ} (hδ0 : 0 < δ₀) (hδ1 : δ₀ ≤ 1 / 2)
    (hacc : 1 / 2 + δ₀ ≤ acceptProb w gs x) :
    1 - (1 - 2 * δ₀ ^ 2) ^ r ≤
      acceptProb (Amplify.width w (2 * r) r) (Amplify.codes n w (2 * r) r gs) x := by
  set p := acceptProb w gs x
  have hp1 : p ≤ 1 := acceptProb_le_one w gs x
  have hp0 : 0 ≤ p := acceptProb_nonneg w gs x
  have hq : ∀ c : Bool, 0 ≤ if c then p else 1 - p := fun c => by cases c <;> simp <;> linarith
  have hbad := sum_prod_le_of_card_filter_le_of_bias (fun c : Bool => if c then p else 1 - p)
    hq (sum_bernoulli_gc p) {true} hδ0 hδ1 (by simpa using hacc) r
  simp only [mem_singleton] at hbad
  have htotal := (Fintype.sum_pow (fun c : Bool => if c then p else 1 - p) (2 * r)).symm
  rw [sum_bernoulli_gc, one_pow, ← sum_filter_add_sum_filter_not univ
    (fun b : Fin (2 * r) → Bool => r < (univ.filter fun j => b j = true).card)] at htotal
  simp only [not_lt] at htotal
  rw [acceptProb_threshold_codes hw hn hgs x hx]
  linarith

theorem acceptProb_threshold_le_of_bias {n w r : ℕ} {gs : List GateCode}
    (hw : 0 < w) (hn : n ≤ w) (hgs : ∀ g ∈ gs, WellFormed w g) {x : List Bool}
    (hx : x.length = n) {δ₀ : ℝ} (hδ0 : 0 < δ₀) (hδ1 : δ₀ ≤ 1 / 2)
    (hacc : acceptProb w gs x ≤ 1 / 2 - δ₀) :
    acceptProb (Amplify.width w (2 * r) r) (Amplify.codes n w (2 * r) r gs) x ≤
      (1 - 2 * δ₀ ^ 2) ^ r := by
  set p := acceptProb w gs x
  have hp1 : p ≤ 1 := acceptProb_le_one w gs x
  have hp0 : 0 ≤ p := acceptProb_nonneg w gs x
  have hq : ∀ c : Bool, 0 ≤ if c then p else 1 - p := fun c => by cases c <;> simp <;> linarith
  have hbad := sum_prod_le_of_card_filter_le_of_bias (fun c : Bool => if c then p else 1 - p)
    hq (sum_bernoulli_gc p) {false} hδ0 hδ1 (by simpa using (by linarith : 1 / 2 + δ₀ ≤ 1 - p)) r
  simp only [mem_singleton] at hbad
  rw [acceptProb_threshold_codes hw hn hgs x hx]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun b hb => ?_)
    fun b _ _ => prod_nonneg fun j _ => hq _) hbad
  rw [mem_filter] at hb ⊢
  refine ⟨mem_univ _, ?_⟩
  have hpart := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * r))))
    (fun j => b j = true)
  have e : (univ.filter fun j => ¬b j = true) = univ.filter fun j => b j = false := by
    ext j; simp
  rw [e, card_univ, Fintype.card_fin] at hpart
  omega

/-! ### Section 3: Amplified Universal Simulator Queries (`simConfCodes` and `simAnsCodes`) -/

/-- Register width of an amplified universal simulator query with work width `W`, slot budget `K`,
and `2 * r` majority copies. -/
@[expose] def simQueryWidth (W K r : ℕ) : ℕ :=
  Amplify.width (simWidth W K) (2 * r) r

/-- Amplified majority-vote circuit measuring qubit `0` (`confidence`) of `simCodes W K`. -/
@[expose] def simConfCodes (W K r : ℕ) : List GateCode :=
  Amplify.codes (scBase W K) (simWidth W K) (2 * r) r (simCodes W K)

/-- Amplified majority-vote circuit measuring qubit `1` (`answer`, swapped to `0`) of
`simCodes W K`. -/
@[expose] def simAnsCodes (W K r : ℕ) : List GateCode :=
  Amplify.codes (scBase W K) (simWidth W K) (2 * r) r (simCodes W K ++ swapCodes 1)

/-- Canonical `scBase W K`-bit input string for `simCodes W K` simulating `(gs, y)`. -/
@[expose] def simQueryInp (W K : ℕ) (gs : List GateCode) (y : List Bool) : List Bool :=
  List.ofFn (inputState W y) ++ encodeCircuitSlots W K gs

theorem length_simQueryInp (W K : ℕ) (gs : List GateCode) (y : List Bool) :
    (simQueryInp W K gs y).length = scBase W K := by
  simp [simQueryInp, length_encodeCircuitSlots, scBase_eq]

theorem scBase_le_simWidth (W K : ℕ) : scBase W K ≤ simWidth W K := by
  simp only [simWidth_eq, scBase_eq, slotSize_eq]; omega

theorem simWidth_pos (W K : ℕ) : 0 < simWidth W K := by
  simp only [simWidth_eq]; omega

theorem simQueryWidth_pos (W K r : ℕ) : 0 < simQueryWidth W K r :=
  lt_of_le_of_lt (Nat.zero_le _) Amplify.base_lt_width

theorem wellFormed_simCodes_append_swapCodes (W K : ℕ) :
    ∀ g ∈ simCodes W K ++ swapCodes 1, g.WellFormed (simWidth W K) := fun g hg => by
  rcases List.mem_append.mp hg with hg | hg
  · exact wellFormed_simCodes W K g hg
  · have hlt : 1 < simWidth W K := by simp [simWidth_eq]; omega
    exact (isClassical_swapCodes Nat.zero_lt_one hlt g hg).2

theorem wellFormed_simConfCodes (W K r : ℕ) :
    ∀ g ∈ simConfCodes W K r, g.WellFormed (simQueryWidth W K r) := by
  intro g hg
  have hw := simWidth_pos W K
  rcases List.mem_append.mp hg with hg | hg
  · exact (Amplify.isClassical_copyCodes (scBase_le_simWidth W K) hw g hg).2
  rcases List.mem_append.mp hg with hg | hg
  · obtain ⟨j, hj, hg'⟩ := List.mem_flatMap.mp hg
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg'
    exact (wellFormed_simCodes W K g₀ hg₀).shift (Amplify.block_le_width (List.mem_range.mp hj))
  · exact (Amplify.isClassical_counter_swap hw g hg).2

theorem wellFormed_simAnsCodes (W K r : ℕ) :
    ∀ g ∈ simAnsCodes W K r, g.WellFormed (simQueryWidth W K r) := by
  intro g hg
  have hw := simWidth_pos W K
  rcases List.mem_append.mp hg with hg | hg
  · exact (Amplify.isClassical_copyCodes (scBase_le_simWidth W K) hw g hg).2
  rcases List.mem_append.mp hg with hg | hg
  · obtain ⟨j, hj, hg'⟩ := List.mem_flatMap.mp hg
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg'
    exact (wellFormed_simCodes_append_swapCodes W K g₀ hg₀).shift
      (Amplify.block_le_width (List.mem_range.mp hj))
  · exact (Amplify.isClassical_counter_swap hw g hg).2

private theorem computableInPolyTime_scBase_of {α : Type} {enc : α ↪ List Bool}
    {W K : α → ℕ} (hW : ComputableInPolyTime W enc encUnary)
    (hK : ComputableInPolyTime K enc encUnary) :
    ComputableInPolyTime (fun a => scBase (W a) (K a)) enc encUnary := by
  simp_rw [scBase_eq, slotSize_eq]
  exact hW.unary_add' (hK.unary_mul'
    (((ComputableInPolyTime.const 3).unary_mul' hW).unary_add' (.const 4)))

theorem computableInPolyTime_simQueryWidth {α : Type} {enc : α ↪ List Bool}
    {W K r : α → ℕ} (hW : ComputableInPolyTime W enc encUnary)
    (hK : ComputableInPolyTime K enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun a => simQueryWidth (W a) (K a) (r a)) enc encUnary := by
  unfold simQueryWidth Amplify.width Amplify.base
  have hw := computableInPolyTime_simWidth.comp (hW.prod hK)
  have hk1 := ((ComputableInPolyTime.const 2).unary_mul' hr).unary_add' (.const 1)
  have hr1 := hr.unary_add' (.const 1)
  exact ((hk1.unary_mul' hw).unary_add' (.const 1)).unary_add' (hk1.unary_mul' hr1)

theorem computableInPolyTime_simConfCodes {α : Type} {enc : α ↪ List Bool}
    {W K r : α → ℕ} (hW : ComputableInPolyTime W enc encUnary)
    (hK : ComputableInPolyTime K enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun a => simConfCodes (W a) (K a) (r a)) enc (encList encGateCode) := by
  have hn : ComputableInPolyTime (fun a => scBase (W a) (K a)) enc encUnary :=
    computableInPolyTime_scBase_of hW hK
  have hw0 := computableInPolyTime_simWidth.comp (hW.prod hK)
  have hw : ComputableInPolyTime (fun a => simWidth (W a) (K a)) enc encUnary :=
    hw0.of_enc_eq fun a => congrArg encUnary (by simp only [Function.comp_apply])
  have h2r0 := (ComputableInPolyTime.const 2).unary_mul' hr
  have h2r : ComputableInPolyTime (fun a => 2 * r a) enc encUnary :=
    h2r0.of_enc_eq fun _ => rfl
  have hgs0 := computableInPolyTime_simCodes.comp (hW.prod hK)
  have hgs : ComputableInPolyTime (fun a => simCodes (W a) (K a)) enc (encList encGateCode) :=
    hgs0.of_enc_eq fun a => congrArg (encList encGateCode) (by simp only [Function.comp_apply])
  exact (Amplify.computableInPolyTime_codes (enc := enc) hn hw h2r hr hgs).of_enc_eq fun _ =>
    congrArg (encList encGateCode) (by simp only [simConfCodes])

theorem computableInPolyTime_simAnsCodes {α : Type} {enc : α ↪ List Bool}
    {W K r : α → ℕ} (hW : ComputableInPolyTime W enc encUnary)
    (hK : ComputableInPolyTime K enc encUnary)
    (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun a => simAnsCodes (W a) (K a) (r a)) enc (encList encGateCode) := by
  have hn : ComputableInPolyTime (fun a => scBase (W a) (K a)) enc encUnary :=
    computableInPolyTime_scBase_of hW hK
  have hw0 := computableInPolyTime_simWidth.comp (hW.prod hK)
  have hw : ComputableInPolyTime (fun a => simWidth (W a) (K a)) enc encUnary :=
    hw0.of_enc_eq fun a => congrArg encUnary (by simp only [Function.comp_apply])
  have h2r0 := (ComputableInPolyTime.const 2).unary_mul' hr
  have h2r : ComputableInPolyTime (fun a => 2 * r a) enc encUnary :=
    h2r0.of_enc_eq fun _ => rfl
  have hgs0 := computableInPolyTime_simCodes.comp (hW.prod hK)
  have hgs1 : ComputableInPolyTime (fun a => simCodes (W a) (K a)) enc (encList encGateCode) :=
    hgs0.of_enc_eq fun a => congrArg (encList encGateCode) (by simp only [Function.comp_apply])
  have hgs : ComputableInPolyTime (fun a => simCodes (W a) (K a) ++ swapCodes 1) enc
      (encList encGateCode) :=
    hgs1.listAppend' (.const (swapCodes 1))
  exact (Amplify.computableInPolyTime_codes (enc := enc) hn hw h2r hr hgs).of_enc_eq fun _ =>
    congrArg (encList encGateCode) (by simp only [simAnsCodes])

theorem computableInPolyTime_simQueryInp {α : Type} {enc : α ↪ List Bool}
    {W K : α → ℕ} {gs : α → List GateCode} {y : α → List Bool}
    (hW : ComputableInPolyTime W enc encUnary) (hK : ComputableInPolyTime K enc encUnary)
    (hgs : ComputableInPolyTime gs enc (encList encGateCode))
    (hy : ComputableInPolyTime y enc encBits) :
    ComputableInPolyTime (fun a => simQueryInp (W a) (K a) (gs a) (y a)) enc encBits := by
  have hrng : ComputableInPolyTime (fun a => List.range (W a)) enc (encList encUnary) :=
    ComputableInPolyTime.range.comp hW
  have hmap : ComputableInPolyTime
      (fun a => (List.range (W a)).map fun i => (y a).getD i false) enc (encList encBool) :=
    ComputableInPolyTime.mapWithInput hrng
      (ComputableInPolyTime.bitsGetDWithInput (hy.comp (.fst _ _)) (.snd _ _) false)
  have hofn : (fun a => (List.range (W a)).map fun i => (y a).getD i false) =
      fun a => List.ofFn (inputState (W a) (y a)) := by
    funext a
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
    simp [Quantum.inputState]
  have hleft : ComputableInPolyTime (fun a => List.ofFn (inputState (W a) (y a))) enc encBits := by
    rw [← hofn]
    exact (bits_encList_polyTime encBool).2.comp hmap
  have hright : ComputableInPolyTime (fun a => encodeCircuitSlots (W a) (K a) (gs a)) enc encBits :=
    computableInPolyTime_encodeCircuitSlots.comp ((hW.prod hK).prod hgs)
  exact ComputableInPolyTime.bitsAppend hleft hright

private theorem acceptProb_simCodes_swapCodes {W K req : ℕ} {U : QuantumCircuitDesc}
    (hwf : U.WellFormed req) (hUW : U.1 ≤ W) (hlen : U.2.length ≤ K) (hU2 : 2 ≤ U.1)
    (y : List Bool) (hy : y.length ≤ U.1) :
    acceptProb (simWidth W K) (simCodes W K ++ swapCodes 1) (simQueryInp W K U.2 y) =
      U.qubitProb y 1 true := by
  have hlt : 1 < simWidth W K := by simp [simWidth_eq]; omega
  have hsw : IsClassical (simWidth W K) (swapCodes 1) := isClassical_swapCodes Nat.zero_lt_one hlt
  have hs0 : 0 < simWidth W K := simWidth_pos W K
  rw [Cslib.Quantum.acceptProb, Circuit.run, Circuit.ofCodes_append, Circuit.eval_append,
    Circuit.measureProb_eval_ofCodes hsw]
  have hset : (univ.filter fun z => classicalRun (swapCodes 1) z ∈ accepting (simWidth W K)) =
      patternAt (simWidth W K) [(1, true)] := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_accepting hs0, mem_patternAt,
      List.mem_singleton, forall_eq, hlt, true_and]
    rw [← readBit_fin (classicalRun (swapCodes 1) z) ⟨0, hs0⟩]
    change readBit (classicalRun (swapCodes 1) z) 0 = true ↔ _
    rw [readBit_classicalRun_swapCodes Nat.zero_lt_one hlt, readBit_of_lt z hlt]
  rw [← sum_filter, hset]
  exact universalQSim_correct hwf hUW hlen y hy (by omega : 1 < U.1) true

theorem one_sub_le_acceptProb_simConfCodes {W K r req : ℕ} {U : QuantumCircuitDesc}
    (hwf : U.WellFormed req) (hUW : U.1 ≤ W) (hlen : U.2.length ≤ K)
    {y : List Bool} (hy : y.length ≤ U.1) {δ₀ : ℝ} (hδ0 : 0 < δ₀) (hδ1 : δ₀ ≤ 1 / 2)
    (hq : 1 / 2 + δ₀ ≤ U.qubitProb y 0 true) :
    1 - (1 - 2 * δ₀ ^ 2) ^ r ≤
      acceptProb (simQueryWidth W K r) (simConfCodes W K r) (simQueryInp W K U.2 y) := by
  refine one_sub_le_acceptProb_threshold_of_bias (simWidth_pos W K) (scBase_le_simWidth W K)
    (wellFormed_simCodes W K) (length_simQueryInp W K U.2 y) hδ0 hδ1 ?_
  have h0U : 0 < U.1 := hwf.1
  have h0sim : 0 < simWidth W K := simWidth_pos W K
  have hacc : acceptProb (simWidth W K) (simCodes W K) (simQueryInp W K U.2 y) =
      U.qubitProb y 0 true := by
    have heq := universalQSim_correct hwf hUW hlen y hy h0U true
    rw [← heq]
    unfold Cslib.Quantum.acceptProb patternProb
    congr 1
    ext z
    simp only [mem_accepting h0sim, mem_patternAt, List.mem_singleton, forall_eq,
      readBit_of_lt z h0sim]
    exact ⟨fun hz => ⟨h0sim, hz⟩, fun ⟨_, hz⟩ => hz⟩
  rwa [hacc]

theorem acceptProb_simConfCodes_le {W K r req : ℕ} {U : QuantumCircuitDesc}
    (hwf : U.WellFormed req) (hUW : U.1 ≤ W) (hlen : U.2.length ≤ K)
    {y : List Bool} (hy : y.length ≤ U.1) {δ₀ : ℝ} (hδ0 : 0 < δ₀) (hδ1 : δ₀ ≤ 1 / 2)
    (hq : 1 / 2 + δ₀ ≤ U.qubitProb y 0 false) :
    acceptProb (simQueryWidth W K r) (simConfCodes W K r) (simQueryInp W K U.2 y) ≤
      (1 - 2 * δ₀ ^ 2) ^ r := by
  refine acceptProb_threshold_le_of_bias (simWidth_pos W K) (scBase_le_simWidth W K)
    (wellFormed_simCodes W K) (length_simQueryInp W K U.2 y) hδ0 hδ1 ?_
  have h0U : 0 < U.1 := hwf.1
  have h0sim : 0 < simWidth W K := simWidth_pos W K
  have hsum := U.qubitProb_true_add_false y h0U
  have hacc : acceptProb (simWidth W K) (simCodes W K) (simQueryInp W K U.2 y) =
      U.qubitProb y 0 true := by
    have heq := universalQSim_correct hwf hUW hlen y hy h0U true
    rw [← heq]
    unfold Cslib.Quantum.acceptProb patternProb
    congr 1
    ext z
    simp only [mem_accepting h0sim, mem_patternAt, List.mem_singleton, forall_eq,
      readBit_of_lt z h0sim]
    exact ⟨fun hz => ⟨h0sim, hz⟩, fun ⟨_, hz⟩ => hz⟩
  rw [hacc]
  linarith

theorem one_sub_le_acceptProb_simAnsCodes {W K r req : ℕ} {U : QuantumCircuitDesc}
    (hwf : U.WellFormed req) (hUW : U.1 ≤ W) (hlen : U.2.length ≤ K) (hU2 : 2 ≤ U.1)
    {y : List Bool} (hy : y.length ≤ U.1) {δ₀ : ℝ} (hδ0 : 0 < δ₀) (hδ1 : δ₀ ≤ 1 / 2)
    (hq : 1 / 2 + δ₀ ≤ U.qubitProb y 1 true) :
    1 - (1 - 2 * δ₀ ^ 2) ^ r ≤
      acceptProb (simQueryWidth W K r) (simAnsCodes W K r) (simQueryInp W K U.2 y) := by
  refine one_sub_le_acceptProb_threshold_of_bias (simWidth_pos W K) (scBase_le_simWidth W K)
    (wellFormed_simCodes_append_swapCodes W K) (length_simQueryInp W K U.2 y) hδ0 hδ1 ?_
  rw [acceptProb_simCodes_swapCodes hwf hUW hlen hU2 y hy]
  exact hq

theorem acceptProb_simAnsCodes_le {W K r req : ℕ} {U : QuantumCircuitDesc}
    (hwf : U.WellFormed req) (hUW : U.1 ≤ W) (hlen : U.2.length ≤ K) (hU2 : 2 ≤ U.1)
    {y : List Bool} (hy : y.length ≤ U.1) {δ₀ : ℝ} (hδ0 : 0 < δ₀) (hδ1 : δ₀ ≤ 1 / 2)
    (hq : 1 / 2 + δ₀ ≤ U.qubitProb y 1 false) :
    acceptProb (simQueryWidth W K r) (simAnsCodes W K r) (simQueryInp W K U.2 y) ≤
      (1 - 2 * δ₀ ^ 2) ^ r := by
  refine acceptProb_threshold_le_of_bias (simWidth_pos W K) (scBase_le_simWidth W K)
    (wellFormed_simCodes_append_swapCodes W K) (length_simQueryInp W K U.2 y) hδ0 hδ1 ?_
  have hsum := U.qubitProb_true_add_false y (by omega : 1 < U.1)
  rw [acceptProb_simCodes_swapCodes hwf hUW hlen hU2 y hy]
  linarith

/-! ### Section 4: Parallel-Copy Circuit Evaluation & Union-Bound Layer Composition -/

/-- Elementary finite-product union bound: if each `0 ≤ e j ≤ 1`, then
`1 - ∑ j, e j ≤ ∏ j, (1 - e j)`. -/
theorem one_sub_sum_le_prod {ι : Type*} (s : Finset ι) (e : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ e i) (h1 : ∀ i ∈ s, e i ≤ 1) :
    1 - ∑ i ∈ s, e i ≤ ∏ i ∈ s, (1 - e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have ha0 : 0 ≤ e a := h0 a (mem_insert_self _ _)
    have ha1 : e a ≤ 1 := h1 a (mem_insert_self _ _)
    have ih' := ih (fun i hi => h0 i (mem_insert_of_mem hi))
      (fun i hi => h1 i (mem_insert_of_mem hi))
    have hprod_nn : 0 ≤ ∏ i ∈ s, (1 - e i) :=
      prod_nonneg fun i hi => by linarith [h1 i (mem_insert_of_mem hi)]
    have h1a : 0 ≤ 1 - e a := by linarith
    have hmul : (1 - e a) * (1 - ∑ i ∈ s, e i) ≤ (1 - e a) * ∏ i ∈ s, (1 - e i) :=
      mul_le_mul_of_nonneg_left ih' h1a
    nlinarith [mul_nonneg ha0 (sum_nonneg fun i hi => h0 i (mem_insert_of_mem hi))]

/-- Wire embedding of `S` parallel `w`-qubit blocks starting at offset `o`. -/
@[expose] def parBlocksEmb (o w S N : ℕ) (hN : o + S * w ≤ N) :
    Fin S × Fin w ↪ Fin N where
  toFun p := ⟨o + p.1.1 * w + p.2.1, by
    have h1 := Nat.mul_le_mul_right w (show p.1.1 + 1 ≤ S by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega⟩
  inj' p p' h := by
    have hval : p.2.1 + p.1.1 * w = p'.2.1 + p'.1.1 * w := by
      have hv := congrArg Fin.val h
      dsimp only at hv
      omega
    by_cases h1 : p.1.1 < p'.1.1
    · have : p.1.1 * w + w ≤ p'.1.1 * w := by nlinarith
      omega
    · by_cases h2 : p'.1.1 < p.1.1
      · have : p'.1.1 * w + w ≤ p.1.1 * w := by nlinarith
        omega
      · have hp1 : p.1.1 = p'.1.1 := by omega
        exact Prod.ext (Fin.ext hp1) (Fin.ext (by rw [hp1] at hval; omega))

@[simp] theorem parBlocksEmb_apply_val {o w S N : ℕ} (hN : o + S * w ≤ N) (p : Fin S × Fin w) :
    (parBlocksEmb o w S N hN p).1 = o + p.1.1 * w + p.2.1 := rfl

/-- Wire embedding of the `s`-th `w`-qubit block inside `parBlocksEmb`. -/
@[expose] def parBlock (o w S N : ℕ) (hN : o + S * w ≤ N) (s : Fin S) : Fin w ↪ Fin N :=
  blockEmb (o + s.1 * w) (by
    have h1 := Nat.mul_le_mul_right w (show s.1 + 1 ≤ S by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega)

theorem parBlock_apply {o w S N : ℕ} (hN : o + S * w ≤ N) (s : Fin S) (i : Fin w) :
    parBlock o w S N hN s i = parBlocksEmb o w S N hN (s, i) := by
  refine Fin.ext ?_
  rw [parBlock, blockEmb_apply_val]
  change i.1 + (o + s.1 * w) = o + s.1 * w + i.1
  omega

private theorem pairwise_parBlock {o w S N : ℕ} (hN : o + S * w ≤ N) :
    ((List.finRange S).map (parBlock o w S N hN)).Pairwise fun e e' => ∀ i i', e i ≠ e' i' := by
  rw [List.pairwise_map]
  refine (List.nodup_finRange _).imp fun {j j'} hjj' i i' h => hjj' ?_
  rw [parBlock_apply, parBlock_apply] at h
  exact congrArg Prod.fst ((parBlocksEmb o w S N hN).injective h)

/-- Parallel shifted codes running `C` on each block `[o + s * w, o + (s + 1) * w)` for
`s < S`. -/
@[expose] def parCopiesCodes (o w S : ℕ) (C : List GateCode) : List GateCode :=
  (List.range S).flatMap fun s => C.map (shift (o + s * w))

theorem wellFormed_parCopiesCodes {o w S N : ℕ} (hN : o + S * w ≤ N) {C : List GateCode}
    (hC : ∀ g ∈ C, WellFormed w g) :
    ∀ g ∈ parCopiesCodes o w S C, WellFormed N g := by
  intro g hg
  obtain ⟨s, hs, hg'⟩ := List.mem_flatMap.mp hg
  obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg'
  have hs' := List.mem_range.mp hs
  have h1 := Nat.mul_le_mul_right w (show s + 1 ≤ S by omega)
  rw [Nat.add_mul, Nat.one_mul] at h1
  exact (hC g₀ hg₀).shift (by omega)

theorem target_ge_parCopiesCodes {o w S : ℕ} {C : List GateCode} :
    ∀ g ∈ parCopiesCodes o w S C, o ≤ g.target := by
  intro g hg
  obtain ⟨s, _, hg'⟩ := List.mem_flatMap.mp hg
  obtain ⟨g₀, _, rfl⟩ := List.mem_map.mp hg'
  simp [GateCode.target, GateCode.shift]
  omega

/-- **Parallel copies on disjoint blocks (subset form)**: running `parCopiesCodes o w S C` on a
basis state `X` holding `inputState w (inp s)` on block `s` preserves `X` off `[o, o + S * w)`,
and sets qubit `0` of every block `s ∈ M` equal to `good s` with probability at least
`1 - M.card * err`. -/
theorem measureProb_parallel_copies_on {o w S N : ℕ} (hw : 0 < w) (hN : o + S * w ≤ N)
    {C : List GateCode} (hC : ∀ g ∈ C, WellFormed w g)
    (X : Fin N → Bool) (inp : Fin S → List Bool)
    (hXblock : ∀ s : Fin S, X ∘ parBlock o w S N hN s = inputState w (inp s))
    (M : Finset (Fin S)) (good : Fin S → Bool) {err : ℝ}
    (herr : ∀ s ∈ M,
      (if good s then acceptProb w C (inp s) else 1 - acceptProb w C (inp s)) ≥ 1 - err) :
    let ψ := Circuit.eval (Circuit.ofCodes N (parCopiesCodes o w S C)) (ket X)
    (∀ Y : Fin N → Bool, (∃ j : Fin N, (∀ p : Fin S × Fin w, parBlocksEmb o w S N hN p ≠ j) ∧
        Y j ≠ X j) → ψ.ofLp Y = 0) ∧
      1 - (M.card : ℝ) * err ≤
        measureProb ψ (univ.filter fun Y : Fin N → Bool =>
          AgreeOff (parBlocksEmb o w S N hN) Y X ∧
          ∀ s ∈ M, Y (parBlock o w S N hN s ⟨0, hw⟩) = good s) := by
  intro ψ
  let emb := parBlocksEmb o w S N hN
  let blk := parBlock o w S N hN
  have hofC : Circuit.ofCodes N (parCopiesCodes o w S C) =
      ((List.finRange S).map blk).flatMap (Circuit.mapWires · (Circuit.ofCodes w C)) := by
    rw [parCopiesCodes, Circuit.ofCodes_flatMap, ← List.map_coe_finRange_eq_range, List.flatMap_map,
      List.flatMap_map]
    congr 1 with s : 1
    exact Circuit.ofCodes_map_shift _ hC
  let ampOf (s : Fin S) (z : Fin w → Bool) : ℂ :=
    (Circuit.run (Circuit.ofCodes w C) (inputState w (inp s))).ofLp z
  have hamp : ∀ Y : Fin N → Bool,
      ψ.ofLp Y = if AgreeOff emb Y X then ∏ s : Fin S, ampOf s (Y ∘ blk s) else 0 := by
    intro Y
    change (Circuit.eval (Circuit.ofCodes N (parCopiesCodes o w S C)) (ket X)).ofLp Y = _
    rw [Circuit.eval_ket_apply, hofC, Circuit.matrix_flatMap_mapWires _ _ (pairwise_parBlock hN)]
    have hcond : (∀ p, (∀ e ∈ (List.finRange S).map blk, ∀ i, e i ≠ p) → Y p = X p) ↔
        AgreeOff emb Y X := by
      simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index,
        forall_apply_eq_imp_iff, AgreeOff, Prod.forall]
      refine forall_congr' fun p => ⟨fun h hp => h fun s i => ?_, fun h hp => h fun s i => ?_⟩
      · simpa [blk, parBlock_apply] using hp s i
      · simpa [blk, parBlock_apply] using hp s i
    rw [if_congr hcond rfl rfl, List.map_map, ← Fin.prod_univ_def]
    refine if_congr Iff.rfl (prod_congr rfl fun s _ => ?_) rfl
    simp only [Function.comp_apply, hXblock s, ampOf, Circuit.run, Circuit.eval_ket_apply]
    rfl
  refine ⟨fun Y hY => ?_, ?_⟩
  · have hnot : ¬AgreeOff emb Y X := fun h => by
      obtain ⟨j, hj1, hj2⟩ := hY
      exact hj2 (h j hj1)
    rw [hamp Y, ite_eq_right hnot]
  · unfold measureProb
    have hterm : ∀ Y : Fin N → Bool,
        (if AgreeOff emb Y X ∧ ∀ s ∈ M, Y (blk s ⟨0, hw⟩) = good s then ‖ψ.ofLp Y‖ ^ 2 else 0) =
          if AgreeOff emb Y X then
            if ∀ s ∈ M, (Y ∘ blk s) ⟨0, hw⟩ = good s then
              ∏ s : Fin S, ‖ampOf s (Y ∘ blk s)‖ ^ 2
            else 0
          else 0 := by
      intro Y
      rw [hamp Y]
      by_cases ha : AgreeOff emb Y X
      · by_cases hg : ∀ s ∈ M, Y (blk s ⟨0, hw⟩) = good s
        · simp [ha, norm_prod, ← prod_pow]
        · simp [ha, hg]
      · simp [ha]
    rw [sum_filter]
    have hsum_agree := sum_agreeOff emb X fun Y =>
      if ∀ s ∈ M, (Y ∘ blk s) ⟨0, hw⟩ = good s then
        ∏ s : Fin S, ‖ampOf s (Y ∘ blk s)‖ ^ 2
      else 0
    have hcongr : ∑ Y : Fin N → Bool,
        (if AgreeOff emb Y X ∧ ∀ s ∈ M, Y (blk s ⟨0, hw⟩) = good s then ‖ψ.ofLp Y‖ ^ 2 else 0) =
        ∑ Y : Fin N → Bool, (if AgreeOff emb Y X then
          if ∀ s ∈ M, (Y ∘ blk s) ⟨0, hw⟩ = good s then
            ∏ s : Fin S, ‖ampOf s (Y ∘ blk s)‖ ^ 2
          else 0
        else 0) := sum_congr rfl fun Y _ => hterm Y
    rw [hcongr, hsum_agree]
    have hcomp_s : ∀ (z : Fin S × Fin w → Bool) (s : Fin S),
        glue emb z X ∘ blk s = Function.curry z s := fun z s => by
      funext i
      simp only [Function.comp_apply, Function.curry_apply, blk, parBlock_apply]
      exact glue_apply_emb emb z X (s, i)
    have hrewrite : (∑ z : Fin S × Fin w → Bool,
          if ∀ s ∈ M, (glue emb z X ∘ blk s) ⟨0, hw⟩ = good s then
            ∏ s : Fin S, ‖ampOf s (glue emb z X ∘ blk s)‖ ^ 2
          else 0) =
        ∑ z : Fin S × Fin w → Bool,
          if ∀ s ∈ M, Function.curry z s ⟨0, hw⟩ = good s then
            ∏ s, ‖ampOf s (Function.curry z s)‖ ^ 2
          else 0 :=
      sum_congr rfl fun z _ => by simp_rw [hcomp_s z]
    rw [hrewrite, show (∑ z : Fin S × Fin w → Bool,
          if ∀ s ∈ M, Function.curry z s ⟨0, hw⟩ = good s then
            ∏ s, ‖ampOf s (Function.curry z s)‖ ^ 2
          else 0) =
        ∑ u : Fin S → Fin w → Bool,
          if ∀ s ∈ M, u s ⟨0, hw⟩ = good s then
            ∏ s, ‖ampOf s (u s)‖ ^ 2
          else 0 from
      Fintype.sum_equiv (Equiv.curry (Fin S) (Fin w) Bool) _ _ fun z => rfl]
    let fac (s : Fin S) (z : Fin w → Bool) : ℝ :=
      if s ∈ M then (if z ⟨0, hw⟩ = good s then ‖ampOf s z‖ ^ 2 else 0) else ‖ampOf s z‖ ^ 2
    have hsingle : ∀ (u : Fin S → Fin w → Bool),
        (if ∀ s ∈ M, u s ⟨0, hw⟩ = good s then ∏ s, ‖ampOf s (u s)‖ ^ 2 else 0) =
          ∏ s, fac s (u s) := fun u => by
      by_cases hu : ∀ s ∈ M, u s ⟨0, hw⟩ = good s
      · rw [ite_eq_left hu]
        refine prod_congr rfl fun s _ => ?_
        by_cases hs : s ∈ M
        · simp [fac, hs, hu s hs]
        · simp [fac, hs]
      · rw [ite_eq_right hu]
        push Not at hu
        obtain ⟨s0, hs0M, hs0⟩ := hu
        symm
        exact prod_eq_zero (mem_univ s0) (by simp [fac, hs0M, hs0])
    have hsum_swap : ∑ u : Fin S → Fin w → Bool,
        (if ∀ s ∈ M, u s ⟨0, hw⟩ = good s then ∏ s, ‖ampOf s (u s)‖ ^ 2 else 0) =
        ∏ s : Fin S, ∑ z : Fin w → Bool, fac s z := by
      calc ∑ u : Fin S → Fin w → Bool,
            (if ∀ s ∈ M, u s ⟨0, hw⟩ = good s then ∏ s, ‖ampOf s (u s)‖ ^ 2 else 0)
          = ∑ u : Fin S → Fin w → Bool, ∏ s, fac s (u s) :=
            sum_congr rfl fun u _ => hsingle u
        _ = ∏ s : Fin S, ∑ z : Fin w → Bool, fac s z :=
            (Fintype.prod_sum fac).symm
    rw [hsum_swap]
    have hone : ∀ s : Fin S, ∑ z : Fin w → Bool, ‖ampOf s z‖ ^ 2 = 1 := fun s => by
      rw [← measureProb, measureProb_univ, Circuit.norm_run, one_pow]
    have hprob_s : ∀ s : Fin S,
        ∑ z : Fin w → Bool, fac s z =
          if s ∈ M then (if good s then acceptProb w C (inp s) else 1 - acceptProb w C (inp s))
          else 1 := by
      intro s
      by_cases hs : s ∈ M
      · have htrue : ∑ z : Fin w → Bool, (if z ⟨0, hw⟩ = true then ‖ampOf s z‖ ^ 2 else 0) =
            acceptProb w C (inp s) := by
          rw [Cslib.Quantum.acceptProb, measureProb, accepting, ← sum_filter]
          have hfilt : (univ.filter fun z : Fin w → Bool => z ⟨0, hw⟩ = true) = onesAt w [0] := by
            ext z
            simp [mem_onesAt_iff, hw, readBit_of_lt z hw]
          rw [hfilt]
        have hfalse : ∑ z : Fin w → Bool, (if z ⟨0, hw⟩ = false then ‖ampOf s z‖ ^ 2 else 0) =
            1 - acceptProb w C (inp s) := by
          have hcomb : ∑ z : Fin w → Bool,
              ((if z ⟨0, hw⟩ = true then ‖ampOf s z‖ ^ 2 else 0) +
                (if z ⟨0, hw⟩ = false then ‖ampOf s z‖ ^ 2 else 0)) = 1 := by
            rw [← hone s]
            exact sum_congr rfl fun z _ => by cases z ⟨0, hw⟩ <;> simp
          rw [sum_add_distrib, htrue] at hcomb
          linarith
        simp only [fac, ite_eq_left hs]
        cases good s <;> simp [htrue, hfalse]
      · simp [fac, hs, hone s]
    have hprod_eq : ∏ s : Fin S, ∑ z : Fin w → Bool, fac s z =
        ∏ s ∈ M, (if good s then acceptProb w C (inp s) else 1 - acceptProb w C (inp s)) := by
      simp_rw [hprob_s]
      rw [← Finset.prod_filter_mul_prod_filter_not univ (fun s : Fin S => s ∈ M)]
      have hf1 : univ.filter (fun s : Fin S => s ∈ M) = M := by ext s; simp
      have hf2 : ∏ s ∈ univ.filter (fun s : Fin S => s ∉ M),
          (if s ∈ M then (if good s then acceptProb w C (inp s) else 1 - acceptProb w C (inp s))
           else 1) = 1 :=
        prod_eq_one fun s hs => by simp [(mem_filter.mp hs).2]
      rw [hf2, mul_one, hf1]
      exact prod_congr rfl fun s hs => by simp [hs]
    rw [hprod_eq]
    have hprob_nn : ∀ s : Fin S,
        0 ≤ (if good s then acceptProb w C (inp s) else 1 - acceptProb w C (inp s)) := fun s => by
      have ha0 := acceptProb_nonneg w C (inp s)
      have ha1 := acceptProb_le_one w C (inp s)
      cases good s <;> simp <;> linarith
    have hprob_le1 : ∀ s : Fin S,
        (if good s then acceptProb w C (inp s) else 1 - acceptProb w C (inp s)) ≤ 1 := fun s => by
      have ha0 := acceptProb_nonneg w C (inp s)
      have ha1 := acceptProb_le_one w C (inp s)
      cases good s <;> simp <;> linarith
    let e : Fin S → ℝ := fun s =>
      1 - (if good s then acceptProb w C (inp s) else 1 - acceptProb w C (inp s))
    have h1 : ∏ s ∈ M, (1 - e s) =
        ∏ s ∈ M, if good s then acceptProb w C (inp s) else 1 - acceptProb w C (inp s) :=
      prod_congr rfl fun s _ => by dsimp [e]; ring
    rw [← h1]
    have hunion := one_sub_sum_le_prod M e (fun s _ => by dsimp [e]; linarith [hprob_le1 s])
      (fun s _ => by dsimp [e]; linarith [hprob_nn s])
    have hsum_e : ∑ s ∈ M, e s ≤ (M.card : ℝ) * err := by
      calc ∑ s ∈ M, e s ≤ ∑ _s ∈ M, err :=
            sum_le_sum fun s hs => by dsimp [e]; linarith [herr s hs]
        _ = (M.card : ℝ) * err := by simp [Finset.sum_const, nsmul_eq_mul]
    linarith

/-- **Parallel copies on disjoint blocks**: running `parCopiesCodes o w S C` on a basis state
`X` that holds `inputState w (inp s)` on block `s` preserves `X` off `[o, o + S * w)`, and sets
qubit `0` of every block `s` equal to `good s` with probability at least `1 - S * err`. -/
theorem measureProb_parallel_copies {o w S N : ℕ} (hw : 0 < w) (hN : o + S * w ≤ N)
    {C : List GateCode} (hC : ∀ g ∈ C, WellFormed w g)
    (X : Fin N → Bool) (inp : Fin S → List Bool)
    (hXblock : ∀ s : Fin S, X ∘ parBlock o w S N hN s = inputState w (inp s))
    (good : Fin S → Bool) {err : ℝ}
    (herr : ∀ s : Fin S,
      (if good s then acceptProb w C (inp s) else 1 - acceptProb w C (inp s)) ≥ 1 - err) :
    let ψ := Circuit.eval (Circuit.ofCodes N (parCopiesCodes o w S C)) (ket X)
    (∀ Y : Fin N → Bool, (∃ j : Fin N, (∀ p : Fin S × Fin w, parBlocksEmb o w S N hN p ≠ j) ∧
        Y j ≠ X j) → ψ.ofLp Y = 0) ∧
      1 - (S : ℝ) * err ≤
        measureProb ψ (univ.filter fun Y : Fin N → Bool =>
          AgreeOff (parBlocksEmb o w S N hN) Y X ∧
          ∀ s : Fin S, Y (parBlock o w S N hN s ⟨0, hw⟩) = good s) := by
  have h := measureProb_parallel_copies_on hw hN hC X inp hXblock univ good
    (fun s _ => herr s)
  simpa using h

theorem eval_ket_apply_eq_zero_of_target_ne {N : ℕ} {g : GateCode} {j : Fin N}
    (htgt : g.target ≠ j.1) {pg : PlacedGate N} (hpg : g.toPlacedGate? N = some pg)
    {Y X : Fin N → Bool} (hne : Y j ≠ X j) :
    (pg.matrix : Matrix _ _ ℂ) Y X = 0 := by
  rw [← PlacedGate.eval_ket_apply]
  rcases g with ⟨b, t, cs⟩
  cases b
  · have ht : t < N := by
      have hwf := GateCode.isSome_toPlacedGate?_iff.mp (by rw [hpg]; rfl)
      exact hwf.2.2 t (List.mem_cons_self ..)
    rw [GateCode.eval_toPlacedGate_ket hpg ht X, ket_apply, ite_eq_right]
    intro heq
    apply hne
    rw [heq, Function.update_of_ne]
    intro hjeq
    apply htgt
    simpa [GateCode.target] using congrArg Fin.val hjeq.symm
  · have hwf := GateCode.isSome_toPlacedGate?_iff.mp (by rw [hpg]; rfl)
    rcases hwf with ⟨_, rfl⟩
    rw [PlacedGate.eval_ket_apply]
    refine PlacedGate.matrix_eq_zero_of_ne pg (fun i => ?_) hne
    intro heq
    have hmem := GateCode.wires_mem_of_toPlacedGate? hpg i
    simp only [List.mem_singleton] at hmem
    apply htgt
    simpa [GateCode.target, heq] using hmem.symm

theorem matrix_ofCodes_eq_zero_of_target_ne {N : ℕ} {gs : List GateCode} {j : Fin N}
    (hgs : ∀ g ∈ gs, g.target ≠ j.1) {Y X : Fin N → Bool} (hne : Y j ≠ X j) :
    (Circuit.matrix (Circuit.ofCodes N gs) : Matrix _ _ ℂ) Y X = 0 := by
  induction gs generalizing Y X with
  | nil =>
    rw [Circuit.ofCodes_nil, Circuit.matrix_nil, Submonoid.coe_one,
      Matrix.one_apply_ne fun h => hne (congrFun h j)]
  | cons g gs ih =>
    have hg := hgs g List.mem_cons_self
    have htl : ∀ g' ∈ gs, g'.target ≠ j.1 := fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')
    simp only [Circuit.ofCodes, List.filterMap_cons]
    cases hpg : g.toPlacedGate? N with
    | none => exact ih htl hne
    | some pg =>
      rw [Circuit.matrix_cons, Submonoid.coe_mul, Matrix.mul_apply]
      refine sum_eq_zero fun Z _ => ?_
      change (Circuit.matrix (Circuit.ofCodes N gs) : Matrix _ _ ℂ) Y Z *
        (pg.matrix : Matrix _ _ ℂ) Z X = 0
      by_cases hz : Y j = Z j
      · rw [eval_ket_apply_eq_zero_of_target_ne hg hpg (hz ▸ hne), mul_zero]
      · rw [ih htl hz, zero_mul]

theorem eval_ofCodes_ket_eq_zero_of_target_ne {N : ℕ} {gs : List GateCode} {j : Fin N}
    (hgs : ∀ g ∈ gs, g.target ≠ j.1) {Y X : Fin N → Bool} (hne : Y j ≠ X j) :
    (Circuit.eval (Circuit.ofCodes N gs) (ket X)).ofLp Y = 0 := by
  rw [Circuit.eval_ket_apply]
  exact matrix_ofCodes_eq_zero_of_target_ne hgs hne

theorem eval_ofCodes_eq_zero_of_target_lt {N k : ℕ} {gs : List GateCode}
    (hgs : ∀ g ∈ gs, g.target < k) (ψ : Qubits N)
    (hψ : ∀ Y : Fin N → Bool, (∃ j : Fin N, k ≤ j.1 ∧ Y j = true) → ψ.ofLp Y = 0)
    {Z : Fin N → Bool} (hZ : ∃ j : Fin N, k ≤ j.1 ∧ Z j = true) :
    (Circuit.eval (Circuit.ofCodes N gs) ψ).ofLp Z = 0 := by
  obtain ⟨j, hj, hZt⟩ := hZ
  simp only [Circuit.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  refine sum_eq_zero fun Y _ => ?_
  by_cases hYj : Y j = true
  · rw [hψ Y ⟨j, hj, hYj⟩, mul_zero]
  · have hne : Z j ≠ Y j := by rw [hZt]; exact Ne.symm hYj
    rw [matrix_ofCodes_eq_zero_of_target_ne (fun g hg => by have := hgs g hg; omega) hne,
      zero_mul]

/-- Truncate basis string `Z : Fin N → Bool` to `< k` (zeroing indices `≥ k`). -/
def projZeroAbove (k N : ℕ) (Z : Fin N → Bool) : Fin N → Bool :=
  fun j => if j.1 < k then Z j else false

theorem projZeroAbove_eq_self {k N : ℕ} {Y : Fin N → Bool}
    (hY : ∀ j : Fin N, k ≤ j.1 → Y j = false) :
    projZeroAbove k N Y = Y := by
  funext j
  by_cases hj : j.1 < k
  · simp [projZeroAbove, hj]
  · simp [projZeroAbove, hj, hY j (Nat.le_of_not_lt hj)]

/-- **Sequential layer composition over uncomputed classical scratch**:
if `ψ₁` is supported on basis states zero above `k`, and `c2` only targets qubits `≥ k` (reading
`< k` read-only via controls), then every outcome amplitude after `c2` factors through the unique
prefix state `projZeroAbove k N Z`, and measuring any predicate `P2` gives an exact weighted sum
over all zero-above-`k` states `Y`. -/
theorem measureProb_append_zeroAbove {k N : ℕ} {c1 c2 : List GateCode} {X : Fin N → Bool}
    (hsupp1 : ∀ Y : Fin N → Bool, (∃ j : Fin N, k ≤ j.1 ∧ Y j = true) →
      (Circuit.eval (Circuit.ofCodes N c1) (ket X)).ofLp Y = 0)
    (htgt2 : ∀ g ∈ c2, k ≤ g.target)
    (S1 : Finset (Fin N → Bool))
    (hS1 : ∀ Y ∈ S1, ∀ j : Fin N, k ≤ j.1 → Y j = false)
    (P2 : (Fin N → Bool) → Prop) [DecidablePred P2]
    {p1 p2 : ℝ}
    (hp1 : p1 ≤ measureProb (Circuit.eval (Circuit.ofCodes N c1) (ket X)) S1)
    (hp2 : ∀ Y ∈ S1, p2 ≤ measureProb (Circuit.eval (Circuit.ofCodes N c2) (ket Y))
      (univ.filter P2))
    (hp2_nn : 0 ≤ p2) :
    p1 * p2 ≤
      measureProb (Circuit.eval (Circuit.ofCodes N (c1 ++ c2)) (ket X)) (univ.filter P2) := by
  let ψ1 := Circuit.eval (Circuit.ofCodes N c1) (ket X)
  let ψ2 := Circuit.eval (Circuit.ofCodes N (c1 ++ c2)) (ket X)
  have hsingle : ∀ Z : Fin N → Bool,
      ψ2.ofLp Z = ψ1.ofLp (projZeroAbove k N Z) *
        (Circuit.eval (Circuit.ofCodes N c2) (ket (projZeroAbove k N Z))).ofLp Z := by
    intro Z
    dsimp only [ψ2]
    rw [Circuit.ofCodes_append, Circuit.eval_append]
    change (Matrix.mulVec ((Circuit.ofCodes N c2).matrix : Matrix _ _ ℂ) ψ1.ofLp) Z = _
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single_of_mem (projZeroAbove k N Z) (mem_univ _) (fun Y _ hYne => by
      by_cases hY0 : ∃ j : Fin N, k ≤ j.1 ∧ Y j = true
      · rw [hsupp1 Y hY0, mul_zero]
      · push Not at hY0
        have hY_lt : ∃ j : Fin N, j.1 < k ∧ Z j ≠ Y j := by
          by_contra hall
          push Not at hall
          apply hYne
          funext j
          by_cases hj : j.1 < k
          · simp [projZeroAbove, hj, hall j hj]
          · simp [projZeroAbove, hj, Bool.eq_false_iff.mpr (hY0 j (Nat.le_of_not_lt hj))]
        obtain ⟨j, hj, hjne⟩ := hY_lt
        rw [matrix_ofCodes_eq_zero_of_target_ne (fun g hg => by have := htgt2 g hg; omega) hjne,
          zero_mul])]
    dsimp only [ψ1]
    rw [Circuit.eval_ket_apply, Circuit.eval_ket_apply, mul_comm]
  have hnorm_sq : ∀ Z : Fin N → Bool,
      ‖ψ2.ofLp Z‖ ^ 2 = ‖ψ1.ofLp (projZeroAbove k N Z)‖ ^ 2 *
        ‖(Circuit.eval (Circuit.ofCodes N c2) (ket (projZeroAbove k N Z))).ofLp Z‖ ^ 2 := by
    intro Z
    rw [hsingle Z, norm_mul, mul_pow]
  let S0 : Finset (Fin N → Bool) := univ.filter fun Y => ∀ j : Fin N, k ≤ j.1 → Y j = false
  have hS1_sub : S1 ⊆ S0 := fun Y hY => mem_filter.mpr ⟨mem_univ _, hS1 Y hY⟩
  have hfiber : ∀ Y ∈ S0,
      ∑ Z ∈ (univ.filter P2).filter (fun Z => projZeroAbove k N Z = Y),
        ‖(Circuit.eval (Circuit.ofCodes N c2) (ket Y)).ofLp Z‖ ^ 2 =
      measureProb (Circuit.eval (Circuit.ofCodes N c2) (ket Y)) (univ.filter P2) := by
    intro Y hY
    have hY0 : ∀ j : Fin N, k ≤ j.1 → Y j = false := (mem_filter.mp hY).2
    unfold measureProb
    rw [sum_filter, sum_filter, sum_filter]
    refine sum_congr rfl fun Z _ => ?_
    by_cases hP : P2 Z
    · by_cases hp : projZeroAbove k N Z = Y
      · simp [hP, hp]
      · have hne : ∃ j : Fin N, j.1 < k ∧ Z j ≠ Y j := by
          by_contra hall
          push Not at hall
          apply hp
          funext j
          by_cases hj : j.1 < k
          · simp [projZeroAbove, hj, hall j hj]
          · simp [projZeroAbove, hj, hY0 j (Nat.le_of_not_lt hj)]
        obtain ⟨j, hj, hjne⟩ := hne
        have hz := eval_ofCodes_ket_eq_zero_of_target_ne (gs := c2)
          (fun g hg => by have := htgt2 g hg; omega) hjne
        simp [hP, hp, hz]
    · simp [hP]
  have hS0_sum :
      measureProb ψ2 (univ.filter P2) =
        ∑ Y ∈ S0, ‖ψ1.ofLp Y‖ ^ 2 *
          measureProb (Circuit.eval (Circuit.ofCodes N c2) (ket Y)) (univ.filter P2) := by
    change ∑ Z ∈ univ.filter P2, ‖ψ2.ofLp Z‖ ^ 2 = _
    have hcongr : ∑ Z ∈ univ.filter P2, ‖ψ2.ofLp Z‖ ^ 2 =
        ∑ Z ∈ univ.filter P2, ‖ψ1.ofLp (projZeroAbove k N Z)‖ ^ 2 *
          ‖(Circuit.eval (Circuit.ofCodes N c2) (ket (projZeroAbove k N Z))).ofLp Z‖ ^ 2 :=
      sum_congr rfl fun Z _ => hnorm_sq Z
    rw [hcongr]
    rw [← sum_fiberwise_of_maps_to (g := projZeroAbove k N) (t := S0) (fun Z _ => by
      refine mem_filter.mpr ⟨mem_univ _, fun j hj => ?_⟩
      simp [projZeroAbove, show ¬j.1 < k by omega])]
    refine sum_congr rfl fun Y hY => ?_
    have hmul : ∑ Z ∈ (univ.filter P2).filter (fun Z => projZeroAbove k N Z = Y),
        ‖ψ1.ofLp (projZeroAbove k N Z)‖ ^ 2 *
          ‖(Circuit.eval (Circuit.ofCodes N c2) (ket (projZeroAbove k N Z))).ofLp Z‖ ^ 2 =
        ∑ Z ∈ (univ.filter P2).filter (fun Z => projZeroAbove k N Z = Y),
          ‖ψ1.ofLp Y‖ ^ 2 * ‖(Circuit.eval (Circuit.ofCodes N c2) (ket Y)).ofLp Z‖ ^ 2 := by
      refine sum_congr rfl fun Z hZ => ?_
      rw [(mem_filter.mp hZ).2]
    rw [hmul, ← mul_sum, hfiber Y hY]
  rw [hS0_sum]
  have hS1_le_S0 :
      ∑ Y ∈ S1, ‖ψ1.ofLp Y‖ ^ 2 *
          measureProb (Circuit.eval (Circuit.ofCodes N c2) (ket Y)) (univ.filter P2) ≤
        ∑ Y ∈ S0, ‖ψ1.ofLp Y‖ ^ 2 *
          measureProb (Circuit.eval (Circuit.ofCodes N c2) (ket Y)) (univ.filter P2) :=
    sum_le_sum_of_subset_of_nonneg hS1_sub fun Y _ _ =>
      mul_nonneg (sq_nonneg _) (measureProb_nonneg _ _)
  have hp1_le_sum : p1 * p2 ≤
      ∑ Y ∈ S1, ‖ψ1.ofLp Y‖ ^ 2 *
        measureProb (Circuit.eval (Circuit.ofCodes N c2) (ket Y)) (univ.filter P2) := by
    calc p1 * p2
        ≤ (∑ Y ∈ S1, ‖ψ1.ofLp Y‖ ^ 2) * p2 :=
          mul_le_mul_of_nonneg_right (by simpa [measureProb] using hp1) hp2_nn
      _ = ∑ Y ∈ S1, ‖ψ1.ofLp Y‖ ^ 2 * p2 := sum_mul _ _ _
      _ ≤ ∑ Y ∈ S1, ‖ψ1.ofLp Y‖ ^ 2 *
            measureProb (Circuit.eval (Circuit.ofCodes N c2) (ket Y)) (univ.filter P2) :=
          sum_le_sum fun Y hY => mul_le_mul_of_nonneg_left (hp2 Y hY) (sq_nonneg _)
  exact hp1_le_sum.trans hS1_le_S0

/-- Equation lemma for `simQueryWidth`. -/
theorem simQueryWidth_eq (W K r : ℕ) :
    simQueryWidth W K r = Amplify.width (simWidth W K) (2 * r) r := rfl

/-- Equation lemma for `parBlock` coercion. -/
theorem parBlock_val (o w S N : ℕ) (hN : o + S * w ≤ N) (s : Fin S) (i : Fin w) :
    (parBlock o w S N hN s i : ℕ) = o + s.1 * w + i.1 := by
  rw [parBlock_apply, parBlocksEmb_apply_val]

end Papers.arxiv_2510_01953
