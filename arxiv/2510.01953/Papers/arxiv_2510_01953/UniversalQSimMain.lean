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

public import Papers.arxiv_2510_01953.UniversalQSimCorrect

import Mathlib.Tactic.Linarith

/-!
# Universal Quantum Circuit Simulator Main Correctness Theorems

This module proves the end-to-end correctness of `simCodes W K`:
* `eval_simCodes_eq`: for any `W`-qubit circuit `gs` of length `≤ K`, running `simCodes W K` on a
  state supported on `HasProg W K gs`, `HasZeroScratch W K`, and zero `ancH` qubits produces the
  exact state obtained by executing `gs` on the work register `[0, W)` followed by unused ancilla
  Hadamards `simAncH W K gs`.
* `universalQSim_correct_pattern`: for any pattern on `[0, W)`, `simCodes W K` reproduces the exact
  measurement probability of `gs`.
* `universalQSim_correct`: for every `U` with `U.WellFormed req`, `U.1 ≤ W`, `U.2.length ≤ K`, and
  every `i < U.1`, `b : Bool`, `patternProb (simWidth W K) (simCodes W K) [(i, b)]
  (List.ofFn (inputState W y) ++ encodeCircuitSlots W K U.2) = U.qubitProb y i b`.
-/

public section

namespace Papers.arxiv_2510_01953

open Cslib Cslib.Quantum GateCode Finset

/-! ### Section 1: Factorizing `hadStepList` into Slot Hadamards and Unused Ancilla Hadamards -/

private def slotGate (gs : List GateCode) (k : ℕ) : List GateCode :=
  match gs[k]? with
  | none => []
  | some g => [g]

private def slotHadGate (W : ℕ) (gs : List GateCode) (k : ℕ) : List GateCode :=
  match gs[k]? with
  | some (true, t, []) => if t < W then [(true, t, [])] else []
  | _ => []

private def hadGateUpTo (gs : List GateCode) (k T : ℕ) : List GateCode :=
  match gs[k]? with
  | some (true, t, []) => if t < T then [(true, t, [])] else []
  | _ => []

private def ancHPrefix (W K : ℕ) (gs : List GateCode) (k T : ℕ) : List GateCode :=
  (List.range T).filterMap fun t =>
    if gs[k]? = some (true, t, []) then none else some (true, ancH W K k t, [])

private theorem ancHPrefix_wf {W K k T : ℕ} (hk : k < K) (hT : T ≤ W) (gs : List GateCode) :
    ∀ g ∈ ancHPrefix W K gs k T,
      g.WellFormed (simWidth W K) ∧ g.1 = true ∧ ancHBase W K ≤ g.target ∧
        W ≤ g.target ∧ ancH W K k 0 ≤ g.target ∧ g.target < ancH W K k T := by
  intro g hg
  simp only [ancHPrefix, List.mem_filterMap, List.mem_range] at hg
  obtain ⟨t, ht, hite⟩ := hg
  split_ifs at hite with hmatch
  obtain rfl := Option.some.inj hite
  have htW : t < W := lt_of_lt_of_le ht hT
  have hsim : ancH W K k t < simWidth W K := ancH_lt_simWidth hk htW
  have hWanc : W ≤ ancHBase W K := by simp [ancHBase_eq, scBase_eq]; omega
  refine ⟨⟨hsim, rfl⟩, rfl, by simp only [ancH_eq, GateCode.target]; omega, ?_, ?_, ?_⟩
  · simp only [GateCode.target, ancH_eq]; omega
  · simp only [GateCode.target, ancH_eq]; omega
  · simp only [GateCode.target, ancH_eq]; omega

private theorem eval_hadStepList_eq {W K k T : ℕ} (hk : k < K) (hT : T ≤ W)
    (gs : List GateCode) (ψ : Qubits (simWidth W K)) :
    Circuit.eval (Circuit.ofCodes (simWidth W K) (hadStepList W K gs k T)) ψ =
      Circuit.eval (Circuit.ofCodes (simWidth W K)
        (hadGateUpTo gs k T ++ ancHPrefix W K gs k T)) ψ := by
  induction T generalizing ψ with
  | zero =>
    simp only [hadStepList_eq, List.range_zero, List.map_nil, ancHPrefix, List.filterMap_nil,
      List.append_nil, hadGateUpTo]
    rcases gs[k]? with _ | ⟨_ | _, _, _ | _⟩ <;> simp
  | succ T ih =>
    have hT' : T < W := by omega
    have hsub : hadStepList W K gs k (T + 1) =
        hadStepList W K gs k T ++
          [(true, if gs[k]? = some (true, T, []) then T else ancH W K k T, [])] := by
      simp [hadStepList_eq, List.range_succ]
    rw [hsub, Circuit.ofCodes_append, Circuit.eval_append, ih (Nat.le_of_lt hT')]
    by_cases hmatch : gs[k]? = some (true, T, [])
    · have hT_sim : T < simWidth W K :=
        lt_trans (lt_scBase_of_lt_W hT') (scBase_add_lt_simWidth (s := 0) (by omega))
      have hcomm := Circuit.eval_hadamard_comm (a := T) hT_sim
        (gs := ancHPrefix W K gs k T) (fun g hg => by
          obtain ⟨hwf, hg1, _, hWg, _, _⟩ := ancHPrefix_wf hk (Nat.le_of_lt hT') gs g hg
          refine ⟨hwf, by omega, ?_⟩
          rcases g with ⟨b, tgt, cs⟩
          have hb : b = true := hg1
          subst hb
          have hcs : cs = [] := hwf.2
          subst hcs
          simp [GateCode.controls])
      have hup_pre : hadGateUpTo gs k T = [] := by
        simp [hadGateUpTo, hmatch]
      have hup_succ : hadGateUpTo gs k (T + 1) = [(true, T, [])] := by
        simp [hadGateUpTo, hmatch]
      have hanc_succ : ancHPrefix W K gs k (T + 1) = ancHPrefix W K gs k T := by
        simp [ancHPrefix, List.range_succ, hmatch]
      simp only [hmatch, ↓reduceIte, Circuit.ofCodes_append, Circuit.eval_append, hup_pre,
        hup_succ, hanc_succ, Circuit.ofCodes_nil, Circuit.eval_nil] at hcomm ⊢
      exact (hcomm ψ).symm
    · have hanc_succ : ancHPrefix W K gs k (T + 1) =
          ancHPrefix W K gs k T ++ [(true, ancH W K k T, [])] := by
        simp [ancHPrefix, List.range_succ, List.filterMap_append, hmatch]
      have hup_succ : hadGateUpTo gs k (T + 1) = hadGateUpTo gs k T := by
        simp only [hadGateUpTo]
        rcases hgk : gs[k]? with _ | ⟨_ | _, tg, _ | ⟨c, cs⟩⟩
        · rfl
        · rfl
        · rfl
        · dsimp only
          have hne : tg ≠ T := fun h => hmatch (h ▸ hgk)
          by_cases hlt : tg < T
          · simp [hlt, show tg < T + 1 by omega]
          · simp [hlt, show ¬(tg < T + 1) by omega]
        · rfl
      simp only [hmatch, ↓reduceIte, hanc_succ, hup_succ, Circuit.ofCodes_append,
        Circuit.eval_append]

private theorem classicalSlotGate_append_slotHadGate {W : ℕ} {gs : List GateCode}
    (hgs : ∀ g ∈ gs, WellFormed W g) (k : ℕ) :
    classicalSlotGate gs k ++ slotHadGate W gs k = slotGate gs k := by
  simp only [classicalSlotGate_eq, slotHadGate, slotGate]
  rcases hgk : gs[k]? with _ | ⟨_ | _, tg, _ | ⟨c, cs⟩⟩
  · rfl
  · simp
  · simp
  · have hwf := hgs _ (List.mem_of_getElem? hgk)
    simp [hwf.1]
  · have hwf := hgs _ (List.mem_of_getElem? hgk)
    cases hwf.2

/-! ### Section 2: Preserving `HasProgAndZeroScratch` and `ZeroAncFrom` Across Circuits -/

private theorem hasProgAndZero_of_wellFormed_W_gate {W K : ℕ} (gs : List GateCode)
    {g : GateCode} (hg : WellFormed W g) (ψ : Qubits (simWidth W K))
    (hψ : HasProgAndZeroScratch W K gs ψ) :
    HasProgAndZeroScratch W K gs (Circuit.eval (Circuit.ofCodes (simWidth W K) [g]) ψ) := by
  have hWsc : W ≤ scBase W K := by simp [scBase_eq]
  have hsc_sim : scBase W K < simWidth W K := scBase_add_lt_simWidth (s := 0) (by omega)
  have hW_sim : W ≤ simWidth W K := le_of_lt (lt_of_le_of_lt hWsc hsc_sim)
  have hwf_sim : WellFormed (simWidth W K) g := by
    rcases g with ⟨_ | _, tg, cs⟩
    · exact ⟨hg.1, hg.2.1, fun i hi => lt_of_lt_of_le (hg.2.2 i hi) hW_sim⟩
    · exact ⟨lt_of_lt_of_le hg.1 hW_sim, hg.2⟩
  rcases g with ⟨_ | _, tg, cs⟩
  · have htg : tg < W := hg.2.2 tg List.mem_cons_self
    have hcl : IsClassical (simWidth W K) [(false, tg, cs)] := fun g' hg' => by
      rw [List.mem_singleton.mp hg']; exact ⟨rfl, hwf_sim⟩
    intro z hz
    rw [Circuit.eval_ofCodes_apply hcl] at hz
    obtain ⟨hp, hzc⟩ := hψ _ hz
    have hsame : ∀ q, W ≤ q → readBit z q = readBit (classicalUnrun [(false, tg, cs)] z) q :=
      fun q hq => by
      have hz_eq : z = classicalRun [(false, tg, cs)] (classicalUnrun [(false, tg, cs)] z) :=
        (classicalRun_classicalUnrun hcl z).symm
      conv_lhs => rw [hz_eq]
      simp only [classicalRun_cons, classicalRun_nil, readBit_classicalStep, GateCode.target]
      have hne : q ≠ tg := by omega
      simp [hne]
    exact ⟨fun i hiW hiSc => by rw [hsame i hiW]; exact hp i hiW hiSc,
      fun i hiSc hiAnc => by rw [hsame i (hWsc.trans hiSc)]; exact hzc i hiSc hiAnc⟩
  · have htg : tg < W := hg.1
    have hcs : cs = [] := hg.2
    subst hcs
    exact hasProgAndZero_hadamard (lt_of_lt_of_le htg hW_sim) (Or.inl htg) ψ hψ

private theorem zeroAncFrom_of_wellFormed_W_gate {W K k0 : ℕ} {g : GateCode}
    (hg : WellFormed W g) (ψ : Qubits (simWidth W K)) (hψ : ZeroAncFrom W K k0 ψ) :
    ZeroAncFrom W K k0 (Circuit.eval (Circuit.ofCodes (simWidth W K) [g]) ψ) := by
  have hWanc : W ≤ ancHBase W K := by simp [ancHBase_eq, scBase_eq]; omega
  have hW_sim : W ≤ simWidth W K := le_of_lt (lt_of_le_of_lt (by simp [scBase_eq])
    (scBase_add_lt_simWidth (s := 0) (by omega)))
  have hwf_sim : WellFormed (simWidth W K) g := by
    rcases g with ⟨_ | _, tg, cs⟩
    · exact ⟨hg.1, hg.2.1, fun i hi => lt_of_lt_of_le (hg.2.2 i hi) hW_sim⟩
    · exact ⟨lt_of_lt_of_le hg.1 hW_sim, hg.2⟩
  rcases g with ⟨_ | _, tg, cs⟩
  · have htg : tg < W := hg.2.2 tg List.mem_cons_self
    have hcl : IsClassical (simWidth W K) [(false, tg, cs)] := fun g' hg' => by
      rw [List.mem_singleton.mp hg']; exact ⟨rfl, hwf_sim⟩
    intro z hz k' hk0 hkK t htW
    rw [Circuit.eval_ofCodes_apply hcl] at hz
    have hsame : readBit z (ancH W K k' t) =
        readBit (classicalUnrun [(false, tg, cs)] z) (ancH W K k' t) := by
      have hz_eq : z = classicalRun [(false, tg, cs)] (classicalUnrun [(false, tg, cs)] z) :=
        (classicalRun_classicalUnrun hcl z).symm
      conv_lhs => rw [hz_eq]
      have hne : ancH W K k' t ≠ tg := by simp only [ancH_eq]; omega
      simp [classicalRun, readBit_classicalStep, hne]
    rw [hsame]
    exact hψ _ hz k' hk0 hkK t htW
  · have htg : tg < W := hg.1
    have hcs : cs = [] := hg.2
    subst hcs
    have htg_sim : tg < simWidth W K := lt_of_lt_of_le htg hW_sim
    intro z hz k' hk0 hkK t htW
    rw [eval_ofCodes_hadamard_apply htg_sim] at hz
    have hr : ∀ b, readBit (Function.update z ⟨tg, htg_sim⟩ b) (ancH W K k' t) =
        readBit z (ancH W K k' t) := fun b => by
      have hsim : ancH W K k' t < simWidth W K := ancH_lt_simWidth hkK htW
      have hne : (⟨ancH W K k' t, hsim⟩ : Fin (simWidth W K)) ≠ ⟨tg, htg_sim⟩ := by
        simp [Fin.ext_iff, ancH_eq]; omega
      rw [readBit_of_lt _ hsim, Function.update_of_ne hne, ← readBit_of_lt z hsim]
    by_cases h0 : ψ.ofLp (Function.update z ⟨tg, htg_sim⟩ false) = 0
    · by_cases h1 : ψ.ofLp (Function.update z ⟨tg, htg_sim⟩ true) = 0
      · simp [h0, h1] at hz
      · rw [← hr true]; exact hψ _ h1 k' hk0 hkK t htW
    · rw [← hr false]; exact hψ _ h0 k' hk0 hkK t htW

private theorem invariants_of_wellFormed_W {W K k0 : ℕ} (gs : List GateCode)
    (L : List GateCode) (hL : ∀ g ∈ L, WellFormed W g) (ψ : Qubits (simWidth W K))
    (hψ : HasProgAndZeroScratch W K gs ψ) (hanc : ZeroAncFrom W K k0 ψ) :
    HasProgAndZeroScratch W K gs (Circuit.eval (Circuit.ofCodes (simWidth W K) L) ψ) ∧
      ZeroAncFrom W K k0 (Circuit.eval (Circuit.ofCodes (simWidth W K) L) ψ) := by
  induction L generalizing ψ with
  | nil => simpa using ⟨hψ, hanc⟩
  | cons g rest ih =>
    have hg := hL g List.mem_cons_self
    have hrest : ∀ g' ∈ rest, WellFormed W g' := fun g' hg' => hL g' (List.mem_cons_of_mem _ hg')
    rw [show g :: rest = [g] ++ rest from rfl, Circuit.ofCodes_append, Circuit.eval_append]
    exact ih hrest _ (hasProgAndZero_of_wellFormed_W_gate gs hg ψ hψ)
      (zeroAncFrom_of_wellFormed_W_gate hg ψ hanc)

private theorem invariants_of_ancH_list {W K k0 : ℕ} (gs : List GateCode) (L : List GateCode)
    (hL : ∀ g ∈ L,
      ∃ a, g = (true, a, []) ∧ ancHBase W K ≤ a ∧ a < ancH W K k0 0)
    (hk0 : k0 ≤ K) (ψ : Qubits (simWidth W K))
    (hψ : HasProgAndZeroScratch W K gs ψ) (hanc : ZeroAncFrom W K k0 ψ) :
    HasProgAndZeroScratch W K gs (Circuit.eval (Circuit.ofCodes (simWidth W K) L) ψ) ∧
      ZeroAncFrom W K k0 (Circuit.eval (Circuit.ofCodes (simWidth W K) L) ψ) := by
  induction L generalizing ψ with
  | nil => simpa using ⟨hψ, hanc⟩
  | cons g rest ih =>
    obtain ⟨a, rfl, ha1, ha2⟩ := hL g List.mem_cons_self
    have ha_sim : a < simWidth W K := by
      simp only [ancH_eq, ancHBase_eq, scBase_eq, slotSize_eq, simWidth_eq] at ha2 ⊢
      have := Nat.mul_le_mul_right W hk0
      omega
    have hrest := fun g' hg' => hL g' (List.mem_cons_of_mem _ hg')
    have hψ1 : HasProgAndZeroScratch W K gs
        (Circuit.eval (Circuit.ofCodes (simWidth W K) [(true, a, [])]) ψ) :=
      hasProgAndZero_hadamard ha_sim (Or.inr ha1) ψ hψ
    have hanc1 : ZeroAncFrom W K k0
        (Circuit.eval (Circuit.ofCodes (simWidth W K) [(true, a, [])]) ψ) := by
      intro z hz k' hk' hkK t htW
      rw [eval_ofCodes_hadamard_apply ha_sim] at hz
      have hne : ancH W K k' t ≠ a := by
        have hle : ancH W K k0 0 ≤ ancH W K k' t := by
          simp only [ancH_eq]
          have := Nat.mul_le_mul_right W hk'
          omega
        omega
      have hsim : ancH W K k' t < simWidth W K := ancH_lt_simWidth hkK htW
      have hr : ∀ b, readBit (Function.update z ⟨a, ha_sim⟩ b) (ancH W K k' t) =
          readBit z (ancH W K k' t) := fun b => by
        rw [readBit_of_lt _ hsim,
          Function.update_of_ne (fun h => hne (congrArg Fin.val h)), ← readBit_of_lt z hsim]
      by_cases h0 : ψ.ofLp (Function.update z ⟨a, ha_sim⟩ false) = 0
      · by_cases h1 : ψ.ofLp (Function.update z ⟨a, ha_sim⟩ true) = 0
        · simp [h0, h1] at hz
        · rw [← hr true]; exact hanc _ h1 k' hk' hkK t htW
      · rw [← hr false]; exact hanc _ h0 k' hk' hkK t htW
    rw [show (true, a, []) :: rest = [(true, a, [])] ++ rest from rfl,
      Circuit.ofCodes_append, Circuit.eval_append]
    exact ih hrest _ hψ1 hanc1

private theorem comm_ancH_slotGate {W K : ℕ} (gs : List GateCode) (k : ℕ)
    (hgs : ∀ g ∈ gs, WellFormed W g) (L : List GateCode)
    (hL : ∀ g ∈ L, g.WellFormed (simWidth W K) ∧ g.1 = true ∧ ancHBase W K ≤ g.target)
    (ψ : Qubits (simWidth W K)) :
    Circuit.eval (Circuit.ofCodes (simWidth W K) (slotGate gs k))
      (Circuit.eval (Circuit.ofCodes (simWidth W K) L) ψ) =
      Circuit.eval (Circuit.ofCodes (simWidth W K) L)
        (Circuit.eval (Circuit.ofCodes (simWidth W K) (slotGate gs k)) ψ) := by
  induction L generalizing ψ with
  | nil => simp
  | cons g rest ih =>
    obtain ⟨hwf, hg1, hge⟩ := hL g List.mem_cons_self
    have hrest := fun g' hg' => hL g' (List.mem_cons_of_mem _ hg')
    rcases g with ⟨b, a, cs⟩
    have hb : b = true := hg1
    subst hb
    rcases cs with _ | ⟨c, cs'⟩
    · have ha : a < simWidth W K := hwf.1
      have hcomm1 : Circuit.eval (Circuit.ofCodes (simWidth W K) (slotGate gs k))
          (Circuit.eval (Circuit.ofCodes (simWidth W K) [(true, a, [])]) ψ) =
          Circuit.eval (Circuit.ofCodes (simWidth W K) [(true, a, [])])
            (Circuit.eval (Circuit.ofCodes (simWidth W K) (slotGate gs k)) ψ) := by
        simp only [slotGate]
        rcases hgk : gs[k]? with _ | g₀
        · simp
        · have hg₀ := hgs g₀ (List.mem_of_getElem? hgk)
          have hW_sim : W ≤ simWidth W K := le_of_lt (lt_of_le_of_lt (by simp [scBase_eq])
            (scBase_add_lt_simWidth (s := 0) (by omega)))
          have hWanc : W ≤ ancHBase W K := by simp [ancHBase_eq, scBase_eq]; omega
          have hwf_sim : WellFormed (simWidth W K) g₀ := by
            rcases g₀ with ⟨_ | _, tg, cs⟩
            · exact ⟨hg₀.1, hg₀.2.1, fun i hi => lt_of_lt_of_le (hg₀.2.2 i hi) hW_sim⟩
            · exact ⟨lt_of_lt_of_le hg₀.1 hW_sim, hg₀.2⟩
          have hneT : a ≠ g₀.target := by
            have htg : g₀.target < W := by
              rcases g₀ with ⟨_ | _, tg, cs⟩
              · exact hg₀.2.2 tg List.mem_cons_self
              · exact hg₀.1
            dsimp only [GateCode.target] at hge htg ⊢
            omega
          have hneC : a ∉ g₀.controls := fun hc => by
            rcases g₀ with ⟨_ | _, tg, cs⟩
            · have := hg₀.2.2 a (List.mem_cons_of_mem _ hc)
              dsimp only [GateCode.target] at hge
              omega
            · rw [hg₀.2] at hc; cases hc
          exact Circuit.eval_hadamard_comm_gate ha hwf_sim hneT hneC ψ
      rw [show (true, a, []) :: rest = [(true, a, [])] ++ rest from rfl,
        Circuit.ofCodes_append, Circuit.eval_append, Circuit.eval_append, ih hrest, hcomm1]
    · exact absurd hwf.2 (List.cons_ne_nil c cs')

/-! ### Section 3: Full Simulation Equivalence & Marginal Preservation -/

private theorem slotAncH_mem_ancH {W K k : ℕ} (hk : k < K) (gs : List GateCode) :
    ∀ g ∈ slotAncH W K gs k,
      g.WellFormed (simWidth W K) ∧ g.1 = true ∧ ancHBase W K ≤ g.target ∧
        ∃ a, g = (true, a, []) ∧ ancHBase W K ≤ a ∧ a < ancH W K (k + 1) 0 := by
  intro g hg
  simp only [slotAncH_eq, List.mem_filterMap, List.mem_range] at hg
  obtain ⟨t, ht, hite⟩ := hg
  split_ifs at hite
  obtain rfl := Option.some.inj hite
  have hsim : ancH W K k t < simWidth W K := ancH_lt_simWidth hk ht
  have h1 : ancHBase W K ≤ ancH W K k t := by simp only [ancH_eq]; omega
  have h2 : ancH W K k t < ancH W K (k + 1) 0 := by
    simp only [ancH_eq, Nat.add_mul, Nat.one_mul]; omega
  exact ⟨⟨hsim, rfl⟩, rfl, h1, ancH W K k t, rfl, h1, h2⟩

private theorem take_succ_eq_append_slotGate (gs : List GateCode) (k : ℕ) :
    gs.take (k + 1) = gs.take k ++ slotGate gs k := by
  dsimp only [slotGate]
  induction gs generalizing k with
  | nil => simp
  | cons g gs' ih =>
    cases k with
    | zero => simp
    | succ k => simp [ih]

/-- Exact state factorization of `simCodes W K`: executing `simCodes W K` on a valid encoded
input state equals executing `gs` on the work qubits `[0, W)` followed by unused ancilla Hadamards
`simAncH W K gs`. -/
theorem eval_simCodes_eq {W K : ℕ} {gs : List GateCode} (hgs : ∀ g ∈ gs, WellFormed W g)
    (hlen : gs.length ≤ K) (ψ : Qubits (simWidth W K))
    (hψ : HasProgAndZeroScratch W K gs ψ) (hanc : ZeroAncFrom W K 0 ψ) :
    Circuit.eval (Circuit.ofCodes (simWidth W K) (simCodes W K)) ψ =
      Circuit.eval (Circuit.ofCodes (simWidth W K) (gs ++ simAncH W K gs)) ψ := by
  have hpref : ∀ k ≤ K,
      Circuit.eval (Circuit.ofCodes (simWidth W K) ((List.range k).flatMap (slotCodes W K))) ψ =
        Circuit.eval (Circuit.ofCodes (simWidth W K)
          (gs.take k ++ (List.range k).flatMap (slotAncH W K gs))) ψ := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < K := by omega
      have htake_wf : ∀ g ∈ gs.take k, WellFormed W g := fun g hg =>
        hgs g (List.take_sublist k gs |>.mem hg)
      have hancL_wf : ∀ g ∈ (List.range k).flatMap (slotAncH W K gs),
          g.WellFormed (simWidth W K) ∧ g.1 = true ∧ ancHBase W K ≤ g.target ∧
            ∃ a, g = (true, a, []) ∧ ancHBase W K ≤ a ∧ a < ancH W K k 0 := by
        intro g hg
        rw [List.mem_flatMap] at hg
        obtain ⟨k', hk', hg'⟩ := hg
        rw [List.mem_range] at hk'
        obtain ⟨hwf, hg1, hge, a, ha, ha1, ha2⟩ := slotAncH_mem_ancH (by omega) gs g hg'
        have hmono : ancH W K (k' + 1) 0 ≤ ancH W K k 0 := by
          simp only [ancH_eq]
          have := Nat.mul_le_mul_right W (show k' + 1 ≤ k by omega)
          omega
        exact ⟨hwf, hg1, hge, a, ha, ha1, lt_of_lt_of_le ha2 hmono⟩
      set ψ1 := Circuit.eval (Circuit.ofCodes (simWidth W K) (gs.take k)) ψ
      obtain ⟨hψ1_p, hψ1_a⟩ := invariants_of_wellFormed_W gs (gs.take k) htake_wf ψ hψ hanc
      set ψk := Circuit.eval (Circuit.ofCodes (simWidth W K)
        ((List.range k).flatMap (slotAncH W K gs))) ψ1
      obtain ⟨hψk_p, hψk_a⟩ := invariants_of_ancH_list gs
        ((List.range k).flatMap (slotAncH W K gs)) (fun g hg => (hancL_wf g hg).2.2.2)
        (Nat.le_of_lt hk_lt) ψ1 hψ1_p
        (fun z hz k' _ hkK t ht => hψ1_a z hz k' (Nat.zero_le _) hkK t ht)
      have hcs_wf : ∀ g ∈ classicalSlotGate gs k, WellFormed W g := by
        intro g hg
        rw [classicalSlotGate_eq] at hg
        rcases hgk : gs[k]? with _ | g₀
        · rw [hgk] at hg; cases hg
        · rw [hgk] at hg; dsimp only at hg
          split_ifs at hg
          · cases hg
          · rw [List.mem_singleton.mp hg]
            exact hgs g₀ (List.mem_of_getElem? hgk)
      set ψc := Circuit.eval (Circuit.ofCodes (simWidth W K) (classicalSlotGate gs k)) ψk
      obtain ⟨hψc_p, hψc_a⟩ := invariants_of_wellFormed_W gs (classicalSlotGate gs k) hcs_wf ψk
        hψk_p hψk_a
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
        Circuit.ofCodes_append, Circuit.eval_append, ih (Nat.le_of_lt hk_lt),
        Circuit.ofCodes_append, Circuit.eval_append]
      change Circuit.eval (Circuit.ofCodes (simWidth W K) (slotCodes W K k)) ψk = _
      rw [slotCodes_eq, Circuit.ofCodes_append, Circuit.eval_append,
        eval_slotCStage hk_lt hgs ψk hψk_p]
      change Circuit.eval (Circuit.ofCodes (simWidth W K) (slotHStage W K k)) ψc = _
      rw [eval_slotHStage hk_lt hgs ψc hψc_p hψc_a,
        eval_hadStepList_eq hk_lt le_rfl gs ψc, Circuit.ofCodes_append, Circuit.eval_append]
      change Circuit.eval (Circuit.ofCodes (simWidth W K) (slotAncH W K gs k))
        (Circuit.eval (Circuit.ofCodes (simWidth W K) (slotHadGate W gs k))
          (Circuit.eval (Circuit.ofCodes (simWidth W K) (classicalSlotGate gs k)) ψk)) = _
      have hinner : Circuit.eval (Circuit.ofCodes (simWidth W K) (slotHadGate W gs k))
          (Circuit.eval (Circuit.ofCodes (simWidth W K) (classicalSlotGate gs k)) ψk) =
          Circuit.eval (Circuit.ofCodes (simWidth W K) (slotGate gs k)) ψk := by
        rw [← Circuit.eval_append, ← Circuit.ofCodes_append,
          classicalSlotGate_append_slotHadGate hgs k]
      rw [hinner]
      change Circuit.eval (Circuit.ofCodes (simWidth W K) (slotAncH W K gs k))
        (Circuit.eval (Circuit.ofCodes (simWidth W K) (slotGate gs k)) ψk) = _
      dsimp only [ψk]
      rw [comm_ancH_slotGate gs k hgs _ (fun g hg =>
        ⟨(hancL_wf g hg).1, (hancL_wf g hg).2.1, (hancL_wf g hg).2.2.1⟩) ψ1]
      have htake_succ := take_succ_eq_append_slotGate gs k
      simp only [List.flatMap_append, List.flatMap_singleton, List.append_assoc, htake_succ,
        Circuit.ofCodes_append, Circuit.eval_append, ψ1]
  have hK := hpref K le_rfl
  rwa [List.take_of_length_le hlen] at hK

private theorem measureProb_eval_hadamards_of_ge {N W : ℕ} (hW : W ≤ N) (gs : List GateCode)
    (hgs : ∀ g ∈ gs, g.WellFormed N ∧ g.1 = true ∧ W ≤ g.target)
    (ψ : Qubits N) (pat : List (ℕ × Bool)) (hpat : ∀ p ∈ pat, p.1 < W) :
    measureProb (Circuit.eval (Circuit.ofCodes N gs) ψ) (patternAt N pat) =
      measureProb ψ (patternAt N pat) := by
  induction gs generalizing ψ with
  | nil => simp
  | cons g rest ih =>
    obtain ⟨hwf, hg1, hWg⟩ := hgs g List.mem_cons_self
    have hrest := fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')
    rcases g with ⟨_ | _, a, cs⟩
    · cases hg1
    · rw [show (true, a, cs) :: rest = [(true, a, cs)] ++ rest from rfl,
        Circuit.ofCodes_append, Circuit.eval_append, ih hrest]
      rcases cs with _ | ⟨c, cs'⟩
      · have haN : a < N := hwf.1
        have haW : W ≤ a := hWg
        refine measureProb_eval_hadamard_invariant haN ψ (patternAt N pat) fun y => ?_
        simp only [mem_patternAt]
        have hr : ∀ p ∈ pat, readBit (Function.update y ⟨a, haN⟩ (!y ⟨a, haN⟩)) p.1 =
            readBit y p.1 := fun p hp => by
          have hpN : p.1 < N := lt_of_lt_of_le (hpat p hp) hW
          have hne : (⟨p.1, hpN⟩ : Fin N) ≠ ⟨a, haN⟩ := fun h => by
            have := hpat p hp
            have hval := congrArg Fin.val h
            dsimp only at hval
            omega
          rw [readBit_of_lt _ hpN, Function.update_of_ne hne, ← readBit_of_lt y hpN]
        exact ⟨fun h p hp => by have h1 := h p hp; rwa [hr p hp] at h1,
          fun h p hp => by have h1 := h p hp; rwa [← hr p hp] at h1⟩
      · cases hwf.2

private theorem patternProb_enlarge {W N : ℕ} (hWN : W ≤ N) (gs : List GateCode)
    (hgs : ∀ g ∈ gs, WellFormed W g) (y z : List Bool) (_hz : y.length ≤ W ∧ z.length ≤ N)
    (hyz : ∀ i < W, z.getD i false = y.getD i false)
    (pat : List (ℕ × Bool)) (hpat : ∀ p ∈ pat, p.1 < W) :
    patternProb N gs pat z = patternProb W gs pat y := by
  have h0WN : 0 + W ≤ N := by simpa using hWN
  have hshift : Circuit.ofCodes N gs = (Circuit.ofCodes W gs).mapWires (blockEmb 0 h0WN) := by
    have hz0 : gs.map (GateCode.shift 0) = gs := List.map_id'' GateCode.shift_zero gs
    conv_lhs => rw [← hz0]
    exact Circuit.ofCodes_map_shift h0WN hgs
  have hin : inputState N z ∘ blockEmb 0 h0WN = inputState W y := by
    ext j
    simp only [Function.comp_apply, Quantum.inputState, blockEmb_apply_val, Nat.add_zero]
    exact hyz j.1 j.2
  unfold patternProb
  rw [hshift, measureProb_patternAt_eq_sum, measureProb_patternAt_eq_sum]
  change ∑ x : Fin N → Bool, (if x ∈ patternAt N pat then
      ‖(Circuit.eval ((Circuit.ofCodes W gs).mapWires (blockEmb 0 h0WN))
        (ket (inputState N z))).ofLp x‖ ^ 2 else 0) = _
  have hterm : ∀ x : Fin N → Bool,
      (if x ∈ patternAt N pat then
        ‖(Circuit.eval ((Circuit.ofCodes W gs).mapWires (blockEmb 0 h0WN))
          (ket (inputState N z))).ofLp x‖ ^ 2 else 0) =
      if AgreeOff (blockEmb 0 h0WN) x (inputState N z) then
        if x ∘ blockEmb 0 h0WN ∈ patternAt W pat then
          ‖(Circuit.eval (Circuit.ofCodes W gs) (ket (inputState W y))).ofLp
            (x ∘ blockEmb 0 h0WN)‖ ^ 2
        else 0
      else 0 := by
    intro x
    rw [Circuit.eval_ket_apply, Circuit.matrix_mapWires, hin]
    by_cases hagree : AgreeOff (blockEmb 0 h0WN) x (inputState N z)
    · have hiff : x ∈ patternAt N pat ↔ x ∘ blockEmb 0 h0WN ∈ patternAt W pat := by
        simp only [mem_patternAt]
        refine ⟨fun h p hp => ?_, fun h p hp => ?_⟩
        · have hpW := hpat p hp
          have hpN := lt_of_lt_of_le hpW hWN
          have heq : blockEmb 0 h0WN ⟨p.1, hpW⟩ = ⟨p.1, hpN⟩ := Fin.ext rfl
          have hpx := (h p hp).2
          rw [readBit_of_lt _ hpN] at hpx
          exact ⟨hpW, by simpa [readBit_of_lt _ hpW, heq] using hpx⟩
        · have hpW := hpat p hp
          have hpN := lt_of_lt_of_le hpW hWN
          have heq : blockEmb 0 h0WN ⟨p.1, hpW⟩ = ⟨p.1, hpN⟩ := Fin.ext rfl
          have hpx := (h p hp).2
          rw [readBit_of_lt _ hpW, Function.comp_apply, heq] at hpx
          exact ⟨hpN, by simpa [readBit_of_lt _ hpN] using hpx⟩
      by_cases hxpat : x ∘ blockEmb 0 h0WN ∈ patternAt W pat
      · have hxN : x ∈ patternAt N pat := hiff.mpr hxpat
        simp [hagree, hxpat, hxN, ← Circuit.eval_ket_apply]
      · have hxN : x ∉ patternAt N pat := fun h => hxpat (hiff.mp h)
        simp [hagree, hxpat, hxN]
    · simp [hagree]
  simp only [hterm]
  rw [sum_agreeOff_comp (blockEmb 0 h0WN) (inputState N z)
    (fun x => if x ∈ patternAt W pat then
      ‖(Circuit.eval (Circuit.ofCodes W gs) (ket (inputState W y))).ofLp x‖ ^ 2 else 0)]
  rfl

private theorem simWidth_ge (W K : ℕ) : W ≤ simWidth W K := by
  simp only [simWidth_eq]; omega

/-- Initial simulator basis state preserves `HasProg`, `HasZeroScratch`, and `ZeroAncFrom 0`. -/
theorem inputState_sim_invariants {W K : ℕ} (gs : List GateCode) (y : List Bool)
    (_hy : y.length ≤ W) :
    let init := List.ofFn (inputState W y) ++ encodeCircuitSlots W K gs
    let ψ0 : Qubits (simWidth W K) := ket (inputState (simWidth W K) init)
    HasProgAndZeroScratch W K gs ψ0 ∧ ZeroAncFrom W K 0 ψ0 ∧
      init.length ≤ simWidth W K ∧
      (∀ i < W, init.getD i false = y.getD i false) := by
  intro init ψ0
  have hinit_len : init.length = scBase W K := by
    simp [init, length_encodeCircuitSlots, scBase_eq]
  have hsc_le : scBase W K ≤ simWidth W K := by
    simp only [simWidth_eq, scBase_eq, slotSize_eq]; omega
  have hinit_le : init.length ≤ simWidth W K := hinit_len ▸ hsc_le
  have hread : ∀ q, readBit (inputState (simWidth W K) init) q = init.getD q false := fun q => by
    by_cases hq : q < simWidth W K
    · exact readBit_inputState hinit_le q
    · rw [readBit_of_le _ (not_lt.mp hq), List.getD_eq_default _ _ (by omega)]
  have hprog : HasProg W K gs (inputState (simWidth W K) init) := fun i hiW hiSc => by
    rw [hread i]
    dsimp only [init]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [hiW]),
      List.length_ofFn, ← List.getD_eq_getElem?_getD]
  have hzero : HasZeroScratch W K (inputState (simWidth W K) init) := fun i hiSc _ => by
    rw [hread i, List.getD_eq_default _ _ (by omega)]
  have hanc0 : ZeroAncFrom W K 0 ψ0 := fun z hz k' _ hkK t htW => by
    have hzk : z = inputState (simWidth W K) init := by
      by_contra hne
      dsimp only [ψ0] at hz
      rw [ket_apply, ite_eq_right hne] at hz
      exact hz rfl
    subst hzk
    rw [hread (ancH W K k' t), List.getD_eq_default _ _ (by
      rw [hinit_len]; simp [ancH_eq, ancHBase_eq]; omega)]
  refine ⟨fun z hz => by
    have hzk : z = inputState (simWidth W K) init := by
      by_contra hne
      dsimp only [ψ0] at hz
      rw [ket_apply, ite_eq_right hne] at hz
      exact hz rfl
    subst hzk
    exact ⟨hprog, hzero⟩, hanc0, hinit_le, fun i hi => by
    dsimp only [init]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hi]),
      ← List.getD_eq_getElem?_getD, List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn]
    simp only [Quantum.inputState]⟩

/-- **Multi-qubit marginal correctness of `simCodes`**: for any pattern on the work qubits `[0, W)`,
`simCodes W K` produces the exact same measurement probability as running `gs` on `y`. -/
theorem universalQSim_correct_pattern {W K : ℕ} {gs : List GateCode} (hgs : ∀ g ∈ gs,
    WellFormed W g)
    (hlen : gs.length ≤ K) (y : List Bool) (hy : y.length ≤ W)
    (pat : List (ℕ × Bool)) (hpat : ∀ p ∈ pat, p.1 < W) :
    patternProb (simWidth W K) (simCodes W K) pat
      (List.ofFn (inputState W y) ++ encodeCircuitSlots W K gs) = patternProb W gs pat y := by
  obtain ⟨hinv, hanc0, hinit_le, hyz⟩ := inputState_sim_invariants (K := K) gs y hy
  unfold patternProb
  rw [Circuit.run, eval_simCodes_eq hgs hlen _ hinv hanc0, Circuit.ofCodes_append,
    Circuit.eval_append, measureProb_eval_hadamards_of_ge (simWidth_ge W K) (simAncH W K gs)
      (fun g hg => by
        rw [simAncH_eq, List.mem_flatMap] at hg
        obtain ⟨k, hk, hg'⟩ := hg
        obtain ⟨hwf, hg1, hge, _⟩ := slotAncH_mem_ancH (List.mem_range.mp hk) gs g hg'
        have hWanc : W ≤ ancHBase W K := by simp [ancHBase_eq, scBase_eq]; omega
        exact ⟨hwf, hg1, le_trans hWanc hge⟩)
      _ pat hpat]
  exact patternProb_enlarge (simWidth_ge W K) gs hgs y _ ⟨hy, hinit_le⟩ hyz pat hpat

/-- **Main Theorem (Universal Quantum Simulator Correctness)**: for every well-formed circuit `U`
with `U.1 ≤ W` and `U.2.length ≤ K`, running `simCodes W K` on `List.ofFn (inputState W y) ++
encodeCircuitSlots W K U.2` reproduces every single-qubit output marginal `U.qubitProb y i b`. -/
theorem universalQSim_correct {W K req : ℕ} {U : QuantumCircuitDesc}
    (hwf : U.WellFormed req) (hUW : U.1 ≤ W) (hlen : U.2.length ≤ K)
    (y : List Bool) (hy : y.length ≤ U.1) {i : ℕ} (hi : i < U.1) (b : Bool) :
    patternProb (simWidth W K) (simCodes W K) [(i, b)]
      (List.ofFn (inputState W y) ++ encodeCircuitSlots W K U.2) = U.qubitProb y i b := by
  have hgs : ∀ g ∈ U.2, WellFormed W g := fun g hg => by
    rcases g with ⟨_ | _, tgt, cs⟩
    · exact ⟨(hwf.2.2 _ hg).1, (hwf.2.2 _ hg).2.1,
        fun q hq => lt_of_lt_of_le ((hwf.2.2 _ hg).2.2 q hq) hUW⟩
    · exact ⟨lt_of_lt_of_le (hwf.2.2 _ hg).1 hUW, (hwf.2.2 _ hg).2⟩
  rw [universalQSim_correct_pattern hgs hlen y (hy.trans hUW) [(i, b)]
    (fun p hp => by rw [List.mem_singleton.mp hp]; exact lt_of_lt_of_le hi hUW)]
  exact qubitProb_eq_patternProb_of_le hwf hUW y hi b

end Papers.arxiv_2510_01953
