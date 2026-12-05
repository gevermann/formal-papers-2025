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

public import Papers.arxiv_2512_09374.ThresholdCatalyticDefs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Logspace-Uniform `TC¹` in Catalytic Logspace (`UniformTC1 ⊆ CLP ⊆ CL`)

Proves exact simulation of `tcMachine F` and concludes `UniformTC1 ⊆ CLP ⊆ CL`
(Buhrman–Cleve–Koucký–Loff–Speelman, STOC 2014; Section 2 / `prelims.tex:73-75`).
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Complexity

section CatalyticTC1Sim

/-! ### Exact Simulation of `tcMachine F` and `UniformTC1 ⊆ CLP ⊆ CL` -/

private theorem tc_outValid {d W f catLen : ℕ} (hcat : tcCatLen d W f ≤ catLen) :
    0 + tcB f ≤ catLen := by
  have : tcB f ≤ tcCatLen d W f := by
    dsimp only [tcCatLen_eq]
    calc tcB f = tcB f * 1 := (Nat.mul_one _).symm
      _ ≤ tcB f * (1 + d * W * (tcM f + 1)) := Nat.mul_le_mul_left _ (by omega)
  omega

private noncomputable abbrev tcStepConfig (F : UniformTC1Family) (input : List Bool) {catLen : ℕ}
    (t : ℕ) (st : TCSt) (τ : Fin catLen → Bool) (out : List Bool) :=
  ((tcMachine F).step ∅ input)^[t] ⟨st, τ, [], out⟩

private noncomputable abbrev tcRunsTo (F : UniformTC1Family) (input : List Bool) {catLen : ℕ}
    (T : ℕ) (stIn : TCSt) (τIn : Fin catLen → Bool) (stOut : TCSt) (τOut : Fin catLen → Bool)
    (out : List Bool) : Prop :=
  ∃ t ≤ T,
    tcStepConfig F input t stIn τIn out = ⟨stOut, τOut, [], out⟩ ∧
    (∀ t' < t, tcGood F input.length catLen (tcStepConfig F input t' stIn τIn out))

private theorem tcShiftPh (F : UniformTC1Family) (input : List Bool) {catLen : ℕ}
    (hcat : tcCatLen (F.circ input.length).depth (F.circ input.length).width
      (F.circ input.length).fanInBound ≤ catLen)
    (ℓ' : ℕ) (hℓ' : ℓ' < (F.circ input.length).depth) (stg : Fin 6) (hstg : stg = 2 ∨ stg = 4)
    (ob : Bool) (stk : ℕ) (hstkLe : stk ≤ 4 ^ (F.circ input.length).depth)
    (ph : Fin 5) (hph : ph = 0 ∨ ph = 2) (τin : Fin catLen → Bool) (out : List Bool) :
    let n := input.length; let C := F.circ n
    let W := C.width; let B := tcB C.fanInBound; let M := tcM C.fanInBound
    tcRunsTo F input (W * (1 + 3 * B) + 1)
      ⟨stg, ob, n, ℓ' + 1, stk, ph, 0, 0, 0, 0, 0, 0, 0, 0⟩ τin
      ⟨stg, ob, n, ℓ', stk * 4 + ph.val, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
      (shiftTableStep C ℓ' (if ph = 0 then 1 else M - 1) τin) out := by
  intro n C W B M
  let stPh : TCSt := ⟨stg, ob, n, ℓ' + 1, stk, ph, 0, 0, 0, 0, 0, 0, 0, 0⟩
  let delta := if ph = 0 then 1 else M - 1
  have hL : ℓ' + 1 ≤ C.depth := hℓ'
  have hMpos : 0 < M := tcM_pos C.fanInBound
  have h2B : 2 ^ B = M := rfl
  have hwEq : wOf F n = W := rfl
  have hbEq : bOf F n = B := rfl
  have hmEq : mOf F n = M := rfl
  have hph4 : ph ≠ 4 := by rcases hph with rfl | rfl <;> decide
  let foldS (k : ℕ) := Fin.foldl k (fun t r =>
    let s := readReg t (sAddr W M B ℓ' r.val) B
    addReg t (tAddr W M B ℓ' r.val ((M - s) % M)) B delta) τin
  have hLoop : ∀ k ≤ W,
      ((tcMachine F).step ∅ input)^[k * (1 + 3 * B)] ⟨stPh, τin, [], out⟩ =
        ⟨{ stPh with r := k }, foldS k, [], out⟩ ∧
      (∀ t' < k * (1 + 3 * B),
        tcGood F n catLen (((tcMachine F).step ∅ input)^[t'] ⟨stPh, τin, [], out⟩)) := by
    intro k; induction k with
    | zero => intro _; exact ⟨by simp [foldS, stPh], fun _ h => by simp at h⟩
    | succ k ihk =>
      intro hkW; have hk : k < W := by omega
      have hprev := ihk hk.le
      have hGoodK : tcGood F n catLen ⟨{ stPh with r := k }, foldS k, [], out⟩ := by
        refine ⟨by rcases hstg with rfl | rfl <;> rfl,
          tcStBound F n _ le_rfl hL hstkLe hk.le (Nat.zero_le M) (Nat.zero_le W) (Nat.zero_le B)
            (Nat.zero_le M) (Nat.zero_le M) (Nat.zero_le M), ?_⟩
        dsimp only [tcMachine_action]; rcases hstg with rfl | rfl <;> simp [stPh, CatOp.scanPos_eq]
      have hstep0 : (tcMachine F).step ∅ input ⟨{ stPh with r := k }, foldS k, [], out⟩ =
          ⟨{ stPh with r := k, micro := 1, bIdx := 0, sVal := 0 }, foldS k, [], out⟩ := by
        dsimp only [CatalyticOracleQueryMachine.step_eq]; dsimp only [tcMachine_init,
          tcMachine_halted,
          tcMachine_action, tcMachine_next]
        rcases hstg with rfl | rfl <;> simp [stPh, hph4, hwEq, hk, execCatOpSem_eq]
      have hRS := tcReadS F input hcat stg hstg ob (ℓ' + 1) stk ph k 0 0 0 0 (foldS k) out
        (by omega) hL hstkLe hk (Nat.zero_le M) (Nat.zero_le W) (Nat.zero_le M) (Nat.zero_le M)
      simp only [Nat.add_sub_cancel, hph, ↓reduceIte] at hRS
      set sV := readReg (foldS k) (sAddr W M B ℓ' k) B
      have hsVlt : sV < M := by simpa [sV, h2B] using readReg_lt (foldS k) _ B
      have hsVmod : sV % M = sV := Nat.mod_eq_of_lt hsVlt
      have hdst : regDstAddr F ⟨stg, ob, n, ℓ' + 1, stk, ph, k, 0, 0, 3, 0, sV, 0, 0⟩ =
          tAddr W M B ℓ' k ((M - sV) % M) := by
        simp [regDstAddr_eq, hwEq, hbEq, hmEq, hph, hsVmod]
      have hdel : regDelta F ⟨stg, ob, n, ℓ' + 1, stk, ph, k, 0, 0, 3, 0, sV, 0, 0⟩ = delta := by
        rcases hph with rfl | rfl <;> simp [regDelta_eq, hmEq, delta]
      have hAR := tcAddRegMicro (catLen := catLen) F input stg hstg ob (ℓ' + 1) stk ph k 0 0 sV 0
        (foldS k) out hL hstkLe hk.le (Nat.zero_le M) (Nat.zero_le W) hsVlt.le (Nat.zero_le M)
        (by change regDstAddr F ⟨stg, ob, n, ℓ' + 1, stk, ph, k, 0, 0, 3, 0, sV, 0, 0⟩ + B ≤ catLen
            rw [hdst]; exact (tAddr_add_le hℓ' hk (Nat.mod_lt _ hMpos)).trans hcat)
      have hAll := iterate_compose_inv hprev
        (iterate_compose_inv (iterate_compose_inv (iterate_one_inv hstep0 hGoodK) hRS) hAR)
      rw [show k * (1 + 3 * B) + (1 + B + 2 * B) = (k + 1) * (1 + 3 * B) by ring] at hAll
      refine ⟨?_, hAll.2⟩
      rw [hAll.1]
      change (⟨afterAddReg F ⟨stg, ob, n, ℓ' + 1, stk, ph, k, 0, 0, 4, B - 1, sV, 0,
            (readReg (foldS k) (regDstAddr F ⟨stg, ob, n, ℓ' + 1, stk, ph, k, 0, 0, 3, 0, sV, 0, 0⟩)
              B + regDelta F ⟨stg, ob, n, ℓ' + 1, stk, ph, k, 0, 0, 3, 0, sV, 0, 0⟩) % M⟩,
          addReg (foldS k) (regDstAddr F ⟨stg, ob, n, ℓ' + 1, stk, ph, k, 0, 0, 3, 0, sV, 0, 0⟩) B
            (regDelta F ⟨stg, ob, n, ℓ' + 1, stk, ph, k, 0, 0, 3, 0, sV, 0, 0⟩), [], out⟩ :
          CatalyticOracleQueryMachine.Cfg TCSt catLen) = _
      rw [hdst, hdel]; congr 1
      · dsimp only [afterAddReg_eq]; simp [stPh, hph]
      · dsimp only [foldS]; rw [Fin.foldl_succ_last]; rfl
  have hLW := hLoop W le_rfl
  have hGoodW : tcGood F n catLen ⟨{ stPh with r := W }, foldS W, [], out⟩ := by
    refine ⟨by rcases hstg with rfl | rfl <;> rfl,
      tcStBound F n _ le_rfl hL hstkLe le_rfl (Nat.zero_le M) (Nat.zero_le W) (Nat.zero_le B)
        (Nat.zero_le M) (Nat.zero_le M) (Nat.zero_le M), ?_⟩
    dsimp only [tcMachine_action]; rcases hstg with rfl | rfl <;> simp [stPh, CatOp.scanPos_eq]
  have hPush : (tcMachine F).step ∅ input ⟨{ stPh with r := W }, foldS W, [], out⟩ =
      ⟨⟨stg, ob, n, ℓ', stk * 4 + ph.val, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, foldS W, [], out⟩ := by
    dsimp only [CatalyticOracleQueryMachine.step_eq]; dsimp only [tcMachine_init, tcMachine_halted,
      tcMachine_action, tcMachine_next]
    rcases hstg with rfl | rfl <;> simp [stPh, hph4, hwEq, pushCall_eq, execCatOpSem_eq]
  have hTot := iterate_compose_inv hLW (iterate_one_inv hPush hGoodW)
  exact ⟨W * (1 + 3 * B) + 1, le_rfl, hTot.1, hTot.2⟩

private theorem tcFanA (F : UniformTC1Family) (input : List Bool) {catLen : ℕ}
    (hcat : tcCatLen (F.circ input.length).depth (F.circ input.length).width
      (F.circ input.length).fanInBound ≤ catLen)
    (ℓ' : ℕ) (hℓ' : ℓ' < (F.circ input.length).depth) (stg : Fin 6) (hstg : stg = 2 ∨ stg = 4)
    (ob : Bool) (stk : ℕ) (hstkLe : stk ≤ 4 ^ (F.circ input.length).depth)
    (ph : Fin 5) (hph : ph = 1 ∨ ph = 3) (k : ℕ) (hk : k < (F.circ input.length).width)
    (τk : Fin catLen → Bool) (out : List Bool) :
    let n := input.length
    let C := F.circ n
    let d := C.depth
    let W := C.width
    let B := tcB C.fanInBound
    let M := tcM C.fanInBound
    let st0 : TCSt := ⟨stg, ob, n, ℓ' + 1, stk, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    let effSgn := if ph = 1 then sgnOf F st0 else !(sgnOf F st0)
    let sV := readReg τk (sAddr W M B ℓ' k) B
    let aStep (t' : Fin catLen → Bool) (a : ℕ) : Fin catLen → Bool :=
      if C.gateFn ⟨ℓ', hℓ'⟩ ⟨k, hk⟩ a then
        let tv := readReg t' (tAddr W M B ℓ' k ((a + M - sV) % M)) B
        if hnext : ℓ' + 1 < d then
          Fin.foldl W (fun t'' j => addReg t'' (sAddr W M B (ℓ' + 1) j.val) B
            (addDelta effSgn M (C.wireWeight ⟨ℓ' + 1, hnext⟩ j ⟨k, hk⟩ * tv))) t'
        else if (⟨k, hk⟩ : Fin W) = C.outputGate then addReg t' 0 B (addDelta effSgn M tv)
        else t'
      else t'
    ∃ tA ≤ M * (B + 1 + 2 * B * (W + 1)),
      ((tcMachine F).step ∅ input)^[tA]
        ⟨⟨stg, ob, n, ℓ' + 1, stk, ph, k, 0, 0, 5, 0, sV, 0, 0⟩, τk, [], out⟩ =
      ⟨⟨stg, ob, n, ℓ' + 1, stk, ph, k, M, 0, 5, 0, sV, 0, 0⟩,
        Fin.foldl M (fun t' a => aStep t' a.val) τk, [], out⟩ ∧
      (∀ t' < tA, tcGood F n catLen (((tcMachine F).step ∅ input)^[t']
        ⟨⟨stg, ob, n, ℓ' + 1, stk, ph, k, 0, 0, 5, 0, sV, 0, 0⟩, τk, [], out⟩)) := by
  intro n C d W B M st0 effSgn sV aStep
  change tcCatLen d W C.fanInBound ≤ catLen at hcat
  have hL : ℓ' + 1 ≤ d := hℓ'
  have h2B : 2 ^ B = M := rfl
  have hWpos : 0 < W := C.outputGate.pos
  have houtValid : 0 + B ≤ catLen := tc_outValid hcat
  have hdEq : dOf F n = d := rfl
  have hwEq : wOf F n = W := rfl
  have hbEq : bOf F n = B := rfl
  have hmEq : mOf F n = M := rfl
  have hoEq : outOf F n = C.outputGate.val := rfl
  have hphNot02 : ¬ (ph = 0 ∨ ph = 2) := by rcases hph with rfl | rfl <;> decide
  have hsVlt : sV < M := by simpa [sV, h2B] using readReg_lt τk _ B
  have hsVmod : sV % M = sV := Nat.mod_eq_of_lt hsVlt
  suffices hLoopA : ∀ aa ≤ M, ∃ tA ≤ aa * (B + 1 + 2 * B * (W + 1)),
      ((tcMachine F).step ∅ input)^[tA]
        ⟨⟨stg, ob, n, ℓ' + 1, stk, ph, k, 0, 0, 5, 0, sV, 0, 0⟩, τk, [], out⟩ =
      ⟨⟨stg, ob, n, ℓ' + 1, stk, ph, k, aa, 0, 5, 0, sV, 0, 0⟩,
        Fin.foldl aa (fun t' a => aStep t' a.val) τk, [], out⟩ ∧
      (∀ t' < tA, tcGood F n catLen (((tcMachine F).step ∅ input)^[t']
        ⟨⟨stg, ob, n, ℓ' + 1, stk, ph, k, 0, 0, 5, 0, sV, 0, 0⟩, τk, [], out⟩)) from
    hLoopA M le_rfl
  intro aa; induction aa with
  | zero => intro _; exact ⟨0, Nat.zero_le _, rfl, fun _ h => by simp at h⟩
  | succ aa iha =>
    intro haaM; have haa : aa < M := by omega
    obtain ⟨tA0, htA0, hstA0, hinvA0⟩ := iha haa.le
    set τa := Fin.foldl aa (fun t' a => aStep t' a.val) τk
    have hGoodA : tcGood F n catLen
        ⟨⟨stg, ob, n, ℓ' + 1, stk, ph, k, aa, 0, 5, 0, sV, 0, 0⟩, τa, [], out⟩ := by
      refine ⟨by rcases hstg with rfl | rfl <;> rfl,
        tcStBound F n _ le_rfl hL hstkLe hk.le haa.le (Nat.zero_le W) (Nat.zero_le B)
          hsVlt.le (Nat.zero_le M) (Nat.zero_le M), ?_⟩
      dsimp only [tcMachine_action]; rcases hstg with rfl | rfl <;> simp [CatOp.scanPos_eq]
    have hgf_eq : gfOf F n ℓ' k aa = C.gateFn ⟨ℓ', hℓ'⟩ ⟨k, hk⟩ aa := by
      dsimp only [gfOf_eq]
      have h1 : ℓ' < dOf F n := hℓ'
      have h2 : k < wOf F n := hk
      simp only [h1, h2]; rfl
    by_cases hcond : C.gateFn ⟨ℓ', hℓ'⟩ ⟨k, hk⟩ aa = true ∧ (ℓ' + 1 < d ∨ k = C.outputGate.val)
    · have hstep5 : (tcMachine F).step ∅ input
          ⟨⟨stg, ob, n, ℓ' + 1, stk, ph, k, aa, 0, 5, 0, sV, 0, 0⟩, τa, [], out⟩ =
          ⟨⟨stg, ob, n, ℓ' + 1, stk, ph, k, aa, 0, 2, 0, sV, 0, 0⟩, τa, [], out⟩ := by
        dsimp only [CatalyticOracleQueryMachine.step_eq]; dsimp only [tcMachine_init,
          tcMachine_halted,
          tcMachine_action, tcMachine_next]
        rcases hstg with rfl | rfl <;>
          simp [hmEq, haa, hgf_eq, hdEq, hoEq, hcond.1, hcond.2, execCatOpSem_eq]
      have hRT := tcReadT F input hcat stg hstg ob (ℓ' + 1) stk ph k aa 0 sV 0 τa out
        (by omega) hL hstkLe hk haa (Nat.zero_le W) hsVlt.le (Nat.zero_le M)
      change (((tcMachine F).step ∅ input)^[B]
          ⟨⟨stg, ob, n, ℓ' + 1, stk, ph, k, aa, 0, 2, 0, sV, 0, 0⟩, τa, [], out⟩ =
          ⟨⟨stg, ob, n, ℓ' + 1, stk, ph, k, aa, 0, 3, 0, sV,
            readReg τa (tAddr W M B (ℓ' + 1 - 1) k ((aa + M - sV % M) % M)) B, 0⟩, τa, [], out⟩ ∧
          ∀ t < B, tcGood F n catLen (((tcMachine F).step ∅ input)^[t]
            ⟨⟨stg, ob, n, ℓ' + 1, stk, ph, k, aa, 0, 2, 0, sV, 0, 0⟩, τa, [], out⟩)) at hRT
      simp only [Nat.add_sub_cancel, hsVmod] at hRT
      set tV := readReg τa (tAddr W M B ℓ' k ((aa + M - sV) % M)) B
      have htVlt : tV < M := by simpa [tV, h2B] using readReg_lt τa _ B
      by_cases hnext : ℓ' + 1 < d
      · have hLoopJ : ∀ (jj : ℕ) (hjjLe : jj ≤ W),
            ((tcMachine F).step ∅ input)^[jj * (2 * B)]
              ⟨⟨stg, ob, n, ℓ' + 1, stk, ph, k, aa, 0, 3, 0, sV, tV, 0⟩, τa, [], out⟩ =
              ⟨if jj < W then
                 ⟨stg, ob, n, ℓ' + 1, stk, ph, k, aa, jj, 3, 0, sV, tV, 0⟩
               else ⟨stg, ob, n, ℓ' + 1, stk, ph, k, aa + 1, 0, 5, 0, sV, 0, 0⟩,
               Fin.foldl jj (fun t'' j => addReg t'' (sAddr W M B (ℓ' + 1) j.val) B
                 (addDelta effSgn M (C.wireWeight ⟨ℓ' + 1, hnext⟩
                   ⟨j.val, by omega⟩ ⟨k, hk⟩ * tV))) τa, [], out⟩ ∧
            (∀ t' < jj * (2 * B), tcGood F n catLen (((tcMachine F).step ∅ input)^[t']
              ⟨⟨stg, ob, n, ℓ' + 1, stk, ph, k, aa, 0, 3, 0, sV, tV, 0⟩, τa, [], out⟩)) := by
          intro jj; induction jj with
          | zero => intro _; exact ⟨by simp [hWpos], fun _ h => by simp at h⟩
          | succ jj ihj =>
            intro hjjW; have hjj : jj < W := by omega
            have hprev := ihj hjj.le; simp only [hjj, ↓reduceIte] at hprev
            set τj := Fin.foldl jj (fun t'' j =>
              addReg t'' (sAddr W M B (ℓ' + 1) j.val) B
                (addDelta effSgn M (C.wireWeight ⟨ℓ' + 1, hnext⟩
                  ⟨j.val, by omega⟩ ⟨k, hk⟩ * tV))) τa
            have hdst : regDstAddr F
                ⟨stg, ob, n, ℓ' + 1, stk, ph, k, aa, jj, 3, 0, sV, tV, 0⟩ =
                sAddr W M B (ℓ' + 1) jj := by
              simp [regDstAddr_eq, hdEq, hwEq, hbEq, hmEq, hphNot02, hnext]
            have hdel : regDelta F
                ⟨stg, ob, n, ℓ' + 1, stk, ph, k, aa, jj, 3, 0, sV, tV, 0⟩ =
                addDelta effSgn M (C.wireWeight ⟨ℓ' + 1, hnext⟩ ⟨jj, hjj⟩ ⟨k, hk⟩ * tV) := by
              have hww : wwOf F n (ℓ' + 1) jj k =
                C.wireWeight ⟨ℓ' + 1, hnext⟩ ⟨jj, hjj⟩ ⟨k, hk⟩ := by
                dsimp only [wwOf_eq]
                have h1 : ℓ' + 1 < dOf F n := hnext
                have h2 : jj < wOf F n := hjj
                have h3 : k < wOf F n := hk
                simp only [h1, h2, h3, and_self, ↓reduceDIte]; rfl
              rcases hph with rfl | rfl <;>
                simp [regDelta_eq, hdEq, hmEq, hnext, hww, effSgn, sgnOf_eq, st0]
            have hAR := tcAddRegMicro (catLen := catLen) F input stg hstg ob (ℓ' + 1) stk ph
              k aa jj sV tV τj out hL hstkLe hk.le haa.le hjj.le hsVlt.le htVlt.le
              (by change regDstAddr F _ + B ≤ catLen; rw [hdst]
                  exact (sAddr_add_le hnext hjj).trans hcat)
            have hcomp := iterate_compose_inv hprev hAR
            rw [show jj * (2 * B) + 2 * B = (jj + 1) * (2 * B) by ring] at hcomp
            refine ⟨?_, hcomp.2⟩
            rw [hcomp.1]
            change (⟨afterAddReg F ⟨stg, ob, n, ℓ' + 1, stk, ph, k, aa, jj, 4, B - 1, sV, tV, _⟩,
              addReg τj (regDstAddr F _) B (regDelta F _), [], out⟩ :
              CatalyticOracleQueryMachine.Cfg TCSt catLen) = _
            rw [Fin.foldl_succ_last, hdst, hdel]; congr 1
            dsimp only [afterAddReg_eq]; simp only [hphNot02, ↓reduceIte]
            by_cases hjn : jj + 1 < W <;> simp [hdEq, hwEq, hnext, hjn]
        have hJW := hLoopJ W le_rfl; simp only [lt_self_iff_false, ↓reduceIte] at hJW
        have hAll := iterate_compose_inv ⟨hstA0, hinvA0⟩
          (iterate_compose_inv (iterate_compose_inv (iterate_one_inv hstep5 hGoodA) hRT) hJW)
        refine ⟨tA0 + (1 + B + W * (2 * B)), by nlinarith, ?_, hAll.2⟩
        rw [hAll.1, Fin.foldl_succ_last]; congr 1
        change _ = aStep τa aa
        dsimp only [aStep]; simp [hcond.1, hnext, tV]
      · have hkeq : (⟨k, hk⟩ : Fin W) = C.outputGate :=
          Fin.ext (hcond.2.resolve_left hnext)
        have hdst : regDstAddr F
            ⟨stg, ob, n, ℓ' + 1, stk, ph, k, aa, 0, 3, 0, sV, tV, 0⟩ = 0 := by
          simp [regDstAddr_eq, hdEq, hphNot02, hnext]
        have hdel : regDelta F
            ⟨stg, ob, n, ℓ' + 1, stk, ph, k, aa, 0, 3, 0, sV, tV, 0⟩ =
            addDelta effSgn M tV := by
          rcases hph with rfl | rfl <;>
            simp [regDelta_eq, hdEq, hmEq, hnext, effSgn, sgnOf_eq, st0]
        have hAR := tcAddRegMicro (catLen := catLen) F input stg hstg ob (ℓ' + 1) stk ph
          k aa 0 sV tV τa out hL hstkLe hk.le haa.le (Nat.zero_le W) hsVlt.le htVlt.le
          (by change regDstAddr F _ + B ≤ catLen; rw [hdst]; exact houtValid)
        have hAll := iterate_compose_inv ⟨hstA0, hinvA0⟩
          (iterate_compose_inv (iterate_compose_inv (iterate_one_inv hstep5 hGoodA) hRT) hAR)
        refine ⟨tA0 + (1 + B + 2 * B), by nlinarith, ?_, hAll.2⟩
        rw [hAll.1]
        change (⟨afterAddReg F ⟨stg, ob, n, ℓ' + 1, stk, ph, k, aa, 0, 4, B - 1, sV, tV, _⟩,
          addReg τa (regDstAddr F _) B (regDelta F _), [], out⟩ :
          CatalyticOracleQueryMachine.Cfg TCSt catLen) = _
        rw [Fin.foldl_succ_last, hdst, hdel]; congr 1
        · dsimp only [afterAddReg_eq]; simp [hdEq, hphNot02, hnext]
        · change _ = aStep τa aa
          dsimp only [aStep]
          rw [hcond.1]
          simp only [↓reduceIte, hnext, ↓reduceDIte, hkeq]
          rfl
    · have hbf : (gfOf F n (ℓ' + 1 - 1) k aa &&
          decide (ℓ' + 1 < dOf F n ∨ k = outOf F n)) = false := by
        rw [Nat.add_sub_cancel, hgf_eq, hdEq, hoEq]
        cases hg : C.gateFn ⟨ℓ', hℓ'⟩ ⟨k, hk⟩ aa
        · rfl
        · simp only [Bool.true_and, decide_eq_false_iff_not]
          exact fun hor => hcond ⟨hg, hor⟩
      have hcond_false : ¬ (gfOf F n ℓ' k aa = true ∧ (ℓ' + 1 < dOf F n ∨ k = outOf F n)) := by
        rintro ⟨hg, hor⟩; rw [hgf_eq] at hg; rw [hdEq, hoEq] at hor; exact hcond ⟨hg, hor⟩
      have hstep5 : (tcMachine F).step ∅ input
          ⟨⟨stg, ob, n, ℓ' + 1, stk, ph, k, aa, 0, 5, 0, sV, 0, 0⟩, τa, [], out⟩ =
          ⟨⟨stg, ob, n, ℓ' + 1, stk, ph, k, aa + 1, 0, 5, 0, sV, 0, 0⟩, τa, [], out⟩ := by
        dsimp only [CatalyticOracleQueryMachine.step_eq]; dsimp only [tcMachine_init,
          tcMachine_halted,
          tcMachine_action, tcMachine_next]
        rcases hstg with rfl | rfl <;>
          simp [hmEq, haa, execCatOpSem_eq, hcond_false]
      have hStepEq : aStep τa aa = τa := by
        dsimp only [aStep]; split_ifs with hg hnext hro
        · exact absurd ⟨hg, Or.inl hnext⟩ hcond
        · exact absurd ⟨hg, Or.inr (congrArg Fin.val hro)⟩ hcond
        · rfl
        · rfl
      have hAll := iterate_compose_inv ⟨hstA0, hinvA0⟩ (iterate_one_inv hstep5 hGoodA)
      refine ⟨tA0 + 1, by nlinarith, ?_, hAll.2⟩
      rw [hAll.1, Fin.foldl_succ_last]; congr 1
      change τa = aStep τa aa; exact hStepEq.symm

private theorem tcFanPh (F : UniformTC1Family) (input : List Bool) {catLen : ℕ}
    (hcat : tcCatLen (F.circ input.length).depth (F.circ input.length).width
      (F.circ input.length).fanInBound ≤ catLen)
    (ℓ' : ℕ) (hℓ' : ℓ' < (F.circ input.length).depth) (stg : Fin 6) (hstg : stg = 2 ∨ stg = 4)
    (ob : Bool) (stk : ℕ) (hstkLe : stk ≤ 4 ^ (F.circ input.length).depth)
    (ph : Fin 5) (hph : ph = 1 ∨ ph = 3) (τin : Fin catLen → Bool) (out : List Bool) :
    let n := input.length; let C := F.circ n
    let W := C.width; let B := tcB C.fanInBound; let M := tcM C.fanInBound
    let st0 : TCSt := ⟨stg, ob, n, ℓ' + 1, stk, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    let effSgn := if ph = 1 then sgnOf F st0 else !(sgnOf F st0)
    tcRunsTo F input (W * (B + 2 + M * (B + 1 + 2 * B * (W + 1))) + 1)
      { st0 with phase := ph } τin
      ⟨stg, ob, n, ℓ', stk * 4 + ph.val, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
      (fanOutStep C ⟨ℓ', hℓ'⟩ effSgn τin) out := by
  intro n C W B M st0 effSgn
  let stPh : TCSt := { st0 with phase := ph }
  let d := C.depth
  have hL : ℓ' + 1 ≤ d := hℓ'
  have h2B : 2 ^ B = M := rfl
  have hwEq : wOf F n = W := rfl
  have hmEq : mOf F n = M := rfl
  have hph4 : ph ≠ 4 := by rcases hph with rfl | rfl <;> decide
  have hphNot02 : ¬ (ph = 0 ∨ ph = 2) := by rcases hph with rfl | rfl <;> decide
  let fanBodyR (t : Fin catLen → Bool) (r : Fin W) : Fin catLen → Bool :=
    let s := readReg t (sAddr W M B ℓ' r.val) B
    Fin.foldl M (fun t' a =>
      if C.gateFn ⟨ℓ', hℓ'⟩ r a.val then
        let tv := readReg t' (tAddr W M B ℓ' r.val ((a.val + M - s) % M)) B
        if hnext : ℓ' + 1 < d then
          Fin.foldl W (fun t'' j => addReg t'' (sAddr W M B (ℓ' + 1) j.val) B
            (addDelta effSgn M (C.wireWeight ⟨ℓ' + 1, hnext⟩ j r * tv))) t'
        else if r = C.outputGate then addReg t' 0 B (addDelta effSgn M tv) else t'
      else t') t
  have hLoopR : ∀ (k : ℕ) (hkLe : k ≤ W), ∃ t ≤ k * (B + 2 + M * (B + 1 + 2 * B * (W + 1))),
      ((tcMachine F).step ∅ input)^[t] ⟨stPh, τin, [], out⟩ =
        ⟨{ stPh with r := k },
          Fin.foldl k (fun t r => fanBodyR t ⟨r.val, by omega⟩) τin, [], out⟩ ∧
      (∀ t' < t, tcGood F n catLen (((tcMachine F).step ∅ input)^[t'] ⟨stPh, τin, [], out⟩)) := by
    intro k; induction k with
    | zero => intro _; exact ⟨0, Nat.zero_le _, rfl, fun _ h => by simp at h⟩
    | succ k ihk =>
      intro hkW; have hk : k < W := by omega
      obtain ⟨t0, ht0, hst0, hinv0⟩ := ihk hk.le
      set τk := Fin.foldl k (fun t r => fanBodyR t ⟨r.val, by omega⟩) τin
      have hGoodK : tcGood F n catLen ⟨{ stPh with r := k }, τk, [], out⟩ := by
        refine ⟨by rcases hstg with rfl | rfl <;> rfl,
          tcStBound F n _ le_rfl hL hstkLe hk.le (Nat.zero_le M) (Nat.zero_le W) (Nat.zero_le B)
            (Nat.zero_le M) (Nat.zero_le M) (Nat.zero_le M), ?_⟩
        dsimp only [tcMachine_action]; rcases hstg with rfl | rfl <;> simp [stPh, st0,
          CatOp.scanPos_eq]
      have hstep0 : (tcMachine F).step ∅ input ⟨{ stPh with r := k }, τk, [], out⟩ =
          ⟨{ stPh with r := k, micro := 1, bIdx := 0, sVal := 0 }, τk, [], out⟩ := by
        dsimp only [CatalyticOracleQueryMachine.step_eq]; dsimp only [tcMachine_init,
          tcMachine_halted,
          tcMachine_action, tcMachine_next]
        rcases hstg with rfl | rfl <;> simp [stPh, st0, hph4, hwEq, hk, execCatOpSem_eq]
      have hRS := tcReadS F input hcat stg hstg ob (ℓ' + 1) stk ph k 0 0 0 0 τk out (by omega) hL
        hstkLe hk (Nat.zero_le M) (Nat.zero_le W) (Nat.zero_le M) (Nat.zero_le M)
      simp only [Nat.add_sub_cancel, hphNot02, ↓reduceIte] at hRS
      set sV := readReg τk (sAddr W M B ℓ' k) B
      have hsVlt : sV < M := by simpa [sV, h2B] using readReg_lt τk _ B
      obtain ⟨tA, htA, hstA, hinvA⟩ :=
        tcFanA F input hcat ℓ' hℓ' stg hstg ob stk hstkLe ph hph k hk τk out
      have hGoodM : tcGood F n catLen
          ⟨⟨stg, ob, n, ℓ' + 1, stk, ph, k, M, 0, 5, 0, sV, 0, 0⟩,
            fanBodyR τk ⟨k, hk⟩, [], out⟩ := by
        refine ⟨by rcases hstg with rfl | rfl <;> rfl,
          tcStBound F n _ le_rfl hL hstkLe hk.le le_rfl (Nat.zero_le W) (Nat.zero_le B)
            hsVlt.le (Nat.zero_le M) (Nat.zero_le M), ?_⟩
        dsimp only [tcMachine_action]; rcases hstg with rfl | rfl <;> simp [CatOp.scanPos_eq]
      have hExitA : (tcMachine F).step ∅ input
          ⟨⟨stg, ob, n, ℓ' + 1, stk, ph, k, M, 0, 5, 0, sV, 0, 0⟩,
            fanBodyR τk ⟨k, hk⟩, [], out⟩ =
          ⟨{ stPh with r := k + 1 }, fanBodyR τk ⟨k, hk⟩, [], out⟩ := by
        dsimp only [CatalyticOracleQueryMachine.step_eq]; dsimp only [tcMachine_init,
          tcMachine_halted,
          tcMachine_action, tcMachine_next]
        rcases hstg with rfl | rfl <;> simp [stPh, st0, hmEq, execCatOpSem_eq]
      have hAll := iterate_compose_inv ⟨hst0, hinv0⟩ (iterate_compose_inv
        (iterate_compose_inv (iterate_compose_inv (iterate_one_inv hstep0 hGoodK) hRS)
          ⟨hstA, hinvA⟩) (iterate_one_inv hExitA hGoodM))
      refine ⟨t0 + (1 + B + tA + 1), by nlinarith, ?_, hAll.2⟩
      rw [hAll.1, Fin.foldl_succ_last]; rfl
  obtain ⟨tW, htW, hstW, hinvW⟩ := hLoopR W le_rfl
  set τW := Fin.foldl W (fun t r => fanBodyR t ⟨r.val, r.isLt⟩) τin
  have hGoodW : tcGood F n catLen ⟨{ stPh with r := W }, τW, [], out⟩ := by
    refine ⟨by rcases hstg with rfl | rfl <;> rfl,
      tcStBound F n _ le_rfl hL hstkLe le_rfl (Nat.zero_le M) (Nat.zero_le W) (Nat.zero_le B)
        (Nat.zero_le M) (Nat.zero_le M) (Nat.zero_le M), ?_⟩
    dsimp only [tcMachine_action]; rcases hstg with rfl | rfl <;> simp [stPh, st0, CatOp.scanPos_eq]
  have hPush : (tcMachine F).step ∅ input ⟨{ stPh with r := W }, τW, [], out⟩ =
      ⟨⟨stg, ob, n, ℓ', stk * 4 + ph.val, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, τW, [], out⟩ := by
    dsimp only [CatalyticOracleQueryMachine.step_eq]; dsimp only [tcMachine_init, tcMachine_halted,
      tcMachine_action, tcMachine_next]
    rcases hstg with rfl | rfl <;> simp [stPh, st0, hph4, hwEq, pushCall_eq, execCatOpSem_eq]
  have hTot := iterate_compose_inv ⟨hstW, hinvW⟩ (iterate_one_inv hPush hGoodW)
  exact ⟨tW + 1, by omega, hTot.1, hTot.2⟩

private theorem tcBaseLayer (F : UniformTC1Family) (input : List Bool) {catLen : ℕ}
    (hcat : tcCatLen (F.circ input.length).depth (F.circ input.length).width
      (F.circ input.length).fanInBound ≤ catLen)
    (stg : Fin 6) (hstg : stg = 2 ∨ stg = 4) (ob : Bool) (stk : ℕ)
    (hstk : stk < 4 ^ (F.circ input.length).depth) (τcur : Fin catLen → Bool) (out : List Bool) :
    let n := input.length; let C := F.circ n
    let W := C.width; let B := tcB C.fanInBound; let M := tcM C.fanInBound
    let x : Fin n → Bool := fun i => input[i.val]
    let stepUnit := (W + 1) * (M + 1) * (W + 1) * (8 * B + 20) + 40
    let st0 : TCSt := ⟨stg, ob, n, 0, stk, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    tcRunsTo F input (3 * stepUnit) st0 τcur (popOrExit F st0)
      (addLayerSpec C x 0 (sgnOf F st0) τcur) out := by
  intro n C W B M x stepUnit st0
  let d := C.depth
  let sgn := sgnOf F st0
  change tcCatLen d W C.fanInBound ≤ catLen at hcat
  have hdEq : dOf F n = d := rfl
  have hwEq : wOf F n = W := rfl
  have hbEq : bOf F n = B := rfl
  have hmEq : mOf F n = M := rfl
  have hoEq : outOf F n = C.outputGate.val := rfl
  have hMpos : 0 < M := tcM_pos C.fanInBound
  have h2B : 2 ^ B = M := rfl
  have hWpos : 0 < W := C.outputGate.pos
  have hstkLe : stk ≤ 4 ^ d := le_of_lt hstk
  have houtValid : 0 + B ≤ catLen := tc_outValid hcat
  have hFoldComm : ∀ (m : ℕ) (addr d2 : Fin m → ℕ) (b0 d0 : ℕ) (τ0 : Fin catLen → Bool),
      (∀ j : Fin m, addr j + B ≤ b0 ∨ b0 + B ≤ addr j) →
      Fin.foldl m (fun t j => addReg t (addr j) B (d2 j)) (addReg τ0 b0 B d0) =
      addReg (Fin.foldl m (fun t j => addReg t (addr j) B (d2 j)) τ0) b0 B d0 := by
    intro m; induction m with
    | zero => intro _ _ _ _ _ _; rfl
    | succ m ih =>
      intro addr d2 b0 d0 τ0 hdisj
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last,
        ih (fun j => addr j.castSucc) (fun j => d2 j.castSucc) b0 d0 τ0
          (fun j => hdisj j.castSucc),
        addReg_comm_disjoint _ (hdisj (Fin.last m)).symm]
  have hFoldAdd : ∀ (m : ℕ) (addr d1 d2 : Fin m → ℕ) (τ0 : Fin catLen → Bool),
      (∀ j, addr j + B ≤ catLen) →
      (∀ i j, i ≠ j → addr i + B ≤ addr j ∨ addr j + B ≤ addr i) →
      Fin.foldl m (fun t j => addReg t (addr j) B (d2 j))
        (Fin.foldl m (fun t j => addReg t (addr j) B (d1 j)) τ0) =
      Fin.foldl m (fun t j => addReg t (addr j) B (d1 j + d2 j)) τ0 := by
    intro m; induction m with
    | zero => intro _ _ _ _ _ _; rfl
    | succ m ih =>
      intro addr d1 d2 τ0 hval hdisj
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last, Fin.foldl_succ_last,
        hFoldComm m (fun j => addr j.castSucc) (fun j => d2 j.castSucc)
          (addr (Fin.last m)) (d1 (Fin.last m)) _
          (fun j => hdisj j.castSucc (Fin.last m) (Fin.castSucc_ne_last j)),
        addReg_addReg _ (hval (Fin.last m)),
        ih (fun j => addr j.castSucc) (fun j => d1 j.castSucc) (fun j => d2 j.castSucc) τ0
          (fun j => hval j.castSucc)
          (fun i j hij => hdisj i.castSucc j.castSucc (fun h => hij (Fin.castSucc_inj.mp h)))]
  have hFoldMod : ∀ (m : ℕ) (addr d1 d2 : Fin m → ℕ) (τ0 : Fin catLen → Bool),
      (∀ j, d1 j % M = d2 j % M) →
      Fin.foldl m (fun t j => addReg t (addr j) B (d1 j)) τ0 =
      Fin.foldl m (fun t j => addReg t (addr j) B (d2 j)) τ0 := by
    intro m; induction m with
    | zero => intro _ _ _ _ _; rfl
    | succ m ih =>
      intro addr d1 d2 τ0 hm
      rw [Fin.foldl_succ_last, Fin.foldl_succ_last, ih _ _ _ _ (fun j => hm j.castSucc),
        addReg_eq_of_mod_eq _ _ _ (by simpa [h2B] using hm (Fin.last m))]
  have hFoldZero : ∀ (m : ℕ) (addr : Fin m → ℕ) (τ0 : Fin catLen → Bool),
      (∀ j, addr j + B ≤ catLen) → Fin.foldl m (fun t j => addReg t (addr j) B 0) τ0 = τ0 := by
    intro m; induction m with
    | zero => intro _ _ _; rfl
    | succ m ih =>
      intro addr τ0 hval
      rw [Fin.foldl_succ_last, ih _ _ (fun j => hval j.castSucc),
        addReg_zero _ (hval (Fin.last m))]
  by_cases hd0 : d = 0
  · have hpop_eq : popOrExit F ⟨stg, ob, n, 0, stk, 0, 0, 0, 0, 4, B - 1, 0, 0,
        (readReg τcur 0 B + addDelta sgn M 1) % M⟩ = popOrExit F st0 := rfl
    have hst0_eq : regDstAddr F ⟨stg, ob, n, 0, stk, 0, 0, 0, 0, 3, 0, 0, 0, 0⟩ = 0 := by
      simp [regDstAddr_eq, hdEq, hd0]
    have hdel0_eq : regDelta F ⟨stg, ob, n, 0, stk, 0, 0, 0, 0, 3, 0, 0, 0, 0⟩ =
        addDelta sgn M 1 := by simp [regDelta_eq, hdEq, hd0, hmEq, sgn, sgnOf_eq, st0]
    have hGood0 : tcGood F n catLen ⟨st0, τcur, [], out⟩ := by
      refine ⟨by rcases hstg with rfl | rfl <;> rfl,
        tcStBound F n st0 le_rfl (Nat.zero_le d) hstkLe (Nat.zero_le W) (Nat.zero_le M)
          (Nat.zero_le W) (Nat.zero_le B) (Nat.zero_le M) (Nat.zero_le M) (Nat.zero_le M), ?_⟩
      dsimp only [tcMachine_action]
      rcases hstg with rfl | rfl <;>
        (simp only [st0, hdEq, hd0, hoEq, CatOp.scanPos_eq, Fin.reduceEq, ↓reduceIte]
         exact le_trans C.outputGate.isLt.le (le_trans (le_max_right n _) (le_max_left _ catLen)))
    have hCd0 : C.depth = 0 := hd0
    by_cases hval : C.eval x = true
    · have hout_lt : C.outputGate.val < n := by
        by_contra hge
        simp [LayeredThresholdCircuit.eval_eq, hCd0, LayeredThresholdCircuit.layerVal_zero,
          hge] at hval
      have hbit : input[C.outputGate.val]? = some true := by
        rw [List.getElem?_eq_getElem hout_lt]
        simpa [LayeredThresholdCircuit.eval_eq, hCd0, LayeredThresholdCircuit.layerVal_zero,
          hout_lt, x]
          using hval
      have hstep1 : (tcMachine F).step ∅ input ⟨st0, τcur, [], out⟩ =
          ⟨⟨stg, ob, n, 0, stk, 0, 0, 0, 0, 3, 0, 0, 0, 0⟩, τcur, [], out⟩ := by
        dsimp only [CatalyticOracleQueryMachine.step_eq]; dsimp only [tcMachine_init,
          tcMachine_halted,
          tcMachine_action, tcMachine_next]
        rcases hstg with rfl | rfl <;> simp [st0, hdEq, hd0, hoEq, execCatOpSem_eq, hbit]
      have h2B := tcAddRegMicro (catLen := catLen) F input stg hstg ob 0 stk 0 0 0 0 0 0 τcur out
        (Nat.zero_le d) hstkLe (Nat.zero_le W) (Nat.zero_le M) (Nat.zero_le W) (Nat.zero_le M)
        (Nat.zero_le M) (by change regDstAddr F _ + B ≤ catLen; rw [hst0_eq]; exact houtValid)
      have hcomp := iterate_compose_inv (iterate_one_inv hstep1 hGood0) h2B
      have hstepPos : 1 + 2 * B ≤ 3 * stepUnit := by
        have h1 : 1 ≤ (W + 1) * (M + 1) * (W + 1) :=
          Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (Nat.succ_pos _)
        have h2 : 8 * B + 20 ≤ (W + 1) * (M + 1) * (W + 1) * (8 * B + 20) :=
          Nat.le_mul_of_pos_left _ h1
        dsimp only [stepUnit]; omega
      refine ⟨1 + 2 * B, hstepPos, ?_, hcomp.2⟩
      dsimp only [tcStepConfig]; rw [hcomp.1]
      change (⟨afterAddReg F ⟨stg, ob, n, 0, stk, 0, 0, 0, 0, 4, B - 1, 0, 0, _⟩,
        addReg τcur (regDstAddr F _) B (regDelta F _), [], out⟩ :
        CatalyticOracleQueryMachine.Cfg TCSt catLen) = _
      rw [hst0_eq, hdel0_eq]
      simp only [afterAddReg_eq, hdEq, hd0, ↓reduceIte, addLayerSpec_eq, hCd0, lt_self_iff_false,
        ↓reduceDIte, hval, Bool.toNat_true]
      rfl
    · have hbit : input[C.outputGate.val]? ≠ some true := by
        intro heq
        by_cases hout_lt : C.outputGate.val < n
        · rw [List.getElem?_eq_getElem hout_lt] at heq
          exact hval (by simp [LayeredThresholdCircuit.eval_eq, hCd0,
            LayeredThresholdCircuit.layerVal_zero, hout_lt, x, Option.some.inj heq])
        · rw [List.getElem?_eq_none (not_lt.mp hout_lt)] at heq; cases heq
      have hstep1 : (tcMachine F).step ∅ input ⟨st0, τcur, [], out⟩ =
          ⟨popOrExit F st0, τcur, [], out⟩ := by
        dsimp only [CatalyticOracleQueryMachine.step_eq]; dsimp only [tcMachine_init,
          tcMachine_halted,
          tcMachine_action, tcMachine_next]
        rcases hstg with rfl | rfl <;> simp [st0, hdEq, hd0, hoEq, execCatOpSem_eq, hbit]
      have hvalF : C.eval x = false := Bool.eq_false_iff.mpr hval
      have hspec : addLayerSpec C x 0 sgn τcur = τcur := by
        dsimp only [addLayerSpec_eq]
        simp only [hCd0, lt_self_iff_false, ↓reduceDIte, hvalF, Bool.toNat_false]
        have hz : addDelta sgn M 0 = 0 := by cases sgn <;> simp [addDelta_eq]
        rw [hz, addReg_zero τcur houtValid]
      refine ⟨1, by dsimp only [stepUnit]; omega, ?_, (iterate_one_inv hstep1 hGood0).2⟩
      dsimp only [tcStepConfig]; rw [Function.iterate_one, hstep1, hspec]
  · have hdpos : 0 < d := by omega
    have hs0Valid : ∀ j : Fin W, sAddr W M B 0 j.val + B ≤ catLen := fun j =>
      (sAddr_add_le hdpos j.isLt).trans hcat
    have hs0Disj : ∀ i j : Fin W, i ≠ j →
        sAddr W M B 0 i.val + B ≤ sAddr W M B 0 j.val ∨
        sAddr W M B 0 j.val + B ≤ sAddr W M B 0 i.val := fun i j hne => by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · left; dsimp only [sAddr_eq]
        have h1 : 1 + (0 * W + i.val) * (M + 1) + 1 ≤ 1 + (0 * W + j.val) * (M + 1) := by nlinarith
        calc B * (1 + (0 * W + i.val) * (M + 1)) + B
            = B * (1 + (0 * W + i.val) * (M + 1) + 1) := by ring
          _ ≤ B * (1 + (0 * W + j.val) * (M + 1)) := Nat.mul_le_mul_left _ h1
      · right; dsimp only [sAddr_eq]
        have h1 : 1 + (0 * W + j.val) * (M + 1) + 1 ≤ 1 + (0 * W + i.val) * (M + 1) := by nlinarith
        calc B * (1 + (0 * W + j.val) * (M + 1)) + B
            = B * (1 + (0 * W + j.val) * (M + 1) + 1) := by ring
          _ ≤ B * (1 + (0 * W + i.val) * (M + 1)) := Nat.mul_le_mul_left _ h1
    let partSum (k : ℕ) (j : Fin W) : ℕ := ∑ i : Fin W,
      if i.val < k then C.wireWeight ⟨0, hdpos⟩ j i * (C.layerVal x 0 i).toNat else 0
    let partTape (k : ℕ) : Fin catLen → Bool := Fin.foldl W
      (fun t j => addReg t (sAddr W M B 0 j.val) B (addDelta sgn M (partSum k j))) τcur
    have hLoopR : ∀ k ≤ W, ∃ t ≤ k * (1 + W * (2 * B)),
        ((tcMachine F).step ∅ input)^[t] ⟨st0, τcur, [], out⟩ =
          ⟨{ st0 with r := k }, partTape k, [], out⟩ ∧
        (∀ t' < t, tcGood F n catLen (((tcMachine F).step ∅ input)^[t'] ⟨st0, τcur, [], out⟩)) := by
      intro k; induction k with
      | zero =>
        intro _
        refine ⟨0, Nat.zero_le _, ?_, fun _ h => by simp at h⟩
        have hp0 : partTape 0 = τcur := by
          have hz : ∀ j : Fin W, addDelta sgn M (partSum 0 j) = 0 := fun j => by
            simp only [partSum, Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero]
            cases sgn <;> simp [addDelta_eq]
          simpa [partTape, hz] using hFoldZero W (fun j => sAddr W M B 0 j.val) τcur hs0Valid
        simp [st0, hp0]
      | succ k ih =>
        intro hkW; have hk : k < W := by omega
        obtain ⟨t0, ht0, hst0, hinv0⟩ := ih hk.le
        have hGoodK : tcGood F n catLen ⟨{ st0 with r := k }, partTape k, [], out⟩ := by
          refine ⟨by rcases hstg with rfl | rfl <;> rfl,
            tcStBound F n _ le_rfl (Nat.zero_le d) hstkLe hk.le (Nat.zero_le M) (Nat.zero_le W)
              (Nat.zero_le B) (Nat.zero_le M) (Nat.zero_le M) (Nat.zero_le M), ?_⟩
          dsimp only [tcMachine_action]
          have hkw : k < wOf F n := hk
          rcases hstg with rfl | rfl <;>
            (simp only [st0, hdEq, hd0, hkw, CatOp.scanPos_eq, Fin.reduceEq, ↓reduceIte]
             exact le_trans hk.le (le_trans (le_max_right n _) (le_max_left _ catLen)))
        have hPS : ∀ j : Fin W, partSum (k + 1) j = partSum k j +
            C.wireWeight ⟨0, hdpos⟩ j ⟨k, hk⟩ * (C.layerVal x 0 ⟨k, hk⟩).toNat := by
          intro j; unfold partSum
          have hsing : ∀ i : Fin W,
              (if i.val < k + 1 then C.wireWeight ⟨0, hdpos⟩ j i * (C.layerVal x 0 i).toNat
                else 0) =
              (if i.val < k then C.wireWeight ⟨0, hdpos⟩ j i * (C.layerVal x 0 i).toNat else 0) +
              (if i = ⟨k, hk⟩ then C.wireWeight ⟨0, hdpos⟩ j ⟨k, hk⟩ *
                (C.layerVal x 0 ⟨k, hk⟩).toNat else 0) := by
            intro i
            by_cases h1 : i.val < k
            · have hne : i ≠ ⟨k, hk⟩ := fun h => by subst h; dsimp only at h1; omega
              simp [h1, show i.val < k + 1 by omega, hne]
            · by_cases h2 : i = ⟨k, hk⟩
              · subst h2; simp
              · have hgt : ¬ (i.val < k + 1) := fun hlt => h2 (Fin.ext (by dsimp only; omega))
                simp [h1, h2, hgt]
          simp_rw [hsing]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
        by_cases hbit : input[k]? = some true
        · have hkn : k < n := by
            by_contra hge; rw [List.getElem?_eq_none (not_lt.mp hge)] at hbit; cases hbit
          have hlv : C.layerVal x 0 ⟨k, hk⟩ = true := by
            rw [List.getElem?_eq_getElem hkn] at hbit
            simp [LayeredThresholdCircuit.layerVal_zero, hkn, x, Option.some.inj hbit]
          have hstep1 : (tcMachine F).step ∅ input ⟨{ st0 with r := k }, partTape k, [], out⟩ =
              ⟨⟨stg, ob, n, 0, stk, 0, k, 0, 0, 3, 0, 0, 0, 0⟩, partTape k, [], out⟩ := by
            dsimp only [CatalyticOracleQueryMachine.step_eq]; dsimp only [tcMachine_init,
              tcMachine_halted,
              tcMachine_action, tcMachine_next]
            rcases hstg with rfl | rfl <;> simp [st0, hdEq, hd0, hwEq, hk, execCatOpSem_eq, hbit]
          have hLoopJ : ∀ (jj : ℕ) (hjjLe : jj ≤ W),
              ((tcMachine F).step ∅ input)^[jj * (2 * B)]
                ⟨⟨stg, ob, n, 0, stk, 0, k, 0, 0, 3, 0, 0, 0, 0⟩, partTape k, [], out⟩ =
                ⟨if jj < W then ⟨stg, ob, n, 0, stk, 0, k, 0, jj, 3, 0, 0, 0, 0⟩
                 else { st0 with r := k + 1 },
                 Fin.foldl jj (fun t j => addReg t (sAddr W M B 0 j.val) B
                   (addDelta sgn M (C.wireWeight ⟨0, hdpos⟩ ⟨j.val, by omega⟩ ⟨k, hk⟩)))
                   (partTape k), [], out⟩ ∧
              (∀ t' < jj * (2 * B), tcGood F n catLen (((tcMachine F).step ∅ input)^[t']
                ⟨⟨stg, ob, n, 0, stk, 0, k, 0, 0, 3, 0, 0, 0, 0⟩, partTape k, [], out⟩)) := by
            intro jj; induction jj with
            | zero => intro _; exact ⟨by simp [hWpos], fun _ h => by simp at h⟩
            | succ jj ihj =>
              intro hjjW; have hjj : jj < W := by omega
              have hprev := ihj hjj.le; simp only [hjj, ↓reduceIte] at hprev
              set τj := Fin.foldl jj (fun t j => addReg t (sAddr W M B 0 j.val) B
                (addDelta sgn M (C.wireWeight ⟨0, hdpos⟩ ⟨j.val, by omega⟩ ⟨k, hk⟩))) (partTape k)
              have hdst : regDstAddr F ⟨stg, ob, n, 0, stk, 0, k, 0, jj, 3, 0, 0, 0, 0⟩ =
                  sAddr W M B 0 jj := by simp [regDstAddr_eq, hdEq, hd0, hwEq, hbEq, hmEq]
              have hdel : regDelta F ⟨stg, ob, n, 0, stk, 0, k, 0, jj, 3, 0, 0, 0, 0⟩ =
                  addDelta sgn M (C.wireWeight ⟨0, hdpos⟩ ⟨jj, hjj⟩ ⟨k, hk⟩) := by
                have hww : wwOf F n 0 jj k = C.wireWeight ⟨0, hdpos⟩ ⟨jj, hjj⟩ ⟨k, hk⟩ := by
                  dsimp only [wwOf_eq]
                  have h1 : 0 < dOf F n := hdpos
                  have h2 : jj < wOf F n := hjj
                  have h3 : k < wOf F n := hk
                  simp only [h1, h2, h3, and_self, ↓reduceDIte]; rfl
                simp [regDelta_eq, hdEq, hd0, hmEq, hww, sgn, sgnOf_eq, st0]
              have h2B := tcAddRegMicro (catLen := catLen) F input stg hstg ob 0 stk 0 k 0 jj 0 0
                τj out (Nat.zero_le d) hstkLe hk.le (Nat.zero_le M) hjj.le (Nat.zero_le M)
                (Nat.zero_le M) (by
                  change regDstAddr F _ + B ≤ catLen
                  rw [hdst]; exact hs0Valid ⟨jj, hjj⟩)
              have hcomp := iterate_compose_inv hprev h2B
              rw [show jj * (2 * B) + 2 * B = (jj + 1) * (2 * B) by ring] at hcomp
              refine ⟨?_, hcomp.2⟩
              rw [hcomp.1]
              change (⟨afterAddReg F ⟨stg, ob, n, 0, stk, 0, k, 0, jj, 4, B - 1, 0, 0, _⟩,
                addReg τj (regDstAddr F _) B (regDelta F _), [], out⟩ :
                CatalyticOracleQueryMachine.Cfg TCSt catLen) = _
              rw [Fin.foldl_succ_last, hdst, hdel]; congr 1
              dsimp only [afterAddReg_eq]
              by_cases hjn : jj + 1 < W <;> simp [hdEq, hd0, hwEq, hjn, st0]
          have hJW := hLoopJ W le_rfl; simp only [lt_self_iff_false, ↓reduceIte] at hJW
          have hTot := iterate_compose_inv ⟨hst0, hinv0⟩
            (iterate_compose_inv (iterate_one_inv hstep1 hGoodK) hJW)
          have hTapeEq : Fin.foldl W (fun t j => addReg t (sAddr W M B 0 j.val) B
              (addDelta sgn M (C.wireWeight ⟨0, hdpos⟩ ⟨j.val, j.isLt⟩ ⟨k, hk⟩)))
              (partTape k) = partTape (k + 1) := by
            dsimp only [partTape]
            rw [hFoldAdd W (fun j => sAddr W M B 0 j.val) _ _ τcur hs0Valid hs0Disj]
            exact hFoldMod W _ _ _ τcur fun j => by
              rw [addDelta_mod sgn hMpos, hPS j, hlv, Bool.toNat_true, mul_one]
          refine ⟨t0 + (1 + W * (2 * B)), by nlinarith, ?_, hTot.2⟩
          rw [hTot.1, hTapeEq]
        · have hlv : C.layerVal x 0 ⟨k, hk⟩ = false := by
            dsimp only [LayeredThresholdCircuit.layerVal_zero]
            split_ifs with hkn
            · cases hv : input[k] with
              | false => dsimp only [x]; exact hv
              | true => exfalso; apply hbit; rw [List.getElem?_eq_getElem hkn, hv]
            · rfl
          have hstep1 : (tcMachine F).step ∅ input ⟨{ st0 with r := k }, partTape k, [], out⟩ =
              ⟨{ st0 with r := k + 1 }, partTape k, [], out⟩ := by
            dsimp only [CatalyticOracleQueryMachine.step_eq]; dsimp only [tcMachine_init,
              tcMachine_halted,
              tcMachine_action, tcMachine_next]
            rcases hstg with rfl | rfl <;> simp [st0, hdEq, hd0, hwEq, hk, execCatOpSem_eq, hbit]
          have hTapeEq : partTape k = partTape (k + 1) := by
            dsimp only [partTape]; congr 1; funext t j
            rw [hPS j, hlv, Bool.toNat_false, mul_zero, add_zero]
          have hTot := iterate_compose_inv ⟨hst0, hinv0⟩ (iterate_one_inv hstep1 hGoodK)
          refine ⟨t0 + 1, by nlinarith, ?_, hTot.2⟩
          rw [hTot.1, hTapeEq]
    obtain ⟨tW, htW, hstW, hinvW⟩ := hLoopR W le_rfl
    have hGoodW : tcGood F n catLen ⟨{ st0 with r := W }, partTape W, [], out⟩ := by
      refine ⟨by rcases hstg with rfl | rfl <;> rfl,
        tcStBound F n _ le_rfl (Nat.zero_le d) hstkLe le_rfl (Nat.zero_le M) (Nat.zero_le W)
          (Nat.zero_le B) (Nat.zero_le M) (Nat.zero_le M) (Nat.zero_le M), ?_⟩
      dsimp only [tcMachine_action]; rcases hstg with rfl | rfl <;> simp [st0, hdEq, hd0, hwEq,
        CatOp.scanPos_eq]
    have hExit0 : (tcMachine F).step ∅ input ⟨{ st0 with r := W }, partTape W, [], out⟩ =
        ⟨popOrExit F st0, partTape W, [], out⟩ := by
      dsimp only [CatalyticOracleQueryMachine.step_eq]; dsimp only [tcMachine_init,
        tcMachine_halted,
        tcMachine_action, tcMachine_next]
      rcases hstg with rfl | rfl <;>
        (simp only [st0, hdEq, hd0, hwEq, execCatOpSem_eq, ↓reduceIte, lt_self_iff_false,
          show (2 : Fin 6) ≠ 0 by decide, show (2 : Fin 6) ≠ 1 by decide,
          show (2 : Fin 6) ≠ 3 by decide, show (2 : Fin 6) ≠ 5 by decide,
          show (4 : Fin 6) ≠ 0 by decide, show (4 : Fin 6) ≠ 1 by decide,
          show (4 : Fin 6) ≠ 3 by decide, show (4 : Fin 6) ≠ 5 by decide];
         rfl)
    have hFinalTape : partTape W = addLayerSpec C x 0 sgn τcur := by
      dsimp only [addLayerSpec_eq]; rw [dite_eq_left hdpos]
      dsimp only [partTape, partSum]; congr 1; funext t j; congr 2
      dsimp only [LayeredThresholdCircuit.gateSum_eq]
      exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]
    have hTot := iterate_compose_inv ⟨hstW, hinvW⟩ (iterate_one_inv hExit0 hGoodW)
    have hBoundW : tW + 1 ≤ 3 * stepUnit := by
      have h1 : 1 + W * (2 * B) ≤ (W + 1) * (8 * B + 20) := by
        calc 1 + W * (2 * B) ≤ (W + 1) * 20 + (W + 1) * (8 * B) := by
              have ha : 1 ≤ (W + 1) * 20 := by omega
              have hb : W * (2 * B) ≤ (W + 1) * (8 * B) :=
                Nat.mul_le_mul (Nat.le_succ W) (by omega)
              omega
          _ = (W + 1) * (8 * B + 20) := by ring
      have h2 : W * (1 + W * (2 * B)) ≤ (W + 1) * (M + 1) * (W + 1) * (8 * B + 20) := by
        calc W * (1 + W * (2 * B)) ≤ (W + 1) * ((W + 1) * (8 * B + 20)) :=
              Nat.mul_le_mul (Nat.le_succ W) h1
          _ ≤ (W + 1) * (M + 1) * ((W + 1) * (8 * B + 20)) :=
              Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos M))
          _ = (W + 1) * (M + 1) * (W + 1) * (8 * B + 20) := by ring
      dsimp only [stepUnit]; omega
    refine ⟨tW + 1, hBoundW, ?_, hTot.2⟩
    dsimp only [tcStepConfig]; rw [hTot.1, hFinalTape]

private theorem tcMachine_simulates (F : UniformTC1Family) (input : List Bool) {catLen : ℕ}
    (hcat : tcCatLen (dOf F input.length) (wOf F input.length) (fOf F input.length) ≤ catLen)
    (τ : Fin catLen → Bool) :
    let n := input.length
    let C := F.circ n
    let d := C.depth
    let W := C.width
    let B := tcB C.fanInBound
    let M := tcM C.fanInBound
    let x : Fin n → Bool := fun i => input[i.val]
    let stepUnit := (W + 1) * (M + 1) * (W + 1) * (8 * B + 20) + 40
    ∃ T ≤ n + 10 + 2 * 4 ^ (d + 1) * stepUnit,
      let fin := (tcMachine F).run ∅ input τ T
      (tcMachine F).halted fin.state = true ∧
      (∀ j < T, (tcMachine F).halted ((tcMachine F).run ∅ input τ j).state = false) ∧
      fin.output = [C.eval x] ∧
      fin.catTape = τ ∧
      (∀ j ≤ T, (encTCSt ((tcMachine F).run ∅ input τ j).state).length ≤
        30 * (Nat.log2 (n + d + W + M + 4 ^ d + 1) + 1) + 80) ∧
      (∀ j < T, ((tcMachine F).action ((tcMachine F).run ∅ input τ j).state).scanPos ≤
        max (max n W) catLen) := by
  intro n C d W B M x stepUnit
  change tcCatLen d W C.fanInBound ≤ catLen at hcat
  have hdEq : dOf F n = d := rfl
  have hB2 : 2 ≤ B := tcB_ge_two C.fanInBound
  have hMpos : 0 < M := tcM_pos C.fanInBound
  have h2B : 2 ^ B = M := rfl
  have houtValid : 0 + B ≤ catLen := tc_outValid hcat
  -- Main induction on layer `ℓ ≤ d`: executing `AddLayer(ℓ, sgn)` reaches `popOrExit`.
  have hAddLayer : ∀ ℓ ≤ d, ∀ (stg : Fin 6) (hstg : stg = 2 ∨ stg = 4) (ob : Bool)
      (stk : ℕ) (hstk : stk < 4 ^ (d - ℓ)) (τcur : Fin catLen → Bool) (out : List Bool),
      let st0 : TCSt := ⟨stg, ob, n, ℓ, stk, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
      let sgn := sgnOf F st0
      ∃ t ≤ (4 ^ (ℓ + 1) - 1) * stepUnit,
        ((tcMachine F).step ∅ input)^[t] ⟨st0, τcur, [], out⟩ =
          ⟨popOrExit F st0, addLayerSpec C x ℓ sgn τcur, [], out⟩ ∧
        (∀ t' < t, tcGood F n catLen (((tcMachine F).step ∅ input)^[t'] ⟨st0, τcur, [], out⟩)) := by
    intro ℓ; induction ℓ with
    | zero =>
      intro _ stg hstg ob stk hstk τcur out st0 sgn
      exact tcBaseLayer F input hcat stg hstg ob stk (by simpa using hstk) τcur out
    | succ ℓ' ih =>
      intro hL stg hstg ob stk hstk τcur out st0 sgn
      have hℓ' : ℓ' < d := by omega
      have hstkLe : stk ≤ 4 ^ d := by
        have h1 : 4 ^ (d - (ℓ' + 1)) ≤ 4 ^ d := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hstkChild : ∀ q < 4, stk * 4 + q < 4 ^ (d - ℓ') := fun q hq => by
        have heq : 4 ^ (d - ℓ') = 4 ^ (d - (ℓ' + 1)) * 4 := by
          rw [show d - ℓ' = (d - (ℓ' + 1)) + 1 by omega, pow_succ]
        omega
      let stPh (ph : Fin 5) : TCSt := { st0 with phase := ph }
      have hChild : ∀ (q : ℕ) (hq : q < 4) (τin : Fin catLen → Bool),
          ∃ t ≤ (4 ^ (ℓ' + 1) - 1) * stepUnit,
            ((tcMachine F).step ∅ input)^[t]
              ⟨⟨stg, ob, n, ℓ', stk * 4 + q, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, τin, [], out⟩ =
            ⟨stPh ⟨q + 1, by omega⟩, addLayerSpec C x ℓ' (decide (q % 2 = 0)) τin, [], out⟩ ∧
            (∀ t' < t, tcGood F n catLen (((tcMachine F).step ∅ input)^[t']
              ⟨⟨stg, ob, n, ℓ', stk * 4 + q, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, τin, [], out⟩)) := by
        intro q hq τin
        obtain ⟨tc, htc, hstc, hinvc⟩ :=
          ih hℓ'.le stg hstg ob (stk * 4 + q) (hstkChild q hq) τin out
        have hneD : ℓ' ≠ d := by omega
        have hmod4 : (stk * 4 + q) % 4 = q := by omega
        have hdiv4 : (stk * 4 + q) / 4 = stk := by omega
        have hsgnC : sgnOf F ⟨stg, ob, n, ℓ', stk * 4 + q, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ =
            decide (q % 2 = 0) := by simp [sgnOf_eq, hdEq, hneD, hmod4]
        have hpopC : popOrExit F ⟨stg, ob, n, ℓ', stk * 4 + q, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ =
            stPh ⟨q + 1, by omega⟩ := by
          dsimp only [popOrExit_eq]; simp only [hdEq, hneD, ↓reduceIte, hmod4, hdiv4]
          congr 1; ext; dsimp only; exact Nat.mod_eq_of_lt (by omega)
        rw [hsgnC, hpopC] at hstc
        exact ⟨tc, htc, hstc, hinvc⟩
      let τ1 := shiftTableStep C ℓ' 1 τcur
      let τ2 := addLayerSpec C x ℓ' true τ1
      let τ3 := fanOutStep C ⟨ℓ', hℓ'⟩ sgn τ2
      let τ4 := addLayerSpec C x ℓ' false τ3
      let τ5 := shiftTableStep C ℓ' (M - 1) τ4
      let τ6 := addLayerSpec C x ℓ' true τ5
      let τ7 := fanOutStep C ⟨ℓ', hℓ'⟩ (!sgn) τ6
      let τ8 := addLayerSpec C x ℓ' false τ7
      obtain ⟨t1, ht1, h1, hi1⟩ :=
        tcShiftPh F input hcat ℓ' hℓ' stg hstg ob stk hstkLe 0 (Or.inl rfl) τcur out
      obtain ⟨t2, ht2, h2, hi2⟩ := hChild 0 (by omega) τ1
      obtain ⟨t3, ht3, h3, hi3⟩ :=
        tcFanPh F input hcat ℓ' hℓ' stg hstg ob stk hstkLe 1 (Or.inl rfl) τ2 out
      obtain ⟨t4, ht4, h4, hi4⟩ := hChild 1 (by omega) τ3
      obtain ⟨t5, ht5, h5, hi5⟩ :=
        tcShiftPh F input hcat ℓ' hℓ' stg hstg ob stk hstkLe 2 (Or.inr rfl) τ4 out
      obtain ⟨t6, ht6, h6, hi6⟩ := hChild 2 (by omega) τ5
      obtain ⟨t7, ht7, h7, hi7⟩ :=
        tcFanPh F input hcat ℓ' hℓ' stg hstg ob stk hstkLe 3 (Or.inr rfl) τ6 out
      obtain ⟨t8, ht8, h8, hi8⟩ := hChild 3 (by omega) τ7
      have hGood4 : tcGood F n catLen ⟨stPh 4, τ8, [], out⟩ := by
        refine ⟨by rcases hstg with rfl | rfl <;> rfl,
          tcStBound F n _ le_rfl hL hstkLe (Nat.zero_le W) (Nat.zero_le M) (Nat.zero_le W)
            (Nat.zero_le B) (Nat.zero_le M) (Nat.zero_le M) (Nat.zero_le M), ?_⟩
        dsimp only [tcMachine_action]; rcases hstg with rfl | rfl <;> simp [stPh, st0,
          CatOp.scanPos_eq]
      have hStep4 : (tcMachine F).step ∅ input ⟨stPh 4, τ8, [], out⟩ =
          ⟨popOrExit F st0, addLayerSpec C x (ℓ' + 1) sgn τcur, [], out⟩ := by
        have h8eq : τ8 = addLayerSpec C x (ℓ' + 1) sgn τcur :=
          addLayer_eight_step C x hcat ⟨ℓ', hℓ'⟩ sgn τcur
        rw [h8eq]
        have hpop4 : popOrExit F (stPh 4) = popOrExit F st0 := by
          dsimp only [popOrExit_eq]
        dsimp only [CatalyticOracleQueryMachine.step_eq]; dsimp only [tcMachine_init,
          tcMachine_halted,
          tcMachine_action, tcMachine_next]
        rcases hstg with rfl | rfl <;> simp [stPh, st0, execCatOpSem_eq, hpop4]
      simp only [↓reduceIte, show (3 : Fin 5) ≠ 1 by decide, show (2 : Fin 5) ≠ 0 by decide]
        at h1 h3 h5 h7
      have hcAll := iterate_compose_inv (iterate_compose_inv (iterate_compose_inv
        (iterate_compose_inv (iterate_compose_inv (iterate_compose_inv (iterate_compose_inv
        (iterate_compose_inv ⟨h1, hi1⟩ ⟨h2, hi2⟩) ⟨h3, hi3⟩) ⟨h4, hi4⟩) ⟨h5, hi5⟩)
        ⟨h6, hi6⟩) ⟨h7, hi7⟩) ⟨h8, hi8⟩) (iterate_one_inv hStep4 hGood4)
      change t1 ≤ W * (1 + 3 * B) + 1 at ht1
      change t3 ≤ W * (B + 2 + M * (B + 1 + 2 * B * (W + 1))) + 1 at ht3
      change t5 ≤ W * (1 + 3 * B) + 1 at ht5
      change t7 ≤ W * (B + 2 + M * (B + 1 + 2 * B * (W + 1))) + 1 at ht7
      have hLocal : t1 + t3 + t5 + t7 + 1 ≤ stepUnit := by
        have hS1 : 2 * (W * (1 + 3 * B)) ≤ (W + 1) * (M + 1) * (W + 1) * (2 * B + 2) := by
          calc 2 * (W * (1 + 3 * B)) = W * (2 + 6 * B) := by ring
            _ ≤ (W + 1) * (2 * B + 2) * 3 := by
                have : 2 + 6 * B ≤ 3 * (2 * B + 2) := by omega
                calc W * (2 + 6 * B) ≤ (W + 1) * (3 * (2 * B + 2)) :=
                      Nat.mul_le_mul (Nat.le_succ W) this
                  _ = (W + 1) * (2 * B + 2) * 3 := by ring
            _ ≤ (W + 1) * (M + 1) * (W + 1) * (2 * B + 2) := by
                have hm3 : 3 ≤ M + 1 := by
                  have hB2 : 2 ≤ B := tcB_ge_two C.fanInBound
                  have h4 : 4 ≤ M := by
                    have := Nat.pow_le_pow_right (by omega : 0 < 2) hB2; simpa [h2B] using this
                  omega
                calc (W + 1) * (2 * B + 2) * 3
                    = (W + 1) * 3 * 1 * (2 * B + 2) := by ring
                  _ ≤ (W + 1) * (M + 1) * (W + 1) * (2 * B + 2) :=
                      Nat.mul_le_mul_right _
                        (Nat.mul_le_mul (Nat.mul_le_mul_left _ hm3) (Nat.succ_pos W))
        have hF1 : 2 * (W * (B + 2 + M * (B + 1 + 2 * B * (W + 1)))) ≤
            (W + 1) * (M + 1) * (W + 1) * (6 * B + 18) := by
          have hinner : B + 1 + 2 * B * (W + 1) ≤ (W + 1) * (3 * B + 1) := by
            have : 1 ≤ W + 1 := Nat.succ_pos W; nlinarith
          have hbig : B + 2 + M * (B + 1 + 2 * B * (W + 1)) ≤
              (M + 1) * (W + 1) * (3 * B + 9) := by
            have h1 : B + 2 ≤ 1 * (W + 1) * (3 * B + 9) := by
              have : 1 ≤ W + 1 := Nat.succ_pos W; nlinarith
            have h2 : M * (B + 1 + 2 * B * (W + 1)) ≤ M * (W + 1) * (3 * B + 9) := by
              calc M * (B + 1 + 2 * B * (W + 1)) ≤ M * ((W + 1) * (3 * B + 1)) :=
                    Nat.mul_le_mul_left _ hinner
                _ ≤ M * ((W + 1) * (3 * B + 9)) :=
                    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
                _ = M * (W + 1) * (3 * B + 9) := by ring
            have heq : 1 * (W + 1) * (3 * B + 9) + M * (W + 1) * (3 * B + 9) =
                (M + 1) * (W + 1) * (3 * B + 9) := by ring
            omega
          calc 2 * (W * (B + 2 + M * (B + 1 + 2 * B * (W + 1))))
              ≤ 2 * ((W + 1) * ((M + 1) * (W + 1) * (3 * B + 9))) :=
                Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.le_succ W) hbig)
            _ = (W + 1) * (M + 1) * (W + 1) * (6 * B + 18) := by ring
        have hadd : (W + 1) * (M + 1) * (W + 1) * (2 * B + 2) +
            (W + 1) * (M + 1) * (W + 1) * (6 * B + 18) =
            (W + 1) * (M + 1) * (W + 1) * (8 * B + 20) := by ring
        dsimp only [stepUnit]; omega
      have hPow : 4 * (4 ^ (ℓ' + 1) - 1) + 1 ≤ 4 ^ (ℓ' + 2) - 1 := by
        have hpos : 1 ≤ 4 ^ (ℓ' + 1) := Nat.one_le_pow _ _ (by omega)
        have hsucc : 4 ^ (ℓ' + 2) = 4 * 4 ^ (ℓ' + 1) := by
          rw [show ℓ' + 2 = (ℓ' + 1) + 1 by omega, pow_succ']
        omega
      refine ⟨t1 + t2 + t3 + t4 + t5 + t6 + t7 + t8 + 1, ?_, hcAll.1, hcAll.2⟩
      calc t1 + t2 + t3 + t4 + t5 + t6 + t7 + t8 + 1
          = (t2 + t4 + t6 + t8) + (t1 + t3 + t5 + t7 + 1) := by ring
        _ ≤ 4 * ((4 ^ (ℓ' + 1) - 1) * stepUnit) + stepUnit := by omega
        _ = (4 * (4 ^ (ℓ' + 1) - 1) + 1) * stepUnit := by ring
        _ ≤ (4 ^ (ℓ' + 2) - 1) * stepUnit := Nat.mul_le_mul_right _ hPow
  -- Outer Stages `0 → 1 → 2 → 3 → 4 → 5`:
  have hStage0 : ∀ k ≤ n, ((tcMachine F).step ∅ input)^[k] ⟨(tcMachine F).init, τ, [], []⟩ =
      ⟨{ (tcMachine F).init with n := k }, τ, [], []⟩ ∧
      (∀ t' < k, tcGood F n catLen (((tcMachine F).step ∅ input)^[t']
        ⟨(tcMachine F).init, τ, [], []⟩)) := by
    intro k; induction k with
    | zero => intro _; exact ⟨rfl, fun _ h => by simp at h⟩
    | succ k ihk =>
      intro hkn; have hk : k < n := by omega
      have hGoodK : tcGood F n catLen ⟨{ (tcMachine F).init with n := k }, τ, [], []⟩ := by
        refine ⟨rfl, tcStBound F n _ hk.le (Nat.zero_le d) (Nat.zero_le _) (Nat.zero_le W)
          (Nat.zero_le M) (Nat.zero_le W) (Nat.zero_le B) (Nat.zero_le M) (Nat.zero_le M)
          (Nat.zero_le M), ?_⟩
        dsimp only [tcMachine_init, tcMachine_action]; simp only [↓reduceIte, CatOp.scanPos_eq]
        exact hk.le.trans ((le_max_left n W).trans (le_max_left _ _))
      have hst : (tcMachine F).step ∅ input ⟨{ (tcMachine F).init with n := k }, τ, [], []⟩ =
          ⟨{ (tcMachine F).init with n := k + 1 }, τ, [], []⟩ := by
        dsimp only [CatalyticOracleQueryMachine.step_eq]; dsimp only [tcMachine_init,
          tcMachine_halted,
          tcMachine_action, tcMachine_next]
        simp [execCatOpSem_eq, List.getElem?_eq_getElem hk]
      exact iterate_compose_inv (ihk hk.le) (iterate_one_inv hst hGoodK)
  have hGood0E : tcGood F n catLen ⟨{ (tcMachine F).init with n := n }, τ, [], []⟩ := by
    refine ⟨rfl, tcStBound F n _ le_rfl (Nat.zero_le d) (Nat.zero_le _) (Nat.zero_le W)
      (Nat.zero_le M) (Nat.zero_le W) (Nat.zero_le B) (Nat.zero_le M) (Nat.zero_le M)
      (Nat.zero_le M), ?_⟩
    dsimp only [tcMachine_init, tcMachine_action]; simp only [↓reduceIte, CatOp.scanPos_eq]
    exact (le_max_left n W).trans (le_max_left _ _)
  have hStep0E : (tcMachine F).step ∅ input ⟨{ (tcMachine F).init with n := n }, τ, [], []⟩ =
      ⟨{ (tcMachine F).init with stage := 1, n := n }, τ, [], []⟩ := by
    dsimp only [CatalyticOracleQueryMachine.step_eq]; dsimp only [tcMachine_init, tcMachine_halted,
      tcMachine_action, tcMachine_next]
    have hnone : input[n]? = none := List.getElem?_eq_none (le_refl input.length)
    simp [execCatOpSem_eq, hnone]
  have h0lt : 0 < catLen := by omega
  have hGood1 : tcGood F n catLen ⟨{ (tcMachine F).init with stage := 1, n := n }, τ, [], []⟩ := by
    refine ⟨rfl, tcStBound F n _ le_rfl (Nat.zero_le d) (Nat.zero_le _) (Nat.zero_le W)
      (Nat.zero_le M) (Nat.zero_le W) (Nat.zero_le B) (Nat.zero_le M) (Nat.zero_le M)
      (Nat.zero_le M), ?_⟩
    dsimp only [tcMachine_init, tcMachine_action]; simp [CatOp.scanPos_eq]
  have hStep1 : (tcMachine F).step ∅ input
      ⟨{ (tcMachine F).init with stage := 1, n := n }, τ, [], []⟩ =
      ⟨⟨2, τ ⟨0, h0lt⟩, n, d, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, τ, [], []⟩ := by
    dsimp only [CatalyticOracleQueryMachine.step_eq]
    dsimp only [tcMachine_init, tcMachine_halted, tcMachine_action, tcMachine_next]
    simp [execCatOpSem_eq, h0lt, hdEq]
  obtain ⟨tA1, htA1, hA1, hiA1⟩ := hAddLayer d le_rfl 2 (Or.inl rfl) (τ ⟨0, h0lt⟩) 0 (by simp) τ []
  have hSgn2 : sgnOf F ⟨2, τ ⟨0, h0lt⟩, n, d, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ = true := by
    simp [sgnOf_eq, hdEq]
  have hPop2 : popOrExit F ⟨2, τ ⟨0, h0lt⟩, n, d, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ =
      ⟨3, τ ⟨0, h0lt⟩, n, d, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by simp [popOrExit_eq, hdEq]
  rw [hSgn2, hPop2] at hA1
  set τ1 := addLayerSpec C x d true τ
  have hτ1Bit : τ1 ⟨0, h0lt⟩ = xor (τ ⟨0, h0lt⟩) (C.eval x) := by
    have hlt2 : (C.eval x).toNat < M := by
      have : (C.eval x).toNat ≤ 1 := by cases C.eval x <;> simp
      have : 4 ≤ M := by
        have := Nat.pow_le_pow_right (by omega : 0 < 2) hB2; simpa [h2B] using this
      omega
    have hdel : addDelta true M (C.eval x).toNat = (C.eval x).toNat := by
      simp [addDelta_eq, Nat.mod_eq_of_lt hlt2]
    dsimp only [τ1, addLayerSpec_eq]; rw [dite_eq_right (Nat.lt_irrefl d), hdel]
    exact addReg_lsb τ (by omega) houtValid (C.eval x)
  have hXorEval : xor (τ ⟨0, h0lt⟩) (τ1 ⟨0, h0lt⟩) = C.eval x := by
    rw [hτ1Bit]; cases τ ⟨0, h0lt⟩ <;> cases C.eval x <;> rfl
  have hGood3a : tcGood F n catLen
      ⟨⟨3, τ ⟨0, h0lt⟩, n, d, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, τ1, [], []⟩ := by
    refine ⟨rfl, tcStBound F n _ le_rfl le_rfl (Nat.zero_le _) (Nat.zero_le W) (Nat.zero_le M)
      (Nat.zero_le W) (Nat.zero_le B) (Nat.zero_le M) (Nat.zero_le M) (Nat.zero_le M), ?_⟩
    dsimp only [tcMachine_init, tcMachine_action]; simp [CatOp.scanPos_eq]
  have hStep3a : (tcMachine F).step ∅ input
      ⟨⟨3, τ ⟨0, h0lt⟩, n, d, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, τ1, [], []⟩ =
      ⟨⟨3, C.eval x, n, d, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0⟩, τ1, [], []⟩ := by
    dsimp only [CatalyticOracleQueryMachine.step_eq]
    dsimp only [tcMachine_init, tcMachine_halted, tcMachine_action, tcMachine_next]
    simp [execCatOpSem_eq, h0lt, hXorEval]
  have hGood3b : tcGood F n catLen
      ⟨⟨3, C.eval x, n, d, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0⟩, τ1, [], []⟩ := by
    refine ⟨rfl, tcStBound F n _ le_rfl le_rfl (Nat.zero_le _) (Nat.zero_le W) (Nat.zero_le M)
      (Nat.zero_le W) (Nat.zero_le B) (Nat.zero_le M) (Nat.zero_le M) (Nat.zero_le M), ?_⟩
    dsimp only [tcMachine_init, tcMachine_action]; simp [CatOp.scanPos_eq]
  have hStep3b : (tcMachine F).step ∅ input
      ⟨⟨3, C.eval x, n, d, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0⟩, τ1, [], []⟩ =
      ⟨⟨4, C.eval x, n, d, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, τ1, [], [C.eval x]⟩ := by
    dsimp only [CatalyticOracleQueryMachine.step_eq]
    dsimp only [tcMachine_init, tcMachine_halted, tcMachine_action, tcMachine_next]
    simp [execCatOpSem_eq, hdEq]
  obtain ⟨tA2, htA2, hA2, hiA2⟩ := hAddLayer d le_rfl 4 (Or.inr rfl) (C.eval x) 0 (by simp)
    τ1 [C.eval x]
  have hSgn4 : sgnOf F ⟨4, C.eval x, n, d, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ = false := by
    simp [sgnOf_eq, hdEq]
  have hPop4 : popOrExit F ⟨4, C.eval x, n, d, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ =
      ⟨5, C.eval x, n, d, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by simp [popOrExit_eq, hdEq]
  have hRestore : addLayerSpec C x d false τ1 = τ := by
    dsimp only [τ1, addLayerSpec_eq]; rw [dite_eq_right (Nat.lt_irrefl d),
      dite_eq_right (Nat.lt_irrefl d)]
    rw [addReg_addReg τ houtValid,
      addReg_eq_of_mod_eq τ 0 B (d₂ := 0) (by simpa [h2B] using addDelta_add_cancel true hMpos _),
      addReg_zero τ houtValid]
  rw [hSgn4, hPop4, hRestore] at hA2
  have hC6 := iterate_compose_inv (iterate_compose_inv (iterate_compose_inv (iterate_compose_inv
    (iterate_compose_inv (iterate_compose_inv (hStage0 n le_rfl) (iterate_one_inv hStep0E hGood0E))
    (iterate_one_inv hStep1 hGood1)) ⟨hA1, hiA1⟩) (iterate_one_inv hStep3a hGood3a))
    (iterate_one_inv hStep3b hGood3b)) ⟨hA2, hiA2⟩
  refine ⟨n + 1 + 1 + tA1 + 1 + 1 + tA2, ?_, ?_, fun j hj => (hC6.2 j hj).1, ?_, ?_, ?_,
    fun j hj => (hC6.2 j hj).2.2⟩
  · have hmul : (4 ^ (d + 1) - 1) * stepUnit ≤ 4 ^ (d + 1) * stepUnit :=
      Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have h2 : 2 * (4 ^ (d + 1) * stepUnit) = 2 * 4 ^ (d + 1) * stepUnit := by ring
    omega
  · change (tcMachine F).halted (((tcMachine F).step ∅ input)^[_]
      ⟨(tcMachine F).init, τ, [], []⟩).state = true; rw [hC6.1]; rfl
  · change (((tcMachine F).step ∅ input)^[_]
      ⟨(tcMachine F).init, τ, [], []⟩).output = [C.eval x]; rw [hC6.1]
  · change (((tcMachine F).step ∅ input)^[_]
      ⟨(tcMachine F).init, τ, [], []⟩).catTape = τ; rw [hC6.1]
  · intro j hj
    rcases lt_or_eq_of_le hj with hlt | rfl
    · exact (hC6.2 j hlt).2.1
    · change (encTCSt (((tcMachine F).step ∅ input)^[_]
        ⟨(tcMachine F).init, τ, [], []⟩).state).length ≤ tcSbig F n
      rw [hC6.1]
      exact tcStBound F n _ le_rfl le_rfl (Nat.zero_le _) (Nat.zero_le W) (Nat.zero_le M)
        (Nat.zero_le W) (Nat.zero_le B) (Nat.zero_le M) (Nat.zero_le M) (Nat.zero_le M)

private theorem tcLog2_evalPoly_le (p : Polynomial ℕ) :
    ∃ c : ℕ, ∀ n : ℕ, Nat.log2 (p.eval n) + 1 ≤ c * (Nat.log2 n + 1) := by
  let S := (Finset.range (p.natDegree + 1)).sum fun i => p.coeff i
  refine ⟨p.natDegree + Nat.log2 (S + 1) + 2, fun n => ?_⟩
  have hbound : p.eval n ≤ (S + 1) * (n + 1) ^ p.natDegree := by
    rw [Polynomial.eval_eq_sum_range]
    calc ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * n ^ i
        ≤ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * (n + 1) ^ p.natDegree :=
          Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ <|
            (Nat.pow_le_pow_left (Nat.le_succ n) i).trans
              (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
      _ = S * (n + 1) ^ p.natDegree := (Finset.sum_mul ..).symm
      _ ≤ (S + 1) * (n + 1) ^ p.natDegree := Nat.mul_le_mul_right _ (Nat.le_succ S)
  have h1 : S + 1 < 2 ^ (Nat.log2 (S + 1) + 1) := Nat.lt_log2_self
  have h2 : n + 1 ≤ 2 ^ (Nat.log2 n + 1) := Nat.succ_le_of_lt (Nat.lt_log2_self (n := n))
  have h3 : (S + 1) * (n + 1) ^ p.natDegree <
      2 ^ (Nat.log2 (S + 1) + 1 + p.natDegree * (Nat.log2 n + 1)) := by
    rw [pow_add, mul_comm p.natDegree, pow_mul]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 (by positivity))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _))
  have hlog : Nat.log2 (p.eval n) <
      Nat.log2 (S + 1) + 1 + p.natDegree * (Nat.log2 n + 1) := by
    rcases Nat.eq_zero_or_pos (p.eval n) with hz | hpos
    · rw [hz]; simp
    · exact (Nat.log2_lt hpos.ne').mpr (lt_of_le_of_lt hbound h3)
  nlinarith

/-- **Logspace-uniform `TC¹` is contained in `CLP`** (Buhrman–Cleve–Koucký–Loff–Speelman 2014). -/
theorem UniformTC1_subset_CLP {α : Type} {enc : α ↪ List Bool} :
    UniformTC1 enc ⊆ CLP enc := by
  classical
  rintro A ⟨F, hF⟩
  let decA : α → Bool := fun a => decide (a ∈ A)
  refine ⟨decA, ?_, fun a => by simp [decA]⟩
  obtain ⟨hact, hnxt, hht⟩ := tcMachine_parts_inSpace F
  let pD : Polynomial ℕ := Polynomial.C F.cD * (Polynomial.X + Polynomial.C 1)
  let pM : Polynomial ℕ := Polynomial.C 4 * (F.pF + Polynomial.C 1)
  let pCat : Polynomial ℕ :=
    pM * (Polynomial.C 1 + pD * F.pW * (pM + Polynomial.C 1)) + Polynomial.C 1
  let p4d : Polynomial ℕ :=
    Polynomial.C (4 * 4 ^ F.cD) * (Polynomial.X + Polynomial.C 1) ^ (2 * F.cD)
  let pStep : Polynomial ℕ :=
    (F.pW + Polynomial.C 1) * (pM + Polynomial.C 1) * (F.pW + Polynomial.C 1) *
      (Polynomial.C 8 * pM + Polynomial.C 20) + Polynomial.C 40
  let pTime : Polynomial ℕ := Polynomial.X + Polynomial.C 10 + Polynomial.C 2 * p4d * pStep
  let pPos : Polynomial ℕ := Polynomial.X + F.pW + pCat
  obtain ⟨cSum, hcSum⟩ := tcLog2_evalPoly_le (Polynomial.X + pD + F.pW + pM + p4d + Polynomial.C 1)
  let cS := 30 * cSum + 80
  refine (tcMachine F).compile_CLPFun (enc := enc) (encOut := encBool) (f := decA)
    hact hnxt hht pCat pTime pPos cS fun a τ => ?_
  let n := (enc a).length
  let C := F.circ n
  have hd_le : C.depth ≤ pD.eval n := by
    have h1 := F.depth_le n; have h2 : Nat.log2 n ≤ n := Nat.log2_le_self n
    simp only [pD, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X]
    exact h1.trans (Nat.mul_le_mul_left _ (by omega))
  have hw_le : C.width ≤ F.pW.eval n := F.width_le n
  have hf_le : C.fanInBound ≤ F.pF.eval n := F.fanIn_le n
  have hm_le : tcM C.fanInBound ≤ pM.eval n := by
    have h1 := tcM_le_four_mul C.fanInBound
    simp only [pM, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add]; omega
  have hb_le : tcB C.fanInBound ≤ pM.eval n :=
    (le_of_lt (Nat.lt_two_pow_self (n := tcB C.fanInBound))).trans hm_le
  have hcat_le : tcCatLen (dOf F n) (wOf F n) (fOf F n) ≤ pCat.eval n := by
    change tcB C.fanInBound * (1 + C.depth * C.width * (tcM C.fanInBound + 1)) ≤ pCat.eval n
    simp only [pCat, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    have h1 : C.depth * C.width ≤ pD.eval n * F.pW.eval n := Nat.mul_le_mul hd_le hw_le
    have h2 : C.depth * C.width * (tcM C.fanInBound + 1) ≤
        pD.eval n * F.pW.eval n * (pM.eval n + 1) := Nat.mul_le_mul h1 (by omega)
    have h3 := Nat.mul_le_mul hb_le (Nat.add_le_add_left h2 1)
    omega
  have h4d_le : 4 ^ (C.depth + 1) ≤ p4d.eval n := by
    have hlog2 : 2 ^ Nat.log2 n ≤ n + 1 := by
      rcases Nat.eq_zero_or_pos n with hn0 | hpos
      · rw [hn0]; simp
      · exact (Nat.log2_self_le hpos.ne').trans (Nat.le_succ n)
    have hpow4 : 4 ^ Nat.log2 n ≤ (n + 1) ^ 2 := by
      rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, mul_comm, pow_mul]
      exact Nat.pow_le_pow_left hlog2 2
    have h1 : 4 ^ (C.depth + 1) ≤ 4 ^ (F.cD * (Nat.log2 n + 1) + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right (F.depth_le n) 1)
    have h2 : 4 ^ (F.cD * (Nat.log2 n + 1) + 1) = 4 * 4 ^ F.cD * (4 ^ Nat.log2 n) ^ F.cD := by
      rw [pow_succ', Nat.mul_add, Nat.mul_one, pow_add, mul_comm F.cD (Nat.log2 n), pow_mul]
      ring
    have h3 : (4 ^ Nat.log2 n) ^ F.cD ≤ (n + 1) ^ (2 * F.cD) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left hpow4 F.cD
    simp only [p4d, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add,
      Polynomial.eval_X]
    calc 4 ^ (C.depth + 1) ≤ 4 * 4 ^ F.cD * (4 ^ Nat.log2 n) ^ F.cD := h2 ▸ h1
      _ ≤ 4 * 4 ^ F.cD * (n + 1) ^ (2 * F.cD) := Nat.mul_le_mul_left _ h3
  obtain ⟨T, hT, hH, hPre, hOut, hCat, hLen, hPos⟩ := tcMachine_simulates F (enc a) hcat_le τ
  have hT_le : T ≤ pTime.eval n := by
    have hStep_le : (C.width + 1) * (tcM C.fanInBound + 1) * (C.width + 1) *
        (8 * tcB C.fanInBound + 20) + 40 ≤ pStep.eval n := by
      simp only [pStep, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      have h1 := Nat.mul_le_mul (Nat.add_le_add_right hw_le 1) (Nat.add_le_add_right hm_le 1)
      have h2 := Nat.mul_le_mul h1 (Nat.add_le_add_right hw_le 1)
      have h3 := Nat.mul_le_mul h2 (show 8 * tcB C.fanInBound + 20 ≤ 8 * pM.eval n + 20 by omega)
      omega
    have hprod := Nat.mul_le_mul h4d_le hStep_le
    simp only [pTime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    change T ≤ n + 10 + 2 * 4 ^ (C.depth + 1) *
      ((C.width + 1) * (tcM C.fanInBound + 1) * (C.width + 1) *
        (8 * tcB C.fanInBound + 20) + 40) at hT
    have h2prod : 2 * 4 ^ (C.depth + 1) *
        ((C.width + 1) * (tcM C.fanInBound + 1) * (C.width + 1) *
          (8 * tcB C.fanInBound + 20) + 40) ≤ 2 * p4d.eval n * pStep.eval n := by
      have := Nat.mul_le_mul_left 2 hprod
      linarith
    omega
  have hOut_eq : [C.eval fun i => (enc a)[i.val]] = encBool (decA a) := by
    have hiff : a ∈ A ↔ C.eval (fun i => (enc a)[i.val]) = true := hF a
    have heq : C.eval (fun i => (enc a)[i.val]) = decA a := by
      cases h : C.eval (fun i => (enc a)[i.val]) <;> simp [decA, hiff, h]
    rw [heq]; rfl
  have hSum_le : n + C.depth + C.width + tcM C.fanInBound + 4 ^ C.depth + 1 ≤
      (Polynomial.X + pD + F.pW + pM + p4d + Polynomial.C 1).eval n := by
    have h4le : 4 ^ C.depth ≤ p4d.eval n :=
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ C.depth)).trans h4d_le
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]; omega
  refine ⟨T, hT_le, fun j _ => tcMachine_isOracleFree F _, hH, hPre, hOut.trans hOut_eq, hCat,
    fun j hj => ?_, fun j hj => ?_⟩
  · have h1 : (encTCSt ((tcMachine F).run ∅ (enc a) τ j).state).length ≤
        30 * (Nat.log2 (n + C.depth + C.width + tcM C.fanInBound + 4 ^ C.depth + 1) + 1) + 80 :=
      hLen j hj
    have h2 := (Nat.add_le_add_right (ComputableInSpace.nat_log2_mono hSum_le) 1).trans (hcSum n)
    dsimp only [cS]; nlinarith
  · have h1 : ((tcMachine F).action ((tcMachine F).run ∅ (enc a) τ j).state).scanPos ≤
        max (max n C.width) (pCat.eval n) := hPos j hj
    simp only [pPos, Polynomial.eval_add, Polynomial.eval_X]
    change ((tcMachine F).action ((tcMachine F).run ∅ (enc a) τ j).state).scanPos ≤
      n + F.pW.eval n + pCat.eval n
    omega

/-- **Logspace-uniform `TC¹` is contained in `CL`** (`prelims.tex:73-75`). -/
theorem UniformTC1_subset_CL {α : Type} {enc : α ↪ List Bool} :
    UniformTC1 enc ⊆ CL enc :=
  fun _ hA => CLP_subset_CL (UniformTC1_subset_CLP hA)

end CatalyticTC1Sim

end Papers.arxiv_2512_09374
