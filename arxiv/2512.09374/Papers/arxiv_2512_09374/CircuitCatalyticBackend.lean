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

public import Papers.arxiv_2512_09374.CircuitCatalyticBackendDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Deterministic Subroutine Execution Specs for `circuitBackend` (`circuit.tex`)

Proves encoding-length bounds and exact `DetSubRun` execution specifications for every subroutine
of `circuitBackend` (`CircuitCatalyticBackendDefs.lean`):

- `circuitGate_run` (0 steps, `balancedGateInfo_eq_gateKindTuple`)
- `circuitOr_run` (`≤ 2 * k * (2 * s + 1) + 6` steps, `balancedOrClassify_spec` + `pow3Vec_run`)
- `circuitWeight_run` (`≤ b + Δ + 4` steps, `WordReadState` + `circuitGamma r = 8 * r + 1`)
- `circuitInit_run_any` and `circuitInit_run_valid` (`HCHdrReadState` + `PrimeSearchState`).
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.AuxPDA
open Cslib Cslib.Complexity Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit
open Cslib.Circuits.Boolean.AuxPDACompiler

section CircuitBackendRuns

private theorem detSubRun_end_len_le {σ : Type} {encS : σ ↪ List Bool}
    {done : σ → Bool} {act : σ → StackAct} {next : σ × Option Bool → σ}
    {input : List Bool} {Smax PosMax fuel : ℕ} {s₀ s₁ : σ}
    (h : DetSubRun encS done act next input Smax PosMax fuel s₀ s₁) :
    (encS s₁).length ≤ Smax := by
  induction fuel generalizing s₀ with
  | zero => rcases h with ⟨_, rfl, hlen⟩; exact hlen
  | succ n ih =>
    rcases h with ⟨hlen, hrest⟩
    split_ifs at hrest
    · subst hrest; exact hlen
    · cases hact : act s₀ <;> simp only [hact] at hrest
      · exact ih hrest
      · exact ih hrest.2

/-! ### 1. State Encoding-Length Bounds -/

theorem length_encCircuitEnv_le {hlen n Δ b m cand s P3 R S N stID pr r M0 : ℕ} {ie : Bool}
    (h1 : (encNat hlen).length ≤ M0) (h2 : (encNat n).length ≤ M0)
    (h3 : (encNat Δ).length ≤ M0) (h4 : (encNat b).length ≤ M0)
    (h5 : (encNat m).length ≤ M0) (h6 : (encNat cand).length ≤ M0)
    (h7 : (encNat s).length ≤ M0) (h8 : (encNat P3).length ≤ M0)
    (h9 : (encNat R).length ≤ M0) (h10 : (encNat S).length ≤ M0)
    (h11 : (encNat N).length ≤ M0) (h12 : (encNat stID).length ≤ M0)
    (h13 : (encNat pr).length ≤ M0) (h14 : (encNat r).length ≤ M0) :
    (encCircuitEnv ((hlen, n, Δ, b, m), (cand, s, P3, R, S, N), (stID, pr, r, ie))).length ≤
      64 * M0 + 64 := by
  simp only [encCircuitEnv_apply, length_encPair, encBool_apply, List.length_singleton]
  omega

theorem length_encCircuitInitState_le {stg vTmp cnt s P3 R S N stID bN r B : ℕ} {ok : Bool}
    {hSt : HCHdrReadState} {pSt : PrimeSearchState} {Hmax Pmax : ℕ}
    (hB4 : 4 ≤ B) (h1 : stg ≤ 7) (h2 : vTmp ≤ B) (h3 : cnt ≤ B) (h4 : s ≤ B) (h5 : P3 ≤ B)
    (h6 : R ≤ B) (h7 : S ≤ B) (h8 : N ≤ B) (h9 : stID ≤ B) (h10 : bN ≤ B) (h11 : r ≤ B)
    (hH : (encHCHdrReadState hSt).length ≤ Hmax) (hP : (encPrimeSearchState pSt).length ≤ Pmax) :
    (encCircuitInitState ((stg, ok), hSt, pSt, ((vTmp, cnt, s, P3, R), (S, N, stID, bN, r)))).length
      ≤ 64 * (Nat.log2 B + 1) + 4 * Hmax + 4 * Pmax + 64 := by
  have hL : ∀ z ≤ B, (encNat z).length ≤ Nat.log2 B + 1 := fun z hz =>
    (length_encNat_le_of_le hz).trans (length_encNat_le_log2_succ B)
  have a1 : (encNat stg).length ≤ Nat.log2 B + 1 := by
    have h3 : (encNat stg).length ≤ 3 :=
      (length_encNat_le_of_le h1).trans (by decide : (encNat 7).length ≤ 3)
    have hlog2 : 2 ≤ Nat.log2 B := by
      rw [Nat.log2_eq_log_two]; exact Nat.le_log_of_pow_le (by decide) (by omega)
    omega
  have a2 := hL vTmp h2; have a3 := hL cnt h3; have a4 := hL s h4
  have a5 := hL P3 h5; have a6 := hL R h6; have a7 := hL S h7; have a8 := hL N h8
  have a9 := hL stID h9; have a10 := hL bN h10; have a11 := hL r h11
  simp only [encCircuitInitState_apply, encCircuitInitAux_apply, length_encPair, encBool_apply,
    List.length_singleton]
  omega

theorem length_encCircuitGateState_le {a b c d M0 : ℕ}
    (h1 : (encNat a).length ≤ M0) (h2 : (encNat b).length ≤ M0)
    (h3 : (encNat c).length ≤ M0) (h4 : (encNat d).length ≤ M0) :
    (encCircuitGateState (a, b, c, d)).length ≤ 16 * M0 + 16 := by
  simp only [encCircuitGateState_apply, length_encPair]; omega

theorem length_encCircuitOrState_le {stg g c pU pY M0 Emax P3max : ℕ} {ans : Bool}
    {env : CircuitEnv} {iU : Option Bool} {pSt : Pow3VecState}
    (h1 : (encNat stg).length ≤ M0) (h2 : (encNat g).length ≤ M0)
    (h3 : (encNat c).length ≤ M0) (h4 : (encNat pU).length ≤ M0)
    (h5 : (encNat pY).length ≤ M0) (hE : (encCircuitEnv env).length ≤ Emax)
    (hP : (encPow3VecState pSt).length ≤ P3max) :
    (encCircuitOrState ((stg, ans, g, c), env, (pU, pY, iU), pSt)).length ≤
      32 * M0 + 4 * Emax + 4 * P3max + 64 := by
  have hOpt : (encOption encBool iU).length ≤ 3 := by
    rcases iU with _ | b
    · decide
    · cases b <;> decide
  simp only [encCircuitOrState_apply, length_encPair, encBool_apply, List.length_singleton]
  omega

theorem length_encCircuitWeightState_le {stg rp acc g M0 Emax WrMax : ℕ}
    {env : CircuitEnv} {wSt : WordReadState}
    (h1 : (encNat stg).length ≤ M0) (h2 : (encNat rp).length ≤ M0)
    (h3 : (encNat acc).length ≤ M0) (h4 : (encNat g).length ≤ M0)
    (hE : (encCircuitEnv env).length ≤ Emax) (hW : (encWordReadState wSt).length ≤ WrMax) :
    (encCircuitWeightState ((stg, rp, acc, g), env, wSt)).length ≤
      32 * M0 + 4 * Emax + 4 * WrMax + 32 := by
  simp only [encCircuitWeightState_apply, length_encPair]
  omega

/-! ### 2. 0-Step Gate Decoder Spec (`circuitGate_run`) -/

/-- Canonical `CircuitEnv` for `AuxPDA` circuit backend subroutines. -/
abbrev circuitBackendEnv {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eState : State ≃ Fin mState)
    (n s tVal hlen Δ b m cand pr r : ℕ) (isEval : Bool) : CircuitEnv :=
  let R := compiledRounds tVal
  let S := surfCard mStack mState k n s
  let N := balancedGateCount S R
  let startID := initSurfaceCode mStack mState k n s (eState M.q₀).val
  ((hlen, n, Δ, b, m), (cand, s, 3 ^ (2 * s + 1), R, S, N), (startID, pr, r, isEval))

theorem circuitGate_run {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (x : List Bool) (s tVal : ℕ)
    (input : List Bool) (hlen Δ b m cand pr r : ℕ) (isEval : Bool)
    (subGMax PosMax M0 : ℕ)
    (h16 : 16 * M0 + 16 ≤ subGMax)
    (h4 : (encNat 4).length ≤ M0)
    (hN : (encNat (balancedGateCount (surfCard mStack mState k x.length s)
      (compiledRounds tVal))).length ≤ M0)
    (hL : (encNat (2 * compiledRounds tVal + 4)).length ≤ M0) :
    let N := balancedGateCount (surfCard mStack mState k x.length s) (compiledRounds tVal)
    let env := circuitBackendEnv (mStack := mStack) M eState x.length s tVal hlen Δ b m cand pr r
      isEval
    let C := auxPDACircuit M eStack eState x s tVal
    ∀ g : Fin N,
      ∃ sG1, DetSubRun encCircuitGateState (fun _ => true) (fun _ => .nop) Prod.fst
          input subGMax PosMax 0 (circuitGateStart (env, g.val)) sG1 ∧
        sG1 = gateKindTuple C g := by
  intro N env C g
  let startID := initSurfaceCode mStack mState k x.length s (eState M.q₀).val
  have hStartEq : startID = (surfaceEquivFin eStack eState x s
      (initBoundedSurface M.withEmptyStackHalt x s)).val :=
    (surfaceEquivFin_init M eStack eState x s).symm
  have hEq : circuitGateStart (env, g.val) = gateKindTuple C g := by
    dsimp only [env, circuitBackendEnv]; rw [circuitGateStart_eq]
    dsimp only [startID] at hStartEq
    rw [hStartEq]
    exact balancedGateInfo_eq_gateKindTuple _ _ _ _ g
  rcases hgt : gateKindTuple C g with ⟨gl, gt, gc1, gc2⟩
  obtain ⟨hgl, hgtB, hgc1, hgc2⟩ := gateKindTuple_bounds C g hgt
  have hSz : (encCircuitGateState (circuitGateStart (env, g.val))).length ≤ subGMax := by
    rw [hEq, hgt]
    refine (length_encCircuitGateState_le (M0 := M0) ?_ ?_ ?_ ?_).trans h16
    · rw [hgl]
      exact (length_encNat_le_of_le (auxPDACircuit_layer_le M eStack eState x s tVal g)).trans hL
    · exact (length_encNat_le_of_le hgtB).trans h4
    · exact (length_encNat_le_of_le hgc1.le).trans hN
    · exact (length_encNat_le_of_le hgc2.le).trans hN
  exact ⟨circuitGateStart (env, g.val), DetSubRun.of_done rfl hSz, hEq.trans hgt⟩

/-! ### 3. OR-Child Subroutine Spec (`circuitOr_run`) -/

theorem circuitOr_run {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (x : List Bool) (s tVal : ℕ)
    (input : List Bool) (hlen Δ b m cand pr r : ℕ) (isEval : Bool)
    (subOMax PosMax B M0 Emax P3max : ℕ)
    (hxSlice : ∀ i < x.length, input[hlen + i]? = x[i]?)
    (hPos : hlen + x.length ≤ PosMax)
    (hE : (encCircuitEnv ((hlen, x.length, Δ, b, m),
      (cand, s, 3 ^ (2 * s + 1), compiledRounds tVal, surfCard mStack mState k x.length s,
        balancedGateCount (surfCard mStack mState k x.length s) (compiledRounds tVal)),
      (initSurfaceCode mStack mState k x.length s (eState M.q₀).val, pr, r, isEval))).length ≤ Emax)
    (hB32 : 32 * (Nat.log2 B + 1) + 32 ≤ P3max)
    (hOMax : 32 * M0 + 4 * Emax + 4 * P3max + 64 ≤ subOMax)
    (hLogB : Nat.log2 B + 1 ≤ M0)
    (hB8 : 8 ≤ B) (hBk : k ≤ B)
    (hBN : balancedGateCount (surfCard mStack mState k x.length s) (compiledRounds tVal) ≤ B)
    (hBP3 : 3 ^ (2 * s + 1) ≤ B)
    (hBP3k : (3 ^ (2 * s + 1)) ^ k ≤ B) :
    let N := balancedGateCount (surfCard mStack mState k x.length s) (compiledRounds tVal)
    let env := circuitBackendEnv (mStack := mStack) M eState x.length s tVal hlen Δ b m cand pr r
      isEval
    let C := auxPDACircuit M eStack eState x s tVal
    ∀ g c : Fin N,
      ∃ sO1, DetSubRun encCircuitOrState circuitOrDone (circuitOrAct mStack mState)
          (circuitOrNext M eStack eState) input subOMax PosMax
          (2 * k * (2 * s + 1) + 6) (circuitOrStart k mStack mState (env, g.val, c.val)) sO1 ∧
        (circuitOrAns sO1 = true ↔ C.orChild g c) := by
  intro N _env C g c
  let R := compiledRounds tVal
  let S := surfCard mStack mState k x.length s
  let startID := initSurfaceCode mStack mState k x.length s (eState M.q₀).val
  let n := x.length
  let W := 2 * s + 1
  let P3 := 3 ^ W
  let env : CircuitEnv :=
    ((hlen, n, Δ, b, m), (cand, s, P3, R, S, N), (startID, pr, r, isEval))
  have hN_eq : N = balancedGateCount S R := rfl
  change ∃ sO1, DetSubRun encCircuitOrState circuitOrDone (circuitOrAct mStack mState)
      (circuitOrNext M eStack eState) input subOMax PosMax
      (2 * k * (2 * s + 1) + 6) (circuitOrStart k mStack mState (env, g.val, c.val)) sO1 ∧
    (circuitOrAns sO1 = true ↔ C.orChild g c)
  have hWpos : 0 < W := Nat.succ_pos _
  have hBW : W ≤ B := by
    have h1 : W ≤ 2 ^ W := Nat.lt_two_pow_self.le
    have h2 : 2 ^ W ≤ 3 ^ W := Nat.pow_le_pow_left (by decide) W
    exact (h1.trans h2).trans hBP3
  have hSN : S ≤ N := by have := le_balancedGateCount S R; omega
  have hEncB : ∀ z ≤ B, (encNat z).length ≤ M0 := fun z hz =>
    (length_encNat_le_of_le hz).trans ((length_encNat_le_log2_succ B).trans hLogB)
  have hP3InitSz : (encPow3VecState (pow3VecStart 1 1 0)).length ≤ P3max := by
    have h1 := hEncB 1 (by omega)
    have h0 := hEncB 0 (by omega)
    have hL1 : (encNat 1).length ≤ Nat.log2 B + 1 :=
      (length_encNat_le_of_le (by omega)).trans (length_encNat_le_log2_succ B)
    have hL0 : (encNat 0).length ≤ Nat.log2 B + 1 :=
      (length_encNat_le_of_le (Nat.zero_le B)).trans (length_encNat_le_log2_succ B)
    simp only [pow3VecStart_eq, encPow3VecState_apply, length_encPair, Nat.zero_mod]; omega
  have hMkSz : ∀ stg ans gv cv pU pY iU pSt,
      stg ≤ 7 → gv ≤ B → cv ≤ B → pU ≤ B → pY ≤ B → (encPow3VecState pSt).length ≤ P3max →
      (encCircuitOrState ((stg, ans, gv, cv), env, (pU, pY, iU), pSt)).length ≤ subOMax :=
    fun stg ans gv cv pU pY iU pSt h1 h2 h3 h4 h5 hP =>
      (length_encCircuitOrState_le (hEncB stg (by omega)) (hEncB gv h2) (hEncB cv h3)
        (hEncB pU h4) (hEncB pY h5) hE hP).trans hOMax
  let e := surfaceEquivFin (k := k) eStack eState x s
  have hReadSlice : ∀ u : Fin S,
      let ipU := surfIP mStack mState n u.val
      (if 0 < ipU ∧ ipU ≤ n then input[hlen + (ipU - 1)]? else none) =
        (e.symm u).inputSymbol := by
    intro u ipU
    have h1 := surface_inputSymbol_eq_read eStack eState x s u
    rw [← h1]
    dsimp only [ipU, n]
    by_cases hcond : 0 < surfIP mStack mState x.length u.val ∧
        surfIP mStack mState x.length u.val ≤ x.length
    · simp only [hcond]
      exact hxSlice (surfIP mStack mState x.length u.val - 1) (by omega)
    · simp only [hcond]
      exact (List.getElem?_eq_none le_rfl).symm
  have hPow3CodeLe : ∀ wp : ℕ, pow3VecCode k W P3 wp ≤ P3 ^ k := fun wp => by
    have hrec : ∀ j wp', pow3VecCode j W P3 wp' < P3 ^ j := by
      intro j
      induction j with
      | zero => intro _; simp [pow3VecCode_zero]
      | succ j ih =>
        intro wp'
        simp only [pow3VecCode_succ, pow_succ']
        have hlt1 : 3 ^ (wp' % W) < P3 := Nat.pow_lt_pow_right (by decide) (Nat.mod_lt wp' hWpos)
        have hlt2 : pow3VecCode j W P3 (wp' / W) < P3 ^ j := ih (wp' / W)
        have h1 : P3 * (pow3VecCode j W P3 (wp' / W) + 1) ≤ P3 * P3 ^ j :=
          Nat.mul_le_mul_left P3 hlt2
        rw [Nat.mul_add, mul_one] at h1
        omega
    exact (hrec k wp).le
  have hWpLe : ∀ u : ℕ, surfWp mStack mState k n s u ≤ B := fun u => by
    have hlt : surfWp mStack mState k n s u < W ^ k := by
      rw [surfWp_eq]; exact Nat.mod_lt _ (Nat.pow_pos hWpos)
    have h1 : W ^ k ≤ P3 ^ k := Nat.pow_le_pow_left
      ((Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left (by decide) W)) k
    exact (hlt.le.trans h1).trans hBP3k
  have hSpec := balancedOrClassify_spec
    (e (initBoundedSurface M.withEmptyStackHalt x s))
    (fun v => (e.symm v).IsAcceptingEmpty)
    (fun u v => M.withEmptyStackHalt.BoundedStayStep (e.symm u) (e.symm v))
    (fun u u' v' v => M.withEmptyStackHalt.BoundedPushPopStep
      (e.symm u) (e.symm u') (e.symm v') (e.symm v)) g c
  have hCOr : C.orChild g c ↔
      (balancedCircuitFin (e (initBoundedSurface M.withEmptyStackHalt x s))
        (fun v => (e.symm v).IsAcceptingEmpty)
        (fun u v => M.withEmptyStackHalt.BoundedStayStep (e.symm u) (e.symm v))
        (fun u u' v' v => M.withEmptyStackHalt.BoundedPushPopStep
          (e.symm u) (e.symm u') (e.symm v') (e.symm v)) R).orChild g c := Iff.rfl
  set cl := balancedOrClassify S R g.val c.val
  have hClLe : cl ≤ 4 := balancedOrClassify_le_four S R g.val c.val
  by_cases h0 : cl = 0
  · have hSt : circuitOrStart k mStack mState (env, g.val, c.val) =
        ((7, false, 0, 0), env, (0, 0, none), pow3VecStart 1 1 0) := by
      simp [circuitOrStart_eq, env, show balancedOrClassify S R g.val c.val = 0 from h0]
    refine ⟨((7, false, 0, 0), env, (0, 0, none), pow3VecStart 1 1 0), ?_, ?_⟩
    · rw [hSt]
      exact (DetSubRun.of_done rfl (hMkSz 7 false 0 0 0 0 none _ le_rfl (Nat.zero_le _)
        (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) hP3InitSz)).mono (Nat.zero_le _)
    · simp only [circuitOrAns_eq, Bool.false_eq_true, false_iff]
      exact hSpec.1 h0
  · by_cases h1 : cl = 1
    · have hSt : circuitOrStart k mStack mState (env, g.val, c.val) =
          ((7, true, 0, 0), env, (0, 0, none), pow3VecStart 1 1 0) := by
        simp [circuitOrStart_eq, env, show balancedOrClassify S R g.val c.val = 1 from h1]
      refine ⟨((7, true, 0, 0), env, (0, 0, none), pow3VecStart 1 1 0), ?_, ?_⟩
      · rw [hSt]
        exact (DetSubRun.of_done rfl (hMkSz 7 true 0 0 0 0 none _ le_rfl (Nat.zero_le _)
          (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) hP3InitSz)).mono (Nat.zero_le _)
      · simp only [circuitOrAns_eq, true_iff]
        exact hSpec.2.1 h1
    · by_cases h4 : cl = 4
      · obtain ⟨hv, hAccIff⟩ := hSpec.2.2.2.2 h4
        have ho8 : N - 1 - S =
            2 + (R + 1) * (S * S) + (R + 1) * ((S * S) * (S * S)) +
              R * ((S * S) * (S * S)) + R * (((S * S) * (S * S)) * (S * S)) +
              R * (((S * S) * (S * S)) * S) + R * (((S * S) * (S * S)) * S) := by
          rw [hN_eq]; unfold balancedGateCount; omega
        have hSt : circuitOrStart k mStack mState (env, g.val, c.val) =
            ((7, acceptSurfaceBool mStack mState (c.val - (N - 1 - S)), 0, 0),
              env, (0, 0, none), pow3VecStart 1 1 0) := by
          simp [circuitOrStart_eq, env, show balancedOrClassify S R g.val c.val = 4 from h4]
        refine ⟨((7, acceptSurfaceBool mStack mState (c.val - (N - 1 - S)), 0, 0),
            env, (0, 0, none), pow3VecStart 1 1 0), ?_, ?_⟩
        · rw [hSt]
          exact (DetSubRun.of_done rfl (hMkSz 7 _ 0 0 0 0 none _ le_rfl (Nat.zero_le _)
            (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) hP3InitSz)).mono (Nat.zero_le _)
        · simp only [circuitOrAns_eq]
          rw [hCOr, ho8, hAccIff]
          exact acceptSurfaceBool_iff eStack eState x s ⟨_, hv⟩
      · by_cases h2 : cl = 2
        · obtain ⟨hu, hv, hStayIff⟩ := hSpec.2.2.1 h2
          set u := (g.val - 2) / S
          set v := (g.val - 2) % S
          set wpU := surfWp mStack mState k n s u
          obtain ⟨pEnd, hRunP, hAnsP⟩ := pow3Vec_run k W P3 wpU P3max PosMax B input hWpos rfl
            hB32 hBW hBP3 hBk (hWpLe u) hBP3k
          have hPEndSz : (encPow3VecState pEnd).length ≤ P3max := detSubRun_end_len_le hRunP
          have hPEndDone : pow3VecDone k pEnd = true := hRunP.done_eq_true
          have hpCodeLe : pow3VecAns pEnd ≤ B := by
            rw [hAnsP]; exact (hPow3CodeLe wpU).trans hBP3k
          set ipU := surfIP mStack mState n u
          set symU := if 0 < ipU ∧ ipU ≤ n then input[hlen + (ipU - 1)]? else none
          set ans := stayStepBool M eStack eState n s P3 u v (pow3VecAns pEnd) symU
          have hStep2 : DetSubRun encCircuitOrState circuitOrDone (circuitOrAct mStack mState)
              (circuitOrNext M eStack eState) input subOMax PosMax 1
              ((2, false, g.val, c.val), env, (pow3VecAns pEnd, 0, none), pEnd)
              ((7, ans, 0, 0), env, (0, 0, none), pow3VecStart 1 1 0) := by
            by_cases hcond : 0 < ipU ∧ ipU ≤ n
            · refine DetSubRun.of_readInput (pos := hlen + (ipU - 1))
                (hMkSz 2 false g.val c.val (pow3VecAns pEnd) 0 none pEnd (by omega)
                  (g.isLt.le.trans hBN) (c.isLt.le.trans hBN) hpCodeLe (Nat.zero_le _) hPEndSz)
                rfl (by simp [circuitOrAct_eq, env, u, ipU, n, hcond]) (by omega) ?_
              have hNxt : circuitOrNext M eStack eState
                  (((2, false, g.val, c.val), env, (pow3VecAns pEnd, 0, none), pEnd),
                    input[hlen + (ipU - 1)]?) =
                  ((7, ans, 0, 0), env, (0, 0, none), pow3VecStart 1 1 0) := by
                simp [circuitOrNext_eq, env, u, v, ipU, n, hcond, symU, ans, P3, W]
              rw [hNxt]
              exact DetSubRun.of_done rfl (hMkSz 7 ans 0 0 0 0 none _ le_rfl (Nat.zero_le _)
                (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) hP3InitSz)
            · refine DetSubRun.of_nop
                (hMkSz 2 false g.val c.val (pow3VecAns pEnd) 0 none pEnd (by omega)
                  (g.isLt.le.trans hBN) (c.isLt.le.trans hBN) hpCodeLe (Nat.zero_le _) hPEndSz)
                rfl (by simp [circuitOrAct_eq, env, u, ipU, n, hcond]) ?_
              have hNxt : circuitOrNext M eStack eState
                  (((2, false, g.val, c.val), env, (pow3VecAns pEnd, 0, none), pEnd), none) =
                  ((7, ans, 0, 0), env, (0, 0, none), pow3VecStart 1 1 0) := by
                simp [circuitOrNext_eq, env, u, v, ipU, n, hcond, symU, ans, P3, W]
              rw [hNxt]
              exact DetSubRun.of_done rfl (hMkSz 7 ans 0 0 0 0 none _ le_rfl (Nat.zero_le _)
                (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) hP3InitSz)
          have hStep1 : DetSubRun encCircuitOrState circuitOrDone (circuitOrAct mStack mState)
              (circuitOrNext M eStack eState) input subOMax PosMax 2
              ((1, false, g.val, c.val), env, (0, 0, none), pEnd)
              ((7, ans, 0, 0), env, (0, 0, none), pow3VecStart 1 1 0) :=
            DetSubRun.of_nop
              (hMkSz 1 false g.val c.val 0 0 none pEnd (by omega) (g.isLt.le.trans hBN)
                (c.isLt.le.trans hBN) (Nat.zero_le _) (Nat.zero_le _) hPEndSz)
              rfl rfl (by simp only [circuitOrNext_eq, env, hPEndDone, ↓reduceIte]; exact hStep2)
          have hEmb := DetSubRun.embed
            (emb := fun ps => ((1, false, g.val, c.val), env, (0, 0, none), ps))
            (doneT := circuitOrDone) (actT := circuitOrAct mStack mState)
            (nextT := circuitOrNext M eStack eState) (tMax := subOMax) hRunP
            (fun ps hps => hMkSz 1 false g.val c.val 0 0 none ps (by omega) (g.isLt.le.trans hBN)
              (c.isLt.le.trans hBN) (Nat.zero_le _) (Nat.zero_le _) hps)
            (fun _ _ => rfl) (fun _ _ => rfl)
            (fun ps rep hnd => by simp [circuitOrNext_eq, hnd])
            hStep1
          have hStartEq : circuitOrStart k mStack mState (env, g.val, c.val) =
              ((1, false, g.val, c.val), env, (0, 0, none), pow3VecStart W P3 wpU) := by
            simp [circuitOrStart_eq, env, show balancedOrClassify S R g.val c.val =
              2 from h2, W, P3,
              n, u, wpU]
          refine ⟨((7, ans, 0, 0), env, (0, 0, none), pow3VecStart 1 1 0),
            by
              rw [hStartEq]
              exact hEmb.mono (by
                have h2k : 2 * k * (2 * s + 1) = k * W + k * W := by dsimp only [W]; ring
                omega),
            ?_⟩
          dsimp only [circuitOrAns_eq, ans]
          rw [hCOr, hAnsP,
            show symU = (e.symm ⟨u, hu⟩).inputSymbol from hReadSlice ⟨u, hu⟩,
            hStayIff]
          simpa only [Fin.ext_iff, n, P3, W, wpU, e] using
            stayStepBool_iff M eStack eState x s ⟨u, hu⟩ ⟨v, hv⟩
        · have h3 : cl = 3 := by omega
          obtain ⟨hu, hv, hx, hy, hPPIff⟩ := hSpec.2.2.2.1 h3
          set d := g.val - (2 + (R + 1) * (S * S))
          set uv := d / (S * S)
          set xy := d % (S * S)
          set u := uv / S
          set v := uv % S
          set xG := xy / S
          set y := xy % S
          set wpU := surfWp mStack mState k n s u
          set wpY := surfWp mStack mState k n s y
          obtain ⟨pEndU, hRunPU, hAnsPU⟩ := pow3Vec_run k W P3 wpU P3max PosMax B input hWpos rfl
            hB32 hBW hBP3 hBk (hWpLe u) hBP3k
          obtain ⟨pEndY, hRunPY, hAnsPY⟩ := pow3Vec_run k W P3 wpY P3max PosMax B input hWpos rfl
            hB32 hBW hBP3 hBk (hWpLe y) hBP3k
          have hPUSz : (encPow3VecState pEndU).length ≤ P3max := detSubRun_end_len_le hRunPU
          have hPYSz : (encPow3VecState pEndY).length ≤ P3max := detSubRun_end_len_le hRunPY
          have hPUDone : pow3VecDone k pEndU = true := hRunPU.done_eq_true
          have hPYDone : pow3VecDone k pEndY = true := hRunPY.done_eq_true
          have hpULe : pow3VecAns pEndU ≤ B := by rw [hAnsPU]; exact (hPow3CodeLe wpU).trans hBP3k
          have hpYLe : pow3VecAns pEndY ≤ B := by rw [hAnsPY]; exact (hPow3CodeLe wpY).trans hBP3k
          set ipU := surfIP mStack mState n u
          set ipY := surfIP mStack mState n y
          set symU := if 0 < ipU ∧ ipU ≤ n then input[hlen + (ipU - 1)]? else none
          set symY := if 0 < ipY ∧ ipY ≤ n then input[hlen + (ipY - 1)]? else none
          set ans := pushPopStepBool M eStack eState n s P3 u v xG y
            (pow3VecAns pEndU) (pow3VecAns pEndY) symU symY
          have hStep6 : DetSubRun encCircuitOrState circuitOrDone (circuitOrAct mStack mState)
              (circuitOrNext M eStack eState) input subOMax PosMax 1
              ((6, false, g.val, c.val), env, (pow3VecAns pEndU, pow3VecAns pEndY, symU), pEndY)
              ((7, ans, 0, 0), env, (0, 0, none), pow3VecStart 1 1 0) := by
            have hyDef : ((g.val - (2 + (R + 1) * (S * S))) % (S * S)) % S = y := rfl
            have hipYDef : surfIP mStack mState x.length y = ipY := rfl
            by_cases hcond : 0 < ipY ∧ ipY ≤ n
            · refine DetSubRun.of_readInput (pos := hlen + (ipY - 1))
                (hMkSz 6 false g.val c.val (pow3VecAns pEndU) (pow3VecAns pEndY) symU pEndY
                  (by omega) (g.isLt.le.trans hBN) (c.isLt.le.trans hBN) hpULe hpYLe hPYSz)
                rfl (by
                  simp only [circuitOrAct_eq, env, Nat.reduceEqDiff, ↓reduceIte, hyDef]
                  exact ite_eq_left_iff.mpr fun hn => absurd hcond hn) (by omega) ?_
              have hNxt : circuitOrNext M eStack eState
                  (((6, false, g.val, c.val), env,
                    (pow3VecAns pEndU, pow3VecAns pEndY, symU), pEndY),
                    input[hlen + (ipY - 1)]?) =
                  ((7, ans, 0, 0), env, (0, 0, none), pow3VecStart 1 1 0) := by
                simp only [circuitOrNext_eq, env, Nat.reduceEqDiff, ↓reduceIte]
                change ((7, pushPopStepBool M eStack eState n s P3 u v xG y
                  (pow3VecAns pEndU) (pow3VecAns pEndY) symU
                  (if 0 < ipY ∧ ipY ≤ n then input[hlen + (ipY - 1)]? else none), 0, 0),
                  env, (0, 0, none), pow3VecStart 1 1 0) = _
                simp only [symY, ans]; rfl
              rw [hNxt]
              exact DetSubRun.of_done rfl (hMkSz 7 ans 0 0 0 0 none _ le_rfl (Nat.zero_le _)
                (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) hP3InitSz)
            · refine DetSubRun.of_nop
                (hMkSz 6 false g.val c.val (pow3VecAns pEndU) (pow3VecAns pEndY) symU pEndY
                  (by omega) (g.isLt.le.trans hBN) (c.isLt.le.trans hBN) hpULe hpYLe hPYSz)
                rfl (by
                  simp only [circuitOrAct_eq, env, Nat.reduceEqDiff, ↓reduceIte, hyDef]
                  exact ite_eq_right_iff.mpr fun hp => absurd hp hcond) ?_
              have hNxt : circuitOrNext M eStack eState
                  (((6, false, g.val, c.val), env,
                    (pow3VecAns pEndU, pow3VecAns pEndY, symU), pEndY), none) =
                  ((7, ans, 0, 0), env, (0, 0, none), pow3VecStart 1 1 0) := by
                simp only [circuitOrNext_eq, env, Nat.reduceEqDiff, ↓reduceIte]
                change ((7, pushPopStepBool M eStack eState n s P3 u v xG y
                  (pow3VecAns pEndU) (pow3VecAns pEndY) symU
                  (if 0 < ipY ∧ ipY ≤ n then none else none), 0, 0),
                  env, (0, 0, none), pow3VecStart 1 1 0) = _
                simp only [hcond, ↓reduceIte, symY, ans]; rfl
              rw [hNxt]
              exact DetSubRun.of_done rfl (hMkSz 7 ans 0 0 0 0 none _ le_rfl (Nat.zero_le _)
                (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) hP3InitSz)
          have hStep5 : DetSubRun encCircuitOrState circuitOrDone (circuitOrAct mStack mState)
              (circuitOrNext M eStack eState) input subOMax PosMax 2
              ((5, false, g.val, c.val), env, (pow3VecAns pEndU, pow3VecAns pEndY, none), pEndY)
              ((7, ans, 0, 0), env, (0, 0, none), pow3VecStart 1 1 0) := by
            by_cases hcond : 0 < ipU ∧ ipU ≤ n
            · refine DetSubRun.of_readInput (pos := hlen + (ipU - 1))
                (hMkSz 5 false g.val c.val (pow3VecAns pEndU) (pow3VecAns pEndY) none pEndY
                  (by omega) (g.isLt.le.trans hBN) (c.isLt.le.trans hBN) hpULe hpYLe hPYSz)
                rfl (by simp [circuitOrAct_eq, env, d, uv, u, ipU, n, hcond]) (by omega) ?_
              have hNxt : circuitOrNext M eStack eState
                  (((5, false, g.val, c.val), env,
                    (pow3VecAns pEndU, pow3VecAns pEndY, none), pEndY),
                    input[hlen + (ipU - 1)]?) =
                  ((6, false, g.val, c.val), env,
                    (pow3VecAns pEndU, pow3VecAns pEndY, symU), pEndY) := by
                simp [circuitOrNext_eq, env, d, uv, u, ipU, n, hcond, symU]
              rw [hNxt]
              exact hStep6
            · refine DetSubRun.of_nop
                (hMkSz 5 false g.val c.val (pow3VecAns pEndU) (pow3VecAns pEndY) none pEndY
                  (by omega) (g.isLt.le.trans hBN) (c.isLt.le.trans hBN) hpULe hpYLe hPYSz)
                rfl (by simp [circuitOrAct_eq, env, d, uv, u, ipU, n, hcond]) ?_
              have hNxt : circuitOrNext M eStack eState
                  (((5, false, g.val, c.val), env,
                    (pow3VecAns pEndU, pow3VecAns pEndY, none), pEndY), none) =
                  ((6, false, g.val, c.val), env,
                    (pow3VecAns pEndU, pow3VecAns pEndY, symU), pEndY) := by
                simp [circuitOrNext_eq, env, d, uv, u, ipU, n, hcond, symU]
              rw [hNxt]
              exact hStep6
          have hStep4End : DetSubRun encCircuitOrState circuitOrDone (circuitOrAct mStack mState)
              (circuitOrNext M eStack eState) input subOMax PosMax 3
              ((4, false, g.val, c.val), env, (pow3VecAns pEndU, 0, none), pEndY)
              ((7, ans, 0, 0), env, (0, 0, none), pow3VecStart 1 1 0) :=
            DetSubRun.of_nop
              (hMkSz 4 false g.val c.val (pow3VecAns pEndU) 0 none pEndY (by omega)
                (g.isLt.le.trans hBN) (c.isLt.le.trans hBN) hpULe (Nat.zero_le _) hPYSz)
              rfl rfl (by
                simp only [circuitOrNext_eq, env, Nat.reduceEqDiff, hPYDone, ↓reduceIte]
                exact hStep5)
          have hEmbY := DetSubRun.embed
            (emb := fun ps => ((4, false, g.val, c.val), env, (pow3VecAns pEndU, 0, none), ps))
            (doneT := circuitOrDone) (actT := circuitOrAct mStack mState)
            (nextT := circuitOrNext M eStack eState) (tMax := subOMax) hRunPY
            (fun ps hps => hMkSz 4 false g.val c.val (pow3VecAns pEndU) 0 none ps (by omega)
              (g.isLt.le.trans hBN) (c.isLt.le.trans hBN) hpULe (Nat.zero_le _) hps)
            (fun _ _ => rfl) (fun _ _ => rfl)
            (fun ps rep hnd => by simp [circuitOrNext_eq, hnd])
            hStep4End
          have hNext3 : circuitOrNext M eStack eState
              (((3, false, g.val, c.val), env, (0, 0, none), pEndU), none) =
              ((4, false, g.val, c.val), env, (pow3VecAns pEndU, 0, none),
                pow3VecStart W P3 wpY) := by
            simp only [circuitOrNext_eq, env, Nat.reduceEqDiff, hPUDone, ↓reduceIte,
              d, xy, y, W, P3, n, wpY]
          have hStep3End := DetSubRun.of_nop (done := circuitOrDone)
            (act := circuitOrAct mStack mState) (next := circuitOrNext M eStack eState)
            (hMkSz 3 false g.val c.val 0 0 none pEndU (by omega) (g.isLt.le.trans hBN)
              (c.isLt.le.trans hBN) (Nat.zero_le _) (Nat.zero_le _) hPUSz)
            rfl rfl (hNext3 ▸ hEmbY)
          have hEmbU := DetSubRun.embed
            (emb := fun ps => ((3, false, g.val, c.val), env, (0, 0, none), ps))
            (doneT := circuitOrDone) (actT := circuitOrAct mStack mState)
            (nextT := circuitOrNext M eStack eState) (tMax := subOMax) hRunPU
            (fun ps hps => hMkSz 3 false g.val c.val 0 0 none ps (by omega) (g.isLt.le.trans hBN)
              (c.isLt.le.trans hBN) (Nat.zero_le _) (Nat.zero_le _) hps)
            (fun _ _ => rfl) (fun _ _ => rfl)
            (fun ps rep hnd => by simp [circuitOrNext_eq, hnd])
            hStep3End
          have hStartEq : circuitOrStart k mStack mState (env, g.val, c.val) =
              ((3, false, g.val, c.val), env, (0, 0, none), pow3VecStart W P3 wpU) := by
            simp [circuitOrStart_eq, env, show balancedOrClassify S R g.val c.val =
              3 from h3, W, P3,
              n, d, uv, u, wpU]
          refine ⟨((7, ans, 0, 0), env, (0, 0, none), pow3VecStart 1 1 0),
            by
              rw [hStartEq]
              exact hEmbU.mono (by
                have h2k : 2 * k * (2 * s + 1) = k * W + k * W := by dsimp only [W]; ring
                omega),
            ?_⟩
          dsimp only [circuitOrAns_eq, ans]
          rw [hCOr, hAnsPU, hAnsPY,
            show symU = (e.symm ⟨u, hu⟩).inputSymbol from hReadSlice ⟨u, hu⟩,
            show symY = (e.symm ⟨y, hy⟩).inputSymbol from hReadSlice ⟨y, hy⟩,
            hPPIff]
          simpa only [Fin.ext_iff, n, P3, W, wpU, wpY, e] using
            pushPopStepBool_iff M eStack eState x s ⟨u, hu⟩ ⟨v, hv⟩ ⟨xG, hx⟩ ⟨y, hy⟩

/-! ### 4. Streaming Hash-and-Shift Weight Subroutine Spec (`circuitWeight_run`) -/

private theorem circuitWeight_stage2 (input : List Bool) (subWMax PosMax : ℕ)
    (env : CircuitEnv) (rem0 acc0 g : ℕ)
    (hSz : ∀ rem acc, rem ≤ rem0 → acc ≤ acc0 * (8 * env.2.2.2.2.1 + 1) ^ (rem0 - rem) →
      (encCircuitWeightState ((2, rem, acc, g), env, wordReadDefault)).length ≤ subWMax)
    (hSz3 : (encCircuitWeightState ((3, 0, acc0 * (8 * env.2.2.2.2.1 + 1) ^ rem0, g),
      env, wordReadDefault)).length ≤ subWMax) :
    DetSubRun encCircuitWeightState circuitWeightDone circuitWeightAct circuitWeightNext
      input subWMax PosMax (rem0 + 1)
      ((2, rem0, acc0, g), env, wordReadDefault)
      ((3, 0, acc0 * (8 * env.2.2.2.2.1 + 1) ^ rem0, g), env, wordReadDefault) := by
  set γ := 8 * env.2.2.2.2.1 + 1
  have hloop : ∀ (rem j : ℕ), rem + j = rem0 →
      DetSubRun encCircuitWeightState circuitWeightDone circuitWeightAct circuitWeightNext
        input subWMax PosMax (rem + 1)
        ((2, rem, acc0 * γ ^ j, g), env, wordReadDefault)
        ((3, 0, acc0 * γ ^ rem0, g), env, wordReadDefault) := by
    intro rem
    induction rem with
    | zero =>
      intro j hj
      have hjeq : j = rem0 := by omega
      subst hjeq
      refine DetSubRun.of_nop (hSz 0 (acc0 * γ ^ j) (Nat.zero_le _) (by simp [γ])) rfl rfl ?_
      simp only [circuitWeightNext_eq, Nat.reduceEqDiff, lt_irrefl, ↓reduceIte]
      exact DetSubRun.of_done rfl hSz3
    | succ rem ih =>
      intro j hj
      have hmul : acc0 * γ ^ j * γ = acc0 * γ ^ (j + 1) := by rw [pow_succ]; ring
      rw [show rem + 1 + 1 = (rem + 1) + 1 by omega]
      refine DetSubRun.of_nop
        (hSz (rem + 1) (acc0 * γ ^ j) (by omega) (by rw [show rem0 - (rem + 1) = j by omega]))
        rfl rfl ?_
      simp only [circuitWeightNext_eq, Nat.reduceEqDiff, Nat.succ_pos, Nat.add_sub_cancel,
        ↓reduceIte]
      have hEq : acc0 * γ ^ j * (8 * env.2.2.2.2.1 + 1) = acc0 * γ ^ (j + 1) := hmul
      rw [hEq]
      exact ih (j + 1) (by omega)
  simpa using hloop rem0 0 (by omega)

theorem circuitWeight_run {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (x : List Bool) (s tVal : ℕ)
    (input : List Bool) (hlen Δ b m cand pr r : ℕ) (isEval : Bool) (hs : List ℕ)
    (subWMax PosMax M0 Emax WrMax : ℕ)
    (_hΔ : 1 ≤ Δ) (hr : 1 ≤ r)
    (hPr : pr = cwPrime (balancedGateCount (surfCard mStack mState k x.length s)
      (compiledRounds tVal)) r)
    (hmEq : hs.length = m)
    (hhsLt : ∀ h ∈ hs, h < 2 ^ b)
    (hhsDrop : ∀ i < hs.length, ∃ rest,
      input.drop (hlen + x.length + i * b) = encodeHashWord b (hs.getD i 0) ++ rest)
    (hPos : hlen + x.length + m * b ≤ PosMax)
    (hE : (encCircuitEnv ((hlen, x.length, Δ, b, m),
      (cand, s, 3 ^ (2 * s + 1), compiledRounds tVal, surfCard mStack mState k x.length s,
        balancedGateCount (surfCard mStack mState k x.length s) (compiledRounds tVal)),
      (initSurfaceCode mStack mState k x.length s (eState M.q₀).val, pr, r, isEval))).length ≤ Emax)
    (hDefW : (encWordReadState wordReadDefault).length ≤ WrMax)
    (hWordSz : ∀ off bit val, off ≤ hlen + x.length + m * b → bit ≤ b → val < 2 ^ bit →
      (encWordReadState (off, bit, b, val, 2 ^ bit)).length ≤ WrMax)
    (hWMax : 32 * M0 + 4 * Emax + 4 * WrMax + 32 ≤ subWMax)
    (h3M0 : (encNat 3).length ≤ M0) (hΔM0 : (encNat Δ).length ≤ M0)
    (hNM0 : (encNat (balancedGateCount (surfCard mStack mState k x.length s)
      (compiledRounds tVal))).length ≤ M0)
    (hAccM0 : (encNat (r * (8 * r + 1) ^ Δ)).length ≤ M0) :
    let N := balancedGateCount (surfCard mStack mState k x.length s) (compiledRounds tVal)
    let env := circuitBackendEnv (mStack := mStack) M eState x.length s tVal hlen Δ b m cand pr r
      isEval
    let C := auxPDACircuit M eStack eState x s tVal
    let hsEff := if isEval then hs else hs ++ [cand]
    ∀ g : Fin N,
      ∃ sW1, DetSubRun encCircuitWeightState circuitWeightDone circuitWeightAct circuitWeightNext
          input subWMax PosMax (b + Δ + 4) (circuitWeightStart (env, g.val)) sW1 ∧
        circuitWeightAns sW1 = circuitWeight C Δ r hsEff g := by
  intro N env C hsEff g
  let R := compiledRounds tVal
  let S := surfCard mStack mState k x.length s
  let startID := initSurfaceCode mStack mState k x.length s (eState M.q₀).val
  set mEff := if isEval then m else m + 1
  have hLenEff : hsEff.length = mEff := by
    dsimp only [hsEff, mEff]; cases isEval <;> simp [hmEq]
  have hB : ∀ stg rp acc gv wSt, stg ≤ 3 → rp ≤ Δ → acc ≤ r * (8 * r + 1) ^ Δ → gv ≤ N →
      (encWordReadState wSt).length ≤ WrMax →
      (encCircuitWeightState ((stg, rp, acc, gv), env, wSt)).length ≤ subWMax :=
    fun stg rp acc gv wSt h1 h2 h3 h4 hW =>
      (length_encCircuitWeightState_le ((length_encNat_le_of_le h1).trans h3M0)
        ((length_encNat_le_of_le h2).trans hΔM0) ((length_encNat_le_of_le h3).trans hAccM0)
        ((length_encNat_le_of_le h4).trans hNM0) hE hW).trans hWMax
  have hStartEq : startID = (surfaceEquivFin eStack eState x s
      (initBoundedSurface M.withEmptyStackHalt x s)).val :=
    (surfaceEquivFin_init M eStack eState x s).symm
  have hInfoEq : balancedGateInfo S R startID g.val = gateKindTuple C g := by
    rw [hStartEq]; exact balancedGateInfo_eq_gateKindTuple _ _ _ _ g
  rcases hgt : gateKindTuple C g with ⟨gl, gt, gc1, gc2⟩
  obtain ⟨hgl, _, _, _⟩ := gateKindTuple_bounds C g hgt
  have hIsAnd : (gt = 2 ∨ gt = 3) ↔ isAndGate C g = true := by
    rw [gateKindTuple_eq] at hgt
    rw [isAndGate_eq]
    cases hk : C.kind g with
    | leaf b =>
      cases b <;> (simp only [hk, Prod.mk.injEq] at hgt; simp [← hgt.2.1])
    | and inp => cases inp <;> (simp only [hk, Prod.mk.injEq] at hgt; simp [hgt.2.1])
    | or => simp only [hk, Prod.mk.injEq] at hgt; simp [← hgt.2.1]
  have hAndLv : gl / 2 = C.andLevel g := by rw [hgl]; rfl
  have hInfoVal : balancedGateInfo S R startID g.val = (gl, gt, gc1, gc2) := hInfoEq.trans hgt
  by_cases hcond : (gt = 2 ∨ gt = 3) ∧ 0 < Δ ∧ gl / 2 < mEff * Δ
  · have ⟨hAndT, _, hLvLt⟩ := hcond
    set lv := gl / 2
    set i1 := lv / Δ
    set i0 := lv % Δ
    have hi0_lt : i0 < Δ := Nat.mod_lt lv (by omega)
    have hi1_lt : i1 < mEff := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hLvLt)
    have hseedEq : hsEff.getD i1 0 = if i1 < m then hs.getD i1 0 else cand := by
      dsimp only [hsEff, mEff] at hi1_lt ⊢
      cases isEval
      · simp only [Bool.false_eq_true, ↓reduceIte] at hi1_lt ⊢
        by_cases hlt : i1 < m
        · simp [hlt, List.getD_eq_getElem?_getD, List.getElem?_append_left (hmEq.symm ▸ hlt)]
        · have heq : i1 = m := by omega
          simp [heq, List.getD_eq_getElem?_getD, ← hmEq]
      · simp only [↓reduceIte] at hi1_lt ⊢
        simp [hi1_lt]
    set seed := if i1 < m then hs.getD i1 0 else cand
    set hVal := cwHashWithPrime pr r seed g.val
    have hhVal_le : hVal ≤ r := (cwHashWithPrime_lt pr (by omega) seed g.val).le
    have hWfinal : circuitWeight C Δ r hsEff g = hVal * (8 * r + 1) ^ i0 := by
      rw [circuitWeight_eq, circuitGamma_eq]
      dsimp only
      have hcond' : (isAndGate C g && decide (0 < Δ) && decide (C.andLevel g < hsEff.length * Δ)) =
          true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, hIsAnd.mp hAndT, hLenEff, ← hAndLv]
        exact ⟨⟨trivial, by omega⟩, hLvLt⟩
      rw [hcond']
      simp only [↓reduceIte, ← hAndLv, hseedEq, hPr, cwHashWithPrime_eq_cwHashBits,
        hVal, seed, i1, i0, lv]
    have hSt2 := circuitWeight_stage2 input subWMax PosMax env i0 hVal g.val
      (fun rem acc hrem hacc =>
        hB 2 rem acc g.val wordReadDefault (by omega) (hrem.trans hi0_lt.le)
          (hacc.trans (Nat.mul_le_mul hhVal_le (Nat.pow_le_pow_right (by omega) (by omega))))
          g.isLt.le hDefW)
      (hB 3 0 (hVal * (8 * r + 1) ^ i0) g.val wordReadDefault le_rfl (Nat.zero_le _)
        (Nat.mul_le_mul hhVal_le (Nat.pow_le_pow_right (by omega) hi0_lt.le)) g.isLt.le hDefW)
    by_cases hi1 : i1 < m
    · obtain ⟨rest, hdrop⟩ := hhsDrop i1 (hmEq.symm ▸ hi1)
      have hmem : hs.getD i1 0 ∈ hs := by
        rw [List.getD_eq_getElem _ _ (hmEq.symm ▸ hi1)]; exact List.getElem_mem _
      have hlt2b : hs.getD i1 0 < 2 ^ b := hhsLt _ hmem
      have hoffLe : hlen + x.length + i1 * b + b ≤ hlen + x.length + m * b := by
        have h1 : (i1 + 1) * b ≤ m * b := Nat.mul_le_mul_right b hi1
        have h2 : (i1 + 1) * b = i1 * b + b := by ring
        omega
      obtain ⟨sw0, hWRun0, hWAns0, hsw0Sz⟩ := wordRead_run_encodeHashWord_sz input rest
        (hlen + x.length + i1 * b) b (hs.getD i1 0) WrMax PosMax hdrop hlt2b (hoffLe.trans hPos)
        fun bit hbit val hval => hWordSz (hlen + x.length + i1 * b) bit val (by omega) hbit hval
      have hsw0Done : wordReadDone sw0 = true := hWRun0.done_eq_true
      have hValEq : cwHashWithPrime pr r (wordReadAns sw0) g.val = hVal := by
        simp [hWAns0, hVal, seed, hi1]
      have hStep1 : DetSubRun encCircuitWeightState circuitWeightDone circuitWeightAct
          circuitWeightNext input subWMax PosMax (i0 + 1 + 1)
          ((1, i0, 0, g.val), env, sw0)
          ((3, 0, hVal * (8 * r + 1) ^ i0, g.val), env, wordReadDefault) :=
        DetSubRun.of_nop
          (hB 1 i0 0 g.val sw0 (by omega) hi0_lt.le (Nat.zero_le _) g.isLt.le hsw0Sz) rfl
          (by
            have hge : sw0.2.2.1 ≤ sw0.2.1 := by simpa [wordReadDone_eq] using hsw0Done
            simp [circuitWeightAct_eq, wordReadAct_eq, Nat.not_lt.mpr hge])
          (by simp only [circuitWeightNext_eq, env, hsw0Done, ↓reduceIte, hValEq]; exact hSt2)
      have hEmb := DetSubRun.embed
        (emb := fun ws => ((1, i0, 0, g.val), env, ws))
        (doneT := circuitWeightDone) (actT := circuitWeightAct) (nextT := circuitWeightNext)
        (tMax := subWMax) hWRun0
        (fun ws hws => hB 1 i0 0 g.val ws (by omega) hi0_lt.le (Nat.zero_le _) g.isLt.le hws)
        (fun _ _ => rfl) (fun _ _ => rfl)
        (fun ws rep hnd => by simp [circuitWeightNext_eq, hnd])
        hStep1
      have hcondUnf : (gt = 2 ∨ gt = 3) ∧ 0 < Δ ∧
          gl / 2 < (if isEval = true then m else m + 1) * Δ := hcond
      have hStartEqW : circuitWeightStart (env, g.val) =
          ((1, i0, 0, g.val), env, wordReadStart (hlen + x.length + i1 * b) b) := by
        rw [circuitWeightStart_eq]; dsimp only [env]
        rw [hInfoVal]
        simp only [hcondUnf.1, hcondUnf.2.1, hcondUnf.2.2, and_self, hi1, ↓reduceIte, lv, i1, i0]
      refine ⟨_, by rw [hStartEqW]; exact hEmb.mono (by omega), ?_⟩
      rw [hWfinal]; rfl
    · have hValEq : cwHashWithPrime pr r cand g.val = hVal := by simp [hVal, seed, hi1]
      have hcondUnf : (gt = 2 ∨ gt = 3) ∧ 0 < Δ ∧
          gl / 2 < (if isEval = true then m else m + 1) * Δ := hcond
      have hStartEqW : circuitWeightStart (env, g.val) =
          ((2, i0, hVal, g.val), env, wordReadDefault) := by
        rw [circuitWeightStart_eq]; dsimp only [env]
        rw [hInfoVal]
        simp only [hcondUnf.1, hcondUnf.2.1, hcondUnf.2.2, and_self, hi1, ↓reduceIte, lv, i1, i0,
          hValEq]
      refine ⟨_, by rw [hStartEqW]; exact hSt2.mono (by omega), ?_⟩
      rw [hWfinal]; rfl
  · have hStartEqW : circuitWeightStart (env, g.val) =
        ((3, 0, 0, g.val), env, wordReadDefault) := by
      rw [circuitWeightStart_eq]; dsimp only [env]
      rw [hInfoVal]; simp only [hcond, ↓reduceIte, mEff]
    have hW0 : circuitWeight C Δ r hsEff g = 0 := by
      rw [circuitWeight_eq]; dsimp only
      have hcondF : (isAndGate C g && decide (0 < Δ) &&
          decide (C.andLevel g < hsEff.length * Δ)) = false := by
        by_contra ht
        have htrue : (isAndGate C g && decide (0 < Δ) &&
            decide (C.andLevel g < hsEff.length * Δ)) = true :=
          Bool.eq_true_of_not_eq_false ht
        simp only [Bool.and_eq_true, decide_eq_true_eq, hLenEff, ← hAndLv] at htrue
        exact hcond ⟨hIsAnd.mpr htrue.1.1, htrue.1.2, htrue.2⟩
      simp only [hcondF, Bool.false_eq_true, ↓reduceIte]
    refine ⟨_, by
        rw [hStartEqW]
        exact (DetSubRun.of_done rfl (hB 3 0 0 g.val wordReadDefault le_rfl (Nat.zero_le _)
          (Nat.zero_le _) g.isLt.le hDefW)).mono (Nat.zero_le _),
      by rw [hW0]; rfl⟩

/-! ### 5. Initializer Execution Specs (`circuitInit_run_any`, `circuitInit_run_valid`) -/

private theorem circuitInit_halving {k mStack mState q0Code cSpace At Dt cHash cCap : ℕ}
    {ΔFn : ℕ → ℕ} {input : List Bool} {subSmax PosMax remSteps : ℕ}
    (mk : ℕ → ℕ → CircuitInitState) (v0 : ℕ) (sEnd : CircuitInitState)
    (hDone : ∀ v cnt, circuitInitDone (mk v cnt) = false)
    (hAct : ∀ v cnt, circuitInitAct (mk v cnt) = .nop)
    (hNext : ∀ v cnt, 1 < v →
      circuitInitNext k mStack mState q0Code cSpace At Dt cHash cCap ΔFn (mk v cnt, none) =
        mk (v / 2) (cnt + 1))
    (hSz : ∀ v cnt, v ≤ v0 → cnt ≤ Nat.log2 v0 + 1 →
      (encCircuitInitState (mk v cnt)).length ≤ subSmax)
    (hCont : ∀ v1 ≤ 1,
      DetSubRun encCircuitInitState circuitInitDone circuitInitAct
        (circuitInitNext k mStack mState q0Code cSpace At Dt cHash cCap ΔFn)
        input subSmax PosMax remSteps (mk v1 (Nat.log2 v0 + 1)) sEnd) :
    DetSubRun encCircuitInitState circuitInitDone circuitInitAct
      (circuitInitNext k mStack mState q0Code cSpace At Dt cHash cCap ΔFn)
      input subSmax PosMax (Nat.log2 v0 + remSteps) (mk v0 1) sEnd := by
  have hloop : ∀ (j v cnt : ℕ), Nat.log2 v = j → v ≤ v0 → j + cnt = Nat.log2 v0 + 1 →
      DetSubRun encCircuitInitState circuitInitDone circuitInitAct
        (circuitInitNext k mStack mState q0Code cSpace At Dt cHash cCap ΔFn)
        input subSmax PosMax (j + remSteps) (mk v cnt) sEnd := by
    intro j
    induction j with
    | zero =>
      intro v cnt hj _ hsum
      have hv1 : v ≤ 1 := by
        by_contra hgt
        have h1 : 1 ≤ Nat.log2 v := by
          rw [Nat.log2_eq_log_two]; exact Nat.le_log_of_pow_le (by decide) (by omega)
        omega
      have hc : cnt = Nat.log2 v0 + 1 := by omega
      subst hc; simpa using hCont v hv1
    | succ j ih =>
      intro v cnt hj hv hsum
      have hv1 : 1 < v := by
        by_contra hle
        have h0 : Nat.log2 v = 0 := by
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : v ≤ 1) with rfl | rfl <;> decide
        omega
      have hlog2 : Nat.log2 (v / 2) = j := by
        have h1 := Nat.log2_eq_log_two (n := v)
        have h2 := Nat.log2_eq_log_two (n := v / 2)
        have h3 := Nat.log_div_base 2 v
        omega
      rw [show j + 1 + remSteps = (j + remSteps) + 1 by omega]
      refine DetSubRun.of_nop (hSz v cnt hv (by omega)) (hDone v cnt) (hAct v cnt) ?_
      rw [hNext v cnt hv1]
      exact ih (v / 2) (cnt + 1) hlog2 ((Nat.div_le_self v 2).trans hv) (by omega)
  simpa using hloop (Nat.log2 v0) v0 1 rfl le_rfl (by omega)

private theorem circuitInit_stage2 {k mStack mState q0Code cSpace At Dt cHash cCap : ℕ}
    {ΔFn : ℕ → ℕ} {input : List Bool} {subSmax PosMax remSteps : ℕ}
    (hSt : HCHdrReadState) (pSt : PrimeSearchState) (s : ℕ) (sEnd : CircuitInitState)
    (hSz : ∀ rem cur, rem ≤ 2 * s + 1 → cur ≤ 3 ^ (2 * s + 1) →
      (encCircuitInitState ((2, false), hSt, pSt, ((rem, 0, s, cur, 0), (0, 0, 0, 1, 1)))).length ≤
        subSmax)
    (hCont : DetSubRun encCircuitInitState circuitInitDone circuitInitAct
      (circuitInitNext k mStack mState q0Code cSpace At Dt cHash cCap ΔFn)
      input subSmax PosMax remSteps
      ((2, false), hSt, pSt, ((0, 0, s, 3 ^ (2 * s + 1), 0), (0, 0, 0, 1, 1))) sEnd) :
    DetSubRun encCircuitInitState circuitInitDone circuitInitAct
      (circuitInitNext k mStack mState q0Code cSpace At Dt cHash cCap ΔFn)
      input subSmax PosMax ((2 * s + 1) + remSteps)
      ((2, false), hSt, pSt, ((2 * s + 1, 0, s, 1, 0), (0, 0, 0, 1, 1))) sEnd := by
  have hloop : ∀ (rem j : ℕ), rem + j = 2 * s + 1 →
      DetSubRun encCircuitInitState circuitInitDone circuitInitAct
        (circuitInitNext k mStack mState q0Code cSpace At Dt cHash cCap ΔFn)
        input subSmax PosMax (rem + remSteps)
        ((2, false), hSt, pSt, ((rem, 0, s, 3 ^ j, 0), (0, 0, 0, 1, 1))) sEnd := by
    intro rem
    induction rem with
    | zero =>
      intro j hj
      have hjeq : j = 2 * s + 1 := by omega
      subst hjeq; simpa using hCont
    | succ rem ih =>
      intro j hj
      have h3 : 3 * 3 ^ j = 3 ^ (j + 1) := by rw [pow_succ']
      rw [show rem + 1 + remSteps = (rem + remSteps) + 1 by omega]
      refine DetSubRun.of_nop
        (hSz (rem + 1) (3 ^ j) (by omega) (Nat.pow_le_pow_right (by decide) (by omega)))
        rfl rfl ?_
      simp only [circuitInitNext_eq, Nat.reduceEqDiff, Nat.succ_pos, Nat.add_sub_cancel, h3,
        ↓reduceIte]
      exact ih (j + 1) (by omega)
  simpa using hloop (2 * s + 1) 0 (by omega)

private theorem initSurfaceCode_lt_surfCard (mStack mState k n s q0Code : ℕ)
    (hq0Lt : q0Code < mState) :
    initSurfaceCode mStack mState k n s q0Code < surfCard mStack mState k n s := by
  have hWpos : 0 < 2 * s + 1 := Nat.succ_pos _
  have hCtc : constTupleCode k (2 * s + 1) s < (2 * s + 1) ^ k :=
    constTupleCode_lt k (2 * s + 1) s (by omega)
  have hP3kPos : 1 ≤ (3 ^ (2 * s + 1)) ^ k := Nat.one_le_pow _ _ (Nat.pow_pos (by decide))
  set A := constTupleCode k (2 * s + 1) s
  set Z := (2 * s + 1) ^ k * (3 ^ (2 * s + 1)) ^ k
  have h1 : A < Z := lt_of_lt_of_le hCtc (Nat.le_mul_of_pos_right _ hP3kPos)
  have h2 : 1 + (n + 2) * A < (n + 2) * Z := by nlinarith
  have h3 : (q0Code + 2) + (mState + 2) * (1 + (n + 2) * A) < (mState + 2) * ((n + 2) * Z) := by
    nlinarith
  have h4 : 3 * ((mStack + 1) * ((q0Code + 2) + (mState + 2) * (1 + (n + 2) * A))) <
      3 * ((mStack + 1) * ((mState + 2) * ((n + 2) * Z))) := by
    have : 1 ≤ mStack + 1 := Nat.succ_pos _
    nlinarith
  exact h4

/-- Shared continuation of `CircuitInitState` after `HCHdrReadState` finishes at `hS1`. -/
theorem circuitInit_from_hdr (k mStack mState q0Code cSpace At Dt cHash cCap : ℕ)
    (ΔFn : ℕ → ℕ) (input : List Bool) (Bmax subSmax PosMax tPrime : ℕ) (hS1 : HCHdrReadState)
    (hHdrDone : hcHdrDone hS1 = true)
    (hInLen : hcHdrInputLen hS1 = input.length)
    (hInLog : hcHdrLogLen hS1 = Nat.log2 input.length + 1)
    (hq0Lt : q0Code < mState)
    (hB_ge : ∀ n ≤ input.length,
      let s := cSpace * (Nat.log2 n + 1)
      let P3 := 3 ^ (2 * s + 1)
      let tVal := At * (n + 1) ^ Dt
      let R := compiledRounds tVal
      let S := surfCard mStack mState k n s
      let N := balancedGateCount S R
      let r := (N + 1) ^ 5
      2 * cwPrimeBase N r ≤ Bmax ∧ 4 * (cwPrimeBase N r) ^ 2 + 4 ≤ tPrime ∧
      4 ≤ Bmax ∧ 4 * tVal + 3 ≤ Bmax ∧ P3 ≤ Bmax ∧ N ≤ Bmax ∧ r ≤ Bmax)
    (hB_def : 4 ≤ Bmax)
    (hHdrSz :
      let cap := cCap * (Nat.log2 input.length + 1) + 20
      let Hmax := 64 * (Nat.log2 (input.length + 24 * cap + 30) + 1) + 64 * (cap + 2) + 128
      (encHCHdrReadState hS1).length ≤ Hmax)
    (hSz :
      let cap := cCap * (Nat.log2 input.length + 1) + 20
      let Hmax := 64 * (Nat.log2 (input.length + 24 * cap + 30) + 1) + 64 * (cap + 2) + 128
      let Pmax := 8 * (Nat.log2 Bmax + 1) + 8
      64 * (Nat.log2 Bmax + 1) + 4 * Hmax + 4 * Pmax + 64 ≤ subSmax) :
    let L := Nat.log2 input.length + 1
    let n := hcHdrN hS1
    let Δ := hcHdrDelta hS1
    let b := hcHdrB hS1
    let m := hcHdrM hS1
    let hlen := hcHdrHlen hS1
    let isEval := hcHdrIsEval hS1
    let s := cSpace * (Nat.log2 n + 1)
    let P3 := 3 ^ (2 * s + 1)
    let tVal := At * (n + 1) ^ Dt
    let R := compiledRounds tVal
    let ℓ := R + 2
    let S := surfCard mStack mState k n s
    let N := balancedGateCount S R
    let startID := initSurfaceCode mStack mState k n s q0Code
    let bitsN := Nat.log2 N + 1
    let mEff := if isEval then m else m + 1
    let blk := min ℓ (mEff * Δ)
    let r := (N + 1) ^ 5
    ∃ s1, DetSubRun encCircuitInitState circuitInitDone circuitInitAct
        (circuitInitNext k mStack mState q0Code cSpace At Dt cHash cCap ΔFn)
        input subSmax PosMax (4 * Bmax + tPrime + 20)
        ((0, false), hS1, (2, 2, false), ((0, 1, 0, 1, 0), (0, 0, 0, 1, 1))) s1 ∧
      s1.2.1 = hS1 ∧
      (circuitInitOk s1 = true ↔
        hcHdrOk hS1 = true ∧ n ≤ input.length ∧ 1 ≤ Δ ∧ Δ ≤ ΔFn n ∧ 1 ≤ b ∧
        b ≤ cHash * L ∧ hlen + n + m * b ≤ input.length ∧ mEff ≤ ℓ ∧
        (isEval = true → ℓ ≤ m * Δ)) ∧
      (circuitInitOk s1 = true →
        circuitInitParams s1 =
          ((N, bitsN, 2 * blk, if isEval then 2 else 0, if isEval then N - 1 else 0, 0),
           ((hlen, n, Δ, b, m), (hcHdrCand hS1, s, P3, R, S, N),
            (startID, cwPrime N r, r, isEval)))) := by
  intro L n Δ b m hlen isEval s P3 tVal R ℓ S N startID bitsN mEff blk r
  set cap := cCap * L + 20
  set Hmax := 64 * (Nat.log2 (input.length + 24 * cap + 30) + 1) + 64 * (cap + 2) + 128
  set Pmax := 8 * (Nat.log2 Bmax + 1) + 8
  have hDefP : (encPrimeSearchState (2, 2, false)).length ≤ Pmax :=
    length_encPrimeSearchState_le (by omega) (by omega)
  have hMkSz : ∀ stg ok hSt pSt vTmp cnt s' P3' R' S' N' stID' bN' r',
      stg ≤ 6 → vTmp ≤ Bmax → cnt ≤ Bmax → s' ≤ Bmax → P3' ≤ Bmax → R' ≤ Bmax →
      S' ≤ Bmax → N' ≤ Bmax → stID' ≤ Bmax → bN' ≤ Bmax → r' ≤ Bmax →
      (encHCHdrReadState hSt).length ≤ Hmax → (encPrimeSearchState pSt).length ≤ Pmax →
      (encCircuitInitState ((stg, ok), hSt, pSt,
        ((vTmp, cnt, s', P3', R'), (S', N', stID', bN', r')))).length ≤ subSmax :=
    fun stg ok hSt pSt vTmp cnt s' P3' R' S' N' stID' bN' r'
      h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hH hP =>
      (length_encCircuitInitState_le hB_def (by omega) h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 hH hP).trans
        hSz
  have hSzS0 : (encCircuitInitState ((0, false), hS1, (2, 2, false),
      ((0, 1, 0, 1, 0), (0, 0, 0, 1, 1)))).length ≤ subSmax :=
    hMkSz 0 false hS1 (2, 2, false) 0 1 0 1 0 0 0 0 1 1 (by omega) (Nat.zero_le _) (by omega)
      (Nat.zero_le _) (by omega) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      (by omega) (by omega) hHdrSz hDefP
  have hSzFail : (encCircuitInitState ((6, false), hS1, (2, 2, false),
      ((0, 1, 0, 1, 0), (0, 0, 0, 1, 1)))).length ≤ subSmax :=
    hMkSz 6 false hS1 (2, 2, false) 0 1 0 1 0 0 0 0 1 1 le_rfl (Nat.zero_le _) (by omega)
      (Nat.zero_le _) (by omega) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      (by omega) (by omega) hHdrSz hDefP
  have hAct0 : circuitInitAct ((0, false), hS1, (2, 2, false),
      ((0, 1, 0, 1, 0), (0, 0, 0, 1, 1))) = .nop := by
    have h4 : 4 ≤ hS1.1.1 := by simpa [hcHdrDone_eq] using hHdrDone
    have h0 : hS1.1.1 ≠ 0 := by omega
    have h23 : ¬ (hS1.1.1 = 2 ∨ hS1.1.1 = 3) := by omega
    simp [circuitInitAct_eq, hcHdrAct_eq, h0, h23]
  set ok0 : Bool := hcHdrOk hS1 && decide (n ≤ input.length) && decide (1 ≤ Δ) &&
    decide (Δ ≤ ΔFn n) && decide (1 ≤ b) && decide (b ≤ cHash * L) &&
    decide (hlen + n + m * b ≤ input.length)
  by_cases hok0 : ok0 = true
  · have hok0' := hok0
    simp only [ok0, Bool.and_eq_true, decide_eq_true_eq] at hok0'
    obtain ⟨⟨⟨⟨⟨⟨hHOk, hnLe⟩, hΔ1⟩, hΔFn⟩, hb1⟩, hbLe⟩, hInB⟩ := hok0'
    obtain ⟨hPB, htP, _, htValB, hP3B, hNB, hrB⟩ := hB_ge n hnLe
    change 4 * (cwPrimeBase N r) ^ 2 + 4 ≤ tPrime at htP
    change 4 * tVal + 3 ≤ Bmax at htValB
    change P3 ≤ Bmax at hP3B
    change N ≤ Bmax at hNB
    change r ≤ Bmax at hrB
    have hW_P3 : 2 * s + 1 ≤ P3 :=
      (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left (by decide) _)
    have hW_B : 2 * s + 1 ≤ Bmax := hW_P3.trans hP3B
    have hs_B : s ≤ Bmax := by omega
    have hSB : S ≤ Bmax := by have := le_balancedGateCount S R; change S + 3 ≤ N at this; omega
    have hnB : n ≤ Bmax := by
      have h1 := n_add_two_le_surfCard mStack mState k n s; change n + 2 ≤ S at h1; omega
    have hL0B : Nat.log2 n + 1 ≤ Bmax := by
      have h1 := Nat.log2_le_self n; have h2 := n_add_two_le_surfCard mStack mState k n s
      change n + 2 ≤ S at h2; omega
    have hRB : R ≤ Bmax := by
      have hS2 : 4 ≤ S * S := by
        have h1 := n_add_two_le_surfCard mStack mState k n s; change n + 2 ≤ S at h1; nlinarith
      have h1 : 2 + (R + 1) * (S * S) ≤ N := by dsimp only [N]; unfold balancedGateCount; omega
      have h2 : (R + 1) * 4 ≤ (R + 1) * (S * S) := Nat.mul_le_mul_left _ hS2
      omega
    have hRcntB : Nat.log2 (4 * tVal + 3) + 1 ≤ Bmax := by
      have : Nat.log2 (4 * tVal + 3) + 1 ≤ R := by
        dsimp only [R]; unfold compiledRounds roundsForSize; omega
      exact this.trans hRB
    have hBN_B : bitsN ≤ Bmax := by
      have h1 : Nat.log2 N ≤ N := Nat.log2_le_self N
      have h2 : N + 1 ≤ r := by
        have h3 : N + 1 ≤ (N + 1) ^ 5 := Nat.le_self_pow (by decide) (N + 1)
        exact h3
      dsimp only [bitsN]; omega
    have hStartLt : startID < S := initSurfaceCode_lt_surfCard mStack mState k n s q0Code hq0Lt
    have hStartB : startID ≤ Bmax := hStartLt.le.trans hSB
    by_cases hok1 : mEff ≤ ℓ ∧ (isEval = true → ℓ ≤ m * Δ)
    · obtain ⟨hmEffLe, hEvLe⟩ := hok1
      have hok1B : (decide (mEff ≤ ℓ) && (if isEval = true then decide (ℓ ≤ m * Δ) else true)) =
          true := by
        cases hev : isEval <;> simp [hmEffLe, hEvLe, hev]
      obtain ⟨pEnd, hPRun, hPAns, hPEndSz⟩ := primeSearch_run_sz input N r Pmax PosMax
        (fun cand h1 d h2 _ => length_encPrimeSearchState_le (h1.trans hPB) (h2.trans hPB))
      have hPEndDone : primeSearchDone pEnd = true := hPRun.done_eq_true
      set sEnd : CircuitInitState :=
        ((6, true), hS1, pEnd, ((0, 0, s, P3, R), (S, N, startID, bitsN, r)))
      have hSt5End : DetSubRun encCircuitInitState circuitInitDone circuitInitAct
          (circuitInitNext k mStack mState q0Code cSpace At Dt cHash cCap ΔFn)
          input subSmax PosMax 1
          ((5, false), hS1, pEnd, ((0, 0, s, P3, R), (S, N, startID, bitsN, r))) sEnd :=
        DetSubRun.of_nop
          (hMkSz 5 false hS1 pEnd 0 0 s P3 R S N startID bitsN r (by omega) (Nat.zero_le _)
            (Nat.zero_le _) hs_B hP3B hRB hSB hNB hStartB hBN_B hrB hHdrSz hPEndSz) rfl rfl
          (by
            simp only [circuitInitNext_eq, Nat.reduceEqDiff, hPEndDone, ↓reduceIte]
            exact DetSubRun.of_done rfl
              (hMkSz 6 true hS1 pEnd 0 0 s P3 R S N startID bitsN r le_rfl (Nat.zero_le _)
                (Nat.zero_le _) hs_B hP3B hRB hSB hNB hStartB hBN_B hrB hHdrSz hPEndSz))
      have hSt5 := DetSubRun.embed
        (emb := fun ps => ((5, false), hS1, ps, ((0, 0, s, P3, R), (S, N, startID, bitsN, r))))
        (doneT := circuitInitDone) (actT := circuitInitAct)
        (nextT := circuitInitNext k mStack mState q0Code cSpace At Dt cHash cCap ΔFn)
        (tMax := subSmax) hPRun
        (fun ps hps => hMkSz 5 false hS1 ps 0 0 s P3 R S N startID bitsN r (by omega)
          (Nat.zero_le _) (Nat.zero_le _) hs_B hP3B hRB hSB hNB hStartB hBN_B hrB hHdrSz hps)
        (fun _ _ => rfl) (fun _ _ => rfl)
        (fun ps rep hnd => by cases rep <;> simp [circuitInitNext_eq, hnd, primeSearchNext_eq])
        hSt5End
      have hSt4 := circuitInit_halving (k := k) (mStack := mStack) (mState := mState)
        (q0Code := q0Code) (cSpace := cSpace) (At := At) (Dt := Dt) (cHash := cHash) (cCap := cCap)
        (ΔFn := ΔFn) (input := input) (subSmax := subSmax) (PosMax := PosMax)
        (fun v cnt => ((4, false), hS1, (2, 2, false), ((v, cnt, s, P3, R), (S, N, startID, 1, 1))))
        N sEnd (fun _ _ => rfl) (fun _ _ => rfl)
        (fun v cnt hv => by simp [circuitInitNext_eq, hv])
        (fun v cnt hv hc => hMkSz 4 false hS1 (2, 2, false) v cnt s P3 R S N startID 1 1 (by omega)
          (hv.trans hNB) (hc.trans hBN_B) hs_B hP3B hRB hSB hNB hStartB (by omega) (by omega)
          hHdrSz hDefP)
        (fun v1 hv1 => DetSubRun.of_nop
          (hMkSz 4 false hS1 (2, 2, false) v1 bitsN s P3 R S N startID 1 1 (by omega) (by omega)
            hBN_B hs_B hP3B hRB hSB hNB hStartB (by omega) (by omega) hHdrSz hDefP) rfl rfl
          (by simp only [circuitInitNext_eq, Nat.reduceEqDiff, show ¬ 1 < v1 by omega, ↓reduceIte];
              exact hSt5))
      have hSt3 := circuitInit_halving (k := k) (mStack := mStack) (mState := mState)
        (q0Code := q0Code) (cSpace := cSpace) (At := At) (Dt := Dt) (cHash := cHash) (cCap := cCap)
        (ΔFn := ΔFn) (input := input) (subSmax := subSmax) (PosMax := PosMax)
        (fun v cnt => ((3, false), hS1, (2, 2, false), ((v, cnt, s, P3, 0), (0, 0, 0, 1, 1))))
        (4 * tVal + 3) sEnd (fun _ _ => rfl) (fun _ _ => rfl)
        (fun v cnt hv => by simp [circuitInitNext_eq, hv])
        (fun v cnt hv hc => hMkSz 3 false hS1 (2, 2, false) v cnt s P3 0 0 0 0 1 1 (by omega)
          (hv.trans htValB) (hc.trans hRcntB) hs_B hP3B (Nat.zero_le _) (Nat.zero_le _)
          (Nat.zero_le _) (Nat.zero_le _) (by omega) (by omega) hHdrSz hDefP)
        (fun v1 hv1 => DetSubRun.of_nop
          (hMkSz 3 false hS1 (2, 2, false) v1 (Nat.log2 (4 * tVal + 3) + 1) s P3 0 0 0 0 1 1
            (by omega) (by omega) hRcntB hs_B hP3B (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
            (Nat.zero_le _) (by omega) (by omega) hHdrSz hDefP) rfl rfl
          (by
            have hReq : 6 * (Nat.log2 (4 * tVal + 3) + 1) = R := rfl
            have hSeq : surfCardOfP3 mStack mState k n s P3 = S := surfCardOfP3_eq ..
            simp only [circuitInitNext_eq, Nat.reduceEqDiff, show ¬ 1 < v1 by omega, ↓reduceIte,
              hReq, hSeq, hok1B, n, ℓ, isEval, m, Δ, mEff]
            exact hSt4))
      have hSt2 := circuitInit_stage2 (k := k) (mStack := mStack) (mState := mState)
        (q0Code := q0Code) (cSpace := cSpace) (At := At) (Dt := Dt) (cHash := cHash) (cCap := cCap)
        (ΔFn := ΔFn) (input := input) (subSmax := subSmax) (PosMax := PosMax)
        hS1 (2, 2, false) s sEnd
        (fun rem cur hrem hcur => hMkSz 2 false hS1 (2, 2, false) rem 0 s cur 0 0 0 0 1 1 (by omega)
          (hrem.trans hW_B) (Nat.zero_le _) hs_B (hcur.trans hP3B) (Nat.zero_le _) (Nat.zero_le _)
          (Nat.zero_le _) (Nat.zero_le _) (by omega) (by omega) hHdrSz hDefP)
        (DetSubRun.of_nop
          (hMkSz 2 false hS1 (2, 2, false) 0 0 s P3 0 0 0 0 1 1 (by omega) (Nat.zero_le _)
            (Nat.zero_le _) hs_B hP3B (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
            (Nat.zero_le _) (by omega) (by omega) hHdrSz hDefP) rfl rfl
          (by simp only [circuitInitNext_eq, Nat.reduceEqDiff, lt_irrefl, ↓reduceIte]; exact hSt3))
      have hSt1 := circuitInit_halving (k := k) (mStack := mStack) (mState := mState)
        (q0Code := q0Code) (cSpace := cSpace) (At := At) (Dt := Dt) (cHash := cHash) (cCap := cCap)
        (ΔFn := ΔFn) (input := input) (subSmax := subSmax) (PosMax := PosMax)
        (fun v cnt => ((1, false), hS1, (2, 2, false), ((v, cnt, 0, 1, 0), (0, 0, 0, 1, 1))))
        n sEnd (fun _ _ => rfl) (fun _ _ => rfl)
        (fun v cnt hv => by simp [circuitInitNext_eq, hv])
        (fun v cnt hv hc => hMkSz 1 false hS1 (2, 2, false) v cnt 0 1 0 0 0 0 1 1 (by omega)
          (hv.trans hnB) (hc.trans hL0B) (Nat.zero_le _) (by omega) (Nat.zero_le _) (Nat.zero_le _)
          (Nat.zero_le _) (Nat.zero_le _) (by omega) (by omega) hHdrSz hDefP)
        (fun v1 hv1 => DetSubRun.of_nop
          (hMkSz 1 false hS1 (2, 2, false) v1 (Nat.log2 n + 1) 0 1 0 0 0 0 1 1 (by omega) (by omega)
            hL0B (Nat.zero_le _) (by omega) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
            (Nat.zero_le _) (by omega) (by omega) hHdrSz hDefP) rfl rfl
          (by simp only [circuitInitNext_eq, Nat.reduceEqDiff, show ¬ 1 < v1 by omega, ↓reduceIte];
              exact hSt2))
      have hStep0 : circuitInitNext k mStack mState q0Code cSpace At Dt cHash cCap ΔFn
          (((0, false), hS1, (2, 2, false), ((0, 1, 0, 1, 0), (0, 0, 0, 1, 1))), none) =
          ((1, false), hS1, (2, 2, false), ((n, 1, 0, 1, 0), (0, 0, 0, 1, 1))) := by
        simp only [circuitInitNext_eq, hHdrDone, hInLen, hInLog, ↓reduceIte]
        change (if ok0 = true then _ else _) = _
        simp only [hok0, ↓reduceIte]; rfl
      have hRun0' := DetSubRun.of_nop (done := circuitInitDone)
        (next := circuitInitNext k mStack mState q0Code cSpace At Dt cHash cCap ΔFn)
        hSzS0 rfl hAct0 (hStep0 ▸ hSt1)
      have hBN_le : Nat.log2 N + 1 ≤ Bmax := hBN_B
      have hRun0 := hRun0'.mono (by omega : _ ≤ 4 * Bmax + tPrime + 20)
      refine ⟨sEnd, hRun0, rfl,
        ⟨fun _ => ⟨hHOk, hnLe, hΔ1, hΔFn, hb1, hbLe, hInB, hmEffLe, hEvLe⟩, fun _ => rfl⟩,
        fun _ => ?_⟩
      simp [circuitInitParams_eq, sEnd, hPAns, n, s, P3, R, ℓ, S, N, startID, bitsN, blk, r,
        isEval, m, Δ, b, hlen, mEff]
    · set sFail : CircuitInitState :=
        ((6, false), hS1, (2, 2, false), ((0, 1, 0, 1, 0), (0, 0, 0, 1, 1)))
      have hok1B : (decide (mEff ≤ ℓ) && (if isEval = true then decide (ℓ ≤ m * Δ) else true)) =
          false := by
        by_cases hev : isEval = true
        · simp only [hev, ↓reduceIte, Bool.and_eq_false_iff, decide_eq_false_iff_not]
          by_cases hm : mEff ≤ ℓ
          · right; intro hle; exact hok1 ⟨hm, fun _ => hle⟩
          · left; exact hm
        · have hevF : isEval = false := Bool.eq_false_iff.mpr hev
          simp only [hevF, Bool.false_eq_true, ↓reduceIte, Bool.and_true, decide_eq_false_iff_not]
          intro hm; exact hok1 ⟨hm, fun h => absurd h hev⟩
      have hSt3 := circuitInit_halving (k := k) (mStack := mStack) (mState := mState)
        (q0Code := q0Code) (cSpace := cSpace) (At := At) (Dt := Dt) (cHash := cHash) (cCap := cCap)
        (ΔFn := ΔFn) (input := input) (subSmax := subSmax) (PosMax := PosMax)
        (fun v cnt => ((3, false), hS1, (2, 2, false), ((v, cnt, s, P3, 0), (0, 0, 0, 1, 1))))
        (4 * tVal + 3) sFail (fun _ _ => rfl) (fun _ _ => rfl)
        (fun v cnt hv => by simp [circuitInitNext_eq, hv])
        (fun v cnt hv hc => hMkSz 3 false hS1 (2, 2, false) v cnt s P3 0 0 0 0 1 1 (by omega)
          (hv.trans htValB) (hc.trans hRcntB) hs_B hP3B (Nat.zero_le _) (Nat.zero_le _)
          (Nat.zero_le _) (Nat.zero_le _) (by omega) (by omega) hHdrSz hDefP)
        (fun v1 hv1 => DetSubRun.of_nop
          (hMkSz 3 false hS1 (2, 2, false) v1 (Nat.log2 (4 * tVal + 3) + 1) s P3 0 0 0 0 1 1
            (by omega) (by omega) hRcntB hs_B hP3B (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
            (Nat.zero_le _) (by omega) (by omega) hHdrSz hDefP) rfl rfl
          (by
            have hReq : 6 * (Nat.log2 (4 * tVal + 3) + 1) = R := rfl
            simp only [circuitInitNext_eq, Nat.reduceEqDiff, show ¬ 1 < v1 by omega, ↓reduceIte,
              hReq, hok1B, ℓ, isEval, m, Δ, mEff]
            exact DetSubRun.of_done rfl hSzFail))
      have hSt2 := circuitInit_stage2 (k := k) (mStack := mStack) (mState := mState)
        (q0Code := q0Code) (cSpace := cSpace) (At := At) (Dt := Dt) (cHash := cHash) (cCap := cCap)
        (ΔFn := ΔFn) (input := input) (subSmax := subSmax) (PosMax := PosMax)
        hS1 (2, 2, false) s sFail
        (fun rem cur hrem hcur => hMkSz 2 false hS1 (2, 2, false) rem 0 s cur 0 0 0 0 1 1 (by omega)
          (hrem.trans hW_B) (Nat.zero_le _) hs_B (hcur.trans hP3B) (Nat.zero_le _) (Nat.zero_le _)
          (Nat.zero_le _) (Nat.zero_le _) (by omega) (by omega) hHdrSz hDefP)
        (DetSubRun.of_nop
          (hMkSz 2 false hS1 (2, 2, false) 0 0 s P3 0 0 0 0 1 1 (by omega) (Nat.zero_le _)
            (Nat.zero_le _) hs_B hP3B (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
            (Nat.zero_le _) (by omega) (by omega) hHdrSz hDefP) rfl rfl
          (by simp only [circuitInitNext_eq, Nat.reduceEqDiff, lt_irrefl, ↓reduceIte]; exact hSt3))
      have hSt1 := circuitInit_halving (k := k) (mStack := mStack) (mState := mState)
        (q0Code := q0Code) (cSpace := cSpace) (At := At) (Dt := Dt) (cHash := cHash) (cCap := cCap)
        (ΔFn := ΔFn) (input := input) (subSmax := subSmax) (PosMax := PosMax)
        (fun v cnt => ((1, false), hS1, (2, 2, false), ((v, cnt, 0, 1, 0), (0, 0, 0, 1, 1))))
        n sFail (fun _ _ => rfl) (fun _ _ => rfl)
        (fun v cnt hv => by simp [circuitInitNext_eq, hv])
        (fun v cnt hv hc => hMkSz 1 false hS1 (2, 2, false) v cnt 0 1 0 0 0 0 1 1 (by omega)
          (hv.trans hnB) (hc.trans hL0B) (Nat.zero_le _) (by omega) (Nat.zero_le _) (Nat.zero_le _)
          (Nat.zero_le _) (Nat.zero_le _) (by omega) (by omega) hHdrSz hDefP)
        (fun v1 hv1 => DetSubRun.of_nop
          (hMkSz 1 false hS1 (2, 2, false) v1 (Nat.log2 n + 1) 0 1 0 0 0 0 1 1 (by omega) (by omega)
            hL0B (Nat.zero_le _) (by omega) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
            (Nat.zero_le _) (by omega) (by omega) hHdrSz hDefP) rfl rfl
          (by simp only [circuitInitNext_eq, Nat.reduceEqDiff, show ¬ 1 < v1 by omega, ↓reduceIte];
              exact hSt2))
      have hStep0 : circuitInitNext k mStack mState q0Code cSpace At Dt cHash cCap ΔFn
          (((0, false), hS1, (2, 2, false), ((0, 1, 0, 1, 0), (0, 0, 0, 1, 1))), none) =
          ((1, false), hS1, (2, 2, false), ((n, 1, 0, 1, 0), (0, 0, 0, 1, 1))) := by
        simp only [circuitInitNext_eq, hHdrDone, hInLen, hInLog, ↓reduceIte]
        change (if ok0 = true then _ else _) = _
        simp only [hok0, ↓reduceIte]; rfl
      have hRun0' := DetSubRun.of_nop (done := circuitInitDone)
        (next := circuitInitNext k mStack mState q0Code cSpace At Dt cHash cCap ΔFn)
        hSzS0 rfl hAct0 (hStep0 ▸ hSt1)
      have hBN_le : Nat.log2 N + 1 ≤ Bmax := hBN_B
      have hRun0 := hRun0'.mono (by omega : _ ≤ 4 * Bmax + tPrime + 20)
      refine ⟨sFail, hRun0, rfl, ⟨fun h => by simp [circuitInitOk_eq, sFail] at h, fun h => ?_⟩,
        fun h => by simp [circuitInitOk_eq, sFail] at h⟩
      exact (hok1 ⟨h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩).elim
  · set sFail : CircuitInitState :=
      ((6, false), hS1, (2, 2, false), ((0, 1, 0, 1, 0), (0, 0, 0, 1, 1)))
    have hRun0' : DetSubRun encCircuitInitState circuitInitDone circuitInitAct
        (circuitInitNext k mStack mState q0Code cSpace At Dt cHash cCap ΔFn)
        input subSmax PosMax 1
        ((0, false), hS1, (2, 2, false), ((0, 1, 0, 1, 0), (0, 0, 0, 1, 1))) sFail := by
      refine DetSubRun.of_nop hSzS0 rfl hAct0 ?_
      simp only [circuitInitNext_eq, hHdrDone, hInLen, hInLog, ↓reduceIte]
      change DetSubRun _ _ _ _ _ _ _ _ (if ok0 = true then _ else sFail) sFail
      simp only [hok0]
      exact DetSubRun.of_done rfl hSzFail
    have hRun0 := hRun0'.mono (by omega : 1 ≤ 4 * Bmax + tPrime + 20)
    refine ⟨sFail, hRun0, rfl, ⟨fun h => by simp [circuitInitOk_eq, sFail] at h, fun h => ?_⟩,
      fun h => by simp [circuitInitOk_eq, sFail] at h⟩
    exfalso
    apply hok0
    simp only [ok0, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2.1⟩, h.2.2.2.2.1⟩, h.2.2.2.2.2.1⟩, h.2.2.2.2.2.2.1⟩

/-- Execution specification of `CircuitInitState` on an arbitrary `input : List Bool`. -/
theorem circuitInit_run_any (k mStack mState q0Code cSpace At Dt cHash cCap : ℕ)
    (hcCap : 1 ≤ cCap) (ΔFn : ℕ → ℕ) (input : List Bool) (Bmax subSmax tPrime : ℕ)
    (hq0Lt : q0Code < mState)
    (hB_ge : ∀ n ≤ input.length,
      let s := cSpace * (Nat.log2 n + 1)
      let P3 := 3 ^ (2 * s + 1)
      let tVal := At * (n + 1) ^ Dt
      let R := compiledRounds tVal
      let S := surfCard mStack mState k n s
      let N := balancedGateCount S R
      let r := (N + 1) ^ 5
      2 * cwPrimeBase N r ≤ Bmax ∧ 4 * (cwPrimeBase N r) ^ 2 + 4 ≤ tPrime ∧
      4 ≤ Bmax ∧ 4 * tVal + 3 ≤ Bmax ∧ P3 ≤ Bmax ∧ N ≤ Bmax ∧ r ≤ Bmax)
    (hB_def : 4 ≤ Bmax)
    (hSz :
      let cap := cCap * (Nat.log2 input.length + 1) + 20
      let Hmax := 64 * (Nat.log2 (input.length + 24 * cap + 30) + 1) + 64 * (cap + 2) + 128
      let Pmax := 8 * (Nat.log2 Bmax + 1) + 8
      64 * (Nat.log2 Bmax + 1) + 4 * Hmax + 4 * Pmax + 64 ≤ subSmax) :
    let L := Nat.log2 input.length + 1
    let cap := cCap * L + 20
    let PosMax := input.length + 24 * cap + 30
    let tHdr := input.length + L + 24 * cap + 30
    ∃ s1, DetSubRun encCircuitInitState circuitInitDone circuitInitAct
        (circuitInitNext k mStack mState q0Code cSpace At Dt cHash cCap ΔFn)
        input subSmax PosMax (tHdr + 4 * Bmax + tPrime + 20) circuitInitStart s1 ∧
      (circuitInitOk s1 = true →
        let hSt := s1.2.1
        let n := hcHdrN hSt
        let Δ := hcHdrDelta hSt
        let b := hcHdrB hSt
        let m := hcHdrM hSt
        let hlen := hcHdrHlen hSt
        let isEval := hcHdrIsEval hSt
        let s := cSpace * (Nat.log2 n + 1)
        let P3 := 3 ^ (2 * s + 1)
        let tVal := At * (n + 1) ^ Dt
        let R := compiledRounds tVal
        let ℓ := R + 2
        let S := surfCard mStack mState k n s
        let N := balancedGateCount S R
        let startID := initSurfaceCode mStack mState k n s q0Code
        let bitsN := Nat.log2 N + 1
        let mEff := if isEval then m else m + 1
        let blk := min ℓ (mEff * Δ)
        let r := (N + 1) ^ 5
        hcHdrOk hSt = true ∧ n ≤ input.length ∧ 1 ≤ Δ ∧ Δ ≤ ΔFn n ∧ 1 ≤ b ∧
        b ≤ cHash * L ∧ hlen + n + m * b ≤ input.length ∧ mEff ≤ ℓ ∧
        (isEval = true → ℓ ≤ m * Δ) ∧
        hcHdrCand hSt < 2 ^ cap ∧
        circuitInitParams s1 =
          ((N, bitsN, 2 * blk, if isEval then 2 else 0, if isEval then N - 1 else 0, 0),
           ((hlen, n, Δ, b, m), (hcHdrCand hSt, s, P3, R, S, N),
            (startID, cwPrime N r, r, isEval)))) := by
  intro L cap PosMax tHdr
  set Hmax := 64 * (Nat.log2 (input.length + 24 * cap + 30) + 1) + 64 * (cap + 2) + 128
  set Pmax := 8 * (Nat.log2 Bmax + 1) + 8
  have hDefP : (encPrimeSearchState (2, 2, false)).length ≤ Pmax :=
    length_encPrimeSearchState_le (by omega) (by omega)
  obtain ⟨hS1, hHdrRun, hHdrSz, hInLen, hInLog, hHdrBds⟩ := hcHdrRead_run_any cCap hcCap input
  obtain ⟨s1, hContRun, hEqH, hOkIff, hPar⟩ :=
    circuitInit_from_hdr k mStack mState q0Code cSpace At Dt cHash cCap ΔFn input Bmax subSmax
      PosMax tPrime hS1 hHdrRun.done_eq_true hInLen hInLog hq0Lt hB_ge hB_def hHdrSz hSz
  refine ⟨s1, ?_, fun hok => ?_⟩
  · have hFull := DetSubRun.embed
      (emb := fun hSt => ((0, false), hSt, (2, 2, false), ((0, 1, 0, 1, 0), (0, 0, 0, 1, 1))))
      (doneT := circuitInitDone) (actT := circuitInitAct)
      (nextT := circuitInitNext k mStack mState q0Code cSpace At Dt cHash cCap ΔFn)
      (tMax := subSmax) hHdrRun
      (fun hSt hh => (length_encCircuitInitState_le hB_def (by omega) (Nat.zero_le _) (by omega)
        (Nat.zero_le _) (by omega) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
        (Nat.zero_le _) (by omega) (by omega) hh hDefP).trans hSz)
      (fun _ _ => rfl) (fun _ _ => rfl)
      (fun hSt rep hnd => by cases rep <;> simp [circuitInitNext_eq, hnd])
      hContRun
    exact hFull.mono (le_of_eq (by dsimp only [tHdr, cap, L]; ring))
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hOkIff.mp hok
    rw [hEqH]
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, (hHdrBds h1).2.2.2.2.2, hPar hok⟩

/-- Execution specification of `CircuitInitState` on a valid `hashCompQuery`. -/
theorem circuitInit_run_valid (k mStack mState q0Code cSpace At Dt cHash cCap : ℕ)
    (hcCap : 1 ≤ cCap) (ΔFn : ℕ → ℕ)
    (isEval : Bool) (x : List Bool) (Δ b : ℕ) (hs : List ℕ) (cand : ℕ)
    (Bmax subSmax tPrime : ℕ)
    (hq0Lt : q0Code < mState)
    (hΔ1 : 1 ≤ Δ) (hΔFn : Δ ≤ ΔFn x.length)
    (hb1 : 1 ≤ b) (hbLe : b ≤ cHash * (Nat.log2 (hashCompQuery isEval x Δ b hs cand).length + 1))
    (hLenN : (encNat x.length).length ≤
      cCap * (Nat.log2 (hashCompQuery isEval x Δ b hs cand).length + 1) + 20)
    (hLenΔ : (encNat Δ).length ≤
      cCap * (Nat.log2 (hashCompQuery isEval x Δ b hs cand).length + 1) + 20)
    (hLenB : (encNat b).length ≤
      cCap * (Nat.log2 (hashCompQuery isEval x Δ b hs cand).length + 1) + 20)
    (hLenM : (encNat hs.length).length ≤
      cCap * (Nat.log2 (hashCompQuery isEval x Δ b hs cand).length + 1) + 20)
    (hLenC : (encNat cand).length ≤
      cCap * (Nat.log2 (hashCompQuery isEval x Δ b hs cand).length + 1) + 20)
    (hmEffLe : (if isEval then hs.length else hs.length + 1) ≤
      compiledRounds (At * (x.length + 1) ^ Dt) + 2)
    (hEvLe : isEval = true → compiledRounds (At * (x.length + 1) ^ Dt) + 2 ≤ hs.length * Δ)
    (hB_ge : ∀ n ≤ (hashCompQuery isEval x Δ b hs cand).length,
      let s := cSpace * (Nat.log2 n + 1)
      let P3 := 3 ^ (2 * s + 1)
      let tVal := At * (n + 1) ^ Dt
      let R := compiledRounds tVal
      let S := surfCard mStack mState k n s
      let N := balancedGateCount S R
      let r := (N + 1) ^ 5
      2 * cwPrimeBase N r ≤ Bmax ∧ 4 * (cwPrimeBase N r) ^ 2 + 4 ≤ tPrime ∧
      4 ≤ Bmax ∧ 4 * tVal + 3 ≤ Bmax ∧ P3 ≤ Bmax ∧ N ≤ Bmax ∧ r ≤ Bmax)
    (hB_def : 4 ≤ Bmax)
    (hSz :
      let input := hashCompQuery isEval x Δ b hs cand
      let cap := cCap * (Nat.log2 input.length + 1) + 20
      let Hmax := 64 * (Nat.log2 (input.length + 24 * cap + 30) + 1) + 64 * (cap + 2) + 128
      let Pmax := 8 * (Nat.log2 Bmax + 1) + 8
      64 * (Nat.log2 Bmax + 1) + 4 * Hmax + 4 * Pmax + 64 ≤ subSmax) :
    let input := hashCompQuery isEval x Δ b hs cand
    let L := Nat.log2 input.length + 1
    let cap := cCap * L + 20
    let PosMax := input.length + 24 * cap + 30
    let tHdr := input.length + L + 24 * cap + 30
    let hlen := (frame (encHCHdr (isEval, x.length, Δ, b, hs.length, cand))).length
    let s := cSpace * (Nat.log2 x.length + 1)
    let P3 := 3 ^ (2 * s + 1)
    let tVal := At * (x.length + 1) ^ Dt
    let R := compiledRounds tVal
    let ℓ := R + 2
    let S := surfCard mStack mState k x.length s
    let N := balancedGateCount S R
    let startID := initSurfaceCode mStack mState k x.length s q0Code
    let bitsN := Nat.log2 N + 1
    let mEff := if isEval then hs.length else hs.length + 1
    let blk := min ℓ (mEff * Δ)
    let r := (N + 1) ^ 5
    ∃ s1, DetSubRun encCircuitInitState circuitInitDone circuitInitAct
        (circuitInitNext k mStack mState q0Code cSpace At Dt cHash cCap ΔFn)
        input subSmax PosMax (tHdr + 4 * Bmax + tPrime + 20) circuitInitStart s1 ∧
      circuitInitOk s1 = true ∧
      circuitInitParams s1 =
        ((N, bitsN, 2 * blk, if isEval then 2 else 0, if isEval then N - 1 else 0, 0),
         ((hlen, x.length, Δ, b, hs.length), (cand, s, P3, R, S, N),
          (startID, cwPrime N r, r, isEval))) := by
  intro input L cap PosMax tHdr hlen s P3 tVal R ℓ S N startID bitsN mEff blk r
  set Hmax := 64 * (Nat.log2 (input.length + 24 * cap + 30) + 1) + 64 * (cap + 2) + 128
  set Pmax := 8 * (Nat.log2 Bmax + 1) + 8
  have hDefP : (encPrimeSearchState (2, 2, false)).length ≤ Pmax :=
    length_encPrimeSearchState_le (by omega) (by omega)
  let hS1 : HCHdrReadState :=
    ((4, input.length, L, hlen, 5, 0), (0, 0, 1, true),
      (isEval, x.length, Δ, b, hs.length, cand, hlen))
  have hHdrRun : DetSubRun encHCHdrReadState hcHdrDone hcHdrAct (hcHdrNext cCap) input
      Hmax PosMax tHdr hcHdrInit hS1 :=
    hcHdrRead_run_valid cCap hcCap isEval x Δ b hs cand hLenN hLenΔ hLenB hLenM hLenC
  have hHdrSz : (encHCHdrReadState hS1).length ≤ Hmax := detSubRun_end_len_le hHdrRun
  obtain ⟨s1, hContRun, _, hOkIff, hPar⟩ :=
    circuitInit_from_hdr k mStack mState q0Code cSpace At Dt cHash cCap ΔFn input Bmax subSmax
      PosMax tPrime hS1 rfl rfl rfl hq0Lt hB_ge hB_def hHdrSz hSz
  have hInLenEq : input.length = hlen + x.length + hs.length * b := by
    have hfl : (encodeHashList b hs).length = hs.length * b := length_encodeHashList b hs
    simp [input, hashCompQuery_eq, hlen, encPair_apply, encBits_apply, hfl, Nat.add_assoc]
  have hOkTrue : circuitInitOk s1 = true :=
    hOkIff.mpr ⟨rfl, by change x.length ≤ input.length; omega, hΔ1, hΔFn, hb1, hbLe,
      by change hlen + x.length + hs.length * b ≤ input.length; omega, hmEffLe, hEvLe⟩
  refine ⟨s1, ?_, hOkTrue, hPar hOkTrue⟩
  have hFull := DetSubRun.embed
    (emb := fun hSt => ((0, false), hSt, (2, 2, false), ((0, 1, 0, 1, 0), (0, 0, 0, 1, 1))))
    (doneT := circuitInitDone) (actT := circuitInitAct)
    (nextT := circuitInitNext k mStack mState q0Code cSpace At Dt cHash cCap ΔFn)
    (tMax := subSmax) hHdrRun
    (fun hSt hh => (length_encCircuitInitState_le hB_def (by omega) (Nat.zero_le _) (by omega)
      (Nat.zero_le _) (by omega) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _) (by omega) (by omega) hh hDefP).trans hSz)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun hSt rep hnd => by cases rep <;> simp [circuitInitNext_eq, hnd])
    hContRun
  exact hFull.mono (le_of_eq (by dsimp only [tHdr, cap, L]; ring))

end CircuitBackendRuns

end Papers.arxiv_2512_09374
