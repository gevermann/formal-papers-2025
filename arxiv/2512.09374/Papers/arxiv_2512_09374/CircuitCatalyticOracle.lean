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

public import Papers.arxiv_2512_09374.CatalyticHashCompressCompile
public import Papers.arxiv_2512_09374.CircuitCatalyticOracleAux
public import Papers.arxiv_2512_09374.UnambiguousClasses
import Papers.arxiv_2512_09374.CircuitDoubleCount
import Papers.arxiv_2512_09374.UnambiguousCompiler
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compiled `UAuxPDA-TISP[poly(n), log^{1+α} n]` Circuit Oracle (`circuit.tex`)

Compiles `circuitBackend` inside `circuitDCQM` via `StackNondetQM.compile_UAuxPDATimeSpace` into a
single unambiguous auxiliary pushdown oracle `A_sac ∈ UAuxPDATimeSpace encBits (log1PlusAlpha α)
(fun m => pA.eval m)` (`circuitOracle_spec`) deciding both `WeightCheck` (`isEval = false`) and
min-isolated circuit evaluation (`isEval = true`) on all well-formed `hashCompQuery` inputs.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.AuxPDA
open Cslib Cslib.Complexity Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit
open Cslib.Circuits.Boolean.AuxPDACompiler

section CircuitOracle

private theorem isMinIsolatingLe_two_min_iff {G : Type*} {C : LayeredSemiUnboundedCircuit G}
    {w : G → ℕ} {ℓ m : ℕ} (hmax : ∀ g : G, C.layer g ≤ 2 * ℓ) :
    IsMinIsolatingLe C w (2 * min ℓ m) ↔ IsMinIsolatingUpto C w m := by
  constructor
  · intro h g hg hev
    have h1 := hmax g
    have h2 : C.layer g ≤ 2 * min ℓ m := by
      rcases le_total ℓ m with hle | hle
      · rwa [min_eq_left hle]
      · rwa [min_eq_right hle]
    exact h g h2 hev
  · intro h g hg hev
    have h2 : C.layer g ≤ 2 * m := hg.trans (Nat.mul_le_mul_left 2 (min_le_right ℓ m))
    exact h g h2 hev

private theorem circuit_valid_body {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (cSpace At Dt cHash cCap : ℕ)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    (ΔFn : ℕ → ℕ) (cf : ℕ) (hcf : ∀ n, ΔFn n ≤ cf * ⌈((Nat.log2 n + 1 : ℕ) : ℝ) ^ α⌉₊)
    (input : List Bool) (sI1 : CircuitInitState)
    (x : List Bool) (hs : List ℕ) (isEval : Bool) (hlen Δ b cand : ℕ) :
    let B := circuitBackend M eStack eState cSpace At Dt cHash cCap ΔFn
    let QM := circuitDCQM B
    let encS := encCDCState encCircuitEnv encCircuitInitState encCircuitGateState
      encCircuitOrState encCircuitWeightState
    let mLen := input.length
    let L := Nat.log2 mLen + 1
    let cap := cCap * L + 20
    let PosHdr := mLen + 24 * cap + 30
    let Bmax := circuitBmax k mStack mState cSpace At Dt mLen
    let C_B := circLogCB k mStack mState cSpace At Dt
    let C_m := 4 * (cf + 1) * (C_B + 4) + 20 * (cHash + cCap + 4) + 200
    let cs := 20000 * C_m + 100000 * (cCap + cHash + 2) + 100000
    let cPos := 25 * cCap + 600
    let tPrime := 4 * Bmax ^ 2 + 4
    let tI := (mLen + L + 24 * cap + 30) + 4 * Bmax + tPrime + 20
    let Smax := cs * (log1PlusAlpha α mLen + 1)
    let PosMax := cPos * (mLen + 1)
    let T := 2000 * (cCap + cHash + cf + 2) * (mLen + 4) ^ 2 +
      4000 * (C_m + cf + cHash + k * cSpace + 20) * (Bmax + 10) ^ 6
    let Hmax := 64 * (Nat.log2 PosHdr + 1) + 64 * (cap + 2) + 128
    let Pmax := 8 * (Nat.log2 Bmax + 1) + 8
    let subIMax := 64 * (Nat.log2 Bmax + 1) + 4 * Hmax + 4 * Pmax + 64
    let n := x.length
    let m := hs.length
    let s := cSpace * (Nat.log2 n + 1)
    let P3 := 3 ^ (2 * s + 1)
    let tVal := At * (n + 1) ^ Dt
    let R := compiledRounds tVal
    let ℓ := R + 2
    let S := surfCard mStack mState k n s
    let N := balancedGateCount S R
    let startID := initSurfaceCode mStack mState k n s (eState M.q₀).val
    let bitsN := Nat.log2 N + 1
    let mEff := if isEval then m else m + 1
    let blk := min ℓ (mEff * Δ)
    let r := (N + 1) ^ 5
    let pr := cwPrime N r
    let env : CircuitEnv := ((hlen, n, Δ, b, m), (cand, s, P3, R, S, N), (startID, pr, r, isEval))
    let C := auxPDACircuit M eStack eState x s tVal
    let hsEff := if isEval then hs else hs ++ [cand]
    DetSubRun encCircuitInitState B.initDone B.actInit B.nextInit input subIMax PosHdr tI
      B.initState sI1 →
    B.initOk sI1 = true →
    B.initParams sI1 =
      ((N, bitsN, 2 * blk, if isEval then 2 else 0, if isEval then N - 1 else 0, 0), env) →
    n ≤ mLen → 1 ≤ Δ → Δ ≤ ΔFn n → 1 ≤ b → b ≤ cHash * L →
    hlen + n + m * b ≤ mLen → mEff ≤ ℓ → cand < 2 ^ cap →
    (∀ i < n, input[hlen + i]? = x[i]?) →
    (∀ h ∈ hs, h < 2 ^ b) →
    (∀ i < hs.length, ∃ rest,
      input.drop (hlen + n + i * b) = encodeHashWord b (hs.getD i 0) ++ rest) →
    QM.BoundedExec encS input Smax PosMax true T QM.init [] ∧
    QM.acceptCount input T QM.init [] ≤ 1 ∧
    (isEval = false →
      (0 < QM.acceptCount input T QM.init [] ↔
        IsMinIsolatingUpto C (circuitWeight C Δ r hsEff) ((m + 1) * Δ))) ∧
    (isEval = true → ℓ ≤ m * Δ →
      (0 < QM.acceptCount input T QM.init [] ↔
        IsMinIsolatingUpto C (circuitWeight C Δ r hs) ℓ ∧
        C.Eval (auxPDAOutputGate mStack mState k n s tVal))) := by
  intro B QM encS mLen L cap PosHdr Bmax C_B C_m cs cPos tPrime tI Smax PosMax T
    Hmax Pmax subIMax n m s P3 tVal R ℓ S N startID bitsN mEff blk r pr env C hsEff
    hInitRun hInitOk hInitPar hnLe hΔ1' hΔFn' hb1' hbLe' hInB' hmEff' hCandLt
    hxSlice hhsLt hhsDrop
  have hEst := circuit_poly_estimates k mStack mState cSpace At Dt mLen
  obtain ⟨hPB, _, hB4, _, hP3B, hP3kB, hNB, hRB, hnbB⟩ := hEst.1 n hnLe
  have hmB : mLen + 2 ≤ Bmax := hEst.2.2.1
  have hkB : k ≤ Bmax := hEst.2.2.2.1
  have hLogB : Nat.log2 Bmax + 1 ≤ C_B * L := hEst.2.2.2.2
  have hB8 : 8 ≤ Bmax := by
    have hC200 : 200 ≤ circBMaxC k mStack mState cSpace At := by rw [circBMaxC_eq]; omega
    have hP1 : 1 ≤ (mLen + 2) ^ circBMaxE k cSpace Dt := Nat.one_le_pow _ _ (by omega)
    have h200 : 200 ≤ Bmax := hC200.trans (Nat.le_mul_of_pos_right _ hP1)
    omega
  have hL_le_log1 : L ≤ log1PlusAlpha α mLen := le_log1PlusAlpha hα0 mLen
  have hL1 : 1 ≤ L := Nat.succ_pos _
  set M0 := C_m * (log1PlusAlpha α mLen + 1)
  set Emax := 64 * M0 + 64
  set P3max := 32 * M0 + 32
  set WrMax := 16 * M0 + 16
  set subGMax := 16 * M0 + 16
  set subOMax := 32 * M0 + 4 * Emax + 4 * P3max + 64
  set subWMax := 32 * M0 + 4 * Emax + 4 * WrMax + 32
  have hCB1 : 1 ≤ C_B := by dsimp only [C_B]; rw [circLogCB_eq]; omega
  obtain ⟨hPosLe, hPosLog⟩ := reach_posHdr_bounds cCap mLen
  obtain ⟨hDCBound, hLogB_M0⟩ :=
    circuit_cdc_space_bound cHash cCap cf C_B L (log1PlusAlpha α mLen)
      (Nat.log2 PosHdr + 1) (Nat.log2 Bmax + 1) hCB1 hL1 hL_le_log1 hPosLog hLogB
  have hH128 : 128 ≤ Hmax := Nat.le_add_left 128 _
  obtain ⟨hDefEnv, hDefG, hDefO, hDefWr, hDefW⟩ :=
    circuit_def_sz_bounds M eStack eState cSpace At Dt cHash cCap ΔFn Bmax M0 Hmax Pmax subIMax
      Emax P3max WrMax subGMax subOMax subWMax hB4 hH128 le_rfl le_rfl hLogB_M0 le_rfl le_rfl
      le_rfl le_rfl le_rfl le_rfl
  have hEncM0 : ∀ z, Nat.log2 z + 1 ≤ M0 → (encNat z).length ≤ M0 := fun z hz =>
    (length_encNat_le_log2_succ z).trans hz
  have hEncB : ∀ z ≤ Bmax, (encNat z).length ≤ M0 := fun z hz =>
    (length_encNat_le_of_le hz).trans ((length_encNat_le_log2_succ Bmax).trans hLogB_M0)
  have hpr_le : pr ≤ Bmax := (cwPrime_spec N r).2.2.trans hPB
  have hΔ_le_cf : Δ ≤ cf * ⌈(L : ℝ) ^ α⌉₊ := by
    have h1 := hcf n
    have hlogn : Nat.log2 n + 1 ≤ L := Nat.succ_le_succ (nat_log2_mono hnLe)
    have h2 : ((Nat.log2 n + 1 : ℕ) : ℝ) ^ α ≤ (L : ℝ) ^ α :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hlogn) hα0
    exact hΔFn'.trans (h1.trans (Nat.mul_le_mul_left cf (Nat.ceil_mono h2)))
  have hceilL_le : ⌈(L : ℝ) ^ α⌉₊ ≤ L := by
    have hL1' : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
    have hrp : (L : ℝ) ^ α ≤ (L : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1' (by linarith)
    rw [Real.rpow_one] at hrp; exact Nat.ceil_le.mpr hrp
  have hΔ_le_cfL : Δ ≤ cf * L := hΔ_le_cf.trans (Nat.mul_le_mul_left cf hceilL_le)
  set Wmax := r * (8 * r + 1) ^ Δ
  have hr1 : 1 ≤ r := Nat.one_le_pow 5 _ (Nat.succ_pos _)
  set nbMax := nodeBudget (2 * R + 4)
  set ValMax := (N + 1) * (nbMax + 1) * (Wmax + 1) + 2 * (N + 1) + 40
  have hLogVal_M0 : Nat.log2 ValMax + 1 ≤ M0 :=
    circuit_logValMax_le_M0 hα0 N nbMax r Δ Bmax cf C_B mLen M0 hr1 hNB hnbB hRB hB4 hLogB
      hΔ_le_cf (Nat.mul_le_mul_right _ (by
        have h1 : (2 * cf + 3) * (C_B + 4) ≤ 4 * (cf + 1) * (C_B + 4) :=
          Nat.mul_le_mul_right _ (by linarith only)
        have h2 : (2 * cf + 3) * (C_B + 4) + 10 ≤ 4 * (cf + 1) * (C_B + 4) + 200 :=
          Nat.add_le_add h1 (by decide)
        exact h2.trans (Nat.add_le_add_right (Nat.le_add_right _ _) 200)))
  have hSB : S ≤ Bmax := (Nat.le_add_right S 3).trans ((le_balancedGateCount S R).trans hNB)
  have hW_B : 2 * s + 1 ≤ Bmax :=
    ((Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left (by decide) _)).trans hP3B
  have hs_B : s ≤ Bmax :=
    (Nat.le_mul_of_pos_left s two_pos).trans ((Nat.le_succ _).trans hW_B)
  have h2R4_N : 2 * R + 4 ≤ N := by
    have hS2 : 4 ≤ S * S := by
      have h1 : 2 ≤ S := (Nat.le_add_left 2 n).trans (n_add_two_le_surfCard mStack mState k n s)
      exact Nat.mul_le_mul h1 h1
    have h1 : 2 + (R + 1) * (S * S) ≤ N := by
      dsimp only [N]; unfold balancedGateCount
      exact ((((((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)).trans
        (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)).trans
        (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
    have h2 : 2 * R + 4 ≤ 2 + (R + 1) * 4 :=
      Nat.le.intro (show (2 * R + 4) + (2 * R + 2) = 2 + (R + 1) * 4 by ring)
    exact (h2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hS2) 2)).trans h1
  have h2R4_B : 2 * R + 4 ≤ Bmax := h2R4_N.trans hNB
  have hR_B : R ≤ Bmax :=
    (Nat.le_mul_of_pos_left R two_pos).trans ((Nat.le_add_right _ 4).trans h2R4_B)
  have hStartB : startID ≤ Bmax := by
    have hlt : startID < S := by
      dsimp only [startID, n]
      rw [← surfaceEquivFin_init M eStack eState x s]
      exact (surfaceEquivFin eStack eState x s (initBoundedSurface M.withEmptyStackHalt x s)).isLt
    exact hlt.le.trans hSB
  have hCm_200 : 200 ≤ C_m := Nat.le_add_left 200 _
  have hCm_pos : 1 ≤ C_m := (by decide : 1 ≤ 200).trans hCm_200
  have hCm_cCap : 2 * (cCap + 20) ≤ C_m :=
    (by linarith only : 2 * (cCap + 20) ≤ 20 * (cHash + cCap + 4) + 200).trans
      (Nat.add_le_add_right
        (Nat.le_add_left (20 * (cHash + cCap + 4)) (4 * (cf + 1) * (C_B + 4))) 200)
  have hCm_cf : cf + 1 ≤ C_m := by
    have h1 : cf + 1 ≤ 4 * (cf + 1) * (C_B + 4) := by
      have : 1 ≤ 4 * (C_B + 4) := Nat.succ_pos _
      calc cf + 1 ≤ (cf + 1) * (4 * (C_B + 4)) := Nat.le_mul_of_pos_right _ this
        _ = 4 * (cf + 1) * (C_B + 4) := by ring
    exact h1.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have hCm_cHash : cHash + 1 ≤ C_m :=
    (by linarith only : cHash + 1 ≤ 20 * (cHash + cCap + 4) + 200).trans
      (Nat.add_le_add_right
        (Nat.le_add_left (20 * (cHash + cCap + 4)) (4 * (cf + 1) * (C_B + 4))) 200)
  have hcL_M0 : cHash * L + 1 ≤ M0 := by
    have ha : cHash * L ≤ cHash * (log1PlusAlpha α mLen + 1) :=
      Nat.mul_le_mul_left cHash (hL_le_log1.trans (Nat.le_succ _))
    have h2 : cHash * L + 1 ≤ (cHash + 1) * (log1PlusAlpha α mLen + 1) := by
      rw [Nat.add_mul, one_mul]; exact Nat.add_le_add ha (Nat.succ_pos _)
    exact h2.trans (Nat.mul_le_mul_right _ hCm_cHash)
  have hHlenM0 : (encNat hlen).length ≤ M0 := hEncM0 hlen (by
    have hlen_le_m : hlen ≤ mLen :=
      (Nat.le_add_right hlen n).trans ((Nat.le_add_right _ (m * b)).trans hInB')
    have h2 : hlen ≤ PosHdr :=
      hlen_le_m.trans ((Nat.le_add_right mLen _).trans (Nat.le_add_right _ 30))
    exact (Nat.succ_le_succ (nat_log2_mono h2)).trans (hPosLog.trans
      ((Nat.mul_le_mul_right L hCm_cCap).trans
        (Nat.mul_le_mul_left C_m (hL_le_log1.trans (Nat.le_succ _))))))
  have hNM0 : (encNat n).length ≤ M0 := hEncM0 n (by
    have h1 : Nat.log2 n + 1 ≤ L := Nat.succ_le_succ (nat_log2_mono hnLe)
    exact h1.trans (hL_le_log1.trans ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hCm_pos))))
  have hΔM0 : (encNat Δ).length ≤ M0 := hEncM0 Δ (by
    have hdl : Nat.log2 Δ + 1 ≤ cf * L + 1 :=
      Nat.succ_le_succ ((nat_log2_mono hΔ_le_cfL).trans (Nat.log2_le_self _))
    have h2 : cf * L + 1 ≤ (cf + 1) * (log1PlusAlpha α mLen + 1) := by
      have ha : cf * L ≤ cf * (log1PlusAlpha α mLen + 1) :=
        Nat.mul_le_mul_left cf (hL_le_log1.trans (Nat.le_succ _))
      rw [Nat.add_mul, one_mul]; exact Nat.add_le_add ha (Nat.succ_pos _)
    exact hdl.trans (h2.trans (Nat.mul_le_mul_right _ hCm_cf)))
  have hbM0 : (encNat b).length ≤ M0 := hEncM0 b (by
    have hbl : Nat.log2 b + 1 ≤ cHash * L + 1 :=
      Nat.succ_le_succ ((nat_log2_mono hbLe').trans (Nat.log2_le_self _))
    exact hbl.trans hcL_M0)
  have hmM0 : (encNat m).length ≤ M0 := hEncB m (by
    have hmℓ : m ≤ ℓ := by
      dsimp only [mEff] at hmEff'
      cases isEval
      · exact Nat.le_of_succ_le (by simpa using hmEff')
      · simpa using hmEff'
    exact hmℓ.trans ((Nat.add_le_add_right (Nat.le_mul_of_pos_left R two_pos) 2).trans
      ((Nat.add_le_add_left (by decide : 2 ≤ 4) (2 * R)).trans h2R4_B)))
  have hCandM0 : (encNat cand).length ≤ M0 := by
    have hc : (encNat cand).length ≤ cap := by
      rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le.mpr hCandLt
    have hcapM : cap ≤ M0 := by
      have h1 : cap ≤ (cCap + 20) * L := by
        rw [Nat.add_mul]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_right 20 hL1) _
      have h2 : cCap + 20 ≤ C_m :=
        (Nat.le_mul_of_pos_left (cCap + 20) (by decide : 0 < 2)).trans hCm_cCap
      exact h1.trans ((Nat.mul_le_mul_right L h2).trans
        (Nat.mul_le_mul_left C_m (hL_le_log1.trans (Nat.le_succ _))))
    exact hc.trans hcapM
  have hEnvEnc : (encCircuitEnv env).length ≤ Emax :=
    length_encCircuitEnv_le hHlenM0 hNM0 hΔM0 hbM0 hmM0 hCandM0 (hEncB s hs_B) (hEncB P3 hP3B)
      (hEncB R hR_B) (hEncB S hSB) (hEncB N hNB) (hEncB startID hStartB) (hEncB pr hpr_le)
      (hEncB r hRB)
  have hPosHlen : hlen + n ≤ PosHdr :=
    ((Nat.le_add_right (hlen + n) (m * b)).trans hInB').trans
      ((Nat.le_add_right mLen _).trans (Nat.le_add_right _ 30))
  have hPosMB : hlen + n + m * b ≤ PosHdr :=
    hInB'.trans ((Nat.le_add_right mLen _).trans (Nat.le_add_right _ 30))
  have hGateRun : ∀ g : Fin N, ∃ sG1,
      DetSubRun encCircuitGateState B.gateDone B.actGate B.nextGate input subGMax PosHdr 0
        (B.startGate (env, g.val)) sG1 ∧ B.gateAns sG1 = gateKindTuple C g :=
    circuitGate_run M eStack eState x s tVal input hlen Δ b m cand pr r isEval subGMax PosHdr M0
      le_rfl (hEncB 4 hB4) (hEncB N hNB) (hEncB (2 * R + 4) h2R4_B)
  have hOrRun : ∀ g c : Fin N, ∃ sO1,
      DetSubRun encCircuitOrState B.orDone B.actOr B.nextOr input subOMax PosHdr
        (2 * k * (2 * s + 1) + 6) (B.startOr (env, g.val, c.val)) sO1 ∧
        (B.orAns sO1 = true ↔ C.orChild g c) :=
    circuitOr_run M eStack eState x s tVal input hlen Δ b m cand pr r isEval subOMax PosHdr Bmax
      M0 Emax P3max hxSlice hPosHlen hEnvEnc
      (Nat.add_le_add_right (Nat.mul_le_mul_left 32 hLogB_M0) 32)
      le_rfl hLogB_M0 hB8 hkB hNB hP3B hP3kB
  have hWordSz : ∀ off bit val, off ≤ hlen + n + m * b → bit ≤ b → val < 2 ^ bit →
      (encWordReadState (off, bit, b, val, 2 ^ bit)).length ≤ WrMax := by
    intro off bit val hoff hbit hval
    have h1 : (encNat off).length ≤ M0 := hEncM0 off (by
      have hlo : Nat.log2 off + 1 ≤ L := Nat.succ_le_succ (nat_log2_mono (hoff.trans hInB'))
      exact hlo.trans (hL_le_log1.trans
        ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hCm_pos))))
    have h2 : (encNat bit).length ≤ M0 := hEncM0 bit (by
      have h1' : Nat.log2 bit + 1 ≤ b + 1 :=
        (Nat.succ_le_succ (Nat.log2_le_self _)).trans (Nat.succ_le_succ hbit)
      exact h1'.trans ((Nat.succ_le_succ hbLe').trans hcL_M0))
    have h4 : (encNat val).length ≤ M0 := by
      have hlt2b : val < 2 ^ b := hval.trans_le (Nat.pow_le_pow_right two_pos hbit)
      have hsz : (encNat val).length ≤ b := by
        rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le.mpr hlt2b
      exact hsz.trans (hbLe'.trans ((Nat.le_succ _).trans hcL_M0))
    have h5 : (encNat (2 ^ bit)).length ≤ M0 := by
      have hsz : (encNat (2 ^ bit)).length ≤ b + 1 := by
        rw [encNat_apply, Nat.size_eq_bits_len]
        exact Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_of_le hbit))
      exact hsz.trans ((Nat.succ_le_succ hbLe').trans hcL_M0)
    simp only [encWordReadState_eq, length_encPair, WrMax]; linarith only [h1, h2, hbM0, h4, h5]
  have hWmaxLeVal : Wmax ≤ ValMax := by
    have h1 : 1 ≤ (N + 1) * (nbMax + 1) := Nat.mul_pos (Nat.succ_pos N) (Nat.succ_pos nbMax)
    have h2 : Wmax ≤ (N + 1) * (nbMax + 1) * (Wmax + 1) :=
      (Nat.le_succ Wmax).trans (Nat.le_mul_of_pos_left _ h1)
    exact h2.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ 40))
  have hAccM0 : (encNat Wmax).length ≤ M0 :=
    (length_encNat_le_of_le hWmaxLeVal).trans ((length_encNat_le_log2_succ ValMax).trans hLogVal_M0)
  have hWeightRun : ∀ g : Fin N, ∃ sW1,
      DetSubRun encCircuitWeightState B.weightDone B.actWeight B.nextWeight input subWMax PosHdr
        (b + Δ + 4) (B.startWeight (env, g.val)) sW1 ∧
        B.weightAns sW1 = circuitWeight C Δ r hsEff g :=
    circuitWeight_run M eStack eState x s tVal input hlen Δ b m cand pr r isEval hs subWMax PosHdr
      M0 Emax WrMax hΔ1' hr1 rfl rfl hhsLt hhsDrop hPosMB hEnvEnc hDefWr hWordSz le_rfl
      (hEncB 3 ((by decide : 3 ≤ 4).trans hB4)) hΔM0 (hEncB N hNB) hAccM0
  have hWle : ∀ g : Fin N, circuitWeight C Δ r hsEff g ≤ Wmax := by
    intro g
    rw [circuitWeight_eq, circuitGamma_eq]
    dsimp only
    split_ifs with h
    · have hcw : cwHashBits N r (hsEff.getD (C.andLevel g / Δ) 0) g.val ≤ r :=
        (cwHashBits_lt N hr1 _ _).le
      have hmod : C.andLevel g % Δ ≤ Δ := (Nat.mod_lt _ hΔ1').le
      have hpow : (8 * r + 1) ^ (C.andLevel g % Δ) ≤ (8 * r + 1) ^ Δ :=
        Nat.pow_le_pow_right (Nat.succ_pos _) hmod
      exact Nat.mul_le_mul hcw hpow
    · exact Nat.zero_le _
  have hNpos : 0 < N := Nat.succ_pos _
  have hPowBitsN : 2 ^ bitsN ≤ 2 * (N + 1) := by
    dsimp only [bitsN]; rw [pow_succ']
    exact Nat.mul_le_mul_left 2 ((Nat.log2_self_le (Nat.ne_of_gt hNpos)).trans (Nat.le_succ N))
  have hblkLe : 2 * blk ≤ 2 * R + 4 :=
    (Nat.mul_le_mul_left 2 (min_le_left _ _)).trans (le_of_eq (by ring))
  have hValSum : N * (nodeBudget (2 * blk) * Wmax) ≤ ValMax := by
    have hnb1 : nodeBudget (2 * blk) ≤ nbMax := nodeBudget_mono hblkLe
    have h1 : N * (nodeBudget (2 * blk) * Wmax) ≤ (N + 1) * (nbMax + 1) * (Wmax + 1) := by
      calc N * (nodeBudget (2 * blk) * Wmax)
          ≤ (N + 1) * ((nbMax + 1) * (Wmax + 1)) :=
            Nat.mul_le_mul (Nat.le_succ N)
              (Nat.mul_le_mul (hnb1.trans (Nat.le_succ _)) (Nat.le_succ _))
        _ = (N + 1) * (nbMax + 1) * (Wmax + 1) := (Nat.mul_assoc _ _ _).symm
    exact h1.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ 40))
  have hEncValM0 : (encNat ValMax).length ≤ M0 :=
    (length_encNat_le_log2_succ ValMax).trans hLogVal_M0
  have hN_le_Val : N ≤ ValMax :=
    ((Nat.le_succ N).trans (Nat.le_mul_of_pos_left _ two_pos)).trans
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ 40))
  have hSmaxVal : 800 * (encNat ValMax).length + 16 * Emax + 16 * subIMax + 16 * subGMax +
      16 * subOMax + 16 * subWMax + 600 ≤ Smax := by
    have h800 : 800 * (encNat ValMax).length ≤ 800 * (M0 + 1) :=
      Nat.mul_le_mul_left 800 (hEncValM0.trans (Nat.le_succ M0))
    have hsub : subIMax = 64 * (Nat.log2 Bmax + 1) +
        4 * (64 * (Nat.log2 PosHdr + 1) + 64 * (cCap * L + 22) + 128) +
        4 * (8 * (Nat.log2 Bmax + 1) + 8) + 64 := rfl
    rw [hsub]
    exact (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right h800 _) _) _) _) _)
      _).trans hDCBound
  let ctx : CDCCtx CircuitEnv CircuitInitState CircuitGateState CircuitOrState CircuitWeightState
      encCircuitEnv encCircuitInitState encCircuitGateState encCircuitOrState encCircuitWeightState
      B input :=
    { N := N
      bitsN := bitsN
      targetLayer := 2 * blk
      evalMode := if isEval then 2 else 0
      targetGate := if isEval then N - 1 else 0
      targetW := 0
      env := env
      C := C
      hnorm := auxPDACircuit_inNormalForm M eStack eState x s tVal
      w := circuitWeight C Δ r hsEff
      Wmax := Wmax
      maxLayer := 2 * R + 4
      ValMax := ValMax
      Smax := Smax
      PosMax := PosHdr
      envMax := Emax
      subIMax := subIMax
      subGMax := subGMax
      subOMax := subOMax
      subWMax := subWMax
      tGate := 0
      tOr := 2 * k * (2 * s + 1) + 6
      tWeight := b + Δ + 4
      hNpos := hNpos
      hbitsPos := Nat.succ_pos _
      hN_le_pow := Nat.lt_log2_self.le
      hw_le := hWle
      hlayer_le := auxPDACircuit_layer_le M eStack eState x s tVal
      htargetLayer_le := hblkLe
      hVal32 := (by decide : 32 ≤ 40).trans (Nat.le_add_left 40 _)
      hValN := hN_le_Val
      hValPow := hPowBitsN.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ 40))
      hValLay := h2R4_N.trans hN_le_Val
      hValEM := by split_ifs <;> exact (by decide : _ ≤ 40).trans (Nat.le_add_left 40 _)
      hValTG := by
        split_ifs
        · exact (Nat.sub_le N 1).trans hN_le_Val
        · exact Nat.zero_le _
      hValTW := Nat.zero_le _
      hValW := hWmaxLeVal
      hValSum := hValSum
      hEnvLen := hEnvEnc
      hSmax := hSmaxVal
      hGate := hGateRun
      hOr := hOrRun
      hWeight := hWeightRun }
  obtain ⟨hBValid, hAccEq0⟩ := circuitDCQM_valid_spec ctx hInitRun hInitOk hInitPar
    hDefEnv hDefG hDefO hDefW
  have hbitsB : bitsN ≤ Bmax :=
    (Nat.succ_le_succ (Nat.log2_le_self N)).trans
      ((Nat.le_self_pow (by decide) (N + 1)).trans hRB)
  have hsLeL : s ≤ cSpace * L :=
    Nat.mul_le_mul_left cSpace (Nat.succ_le_succ (nat_log2_mono hnLe))
  have hFuelLe : tI + 1 + cdcBodyFuel N bitsN (2 * blk) 0 (2 * k * (2 * s + 1) + 6) (b + Δ + 4) ≤
      T :=
    circuit_fuel_le_T cHash cCap cf C_m k cSpace mLen Bmax N bitsN (2 * blk) s b Δ
      hB4 hmB hkB hNB (hblkLe.trans h2R4_B) hbitsB ((nodeBudget_mono hblkLe).trans hnbB)
      hsLeL hbLe' hΔ_le_cfL
  classical
  have hAccEq : QM.acceptCount input T QM.init [] =
      if cdcAcceptPred C (circuitWeight C Δ r hsEff) (2 * blk) (if isEval then 2 else 0)
          (if isEval then N - 1 else 0) 0 then 1 else 0 :=
    (hBValid.acceptCount_eq_of_le hFuelLe).trans hAccEq0
  have hAccLe1 : QM.acceptCount input T QM.init [] ≤ 1 := by
    rw [hAccEq]; split_ifs <;> omega
  have hPosIff : 0 < QM.acceptCount input T QM.init [] ↔
      cdcAcceptPred C (circuitWeight C Δ r hsEff) (2 * blk) (if isEval then 2 else 0)
        (if isEval then N - 1 else 0) 0 := by
    rw [hAccEq]
    by_cases h : cdcAcceptPred C (circuitWeight C Δ r hsEff) (2 * blk)
        (if isEval then 2 else 0) (if isEval then N - 1 else 0) 0 <;> simp [h]
  refine ⟨(boundedExec_mono_pos hBValid hPosLe).mono_fuel hFuelLe, hAccLe1, ?_, ?_⟩
  · intro hf
    rw [hPosIff]
    rw [cdcAcceptPred_iff]
    simp only [hf, Bool.false_eq_true, ↓reduceIte, and_true, blk, mEff]
    exact isMinIsolatingLe_two_min_iff (auxPDACircuit_layer_le M eStack eState x s tVal)
  · intro ht hEvLe
    rw [hPosIff]
    rw [cdcAcceptPred_iff]
    have hblkEq : blk = ℓ := min_eq_left (by simpa [mEff, ht] using hEvLe)
    simp only [ht, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, IsEmpty.forall_iff,
      and_true, hsEff, hblkEq]
    have hOutVal : (auxPDAOutputGate mStack mState k n s tVal).val = N - 1 :=
      balancedOutputGate_val_eq_pred S R
    have hTGlt : N - 1 < N := Nat.sub_lt hNpos Nat.one_pos
    have hOutEq : (⟨N - 1, hTGlt⟩ : Fin N) = auxPDAOutputGate mStack mState k n s tVal :=
      Fin.ext hOutVal.symm
    constructor
    · rintro ⟨hiso, _, _, hev⟩
      exact ⟨hiso, hOutEq ▸ hev⟩
    · rintro ⟨hiso, hev⟩
      refine ⟨hiso, hTGlt, ?_, hOutEq.symm ▸ hev⟩
      exact auxPDACircuit_layer_le M eStack eState x s tVal _

/-- Master compilation theorem for the `A_sac` oracle: builds a single language `A` in
`UAuxPDATimeSpace[log^{1+α} n, poly(n)]` deciding circuit `WeightCheck` (`isEval = false`) and
min-isolated circuit evaluation (`isEval = true`) on all well-formed `hashCompQuery` inputs. -/
theorem circuitOracle_spec {k mStack mState : ℕ} {StackSym State : Type}
    (M : AuxPDA k Bool StackSym State) (eStack : StackSym ≃ Fin mStack)
    (eState : State ≃ Fin mState) (cSpace At Dt cHash cCap : ℕ)
    (hcCap : 1 ≤ cCap)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    (ΔFn : ℕ → ℕ) (hΔ : IsConstructibleLogAlpha α ΔFn) :
    ∃ (A : Set (List Bool)) (pA : Polynomial ℕ),
      A ∈ UAuxPDATimeSpace encBits (log1PlusAlpha α) (fun m => pA.eval m) ∧
      (∀ (isEval : Bool) (x : List Bool) (Δ b : ℕ) (hs : List ℕ) (cand : ℕ),
        let input := hashCompQuery isEval x Δ b hs cand
        let L := Nat.log2 input.length + 1
        let cap := cCap * L + 20
        let s := cSpace * (Nat.log2 x.length + 1)
        let tVal := At * (x.length + 1) ^ Dt
        let R := compiledRounds tVal
        let ℓ := R + 2
        let S := surfCard mStack mState k x.length s
        let N := balancedGateCount S R
        let C := auxPDACircuit M eStack eState x s tVal
        let mEff := if isEval then hs.length else hs.length + 1
        let r := (N + 1) ^ 5
        1 ≤ Δ → Δ ≤ ΔFn x.length → 1 ≤ b → b ≤ cHash * L →
        (∀ h ∈ hs, h < 2 ^ b) →
        (encNat x.length).length ≤ cap → (encNat Δ).length ≤ cap → (encNat b).length ≤ cap →
        (encNat hs.length).length ≤ cap → (encNat cand).length ≤ cap →
        mEff ≤ ℓ → (isEval = true → ℓ ≤ hs.length * Δ) →
        (isEval = false →
          (input ∈ A ↔
            IsMinIsolatingUpto C (circuitWeight C Δ r (hs ++ [cand])) ((hs.length + 1) * Δ))) ∧
        (isEval = true →
          (input ∈ A ↔
            IsMinIsolatingUpto C (circuitWeight C Δ r hs) ℓ ∧
            C.Eval (auxPDAOutputGate mStack mState k x.length s tVal)))) := by
  obtain ⟨_, ⟨cf, _, hcf⟩, ⟨_, hΔO⟩⟩ := hΔ
  have hcf_ub : ∀ n, ΔFn n ≤ cf * ⌈((Nat.log2 n + 1 : ℕ) : ℝ) ^ α⌉₊ := fun n => (hcf n).2
  have hΔ_ptls : PolyTimeLinSpace ΔFn encNat encNat := PolyTimeLinSpace.of_inO hΔO
  let B := circuitBackend M eStack eState cSpace At Dt cHash cCap ΔFn
  let QM := circuitDCQM B
  let encS := encCDCState encCircuitEnv encCircuitInitState encCircuitGateState
    encCircuitOrState encCircuitWeightState
  have hBptls := circuitBackend_ptls M eStack eState cSpace At Dt cHash cCap ΔFn hΔ_ptls
  obtain ⟨dAct, hAct⟩ := circuitDCQM_action_ptls hBptls
  obtain ⟨dNext, hNext0⟩ := circuitDCQM_next_ptls hBptls
  have hPairLen : ∀ p : CDCState CircuitEnv CircuitInitState CircuitGateState CircuitOrState
      CircuitWeightState × Option Bool,
      (encPair encS (encOption encBool) p).length + 1 ≤ 4 * ((encS p.1).length + 1) := by
    intro p
    rw [length_encPair]
    have hopt : (encOption encBool p.2).length ≤ 2 := by
      cases p.2 with
      | none => simp [encOption]
      | some b => simp [encOption, encBool_apply]
    omega
  have hNext : ComputableInO QM.next (encPair encS (encOption encBool)) encS
      (fun p => ((encS p.1).length + 1) ^ dNext) (fun p => (encS p.1).length + 1) := by
    refine hNext0.mono (4 ^ dNext + 4) (fun p => ?_) (fun p => ?_)
    · have h1 := Nat.pow_le_pow_left (hPairLen p) dNext
      rw [mul_pow] at h1
      have h3 : (4 ^ dNext + 4) * ((encS p.1).length + 1) ^ dNext ≤
          (4 ^ dNext + 4) * (((encS p.1).length + 1) ^ dNext + 1) :=
        Nat.mul_le_mul_left _ (Nat.le_succ _)
      exact (h1.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ 4))).trans h3
    · have h1 := hPairLen p
      have h2 : 4 * ((encS p.1).length + 1) ≤ (4 ^ dNext + 4) * ((encS p.1).length + 1) :=
        Nat.mul_le_mul_right _ (Nat.le_add_left 4 _)
      exact h1.trans (h2.trans (Nat.mul_le_mul_left _ (Nat.le_succ _)))
  let C_B := circLogCB k mStack mState cSpace At Dt
  let C_m := 4 * (cf + 1) * (C_B + 4) + 20 * (cHash + cCap + 4) + 200
  let cs := 20000 * C_m + 100000 * (cCap + cHash + 2) + 100000
  let cPos := 25 * cCap + 600
  let pB : Polynomial ℕ :=
    Polynomial.C (circBMaxC k mStack mState cSpace At) *
      (Polynomial.X + Polynomial.C 2) ^ circBMaxE k cSpace Dt
  let pT : Polynomial ℕ :=
    Polynomial.C (2000 * (cCap + cHash + cf + 2)) * (Polynomial.X + Polynomial.C 4) ^ 2 +
    Polynomial.C (4000 * (C_m + cf + cHash + k * cSpace + 20)) * (pB + Polynomial.C 10) ^ 6
  let A : Set (List Bool) := {input | 0 < QM.acceptCount input (pT.eval input.length) QM.init []}
  have hpT_eval : ∀ mLen, pT.eval mLen =
      2000 * (cCap + cHash + cf + 2) * (mLen + 4) ^ 2 +
      4000 * (C_m + cf + cHash + k * cSpace + 20) *
        (circuitBmax k mStack mState cSpace At Dt mLen + 10) ^ 6 := fun mLen => by
    simp [pT, pB, circuitBmax_eq]
  have hExec : ∀ input : List Bool,
      let mLen := input.length
      let Smax := cs * (log1PlusAlpha α mLen + 1)
      let T := pT.eval mLen
      let PosMax := cPos * (mLen + 1)
      QM.BoundedExec encS input Smax PosMax true T QM.init [] ∧
      QM.acceptCount input T QM.init [] ≤ 1 ∧
      (input ∈ A ↔ 0 < QM.acceptCount input T QM.init []) := by
    intro input mLen Smax T PosMax
    set L := Nat.log2 mLen + 1
    set cap := cCap * L + 20
    set PosHdr := mLen + 24 * cap + 30
    set Bmax := circuitBmax k mStack mState cSpace At Dt mLen
    set tPrime := 4 * Bmax ^ 2 + 4
    have hEst := circuit_poly_estimates k mStack mState cSpace At Dt mLen
    have hB_ge7 : ∀ n ≤ mLen,
        let s := cSpace * (Nat.log2 n + 1)
        let P3 := 3 ^ (2 * s + 1)
        let tVal := At * (n + 1) ^ Dt
        let R := compiledRounds tVal
        let S := surfCard mStack mState k n s
        let N := balancedGateCount S R
        let r := (N + 1) ^ 5
        2 * cwPrimeBase N r ≤ Bmax ∧ 4 * (cwPrimeBase N r) ^ 2 + 4 ≤ tPrime ∧
        4 ≤ Bmax ∧ 4 * tVal + 3 ≤ Bmax ∧ P3 ≤ Bmax ∧ N ≤ Bmax ∧ r ≤ Bmax := fun n hn => by
      have h := hEst.1 n hn
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩
    have hB4 : 4 ≤ Bmax := hEst.2.1
    have hLogB : Nat.log2 Bmax + 1 ≤ C_B * L := hEst.2.2.2.2
    set Hmax := 64 * (Nat.log2 PosHdr + 1) + 64 * (cap + 2) + 128
    set Pmax := 8 * (Nat.log2 Bmax + 1) + 8
    set subIMax := 64 * (Nat.log2 Bmax + 1) + 4 * Hmax + 4 * Pmax + 64
    obtain ⟨sI1, hInitRun, hInitSpec⟩ :=
      circuitInit_run_any k mStack mState (eState M.q₀).val cSpace At Dt cHash cCap hcCap ΔFn
        input Bmax subIMax tPrime (eState M.q₀).isLt hB_ge7 hB4 le_rfl
    set tI := (mLen + L + 24 * cap + 30) + 4 * Bmax + tPrime + 20
    have hInitRunPos : DetSubRun encCircuitInitState B.initDone B.actInit B.nextInit input subIMax
        PosHdr tI B.initState sI1 := hInitRun
    cases hok : circuitInitOk sI1 with
    | false =>
      have hCB1 : 1 ≤ C_B := by dsimp only [C_B]; rw [circLogCB_eq]; omega
      obtain ⟨hPosLe, hPosLog⟩ := reach_posHdr_bounds cCap mLen
      obtain ⟨hDCBound, hLogB_M0⟩ :=
        circuit_cdc_space_bound cHash cCap cf C_B L (log1PlusAlpha α mLen)
          (Nat.log2 PosHdr + 1) (Nat.log2 Bmax + 1) hCB1 (Nat.succ_pos _)
          (le_log1PlusAlpha hα0 mLen) hPosLog hLogB
      set M0 := C_m * (log1PlusAlpha α mLen + 1)
      obtain ⟨hDefEnv, hDefG, hDefO, _, hDefW⟩ :=
        circuit_def_sz_bounds M eStack eState cSpace At Dt cHash cCap ΔFn Bmax M0 Hmax Pmax subIMax
          (64 * M0 + 64) (32 * M0 + 32) (16 * M0 + 16) (16 * M0 + 16)
          (32 * M0 + 4 * (64 * M0 + 64) + 4 * (32 * M0 + 32) + 64)
          (32 * M0 + 4 * (64 * M0 + 64) + 4 * (16 * M0 + 16) + 32)
          hB4 (Nat.le_add_left 128 _) le_rfl le_rfl hLogB_M0 le_rfl le_rfl le_rfl le_rfl
          le_rfl le_rfl
      have h32M0 : (encNat 32).length ≤ M0 + 1 := by
        have hlen32 : (encNat 32).length = 6 := by decide
        have h200 : 200 ≤ C_m := Nat.le_add_left 200 _
        have hM0_200 : 200 ≤ M0 := h200.trans (Nat.le_mul_of_pos_right C_m (Nat.succ_pos _))
        omega
      have hSmax32 : 800 * (encNat 32).length + 16 * (64 * M0 + 64) + 16 * subIMax +
          16 * (16 * M0 + 16) +
          16 * (32 * M0 + 4 * (64 * M0 + 64) + 4 * (32 * M0 + 32) + 64) +
          16 * (32 * M0 + 4 * (64 * M0 + 64) + 4 * (16 * M0 + 16) + 32) + 600 ≤ Smax := by
        have h800 : 800 * (encNat 32).length ≤ 800 * (M0 + 1) := Nat.mul_le_mul_left 800 h32M0
        have hsub : subIMax = 64 * (Nat.log2 Bmax + 1) +
            4 * (64 * (Nat.log2 PosHdr + 1) + 64 * (cCap * L + 22) + 128) +
            4 * (8 * (Nat.log2 Bmax + 1) + 8) + 64 := rfl
        rw [hsub]
        exact (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
          (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right h800 _) _) _) _) _)
          _).trans hDCBound
      have hTI_le : tI + 3 ≤ T := by
        change tI + 3 ≤ pT.eval mLen
        rw [hpT_eval mLen]
        exact circuit_init_fuel_le_T cHash cCap cf C_m k cSpace mLen Bmax hB4
      obtain ⟨hBExec0, hAcc0⟩ := circuitDCQM_reject_init (encE := encCircuitEnv)
        (encI := encCircuitInitState) (encG := encCircuitGateState) (encO := encCircuitOrState)
        (encW := encCircuitWeightState) B hInitRunPos hok hDefEnv hDefG hDefO hDefW hSmax32
      have hBExec := (boundedExec_mono_pos hBExec0 hPosLe).mono_fuel hTI_le
      have hAccEq : QM.acceptCount input T QM.init [] = 0 := by
        rw [hBExec0.acceptCount_eq_of_le hTI_le]; exact hAcc0
      exact ⟨hBExec, by rw [hAccEq]; exact Nat.zero_le 1, Iff.rfl⟩
    | true =>
      obtain ⟨_, hnLe, hΔ1', hΔFn', hb1', hbLe', hInB', hmEff', _, hCandLt, hPar⟩ := hInitSpec hok
      set hSt := sI1.2.1
      set n := hcHdrN hSt; set Δ := hcHdrDelta hSt; set b := hcHdrB hSt
      set m := hcHdrM hSt; set hlen := hcHdrHlen hSt
      set isEval := hcHdrIsEval hSt; set cand := hcHdrCand hSt
      let xSlice : List Bool := (input.drop hlen).take n
      let hsSlice : List ℕ := List.ofFn fun i : Fin m =>
        decodeHashWord ((input.drop (hlen + n + i.val * b)).take b)
      have hxLen : xSlice.length = n := by
        dsimp only [xSlice]; rw [List.length_take, List.length_drop]; omega
      have hxSlice : ∀ i < xSlice.length, input[hlen + i]? = xSlice[i]? := fun i hi => by
        have hin : i < n := hxLen ▸ hi
        dsimp only [xSlice]; rw [List.getElem?_take_of_lt hin, List.getElem?_drop]
      have hhsLen : hsSlice.length = m := by simp [hsSlice]
      have hhsLt : ∀ h ∈ hsSlice, h < 2 ^ b := by
        intro h hh; simp only [hsSlice, List.mem_ofFn] at hh; obtain ⟨i, rfl⟩ := hh
        have hlenW : ((input.drop (hlen + n + i.val * b)).take b).length = b := by
          have hiB : (i.val + 1) * b ≤ m * b := Nat.mul_le_mul_right b i.isLt
          have hdist : (i.val + 1) * b = i.val * b + b := by ring
          rw [List.length_take, List.length_drop]; omega
        simpa only [hlenW] using
          decodeHashWord_lt_two_pow ((input.drop (hlen + n + i.val * b)).take b)
      have hhsDrop : ∀ i < hsSlice.length, ∃ rest,
          input.drop (hlen + xSlice.length + i * b) =
            encodeHashWord b (hsSlice.getD i 0) ++ rest := by
        intro i hi
        have him : i < m := by rwa [hhsLen] at hi
        set w := (input.drop (hlen + n + i * b)).take b
        have hwLen : w.length = b := by
          have hiB : (i + 1) * b ≤ m * b := Nat.mul_le_mul_right b him
          have hdist : (i + 1) * b = i * b + b := by ring
          dsimp only [w]; rw [List.length_take, List.length_drop]; omega
        have hget : hsSlice.getD i 0 = decodeHashWord w := by
          rw [List.getD_eq_getElem _ _ hi]; simp [hsSlice, w]
        have hrew : encodeHashWord b (hsSlice.getD i 0) = w := by
          rw [hget, ← hwLen, encodeHashWord_decodeHashWord w]
        refine ⟨(input.drop (hlen + n + i * b)).drop b, ?_⟩
        rw [hxLen, hrew]; exact (List.take_append_drop b _).symm
      rw [← hxLen] at hnLe hΔFn' hInB' hmEff' hPar
      rw [← hhsLen] at hInB' hmEff' hPar
      have hBody := circuit_valid_body M eStack eState cSpace At Dt cHash cCap hα0 hα1 ΔFn cf
        hcf_ub input sI1 xSlice hsSlice isEval hlen Δ b cand hInitRunPos hok hPar
        hnLe hΔ1' hΔFn' hb1' hbLe' hInB' hmEff' hCandLt hxSlice hhsLt hhsDrop
      have hT' : T = 2000 * (cCap + cHash + cf + 2) * (mLen + 4) ^ 2 +
          4000 * (C_m + cf + cHash + k * cSpace + 20) * (Bmax + 10) ^ 6 := hpT_eval mLen
      refine ⟨?_, ?_, Iff.rfl⟩
      · rw [hT']; exact hBody.1
      · rw [hT']; exact hBody.2.1
  let pS : Polynomial ℕ := (Polynomial.X + Polynomial.C 2) ^ 2
  obtain ⟨pA, hAUA⟩ := QM.compile_UAuxPDATimeSpace (L := A) (enc := encBits) (encS := encS)
    dAct dNext hAct hNext (log1PlusAlpha α) cs cPos pT pS
    (fun m => by
      rw [show pS.eval m = (m + 2) ^ 2 by simp [pS]]
      exact log1PlusAlpha_le_poly hα1 m) hExec
  refine ⟨A, pA, hAUA, ?_⟩
  intro isEval x Δ b hs cand input L cap s tVal R ℓ S N C mEff r
    hΔ1' hΔFn' hb1' hbLe' hhsLt hLenN hLenΔ hLenB hLenM hLenC hmEff' hEvLe'
  set mLen := input.length
  set PosHdr := mLen + 24 * cap + 30
  set Bmax := circuitBmax k mStack mState cSpace At Dt mLen
  set tPrime := 4 * Bmax ^ 2 + 4
  set Hmax := 64 * (Nat.log2 PosHdr + 1) + 64 * (cap + 2) + 128
  set Pmax := 8 * (Nat.log2 Bmax + 1) + 8
  set subIMax := 64 * (Nat.log2 Bmax + 1) + 4 * Hmax + 4 * Pmax + 64
  have hEst := circuit_poly_estimates k mStack mState cSpace At Dt mLen
  have hB_ge7 : ∀ n ≤ mLen,
      let s0 := cSpace * (Nat.log2 n + 1)
      let P30 := 3 ^ (2 * s0 + 1)
      let tVal0 := At * (n + 1) ^ Dt
      let R0 := compiledRounds tVal0
      let S0 := surfCard mStack mState k n s0
      let N0 := balancedGateCount S0 R0
      let r0 := (N0 + 1) ^ 5
      2 * cwPrimeBase N0 r0 ≤ Bmax ∧ 4 * (cwPrimeBase N0 r0) ^ 2 + 4 ≤ tPrime ∧
      4 ≤ Bmax ∧ 4 * tVal0 + 3 ≤ Bmax ∧ P30 ≤ Bmax ∧ N0 ≤ Bmax ∧ r0 ≤ Bmax := fun n hn => by
    have h := hEst.1 n hn
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩
  obtain ⟨sI1, hInitRunV, hOkV, hParV⟩ :=
    circuitInit_run_valid k mStack mState (eState M.q₀).val cSpace At Dt cHash cCap hcCap ΔFn
      isEval x Δ b hs cand Bmax subIMax tPrime (eState M.q₀).isLt
      hΔ1' hΔFn' hb1' hbLe' hLenN hLenΔ hLenB hLenM hLenC hmEff' hEvLe' hB_ge7 hEst.2.1 le_rfl
  set hlen := (frame (encHCHdr (isEval, x.length, Δ, b, hs.length, cand))).length
  have hInLen : mLen = hlen + x.length + hs.length * b := by
    have hfl : (encodeHashList b hs).length = hs.length * b := length_encodeHashList b hs
    simp [mLen, input, hashCompQuery_eq, hlen, encPair_apply, encBits_apply, hfl, Nat.add_assoc]
  have hCandLt : cand < 2 ^ cap := by
    have h1 : cand < 2 ^ cand.size := Nat.lt_size_self cand
    have h2 : cand.size ≤ cap := by simpa [encNat_apply, Nat.size_eq_bits_len] using hLenC
    exact h1.trans_le (Nat.pow_le_pow_right two_pos h2)
  have hxSlice : ∀ i < x.length, input[hlen + i]? = x[i]? := fun i hi => by
    have hdrop : input.drop hlen = x ++ encodeHashList b hs := by
      simp [input, hashCompQuery_eq, hlen, encPair_apply, encBits_apply]
    rw [← List.getElem?_drop, hdrop, List.getElem?_append_left hi]
  have hhsDrop : ∀ i < hs.length, ∃ rest,
      input.drop (hlen + x.length + i * b) = encodeHashWord b (hs.getD i 0) ++ rest :=
    fun i hi => by
      have hdrop1 : input.drop (hlen + x.length) = encodeHashList b hs := by
        rw [← List.drop_drop]
        have h0 : input.drop hlen = x ++ encodeHashList b hs := by
          simp [input, hashCompQuery_eq, hlen, encPair_apply, encBits_apply]
        rw [h0]; simp
      rw [← List.drop_drop, hdrop1]
      exact drop_encodeHashList b hs i hi
  have hBody := circuit_valid_body M eStack eState cSpace At Dt cHash cCap hα0 hα1 ΔFn cf
    hcf_ub input sI1 x hs isEval hlen Δ b cand hInitRunV hOkV hParV (by omega)
    hΔ1' hΔFn' hb1' hbLe' (by omega) hmEff' hCandLt hxSlice hhsLt hhsDrop
  have hT' : pT.eval mLen = 2000 * (cCap + cHash + cf + 2) * (mLen + 4) ^ 2 +
      4000 * (C_m + cf + cHash + k * cSpace + 20) * (Bmax + 10) ^ 6 := hpT_eval mLen
  have hMem : input ∈ A ↔ 0 < QM.acceptCount input (pT.eval mLen) QM.init [] := Iff.rfl
  rw [hT'] at hMem
  exact ⟨fun hf => hMem.trans (by simpa [hf] using hBody.2.2.1 hf),
    fun ht => hMem.trans (hBody.2.2.2 ht (hEvLe' ht))⟩

end CircuitOracle

end Papers.arxiv_2512_09374
