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
public import Papers.arxiv_2512_09374.ReachabilityCatalyticCore
public import Papers.arxiv_2512_09374.ReachabilityCatalyticOracleAux
public import Papers.arxiv_2512_09374.UnambiguousClasses
import Papers.arxiv_2512_09374.ReachabilityCatalyticBackend
import Papers.arxiv_2512_09374.ReachabilityDoubleCount
import Papers.arxiv_2512_09374.UnambiguousCompiler
import CslibFrontier.Computability.Complexity.Problems.STCON.Completeness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compiled `UTISP[poly(n), log^{1+α} n]` Reachability Oracle (`log2.tex`)

This module compiles `reachBackend` inside `layeredDCQM` via `StackNondetQM.compile_UTISP` into a
single unambiguous oracle `A_reach ∈ UTISP[poly(n), log^{1+α} n]` (`reachOracle_spec`).
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeNTM.ConfigurationGraph
open Cslib Cslib.Complexity

section ReachOracle

private theorem reach_valid_body {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (c cHash cCap : ℕ)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    (ΔFn : ℕ → ℕ) (cf : ℕ) (hcf : ∀ n, ΔFn n ≤ cf * ⌈((Nat.log2 n + 1 : ℕ) : ℝ) ^ α⌉₊)
    (input : List Bool) (Bmax : ℕ) (sI1 : ReachInitState)
    (x : List Bool) (hs : List ℕ) (isEval : Bool) (hlen n Δ b m cand : ℕ) :
    let D := radixExponent State c
    let B := reachBackend ntm D cHash cCap ΔFn
    let M := layeredDCQM B
    let encS := encDCState encReachEnv encReachInitState encReachEdgeState encReachWeightState
    let mLen := input.length
    let L := Nat.log2 mLen + 1
    let cap := cCap * L + 20
    let PosHdr := mLen + 24 * cap + 30
    let R := Fintype.card (Register k)
    let E := 28 * D * R + 4
    let C_B := 2 * E + 85
    let C_m := 4 * (cf + 1) * (C_B + 4) + 20 * (cHash + cCap + 4) + 200
    let cs := 8000 * C_m + 50000 * (cCap + cHash + 2) + 50000
    let cPos := 25 * cCap + 600
    let tPrime := 4 * Bmax ^ 2 + 4
    let tI := (mLen + L + 24 * cap + 30) + 2 * Bmax + tPrime + 10
    let Smax := cs * (log1PlusAlpha α mLen + 1)
    let PosMax := cPos * (mLen + 1)
    let T := 2000 * (cCap + cHash + cf + 2) * (mLen + 4) ^ 2 +
      4000 * (C_m + cf + cHash + 4) * (Bmax + 10) ^ 8
    let Hmax := 64 * (Nat.log2 PosHdr + 1) + 64 * (cap + 2) + 128
    let Pmax := 8 * (Nat.log2 Bmax + 1) + 8
    let subIMax := 32 * (Nat.log2 Bmax + 1) + 4 * Hmax + 4 * Pmax + 32
    let vB := vertexBound (k := k) (radix D n)
    let ℓ := Nat.log2 vB + 1
    let depth := 2 ^ ℓ
    let mEff := if isEval then m else m + 1
    let blk := min ℓ (mEff * Δ)
    let numV := (depth + 1) * (vB + 1)
    let r := (numV + 1) ^ 7
    let pr := cwPrime numV r
    let env : ReachEnv := ((hlen, n, Δ, b, m), (cand, vB + 1, depth, pr, r, isEval))
    let G := reachGraphOfInput ntm D x
    let hsEff := if isEval then hs else hs ++ [cand]
    (∀ n0 ≤ mLen,
      let vB0 := vertexBound (k := k) (radix D n0)
      let ℓ0 := Nat.log2 vB0 + 1
      let d0 := 2 ^ ℓ0
      let numV0 := (d0 + 1) * (vB0 + 1)
      let r0 := (numV0 + 1) ^ 7
      2 * cwPrimeBase numV0 r0 ≤ Bmax ∧ 4 * (cwPrimeBase numV0 r0) ^ 2 + 4 ≤ tPrime ∧
      4 ≤ Bmax ∧ ℓ0 ≤ Bmax ∧ d0 ≤ Bmax ∧ r0 ≤ Bmax) →
    4 ≤ Bmax → mLen + 2 ≤ Bmax → Nat.log2 Bmax + 1 ≤ C_B * L →
    DetSubRun encReachInitState B.initDone B.actInit B.nextInit input subIMax PosHdr tI
      B.initState sI1 →
    B.initOk sI1 = true →
    B.initParams sI1 =
      ((vB + 1, depth, 2 ^ blk, if isEval then 1 else 0, 0, startID ntm (radix D n),
        depth, vB, 0), env) →
    n ≤ mLen → 1 ≤ Δ → Δ ≤ ΔFn n → 1 ≤ b → b ≤ cHash * L →
    hlen + n + m * b ≤ mLen → mEff ≤ ℓ → cand < 2 ^ cap →
    x.length = n → (∀ i < n, input[hlen + i]? = x[i]?) →
    hs.length = m → (∀ h ∈ hs, h < 2 ^ b) →
    (∀ i < hs.length, ∃ rest,
      input.drop (hlen + n + i * b) = encodeHashWord b (hs.getD i 0) ++ rest) →
    M.BoundedExec encS input Smax PosMax false T M.init [] ∧
    M.acceptCount input T M.init [] ≤ 1 ∧
    (¬ IsMinIsolatingBlocks G (reachWeightV G Δ r hsEff) blk →
      M.acceptCount input T M.init [] = 0) ∧
    (IsMinIsolatingBlocks G (reachWeightV G Δ r hsEff) blk → isEval = false →
      M.acceptCount input T M.init [] = 1) ∧
    (isEval = true → ℓ ≤ m * Δ → IsMinIsolatingBlocks G (reachWeightV G Δ r hsEff) ℓ →
      (M.acceptCount input T M.init [] = 1 ↔ STCON.configurationInstance ntm c x ∈ STCON)) := by
  intro D B M encS mLen L cap PosHdr R E C_B C_m cs cPos tPrime tI Smax PosMax T
    Hmax Pmax subIMax vB ℓ depth mEff blk numV r pr env G hsEff
    hB_ge hB4 hmB hLogB hInitRun hInitOk hInitPar hnLe hΔ1' hΔFn' hb1' hbLe' hInB' hmEff' hCandLt
    hxLen hxSlice hhsLen hhsLt hhsDrop
  have hL_le_log1 : L ≤ log1PlusAlpha α mLen := le_log1PlusAlpha hα0 mLen
  have hL1 : 1 ≤ L := Nat.succ_pos _
  set M0 := C_m * (log1PlusAlpha α mLen + 1)
  set Emax := 48 * M0 + 48
  set subEdMax := 32 * M0 + 32
  set subWrMax := 16 * M0 + 16
  set subWMax := 32 * M0 + 4 * Emax + 4 * subWrMax + 32
  have hCB1 : 1 ≤ C_B := Nat.le_trans (by decide : 1 ≤ 85) (Nat.le_add_left 85 (2 * E))
  obtain ⟨hPosLe, hPosLog⟩ := reach_posHdr_bounds cCap mLen
  obtain ⟨hDCBound, hLogB_M0⟩ :=
    reach_dc_space_bound cHash cCap cf C_B L (log1PlusAlpha α mLen)
      (Nat.log2 PosHdr + 1) (Nat.log2 Bmax + 1) hCB1 hL1 hL_le_log1 hPosLog hLogB
  have hCm_200 : 200 ≤ C_m := Nat.le_add_left 200 _
  have hM0_6 : 6 ≤ M0 :=
    (by decide : 6 ≤ 200).trans (hCm_200.trans (Nat.le_mul_of_pos_right C_m (Nat.succ_pos _)))
  have hH128 : 128 ≤ Hmax := Nat.le_add_left 128 _
  obtain ⟨hDefEnvSz, hDefEdSz, hDefWrSz, hDefWSz, hDefISz, hSz0, _⟩ :=
    reach_def_sz_bounds ntm D cHash cCap ΔFn Bmax M0 Hmax Pmax subIMax Emax subEdMax subWrMax
      subWMax Smax hB4 hM0_6 hH128 le_rfl le_rfl hLogB_M0 le_rfl le_rfl le_rfl le_rfl hDCBound
  have hEncM0 : ∀ z, Nat.log2 z + 1 ≤ M0 → (encNat z).length ≤ M0 := fun z hz =>
    (length_encNat_le_log2_succ z).trans hz
  have hEncB : ∀ z ≤ Bmax, (encNat z).length ≤ M0 := fun z hz =>
    (length_encNat_le_of_le hz).trans ((length_encNat_le_log2_succ Bmax).trans hLogB_M0)
  obtain ⟨hPB, _, _, hℓB, hDepB, hRB⟩ := hB_ge n hnLe
  have hvB_lt_dep : vB < depth := Nat.lt_log2_self
  have hvB_le : vB ≤ Bmax := hvB_lt_dep.le.trans hDepB
  have hvB1_le : vB + 1 ≤ Bmax := hvB_lt_dep.trans_le hDepB
  have hpr_le : pr ≤ Bmax := (cwPrime_spec numV r).2.2.trans hPB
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
  have hr1 : 1 ≤ r := Nat.one_le_pow 7 _ (Nat.succ_pos _)
  have hLogW_M0 : Nat.log2 ((vB + 1 + 1) * (depth + 1) * (Wmax + 1) + 20) + 1 ≤ M0 :=
    reach_logW_le_M0 hα0 vB depth r Δ Bmax cf C_B mLen M0 hr1 hvB_le hDepB hRB hB4 hLogB
      hΔ_le_cf (Nat.mul_le_mul_right _ (by
        have h1 : (2 * cf + 3) * (C_B + 4) ≤ 4 * (cf + 1) * (C_B + 4) :=
          Nat.mul_le_mul_right _ (by linarith only)
        have h2 : (2 * cf + 3) * (C_B + 4) + 10 ≤ 4 * (cf + 1) * (C_B + 4) + 200 :=
          Nat.add_le_add h1 (by decide)
        exact h2.trans (Nat.add_le_add_right (Nat.le_add_right _ _) 200)))
  have hGw : G.width = vB + 1 := by simp [G, reachGraphOfInput_width, hxLen, vB]
  have hGd : G.depth = depth := by simp [G, reachGraphOfInput_depth, hxLen, depth, ℓ, vB]
  have hNumEq : G.numVertices = numV := by simp [RectLayeredDigraph.numVertices_eq, hGw, hGd, numV]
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
    exact h1.trans (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _))
  have hCm_cHash : cHash + 1 ≤ C_m :=
    (by linarith only : cHash + 1 ≤ 20 * (cHash + cCap + 4) + 200).trans
      (Nat.add_le_add_right
        (Nat.le_add_left (20 * (cHash + cCap + 4)) (4 * (cf + 1) * (C_B + 4))) 200)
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
  have hEnvEnc : (encReachEnv env).length ≤ Emax := by
    have h3 : (encNat Δ).length ≤ M0 := hEncM0 Δ (by
      have hdl : Nat.log2 Δ + 1 ≤ cf * L + 1 :=
        Nat.succ_le_succ ((nat_log2_mono hΔ_le_cfL).trans (Nat.log2_le_self _))
      have h2 : cf * L + 1 ≤ (cf + 1) * (log1PlusAlpha α mLen + 1) := by
        have ha : cf * L ≤ cf * (log1PlusAlpha α mLen + 1) :=
          Nat.mul_le_mul_left cf (hL_le_log1.trans (Nat.le_succ _))
        rw [Nat.add_mul, one_mul]
        exact Nat.add_le_add ha (Nat.succ_pos _)
      exact hdl.trans (h2.trans (Nat.mul_le_mul_right _ hCm_cf)))
    have h4 : (encNat b).length ≤ M0 := hEncM0 b (by
      have hbl : Nat.log2 b + 1 ≤ cHash * L + 1 :=
        Nat.succ_le_succ ((nat_log2_mono hbLe').trans (Nat.log2_le_self _))
      have h2 : cHash * L + 1 ≤ (cHash + 1) * (log1PlusAlpha α mLen + 1) := by
        have ha : cHash * L ≤ cHash * (log1PlusAlpha α mLen + 1) :=
          Nat.mul_le_mul_left cHash (hL_le_log1.trans (Nat.le_succ _))
        rw [Nat.add_mul, one_mul]
        exact Nat.add_le_add ha (Nat.succ_pos _)
      exact hbl.trans (h2.trans (Nat.mul_le_mul_right _ hCm_cHash)))
    have h5 : (encNat m).length ≤ M0 := hEncB m (by
      have hmℓ : m ≤ ℓ := by
        dsimp only [mEff] at hmEff'
        cases isEval
        · exact Nat.le_of_succ_le (by simpa using hmEff')
        · simpa using hmEff'
      exact hmℓ.trans hℓB)
    have h6 : (encNat cand).length ≤ M0 := by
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
    have h7 := hEncB (vB + 1) hvB1_le; have h8 := hEncB depth hDepB
    have h9 := hEncB pr hpr_le; have h10 := hEncB r hRB
    simp only [env, encReachEnv_apply, length_encPair, encBool_apply, List.length_singleton, Emax]
    linarith only [hHlenM0, hNM0, h3, h4, h5, h6, h7, h8, h9, h10]
  have hEdRun : ∀ l < depth, ∀ u < vB + 1, ∀ v < vB + 1,
      ∃ se1, DetSubRun encReachEdgeState B.edgeDone B.actEdge B.nextEdge input subEdMax PosHdr
        1 (B.startEdge (env, l, u, v)) se1 ∧ B.edgeAns se1 = G.edge l u v := by
    intro l _ u hu v hv
    have hqLe : queryIndex (k := k) (radix D n) u ≤ Bmax := by
      have h1 : queryIndex (k := k) (radix D n) u < radix D n := by
        have hdig : ∀ (r : ℕ) (v i : ℕ), 0 < r → Radix.digit r v i < r := by
          intro r v i hr
          induction i generalizing v with
          | zero => exact Nat.mod_lt v hr
          | succ i ih => exact ih (v / r)
        exact Nat.lt_of_le_of_lt (Nat.sub_le _ 1)
          (hdig (radix D n) u _ (Nat.pow_pos (Nat.succ_pos _)))
      have h2 : radix D n ≤ vB := by
        dsimp only [vB]; unfold vertexBound
        have hRpos : 0 < Fintype.card (Register k) := Fintype.card_pos_iff.mpr ⟨.inputPos⟩
        exact Nat.le_self_pow (Nat.ne_of_gt hRpos) _
      exact (h1.le.trans h2).trans hvB_le
    have hSzEd : ∀ d0 a0 : Bool,
        (encReachEdgeState ((hlen, n, u, v, queryIndex (k := k) (radix D n) u), (d0, a0))).length ≤
          subEdMax := fun d0 a0 => by
      have h3 := hEncB u (hu.le.trans hvB1_le); have h4 := hEncB v (hv.le.trans hvB1_le)
      have h5 := hEncB (queryIndex (k := k) (radix D n) u) hqLe
      simp only [encReachEdgeState_apply, length_encPair, encBool_apply, List.length_singleton,
        subEdMax]
      linarith only [hHlenM0, hNM0, h3, h4, h5]
    have hPosHlen : hlen + n ≤ PosHdr :=
      ((Nat.le_add_right (hlen + n) (m * b)).trans hInB').trans
        ((Nat.le_add_right mLen _).trans (Nat.le_add_right _ 30))
    exact reachEdge_run ntm D input env subEdMax PosHdr l u v x hxLen hxSlice
      hPosHlen hu hv hSzEd
  set tW := ℓ + 1 + b + Δ + 4
  have hWRun : ∀ l ≤ depth, ∀ u < vB + 1,
      ∃ sw1, DetSubRun encReachWeightState B.weightDone B.actWeight B.nextWeight input
        subWMax PosHdr tW (B.startWeight (env, l, u)) sw1 ∧
        B.weightAns sw1 = reachWeight G Δ r hsEff l u := by
    intro l hl u hu
    have hlvLe : layerLevel l ≤ ℓ + 1 := by
      rcases Nat.eq_zero_or_pos l with rfl | hlpos
      · simp [layerLevel_zero]
      · by_cases hld : l = depth
        · subst hld; rw [layerLevel_two_pow ℓ]
        · exact (layerLevel_of_strict_inBlock (i := ℓ) (j := 0)
            (by simpa only [zero_mul] using hlpos)
            (by simp only [zero_add, one_mul]; exact Nat.lt_of_le_of_ne hl hld)).trans
            (Nat.le_succ ℓ)
    have hcL_M0 : cHash * L + 1 ≤ M0 := by
      have ha : cHash * L ≤ cHash * (log1PlusAlpha α mLen + 1) :=
        Nat.mul_le_mul_left cHash (hL_le_log1.trans (Nat.le_succ _))
      have h2 : cHash * L + 1 ≤ (cHash + 1) * (log1PlusAlpha α mLen + 1) := by
        rw [Nat.add_mul, one_mul]; exact Nat.add_le_add ha (Nat.succ_pos _)
      exact h2.trans (Nat.mul_le_mul_right _ hCm_cHash)
    have hWordSz : ∀ off bit val, off ≤ hlen + n + m * b → bit ≤ b → val < 2 ^ bit →
        (encWordReadState (off, bit, b, val, 2 ^ bit)).length ≤ subWrMax := by
      intro off bit val hoff hbit hval
      have h1 : (encNat off).length ≤ M0 := hEncM0 off (by
        have hlo : Nat.log2 off + 1 ≤ L := Nat.succ_le_succ (nat_log2_mono (hoff.trans hInB'))
        exact hlo.trans (hL_le_log1.trans
          ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hCm_pos))))
      have h2 : (encNat bit).length ≤ M0 := hEncM0 bit (by
        have h1' : Nat.log2 bit + 1 ≤ b + 1 :=
          (Nat.succ_le_succ (Nat.log2_le_self _)).trans (Nat.succ_le_succ hbit)
        exact h1'.trans ((Nat.succ_le_succ hbLe').trans hcL_M0))
      have h3 : (encNat b).length ≤ M0 := hEncM0 b (by
        have h1' : Nat.log2 b + 1 ≤ cHash * L + 1 :=
          Nat.succ_le_succ ((nat_log2_mono hbLe').trans (Nat.log2_le_self _))
        exact h1'.trans hcL_M0)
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
      simp only [encWordReadState_eq, length_encPair, subWrMax]; linarith only [h1, h2, h3, h4, h5]
    have hΔ_le_Wmax : Δ ≤ Wmax := by
      have h1 : Δ < 2 ^ Δ := Nat.lt_two_pow_self
      have h2 : 2 ^ Δ ≤ (8 * r + 1) ^ Δ :=
        Nat.pow_le_pow_left ((by decide : 2 ≤ 9).trans (Nat.add_le_add_right
          (Nat.mul_le_mul_left 8 hr1) 1)) Δ
      exact (h1.le.trans h2).trans (Nat.le_mul_of_pos_left _ hr1)
    have hℓ1_le_dep : ℓ + 1 ≤ depth := Nat.lt_two_pow_self
    have hW_le_big : Wmax ≤ (vB + 1 + 1) * (depth + 1) * (Wmax + 1) + 20 := by
      have h1 : Wmax ≤ (vB + 1 + 1) * (depth + 1) * Wmax :=
        Nat.le_mul_of_pos_left Wmax (by positivity)
      exact (h1.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))).trans (Nat.le_add_right _ 20)
    have hB_w : ∀ stg lC lv rp acc uIdx wSt,
        stg ≤ 3 → lC ≤ l → lv ≤ layerLevel l → rp ≤ Δ → acc ≤ Wmax →
        uIdx ≤ l * (vB + 1) + u → (encWordReadState wSt).length ≤ subWrMax →
        (encReachWeightState ((stg, lC, lv, rp, acc, uIdx), env, wSt)).length ≤ subWMax := by
      intro stg lC lv rp acc uIdx wSt h1 h2 h3 h4 h5 h6 h7
      have ha1 := hEncB stg (h1.trans (Nat.le_trans (by decide : 3 ≤ 4) hB4))
      have ha2 := hEncB lC (h2.trans (hl.trans hDepB))
      have ha3 := hEncB lv (h3.trans (hlvLe.trans (hℓ1_le_dep.trans hDepB)))
      have ha4 : (encNat rp).length ≤ M0 :=
        (length_encNat_le_of_le (h4.trans (hΔ_le_Wmax.trans hW_le_big))).trans
          ((length_encNat_le_log2_succ _).trans hLogW_M0)
      have ha5 : (encNat acc).length ≤ M0 :=
        (length_encNat_le_of_le (h5.trans hW_le_big)).trans
          ((length_encNat_le_log2_succ _).trans hLogW_M0)
      have ha6 : (encNat uIdx).length ≤ M0 :=
        (length_encNat_le_of_le (h6.trans (by
          have h1' : l * (vB + 1) + u ≤ (depth + 1) * (vB + 1) := by
            have hstep : l * (vB + 1) + u ≤ (l + 1) * (vB + 1) := by
              rw [Nat.add_mul, one_mul]; exact Nat.add_le_add_left hu.le _
            exact hstep.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ hl))
          have h2' : (depth + 1) * (vB + 1) ≤ (vB + 1 + 1) * (depth + 1) := by
            rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)
          exact (h1'.trans h2').trans
            ((Nat.le_mul_of_pos_right _ (Nat.succ_pos Wmax)).trans
              (Nat.le_add_right _ 20))))).trans
          ((length_encNat_le_log2_succ _).trans hLogW_M0)
      simp only [encReachWeightState_apply, length_encPair, subWMax]
      linarith only [ha1, ha2, ha3, ha4, ha5, ha6, hEnvEnc, h7]
    have hPosMB : hlen + n + m * b ≤ PosHdr :=
      hInB'.trans ((Nat.le_add_right mLen _).trans (Nat.le_add_right _ 30))
    obtain ⟨sw1, hWR, hWA⟩ := reachWeight_run input env subWMax subWrMax PosHdr l u G hs
      hGw hGd hr1 (by rw [hNumEq]) hhsLen hhsLt hhsDrop hPosMB hl hu hB_w hWordSz hDefWrSz
    have htW_mono : layerLevel l + b + Δ + 4 ≤ tW :=
      Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hlvLe b) Δ) 4
    exact ⟨sw1, hWR.mono htW_mono, hWA⟩
  have hWle : ∀ l ≤ depth, ∀ u < vB + 1, reachWeight G Δ r hsEff l u ≤ Wmax := by
    intro l _ u _
    rw [reachWeight_eq]
    dsimp only
    split_ifs with h
    · exact Nat.zero_le _
    · have hΔ0 : 0 < Δ := hΔ1'
      have hcw :
          cwHashBits G.numVertices r (hsEff.getD ((layerLevel l - 1) / Δ) 0) (l * G.width + u) ≤
            r :=
        (cwHashBits_lt _ hr1 _ _).le
      have hmod : (layerLevel l - 1) % Δ ≤ Δ := (Nat.mod_lt _ hΔ0).le
      have hpow : (reachGamma r) ^ ((layerLevel l - 1) % Δ) ≤ (8 * r + 1) ^ Δ :=
        Nat.pow_le_pow_right (by rw [reachGamma_eq]; exact Nat.succ_pos _) hmod
      exact Nat.mul_le_mul hcw hpow
  have hSbd : ∀ (ctrl : DCCtrl) (inn : DCInner) (flg : DCFlags) (se : ReachEdgeState)
      (sw : ReachWeightState),
      (∀ z ∈ [ctrl.1, ctrl.2.1, ctrl.2.2.1, ctrl.2.2.2.1, ctrl.2.2.2.2.1, ctrl.2.2.2.2.2.1,
          ctrl.2.2.2.2.2.2.1, ctrl.2.2.2.2.2.2.2,
          inn.1, inn.2.1, inn.2.2.1, inn.2.2.2.1, inn.2.2.2.2.1, inn.2.2.2.2.2.1,
          inn.2.2.2.2.2.2.1, inn.2.2.2.2.2.2.2, flg.2.1, flg.2.2.2.2.1, flg.2.2.2.2.2],
        z ≤ (vB + 1 + 1) * (depth + 1) * (Wmax + 1) + 20) →
      (encReachEdgeState se).length ≤ subEdMax → (encReachWeightState sw).length ≤ subWMax →
      (encS (((vB + 1, depth, 2 ^ blk, if isEval then 1 else 0, 0, startID ntm (radix D n),
          depth, vB, 0), env), ctrl, inn, flg, B.initState, se, sw)).length ≤ Smax := by
    intro ctrl inn flg se sw hNums hSe hSw
    have hBig : ∀ z ≤ (vB + 1 + 1) * (depth + 1) * (Wmax + 1) + 20, (encNat z).length ≤ M0 :=
      fun z hz => (length_encNat_le_of_le hz).trans ((length_encNat_le_log2_succ _).trans hLogW_M0)
    have hSpanLe : 2 ^ blk ≤ Bmax :=
      (Nat.pow_le_pow_right two_pos (Nat.min_le_left _ _)).trans hDepB
    have hEvM : (if isEval then 1 else 0) ≤ Bmax := by
      cases isEval
      · exact Nat.zero_le _
      · exact (by decide : 1 ≤ 4).trans hB4
    have hStLe : startID ntm (radix D n) ≤ Bmax :=
      (STCON.startID_lt_vertexBound ntm c n).le.trans hvB_le
    have hAll : ∀ z ∈ ([vB + 1, depth, 2 ^ blk, if isEval then 1 else 0, 0,
        startID ntm (radix D n), depth, vB, 0,
        ctrl.1, ctrl.2.1, ctrl.2.2.1, ctrl.2.2.2.1, ctrl.2.2.2.2.1, ctrl.2.2.2.2.2.1,
        ctrl.2.2.2.2.2.2.1, ctrl.2.2.2.2.2.2.2,
        inn.1, inn.2.1, inn.2.2.1, inn.2.2.2.1, inn.2.2.2.2.1, inn.2.2.2.2.2.1,
        inn.2.2.2.2.2.2.1, inn.2.2.2.2.2.2.2, flg.2.1, flg.2.2.2.2.1, flg.2.2.2.2.2] : List ℕ),
        (encNat z).length ≤ M0 := by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hrest
      · exact hEncB _ hvB1_le
      · exact hEncB _ hDepB
      · exact hEncB _ hSpanLe
      · exact hEncB _ hEvM
      · exact hEncB 0 (Nat.zero_le _)
      · exact hEncB _ hStLe
      · exact hEncB _ hDepB
      · exact hEncB _ hvB_le
      · exact hEncB 0 (Nat.zero_le _)
      · exact hBig z (hNums z (by simpa only [List.mem_cons] using hrest))
    exact (length_encDCState_le encReachEnv encReachInitState encReachEdgeState
      encReachWeightState
      (((vB + 1, depth, 2 ^ blk, if isEval then 1 else 0, 0, startID ntm (radix D n),
        depth, vB, 0), env), ctrl, inn, flg, B.initState, se, sw)
      (M := M0) (Emax := Emax) (Imax := subIMax) (Edmax := subEdMax) (Wmax := subWMax)
      hAll hEnvEnc hDefISz hSe hSw).trans hDCBound
  obtain ⟨hBValid, hAccLe1, hAccBad, hAccM0, hAccEv⟩ :=
    layeredDCQM_valid_spec (encE := encReachEnv) (encI := encReachInitState)
      (encEd := encReachEdgeState) (encW := encReachWeightState) B (G := G)
      (w := reachWeight G Δ r hsEff) (Wmax := Wmax) (blockExp := blk)
      hInitRun hInitOk hInitPar (Nat.succ_pos _) (Nat.one_le_two_pow) hGw hGd rfl hWle
      hEdRun hWRun hSz0 hSbd hDefEdSz hDefWSz
  have hFuelLe : tI + 1 + dcBodyFuel (vB + 1) depth Wmax 1 tW ≤ T :=
    reach_fuel_le_T hα1 cHash cCap cf C_m mLen Bmax vB depth ℓ b Δ Wmax hB4 hmB hvB_le hDepB hℓB
      hbLe' hΔ_le_cfL hLogW_M0
  have hAccEq : M.acceptCount input T M.init [] =
      M.acceptCount input (tI + 1 + dcBodyFuel (vB + 1) depth Wmax 1 tW) M.init [] :=
    hBValid.acceptCount_eq_of_le hFuelLe
  have hwV_eq :
      (fun v : Fin (G.depth + 1) × Fin G.width => reachWeight G Δ r hsEff v.1.val v.2.val) =
      reachWeightV G Δ r hsEff := rfl
  refine ⟨(boundedExec_mono_pos hBValid hPosLe).mono_fuel hFuelLe,
    by rw [hAccEq]; exact hAccLe1,
    fun hnot => by rw [hAccEq]; exact hAccBad (by rwa [hwV_eq]),
    fun hiso hfalse => by rw [hAccEq]; exact hAccM0 (by rwa [hwV_eq]) (by simp [hfalse]), ?_⟩
  intro htrue hEvLe hiso
  have hblk_eq : blk = ℓ := min_eq_left (by simpa [mEff, htrue] using hEvLe)
  have hspan_eq : 2 ^ blk = depth := by rw [hblk_eq]
  have hStartLt : startID ntm (radix D n) < vB + 1 :=
    (STCON.startID_lt_vertexBound ntm c n).trans (Nat.lt_succ_self _)
  have h1 := (hAccEv (Nat.zero_le depth) hStartLt le_rfl (Nat.lt_succ_self vB)
    (Nat.zero_le depth) (by rw [hspan_eq]; simp) (by rwa [hwV_eq, hblk_eq])).1 (by simp [htrue])
  rw [hAccEq, h1]
  have hReach := reachGraphOfInput_reachable_iff ntm c x
  dsimp only at hReach
  have haEq : ((⟨0, Nat.succ_pos G.depth⟩, ⟨startID ntm (radix D n), hGw ▸ hStartLt⟩) :
        Fin (G.depth + 1) × Fin G.width) =
      (⟨0, Nat.succ_pos G.depth⟩,
        ⟨startID ntm (radix D x.length),
          (STCON.startID_lt_vertexBound ntm c x.length).trans (Nat.lt_succ_self _)⟩) := by
    exact Prod.ext rfl (Fin.ext (by simp [hxLen, D]))
  have hbEq : ((⟨depth, hGd ▸ Nat.lt_succ_self G.depth⟩, ⟨vB, hGw ▸ Nat.lt_succ_self vB⟩) :
        Fin (G.depth + 1) × Fin G.width) =
      (⟨G.depth, Nat.lt_succ_self G.depth⟩,
        ⟨vertexBound (k := k) (radix D x.length), Nat.lt_succ_self _⟩) := by
    exact Prod.ext (Fin.ext hGd.symm) (Fin.ext (by simp [hxLen, vB, D]))
  rw [← hReach]
  exact ⟨fun ⟨p⟩ => ⟨by simpa only [haEq, hbEq] using p⟩,
    fun ⟨p⟩ => ⟨by simpa only [haEq, hbEq] using p⟩⟩

/-- Master compilation theorem for the `A_reach` oracle: builds a single language `A` in
`UTISP[poly(n), log^{1+α} n]` deciding block-system `WeightCheck` (`isEval = false`) and
min-isolated `s → t` reachability (`isEval = true`) on all well-formed `hashCompQuery` inputs. -/
theorem reachOracle_spec {k : ℕ} {State : Type} [Fintype State]
    (ntm : MultiTapeNTM k Bool State) (c cHash cCap : ℕ)
    (hcCap : 1 ≤ cCap)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    (ΔFn : ℕ → ℕ) (hΔ : IsConstructibleLogAlpha α ΔFn) :
    let D := radixExponent State c
    ∃ (A : Set (List Bool)) (pA : Polynomial ℕ),
      A ∈ UTISP encBits (fun m => pA.eval m) (log1PlusAlpha α) ∧
      (∀ (isEval : Bool) (x : List Bool) (Δ b : ℕ) (hs : List ℕ) (cand : ℕ),
        let input := hashCompQuery isEval x Δ b hs cand
        let L := Nat.log2 input.length + 1
        let cap := cCap * L + 20
        let G := reachGraphOfInput ntm D x
        let ℓ := Nat.log2 (vertexBound (k := k) (radix D x.length)) + 1
        let mEff := if isEval then hs.length else hs.length + 1
        let blk := min ℓ (mEff * Δ)
        let r := (G.numVertices + 1) ^ 7
        let hsEff := if isEval then hs else hs ++ [cand]
        1 ≤ Δ → Δ ≤ ΔFn x.length → 1 ≤ b → b ≤ cHash * L →
        (∀ h ∈ hs, h < 2 ^ b) →
        (encNat x.length).length ≤ cap → (encNat Δ).length ≤ cap → (encNat b).length ≤ cap →
        (encNat hs.length).length ≤ cap → (encNat cand).length ≤ cap →
        mEff ≤ ℓ → (isEval = true → ℓ ≤ hs.length * Δ) →
        (isEval = false →
          (input ∈ A ↔ IsMinIsolatingBlocks G (reachWeightV G Δ r hsEff) blk)) ∧
        (isEval = true →
          (input ∈ A ↔
            IsMinIsolatingBlocks G (reachWeightV G Δ r hsEff) ℓ ∧
            STCON.configurationInstance ntm c x ∈ STCON))) := by
  intro D
  obtain ⟨_, ⟨cf, _, hcf⟩, ⟨_, hΔO⟩⟩ := hΔ
  have hcf_ub : ∀ n, ΔFn n ≤ cf * ⌈((Nat.log2 n + 1 : ℕ) : ℝ) ^ α⌉₊ := fun n => (hcf n).2
  have hΔ_ptls : PolyTimeLinSpace ΔFn encNat encNat := PolyTimeLinSpace.of_inO hΔO
  let B := reachBackend ntm D cHash cCap ΔFn
  let M := layeredDCQM B
  let encS := encDCState encReachEnv encReachInitState encReachEdgeState encReachWeightState
  have hBptls := reachBackend_ptls ntm D cHash cCap ΔFn hΔ_ptls
  obtain ⟨dAct, hAct⟩ := layeredDCQM_action_ptls hBptls
  obtain ⟨dNext, hNext0⟩ := layeredDCQM_next_ptls hBptls
  have hPairLen : ∀ p : DCState ReachEnv ReachInitState ReachEdgeState ReachWeightState ×
      Option Bool,
      (encPair encS (encOption encBool) p).length + 1 ≤ 4 * ((encS p.1).length + 1) := by
    intro p
    rw [length_encPair]
    have hopt : (encOption encBool p.2).length ≤ 2 := by
      cases p.2 with
      | none => simp [encOption]
      | some b => simp [encOption, encBool_apply]
    omega
  have hNext : ComputableInO M.next (encPair encS (encOption encBool)) encS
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
  let R := Fintype.card (Register k)
  let E := 28 * D * R + 4
  let C_B := 2 * E + 85
  let C_m := 4 * (cf + 1) * (C_B + 4) + 20 * (cHash + cCap + 4) + 200
  let cs := 8000 * C_m + 50000 * (cCap + cHash + 2) + 50000
  let cPos := 25 * cCap + 600
  let pB : Polynomial ℕ := Polynomial.C reachPow80 * (Polynomial.X + Polynomial.C 2) ^ E
  let pT : Polynomial ℕ :=
    Polynomial.C (2000 * (cCap + cHash + cf + 2)) * (Polynomial.X + Polynomial.C 4) ^ 2 +
    Polynomial.C (4000 * (C_m + cf + cHash + 4)) * (pB + Polynomial.C 10) ^ 8
  let A : Set (List Bool) := {input | 0 < M.acceptCount input (pT.eval input.length) M.init []}
  have hpT_eval : ∀ mLen, pT.eval mLen =
      2000 * (cCap + cHash + cf + 2) * (mLen + 4) ^ 2 +
      4000 * (C_m + cf + cHash + 4) * (reachPow80 * (mLen + 2) ^ E + 10) ^ 8 := fun mLen => by
    simp [pT, pB]
  have hmB_all : ∀ mLen, mLen + 2 ≤ reachPow80 * (mLen + 2) ^ E := fun mLen => by
    have hE1 : 1 ≤ E := (by decide : 1 ≤ 4).trans (Nat.le_add_left 4 _)
    have h2 : mLen + 2 ≤ (mLen + 2) ^ E := Nat.le_self_pow (Nat.ne_of_gt hE1) _
    have h3 : 1 ≤ reachPow80 := (by decide : 1 ≤ 4).trans four_le_reachPow80
    exact h2.trans (Nat.le_mul_of_pos_left _ h3)
  have hExec : ∀ input : List Bool,
      let mLen := input.length
      let Smax := cs * (log1PlusAlpha α mLen + 1)
      let T := pT.eval mLen
      let PosMax := cPos * (mLen + 1)
      M.BoundedExec encS input Smax PosMax false T M.init [] ∧
      M.acceptCount input T M.init [] ≤ 1 ∧
      (input ∈ A ↔ 0 < M.acceptCount input T M.init []) := by
    intro input mLen Smax T PosMax
    set L := Nat.log2 mLen + 1
    set cap := cCap * L + 20
    set PosHdr := mLen + 24 * cap + 30
    set Bmax := reachPow80 * (mLen + 2) ^ E
    set tPrime := 4 * Bmax ^ 2 + 4
    have hEst := reach_poly_estimates (k := k) D mLen
    have hB_ge := hEst.1; have hB4 : 4 ≤ Bmax := hEst.2.1
    have hLogB : Nat.log2 Bmax + 1 ≤ C_B * L := hEst.2.2
    set Hmax := 64 * (Nat.log2 PosHdr + 1) + 64 * (cap + 2) + 128
    set Pmax := 8 * (Nat.log2 Bmax + 1) + 8
    set subIMax := 32 * (Nat.log2 Bmax + 1) + 4 * Hmax + 4 * Pmax + 32
    obtain ⟨sI1, hInitRun, hInitSpec⟩ :=
      reachInit_run_any ntm D cHash cCap hcCap ΔFn input Bmax subIMax tPrime hB_ge hB4 le_rfl
    set tI := (mLen + L + 24 * cap + 30) + 2 * Bmax + tPrime + 10
    have hInitRunPos : DetSubRun encReachInitState B.initDone B.actInit B.nextInit input subIMax
        PosHdr tI B.initState sI1 := hInitRun
    cases hok : reachInitOk sI1 with
    | false =>
      have hCB1 : 1 ≤ C_B := (by decide : 1 ≤ 85).trans (Nat.le_add_left 85 _)
      obtain ⟨hPosLe, hPosLog⟩ := reach_posHdr_bounds cCap mLen
      obtain ⟨hDCBound, hLogB_M0⟩ :=
        reach_dc_space_bound cHash cCap cf C_B L (log1PlusAlpha α mLen)
          (Nat.log2 PosHdr + 1) (Nat.log2 Bmax + 1) hCB1 (Nat.succ_pos _)
          (le_log1PlusAlpha hα0 mLen) hPosLog hLogB
      set M0 := C_m * (log1PlusAlpha α mLen + 1)
      have hM0_6 : 6 ≤ M0 := (by decide : 6 ≤ 200).trans
        ((Nat.le_add_left 200 _).trans (Nat.le_mul_of_pos_right C_m (Nat.succ_pos _)))
      obtain ⟨_, _, _, _, _, hSz0, hSz19⟩ :=
        reach_def_sz_bounds ntm D cHash cCap ΔFn Bmax M0 Hmax Pmax subIMax (48 * M0 + 48)
          (32 * M0 + 32) (16 * M0 + 16) (32 * M0 + 4 * (48 * M0 + 48) + 4 * (16 * M0 + 16) + 32)
          Smax hB4 hM0_6 (Nat.le_add_left 128 _) le_rfl le_rfl hLogB_M0 le_rfl le_rfl le_rfl
          le_rfl hDCBound
      have hTI_le : tI + 2 ≤ T := by
        change tI + 2 ≤ pT.eval mLen
        rw [hpT_eval mLen]
        exact reach_init_fuel_le_T cHash cCap cf C_m mLen Bmax hB4
      obtain ⟨hBExec0, hAcc0⟩ := layeredDCQM_reject_init (encE := encReachEnv)
        (encI := encReachInitState) (encEd := encReachEdgeState) (encW := encReachWeightState)
        B hInitRunPos (Or.inl hok) hSz0 hSz19
      have hBExec := (boundedExec_mono_pos hBExec0 hPosLe).mono_fuel hTI_le
      have hAccEq : M.acceptCount input T M.init [] = 0 := by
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
      have hxSlice : ∀ i < n, input[hlen + i]? = xSlice[i]? := fun i hi => by
        dsimp only [xSlice]; rw [List.getElem?_take_of_lt hi, List.getElem?_drop]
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
          input.drop (hlen + n + i * b) = encodeHashWord b (hsSlice.getD i 0) ++ rest := by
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
        rw [hrew]; exact (List.take_append_drop b _).symm
      have hBody := reach_valid_body ntm c cHash cCap hα0 hα1 ΔFn cf hcf_ub input Bmax sI1 xSlice
        hsSlice isEval hlen n Δ b m cand hB_ge hB4 (hmB_all mLen) hLogB hInitRunPos hok hPar
        hnLe hΔ1' hΔFn' hb1' hbLe' hInB' hmEff' hCandLt hxLen hxSlice hhsLen hhsLt hhsDrop
      have hT' : T = 2000 * (cCap + cHash + cf + 2) * (mLen + 4) ^ 2 +
          4000 * (C_m + cf + cHash + 4) * (Bmax + 10) ^ 8 := hpT_eval mLen
      refine ⟨?_, ?_, Iff.rfl⟩
      · rw [hT']; exact hBody.1
      · rw [hT']; exact hBody.2.1
  let pS : Polynomial ℕ := (Polynomial.X + Polynomial.C 2) ^ 2
  obtain ⟨pA, hAUT⟩ := M.compile_UTISP (L := A) (enc := encBits) (encS := encS)
    dAct dNext hAct hNext (log1PlusAlpha α) cs cPos pT pS
    (fun m => by
      rw [show pS.eval m = (m + 2) ^ 2 by simp [pS]]
      exact log1PlusAlpha_le_poly hα1 m) hExec
  refine ⟨A, pA, hAUT, ?_⟩
  intro isEval x Δ b hs cand input L cap G ℓ mEff blk r hsEff
    hΔ1' hΔFn' hb1' hbLe' hhsLt hLenN hLenΔ hLenB hLenM hLenC hmEff' hEvLe'
  set mLen := input.length
  set PosHdr := mLen + 24 * cap + 30
  set Bmax := reachPow80 * (mLen + 2) ^ E
  set tPrime := 4 * Bmax ^ 2 + 4
  set Hmax := 64 * (Nat.log2 PosHdr + 1) + 64 * (cap + 2) + 128
  set Pmax := 8 * (Nat.log2 Bmax + 1) + 8
  set subIMax := 32 * (Nat.log2 Bmax + 1) + 4 * Hmax + 4 * Pmax + 32
  have hEst := reach_poly_estimates (k := k) D mLen
  obtain ⟨sI1, hInitRunV, hOkV, hParV⟩ :=
    reachInit_run_valid ntm D cHash cCap hcCap ΔFn isEval x Δ b hs cand Bmax subIMax tPrime
      hΔ1' hΔFn' hb1' hbLe' hLenN hLenΔ hLenB hLenM hLenC hmEff' hEvLe' hEst.1 hEst.2.1 le_rfl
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
  have hBody := reach_valid_body ntm c cHash cCap hα0 hα1 ΔFn cf hcf_ub input Bmax sI1 x hs
    isEval hlen x.length Δ b hs.length cand hEst.1 hEst.2.1 (hmB_all mLen) hEst.2.2
    hInitRunV hOkV hParV (by omega) hΔ1' hΔFn' hb1' hbLe' (by omega) hmEff' hCandLt
    rfl hxSlice rfl hhsLt hhsDrop
  have hT' : pT.eval mLen = 2000 * (cCap + cHash + cf + 2) * (mLen + 4) ^ 2 +
      4000 * (C_m + cf + cHash + 4) * (Bmax + 10) ^ 8 := hpT_eval mLen
  have hMem : input ∈ A ↔ 0 < M.acceptCount input (pT.eval mLen) M.init [] := Iff.rfl
  rw [hT'] at hMem
  have hNumV : G.numVertices = (2 ^ ℓ + 1) * (vertexBound (k := k) (radix D x.length) + 1) := by
    simp [G, RectLayeredDigraph.numVertices_eq, reachGraphOfInput_depth,
      reachGraphOfInput_width, ℓ]
  have hrEq : r = ((2 ^ ℓ + 1) * (vertexBound (k := k) (radix D x.length) + 1) + 1) ^ 7 := by
    dsimp only [r]; rw [hNumV]
  have hAccLe1 := hBody.2.1
  have hAccBad := hBody.2.2.1
  have hAccM0 := hBody.2.2.2.1
  have hAccEv := hBody.2.2.2.2
  rw [← hrEq] at hAccBad hAccM0 hAccEv
  constructor
  · intro hfalse
    rw [hMem]
    constructor
    · intro hpos
      by_contra hnot
      have h0 := hAccBad hnot
      rw [h0] at hpos; exact Nat.lt_irrefl 0 hpos
    · intro hiso
      rw [hAccM0 hiso hfalse]; exact Nat.zero_lt_one
  · intro htrue
    rw [hMem]
    have hblk_eq : blk = ℓ := min_eq_left (by simpa [mEff, htrue] using hEvLe' htrue)
    constructor
    · intro hpos
      have hiso : IsMinIsolatingBlocks G (reachWeightV G Δ r hsEff) ℓ := by
        by_contra hnot
        have hnot' : ¬ IsMinIsolatingBlocks G (reachWeightV G Δ r hsEff) blk := by
          rwa [hblk_eq]
        have h0 := hAccBad hnot'
        rw [h0] at hpos; exact Nat.lt_irrefl 0 hpos
      have hAccEq1 : M.acceptCount input (2000 * (cCap + cHash + cf + 2) * (mLen + 4) ^ 2 +
          4000 * (C_m + cf + cHash + 4) * (Bmax + 10) ^ 8) M.init [] = 1 :=
        le_antisymm hAccLe1 hpos
      exact ⟨hiso, (hAccEv htrue (hEvLe' htrue) hiso).mp hAccEq1⟩
    · rintro ⟨hiso, hst⟩
      rw [(hAccEv htrue (hEvLe' htrue) hiso).mpr hst]; exact Nat.zero_lt_one

end ReachOracle

end Papers.arxiv_2512_09374
