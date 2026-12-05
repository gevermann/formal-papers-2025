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

public import Papers.arxiv_2512_09374.CatalyticCompositionElimDefs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Black-Box Oracle Elimination Simulation Proofs

Simulation proofs (`toElimQM_simulates`) for the oracle-free `CatalyticOracleQueryMachine`
`toElimQM` defined in `CatalyticCompositionElimDefs`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Complexity

namespace CatalyticImplicitOracleMachine

/-- Exact simulation of one black-box oracle call inside `toElimQM`: running `M_in` on the virtual
query `q` restores `τ₂`, preserves `τ₁` and `out`, and returns `some (decide (q ∈ A))`! -/
private theorem toElimQM_run_inner {σ ρ : Type} {encS : σ ↪ List Bool} {encR : ρ ↪ List Bool}
    {kIn nSt : ℕ} {StateIn : Type}
    (M : CatalyticImplicitOracleMachine σ ρ) (M_in : CatalyticTM kIn StateIn)
    (eIn : StateIn ≃ Fin nSt) (c1Fn cIn : ℕ → ℕ)
    (A : Set (List Bool)) {c1 c2 : ℕ}
    (qWord : σ → (Fin c1 → Bool) → List Bool) (input out : List Bool)
    (s : σ) (τ1 : Fin c1 → Bool) (τ2 : Fin c2 → Bool)
    {Tq Sq Pq tIn sIn : ℕ}
    (hq : M.QReaderSpecAt encR input qWord s τ1 Tq Sq Pq)
    (hc2le : cIn (qWord s τ1).length ≤ c2)
    (hMin : M_in.ComputesCatalytically (qWord s τ1) (cIn (qWord s τ1).length)
      (encBool (@decide (qWord s τ1 ∈ A) (Classical.propDecidable _))) tIn sIn) :
    let E := M.toElimQM M_in eIn c1Fn cIn
    let q := qWord s τ1
    let c2Req := cIn q.length
    let τ := catSplice τ1 τ2
    ∃ steps ≤ (q.length + 1) * (Tq + 1) + (tIn + 1) * (Tq + 5) + 1,
      let sim := fun j => (E.step ∅ input)^[j]
        ⟨⟨2, false, input.length, c1, s, 0, 0, M.qInit (s, 0), none, 0, 0, none, none, none, []⟩,
          τ, [], out⟩
      sim steps =
        ⟨⟨1, false, input.length, c1,
            M.next (s, some (@decide (q ∈ A) (Classical.propDecidable _))), 0, 0,
            M.qInit (M.next (s, some (@decide (q ∈ A) (Classical.propDecidable _))), 0),
            none, 0, 0, none, none, none, []⟩,
          τ, [], out⟩ ∧
      (∀ j < steps, E.halted (sim j).state = false ∧ (E.action (sim j).state).IsOracleFree) ∧
      (∀ j < steps, (encSimElimSt encS encR nSt (sim j).state).length ≤
        30 * (encS s).length + 30 * Sq + 60 * (Nat.log2 (input.length + c1 + q.length + c2Req) +
          1) +
        40 * sIn + 20 * kIn + 20 * (Nat.log2 nSt + 1) + 120) ∧
      (∀ j < steps, (E.action (sim j).state).scanPos ≤ max Pq (c1 + c2Req)) := by
  classical
  intro E q c2Req τ
  let Sbound := 30 * (encS s).length + 30 * Sq +
    60 * (Nat.log2 (input.length + c1 + q.length + c2Req) + 1) +
    40 * sIn + 20 * kIn + 20 * (Nat.log2 nSt + 1) + 120
  have hlog : ∀ m ≤ input.length + c1 + q.length + c2Req,
      (encNat m).length ≤ Nat.log2 (input.length + c1 + q.length + c2Req) + 1 :=
    fun m hm => length_encNat_le_log2 hm
  have hstLen : ∀ (ph : Fin 6) (sb : Bool) (qL c2r iP cP : ℕ) (r : ρ) (qI : Option (Fin nSt))
      (sI sC oB : Option Bool) (tps : List ZipTape),
      qL ≤ q.length → c2r ≤ c2Req → iP ≤ q.length + 1 → cP ≤ c2Req + 1 →
      (encR r).length ≤ Sq →
      (tps.map fun tp => tp.1.length + tp.2.length).sum ≤ sIn → tps.length ≤ kIn →
      (encSimElimSt encS encR nSt ⟨ph, sb, input.length, c1, s, qL, c2r, r, qI, iP, cP,
        sI, sC, oB, tps⟩).length ≤ Sbound := by
    intro ph sb qL c2r iP cP r qI sI sC oB tps hqL hc2r hiP hcP hr htpsS htpsL
    have hph : (encFinNat ph).length ≤ 3 := by
      have : ph.val < 2 ^ 3 := by have := ph.isLt; omega
      exact length_encNat_le_of_lt_two_pow this
    have hqI : (encOption (encFinNat (n := nSt)) qI).length ≤ Nat.log2 nSt + 2 := by
      cases qI with
      | none => simp
      | some v =>
        simp only [encOption_some, List.length_cons, encFinNat_eq, Function.Embedding.trans_apply,
          Fin.valEmbedding_apply]
        have := length_encNat_le_log2 (le_of_lt v.isLt)
        omega
    have hlIn := hlog input.length (by omega)
    have hlc1 := hlog c1 (by omega)
    have hlqL := hlog qL (by omega)
    have hlc2 := hlog c2r (by omega)
    have hliP : (encNat iP).length ≤ Nat.log2 (input.length + c1 + q.length + c2Req) + 2 :=
      length_encNat_le_log2_add_two (by omega)
    have hlcP : (encNat cP).length ≤ Nat.log2 (input.length + c1 + q.length + c2Req) + 2 :=
      length_encNat_le_log2_add_two (by omega)
    have hopt : ∀ o : Option Bool, (encOption encBool o).length ≤ 2 := fun o => by
      cases o <;> simp
    have hzt := length_encZipTapes_le tps
    have h1 := hopt sI; have h2 := hopt sC; have h3 := hopt oB
    have hsb : (encBool sb).length = 1 := rfl
    rw [length_encSimElimSt_eq]
    dsimp only [Sbound]
    omega
  -- Helper: running `M.qMachine` inside phase 2 or phase 4
  have hRunQ : ∀ (ph : Fin 6) (hph : ph = 2 ∨ ph = 4) (sb : Bool) (qL c2r iP cP pos : ℕ)
      (qI : Option (Fin nSt)) (sI sC oB : Option Bool) (tps : List ZipTape)
      (τcur : Fin (c1 + c2) → Bool),
      catPrefix τcur = τ1 → pos ≤ q.length →
      ∃ tq ≤ Tq, ∃ rFin : ρ,
        let runQ := fun j => (E.step ∅ input)^[j]
          ⟨⟨ph, sb, input.length, c1, s, qL, c2r, M.qInit (s, pos), qI, iP, cP, sI, sC, oB, tps⟩,
            τcur, [], out⟩
        runQ tq = ⟨⟨ph, sb, input.length, c1, s, qL, c2r, rFin, qI, iP, cP, sI, sC, oB, tps⟩,
          τcur, [], out⟩ ∧
        M.qMachine.halted rFin = true ∧ M.qOut rFin = q[pos]? ∧ (encR rFin).length ≤ Sq ∧
        (∀ j ≤ tq, ∃ rj : ρ,
          runQ j = ⟨⟨ph, sb, input.length, c1, s, qL, c2r, rj, qI, iP, cP, sI, sC, oB, tps⟩,
            τcur, [], out⟩ ∧ (encR rj).length ≤ Sq) ∧
        (∀ j < tq, (E.action (runQ j).state).IsOracleFree ∧
          (E.action (runQ j).state).scanPos ≤ Pq) := by
    intro ph hph sb qL c2r iP cP pos qI sI sC oB tps τcur hpref hpos
    have hpos' : pos ≤ (qWord s (catPrefix τcur)).length := by rw [hpref]; exact hpos
    obtain ⟨tq, htq, hqH, hqPre, hqO, hqτ, hqS, hqAct⟩ :=
      qReader_run_ext M encR (A := ∅) (qb := []) (out := out) s τcur pos (hpref.symm ▸ hq) hpos'
    let qRun := fun j => (M.qMachine.step ∅ input)^[j] ⟨M.qInit (s, pos), τcur, [], out⟩
    let runQ := fun j => (E.step ∅ input)^[j]
      ⟨⟨ph, sb, input.length, c1, s, qL, c2r, M.qInit (s, pos), qI, iP, cP, sI, sC, oB, tps⟩,
        τcur, [], out⟩
    have hsync : ∀ j ≤ tq,
        runQ j = ⟨⟨ph, sb, input.length, c1, s, qL, c2r, (qRun j).state, qI, iP, cP,
          sI, sC, oB, tps⟩, τcur, [], out⟩ := by
      intro j hj
      induction j with
      | zero => rfl
      | succ j ih =>
        have hjlt : j < tq := by omega
        have hnh : M.qMachine.halted (qRun j).state = false := hqPre j hjlt
        obtain ⟨hτj, hqbj, houtj⟩ := hqτ j hjlt.le
        obtain ⟨hτs, hqbs, houts⟩ := hqτ (j + 1) hj
        rw [show runQ (j + 1) = E.step ∅ input (runQ j) from Function.iterate_succ_apply' _ _ _,
          ih hjlt.le]
        have hqStep : qRun (j + 1) = M.qMachine.step ∅ input (qRun j) :=
          Function.iterate_succ_apply' _ _ _
        have hqSt_eq : (qRun (j + 1)).state = M.qMachine.next ((qRun j).state,
            (execCatOpSem ∅ input τcur [] out (M.qMachine.action (qRun j).state)).2.2.2) := by
          rw [hqStep]; dsimp only [CatalyticOracleQueryMachine.step_eq]
          rw [hnh, hτj, hqbj, houtj]; simp
        have hres_eq : (execCatOpSem ∅ input τcur [] out (M.qMachine.action (qRun j).state)).1 =
          τcur ∧
            (execCatOpSem ∅ input τcur [] out (M.qMachine.action (qRun j).state)).2.1 = [] ∧
            (execCatOpSem ∅ input τcur [] out (M.qMachine.action (qRun j).state)).2.2.1 = out := by
          have h1 := congrArg CatalyticOracleQueryMachine.Cfg.catTape hqStep
          have h2 := congrArg CatalyticOracleQueryMachine.Cfg.queryBuf hqStep
          have h3 := congrArg CatalyticOracleQueryMachine.Cfg.output hqStep
          dsimp only [CatalyticOracleQueryMachine.step_eq] at h1 h2 h3
          rw [hnh, hτj, hqbj, houtj] at h1 h2 h3
          rw [hτs] at h1; rw [hqbs] at h2; rw [houts] at h3
          exact ⟨h1.symm, h2.symm, h3.symm⟩
        unfold E; dsimp only [toElimQM_eq, CatalyticOracleQueryMachine.step_eq]
        rcases hph with rfl | rfl
        · simp only [show (2 : Fin 6) ≠ 0 by decide, show (2 : Fin 6) ≠ 1 by decide,
            decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hnh,
            hres_eq.1, hres_eq.2.1, hres_eq.2.2, hqSt_eq]
        · simp only [show (4 : Fin 6) ≠ 0 by decide, show (4 : Fin 6) ≠ 1 by decide,
            show (4 : Fin 6) ≠ 2 by decide, show (4 : Fin 6) ≠ 3 by decide,
            decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hnh,
            hres_eq.1, hres_eq.2.1, hres_eq.2.2, hqSt_eq]
    refine ⟨tq, htq, (qRun tq).state, hsync tq le_rfl, hqH, by rwa [hpref] at hqO, hqS tq le_rfl,
      fun j hj => ⟨(qRun j).state, hsync j hj, hqS j hj⟩, fun j hj => ?_⟩
    dsimp only
    change (E.action (runQ j).state).IsOracleFree ∧ (E.action (runQ j).state).scanPos ≤ Pq
    rw [hsync j hj.le]
    have hnh := hqPre j hj
    obtain ⟨hro, hsc⟩ := hqAct j hj
    dsimp only [qRun] at hnh hro hsc ⊢
    rcases hph with rfl | rfl <;>
      simpa [E, toElimQM_eq, hnh] using And.intro hro.isOracleFree hsc
  -- Stage A: Phase 2 measures `qLen = q.length` and initializes Phase 3.
  have hMeas : ∀ m ≤ q.length,
      ∃ t ≤ m * (Tq + 1),
        let runM := fun j => (E.step ∅ input)^[j]
          ⟨⟨2, false, input.length, c1, s, 0, 0, M.qInit (s, 0), none, 0, 0, none, none, none, []⟩,
            τ, [], out⟩
        runM t =
          ⟨⟨2, false, input.length, c1, s, m, 0, M.qInit (s, m), none, 0, 0, none, none, none, []⟩,
            τ, [], out⟩ ∧
        (∀ j < t, E.halted (runM j).state = false ∧ (E.action (runM j).state).IsOracleFree ∧
          (encSimElimSt encS encR nSt (runM j).state).length ≤ Sbound ∧
          (E.action (runM j).state).scanPos ≤ max Pq (c1 + c2Req)) := by
    intro m hm
    induction m with
    | zero => exact ⟨0, by omega, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨t0, ht0, hst0, hinv0⟩ := ih (by omega)
      dsimp only at hst0 hinv0
      obtain ⟨tq, htq, rFin, hrf, hqH, hqO, hrS, hqAll, hqAct⟩ :=
        hRunQ 2 (Or.inl rfl) false m 0 0 0 m none none none none [] τ (catPrefix_catSplice τ1 τ2)
          (by omega)
      dsimp only at hrf hqH hqO hrS hqAll hqAct
      have hsome : (q[m]? : Option Bool).isSome = true := by
        rw [List.getElem?_eq_getElem (by omega)]; rfl
      have hstepEnd : (E.step ∅ input)^[tq + 1]
          ⟨⟨2, false, input.length, c1, s, m, 0, M.qInit (s, m), none, 0, 0, none, none, none, []⟩,
            τ, [], out⟩ =
          ⟨⟨2, false, input.length, c1, s, m + 1, 0, M.qInit (s, m + 1), none, 0, 0, none, none,
            none, []⟩, τ, [], out⟩ := by
        rw [Function.iterate_succ_apply', hrf]
        unfold E; dsimp only [toElimQM_eq, CatalyticOracleQueryMachine.step_eq]
        simp [hqH, hqO, hsome, execCatOpSem_eq]
      refine ⟨t0 + (tq + 1), by nlinarith, ?_, ?_⟩
      · change (E.step ∅ input)^[t0 + (tq + 1)] _ = _
        rw [Nat.add_comm t0 (tq + 1), Function.iterate_add_apply, hst0]; exact hstepEnd
      · intro j hj
        dsimp only
        by_cases hlt : j < t0
        · exact hinv0 j hlt
        · have hj' : j - t0 ≤ tq := by omega
          have heqj : (E.step ∅ input)^[j]
              ⟨⟨2, false, input.length, c1, s, 0, 0, M.qInit (s, 0), none, 0, 0, none, none, none,
                []⟩, τ, [], out⟩ = (E.step ∅ input)^[j - t0]
              ⟨⟨2, false, input.length, c1, s, m, 0, M.qInit (s, m), none, 0, 0, none, none, none,
                []⟩, τ, [], out⟩ := by
            conv_lhs => rw [show j = (j - t0) + t0 by omega, Function.iterate_add_apply, hst0]
          rw [heqj]
          obtain ⟨rj, hrj, hrjS⟩ := hqAll (j - t0) hj'
          refine ⟨by rw [hrj]; rfl, ?_, ?_, ?_⟩
          · by_cases hltq : j - t0 < tq
            · exact (hqAct _ hltq).1
            · rw [show j - t0 = tq by omega, hrf]; simp [E, toElimQM_eq, hqH, CatOp.IsOracleFree_eq]
          · rw [hrj]
            exact hstLen 2 false m 0 0 0 rj none none none none [] (by omega) (by omega)
              (by omega) (by omega) hrjS (by simp) (by simp)
          · by_cases hltq : j - t0 < tq
            · exact (hqAct _ hltq).2.trans (le_max_left _ _)
            · rw [show j - t0 = tq by omega, hrf]; simp [E, toElimQM_eq, hqH, CatOp.scanPos_eq]
  obtain ⟨tm0, htm0, hstm0, hinvm0⟩ := hMeas q.length le_rfl
  dsimp only at hstm0 hinvm0
  obtain ⟨tqm, htqm, rFinM, hrfM, hqHM, hqOM, hrSM, hqAllM, hqActM⟩ :=
    hRunQ 2 (Or.inl rfl) false q.length 0 0 0 q.length none none none none [] τ
      (catPrefix_catSplice τ1 τ2) le_rfl
  dsimp only at hrfM hqHM hqOM hrSM hqAllM hqActM
  have hnoneM : q[q.length]? = none := List.getElem?_eq_none le_rfl
  have hInit3 : (E.step ∅ input)^[tm0 + (tqm + 1)]
      ⟨⟨2, false, input.length, c1, s, 0, 0, M.qInit (s, 0), none, 0, 0, none, none, none, []⟩,
        τ, [], out⟩ =
      ⟨⟨3, false, input.length, c1, s, q.length, c2Req, rFinM, some (eIn M_in.q₀), 1, 0,
        none, none, none, List.replicate kIn ([], [])⟩, τ, [], out⟩ := by
    rw [Nat.add_comm tm0 _, Function.iterate_add_apply, hstm0, Function.iterate_succ_apply', hrfM]
    unfold E; dsimp only [toElimQM_eq, CatalyticOracleQueryMachine.step_eq]
    simp [hqHM, hqOM, execCatOpSem_eq, c2Req]
  -- Stage B: Simulate `j = 0 .. tIn` steps of `M_in` on `(q, τ2[0..c2Req))`!
  change c2Req ≤ c2 at hc2le
  let τ2Init : Fin c2Req → Bool := catSlice τ c2Req hc2le
  have hMin_spec := hMin τ2Init
  let cfgIn (j : ℕ) := M_in.run q τ2Init j
  let spliceInner (τin : Fin c2Req → Bool) : Fin (c1 + c2) → Bool :=
    fun i => if h1 : i.val < c1 then τ1 ⟨i.val, h1⟩
      else if h2 : i.val - c1 < c2Req then τin ⟨i.val - c1, h2⟩
      else τ2 ⟨i.val - c1, by omega⟩
  have hspl_init : spliceInner τ2Init = τ := by
    funext ⟨i, hi⟩; unfold spliceInner τ2Init τ; dsimp only [catSlice_eq, catSplice_eq]
    by_cases h1 : i < c1; · simp [h1]
    by_cases h2 : i - c1 < c2Req
    · simp only [h1, h2, show ¬ (c1 + (i - c1) < c1) by omega, ↓reduceDIte]
      exact congrArg τ2 (Fin.ext (by dsimp only; omega))
    · simp [h1, h2]
  have hspl_pref : ∀ τin, catPrefix (spliceInner τin) = τ1 := fun τin => by
    funext ⟨i, hi⟩; simp [catPrefix_eq, spliceInner, hi]
  have hspl_get : ∀ τin (p : ℕ) (hp : p < c2Req),
      spliceInner τin ⟨c1 + p, by omega⟩ = τin ⟨p, hp⟩ := fun τin p hp => by
    unfold spliceInner
    simp only [show ¬ (c1 + p < c1) by omega, show c1 + p - c1 < c2Req by omega, ↓reduceDIte]
    exact congrArg τin (Fin.ext (by dsimp only; omega))
  have hspl_upd : ∀ τin (p : ℕ) (hp : p < c2Req) (b : Bool),
      Function.update (spliceInner τin) ⟨c1 + p, by omega⟩ b =
        spliceInner (Function.update τin ⟨p, hp⟩ b) := fun τin p hp b => by
    funext ⟨i, hi⟩
    by_cases heq : i = c1 + p
    · subst heq
      simp only [Function.update_self, spliceInner, show ¬ (c1 + p < c1) by omega,
        show c1 + p - c1 < c2Req by omega, ↓reduceDIte]
      have hidx : (⟨c1 + p - c1, by omega⟩ : Fin c2Req) = ⟨p, hp⟩ := by ext; dsimp only; omega
      rw [hidx, Function.update_self]
    · have hne : (⟨i, hi⟩ : Fin (c1 + c2)) ≠ ⟨c1 + p, by omega⟩ :=
        fun h => heq (congrArg Fin.val h)
      rw [Function.update_of_ne hne]
      unfold spliceInner
      split_ifs with h1 h2
      · rfl
      · have hne2 : (⟨i - c1, h2⟩ : Fin c2Req) ≠ ⟨p, hp⟩ := fun h => by
          have := congrArg Fin.val h; dsimp only at h1 this; omega
        rw [Function.update_of_ne hne2]
      · rfl
  have hSimIn : ∀ m ≤ tIn,
      ∃ steps ≤ m * (Tq + 5), ∃ (rM : ρ) (tpsM : List ZipTape),
        let runI := fun j => (E.step ∅ input)^[j]
          ⟨⟨3, false, input.length, c1, s, q.length, c2Req, rFinM, some (eIn M_in.q₀), 1, 0,
            none, none, none, List.replicate kIn ([], [])⟩, τ, [], out⟩
        runI steps =
          ⟨⟨3, false, input.length, c1, s, q.length, c2Req, rM,
            (cfgIn m).tapes.state.map eIn, (cfgIn m).tapes.inputPos.val, (cfgIn m).catPos.val,
            none, none, (cfgIn m).tapes.output.head?, tpsM⟩,
            spliceInner (cfgIn m).catTape, [], out⟩ ∧
        (encR rM).length ≤ Sq ∧ tpsM.length = kIn ∧
        (∀ i : Fin kIn, ZipRepresents (tpsM.getD i.val ([], []))
          ((cfgIn m).tapes.workTapePos i) ((cfgIn m).tapes.workTapes i)
          (M_in.visitedByTape (M_in.initCfg q τ2Init) m i)) ∧
        (∀ j < steps, E.halted (runI j).state = false ∧ (E.action (runI j).state).IsOracleFree ∧
          (encSimElimSt encS encR nSt (runI j).state).length ≤ Sbound ∧
          (E.action (runI j).state).scanPos ≤ max Pq (c1 + c2Req)) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨0, by omega, rFinM, List.replicate kIn ([], []), ?_, hrSM, by simp, ?_,
        fun _ h => absurd h (Nat.not_lt_zero _)⟩
      · dsimp only; simp [cfgIn, CatalyticTM.run_eq, CatalyticTM.runFrom_eq, CatalyticTM.initCfg_eq,
          CatalyticCfg.init_eq, Turing.Cfg.init, hspl_init]
      · intro i
        rw [show (List.replicate kIn (([] : List (Option Bool)), ([] : List (Option Bool)))).getD
          i.val ([], []) = ([], []) by simp [List.getD_eq_getElem?_getD, i.isLt]]
        simpa [cfgIn, CatalyticTM.run_eq, CatalyticTM.initCfg_eq, CatalyticCfg.init_eq,
          Turing.Cfg.init,
          CatalyticTM.visitedByTape_eq] using zipRepresents_blank
    | succ m ih =>
      obtain ⟨t0, ht0, rM, tpsM, hst0, hrMS, htpsL, hzipM, hinv0⟩ := ih (by omega)
      dsimp only at hst0 hinv0
      have hwsM : (tpsM.map fun tp => tp.1.length + tp.2.length).sum ≤ sIn := by
        have hsum_eq : (tpsM.map fun tp => tp.1.length + tp.2.length).sum =
            ∑ i : Fin kIn, ((tpsM.getD i.val ([], [])).1.length +
              (tpsM.getD i.val ([], [])).2.length) := by
          have hof : tpsM = List.ofFn fun i : Fin kIn => tpsM.getD i.val ([], []) := by
            refine List.ext_getElem (by simp [htpsL]) fun i h1 h2 => ?_
            simp [List.getD_eq_getElem?_getD, h1]
          conv_lhs => rw [hof, List.map_ofFn]
          exact List.sum_ofFn
        rw [hsum_eq]
        calc ∑ i : Fin kIn, ((tpsM.getD i.val ([], [])).1.length +
                (tpsM.getD i.val ([], [])).2.length)
            ≤ ∑ i : Fin kIn, (M_in.visitedByTape (M_in.initCfg q τ2Init) m i).card :=
              Finset.sum_le_sum fun i _ => zipRepresents_length_le (hzipM i)
          _ = M_in.workSpace (M_in.initCfg q τ2Init) m := rfl
          _ ≤ M_in.workSpace (M_in.initCfg q τ2Init) tIn :=
              M_in.workSpace_mono _ (by omega)
          _ ≤ sIn := hMin_spec.2.2.2
      cases hqM : (cfgIn m).tapes.state with
      | none =>
        have hfix : cfgIn (m + 1) = cfgIn m := by
          change M_in.run q τ2Init (m + 1) = M_in.run q τ2Init m
          rw [CatalyticTM.run_eq,
            CatalyticTM.runFrom_succ]; exact CatalyticTM.step_of_halted M_in hqM
        refine ⟨t0, by nlinarith, rM, tpsM, by rw [hfix]; exact hst0, hrMS, htpsL, ?_, hinv0⟩
        intro i; rw [hfix]
        exact zipRepresents_mono (hzipM i) (M_in.visitedByTape_mono _ (Nat.le_succ m) i)
      | some qCur =>
        -- One live step of `M_in`: phases 3 -> (4 if in range) -> 5(false) -> 5(true) -> 3.
        let cCur := cfgIn m
        let inPosV := cCur.tapes.inputPos.val
        let catPosV := cCur.catPos.val
        have hiP_le : inPosV ≤ q.length + 1 := Nat.lt_succ_iff.mp cCur.tapes.inputPos.isLt
        have hcP_le : catPosV ≤ c2Req + 1 := Nat.lt_succ_iff.mp cCur.catPos.isLt
        have hst0' : (E.step ∅ input)^[t0] ⟨⟨3, false, input.length, c1, s, q.length, c2Req, rFinM,
            some (eIn M_in.q₀), 1, 0, none, none, none, List.replicate kIn ([], [])⟩, τ, [], out⟩ =
            ⟨⟨3, false, input.length, c1, s, q.length, c2Req, rM, some (eIn qCur),
              inPosV, catPosV, none, none, cCur.tapes.output.head?, tpsM⟩,
              spliceInner cCur.catTape, [], out⟩ := by
          simpa [cCur, inPosV, catPosV, hqM] using hst0
        -- Phase 3 -> Phase 5 (with `savedIn = cCur.tapes.inputSymbol`) in `≤ Tq + 2` steps:
        have hTo5 : ∃ tA ≤ Tq + 2, ∃ rA : ρ,
            let runA := fun j => (E.step ∅ input)^[j]
              ⟨⟨3, false, input.length, c1, s, q.length, c2Req, rM, some (eIn qCur),
                inPosV, catPosV, none, none, cCur.tapes.output.head?, tpsM⟩,
                spliceInner cCur.catTape, [], out⟩
            runA tA =
              ⟨⟨5, false, input.length, c1, s, q.length, c2Req, rA, some (eIn qCur),
                inPosV, catPosV, cCur.tapes.inputSymbol, none, cCur.tapes.output.head?, tpsM⟩,
                spliceInner cCur.catTape, [], out⟩ ∧
            (encR rA).length ≤ Sq ∧
            (∀ j < tA, E.halted (runA j).state = false ∧ (E.action (runA j).state).IsOracleFree ∧
              (encSimElimSt encS encR nSt (runA j).state).length ≤ Sbound ∧
              (E.action (runA j).state).scanPos ≤ max Pq (c1 + c2Req)) := by
          by_cases hinR : 1 ≤ inPosV ∧ inPosV ≤ q.length
          · have hsym : cCur.tapes.inputSymbol = q[inPosV - 1]? := by
              rw [Turing.inputSymbolInner (inPosV - 1) (by omega) (by omega),
                List.getElem?_eq_getElem (by omega)]
            have hstep34 : (E.step ∅ input)^[1]
                ⟨⟨3, false, input.length, c1, s, q.length, c2Req, rM, some (eIn qCur),
                  inPosV, catPosV, none, none, cCur.tapes.output.head?, tpsM⟩,
                  spliceInner cCur.catTape, [], out⟩ =
                ⟨⟨4, false, input.length, c1, s, q.length, c2Req, M.qInit (s, inPosV - 1),
                  some (eIn qCur), inPosV, catPosV, none, none, cCur.tapes.output.head?, tpsM⟩,
                  spliceInner cCur.catTape, [], out⟩ := by
              simp [CatalyticOracleQueryMachine.step_eq, E, toElimQM_eq, hinR, execCatOpSem_eq]
            obtain ⟨tq, htq, rA, hrA, hqHA, hqOA, hrAS, hqAllA, hqActA⟩ :=
              hRunQ 4 (Or.inr rfl) false q.length c2Req inPosV catPosV (inPosV - 1)
                (some (eIn qCur)) none none cCur.tapes.output.head? tpsM
                (spliceInner cCur.catTape) (hspl_pref _) (by omega)
            dsimp only at hrA hqHA hqOA hrAS hqAllA hqActA
            have hstep45 : (E.step ∅ input)^[tq + 1]
                ⟨⟨4, false, input.length, c1, s, q.length, c2Req, M.qInit (s, inPosV - 1),
                  some (eIn qCur), inPosV, catPosV, none, none, cCur.tapes.output.head?, tpsM⟩,
                  spliceInner cCur.catTape, [], out⟩ =
                ⟨⟨5, false, input.length, c1, s, q.length, c2Req, rA, some (eIn qCur),
                  inPosV, catPosV, cCur.tapes.inputSymbol, none, cCur.tapes.output.head?, tpsM⟩,
                  spliceInner cCur.catTape, [], out⟩ := by
              rw [Function.iterate_succ_apply', hrA]
              unfold E; dsimp only [toElimQM_eq, CatalyticOracleQueryMachine.step_eq]
              simp [hqHA, hqOA, hsym, execCatOpSem_eq]
            refine ⟨1 + (tq + 1), by omega, rA, ?_, hrAS, ?_⟩
            · change (E.step ∅ input)^[1 + (tq + 1)] _ = _
              rw [Nat.add_comm 1 _, Function.iterate_add_apply, hstep34]; exact hstep45
            · intro j hj
              cases j with
              | zero =>
                refine ⟨rfl, by simp [E, toElimQM_eq, CatOp.IsOracleFree_eq], ?_,
                  by simp [E, toElimQM_eq, CatOp.scanPos_eq]⟩
                exact hstLen 3 false q.length c2Req inPosV catPosV rM (some (eIn qCur))
                  none none _ tpsM le_rfl le_rfl hiP_le hcP_le hrMS hwsM (le_of_eq htpsL)
              | succ j =>
                have hrunj : (E.step ∅ input)^[j + 1]
                    ⟨⟨3, false, input.length, c1, s, q.length, c2Req, rM, some (eIn qCur),
                      inPosV, catPosV, none, none, cCur.tapes.output.head?, tpsM⟩,
                      spliceInner cCur.catTape, [], out⟩ = (E.step ∅ input)^[j]
                    ⟨⟨4, false, input.length, c1, s, q.length, c2Req, M.qInit (s, inPosV - 1),
                      some (eIn qCur), inPosV, catPosV, none, none, cCur.tapes.output.head?, tpsM⟩,
                      spliceInner cCur.catTape, [], out⟩ := by
                  rw [Function.iterate_succ_apply, ← Function.iterate_one (E.step ∅ input), hstep34]
                dsimp only
                rw [hrunj]
                obtain ⟨rj, hrj, hrjS⟩ := hqAllA j (by omega)
                refine ⟨by rw [hrj]; rfl, ?_, ?_, ?_⟩
                · by_cases hltq : j < tq
                  · exact (hqActA j hltq).1
                  · rw [show j =
                    tq by omega, hrA]; simp [E, toElimQM_eq, hqHA, CatOp.IsOracleFree_eq]
                · rw [hrj]
                  exact hstLen 4 false q.length c2Req inPosV catPosV rj (some (eIn qCur))
                    none none _ tpsM le_rfl le_rfl hiP_le hcP_le hrjS hwsM (le_of_eq htpsL)
                · by_cases hltq : j < tq
                  · exact (hqActA j hltq).2.trans (le_max_left _ _)
                  · rw [show j = tq by omega, hrA]; simp [E, toElimQM_eq, hqHA, CatOp.scanPos_eq]
          · have hsym : cCur.tapes.inputSymbol = none :=
              Turing.inputSymbol_eq_none_of_boundary (by omega)
            refine ⟨1, by omega, rM, ?_, hrMS, ?_⟩
            · simp [CatalyticOracleQueryMachine.step_eq, E, toElimQM_eq, hinR, hsym,
              execCatOpSem_eq]
            · intro j hj
              rw [Nat.lt_one_iff.mp hj]
              refine ⟨rfl, by simp [E, toElimQM_eq, CatOp.IsOracleFree_eq], ?_,
                by simp [E, toElimQM_eq, CatOp.scanPos_eq]⟩
              exact hstLen 3 false q.length c2Req inPosV catPosV rM (some (eIn qCur))
                none none _ tpsM le_rfl le_rfl hiP_le hcP_le hrMS hwsM (le_of_eq htpsL)
        obtain ⟨tA, htA, rA, hstA, hrAS, hinvA⟩ := hTo5
        dsimp only at hstA hinvA
        -- Phase 5(false) -> Phase 5(true) reads `cCur.catSymbol`
        have hstep5a : (E.step ∅ input)
            ⟨⟨5, false, input.length, c1, s, q.length, c2Req, rA, some (eIn qCur),
              inPosV, catPosV, cCur.tapes.inputSymbol, none, cCur.tapes.output.head?, tpsM⟩,
              spliceInner cCur.catTape, [], out⟩ =
            ⟨⟨5, true, input.length, c1, s, q.length, c2Req, rA, some (eIn qCur),
              inPosV, catPosV, cCur.tapes.inputSymbol, cCur.catSymbol,
              cCur.tapes.output.head?, tpsM⟩,
              spliceInner cCur.catTape, [], out⟩ := by
          unfold E; dsimp only [toElimQM_eq, CatalyticOracleQueryMachine.step_eq]
          simp only [show (5 : Fin 6) ≠ 0 by decide, show (5 : Fin 6) ≠ 1 by decide,
            show (5 : Fin 6) ≠ 2 by decide, show (5 : Fin 6) ≠ 3 by decide,
            show (5 : Fin 6) ≠ 4 by decide, decide_false, Bool.false_and, Bool.false_eq_true,
            Bool.not_false, ↓reduceIte]
          by_cases hcatR : 1 ≤ catPosV ∧ catPosV ≤ c2Req
          · have hltC : c1 + (catPosV - 1) < c1 + c2 := by omega
            have hcsym : cCur.catSymbol = some (cCur.catTape ⟨catPosV - 1, by omega⟩) := by
              have hne0 : cCur.catPos.val ≠ 0 := by omega
              have hneL : cCur.catPos.val ≠ c2Req + 1 := by omega
              simp [CatalyticCfg.catSymbol_eq, hne0, hneL, catPosV]
            simp only [hcatR, and_self, ↓reduceIte, execCatOpSem_eq, hltC, ↓reduceDIte, hcsym,
              hspl_get cCur.catTape (catPosV - 1) (by omega)]
          · have hcsym : cCur.catSymbol = none := by
              dsimp only [CatalyticCfg.catSymbol_eq]
              by_cases h0 : cCur.catPos.val = 0
              · simp [h0]
              · have hL : cCur.catPos.val = c2Req + 1 := by omega
                simp [hL]
            simp [hcatR, execCatOpSem_eq, hcsym]
        -- Phase 5(true) -> Phase 3 applies `M_in.tr`
        let act := M_in.tr qCur cCur.tapes.inputSymbol cCur.tapes.workTapeSymbols cCur.catSymbol
        have hreadEq : (fun i : Fin kIn => zipRead (tpsM.getD i.val ([], []))) =
            cCur.tapes.workTapeSymbols := by
          funext i; exact zipRead_eq (hzipM i)
        have hnextIn : cfgIn (m + 1) = act.apply cCur := by
          change M_in.run q τ2Init (m + 1) = act.apply (M_in.run q τ2Init m)
          rw [CatalyticTM.run_eq, CatalyticTM.runFrom_succ]
          dsimp only [CatalyticTM.step_eq]
          change (match (cfgIn m).tapes.state with | none => _ | some q => _) = _
          rw [hqM]; rfl
        let tpsNext := List.ofFn fun i : Fin kIn =>
          zipApply (tpsM.getD i.val ([], [])) (act.base.workTapes i)
        have hstep5b : (E.step ∅ input)
            ⟨⟨5, true, input.length, c1, s, q.length, c2Req, rA, some (eIn qCur),
              inPosV, catPosV, cCur.tapes.inputSymbol, cCur.catSymbol,
              cCur.tapes.output.head?, tpsM⟩,
              spliceInner cCur.catTape, [], out⟩ =
            ⟨⟨3, false, input.length, c1, s, q.length, c2Req, rA,
              (cfgIn (m + 1)).tapes.state.map eIn, (cfgIn (m + 1)).tapes.inputPos.val,
              (cfgIn (m + 1)).catPos.val, none, none, (cfgIn (m + 1)).tapes.output.head?, tpsNext⟩,
              spliceInner (cfgIn (m + 1)).catTape, [], out⟩ := by
          unfold E; dsimp only [toElimQM_eq, CatalyticOracleQueryMachine.step_eq]
          simp only [show (5 : Fin 6) ≠ 0 by decide, show (5 : Fin 6) ≠ 1 by decide,
            show (5 : Fin 6) ≠ 2 by decide, show (5 : Fin 6) ≠ 3 by decide,
            show (5 : Fin 6) ≠ 4 by decide, decide_false, Bool.false_and, Bool.false_eq_true,
            Bool.not_true, ↓reduceIte, Equiv.symm_apply_apply, hreadEq]
          have hhead : cCur.tapes.output.head?.or act.base.output =
              (cfgIn (m + 1)).tapes.output.head? := by
            rw [hnextIn]; change cCur.tapes.output.head?.or act.base.output =
              (cCur.tapes.output ++ act.base.output.toList).head?
            cases cCur.tapes.output <;> cases act.base.output <;> rfl
          have hiEq : stepPos q.length inPosV act.base.inputTape =
              (cfgIn (m + 1)).tapes.inputPos.val := by
            rw [hnextIn]
            exact (stepPos_eq_moveInputPos cCur.tapes.inputPos act.base.inputTape).symm
          have hcEq : stepPos c2Req catPosV act.catMove = (cfgIn (m + 1)).catPos.val := by
            rw [hnextIn]; exact (stepPos_eq_moveInputPos cCur.catPos act.catMove).symm
          have hstEq : act.base.state.map eIn = (cfgIn (m + 1)).tapes.state.map eIn := by
            rw [hnextIn]; rfl
          have hcatEq : (execCatOpSem ∅ input (spliceInner cCur.catTape) [] out
              (match act.catWrite with
                | none => .nop
                | some b => if 1 ≤ catPosV ∧ catPosV ≤ c2Req then
                    .writeCat (c1 + (catPosV - 1)) b else .nop)).1 =
              spliceInner (cfgIn (m + 1)).catTape := by
            rw [hnextIn]; dsimp only [CatalyticAction.apply_eq]
            cases hw : act.catWrite with
            | none => simp [execCatOpSem_eq]
            | some b =>
              by_cases hcatR : 1 ≤ catPosV ∧ catPosV ≤ c2Req
              · have hne0 : cCur.catPos.val ≠ 0 := by omega
                have hneL : cCur.catPos.val ≠ c2Req + 1 := by omega
                have hlt1 : c1 + (catPosV - 1) < c1 + c2 := by omega
                simp only [hcatR, and_self, ↓reduceIte, execCatOpSem_eq, hlt1, ↓reduceDIte, hne0,
                  hneL]
                exact hspl_upd cCur.catTape (catPosV - 1) (by omega) b
              · have h0L : cCur.catPos.val = 0 ∨ cCur.catPos.val = c2Req + 1 := by omega
                simp only [hcatR, ↓reduceIte, execCatOpSem_eq]
                rcases h0L with h0 | hL
                · simp [h0]
                · simp [hL]
          have hqOutEq : (execCatOpSem ∅ input (spliceInner cCur.catTape) [] out
              (match act.catWrite with
                | none => .nop
                | some b => if 1 ≤ catPosV ∧ catPosV ≤ c2Req then
                    .writeCat (c1 + (catPosV - 1)) b else .nop)).2.1 = [] ∧
              (execCatOpSem ∅ input (spliceInner cCur.catTape) [] out
                (match act.catWrite with
                  | none => .nop
                  | some b => if 1 ≤ catPosV ∧ catPosV ≤ c2Req then
                      .writeCat (c1 + (catPosV - 1)) b else .nop)).2.2.1 = out := by
            cases act.catWrite with
            | none => simp [execCatOpSem_eq]
            | some b => split_ifs <;> simp [execCatOpSem_eq]
          refine congr (congr (congr (congrArg CatalyticOracleQueryMachine.Cfg.mk ?_)
            hcatEq) hqOutEq.1) hqOutEq.2
          simp only [hiEq, hcEq, hstEq, hhead, tpsNext, act]
        refine ⟨t0 + tA + 2, by nlinarith, rA, tpsNext, ?_, hrAS, by simp [tpsNext], ?_, ?_⟩
        · change (E.step ∅ input)^[t0 + tA + 2] _ = _
          rw [show t0 + tA + 2 = 1 + (1 + (tA + t0)) by omega,
            Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
            hst0', hstA, Function.iterate_one, hstep5a, hstep5b]
        · intro i
          have hget : tpsNext.getD i.val ([], []) =
              zipApply (tpsM.getD i.val ([], [])) (act.base.workTapes i) := by
            simp [tpsNext, List.getD_eq_getElem?_getD, i.isLt]
          rw [hget, hnextIn]
          have hhh : cCur.tapes.workTapePos i ∈
              M_in.visitedByTape (M_in.initCfg q τ2Init) (m + 1) i := by
            simp only [CatalyticTM.visitedByTape_eq, Finset.mem_image, Finset.mem_range]
            exact ⟨m, by omega, rfl⟩
          have hhh' : cCur.tapes.workTapePos i + ((act.base.workTapes i).2.cast : ℤ) ∈
              M_in.visitedByTape (M_in.initCfg q τ2Init) (m + 1) i := by
            simp only [CatalyticTM.visitedByTape_eq, Finset.mem_image, Finset.mem_range]
            refine ⟨m + 1, by omega, ?_⟩
            change (cfgIn (m + 1)).tapes.workTapePos i = _
            rw [hnextIn]; rfl
          have hz := zipRepresents_apply
            (zipRepresents_mono (hzipM i) (M_in.visitedByTape_mono _ (Nat.le_succ m) i))
            hhh (act.base.workTapes i) hhh'
          rcases hwt : act.base.workTapes i with ⟨o, dir⟩
          cases o <;> simpa [act, cCur, CatalyticAction.apply_eq, Turing.Action.apply, hwt] using hz
        · intro j hj
          let cInit3 : CatalyticOracleQueryMachine.Cfg (SimElimSt σ ρ nSt) (c1 + c2) :=
            ⟨⟨3, false, input.length, c1, s, q.length, c2Req, rFinM, some (eIn M_in.q₀), 1, 0,
              none, none, none, List.replicate kIn ([], [])⟩, τ, [], out⟩
          by_cases hlt0 : j < t0; · exact hinv0 j hlt0
          by_cases hltA : j < t0 + tA
          · have heqj : (E.step ∅ input)^[j] cInit3 = (E.step ∅ input)^[j - t0]
                ⟨⟨3, false, input.length, c1, s, q.length, c2Req, rM, some (eIn qCur),
                  inPosV, catPosV, none, none, cCur.tapes.output.head?, tpsM⟩,
                  spliceInner cCur.catTape, [], out⟩ := by
              conv_lhs => rw [show j = (j - t0) + t0 by omega, Function.iterate_add_apply, hst0']
            dsimp only; rw [heqj]; exact hinvA (j - t0) (by omega)
          by_cases heq1 : j = t0 + tA
          · have hstj : (E.step ∅ input)^[j] cInit3 =
                ⟨⟨5, false, input.length, c1, s, q.length, c2Req, rA, some (eIn qCur),
                  inPosV, catPosV, cCur.tapes.inputSymbol, none, cCur.tapes.output.head?, tpsM⟩,
                  spliceInner cCur.catTape, [], out⟩ := by
              rw [heq1, Nat.add_comm t0 tA, Function.iterate_add_apply, hst0']; exact hstA
            dsimp only; rw [hstj]
            have hact5a : E.action ⟨5, false, input.length, c1, s, q.length, c2Req, rA,
                some (eIn qCur), inPosV, catPosV, cCur.tapes.inputSymbol, none,
                cCur.tapes.output.head?, tpsM⟩ =
                if 1 ≤ catPosV ∧ catPosV ≤ c2Req then .readCat (c1 + (catPosV - 1)) else .nop := by
              simp [E, toElimQM_eq]
            refine ⟨rfl, ?_, hstLen 5 false q.length c2Req inPosV catPosV rA (some (eIn qCur))
                _ none _ tpsM le_rfl le_rfl hiP_le hcP_le hrAS hwsM (le_of_eq htpsL), ?_⟩
            · rw [hact5a]; split_ifs <;> trivial
            · rw [hact5a]; split_ifs with hr <;> simp only [CatOp.scanPos_eq] <;> omega
          have heq2 : j = t0 + tA + 1 := by omega
          have hstj : (E.step ∅ input)^[j] cInit3 =
              ⟨⟨5, true, input.length, c1, s, q.length, c2Req, rA, some (eIn qCur),
                inPosV, catPosV, cCur.tapes.inputSymbol, cCur.catSymbol,
                cCur.tapes.output.head?, tpsM⟩, spliceInner cCur.catTape, [], out⟩ := by
            rw [heq2, Function.iterate_succ_apply', Nat.add_comm t0 tA,
              Function.iterate_add_apply, hst0', hstA]; exact hstep5a
          dsimp only; rw [hstj]
          have hact5b : E.action ⟨5, true, input.length, c1, s, q.length, c2Req, rA,
              some (eIn qCur), inPosV, catPosV, cCur.tapes.inputSymbol, cCur.catSymbol,
              cCur.tapes.output.head?, tpsM⟩ =
              match act.catWrite with
              | none => .nop
              | some b =>
                if 1 ≤ catPosV ∧ catPosV ≤ c2Req then .writeCat (c1 + (catPosV - 1)) b
                else .nop := by
            simp only [E, toElimQM_eq, show (5 : Fin 6) ≠ 0 by decide, show (5 : Fin 6) ≠
              1 by decide,
              show (5 : Fin 6) ≠ 2 by decide, show (5 : Fin 6) ≠ 3 by decide,
              show (5 : Fin 6) ≠ 4 by decide, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
              Equiv.symm_apply_apply, hreadEq]
            rfl
          refine ⟨rfl, ?_, hstLen 5 true q.length c2Req inPosV catPosV rA (some (eIn qCur))
              _ _ _ tpsM le_rfl le_rfl hiP_le hcP_le hrAS hwsM (le_of_eq htpsL), ?_⟩
          · rw [hact5b]; cases act.catWrite <;> [trivial; (split_ifs <;> trivial)]
          · rw [hact5b]; cases act.catWrite
            · simp [CatOp.scanPos_eq]
            · split_ifs with hr <;> simp only [CatOp.scanPos_eq] <;> omega
  -- Finish: after `tIn` steps, `cfgIn tIn` has halted, restored `τ2Init`, and output `encBool (q ∈
  -- A)`!
  obtain ⟨tS, htS, rFinS, tpsFinS, hstS, hrFinS, htpsFL, hzipF, hinvS⟩ := hSimIn tIn le_rfl
  dsimp only at hstS hinvS
  have hhaltF : (cfgIn tIn).tapes.state = none := hMin_spec.1
  have houtF : (cfgIn tIn).tapes.output.head? = some (decide (q ∈ A)) := by
    rw [hMin_spec.2.1]; rfl
  have hcatF : spliceInner (cfgIn tIn).catTape = τ := by
    rw [hMin_spec.2.2.1]; exact hspl_init
  have hExit : (E.step ∅ input)
      ⟨⟨3, false, input.length, c1, s, q.length, c2Req, rFinS, none,
        (cfgIn tIn).tapes.inputPos.val, (cfgIn tIn).catPos.val, none, none,
        some (decide (q ∈ A)), tpsFinS⟩, τ, [], out⟩ =
      ⟨⟨1, false, input.length, c1, M.next (s, some (decide (q ∈ A))), 0, 0,
        M.qInit (M.next (s, some (decide (q ∈ A))), 0), none, 0, 0, none, none, none, []⟩,
        τ, [], out⟩ := by
    simp [CatalyticOracleQueryMachine.step_eq, E, toElimQM_eq, execCatOpSem_eq]
  have hwsFin : (tpsFinS.map fun tp => tp.1.length + tp.2.length).sum ≤ sIn := by
    have hsum_eq : (tpsFinS.map fun tp => tp.1.length + tp.2.length).sum =
        ∑ i : Fin kIn, ((tpsFinS.getD i.val ([], [])).1.length +
          (tpsFinS.getD i.val ([], [])).2.length) := by
      have hof : tpsFinS = List.ofFn fun i : Fin kIn => tpsFinS.getD i.val ([], []) := by
        refine List.ext_getElem (by simp [htpsFL]) fun i h1 h2 => ?_
        simp [List.getD_eq_getElem?_getD, h1]
      conv_lhs => rw [hof, List.map_ofFn]
      exact List.sum_ofFn
    rw [hsum_eq]
    exact (Finset.sum_le_sum fun i _ => zipRepresents_length_le (hzipF i)).trans hMin_spec.2.2.2
  -- Combine the 3 tail-step invariants cleanly to stay concise!
  have hStepAll : ∀ j < tm0 + (tqm + 1) + tS + 1,
      let st := ((E.step ∅ input)^[j]
        ⟨⟨2, false, input.length, c1, s, 0, 0, M.qInit (s, 0), none, 0, 0, none, none, none, []⟩,
          τ, [], out⟩).state
      E.halted st = false ∧ (E.action st).IsOracleFree ∧
      (encSimElimSt encS encR nSt st).length ≤ Sbound ∧
      (E.action st).scanPos ≤ max Pq (c1 + c2Req) := by
    intro j hj
    dsimp only
    by_cases h1 : j < tm0
    · exact hinvm0 j h1
    · by_cases h2 : j < tm0 + (tqm + 1)
      · have hj' : j - tm0 ≤ tqm := by omega
        have heqj : (E.step ∅ input)^[j]
            ⟨⟨2, false, input.length, c1, s, 0, 0, M.qInit (s, 0), none, 0, 0, none, none, none,
              []⟩, τ, [], out⟩ = (E.step ∅ input)^[j - tm0]
            ⟨⟨2, false, input.length, c1, s, q.length, 0, M.qInit (s, q.length), none, 0, 0,
              none, none, none, []⟩, τ, [], out⟩ := by
          conv_lhs => rw [show j = (j - tm0) + tm0 by omega, Function.iterate_add_apply, hstm0]
        rw [heqj]
        obtain ⟨rj, hrj, hrjS⟩ := hqAllM (j - tm0) hj'
        refine ⟨by rw [hrj]; rfl, ?_, ?_, ?_⟩
        · by_cases hltq : j - tm0 < tqm
          · exact (hqActM _ hltq).1
          · rw [show j - tm0 =
            tqm by omega, hrfM]; simp [E, toElimQM_eq, hqHM, CatOp.IsOracleFree_eq]
        · rw [hrj]
          exact hstLen 2 false q.length 0 0 0 rj none none none none [] le_rfl (by omega)
            (by omega) (by omega) hrjS (by simp) (by simp)
        · by_cases hltq : j - tm0 < tqm
          · exact (hqActM _ hltq).2.trans (le_max_left _ _)
          · rw [show j - tm0 = tqm by omega, hrfM]; simp [E, toElimQM_eq, hqHM, CatOp.scanPos_eq]
      · by_cases h3 : j < tm0 + (tqm + 1) + tS
        · have heqj : (E.step ∅ input)^[j]
              ⟨⟨2, false, input.length, c1, s, 0, 0, M.qInit (s, 0), none, 0, 0, none, none, none,
                []⟩, τ, [], out⟩ = (E.step ∅ input)^[j - (tm0 + (tqm + 1))]
              ⟨⟨3, false, input.length, c1, s, q.length, c2Req, rFinM, some (eIn M_in.q₀), 1, 0,
                none, none, none, List.replicate kIn ([], [])⟩, τ, [], out⟩ := by
            conv_lhs => rw [show j = (j - (tm0 + (tqm + 1))) + (tm0 + (tqm + 1)) by omega,
              Function.iterate_add_apply, hInit3]
          rw [heqj]; exact hinvS _ (by omega)
        · have heq : j = tm0 + (tqm + 1) + tS := by omega
          rw [heq, Nat.add_comm (tm0 + (tqm + 1)) tS, Function.iterate_add_apply, hInit3, hstS]
          refine ⟨rfl, by simp [E, toElimQM_eq, CatOp.IsOracleFree_eq],
            hstLen 3 false q.length c2Req _ _ rFinS _ none none _ tpsFinS le_rfl le_rfl
              (Nat.lt_succ_iff.mp (cfgIn tIn).tapes.inputPos.isLt)
              (Nat.lt_succ_iff.mp (cfgIn tIn).catPos.isLt) hrFinS hwsFin (le_of_eq htpsFL),
            by simp [E, toElimQM_eq, CatOp.scanPos_eq]⟩
  refine ⟨tm0 + (tqm + 1) + tS + 1, by nlinarith, ?_,
    fun j hj => ⟨(hStepAll j hj).1, (hStepAll j hj).2.1⟩,
    fun j hj => (hStepAll j hj).2.2.1, fun j hj => (hStepAll j hj).2.2.2⟩
  change (E.step ∅ input)^[tm0 + (tqm + 1) + tS + 1] _ = _
  rw [Function.iterate_succ_apply', Nat.add_comm (tm0 + (tqm + 1)) tS, Function.iterate_add_apply,
    hInit3, hstS, hhaltF, Option.map_none, houtF, hcatF]
  exact hExit

/-- Full oracle-free simulation theorem for `toElimQM` over `T` outer steps of `M` on combined
catalytic tape `τ : Fin (c1Fn input.length + c2) → Bool`. -/
theorem toElimQM_simulates {σ ρ : Type} {encS : σ ↪ List Bool} {encR : ρ ↪ List Bool}
    {kIn nSt : ℕ} {StateIn : Type}
    (M : CatalyticImplicitOracleMachine σ ρ) (M_in : CatalyticTM kIn StateIn)
    (eIn : StateIn ≃ Fin nSt) (c1Fn cIn : ℕ → ℕ)
    (A : Set (List Bool)) {c2 : ℕ} (input : List Bool)
    (qWord : σ → (Fin (c1Fn input.length) → Bool) → List Bool)
    (τ : Fin (c1Fn input.length + c2) → Bool)
    {T Smax Qmax Tq Sq Pq tInMax sInMax : ℕ}
    (hq : ∀ j < T, M.stepOp (M.run A qWord input (catPrefix τ) j).state = none →
      M.QReaderSpecAt encR input qWord (M.run A qWord input (catPrefix τ) j).state
        (M.run A qWord input (catPrefix τ) j).catTape Tq Sq Pq)
    (hhalt : M.halted (M.run A qWord input (catPrefix τ) T).state = true)
    (hpre : ∀ j < T, M.halted (M.run A qWord input (catPrefix τ) j).state = false)
    (hS : ∀ j ≤ T, (encS (M.run A qWord input (catPrefix τ) j).state).length ≤ Smax ∧
      (encR (M.qInit ((M.run A qWord input (catPrefix τ) j).state, 0))).length ≤ Sq)
    (hOp : ∀ j < T, ∀ op, M.stepOp (M.run A qWord input (catPrefix τ) j).state = some op →
      op.IsOuterAllowed (c1Fn input.length) ∧ op.scanPos ≤ Pq)
    (hQ : ∀ j < T, M.stepOp (M.run A qWord input (catPrefix τ) j).state = none →
      let qj := qWord (M.run A qWord input (catPrefix τ) j).state
        (M.run A qWord input (catPrefix τ) j).catTape
      qj.length ≤ Qmax ∧ cIn qj.length ≤ c2 ∧
      M_in.ComputesCatalytically qj (cIn qj.length)
        (encBool (@decide (qj ∈ A) (Classical.propDecidable _))) tInMax sInMax) :
    let E := M.toElimQM M_in eIn c1Fn cIn
    let c1 := c1Fn input.length
    let finOut := M.run A qWord input (catPrefix τ) T
    ∃ Tsim ≤ (input.length + 1) +
        T * ((Qmax + 1) * (Tq + 1) + (tInMax + 1) * (Tq + 5) + 2),
      let fin := E.run ∅ input τ Tsim
      (∀ j < Tsim, (E.action (E.run ∅ input τ j).state).IsOracleFree) ∧
      E.halted fin.state = true ∧
      (∀ j < Tsim, E.halted (E.run ∅ input τ j).state = false) ∧
      fin.output = finOut.output ∧
      fin.catTape = catSplice finOut.catTape (catSlice τ c2 le_rfl) ∧
      (∀ j ≤ Tsim, (encSimElimSt encS encR nSt (E.run ∅ input τ j).state).length ≤
        30 * Smax + 30 * Sq + 60 * (Nat.log2 (input.length + c1 + Qmax + c2) + 1) +
        40 * sInMax + 20 * kIn + 20 * (Nat.log2 nSt + 1) + 120) ∧
      (∀ j < Tsim, (E.action (E.run ∅ input τ j).state).scanPos ≤
        max (max Pq input.length) (c1 + c2)) := by
  classical
  intro E c1 finOut
  let τ1 := catPrefix τ; let τ2 := catSlice τ c2 le_rfl
  let Sbig := 30 * Smax + 30 * Sq + 60 * (Nat.log2 (input.length + c1 + Qmax + c2) + 1) +
    40 * sInMax + 20 * kIn + 20 * (Nat.log2 nSt + 1) + 120
  have hτ_eq : catSplice τ1 τ2 = τ := catSplice_prefix_slice τ
  have hPhase0 : ∀ m ≤ input.length,
      E.run ∅ input τ m =
        ⟨⟨0, false, m, 0, M.init, 0, 0, M.qInit (M.init, 0), none, 0, 0, none, none, none, []⟩,
          τ, [], []⟩ := by
    intro m hm; induction m with
    | zero => rfl
    | succ m ih =>
      rw [CatalyticOracleQueryMachine.run_succ, ih (by omega)]
      have hget : (input[m]? : Option Bool).isSome = true := by
        rw [List.getElem?_eq_getElem (by omega)]; rfl
      simp [CatalyticOracleQueryMachine.step_eq, E, toElimQM_eq, execCatOpSem_eq, hget]
  have hStart1 : E.run ∅ input τ (input.length + 1) =
      ⟨⟨1, false, input.length, c1, M.init, 0, 0, M.qInit (M.init, 0), none, 0, 0,
        none, none, none, []⟩, catSplice τ1 τ2, [], []⟩ := by
    rw [CatalyticOracleQueryMachine.run_succ, hPhase0 input.length le_rfl, hτ_eq]
    simp [CatalyticOracleQueryMachine.step_eq, E, toElimQM_eq, execCatOpSem_eq, c1]
  have hStLen1 : ∀ (m : ℕ) (s : σ) (r : ρ), m ≤ input.length → (encS s).length ≤ Smax →
      (encR r).length ≤ Sq → ∀ (ph : Fin 6) (c1v : ℕ), c1v ≤ c1 →
        (encSimElimSt encS encR nSt ⟨ph, false, m, c1v, s, 0, 0, r, none, 0, 0,
          none, none, none, []⟩).length ≤ Sbig := by
    intro m s r hm hSs hSr ph c1v hc1v
    have hph : (encFinNat ph).length ≤ 3 := by
      simp only [encFinNat_eq, Function.Embedding.trans_apply, Fin.valEmbedding_apply]
      exact length_encNat_le_of_lt_two_pow (p := 3) (by have := ph.isLt; omega)
    have hl1 : (encNat m).length ≤ Nat.log2 (input.length + c1 + Qmax + c2) + 1 :=
      length_encNat_le_log2 (by omega)
    have hl2 : (encNat c1v).length ≤ Nat.log2 (input.length + c1 + Qmax + c2) + 1 :=
      length_encNat_le_log2 (by omega)
    have h0 : (encNat 0).length ≤ 1 := by simp
    have hbl : (encBool false).length = 1 := rfl
    have hon1 : (encOption (encFinNat (n := nSt)) none).length = 0 := by simp
    have hon2 : (encOption encBool none).length = 0 := by simp
    have hnil : (encZipTapes []).length = 0 := by rw [encZipTapes_eq]; simp
    rw [length_encSimElimSt_eq]
    dsimp only [Sbig]
    omega
  -- Induct over outer steps `0 .. T` starting from `input.length + 1`:
  have hOuter : ∀ m ≤ T,
      ∃ t ≤ m * ((Qmax + 1) * (Tq + 1) + (tInMax + 1) * (Tq + 5) + 2), ∃ rM : ρ,
        let cm := M.run A qWord input τ1 m
        E.run ∅ input τ (input.length + 1 + t) =
          ⟨⟨1, false, input.length, c1, cm.state, 0, 0, rM, none, 0, 0,
            none, none, none, []⟩, catSplice cm.catTape τ2, [], cm.output⟩ ∧
        (encR rM).length ≤ Sq ∧
        (∀ j < t,
          (E.action (E.run ∅ input τ (input.length + 1 + j)).state).IsOracleFree ∧
          E.halted (E.run ∅ input τ (input.length + 1 + j)).state = false ∧
          (encSimElimSt encS encR nSt (E.run ∅ input τ (input.length + 1 + j)).state).length ≤
            Sbig ∧
          (E.action (E.run ∅ input τ (input.length + 1 + j)).state).scanPos ≤
            max (max Pq input.length) (c1 + c2)) := by
    intro m hm
    induction m with
    | zero =>
      exact ⟨0, by omega, M.qInit (M.init, 0), hStart1, (hS 0 (Nat.zero_le T)).2,
        fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨t0, ht0, rM, hst0, hrMS, hinv0⟩ := ih (by omega)
      set cm := M.run A qWord input τ1 m
      set cnext := M.run A qWord input τ1 (m + 1)
      have hmT : m < T := by omega
      have hnhm : M.halted cm.state = false := hpre m hmT
      have hnext_eq : cnext = M.step A qWord input cm := run_succ M A qWord input τ1 m
      cases hop : M.stepOp cm.state with
      | some op =>
        obtain ⟨hal, hscan⟩ := hOp m hmT op hop
        have hsem := execCatOpSem_isOuterAllowed (A := ∅) (B := ∅) (input := input) (qb := [])
          (out := cm.output) (τ1 := cm.catTape) (τ2 := τ2) hal
        have hstep1 : E.run ∅ input τ (input.length + 1 + (t0 + 1)) =
            ⟨⟨1, false, input.length, c1, cnext.state, 0, 0, rM, none, 0, 0, none, none, none,
              []⟩, catSplice cnext.catTape τ2, [], cnext.output⟩ := by
          rw [← Nat.add_assoc, CatalyticOracleQueryMachine.run_succ, hst0]
          unfold E; dsimp only [toElimQM_eq, CatalyticOracleQueryMachine.step_eq]
          simp only [show (1 : Fin 6) ≠ 0 by decide, ↓reduceIte, decide_true, Bool.true_and, hnhm,
            Bool.false_eq_true, hop, hsem.1, hsem.2.1, hsem.2.2.1, hsem.2.2.2]
          rw [hnext_eq]; dsimp only [CatalyticImplicitOracleMachine.step_eq]
          simp only [hnhm, Bool.false_eq_true, ↓reduceIte, hop]
        refine ⟨t0 + 1, by nlinarith, rM, hstep1, hrMS, fun j hj => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
        · exact hinv0 j hlt
        · rw [hst0]
          exact ⟨by simpa [E, toElimQM_eq, hop] using hal.isOracleFree, by simp [E, toElimQM_eq,
            hnhm],
            hStLen1 input.length cm.state rM le_rfl (hS m (by omega)).1 hrMS 1 c1 le_rfl,
            by simpa [E, toElimQM_eq, hop] using hscan.trans ((le_max_left Pq input.length).trans
              (le_max_left _ _))⟩
      | none =>
        obtain ⟨hql, hc2l, hMin⟩ := hQ m hmT hop
        change (qWord cm.state cm.catTape).length ≤ Qmax at hql
        change cIn (qWord cm.state cm.catTape).length ≤ c2 at hc2l
        change M_in.ComputesCatalytically (qWord cm.state cm.catTape)
          (cIn (qWord cm.state cm.catTape).length)
          (encBool (decide (qWord cm.state cm.catTape ∈ A))) tInMax sInMax at hMin
        have hstep2 : E.run ∅ input τ (input.length + 1 + (t0 + 1)) =
            ⟨⟨2, false, input.length, c1, cm.state, 0, 0, M.qInit (cm.state, 0), none, 0, 0,
              none, none, none, []⟩, catSplice cm.catTape τ2, [], cm.output⟩ := by
          rw [← Nat.add_assoc, CatalyticOracleQueryMachine.run_succ, hst0]
          unfold E; dsimp only [toElimQM_eq, CatalyticOracleQueryMachine.step_eq]; simp [hnhm, hop,
            execCatOpSem_eq]
        obtain ⟨tInS, htInS, hstIn, hnhIn, hlenIn, hposIn⟩ :=
          toElimQM_run_inner (encS := encS) M M_in eIn c1Fn cIn A qWord input cm.output cm.state
            cm.catTape τ2 (hq m hmT hop) hc2l hMin
        dsimp only at hstIn hnhIn hlenIn hposIn
        have hfinQ : E.run ∅ input τ (input.length + 1 + (t0 + 1 + tInS)) =
            ⟨⟨1, false, input.length, c1, cnext.state, 0, 0, M.qInit (cnext.state, 0), none, 0, 0,
              none, none, none, []⟩, catSplice cnext.catTape τ2, [], cnext.output⟩ := by
          change (E.step ∅ input)^[input.length + 1 + (t0 + 1 + tInS)] _ = _
          rw [show input.length + 1 + (t0 + 1 + tInS) = tInS + (input.length + 1 + (t0 + 1)) by
              omega, Function.iterate_add_apply]
          change (E.step ∅ input)^[tInS] (E.run ∅ input τ (input.length + 1 + (t0 + 1))) = _
          rw [hstep2]; dsimp only [c1]; rw [hstIn, hnext_eq]
          dsimp only [CatalyticImplicitOracleMachine.step_eq]; simp [hnhm, hop]
        have htot_le : t0 + 1 + tInS ≤
            (m + 1) * ((Qmax + 1) * (Tq + 1) + (tInMax + 1) * (Tq + 5) + 2) := by
          have hmul := Nat.mul_le_mul_right (Tq + 1) (show (qWord cm.state cm.catTape).length + 1 ≤
            Qmax + 1 by omega)
          nlinarith
        refine ⟨t0 + 1 + tInS, htot_le, M.qInit (cnext.state, 0), hfinQ, (hS (m + 1) hm).2,
          fun j hj => ?_⟩
        by_cases hlt0 : j < t0
        · exact hinv0 j hlt0
        · by_cases heq0 : j = t0
          · rw [heq0, hst0]
            exact ⟨by simp [E, toElimQM_eq, hop, CatOp.IsOracleFree_eq], by simp [E, toElimQM_eq,
              hnhm],
              hStLen1 input.length cm.state rM le_rfl (hS m (by omega)).1 hrMS 1 c1 le_rfl,
              by simp [E, toElimQM_eq, hop, CatOp.scanPos_eq]⟩
          · have hsub : j - (t0 + 1) < tInS := by omega
            have hrunj : E.run ∅ input τ (input.length + 1 + j) = (E.step ∅ input)^[j - (t0 + 1)]
                ⟨⟨2, false, input.length, c1, cm.state, 0, 0, M.qInit (cm.state, 0), none, 0, 0,
                  none, none, none, []⟩, catSplice cm.catTape τ2, [], cm.output⟩ := by
              change (E.step ∅ input)^[input.length + 1 + j] _ = _
              conv_lhs => rw [show input.length + 1 + j =
                (j - (t0 + 1)) + (input.length + 1 + (t0 + 1)) by omega, Function.iterate_add_apply]
              exact congrArg _ hstep2
            rw [hrunj]
            have hlogM := ComputableInSpace.nat_log2_mono
              (show input.length + c1Fn input.length + (qWord cm.state cm.catTape).length +
                cIn (qWord cm.state cm.catTape).length ≤ input.length + c1 + Qmax + c2 by
                dsimp only [c1]; omega)
            have hSm : (encS cm.state).length ≤ Smax := (hS m (by omega)).1
            exact ⟨(hnhIn _ hsub).2, (hnhIn _ hsub).1,
              (hlenIn _ hsub).trans (by dsimp only [Sbig]; omega),
              (hposIn _ hsub).trans (max_le ((le_max_left Pq input.length).trans (le_max_left _ _))
                ((by dsimp only [c1]; omega :
                    c1Fn input.length + cIn (qWord cm.state cm.catTape).length ≤ c1 + c2).trans
                  (le_max_right _ _)))⟩
  obtain ⟨tOut, htOut, rFin, hstFin, hrFinS, hinvOut⟩ := hOuter T le_rfl
  have hPreAll : ∀ j < input.length + 1 + tOut,
      (E.action (E.run ∅ input τ j).state).IsOracleFree ∧
      E.halted (E.run ∅ input τ j).state = false ∧
      (encSimElimSt encS encR nSt (E.run ∅ input τ j).state).length ≤ Sbig ∧
      (E.action (E.run ∅ input τ j).state).scanPos ≤ max (max Pq input.length) (c1 + c2) := by
    intro j hj
    by_cases h0 : j ≤ input.length
    · rw [hPhase0 j h0]
      exact ⟨by simp [E, toElimQM_eq, CatOp.IsOracleFree_eq], rfl,
        hStLen1 j M.init (M.qInit (M.init, 0)) h0 (hS 0 (Nat.zero_le T)).1
          (hS 0 (Nat.zero_le T)).2 0 0 (Nat.zero_le c1),
        by simp only [E, toElimQM_eq, ↓reduceIte, CatOp.scanPos_eq];
           exact h0.trans ((le_max_right Pq input.length).trans (le_max_left _ _))⟩
    · rw [show j = input.length + 1 + (j - (input.length + 1)) by omega]
      exact hinvOut _ (by omega)
  refine ⟨input.length + 1 + tOut, by omega, fun j hj => (hPreAll j hj).1,
    by rw [hstFin]; simpa [E, toElimQM_eq, τ1] using hhalt, fun j hj => (hPreAll j hj).2.1,
    by rw [hstFin], by rw [hstFin], fun j hj => ?_, fun j hj => (hPreAll j hj).2.2.2⟩
  rcases Nat.lt_or_eq_of_le hj with hlt | rfl
  · exact (hPreAll j hlt).2.2.1
  · rw [hstFin]
    exact hStLen1 input.length finOut.state rFin le_rfl (hS T le_rfl).1 hrFinS 1 c1 le_rfl
end CatalyticImplicitOracleMachine
end Papers.arxiv_2512_09374
