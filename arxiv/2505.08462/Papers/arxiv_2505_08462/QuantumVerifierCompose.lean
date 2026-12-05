module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. C. Cem Say, "Short and useful quantum
   proofs for sublogarithmic-space verifiers", arXiv:2505.08462,
   https://arxiv.org/abs/2505.08462. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_08462.BinaryPadding
public import Papers.arxiv_2505_08462.CounterMachine
public import Papers.arxiv_2505_08462.QuantumVerifier

import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Sequential Composition of a Classical Preprocessor and a Quantum Verifier

This module defines `composeClassicalQuantum`, which runs a deterministic single-work-tape
classical machine `M` on `PadSym` followed by a quantum verifier `V` on the decoded lower binary
track (`lowerToVirtual`), and proves `composeClassicalQuantum_spec`.
-/

public section

namespace Papers.arxiv_2505_08462

open Matrix Cslib.Quantum
open scoped ComplexOrder

/-! ### Sequential Composition of a Classical Preprocessing Machine and a Quantum Verifier -/

/-- Translate a `PadSym` tape symbol to a virtual binary tape symbol by reading the lower track
and treating `#` (`LowerSym.pad`) as the virtual right endmarker `⊲`. -/
@[expose] def lowerToVirtual : TapeSym PadSym → TapeSym Bool
  | .leftEnd => .leftEnd
  | .sym (_, .zero) => .sym false
  | .sym (_, .one) => .sym true
  | .sym (_, .pad) => .rightEnd
  | .rightEnd => .rightEnd

theorem lowerToVirtual_readInput_makePadding {m : ℕ} {w : List Bool}
    (hw : w.length < (uWord m).length) {pos : ℕ} (hpos : pos ≤ w.length + 1) :
    lowerToVirtual (readInput (makePadding m w) pos) = readInput w pos := by
  by_cases h0 : pos = 0
  · subst h0; simp [readInput_eq, lowerToVirtual]
  · have hlen : (makePadding m w).length = (uWord m).length := makePadding_length hw.le
    by_cases hlt : pos - 1 < w.length
    · have hlt' : pos - 1 < (makePadding m w).length := by omega
      have hsnd : (makePadding m w)[pos - 1].2 = boolToLower w[pos - 1] := by
        have h1 := makePadding_map_snd (m := m) hw.le
        have hget : ((makePadding m w).map Prod.snd)[pos - 1]'(by simp [hlen]; omega) =
            (w.map boolToLower ++ List.replicate ((uWord m).length - w.length) .pad)[pos - 1]'(by
              simp; omega) := by
          congr 1
        simp only [List.getElem_map] at hget
        rw [List.getElem_append_left (by simp; omega), List.getElem_map] at hget
        exact hget
      have hread : readInput (makePadding m w) pos = .sym (makePadding m w)[pos - 1] := by
        simp [readInput_eq, h0, hlt']
      have hreadw : readInput w pos = .sym w[pos - 1] := by
        simp [readInput_eq, h0, hlt]
      rcases hpair : (makePadding m w)[pos - 1] with ⟨u, l⟩
      rw [hpair] at hsnd
      dsimp only at hsnd
      rw [hread, hreadw, hpair, hsnd]
      cases w[pos - 1] <;> rfl
    · have heq : pos - 1 = w.length := by omega
      have hlt' : pos - 1 < (makePadding m w).length := by omega
      have hsnd : (makePadding m w)[pos - 1].2 = .pad := by
        have h1 := makePadding_map_snd (m := m) hw.le
        have hget : ((makePadding m w).map Prod.snd)[pos - 1]'(by simp [hlen]; omega) =
            (w.map boolToLower ++ List.replicate ((uWord m).length - w.length) .pad)[pos - 1]'(by
              simp; omega) := by
          congr 1
        simp only [List.getElem_map] at hget
        rw [List.getElem_append_right (by simp; omega)] at hget
        simp only [List.length_map, heq, Nat.sub_self, List.getElem_replicate] at hget
        simpa [heq] using hget
      have hread : readInput (makePadding m w) pos = .sym (makePadding m w)[pos - 1] := by
        simp [readInput_eq, h0, hlt']
      have hreadw : readInput w pos = .rightEnd := by
        simp [readInput_eq, h0, heq]
      rcases hpair : (makePadding m w)[pos - 1] with ⟨u, l⟩
      rw [hpair] at hsnd
      dsimp only at hsnd
      rw [hread, hreadw, hpair, hsnd]
      rfl

/-- Compose a deterministic single-work-tape classical preprocessor `M` on `PadSym` with a
quantum verifier `V` on `Bool`. Phase 1 runs `M` on track 1 of the classical work tape without
touching track 2, the quantum register, the quantum work tape, or the proof tape; on acceptance
it hands off to `V` reading the virtual lower track `lowerToVirtual`. -/
noncomputable abbrev composeClassicalQuantum {K₁ : Type} [Fintype K₁] [DecidableEq K₁]
    (M : ClassicalMachine PadSym K₁) (V : QuantumVerifier Bool) : QuantumVerifier PadSym where
  S := M.S ⊕ V.S
  K := K₁ × V.K
  blank := (M.blank, V.blank)
  T := V.T
  k := V.k
  hk := V.hk
  s₀ := Sum.inl M.s₀
  τ₀ := V.τ₀
  sAcc := Sum.inr V.sAcc
  sRej := Sum.inr V.sRej
  hAccNeRej h := V.hAccNeRej (Sum.inr.inj h)
  δ₁ s σ κ :=
    match s with
    | ⟨Sum.inl _, _⟩ => SelectiveQuantumOp.deterministic V.k V.τ₀
    | ⟨Sum.inr sV, hnh⟩ =>
      V.δ₁ ⟨sV, fun h => hnh.1 (congrArg Sum.inr h), fun h => hnh.2 (congrArg Sum.inr h)⟩
        (lowerToVirtual σ) κ.2
  δ₂ s σ κ τ :=
    match s with
    | ⟨Sum.inl sM, _⟩ =>
      if sM = M.sAcc then (Sum.inr V.s₀, κ, .stay, .stay, .stay, false)
      else if sM = M.sRej then (Sum.inr V.sRej, κ, .stay, .stay, .stay, false)
      else
        let (s', κ₁', dI, dC) := M.δ sM σ κ.1
        (Sum.inl s', (κ₁', κ.2), dI, dC, .stay, false)
    | ⟨Sum.inr sV, hnh⟩ =>
      let (s', κ₂', dI, dC, dQ, dP) :=
        V.δ₂ ⟨sV, fun h => hnh.1 (congrArg Sum.inr h), fun h => hnh.2 (congrArg Sum.inr h)⟩
          (lowerToVirtual σ) κ.2 τ
      (Sum.inr s', (κ.1, κ₂'), dI, dC, dQ, dP)

private def embedPhase1Cfg {K₁ : Type} [Fintype K₁] [DecidableEq K₁]
    (M : ClassicalMachine PadSym K₁) (V : QuantumVerifier Bool)
    {n B m : ℕ} (hB : 0 < B) (c : Cfg M) (hI : c.posI < n + 2) (hC : c.posC < B) :
    QCfg (composeClassicalQuantum M V) n B m where
  s := Sum.inl c.s
  τ := V.τ₀
  posI := ⟨c.posI, hI⟩
  posC := ⟨c.posC, hC⟩
  tapeC i := (c.tapeC i.1, V.blank)
  posQ := ⟨0, hB⟩
  posP := ⟨0, by omega⟩

private def embedPhase2Cfg {K₁ : Type} [Fintype K₁] [DecidableEq K₁]
    (M : ClassicalMachine PadSym K₁) (V : QuantumVerifier Bool)
    {n₁ n₂ B m : ℕ} (hle : n₁ ≤ n₂) (t₁ : Fin B → K₁)
    (c : QCfg V n₁ B m) : QCfg (composeClassicalQuantum M V) n₂ B m where
  s := Sum.inr c.s
  τ := c.τ
  posI := ⟨c.posI.1, by omega⟩
  posC := c.posC
  tapeC i := (t₁ i, c.tapeC i)
  posQ := c.posQ
  posP := c.posP

private theorem embedPhase2Cfg_injective {K₁ : Type} [Fintype K₁] [DecidableEq K₁]
    (M : ClassicalMachine PadSym K₁) (V : QuantumVerifier Bool)
    {n₁ n₂ B m : ℕ} (hle : n₁ ≤ n₂) (t₁ : Fin B → K₁) :
    Function.Injective (embedPhase2Cfg M V (m := m) hle t₁) := by
  intro c₁ c₂ h
  rcases c₁ with ⟨s₁, τ₁, pI₁, pC₁, tC₁, pQ₁, pP₁⟩
  rcases c₂ with ⟨s₂, τ₂, pI₂, pC₂, tC₂, pQ₂, pP₂⟩
  have hs := Sum.inr.inj (congrArg QCfg.s h)
  have hτ := congrArg QCfg.τ h
  have hI : pI₁ = pI₂ := Fin.ext (congrArg (fun c => c.posI.1) h)
  have hC := congrArg QCfg.posC h
  have hT : tC₁ = tC₂ := funext fun i =>
    congrArg Prod.snd (congrFun (congrArg QCfg.tapeC h) i)
  have hQ := congrArg QCfg.posQ h
  have hP := congrArg QCfg.posP h
  subst hs hτ hI hC hT hQ hP; rfl

private theorem branchMatrix_deterministic {α : Type} (V : QuantumVerifier α)
    (w : List α) {B m : ℕ} (c : QCfg V w.length B m)
    (hnh : c.s ≠ V.sAcc ∧ c.s ≠ V.sRej) (τ : V.T)
    (hδ₁ : V.δ₁ ⟨c.s, hnh⟩ (readInput w c.posI.1) (c.tapeC c.posC) =
      SelectiveQuantumOp.deterministic V.k V.τ₀)
    (hdP : (V.δ₂ ⟨c.s, hnh⟩ (readInput w c.posI.1) (c.tapeC c.posC) τ).2.2.2.2.2 = false)
    (ρc : Matrix (Fin (V.k + B + m) → Bool) (Fin (V.k + B + m) → Bool) ℂ) :
    V.branchMatrix w c hnh τ ρc = if τ = V.τ₀ then ρc else 0 := by
  simp only [QuantumVerifier.branchMatrix_eq, hδ₁, hdP, Bool.false_eq_true, false_and, ↓reduceDIte,
    SelectiveQuantumOp.deterministic_kraus]
  split_ifs with hτ
  · simp [embedMatrix_one]
  · simp

private theorem phase1_runQState {K₁ : Type} [Fintype K₁] [DecidableEq K₁]
    (M : ClassicalMachine PadSym K₁) (V : QuantumVerifier Bool)
    (x : List PadSym) {B : ℕ} (hB : 0 < B) (m : ℕ) (ψ : Qubits m)
    {cEnd : Cfg M} {t₁ : ℕ} (hM : M.Reaches x M.initCfg cEnd t₁ B)
    (hnh_before : ∀ r < t₁, (M.run x r M.initCfg).s ≠ M.sAcc ∧ (M.run x r M.initCfg).s ≠ M.sRej) :
    ∀ r ≤ t₁,
      ∃ (hI : (M.run x r M.initCfg).posI < x.length + 2)
        (hC : (M.run x r M.initCfg).posC < B),
        (composeClassicalQuantum M V).runQState x hB m ψ r =
          fun c => if c = embedPhase1Cfg M V hB (M.run x r M.initCfg) hI hC then
            initDensityMatrix V.k B m ψ else 0 := by
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨by simp [ClassicalMachine.run_eq, ClassicalMachine.initCfg_eq],
      by simpa [ClassicalMachine.run_eq, ClassicalMachine.initCfg_eq] using hB, ?_⟩
    funext c
    simp only [QuantumVerifier.runQState_eq, Function.iterate_zero_apply,
      QuantumVerifier.initQState_eq]
    have hinit : embedPhase1Cfg M V hB M.initCfg (by simp [ClassicalMachine.initCfg_eq])
        (by simpa [ClassicalMachine.initCfg_eq] using hB) =
        (composeClassicalQuantum M V).initQCfg x.length hB m := by
      ext <;> simp [embedPhase1Cfg, ClassicalMachine.initCfg_eq, QuantumVerifier.initQCfg_eq,
        composeClassicalQuantum]
    rw [← hinit]; rfl
  | succ r ih =>
    intro hr
    obtain ⟨hI, hC, hprev⟩ := ih (by omega)
    set cM := M.run x r M.initCfg
    have hsafe := hM.2.2 r (by omega)
    have hnhM : cM.s ≠ M.sAcc ∧ cM.s ≠ M.sRej := hnh_before r (by omega)
    have hst : M.run x (r + 1) M.initCfg = M.step x cM :=
      Function.iterate_succ_apply' (M.step x) r M.initCfg
    have hI' : (M.run x (r + 1) M.initCfg).posI < x.length + 2 := by
      rw [hst]
      simp only [ClassicalMachine.step_eq, hnhM.1, hnhM.2, or_self, ↓reduceIte]
      have hs := hsafe.2 hnhM.1 hnhM.2
      cases hdir : (M.δ cM.s (readInput x cM.posI) (cM.tapeC cM.posC)).2.2.1
      · simp [Move.apply_eq]; omega
      · simpa [Move.apply_eq] using hI
      · have hne : cM.posI ≠ x.length + 1 := fun h => hs.2.1 h hdir
        simp [Move.apply_eq]; omega
    have hC' : (M.run x (r + 1) M.initCfg).posC < B := hM.2.1 (r + 1) hr
    refine ⟨hI', hC', ?_⟩
    funext c'
    change ((composeClassicalQuantum M V).stepQState x hB)^[r + 1]
        ((composeClassicalQuantum M V).initQState x.length hB m ψ) c' = _
    rw [Function.iterate_succ_apply']
    change (composeClassicalQuantum M V).stepQState x hB
        ((composeClassicalQuantum M V).runQState x hB m ψ r) c' = _
    rw [QuantumVerifier.stepQState_eq, hprev]
    set c₀ := embedPhase1Cfg M V hB cM hI hC
    rw [Finset.sum_eq_single c₀]
    · have hnhV : c₀.s ≠ (composeClassicalQuantum M V).sAcc ∧
          c₀.s ≠ (composeClassicalQuantum M V).sRej := by
        simp [c₀, embedPhase1Cfg, composeClassicalQuantum]
      simp only [dite_eq_left_of_eq_true (eq_true hnhV), ↓reduceIte]
      have hbr : ∀ τ, (composeClassicalQuantum M V).branchMatrix x c₀ hnhV τ
          (initDensityMatrix V.k B m ψ) =
          if τ = V.τ₀ then initDensityMatrix V.k B m ψ else 0 := fun τ =>
        branchMatrix_deterministic (composeClassicalQuantum M V) x c₀ hnhV τ rfl
          (by simp [composeClassicalQuantum, c₀, embedPhase1Cfg, hnhM.1, hnhM.2]) _
      simp_rw [hbr]
      rw [Finset.sum_eq_single V.τ₀]
      · simp only [↓reduceIte]
        have hnext : (composeClassicalQuantum M V).nextQCfg x hB c₀ hnhV V.τ₀ =
            embedPhase1Cfg M V hB (M.run x (r + 1) M.initCfg) hI' hC' := by
          have hs := hsafe.2 hnhM.1 hnhM.2
          simp only [QuantumVerifier.nextQCfg_eq, composeClassicalQuantum, c₀, embedPhase1Cfg,
            hnhM.1, hnhM.2, ↓reduceIte, hst, ClassicalMachine.step_eq, or_self]
          ext
          · rfl
          · rfl
          · dsimp only
            cases hdir : (M.δ cM.s (readInput x cM.posI) (cM.tapeC cM.posC)).2.2.1
            · simp [moveFin_eq, Move.apply_eq]
            · simp [moveFin_eq, Move.apply_eq]
            · have hne : cM.posI ≠ x.length + 1 := fun h => hs.2.1 h hdir
              simp [moveFin_eq, Move.apply_eq, show cM.posI + 1 < x.length + 2 by omega]
          · dsimp only
            cases hdir : (M.δ cM.s (readInput x cM.posI) (cM.tapeC cM.posC)).2.2.2
            · simp [moveFin_eq, Move.apply_eq]
            · simp [moveFin_eq, Move.apply_eq]
            · have hltB : cM.posC + 1 < B := by
                have := hC'
                rw [hst] at this
                simpa [ClassicalMachine.step_eq, hnhM.1, hnhM.2, hdir, Move.apply_eq] using this
              simp [moveFin_eq, Move.apply_eq, hltB]
          · rename_i i
            dsimp only
            by_cases hi : i.1 = cM.posC
            · have hfin : i = ⟨cM.posC, hC⟩ := Fin.ext hi
              simp [hfin]
            · have hfin : i ≠ ⟨cM.posC, hC⟩ := fun h => hi (congrArg Fin.val h)
              simp [hfin, hi]
          · rename_i i
            by_cases hi : i = ⟨cM.posC, hC⟩ <;> simp [hi]
          · simp [moveFin_eq]
          · simp
        rw [hnext]
        exact if_congr eq_comm rfl rfl
      · intro τ _ hτ; simp [hτ]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro c _ hc
      simp only [hc, ↓reduceIte]
      split_ifs with h
      · refine Finset.sum_eq_zero fun τ _ => ?_
        split_ifs
        · simp [QuantumVerifier.branchMatrix_eq]
        · rfl
      · rfl
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h

/-- **Sequential Composition Theorem**: Composing a classical machine `M` that halts on every
input `x` within space `B₁(|x|)` and time `T₁(|x|)` (with `posI = posC = 0` on acceptance) and
a quantum verifier `V` on `Bool` preserves safety, rejects whenever `M` rejects, and matches `V`'s
exact acceptance and rejection probabilities on the decoded lower-track word `w` whenever `M`
accepts a padding `x = makePadding m w`. -/
theorem composeClassicalQuantum_spec {K₁ : Type} [Fintype K₁] [DecidableEq K₁]
    (M : ClassicalMachine PadSym K₁) (V : QuantumVerifier Bool)
    (x : List PadSym) {B : ℕ} (hB : 0 < B) (m : ℕ) (ψ : Qubits m)
    {cEnd : Cfg M} {t₁ : ℕ}
    (hM : M.Reaches x M.initCfg cEnd t₁ B)
    (hnh_before : ∀ r < t₁, (M.run x r M.initCfg).s ≠ M.sAcc ∧ (M.run x r M.initCfg).s ≠ M.sRej)
    (hhalt : cEnd.s = M.sAcc ∨ cEnd.s = M.sRej) :
    (cEnd.s = M.sRej →
      (composeClassicalQuantum M V).SafeWork x hB m ψ ∧
      ∀ t ≥ t₁ + 1, (composeClassicalQuantum M V).rejectProbAt x hB m ψ t = ‖ψ‖ ^ 2) ∧
    (∀ (w : List Bool) (mw : ℕ),
      cEnd.s = M.sAcc → cEnd.posI = 0 → cEnd.posC = 0 →
      w.length < (uWord mw).length → x = makePadding mw w →
      V.SafeWork w hB m ψ →
      (composeClassicalQuantum M V).SafeWork x hB m ψ ∧
      ∀ t₂ : ℕ,
        (composeClassicalQuantum M V).acceptProbAt x hB m ψ (t₁ + 1 + t₂) =
          V.acceptProbAt w hB m ψ t₂ ∧
        (composeClassicalQuantum M V).rejectProbAt x hB m ψ (t₁ + 1 + t₂) =
          V.rejectProbAt w hB m ψ t₂) := by
  have hph1 := phase1_runQState M V x hB m ψ hM hnh_before
  obtain ⟨hIend0, hCend0, hstEnd0⟩ := hph1 t₁ le_rfl
  have hIend : cEnd.posI < x.length + 2 := hM.1 ▸ hIend0
  have hCend : cEnd.posC < B := hM.1 ▸ hCend0
  have hstEnd : (composeClassicalQuantum M V).runQState x hB m ψ t₁ =
      fun c => if c = embedPhase1Cfg M V hB cEnd hIend hCend then
        initDensityMatrix V.k B m ψ else 0 := by
    have hceq := hM.1
    generalize M.run x t₁ M.initCfg = cTmp at hIend0 hCend0 hstEnd0 hceq
    subst hceq
    exact hstEnd0
  have hsafe_lt : ∀ r < t₁, ∀ c,
      (composeClassicalQuantum M V).runQState x hB m ψ r c ≠ 0 →
      ∀ hnh τ,
        let (_, _, dI, dC, dQ, _) :=
          (composeClassicalQuantum M V).δ₂ ⟨c.s, hnh⟩ (readInput x c.posI.1) (c.tapeC c.posC) τ
        (c.posI.1 = 0 → dI ≠ .left) ∧ (c.posI.1 = x.length + 1 → dI ≠ .right) ∧
        (c.posC.1 = 0 → dC ≠ .left) ∧ (c.posC.1 + 1 = B → dC ≠ .right) ∧
        (c.posQ.1 = 0 → dQ ≠ .left) ∧ (c.posQ.1 + 1 = B → dQ ≠ .right) := by
    intro r hr c hne hnh τ
    obtain ⟨hIr, hCr, hstr⟩ := hph1 r (by omega)
    rw [hstr] at hne
    have hceq : c = embedPhase1Cfg M V hB (M.run x r M.initCfg) hIr hCr := by
      by_contra h; exact hne (by simp [h])
    subst hceq
    have hnhM := hnh_before r hr
    have hsr := (hM.2.2 r hr).2 hnhM.1 hnhM.2
    simp only [composeClassicalQuantum, embedPhase1Cfg, hnhM.1, hnhM.2, ↓reduceIte]
    refine ⟨hsr.1, hsr.2.1, hsr.2.2, fun hBedge hR => ?_, fun _ h => by simp at h,
      fun _ h => by simp at h⟩
    have hnextC : (M.run x (r + 1) M.initCfg).posC < B := hM.2.1 (r + 1) (by omega)
    have hstepC : (M.run x (r + 1) M.initCfg).posC = (M.run x r M.initCfg).posC + 1 := by
      have hst : M.run x (r + 1) M.initCfg = M.step x (M.run x r M.initCfg) :=
        Function.iterate_succ_apply' (M.step x) r M.initCfg
      rw [hst]
      simp [ClassicalMachine.step_eq, hnhM.1, hnhM.2, hR, Move.apply_eq]
    omega
  have hsafe_t1 : ∀ c,
      (composeClassicalQuantum M V).runQState x hB m ψ t₁ c ≠ 0 →
      ∀ hnh τ,
        let (_, _, dI, dC, dQ, _) :=
          (composeClassicalQuantum M V).δ₂ ⟨c.s, hnh⟩ (readInput x c.posI.1) (c.tapeC c.posC) τ
        (c.posI.1 = 0 → dI ≠ .left) ∧ (c.posI.1 = x.length + 1 → dI ≠ .right) ∧
        (c.posC.1 = 0 → dC ≠ .left) ∧ (c.posC.1 + 1 = B → dC ≠ .right) ∧
        (c.posQ.1 = 0 → dQ ≠ .left) ∧ (c.posQ.1 + 1 = B → dQ ≠ .right) := by
    intro c hne hnh τ
    rw [hstEnd] at hne
    have hceq : c = embedPhase1Cfg M V hB cEnd hIend hCend := by
      by_contra h; exact hne (by simp [h])
    subst hceq
    rcases hhalt with hacc | hrej
    · simp [composeClassicalQuantum, embedPhase1Cfg, hacc]
    · simp [composeClassicalQuantum, embedPhase1Cfg, hrej, M.hAccNeRej.symm]
  constructor
  · -- Case 1: M rejects
    intro hrej
    set cRejCfg : QCfg (composeClassicalQuantum M V) x.length B m :=
      { s := Sum.inr V.sRej
        τ := V.τ₀
        posI := ⟨cEnd.posI, hIend⟩
        posC := ⟨cEnd.posC, hCend⟩
        tapeC := fun i => (cEnd.tapeC i.1, V.blank)
        posQ := ⟨0, hB⟩
        posP := ⟨0, by omega⟩ }
    have hstep_rej : ∀ r, (composeClassicalQuantum M V).runQState x hB m ψ (t₁ + 1 + r) =
        fun c => if c = cRejCfg then initDensityMatrix V.k B m ψ else 0 := by
      intro r
      induction r with
      | zero =>
        funext c'
        rw [Nat.add_zero]
        change ((composeClassicalQuantum M V).stepQState x hB)^[t₁ + 1]
            ((composeClassicalQuantum M V).initQState x.length hB m ψ) c' = _
        rw [Function.iterate_succ_apply']
        change (composeClassicalQuantum M V).stepQState x hB
            ((composeClassicalQuantum M V).runQState x hB m ψ t₁) c' = _
        rw [QuantumVerifier.stepQState_eq, hstEnd]
        set c₀ := embedPhase1Cfg M V hB cEnd hIend hCend
        rw [Finset.sum_eq_single c₀]
        · have hnhV : c₀.s ≠ (composeClassicalQuantum M V).sAcc ∧
              c₀.s ≠ (composeClassicalQuantum M V).sRej := by
            simp [c₀, embedPhase1Cfg, composeClassicalQuantum]
          simp only [dite_eq_left_of_eq_true (eq_true hnhV), ↓reduceIte]
          have hbr : ∀ τ, (composeClassicalQuantum M V).branchMatrix x c₀ hnhV τ
              (initDensityMatrix V.k B m ψ) =
              if τ = V.τ₀ then initDensityMatrix V.k B m ψ else 0 := fun τ =>
            branchMatrix_deterministic (composeClassicalQuantum M V) x c₀ hnhV τ rfl
              (by simp [composeClassicalQuantum, c₀, embedPhase1Cfg, hrej, M.hAccNeRej.symm]) _
          simp_rw [hbr]
          rw [Finset.sum_eq_single V.τ₀]
          · simp only [↓reduceIte]
            have hnext : (composeClassicalQuantum M V).nextQCfg x hB c₀ hnhV V.τ₀ = cRejCfg := by
              simp only [QuantumVerifier.nextQCfg_eq, composeClassicalQuantum, c₀, embedPhase1Cfg,
                hrej, M.hAccNeRej.symm, ↓reduceIte, cRejCfg, moveFin_eq]
              ext <;> simp
            rw [hnext]
            exact if_congr eq_comm rfl rfl
          · intro τ _ hτ; simp [hτ]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro c _ hc
          simp only [hc, ↓reduceIte]
          split_ifs with h
          · refine Finset.sum_eq_zero fun τ _ => ?_
            split_ifs
            · simp [QuantumVerifier.branchMatrix_eq]
            · rfl
          · rfl
          · rfl
        · intro h; exact absurd (Finset.mem_univ _) h
      | succ r ih =>
        funext c'
        rw [show t₁ + 1 + (r + 1) = (t₁ + 1 + r) + 1 by omega]
        change ((composeClassicalQuantum M V).stepQState x hB)^[t₁ + 1 + r + 1]
            ((composeClassicalQuantum M V).initQState x.length hB m ψ) c' = _
        rw [Function.iterate_succ_apply']
        change (composeClassicalQuantum M V).stepQState x hB
            ((composeClassicalQuantum M V).runQState x hB m ψ (t₁ + 1 + r)) c' = _
        rw [QuantumVerifier.stepQState_eq, ih]
        rw [Finset.sum_eq_single cRejCfg]
        · have hhaltV : ¬ (cRejCfg.s ≠ (composeClassicalQuantum M V).sAcc ∧
              cRejCfg.s ≠ (composeClassicalQuantum M V).sRej) := by
            simp [cRejCfg, composeClassicalQuantum]
          simp only [dite_eq_right_of_eq_false (eq_false hhaltV), ↓reduceIte]
          exact if_congr eq_comm rfl rfl
        · intro c _ hc
          simp only [hc, ↓reduceIte]
          split_ifs with h
          · refine Finset.sum_eq_zero fun τ _ => ?_
            split_ifs
            · simp [QuantumVerifier.branchMatrix_eq]
            · rfl
          · rfl
          · rfl
        · intro h; exact absurd (Finset.mem_univ _) h
    refine ⟨fun r c hne hnh τ => ?_, fun t ht => ?_⟩
    · rcases lt_trichotomy r t₁ with hlt | rfl | hgt
      · exact hsafe_lt r hlt c hne hnh τ
      · exact hsafe_t1 c hne hnh τ
      · have hst := hstep_rej (r - (t₁ + 1))
        rw [show t₁ + 1 + (r - (t₁ + 1)) = r by omega] at hst
        rw [hst] at hne
        have hceq : c = cRejCfg := by by_contra h; exact hne (by simp [h])
        subst hceq
        exact absurd rfl hnh.2
    · have hst := hstep_rej (t - (t₁ + 1))
      rw [show t₁ + 1 + (t - (t₁ + 1)) = t by omega] at hst
      simp only [QuantumVerifier.rejectProbAt_eq, hst]
      rw [Finset.sum_eq_single cRejCfg]
      · simp [cRejCfg, composeClassicalQuantum, trace_initDensityMatrix, -Complex.ofReal_pow]
      · intro c _ hc; simp [hc, Matrix.trace_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
  · -- Case 2: M accepts a valid padding `x = makePadding mw w`
    intro w mw hacc hposI0 hposC0 hwlt hx hVsafe
    have hxlen : x.length = (uWord mw).length := hx ▸ makePadding_length hwlt.le
    have hle_len : w.length ≤ x.length := by omega
    let t₁Tape : Fin B → K₁ := fun i => cEnd.tapeC i.1
    have hvirt : ∀ pos ≤ w.length + 1, lowerToVirtual (readInput x pos) = readInput w pos :=
      fun pos hpos => hx ▸ lowerToVirtual_readInput_makePadding hwlt hpos
    have hph2 : ∀ r : ℕ, ∀ c' : QCfg (composeClassicalQuantum M V) x.length B m,
        (composeClassicalQuantum M V).runQState x hB m ψ (t₁ + 1 + r) c' =
          if hmem : ∃ c : QCfg V w.length B m, embedPhase2Cfg M V hle_len t₁Tape c = c' then
            V.runQState w hB m ψ r hmem.choose
          else 0 := by
      intro r
      induction r with
      | zero =>
        intro c'
        rw [Nat.add_zero]
        change ((composeClassicalQuantum M V).stepQState x hB)^[t₁ + 1]
            ((composeClassicalQuantum M V).initQState x.length hB m ψ) c' = _
        rw [Function.iterate_succ_apply']
        change (composeClassicalQuantum M V).stepQState x hB
            ((composeClassicalQuantum M V).runQState x hB m ψ t₁) c' = _
        rw [QuantumVerifier.stepQState_eq, hstEnd]
        set c₀ := embedPhase1Cfg M V hB cEnd hIend hCend
        rw [Finset.sum_eq_single c₀]
        · have hnhV : c₀.s ≠ (composeClassicalQuantum M V).sAcc ∧
              c₀.s ≠ (composeClassicalQuantum M V).sRej := by
            simp [c₀, embedPhase1Cfg, composeClassicalQuantum]
          simp only [dite_eq_left_of_eq_true (eq_true hnhV), ↓reduceIte]
          have hbr : ∀ τ, (composeClassicalQuantum M V).branchMatrix x c₀ hnhV τ
              (initDensityMatrix V.k B m ψ) =
              if τ = V.τ₀ then initDensityMatrix V.k B m ψ else 0 := fun τ =>
            branchMatrix_deterministic (composeClassicalQuantum M V) x c₀ hnhV τ rfl
              (by simp [composeClassicalQuantum, c₀, embedPhase1Cfg, hacc]) _
          simp_rw [hbr]
          rw [Finset.sum_eq_single V.τ₀]
          · simp only [↓reduceIte]
            have hnext : (composeClassicalQuantum M V).nextQCfg x hB c₀ hnhV V.τ₀ =
                embedPhase2Cfg M V hle_len t₁Tape (V.initQCfg w.length hB m) := by
              simp only [QuantumVerifier.nextQCfg_eq, composeClassicalQuantum, c₀, embedPhase1Cfg,
                hacc, ↓reduceIte, embedPhase2Cfg, QuantumVerifier.initQCfg_eq, moveFin_eq, t₁Tape]
              ext <;> simp [hposI0, hposC0]
            rw [hnext]
            by_cases hmem : ∃ c, embedPhase2Cfg M V hle_len t₁Tape c = c'
            · rcases hmem with ⟨c, rfl⟩
              have hex : ∃ d, embedPhase2Cfg M V hle_len t₁Tape d =
                  embedPhase2Cfg M V hle_len t₁Tape c := ⟨c, rfl⟩
              simp only [hex, ↓reduceDIte, QuantumVerifier.runQState_eq,
                Function.iterate_zero_apply, QuantumVerifier.initQState_eq]
              rw [embedPhase2Cfg_injective M V hle_len t₁Tape hex.choose_spec]
              simp only [(embedPhase2Cfg_injective M V hle_len t₁Tape).eq_iff]
              by_cases hc : c = V.initQCfg w.length hB m
              · subst hc; simp
              · simp [hc, Ne.symm hc]
            · simp only [hmem, ↓reduceDIte]
              have : embedPhase2Cfg M V hle_len t₁Tape (V.initQCfg w.length hB m) ≠ c' :=
                fun heq => hmem ⟨_, heq⟩
              simp [this]
          · intro τ _ hτ; simp [hτ]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro c _ hc
          simp only [hc, ↓reduceIte]
          split_ifs with h
          · refine Finset.sum_eq_zero fun τ _ => ?_
            split_ifs
            · simp [QuantumVerifier.branchMatrix_eq]
            · rfl
          · rfl
          · rfl
        · intro h; exact absurd (Finset.mem_univ _) h
      | succ r ih =>
        intro c'
        rw [show t₁ + 1 + (r + 1) = (t₁ + 1 + r) + 1 by omega]
        change ((composeClassicalQuantum M V).stepQState x hB)^[t₁ + 1 + r + 1]
            ((composeClassicalQuantum M V).initQState x.length hB m ψ) c' = _
        rw [Function.iterate_succ_apply']
        change (composeClassicalQuantum M V).stepQState x hB
            ((composeClassicalQuantum M V).runQState x hB m ψ (t₁ + 1 + r)) c' = _
        rw [QuantumVerifier.stepQState_eq]
        have hsum_emb :
            (∑ c₁ : QCfg (composeClassicalQuantum M V) x.length B m,
              if h : c₁.s ≠ (composeClassicalQuantum M V).sAcc ∧
                  c₁.s ≠ (composeClassicalQuantum M V).sRej then
                ∑ τ : V.T, if (composeClassicalQuantum M V).nextQCfg x hB c₁ h τ = c' then
                  (composeClassicalQuantum M V).branchMatrix x c₁ h τ
                    ((composeClassicalQuantum M V).runQState x hB m ψ (t₁ + 1 + r) c₁) else 0
              else if c₁ = c' then
                (composeClassicalQuantum M V).runQState x hB m ψ (t₁ + 1 + r) c₁ else 0) =
            ∑ c : QCfg V w.length B m,
              if h : c.s ≠ V.sAcc ∧ c.s ≠ V.sRej then
                ∑ τ : V.T, if (composeClassicalQuantum M V).nextQCfg x hB
                    (embedPhase2Cfg M V hle_len t₁Tape c)
                    ⟨fun heq => h.1 (Sum.inr.inj heq), fun heq => h.2 (Sum.inr.inj heq)⟩ τ = c' then
                  (composeClassicalQuantum M V).branchMatrix x
                    (embedPhase2Cfg M V hle_len t₁Tape c)
                    ⟨fun heq => h.1 (Sum.inr.inj heq), fun heq => h.2 (Sum.inr.inj heq)⟩ τ
                    (V.runQState w hB m ψ r c) else 0
              else if embedPhase2Cfg M V hle_len t₁Tape c = c' then
                V.runQState w hB m ψ r c else 0 := by
          rw [← Finset.sum_subset
            (Finset.subset_univ (Finset.univ.image (embedPhase2Cfg M V hle_len t₁Tape)))]
          · rw [Finset.sum_image (fun a _ b _ hab =>
              embedPhase2Cfg_injective M V hle_len t₁Tape hab)]
            refine Finset.sum_congr rfl fun c _ => ?_
            have hval : (composeClassicalQuantum M V).runQState x hB m ψ (t₁ + 1 + r)
                (embedPhase2Cfg M V hle_len t₁Tape c) = V.runQState w hB m ψ r c := by
              rw [ih (embedPhase2Cfg M V hle_len t₁Tape c)]
              have hex : ∃ d, embedPhase2Cfg M V hle_len t₁Tape d =
                  embedPhase2Cfg M V hle_len t₁Tape c := ⟨c, rfl⟩
              simp only [hex, ↓reduceDIte]
              rw [embedPhase2Cfg_injective M V hle_len t₁Tape hex.choose_spec]
            rw [hval]
            by_cases h : c.s ≠ V.sAcc ∧ c.s ≠ V.sRej
            · have h' :
                (embedPhase2Cfg M V hle_len t₁Tape c).s ≠ (composeClassicalQuantum M V).sAcc ∧
                  (embedPhase2Cfg M V hle_len t₁Tape c).s ≠ (composeClassicalQuantum M V).sRej :=
                ⟨fun heq => h.1 (Sum.inr.inj heq), fun heq => h.2 (Sum.inr.inj heq)⟩
              simp only [dite_eq_left_of_eq_true (eq_true h),
                dite_eq_left_of_eq_true (eq_true h')]
            · have h' : ¬ ((embedPhase2Cfg M V hle_len t₁Tape c).s ≠
                  (composeClassicalQuantum M V).sAcc ∧
                  (embedPhase2Cfg M V hle_len t₁Tape c).s ≠
                  (composeClassicalQuantum M V).sRej) := by
                intro ⟨h1, h2⟩; exact h ⟨fun heq => h1 (congrArg Sum.inr heq),
                  fun heq => h2 (congrArg Sum.inr heq)⟩
              simp only [dite_eq_right_of_eq_false (eq_false h),
                dite_eq_right_of_eq_false (eq_false h')]
          · intro c₁ _ hc₁
            have hnot : ¬ ∃ d, embedPhase2Cfg M V hle_len t₁Tape d = c₁ := by
              rintro ⟨d, rfl⟩; exact hc₁ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
            have h0 : (composeClassicalQuantum M V).runQState x hB m ψ (t₁ + 1 + r) c₁ = 0 := by
              rw [ih c₁]; simp [hnot]
            rw [h0]
            split_ifs with h
            · refine Finset.sum_eq_zero fun τ _ => ?_
              split_ifs
              · simp [QuantumVerifier.branchMatrix_eq]
              · rfl
            · rfl
            · rfl
        rw [hsum_emb]
        have hterm : ∀ c : QCfg V w.length B m,
            (if h : c.s ≠ V.sAcc ∧ c.s ≠ V.sRej then
              ∑ τ : V.T, if (composeClassicalQuantum M V).nextQCfg x hB
                  (embedPhase2Cfg M V hle_len t₁Tape c)
                  ⟨fun heq => h.1 (Sum.inr.inj heq), fun heq => h.2 (Sum.inr.inj heq)⟩ τ = c' then
                (composeClassicalQuantum M V).branchMatrix x
                  (embedPhase2Cfg M V hle_len t₁Tape c)
                  ⟨fun heq => h.1 (Sum.inr.inj heq), fun heq => h.2 (Sum.inr.inj heq)⟩ τ
                  (V.runQState w hB m ψ r c) else 0
            else if embedPhase2Cfg M V hle_len t₁Tape c = c' then
              V.runQState w hB m ψ r c else 0) =
            if hmem : ∃ d : QCfg V w.length B m, embedPhase2Cfg M V hle_len t₁Tape d = c' then
              if h : c.s ≠ V.sAcc ∧ c.s ≠ V.sRej then
                ∑ τ : V.T, if V.nextQCfg w hB c h τ = hmem.choose then
                  V.branchMatrix w c h τ (V.runQState w hB m ψ r c) else 0
              else if c = hmem.choose then V.runQState w hB m ψ r c else 0
            else 0 := by
          intro c
          by_cases hzero : V.runQState w hB m ψ r c = 0
          · simp only [hzero]
            by_cases h : c.s ≠ V.sAcc ∧ c.s ≠ V.sRej
            · simp only [dite_eq_left_of_eq_true (eq_true h)]
              simp [QuantumVerifier.branchMatrix_eq]
            · simp only [dite_eq_right_of_eq_false (eq_false h), dite_eq_ite, ite_self]
          · by_cases h : c.s ≠ V.sAcc ∧ c.s ≠ V.sRej
            · simp only [dite_eq_left_of_eq_true (eq_true h)]
              have hnext : ∀ τ : V.T,
                  (composeClassicalQuantum M V).nextQCfg x hB
                    (embedPhase2Cfg M V hle_len t₁Tape c)
                    ⟨fun heq => h.1 (Sum.inr.inj heq), fun heq => h.2 (Sum.inr.inj heq)⟩ τ =
                  embedPhase2Cfg M V hle_len t₁Tape (V.nextQCfg w hB c h τ) := by
                intro τ
                have hsc := hVsafe r c hzero h τ
                have hv := hvirt c.posI.1 (by omega)
                simp only [QuantumVerifier.nextQCfg_eq, composeClassicalQuantum, embedPhase2Cfg, hv]
                set res := V.δ₂ ⟨c.s, h⟩ (readInput w c.posI.1) (c.tapeC c.posC) τ
                ext
                · rfl
                · rfl
                · dsimp only
                  cases hdir : res.2.2.1
                  · simp [moveFin_eq]
                  · simp [moveFin_eq]
                  · have hlt : c.posI.1 + 1 < w.length + 2 := by
                      have hpos := c.posI.2
                      have hne := hsc.2.1
                      by_contra hge
                      exact hne (by omega) hdir
                    simp [moveFin_eq, hlt, show c.posI.1 + 1 < x.length + 2 by omega]
                · rfl
                · rename_i i
                  dsimp only
                  by_cases hi : i = c.posC <;> simp [hi]
                · rename_i i
                  dsimp only
                  by_cases hi : i = c.posC <;> simp [hi]
                · rfl
                · rfl
              have hbr : ∀ τ : V.T,
                  (composeClassicalQuantum M V).branchMatrix x
                    (embedPhase2Cfg M V hle_len t₁Tape c)
                    ⟨fun heq => h.1 (Sum.inr.inj heq), fun heq => h.2 (Sum.inr.inj heq)⟩ τ
                    (V.runQState w hB m ψ r c) =
                  V.branchMatrix w c h τ (V.runQState w hB m ψ r c) := by
                intro τ
                have hv := hvirt c.posI.1 (by omega)
                rw [QuantumVerifier.branchMatrix_eq, QuantumVerifier.branchMatrix_eq]
                simp only [composeClassicalQuantum, embedPhase2Cfg, hv]
              split_ifs with hmem
              · refine Finset.sum_congr rfl fun τ _ => ?_
                have heq_iff :
                    ((composeClassicalQuantum M V).nextQCfg x hB
                      (embedPhase2Cfg M V hle_len t₁Tape c)
                      ⟨fun heq => h.1 (Sum.inr.inj heq), fun heq => h.2 (Sum.inr.inj heq)⟩ τ =
                        c') ↔
                    (V.nextQCfg w hB c h τ = hmem.choose) := by
                  rw [hnext τ]
                  exact ⟨fun h1 => embedPhase2Cfg_injective M V hle_len t₁Tape
                    (h1.trans hmem.choose_spec.symm), fun h1 => by rw [h1, hmem.choose_spec]⟩
                rw [if_congr heq_iff rfl rfl, hbr τ]
              · refine Finset.sum_eq_zero fun τ _ => ?_
                rw [hnext τ]
                have : embedPhase2Cfg M V hle_len t₁Tape (V.nextQCfg w hB c h τ) ≠ c' :=
                  fun heq => hmem ⟨_, heq⟩
                simp [this]
            · simp only [dite_eq_right_of_eq_false (eq_false h)]
              by_cases hmem : ∃ d : QCfg V w.length B m,
                  embedPhase2Cfg M V hle_len t₁Tape d = c'
              · rw [dite_eq_left_of_eq_true (eq_true hmem)]
                have heq_iff : (embedPhase2Cfg M V hle_len t₁Tape c = c') ↔ (c = hmem.choose) :=
                  ⟨fun h1 => embedPhase2Cfg_injective M V hle_len t₁Tape
                    (h1.trans hmem.choose_spec.symm), fun h1 => by rw [h1, hmem.choose_spec]⟩
                rw [if_congr heq_iff rfl rfl]
              · rw [dite_eq_right_of_eq_false (eq_false hmem)]
                have : embedPhase2Cfg M V hle_len t₁Tape c ≠ c' := fun heq => hmem ⟨c, heq⟩
                simp [this]
        simp_rw [hterm]
        split_ifs with hmem
        · conv_rhs =>
            rw [QuantumVerifier.runQState_eq, Function.iterate_succ_apply',
              ← QuantumVerifier.runQState_eq, QuantumVerifier.stepQState_eq]
        · simp
    refine ⟨fun r c' hne hnh τ => ?_, fun t₂ => ⟨?_, ?_⟩⟩
    · rcases lt_trichotomy r t₁ with hlt | rfl | hgt
      · exact hsafe_lt r hlt c' hne hnh τ
      · exact hsafe_t1 c' hne hnh τ
      · have hr : t₁ + 1 + (r - (t₁ + 1)) = r := by omega
        rw [← hr, hph2] at hne
        by_cases hmem : ∃ c, embedPhase2Cfg M V hle_len t₁Tape c = c'
        · simp only [hmem, ↓reduceDIte] at hne
          have hspec := hmem.choose_spec
          have hmem' := hmem
          rcases hmem' with ⟨c, rfl⟩
          have hch : hmem.choose = c := embedPhase2Cfg_injective M V hle_len t₁Tape hspec
          rw [hch] at hne
          have hnhV : c.s ≠ V.sAcc ∧ c.s ≠ V.sRej :=
            ⟨fun h => hnh.1 (congrArg Sum.inr h), fun h => hnh.2 (congrArg Sum.inr h)⟩
          have hsc := hVsafe (r - (t₁ + 1)) c hne hnhV τ
          have hv := hvirt c.posI.1 (by omega)
          simp only [composeClassicalQuantum, embedPhase2Cfg, hv]
          refine ⟨hsc.1, fun hxend => ?_, hsc.2.2.1, hsc.2.2.2.1, hsc.2.2.2.2.1, hsc.2.2.2.2.2⟩
          have := c.posI.2; omega
        · simp only [hmem, ↓reduceDIte] at hne
          exact absurd rfl hne
    · simp only [QuantumVerifier.acceptProbAt_eq]
      rw [← Finset.sum_subset
        (Finset.subset_univ (Finset.univ.image (embedPhase2Cfg M V hle_len t₁Tape)))]
      · rw [Finset.sum_image (fun a _ b _ hab =>
          embedPhase2Cfg_injective M V hle_len t₁Tape hab)]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [hph2 t₂ (embedPhase2Cfg M V hle_len t₁Tape c)]
        have hex : ∃ d, embedPhase2Cfg M V hle_len t₁Tape d =
            embedPhase2Cfg M V hle_len t₁Tape c := ⟨c, rfl⟩
        rw [dite_eq_left_of_eq_true (eq_true hex),
          embedPhase2Cfg_injective M V hle_len t₁Tape hex.choose_spec]
        by_cases h : c.s = V.sAcc <;> simp [embedPhase2Cfg, composeClassicalQuantum, h]
      · intro c' _ hc'
        have hnot : ¬ ∃ d, embedPhase2Cfg M V hle_len t₁Tape d = c' := by
          rintro ⟨d, rfl⟩; exact hc' (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        rw [hph2 t₂ c', dite_eq_right_of_eq_false (eq_false hnot)]
        split_ifs <;> simp [Matrix.trace_zero]
    · simp only [QuantumVerifier.rejectProbAt_eq]
      rw [← Finset.sum_subset
        (Finset.subset_univ (Finset.univ.image (embedPhase2Cfg M V hle_len t₁Tape)))]
      · rw [Finset.sum_image (fun a _ b _ hab =>
          embedPhase2Cfg_injective M V hle_len t₁Tape hab)]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [hph2 t₂ (embedPhase2Cfg M V hle_len t₁Tape c)]
        have hex : ∃ d, embedPhase2Cfg M V hle_len t₁Tape d =
            embedPhase2Cfg M V hle_len t₁Tape c := ⟨c, rfl⟩
        rw [dite_eq_left_of_eq_true (eq_true hex),
          embedPhase2Cfg_injective M V hle_len t₁Tape hex.choose_spec]
        by_cases h : c.s = V.sRej <;> simp [embedPhase2Cfg, composeClassicalQuantum, h]
      · intro c' _ hc'
        have hnot : ¬ ∃ d, embedPhase2Cfg M V hle_len t₁Tape d = c' := by
          rintro ⟨d, rfl⟩; exact hc' (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        rw [hph2 t₂ c', dite_eq_right_of_eq_false (eq_false hnot)]
        split_ifs <;> simp [Matrix.trace_zero]

end Papers.arxiv_2505_08462
