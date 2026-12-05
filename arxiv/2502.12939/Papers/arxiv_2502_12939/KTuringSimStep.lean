module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Barlag, Nicolas Fröhlich, Teemu
   Hankala, Miika Hannula, Minna Hirvonen, Vivian Holzapfel, Juha Kontinen, Arne Meier, Laura
   Strieker, "Logic and Computation through the Lens of Semirings", arXiv:2502.12939v1,
   https://arxiv.org/abs/2502.12939v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_12939.KTuringSimOps
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Step-by-Step `BSS_K` Simulation of a `K`-Turing Machine (Phase 2 of Lemma `lemma:turing`)

This module constructs the finite-state `BSSFlow` (`ktmPhase2Flow M`) that simulates any
`K`-Turing machine `M : KTuringMachine K bo` step-by-step on block-encoded tapes (`SimTape`),
achieving constant time overhead per step and linear coordinate band (`runsTo_ktmPhase2Flow`).
-/

public section

namespace Papers.arxiv_2502_12939

universe u

section Phase2Flow

open BSSFlow

variable {K : Type u} [Semiring K] {bo : BranchOrder K}

/-! ### Flat State Machine `ktmPhase2Flow` -/

/-- Flat state type for Phase 2 simulation of `M : KTuringMachine K bo` (`Fintype`). -/
abbrev Phase2State (M : KTuringMachine K bo) : Type :=
  (M.Q × Fin 12) ⊕
  (M.Q × Fin (Fintype.card M.Γ) × Fin 7) ⊕
  (M.Q × Fin 16) ⊕
  (M.Q × (M.Γ ⊕ Bool) × Fin (maxTransOpsLen M)) ⊕
  (M.Q × (M.Γ ⊕ Bool) × Fin (simBlockWidth M))

/-- Target state after finishing `transOps` for `(q, sym)`: starts the `Fin B` shift if `sh ≠ stay`,
or jumps straight to `q'` if `sh = stay`, or halts (`none`) if `effTrans = none`. -/
private noncomputable def postOpsTarget (M : KTuringMachine K bo) (q : M.Q) (sym : M.Γ ⊕ Bool) :
    Option (Phase2State M) :=
  match effTrans M q sym with
  | none => none
  | some (q', _, _, sh) =>
    match sh with
    | .stay => some (.inl (q', ⟨0, by decide⟩))
    | .left =>
      some (.inr (.inr (.inr (.inr (q, sym, ⟨0, by have := simBlockWidth_ge M; omega⟩)))))
    | .right =>
      some (.inr (.inr (.inr (.inr (q, sym, ⟨0, by have := simBlockWidth_ge M; omega⟩)))))

/-- Entry target for executing transition `(q, sym)`. -/
private noncomputable def execTarget (M : KTuringMachine K bo) (q : M.Q) (sym : M.Γ ⊕ Bool) :
    Option (Phase2State M) :=
  match effTrans M q sym with
  | none => none
  | some (_, wr, regSet, sh) =>
    let ops := transOps M sym wr regSet sh
    if h : 0 < ops.length then
      some (.inr (.inr (.inr (.inl
        (q, sym, ⟨0, lt_of_lt_of_le h (length_transOps_le M sym wr regSet sh)⟩)))))
    else postOpsTarget M q sym

/-- Entry target for scanning the one-hot symbol flags starting at index `k`. -/
private def scanTarget (M : KTuringMachine K bo) (q : M.Q) (k : ℕ) : Option (Phase2State M) :=
  if h : k < Fintype.card M.Γ then some (.inr (.inl (q, ⟨k, h⟩, ⟨0, by decide⟩))) else none

/-- Constructive `BSSFlow` implementing Phase 2 step-by-step simulation of `M`. -/
noncomputable def ktmPhase2Flow (M : KTuringMachine K bo) : BSSFlow K bo (Phase2State M) where
  entry := some (.inl (M.q₀, ⟨0, by decide⟩))
  inst s :=
    match s with
    -- Part 1: test `tag0 = 0` (0..5, 10, 11) and `tag1 = 0` (6..9 + Part 3 steps 12..15)
    | .inl (q, idx) =>
      match idx.val with
      | 0 => .compute (.add 1 3 1) (some (.inl (q, ⟨1, by decide⟩)))
      | 1 => .branch (some (.inl (q, ⟨2, by decide⟩))) (some (.inl (q, ⟨5, by decide⟩)))
      | 2 => .compute (.const 1 0) (some (.inl (q, ⟨3, by decide⟩)))
      | 3 => .compute (.add 2 3 2) (some (.inl (q, ⟨4, by decide⟩)))
      | 4 => .branch (some (.inl (q, ⟨11, by decide⟩))) (some (.inl (q, ⟨10, by decide⟩)))
      | 5 => .compute (.const 1 0) (some (.inl (q, ⟨6, by decide⟩)))
      | 10 => .compute (.const 2 0) (some (.inl (q, ⟨6, by decide⟩)))
      | 11 => .compute (.const 2 0) (execTarget M q (.inl M.blank))
      | 6 => .compute (.add 1 4 1) (some (.inl (q, ⟨7, by decide⟩)))
      | 7 => .branch (some (.inl (q, ⟨8, by decide⟩)))
          (some (.inr (.inr (.inl (q, ⟨14, by decide⟩)))))
      | 8 => .compute (.const 1 0) (some (.inl (q, ⟨9, by decide⟩)))
      | _ => .compute (.add 2 4 2) (some (.inr (.inr (.inl (q, ⟨15, by decide⟩)))))
    -- Part 2: scan one-hot `sym[k] = 0` for `k : Fin |Γ|`
    | .inr (.inl (q, k, step)) =>
      match step.val with
      | 0 => .compute (.add 1 (symOff k.val) 1) (some (.inr (.inl (q, k, ⟨1, by decide⟩))))
      | 1 => .branch (some (.inr (.inl (q, k, ⟨2, by decide⟩))))
          (some (.inr (.inl (q, k, ⟨5, by decide⟩))))
      | 2 => .compute (.const 1 0) (some (.inr (.inl (q, k, ⟨3, by decide⟩))))
      | 3 => .compute (.add 2 (symOff k.val) 2) (some (.inr (.inl (q, k, ⟨4, by decide⟩))))
      | 4 => .branch (scanTarget M q (k.val + 1)) (some (.inr (.inl (q, k, ⟨6, by decide⟩))))
      | 5 => .compute (.const 1 0) (execTarget M q (.inl ((Fintype.equivFin M.Γ).symm k)))
      | _ => .compute (.const 2 0) (execTarget M q (.inl ((Fintype.equivFin M.Γ).symm k)))
    -- Part 3: finish `tag1 = 0` check (12..15) + evaluate `M.branchPred q` (0..11)
    | .inr (.inr (.inl (q, step))) =>
      let (op, rPred) := M.branchPred q
      let rOff := regOff M (Fintype.equivFin M.R rPred).val
      match step.val with
      | 12 => .compute (.const 2 0) (scanTarget M q 0)
      | 13 => .compute (.const 2 0) (some (.inr (.inr (.inl (q, ⟨0, by decide⟩)))))
      | 14 => .compute (.const 1 0) (some (.inr (.inr (.inl (q, ⟨0, by decide⟩)))))
      | 15 => .branch (some (.inr (.inr (.inl (q, ⟨12, by decide⟩)))))
          (some (.inr (.inr (.inl (q, ⟨13, by decide⟩)))))
      | 0 => .compute (.add 1 5 1) (some (.inr (.inr (.inl (q, ⟨1, by decide⟩)))))
      | 1 => .compute (.add 2 rOff 2) (some (.inr (.inr (.inl (q, ⟨2, by decide⟩)))))
      | 2 =>
        match op with
        | .le => .branch (some (.inr (.inr (.inl (q, ⟨8, by decide⟩)))))
            (some (.inr (.inr (.inl (q, ⟨10, by decide⟩)))))
        | .eq => .branch (some (.inr (.inr (.inl (q, ⟨3, by decide⟩)))))
            (some (.inr (.inr (.inl (q, ⟨10, by decide⟩)))))
      | 3 => .compute (.const 1 0) (some (.inr (.inr (.inl (q, ⟨4, by decide⟩)))))
      | 4 => .compute (.const 2 0) (some (.inr (.inr (.inl (q, ⟨5, by decide⟩)))))
      | 5 => .compute (.add 1 rOff 1) (some (.inr (.inr (.inl (q, ⟨6, by decide⟩)))))
      | 6 => .compute (.add 2 5 2) (some (.inr (.inr (.inl (q, ⟨7, by decide⟩)))))
      | 7 => .branch (some (.inr (.inr (.inl (q, ⟨8, by decide⟩)))))
          (some (.inr (.inr (.inl (q, ⟨10, by decide⟩)))))
      | 8 => .compute (.const 1 0) (some (.inr (.inr (.inl (q, ⟨9, by decide⟩)))))
      | 9 => .compute (.const 2 0) (execTarget M q (.inr true))
      | 10 => .compute (.const 1 0) (some (.inr (.inr (.inl (q, ⟨11, by decide⟩)))))
      | _ => .compute (.const 2 0) (execTarget M q (.inr false))
    -- Part 4: straight-line execution of `transOps`
    | .inr (.inr (.inr (.inl (q, sym, i)))) =>
      match effTrans M q sym with
      | none => .compute (.const 1 0) none
      | some (_, wr, regSet, sh) =>
        let ops := transOps M sym wr regSet sh
        if h : i.val < ops.length then
          .compute (ops[i.val]'h)
            (if hnext : i.val + 1 < ops.length then
              some (.inr (.inr (.inr (.inl (q, sym,
                ⟨i.val + 1, lt_of_lt_of_le hnext (length_transOps_le M sym wr regSet sh)⟩)))))
             else postOpsTarget M q sym)
        else .compute (.const 1 0) none
    -- Part 5: `Fin B` shift loop
    | .inr (.inr (.inr (.inr (q, sym, i)))) =>
      match effTrans M q sym with
      | none => .compute (.const 1 0) none
      | some (q', _, _, sh) =>
        let dir : BSSShiftDir := match sh with | .right => .right | _ => .left
        .shift dir
          (if hnext : i.val + 1 < simBlockWidth M then
            some (.inr (.inr (.inr (.inr (q, sym, ⟨i.val + 1, hnext⟩)))))
           else some (.inl (q', ⟨0, by decide⟩)))

/-- Per-`K`-TM-step upper bound on `BSS_K` steps executed by `ktmPhase2Flow M`. -/
def phase2StepBound (M : KTuringMachine K bo) : ℕ :=
  30 + 6 * Fintype.card M.Γ + maxTransOpsLen M + simBlockWidth M

private theorem eval_shiftB (M : KTuringMachine K bo) (q : M.Q) (sym : M.Γ ⊕ Bool)
    {q' : M.Q} {wr : KTMWrite M.Γ K M.R} {regSet : Finset M.R} {sh : KTMShift}
    (heff : effTrans M q sym = some (q', wr, regSet, sh)) (hne : sh ≠ .stay)
    {lo hi : ℤ} {xFin : Tape K} {posFin : ℤ} {t : ℕ} :
    ∀ (k : ℕ) (hk : k < simBlockWidth M) (x : Tape K) (pos : ℤ),
      lo ≤ pos + (simBlockWidth M - k : ℕ) * sh.delta - sh.delta →
      pos + (simBlockWidth M - k : ℕ) * sh.delta - sh.delta ≤ hi →
      lo ≤ pos → pos ≤ hi →
      (ktmPhase2Flow M).Eval lo hi (some (.inl (q', ⟨0, by decide⟩)))
        (shiftBy (((simBlockWidth M - k : ℕ) : ℤ) * sh.delta) x)
        (pos + ((simBlockWidth M - k : ℕ) : ℤ) * sh.delta) xFin posFin t →
      (ktmPhase2Flow M).Eval lo hi
        (some (.inr (.inr (.inr (.inr (q, sym, ⟨k, hk⟩))))))
        x pos xFin posFin (t + (simBlockWidth M - k)) := by
  intro k hk
  induction hrem : simBlockWidth M - k generalizing k with
  | zero => omega
  | succ r ih =>
    intro x pos h1 h2 h3 h4 hcont
    have hdir : (match sh with | .right => BSSShiftDir.right | _ => .left).delta = sh.delta := by
      cases sh <;> simp_all
    have hdirApp : (match sh with | .right => BSSShiftDir.right | _ => .left).apply x =
        shiftBy sh.delta x := by
      cases sh <;> simp_all [shiftLeft_eq_shiftBy, shiftRight_eq_shiftBy]
    rw [show t + (r + 1) = (t + r) + 1 by omega]
    refine .step (fun c hc => by
      simp only [stateCoords_match, ktmPhase2Flow, heff, Finset.mem_singleton] at hc
      subst hc; omega) ?_
    simp only [stepState_match, ktmPhase2Flow, heff, hdir, hdirApp]
    by_cases hnext : k + 1 < simBlockWidth M
    · simp only [hnext, ↓reduceDIte]
      have hsub : simBlockWidth M - (k + 1) = r := by omega
      have hsh : shiftBy ((r : ℤ) * sh.delta) (shiftBy sh.delta x) =
          shiftBy (((r + 1 : ℕ) : ℤ) * sh.delta) x := by
        rw [shiftBy_shiftBy]; congr 1; push_cast; ring
      have hposEq : pos + sh.delta + (r : ℤ) * sh.delta =
          pos + ((r + 1 : ℕ) : ℤ) * sh.delta := by push_cast; ring
      have hlo' : lo ≤ pos + sh.delta := by
        cases sh <;> simp_all <;> omega
      have hhi' : pos + sh.delta ≤ hi := by
        cases sh <;> simp_all <;> omega
      have hlo1 : lo ≤ pos + sh.delta + (r : ℤ) * sh.delta - sh.delta := by
        cases sh <;> simp_all
      have hhi1 : pos + sh.delta + (r : ℤ) * sh.delta - sh.delta ≤ hi := by
        cases sh <;> simp_all
      exact ih (k + 1) hnext hsub (shiftBy sh.delta x) (pos + sh.delta)
        hlo1 hhi1 hlo' hhi' (by rw [hsh, hposEq]; exact hcont)
    · have hr0 : r = 0 := by omega
      subst hr0
      simp only [hnext, ↓reduceDIte, add_zero]
      have h1z : (((0 + 1 : ℕ) : ℤ) * sh.delta) = sh.delta := by simp
      rw [h1z] at hcont; exact hcont

private theorem eval_transOps (M : KTuringMachine K bo) (q : M.Q) (sym : M.Γ ⊕ Bool)
    {q' : M.Q} {wr : KTMWrite M.Γ K M.R} {regSet : Finset M.R} {sh : KTMShift}
    (heff : effTrans M q sym = some (q', wr, regSet, sh))
    {lo hi pos : ℤ} {xFin : Tape K} {posFin : ℤ} {t : ℕ}
    (hlo : lo ≤ pos + transBandLo M sh) (hhi : pos + transBandHi M sh ≤ hi) :
    ∀ (k : ℕ) (_hk : k ≤ (transOps M sym wr regSet sh).length) (x : Tape K),
      (ktmPhase2Flow M).Eval lo hi (postOpsTarget M q sym)
        (foldCompOps ((transOps M sym wr regSet sh).drop k) x) pos xFin posFin t →
      (ktmPhase2Flow M).Eval lo hi
        (if hlt : k < (transOps M sym wr regSet sh).length then
          some (.inr (.inr (.inr (.inl
            (q, sym, ⟨k, lt_of_lt_of_le hlt (length_transOps_le M sym wr regSet sh)⟩)))))
         else postOpsTarget M q sym)
        x pos xFin posFin (t + ((transOps M sym wr regSet sh).length - k)) := by
  intro k hk
  induction hrem : (transOps M sym wr regSet sh).length - k generalizing k with
  | zero =>
    intro x hcont
    have hkn : ¬ k < (transOps M sym wr regSet sh).length := by omega
    have hdrop : (transOps M sym wr regSet sh).drop k = [] := List.drop_eq_nil_of_le (by omega)
    rw [add_zero]; simp only [hkn, ↓reduceDIte]; rw [hdrop] at hcont; exact hcont
  | succ r ih =>
    intro x hcont
    have hklt : k < (transOps M sym wr regSet sh).length := by omega
    simp only [hklt, ↓reduceDIte]
    have hdrop : (transOps M sym wr regSet sh).drop k =
        ((transOps M sym wr regSet sh)[k]'hklt) :: (transOps M sym wr regSet sh).drop (k + 1) :=
      List.drop_eq_getElem_cons hklt
    rw [hdrop, foldCompOps_cons] at hcont
    have hstep := ih (k + 1) (by omega) (by omega)
      (((transOps M sym wr regSet sh)[k]'hklt).apply x) hcont
    rw [show t + (r + 1) = (t + r) + 1 by omega]
    refine .step (fun c hc => ?_) ?_
    · have hmem : (transOps M sym wr regSet sh)[k]'hklt ∈ transOps M sym wr regSet sh :=
        List.getElem_mem hklt
      have hc' : c ∈ ((transOps M sym wr regSet sh)[k]'hklt).coords := by
        simpa only [stateCoords_match, ktmPhase2Flow, heff, hklt, ↓reduceDIte] using hc
      have hcb := transOps_coords_in_band M sym wr regSet sh _ hmem c hc'
      omega
    · simp only [stepState_match, ktmPhase2Flow, heff, hklt, ↓reduceDIte]
      exact hstep

private theorem eval_execTarget (M : KTuringMachine K bo) (q : M.Q) (sym : M.Γ ⊕ Bool)
    {q' : M.Q} {wr : KTMWrite M.Γ K M.R} {regSet : Finset M.R} {sh : KTMShift}
    (heff : effTrans M q sym = some (q', wr, regSet, sh))
    {lo hi pos : ℤ} {x xFin : Tape K} {posFin : ℤ} {t : ℕ}
    (hlo : lo ≤ pos + transBandLo M sh - 1) (hhi : pos + transBandHi M sh ≤ hi)
    (hcont : (ktmPhase2Flow M).Eval lo hi (some (.inl (q', ⟨0, by decide⟩)))
      (shiftBy (sh.delta * (simBlockWidth M : ℤ)) (foldCompOps (transOps M sym wr regSet sh) x))
      (pos + sh.delta * (simBlockWidth M : ℤ)) xFin posFin t) :
    ∃ t' ≤ t + maxTransOpsLen M + simBlockWidth M,
      (ktmPhase2Flow M).Eval lo hi (execTarget M q sym) x pos xFin posFin t' := by
  have hBge := simBlockWidth_ge M
  have hlenLe := length_transOps_le M sym wr regSet sh
  have hpost : ∃ tP ≤ t + simBlockWidth M,
      (ktmPhase2Flow M).Eval lo hi (postOpsTarget M q sym)
        (foldCompOps (transOps M sym wr regSet sh) x) pos xFin posFin tP := by
    cases sh with
    | stay =>
      refine ⟨t, by omega, ?_⟩
      simp only [postOpsTarget, heff]
      simpa only [KTMShift.delta_stay, zero_mul, shiftBy_zero, add_zero] using hcont
    | left =>
      simp only [transBandLo_left, transBandHi_left] at hlo hhi
      refine ⟨t + simBlockWidth M, by omega, ?_⟩
      simp only [postOpsTarget, heff]
      have hsh := eval_shiftB M q sym heff (by decide) (lo := lo) (hi := hi)
        0 (by omega) (foldCompOps (transOps M sym wr regSet .left) x) pos
        (by simp; omega) (by simp; omega)
        (by omega) (by omega)
        (by simpa [Nat.sub_zero, mul_comm] using hcont)
      simpa only [Nat.sub_zero] using hsh
    | right =>
      simp only [transBandLo_right, transBandHi_right] at hlo hhi
      refine ⟨t + simBlockWidth M, by omega, ?_⟩
      simp only [postOpsTarget, heff]
      have hsh := eval_shiftB M q sym heff (by decide) (lo := lo) (hi := hi)
        0 (by omega) (foldCompOps (transOps M sym wr regSet .right) x) pos
        (by simp; omega) (by simp; omega)
        (by omega) (by omega)
        (by simpa [Nat.sub_zero, mul_comm] using hcont)
      simpa only [Nat.sub_zero] using hsh
  obtain ⟨tP, htP, hP⟩ := hpost
  have hlo' : lo ≤ pos + transBandLo M sh := by linarith
  have hrun := eval_transOps M q sym heff hlo' hhi 0 (Nat.zero_le _) x (by simpa using hP)
  refine ⟨tP + (transOps M sym wr regSet sh).length, by omega, ?_⟩
  simp only [execTarget, heff]
  simpa only [Nat.sub_zero] using hrun

private theorem eval_scanSym [Nontrivial K] (M : KTuringMachine K bo) (q : M.Q)
    (g : M.Γ) (_hg : g ≠ M.blank)
    {lo hi pos : ℤ} {x xFin : Tape K} {posFin : ℤ} {t : ℕ}
    (hx1 : x 1 = 0) (hx2 : x 2 = 0)
    (hsym : ∀ k : Fin (Fintype.card M.Γ),
      x (symOff k.val) = if k = Fintype.equivFin M.Γ g then 1 else 0)
    (hlo : lo ≤ pos + 1) (hhi : pos + (simBlockWidth M : ℤ) ≤ hi)
    (hcont : (ktmPhase2Flow M).Eval lo hi (execTarget M q (.inl g)) x pos xFin posFin t) :
    ∀ k : ℕ, k ≤ (Fintype.equivFin M.Γ g).val →
      ∃ t' ≤ t + 5 * ((Fintype.equivFin M.Γ g).val - k) + 6,
        (ktmPhase2Flow M).Eval lo hi (scanTarget M q k) x pos xFin posFin t' := by
  have hB : simBlockWidth M = 2 * (10 + Fintype.card M.Γ + Fintype.card M.R) := rfl
  have hgLt : (Fintype.equivFin M.Γ g).val < Fintype.card M.Γ := (Fintype.equivFin M.Γ g).isLt
  intro k hk
  induction hd : (Fintype.equivFin M.Γ g).val - k generalizing k with
  | zero =>
    have hkeq : k = (Fintype.equivFin M.Γ g).val := by omega
    subst k
    have hlt : (Fintype.equivFin M.Γ g).val < Fintype.card M.Γ := hgLt
    have hfinEq : (⟨(Fintype.equivFin M.Γ g).val, hlt⟩ : Fin (Fintype.card M.Γ)) =
        Fintype.equivFin M.Γ g := by ext; rfl
    have hxS : x (symOff (Fintype.equivFin M.Γ g).val) = 1 := by
      simpa [hfinEq] using hsym ⟨(Fintype.equivFin M.Γ g).val, hlt⟩
    have hsymInv : (Fintype.equivFin M.Γ).symm ⟨(Fintype.equivFin M.Γ g).val, hlt⟩ = g := by
      rw [hfinEq]; exact Equiv.symm_apply_apply _ g
    have hset1 : tapeSet (tapeSet x 1 (x (symOff (Fintype.equivFin M.Γ g).val) + x 1)) 1 0 = x := by
      ext i; simp only [tapeSet_apply]; split_ifs with hi'
      · subst hi'; exact hx1.symm
      · rfl
    have hset2 : tapeSet (tapeSet x 2 (x (symOff (Fintype.equivFin M.Γ g).val) + x 2)) 2 0 = x := by
      ext i; simp only [tapeSet_apply]; split_ifs with hi'
      · subst hi'; exact hx2.symm
      · rfl
    have hcoordS : lo ≤ pos + symOff (Fintype.equivFin M.Γ g).val ∧
        pos + symOff (Fintype.equivFin M.Γ g).val ≤ hi := by rw [symOff_eq]; omega
    by_cases hbc : bo.branchCond 1 0
    · have hnot01 : ¬ bo.branchCond 0 1 := fun h01 =>
        one_ne_zero ((bo.eq_iff_branchCond_and 1 0).mpr ⟨hbc, h01⟩)
      refine ⟨t + 6, by omega, ?_⟩
      simp only [scanTarget, hlt, ↓reduceDIte]
      refine .step (fun c hc => by
        simp only [stateCoords_match, ktmPhase2Flow, BSSCompOp.coords_add, Finset.mem_insert,
          Finset.mem_singleton] at hc; rcases hc with rfl | rfl | rfl <;> omega) ?_
      simp only [stepState_match, ktmPhase2Flow, BSSCompOp.apply_add]
      refine .step (fun c hc => by
        simp only [stateCoords_match, Finset.mem_insert,
          Finset.mem_singleton] at hc; rcases hc with rfl | rfl <;> omega) ?_
      have hc1 : bo.branchCond (tapeSet x 1 (x (symOff (Fintype.equivFin M.Γ g).val) + x 1) 1)
          (tapeSet x 1 (x (symOff (Fintype.equivFin M.Γ g).val) + x 1) 2) := by
        simp [tapeSet_apply, hxS, hx1, hx2, hbc]
      simp only [stepState_match, hc1, ↓reduceIte]
      refine .step (fun c hc => by
        simp only [stateCoords_match, BSSCompOp.coords_const,
          Finset.mem_singleton] at hc; subst hc; omega) ?_
      simp only [stepState_match, BSSCompOp.apply_const, hset1]
      refine .step (fun c hc => by
        simp only [stateCoords_match, BSSCompOp.coords_add, Finset.mem_insert,
          Finset.mem_singleton] at hc; rcases hc with rfl | rfl | rfl <;> omega) ?_
      simp only [stepState_match, BSSCompOp.apply_add]
      refine .step (fun c hc => by
        simp only [stateCoords_match, Finset.mem_insert,
          Finset.mem_singleton] at hc; rcases hc with rfl | rfl <;> omega) ?_
      have hc2 : ¬ bo.branchCond (tapeSet x 2 (x (symOff (Fintype.equivFin M.Γ g).val) + x 2) 1)
          (tapeSet x 2 (x (symOff (Fintype.equivFin M.Γ g).val) + x 2) 2) := by
        simp [tapeSet_apply, hxS, hx1, hx2, hnot01]
      simp only [stepState_match, hc2, ↓reduceIte]
      refine .step (fun c hc => by
        simp only [stateCoords_match, BSSCompOp.coords_const,
          Finset.mem_singleton] at hc; subst hc; omega) ?_
      simp only [stepState_match, BSSCompOp.apply_const, hset2, hsymInv]
      exact hcont
    · refine ⟨t + 3, by omega, ?_⟩
      simp only [scanTarget, hlt, ↓reduceDIte]
      refine .step (fun c hc => by
        simp only [stateCoords_match, ktmPhase2Flow, BSSCompOp.coords_add, Finset.mem_insert,
          Finset.mem_singleton] at hc; rcases hc with rfl | rfl | rfl <;> omega) ?_
      simp only [stepState_match, ktmPhase2Flow, BSSCompOp.apply_add]
      refine .step (fun c hc => by
        simp only [stateCoords_match, Finset.mem_insert,
          Finset.mem_singleton] at hc; rcases hc with rfl | rfl <;> omega) ?_
      have hc1 : ¬ bo.branchCond (tapeSet x 1 (x (symOff (Fintype.equivFin M.Γ g).val) + x 1) 1)
          (tapeSet x 1 (x (symOff (Fintype.equivFin M.Γ g).val) + x 1) 2) := by
        simp [tapeSet_apply, hxS, hx1, hx2, hbc]
      simp only [stepState_match, hc1, ↓reduceIte]
      refine .step (fun c hc => by
        simp only [stateCoords_match, BSSCompOp.coords_const,
          Finset.mem_singleton] at hc; subst hc; omega) ?_
      simp only [stepState_match, BSSCompOp.apply_const, hset1, hsymInv]
      exact hcont
  | succ d ih =>
    have hlt : k < Fintype.card M.Γ := by omega
    have hne : (⟨k, hlt⟩ : Fin (Fintype.card M.Γ)) ≠ Fintype.equivFin M.Γ g := by
      intro heq; have hval := congrArg Fin.val heq; dsimp only at hval; omega
    have hxS : x (symOff k) = 0 := by simpa [hne] using hsym ⟨k, hlt⟩
    have hbc00 : bo.branchCond (0 : K) 0 := ((bo.eq_iff_branchCond_and 0 0).mp rfl).1
    have hset1 : tapeSet x 1 (x (symOff k) + x 1) = x := by
      ext i; simp only [tapeSet_apply]; split_ifs with hi'
      · subst hi'; rw [hxS, hx1, add_zero]
      · rfl
    have hset2 : tapeSet x 2 (x (symOff k) + x 2) = x := by
      ext i; simp only [tapeSet_apply]; split_ifs with hi'
      · subst hi'; rw [hxS, hx2, add_zero]
      · rfl
    have hclr1 : tapeSet x 1 0 = x := by
      ext i; simp only [tapeSet_apply]; split_ifs with hi'
      · subst hi'; exact hx1.symm
      · rfl
    have hcoordS : lo ≤ pos + symOff k ∧ pos + symOff k ≤ hi := by rw [symOff_eq]; omega
    obtain ⟨tNext, htNext, hNext⟩ := ih (k + 1) (by omega) (by omega)
    refine ⟨tNext + 5, by omega, ?_⟩
    simp only [scanTarget, hlt, ↓reduceDIte]
    refine .step (fun c hc => by
      simp only [stateCoords_match, ktmPhase2Flow, BSSCompOp.coords_add, Finset.mem_insert,
        Finset.mem_singleton] at hc; rcases hc with rfl | rfl | rfl <;> omega) ?_
    simp only [stepState_match, ktmPhase2Flow, BSSCompOp.apply_add, hset1]
    refine .step (fun c hc => by
      simp only [stateCoords_match, Finset.mem_insert,
        Finset.mem_singleton] at hc; rcases hc with rfl | rfl <;> omega) ?_
    simp only [stepState_match, hx1, hx2, hbc00, ↓reduceIte]
    refine .step (fun c hc => by
      simp only [stateCoords_match, BSSCompOp.coords_const,
        Finset.mem_singleton] at hc; subst hc; omega) ?_
    simp only [stepState_match, BSSCompOp.apply_const, hclr1]
    refine .step (fun c hc => by
      simp only [stateCoords_match, BSSCompOp.coords_add, Finset.mem_insert,
        Finset.mem_singleton] at hc; rcases hc with rfl | rfl | rfl <;> omega) ?_
    simp only [stepState_match, BSSCompOp.apply_add, hset2]
    refine .step (fun c hc => by
      simp only [stateCoords_match, Finset.mem_insert,
        Finset.mem_singleton] at hc; rcases hc with rfl | rfl <;> omega) ?_
    simp only [stepState_match, hx1, hx2, hbc00, ↓reduceIte]
    exact hNext

private theorem eval_checkRel (M : KTuringMachine K bo) (q : M.Q)
    {lo hi pos : ℤ} {x xFin : Tape K} {posFin : ℤ} {t : ℕ}
    (hx1 : x 1 = 0) (hx2 : x 2 = 0)
    (hlo : lo ≤ pos + 1) (hhi : pos + (simBlockWidth M : ℤ) ≤ hi)
    (b : Bool)
    (hb : b = true ↔ bo.evalRel (M.branchPred q).1.toRelOp (x 5)
      (x (regOff M (Fintype.equivFin M.R (M.branchPred q).2).val)))
    (hcont : (ktmPhase2Flow M).Eval lo hi (execTarget M q (.inr b)) x pos xFin posFin t) :
    ∃ t' ≤ t + 10,
      (ktmPhase2Flow M).Eval lo hi (some (.inr (.inr (.inl (q, ⟨0, by decide⟩)))))
        x pos xFin posFin t' := by
  classical
  have hB : simBlockWidth M = 2 * (10 + Fintype.card M.Γ + Fintype.card M.R) := rfl
  rcases hbp : M.branchPred q with ⟨op, rPred⟩
  have hrLt := (Fintype.equivFin M.R rPred).isLt
  set rOff := regOff M (Fintype.equivFin M.R rPred).val
  have hrBand : lo ≤ pos + rOff ∧ pos + rOff ≤ hi := by dsimp only [rOff]; rw [regOff_eq]; omega
  have hrNe1 : rOff ≠ 1 := by dsimp only [rOff]; rw [regOff_eq]; omega
  have hrNe2 : rOff ≠ 2 := by dsimp only [rOff]; rw [regOff_eq]; omega
  have hclr (a₁ a₂ : K) : tapeSet (tapeSet (tapeSet (tapeSet x 1 a₁) 2 a₂) 1 0) 2 0 = x := by
    ext i; simp only [tapeSet_apply]; split_ifs with h2 h1
    · subst h2; exact hx2.symm
    · subst h1; exact hx1.symm
    · rfl
  have finish (target : Bool) (hteq : target = b) (a₁ a₂ : K) :
      (ktmPhase2Flow M).Eval lo hi
        (some (.inr (.inr (.inl (q, if target then ⟨8, by decide⟩ else ⟨10, by decide⟩)))))
        (tapeSet (tapeSet x 1 a₁) 2 a₂) pos xFin posFin (t + 2) := by
    subst hteq
    cases target with
    | true =>
      simp only [↓reduceIte]
      refine .step (fun c hc => by
        simp only [stateCoords_match, ktmPhase2Flow, BSSCompOp.coords_const,
          Finset.mem_singleton] at hc; subst hc; omega) ?_
      simp only [stepState_match, ktmPhase2Flow, BSSCompOp.apply_const]
      refine .step (fun c hc => by
        simp only [stateCoords_match, BSSCompOp.coords_const,
          Finset.mem_singleton] at hc; subst hc; omega) ?_
      simp only [stepState_match, BSSCompOp.apply_const, hclr]
      exact hcont
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine .step (fun c hc => by
        simp only [stateCoords_match, ktmPhase2Flow, BSSCompOp.coords_const,
          Finset.mem_singleton] at hc; subst hc; omega) ?_
      simp only [stepState_match, ktmPhase2Flow, BSSCompOp.apply_const]
      refine .step (fun c hc => by
        simp only [stateCoords_match, BSSCompOp.coords_const,
          Finset.mem_singleton] at hc; subst hc; omega) ?_
      simp only [stepState_match, BSSCompOp.apply_const, hclr]
      exact hcont
  have hx51 : x 5 + x 1 = x 5 := by rw [hx1, add_zero]
  have hxr2 : tapeSet x 1 (x 5) rOff + tapeSet x 1 (x 5) 2 = x rOff := by
    rw [tapeSet_apply_ne _ hrNe1, tapeSet_apply_ne _ (by decide), hx2, add_zero]
  have hbr_step :
      (ktmPhase2Flow M).Eval lo hi (some (.inr (.inr (.inl (q, ⟨2, by decide⟩)))))
        (tapeSet (tapeSet x 1 (x 5)) 2 (x rOff)) pos xFin posFin (t + 8) ∨
      (ktmPhase2Flow M).Eval lo hi (some (.inr (.inr (.inl (q, ⟨2, by decide⟩)))))
        (tapeSet (tapeSet x 1 (x 5)) 2 (x rOff)) pos xFin posFin (t + 3) := by
    cases op with
    | le =>
      right
      have hall : bo.AllowsOp .le := by
        have := M.branchPred_allowed q; rw [hbp] at this; exact this
      cases bo with
      | unordered => exact False.elim (BranchOrder.not_allowsOp_unordered_le hall)
      | @ordered inst =>
        let _ := inst
        have hiff : (BranchOrder.ordered (K := K)).branchCond (x 5) (x rOff) ↔
            (BranchOrder.ordered (K := K)).evalRel .le (x 5) (x rOff) := by
          simp [BranchOrder.branchCond_ordered, BranchOrder.evalRel_ordered_le]
        refine .step (fun c hc => by
          simp only [stateCoords_match, ktmPhase2Flow, hbp, Finset.mem_insert,
            Finset.mem_singleton] at hc; rcases hc with rfl | rfl <;> omega) ?_
        simp only [stepState_match, ktmPhase2Flow, hbp, tapeSet_apply, show (1 : ℤ) ≠ 2 by decide,
          ↓reduceIte]
        by_cases hcond : (BranchOrder.ordered (K := K)).branchCond (x 5) (x rOff)
        · have hb' : true = b := (hb.mpr (by rw [hbp]; exact hiff.mp hcond)).symm
          simp only [hcond, ↓reduceIte]
          exact finish true hb' (x 5) (x rOff)
        · have hb' : false = b := by
            cases b with
            | false => rfl
            | true => exfalso; exact hcond (hiff.mpr (by rw [hbp] at hb; exact hb.mp rfl))
          simp only [hcond, ↓reduceIte]
          exact finish false hb' (x 5) (x rOff)
    | eq =>
      by_cases h1 : bo.branchCond (x 5) (x rOff)
      · left
        refine .step (fun c hc => by
          simp only [stateCoords_match, ktmPhase2Flow, hbp, Finset.mem_insert,
            Finset.mem_singleton] at hc; rcases hc with rfl | rfl <;> omega) ?_
        simp only [stepState_match, ktmPhase2Flow, hbp, tapeSet_apply, show (1 : ℤ) ≠ 2 by decide,
          ↓reduceIte, h1]
        refine .step (fun c hc => by
          simp only [stateCoords_match, BSSCompOp.coords_const,
            Finset.mem_singleton] at hc; subst hc; omega) ?_
        simp only [stepState_match, BSSCompOp.apply_const]
        refine .step (fun c hc => by
          simp only [stateCoords_match, BSSCompOp.coords_const,
            Finset.mem_singleton] at hc; subst hc; omega) ?_
        simp only [stepState_match, BSSCompOp.apply_const, hclr]
        refine .step (fun c hc => by
          simp only [stateCoords_match, hbp, BSSCompOp.coords_add,
            Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl | rfl <;> omega) ?_
        simp only [stepState_match, hbp, BSSCompOp.apply_add, hx1, add_zero]
        refine .step (fun c hc => by
          simp only [stateCoords_match, BSSCompOp.coords_add,
            Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl | rfl <;> omega) ?_
        have hx5_2 : tapeSet x 1 (x rOff) 5 + tapeSet x 1 (x rOff) 2 = x 5 := by
          rw [tapeSet_apply_ne _ (by decide), tapeSet_apply_ne _ (by decide), hx2, add_zero]
        simp only [stepState_match, BSSCompOp.apply_add]
        rw [show tapeSet x 1 (x (regOff M (Fintype.equivFin M.R rPred).val)) 5 +
          tapeSet x 1 (x (regOff M (Fintype.equivFin M.R rPred).val)) 2 = x 5 from hx5_2]
        refine .step (fun c hc => by
          simp only [stateCoords_match, Finset.mem_insert,
            Finset.mem_singleton] at hc; rcases hc with rfl | rfl <;> omega) ?_
        have hbr2 : bo.branchCond (tapeSet (tapeSet x 1 (x rOff)) 2 (x 5) 1)
            (tapeSet (tapeSet x 1 (x rOff)) 2 (x 5) 2) ↔ bo.branchCond (x rOff) (x 5) := by
          simp [tapeSet_apply]
        simp only [stepState_match]
        rw [show bo.branchCond
          (tapeSet (tapeSet x 1 (x (regOff M (Fintype.equivFin M.R rPred).val))) 2 (x 5) 1)
          (tapeSet (tapeSet x 1 (x (regOff M (Fintype.equivFin M.R rPred).val))) 2 (x 5) 2) ↔
          bo.branchCond (x rOff) (x 5) from hbr2]
        by_cases h2 : bo.branchCond (x rOff) (x 5)
        · have heq : x 5 = x rOff := (bo.eq_iff_branchCond_and (x 5) (x rOff)).mpr ⟨h1, h2⟩
          have hb' : true = b := (hb.mpr (by
            rw [hbp, KTMRelOp.toRelOp_eq, BranchOrder.evalRel_eq]; exact heq)).symm
          simp only [h2, ↓reduceIte]
          exact finish true hb' (x rOff) (x 5)
        · have hne : x 5 ≠ x rOff := fun heq =>
            h2 ((bo.eq_iff_branchCond_and (x 5) (x rOff)).mp heq).2
          have hb' : false = b := by
            cases b with
            | false => rfl
            | true =>
              exfalso
              rw [hbp, KTMRelOp.toRelOp_eq, BranchOrder.evalRel_eq] at hb
              exact hne (hb.mp rfl)
          simp only [h2, ↓reduceIte]
          exact finish false hb' (x rOff) (x 5)
      · right
        have hne : x 5 ≠ x rOff := fun heq =>
          h1 ((bo.eq_iff_branchCond_and (x 5) (x rOff)).mp heq).1
        have hb' : false = b := by
          cases b with
          | false => rfl
          | true =>
            exfalso
            rw [hbp, KTMRelOp.toRelOp_eq, BranchOrder.evalRel_eq] at hb
            exact hne (hb.mp rfl)
        refine .step (fun c hc => by
          simp only [stateCoords_match, ktmPhase2Flow, hbp, Finset.mem_insert,
            Finset.mem_singleton] at hc; rcases hc with rfl | rfl <;> omega) ?_
        simp only [stepState_match, ktmPhase2Flow, hbp, tapeSet_apply, show (1 : ℤ) ≠ 2 by decide,
          ↓reduceIte, h1]
        exact finish false hb' (x 5) (x rOff)
  rcases hbr_step with h8 | h3
  · refine ⟨t + 10, by omega, ?_⟩
    refine .step (fun c hc => by
      simp only [stateCoords_match, ktmPhase2Flow, BSSCompOp.coords_add, Finset.mem_insert,
        Finset.mem_singleton] at hc; rcases hc with rfl | rfl | rfl <;> omega) ?_
    simp only [stepState_match, ktmPhase2Flow, BSSCompOp.apply_add, hx51]
    refine .step (fun c hc => by
      simp only [stateCoords_match, hbp, BSSCompOp.coords_add, Finset.mem_insert,
        Finset.mem_singleton] at hc; rcases hc with rfl | rfl | rfl <;> omega) ?_
    simp only [stepState_match, hbp, BSSCompOp.apply_add]
    rw [show tapeSet x 1 (x 5) (regOff M (Fintype.equivFin M.R rPred).val) +
      tapeSet x 1 (x 5) 2 = x rOff from hxr2]
    exact h8
  · refine ⟨t + 5, by omega, ?_⟩
    refine .step (fun c hc => by
      simp only [stateCoords_match, ktmPhase2Flow, BSSCompOp.coords_add, Finset.mem_insert,
        Finset.mem_singleton] at hc; rcases hc with rfl | rfl | rfl <;> omega) ?_
    simp only [stepState_match, ktmPhase2Flow, BSSCompOp.apply_add, hx51]
    refine .step (fun c hc => by
      simp only [stateCoords_match, hbp, BSSCompOp.coords_add, Finset.mem_insert,
        Finset.mem_singleton] at hc; rcases hc with rfl | rfl | rfl <;> omega) ?_
    simp only [stepState_match, hbp, BSSCompOp.apply_add]
    rw [show tapeSet x 1 (x 5) (regOff M (Fintype.equivFin M.R rPred).val) +
      tapeSet x 1 (x 5) 2 = x rOff from hxr2]
    exact h3

private theorem eval_dispatch [Nontrivial K] (M : KTuringMachine K bo) (q : M.Q)
    (cfg : M.Config) (x : Tape K) (hx : SimTape M cfg x)
    {lo hi pos : ℤ} {xFin : Tape K} {posFin : ℤ} {t : ℕ}
    (hlo : lo ≤ pos + 1) (hhi : pos + (simBlockWidth M : ℤ) ≤ hi)
    (sym : M.Γ ⊕ Bool)
    (hsym : match cfg.tape 1 with
      | .inl g => sym = .inl g
      | .inr a => ∃ b : Bool, sym = .inr b ∧
          (b = true ↔ bo.evalRel (M.branchPred q).1.toRelOp a (cfg.regs (M.branchPred q).2)))
    (hcont : (ktmPhase2Flow M).Eval lo hi (execTarget M q sym) x pos xFin posFin t) :
    ∃ t' ≤ t + 22 + 5 * Fintype.card M.Γ,
      (ktmPhase2Flow M).Eval lo hi (some (.inl (q, ⟨0, by decide⟩))) x pos xFin posFin t' := by
  have hB : simBlockWidth M = 2 * (10 + Fintype.card M.Γ + Fintype.card M.R) := rfl
  have hx1 : x 1 = 0 := simTape_scr1 M hx
  have hx2 : x 2 = 0 := simTape_scr2 M hx
  have hbc00 : bo.branchCond (0 : K) 0 := ((bo.eq_iff_branchCond_and 0 0).mp rfl).1
  have hclr1 (v : K) : tapeSet (tapeSet x 1 v) 1 0 = x := by
    ext i; simp only [tapeSet_apply]; split_ifs with hi'
    · subst hi'; exact hx1.symm
    · rfl
  have hclr2 (v : K) : tapeSet (tapeSet x 2 v) 2 0 = x := by
    ext i; simp only [tapeSet_apply]; split_ifs with hi'
    · subst hi'; exact hx2.symm
    · rfl
  have htag0 : x 3 = match cfg.tape 1 with
      | .inl g => if g = M.blank then 0 else 1
      | .inr _ => 1 := by
    have h := simTape_cell1 M hx (o := 3) (by omega) (by omega)
    change x ((3 : ℕ) : ℤ) = _; rw [h, blockCellVal_three]
    rcases cfg.tape 1 with g | a <;> simp
  have htag1 : x 4 = match cfg.tape 1 with
      | .inl _ => 0
      | .inr _ => 1 := by
    have h := simTape_cell1 M hx (o := 4) (by omega) (by omega)
    change x ((4 : ℕ) : ℤ) = _; rw [h, blockCellVal_four]
    rfl
  -- Helper: given `x 3 = 1` and a continuation from `.inl (q, 6)`, step from `.inl (q, 0)` in ≤ 6.
  have fromTag0One {t6 : ℕ} (hx3 : x 3 = 1)
      (h6 : (ktmPhase2Flow M).Eval lo hi (some (.inl (q, ⟨6, by decide⟩))) x pos xFin posFin t6) :
      ∃ t' ≤ t6 + 6,
        (ktmPhase2Flow M).Eval lo hi (some (.inl (q, ⟨0, by decide⟩))) x pos xFin posFin t' := by
    by_cases hbc : bo.branchCond (1 : K) 0
    · have hnot01 : ¬ bo.branchCond (0 : K) 1 := fun h01 =>
        one_ne_zero ((bo.eq_iff_branchCond_and 1 0).mpr ⟨hbc, h01⟩)
      refine ⟨t6 + 6, by omega, ?_⟩
      refine .step (fun c hc => by
        simp only [stateCoords_match, ktmPhase2Flow, BSSCompOp.coords_add, Finset.mem_insert,
          Finset.mem_singleton] at hc; rcases hc with rfl | rfl | rfl <;> omega) ?_
      simp only [stepState_match, ktmPhase2Flow, BSSCompOp.apply_add]
      refine .step (fun c hc => by
        simp only [stateCoords_match, Finset.mem_insert,
          Finset.mem_singleton] at hc; rcases hc with rfl | rfl <;> omega) ?_
      have hc1 : bo.branchCond (tapeSet x 1 (x 3 + x 1) 1) (tapeSet x 1 (x 3 + x 1) 2) := by
        simp [tapeSet_apply, hx3, hx1, hx2, hbc]
      simp only [stepState_match, hc1, ↓reduceIte]
      refine .step (fun c hc => by
        simp only [stateCoords_match, BSSCompOp.coords_const,
          Finset.mem_singleton] at hc; subst hc; omega) ?_
      simp only [stepState_match, BSSCompOp.apply_const, hclr1]
      refine .step (fun c hc => by
        simp only [stateCoords_match, BSSCompOp.coords_add, Finset.mem_insert,
          Finset.mem_singleton] at hc; rcases hc with rfl | rfl | rfl <;> omega) ?_
      simp only [stepState_match, BSSCompOp.apply_add]
      refine .step (fun c hc => by
        simp only [stateCoords_match, Finset.mem_insert,
          Finset.mem_singleton] at hc; rcases hc with rfl | rfl <;> omega) ?_
      have hc2 : ¬ bo.branchCond (tapeSet x 2 (x 3 + x 2) 1) (tapeSet x 2 (x 3 + x 2) 2) := by
        simp [tapeSet_apply, hx3, hx1, hx2, hnot01]
      simp only [stepState_match, hc2, ↓reduceIte]
      refine .step (fun c hc => by
        simp only [stateCoords_match, BSSCompOp.coords_const,
          Finset.mem_singleton] at hc; subst hc; omega) ?_
      simp only [stepState_match, BSSCompOp.apply_const, hclr2]
      exact h6
    · refine ⟨t6 + 3, by omega, ?_⟩
      refine .step (fun c hc => by
        simp only [stateCoords_match, ktmPhase2Flow, BSSCompOp.coords_add, Finset.mem_insert,
          Finset.mem_singleton] at hc; rcases hc with rfl | rfl | rfl <;> omega) ?_
      simp only [stepState_match, ktmPhase2Flow, BSSCompOp.apply_add]
      refine .step (fun c hc => by
        simp only [stateCoords_match, Finset.mem_insert,
          Finset.mem_singleton] at hc; rcases hc with rfl | rfl <;> omega) ?_
      have hc1 : ¬ bo.branchCond (tapeSet x 1 (x 3 + x 1) 1) (tapeSet x 1 (x 3 + x 1) 2) := by
        simp [tapeSet_apply, hx3, hx1, hx2, hbc]
      simp only [stepState_match, hc1, ↓reduceIte]
      refine .step (fun c hc => by
        simp only [stateCoords_match, BSSCompOp.coords_const,
          Finset.mem_singleton] at hc; subst hc; omega) ?_
      simp only [stepState_match, BSSCompOp.apply_const, hclr1]
      exact h6
  rcases hcell : cfg.tape 1 with g | a
  · rw [hcell] at hsym htag0 htag1
    subst hsym
    by_cases hgb : g = M.blank
    · subst hgb
      simp only [↓reduceIte] at htag0
      refine ⟨t + 6, by omega, ?_⟩
      refine .step (fun c hc => by
        simp only [stateCoords_match, ktmPhase2Flow, BSSCompOp.coords_add, Finset.mem_insert,
          Finset.mem_singleton] at hc; rcases hc with rfl | rfl | rfl <;> omega) ?_
      simp only [stepState_match, ktmPhase2Flow, BSSCompOp.apply_add]
      refine .step (fun c hc => by
        simp only [stateCoords_match, Finset.mem_insert,
          Finset.mem_singleton] at hc; rcases hc with rfl | rfl <;> omega) ?_
      have hc1 : bo.branchCond (tapeSet x 1 (x 3 + x 1) 1) (tapeSet x 1 (x 3 + x 1) 2) := by
        simp [tapeSet_apply, htag0, hx1, hx2, hbc00]
      simp only [stepState_match, hc1, ↓reduceIte]
      refine .step (fun c hc => by
        simp only [stateCoords_match, BSSCompOp.coords_const,
          Finset.mem_singleton] at hc; subst hc; omega) ?_
      simp only [stepState_match, BSSCompOp.apply_const, hclr1]
      refine .step (fun c hc => by
        simp only [stateCoords_match, BSSCompOp.coords_add, Finset.mem_insert,
          Finset.mem_singleton] at hc; rcases hc with rfl | rfl | rfl <;> omega) ?_
      simp only [stepState_match, BSSCompOp.apply_add]
      refine .step (fun c hc => by
        simp only [stateCoords_match, Finset.mem_insert,
          Finset.mem_singleton] at hc; rcases hc with rfl | rfl <;> omega) ?_
      have hc2 : bo.branchCond (tapeSet x 2 (x 3 + x 2) 1) (tapeSet x 2 (x 3 + x 2) 2) := by
        simp [tapeSet_apply, htag0, hx1, hx2, hbc00]
      simp only [stepState_match, hc2, ↓reduceIte]
      refine .step (fun c hc => by
        simp only [stateCoords_match, BSSCompOp.coords_const,
          Finset.mem_singleton] at hc; subst hc; omega) ?_
      simp only [stepState_match, BSSCompOp.apply_const, hclr2]
      exact hcont
    · simp only [hgb, ↓reduceIte] at htag0
      have hsymVec : ∀ k : Fin (Fintype.card M.Γ),
          x (symOff k.val) = if k = Fintype.equivFin M.Γ g then 1 else 0 := fun k => by
        have hk := k.isLt
        have h1 := simTape_cell1 M hx (o := 6 + k.val) (by omega) (by omega)
        rw [symOff_eq, h1, blockCellVal_sym M cfg 1 (by omega) (by omega)]
        simp only [hcell]
        have hsub : 6 + k.val - 6 = k.val := by omega
        rw [hsub]
        by_cases hk' : k = Fintype.equivFin M.Γ g
        · subst hk'; simp [hgb]
        · have hne : (Fintype.equivFin M.Γ g).val ≠ k.val := fun h => hk' (Fin.ext h.symm)
          simp [hk', hne]
      obtain ⟨tScan, htScan, hScan⟩ := eval_scanSym M q g hgb hx1 hx2 hsymVec hlo hhi hcont 0
        (Nat.zero_le _)
      have h6 : (ktmPhase2Flow M).Eval lo hi (some (.inl (q, ⟨6, by decide⟩))) x pos xFin posFin
          (tScan + 6) := by
        refine .step (fun c hc => by
          simp only [stateCoords_match, ktmPhase2Flow, BSSCompOp.coords_add, Finset.mem_insert,
            Finset.mem_singleton] at hc; rcases hc with rfl | rfl | rfl <;> omega) ?_
        simp only [stepState_match, ktmPhase2Flow, BSSCompOp.apply_add]
        refine .step (fun c hc => by
          simp only [stateCoords_match, Finset.mem_insert,
            Finset.mem_singleton] at hc; rcases hc with rfl | rfl <;> omega) ?_
        have hc1 : bo.branchCond (tapeSet x 1 (x 4 + x 1) 1) (tapeSet x 1 (x 4 + x 1) 2) := by
          simp [tapeSet_apply, htag1, hx1, hx2, hbc00]
        simp only [stepState_match, hc1, ↓reduceIte]
        refine .step (fun c hc => by
          simp only [stateCoords_match, BSSCompOp.coords_const,
            Finset.mem_singleton] at hc; subst hc; omega) ?_
        simp only [stepState_match, BSSCompOp.apply_const, hclr1]
        refine .step (fun c hc => by
          simp only [stateCoords_match, BSSCompOp.coords_add, Finset.mem_insert,
            Finset.mem_singleton] at hc; rcases hc with rfl | rfl | rfl <;> omega) ?_
        simp only [stepState_match, BSSCompOp.apply_add]
        refine .step (fun c hc => by
          simp only [stateCoords_match, Finset.mem_insert,
            Finset.mem_singleton] at hc; rcases hc with rfl | rfl <;> omega) ?_
        have hc2 : bo.branchCond (tapeSet x 2 (x 4 + x 2) 1) (tapeSet x 2 (x 4 + x 2) 2) := by
          simp [tapeSet_apply, htag1, hx1, hx2, hbc00]
        simp only [stepState_match, hc2, ↓reduceIte]
        refine .step (fun c hc => by
          simp only [stateCoords_match, BSSCompOp.coords_const,
            Finset.mem_singleton] at hc; subst hc; omega) ?_
        simp only [stepState_match, BSSCompOp.apply_const, hclr2]
        exact hScan
      obtain ⟨t', ht', hRun⟩ := fromTag0One htag0 h6
      have hgLt := (Fintype.equivFin M.Γ g).isLt
      exact ⟨t', by omega, hRun⟩
  · rw [hcell] at hsym htag0 htag1
    obtain ⟨b, rfl, hb⟩ := hsym
    have hx5 : x 5 = a := by
      have h := simTape_cell1 M hx (o := 5) (by omega) (by omega)
      change x ((5 : ℕ) : ℤ) = _; rw [h, blockCellVal_five, hcell]
    have hxr : x (regOff M (Fintype.equivFin M.R (M.branchPred q).2).val) =
        cfg.regs (M.branchPred q).2 := simTape_reg1 M hx (M.branchPred q).2
    obtain ⟨tRel, htRel, hRel⟩ := eval_checkRel M q hx1 hx2 hlo hhi b
      (by rw [hx5, hxr]; exact hb) hcont
    have h6 : ∃ t6 ≤ tRel + 6,
        (ktmPhase2Flow M).Eval lo hi (some (.inl (q, ⟨6, by decide⟩))) x pos xFin posFin t6 := by
      by_cases hbc : bo.branchCond (1 : K) 0
      · have hnot01 : ¬ bo.branchCond (0 : K) 1 := fun h01 =>
          one_ne_zero ((bo.eq_iff_branchCond_and 1 0).mpr ⟨hbc, h01⟩)
        refine ⟨tRel + 6, by omega, ?_⟩
        refine .step (fun c hc => by
          simp only [stateCoords_match, ktmPhase2Flow, BSSCompOp.coords_add, Finset.mem_insert,
            Finset.mem_singleton] at hc; rcases hc with rfl | rfl | rfl <;> omega) ?_
        simp only [stepState_match, ktmPhase2Flow, BSSCompOp.apply_add]
        refine .step (fun c hc => by
          simp only [stateCoords_match, Finset.mem_insert,
            Finset.mem_singleton] at hc; rcases hc with rfl | rfl <;> omega) ?_
        have hc1 : bo.branchCond (tapeSet x 1 (x 4 + x 1) 1) (tapeSet x 1 (x 4 + x 1) 2) := by
          simp [tapeSet_apply, htag1, hx1, hx2, hbc]
        simp only [stepState_match, hc1, ↓reduceIte]
        refine .step (fun c hc => by
          simp only [stateCoords_match, BSSCompOp.coords_const,
            Finset.mem_singleton] at hc; subst hc; omega) ?_
        simp only [stepState_match, BSSCompOp.apply_const, hclr1]
        refine .step (fun c hc => by
          simp only [stateCoords_match, BSSCompOp.coords_add, Finset.mem_insert,
            Finset.mem_singleton] at hc; rcases hc with rfl | rfl | rfl <;> omega) ?_
        simp only [stepState_match, BSSCompOp.apply_add]
        refine .step (fun c hc => by
          simp only [stateCoords_match, Finset.mem_insert,
            Finset.mem_singleton] at hc; rcases hc with rfl | rfl <;> omega) ?_
        have hc2 : ¬ bo.branchCond (tapeSet x 2 (x 4 + x 2) 1) (tapeSet x 2 (x 4 + x 2) 2) := by
          simp [tapeSet_apply, htag1, hx1, hx2, hnot01]
        simp only [stepState_match, hc2, ↓reduceIte]
        refine .step (fun c hc => by
          simp only [stateCoords_match, BSSCompOp.coords_const,
            Finset.mem_singleton] at hc; subst hc; omega) ?_
        simp only [stepState_match, BSSCompOp.apply_const, hclr2]
        exact hRel
      · refine ⟨tRel + 3, by omega, ?_⟩
        refine .step (fun c hc => by
          simp only [stateCoords_match, ktmPhase2Flow, BSSCompOp.coords_add, Finset.mem_insert,
            Finset.mem_singleton] at hc; rcases hc with rfl | rfl | rfl <;> omega) ?_
        simp only [stepState_match, ktmPhase2Flow, BSSCompOp.apply_add]
        refine .step (fun c hc => by
          simp only [stateCoords_match, Finset.mem_insert,
            Finset.mem_singleton] at hc; rcases hc with rfl | rfl <;> omega) ?_
        have hc1 : ¬ bo.branchCond (tapeSet x 1 (x 4 + x 1) 1) (tapeSet x 1 (x 4 + x 1) 2) := by
          simp [tapeSet_apply, htag1, hx1, hx2, hbc]
        simp only [stepState_match, hc1, ↓reduceIte]
        refine .step (fun c hc => by
          simp only [stateCoords_match, BSSCompOp.coords_const,
            Finset.mem_singleton] at hc; subst hc; omega) ?_
        simp only [stepState_match, BSSCompOp.apply_const, hclr1]
        exact hRel
    obtain ⟨t6, ht6, h6Run⟩ := h6
    obtain ⟨t', ht', hRun⟩ := fromTag0One htag0 h6Run
    exact ⟨t', by omega, hRun⟩

private theorem eval_ktmPhase2Flow [Nontrivial K] (M : KTuringMachine K bo)
    {loK hiK : ℤ} :
    ∀ (t : ℕ) (cfg : M.Config) (p : ℤ) (x : Tape K),
      SimTape M cfg x →
      M.traceCells t cfg p ⊆ Finset.Icc loK hiK →
      (M.run t cfg).state = none →
      ∀ q : M.Q, cfg.state = some q →
        ∃ (t' : ℕ) (x' : Tape K),
          t' ≤ t * phase2StepBound M ∧
          (ktmPhase2Flow M).Eval ((simBlockWidth M : ℤ) * (loK - 1)) ((simBlockWidth M : ℤ) * hiK)
            (some (.inl (q, ⟨0, by decide⟩))) x ((simBlockWidth M : ℤ) * p)
            x' ((simBlockWidth M : ℤ) * M.tracePos t cfg p) t' ∧
          SimTape M (M.run t cfg) x' := by
  classical
  have hBge := simBlockWidth_ge M
  intro t
  induction t with
  | zero =>
    intro cfg _ _ _ _ hhalt q hq
    simp [hq] at hhalt
  | succ t ih =>
    intro cfg p x hx hsub hhalt q hq
    have hpMem : p + 1 ∈ Finset.Icc loK hiK :=
      hsub (by rw [KTuringMachine.traceCells_succ]; exact Finset.mem_insert_self _ _)
    simp only [Finset.mem_Icc] at hpMem
    have hsub' : M.traceCells t (M.step cfg) (p + M.stepDelta cfg) ⊆ Finset.Icc loK hiK :=
      fun z hz => hsub (by rw [KTuringMachine.traceCells_succ]; exact Finset.mem_insert_of_mem hz)
    have hpNextMem : p + M.stepDelta cfg + 1 ∈ Finset.Icc loK hiK :=
      hsub' (M.start_mem_traceCells t (M.step cfg) (p + M.stepDelta cfg))
    simp only [Finset.mem_Icc] at hpNextMem
    have hBgeZ : (20 : ℤ) ≤ (simBlockWidth M : ℤ) := by exact_mod_cast hBge
    set sym : M.Γ ⊕ Bool :=
      match cfg.tape 1 with
      | .inl g => .inl g
      | .inr a => .inr (decide (bo.evalRel (M.branchPred q).1.toRelOp a
          (cfg.regs (M.branchPred q).2)))
    have hsymSpec : match cfg.tape 1 with
        | .inl g => sym = .inl g
        | .inr a => ∃ b : Bool, sym = .inr b ∧
            (b = true ↔ bo.evalRel (M.branchPred q).1.toRelOp a
              (cfg.regs (M.branchPred q).2)) := by
      rcases hcell : cfg.tape 1 with g | a
      · simp [sym, hcell]
      · refine ⟨decide (bo.evalRel (M.branchPred q).1.toRelOp a
          (cfg.regs (M.branchPred q).2)), by simp [sym, hcell], decide_eq_true_iff⟩
    rcases heff : effTrans M q sym with _ | ⟨q', wr, regSet, sh⟩
    · have hstepHalt : M.step cfg = { cfg with state := none } ∧ M.stepDelta cfg = 0 := by
        rcases hcell : cfg.tape 1 with g | a
        · have hsymEq : sym = .inl g := by simp [sym, hcell]
          rw [hsymEq, effTrans_inl] at heff
          rw [M.step_some_inl cfg hq hcell, M.stepDelta_some_inl cfg hq hcell]
          rcases hδ : M.delta q (.inl g) with _ | ⟨q₁, wr₁, rs₁, sh₁⟩
          · exact ⟨rfl, rfl⟩
          · simp only [hδ] at heff ⊢
            split_ifs at heff ⊢ with hrs
            · exact ⟨rfl, rfl⟩
            · cases wr₁ <;> simp at heff ⊢
        · have hsymEq : sym = .inr (decide (bo.evalRel (M.branchPred q).1.toRelOp a
              (cfg.regs (M.branchPred q).2))) := by simp [sym, hcell]
          rw [hsymEq, effTrans_inr] at heff
          rw [M.step_some_inr cfg hq hcell, M.stepDelta_some_inr cfg hq hcell]
          simp [heff]
      have hrunEq : M.run (t + 1) cfg = { cfg with state := none } := by
        rw [KTuringMachine.run_succ, hstepHalt.1, KTuringMachine.run_halted]
      have hposEq : M.tracePos (t + 1) cfg p = p := by
        rw [KTuringMachine.tracePos_succ, hstepHalt.1, hstepHalt.2, add_zero]
        have hhaltPos : ∀ m : ℕ, M.tracePos m { cfg with state := none } p = p := fun m => by
          induction m with
          | zero => exact M.tracePos_zero _ p
          | succ k ihk =>
            rw [KTuringMachine.tracePos_succ, KTuringMachine.step_halted,
              KTuringMachine.stepDelta_halted, add_zero]
            exact ihk
        exact hhaltPos t
      have hexecNone : execTarget M q sym = none := by simp [execTarget, heff]
      have hloD : (simBlockWidth M : ℤ) * (loK - 1) ≤ (simBlockWidth M : ℤ) * p + 1 := by nlinarith
      have hhiD : (simBlockWidth M : ℤ) * p + (simBlockWidth M : ℤ) ≤
          (simBlockWidth M : ℤ) * hiK := by nlinarith
      obtain ⟨tD, htD, hD⟩ := eval_dispatch M q cfg x hx hloD hhiD sym hsymSpec
        (by rw [hexecNone]; exact .exit x ((simBlockWidth M : ℤ) * p))
      refine ⟨tD, x, ?_, ?_, ?_⟩
      · have hmul : phase2StepBound M ≤ (t + 1) * phase2StepBound M :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos t)
        have hstepB : tD ≤ phase2StepBound M := by unfold phase2StepBound; omega
        exact hstepB.trans hmul
      · rw [hposEq]; exact hD
      · rw [hrunEq]; exact hx
    · have hstepTrans :
          M.step cfg =
            { state := some q'
              regs := ktmNextRegs M cfg regSet
              tape := sh.apply (Function.update cfg.tape 1 (ktmNextCell M cfg wr)) } ∧
          M.stepDelta cfg = sh.delta ∧
          (match (generalizing := false) sym with
           | .inl g => cfg.tape 1 = .inl g ∧ regSet = ∅ ∧ ∀ op r, wr ≠ .arith op r
           | .inr _ => ∃ a : K, cfg.tape 1 = .inr a) := by
        obtain ⟨g, hcell⟩ | ⟨a, hcell⟩ :
            (∃ g, cfg.tape 1 = .inl g) ∨ (∃ a, cfg.tape 1 = .inr a) := by
          cases cfg.tape 1 <;> simp
        · have hsymEq : sym = .inl g := by simp [sym, hcell]
          rw [hsymEq, effTrans_inl] at heff
          rw [M.step_some_inl cfg hq hcell, M.stepDelta_some_inl cfg hq hcell]
          rcases hδ : M.delta q (.inl g) with _ | ⟨q₁, wr₁, rs₁, sh₁⟩
          · rw [hδ] at heff; simp at heff
          · rw [hδ] at heff
            dsimp only at heff ⊢
            by_cases hrs : rs₁ = ∅
            · simp only [hrs, ↓reduceIte, ne_eq, not_true_eq_false] at heff ⊢
              cases wr₁ with
              | arith _ _ => simp at heff
              | sym g' =>
                simp only [Option.some.injEq, Prod.mk.injEq] at heff
                rcases heff with ⟨rfl, rfl, rfl, rfl⟩
                refine ⟨by simp [ktmNextRegs_inl M cfg _ hcell], rfl, ?_⟩
                rw [hsymEq]; exact ⟨hcell, rfl, fun _ _ h => by cases h⟩
              | val c =>
                simp only [Option.some.injEq, Prod.mk.injEq] at heff
                rcases heff with ⟨rfl, rfl, rfl, rfl⟩
                refine ⟨by simp [ktmNextRegs_inl M cfg _ hcell], rfl, ?_⟩
                rw [hsymEq]; exact ⟨hcell, rfl, fun _ _ h => by cases h⟩
              | keep =>
                simp only [Option.some.injEq, Prod.mk.injEq] at heff
                rcases heff with ⟨rfl, rfl, rfl, rfl⟩
                refine ⟨?_, rfl, ?_⟩
                · have hupd : Function.update cfg.tape 1 (.inl g) = cfg.tape := by
                    funext i; by_cases hi : i = 1
                    · subst hi; simp [hcell]
                    · simp [hi]
                  simp [ktmNextRegs_inl M cfg _ hcell, hcell, hupd]
                · rw [hsymEq]; exact ⟨hcell, rfl, fun _ _ h => by cases h⟩
            · simp [hrs] at heff
        · have hsymEq : sym = .inr (decide (bo.evalRel (M.branchPred q).1.toRelOp a
              (cfg.regs (M.branchPred q).2))) := by simp [sym, hcell]
          rw [hsymEq, effTrans_inr] at heff
          rw [M.step_some_inr cfg hq hcell, M.stepDelta_some_inr cfg hq hcell]
          dsimp only
          rw [heff]
          refine ⟨?_, rfl, ?_⟩
          · have hregEq : ktmNextRegs M cfg regSet =
                fun r => if r ∈ regSet then a else cfg.regs r := by
              rw [ktmNextRegs_inr M cfg regSet hcell]
              funext r; by_cases hr : r ∈ regSet <;> simp [hr]
            rw [hregEq]
            cases wr with
            | sym g' => simp
            | val c => simp
            | keep => simp [hcell]
            | arith aop rArg => simp [ktmNextCell_arith_inr M cfg aop rArg hcell]
          · rw [hsymEq]; exact ⟨a, hcell⟩
      set x1 := shiftBy (sh.delta * (simBlockWidth M : ℤ))
        (foldCompOps (transOps M sym wr regSet sh) x)
      have hx1 : SimTape M (M.step cfg) x1 := by
        rw [hstepTrans.1]
        exact simTape_after_transOps M hx hstepTrans.2.2
      rw [KTuringMachine.run_succ] at hhalt
      obtain ⟨tRec, x', htRec, hRec, hx'⟩ := ih (M.step cfg) (p + M.stepDelta cfg) x1 hx1 hsub'
        hhalt q' (by rw [hstepTrans.1])
      have hpos1 : (simBlockWidth M : ℤ) * (p + M.stepDelta cfg) =
          (simBlockWidth M : ℤ) * p + sh.delta * (simBlockWidth M : ℤ) := by
        rw [hstepTrans.2.1]; ring
      rw [hpos1] at hRec
      have hloE : (simBlockWidth M : ℤ) * (loK - 1) ≤ (simBlockWidth M : ℤ) * p +
          transBandLo M sh - 1 := by
        cases sh with
        | stay => simp only [transBandLo_stay]; nlinarith
        | left => simp only [transBandLo_left]; nlinarith
        | right =>
          simp only [transBandLo_right]
          have : M.stepDelta cfg = -1 := by rw [hstepTrans.2.1]; rfl
          nlinarith
      have hhiE : (simBlockWidth M : ℤ) * p + transBandHi M sh ≤
          (simBlockWidth M : ℤ) * hiK := by
        cases sh with
        | stay => simp only [transBandHi_stay]; nlinarith
        | right => simp only [transBandHi_right]; nlinarith
        | left =>
          simp only [transBandHi_left]
          have : M.stepDelta cfg = 1 := by rw [hstepTrans.2.1]; rfl
          nlinarith
      obtain ⟨tE, htE, hE⟩ := eval_execTarget M q sym heff hloE hhiE hRec
      have hloD : (simBlockWidth M : ℤ) * (loK - 1) ≤ (simBlockWidth M : ℤ) * p + 1 := by nlinarith
      have hhiD : (simBlockWidth M : ℤ) * p + (simBlockWidth M : ℤ) ≤
          (simBlockWidth M : ℤ) * hiK := by nlinarith
      obtain ⟨tD, htD, hD⟩ := eval_dispatch M q cfg x hx hloD hhiD sym hsymSpec hE
      refine ⟨tD, x', ?_, ?_, ?_⟩
      · have hmul : (t + 1) * phase2StepBound M = t * phase2StepBound M + phase2StepBound M := by
          ring
        have hstepB : 22 + 5 * Fintype.card M.Γ + maxTransOpsLen M + simBlockWidth M ≤
            phase2StepBound M := by unfold phase2StepBound; omega
        rw [hmul]; omega
      · rw [KTuringMachine.tracePos_succ]; exact hD
      · rw [KTuringMachine.run_succ]; exact hx'


/-- Phase 2 simulation theorem: starting from `SimTape M (M.initConfig xs)` at `pos = 0`,
`ktmPhase2Flow M` simulates any halting `t`-step run of `M` in `O(t + 1)` steps within the
block-scaled band `[B * (loK - 1), B * hiK]` corresponding to `M.traceCells t (M.initConfig xs) 0`.
-/
theorem runsTo_ktmPhase2Flow [Nontrivial K]
    (M : KTuringMachine K bo) (xs : List K) {t : ℕ} {loK hiK : ℤ} {x : Tape K}
    (hx : SimTape M (M.initConfig xs) x)
    (hsub : M.traceCells t (M.initConfig xs) 0 ⊆ Finset.Icc loK hiK)
    (hhalt : (M.run t (M.initConfig xs)).state = none) :
    ∃ (t' : ℕ) (x' : Tape K),
      t' ≤ t * phase2StepBound M ∧
      (ktmPhase2Flow M).RunsTo x x' 0 ((simBlockWidth M : ℤ) * M.tracePos t (M.initConfig xs) 0)
        ((simBlockWidth M : ℤ) * (loK - 1)) ((simBlockWidth M : ℤ) * hiK) t' ∧
      SimTape M (M.run t (M.initConfig xs)) x' := by
  obtain ⟨t', x', ht', hEval, hx'⟩ :=
    eval_ktmPhase2Flow M t (M.initConfig xs) 0 x hx hsub hhalt M.q₀ rfl
  refine ⟨t', x', ht', ?_, hx'⟩
  simpa [BSSFlow.runsTo_iff, ktmPhase2Flow] using hEval

end Phase2Flow

end Papers.arxiv_2502_12939

end
