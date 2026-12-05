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

public import Papers.arxiv_2502_12939.KTMFlow
public import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith

/-!
# Transparent Compositional `KTMFlow` Programs & Alphabet/Register Lifting (`KTMProg`)

This module provides:

1. `KTMFlow.embedAlphaReg`: injects any `KTMFlow` over `(Γ₁, blank₁, R₁)` into a larger alphabet
   and register set `(Γ₂, blank₂, R₂)` while preserving all tape cells outside `[lo, hi]` and all
   registers outside the image of `fR`.
2. `KTMProg`: a transparent bundled `KTMFlow` wrapper (`@[expose] def Runs := P.flow.CleanRunsTo`)
   with direct `ofKTMFlow` embedding plus `nop`, `seq`, `move`, `writeSym`, `writeConst`,
   `loadReg`, `arithK`, `restoreFromReg`, `scanRight`, `scanLeft`, `iteCell`, `iteK`, `whileCell`,
   and `embedAlphaReg`.
-/

public section

namespace Papers.arxiv_2502_12939

universe u

/-! ### Part 1: Alphabet & Register Embedding for `KTMFlow` -/

section EmbedAlphaReg

variable {K : Type u} [Semiring K] {bo : BranchOrder K}
variable {Γ₁ Γ₂ : Type} [Fintype Γ₁] [DecidableEq Γ₁] [Fintype Γ₂] [DecidableEq Γ₂]
variable {blank₁ : Γ₁} {blank₂ : Γ₂}
variable {R₁ R₂ : Type} [Fintype R₁] [DecidableEq R₁] [Fintype R₂] [DecidableEq R₂]

private def mapWrite (fΓ : Γ₁ → Γ₂) (fR : R₁ → R₂) : KTMWrite Γ₁ K R₁ → KTMWrite Γ₂ K R₂
  | .sym g => .sym (fΓ g)
  | .val c => .val c
  | .keep => .keep
  | .arith op r => .arith op (fR r)

/-- Lift a `KTMFlow` over `(Γ₁, blank₁, R₁)` into `(Γ₂, blank₂, R₂)` along injections `fΓ`, `fR`
with partial inverse `gΓ`. -/
def KTMFlow.embedAlphaReg {S : Type} [Fintype S] [DecidableEq S]
    (fΓ : Γ₁ → Γ₂) (gΓ : Γ₂ → Option Γ₁) (fR : R₁ → R₂)
    (F : KTMFlow K bo Γ₁ blank₁ R₁ S) : KTMFlow K bo Γ₂ blank₂ R₂ S where
  entry := F.entry
  branchPred s := ((F.branchPred s).1, fR (F.branchPred s).2)
  branchPred_allowed s := F.branchPred_allowed s
  delta s sym :=
    match sym with
    | .inl g₂ =>
      match gΓ g₂ with
      | none => none
      | some g₁ => (F.delta s (.inl g₁)).map fun t =>
          (t.1, mapWrite fΓ fR t.2.1, t.2.2.1.image fR, t.2.2.2)
    | .inr b =>
      (F.delta s (.inr b)).map fun t =>
        (t.1, mapWrite fΓ fR t.2.1, t.2.2.1.image fR, t.2.2.2)

private theorem cleanEval_embedAlphaReg {S : Type} [Fintype S] [DecidableEq S]
    (fΓ : Γ₁ → Γ₂) (gΓ : Γ₂ → Option Γ₁) (fR : R₁ → R₂)
    (hgΓ : ∀ g : Γ₁, gΓ (fΓ g) = some g) (hfR : Function.Injective fR)
    (F : KTMFlow K bo Γ₁ blank₁ R₁ S)
    {lo hi : ℤ} {s : Option S} {regs₁ regs₁' : R₁ → K}
    {T₁ T₁' : ℤ → Γ₁ ⊕ K} {h hFin : ℤ} {t : ℕ}
    (he : F.CleanEval lo hi s regs₁ T₁ h regs₁' T₁' hFin t)
    (regs₂ : R₂ → K) (T₂ : ℤ → Γ₂ ⊕ K)
    (hregs : ∀ r : R₁, regs₂ (fR r) = regs₁ r)
    (hT : ∀ i : ℤ, lo ≤ i → i ≤ hi → T₂ i = (T₁ i).map fΓ id) :
    ∃ (regs₂' : R₂ → K) (T₂' : ℤ → Γ₂ ⊕ K),
      (F.embedAlphaReg (blank₂ := blank₂) fΓ gΓ fR).CleanEval lo hi s regs₂ T₂ h
        regs₂' T₂' hFin t ∧
      (∀ r : R₁, regs₂' (fR r) = regs₁' r) ∧
      (∀ r₂ : R₂, (∀ r₁ : R₁, fR r₁ ≠ r₂) → regs₂' r₂ = regs₂ r₂) ∧
      (∀ i : ℤ, lo ≤ i → i ≤ hi → T₂' i = (T₁' i).map fΓ id) ∧
      (∀ i : ℤ, i < lo ∨ hi < i → T₂' i = T₂ i) := by
  classical
  induction he generalizing regs₂ T₂ with
  | exit regs₁ T₁ h h1 h2 =>
    exact ⟨regs₂, T₂, .exit regs₂ T₂ h h1 h2, hregs, fun _ _ => rfl, hT, fun _ _ => rfl⟩
  | @step s regs₁ regs₁' T₁ T₁' h hFin t h1 h2 hc _ ih =>
    let F₂ := F.embedAlphaReg (blank₂ := blank₂) fΓ gΓ fR
    rcases hcell₁ : T₁ h with g₁ | a
    · have hcell₂ : T₂ h = .inl (fΓ g₁) := by rw [hT h h1 h2, hcell₁]; rfl
      obtain ⟨ns, wr, rs, sh, hd, hrs, hwr⟩ := (KTMFlow.cleanExitStep_inl_iff hcell₁).mp hc
      subst hrs
      have hd₂ : F₂.delta s (.inl (fΓ g₁)) = some (ns, mapWrite fΓ fR wr, ∅, sh) := by
        simp [F₂, KTMFlow.embedAlphaReg, hgΓ, hd]
      have hwr₂ : ∀ aop r, mapWrite fΓ fR wr ≠ .arith aop r := by
        cases wr with
        | arith aop r => exact False.elim (hwr aop r rfl)
        | _ => intro _ _; simp [mapWrite]
      have hc₂ : F₂.CleanExitStep s regs₂ T₂ h :=
        (KTMFlow.cleanExitStep_inl_iff hcell₂).mpr ⟨ns, mapWrite fΓ fR wr, ∅, sh, hd₂, rfl, hwr₂⟩
      rw [KTMFlow.stepAbs_inl hcell₁ hd hwr] at ih
      have hTnext : ∀ i : ℤ, lo ≤ i → i ≤ hi →
          KTMFlow.writeSymTape (mapWrite fΓ fR wr) T₂ h i =
            (KTMFlow.writeSymTape wr T₁ h i).map fΓ id := by
        intro i hi1 hi2
        cases wr with
        | arith aop r => exact False.elim (hwr aop r rfl)
        | keep => exact hT i hi1 hi2
        | sym g' =>
          simp only [mapWrite, KTMFlow.writeSymTape_eq]
          by_cases hi : i = h
          · subst hi; simp
          · rw [Function.update_of_ne hi, Function.update_of_ne hi]; exact hT i hi1 hi2
        | val c =>
          simp only [mapWrite, KTMFlow.writeSymTape_eq]
          by_cases hi : i = h
          · subst hi; simp
          · rw [Function.update_of_ne hi, Function.update_of_ne hi]; exact hT i hi1 hi2
      have hTout : ∀ i : ℤ, i < lo ∨ hi < i →
          KTMFlow.writeSymTape (mapWrite fΓ fR wr) T₂ h i = T₂ i := by
        intro i hi
        have hne : i ≠ h := by omega
        cases wr with
        | arith aop r => exact False.elim (hwr aop r rfl)
        | keep => rfl
        | sym g' => simp [mapWrite, hne]
        | val c => simp [mapWrite, hne]
      obtain ⟨r₂', T₂', hEv, hr1, hr2, hTi, hTo⟩ := ih regs₂
        (KTMFlow.writeSymTape (mapWrite fΓ fR wr) T₂ h) hregs hTnext
      refine ⟨r₂', T₂', .step h1 h2 hc₂ ?_, hr1, hr2, hTi,
        fun i hi => (hTo i hi).trans (hTout i hi)⟩
      rw [KTMFlow.stepAbs_inl hcell₂ hd₂ hwr₂]
      exact hEv
    · have hcell₂ : T₂ h = .inr a := by rw [hT h h1 h2, hcell₁]; rfl
      have hc₀ := (KTMFlow.cleanExitStep_inr_iff hcell₁).mp hc
      have hc₂ : F₂.CleanExitStep s regs₂ T₂ h :=
        (KTMFlow.cleanExitStep_inr_iff hcell₂).mpr fun b hb => by
          have hb₁ : b = true ↔ bo.evalRel (F.branchPred s).1.toRelOp a
              (regs₁ (F.branchPred s).2) := by
            simpa [F₂, KTMFlow.embedAlphaReg, hregs] using hb
          obtain ⟨ns, wr, rs, sh, hd⟩ := hc₀ b hb₁
          exact ⟨ns, mapWrite fΓ fR wr, rs.image fR, sh, by simp [F₂, KTMFlow.embedAlphaReg, hd]⟩
      set b : Bool := decide (bo.evalRel (F.branchPred s).1.toRelOp a (regs₁ (F.branchPred s).2))
      have hb₁ : b = true ↔ bo.evalRel (F.branchPred s).1.toRelOp a (regs₁ (F.branchPred s).2) :=
        decide_eq_true_iff
      have hb₂ : b = true ↔ bo.evalRel (F₂.branchPred s).1.toRelOp a
          (regs₂ (F₂.branchPred s).2) := by
        simpa [F₂, KTMFlow.embedAlphaReg, hregs] using hb₁
      obtain ⟨ns, wr, rs, sh, hd⟩ := hc₀ b hb₁
      have hd₂ : F₂.delta s (.inr b) = some (ns, mapWrite fΓ fR wr, rs.image fR, sh) := by
        simp [F₂, KTMFlow.embedAlphaReg, hd]
      rw [KTMFlow.stepAbs_inr hcell₁ hb₁ hd] at ih
      let rNext₂ : R₂ → K := fun r => if r ∈ rs.image fR then a else regs₂ r
      let TNext₂ : ℤ → Γ₂ ⊕ K :=
        Function.update T₂ h (KTMFlow.writeKCell (mapWrite fΓ fR wr) regs₂ a)
      have hrNext : ∀ r : R₁, rNext₂ (fR r) = if r ∈ rs then a else regs₁ r := by
        intro r
        have hmem : fR r ∈ rs.image fR ↔ r ∈ rs :=
          ⟨fun h => by rcases Finset.mem_image.mp h with ⟨r', hr', heq⟩; exact hfR heq ▸ hr',
           fun h => Finset.mem_image_of_mem fR h⟩
        simp only [rNext₂, hmem, hregs r]
      have hrOut : ∀ r₂ : R₂, (∀ r₁ : R₁, fR r₁ ≠ r₂) → rNext₂ r₂ = regs₂ r₂ := by
        intro r₂ hno
        have hnot : r₂ ∉ rs.image fR := fun hm => by
          rcases Finset.mem_image.mp hm with ⟨r₁, _, heq⟩; exact hno r₁ heq
        simp only [rNext₂, hnot, ↓reduceIte]
      have hWCell : KTMFlow.writeKCell (mapWrite fΓ fR wr) regs₂ a =
          (KTMFlow.writeKCell wr regs₁ a).map fΓ id := by
        cases wr with
        | sym g' => rfl
        | val c => rfl
        | keep => rfl
        | arith op r => simp [mapWrite, hregs r]
      have hTnext : ∀ i : ℤ, lo ≤ i → i ≤ hi →
          TNext₂ i = (Function.update T₁ h (KTMFlow.writeKCell wr regs₁ a) i).map fΓ id := by
        intro i hi1 hi2
        by_cases hi : i = h
        · subst hi; simp [TNext₂, hWCell]
        · simp [TNext₂, Function.update_of_ne hi, hT i hi1 hi2]
      have hTout : ∀ i : ℤ, i < lo ∨ hi < i → TNext₂ i = T₂ i := by
        intro i hi; simp [TNext₂, Function.update_of_ne (by omega : i ≠ h)]
      obtain ⟨r₂', T₂', hEv, hr1, hr2, hTi, hTo⟩ := ih rNext₂ TNext₂ hrNext hTnext
      refine ⟨r₂', T₂', .step h1 h2 hc₂ ?_, hr1,
        fun r₂ hno => (hr2 r₂ hno).trans (hrOut r₂ hno), hTi,
        fun i hi => (hTo i hi).trans (hTout i hi)⟩
      rw [KTMFlow.stepAbs_inr hcell₂ hb₂ hd₂]
      exact hEv

/-- Execution theorem for `KTMFlow.embedAlphaReg`: preserves cells outside `[lo, hi]` and
registers outside `range fR`. -/
theorem KTMFlow.cleanRunsTo_embedAlphaReg {S : Type} [Fintype S] [DecidableEq S]
    (fΓ : Γ₁ → Γ₂) (gΓ : Γ₂ → Option Γ₁) (fR : R₁ → R₂)
    (hgΓ : ∀ g : Γ₁, gΓ (fΓ g) = some g) (hfR : Function.Injective fR)
    (F : KTMFlow K bo Γ₁ blank₁ R₁ S)
    {regs₁ regs₁' : R₁ → K} {T₁ T₁' : ℤ → Γ₁ ⊕ K} {h hFin lo hi : ℤ} {t : ℕ}
    (hrun : F.CleanRunsTo regs₁ T₁ h regs₁' T₁' hFin lo hi t)
    (regs₂ : R₂ → K) (T₂ : ℤ → Γ₂ ⊕ K)
    (hregs : ∀ r : R₁, regs₂ (fR r) = regs₁ r)
    (hT : ∀ i : ℤ, lo ≤ i → i ≤ hi → T₂ i = (T₁ i).map fΓ id) :
    ∃ (regs₂' : R₂ → K) (T₂' : ℤ → Γ₂ ⊕ K),
      (F.embedAlphaReg (blank₂ := blank₂) fΓ gΓ fR).CleanRunsTo regs₂ T₂ h regs₂' T₂' hFin lo hi t ∧
      (∀ r : R₁, regs₂' (fR r) = regs₁' r) ∧
      (∀ r₂ : R₂, (∀ r₁ : R₁, fR r₁ ≠ r₂) → regs₂' r₂ = regs₂ r₂) ∧
      (∀ i : ℤ, lo ≤ i → i ≤ hi → T₂' i = (T₁' i).map fΓ id) ∧
      (∀ i : ℤ, i < lo ∨ hi < i → T₂' i = T₂ i) := by
  obtain ⟨r₂', T₂', hEv, hr1, hr2, hTi, hTo⟩ :=
    cleanEval_embedAlphaReg (blank₂ := blank₂) fΓ gΓ fR hgΓ hfR F
      (KTMFlow.cleanRunsTo_iff.mp hrun) regs₂ T₂ hregs hT
  exact ⟨r₂', T₂', KTMFlow.cleanRunsTo_iff.mpr hEv, hr1, hr2, hTi, hTo⟩

end EmbedAlphaReg

/-! ### Part 2: Transparent Bundled `KTMFlow` Programs (`KTMProg`) -/

/-- Existentially bundled `KTMFlow` with exposed `Runs` relation so direct `KTMFlow` constructions
and high-level combinators compose seamlessly. -/
structure KTMProg (K : Type u) [Semiring K] (bo : BranchOrder K)
    (Γ : Type) [Fintype Γ] [DecidableEq Γ] (blank : Γ)
    (R : Type) [Fintype R] [DecidableEq R] where
  /-- Control state type. -/
  S : Type
  /-- Finiteness of control states. -/
  instFin : Fintype S
  /-- Decidable equality on control states. -/
  instDec : DecidableEq S
  /-- Underlying `KTMFlow`. -/
  flow : @KTMFlow K _ bo Γ _ _ blank R _ _ S instFin instDec

namespace KTMProg

variable {K : Type u} [Semiring K] {bo : BranchOrder K}
variable {Γ Γ₁ Γ₂ : Type} [Fintype Γ] [DecidableEq Γ] [Fintype Γ₁] [DecidableEq Γ₁]
variable [Fintype Γ₂] [DecidableEq Γ₂] {blank : Γ} {blank₁ : Γ₁} {blank₂ : Γ₂}
variable {R R₁ R₂ : Type} [Fintype R] [DecidableEq R] [Fintype R₁] [DecidableEq R₁]
variable [Fintype R₂] [DecidableEq R₂]

/-- Finiteness of the bundled control-state type of a `KTMProg`. -/
local instance instFintypeS (P : KTMProg K bo Γ blank R) : Fintype P.S := P.instFin
/-- Decidable equality on the bundled control-state type of a `KTMProg`. -/
local instance instDecS (P : KTMProg K bo Γ blank R) : DecidableEq P.S := P.instDec

/-- Clean execution of a bundled `KTMProg`. -/
@[expose] def Runs (P : KTMProg K bo Γ blank R) (regs : R → K) (T : ℤ → Γ ⊕ K) (h : ℤ)
    (regsFin : R → K) (TFin : ℤ → Γ ⊕ K) (hFin lo hi : ℤ) (t : ℕ) : Prop :=
  P.flow.CleanRunsTo regs T h regsFin TFin hFin lo hi t

/-- Wrap an explicit `KTMFlow` as a `KTMProg`. -/
@[expose] def ofKTMFlow {S : Type} [Fintype S] [DecidableEq S]
    (F : KTMFlow K bo Γ blank R S) : KTMProg K bo Γ blank R :=
  ⟨S, inferInstance, inferInstance, F⟩

theorem runs_ofKTMFlow {S : Type} [Fintype S] [DecidableEq S]
    {F : KTMFlow K bo Γ blank R S} {regs regsFin : R → K} {T TFin : ℤ → Γ ⊕ K}
    {h hFin lo hi : ℤ} {t : ℕ}
    (hr : F.CleanRunsTo regs T h regsFin TFin hFin lo hi t) :
    (ofKTMFlow F).Runs regs T h regsFin TFin hFin lo hi t := hr

theorem Runs.mono_band {P : KTMProg K bo Γ blank R}
    {regs regsFin : R → K} {T TFin : ℤ → Γ ⊕ K} {h hFin lo hi lo' hi' : ℤ} {t : ℕ}
    (hr : P.Runs regs T h regsFin TFin hFin lo hi t) (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    P.Runs regs T h regsFin TFin hFin lo' hi' t :=
  KTMFlow.CleanRunsTo.mono_band hr hlo hhi

/-- Sequential composition of two `KTMProg`s. -/
def seq (P₁ P₂ : KTMProg K bo Γ blank R) : KTMProg K bo Γ blank R :=
  ⟨P₁.S ⊕ P₂.S, inferInstance, inferInstance, KTMFlow.seq P₁.flow P₂.flow⟩

theorem Runs.seq {P₁ P₂ : KTMProg K bo Γ blank R}
    {regs rM rF : R → K} {T TM TF : ℤ → Γ ⊕ K} {h hM hF lo hi : ℤ} {t₁ t₂ : ℕ}
    (h1 : P₁.Runs regs T h rM TM hM lo hi t₁) (h2 : P₂.Runs rM TM hM rF TF hF lo hi t₂) :
    (P₁.seq P₂).Runs regs T h rF TF hF lo hi (t₁ + t₂) :=
  KTMFlow.CleanRunsTo.seq h1 h2

/-- Compile a `KTMProg` to a `KTuringMachine K bo`. -/
@[expose] def toMachine (P : KTMProg K bo Γ blank R) (rDefault : R) : KTuringMachine K bo :=
  @KTMFlow.toMachine K _ bo Γ _ _ blank R _ _ P.S P.instFin P.instDec P.flow rDefault

theorem toMachine_halts_and_space (P : KTMProg K bo Γ blank R) (rDefault : R)
    (xs ys : List K) {regsFin : R → K} {TFin : ℤ → Γ ⊕ K} {hFin lo hi : ℤ} {t : ℕ}
    (hrun : P.Runs (fun _ => 0) ((P.toMachine rDefault).inputTape xs) 1
      regsFin TFin hFin lo hi t)
    (hout : ∀ k : ℕ, (hk : k < ys.length) → TFin (hFin + (k : ℤ)) = .inr (ys[k]'hk))
    (hblank : TFin (hFin + (ys.length : ℤ)) = .inl blank) :
    (P.toMachine rDefault).HaltsWith xs ys (t + 1) ∧
    (P.toMachine rDefault).spaceUsed xs (t + 1) ≤
      (max hi (max (xs.length : ℤ) (hFin + (ys.length : ℤ) - 1)) - min lo 1 + 1).toNat :=
  KTMFlow.toMachine_halts_and_space P.flow rDefault xs ys hrun hout hblank

/-- Embed a `KTMProg` into a larger alphabet and register set. -/
def embedAlphaReg (fΓ : Γ₁ → Γ₂) (gΓ : Γ₂ → Option Γ₁) (fR : R₁ → R₂)
    (P : KTMProg K bo Γ₁ blank₁ R₁) : KTMProg K bo Γ₂ blank₂ R₂ :=
  ⟨P.S, P.instFin, P.instDec, P.flow.embedAlphaReg (blank₂ := blank₂) fΓ gΓ fR⟩

theorem runs_embedAlphaReg (fΓ : Γ₁ → Γ₂) (gΓ : Γ₂ → Option Γ₁) (fR : R₁ → R₂)
    (hgΓ : ∀ g : Γ₁, gΓ (fΓ g) = some g) (hfR : Function.Injective fR)
    (P : KTMProg K bo Γ₁ blank₁ R₁)
    {regs₁ regs₁' : R₁ → K} {T₁ T₁' : ℤ → Γ₁ ⊕ K} {h hFin lo hi : ℤ} {t : ℕ}
    (hrun : P.Runs regs₁ T₁ h regs₁' T₁' hFin lo hi t)
    (regs₂ : R₂ → K) (T₂ : ℤ → Γ₂ ⊕ K)
    (hregs : ∀ r : R₁, regs₂ (fR r) = regs₁ r)
    (hT : ∀ i : ℤ, lo ≤ i → i ≤ hi → T₂ i = (T₁ i).map fΓ id) :
    ∃ (regs₂' : R₂ → K) (T₂' : ℤ → Γ₂ ⊕ K),
      (P.embedAlphaReg (blank₂ := blank₂) fΓ gΓ fR).Runs regs₂ T₂ h regs₂' T₂' hFin lo hi t ∧
      (∀ r : R₁, regs₂' (fR r) = regs₁' r) ∧
      (∀ r₂ : R₂, (∀ r₁ : R₁, fR r₁ ≠ r₂) → regs₂' r₂ = regs₂ r₂) ∧
      (∀ i : ℤ, lo ≤ i → i ≤ hi → T₂' i = (T₁' i).map fΓ id) ∧
      (∀ i : ℤ, i < lo ∨ hi < i → T₂' i = T₂ i) :=
  KTMFlow.cleanRunsTo_embedAlphaReg (blank₂ := blank₂) fΓ gΓ fR hgΓ hfR P.flow hrun
    regs₂ T₂ hregs hT

/-! ### Primitive Programs -/

/-- Zero-step identity program. -/
def nop : KTMProg K bo Γ blank R :=
  ofKTMFlow (S := PEmpty)
    { entry := none
      branchPred := fun s => PEmpty.elim s
      branchPred_allowed := fun s => PEmpty.elim s
      delta := fun s => PEmpty.elim s }

theorem runs_nop (regs : R → K) (T : ℤ → Γ ⊕ K) (h : ℤ) :
    (nop (K := K) (bo := bo) (Γ := Γ) (blank := blank) (R := R)).Runs regs T h regs T h h h 0 :=
  KTMFlow.cleanRunsTo_iff.mpr (.exit regs T h (le_refl h) (le_refl h))

private def moveFlow (rDefault : R) (sh : KTMShift) : KTMFlow K bo Γ blank R Unit where
  entry := some ()
  branchPred := fun _ => (.eq, rDefault)
  branchPred_allowed := fun _ => bo.allowsOp_eq
  delta := fun _ _ => some (none, .keep, ∅, sh)

/-- Single-step head shift keeping tape and registers unchanged. -/
def move (rDefault : R) (sh : KTMShift) : KTMProg K bo Γ blank R :=
  ofKTMFlow (moveFlow rDefault sh)

theorem runs_move (rDefault : R) (sh : KTMShift) (regs : R → K) (T : ℤ → Γ ⊕ K) (h : ℤ) :
    (move (K := K) (bo := bo) (Γ := Γ) (blank := blank) rDefault sh).Runs regs T h regs T
      (h + sh.delta) (min h (h + sh.delta)) (max h (h + sh.delta)) 1 := by
  classical
  change (moveFlow (K := K) (bo := bo) (Γ := Γ) (blank := blank) rDefault sh).CleanRunsTo
    _ _ _ _ _ _ _ _ _
  rw [KTMFlow.cleanRunsTo_iff]
  rcases hcell : T h with g | a
  · have hc : (moveFlow (K := K) (bo := bo) (Γ := Γ) (blank := blank) rDefault sh).CleanExitStep
        () regs T h :=
      (KTMFlow.cleanExitStep_inl_iff hcell).mpr
        ⟨none, .keep, ∅, sh, rfl, rfl, fun _ _ h' => by cases h'⟩
    refine .step (min_le_left _ _) (le_max_left _ _) hc ?_
    rw [KTMFlow.stepAbs_inl hcell rfl (fun _ _ h' => by cases h')]
    exact .exit regs T (h + sh.delta) (min_le_right _ _) (le_max_right _ _)
  · have hc : (moveFlow (K := K) (bo := bo) (Γ := Γ) (blank := blank) rDefault sh).CleanExitStep
        () regs T h :=
      (KTMFlow.cleanExitStep_inr_iff hcell).mpr fun _ _ => ⟨none, .keep, ∅, sh, rfl⟩
    refine .step (min_le_left _ _) (le_max_left _ _) hc ?_
    rw [KTMFlow.stepAbs_inr hcell decide_eq_true_iff rfl]
    have hT : Function.update T h (.inr a) = T := by
      funext i; by_cases hi : i = h
      · subst hi; simp [hcell]
      · simp [hi]
    simp only [Finset.notMem_empty, ↓reduceIte, KTMFlow.writeKCell_eq, hT]
    exact .exit regs T (h + sh.delta) (min_le_right _ _) (le_max_right _ _)

private def writeSymFlow (rDefault : R) (g' : Γ) (sh : KTMShift) : KTMFlow K bo Γ blank R Unit where
  entry := some ()
  branchPred := fun _ => (.eq, rDefault)
  branchPred_allowed := fun _ => bo.allowsOp_eq
  delta := fun _ _ => some (none, .sym g', ∅, sh)

/-- Single-step write of symbol `g'` and shift `sh`. -/
def writeSym (rDefault : R) (g' : Γ) (sh : KTMShift) : KTMProg K bo Γ blank R :=
  ofKTMFlow (writeSymFlow rDefault g' sh)

theorem runs_writeSym (rDefault : R) (g' : Γ) (sh : KTMShift) (regs : R → K)
    (T : ℤ → Γ ⊕ K) (h : ℤ) :
    (writeSym (K := K) (bo := bo) (blank := blank) rDefault g' sh).Runs regs T h regs
      (Function.update T h (.inl g')) (h + sh.delta)
      (min h (h + sh.delta)) (max h (h + sh.delta)) 1 := by
  classical
  change (writeSymFlow (K := K) (bo := bo) (blank := blank) rDefault g' sh).CleanRunsTo
    _ _ _ _ _ _ _ _ _
  rw [KTMFlow.cleanRunsTo_iff]
  rcases hcell : T h with g | a
  · have hc : (writeSymFlow (K := K) (bo := bo) (blank := blank) rDefault g' sh).CleanExitStep
        () regs T h :=
      (KTMFlow.cleanExitStep_inl_iff hcell).mpr
        ⟨none, .sym g', ∅, sh, rfl, rfl, fun _ _ h' => by cases h'⟩
    refine .step (min_le_left _ _) (le_max_left _ _) hc ?_
    rw [KTMFlow.stepAbs_inl hcell rfl (fun _ _ h' => by cases h')]
    exact .exit regs _ (h + sh.delta) (min_le_right _ _) (le_max_right _ _)
  · have hc : (writeSymFlow (K := K) (bo := bo) (blank := blank) rDefault g' sh).CleanExitStep
        () regs T h :=
      (KTMFlow.cleanExitStep_inr_iff hcell).mpr fun _ _ => ⟨none, .sym g', ∅, sh, rfl⟩
    refine .step (min_le_left _ _) (le_max_left _ _) hc ?_
    rw [KTMFlow.stepAbs_inr hcell decide_eq_true_iff rfl]
    simp only [Finset.notMem_empty, ↓reduceIte, KTMFlow.writeKCell_eq]
    exact .exit regs _ (h + sh.delta) (min_le_right _ _) (le_max_right _ _)

private def writeConstFlow (rDefault : R) (c : K) (sh : KTMShift) :
    KTMFlow K bo Γ blank R Unit where
  entry := some ()
  branchPred := fun _ => (.eq, rDefault)
  branchPred_allowed := fun _ => bo.allowsOp_eq
  delta := fun _ _ => some (none, .val c, ∅, sh)

/-- Single-step write of semiring constant `c : K` and shift `sh`. -/
def writeConst (rDefault : R) (c : K) (sh : KTMShift) : KTMProg K bo Γ blank R :=
  ofKTMFlow (writeConstFlow rDefault c sh)

theorem runs_writeConst (rDefault : R) (c : K) (sh : KTMShift) (regs : R → K)
    (T : ℤ → Γ ⊕ K) (h : ℤ) :
    (writeConst (K := K) (bo := bo) (Γ := Γ) (blank := blank) rDefault c sh).Runs regs T h regs
      (Function.update T h (.inr c)) (h + sh.delta)
      (min h (h + sh.delta)) (max h (h + sh.delta)) 1 := by
  classical
  change (writeConstFlow (K := K) (bo := bo) (Γ := Γ) (blank := blank) rDefault c sh).CleanRunsTo
    _ _ _ _ _ _ _ _ _
  rw [KTMFlow.cleanRunsTo_iff]
  rcases hcell : T h with g | a
  · have hc : (writeConstFlow (K := K) (bo := bo) (Γ := Γ) (blank := blank)
        rDefault c sh).CleanExitStep () regs T h :=
      (KTMFlow.cleanExitStep_inl_iff hcell).mpr
        ⟨none, .val c, ∅, sh, rfl, rfl, fun _ _ h' => by cases h'⟩
    refine .step (min_le_left _ _) (le_max_left _ _) hc ?_
    rw [KTMFlow.stepAbs_inl hcell rfl (fun _ _ h' => by cases h')]
    exact .exit regs _ (h + sh.delta) (min_le_right _ _) (le_max_right _ _)
  · have hc : (writeConstFlow (K := K) (bo := bo) (Γ := Γ) (blank := blank)
        rDefault c sh).CleanExitStep () regs T h :=
      (KTMFlow.cleanExitStep_inr_iff hcell).mpr fun _ _ => ⟨none, .val c, ∅, sh, rfl⟩
    refine .step (min_le_left _ _) (le_max_left _ _) hc ?_
    rw [KTMFlow.stepAbs_inr hcell decide_eq_true_iff rfl]
    simp only [Finset.notMem_empty, ↓reduceIte, KTMFlow.writeKCell_eq]
    exact .exit regs _ (h + sh.delta) (min_le_right _ _) (le_max_right _ _)

private def loadRegFlow (r : R) (sh : KTMShift) : KTMFlow K bo Γ blank R Unit where
  entry := some ()
  branchPred := fun _ => (.eq, r)
  branchPred_allowed := fun _ => bo.allowsOp_eq
  delta := fun _ _ => some (none, .keep, {r}, sh)

/-- Load current `K`-valued tape cell into register `r` and shift `sh`. -/
def loadReg (r : R) (sh : KTMShift) : KTMProg K bo Γ blank R :=
  ofKTMFlow (loadRegFlow r sh)

theorem runs_loadReg (r : R) (sh : KTMShift) (regs : R → K) (T : ℤ → Γ ⊕ K) (h : ℤ)
    {a : K} (ha : T h = .inr a) :
    (loadReg (K := K) (bo := bo) (Γ := Γ) (blank := blank) r sh).Runs regs T h
      (Function.update regs r a) T (h + sh.delta)
      (min h (h + sh.delta)) (max h (h + sh.delta)) 1 := by
  classical
  change (loadRegFlow (K := K) (bo := bo) (Γ := Γ) (blank := blank) r sh).CleanRunsTo
    _ _ _ _ _ _ _ _ _
  rw [KTMFlow.cleanRunsTo_iff]
  have hc : (loadRegFlow (K := K) (bo := bo) (Γ := Γ) (blank := blank) r sh).CleanExitStep
      () regs T h :=
    (KTMFlow.cleanExitStep_inr_iff ha).mpr fun _ _ => ⟨none, .keep, {r}, sh, rfl⟩
  refine .step (min_le_left _ _) (le_max_left _ _) hc ?_
  rw [KTMFlow.stepAbs_inr ha decide_eq_true_iff rfl]
  have hT : Function.update T h (.inr a) = T := by
    funext i; by_cases hi : i = h
    · subst hi; simp [ha]
    · simp [hi]
  have hR : (fun r' => if r' ∈ ({r} : Finset R) then a else regs r') =
      Function.update regs r a := by
    funext r'; by_cases hr : r' = r
    · subst hr; simp
    · simp [hr]
  simp only [KTMFlow.writeKCell_eq, hT, hR]
  exact .exit _ T (h + sh.delta) (min_le_right _ _) (le_max_right _ _)

private def arithKFlow (op : KTMArithOp) (r : R) (sh : KTMShift) :
    KTMFlow K bo Γ blank R Unit where
  entry := some ()
  branchPred := fun _ => (.eq, r)
  branchPred_allowed := fun _ => bo.allowsOp_eq
  delta := fun _ _ => some (none, .arith op r, ∅, sh)

/-- Apply in-place arithmetic `a ↦ op.apply a (regs r)` on a `K`-valued cell and shift `sh`. -/
def arithK (op : KTMArithOp) (r : R) (sh : KTMShift) : KTMProg K bo Γ blank R :=
  ofKTMFlow (arithKFlow op r sh)

theorem runs_arithK (op : KTMArithOp) (r : R) (sh : KTMShift) (regs : R → K)
    (T : ℤ → Γ ⊕ K) (h : ℤ) {a : K} (ha : T h = .inr a) :
    (arithK (K := K) (bo := bo) (Γ := Γ) (blank := blank) op r sh).Runs regs T h regs
      (Function.update T h (.inr (op.apply a (regs r)))) (h + sh.delta)
      (min h (h + sh.delta)) (max h (h + sh.delta)) 1 := by
  classical
  change (arithKFlow (K := K) (bo := bo) (Γ := Γ) (blank := blank) op r sh).CleanRunsTo
    _ _ _ _ _ _ _ _ _
  rw [KTMFlow.cleanRunsTo_iff]
  have hc : (arithKFlow (K := K) (bo := bo) (Γ := Γ) (blank := blank) op r sh).CleanExitStep
      () regs T h :=
    (KTMFlow.cleanExitStep_inr_iff ha).mpr fun _ _ => ⟨none, .arith op r, ∅, sh, rfl⟩
  refine .step (min_le_left _ _) (le_max_left _ _) hc ?_
  rw [KTMFlow.stepAbs_inr ha decide_eq_true_iff rfl]
  simp only [Finset.notMem_empty, ↓reduceIte, KTMFlow.writeKCell_eq]
  exact .exit regs _ (h + sh.delta) (min_le_right _ _) (le_max_right _ _)

/-- Write `regs r` onto the current cell (2 steps: write `0`, then add `regs r`) and shift `sh`. -/
def restoreFromReg (rDefault r : R) (sh : KTMShift) : KTMProg K bo Γ blank R :=
  (writeConst rDefault 0 .stay).seq (arithK .add r sh)

theorem runs_restoreFromReg (rDefault r : R) (sh : KTMShift) (regs : R → K)
    (T : ℤ → Γ ⊕ K) (h : ℤ) :
    (restoreFromReg (K := K) (bo := bo) (Γ := Γ) (blank := blank) rDefault r sh).Runs
      regs T h regs (Function.update T h (.inr (regs r))) (h + sh.delta)
      (min h (h + sh.delta)) (max h (h + sh.delta)) 2 := by
  have h1 := (runs_writeConst (K := K) (bo := bo) (Γ := Γ) (blank := blank) rDefault (0 : K) .stay
    regs T h).mono_band (lo' := min h (h + sh.delta)) (hi' := max h (h + sh.delta))
    (by simp) (by simp)
  simp only [KTMShift.delta_stay, add_zero] at h1
  have h2 := runs_arithK (K := K) (bo := bo) (Γ := Γ) (blank := blank) .add r sh regs
    (Function.update T h (.inr 0)) h (Function.update_self _ _ _)
  simp only [KTMArithOp.apply_add, zero_add, Function.update_idem] at h2
  exact h1.seq h2

/-- Scan right (`+1`) until `stop` holds. -/
def scanRight (rDefault : R) (stop : Γ ⊕ Unit → Bool) : KTMProg K bo Γ blank R :=
  ofKTMFlow (KTMFlow.scanUntil rDefault .left stop)

theorem runs_scanRight (rDefault : R) (stop : Γ ⊕ Unit → Bool)
    (regs : R → K) (T : ℤ → Γ ⊕ K) (h : ℤ) (d : ℕ)
    (hmiss : ∀ k : ℕ, k < d →
      (match T (h + (k : ℤ)) with | .inl g => stop (.inl g) | .inr _ => stop (.inr ())) = false)
    (hhit :
      (match T (h + (d : ℤ)) with | .inl g => stop (.inl g) | .inr _ => stop (.inr ())) = true) :
    (scanRight (K := K) (bo := bo) (blank := blank) rDefault stop).Runs
      regs T h regs T (h + (d : ℤ)) h (h + (d : ℤ)) (d + 1) :=
  KTMFlow.cleanRunsTo_scanRightUntil rDefault stop regs T h d hmiss hhit

/-- Scan left (`-1`) until `stop` holds. -/
def scanLeft (rDefault : R) (stop : Γ ⊕ Unit → Bool) : KTMProg K bo Γ blank R :=
  ofKTMFlow (KTMFlow.scanUntil rDefault .right stop)

theorem runs_scanLeft (rDefault : R) (stop : Γ ⊕ Unit → Bool)
    (regs : R → K) (T : ℤ → Γ ⊕ K) (h : ℤ) (d : ℕ)
    (hmiss : ∀ k : ℕ, k < d →
      (match T (h - (k : ℤ)) with | .inl g => stop (.inl g) | .inr _ => stop (.inr ())) = false)
    (hhit :
      (match T (h - (d : ℤ)) with | .inl g => stop (.inl g) | .inr _ => stop (.inr ())) = true) :
    (scanLeft (K := K) (bo := bo) (blank := blank) rDefault stop).Runs
      regs T h regs T (h - (d : ℤ)) (h - (d : ℤ)) h (d + 1) :=
  KTMFlow.cleanRunsTo_scanLeftUntil rDefault stop regs T h d hmiss hhit

/-! ### Branching and Looping Combinators -/

private theorem cleanEval_embed_state {S₁ S₂ : Type} [Fintype S₁] [DecidableEq S₁]
    [Fintype S₂] [DecidableEq S₂]
    (F₁ : KTMFlow K bo Γ blank R S₁) (F₂ : KTMFlow K bo Γ blank R S₂) (emb : S₁ → S₂)
    (hbp : ∀ s, F₂.branchPred (emb s) = F₁.branchPred s)
    (hδ : ∀ s sym, F₂.delta (emb s) sym = (F₁.delta s sym).map fun t => (t.1.map emb, t.2))
    {lo hi : ℤ} {s : Option S₁} {regs regsFin : R → K} {T TFin : ℤ → Γ ⊕ K} {h hFin : ℤ} {t : ℕ}
    (he : F₁.CleanEval lo hi s regs T h regsFin TFin hFin t) :
    F₂.CleanEval lo hi (s.map emb) regs T h regsFin TFin hFin t := by
  classical
  induction he with
  | exit regs T h h1 h2 => exact .exit regs T h h1 h2
  | @step s regs regsFin T TFin h hFin t h1 h2 hc _ ih =>
    rcases hcell : T h with g | a
    · obtain ⟨ns, wr, rs, sh, hd, hrs, hwr⟩ := (KTMFlow.cleanExitStep_inl_iff hcell).mp hc
      subst hrs
      have hd2 : F₂.delta (emb s) (.inl g) = some (ns.map emb, wr, ∅, sh) := by simp [hδ, hd]
      have hc' : F₂.CleanExitStep (emb s) regs T h :=
        (KTMFlow.cleanExitStep_inl_iff hcell).mpr ⟨ns.map emb, wr, ∅, sh, hd2, rfl, hwr⟩
      refine .step h1 h2 hc' ?_
      rw [KTMFlow.stepAbs_inl hcell hd hwr] at ih
      rw [KTMFlow.stepAbs_inl hcell hd2 hwr]; exact ih
    · have hc0 := (KTMFlow.cleanExitStep_inr_iff hcell).mp hc
      have hc' : F₂.CleanExitStep (emb s) regs T h :=
        (KTMFlow.cleanExitStep_inr_iff hcell).mpr fun b hb => by
          rw [hbp] at hb
          obtain ⟨ns, wr, rs, sh, hd⟩ := hc0 b hb
          exact ⟨ns.map emb, wr, rs, sh, by simp [hδ, hd]⟩
      refine .step h1 h2 hc' ?_
      set b : Bool := decide (bo.evalRel (F₁.branchPred s).1.toRelOp a (regs (F₁.branchPred s).2))
      have hb1 : b = true ↔ bo.evalRel (F₁.branchPred s).1.toRelOp a (regs (F₁.branchPred s).2) :=
        decide_eq_true_iff
      have hb2 : b = true ↔ bo.evalRel (F₂.branchPred (emb s)).1.toRelOp a
          (regs (F₂.branchPred (emb s)).2) := by rw [hbp]; exact hb1
      obtain ⟨ns, wr, rs, sh, hd⟩ := hc0 b hb1
      have hd2 : F₂.delta (emb s) (.inr b) = some (ns.map emb, wr, rs, sh) := by simp [hδ, hd]
      rw [KTMFlow.stepAbs_inr hcell hb1 hd] at ih
      rw [KTMFlow.stepAbs_inr hcell hb2 hd2]; exact ih

private def iteCellFlow (rDefault : R) (cond : Γ ⊕ Unit → Bool)
    (thenP elseP : KTMProg K bo Γ blank R) :
    KTMFlow K bo Γ blank R (Unit ⊕ thenP.S ⊕ elseP.S) where
  entry := some (.inl ())
  branchPred
    | .inl () => (.eq, rDefault)
    | .inr (.inl s₁) => thenP.flow.branchPred s₁
    | .inr (.inr s₂) => elseP.flow.branchPred s₂
  branchPred_allowed
    | .inl () => bo.allowsOp_eq
    | .inr (.inl s₁) => thenP.flow.branchPred_allowed s₁
    | .inr (.inr s₂) => elseP.flow.branchPred_allowed s₂
  delta
    | .inl (), sym =>
      let b := match sym with | .inl g => cond (.inl g) | .inr _ => cond (.inr ())
      let nxt : Option (Unit ⊕ thenP.S ⊕ elseP.S) :=
        if b then thenP.flow.entry.map (fun x => .inr (.inl x))
        else elseP.flow.entry.map (fun x => .inr (.inr x))
      some (nxt, .keep, ∅, .stay)
    | .inr (.inl s₁), sym =>
      (thenP.flow.delta s₁ sym).map fun t => (t.1.map (fun x => .inr (.inl x)), t.2)
    | .inr (.inr s₂), sym =>
      (elseP.flow.delta s₂ sym).map fun t => (t.1.map (fun x => .inr (.inr x)), t.2)

/-- Conditional branch on current cell predicate `cond`. -/
def iteCell (rDefault : R) (cond : Γ ⊕ Unit → Bool)
    (thenP elseP : KTMProg K bo Γ blank R) : KTMProg K bo Γ blank R :=
  ofKTMFlow (iteCellFlow rDefault cond thenP elseP)

theorem runs_iteCell_true (rDefault : R) (cond : Γ ⊕ Unit → Bool)
    (thenP elseP : KTMProg K bo Γ blank R)
    {regs regsFin : R → K} {T TFin : ℤ → Γ ⊕ K} {h hFin lo hi : ℤ} {t : ℕ}
    (hcond : (match T h with | .inl g => cond (.inl g) | .inr _ => cond (.inr ())) = true)
    (hthen : thenP.Runs regs T h regsFin TFin hFin lo hi t) :
    (iteCell rDefault cond thenP elseP).Runs regs T h regsFin TFin hFin
      (min h lo) (max h hi) (t + 1) := by
  classical
  change (iteCellFlow rDefault cond thenP elseP).CleanRunsTo _ _ _ _ _ _ _ _ _
  rw [KTMFlow.cleanRunsTo_iff]
  have hEmb := cleanEval_embed_state thenP.flow (iteCellFlow rDefault cond thenP elseP)
    (fun x => .inr (.inl x)) (fun _ => rfl) (fun _ _ => rfl)
    ((KTMFlow.cleanRunsTo_iff.mp hthen).mono_band (min_le_right h lo) (le_max_right h hi))
  rcases hcell : T h with g | a
  · rw [hcell] at hcond
    have hδ : (iteCellFlow rDefault cond thenP elseP).delta (.inl ()) (.inl g) =
        some (thenP.flow.entry.map (fun x => .inr (.inl x)), .keep, ∅, .stay) := by
      simp [iteCellFlow, hcond]
    have hc : (iteCellFlow rDefault cond thenP elseP).CleanExitStep (.inl ()) regs T h :=
      (KTMFlow.cleanExitStep_inl_iff hcell).mpr
        ⟨_, .keep, ∅, .stay, hδ, rfl, fun _ _ h' => by cases h'⟩
    refine .step (min_le_left _ _) (le_max_left _ _) hc ?_
    rw [KTMFlow.stepAbs_inl hcell hδ (fun _ _ h' => by cases h')]
    simpa using hEmb
  · rw [hcell] at hcond
    have hδ (b : Bool) : (iteCellFlow rDefault cond thenP elseP).delta (.inl ()) (.inr b) =
        some (thenP.flow.entry.map (fun x => .inr (.inl x)), .keep, ∅, .stay) := by
      simp [iteCellFlow, hcond]
    have hc : (iteCellFlow rDefault cond thenP elseP).CleanExitStep (.inl ()) regs T h :=
      (KTMFlow.cleanExitStep_inr_iff hcell).mpr fun b _ => ⟨_, .keep, ∅, .stay, hδ b⟩
    refine .step (min_le_left _ _) (le_max_left _ _) hc ?_
    rw [KTMFlow.stepAbs_inr hcell decide_eq_true_iff (hδ _)]
    have hT : Function.update T h (.inr a) = T := by
      funext i; by_cases hi : i = h
      · subst hi; simp [hcell]
      · simp [hi]
    simpa [hT] using hEmb

theorem runs_iteCell_false (rDefault : R) (cond : Γ ⊕ Unit → Bool)
    (thenP elseP : KTMProg K bo Γ blank R)
    {regs regsFin : R → K} {T TFin : ℤ → Γ ⊕ K} {h hFin lo hi : ℤ} {t : ℕ}
    (hcond : (match T h with | .inl g => cond (.inl g) | .inr _ => cond (.inr ())) = false)
    (helse : elseP.Runs regs T h regsFin TFin hFin lo hi t) :
    (iteCell rDefault cond thenP elseP).Runs regs T h regsFin TFin hFin
      (min h lo) (max h hi) (t + 1) := by
  classical
  change (iteCellFlow rDefault cond thenP elseP).CleanRunsTo _ _ _ _ _ _ _ _ _
  rw [KTMFlow.cleanRunsTo_iff]
  have hEmb := cleanEval_embed_state elseP.flow (iteCellFlow rDefault cond thenP elseP)
    (fun x => .inr (.inr x)) (fun _ => rfl) (fun _ _ => rfl)
    ((KTMFlow.cleanRunsTo_iff.mp helse).mono_band (min_le_right h lo) (le_max_right h hi))
  rcases hcell : T h with g | a
  · rw [hcell] at hcond
    have hδ : (iteCellFlow rDefault cond thenP elseP).delta (.inl ()) (.inl g) =
        some (elseP.flow.entry.map (fun x => .inr (.inr x)), .keep, ∅, .stay) := by
      simp [iteCellFlow, hcond]
    have hc : (iteCellFlow rDefault cond thenP elseP).CleanExitStep (.inl ()) regs T h :=
      (KTMFlow.cleanExitStep_inl_iff hcell).mpr
        ⟨_, .keep, ∅, .stay, hδ, rfl, fun _ _ h' => by cases h'⟩
    refine .step (min_le_left _ _) (le_max_left _ _) hc ?_
    rw [KTMFlow.stepAbs_inl hcell hδ (fun _ _ h' => by cases h')]
    simpa using hEmb
  · rw [hcell] at hcond
    have hδ (b : Bool) : (iteCellFlow rDefault cond thenP elseP).delta (.inl ()) (.inr b) =
        some (elseP.flow.entry.map (fun x => .inr (.inr x)), .keep, ∅, .stay) := by
      simp [iteCellFlow, hcond]
    have hc : (iteCellFlow rDefault cond thenP elseP).CleanExitStep (.inl ()) regs T h :=
      (KTMFlow.cleanExitStep_inr_iff hcell).mpr fun b _ => ⟨_, .keep, ∅, .stay, hδ b⟩
    refine .step (min_le_left _ _) (le_max_left _ _) hc ?_
    rw [KTMFlow.stepAbs_inr hcell decide_eq_true_iff (hδ _)]
    have hT : Function.update T h (.inr a) = T := by
      funext i; by_cases hi : i = h
      · subst hi; simp [hcell]
      · simp [hi]
    simpa [hT] using hEmb

private def iteKFlow (op : KTMRelOp) (hop : bo.AllowsOp op.toRelOp) (r : R)
    (thenP elseP : KTMProg K bo Γ blank R) :
    KTMFlow K bo Γ blank R (Unit ⊕ thenP.S ⊕ elseP.S) where
  entry := some (.inl ())
  branchPred
    | .inl () => (op, r)
    | .inr (.inl s₁) => thenP.flow.branchPred s₁
    | .inr (.inr s₂) => elseP.flow.branchPred s₂
  branchPred_allowed
    | .inl () => hop
    | .inr (.inl s₁) => thenP.flow.branchPred_allowed s₁
    | .inr (.inr s₂) => elseP.flow.branchPred_allowed s₂
  delta
    | .inl (), sym =>
      let nxt : Option (Unit ⊕ thenP.S ⊕ elseP.S) :=
        match sym with
        | .inr true => thenP.flow.entry.map (fun x => .inr (.inl x))
        | _ => elseP.flow.entry.map (fun x => .inr (.inr x))
      some (nxt, .keep, ∅, .stay)
    | .inr (.inl s₁), sym =>
      (thenP.flow.delta s₁ sym).map fun t => (t.1.map (fun x => .inr (.inl x)), t.2)
    | .inr (.inr s₂), sym =>
      (elseP.flow.delta s₂ sym).map fun t => (t.1.map (fun x => .inr (.inr x)), t.2)

/-- Conditional branch comparing current `K`-cell `a` against `regs r` via `op : KTMRelOp`. -/
def iteK (op : KTMRelOp) (hop : bo.AllowsOp op.toRelOp) (r : R)
    (thenP elseP : KTMProg K bo Γ blank R) : KTMProg K bo Γ blank R :=
  ofKTMFlow (iteKFlow op hop r thenP elseP)

theorem runs_iteK_true (op : KTMRelOp) (hop : bo.AllowsOp op.toRelOp) (r : R)
    (thenP elseP : KTMProg K bo Γ blank R)
    {regs regsFin : R → K} {T TFin : ℤ → Γ ⊕ K} {h hFin lo hi : ℤ} {t : ℕ} {a : K}
    (ha : T h = .inr a) (hrel : bo.evalRel op.toRelOp a (regs r))
    (hthen : thenP.Runs regs T h regsFin TFin hFin lo hi t) :
    (iteK op hop r thenP elseP).Runs regs T h regsFin TFin hFin
      (min h lo) (max h hi) (t + 1) := by
  classical
  change (iteKFlow op hop r thenP elseP).CleanRunsTo _ _ _ _ _ _ _ _ _
  rw [KTMFlow.cleanRunsTo_iff]
  have hEmb := cleanEval_embed_state thenP.flow (iteKFlow op hop r thenP elseP)
    (fun x => .inr (.inl x)) (fun _ => rfl) (fun _ _ => rfl)
    ((KTMFlow.cleanRunsTo_iff.mp hthen).mono_band (min_le_right h lo) (le_max_right h hi))
  have hc : (iteKFlow op hop r thenP elseP).CleanExitStep (.inl ()) regs T h :=
    (KTMFlow.cleanExitStep_inr_iff ha).mpr fun b _ =>
      ⟨_, .keep, ∅, .stay, rfl⟩
  refine .step (min_le_left _ _) (le_max_left _ _) hc ?_
  have hb : (true = true) ↔ bo.evalRel op.toRelOp a (regs r) := by simp [hrel]
  rw [KTMFlow.stepAbs_inr ha (b := true) hb rfl]
  have hT : Function.update T h (.inr a) = T := by
    funext i; by_cases hi : i = h
    · subst hi; simp [ha]
    · simp [hi]
  simpa [hT] using hEmb

theorem runs_iteK_false (op : KTMRelOp) (hop : bo.AllowsOp op.toRelOp) (r : R)
    (thenP elseP : KTMProg K bo Γ blank R)
    {regs regsFin : R → K} {T TFin : ℤ → Γ ⊕ K} {h hFin lo hi : ℤ} {t : ℕ} {a : K}
    (ha : T h = .inr a) (hrel : ¬ bo.evalRel op.toRelOp a (regs r))
    (helse : elseP.Runs regs T h regsFin TFin hFin lo hi t) :
    (iteK op hop r thenP elseP).Runs regs T h regsFin TFin hFin
      (min h lo) (max h hi) (t + 1) := by
  classical
  change (iteKFlow op hop r thenP elseP).CleanRunsTo _ _ _ _ _ _ _ _ _
  rw [KTMFlow.cleanRunsTo_iff]
  have hEmb := cleanEval_embed_state elseP.flow (iteKFlow op hop r thenP elseP)
    (fun x => .inr (.inr x)) (fun _ => rfl) (fun _ _ => rfl)
    ((KTMFlow.cleanRunsTo_iff.mp helse).mono_band (min_le_right h lo) (le_max_right h hi))
  have hc : (iteKFlow op hop r thenP elseP).CleanExitStep (.inl ()) regs T h :=
    (KTMFlow.cleanExitStep_inr_iff ha).mpr fun b _ =>
      ⟨_, .keep, ∅, .stay, rfl⟩
  refine .step (min_le_left _ _) (le_max_left _ _) hc ?_
  have hb : (false = true) ↔ bo.evalRel op.toRelOp a (regs r) := by simp [hrel]
  rw [KTMFlow.stepAbs_inr ha (b := false) hb rfl]
  have hT : Function.update T h (.inr a) = T := by
    funext i; by_cases hi : i = h
    · subst hi; simp [ha]
    · simp [hi]
  simpa [hT] using hEmb

private def whileCellFlow (rDefault : R) (cond : Γ ⊕ Unit → Bool)
    (body : KTMProg K bo Γ blank R) : KTMFlow K bo Γ blank R (Unit ⊕ body.S) where
  entry := some (.inl ())
  branchPred
    | .inl () => (.eq, rDefault)
    | .inr s₁ => body.flow.branchPred s₁
  branchPred_allowed
    | .inl () => bo.allowsOp_eq
    | .inr s₁ => body.flow.branchPred_allowed s₁
  delta
    | .inl (), sym =>
      let b := match sym with | .inl g => cond (.inl g) | .inr _ => cond (.inr ())
      if b then
        some (body.flow.entry.elim (some (.inl ())) (fun s' => some (.inr s')), .keep, ∅, .stay)
      else some (none, .keep, ∅, .stay)
    | .inr s₁, sym =>
      (body.flow.delta s₁ sym).map fun t =>
        (t.1.elim (some (.inl ())) (fun s' => some (.inr s')), t.2)

/-- While loop executing `body` as long as current cell satisfies `cond`. -/
def whileCell (rDefault : R) (cond : Γ ⊕ Unit → Bool)
    (body : KTMProg K bo Γ blank R) : KTMProg K bo Γ blank R :=
  ofKTMFlow (whileCellFlow rDefault cond body)

theorem runs_whileCell_stop (rDefault : R) (cond : Γ ⊕ Unit → Bool)
    (body : KTMProg K bo Γ blank R) (regs : R → K) (T : ℤ → Γ ⊕ K) (h : ℤ)
    (hcond : (match T h with | .inl g => cond (.inl g) | .inr _ => cond (.inr ())) = false) :
    (whileCell rDefault cond body).Runs regs T h regs T h h h 1 := by
  classical
  change (whileCellFlow rDefault cond body).CleanRunsTo _ _ _ _ _ _ _ _ _
  rw [KTMFlow.cleanRunsTo_iff]
  rcases hcell : T h with g | a
  · rw [hcell] at hcond
    have hδ : (whileCellFlow rDefault cond body).delta (.inl ()) (.inl g) =
        some (none, .keep, ∅, .stay) := by simp [whileCellFlow, hcond]
    have hc : (whileCellFlow rDefault cond body).CleanExitStep (.inl ()) regs T h :=
      (KTMFlow.cleanExitStep_inl_iff hcell).mpr
        ⟨none, .keep, ∅, .stay, hδ, rfl, fun _ _ h' => by cases h'⟩
    refine .step (le_refl h) (le_refl h) hc ?_
    rw [KTMFlow.stepAbs_inl hcell hδ (fun _ _ h' => by cases h')]
    simpa using KTMFlow.CleanEval.exit regs T h (le_refl h) (le_refl h)
  · rw [hcell] at hcond
    have hδ (b : Bool) : (whileCellFlow rDefault cond body).delta (.inl ()) (.inr b) =
        some (none, .keep, ∅, .stay) := by simp [whileCellFlow, hcond]
    have hc : (whileCellFlow rDefault cond body).CleanExitStep (.inl ()) regs T h :=
      (KTMFlow.cleanExitStep_inr_iff hcell).mpr fun b _ => ⟨none, .keep, ∅, .stay, hδ b⟩
    refine .step (le_refl h) (le_refl h) hc ?_
    rw [KTMFlow.stepAbs_inr hcell decide_eq_true_iff (hδ _)]
    have hT : Function.update T h (.inr a) = T := by
      funext i; by_cases hi : i = h
      · subst hi; simp [hcell]
      · simp [hi]
    simpa [hT] using KTMFlow.CleanEval.exit regs T h (le_refl h) (le_refl h)

private theorem cleanEval_while_body (rDefault : R) (cond : Γ ⊕ Unit → Bool)
    (body : KTMProg K bo Γ blank R) {lo hi : ℤ} {s : Option body.S}
    {regs rM rF : R → K} {T TM TF : ℤ → Γ ⊕ K} {h hM hF : ℤ} {t₁ t₂ : ℕ}
    (he₁ : body.flow.CleanEval lo hi s regs T h rM TM hM t₁)
    (he₂ : (whileCellFlow rDefault cond body).CleanEval lo hi (some (.inl ()))
      rM TM hM rF TF hF t₂) :
    (whileCellFlow rDefault cond body).CleanEval lo hi
      (s.elim (some (.inl ())) (fun s' => some (.inr s'))) regs T h rF TF hF (t₁ + t₂) := by
  classical
  let F := whileCellFlow rDefault cond body
  induction he₁ with
  | exit regs T h _ _ => simpa only [Option.elim_none, Nat.zero_add] using he₂
  | @step s regs rM T TM h hM t₁ h1 h2 hc _ ih =>
    rw [show t₁ + 1 + t₂ = (t₁ + t₂) + 1 by omega]
    rcases hcell : T h with g | a
    · obtain ⟨ns, wr, rs, sh, hd, hrs, hwr⟩ := (KTMFlow.cleanExitStep_inl_iff hcell).mp hc
      subst hrs
      have hδ' : F.delta (.inr s) (.inl g) =
          some (ns.elim (some (.inl ())) (fun s' => some (.inr s')), wr, ∅, sh) := by
        simp [F, whileCellFlow, hd]
      have hc' : F.CleanExitStep (.inr s) regs T h :=
        (KTMFlow.cleanExitStep_inl_iff hcell).mpr ⟨_, wr, ∅, sh, hδ', rfl, hwr⟩
      refine .step h1 h2 hc' ?_
      rw [KTMFlow.stepAbs_inl hcell hd hwr] at ih
      rw [KTMFlow.stepAbs_inl hcell hδ' hwr]
      simpa only [] using ih he₂
    · have hc0 := (KTMFlow.cleanExitStep_inr_iff hcell).mp hc
      have hc' : F.CleanExitStep (.inr s) regs T h :=
        (KTMFlow.cleanExitStep_inr_iff hcell).mpr fun b hb => by
          obtain ⟨ns, wr, rs, sh, hd⟩ := hc0 b hb
          exact ⟨ns.elim (some (.inl ())) (fun s' => some (.inr s')), wr, rs, sh,
            by simp [F, whileCellFlow, hd]⟩
      refine .step h1 h2 hc' ?_
      set b : Bool :=
        decide (bo.evalRel (body.flow.branchPred s).1.toRelOp a (regs (body.flow.branchPred s).2))
      have hb : b = true ↔
          bo.evalRel (body.flow.branchPred s).1.toRelOp a (regs (body.flow.branchPred s).2) :=
        decide_eq_true_iff
      obtain ⟨ns, wr, rs, sh, hd⟩ := hc0 b hb
      have hd2 : F.delta (.inr s) (.inr b) =
          some (ns.elim (some (.inl ())) (fun s' => some (.inr s')), wr, rs, sh) := by
        simp [F, whileCellFlow, hd]
      rw [KTMFlow.stepAbs_inr hcell hb hd] at ih
      rw [KTMFlow.stepAbs_inr (F := F) hcell hb hd2]
      simpa only [] using ih he₂

theorem runs_whileCell_step (rDefault : R) (cond : Γ ⊕ Unit → Bool)
    (body : KTMProg K bo Γ blank R)
    {regs rM rF : R → K} {T TM TF : ℤ → Γ ⊕ K} {h hM hF lo₁ hi₁ lo₂ hi₂ : ℤ} {t₁ t₂ : ℕ}
    (hcond : (match T h with | .inl g => cond (.inl g) | .inr _ => cond (.inr ())) = true)
    (hbody : body.Runs regs T h rM TM hM lo₁ hi₁ t₁)
    (hrest : (whileCell rDefault cond body).Runs rM TM hM rF TF hF lo₂ hi₂ t₂) :
    (whileCell rDefault cond body).Runs regs T h rF TF hF
      (min (min h lo₁) lo₂) (max (max h hi₁) hi₂) (t₁ + t₂ + 1) := by
  classical
  change (whileCellFlow rDefault cond body).CleanRunsTo _ _ _ _ _ _ _ _ _
  rw [KTMFlow.cleanRunsTo_iff]
  let lo := min (min h lo₁) lo₂
  let hi := max (max h hi₁) hi₂
  have hbodyE := (KTMFlow.cleanRunsTo_iff.mp hbody).mono_band (lo' := lo) (hi' := hi)
    (le_trans (min_le_left _ _) (min_le_right _ _))
    (le_trans (le_max_right _ _) (le_max_left _ _))
  have hrestE := (KTMFlow.cleanRunsTo_iff.mp hrest).mono_band (lo' := lo) (hi' := hi)
    (min_le_right _ _) (le_max_right _ _)
  have hnext := cleanEval_while_body rDefault cond body hbodyE hrestE
  rcases hcell : T h with g | a
  · rw [hcell] at hcond
    have hδ : (whileCellFlow rDefault cond body).delta (.inl ()) (.inl g) =
        some (body.flow.entry.elim (some (.inl ())) (fun s => some (.inr s)), .keep, ∅, .stay) := by
      simp [whileCellFlow, hcond]
    have hc : (whileCellFlow rDefault cond body).CleanExitStep (.inl ()) regs T h :=
      (KTMFlow.cleanExitStep_inl_iff hcell).mpr
        ⟨_, .keep, ∅, .stay, hδ, rfl, fun _ _ h' => by cases h'⟩
    refine .step (le_trans (min_le_left _ _) (min_le_left _ _))
      (le_trans (le_max_left _ _) (le_max_left _ _)) hc ?_
    rw [KTMFlow.stepAbs_inl hcell hδ (fun _ _ h' => by cases h')]
    simpa only [KTMFlow.writeSymTape_eq, KTMShift.delta_stay, add_zero] using hnext
  · rw [hcell] at hcond
    have hδ (b : Bool) : (whileCellFlow rDefault cond body).delta (.inl ()) (.inr b) =
        some (body.flow.entry.elim (some (.inl ())) (fun s => some (.inr s)), .keep, ∅, .stay) := by
      simp [whileCellFlow, hcond]
    have hc : (whileCellFlow rDefault cond body).CleanExitStep (.inl ()) regs T h :=
      (KTMFlow.cleanExitStep_inr_iff hcell).mpr fun b _ => ⟨_, .keep, ∅, .stay, hδ b⟩
    refine .step (le_trans (min_le_left _ _) (min_le_left _ _))
      (le_trans (le_max_left _ _) (le_max_left _ _)) hc ?_
    rw [KTMFlow.stepAbs_inr hcell decide_eq_true_iff (hδ _)]
    have hT : Function.update T h (.inr a) = T := by
      funext i; by_cases hi' : i = h
      · subst hi'; simp [hcell]
      · simp [hi']
    simpa only [KTMFlow.writeKCell_eq, hT, KTMShift.delta_stay, add_zero,
      Finset.notMem_empty, ↓reduceIte] using hnext

end KTMProg

end Papers.arxiv_2502_12939
