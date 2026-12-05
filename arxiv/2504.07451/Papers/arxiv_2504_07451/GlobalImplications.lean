module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Westerhout, Xin Guo, Hien Duy Nguyen,
   "Continuity conditions weaker than lower semi-continuity", arXiv:2504.07451,
   https://arxiv.org/abs/2504.07451v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07451.PointwiseImplications

/-!
# Continuity Conditions Weaker Than Lower Semi-Continuity: Global Implications

This module formalizes all global unconditional, first-countable, and conditional implications
between the 27 generalized lower semi-continuity conditions over the entire domain from Jacob
Westerhout, Xin Guo, and Hien Duy Nguyen, *"Continuity conditions weaker than lower
semi-continuity"* (`arXiv:2504.07451v1`).

Specifically, we formalize:
- **Unconditional global implications**: all direct and transitive implications lifting the
  pointwise hierarchy (`IsLSC`, `IsSLSC`, `IsLPC`, `IsSLPC`, `IsWLC`, `IsSWLC`, `IsLQC`, `IsSLQC`,
  `IsPLC`, `IsSPLC`, `IsSM`, `IsLM`, `IsLSCA`, `IsDSC`, `IsNonTrivDSC`, `IsSDSC`, `IsBLSCA`,
  `IsBSLSCA`, `IsRGI`, `IsISLSC`, `IsQRGI`, `IsSQRGI`, `IsTLC`, `IsSTLC`, `IsTWLC`, `IsSTWLC`),
  including `isLM_iff_isLSCA` and the `[T1Space X]` repairs into `IsDSC`.
- **Uniformly below (`UBLSCA` and `UBSLSCA`) implications and properness repairs**:
  `IsSM.isUBLSCA`, `IsLM.isUBSLSCA`, `IsLSCA.isUBSLSCA`, `IsUBLSCA.isUBSLSCA`,
  `IsUBLSCA.isBLSCA`, `IsUBSLSCA.isBSLSCA`, their downstream consequences, and the properness
  repairs `(⨅ z, f z) < ⊤` for implications into `IsUBLSCA`, `IsUBSLSCA`, `IsBLSCA`, and
  `IsBSLSCA`.
- **First-countable global implications**: global implications holding under
  `[FirstCountableTopology X]`, including `IsUBSLSCA.isUBLSCA`, `IsSLSC.isLSC`, `IsSLPC.isLPC`,
  `IsSWLC.isWLC`, `IsSLQC.isLQC`, `IsSPLC.isPLC`, `IsLM.isSM`, `IsLSCA.isSM`,
  `IsSDSC.isNonTrivDSC` (and `IsSDSC.isDSC` under `[T1Space X]`), `IsBSLSCA.isBLSCA`,
  `IsISLSC.isRGI`, `isQRGI_iff_isSQRGI`, `IsSTLC.isTLC`, `isTWLC_iff_isSTWLC`, and
  `IsUBSLSCA.isSTWLC`.
- **Conditional global implications**: global implications under absence of jumps (`¬ HasJump f`),
  empty minimizer set (`argmin f = ∅`), existence of a global convergent minimizing sequence or
  net, and the global $N_1^*$ disjunction.

## Main declarations

- Unconditional global implications: `IsLSC.isLPC`, `IsLSC.isSLSC`, `IsLSC.isSM`, `IsLSC.isRGI`,
  `IsLPC.isWLC`, `IsLPC.isSM`, `IsLPC.isDSC`, `IsLPC.isRGI`, `IsLPC.isTLC`, `IsWLC.isLQC`,
  `IsWLC.isPLC`, `IsLQC.isPLC`, `IsLQC.isQRGI`, `IsPLC.isNonTrivDSC`, `IsPLC.isDSC`,
  `IsPLC.isQRGI`, `IsSPLC.isSDSC`, `IsSPLC.isSQRGI`, `IsSPLC.isSTWLC`, `IsSM.isDSC`,
  `IsSM.isRGI`, `isLM_iff_isLSCA`, `IsLSCA.isSDSC`, `IsLSCA.isISLSC`, `IsNonTrivDSC.isQRGI`,
  `IsSDSC.isSQRGI`, `IsBLSCA.isRGI`, `IsBSLSCA.isISLSC`, `IsRGI.isQRGI`, `IsRGI.isISLSC`,
  `IsRGI.isTLC`, `IsISLSC.isSQRGI`, `IsQRGI.isTWLC`, `IsTLC.isTWLC`, `IsTLC.isSTLC`,
  `IsSTLC.isSTWLC`, `IsTWLC.isSTWLC`.
- `UBLSCA` and `UBSLSCA` implications and properness repairs: `IsSM.isUBLSCA`,
  `IsLM.isUBSLSCA`, `IsLSCA.isUBSLSCA`, `IsUBLSCA.isUBSLSCA`, `IsUBLSCA.isBLSCA`,
  `IsUBLSCA.isBSLSCA`, `IsUBLSCA.isRGI`, `IsUBLSCA.isQRGI`, `IsUBLSCA.isISLSC`,
  `IsUBLSCA.isSQRGI`, `IsUBLSCA.isTLC`, `IsUBLSCA.isSTLC`, `IsUBLSCA.isTWLC`,
  `IsUBLSCA.isSTWLC`, `IsUBSLSCA.isBSLSCA`, `IsUBSLSCA.isISLSC`, `IsUBSLSCA.isSQRGI`,
  `IsSM.isBLSCA`, `IsRGI.isBLSCA`, `IsLSCA.isBSLSCA`, `IsLM.isBSLSCA`.
- First-countable global implications: `IsSLSC.isLSC`, `IsSLPC.isLPC`, `IsSWLC.isWLC`,
  `IsSLQC.isLQC`, `IsSPLC.isPLC`, `IsLM.isSM`, `IsLSCA.isSM`, `IsSDSC.isNonTrivDSC`,
  `IsSDSC.isDSC`, `IsUBSLSCA.isUBLSCA`, `IsBSLSCA.isBLSCA`, `IsISLSC.isRGI`,
  `IsISLSC.isBSLSCA`, `IsISLSC.isBLSCA`, `isQRGI_iff_isSQRGI`, `IsSTLC.isTLC`,
  `isTWLC_iff_isSTWLC`, `IsSQRGI.isSTWLC`, `IsISLSC.isSTWLC`, `IsBSLSCA.isSTWLC`,
  `IsUBSLSCA.isSTWLC`.
- Conditional global implications: `IsPLC.isLPC_of_not_hasJump`,
  `IsSPLC.isSLPC_of_not_hasJump`, `IsTWLC.isBLSCA_of_argmin_eq_empty`,
  `IsSTWLC.isBSLSCA_of_argmin_eq_empty`, `IsSQRGI.isSTWLC_of_exists_minimizingSeq`,
  `IsSQRGI.isTWLC_of_exists_minimizingSeq`, `IsSTWLC.isTWLC_of_exists_minimizingSeq`,
  `IsISLSC.isSTWLC_of_exists_minimizingSeq`, `IsISLSC.isTWLC_of_exists_minimizingSeq`,
  `IsBSLSCA.isSTWLC_of_exists_minimizingSeq`, `IsBSLSCA.isTWLC_of_exists_minimizingSeq`,
  `IsSDSC.isSTWLC_of_exists_minimizingSeq`, `IsSDSC.isTWLC_of_exists_minimizingSeq`,
  `IsRGI.isTWLC_of_exists_minimizingNet`, `IsBLSCA.isTWLC_of_exists_minimizingNet`,
  `IsSTWLC.isTWLC_of_firstCountable_or_minimizingSeq`,
  `IsSQRGI.isTWLC_of_firstCountable_or_minimizingSeq`,
  `IsISLSC.isTWLC_of_firstCountable_or_minimizingSeq`.

## Source correspondence

- Source file: `main.tex` (Section 4.2 and Figure 2).

## Formalization Notes

- On non-$T_1$ spaces, `IsPLC` and `IsSDSC + N₁` imply `IsNonTrivDSC` unconditionally and require
  `[T1Space X]` for `IsDSC` (`erratum1Fun`).
- When `⨅ z, f z = ⊤`, the interval `(⨅ z, f z, ∞]` is empty, so global implications from `IsSM`,
  `IsLPC`, `IsLSC`, `IsLM`, `IsLSCA`, `IsSLPC`, `IsSLSC`, `IsRGI`, and `IsISLSC + N₁` into
  `IsUBLSCA`, `IsUBSLSCA`, `IsBLSCA`, and `IsBSLSCA` require `(⨅ z, f z) < ⊤` (`erratum2Fun`).
- On non-first-countable spaces without a convergent minimizing sequence, `IsUBSLSCA`, `IsBSLSCA`,
  `IsISLSC`, `IsSQRGI`, `IsSDSC`, `IsLSCA`, and `IsLM` do not imply `IsSTWLC` (`cex5Fun`,
  `cex8Fun`); the implication into `IsSTWLC` and `IsTWLC` holds under `[FirstCountableTopology X]`
  or the global $N_1^*$ condition.
-/

@[expose] public section

namespace Papers.arxiv_2504_07451

open Filter Function Set Topology

universe u v

/-! ### 1. Private Helpers -/

section Helpers

private def ULiftNat : Type u := ULift.{u} ℕ

private instance : Preorder ULiftNat.{u} where
  le a b := a.down ≤ b.down
  lt a b := a.down < b.down
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge

private instance : IsDirectedOrder ULiftNat.{u} where
  directed a b := ⟨⟨max a.down b.down⟩, Nat.le_max_left _ _, Nat.le_max_right _ _⟩

private instance : Nonempty ULiftNat.{u} := ⟨⟨0⟩⟩

private theorem tendsto_uLiftNat_down :
    Tendsto (fun n : ULiftNat.{u} ↦ n.down) atTop atTop :=
  tendsto_atTop_atTop.mpr fun n ↦ ⟨⟨n⟩, fun _ hk ↦ hk⟩

private theorem isTWLC_of_mem_argmin {X : Type*} [TopologicalSpace X] {f : X → EReal}
    {y : X} (hy : y ∈ argmin f) : IsTWLC f := by
  rw [mem_argmin_iff] at hy
  rw [isTWLC_def]
  intro x
  rw [isTWLCAt_iff_forall_mem]
  exact ⟨y, Set.univ, univ_mem, fun z _ ↦ hy.symm ▸ iInf_le f z⟩

end Helpers

/-! ### 2. Unconditional Global Implications -/

section UnconditionalGlobalImplications

variable {X : Type u} [TopologicalSpace X] {f : X → EReal}

/-! #### 2.1 From `IsLSC` and `IsSLSC` -/

/-- Global `LSC` implies global `LPC`. -/
theorem IsLSC.isLPC (hf : IsLSC f) : IsLPC f := by
  rw [isLSC_def] at hf; rw [isLPC_def]; exact fun x ↦ (hf x).isLPCAt

/-- Global `LSC` implies global `SLSC`. -/
theorem IsLSC.isSLSC (hf : IsLSC f) : IsSLSC f := by
  rw [isLSC_def] at hf; rw [isSLSC_def]; exact fun x ↦ (hf x).isSLSCAt

/-- Global `SLSC` implies global `SLPC`. -/
theorem IsSLSC.isSLPC (hf : IsSLSC f) : IsSLPC f := by
  rw [isSLSC_def] at hf; rw [isSLPC_def]; exact fun x ↦ (hf x).isSLPCAt

/-- Global `SLSC` implies global `LSCA`. -/
theorem IsSLSC.isLSCA (hf : IsSLSC f) : IsLSCA f := by
  rw [isSLSC_def] at hf; rw [isLSCA_def]; exact fun x ↦ (hf x).isLSCAAt

/-- Global `LSC` implies global `LSCA`. -/
theorem IsLSC.isLSCA (hf : IsLSC f) : IsLSCA f := hf.isSLSC.isLSCA

/-! #### 2.2 From `IsLPC` and `IsSLPC` -/

/-- Global `LPC` implies global `WLC`. -/
theorem IsLPC.isWLC (hf : IsLPC f) : IsWLC f := by
  rw [isLPC_def] at hf; rw [isWLC_def]; exact fun x ↦ (hf x).isWLCAt

/-- Global `LPC` implies global `SLPC`. -/
theorem IsLPC.isSLPC (hf : IsLPC f) : IsSLPC f := by
  rw [isLPC_def] at hf; rw [isSLPC_def]; exact fun x ↦ (hf x).isSLPCAt

/-- Global `LPC` implies global `SM`. -/
theorem IsLPC.isSM (hf : IsLPC f) : IsSM f := by
  rw [isLPC_def] at hf; rw [isSM_def]; exact fun x ↦ (hf x).isSMAt

/-- Global `LSC` implies global `SM`. -/
theorem IsLSC.isSM (hf : IsLSC f) : IsSM f := hf.isLPC.isSM

/-- Global `LPC` implies global `RGI`. -/
theorem IsLPC.isRGI (hf : IsLPC f) : IsRGI f := by
  rw [isLPC_def] at hf; rw [isRGI_def]; exact fun x ↦ (hf x).isRGIAt

/-- Global `LSC` implies global `RGI`. -/
theorem IsLSC.isRGI (hf : IsLSC f) : IsRGI f := hf.isLPC.isRGI

/-- Global `SLPC` implies global `SWLC`. -/
theorem IsSLPC.isSWLC (hf : IsSLPC f) : IsSWLC f := by
  rw [isSLPC_def] at hf; rw [isSWLC_def]; exact fun x ↦ (hf x).isSWLCAt

/-- Global `SLPC` implies global `LM`. -/
theorem IsSLPC.isLM (hf : IsSLPC f) : IsLM f := by
  rw [isSLPC_def] at hf; rw [isLM_def]; exact fun x ↦ (hf x).isLMAt

/-- Global `SLPC` implies global `LSCA`. -/
theorem IsSLPC.isLSCA (hf : IsSLPC f) : IsLSCA f := by
  rw [isSLPC_def] at hf; rw [isLSCA_def]; exact fun x ↦ (hf x).isLSCAAt

/-- Global `SLPC` implies global `ISLSC`. -/
theorem IsSLPC.isISLSC (hf : IsSLPC f) : IsISLSC f := by
  rw [isSLPC_def] at hf; rw [isISLSC_def]; exact fun x ↦ (hf x).isISLSCAt

/-- Global `SLSC` implies global `ISLSC`. -/
theorem IsSLSC.isISLSC (hf : IsSLSC f) : IsISLSC f := hf.isSLPC.isISLSC

/-- Global `SLPC` implies global `STLC`. -/
theorem IsSLPC.isSTLC (hf : IsSLPC f) : IsSTLC f := by
  rw [isSLPC_def] at hf; rw [isSTLC_def]; exact fun x ↦ (hf x).isSTLCAt

/-! #### 2.3 From `IsWLC`, `IsSWLC`, `IsLQC`, `IsSLQC`, `IsPLC`, and `IsSPLC` -/

/-- Global `WLC` implies global `LQC`. -/
theorem IsWLC.isLQC (hf : IsWLC f) : IsLQC f := by
  rw [isWLC_def] at hf; rw [isLQC_def]; exact fun x ↦ (hf x).isLQCAt

/-- Global `WLC` implies global `SWLC`. -/
theorem IsWLC.isSWLC (hf : IsWLC f) : IsSWLC f := by
  rw [isWLC_def] at hf; rw [isSWLC_def]; exact fun x ↦ (hf x).isSWLCAt

/-- Global `WLC` implies global `PLC`. -/
theorem IsWLC.isPLC (hf : IsWLC f) : IsPLC f := by
  rw [isWLC_def] at hf; rw [isPLC_def]; exact fun x ↦ (hf x).isPLCAt

/-- Global `SWLC` implies global `SLQC`. -/
theorem IsSWLC.isSLQC (hf : IsSWLC f) : IsSLQC f := by
  rw [isSWLC_def] at hf; rw [isSLQC_def]; exact fun x ↦ (hf x).isSLQCAt

/-- Global `SWLC` implies global `SPLC`. -/
theorem IsSWLC.isSPLC (hf : IsSWLC f) : IsSPLC f := by
  rw [isSWLC_def] at hf; rw [isSPLC_def]; exact fun x ↦ (hf x).isSPLCAt

/-- Global `SLPC` implies global `SPLC`. -/
theorem IsSLPC.isSPLC (hf : IsSLPC f) : IsSPLC f := hf.isSWLC.isSPLC

/-- Global `LQC` implies global `SLQC`. -/
theorem IsLQC.isSLQC (hf : IsLQC f) : IsSLQC f := by
  rw [isLQC_def] at hf; rw [isSLQC_def]; exact fun x ↦ (hf x).isSLQCAt

/-- Global `LQC` implies global `PLC`. -/
theorem IsLQC.isPLC (hf : IsLQC f) : IsPLC f := by
  rw [isLQC_def] at hf; rw [isPLC_def]; exact fun x ↦ (hf x).isPLCAt

/-- Global `LQC` implies global `QRGI`. -/
theorem IsLQC.isQRGI (hf : IsLQC f) : IsQRGI f := by
  rw [isLQC_def] at hf; rw [isQRGI_def]; exact fun x ↦ (hf x).isQRGIAt

/-- Global `SLQC` implies global `SPLC`. -/
theorem IsSLQC.isSPLC (hf : IsSLQC f) : IsSPLC f := by
  rw [isSLQC_def] at hf; rw [isSPLC_def]; exact fun x ↦ (hf x).isSPLCAt

/-- Global `SLQC` implies global `SQRGI`. -/
theorem IsSLQC.isSQRGI (hf : IsSLQC f) : IsSQRGI f := by
  rw [isSLQC_def] at hf; rw [isSQRGI_def]; exact fun x ↦ (hf x).isSQRGIAt

/-- Global `PLC` implies global `SPLC`. -/
theorem IsPLC.isSPLC (hf : IsPLC f) : IsSPLC f := by
  rw [isPLC_def] at hf; rw [isSPLC_def]; exact fun x ↦ (hf x).isSPLCAt

/-- Global `PLC` implies non-trivial global `DSC`. -/
theorem IsPLC.isNonTrivDSC (hf : IsPLC f) : IsNonTrivDSC f := by
  rw [isPLC_def] at hf; rw [isNonTrivDSC_def]; exact fun x ↦ (hf x).isNonTrivDSCAt

/-- Global `WLC` implies non-trivial global `DSC`. -/
theorem IsWLC.isNonTrivDSC (hf : IsWLC f) : IsNonTrivDSC f := hf.isPLC.isNonTrivDSC

/-- Global `LQC` implies non-trivial global `DSC`. -/
theorem IsLQC.isNonTrivDSC (hf : IsLQC f) : IsNonTrivDSC f := hf.isPLC.isNonTrivDSC

/-- Global `PLC` implies global `QRGI`. -/
theorem IsPLC.isQRGI (hf : IsPLC f) : IsQRGI f := by
  rw [isPLC_def] at hf; rw [isQRGI_def]; exact fun x ↦ (hf x).isQRGIAt

/-- Global `SPLC` implies global `SDSC`. -/
theorem IsSPLC.isSDSC (hf : IsSPLC f) : IsSDSC f := by
  rw [isSPLC_def] at hf; rw [isSDSC_def]; exact fun x ↦ (hf x).isSDSCAt

/-- Global `SPLC` implies global `SQRGI`. -/
theorem IsSPLC.isSQRGI (hf : IsSPLC f) : IsSQRGI f := by
  rw [isSPLC_def] at hf; rw [isSQRGI_def]; exact fun x ↦ (hf x).isSQRGIAt

/-- Global `SPLC` implies global `STWLC`. -/
theorem IsSPLC.isSTWLC (hf : IsSPLC f) : IsSTWLC f := by
  rw [isSPLC_def] at hf; rw [isSTWLC_def]; exact fun x ↦ (hf x).isSTWLCAt

/-- Global `SLQC` implies global `STWLC`. -/
theorem IsSLQC.isSTWLC (hf : IsSLQC f) : IsSTWLC f := hf.isSPLC.isSTWLC

/-- Global `SLPC` implies global `STWLC`. -/
theorem IsSLPC.isSTWLC (hf : IsSLPC f) : IsSTWLC f := hf.isSPLC.isSTWLC

/-! #### 2.4 From `IsSM`, `IsLM`, `IsLSCA`, `IsDSC`, `IsNonTrivDSC`, and `IsSDSC` -/

/-- Global `SM` implies global `DSC`. -/
theorem IsSM.isDSC (hf : IsSM f) : IsDSC f := by
  rw [isSM_def] at hf; rw [isDSC_def]; exact fun x ↦ IsSMAt.isDSCAt (hf x)

/-- Global `DSC` implies non-trivial global `DSC`. -/
theorem IsDSC.isNonTrivDSC (hf : IsDSC f) : IsNonTrivDSC f := by
  rw [isDSC_def] at hf; rw [isNonTrivDSC_def]; exact fun x ↦ IsDSCAt.isNonTrivDSCAt (hf x)

/-- Global `SM` implies non-trivial global `DSC`. -/
theorem IsSM.isNonTrivDSC (hf : IsSM f) : IsNonTrivDSC f := hf.isDSC.isNonTrivDSC

/-- Global `LPC` implies global `DSC`. -/
theorem IsLPC.isDSC (hf : IsLPC f) : IsDSC f := hf.isSM.isDSC

/-- Global `LPC` implies non-trivial global `DSC`. -/
theorem IsLPC.isNonTrivDSC (hf : IsLPC f) : IsNonTrivDSC f := hf.isDSC.isNonTrivDSC

/-- On a $T_1$ space, non-trivial global `DSC` implies global `DSC`. -/
theorem IsNonTrivDSC.isDSC [T1Space X] (hf : IsNonTrivDSC f) : IsDSC f := by
  rw [isNonTrivDSC_def] at hf; rw [isDSC_def]; exact fun x ↦ IsNonTrivDSCAt.isDSCAt (hf x)

/-- On a $T_1$ space, global `PLC` implies global `DSC`. -/
theorem IsPLC.isDSC [T1Space X] (hf : IsPLC f) : IsDSC f := hf.isNonTrivDSC.isDSC

/-- On a $T_1$ space, global `WLC` implies global `DSC`. -/
theorem IsWLC.isDSC [T1Space X] (hf : IsWLC f) : IsDSC f := hf.isPLC.isDSC

/-- On a $T_1$ space, global `LQC` implies global `DSC`. -/
theorem IsLQC.isDSC [T1Space X] (hf : IsLQC f) : IsDSC f := hf.isPLC.isDSC

/-- Global `SM` implies global `LM`. -/
theorem IsSM.isLM (hf : IsSM f) : IsLM f := by
  rw [isSM_def] at hf; rw [isLM_def]; exact fun x ↦ IsSMAt.isLMAt (hf x)

/-- Global `LM` and global `LSCA` are equivalent. -/
theorem isLM_iff_isLSCA : IsLM f ↔ IsLSCA f := by
  rw [isLM_def, isLSCA_def]
  exact forall_congr' fun _ ↦ isLMAt_iff_isLSCAAt

/-- Global `LM` implies global `LSCA`. -/
theorem IsLM.isLSCA (hf : IsLM f) : IsLSCA f := isLM_iff_isLSCA.mp hf

/-- Global `LSCA` implies global `LM`. -/
theorem IsLSCA.isLM (hf : IsLSCA f) : IsLM f := isLM_iff_isLSCA.mpr hf

/-- Global `SM` implies global `LSCA`. -/
theorem IsSM.isLSCA (hf : IsSM f) : IsLSCA f := hf.isLM.isLSCA

/-- Global `LM` implies global `SDSC`. -/
theorem IsLM.isSDSC (hf : IsLM f) : IsSDSC f := by
  rw [isLM_def] at hf; rw [isSDSC_def]; exact fun x ↦ (hf x).isSDSCAt

/-- Global `LSCA` implies global `SDSC`. -/
theorem IsLSCA.isSDSC (hf : IsLSCA f) : IsSDSC f := hf.isLM.isSDSC

/-- Non-trivial global `DSC` implies global `SDSC`. -/
theorem IsNonTrivDSC.isSDSC (hf : IsNonTrivDSC f) : IsSDSC f := by
  rw [isNonTrivDSC_def] at hf; rw [isSDSC_def]; exact fun x ↦ IsNonTrivDSCAt.isSDSCAt (hf x)

/-- Global `DSC` implies global `SDSC`. -/
theorem IsDSC.isSDSC (hf : IsDSC f) : IsSDSC f := hf.isNonTrivDSC.isSDSC

/-- Non-trivial global `DSC` implies global `QRGI`. -/
theorem IsNonTrivDSC.isQRGI (hf : IsNonTrivDSC f) : IsQRGI f := by
  rw [isNonTrivDSC_def] at hf; rw [isQRGI_def]; exact fun x ↦ IsNonTrivDSCAt.isQRGIAt (hf x)

/-- Global `DSC` implies global `QRGI`. -/
theorem IsDSC.isQRGI (hf : IsDSC f) : IsQRGI f := hf.isNonTrivDSC.isQRGI

/-- Global `SDSC` implies global `SQRGI`. -/
theorem IsSDSC.isSQRGI (hf : IsSDSC f) : IsSQRGI f := by
  rw [isSDSC_def] at hf; rw [isSQRGI_def]; exact fun x ↦ (hf x).isSQRGIAt

/-! #### 2.5 From `IsBLSCA`, `IsBSLSCA`, `IsRGI`, `IsISLSC`, `IsQRGI`, `IsTLC`, `IsSTLC`, and
`IsTWLC` -/

/-- Global `BLSCA` implies global `BSLSCA`. -/
theorem IsBLSCA.isBSLSCA (hf : IsBLSCA f) : IsBSLSCA f := by
  rw [isBLSCA_def] at hf; rw [isBSLSCA_def]; exact fun x ↦ (hf x).isBSLSCAAt

/-- Global `BLSCA` implies global `RGI`. -/
theorem IsBLSCA.isRGI (hf : IsBLSCA f) : IsRGI f := by
  rw [isBLSCA_def] at hf; rw [isRGI_def]; exact fun x ↦ (hf x).isRGIAt

/-- Global `SM` implies global `RGI`. -/
theorem IsSM.isRGI (hf : IsSM f) : IsRGI f := by
  rw [isSM_def] at hf; rw [isRGI_def]; exact fun x ↦ IsSMAt.isRGIAt (hf x)

/-- Global `BSLSCA` implies global `ISLSC`. -/
theorem IsBSLSCA.isISLSC (hf : IsBSLSCA f) : IsISLSC f := by
  rw [isBSLSCA_def] at hf; rw [isISLSC_def]; exact fun x ↦ (hf x).isISLSCAt

/-- Global `LSCA` implies global `ISLSC`. -/
theorem IsLSCA.isISLSC (hf : IsLSCA f) : IsISLSC f := by
  rw [isLSCA_def] at hf; rw [isISLSC_def]; exact fun x ↦ (hf x).isISLSCAt

/-- Global `LM` implies global `ISLSC`. -/
theorem IsLM.isISLSC (hf : IsLM f) : IsISLSC f := hf.isLSCA.isISLSC

/-- Global `RGI` implies global `QRGI`. -/
theorem IsRGI.isQRGI (hf : IsRGI f) : IsQRGI f := by
  rw [isRGI_def] at hf; rw [isQRGI_def]; exact fun x ↦ (hf x).isQRGIAt

/-- Global `RGI` implies global `ISLSC`. -/
theorem IsRGI.isISLSC (hf : IsRGI f) : IsISLSC f := by
  rw [isRGI_def] at hf; rw [isISLSC_def]; exact fun x ↦ (hf x).isISLSCAt

/-- Global `RGI` implies global `TLC`. -/
theorem IsRGI.isTLC (hf : IsRGI f) : IsTLC f := by
  rw [isRGI_def] at hf; rw [isTLC_def]; exact fun x ↦ (hf x).isTLCAt

/-- Global `LPC` implies global `TLC`. -/
theorem IsLPC.isTLC (hf : IsLPC f) : IsTLC f := hf.isRGI.isTLC

/-- Global `ISLSC` implies global `SQRGI`. -/
theorem IsISLSC.isSQRGI (hf : IsISLSC f) : IsSQRGI f := by
  rw [isISLSC_def] at hf; rw [isSQRGI_def]; exact fun x ↦ (hf x).isSQRGIAt

/-- Global `BSLSCA` implies global `SQRGI`. -/
theorem IsBSLSCA.isSQRGI (hf : IsBSLSCA f) : IsSQRGI f := hf.isISLSC.isSQRGI

/-- Global `QRGI` implies global `TWLC`. -/
theorem IsQRGI.isTWLC (hf : IsQRGI f) : IsTWLC f := by
  rw [isQRGI_def] at hf; rw [isTWLC_def]; exact fun x ↦ (hf x).isTWLCAt

/-- Global `PLC` implies global `TWLC`. -/
theorem IsPLC.isTWLC (hf : IsPLC f) : IsTWLC f := hf.isQRGI.isTWLC

/-- Global `LQC` implies global `TWLC`. -/
theorem IsLQC.isTWLC (hf : IsLQC f) : IsTWLC f := hf.isQRGI.isTWLC

/-- Global `WLC` implies global `TWLC`. -/
theorem IsWLC.isTWLC (hf : IsWLC f) : IsTWLC f := hf.isPLC.isTWLC

/-- Global `NonTrivDSC` implies global `TWLC`. -/
theorem IsNonTrivDSC.isTWLC (hf : IsNonTrivDSC f) : IsTWLC f := hf.isQRGI.isTWLC

/-- Global `DSC` implies global `TWLC`. -/
theorem IsDSC.isTWLC (hf : IsDSC f) : IsTWLC f := hf.isQRGI.isTWLC

/-- Global `BLSCA` implies global `QRGI`. -/
theorem IsBLSCA.isQRGI (hf : IsBLSCA f) : IsQRGI f := hf.isRGI.isQRGI

/-- Global `BLSCA` implies global `ISLSC`. -/
theorem IsBLSCA.isISLSC (hf : IsBLSCA f) : IsISLSC f := hf.isRGI.isISLSC

/-- Global `BLSCA` implies global `SQRGI`. -/
theorem IsBLSCA.isSQRGI (hf : IsBLSCA f) : IsSQRGI f := hf.isISLSC.isSQRGI

/-- Global `BLSCA` implies global `TLC`. -/
theorem IsBLSCA.isTLC (hf : IsBLSCA f) : IsTLC f := hf.isRGI.isTLC

/-- Global `BLSCA` implies global `TWLC`. -/
theorem IsBLSCA.isTWLC (hf : IsBLSCA f) : IsTWLC f := hf.isRGI.isQRGI.isTWLC

/-- Global `RGI` implies global `TWLC`. -/
theorem IsRGI.isTWLC (hf : IsRGI f) : IsTWLC f := hf.isQRGI.isTWLC

/-- Global `TLC` implies global `TWLC`. -/
theorem IsTLC.isTWLC (hf : IsTLC f) : IsTWLC f := by
  rw [isTLC_def] at hf; rw [isTWLC_def]; exact fun x ↦ (hf x).isTWLCAt

/-- Global `TLC` implies global `STLC`. -/
theorem IsTLC.isSTLC (hf : IsTLC f) : IsSTLC f := by
  rw [isTLC_def] at hf; rw [isSTLC_def]; exact fun x ↦ (hf x).isSTLCAt

/-- Global `BLSCA` implies global `STLC`. -/
theorem IsBLSCA.isSTLC (hf : IsBLSCA f) : IsSTLC f := hf.isTLC.isSTLC

/-- Global `RGI` implies global `STLC`. -/
theorem IsRGI.isSTLC (hf : IsRGI f) : IsSTLC f := hf.isTLC.isSTLC

/-- Global `LPC` implies global `STLC`. -/
theorem IsLPC.isSTLC (hf : IsLPC f) : IsSTLC f := hf.isTLC.isSTLC

/-- Global `STLC` implies global `STWLC`. -/
theorem IsSTLC.isSTWLC (hf : IsSTLC f) : IsSTWLC f := by
  rw [isSTLC_def] at hf; rw [isSTWLC_def]; exact fun x ↦ (hf x).isSTWLCAt

/-- Global `TWLC` implies global `STWLC`. -/
theorem IsTWLC.isSTWLC (hf : IsTWLC f) : IsSTWLC f := by
  rw [isTWLC_def] at hf; rw [isSTWLC_def]; exact fun x ↦ (hf x).isSTWLCAt

/-- Global `TLC` implies global `STWLC`. -/
theorem IsTLC.isSTWLC (hf : IsTLC f) : IsSTWLC f := hf.isTWLC.isSTWLC

/-- Global `QRGI` implies global `STWLC`. -/
theorem IsQRGI.isSTWLC (hf : IsQRGI f) : IsSTWLC f := hf.isTWLC.isSTWLC

/-- Global `BLSCA` implies global `STWLC`. -/
theorem IsBLSCA.isSTWLC (hf : IsBLSCA f) : IsSTWLC f := hf.isTWLC.isSTWLC

/-- Global `RGI` implies global `STWLC`. -/
theorem IsRGI.isSTWLC (hf : IsRGI f) : IsSTWLC f := hf.isTWLC.isSTWLC

/-- Global `DSC` implies global `STWLC`. -/
theorem IsDSC.isSTWLC (hf : IsDSC f) : IsSTWLC f := hf.isTWLC.isSTWLC

/-- Global `NonTrivDSC` implies global `STWLC`. -/
theorem IsNonTrivDSC.isSTWLC (hf : IsNonTrivDSC f) : IsSTWLC f := hf.isTWLC.isSTWLC

/-- Global `PLC` implies global `STWLC`. -/
theorem IsPLC.isSTWLC (hf : IsPLC f) : IsSTWLC f := hf.isTWLC.isSTWLC

/-- Global `LQC` implies global `STWLC`. -/
theorem IsLQC.isSTWLC (hf : IsLQC f) : IsSTWLC f := hf.isTWLC.isSTWLC

/-- Global `WLC` implies global `STWLC`. -/
theorem IsWLC.isSTWLC (hf : IsWLC f) : IsSTWLC f := hf.isTWLC.isSTWLC

/-! #### 2.6 Key Transitive Unconditional Global Implications -/

/-- Global `LSC` implies global `WLC`. -/
theorem IsLSC.isWLC (hf : IsLSC f) : IsWLC f := hf.isLPC.isWLC
/-- Global `LSC` implies global `SLPC`. -/
theorem IsLSC.isSLPC (hf : IsLSC f) : IsSLPC f := hf.isLPC.isSLPC
/-- Global `LSC` implies global `SWLC`. -/
theorem IsLSC.isSWLC (hf : IsLSC f) : IsSWLC f := hf.isWLC.isSWLC
/-- Global `LSC` implies global `LQC`. -/
theorem IsLSC.isLQC (hf : IsLSC f) : IsLQC f := hf.isWLC.isLQC
/-- Global `LSC` implies global `SLQC`. -/
theorem IsLSC.isSLQC (hf : IsLSC f) : IsSLQC f := hf.isLQC.isSLQC
/-- Global `LSC` implies global `PLC`. -/
theorem IsLSC.isPLC (hf : IsLSC f) : IsPLC f := hf.isWLC.isPLC
/-- Global `LSC` implies global `SPLC`. -/
theorem IsLSC.isSPLC (hf : IsLSC f) : IsSPLC f := hf.isPLC.isSPLC
/-- Global `LSC` implies global `LM`. -/
theorem IsLSC.isLM (hf : IsLSC f) : IsLM f := hf.isSM.isLM
/-- Global `LSC` implies global `DSC`. -/
theorem IsLSC.isDSC (hf : IsLSC f) : IsDSC f := hf.isSM.isDSC
/-- Global `LSC` implies non-trivial global `DSC`. -/
theorem IsLSC.isNonTrivDSC (hf : IsLSC f) : IsNonTrivDSC f := hf.isSM.isNonTrivDSC
/-- Global `LSC` implies global `SDSC`. -/
theorem IsLSC.isSDSC (hf : IsLSC f) : IsSDSC f := hf.isDSC.isSDSC
/-- Global `LSC` implies global `ISLSC`. -/
theorem IsLSC.isISLSC (hf : IsLSC f) : IsISLSC f := hf.isRGI.isISLSC
/-- Global `LSC` implies global `QRGI`. -/
theorem IsLSC.isQRGI (hf : IsLSC f) : IsQRGI f := hf.isRGI.isQRGI
/-- Global `LSC` implies global `SQRGI`. -/
theorem IsLSC.isSQRGI (hf : IsLSC f) : IsSQRGI f := hf.isISLSC.isSQRGI
/-- Global `LSC` implies global `TLC`. -/
theorem IsLSC.isTLC (hf : IsLSC f) : IsTLC f := hf.isRGI.isTLC
/-- Global `LSC` implies global `STLC`. -/
theorem IsLSC.isSTLC (hf : IsLSC f) : IsSTLC f := hf.isTLC.isSTLC
/-- Global `LSC` implies global `TWLC`. -/
theorem IsLSC.isTWLC (hf : IsLSC f) : IsTWLC f := hf.isRGI.isTWLC
/-- Global `LSC` implies global `STWLC`. -/
theorem IsLSC.isSTWLC (hf : IsLSC f) : IsSTWLC f := hf.isTWLC.isSTWLC
/-- Global `LPC` implies global `SWLC`. -/
theorem IsLPC.isSWLC (hf : IsLPC f) : IsSWLC f := hf.isWLC.isSWLC
/-- Global `LPC` implies global `LQC`. -/
theorem IsLPC.isLQC (hf : IsLPC f) : IsLQC f := hf.isWLC.isLQC
/-- Global `LPC` implies global `SLQC`. -/
theorem IsLPC.isSLQC (hf : IsLPC f) : IsSLQC f := hf.isLQC.isSLQC
/-- Global `LPC` implies global `PLC`. -/
theorem IsLPC.isPLC (hf : IsLPC f) : IsPLC f := hf.isWLC.isPLC
/-- Global `LPC` implies global `SPLC`. -/
theorem IsLPC.isSPLC (hf : IsLPC f) : IsSPLC f := hf.isPLC.isSPLC
/-- Global `LPC` implies global `LM`. -/
theorem IsLPC.isLM (hf : IsLPC f) : IsLM f := hf.isSM.isLM
/-- Global `LPC` implies global `LSCA`. -/
theorem IsLPC.isLSCA (hf : IsLPC f) : IsLSCA f := hf.isSM.isLSCA
/-- Global `LPC` implies global `SDSC`. -/
theorem IsLPC.isSDSC (hf : IsLPC f) : IsSDSC f := hf.isDSC.isSDSC
/-- Global `LPC` implies global `ISLSC`. -/
theorem IsLPC.isISLSC (hf : IsLPC f) : IsISLSC f := hf.isRGI.isISLSC
/-- Global `LPC` implies global `QRGI`. -/
theorem IsLPC.isQRGI (hf : IsLPC f) : IsQRGI f := hf.isRGI.isQRGI
/-- Global `LPC` implies global `SQRGI`. -/
theorem IsLPC.isSQRGI (hf : IsLPC f) : IsSQRGI f := hf.isISLSC.isSQRGI
/-- Global `LPC` implies global `TWLC`. -/
theorem IsLPC.isTWLC (hf : IsLPC f) : IsTWLC f := hf.isRGI.isTWLC
/-- Global `LPC` implies global `STWLC`. -/
theorem IsLPC.isSTWLC (hf : IsLPC f) : IsSTWLC f := hf.isTWLC.isSTWLC
/-- Global `WLC` implies global `SLQC`. -/
theorem IsWLC.isSLQC (hf : IsWLC f) : IsSLQC f := hf.isLQC.isSLQC
/-- Global `WLC` implies global `SPLC`. -/
theorem IsWLC.isSPLC (hf : IsWLC f) : IsSPLC f := hf.isPLC.isSPLC
/-- Global `WLC` implies global `SDSC`. -/
theorem IsWLC.isSDSC (hf : IsWLC f) : IsSDSC f := hf.isSPLC.isSDSC
/-- Global `WLC` implies global `QRGI`. -/
theorem IsWLC.isQRGI (hf : IsWLC f) : IsQRGI f := hf.isPLC.isQRGI
/-- Global `WLC` implies global `SQRGI`. -/
theorem IsWLC.isSQRGI (hf : IsWLC f) : IsSQRGI f := hf.isSPLC.isSQRGI
/-- Global `LQC` implies global `SPLC`. -/
theorem IsLQC.isSPLC (hf : IsLQC f) : IsSPLC f := hf.isPLC.isSPLC
/-- Global `LQC` implies global `SDSC`. -/
theorem IsLQC.isSDSC (hf : IsLQC f) : IsSDSC f := hf.isSPLC.isSDSC
/-- Global `LQC` implies global `SQRGI`. -/
theorem IsLQC.isSQRGI (hf : IsLQC f) : IsSQRGI f := hf.isSPLC.isSQRGI
/-- Global `PLC` implies global `SDSC`. -/
theorem IsPLC.isSDSC (hf : IsPLC f) : IsSDSC f := hf.isSPLC.isSDSC
/-- Global `PLC` implies global `SQRGI`. -/
theorem IsPLC.isSQRGI (hf : IsPLC f) : IsSQRGI f := hf.isSPLC.isSQRGI
/-- Global `SM` implies global `SDSC`. -/
theorem IsSM.isSDSC (hf : IsSM f) : IsSDSC f := hf.isDSC.isSDSC
/-- Global `SM` implies global `ISLSC`. -/
theorem IsSM.isISLSC (hf : IsSM f) : IsISLSC f := hf.isRGI.isISLSC
/-- Global `SM` implies global `QRGI`. -/
theorem IsSM.isQRGI (hf : IsSM f) : IsQRGI f := hf.isRGI.isQRGI
/-- Global `SM` implies global `SQRGI`. -/
theorem IsSM.isSQRGI (hf : IsSM f) : IsSQRGI f := hf.isISLSC.isSQRGI
/-- Global `SM` implies global `TLC`. -/
theorem IsSM.isTLC (hf : IsSM f) : IsTLC f := hf.isRGI.isTLC
/-- Global `SM` implies global `STLC`. -/
theorem IsSM.isSTLC (hf : IsSM f) : IsSTLC f := hf.isTLC.isSTLC
/-- Global `SM` implies global `TWLC`. -/
theorem IsSM.isTWLC (hf : IsSM f) : IsTWLC f := hf.isRGI.isTWLC
/-- Global `SM` implies global `STWLC`. -/
theorem IsSM.isSTWLC (hf : IsSM f) : IsSTWLC f := hf.isTWLC.isSTWLC
/-- Global `RGI` implies global `SQRGI`. -/
theorem IsRGI.isSQRGI (hf : IsRGI f) : IsSQRGI f := hf.isISLSC.isSQRGI
/-- Global `SLSC` implies global `SWLC`. -/
theorem IsSLSC.isSWLC (hf : IsSLSC f) : IsSWLC f := hf.isSLPC.isSWLC
/-- Global `SLSC` implies global `SLQC`. -/
theorem IsSLSC.isSLQC (hf : IsSLSC f) : IsSLQC f := hf.isSWLC.isSLQC
/-- Global `SLSC` implies global `SPLC`. -/
theorem IsSLSC.isSPLC (hf : IsSLSC f) : IsSPLC f := hf.isSLPC.isSPLC
/-- Global `SLSC` implies global `LM`. -/
theorem IsSLSC.isLM (hf : IsSLSC f) : IsLM f := hf.isLSCA.isLM
/-- Global `SLSC` implies global `SDSC`. -/
theorem IsSLSC.isSDSC (hf : IsSLSC f) : IsSDSC f := hf.isLSCA.isSDSC
/-- Global `SLSC` implies global `SQRGI`. -/
theorem IsSLSC.isSQRGI (hf : IsSLSC f) : IsSQRGI f := hf.isISLSC.isSQRGI
/-- Global `SLSC` implies global `STLC`. -/
theorem IsSLSC.isSTLC (hf : IsSLSC f) : IsSTLC f := hf.isSLPC.isSTLC
/-- Global `SLSC` implies global `STWLC`. -/
theorem IsSLSC.isSTWLC (hf : IsSLSC f) : IsSTWLC f := hf.isSLPC.isSTWLC
/-- Global `SLPC` implies global `SLQC`. -/
theorem IsSLPC.isSLQC (hf : IsSLPC f) : IsSLQC f := hf.isSWLC.isSLQC
/-- Global `SLPC` implies global `SDSC`. -/
theorem IsSLPC.isSDSC (hf : IsSLPC f) : IsSDSC f := hf.isSPLC.isSDSC
/-- Global `SLPC` implies global `SQRGI`. -/
theorem IsSLPC.isSQRGI (hf : IsSLPC f) : IsSQRGI f := hf.isISLSC.isSQRGI
/-- Global `SWLC` implies global `SDSC`. -/
theorem IsSWLC.isSDSC (hf : IsSWLC f) : IsSDSC f := hf.isSPLC.isSDSC
/-- Global `SWLC` implies global `SQRGI`. -/
theorem IsSWLC.isSQRGI (hf : IsSWLC f) : IsSQRGI f := hf.isSPLC.isSQRGI
/-- Global `SWLC` implies global `STWLC`. -/
theorem IsSWLC.isSTWLC (hf : IsSWLC f) : IsSTWLC f := hf.isSPLC.isSTWLC
/-- Global `SLQC` implies global `SDSC`. -/
theorem IsSLQC.isSDSC (hf : IsSLQC f) : IsSDSC f := hf.isSPLC.isSDSC
/-- Global `LM` implies global `SQRGI`. -/
theorem IsLM.isSQRGI (hf : IsLM f) : IsSQRGI f := hf.isISLSC.isSQRGI
/-- Global `LSCA` implies global `SQRGI`. -/
theorem IsLSCA.isSQRGI (hf : IsLSCA f) : IsSQRGI f := hf.isISLSC.isSQRGI
/-- Global `DSC` implies global `SQRGI`. -/
theorem IsDSC.isSQRGI (hf : IsDSC f) : IsSQRGI f := hf.isSDSC.isSQRGI
/-- Non-trivial global `DSC` implies global `SQRGI`. -/
theorem IsNonTrivDSC.isSQRGI (hf : IsNonTrivDSC f) : IsSQRGI f := hf.isSDSC.isSQRGI

end UnconditionalGlobalImplications

/-! ### 3. Global `UBLSCA` and `UBSLSCA` Implications and Properness Repairs -/

section UniformBelowAndErratum2

variable {X : Type u} [TopologicalSpace X] {f : X → EReal}

/-! #### 3.1 Implications into `IsUBLSCA` and `IsUBSLSCA` -/

/-- Global `SM` implies `UBLSCA` when `(⨅ z, f z) < ⊤`. -/
theorem IsSM.isUBLSCA (hf : IsSM f) (hlt : (⨅ z, f z) < ⊤) : IsUBLSCA f := by
  rw [isSM_def] at hf; rw [isUBLSCA_def]
  refine ⟨⊤, hlt, fun x I _ _ _ u hu hanti _ L hL ↦ ?_⟩
  exact ge_of_tendsto hL (Eventually.of_forall fun α ↦ hf x u hu hanti α)

/-- Global `LPC` implies `UBLSCA` when `(⨅ z, f z) < ⊤`. -/
theorem IsLPC.isUBLSCA (hf : IsLPC f) (hlt : (⨅ z, f z) < ⊤) : IsUBLSCA f :=
  hf.isSM.isUBLSCA hlt

/-- Global `LSC` implies `UBLSCA` when `(⨅ z, f z) < ⊤`. -/
theorem IsLSC.isUBLSCA (hf : IsLSC f) (hlt : (⨅ z, f z) < ⊤) : IsUBLSCA f :=
  hf.isSM.isUBLSCA hlt

/-- Global `LM` implies `UBSLSCA` when `(⨅ z, f z) < ⊤`. -/
theorem IsLM.isUBSLSCA (hf : IsLM f) (hlt : (⨅ z, f z) < ⊤) : IsUBSLSCA f := by
  rw [isLM_def] at hf; rw [isUBSLSCA_def]
  refine ⟨⊤, hlt, fun x u hu hanti _ L hL ↦ ?_⟩
  exact (hf x).isLSCAAt u hu hanti L hL

/-- Global `LSCA` implies `UBSLSCA` when `(⨅ z, f z) < ⊤`. -/
theorem IsLSCA.isUBSLSCA (hf : IsLSCA f) (hlt : (⨅ z, f z) < ⊤) : IsUBSLSCA f :=
  hf.isLM.isUBSLSCA hlt

/-- Global `SLPC` implies `UBSLSCA` when `(⨅ z, f z) < ⊤`. -/
theorem IsSLPC.isUBSLSCA (hf : IsSLPC f) (hlt : (⨅ z, f z) < ⊤) : IsUBSLSCA f :=
  hf.isLM.isUBSLSCA hlt

/-- Global `SLSC` implies `UBSLSCA` when `(⨅ z, f z) < ⊤`. -/
theorem IsSLSC.isUBSLSCA (hf : IsSLSC f) (hlt : (⨅ z, f z) < ⊤) : IsUBSLSCA f :=
  hf.isLM.isUBSLSCA hlt

/-- Global `SM` implies `UBSLSCA` when `(⨅ z, f z) < ⊤`. -/
theorem IsSM.isUBSLSCA (hf : IsSM f) (hlt : (⨅ z, f z) < ⊤) : IsUBSLSCA f :=
  hf.isLM.isUBSLSCA hlt

/-- Global `LPC` implies `UBSLSCA` when `(⨅ z, f z) < ⊤`. -/
theorem IsLPC.isUBSLSCA (hf : IsLPC f) (hlt : (⨅ z, f z) < ⊤) : IsUBSLSCA f :=
  hf.isLM.isUBSLSCA hlt

/-- Global `LSC` implies `UBSLSCA` when `(⨅ z, f z) < ⊤`. -/
theorem IsLSC.isUBSLSCA (hf : IsLSC f) (hlt : (⨅ z, f z) < ⊤) : IsUBSLSCA f :=
  hf.isLM.isUBSLSCA hlt

/-- Global `UBLSCA` implies global `UBSLSCA`. -/
theorem IsUBLSCA.isUBSLSCA (hf : IsUBLSCA f) : IsUBSLSCA f := by
  rw [isUBLSCA_def] at hf; rw [isUBSLSCA_def]
  obtain ⟨a, ha, hbl⟩ := hf
  refine ⟨a, ha, fun x u hu hanti hle L hL ↦ ?_⟩
  exact hbl x (fun n : ULiftNat.{u} ↦ u n.down) (hu.comp tendsto_uLiftNat_down)
    (fun _ _ hmn ↦ hanti hmn) (fun n ↦ hle n.down) L (hL.comp tendsto_uLiftNat_down)

/-! #### 3.2 Implications from `IsUBLSCA` and `IsUBSLSCA` -/

/-- Global `UBLSCA` implies global `BLSCA`. -/
theorem IsUBLSCA.isBLSCA (hf : IsUBLSCA f) : IsBLSCA f := by
  rw [isUBLSCA_def] at hf; rw [isBLSCA_def]
  obtain ⟨a, ha, hbl⟩ := hf
  exact fun x ↦ ⟨a, ha, hbl x⟩

/-- Global `UBLSCA` implies global `BSLSCA`. -/
theorem IsUBLSCA.isBSLSCA (hf : IsUBLSCA f) : IsBSLSCA f := hf.isBLSCA.isBSLSCA

/-- Global `UBLSCA` implies global `RGI`. -/
theorem IsUBLSCA.isRGI (hf : IsUBLSCA f) : IsRGI f := hf.isBLSCA.isRGI

/-- Global `UBLSCA` implies global `QRGI`. -/
theorem IsUBLSCA.isQRGI (hf : IsUBLSCA f) : IsQRGI f := hf.isBLSCA.isQRGI

/-- Global `UBLSCA` implies global `ISLSC`. -/
theorem IsUBLSCA.isISLSC (hf : IsUBLSCA f) : IsISLSC f := hf.isBLSCA.isISLSC

/-- Global `UBLSCA` implies global `SQRGI`. -/
theorem IsUBLSCA.isSQRGI (hf : IsUBLSCA f) : IsSQRGI f := hf.isBLSCA.isSQRGI

/-- Global `UBLSCA` implies global `TLC`. -/
theorem IsUBLSCA.isTLC (hf : IsUBLSCA f) : IsTLC f := hf.isBLSCA.isTLC

/-- Global `UBLSCA` implies global `STLC`. -/
theorem IsUBLSCA.isSTLC (hf : IsUBLSCA f) : IsSTLC f := hf.isBLSCA.isSTLC

/-- Global `UBLSCA` implies global `TWLC`. -/
theorem IsUBLSCA.isTWLC (hf : IsUBLSCA f) : IsTWLC f := hf.isBLSCA.isTWLC

/-- Global `UBLSCA` implies global `STWLC`. -/
theorem IsUBLSCA.isSTWLC (hf : IsUBLSCA f) : IsSTWLC f := hf.isBLSCA.isSTWLC

/-- Global `UBSLSCA` implies global `BSLSCA`. -/
theorem IsUBSLSCA.isBSLSCA (hf : IsUBSLSCA f) : IsBSLSCA f := by
  rw [isUBSLSCA_def] at hf; rw [isBSLSCA_def]
  obtain ⟨a, ha, hbl⟩ := hf
  exact fun x ↦ ⟨a, ha, hbl x⟩

/-- Global `UBSLSCA` implies global `ISLSC`. -/
theorem IsUBSLSCA.isISLSC (hf : IsUBSLSCA f) : IsISLSC f := hf.isBSLSCA.isISLSC

/-- Global `UBSLSCA` implies global `SQRGI`. -/
theorem IsUBSLSCA.isSQRGI (hf : IsUBSLSCA f) : IsSQRGI f := hf.isBSLSCA.isSQRGI

/-! #### 3.3 Properness Repairs for Global `BLSCA` and `BSLSCA` -/

/-- Global `SM` implies global `BLSCA` when `(⨅ z, f z) < ⊤`. -/
theorem IsSM.isBLSCA (hf : IsSM f) (hlt : (⨅ z, f z) < ⊤) : IsBLSCA f :=
  (hf.isUBLSCA hlt).isBLSCA

/-- Global `SM` implies global `BSLSCA` when `(⨅ z, f z) < ⊤`. -/
theorem IsSM.isBSLSCA (hf : IsSM f) (hlt : (⨅ z, f z) < ⊤) : IsBSLSCA f :=
  (hf.isBLSCA hlt).isBSLSCA

/-- Global `LPC` implies global `BLSCA` when `(⨅ z, f z) < ⊤`. -/
theorem IsLPC.isBLSCA (hf : IsLPC f) (hlt : (⨅ z, f z) < ⊤) : IsBLSCA f :=
  hf.isSM.isBLSCA hlt

/-- Global `LPC` implies global `BSLSCA` when `(⨅ z, f z) < ⊤`. -/
theorem IsLPC.isBSLSCA (hf : IsLPC f) (hlt : (⨅ z, f z) < ⊤) : IsBSLSCA f :=
  hf.isSM.isBSLSCA hlt

/-- Global `LSC` implies global `BLSCA` when `(⨅ z, f z) < ⊤`. -/
theorem IsLSC.isBLSCA (hf : IsLSC f) (hlt : (⨅ z, f z) < ⊤) : IsBLSCA f :=
  hf.isSM.isBLSCA hlt

/-- Global `LSC` implies global `BSLSCA` when `(⨅ z, f z) < ⊤`. -/
theorem IsLSC.isBSLSCA (hf : IsLSC f) (hlt : (⨅ z, f z) < ⊤) : IsBSLSCA f :=
  hf.isSM.isBSLSCA hlt

/-- Global `RGI` implies global `BLSCA` when `(⨅ z, f z) < ⊤`. -/
theorem IsRGI.isBLSCA (hf : IsRGI f) (hlt : (⨅ z, f z) < ⊤) : IsBLSCA f := by
  rw [isRGI_def] at hf; rw [isBLSCA_def]; exact fun x ↦ (hf x).isBLSCAAt hlt

/-- Global `RGI` implies global `BSLSCA` when `(⨅ z, f z) < ⊤`. -/
theorem IsRGI.isBSLSCA (hf : IsRGI f) (hlt : (⨅ z, f z) < ⊤) : IsBSLSCA f :=
  (hf.isBLSCA hlt).isBSLSCA

/-- Global `LSCA` implies global `BSLSCA` when `(⨅ z, f z) < ⊤`. -/
theorem IsLSCA.isBSLSCA (hf : IsLSCA f) (hlt : (⨅ z, f z) < ⊤) : IsBSLSCA f :=
  (hf.isUBSLSCA hlt).isBSLSCA

/-- Global `LM` implies global `BSLSCA` when `(⨅ z, f z) < ⊤`. -/
theorem IsLM.isBSLSCA (hf : IsLM f) (hlt : (⨅ z, f z) < ⊤) : IsBSLSCA f :=
  (hf.isUBSLSCA hlt).isBSLSCA

/-- Global `SLPC` implies global `BSLSCA` when `(⨅ z, f z) < ⊤`. -/
theorem IsSLPC.isBSLSCA (hf : IsSLPC f) (hlt : (⨅ z, f z) < ⊤) : IsBSLSCA f :=
  (hf.isUBSLSCA hlt).isBSLSCA

/-- Global `SLSC` implies global `BSLSCA` when `(⨅ z, f z) < ⊤`. -/
theorem IsSLSC.isBSLSCA (hf : IsSLSC f) (hlt : (⨅ z, f z) < ⊤) : IsBSLSCA f :=
  (hf.isUBSLSCA hlt).isBSLSCA

end UniformBelowAndErratum2

/-! ### 4. First-Countable Global Implications -/

section FirstCountableGlobalImplications

variable {X : Type u} [TopologicalSpace X] [FirstCountableTopology X] {f : X → EReal}

/-- On a first-countable space, global `SLSC` implies global `LSC`. -/
theorem IsSLSC.isLSC (hf : IsSLSC f) : IsLSC f := by
  rw [isSLSC_def] at hf; rw [isLSC_def]; exact fun x ↦ (hf x).isLSCAt

/-- On a first-countable space, global `SLPC` implies global `LPC`. -/
theorem IsSLPC.isLPC (hf : IsSLPC f) : IsLPC f := by
  rw [isSLPC_def] at hf; rw [isLPC_def]; exact fun x ↦ (hf x).isLPCAt

/-- On a first-countable space, global `SLQC` implies global `LQC`. -/
theorem IsSLQC.isLQC (hf : IsSLQC f) : IsLQC f := by
  rw [isSLQC_def] at hf; rw [isLQC_def]; exact fun x ↦ (hf x).isLQCAt

/-- On a first-countable space, global `SWLC` implies global `WLC`. -/
theorem IsSWLC.isWLC (hf : IsSWLC f) : IsWLC f := by
  rw [isSWLC_def] at hf; rw [isWLC_def]; exact fun x ↦ (hf x).isWLCAt

/-- On a first-countable space, global `SPLC` implies global `PLC`. -/
theorem IsSPLC.isPLC (hf : IsSPLC f) : IsPLC f := by
  rw [isSPLC_def] at hf; rw [isPLC_def]; exact fun x ↦ (hf x).isPLCAt

/-- On a first-countable space, global `LSCA` implies global `SM`. -/
theorem IsLSCA.isSM (hf : IsLSCA f) : IsSM f := by
  rw [isLSCA_def] at hf; rw [isSM_def]; exact fun x ↦ (hf x).isSMAt

/-- On a first-countable space, global `LM` implies global `SM`. -/
theorem IsLM.isSM (hf : IsLM f) : IsSM f := hf.isLSCA.isSM

/-- On a first-countable space, global `SDSC` implies non-trivial global `DSC`. -/
theorem IsSDSC.isNonTrivDSC (hf : IsSDSC f) : IsNonTrivDSC f := by
  rw [isSDSC_def] at hf; rw [isNonTrivDSC_def]; exact fun x ↦ (hf x).isNonTrivDSCAt

/-- On a first-countable $T_1$ space, global `SDSC` implies global `DSC`. -/
theorem IsSDSC.isDSC [T1Space X] (hf : IsSDSC f) : IsDSC f :=
  hf.isNonTrivDSC.isDSC

/-- On a first-countable space, global `UBSLSCA` implies global `UBLSCA`. -/
theorem IsUBSLSCA.isUBLSCA (hf : IsUBSLSCA f) : IsUBLSCA f := by
  rw [isUBSLSCA_def] at hf; rw [isUBLSCA_def]
  obtain ⟨a, ha, hbl⟩ := hf
  refine ⟨a, ha, fun x I _ _ _ u hu hanti hle L hL ↦ ?_⟩
  obtain ⟨φ, hφ_mono, hφ_lim, hφ_f⟩ := exists_monotone_subseq_of_tendsto hu hL
  exact hbl x (u ∘ φ) hφ_lim (fun _ _ hmn ↦ hanti (hφ_mono hmn)) (fun n ↦ hle (φ n)) L hφ_f

/-- On a first-countable space, global `BSLSCA` implies global `BLSCA`. -/
theorem IsBSLSCA.isBLSCA (hf : IsBSLSCA f) : IsBLSCA f := by
  rw [isBSLSCA_def] at hf; rw [isBLSCA_def]; exact fun x ↦ (hf x).isBLSCAAt

/-- On a first-countable space, global `ISLSC` implies global `RGI`. -/
theorem IsISLSC.isRGI (hf : IsISLSC f) : IsRGI f := by
  rw [isISLSC_def] at hf; rw [isRGI_def]; exact fun x ↦ (hf x).isRGIAt

/-- On a first-countable space, global `ISLSC` implies global `BSLSCA` when `(⨅ z, f z) < ⊤`. -/
theorem IsISLSC.isBSLSCA (hf : IsISLSC f) (hlt : (⨅ z, f z) < ⊤) : IsBSLSCA f :=
  (hf.isRGI.isBLSCA hlt).isBSLSCA

/-- On a first-countable space, global `ISLSC` implies global `BLSCA` when `(⨅ z, f z) < ⊤`. -/
theorem IsISLSC.isBLSCA (hf : IsISLSC f) (hlt : (⨅ z, f z) < ⊤) : IsBLSCA f :=
  hf.isRGI.isBLSCA hlt

/-- On a first-countable space, global `SQRGI` implies global `QRGI`. -/
theorem IsSQRGI.isQRGI (hf : IsSQRGI f) : IsQRGI f := by
  rw [isSQRGI_def] at hf; rw [isQRGI_def]; exact fun x ↦ (hf x).isQRGIAt

/-- On a first-countable space, global `QRGI` implies global `SQRGI`. -/
theorem IsQRGI.isSQRGI (hf : IsQRGI f) : IsSQRGI f := by
  rw [isQRGI_def] at hf; rw [isSQRGI_def]; exact fun x ↦ (hf x).isSQRGIAt

/-- On a first-countable space, global `QRGI` and global `SQRGI` are equivalent. -/
theorem isQRGI_iff_isSQRGI : IsQRGI f ↔ IsSQRGI f :=
  ⟨IsQRGI.isSQRGI, IsSQRGI.isQRGI⟩

/-- On a first-countable space, global `STLC` implies global `TLC`. -/
theorem IsSTLC.isTLC (hf : IsSTLC f) : IsTLC f := by
  rw [isSTLC_def] at hf; rw [isTLC_def]; exact fun x ↦ (hf x).isTLCAt

/-- On a first-countable space, global `STWLC` implies global `TWLC`. -/
theorem IsSTWLC.isTWLC (hf : IsSTWLC f) : IsTWLC f := by
  rw [isSTWLC_def] at hf; rw [isTWLC_def]; exact fun x ↦ (hf x).isTWLCAt

/-- On a first-countable space, global `TWLC` and global `STWLC` are equivalent. -/
theorem isTWLC_iff_isSTWLC : IsTWLC f ↔ IsSTWLC f :=
  ⟨IsTWLC.isSTWLC, IsSTWLC.isTWLC⟩

/-- On a first-countable space, global `SQRGI` implies global `TWLC`. -/
theorem IsSQRGI.isTWLC (hf : IsSQRGI f) : IsTWLC f := hf.isQRGI.isTWLC

/-- On a first-countable space, global `SQRGI` implies global `STWLC`. -/
theorem IsSQRGI.isSTWLC (hf : IsSQRGI f) : IsSTWLC f := hf.isTWLC.isSTWLC

/-- On a first-countable space, global `ISLSC` implies global `TWLC`. -/
theorem IsISLSC.isTWLC (hf : IsISLSC f) : IsTWLC f := hf.isRGI.isTWLC

/-- On a first-countable space, global `ISLSC` implies global `STWLC`. -/
theorem IsISLSC.isSTWLC (hf : IsISLSC f) : IsSTWLC f := hf.isTWLC.isSTWLC

/-- On a first-countable space, global `BSLSCA` implies global `TWLC`. -/
theorem IsBSLSCA.isTWLC (hf : IsBSLSCA f) : IsTWLC f := hf.isBLSCA.isTWLC

/-- On a first-countable space, global `BSLSCA` implies global `STWLC`. -/
theorem IsBSLSCA.isSTWLC (hf : IsBSLSCA f) : IsSTWLC f := hf.isTWLC.isSTWLC

/-- On a first-countable space, global `UBSLSCA` implies global `TWLC`. -/
theorem IsUBSLSCA.isTWLC (hf : IsUBSLSCA f) : IsTWLC f := hf.isUBLSCA.isTWLC

/-- On a first-countable space, global `UBSLSCA` implies global `STWLC`. -/
theorem IsUBSLSCA.isSTWLC (hf : IsUBSLSCA f) : IsSTWLC f := hf.isUBLSCA.isSTWLC

/-- On a first-countable space, global `SDSC` implies global `TWLC`. -/
theorem IsSDSC.isTWLC (hf : IsSDSC f) : IsTWLC f := hf.isNonTrivDSC.isTWLC

/-- On a first-countable space, global `SDSC` implies global `STWLC`. -/
theorem IsSDSC.isSTWLC (hf : IsSDSC f) : IsSTWLC f := hf.isTWLC.isSTWLC

/-- On a first-countable space, global `LM` implies global `TWLC`. -/
theorem IsLM.isTWLC (hf : IsLM f) : IsTWLC f := hf.isSM.isTWLC

/-- On a first-countable space, global `LM` implies global `STWLC`. -/
theorem IsLM.isSTWLC (hf : IsLM f) : IsSTWLC f := hf.isSM.isSTWLC

/-- On a first-countable space, global `LSCA` implies global `TWLC`. -/
theorem IsLSCA.isTWLC (hf : IsLSCA f) : IsTWLC f := hf.isSM.isTWLC

/-- On a first-countable space, global `LSCA` implies global `STWLC`. -/
theorem IsLSCA.isSTWLC (hf : IsLSCA f) : IsSTWLC f := hf.isSM.isSTWLC

/-- On a first-countable space, global `SLSC` implies global `LPC`. -/
theorem IsSLSC.isLPC (hf : IsSLSC f) : IsLPC f := hf.isLSC.isLPC
/-- On a first-countable space, global `SLSC` implies global `WLC`. -/
theorem IsSLSC.isWLC (hf : IsSLSC f) : IsWLC f := hf.isLSC.isWLC
/-- On a first-countable space, global `SLSC` implies global `LQC`. -/
theorem IsSLSC.isLQC (hf : IsSLSC f) : IsLQC f := hf.isLSC.isLQC
/-- On a first-countable space, global `SLSC` implies global `PLC`. -/
theorem IsSLSC.isPLC (hf : IsSLSC f) : IsPLC f := hf.isLSC.isPLC
/-- On a first-countable space, global `SLSC` implies global `SM`. -/
theorem IsSLSC.isSM (hf : IsSLSC f) : IsSM f := hf.isLSC.isSM
/-- On a first-countable space, global `SLSC` implies global `DSC`. -/
theorem IsSLSC.isDSC (hf : IsSLSC f) : IsDSC f := hf.isLSC.isDSC
/-- On a first-countable space, global `SLSC` implies non-trivial global `DSC`. -/
theorem IsSLSC.isNonTrivDSC (hf : IsSLSC f) : IsNonTrivDSC f := hf.isLSC.isNonTrivDSC
/-- On a first-countable space, global `SLSC` implies global `RGI`. -/
theorem IsSLSC.isRGI (hf : IsSLSC f) : IsRGI f := hf.isLSC.isRGI
/-- On a first-countable space, global `SLSC` implies global `QRGI`. -/
theorem IsSLSC.isQRGI (hf : IsSLSC f) : IsQRGI f := hf.isLSC.isQRGI
/-- On a first-countable space, global `SLSC` implies global `TLC`. -/
theorem IsSLSC.isTLC (hf : IsSLSC f) : IsTLC f := hf.isLSC.isTLC
/-- On a first-countable space, global `SLSC` implies global `TWLC`. -/
theorem IsSLSC.isTWLC (hf : IsSLSC f) : IsTWLC f := hf.isLSC.isTWLC
/-- On a first-countable space, global `SLSC` implies global `UBLSCA` when `(⨅ z, f z) < ⊤`. -/
theorem IsSLSC.isUBLSCA (hf : IsSLSC f) (hlt : (⨅ z, f z) < ⊤) : IsUBLSCA f :=
  hf.isLSC.isUBLSCA hlt
/-- On a first-countable space, global `SLSC` implies global `BLSCA` when `(⨅ z, f z) < ⊤`. -/
theorem IsSLSC.isBLSCA (hf : IsSLSC f) (hlt : (⨅ z, f z) < ⊤) : IsBLSCA f :=
  hf.isLSC.isBLSCA hlt

/-- On a first-countable space, global `LM` implies global `UBLSCA` when `(⨅ z, f z) < ⊤`. -/
theorem IsLM.isUBLSCA (hf : IsLM f) (hlt : (⨅ z, f z) < ⊤) : IsUBLSCA f :=
  hf.isSM.isUBLSCA hlt
/-- On a first-countable space, global `LSCA` implies global `UBLSCA` when `(⨅ z, f z) < ⊤`. -/
theorem IsLSCA.isUBLSCA (hf : IsLSCA f) (hlt : (⨅ z, f z) < ⊤) : IsUBLSCA f :=
  hf.isSM.isUBLSCA hlt
/-- On a first-countable space, global `SLPC` implies global `WLC`. -/
theorem IsSLPC.isWLC (hf : IsSLPC f) : IsWLC f := hf.isLPC.isWLC
/-- On a first-countable space, global `SLPC` implies global `LQC`. -/
theorem IsSLPC.isLQC (hf : IsSLPC f) : IsLQC f := hf.isLPC.isLQC
/-- On a first-countable space, global `SLPC` implies global `PLC`. -/
theorem IsSLPC.isPLC (hf : IsSLPC f) : IsPLC f := hf.isLPC.isPLC
/-- On a first-countable space, global `SLPC` implies global `SM`. -/
theorem IsSLPC.isSM (hf : IsSLPC f) : IsSM f := hf.isLPC.isSM
/-- On a first-countable space, global `SLPC` implies global `DSC`. -/
theorem IsSLPC.isDSC (hf : IsSLPC f) : IsDSC f := hf.isLPC.isDSC
/-- On a first-countable space, global `SLPC` implies non-trivial global `DSC`. -/
theorem IsSLPC.isNonTrivDSC (hf : IsSLPC f) : IsNonTrivDSC f := hf.isLPC.isNonTrivDSC
/-- On a first-countable space, global `SLPC` implies global `RGI`. -/
theorem IsSLPC.isRGI (hf : IsSLPC f) : IsRGI f := hf.isLPC.isRGI
/-- On a first-countable space, global `SLPC` implies global `QRGI`. -/
theorem IsSLPC.isQRGI (hf : IsSLPC f) : IsQRGI f := hf.isLPC.isQRGI
/-- On a first-countable space, global `SLPC` implies global `TLC`. -/
theorem IsSLPC.isTLC (hf : IsSLPC f) : IsTLC f := hf.isLPC.isTLC
/-- On a first-countable space, global `SLPC` implies global `TWLC`. -/
theorem IsSLPC.isTWLC (hf : IsSLPC f) : IsTWLC f := hf.isLPC.isTWLC
/-- On a first-countable space, global `SLPC` implies global `UBLSCA` when `(⨅ z, f z) < ⊤`. -/
theorem IsSLPC.isUBLSCA (hf : IsSLPC f) (hlt : (⨅ z, f z) < ⊤) : IsUBLSCA f :=
  hf.isLPC.isUBLSCA hlt
/-- On a first-countable space, global `SLPC` implies global `BLSCA` when `(⨅ z, f z) < ⊤`. -/
theorem IsSLPC.isBLSCA (hf : IsSLPC f) (hlt : (⨅ z, f z) < ⊤) : IsBLSCA f :=
  hf.isLPC.isBLSCA hlt

end FirstCountableGlobalImplications

/-! ### 5. Conditional Global Implications -/

section ConditionalGlobalImplications

variable {X : Type u} [TopologicalSpace X] {f : X → EReal}

/-! #### 5.1 Absence of Jumps (`¬ HasJump f`) -/

/-- If `f` is `PLC` and has no jump, then `f` is `LPC`. -/
theorem IsPLC.isLPC_of_not_hasJump (hf : IsPLC f) (hnj : ¬ HasJump f) : IsLPC f := by
  rw [isPLC_def] at hf; rw [isLPC_def]; exact fun x ↦ (hf x).isLPCAt_of_not_hasJump hnj

/-- If `f` is `SPLC` and has no jump, then `f` is `SLPC`. -/
theorem IsSPLC.isSLPC_of_not_hasJump (hf : IsSPLC f) (hnj : ¬ HasJump f) : IsSLPC f := by
  rw [isSPLC_def] at hf; rw [isSLPC_def]; exact fun x ↦ (hf x).isSLPCAt_of_not_hasJump hnj

/-- If `f` is `PLC` and has no jump, then `f` is `SM`. -/
theorem IsPLC.isSM_of_not_hasJump (hf : IsPLC f) (hnj : ¬ HasJump f) : IsSM f :=
  (hf.isLPC_of_not_hasJump hnj).isSM

/-- If `f` is `PLC` and has no jump, then `f` is `DSC`. -/
theorem IsPLC.isDSC_of_not_hasJump (hf : IsPLC f) (hnj : ¬ HasJump f) : IsDSC f :=
  (hf.isLPC_of_not_hasJump hnj).isDSC

/-- If `f` is `PLC` and has no jump, then `f` is `RGI`. -/
theorem IsPLC.isRGI_of_not_hasJump (hf : IsPLC f) (hnj : ¬ HasJump f) : IsRGI f :=
  (hf.isLPC_of_not_hasJump hnj).isRGI

/-- If `f` is `PLC` and has no jump, then `f` is `TLC`. -/
theorem IsPLC.isTLC_of_not_hasJump (hf : IsPLC f) (hnj : ¬ HasJump f) : IsTLC f :=
  (hf.isLPC_of_not_hasJump hnj).isTLC

/-- If `f` is `SPLC` and has no jump, then `f` is `LM`. -/
theorem IsSPLC.isLM_of_not_hasJump (hf : IsSPLC f) (hnj : ¬ HasJump f) : IsLM f :=
  (hf.isSLPC_of_not_hasJump hnj).isLM

/-- If `f` is `SPLC` and has no jump, then `f` is `LSCA`. -/
theorem IsSPLC.isLSCA_of_not_hasJump (hf : IsSPLC f) (hnj : ¬ HasJump f) : IsLSCA f :=
  (hf.isSLPC_of_not_hasJump hnj).isLSCA

/-- If `f` is `SPLC` and has no jump, then `f` is `ISLSC`. -/
theorem IsSPLC.isISLSC_of_not_hasJump (hf : IsSPLC f) (hnj : ¬ HasJump f) : IsISLSC f :=
  (hf.isSLPC_of_not_hasJump hnj).isISLSC

/-- If `f` is `SPLC` and has no jump, then `f` is `STLC`. -/
theorem IsSPLC.isSTLC_of_not_hasJump (hf : IsSPLC f) (hnj : ¬ HasJump f) : IsSTLC f :=
  (hf.isSLPC_of_not_hasJump hnj).isSTLC

/-! #### 5.2 Empty Minimizer Set (`argmin f = ∅`) -/

/-- If `f` is `TWLC` and `argmin f = ∅`, then `f` is `BLSCA`. -/
theorem IsTWLC.isBLSCA_of_argmin_eq_empty (hf : IsTWLC f) (hemp : argmin f = ∅) :
    IsBLSCA f := by
  rw [isTWLC_def] at hf; rw [isBLSCA_def]
  exact fun x ↦ (hf x).isBLSCAAt_of_argmin_eq_empty hemp

/-- If `f` is `STWLC` and `argmin f = ∅`, then `f` is `BSLSCA`. -/
theorem IsSTWLC.isBSLSCA_of_argmin_eq_empty (hf : IsSTWLC f) (hemp : argmin f = ∅) :
    IsBSLSCA f := by
  rw [isSTWLC_def] at hf; rw [isBSLSCA_def]
  exact fun x ↦ (hf x).isBSLSCAAt_of_argmin_eq_empty hemp

/-- If `f` is `TWLC` and `argmin f = ∅`, then `f` is `BSLSCA`. -/
theorem IsTWLC.isBSLSCA_of_argmin_eq_empty (hf : IsTWLC f) (hemp : argmin f = ∅) :
    IsBSLSCA f :=
  (hf.isBLSCA_of_argmin_eq_empty hemp).isBSLSCA

/-- If `f` is `TWLC` and `argmin f = ∅`, then `f` is `RGI`. -/
theorem IsTWLC.isRGI_of_argmin_eq_empty (hf : IsTWLC f) (hemp : argmin f = ∅) : IsRGI f :=
  (hf.isBLSCA_of_argmin_eq_empty hemp).isRGI

/-- If `f` is `TWLC` and `argmin f = ∅`, then `f` is `QRGI`. -/
theorem IsTWLC.isQRGI_of_argmin_eq_empty (hf : IsTWLC f) (hemp : argmin f = ∅) : IsQRGI f :=
  (hf.isBLSCA_of_argmin_eq_empty hemp).isQRGI

/-- If `f` is `TWLC` and `argmin f = ∅`, then `f` is `ISLSC`. -/
theorem IsTWLC.isISLSC_of_argmin_eq_empty (hf : IsTWLC f) (hemp : argmin f = ∅) : IsISLSC f :=
  (hf.isBLSCA_of_argmin_eq_empty hemp).isISLSC

/-- If `f` is `TWLC` and `argmin f = ∅`, then `f` is `SQRGI`. -/
theorem IsTWLC.isSQRGI_of_argmin_eq_empty (hf : IsTWLC f) (hemp : argmin f = ∅) : IsSQRGI f :=
  (hf.isBLSCA_of_argmin_eq_empty hemp).isSQRGI

/-- If `f` is `TWLC` and `argmin f = ∅`, then `f` is `TLC`. -/
theorem IsTWLC.isTLC_of_argmin_eq_empty (hf : IsTWLC f) (hemp : argmin f = ∅) : IsTLC f :=
  (hf.isBLSCA_of_argmin_eq_empty hemp).isTLC

/-- If `f` is `TWLC` and `argmin f = ∅`, then `f` is `STLC`. -/
theorem IsTWLC.isSTLC_of_argmin_eq_empty (hf : IsTWLC f) (hemp : argmin f = ∅) : IsSTLC f :=
  (hf.isBLSCA_of_argmin_eq_empty hemp).isSTLC

/-- If `f` is `STWLC` and `argmin f = ∅`, then `f` is `ISLSC`. -/
theorem IsSTWLC.isISLSC_of_argmin_eq_empty (hf : IsSTWLC f) (hemp : argmin f = ∅) :
    IsISLSC f :=
  (hf.isBSLSCA_of_argmin_eq_empty hemp).isISLSC

/-- If `f` is `STWLC` and `argmin f = ∅`, then `f` is `SQRGI`. -/
theorem IsSTWLC.isSQRGI_of_argmin_eq_empty (hf : IsSTWLC f) (hemp : argmin f = ∅) :
    IsSQRGI f :=
  (hf.isBSLSCA_of_argmin_eq_empty hemp).isSQRGI

/-! #### 5.3 Global Convergent Minimizing Sequence -/

/-- If `f` is `SQRGI` and admits a minimizing sequence converging to some `x₀ : X`, then `f` is
globally `TWLC`. -/
theorem IsSQRGI.isTWLC_of_exists_minimizingSeq (hf : IsSQRGI f)
    (hseq : ∃ x₀ : X, ∃ u : ℕ → X, Tendsto u atTop (𝓝 x₀) ∧ IsMinimizingSeq f u) :
    IsTWLC f := by
  obtain ⟨x₀, u, hu, hmin⟩ := hseq
  rw [isSQRGI_def] at hf
  have hx₀ := hf x₀
  rw [isSQRGIAt_def] at hx₀
  rcases hx₀ with hno | ⟨v, hv_arg, _⟩
  · exact False.elim (hno ⟨u, hu, hmin⟩)
  · exact isTWLC_of_mem_argmin (hv_arg 0)

/-- If `f` is `SQRGI` and admits a minimizing sequence converging to some `x₀ : X`, then `f` is
globally `STWLC`. -/
theorem IsSQRGI.isSTWLC_of_exists_minimizingSeq (hf : IsSQRGI f)
    (hseq : ∃ x₀ : X, ∃ u : ℕ → X, Tendsto u atTop (𝓝 x₀) ∧ IsMinimizingSeq f u) :
    IsSTWLC f :=
  (hf.isTWLC_of_exists_minimizingSeq hseq).isSTWLC

/-- If `f` is `STWLC` and admits a minimizing sequence converging to some `x₀ : X`, then `f` is
globally `TWLC`. -/
theorem IsSTWLC.isTWLC_of_exists_minimizingSeq (hf : IsSTWLC f)
    (hseq : ∃ x₀ : X, ∃ u : ℕ → X, Tendsto u atTop (𝓝 x₀) ∧ IsMinimizingSeq f u) :
    IsTWLC f := by
  obtain ⟨x₀, u, hu, hmin⟩ := hseq
  rw [isSTWLC_def] at hf
  have hx₀ := hf x₀
  rw [isSTWLCAt_def] at hx₀
  obtain ⟨y, hy⟩ := hx₀
  have hle : f y ≤ liminf (f ∘ u) atTop := hy u hu
  rw [isMinimizingSeq_def] at hmin; rw [hmin.liminf_eq] at hle
  exact isTWLC_of_mem_argmin ((mem_argmin_iff f y).mpr (le_antisymm hle (iInf_le f y)))

/-- If `f` is `ISLSC` and admits a minimizing sequence converging to some `x₀ : X`, then `f` is
globally `TWLC`. -/
theorem IsISLSC.isTWLC_of_exists_minimizingSeq (hf : IsISLSC f)
    (hseq : ∃ x₀ : X, ∃ u : ℕ → X, Tendsto u atTop (𝓝 x₀) ∧ IsMinimizingSeq f u) :
    IsTWLC f :=
  hf.isSQRGI.isTWLC_of_exists_minimizingSeq hseq

/-- If `f` is `ISLSC` and admits a minimizing sequence converging to some `x₀ : X`, then `f` is
globally `STWLC`. -/
theorem IsISLSC.isSTWLC_of_exists_minimizingSeq (hf : IsISLSC f)
    (hseq : ∃ x₀ : X, ∃ u : ℕ → X, Tendsto u atTop (𝓝 x₀) ∧ IsMinimizingSeq f u) :
    IsSTWLC f :=
  hf.isSQRGI.isSTWLC_of_exists_minimizingSeq hseq

/-- If `f` is `BSLSCA` and admits a minimizing sequence converging to some `x₀ : X`, then `f` is
globally `TWLC`. -/
theorem IsBSLSCA.isTWLC_of_exists_minimizingSeq (hf : IsBSLSCA f)
    (hseq : ∃ x₀ : X, ∃ u : ℕ → X, Tendsto u atTop (𝓝 x₀) ∧ IsMinimizingSeq f u) :
    IsTWLC f :=
  hf.isISLSC.isTWLC_of_exists_minimizingSeq hseq

/-- If `f` is `BSLSCA` and admits a minimizing sequence converging to some `x₀ : X`, then `f` is
globally `STWLC`. -/
theorem IsBSLSCA.isSTWLC_of_exists_minimizingSeq (hf : IsBSLSCA f)
    (hseq : ∃ x₀ : X, ∃ u : ℕ → X, Tendsto u atTop (𝓝 x₀) ∧ IsMinimizingSeq f u) :
    IsSTWLC f :=
  hf.isISLSC.isSTWLC_of_exists_minimizingSeq hseq

/-- If `f` is `UBSLSCA` and admits a minimizing sequence converging to some `x₀ : X`, then `f` is
globally `TWLC`. -/
theorem IsUBSLSCA.isTWLC_of_exists_minimizingSeq (hf : IsUBSLSCA f)
    (hseq : ∃ x₀ : X, ∃ u : ℕ → X, Tendsto u atTop (𝓝 x₀) ∧ IsMinimizingSeq f u) :
    IsTWLC f :=
  hf.isBSLSCA.isTWLC_of_exists_minimizingSeq hseq

/-- If `f` is `UBSLSCA` and admits a minimizing sequence converging to some `x₀ : X`, then `f` is
globally `STWLC`. -/
theorem IsUBSLSCA.isSTWLC_of_exists_minimizingSeq (hf : IsUBSLSCA f)
    (hseq : ∃ x₀ : X, ∃ u : ℕ → X, Tendsto u atTop (𝓝 x₀) ∧ IsMinimizingSeq f u) :
    IsSTWLC f :=
  hf.isBSLSCA.isSTWLC_of_exists_minimizingSeq hseq

/-- If `f` is `SDSC` and admits a minimizing sequence converging to some `x₀ : X`, then `f` is
globally `TWLC`. -/
theorem IsSDSC.isTWLC_of_exists_minimizingSeq (hf : IsSDSC f)
    (hseq : ∃ x₀ : X, ∃ u : ℕ → X, Tendsto u atTop (𝓝 x₀) ∧ IsMinimizingSeq f u) :
    IsTWLC f :=
  hf.isSQRGI.isTWLC_of_exists_minimizingSeq hseq

/-- If `f` is `SDSC` and admits a minimizing sequence converging to some `x₀ : X`, then `f` is
globally `STWLC`. -/
theorem IsSDSC.isSTWLC_of_exists_minimizingSeq (hf : IsSDSC f)
    (hseq : ∃ x₀ : X, ∃ u : ℕ → X, Tendsto u atTop (𝓝 x₀) ∧ IsMinimizingSeq f u) :
    IsSTWLC f :=
  hf.isSQRGI.isSTWLC_of_exists_minimizingSeq hseq

/-- If `f` is `LSCA` and admits a minimizing sequence converging to some `x₀ : X`, then `f` is
globally `TWLC`. -/
theorem IsLSCA.isTWLC_of_exists_minimizingSeq (hf : IsLSCA f)
    (hseq : ∃ x₀ : X, ∃ u : ℕ → X, Tendsto u atTop (𝓝 x₀) ∧ IsMinimizingSeq f u) :
    IsTWLC f :=
  hf.isSQRGI.isTWLC_of_exists_minimizingSeq hseq

/-- If `f` is `LSCA` and admits a minimizing sequence converging to some `x₀ : X`, then `f` is
globally `STWLC`. -/
theorem IsLSCA.isSTWLC_of_exists_minimizingSeq (hf : IsLSCA f)
    (hseq : ∃ x₀ : X, ∃ u : ℕ → X, Tendsto u atTop (𝓝 x₀) ∧ IsMinimizingSeq f u) :
    IsSTWLC f :=
  hf.isSQRGI.isSTWLC_of_exists_minimizingSeq hseq

/-- If `f` is `LM` and admits a minimizing sequence converging to some `x₀ : X`, then `f` is
globally `TWLC`. -/
theorem IsLM.isTWLC_of_exists_minimizingSeq (hf : IsLM f)
    (hseq : ∃ x₀ : X, ∃ u : ℕ → X, Tendsto u atTop (𝓝 x₀) ∧ IsMinimizingSeq f u) :
    IsTWLC f :=
  hf.isSQRGI.isTWLC_of_exists_minimizingSeq hseq

/-- If `f` is `LM` and admits a minimizing sequence converging to some `x₀ : X`, then `f` is
globally `STWLC`. -/
theorem IsLM.isSTWLC_of_exists_minimizingSeq (hf : IsLM f)
    (hseq : ∃ x₀ : X, ∃ u : ℕ → X, Tendsto u atTop (𝓝 x₀) ∧ IsMinimizingSeq f u) :
    IsSTWLC f :=
  hf.isSQRGI.isSTWLC_of_exists_minimizingSeq hseq

/-! #### 5.4 Global Convergent Minimizing Net -/

/-- If `f` is `RGI` and admits a minimizing net converging to some `x₀ : X`, then `f` is
globally `TWLC`. -/
theorem IsRGI.isTWLC_of_exists_minimizingNet (hf : IsRGI f)
    (hnet : ∃ x₀ : X, ∃ (I : Type v) (_ : Preorder I) (_ : IsDirectedOrder I) (_ : Nonempty I)
      (u : I → X), Tendsto u atTop (𝓝 x₀) ∧ IsMinimizingNet f u) : IsTWLC f := by
  obtain ⟨x₀, hnet₀⟩ := hnet
  rw [isRGI_def] at hf
  have hx₀ := hf x₀
  rw [isRGIAt_def] at hx₀
  rcases hx₀ with hfx₀ | ⟨U, hU, hlt⟩
  · exact isTWLC_of_mem_argmin ((mem_argmin_iff f x₀).mpr hfx₀)
  · obtain ⟨I, _, _, _, u, hu, hmin⟩ := hnet₀
    have hle : (⨅ z ∈ U, f z) ≤ liminf (f ∘ u) atTop :=
      le_liminf_of_le (by isBoundedDefault) ((hu.eventually hU).mono fun _ hz ↦ iInf₂_le _ hz)
    rw [isMinimizingNet_def] at hmin; rw [hmin.liminf_eq] at hle
    exact False.elim (hlt.not_ge hle)

/-- If `f` is `RGI` and admits a minimizing net converging to some `x₀ : X`, then `f` is
globally `STWLC`. -/
theorem IsRGI.isSTWLC_of_exists_minimizingNet (hf : IsRGI f)
    (hnet : ∃ x₀ : X, ∃ (I : Type v) (_ : Preorder I) (_ : IsDirectedOrder I) (_ : Nonempty I)
      (u : I → X), Tendsto u atTop (𝓝 x₀) ∧ IsMinimizingNet f u) : IsSTWLC f :=
  (hf.isTWLC_of_exists_minimizingNet hnet).isSTWLC

/-- If `f` is `BLSCA` and admits a minimizing net converging to some `x₀ : X`, then `f` is
globally `TWLC`. -/
theorem IsBLSCA.isTWLC_of_exists_minimizingNet (hf : IsBLSCA f)
    (hnet : ∃ x₀ : X, ∃ (I : Type v) (_ : Preorder I) (_ : IsDirectedOrder I) (_ : Nonempty I)
      (u : I → X), Tendsto u atTop (𝓝 x₀) ∧ IsMinimizingNet f u) : IsTWLC f :=
  hf.isRGI.isTWLC_of_exists_minimizingNet hnet

/-- If `f` is `BLSCA` and admits a minimizing net converging to some `x₀ : X`, then `f` is
globally `STWLC`. -/
theorem IsBLSCA.isSTWLC_of_exists_minimizingNet (hf : IsBLSCA f)
    (hnet : ∃ x₀ : X, ∃ (I : Type v) (_ : Preorder I) (_ : IsDirectedOrder I) (_ : Nonempty I)
      (u : I → X), Tendsto u atTop (𝓝 x₀) ∧ IsMinimizingNet f u) : IsSTWLC f :=
  (hf.isTWLC_of_exists_minimizingNet hnet).isSTWLC

/-- If `f` is `UBLSCA` and admits a minimizing net converging to some `x₀ : X`, then `f` is
globally `TWLC`. -/
theorem IsUBLSCA.isTWLC_of_exists_minimizingNet (hf : IsUBLSCA f)
    (hnet : ∃ x₀ : X, ∃ (I : Type v) (_ : Preorder I) (_ : IsDirectedOrder I) (_ : Nonempty I)
      (u : I → X), Tendsto u atTop (𝓝 x₀) ∧ IsMinimizingNet f u) : IsTWLC f :=
  hf.isBLSCA.isTWLC_of_exists_minimizingNet hnet

/-- If `f` is `UBLSCA` and admits a minimizing net converging to some `x₀ : X`, then `f` is
globally `STWLC`. -/
theorem IsUBLSCA.isSTWLC_of_exists_minimizingNet (hf : IsUBLSCA f)
    (hnet : ∃ x₀ : X, ∃ (I : Type v) (_ : Preorder I) (_ : IsDirectedOrder I) (_ : Nonempty I)
      (u : I → X), Tendsto u atTop (𝓝 x₀) ∧ IsMinimizingNet f u) : IsSTWLC f :=
  (hf.isTWLC_of_exists_minimizingNet hnet).isSTWLC

/-! #### 5.5 Global $N_1^*$ Condition -/

/-- Under the global $N_1^*$ condition, global `STWLC` implies global `TWLC`. -/
theorem IsSTWLC.isTWLC_of_firstCountable_or_minimizingSeq (hf : IsSTWLC f)
    (hN1 : FirstCountableTopology X ∨
      ∃ x₀ : X, ∃ u : ℕ → X, Tendsto u atTop (𝓝 x₀) ∧ IsMinimizingSeq f u) : IsTWLC f := by
  rcases hN1 with hfc | hseq
  · have : FirstCountableTopology X := hfc
    exact hf.isTWLC
  · exact hf.isTWLC_of_exists_minimizingSeq hseq

/-- Under the global $N_1^*$ condition, global `SQRGI` implies global `TWLC`. -/
theorem IsSQRGI.isTWLC_of_firstCountable_or_minimizingSeq (hf : IsSQRGI f)
    (hN1 : FirstCountableTopology X ∨
      ∃ x₀ : X, ∃ u : ℕ → X, Tendsto u atTop (𝓝 x₀) ∧ IsMinimizingSeq f u) : IsTWLC f := by
  rcases hN1 with hfc | hseq
  · have : FirstCountableTopology X := hfc
    exact hf.isTWLC
  · exact hf.isTWLC_of_exists_minimizingSeq hseq

/-- Under the global $N_1^*$ condition, global `SQRGI` implies global `STWLC`. -/
theorem IsSQRGI.isSTWLC_of_firstCountable_or_minimizingSeq (hf : IsSQRGI f)
    (hN1 : FirstCountableTopology X ∨
      ∃ x₀ : X, ∃ u : ℕ → X, Tendsto u atTop (𝓝 x₀) ∧ IsMinimizingSeq f u) : IsSTWLC f :=
  (hf.isTWLC_of_firstCountable_or_minimizingSeq hN1).isSTWLC

/-- Under the global $N_1^*$ condition, global `ISLSC` implies global `TWLC`. -/
theorem IsISLSC.isTWLC_of_firstCountable_or_minimizingSeq (hf : IsISLSC f)
    (hN1 : FirstCountableTopology X ∨
      ∃ x₀ : X, ∃ u : ℕ → X, Tendsto u atTop (𝓝 x₀) ∧ IsMinimizingSeq f u) : IsTWLC f :=
  hf.isSQRGI.isTWLC_of_firstCountable_or_minimizingSeq hN1

/-- Under the global $N_1^*$ condition, global `ISLSC` implies global `STWLC`. -/
theorem IsISLSC.isSTWLC_of_firstCountable_or_minimizingSeq (hf : IsISLSC f)
    (hN1 : FirstCountableTopology X ∨
      ∃ x₀ : X, ∃ u : ℕ → X, Tendsto u atTop (𝓝 x₀) ∧ IsMinimizingSeq f u) : IsSTWLC f :=
  hf.isSQRGI.isSTWLC_of_firstCountable_or_minimizingSeq hN1

/-- Under the global $N_1^*$ condition, global `BSLSCA` implies global `TWLC`. -/
theorem IsBSLSCA.isTWLC_of_firstCountable_or_minimizingSeq (hf : IsBSLSCA f)
    (hN1 : FirstCountableTopology X ∨
      ∃ x₀ : X, ∃ u : ℕ → X, Tendsto u atTop (𝓝 x₀) ∧ IsMinimizingSeq f u) : IsTWLC f :=
  hf.isISLSC.isTWLC_of_firstCountable_or_minimizingSeq hN1

/-- Under the global $N_1^*$ condition, global `BSLSCA` implies global `STWLC`. -/
theorem IsBSLSCA.isSTWLC_of_firstCountable_or_minimizingSeq (hf : IsBSLSCA f)
    (hN1 : FirstCountableTopology X ∨
      ∃ x₀ : X, ∃ u : ℕ → X, Tendsto u atTop (𝓝 x₀) ∧ IsMinimizingSeq f u) : IsSTWLC f :=
  hf.isISLSC.isSTWLC_of_firstCountable_or_minimizingSeq hN1

/-- Under the global $N_1^*$ condition, global `UBSLSCA` implies global `TWLC`. -/
theorem IsUBSLSCA.isTWLC_of_firstCountable_or_minimizingSeq (hf : IsUBSLSCA f)
    (hN1 : FirstCountableTopology X ∨
      ∃ x₀ : X, ∃ u : ℕ → X, Tendsto u atTop (𝓝 x₀) ∧ IsMinimizingSeq f u) : IsTWLC f :=
  hf.isBSLSCA.isTWLC_of_firstCountable_or_minimizingSeq hN1

/-- Under the global $N_1^*$ condition, global `UBSLSCA` implies global `STWLC`. -/
theorem IsUBSLSCA.isSTWLC_of_firstCountable_or_minimizingSeq (hf : IsUBSLSCA f)
    (hN1 : FirstCountableTopology X ∨
      ∃ x₀ : X, ∃ u : ℕ → X, Tendsto u atTop (𝓝 x₀) ∧ IsMinimizingSeq f u) : IsSTWLC f :=
  hf.isBSLSCA.isSTWLC_of_firstCountable_or_minimizingSeq hN1

/-- Under the global $N_1^*$ condition, global `SDSC` implies global `TWLC`. -/
theorem IsSDSC.isTWLC_of_firstCountable_or_minimizingSeq (hf : IsSDSC f)
    (hN1 : FirstCountableTopology X ∨
      ∃ x₀ : X, ∃ u : ℕ → X, Tendsto u atTop (𝓝 x₀) ∧ IsMinimizingSeq f u) : IsTWLC f :=
  hf.isSQRGI.isTWLC_of_firstCountable_or_minimizingSeq hN1

/-- Under the global $N_1^*$ condition, global `SDSC` implies global `STWLC`. -/
theorem IsSDSC.isSTWLC_of_firstCountable_or_minimizingSeq (hf : IsSDSC f)
    (hN1 : FirstCountableTopology X ∨
      ∃ x₀ : X, ∃ u : ℕ → X, Tendsto u atTop (𝓝 x₀) ∧ IsMinimizingSeq f u) : IsSTWLC f :=
  hf.isSQRGI.isSTWLC_of_firstCountable_or_minimizingSeq hN1

/-- Under the global $N_1^*$ condition, global `LSCA` implies global `TWLC`. -/
theorem IsLSCA.isTWLC_of_firstCountable_or_minimizingSeq (hf : IsLSCA f)
    (hN1 : FirstCountableTopology X ∨
      ∃ x₀ : X, ∃ u : ℕ → X, Tendsto u atTop (𝓝 x₀) ∧ IsMinimizingSeq f u) : IsTWLC f :=
  hf.isSQRGI.isTWLC_of_firstCountable_or_minimizingSeq hN1

/-- Under the global $N_1^*$ condition, global `LSCA` implies global `STWLC`. -/
theorem IsLSCA.isSTWLC_of_firstCountable_or_minimizingSeq (hf : IsLSCA f)
    (hN1 : FirstCountableTopology X ∨
      ∃ x₀ : X, ∃ u : ℕ → X, Tendsto u atTop (𝓝 x₀) ∧ IsMinimizingSeq f u) : IsSTWLC f :=
  hf.isSQRGI.isSTWLC_of_firstCountable_or_minimizingSeq hN1

/-- Under the global $N_1^*$ condition, global `LM` implies global `TWLC`. -/
theorem IsLM.isTWLC_of_firstCountable_or_minimizingSeq (hf : IsLM f)
    (hN1 : FirstCountableTopology X ∨
      ∃ x₀ : X, ∃ u : ℕ → X, Tendsto u atTop (𝓝 x₀) ∧ IsMinimizingSeq f u) : IsTWLC f :=
  hf.isSQRGI.isTWLC_of_firstCountable_or_minimizingSeq hN1

/-- Under the global $N_1^*$ condition, global `LM` implies global `STWLC`. -/
theorem IsLM.isSTWLC_of_firstCountable_or_minimizingSeq (hf : IsLM f)
    (hN1 : FirstCountableTopology X ∨
      ∃ x₀ : X, ∃ u : ℕ → X, Tendsto u atTop (𝓝 x₀) ∧ IsMinimizingSeq f u) : IsSTWLC f :=
  hf.isSQRGI.isSTWLC_of_firstCountable_or_minimizingSeq hN1

end ConditionalGlobalImplications

end Papers.arxiv_2504_07451
