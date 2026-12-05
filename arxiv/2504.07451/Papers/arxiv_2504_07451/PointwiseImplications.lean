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

public import Papers.arxiv_2504_07451.Equivalences

import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Continuity Conditions Weaker Than Lower Semi-Continuity: Pointwise Implications

This module formalizes all pointwise unconditional and conditional implications between the 27
generalized lower semi-continuity conditions from Jacob Westerhout, Xin Guo, and Hien Duy Nguyen,
*"Continuity conditions weaker than lower semi-continuity"* (`arXiv:2504.07451v1`).

Specifically, we formalize:
- **Unconditional pointwise implications**: all direct and transitive implications among the
  pointwise conditions (`IsLSCAt`, `IsSLSCAt`, `IsLPCAt`, `IsSLPCAt`, `IsWLCAt`, `IsSWLCAt`,
  `IsLQCAt`, `IsSLQCAt`, `IsPLCAt`, `IsSPLCAt`, `IsSMAt`, `IsLMAt`, `IsLSCAAt`, `IsDSCAt`,
  `IsNonTrivDSCAt`, `IsSDSCAt`, `IsBLSCAAt`, `IsBSLSCAAt`, `IsRGIAt`, `IsISLSCAt`, `IsQRGIAt`,
  `IsSQRGIAt`, `IsTLCAt`, `IsSTLCAt`, `IsTWLCAt`, `IsSTWLCAt`), including the `[T1Space X]`
  repair for `PLC ⇒ DSC` (and unconditional `IsNonTrivDSCAt` versions) and the properness
  repair `(⨅ z, f z) < ⊤` for implications into `BLSCA` and `BSLSCA`.
- **First-countable pointwise implications**: implications holding under
  `[FirstCountableTopology X]`, including `SLSC ⇒ LSC`, `SLPC ⇒ LPC`, `SWLC ⇒ WLC`,
  `SLQC ⇒ LQC`, `SPLC ⇒ PLC`, `LM ⇒ SM`, `LSCA ⇒ SM`, `SDSC ⇒ NonTrivDSC` (and `SDSC ⇒ DSC`
  under `[T1Space X]`), `BSLSCA ⇒ BLSCA`, `ISLSC ⇒ RGI` (and `ISLSC ⇒ BSLSCA` under
  `(⨅ z, f z) < ⊤`), `SQRGI ↔ QRGI`, `STLC ⇒ TLC`, and `STWLC ↔ TWLC`.
- **Additional conditional pointwise implications**: implications under absence of jumps at `x`
  (`¬ HasJumpAt f x` and `¬ HasJump f`), existence of a convergent minimizing net or sequence,
  the `N₁*` disjunction (`FirstCountableTopology X` or a convergent minimizing sequence, required
  for `SQRGI ⇒ STWLC`), and empty minimizer set (`argmin f = ∅`).

## Main declarations

- Unconditional dot-notation implications: `IsLSCAt.isLPCAt`, `IsLSCAt.isSLSCAt`, `IsLSCAt.isSMAt`,
  `IsLSCAt.isLSCAAt`, `IsLSCAt.isRGIAt`, `IsLPCAt.isWLCAt`, `IsLPCAt.isSMAt`, `IsLPCAt.isDSCAt`,
  `IsLPCAt.isRGIAt`, `IsLPCAt.isTLCAt`, `IsWLCAt.isLQCAt`, `IsWLCAt.isPLCAt`, `IsLQCAt.isPLCAt`,
  `IsLQCAt.isQRGIAt`, `IsPLCAt.isNonTrivDSCAt`, `IsPLCAt.isDSCAt`, `IsPLCAt.isQRGIAt`,
  `IsSPLCAt.isSDSCAt`, `IsSPLCAt.isSQRGIAt`, `IsSPLCAt.isSTWLCAt`, `IsSMAt.isDSCAt`,
  `IsSMAt.isBLSCAAt`, `IsSMAt.isRGIAt`, `isLMAt_iff_isLSCAAt`, `IsLSCAAt.isBSLSCAAt`,
  `IsLSCAAt.isISLSCAt`, `IsNonTrivDSCAt.isQRGIAt`, `IsSDSCAt.isSQRGIAt`, `IsBLSCAAt.isRGIAt`,
  `IsBSLSCAAt.isISLSCAt`, `IsRGIAt.isQRGIAt`, `IsRGIAt.isISLSCAt`, `IsRGIAt.isTLCAt`,
  `IsRGIAt.isBLSCAAt`, `IsISLSCAt.isSQRGIAt`, `IsQRGIAt.isTWLCAt`, `IsTLCAt.isTWLCAt`,
  `IsTLCAt.isSTLCAt`, `IsSTLCAt.isSTWLCAt`, `IsTWLCAt.isSTWLCAt`.
- First-countable implications: `IsSLSCAt.isLSCAt`, `IsSLPCAt.isLPCAt`, `IsSWLCAt.isWLCAt`,
  `IsSLQCAt.isLQCAt`, `IsSPLCAt.isPLCAt`, `IsLMAt.isSMAt`, `IsLSCAAt.isSMAt`,
  `IsSDSCAt.isNonTrivDSCAt`, `IsSDSCAt.isDSCAt`, `IsBSLSCAAt.isBLSCAAt`, `IsISLSCAt.isRGIAt`,
  `IsISLSCAt.isBSLSCAAt`, `isQRGIAt_iff_isSQRGIAt`, `IsSTLCAt.isTLCAt`, `isTWLCAt_iff_isSTWLCAt`.
- Conditional implications: `IsPLCAt.isLPCAt_of_not_hasJumpAt`,
  `IsSPLCAt.isSLPCAt_of_not_hasJumpAt`, `IsRGIAt.isLSCAt_of_exists_minimizingNet`,
  `IsBLSCAAt.isLSCAAt_of_exists_minimizingNet`, `IsISLSCAt.isLSCAt_of_exists_minimizingSeq`,
  `IsBSLSCAAt.isLSCAt_of_exists_minimizingSeq`, `IsSQRGIAt.isQRGIAt_of_exists_minimizingSeq`,
  `IsSTWLCAt.isTWLCAt_of_exists_minimizingSeq`,
  `IsSQRGIAt.isQRGIAt_of_firstCountable_or_minimizingSeq`,
  `IsSQRGIAt.isSTWLCAt_of_firstCountable_or_minimizingSeq`,
  `IsSTWLCAt.isTWLCAt_of_firstCountable_or_minimizingSeq`,
  `IsISLSCAt.isRGIAt_of_firstCountable_or_minimizingSeq`,
  `IsTWLCAt.isBLSCAAt_of_argmin_eq_empty`, `IsSTWLCAt.isBSLSCAAt_of_argmin_eq_empty`.

## Source correspondence

- Source file: `main.tex` (Section 4.1 and Figure 1).

## Formalization Notes

- On non-$T_1$ spaces, nets over preorders with a maximal element can converge to points distinct
  from their terminal value, so `PLC ⇒ DSC` and `SDSC + N₁ ⇒ DSC` hold unconditionally for
  `IsNonTrivDSCAt` and require `[T1Space X]` for `IsDSCAt` (whereas `LPC ⇒ DSC` holds
  unconditionally via `LPC ⇒ SM ⇒ DSC`).
- When `⨅ z, f z = ⊤`, the open interval `(⨅ z, f z, ∞]` is empty, so `SM ⇒ BLSCA`,
  `LM ⇒ BSLSCA`, `LSCA ⇒ BSLSCA`, `RGI ⇒ BLSCA`, and `ISLSC + N₁ ⇒ BSLSCA` require
  `(⨅ z, f z) < ⊤`.
- On non-first-countable spaces without a convergent minimizing sequence, `SQRGI` (and hence
  `ISLSC`, `BSLSCA`, `SDSC`, `LSCA`, `LM`) does not imply `STWLC`; the implication
  `SQRGI ⇒ STWLC` holds under the `N₁*` condition (`FirstCountableTopology X` or existence of
  a convergent minimizing sequence).
-/

@[expose] public section

namespace Papers.arxiv_2504_07451

open Filter Function Set Topology

universe u v

/-! ### 1. Private Helpers -/

section Helpers

private theorem iInf_le_liminf_nhds {X : Type*} [TopologicalSpace X] (f : X → EReal) (x : X) :
    (⨅ z, f z) ≤ liminf f (𝓝 x) :=
  le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall (iInf_le f))

private theorem eq_iInf_of_iInf_eq_top {X : Type*} (f : X → EReal) (x : X)
    (htop : (⨅ z, f z) = ⊤) : f x = ⨅ z, f z :=
  (top_le_iff.mp (htop ▸ iInf_le f x)).trans htop.symm

private theorem liminf_nhds_le_liminf_comp {X I : Type*} [TopologicalSpace X] [Preorder I]
    {f : X → EReal} {u : I → X} {x : X} (hu : Tendsto u atTop (𝓝 x)) :
    liminf f (𝓝 x) ≤ liminf (f ∘ u) atTop := by
  rw [liminf_nhds_eq_iSup_iInf]
  exact iSup₂_le fun U hU ↦ le_liminf_of_le (by isBoundedDefault)
    ((hu.eventually hU).mono fun α hα ↦ iInf₂_le (u α) hα)

private theorem antitone_liminf_le {I : Type*} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    {g : I → EReal} (hg : Antitone g) (α : I) : liminf g atTop ≤ g α := by
  rw [liminf_atTop_eq_iSup_iInf]; refine iSup_le fun β ↦ ?_
  obtain ⟨γ, hβγ, hαγ⟩ := directed_of (· ≤ ·) β α
  exact (iInf₂_le γ hβγ).trans (hg hαγ)

private theorem not_isMinimizingSeq_of_nhds_iInf_lt {X : Type*} [TopologicalSpace X]
    {f : X → EReal} {x : X} {U : Set X} (hU : U ∈ 𝓝 x) (hlt : (⨅ z, f z) < ⨅ z ∈ U, f z) :
    ¬ ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧ IsMinimizingSeq f u := by
  rintro ⟨u, hu, hmin⟩
  have hle : (⨅ z ∈ U, f z) ≤ liminf (f ∘ u) atTop :=
    le_liminf_of_le (by isBoundedDefault) ((hu.eventually hU).mono fun _ hz ↦ iInf₂_le _ hz)
  rw [isMinimizingSeq_def] at hmin; rw [hmin.liminf_eq] at hle; exact hlt.not_ge hle

private theorem exists_nhds_lt_iInf {X : Type*} [TopologicalSpace X] {f : X → EReal} {x : X}
    {b : EReal} (h : b < liminf f (𝓝 x)) : ∃ U ∈ 𝓝 x, b < ⨅ z ∈ U, f z := by
  rw [liminf_nhds_eq_iSup_iInf, lt_iSup_iff] at h
  obtain ⟨U, hU⟩ := h; obtain ⟨hU_mem, hU_lt⟩ := lt_iSup_iff.mp hU; exact ⟨U, hU_mem, hU_lt⟩

private theorem exists_lt_of_iInf_lt {X : Type*} {s : Set X} {f : X → EReal} {b : EReal}
    (h : (⨅ z ∈ s, f z) < b) : ∃ z ∈ s, f z < b := by
  by_contra! hle; exact h.not_ge (le_iInf₂ hle)

private theorem exists_lt_of_iInf_lt' {X : Type*} {f : X → EReal} {b : EReal}
    (h : (⨅ z, f z) < b) : ∃ z : X, f z < b := by
  by_contra! hle; exact h.not_ge (le_iInf hle)

private theorem not_isJumpPoint_of_lt_lt {X : Type*} {f : X → EReal} {x y z : X}
    (hyz : f y < f z) (hzx : f z < f x) : ¬ IsJumpPoint f x y := by
  rintro (hj | hj) <;> rw [isJump_def] at hj
  · exact (hyz.trans hzx).asymm hj.1
  · exact hj.2.2.2 ⟨z, hyz, hzx⟩

private theorem exists_lt_lt_of_not_isJumpPoint {X : Type*} {f : X → EReal} {x y : X}
    (hy : f y < f x) (hnj : ¬ IsJumpPoint f x y) : ∃ y' : X, f y < f y' ∧ f y' < f x := by
  by_contra! hno
  exact hnj (Or.inr ((isJump_def f (f y) (f x)).mpr
    ⟨hy, ⟨y, rfl⟩, ⟨x, rfl⟩, fun ⟨z, hyz, hzx⟩ ↦ hzx.not_ge (hno z hyz)⟩))

private theorem eq_iInf_of_not_exists_between {X : Type*} {f : X → EReal} {b : EReal}
    (hno : ¬ ∃ y : X, (⨅ z, f z) < f y ∧ f y < b) {z : X} (hz : f z < b) :
    f z = ⨅ w, f w := by
  refine le_antisymm ?_ (iInf_le f z); by_contra! hlt; exact hno ⟨z, hlt, hz⟩

private theorem exists_lt_not_jump_or_gap {X : Type*} (f : X → EReal) (x : X)
    (hmx : (⨅ z, f z) < f x) :
    (∃ y : X, (⨅ z, f z) < f y ∧ f y < f x ∧ ¬ IsJumpPoint f x y) ∨
      (∃ b : EReal, (⨅ z, f z) < b ∧ ∀ z : X, f z < b → f z = ⨅ w, f w) := by
  by_cases hy₁ : ∃ y₁ : X, (⨅ z, f z) < f y₁ ∧ f y₁ < f x
  · obtain ⟨y₁, hmy₁, hy₁x⟩ := hy₁
    by_cases hy₂ : ∃ y₂ : X, (⨅ z, f z) < f y₂ ∧ f y₂ < f y₁
    · obtain ⟨y₂, hmy₂, hy₂y₁⟩ := hy₂
      exact Or.inl ⟨y₂, hmy₂, hy₂y₁.trans hy₁x, not_isJumpPoint_of_lt_lt hy₂y₁ hy₁x⟩
    · exact Or.inr ⟨f y₁, hmy₁, fun _ hz ↦ eq_iInf_of_not_exists_between hy₂ hz⟩
  · exact Or.inr ⟨f x, hmx, fun _ hz ↦ eq_iInf_of_not_exists_between hy₁ hz⟩

private theorem iInf_comp_eq_of_tendsto {X I : Type*} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    {f : X → EReal} {u : I → X} (hmin : Tendsto (f ∘ u) atTop (𝓝 (⨅ z, f z))) :
    (⨅ α : I, f (u α)) = ⨅ z : X, f z :=
  le_antisymm (ge_of_tendsto hmin (Eventually.of_forall fun α ↦ iInf_le (f ∘ u) α))
    (le_iInf fun α ↦ iInf_le f (u α))

private theorem tendsto_of_forall_mem_antitone_basis {X : Type*} [TopologicalSpace X] {x : X}
    {V : ℕ → Set X} (hV : (𝓝 x).HasAntitoneBasis V) {u : ℕ → X} (hu : ∀ n, u n ∈ V n) :
    Tendsto u atTop (𝓝 x) := by
  simp only [hV.tendsto_right_iff, true_implies, eventually_atTop]
  exact fun n ↦ ⟨n, fun k hk ↦ hV.antitone hk (hu k)⟩

private theorem exists_seq_lt_of_forall_nhds {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] (f : X → EReal) (x : X) (b : EReal)
    (hU : ∀ U ∈ 𝓝 x, ∃ z ∈ U, f z < b) :
    ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧ ∀ n, f (u n) < b := by
  obtain ⟨V, hV⟩ := (𝓝 x).exists_antitone_basis
  choose u hu_mem hu_lt using fun n ↦ hU (V n) (hV.mem n)
  exact ⟨u, tendsto_of_forall_mem_antitone_basis hV hu_mem, hu_lt⟩

private theorem tendsto_one_div_add_nat_nhds_zero :
    Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_atTop.mpr fun r ↦
    ⟨Nat.ceil r, fun _ hn ↦ by have := Nat.le_of_ceil_le hn; linarith⟩)

private theorem exists_seq_tendsto_nhds_liminf {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] (f : X → EReal) (x : X) :
    ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧ Tendsto (f ∘ u) atTop (𝓝 (liminf f (𝓝 x))) := by
  obtain ⟨V, hV⟩ := (𝓝 x).exists_antitone_basis
  have hViInf : ∀ n : ℕ, (⨅ z ∈ V n, f z) ≤ liminf f (𝓝 x) := fun n ↦ by
    rw [liminf_nhds_eq_iSup_iInf]; exact le_biSup (fun U ↦ ⨅ z ∈ U, f z) (hV.mem n)
  cases hL : liminf f (𝓝 x) using EReal.rec with
  | bot =>
    choose u hu_mem hu_lt using fun n : ℕ ↦
      exists_lt_of_iInf_lt ((hViInf n).trans_lt (hL ▸ EReal.bot_lt_coe (-((n : ℝ) + 1))))
    refine ⟨u, tendsto_of_forall_mem_antitone_basis hV hu_mem,
      tendsto_order.mpr ⟨fun _ ha ↦ absurd ha not_lt_bot, fun b hb ↦ ?_⟩⟩
    cases b using EReal.rec with
    | bot => exact absurd hb (lt_irrefl _)
    | coe r =>
      obtain ⟨N, hN⟩ := exists_nat_gt (-r)
      refine eventually_atTop.mpr ⟨N, fun n hn ↦ (hu_lt n).trans (EReal.coe_lt_coe_iff.mpr ?_)⟩
      have hNn : (N : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
    | top => exact Eventually.of_forall fun n ↦ (hu_lt n).trans (EReal.coe_lt_top _)
  | coe r =>
    have hlow : ∀ n : ℕ, ∃ W ∈ 𝓝 x, ((r - 1 / ((n : ℝ) + 1) : ℝ) : EReal) < ⨅ z ∈ W, f z :=
      fun n ↦ exists_nhds_lt_iInf <| by
        rw [hL, EReal.coe_lt_coe_iff]; have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    choose W hW_mem hW_lt using hlow
    let U : ℕ → Set X := fun n ↦ V n ∩ ⋂ k ≤ n, W k
    have hU_mem : ∀ n, U n ∈ 𝓝 x := fun n ↦
      inter_mem (hV.mem n) ((biInter_mem (finite_le_nat n)).mpr fun k _ ↦ hW_mem k)
    have hex : ∀ n : ℕ, ∃ z ∈ U n, f z < ((r + 1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
      intro n; refine exists_lt_of_iInf_lt ?_
      have hle : (⨅ z ∈ U n, f z) ≤ liminf f (𝓝 x) := by
        rw [liminf_nhds_eq_iSup_iInf]; exact le_biSup (fun S ↦ ⨅ z ∈ S, f z) (hU_mem n)
      refine hle.trans_lt ?_; rw [hL, EReal.coe_lt_coe_iff]
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    choose u hu_mem hu_lt using hex
    refine ⟨u, tendsto_of_forall_mem_antitone_basis hV fun n ↦ (hu_mem n).1, ?_⟩
    have h1 : Tendsto (fun n : ℕ ↦ ((r - 1 / ((n : ℝ) + 1) : ℝ) : EReal)) atTop (𝓝 (r : EReal)) :=
      continuous_coe_real_ereal.continuousAt.tendsto.comp
        (by simpa using tendsto_const_nhds.sub tendsto_one_div_add_nat_nhds_zero)
    have h2 : Tendsto (fun n : ℕ ↦ ((r + 1 / ((n : ℝ) + 1) : ℝ) : EReal)) atTop (𝓝 (r : EReal)) :=
      continuous_coe_real_ereal.continuousAt.tendsto.comp
        (by simpa using tendsto_const_nhds.add tendsto_one_div_add_nat_nhds_zero)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 (fun n ↦ ?_) (fun n ↦ (hu_lt n).le)
    exact (hW_lt n).le.trans (biInf_le f (mem_iInter₂.mp (hu_mem n).2 n le_rfl))
  | top =>
    have hfx : f x = ⊤ := top_le_iff.mp <| by
      rw [← hL, liminf_nhds_eq_iSup_iInf]; exact iSup₂_le fun U hU ↦ biInf_le f (mem_of_mem_nhds hU)
    refine ⟨fun _ ↦ x, tendsto_const_nhds, ?_⟩; simp only [comp_def, hfx, tendsto_const_nhds]

private theorem exists_minimizingSeq_of_forall_nhds_iInf_le {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] (f : X → EReal) (x : X)
    (hU : ∀ U ∈ 𝓝 x, (⨅ z ∈ U, f z) ≤ ⨅ z, f z) :
    ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧ IsMinimizingSeq f u := by
  obtain ⟨u, hu, hfu⟩ := exists_seq_tendsto_nhds_liminf f x
  have hlim : liminf f (𝓝 x) = ⨅ z, f z :=
    le_antisymm (by rw [liminf_nhds_eq_iSup_iInf]; exact iSup₂_le hU) (iInf_le_liminf_nhds f x)
  exact ⟨u, hu, by rw [isMinimizingSeq_def, ← hlim]; exact hfu⟩

private theorem exists_subseq_antitone_or_strictAnti {X : Type*} [TopologicalSpace X]
    (f : X → EReal) (x : X) {u : ℕ → X} (hu : Tendsto u atTop (𝓝 x))
    (hmin : IsMinimizingSeq f u) (a : EReal) (ha : (⨅ z, f z) < a) :
    (∃ v : ℕ → X, (∀ n, v n ∈ argmin f) ∧ Tendsto v atTop (𝓝 x)) ∨
      (∃ v : ℕ → X, Tendsto v atTop (𝓝 x) ∧ StrictAnti (f ∘ v) ∧
        (∀ n, f (v n) ≤ a) ∧ Tendsto (f ∘ v) atTop (𝓝 (⨅ z, f z))) := by
  let m : EReal := ⨅ z, f z; rw [isMinimizingSeq_def] at hmin
  by_cases hev : ∃ N : ℕ, ∀ n ≥ N, f (u n) = m
  · obtain ⟨N, hN⟩ := hev
    exact Or.inl ⟨fun n ↦ u (n + N),
      fun n ↦ (mem_argmin_iff f _).mpr (hN _ (Nat.le_add_left N n)),
      hu.comp (tendsto_add_atTop_nat N)⟩
  · right; push Not at hev
    have hfreq : ∀ N : ℕ, ∃ n ≥ N, m < f (u n) := fun N ↦ by
      obtain ⟨n, hn, hne⟩ := hev N; exact ⟨n, hn, lt_of_le_of_ne (iInf_le f (u n)) (Ne.symm hne)⟩
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hmin (Iio_mem_nhds ha))
    let k₀ : ℕ := Classical.choose (hfreq N₀)
    have hk₀_ge : N₀ ≤ k₀ := (Classical.choose_spec (hfreq N₀)).1
    have hk₀_gt : m < f (u k₀) := (Classical.choose_spec (hfreq N₀)).2
    have hstep : ∀ k : ℕ, m < f (u k) → ∃ j : ℕ, k + 1 ≤ j ∧ m < f (u j) ∧ f (u j) < f (u k) := by
      intro k hk; obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hmin (Iio_mem_nhds hk))
      obtain ⟨j, hj1, hj2⟩ := hfreq (max (k + 1) N₁)
      exact ⟨j, (le_max_left _ _).trans hj1, hj2, hN₁ j ((le_max_right _ _).trans hj1)⟩
    let φ : ℕ → ℕ := Nat.rec k₀ (fun _ cur ↦
      if h : m < f (u cur) then Classical.choose (hstep cur h) else cur + 1)
    have hφ_prop :
        ∀ n : ℕ, m < f (u (φ n)) ∧ φ n < φ (n + 1) ∧ f (u (φ (n + 1))) < f (u (φ n)) := by
      intro n; induction n with
      | zero =>
        change m < f (u k₀) ∧ k₀ < φ 1 ∧ f (u (φ 1)) < f (u k₀)
        have h1 : φ 1 = Classical.choose (hstep k₀ hk₀_gt) := dite_eq_left hk₀_gt
        have hs := Classical.choose_spec (hstep k₀ hk₀_gt)
        rw [h1]; exact ⟨hk₀_gt, Nat.lt_of_succ_le hs.1, hs.2.2⟩
      | succ n ih =>
        have hcur : m < f (u (φ (n + 1))) := by
          have hdef : φ (n + 1) = Classical.choose (hstep (φ n) ih.1) := dite_eq_left ih.1
          rw [hdef]; exact (Classical.choose_spec (hstep (φ n) ih.1)).2.1
        have hdef : φ (n + 2) = Classical.choose (hstep (φ (n + 1)) hcur) := dite_eq_left hcur
        have hs := Classical.choose_spec (hstep (φ (n + 1)) hcur)
        rw [hdef]; exact ⟨hcur, Nat.lt_of_succ_le hs.1, hs.2.2⟩
    have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun n ↦ (hφ_prop n).2.1
    have hfu_strict : StrictAnti (f ∘ u ∘ φ) := strictAnti_nat_of_succ_lt fun n ↦ (hφ_prop n).2.2
    exact ⟨u ∘ φ, hu.comp hφ_strict.tendsto_atTop, hfu_strict,
      fun n ↦ (hfu_strict.antitone (Nat.zero_le n)).trans (hN₀ k₀ hk₀_ge).le,
      hmin.comp hφ_strict.tendsto_atTop⟩

private def TailIdx {I : Type u} [LE I] (α₀ : I) : Type u := {β : I // α₀ ≤ β}

private instance {I : Type u} [Preorder I] (α₀ : I) : Preorder (TailIdx α₀) :=
  Subtype.preorder _

private instance {I : Type u} [Preorder I] [IsDirectedOrder I] (α₀ : I) :
    IsDirectedOrder (TailIdx α₀) where
  directed a b := by
    obtain ⟨γ, haγ, hbγ⟩ := directed_of (· ≤ ·) a.1 b.1
    exact ⟨⟨γ, a.2.trans haγ⟩, haγ, hbγ⟩

private instance {I : Type u} [Preorder I] (α₀ : I) : Nonempty (TailIdx α₀) := ⟨⟨α₀, le_rfl⟩⟩

private theorem tendsto_tailIdx {I : Type u} {α : Type*} [Preorder I] [IsDirectedOrder I]
    [Nonempty I] (α₀ : I) {u : I → α} {F : Filter α} (hu : Tendsto u atTop F) :
    Tendsto (fun β : TailIdx α₀ ↦ u β.1) atTop F := by
  rw [Filter.tendsto_def]; intro S hS
  obtain ⟨γ₀, hγ₀⟩ := eventually_atTop.mp (hu hS)
  obtain ⟨γ, hα₀γ, hγ₀γ⟩ := directed_of (· ≤ ·) α₀ γ₀
  exact eventually_atTop.mpr ⟨⟨γ, hα₀γ⟩, fun β hβ ↦ hγ₀ β.1 (hγ₀γ.trans hβ)⟩

private def StrictTailIdx {I : Type u} [LE I] (α₀ : I) : Type u := {β : I // α₀ ≤ β}

private instance {I : Type u} [Preorder I] (α₀ : I) : PartialOrder (StrictTailIdx α₀) where
  le a b := a.1 = b.1 ∨ a.1 < b.1
  lt a b := a.1 < b.1
  le_refl _ := Or.inl rfl
  le_trans := by
    rintro a b c (hab | hab) (hbc | hbc)
    · exact Or.inl (hab.trans hbc)
    · exact Or.inr (hab ▸ hbc)
    · exact Or.inr (hbc ▸ hab)
    · exact Or.inr (hab.trans hbc)
  le_antisymm := by
    rintro a b (hab | hab) (hba | hba)
    · exact Subtype.ext hab
    · exact Subtype.ext hab
    · exact Subtype.ext hba.symm
    · exact absurd (hab.trans hba) (lt_irrefl _)
  lt_iff_le_not_ge a b := by
    refine ⟨fun hab ↦ ⟨Or.inr hab, ?_⟩, fun ⟨hab, hba⟩ ↦ ?_⟩
    · rintro (hba | hba)
      · exact hab.ne hba.symm
      · exact (lt_irrefl _) (hab.trans hba)
    · rcases hab with hab | hab
      · exact absurd (Or.inl hab.symm) hba
      · exact hab

private instance {I : Type u} [Preorder I] (α₀ : I) : Nonempty (StrictTailIdx α₀) := ⟨⟨α₀, le_rfl⟩⟩

private theorem isDirected_strictTailIdx {I : Type u} [Preorder I] [IsDirectedOrder I]
    (hnt : IsNonTrivialPreorder I) (α₀ : I) : IsDirectedOrder (StrictTailIdx α₀) where
  directed a b := by
    obtain ⟨c, hac, hbc⟩ := directed_of (· ≤ ·) a.1 b.1
    obtain ⟨d, hcd⟩ := hnt c
    exact ⟨⟨d, (a.2.trans_lt (hac.trans_lt hcd)).le⟩,
      Or.inr (hac.trans_lt hcd), Or.inr (hbc.trans_lt hcd)⟩

private theorem tendsto_strictTailIdx {I : Type u} {α : Type*} [Preorder I] [IsDirectedOrder I]
    [Nonempty I] (hnt : IsNonTrivialPreorder I) (α₀ : I) {u : I → α} {F : Filter α}
    (hu : Tendsto u atTop F) :
    Tendsto (fun β : StrictTailIdx α₀ ↦ u β.1) atTop F := by
  have := isDirected_strictTailIdx hnt α₀; rw [Filter.tendsto_def]; intro S hS
  obtain ⟨γ₀, hγ₀⟩ := eventually_atTop.mp (hu hS)
  obtain ⟨γ, hα₀γ, hγ₀γ⟩ := directed_of (· ≤ ·) α₀ γ₀; obtain ⟨δ, hγδ⟩ := hnt γ
  refine eventually_atTop.mpr ⟨⟨δ, (hα₀γ.trans_lt hγδ).le⟩, fun k hk ↦ hγ₀ k.1 ?_⟩
  rcases hk with rfl | hlt
  · exact (hγ₀γ.trans_lt hγδ).le
  · exact (hγ₀γ.trans_lt (hγδ.trans hlt)).le

private theorem antitone_strictTailIdx {I : Type u} [Preorder I] (α₀ : I) {g : I → EReal}
    (hg : StrictAnti g) : Antitone (fun β : StrictTailIdx α₀ ↦ g β.1) := by
  rintro a b (hab | hab)
  · exact le_of_eq (congrArg g hab.symm)
  · exact (hg hab).le

private theorem tendsto_atTop_of_cofinal {I J : Type*} [Preorder I] [Preorder J]
    [IsDirectedOrder J] [Nonempty J] (hJ : IsNonTrivialPreorder J) {φ : J → I}
    (hmono : StrictMono φ) (hcof : ∀ α : I, ∃ j : J, α ≤ φ j) :
    Tendsto φ atTop atTop :=
  tendsto_atTop_atTop.mpr fun α ↦ by
    obtain ⟨j₀, hj₀⟩ := hcof α; obtain ⟨j, hj₀j⟩ := hJ j₀
    exact ⟨j, fun _ hk ↦ hj₀.trans (hmono (hj₀j.trans_le hk)).le⟩

private theorem isEventuallyConst_tail_eq_of_tendsto {I : Type*} [Preorder I] [IsDirectedOrder I]
    {g : I → EReal} {c : EReal} (hg : Tendsto g atTop (𝓝 c)) (hev : IsEventuallyConst g) :
    ∃ β : I, ∀ γ : I, β ≤ γ → g γ = c := by
  rw [isEventuallyConst_def] at hev; obtain ⟨β, hβ⟩ := hev; have : Nonempty I := ⟨β⟩
  have hgc : Tendsto g atTop (𝓝 (g β)) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨β, fun γ hγ ↦ (hβ γ hγ).symm⟩)
  exact ⟨β, fun γ hγ ↦ (hβ γ hγ).trans (tendsto_nhds_unique hgc hg)⟩

private def ULiftNat : Type u := ULift.{u} ℕ

private instance : Preorder ULiftNat.{u} where
  le a b := a.down ≤ b.down; lt a b := a.down < b.down
  le_refl _ := le_rfl; le_trans _ _ _ := le_trans; lt_iff_le_not_ge _ _ := lt_iff_le_not_ge

private instance : IsDirectedOrder ULiftNat.{u} where
  directed a b := ⟨⟨max a.down b.down⟩, Nat.le_max_left _ _, Nat.le_max_right _ _⟩

private instance : Nonempty ULiftNat.{u} := ⟨⟨0⟩⟩

private theorem tendsto_uLiftNat_down :
    Tendsto (fun n : ULiftNat.{u} ↦ n.down) atTop atTop :=
  tendsto_atTop_atTop.mpr fun n ↦ ⟨⟨n⟩, fun _ hk ↦ hk⟩

end Helpers

/-! ### 2. Unconditional Pointwise Implications -/

section UnconditionalImplications

variable {X : Type u} [TopologicalSpace X] {f : X → EReal} {x : X}

/-! #### 2.1 From `IsLSCAt` and `IsSLSCAt` -/

/-- Pointwise `LSC` implies pointwise `LPC`. -/
theorem IsLSCAt.isLPCAt (h : IsLSCAt f x) : IsLPCAt f x := by
  rw [isLSCAt_def] at h; rw [isLPCAt_def]; exact fun _ hy ↦ hy.trans_le h

/-- Pointwise `LSC` implies pointwise `SLSC`. -/
theorem IsLSCAt.isSLSCAt (h : IsLSCAt f x) : IsSLSCAt f x := by
  rw [isLSCAt_def] at h; rw [isSLSCAt_def]; exact fun _ hu ↦ h.trans (liminf_nhds_le_liminf_comp hu)

/-- Pointwise `SLSC` implies pointwise `SLPC`. -/
theorem IsSLSCAt.isSLPCAt (h : IsSLSCAt f x) : IsSLPCAt f x := by
  rw [isSLSCAt_def] at h; rw [isSLPCAt_def]; exact fun _ hy u hu ↦ hy.trans_le (h u hu)

/-- Pointwise `SLSC` implies pointwise `LSCA`. -/
theorem IsSLSCAt.isLSCAAt (h : IsSLSCAt f x) : IsLSCAAt f x := by
  rw [isSLSCAt_def] at h; rw [isLSCAAt_iff_liminf]; exact fun u hu _ ↦ h u hu

/-- Pointwise `LSC` implies pointwise `LSCA`. -/
theorem IsLSCAt.isLSCAAt (h : IsLSCAt f x) : IsLSCAAt f x := h.isSLSCAt.isLSCAAt

/-! #### 2.2 From `IsLPCAt` and `IsSLPCAt` -/

/-- Pointwise `LPC` implies pointwise `WLC`. -/
theorem IsLPCAt.isWLCAt (h : IsLPCAt f x) : IsWLCAt f x := by
  rw [isLPCAt_def] at h; rw [isWLCAt_def]; intro y hy
  obtain ⟨U, hU, hyU⟩ := exists_nhds_lt_iInf (h y hy); exact ⟨U, hU, hyU.le⟩

/-- Pointwise `LPC` implies pointwise `SLPC`. -/
theorem IsLPCAt.isSLPCAt (h : IsLPCAt f x) : IsSLPCAt f x := by
  rw [isLPCAt_def] at h; rw [isSLPCAt_def]
  exact fun y hy _ hu ↦ (h y hy).trans_le (liminf_nhds_le_liminf_comp hu)

/-- Pointwise `LPC` implies pointwise `SM`. -/
theorem IsLPCAt.isSMAt (h : IsLPCAt f x) : IsSMAt f x := by
  rw [isLPCAt_def] at h; rw [isSMAt_def]; intro I _ _ _ u hu hanti α; by_contra! hlt
  exact ((h (u α) hlt).trans_le ((liminf_nhds_le_liminf_comp hu).trans
    (antitone_liminf_le hanti α))).false

/-- Pointwise `LSC` implies pointwise `SM`. -/
theorem IsLSCAt.isSMAt (h : IsLSCAt f x) : IsSMAt f x := h.isLPCAt.isSMAt

/-- Pointwise `LPC` implies pointwise `RGI`. -/
theorem IsLPCAt.isRGIAt (h : IsLPCAt f x) : IsRGIAt f x := by
  rw [isLPCAt_def] at h; rw [isRGIAt_def]
  by_cases hfx : f x = ⨅ z, f z
  · exact Or.inl hfx
  · right; obtain ⟨y, hy⟩ := exists_lt_of_iInf_lt' (lt_of_le_of_ne (iInf_le f x) (Ne.symm hfx))
    exact exists_nhds_lt_iInf ((iInf_le f y).trans_lt (h y hy))

/-- Pointwise `LSC` implies pointwise `RGI`. -/
theorem IsLSCAt.isRGIAt (h : IsLSCAt f x) : IsRGIAt f x := h.isLPCAt.isRGIAt

/-- Pointwise `SLPC` implies pointwise `SWLC`. -/
theorem IsSLPCAt.isSWLCAt (h : IsSLPCAt f x) : IsSWLCAt f x := by
  rw [isSLPCAt_iff_eventually_lt] at h; rw [isSWLCAt_def]
  exact fun y hy u hu ↦ (h y hy u hu).mono fun _ hn ↦ hn.le

/-- Pointwise `SLPC` implies pointwise `LM`. -/
theorem IsSLPCAt.isLMAt (h : IsSLPCAt f x) : IsLMAt f x := by
  rw [isSLPCAt_def] at h; rw [isLMAt_def]; intro u hu hanti n; by_contra! hlt
  exact ((h (u n) hlt u hu).trans_le (antitone_liminf_le hanti n)).false

/-- Pointwise `SLPC` implies pointwise `LSCA`. -/
theorem IsSLPCAt.isLSCAAt (h : IsSLPCAt f x) : IsLSCAAt f x := by
  have hlm := h.isLMAt; rw [isLMAt_def] at hlm; rw [isLSCAAt_iff_liminf]
  exact fun u hu hanti ↦
    le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦ hlm u hu hanti n)

/-- Pointwise `SLPC` implies pointwise `ISLSC`. -/
theorem IsSLPCAt.isISLSCAt (h : IsSLPCAt f x) : IsISLSCAt f x := by
  rw [isSLPCAt_def] at h; rw [isISLSCAt_def]
  by_cases hfx : f x = ⨅ z, f z
  · exact Or.inl hfx
  · right; rintro ⟨u, hu, hmin⟩
    obtain ⟨y, hy⟩ := exists_lt_of_iInf_lt' (lt_of_le_of_ne (iInf_le f x) (Ne.symm hfx))
    have h1 : f y < liminf (f ∘ u) atTop := h y hy u hu
    rw [isMinimizingSeq_def] at hmin; rw [hmin.liminf_eq] at h1; exact h1.not_ge (iInf_le f y)

/-- Pointwise `SLSC` implies pointwise `ISLSC`. -/
theorem IsSLSCAt.isISLSCAt (h : IsSLSCAt f x) : IsISLSCAt f x := h.isSLPCAt.isISLSCAt

/-- Pointwise `SLPC` implies pointwise `STLC`. -/
theorem IsSLPCAt.isSTLCAt (h : IsSLPCAt f x) : IsSTLCAt f x := by
  rw [isSLPCAt_iff_eventually_lt] at h; rw [isSTLCAt_def]
  by_cases hfx : f x = ⨅ z, f z
  · exact Or.inl hfx
  · right; obtain ⟨y, hy⟩ := exists_lt_of_iInf_lt' (lt_of_le_of_ne (iInf_le f x) (Ne.symm hfx))
    exact ⟨y, fun u hu ↦ h y hy u hu⟩

/-! #### 2.3 From `IsWLCAt`, `IsSWLCAt`, `IsLQCAt`, `IsSLQCAt`, `IsPLCAt`, and `IsSPLCAt` -/

/-- Pointwise `WLC` implies pointwise `LQC`. -/
theorem IsWLCAt.isLQCAt (h : IsWLCAt f x) : IsLQCAt f x := by
  rw [isWLCAt_def] at h; rw [isLQCAt_def, liminf_nhds_eq_iSup_iInf]; intro y hy
  obtain ⟨U, hU, hyU⟩ := h y hy; exact hyU.trans (le_biSup (fun V ↦ ⨅ z ∈ V, f z) hU)

/-- Pointwise `WLC` implies pointwise `SWLC`. -/
theorem IsWLCAt.isSWLCAt (h : IsWLCAt f x) : IsSWLCAt f x := by
  rw [isWLCAt_iff_forall_mem] at h; rw [isSWLCAt_def]; intro y hy u hu
  obtain ⟨U, hU, hyU⟩ := h y hy; exact (hu.eventually hU).mono fun _ hz ↦ hyU _ hz

/-- Pointwise `WLC` implies pointwise `PLC`. -/
theorem IsWLCAt.isPLCAt (h : IsWLCAt f x) : IsPLCAt f x := by
  rw [isWLCAt_def] at h; rw [isPLCAt_def]; exact fun y hy _ ↦ h y hy

/-- Pointwise `SWLC` implies pointwise `SLQC`. -/
theorem IsSWLCAt.isSLQCAt (h : IsSWLCAt f x) : IsSLQCAt f x := by
  rw [isSWLCAt_def] at h; rw [isSLQCAt_def]
  exact fun y hy u hu ↦ le_liminf_of_le (by isBoundedDefault) (h y hy u hu)

/-- Pointwise `SWLC` implies pointwise `SPLC`. -/
theorem IsSWLCAt.isSPLCAt (h : IsSWLCAt f x) : IsSPLCAt f x := by
  rw [isSWLCAt_def] at h; rw [isSPLCAt_def]; exact fun y hy _ ↦ h y hy

/-- Pointwise `SLPC` implies pointwise `SPLC`. -/
theorem IsSLPCAt.isSPLCAt (h : IsSLPCAt f x) : IsSPLCAt f x := h.isSWLCAt.isSPLCAt

/-- Pointwise `LQC` implies pointwise `SLQC`. -/
theorem IsLQCAt.isSLQCAt (h : IsLQCAt f x) : IsSLQCAt f x := by
  rw [isLQCAt_def] at h; rw [isSLQCAt_def]
  exact fun y hy _ hu ↦ (h y hy).trans (liminf_nhds_le_liminf_comp hu)

/-- Pointwise `LQC` implies pointwise `PLC`. -/
theorem IsLQCAt.isPLCAt (h : IsLQCAt f x) : IsPLCAt f x := by
  rw [isLQCAt_def] at h; rw [isPLCAt_def]; intro y hy hnj
  obtain ⟨y', hyy', hy'x⟩ := exists_lt_lt_of_not_isJumpPoint hy hnj
  obtain ⟨U, hU, hyU⟩ := exists_nhds_lt_iInf (hyy'.trans_le (h y' hy'x))
  exact ⟨U, hU, hyU.le⟩

/-- Pointwise `LQC` implies pointwise `QRGI`. -/
theorem IsLQCAt.isQRGIAt (h : IsLQCAt f x) : IsQRGIAt f x := by
  rw [isLQCAt_def] at h; rw [isQRGIAt_def, or_comm]
  by_cases hU : ∃ U ∈ 𝓝 x, (⨅ z, f z) < ⨅ z ∈ U, f z
  · exact Or.inl hU
  · right; push Not at hU
    have hlim : liminf f (𝓝 x) ≤ ⨅ z, f z := by
      rw [liminf_nhds_eq_iSup_iInf]; exact iSup₂_le hU
    intro V hV
    by_cases hfx : f x = ⨅ z, f z
    · exact ⟨x, mem_of_mem_nhds hV, hfx⟩
    · obtain ⟨z, hzV, hzx⟩ :=
        exists_lt_of_iInf_lt ((hU V hV).trans_lt (lt_of_le_of_ne (iInf_le f x) (Ne.symm hfx)))
      exact ⟨z, hzV, le_antisymm ((h z hzx).trans hlim) (iInf_le f z)⟩

/-- Pointwise `SLQC` implies pointwise `SPLC`. -/
theorem IsSLQCAt.isSPLCAt (h : IsSLQCAt f x) : IsSPLCAt f x := by
  rw [isSLQCAt_def] at h; rw [isSPLCAt_def]; intro y hy hnj u hu
  obtain ⟨y', hyy', hy'x⟩ := exists_lt_lt_of_not_isJumpPoint hy hnj
  exact (eventually_lt_of_lt_liminf (hyy'.trans_le (h y' hy'x u hu))).mono fun _ hn ↦ hn.le

/-- Pointwise `SLQC` implies pointwise `SQRGI`. -/
theorem IsSLQCAt.isSQRGIAt (h : IsSLQCAt f x) : IsSQRGIAt f x := by
  rw [isSLQCAt_def] at h; rw [isSQRGIAt_def]
  by_cases hseq : ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧ IsMinimizingSeq f u
  · right; obtain ⟨u, hu, hmin⟩ := hseq
    by_cases hfx : f x = ⨅ z, f z
    · exact ⟨fun _ ↦ x, fun _ ↦ (mem_argmin_iff f x).mpr hfx, tendsto_const_nhds⟩
    · have hlt : (⨅ z, f z) < f x := lt_of_le_of_ne (iInf_le f x) (Ne.symm hfx)
      rw [isMinimizingSeq_def] at hmin
      obtain ⟨N, hN⟩ := eventually_atTop.mp (hmin (Iio_mem_nhds hlt))
      refine ⟨fun n ↦ u (n + N), fun n ↦ (mem_argmin_iff f _).mpr ?_,
        hu.comp (tendsto_add_atTop_nat N)⟩
      have hle : f (u (n + N)) ≤ liminf (f ∘ u) atTop :=
        h (u (n + N)) (hN _ (Nat.le_add_left N n)) u hu
      rw [hmin.liminf_eq] at hle; exact le_antisymm hle (iInf_le f _)
  · exact Or.inl hseq

/-- Pointwise `PLC` implies pointwise `SPLC`. -/
theorem IsPLCAt.isSPLCAt (h : IsPLCAt f x) : IsSPLCAt f x := by
  rw [isPLCAt_iff_forall_mem] at h; rw [isSPLCAt_def]; intro y hy hnj u hu
  obtain ⟨U, hU, hyU⟩ := h y hy hnj; exact (hu.eventually hU).mono fun _ hz ↦ hyU _ hz

/-- Pointwise `PLC` implies non-trivial pointwise `DSC`. -/
theorem IsPLCAt.isNonTrivDSCAt (h : IsPLCAt f x) : IsNonTrivDSCAt f x := by
  rw [isPLCAt_iff_forall_mem] at h; rw [isNonTrivDSCAt_def]
  intro I _ _ _ hnt u hu hstrict L hL; by_contra! hlt
  obtain ⟨γ₀, hγ₀⟩ := eventually_atTop.mp (hL (Iio_mem_nhds hlt))
  obtain ⟨β, hγ₀β⟩ := hnt γ₀
  have hγ₀x : f (u γ₀) < f x := hγ₀ γ₀ le_rfl
  have hβγ₀ : f (u β) < f (u γ₀) := hstrict hγ₀β
  obtain ⟨U, hU, hβU⟩ := h (u β) (hβγ₀.trans hγ₀x) (not_isJumpPoint_of_lt_lt hβγ₀ hγ₀x)
  obtain ⟨δ₀, hδ₀⟩ := eventually_atTop.mp (hu hU)
  obtain ⟨η, hβη, hδ₀η⟩ := directed_of (· ≤ ·) β δ₀
  obtain ⟨η', hηη'⟩ := hnt η
  exact ((hβU (u η') (hδ₀ η' (hδ₀η.trans hηη'.le))).trans_lt
    (hstrict (hβη.trans_lt hηη'))).false

/-- Pointwise `PLC` implies pointwise `QRGI`. -/
theorem IsPLCAt.isQRGIAt (h : IsPLCAt f x) : IsQRGIAt f x := by
  rw [isPLCAt_iff_forall_mem] at h; rw [isQRGIAt_def, or_comm]
  by_cases hU : ∃ U ∈ 𝓝 x, (⨅ z, f z) < ⨅ z ∈ U, f z
  · exact Or.inl hU
  · right; push Not at hU; intro V hV
    by_cases hfx : f x = ⨅ z, f z
    · exact ⟨x, mem_of_mem_nhds hV, hfx⟩
    · rcases exists_lt_not_jump_or_gap f x (lt_of_le_of_ne (iInf_le f x) (Ne.symm hfx)) with
        ⟨y, hmy, hyx, hnj⟩ | ⟨b, hmb, hgap⟩
      · obtain ⟨U, hU', hyU⟩ := h y hyx hnj
        exact False.elim ((hmy.trans_le ((le_iInf₂ hyU).trans (hU U hU'))).false)
      · obtain ⟨z, hzV, hzb⟩ := exists_lt_of_iInf_lt ((hU V hV).trans_lt hmb)
        exact ⟨z, hzV, hgap z hzb⟩

/-- Pointwise `SPLC` implies pointwise `SDSC`. -/
theorem IsSPLCAt.isSDSCAt (h : IsSPLCAt f x) : IsSDSCAt f x := by
  rw [isSPLCAt_def] at h; rw [isSDSCAt_def]
  intro u hu hstrict L hL; by_contra! hlt
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hL (Iio_mem_nhds hlt))
  have hNx : f (u N) < f x := hN N le_rfl
  have h1N : f (u (N + 1)) < f (u N) := hstrict (Nat.lt_succ_self N)
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (h (u (N + 1)) (h1N.trans hNx) (not_isJumpPoint_of_lt_lt h1N hNx) u hu)
  let m := max (N + 2) M
  exact ((hM m (le_max_right _ _)).trans_lt
    (hstrict (Nat.lt_of_succ_le (le_max_left (N + 2) M)))).false

/-- Pointwise `SPLC` implies pointwise `SQRGI`. -/
theorem IsSPLCAt.isSQRGIAt (h : IsSPLCAt f x) : IsSQRGIAt f x := by
  rw [isSPLCAt_def] at h; rw [isSQRGIAt_def]
  by_cases hseq : ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧ IsMinimizingSeq f u
  · right; obtain ⟨u, hu, hmin⟩ := hseq; rw [isMinimizingSeq_def] at hmin
    by_cases hfx : f x = ⨅ z, f z
    · exact ⟨fun _ ↦ x, fun _ ↦ (mem_argmin_iff f x).mpr hfx, tendsto_const_nhds⟩
    · rcases exists_lt_not_jump_or_gap f x (lt_of_le_of_ne (iInf_le f x) (Ne.symm hfx)) with
        ⟨y, hmy, hyx, hnj⟩ | ⟨b, hmb, hgap⟩
      · have hle : f y ≤ liminf (f ∘ u) atTop :=
          le_liminf_of_le (by isBoundedDefault) (h y hyx hnj u hu)
        rw [hmin.liminf_eq] at hle; exact False.elim ((hmy.trans_le hle).false)
      · obtain ⟨N, hN⟩ := eventually_atTop.mp (hmin (Iio_mem_nhds hmb))
        exact ⟨fun n ↦ u (n + N), fun n ↦ (mem_argmin_iff f _).mpr
          (hgap _ (hN _ (Nat.le_add_left N n))), hu.comp (tendsto_add_atTop_nat N)⟩
  · exact Or.inl hseq

/-- Pointwise `SPLC` implies pointwise `STWLC`. -/
theorem IsSPLCAt.isSTWLCAt (h : IsSPLCAt f x) : IsSTWLCAt f x := by
  rw [isSPLCAt_def] at h; rw [isSTWLCAt_def]
  by_cases hfx : f x = ⨅ z, f z
  · exact ⟨x, fun u _ ↦ le_liminf_of_le (by isBoundedDefault)
      (Eventually.of_forall fun n ↦ hfx ▸ iInf_le f (u n))⟩
  · have hmx : (⨅ z, f z) < f x := lt_of_le_of_ne (iInf_le f x) (Ne.symm hfx)
    by_cases hex : ∃ y : X, f y < f x ∧ ¬ IsJumpPoint f x y
    · obtain ⟨y, hyx, hnj⟩ := hex
      exact ⟨y, fun u hu ↦ le_liminf_of_le (by isBoundedDefault) (h y hyx hnj u hu)⟩
    · obtain ⟨y, hyx⟩ := exists_lt_of_iInf_lt' hmx
      have hy_min : ∀ z : X, f y ≤ f z := fun z ↦ by
        by_contra! hzy; exact hex ⟨z, hzy.trans hyx, not_isJumpPoint_of_lt_lt hzy hyx⟩
      exact ⟨y, fun u _ ↦ le_liminf_of_le (by isBoundedDefault)
        (Eventually.of_forall fun n ↦ hy_min (u n))⟩

/-- Pointwise `SLQC` implies pointwise `STWLC`. -/
theorem IsSLQCAt.isSTWLCAt (h : IsSLQCAt f x) : IsSTWLCAt f x := h.isSPLCAt.isSTWLCAt

/-- Pointwise `SLPC` implies pointwise `STWLC`. -/
theorem IsSLPCAt.isSTWLCAt (h : IsSLPCAt f x) : IsSTWLCAt f x := h.isSPLCAt.isSTWLCAt

/-! #### 2.4 From `IsSMAt`, `IsLMAt`, `IsLSCAAt`, `IsDSCAt`, `IsNonTrivDSCAt`, and `IsSDSCAt` -/

/-- Pointwise `SM` implies pointwise `DSC`. -/
theorem IsSMAt.isDSCAt (h : IsSMAt f x) : IsDSCAt f x := by
  rw [isSMAt_def] at h; rw [isDSCAt_def]
  intro I _ _ _ u hu hstrict L hL
  by_cases hnt : IsNonTrivialPreorder I
  · refine ge_of_tendsto hL (Eventually.of_forall fun α ↦ ?_)
    have := isDirected_strictTailIdx hnt α
    exact h (fun β : StrictTailIdx α ↦ u β.1) (tendsto_strictTailIdx hnt α hu)
      (antitone_strictTailIdx α hstrict) ⟨α, le_rfl⟩
  · rw [isNonTrivialPreorder_def] at hnt; push Not at hnt; obtain ⟨β, hmax⟩ := hnt
    refine ge_of_tendsto hL (eventually_atTop.mpr ⟨β, fun γ hβγ ↦ ?_⟩)
    have hux : Tendsto (fun _ : PUnit.{u + 1} ↦ u γ) atTop (𝓝 x) := by
      rw [Filter.tendsto_def]; intro S hS
      obtain ⟨δ₀, hδ₀⟩ := eventually_atTop.mp (hu hS)
      obtain ⟨δ, hγδ, hδ₀δ⟩ := directed_of (· ≤ ·) γ δ₀
      have hδβ : δ ≤ β := by
        by_contra hnot; exact hmax δ (lt_iff_le_not_ge.mpr ⟨hβγ.trans hγδ, hnot⟩)
      exact Eventually.of_forall fun _ ↦ hδ₀ γ ((hδ₀δ.trans hδβ).trans hβγ)
    exact h (fun _ : PUnit.{u + 1} ↦ u γ) hux (fun _ _ _ ↦ le_rfl) PUnit.unit

/-- Pointwise `DSC` implies non-trivial pointwise `DSC`. -/
theorem IsDSCAt.isNonTrivDSCAt (h : IsDSCAt f x) : IsNonTrivDSCAt f x := by
  rw [isDSCAt_def] at h; rw [isNonTrivDSCAt_def]; exact fun _ ↦ h

/-- Pointwise `SM` implies non-trivial pointwise `DSC`. -/
theorem IsSMAt.isNonTrivDSCAt (h : IsSMAt f x) : IsNonTrivDSCAt f x :=
  IsDSCAt.isNonTrivDSCAt (IsSMAt.isDSCAt h)

/-- Pointwise `LPC` implies pointwise `DSC`. -/
theorem IsLPCAt.isDSCAt (h : IsLPCAt f x) : IsDSCAt f x := IsSMAt.isDSCAt h.isSMAt

/-- Pointwise `LPC` implies non-trivial pointwise `DSC`. -/
theorem IsLPCAt.isNonTrivDSCAt (h : IsLPCAt f x) : IsNonTrivDSCAt f x :=
  IsDSCAt.isNonTrivDSCAt (IsLPCAt.isDSCAt h)

/-- On a $T_1$ space, non-trivial pointwise `DSC` implies pointwise `DSC`. -/
theorem IsNonTrivDSCAt.isDSCAt [T1Space X] (h : IsNonTrivDSCAt f x) : IsDSCAt f x := by
  rw [isNonTrivDSCAt_def] at h; rw [isDSCAt_def]
  intro I _ _ _ u hu hstrict L hL
  by_cases hnt : IsNonTrivialPreorder I
  · exact h hnt u hu hstrict L hL
  · rw [isNonTrivialPreorder_def] at hnt; push Not at hnt; obtain ⟨β, hmax⟩ := hnt
    have heq : ∀ γ : I, β ≤ γ → u γ = x := by
      intro γ hβγ; by_contra hne
      obtain ⟨δ₀, hδ₀⟩ := eventually_atTop.mp (hu (compl_singleton_mem_nhds (Ne.symm hne)))
      obtain ⟨δ, hγδ, hδ₀δ⟩ := directed_of (· ≤ ·) γ δ₀
      have hδβ : δ ≤ β := by
        by_contra hnot; exact hmax δ (lt_iff_le_not_ge.mpr ⟨hβγ.trans hγδ, hnot⟩)
      exact hδ₀ γ ((hδ₀δ.trans hδβ).trans hβγ) rfl
    have hfx : Tendsto (f ∘ u) atTop (𝓝 (f x)) :=
      tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨β, fun γ hγ ↦ by simp [heq γ hγ]⟩)
    exact (tendsto_nhds_unique hL hfx).ge

/-- On a $T_1$ space, pointwise `PLC` implies pointwise `DSC`. -/
theorem IsPLCAt.isDSCAt [T1Space X] (h : IsPLCAt f x) : IsDSCAt f x :=
  IsNonTrivDSCAt.isDSCAt h.isNonTrivDSCAt

/-- Pointwise `SM` implies pointwise `LM`. -/
theorem IsSMAt.isLMAt (h : IsSMAt f x) : IsLMAt f x := by
  rw [isSMAt_def] at h; rw [isLMAt_def]; intro u hu hanti n
  exact h (fun k : ULiftNat.{u} ↦ u k.down) (hu.comp tendsto_uLiftNat_down)
    (fun _ _ hmn ↦ hanti hmn) ⟨n⟩

/-- Pointwise `LM` and pointwise `LSCA` are equivalent. -/
theorem isLMAt_iff_isLSCAAt : IsLMAt f x ↔ IsLSCAAt f x := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [isLMAt_def] at h; rw [isLSCAAt_def]
    exact fun u hu hanti _ hL ↦ ge_of_tendsto hL (Eventually.of_forall fun n ↦ h u hu hanti n)
  · rw [isLSCAAt_iff_iInf] at h; rw [isLMAt_def]
    exact fun u hu hanti n ↦ (h u hu hanti).trans (iInf_le (f ∘ u) n)

/-- Pointwise `LM` implies pointwise `LSCA`. -/
theorem IsLMAt.isLSCAAt (h : IsLMAt f x) : IsLSCAAt f x := isLMAt_iff_isLSCAAt.mp h

/-- Pointwise `LSCA` implies pointwise `LM`. -/
theorem IsLSCAAt.isLMAt (h : IsLSCAAt f x) : IsLMAt f x := isLMAt_iff_isLSCAAt.mpr h

/-- Pointwise `SM` implies pointwise `LSCA`. -/
theorem IsSMAt.isLSCAAt (h : IsSMAt f x) : IsLSCAAt f x := (IsSMAt.isLMAt h).isLSCAAt

/-- Pointwise `SM` implies pointwise `BLSCA` when `(⨅ z, f z) < ⊤`. -/
theorem IsSMAt.isBLSCAAt (h : IsSMAt f x) (hlt : (⨅ z, f z) < ⊤) : IsBLSCAAt f x := by
  rw [isSMAt_def] at h; rw [isBLSCAAt_def]
  exact ⟨⊤, hlt, fun u hu hanti _ _ hL ↦
    ge_of_tendsto hL (Eventually.of_forall fun α ↦ h u hu hanti α)⟩

/-- Pointwise `LM` implies pointwise `SDSC`. -/
theorem IsLMAt.isSDSCAt (h : IsLMAt f x) : IsSDSCAt f x := by
  rw [isLMAt_def] at h; rw [isSDSCAt_def]
  exact fun u hu hstrict _ hL ↦
    ge_of_tendsto hL (Eventually.of_forall fun n ↦ h u hu hstrict.antitone n)

/-- Pointwise `LSCA` implies pointwise `SDSC`. -/
theorem IsLSCAAt.isSDSCAt (h : IsLSCAAt f x) : IsSDSCAt f x := h.isLMAt.isSDSCAt

/-- Pointwise `LSCA` implies pointwise `BSLSCA` when `(⨅ z, f z) < ⊤`. -/
theorem IsLSCAAt.isBSLSCAAt (h : IsLSCAAt f x) (hlt : (⨅ z, f z) < ⊤) : IsBSLSCAAt f x := by
  rw [isLSCAAt_def] at h; rw [isBSLSCAAt_def]
  exact ⟨⊤, hlt, fun u hu hanti _ L hL ↦ h u hu hanti L hL⟩

/-- Pointwise `LM` implies pointwise `BSLSCA` when `(⨅ z, f z) < ⊤`. -/
theorem IsLMAt.isBSLSCAAt (h : IsLMAt f x) (hlt : (⨅ z, f z) < ⊤) : IsBSLSCAAt f x :=
  h.isLSCAAt.isBSLSCAAt hlt

/-- Non-trivial pointwise `DSC` implies pointwise `SDSC`. -/
theorem IsNonTrivDSCAt.isSDSCAt (h : IsNonTrivDSCAt f x) : IsSDSCAt f x := by
  rw [isNonTrivDSCAt_def] at h; rw [isSDSCAt_def]
  intro u hu hstrict L hL
  have hnt : IsNonTrivialPreorder ULiftNat.{u} := fun n ↦ ⟨⟨n.down + 1⟩, Nat.lt_succ_self n.down⟩
  exact h hnt (fun n ↦ u n.down) (hu.comp tendsto_uLiftNat_down)
    (fun _ _ hmn ↦ hstrict hmn) L (hL.comp tendsto_uLiftNat_down)

/-- Pointwise `DSC` implies pointwise `SDSC`. -/
theorem IsDSCAt.isSDSCAt (h : IsDSCAt f x) : IsSDSCAt f x :=
  IsNonTrivDSCAt.isSDSCAt (IsDSCAt.isNonTrivDSCAt h)

/-- Non-trivial pointwise `DSC` implies pointwise `QRGI`. -/
theorem IsNonTrivDSCAt.isQRGIAt (h : IsNonTrivDSCAt f x) : IsQRGIAt f x := by
  rw [isNonTrivDSCAt_def] at h; rw [isQRGIAt_iff_not_exists_minimizingNet]
  by_cases hnet : ∃ (I : Type u) (_ : Preorder I) (_ : IsDirectedOrder I) (_ : Nonempty I)
      (u : I → X), Tendsto u atTop (𝓝 x) ∧ IsMinimizingNet f u
  · right; obtain ⟨I, _, _, _, u, hu, hmin⟩ := hnet; rw [isMinimizingNet_def] at hmin
    have hiInf := iInf_comp_eq_of_tendsto hmin
    rcases exists_strictAnti_subnet_of_tendsto_iInf (f ∘ u) (hiInf.symm ▸ hmin) with
      hev | ⟨J, _, _, _, φ, hJ, hmono, hcof, hanti⟩
    · obtain ⟨β, hβ⟩ := isEventuallyConst_tail_eq_of_tendsto hmin hev
      exact ⟨TailIdx β, inferInstance, inferInstance, inferInstance, fun γ ↦ u γ.1,
        fun γ ↦ (mem_argmin_iff f _).mpr (hβ γ.1 γ.2), tendsto_tailIdx β hu⟩
    · have hφ := tendsto_atTop_of_cofinal hJ hmono hcof
      have hfx : f x = ⨅ z, f z :=
        le_antisymm (h hJ (u ∘ φ) (hu.comp hφ) hanti _ (hmin.comp hφ)) (iInf_le f x)
      exact ⟨PUnit.{u + 1}, inferInstance, inferInstance, ⟨PUnit.unit⟩, fun _ ↦ x,
        fun _ ↦ (mem_argmin_iff f x).mpr hfx, tendsto_const_nhds⟩
  · exact Or.inl hnet

/-- Pointwise `DSC` implies pointwise `QRGI`. -/
theorem IsDSCAt.isQRGIAt (h : IsDSCAt f x) : IsQRGIAt f x :=
  IsNonTrivDSCAt.isQRGIAt (IsDSCAt.isNonTrivDSCAt h)

/-- Pointwise `SDSC` implies pointwise `SQRGI`. -/
theorem IsSDSCAt.isSQRGIAt (h : IsSDSCAt f x) : IsSQRGIAt f x := by
  rw [isSDSCAt_def] at h; rw [isSQRGIAt_def]
  by_cases hseq : ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧ IsMinimizingSeq f u
  · right; obtain ⟨u, hu, hmin⟩ := hseq
    by_cases htop : (⨅ z, f z) = ⊤
    · exact ⟨fun _ ↦ x, fun _ ↦ (mem_argmin_iff f x).mpr (eq_iInf_of_iInf_eq_top f x htop),
        tendsto_const_nhds⟩
    · rcases exists_subseq_antitone_or_strictAnti f x hu hmin ⊤ (lt_top_iff_ne_top.mpr htop) with
        ⟨v, hv_arg, hv_lim⟩ | ⟨v, hv_lim, hv_strict, _, hv_min⟩
      · exact ⟨v, hv_arg, hv_lim⟩
      · have hfx : f x = ⨅ z, f z :=
          le_antisymm (h v hv_lim hv_strict _ hv_min) (iInf_le f x)
        exact ⟨fun _ ↦ x, fun _ ↦ (mem_argmin_iff f x).mpr hfx, tendsto_const_nhds⟩
  · exact Or.inl hseq

/-! #### 2.5 From `IsBLSCAAt`, `IsBSLSCAAt`, `IsRGIAt`, `IsISLSCAt`, `IsQRGIAt`, `IsTLCAt`,
`IsSTLCAt`, and `IsTWLCAt` -/

/-- Pointwise `BLSCA` implies pointwise `BSLSCA`. -/
theorem IsBLSCAAt.isBSLSCAAt (h : IsBLSCAAt f x) : IsBSLSCAAt f x := by
  rw [isBLSCAAt_def] at h; rw [isBSLSCAAt_def]
  obtain ⟨a, ha, hbl⟩ := h
  refine ⟨a, ha, fun u hu hanti hle L hL ↦ ?_⟩
  exact hbl (fun n : ULiftNat.{u} ↦ u n.down) (hu.comp tendsto_uLiftNat_down)
    (fun _ _ hmn ↦ hanti hmn) (fun n ↦ hle n.down) L (hL.comp tendsto_uLiftNat_down)

/-- Pointwise `BLSCA` implies pointwise `RGI`. -/
theorem IsBLSCAAt.isRGIAt (h : IsBLSCAAt f x) : IsRGIAt f x := by
  rw [isBLSCAAt_def] at h; obtain ⟨a, ha, hbl⟩ := h
  rw [isRGIAt_iff_not_exists_minimizingNet]
  by_cases hnet : ∃ (I : Type u) (_ : Preorder I) (_ : IsDirectedOrder I) (_ : Nonempty I)
      (u : I → X), Tendsto u atTop (𝓝 x) ∧ IsMinimizingNet f u
  · right; obtain ⟨I, _, _, _, u, hu, hmin⟩ := hnet; rw [isMinimizingNet_def] at hmin
    have hiInf := iInf_comp_eq_of_tendsto hmin
    rcases exists_strictAnti_subnet_of_tendsto_iInf (f ∘ u) (hiInf.symm ▸ hmin) with
      hev | ⟨J, _, _, _, φ, hJ, hmono, hcof, hanti⟩
    · obtain ⟨β, hβ⟩ := isEventuallyConst_tail_eq_of_tendsto hmin hev
      refine le_antisymm ?_ (iInf_le f x)
      exact hbl (fun γ : TailIdx β ↦ u γ.1) (tendsto_tailIdx β hu)
        (fun γ₁ γ₂ _ ↦ by
          change (f ∘ u) γ₂.1 ≤ (f ∘ u) γ₁.1; rw [hβ γ₁.1 γ₁.2, hβ γ₂.1 γ₂.2])
        (fun γ ↦ by change (f ∘ u) γ.1 ≤ a; rw [hβ γ.1 γ.2]; exact ha.le) _
        (tendsto_const_nhds.congr' (Eventually.of_forall fun γ ↦ (hβ γ.1 γ.2).symm))
    · have hφ := tendsto_atTop_of_cofinal hJ hmono hcof
      have hmin' : Tendsto (f ∘ u ∘ φ) atTop (𝓝 (⨅ z, f z)) := hmin.comp hφ
      obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp (hmin' (Iio_mem_nhds ha))
      have := isDirected_strictTailIdx hJ j₀
      refine le_antisymm ?_ (iInf_le f x)
      exact hbl (fun j : StrictTailIdx j₀ ↦ u (φ j.1))
        (tendsto_strictTailIdx hJ j₀ (hu.comp hφ))
        (antitone_strictTailIdx j₀ hanti) (fun j ↦ (hj₀ j.1 j.2).le) _
        (tendsto_strictTailIdx hJ j₀ hmin')
  · exact Or.inl hnet

/-- Pointwise `SM` implies pointwise `RGI`. -/
theorem IsSMAt.isRGIAt (h : IsSMAt f x) : IsRGIAt f x := by
  by_cases htop : (⨅ z, f z) = ⊤
  · rw [isRGIAt_def]; exact Or.inl (eq_iInf_of_iInf_eq_top f x htop)
  · exact (IsSMAt.isBLSCAAt h (lt_top_iff_ne_top.mpr htop)).isRGIAt

/-- Pointwise `BSLSCA` implies pointwise `ISLSC`. -/
theorem IsBSLSCAAt.isISLSCAt (h : IsBSLSCAAt f x) : IsISLSCAt f x := by
  rw [isBSLSCAAt_def] at h; obtain ⟨a, ha, hbl⟩ := h; rw [isISLSCAt_def]
  by_cases hseq : ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧ IsMinimizingSeq f u
  · left; obtain ⟨u, hu, hmin⟩ := hseq
    rcases exists_subseq_antitone_or_strictAnti f x hu hmin a ha with
      ⟨v, hv_arg, hv_lim⟩ | ⟨v, hv_lim, hv_strict, hv_le, hv_min⟩
    · refine le_antisymm (hbl v hv_lim (fun m n _ ↦ ?_) (fun n ↦ ?_) _ ?_) (iInf_le f x)
      · simp [(mem_argmin_iff f _).mp (hv_arg m), (mem_argmin_iff f _).mp (hv_arg n)]
      · exact ((mem_argmin_iff f _).mp (hv_arg n)).symm ▸ ha.le
      · exact tendsto_const_nhds.congr'
          (Eventually.of_forall fun n ↦ ((mem_argmin_iff f _).mp (hv_arg n)).symm)
    · exact le_antisymm (hbl v hv_lim hv_strict.antitone hv_le _ hv_min) (iInf_le f x)
  · exact Or.inr hseq

/-- Pointwise `LSCA` implies pointwise `ISLSC`. -/
theorem IsLSCAAt.isISLSCAt (h : IsLSCAAt f x) : IsISLSCAt f x := by
  by_cases htop : (⨅ z, f z) = ⊤
  · rw [isISLSCAt_def]; exact Or.inl (eq_iInf_of_iInf_eq_top f x htop)
  · exact (h.isBSLSCAAt (lt_top_iff_ne_top.mpr htop)).isISLSCAt

/-- Pointwise `LM` implies pointwise `ISLSC`. -/
theorem IsLMAt.isISLSCAt (h : IsLMAt f x) : IsISLSCAt f x := h.isLSCAAt.isISLSCAt

/-- Pointwise `RGI` implies pointwise `QRGI`. -/
theorem IsRGIAt.isQRGIAt (h : IsRGIAt f x) : IsQRGIAt f x := by
  rw [isRGIAt_def] at h; rw [isQRGIAt_def]
  rcases h with hfx | hU
  · exact Or.inl fun V hV ↦ ⟨x, mem_of_mem_nhds hV, hfx⟩
  · exact Or.inr hU

/-- Pointwise `RGI` implies pointwise `ISLSC`. -/
theorem IsRGIAt.isISLSCAt (h : IsRGIAt f x) : IsISLSCAt f x := by
  rw [isRGIAt_def] at h; rw [isISLSCAt_def]
  rcases h with hfx | ⟨U, hU, hlt⟩
  · exact Or.inl hfx
  · exact Or.inr (not_isMinimizingSeq_of_nhds_iInf_lt hU hlt)

/-- Pointwise `RGI` implies pointwise `TLC`. -/
theorem IsRGIAt.isTLCAt (h : IsRGIAt f x) : IsTLCAt f x := by
  rw [isRGIAt_def] at h; rw [isTLCAt_def]
  rcases h with hfx | ⟨U, hU, hlt⟩
  · exact Or.inl hfx
  · obtain ⟨y, hy⟩ := exists_lt_of_iInf_lt' hlt
    exact Or.inr ⟨y, U, hU, fun z hz ↦ hy.trans_le (iInf₂_le z hz)⟩

/-- Pointwise `LPC` implies pointwise `TLC`. -/
theorem IsLPCAt.isTLCAt (h : IsLPCAt f x) : IsTLCAt f x := h.isRGIAt.isTLCAt

/-- Pointwise `RGI` implies pointwise `BLSCA` when `(⨅ z, f z) < ⊤`. -/
theorem IsRGIAt.isBLSCAAt (h : IsRGIAt f x) (hlt : (⨅ z, f z) < ⊤) : IsBLSCAAt f x := by
  rw [isRGIAt_def] at h; rw [isBLSCAAt_def]
  rcases h with hfx | ⟨U, hU, hltU⟩
  · exact ⟨⊤, hlt, fun u _ _ _ _ hL ↦
      ge_of_tendsto hL (Eventually.of_forall fun α ↦ hfx ▸ iInf_le f (u α))⟩
  · obtain ⟨a, ha1, ha2⟩ := exists_between hltU
    refine ⟨a, ha1, fun u hu _ hua _ _ ↦ ?_⟩
    obtain ⟨α, hα⟩ := (hu.eventually hU).exists
    exact False.elim (ha2.not_ge ((biInf_le f hα).trans (hua α)))

/-- Pointwise `ISLSC` implies pointwise `SQRGI`. -/
theorem IsISLSCAt.isSQRGIAt (h : IsISLSCAt f x) : IsSQRGIAt f x := by
  rw [isISLSCAt_def] at h; rw [isSQRGIAt_def]
  rcases h with hfx | hno
  · exact Or.inr ⟨fun _ ↦ x, fun _ ↦ (mem_argmin_iff f x).mpr hfx, tendsto_const_nhds⟩
  · exact Or.inl hno

/-- Pointwise `BSLSCA` implies pointwise `SQRGI`. -/
theorem IsBSLSCAAt.isSQRGIAt (h : IsBSLSCAAt f x) : IsSQRGIAt f x := h.isISLSCAt.isSQRGIAt

/-- Pointwise `QRGI` implies pointwise `TWLC`. -/
theorem IsQRGIAt.isTWLCAt (h : IsQRGIAt f x) : IsTWLCAt f x := by
  rw [isQRGIAt_def] at h; rw [isTWLCAt_iff_forall_mem]
  rcases h with hV | ⟨U, hU, hlt⟩
  · obtain ⟨y, _, hy⟩ := hV Set.univ univ_mem
    exact ⟨y, Set.univ, univ_mem, fun z _ ↦ hy.symm ▸ iInf_le f z⟩
  · obtain ⟨y, hy⟩ := exists_lt_of_iInf_lt' hlt
    exact ⟨y, U, hU, fun z hz ↦ hy.le.trans (iInf₂_le z hz)⟩

/-- Pointwise `PLC` implies pointwise `TWLC`. -/
theorem IsPLCAt.isTWLCAt (h : IsPLCAt f x) : IsTWLCAt f x := h.isQRGIAt.isTWLCAt

/-- Pointwise `NonTrivDSC` implies pointwise `TWLC`. -/
theorem IsNonTrivDSCAt.isTWLCAt (h : IsNonTrivDSCAt f x) : IsTWLCAt f x :=
  (IsNonTrivDSCAt.isQRGIAt h).isTWLCAt

/-- Pointwise `DSC` implies pointwise `TWLC`. -/
theorem IsDSCAt.isTWLCAt (h : IsDSCAt f x) : IsTWLCAt f x :=
  (IsDSCAt.isQRGIAt h).isTWLCAt

/-- Pointwise `BLSCA` implies pointwise `QRGI`. -/
theorem IsBLSCAAt.isQRGIAt (h : IsBLSCAAt f x) : IsQRGIAt f x := h.isRGIAt.isQRGIAt

/-- Pointwise `BLSCA` implies pointwise `TLC`. -/
theorem IsBLSCAAt.isTLCAt (h : IsBLSCAAt f x) : IsTLCAt f x := h.isRGIAt.isTLCAt

/-- Pointwise `BLSCA` implies pointwise `TWLC`. -/
theorem IsBLSCAAt.isTWLCAt (h : IsBLSCAAt f x) : IsTWLCAt f x :=
  h.isRGIAt.isQRGIAt.isTWLCAt

/-- Pointwise `RGI` implies pointwise `TWLC`. -/
theorem IsRGIAt.isTWLCAt (h : IsRGIAt f x) : IsTWLCAt f x := h.isQRGIAt.isTWLCAt

/-- Pointwise `TLC` implies pointwise `TWLC`. -/
theorem IsTLCAt.isTWLCAt (h : IsTLCAt f x) : IsTWLCAt f x := by
  rw [isTLCAt_def] at h; rw [isTWLCAt_iff_forall_mem]
  rcases h with hfx | ⟨y, U, hU, hyU⟩
  · exact ⟨x, Set.univ, univ_mem, fun z _ ↦ hfx ▸ iInf_le f z⟩
  · exact ⟨y, U, hU, fun z hz ↦ (hyU z hz).le⟩

/-- Pointwise `TLC` implies pointwise `STLC`. -/
theorem IsTLCAt.isSTLCAt (h : IsTLCAt f x) : IsSTLCAt f x := by
  rw [isTLCAt_def] at h; rw [isSTLCAt_def]
  rcases h with hfx | ⟨y, U, hU, hyU⟩
  · exact Or.inl hfx
  · exact Or.inr ⟨y, fun u hu ↦ (hu.eventually hU).mono fun _ hz ↦ hyU _ hz⟩

/-- Pointwise `STLC` implies pointwise `STWLC`. -/
theorem IsSTLCAt.isSTWLCAt (h : IsSTLCAt f x) : IsSTWLCAt f x := by
  rw [isSTLCAt_def] at h; rw [isSTWLCAt_def]
  rcases h with hfx | ⟨y, hy⟩
  · exact ⟨x, fun u _ ↦ le_liminf_of_le (by isBoundedDefault)
      (Eventually.of_forall fun n ↦ hfx ▸ iInf_le f (u n))⟩
  · exact ⟨y, fun u hu ↦ le_liminf_of_le (by isBoundedDefault) ((hy u hu).mono fun _ hn ↦ hn.le)⟩

/-- Pointwise `TWLC` implies pointwise `STWLC`. -/
theorem IsTWLCAt.isSTWLCAt (h : IsTWLCAt f x) : IsSTWLCAt f x := by
  rw [isTWLCAt_iff_forall_mem] at h; rw [isSTWLCAt_def]
  obtain ⟨y, U, hU, hyU⟩ := h
  exact ⟨y, fun u hu ↦
    le_liminf_of_le (by isBoundedDefault) ((hu.eventually hU).mono fun _ hz ↦ hyU _ hz)⟩

/-- Pointwise `TLC` implies pointwise `STWLC`. -/
theorem IsTLCAt.isSTWLCAt (h : IsTLCAt f x) : IsSTWLCAt f x := h.isTWLCAt.isSTWLCAt

/-- Pointwise `QRGI` implies pointwise `STWLC`. -/
theorem IsQRGIAt.isSTWLCAt (h : IsQRGIAt f x) : IsSTWLCAt f x := h.isTWLCAt.isSTWLCAt

/-! #### 2.6 Key Transitive Unconditional Pointwise Implications -/

/-- Pointwise `LSC` implies pointwise `WLC`. -/
theorem IsLSCAt.isWLCAt (h : IsLSCAt f x) : IsWLCAt f x := h.isLPCAt.isWLCAt
/-- Pointwise `LSC` implies pointwise `LQC`. -/
theorem IsLSCAt.isLQCAt (h : IsLSCAt f x) : IsLQCAt f x := h.isWLCAt.isLQCAt
/-- Pointwise `LSC` implies pointwise `PLC`. -/
theorem IsLSCAt.isPLCAt (h : IsLSCAt f x) : IsPLCAt f x := h.isWLCAt.isPLCAt
/-- Pointwise `LSC` implies pointwise `DSC`. -/
theorem IsLSCAt.isDSCAt (h : IsLSCAt f x) : IsDSCAt f x := IsSMAt.isDSCAt h.isSMAt
/-- Pointwise `LSC` implies pointwise `QRGI`. -/
theorem IsLSCAt.isQRGIAt (h : IsLSCAt f x) : IsQRGIAt f x := IsRGIAt.isQRGIAt h.isRGIAt
/-- Pointwise `LSC` implies pointwise `TLC`. -/
theorem IsLSCAt.isTLCAt (h : IsLSCAt f x) : IsTLCAt f x := IsRGIAt.isTLCAt h.isRGIAt
/-- Pointwise `LSC` implies pointwise `TWLC`. -/
theorem IsLSCAt.isTWLCAt (h : IsLSCAt f x) : IsTWLCAt f x := h.isRGIAt.isTWLCAt
/-- Pointwise `LSC` implies pointwise `STWLC`. -/
theorem IsLSCAt.isSTWLCAt (h : IsLSCAt f x) : IsSTWLCAt f x := h.isTWLCAt.isSTWLCAt
/-- Pointwise `LPC` implies pointwise `LQC`. -/
theorem IsLPCAt.isLQCAt (h : IsLPCAt f x) : IsLQCAt f x := h.isWLCAt.isLQCAt
/-- Pointwise `LPC` implies pointwise `PLC`. -/
theorem IsLPCAt.isPLCAt (h : IsLPCAt f x) : IsPLCAt f x := h.isWLCAt.isPLCAt
/-- Pointwise `LPC` implies pointwise `TWLC`. -/
theorem IsLPCAt.isTWLCAt (h : IsLPCAt f x) : IsTWLCAt f x := h.isRGIAt.isTWLCAt
/-- Pointwise `WLC` implies pointwise `TWLC`. -/
theorem IsWLCAt.isTWLCAt (h : IsWLCAt f x) : IsTWLCAt f x := h.isPLCAt.isTWLCAt
/-- Pointwise `LQC` implies pointwise `TWLC`. -/
theorem IsLQCAt.isTWLCAt (h : IsLQCAt f x) : IsTWLCAt f x := h.isQRGIAt.isTWLCAt
/-- Pointwise `SM` implies pointwise `TWLC`. -/
theorem IsSMAt.isTWLCAt (h : IsSMAt f x) : IsTWLCAt f x := (IsSMAt.isRGIAt h).isTWLCAt
/-- Pointwise `SM` implies pointwise `STWLC`. -/
theorem IsSMAt.isSTWLCAt (h : IsSMAt f x) : IsSTWLCAt f x := (IsSMAt.isTWLCAt h).isSTWLCAt
/-- Pointwise `RGI` implies pointwise `STWLC`. -/
theorem IsRGIAt.isSTWLCAt (h : IsRGIAt f x) : IsSTWLCAt f x := h.isTWLCAt.isSTWLCAt
/-- Pointwise `SLSC` implies pointwise `LM`. -/
theorem IsSLSCAt.isLMAt (h : IsSLSCAt f x) : IsLMAt f x := h.isLSCAAt.isLMAt
/-- Pointwise `SLSC` implies pointwise `SDSC`. -/
theorem IsSLSCAt.isSDSCAt (h : IsSLSCAt f x) : IsSDSCAt f x := h.isLSCAAt.isSDSCAt
/-- Pointwise `SLSC` implies pointwise `SQRGI`. -/
theorem IsSLSCAt.isSQRGIAt (h : IsSLSCAt f x) : IsSQRGIAt f x := h.isISLSCAt.isSQRGIAt
/-- Pointwise `SLSC` implies pointwise `STWLC`. -/
theorem IsSLSCAt.isSTWLCAt (h : IsSLSCAt f x) : IsSTWLCAt f x := h.isSLPCAt.isSTWLCAt

end UnconditionalImplications

/-! ### 3. First-Countable Pointwise Implications -/

section FirstCountableImplications

variable {X : Type u} [TopologicalSpace X] {f : X → EReal} {x : X}

/-- On a first-countable space, pointwise `SLSC` implies pointwise `LSC`. -/
theorem IsSLSCAt.isLSCAt [FirstCountableTopology X] (h : IsSLSCAt f x) : IsLSCAt f x := by
  rw [isSLSCAt_def] at h; rw [isLSCAt_def]
  obtain ⟨u, hu, hfu⟩ := exists_seq_tendsto_nhds_liminf f x
  exact (h u hu).trans_eq hfu.liminf_eq

/-- On a first-countable space, pointwise `SLPC` implies pointwise `LPC`. -/
theorem IsSLPCAt.isLPCAt [FirstCountableTopology X] (h : IsSLPCAt f x) : IsLPCAt f x := by
  rw [isSLPCAt_def] at h; rw [isLPCAt_def]
  obtain ⟨u, hu, hfu⟩ := exists_seq_tendsto_nhds_liminf f x
  exact fun y hy ↦ (h y hy u hu).trans_eq hfu.liminf_eq

/-- On a first-countable space, pointwise `SLQC` implies pointwise `LQC`. -/
theorem IsSLQCAt.isLQCAt [FirstCountableTopology X] (h : IsSLQCAt f x) : IsLQCAt f x := by
  rw [isSLQCAt_def] at h; rw [isLQCAt_def]
  obtain ⟨u, hu, hfu⟩ := exists_seq_tendsto_nhds_liminf f x
  exact fun y hy ↦ (h y hy u hu).trans_eq hfu.liminf_eq

/-- On a first-countable space, pointwise `SWLC` implies pointwise `WLC`. -/
theorem IsSWLCAt.isWLCAt [FirstCountableTopology X] (h : IsSWLCAt f x) : IsWLCAt f x := by
  rw [isSWLCAt_def] at h; rw [isWLCAt_iff_forall_mem]; by_contra! hnot
  obtain ⟨y, hy, hU⟩ := hnot
  obtain ⟨u, hu, hu_lt⟩ := exists_seq_lt_of_forall_nhds f x (f y) hU
  obtain ⟨n, hn⟩ := eventually_atTop.mp (h y hy u hu)
  exact (hu_lt n).not_ge (hn n le_rfl)

/-- On a first-countable space, pointwise `SPLC` implies pointwise `PLC`. -/
theorem IsSPLCAt.isPLCAt [FirstCountableTopology X] (h : IsSPLCAt f x) : IsPLCAt f x := by
  rw [isSPLCAt_def] at h; rw [isPLCAt_iff_forall_mem]; by_contra! hnot
  obtain ⟨y, hy, hnj, hU⟩ := hnot
  obtain ⟨u, hu, hu_lt⟩ := exists_seq_lt_of_forall_nhds f x (f y) hU
  obtain ⟨n, hn⟩ := eventually_atTop.mp (h y hy hnj u hu)
  exact (hu_lt n).not_ge (hn n le_rfl)

/-- On a first-countable space, pointwise `LSCA` implies pointwise `SM`. -/
theorem IsLSCAAt.isSMAt [FirstCountableTopology X] (h : IsLSCAAt f x) : IsSMAt f x := by
  rw [isLSCAAt_iff_iInf] at h; rw [isSMAt_def]
  intro I _ _ _ u hu hanti α₀
  let v : TailIdx α₀ → X := fun β ↦ u β.1
  have hv_anti : Antitone (f ∘ v) := fun _ _ hβ ↦ hanti hβ
  obtain ⟨φ, hφ_mono, hφ_lim, hφ_f⟩ :=
    exists_monotone_subseq_of_tendsto (tendsto_tailIdx α₀ hu)
      (tendsto_atTop_iInf_of_antitone hv_anti)
  have hle : f x ≤ ⨅ n : ℕ, f (v (φ n)) :=
    h (v ∘ φ) hφ_lim (fun _ _ hn ↦ hv_anti (hφ_mono hn))
  have heq : (⨅ n : ℕ, f (v (φ n))) = ⨅ β : TailIdx α₀, f (v β) :=
    tendsto_nhds_unique (tendsto_atTop_iInf_of_antitone fun _ _ hn ↦ hv_anti (hφ_mono hn)) hφ_f
  exact hle.trans (heq ▸ iInf_le (f ∘ v) ⟨α₀, le_rfl⟩)

/-- On a first-countable space, pointwise `LM` implies pointwise `SM`. -/
theorem IsLMAt.isSMAt [FirstCountableTopology X] (h : IsLMAt f x) : IsSMAt f x :=
  h.isLSCAAt.isSMAt

/-- On a first-countable space, pointwise `SDSC` implies non-trivial pointwise `DSC`. -/
theorem IsSDSCAt.isNonTrivDSCAt [FirstCountableTopology X] (h : IsSDSCAt f x) :
    IsNonTrivDSCAt f x := by
  rw [isSDSCAt_def] at h; rw [isNonTrivDSCAt_def]
  intro I _ _ _ hnt u hu hstrict L hL
  obtain ⟨φ, hφ_strict, hφ_lim, hφ_f⟩ := exists_strictMono_subseq_of_tendsto hnt hu hL
  exact h (u ∘ φ) hφ_lim (fun _ _ hn ↦ hstrict (hφ_strict hn)) L hφ_f

/-- On a first-countable $T_1$ space, pointwise `SDSC` implies pointwise `DSC`. -/
theorem IsSDSCAt.isDSCAt [FirstCountableTopology X] [T1Space X] (h : IsSDSCAt f x) :
    IsDSCAt f x :=
  IsNonTrivDSCAt.isDSCAt (IsSDSCAt.isNonTrivDSCAt h)

/-- On a first-countable space, pointwise `BSLSCA` implies pointwise `BLSCA`. -/
theorem IsBSLSCAAt.isBLSCAAt [FirstCountableTopology X] (h : IsBSLSCAAt f x) : IsBLSCAAt f x := by
  rw [isBSLSCAAt_def] at h; rw [isBLSCAAt_def]; obtain ⟨a, ha, hbl⟩ := h
  refine ⟨a, ha, fun u hu hanti hle L hL ↦ ?_⟩
  obtain ⟨φ, hφ_mono, hφ_lim, hφ_f⟩ := exists_monotone_subseq_of_tendsto hu hL
  exact hbl (u ∘ φ) hφ_lim (fun _ _ hn ↦ hanti (hφ_mono hn)) (fun n ↦ hle (φ n)) L hφ_f

/-- On a first-countable space, pointwise `ISLSC` implies pointwise `RGI`. -/
theorem IsISLSCAt.isRGIAt [FirstCountableTopology X] (h : IsISLSCAt f x) : IsRGIAt f x := by
  rw [isISLSCAt_def] at h; rw [isRGIAt_def]
  rcases h with hfx | hno
  · exact Or.inl hfx
  · right; by_contra! hU; exact hno (exists_minimizingSeq_of_forall_nhds_iInf_le f x hU)

/-- On a first-countable space, pointwise `ISLSC` implies pointwise `BSLSCA` when
`(⨅ z, f z) < ⊤`. -/
theorem IsISLSCAt.isBSLSCAAt [FirstCountableTopology X] (h : IsISLSCAt f x)
    (hlt : (⨅ z, f z) < ⊤) : IsBSLSCAAt f x :=
  (h.isRGIAt.isBLSCAAt hlt).isBSLSCAAt

/-- On a first-countable space, pointwise `ISLSC` implies pointwise `BLSCA` when
`(⨅ z, f z) < ⊤`. -/
theorem IsISLSCAt.isBLSCAAt [FirstCountableTopology X] (h : IsISLSCAt f x)
    (hlt : (⨅ z, f z) < ⊤) : IsBLSCAAt f x :=
  h.isRGIAt.isBLSCAAt hlt

/-- On a first-countable space, pointwise `SQRGI` implies pointwise `QRGI`. -/
theorem IsSQRGIAt.isQRGIAt [FirstCountableTopology X] (h : IsSQRGIAt f x) : IsQRGIAt f x := by
  rw [isSQRGIAt_def] at h; rw [isQRGIAt_def, or_comm]
  rcases h with hno | ⟨v, hv_arg, hv_lim⟩
  · left; by_contra! hU; exact hno (exists_minimizingSeq_of_forall_nhds_iInf_le f x hU)
  · right; intro V hV; obtain ⟨n, hn⟩ := (hv_lim.eventually hV).exists
    exact ⟨v n, hn, (mem_argmin_iff f (v n)).mp (hv_arg n)⟩

/-- On a first-countable space, pointwise `QRGI` implies pointwise `SQRGI`. -/
theorem IsQRGIAt.isSQRGIAt [FirstCountableTopology X] (h : IsQRGIAt f x) : IsSQRGIAt f x := by
  rw [isQRGIAt_def] at h; rw [isSQRGIAt_def]
  rcases h with hV | ⟨U, hU, hlt⟩
  · right; obtain ⟨V, hV_basis⟩ := (𝓝 x).exists_antitone_basis
    choose v hv_mem hv_eq using fun n ↦ hV (V n) (hV_basis.mem n)
    exact ⟨v, fun n ↦ (mem_argmin_iff f (v n)).mpr (hv_eq n),
      tendsto_of_forall_mem_antitone_basis hV_basis hv_mem⟩
  · exact Or.inl (not_isMinimizingSeq_of_nhds_iInf_lt hU hlt)

/-- On a first-countable space, pointwise `QRGI` and pointwise `SQRGI` are equivalent. -/
theorem isQRGIAt_iff_isSQRGIAt [FirstCountableTopology X] : IsQRGIAt f x ↔ IsSQRGIAt f x :=
  ⟨IsQRGIAt.isSQRGIAt, IsSQRGIAt.isQRGIAt⟩

/-- On a first-countable space, pointwise `STLC` implies pointwise `TLC`. -/
theorem IsSTLCAt.isTLCAt [FirstCountableTopology X] (h : IsSTLCAt f x) : IsTLCAt f x := by
  rw [isSTLCAt_def] at h; rw [isTLCAt_def]
  rcases h with hfx | ⟨y, hy⟩
  · exact Or.inl hfx
  · right; refine ⟨y, ?_⟩; by_contra! hU
    obtain ⟨V, hV⟩ := (𝓝 x).exists_antitone_basis
    choose u hu_mem hu_le using fun n ↦ hU (V n) (hV.mem n)
    obtain ⟨n, hn⟩ := (hy u (tendsto_of_forall_mem_antitone_basis hV hu_mem)).exists
    exact hn.not_ge (hu_le n)

/-- On a first-countable space, pointwise `STWLC` implies pointwise `TWLC`. -/
theorem IsSTWLCAt.isTWLCAt [FirstCountableTopology X] (h : IsSTWLCAt f x) : IsTWLCAt f x := by
  rw [isSTWLCAt_def] at h; rw [isTWLCAt_iff_exists_le_liminf]
  obtain ⟨y, hy⟩ := h; obtain ⟨u, hu, hfu⟩ := exists_seq_tendsto_nhds_liminf f x
  exact ⟨y, (hy u hu).trans_eq hfu.liminf_eq⟩

/-- On a first-countable space, pointwise `TWLC` and pointwise `STWLC` are equivalent. -/
theorem isTWLCAt_iff_isSTWLCAt [FirstCountableTopology X] : IsTWLCAt f x ↔ IsSTWLCAt f x :=
  ⟨IsTWLCAt.isSTWLCAt, IsSTWLCAt.isTWLCAt⟩

/-- On a first-countable space, pointwise `SQRGI` implies pointwise `STWLC`. -/
theorem IsSQRGIAt.isSTWLCAt [FirstCountableTopology X] (h : IsSQRGIAt f x) : IsSTWLCAt f x :=
  h.isQRGIAt.isSTWLCAt

/-- On a first-countable space, pointwise `ISLSC` implies pointwise `STWLC`. -/
theorem IsISLSCAt.isSTWLCAt [FirstCountableTopology X] (h : IsISLSCAt f x) : IsSTWLCAt f x :=
  h.isSQRGIAt.isSTWLCAt

/-- On a first-countable space, pointwise `BSLSCA` implies pointwise `STWLC`. -/
theorem IsBSLSCAAt.isSTWLCAt [FirstCountableTopology X] (h : IsBSLSCAAt f x) : IsSTWLCAt f x :=
  h.isISLSCAt.isSTWLCAt

/-- On a first-countable space, pointwise `SDSC` implies pointwise `STWLC`. -/
theorem IsSDSCAt.isSTWLCAt [FirstCountableTopology X] (h : IsSDSCAt f x) : IsSTWLCAt f x :=
  h.isSQRGIAt.isSTWLCAt

/-- On a first-countable space, pointwise `SLSC` implies pointwise `LPC`. -/
theorem IsSLSCAt.isLPCAt [FirstCountableTopology X] (h : IsSLSCAt f x) : IsLPCAt f x :=
  h.isLSCAt.isLPCAt
/-- On a first-countable space, pointwise `SLSC` implies pointwise `WLC`. -/
theorem IsSLSCAt.isWLCAt [FirstCountableTopology X] (h : IsSLSCAt f x) : IsWLCAt f x :=
  h.isLSCAt.isWLCAt
/-- On a first-countable space, pointwise `SLSC` implies pointwise `LQC`. -/
theorem IsSLSCAt.isLQCAt [FirstCountableTopology X] (h : IsSLSCAt f x) : IsLQCAt f x :=
  h.isLSCAt.isLQCAt
/-- On a first-countable space, pointwise `SLSC` implies pointwise `PLC`. -/
theorem IsSLSCAt.isPLCAt [FirstCountableTopology X] (h : IsSLSCAt f x) : IsPLCAt f x :=
  h.isLSCAt.isPLCAt
/-- On a first-countable space, pointwise `SLSC` implies pointwise `SM`. -/
theorem IsSLSCAt.isSMAt [FirstCountableTopology X] (h : IsSLSCAt f x) : IsSMAt f x :=
  h.isLSCAt.isSMAt
/-- On a first-countable space, pointwise `SLSC` implies pointwise `DSC`. -/
theorem IsSLSCAt.isDSCAt [FirstCountableTopology X] (h : IsSLSCAt f x) : IsDSCAt f x :=
  h.isLSCAt.isDSCAt
/-- On a first-countable space, pointwise `SLSC` implies pointwise `RGI`. -/
theorem IsSLSCAt.isRGIAt [FirstCountableTopology X] (h : IsSLSCAt f x) : IsRGIAt f x :=
  h.isLSCAt.isRGIAt
/-- On a first-countable space, pointwise `SLSC` implies pointwise `QRGI`. -/
theorem IsSLSCAt.isQRGIAt [FirstCountableTopology X] (h : IsSLSCAt f x) : IsQRGIAt f x :=
  IsLSCAt.isQRGIAt h.isLSCAt
/-- On a first-countable space, pointwise `SLSC` implies pointwise `TLC`. -/
theorem IsSLSCAt.isTLCAt [FirstCountableTopology X] (h : IsSLSCAt f x) : IsTLCAt f x :=
  IsLSCAt.isTLCAt h.isLSCAt
/-- On a first-countable space, pointwise `SLSC` implies pointwise `TWLC`. -/
theorem IsSLSCAt.isTWLCAt [FirstCountableTopology X] (h : IsSLSCAt f x) : IsTWLCAt f x :=
  h.isLSCAt.isTWLCAt

end FirstCountableImplications

/-! ### 4. Conditional Pointwise Implications -/

section ConditionalImplications

variable {X : Type u} [TopologicalSpace X] {f : X → EReal} {x : X}

/-! #### 4.1 No Jump at `x` or Globally -/

/-- If `f` is `PLC` at `x` and has no jump at `x`, then `f` is `LPC` at `x`. -/
theorem IsPLCAt.isLPCAt_of_not_hasJumpAt (h : IsPLCAt f x) (hnj : ¬ HasJumpAt f x) :
    IsLPCAt f x := by
  rw [isPLCAt_def] at h; rw [hasJumpAt_def] at hnj; rw [isLPCAt_def]; intro y hy
  obtain ⟨y', hyy', hy'x⟩ := exists_lt_lt_of_not_isJumpPoint hy fun h' ↦ hnj ⟨y, h'⟩
  obtain ⟨U, hU, hy'U⟩ := h y' hy'x fun h' ↦ hnj ⟨y', h'⟩
  rw [liminf_nhds_eq_iSup_iInf]
  exact hyy'.trans_le (hy'U.trans (le_biSup (fun V ↦ ⨅ z ∈ V, f z) hU))

/-- If `f` is `PLC` at `x` and has no jump anywhere, then `f` is `LPC` at `x`. -/
theorem IsPLCAt.isLPCAt_of_not_hasJump (h : IsPLCAt f x) (hnj : ¬ HasJump f) : IsLPCAt f x :=
  h.isLPCAt_of_not_hasJumpAt fun ⟨y, hy⟩ ↦ hnj ⟨x, y, hy⟩

/-- If `f` is `SPLC` at `x` and has no jump at `x`, then `f` is `SLPC` at `x`. -/
theorem IsSPLCAt.isSLPCAt_of_not_hasJumpAt (h : IsSPLCAt f x) (hnj : ¬ HasJumpAt f x) :
    IsSLPCAt f x := by
  rw [isSPLCAt_def] at h; rw [hasJumpAt_def] at hnj; rw [isSLPCAt_iff_eventually_lt]
  intro y hy u hu
  obtain ⟨y', hyy', hy'x⟩ := exists_lt_lt_of_not_isJumpPoint hy fun h' ↦ hnj ⟨y, h'⟩
  exact (h y' hy'x (fun h' ↦ hnj ⟨y', h'⟩) u hu).mono fun _ hn ↦ hyy'.trans_le hn

/-- If `f` is `SPLC` at `x` and has no jump anywhere, then `f` is `SLPC` at `x`. -/
theorem IsSPLCAt.isSLPCAt_of_not_hasJump (h : IsSPLCAt f x) (hnj : ¬ HasJump f) : IsSLPCAt f x :=
  h.isSLPCAt_of_not_hasJumpAt fun ⟨y, hy⟩ ↦ hnj ⟨x, y, hy⟩

/-! #### 4.2 Convergent Minimizing Net -/

/-- If `f` is `RGI` at `x` and admits a minimizing net converging to `x`, then `f` is `LSC` at
`x`. -/
theorem IsRGIAt.isLSCAt_of_exists_minimizingNet (h : IsRGIAt f x)
    (hnet : ∃ (I : Type v) (_ : Preorder I) (_ : IsDirectedOrder I) (_ : Nonempty I)
      (u : I → X), Tendsto u atTop (𝓝 x) ∧ IsMinimizingNet f u) : IsLSCAt f x := by
  rw [isRGIAt_def] at h; rw [isLSCAt_def]
  rcases h with hfx | ⟨U, hU, hlt⟩
  · exact hfx ▸ iInf_le_liminf_nhds f x
  · obtain ⟨I, _, _, _, u, hu, hmin⟩ := hnet
    have hle : (⨅ z ∈ U, f z) ≤ liminf (f ∘ u) atTop :=
      le_liminf_of_le (by isBoundedDefault) ((hu.eventually hU).mono fun _ hz ↦ iInf₂_le _ hz)
    rw [isMinimizingNet_def] at hmin; rw [hmin.liminf_eq] at hle
    exact False.elim (hlt.not_ge hle)

/-- If `f` is `BLSCA` at `x` and admits a minimizing net converging to `x`, then `f` is `LSC` at
`x`. -/
theorem IsBLSCAAt.isLSCAt_of_exists_minimizingNet (h : IsBLSCAAt f x)
    (hnet : ∃ (I : Type v) (_ : Preorder I) (_ : IsDirectedOrder I) (_ : Nonempty I)
      (u : I → X), Tendsto u atTop (𝓝 x) ∧ IsMinimizingNet f u) : IsLSCAt f x :=
  h.isRGIAt.isLSCAt_of_exists_minimizingNet hnet

/-- If `f` is `BLSCA` at `x` and admits a minimizing net converging to `x`, then `f` is `LSCA` at
`x`. -/
theorem IsBLSCAAt.isLSCAAt_of_exists_minimizingNet (h : IsBLSCAAt f x)
    (hnet : ∃ (I : Type v) (_ : Preorder I) (_ : IsDirectedOrder I) (_ : Nonempty I)
      (u : I → X), Tendsto u atTop (𝓝 x) ∧ IsMinimizingNet f u) : IsLSCAAt f x :=
  (h.isLSCAt_of_exists_minimizingNet hnet).isLSCAAt

/-! #### 4.3 Convergent Minimizing Sequence and `N₁*` Condition -/

/-- If `f` is `ISLSC` at `x` and admits a minimizing sequence converging to `x`, then `f` is
`LSC` at `x`. -/
theorem IsISLSCAt.isLSCAt_of_exists_minimizingSeq (h : IsISLSCAt f x)
    (hseq : ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧ IsMinimizingSeq f u) : IsLSCAt f x := by
  rw [isISLSCAt_def] at h; rw [isLSCAt_def]
  rcases h with hfx | hno
  · exact hfx ▸ iInf_le_liminf_nhds f x
  · exact False.elim (hno hseq)

/-- If `f` is `BSLSCA` at `x` and admits a minimizing sequence converging to `x`, then `f` is
`LSC` at `x`. -/
theorem IsBSLSCAAt.isLSCAt_of_exists_minimizingSeq (h : IsBSLSCAAt f x)
    (hseq : ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧ IsMinimizingSeq f u) : IsLSCAt f x :=
  h.isISLSCAt.isLSCAt_of_exists_minimizingSeq hseq

/-- If `f` is `BSLSCA` at `x` and admits a minimizing sequence converging to `x`, then `f` is
`LSCA` at `x`. -/
theorem IsBSLSCAAt.isLSCAAt_of_exists_minimizingSeq (h : IsBSLSCAAt f x)
    (hseq : ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧ IsMinimizingSeq f u) : IsLSCAAt f x :=
  (h.isLSCAt_of_exists_minimizingSeq hseq).isLSCAAt

/-- If `f` is `SQRGI` at `x` and admits a minimizing sequence converging to `x`, then `f` is
`QRGI` at `x`. -/
theorem IsSQRGIAt.isQRGIAt_of_exists_minimizingSeq (h : IsSQRGIAt f x)
    (hseq : ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧ IsMinimizingSeq f u) : IsQRGIAt f x := by
  rw [isSQRGIAt_def] at h; rw [isQRGIAt_def]
  rcases h with hno | ⟨v, hv_arg, hv_lim⟩
  · exact False.elim (hno hseq)
  · left; intro V hV; obtain ⟨n, hn⟩ := (hv_lim.eventually hV).exists
    exact ⟨v n, hn, (mem_argmin_iff f (v n)).mp (hv_arg n)⟩

/-- If `f` is `SQRGI` at `x` and admits a minimizing sequence converging to `x`, then `f` is
`TWLC` at `x`. -/
theorem IsSQRGIAt.isTWLCAt_of_exists_minimizingSeq (h : IsSQRGIAt f x)
    (hseq : ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧ IsMinimizingSeq f u) : IsTWLCAt f x :=
  (h.isQRGIAt_of_exists_minimizingSeq hseq).isTWLCAt

/-- If `f` is `SQRGI` at `x` and admits a minimizing sequence converging to `x`, then `f` is
`STWLC` at `x`. -/
theorem IsSQRGIAt.isSTWLCAt_of_exists_minimizingSeq (h : IsSQRGIAt f x)
    (hseq : ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧ IsMinimizingSeq f u) : IsSTWLCAt f x :=
  (h.isTWLCAt_of_exists_minimizingSeq hseq).isSTWLCAt

/-- If `f` is `STWLC` at `x` and admits a minimizing sequence converging to `x`, then `f` is
`TWLC` at `x`. -/
theorem IsSTWLCAt.isTWLCAt_of_exists_minimizingSeq (h : IsSTWLCAt f x)
    (hseq : ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧ IsMinimizingSeq f u) : IsTWLCAt f x := by
  rw [isSTWLCAt_def] at h; rw [isTWLCAt_iff_forall_mem]
  obtain ⟨y, hy⟩ := h; obtain ⟨u, hu, hmin⟩ := hseq
  have hle : f y ≤ liminf (f ∘ u) atTop := hy u hu
  rw [isMinimizingSeq_def] at hmin; rw [hmin.liminf_eq] at hle
  have hy_eq : f y = ⨅ z, f z := le_antisymm hle (iInf_le f y)
  exact ⟨y, Set.univ, univ_mem, fun z _ ↦ hy_eq ▸ iInf_le f z⟩

/-- If `f` is `ISLSC` at `x` and admits a minimizing sequence converging to `x`, then `f` is
`STWLC` at `x`. -/
theorem IsISLSCAt.isSTWLCAt_of_exists_minimizingSeq (h : IsISLSCAt f x)
    (hseq : ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧ IsMinimizingSeq f u) : IsSTWLCAt f x :=
  h.isSQRGIAt.isSTWLCAt_of_exists_minimizingSeq hseq

/-- If `f` is `BSLSCA` at `x` and admits a minimizing sequence converging to `x`, then `f` is
`STWLC` at `x`. -/
theorem IsBSLSCAAt.isSTWLCAt_of_exists_minimizingSeq (h : IsBSLSCAAt f x)
    (hseq : ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧ IsMinimizingSeq f u) : IsSTWLCAt f x :=
  h.isISLSCAt.isSTWLCAt_of_exists_minimizingSeq hseq

/-- If `f` is `SDSC` at `x` and admits a minimizing sequence converging to `x`, then `f` is
`STWLC` at `x`. -/
theorem IsSDSCAt.isSTWLCAt_of_exists_minimizingSeq (h : IsSDSCAt f x)
    (hseq : ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧ IsMinimizingSeq f u) : IsSTWLCAt f x :=
  h.isSQRGIAt.isSTWLCAt_of_exists_minimizingSeq hseq

/-- Under `N₁*` (`FirstCountableTopology X` or a convergent minimizing sequence), pointwise
`SQRGI` implies pointwise `QRGI`. -/
theorem IsSQRGIAt.isQRGIAt_of_firstCountable_or_minimizingSeq (h : IsSQRGIAt f x)
    (hN1 : FirstCountableTopology X ∨
      ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧ IsMinimizingSeq f u) : IsQRGIAt f x := by
  rcases hN1 with hfc | hseq
  · have : FirstCountableTopology X := hfc; exact h.isQRGIAt
  · exact h.isQRGIAt_of_exists_minimizingSeq hseq

/-- Under `N₁*` (`FirstCountableTopology X` or a convergent minimizing sequence), pointwise
`SQRGI` implies pointwise `TWLC`. -/
theorem IsSQRGIAt.isTWLCAt_of_firstCountable_or_minimizingSeq (h : IsSQRGIAt f x)
    (hN1 : FirstCountableTopology X ∨
      ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧ IsMinimizingSeq f u) : IsTWLCAt f x :=
  (h.isQRGIAt_of_firstCountable_or_minimizingSeq hN1).isTWLCAt

/-- Under `N₁*` (`FirstCountableTopology X` or a convergent minimizing sequence), pointwise
`SQRGI` implies pointwise `STWLC`. -/
theorem IsSQRGIAt.isSTWLCAt_of_firstCountable_or_minimizingSeq (h : IsSQRGIAt f x)
    (hN1 : FirstCountableTopology X ∨
      ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧ IsMinimizingSeq f u) : IsSTWLCAt f x :=
  (h.isTWLCAt_of_firstCountable_or_minimizingSeq hN1).isSTWLCAt

/-- Under `N₁*` (`FirstCountableTopology X` or a convergent minimizing sequence), pointwise
`STWLC` implies pointwise `TWLC`. -/
theorem IsSTWLCAt.isTWLCAt_of_firstCountable_or_minimizingSeq (h : IsSTWLCAt f x)
    (hN1 : FirstCountableTopology X ∨
      ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧ IsMinimizingSeq f u) : IsTWLCAt f x := by
  rcases hN1 with hfc | hseq
  · have : FirstCountableTopology X := hfc; exact h.isTWLCAt
  · exact h.isTWLCAt_of_exists_minimizingSeq hseq

/-- Under `N₁*` (`FirstCountableTopology X` or a convergent minimizing sequence), pointwise
`ISLSC` implies pointwise `RGI`. -/
theorem IsISLSCAt.isRGIAt_of_firstCountable_or_minimizingSeq (h : IsISLSCAt f x)
    (hN1 : FirstCountableTopology X ∨
      ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧ IsMinimizingSeq f u) : IsRGIAt f x := by
  rcases hN1 with hfc | hseq
  · have : FirstCountableTopology X := hfc; exact h.isRGIAt
  · rw [isISLSCAt_def] at h; rw [isRGIAt_def]
    rcases h with hfx | hno
    · exact Or.inl hfx
    · exact False.elim (hno hseq)

/-- Under `N₁*` (`FirstCountableTopology X` or a convergent minimizing sequence), pointwise
`ISLSC` implies pointwise `STWLC`. -/
theorem IsISLSCAt.isSTWLCAt_of_firstCountable_or_minimizingSeq (h : IsISLSCAt f x)
    (hN1 : FirstCountableTopology X ∨
      ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧ IsMinimizingSeq f u) : IsSTWLCAt f x :=
  h.isSQRGIAt.isSTWLCAt_of_firstCountable_or_minimizingSeq hN1

/-- Under `N₁*` (`FirstCountableTopology X` or a convergent minimizing sequence), pointwise
`BSLSCA` implies pointwise `STWLC`. -/
theorem IsBSLSCAAt.isSTWLCAt_of_firstCountable_or_minimizingSeq (h : IsBSLSCAAt f x)
    (hN1 : FirstCountableTopology X ∨
      ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧ IsMinimizingSeq f u) : IsSTWLCAt f x :=
  h.isISLSCAt.isSTWLCAt_of_firstCountable_or_minimizingSeq hN1

/-- Under `N₁*` (`FirstCountableTopology X` or a convergent minimizing sequence), pointwise
`SDSC` implies pointwise `STWLC`. -/
theorem IsSDSCAt.isSTWLCAt_of_firstCountable_or_minimizingSeq (h : IsSDSCAt f x)
    (hN1 : FirstCountableTopology X ∨
      ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧ IsMinimizingSeq f u) : IsSTWLCAt f x :=
  h.isSQRGIAt.isSTWLCAt_of_firstCountable_or_minimizingSeq hN1

/-! #### 4.4 Empty Minimizer Set (`argmin f = ∅`) -/

/-- If `f` is `TWLC` at `x` and `argmin f = ∅`, then `f` is `BLSCA` at `x`. -/
theorem IsTWLCAt.isBLSCAAt_of_argmin_eq_empty (h : IsTWLCAt f x) (hemp : argmin f = ∅) :
    IsBLSCAAt f x := by
  rw [isTWLCAt_iff_forall_mem] at h; rw [isBLSCAAt_def]
  obtain ⟨y, U, hU, hyU⟩ := h
  have hne : f y ≠ ⨅ z, f z := fun heq ↦ by
    have hy : y ∈ argmin f := (mem_argmin_iff f y).mpr heq
    rw [hemp] at hy; exact hy
  obtain ⟨a, ha1, ha2⟩ := exists_between (lt_of_le_of_ne (iInf_le f y) (Ne.symm hne))
  refine ⟨a, ha1, fun u hu _ hbound _ _ ↦ ?_⟩
  obtain ⟨α, hα⟩ := (hu.eventually hU).exists
  exact False.elim (ha2.not_ge ((hyU _ hα).trans (hbound α)))

/-- If `f` is `STWLC` at `x` and `argmin f = ∅`, then `f` is `BSLSCA` at `x`. -/
theorem IsSTWLCAt.isBSLSCAAt_of_argmin_eq_empty (h : IsSTWLCAt f x) (hemp : argmin f = ∅) :
    IsBSLSCAAt f x := by
  rw [isSTWLCAt_def] at h; rw [isBSLSCAAt_def]
  obtain ⟨y, hy⟩ := h
  have hne : f y ≠ ⨅ z, f z := fun heq ↦ by
    have hy' : y ∈ argmin f := (mem_argmin_iff f y).mpr heq
    rw [hemp] at hy'; exact hy'
  obtain ⟨a, ha1, ha2⟩ := exists_between (lt_of_le_of_ne (iInf_le f y) (Ne.symm hne))
  refine ⟨a, ha1, fun u hu _ hbound _ _ ↦ ?_⟩
  have hlim : liminf (f ∘ u) atTop ≤ a :=
    liminf_le_of_frequently_le (Eventually.of_forall hbound).frequently (by isBoundedDefault)
  exact False.elim (ha2.not_ge ((hy u hu).trans hlim))

end ConditionalImplications

end Papers.arxiv_2504_07451
