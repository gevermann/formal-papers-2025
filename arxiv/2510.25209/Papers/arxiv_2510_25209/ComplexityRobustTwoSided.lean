module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koustav De, "On Robust Popular Matchings
   with Tie-Bounded Preferences and Stable Matchings with Two-Sided Ties", arXiv:2510.25209,
   https://arxiv.org/abs/2510.25209. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Papers.arxiv_2510_25209.ComplexityOneSided
public import Papers.arxiv_2510_25209.ComplexityTwoSided
public import Papers.arxiv_2510_25209.Defs
public import Papers.arxiv_2510_25209.HybridRobust
public import Papers.arxiv_2510_25209.TwoSidedSolver

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Polynomial-Time Complexity Certificates: Section 7 `\RPMTwoSd` (`main.tex:517-537`)

This module proves unconditional membership in `Cslib.Complexity.P` (via multi-tape Turing
machines, composing `ComplexityTwoSided.solverRunImpl` with `HybridRobust`) for both complexity
theorems of Section 7 of Koustav De (`arXiv:2510.25209`):

1. **Theorem `thm:one-agent-poly` (`main.tex:517`)** — `rpmTwoSided_oneAgent_mem_P`:
   single-agent `\RPMTwoSd` belongs to `Cslib.Complexity.P encRPMTwoSidedOneAgent`.
2. **Theorem `thm:multiple-instances` (`main.tex:534`)** — `rpmTwoSided_multipleInstances_mem_P`:
   multi-instance single-agent `\RPMTwoSd` belongs to `Cslib.Complexity.P encRPMTwoSidedMulti`.

## Main definitions

- `RPMTwoSidedOneAgentInput`, `encRPMTwoSidedOneAgent`, `RPMTwoSidedOneAgentLanguage`,
  `mkHybridPrefTable`, `decideRPMTwoSidedOneAgent`.
- `RPMTwoSidedMultiInput`, `encRPMTwoSidedMulti`, `isValidMultiInput`, `RPMTwoSidedMultiLanguage`,
  `mkMultiHybridPrefTable`, `decideRPMTwoSidedMulti`.

## Main results

- `decideRPMTwoSidedOneAgent_eq_true_iff`, `rpmTwoSided_oneAgent_mem_P` (`thm:one-agent-poly`).
- `decideRPMTwoSidedMulti_eq_true_iff`, `rpmTwoSided_multipleInstances_mem_P`
  (`thm:multiple-instances`).
-/

public section

namespace Papers.arxiv_2510_25209

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Complexity
open Turing.MultiTapeTM

private lemma findIdx_decide_eq_idxOf (L : List ℕ) (x : ℕ) :
    L.findIdx (fun y => decide (y = x)) = L.idxOf x := by
  induction L with
  | nil => simp
  | cons z zs ih =>
    by_cases h : z = x
    · subst h; simp [List.findIdx_cons]
    · simp [List.findIdx_cons, List.idxOf_cons_ne _ h, h, ih]

private lemma toTwoSided_adj_eq (p : PrefTable) : (toTwoSided p).adj = (toOneSided p).adj :=
  funext fun e => (toTwoSided_adj p e).trans (toOneSided_adj p e).symm

private lemma toTwoSided_rankA_eq (p : PrefTable) :
    (toTwoSided p).rankA = (toOneSided p).rankA :=
  funext fun a => funext fun b => (toTwoSided_rankA p a b).trans (toOneSided_rankA p a b).symm

/-! ### 1. Section 7.3: Single-Agent `\RPMTwoSd` in `P` (`thm:one-agent-poly`, `main.tex:517`) -/

/-- Input for single-agent `\RPMTwoSd` (`thm:one-agent-poly`, `main.tex:517`). -/
abbrev RPMTwoSidedOneAgentInput := ℕ × PrefTable × PrefTable

/-- Canonical binary encoding of `RPMTwoSidedOneAgentInput`. -/
abbrev encRPMTwoSidedOneAgent : RPMTwoSidedOneAgentInput ↪ List Bool :=
  encPair encUnary (encPair encPrefTable encPrefTable)

/-- Language for single-agent `\RPMTwoSd` (`thm:one-agent-poly`, `main.tex:517`). -/
def RPMTwoSidedOneAgentLanguage : Set RPMTwoSidedOneAgentInput :=
  { x | ∃ (_ : validPrefTable x.2.1 = true) (_ : validPrefTable x.2.2 = true)
      (hA : x.2.1.2.length = x.2.2.2.length) (hB : x.2.1.1 = x.2.2.1)
      (ha : x.1 < x.2.1.2.length),
      let I := toTwoSided x.2.1
      let I' : TwoSidedOneTieInstance (Fin x.2.1.2.length) (Fin x.2.1.1) :=
        { adj := fun e => (toTwoSided x.2.2).adj (Fin.cast hA e.1, Fin.cast hB e.2)
          rankA := fun a b => (toTwoSided x.2.2).rankA (Fin.cast hA a) (Fin.cast hB b)
          strictA := fun a b₁ b₂ h1 h2 heq => by
            have h := (toTwoSided x.2.2).strictA (Fin.cast hA a) (Fin.cast hB b₁)
              (Fin.cast hB b₂) h1 h2 heq
            exact Fin.ext (congrArg (fun y : Fin x.2.2.1 => y.val) h) }
      TwoSidedOneTieInstance.PerturbedAt ⟨x.1, ha⟩ I I' ∧
        ∃ M, TwoSidedOneTieInstance.IsRobustPopular I I' M }

/-- Computable hybrid preference table `ℋ_e` for `(p, p')` at edge `(a₀, b₀)`. -/
def mkHybridPrefTable (a₀ b₀ : ℕ) (p p' : PrefTable) : PrefTable :=
  let L := p.2.getD a₀ []
  let L' := p'.2.getD a₀ []
  let i0 := L.findIdx fun y => decide (y = b₀)
  let i0' := L'.findIdx fun y => decide (y = b₀)
  let pred := fun b =>
    decide ((L.findIdx fun y => decide (y = b)) < i0) ||
    decide ((L'.findIdx fun y => decide (y = b)) < i0')
  let above := L.filter pred
  let below := L.filter fun b => decide (b ≠ b₀) && !(pred b)
  let newRow := above ++ [b₀] ++ below
  (p.1, (List.range p.2.length).map fun a => if decide (a = a₀) then newRow else p.2.getD a [])

/-- Polynomial-time decider for single-agent `\RPMTwoSd` (`thm:one-agent-poly`, `main.tex:517`). -/
def decideRPMTwoSidedOneAgent (x : RPMTwoSidedOneAgentInput) : Bool :=
  let a₀ := x.1
  let p := x.2.1
  let p' := x.2.2
  if isPerturbedPrefTable a₀ p p' then
    solverRunImpl p (1, a₀, 0) ||
    (p.2.getD a₀ []).any fun b₀ => solverRunImpl (mkHybridPrefTable a₀ b₀ p p') (2, a₀, b₀)
  else false

private lemma mkHybridPrefTable_len (a₀ b₀ : ℕ) (p p' : PrefTable) :
    (mkHybridPrefTable a₀ b₀ p p').2.length = p.2.length := by
  simp [mkHybridPrefTable]

private lemma mkHybridPrefTable_spec (a₀ b₀ : ℕ) (p p' : PrefTable)
    (hp : validPrefTable p = true) (hA : p.2.length = p'.2.length) (hB : p.1 = p'.1)
    (ha₀ : a₀ < p.2.length) (hb₀Mem : b₀ ∈ p.2.getD a₀ []) :
    ∃ _ : validPrefTable (mkHybridPrefTable a₀ b₀ p p') = true,
      (mkHybridPrefTable a₀ b₀ p p').1 = p.1 ∧
      (mkHybridPrefTable a₀ b₀ p p').2.length = p.2.length ∧
      let hb₀Lt : b₀ < p.1 :=
        ((validPrefTable_eq_true_iff p).mp hp _
          (by rw [List.getD_eq_getElem p.2 [] ha₀]; exact List.getElem_mem ha₀)).1 b₀ hb₀Mem
      let I := toTwoSided p
      let I' : TwoSidedOneTieInstance (Fin p.2.length) (Fin p.1) :=
        { adj := fun e => (toTwoSided p').adj (Fin.cast hA e.1, Fin.cast hB e.2)
          rankA := fun a b => (toTwoSided p').rankA (Fin.cast hA a) (Fin.cast hB b)
          strictA := fun a b₁ b₂ h1 h2 heq => by
            have h := (toTwoSided p').strictA (Fin.cast hA a) (Fin.cast hB b₁)
              (Fin.cast hB b₂) h1 h2 heq
            exact Fin.ext (congrArg (fun y : Fin p'.1 => y.val) h) }
      let H : TwoSidedOneTieInstance (Fin p.2.length) (Fin p.1) :=
        { adj := fun e => (toTwoSided (mkHybridPrefTable a₀ b₀ p p')).adj
            (Fin.cast (mkHybridPrefTable_len a₀ b₀ p p').symm e.1, e.2)
          rankA := fun a b => (toTwoSided (mkHybridPrefTable a₀ b₀ p p')).rankA
            (Fin.cast (mkHybridPrefTable_len a₀ b₀ p p').symm a) b
          strictA := fun a b₁ b₂ h1 h2 heq =>
            (toTwoSided (mkHybridPrefTable a₀ b₀ p p')).strictA _ b₁ b₂ h1 h2 heq }
      TwoSidedOneTieInstance.IsHybridInstance ⟨a₀, ha₀⟩ ⟨b₀, hb₀Lt⟩ I I' H := by
  let L := p.2.getD a₀ []
  let L' := p'.2.getD a₀ []
  let pred := fun b =>
    decide ((L.findIdx fun y => decide (y = b)) < (L.findIdx fun y => decide (y = b₀))) ||
    decide ((L'.findIdx fun y => decide (y = b)) < (L'.findIdx fun y => decide (y = b₀)))
  have hLvalid : (∀ x ∈ L, x < p.1) ∧ L.Nodup := by
    dsimp only [L]
    rw [List.getD_eq_getElem p.2 [] ha₀]
    exact (validPrefTable_eq_true_iff p).mp hp _ (List.getElem_mem ha₀)
  have hpred0 : pred b₀ = false := by dsimp only [pred]; simp
  obtain ⟨hndR, hmemR, hidxR⟩ := hybridRow_spec L pred b₀ hLvalid.2 hb₀Mem hpred0
  have hHvalid : validPrefTable (mkHybridPrefTable a₀ b₀ p p') = true := by
    rw [validPrefTable_eq_true_iff]
    intro row hrow
    simp only [mkHybridPrefTable, List.mem_map, List.mem_range] at hrow
    obtain ⟨a, ha, rfl⟩ := hrow
    by_cases haa : a = a₀
    · simp only [haa, decide_true, ↓reduceIte]
      exact ⟨fun b hb => hLvalid.1 b ((hmemR b).mp hb), hndR⟩
    · simp only [haa, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [List.getD_eq_getElem p.2 [] ha]
      exact (validPrefTable_eq_true_iff p).mp hp _ (List.getElem_mem ha)
  refine ⟨hHvalid, rfl, mkHybridPrefTable_len a₀ b₀ p p', ?_⟩
  rw [TwoSidedOneTieInstance.isHybridInstance_iff]
  refine ⟨?_, ?_, ?_⟩
  · funext ⟨a, b⟩
    dsimp only
    simp only [toTwoSided_adj, Fin.val_cast]
    dsimp only [mkHybridPrefTable]
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
    by_cases haa : a.val = a₀
    · simp only [haa, decide_true, ↓reduceIte]
      rw [Bool.eq_iff_iff]
      simp only [List.any_eq_true, decide_eq_true_eq]
      exact ⟨fun ⟨x, hx, hxb⟩ => ⟨x, (hmemR x).mp hx, hxb⟩,
        fun ⟨x, hx, hxb⟩ => ⟨x, (hmemR x).mpr hx, hxb⟩⟩
    · simp [haa]
  · intro a hne
    have hneV : a.val ≠ a₀ := fun h => hne (Fin.ext h)
    funext b
    dsimp only
    have hrH : (toTwoSided (mkHybridPrefTable a₀ b₀ p p')).rankA
        (Fin.cast (mkHybridPrefTable_len a₀ b₀ p p').symm a) b =
        ((mkHybridPrefTable a₀ b₀ p p').2.getD a.val []).idxOf b.val := by
      simpa [Fin.val_cast] using toTwoSided_rankA (mkHybridPrefTable a₀ b₀ p p')
        (Fin.cast (mkHybridPrefTable_len a₀ b₀ p p').symm a) b
    rw [hrH, toTwoSided_rankA]
    dsimp only [mkHybridPrefTable]
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
    simp [hneV]
  · intro b hbAdj
    have hbMem : b.val ∈ L := by simpa [toTwoSided_adj, L, List.any_eq_true] using hbAdj
    dsimp only
    have hrH : ∀ x : Fin p.1, (toTwoSided (mkHybridPrefTable a₀ b₀ p p')).rankA
        (Fin.cast (mkHybridPrefTable_len a₀ b₀ p p').symm ⟨a₀, ha₀⟩) x =
        ((mkHybridPrefTable a₀ b₀ p p').2.getD a₀ []).idxOf x.val := fun x => by
      simpa [Fin.val_cast] using toTwoSided_rankA (mkHybridPrefTable a₀ b₀ p p')
        (Fin.cast (mkHybridPrefTable_len a₀ b₀ p p').symm ⟨a₀, ha₀⟩) x
    rw [hrH, hrH]
    simp only [toTwoSided_rankA, Fin.val_cast]
    dsimp only [mkHybridPrefTable]
    rw [List.getD_eq_getElem _ _ (by simp [ha₀]), List.getElem_map, List.getElem_range]
    simp only [decide_true, ↓reduceIte]
    have h := hidxR b.val hbMem
    simpa [pred, L, L', findIdx_decide_eq_idxOf, Bool.or_eq_true, decide_eq_true_eq] using h

private theorem computableInPolyTime_mkHybridPrefTable :
    ComputableInPolyTime
      (fun x : (ℕ × ℕ) × PrefTable × PrefTable => mkHybridPrefTable x.1.1 x.1.2 x.2.1 x.2.2)
      (encPair (encPair encUnary encUnary) (encPair encPrefTable encPrefTable)) encPrefTable := by
  simp only [mkHybridPrefTable]
  fun_prop

private theorem computableInPolyTime_decideRPMTwoSidedOneAgent :
    ComputableInPolyTime (fun x : RPMTwoSidedOneAgentInput => decideRPMTwoSidedOneAgent x)
      encRPMTwoSidedOneAgent encBool := by
  have hForbid : ComputableInPolyTime
      (fun x : RPMTwoSidedOneAgentInput => solverRunImpl x.2.1 (1, x.1, 0))
      encRPMTwoSidedOneAgent encBool :=
    computableInPolyTime_solverRunImpl.comp
      (by fun_prop : ComputableInPolyTime
        (fun x : RPMTwoSidedOneAgentInput => (x.2.1, (1, x.1, 0)))
        encRPMTwoSidedOneAgent (encPair encPrefTable encModeCode))
  have hHybStep : ComputableInPolyTime
      (fun p : RPMTwoSidedOneAgentInput × ℕ =>
        solverRunImpl (mkHybridPrefTable p.1.1 p.2 p.1.2.1 p.1.2.2) (2, p.1.1, p.2))
      (encPair encRPMTwoSidedOneAgent encUnary) encBool := by
    have hHyb : ComputableInPolyTime
        (fun p : RPMTwoSidedOneAgentInput × ℕ =>
          mkHybridPrefTable p.1.1 p.2 p.1.2.1 p.1.2.2)
        (encPair encRPMTwoSidedOneAgent encUnary) encPrefTable :=
      computableInPolyTime_mkHybridPrefTable.comp
        (by fun_prop : ComputableInPolyTime
          (fun p : RPMTwoSidedOneAgentInput × ℕ => ((p.1.1, p.2), (p.1.2.1, p.1.2.2)))
          (encPair encRPMTwoSidedOneAgent encUnary)
          (encPair (encPair encUnary encUnary) (encPair encPrefTable encPrefTable)))
    have hMode : ComputableInPolyTime
        (fun p : RPMTwoSidedOneAgentInput × ℕ => ((2 : ℕ), p.1.1, p.2))
        (encPair encRPMTwoSidedOneAgent encUnary) encModeCode := by fun_prop
    exact computableInPolyTime_solverRunImpl.comp (hHyb.prod hMode)
  have hList : ComputableInPolyTime
      (fun x : RPMTwoSidedOneAgentInput => x.2.1.2.getD x.1 [])
      encRPMTwoSidedOneAgent (encList encUnary) := by fun_prop
  have hAny : ComputableInPolyTime
      (fun x : RPMTwoSidedOneAgentInput =>
        (x.2.1.2.getD x.1 []).any fun b₀ =>
          solverRunImpl (mkHybridPrefTable x.1 b₀ x.2.1 x.2.2) (2, x.1, b₀))
      encRPMTwoSidedOneAgent encBool :=
    ComputableInPolyTime.anyWithInput hList hHybStep
  have hThen := ComputableInPolyTime.bool_or.comp' (hForbid.prod hAny)
  have h := ComputableInPolyTime.ite' computableInPolyTime_isPerturbedPrefTable hThen
    (ComputableInPolyTime.const false)
  refine Eq.mpr (congrArg (fun f => ComputableInPolyTime f encRPMTwoSidedOneAgent encBool) ?_) h
  funext x
  unfold decideRPMTwoSidedOneAgent
  rfl

/-- Correctness of `decideRPMTwoSidedOneAgent` (`thm:one-agent-poly`, `main.tex:517`). -/
theorem decideRPMTwoSidedOneAgent_eq_true_iff (x : RPMTwoSidedOneAgentInput) :
    decideRPMTwoSidedOneAgent x = true ↔ x ∈ RPMTwoSidedOneAgentLanguage := by
  classical
  rcases x with ⟨a₀, p, p'⟩
  unfold decideRPMTwoSidedOneAgent
  by_cases hpertB : isPerturbedPrefTable a₀ p p' = true
  · simp only [hpertB, ↓reduceIte, Bool.or_eq_true, List.any_eq_true]
    obtain ⟨hp, hp', hA, hB, ha, hpert1⟩ := (isPerturbedPrefTable_iff a₀ p p').mp hpertB
    let I := toTwoSided p
    let I' : TwoSidedOneTieInstance (Fin p.2.length) (Fin p.1) :=
      { adj := fun e => (toTwoSided p').adj (Fin.cast hA e.1, Fin.cast hB e.2)
        rankA := fun a b => (toTwoSided p').rankA (Fin.cast hA a) (Fin.cast hB b)
        strictA := fun a b₁ b₂ h1 h2 heq => by
          have h := (toTwoSided p').strictA (Fin.cast hA a) (Fin.cast hB b₁)
            (Fin.cast hB b₂) h1 h2 heq
          exact Fin.ext (congrArg (fun y : Fin p'.1 => y.val) h) }
    have hpert : TwoSidedOneTieInstance.PerturbedAt ⟨a₀, ha⟩ I I' := by
      rw [TwoSidedOneTieInstance.perturbedAt_iff]
      simpa only [I, I', toTwoSided_adj_eq, toTwoSided_rankA_eq] using
        OneSidedInstance.perturbedAt_iff.mp hpert1
    have hForbid : solverRunImpl p (1, a₀, 0) = true ↔
        ∃ M, partnerA M ⟨a₀, ha⟩ = none ∧ I.IsPopular M := by
      have h := solverRunImpl_eq_true_iff p hp (1, a₀, 0) (.forbidA ⟨a₀, ha⟩)
        (decodeMode_forbidA ha)
      rw [h, TwoSidedOneTieInstance.hasPopularInMode_iff]
      exact ⟨fun ⟨M, h1, h2⟩ => ⟨M, h2, h1⟩, fun ⟨M, h1, h2⟩ => ⟨M, h2, h1⟩⟩
    have hEdgeBranch :
        (∃ b₀ ∈ p.2.getD a₀ [], solverRunImpl (mkHybridPrefTable a₀ b₀ p p') (2, a₀, b₀) = true) ↔
        ∃ b₀ : Fin p.1, I.adj (⟨a₀, ha⟩, b₀) = true ∧
          ∃ M, (⟨a₀, ha⟩, b₀) ∈ M ∧ TwoSidedOneTieInstance.IsRobustPopular I I' M := by
      have hvalidA : (∀ x ∈ p.2.getD a₀ [], x < p.1) ∧ (p.2.getD a₀ []).Nodup := by
        rw [List.getD_eq_getElem p.2 [] ha]
        exact (validPrefTable_eq_true_iff p).mp hp _ (List.getElem_mem ha)
      constructor
      · rintro ⟨b₀, hb₀Mem, hrun⟩
        have hb₀Lt : b₀ < p.1 := hvalidA.1 b₀ hb₀Mem
        obtain ⟨hH, _, hLenH, hIsHyb⟩ := mkHybridPrefTable_spec a₀ b₀ p p' hp hA hB ha hb₀Mem
        let q := mkHybridPrefTable a₀ b₀ p p'
        have haH : a₀ < q.2.length := hLenH.symm ▸ ha
        have hrun' := (solverRunImpl_eq_true_iff q hH (2, a₀, b₀)
          (.forceEdge ⟨a₀, haH⟩ ⟨b₀, hb₀Lt⟩) (decodeMode_forceEdge haH hb₀Lt)).mp hrun
        obtain ⟨M, hpopM, heM⟩ := TwoSidedOneTieInstance.hasPopularInMode_iff.mp hrun'
        let eA : Fin q.2.length ≃ Fin p.2.length := finCongr hLenH
        let M' : Finset (Fin p.2.length × Fin p.1) := M.image fun e => (eA e.1, Equiv.refl _ e.2)
        have hhe : (⟨a₀, ha⟩, ⟨b₀, hb₀Lt⟩) ∈ M' :=
          Finset.mem_image.mpr ⟨(⟨a₀, haH⟩, ⟨b₀, hb₀Lt⟩), heM, rfl⟩
        let Hcast : TwoSidedOneTieInstance (Fin p.2.length) (Fin p.1) :=
          { adj := fun e => (toTwoSided q).adj (Fin.cast hLenH.symm e.1, e.2)
            rankA := fun a b => (toTwoSided q).rankA (Fin.cast hLenH.symm a) b
            strictA := fun a b₁ b₂ h1 h2 heq => (toTwoSided q).strictA _ b₁ b₂ h1 h2 heq }
        have hpopM' : Hcast.IsPopular M' := isPopular_map_equiv eA (Equiv.refl _)
          (fun a b => by simp only [Hcast, eA, Equiv.refl_apply, finCongr_apply, Fin.cast_cast,
            Fin.cast_refl, id_eq]; rfl)
          (fun a b => by simp only [Hcast, eA, Equiv.refl_apply, finCongr_apply, Fin.cast_cast,
            Fin.cast_refl, id_eq]) hpopM
        exact ⟨⟨b₀, hb₀Lt⟩, by simpa [I, toTwoSided_adj, List.any_eq_true] using hb₀Mem,
          M', hhe, TwoSidedOneTieInstance.hybrid_popular_implies_robust hpert hIsHyb hhe hpopM'⟩
      · rintro ⟨b₀, hb₀Adj, M', hhe, hrob⟩
        have hb₀Mem : b₀.val ∈ p.2.getD a₀ [] := by
          simpa [I, toTwoSided_adj, List.any_eq_true] using hb₀Adj
        refine ⟨b₀.val, hb₀Mem, ?_⟩
        obtain ⟨hH, _, hLenH, hIsHyb⟩ := mkHybridPrefTable_spec a₀ b₀.val p p' hp hA hB ha hb₀Mem
        let q := mkHybridPrefTable a₀ b₀.val p p'
        have haH : a₀ < q.2.length := hLenH.symm ▸ ha
        let Hcast : TwoSidedOneTieInstance (Fin p.2.length) (Fin p.1) :=
          { adj := fun e => (toTwoSided q).adj (Fin.cast hLenH.symm e.1, e.2)
            rankA := fun a b => (toTwoSided q).rankA (Fin.cast hLenH.symm a) b
            strictA := fun a b₁ b₂ h1 h2 heq => (toTwoSided q).strictA _ b₁ b₂ h1 h2 heq }
        have hpopHcast : Hcast.IsPopular M' :=
          TwoSidedOneTieInstance.robust_implies_hybrid_popular hpert hIsHyb hhe hrob
        let eA : Fin p.2.length ≃ Fin q.2.length := finCongr hLenH.symm
        let M : Finset (Fin q.2.length × Fin p.1) := M'.image fun e => (eA e.1, Equiv.refl _ e.2)
        have heM : (⟨a₀, haH⟩, b₀) ∈ M :=
          Finset.mem_image.mpr ⟨(⟨a₀, ha⟩, b₀), hhe, rfl⟩
        have hpopM : (toTwoSided q).IsPopular M := isPopular_map_equiv eA (Equiv.refl _)
          (fun a b => by simp only [Hcast, eA, Equiv.refl_apply, finCongr_apply])
          (fun a b => by simp only [Hcast, eA, Equiv.refl_apply, finCongr_apply]) hpopHcast
        exact (solverRunImpl_eq_true_iff q hH (2, a₀, b₀.val)
          (.forceEdge ⟨a₀, haH⟩ b₀) (decodeMode_forceEdge haH b₀.isLt)).mpr
          (TwoSidedOneTieInstance.hasPopularInMode_iff.mpr ⟨M, hpopM, heM⟩)
    rw [hForbid, hEdgeBranch]
    constructor
    · rintro (⟨M, hunm, hpop⟩ | ⟨b₀, _, M, _, hrob⟩)
      · exact ⟨hp, hp', hA, hB, ha, hpert, M, TwoSidedOneTieInstance.isRobustPopular_iff.mpr
          ⟨hpop, (TwoSidedOneTieInstance.unmatched_robust_iff hpert hunm).mp hpop⟩⟩
      · exact ⟨hp, hp', hA, hB, ha, hpert, M, hrob⟩
    · rintro ⟨_, _, _, _, _, _, M, hrob⟩
      have hpopI := (TwoSidedOneTieInstance.isRobustPopular_iff.mp hrob).1
      have hMI := (I.isPopular_iff.mp hpopI).1
      cases hMa₀ : partnerA M ⟨a₀, ha⟩ with
      | none => exact Or.inl ⟨M, hMa₀, hpopI⟩
      | some b₀ =>
        have hhe : (⟨a₀, ha⟩, b₀) ∈ M := (partnerA_eq_some_iff hMI).mp hMa₀
        exact Or.inr ⟨b₀, hMI.1 _ hhe, M, hhe, hrob⟩
  · simp only [hpertB, ↓reduceIte, Bool.false_eq_true, false_iff]
    rintro ⟨hp, hp', hA, hB, ha, hpert, _⟩
    exact hpertB ((isPerturbedPrefTable_iff a₀ p p').mpr
      ⟨hp, hp', hA, hB, ha, OneSidedInstance.perturbedAt_iff.mpr (by
        simpa only [toTwoSided_adj_eq, toTwoSided_rankA_eq] using
          TwoSidedOneTieInstance.perturbedAt_iff.mp hpert)⟩)

/-- **Theorem `thm:one-agent-poly` (`main.tex:517`)**:
single-agent `\RPMTwoSd` belongs to `Cslib.Complexity.P encRPMTwoSidedOneAgent`. -/
theorem rpmTwoSided_oneAgent_mem_P : RPMTwoSidedOneAgentLanguage ∈ P encRPMTwoSidedOneAgent :=
  ⟨decideRPMTwoSidedOneAgent, computableInPolyTime_decideRPMTwoSidedOneAgent,
    fun x => (decideRPMTwoSidedOneAgent_eq_true_iff x).symm⟩

/-! ### 2. Section 7.4: Multi-Instance `\RPMTwoSd` in `P` (`thm:multiple-instances`) -/

/-- Input for multi-instance single-agent `\RPMTwoSd` (`thm:multiple-instances`,
`main.tex:534`): `(a₀, fam)` where `fam` is a nonempty list of preference tables differing only at
applicant `a₀`. -/
abbrev RPMTwoSidedMultiInput := ℕ × List PrefTable

/-- Canonical binary encoding of `RPMTwoSidedMultiInput`. -/
abbrev encRPMTwoSidedMulti : RPMTwoSidedMultiInput ↪ List Bool :=
  encPair encUnary (encList encPrefTable)

/-- Check that `fam` is nonempty and every table in `fam` is a valid single-agent perturbation of
`fam[0]` at `a₀`. -/
def isValidMultiInput (a₀ : ℕ) (fam : List PrefTable) : Bool :=
  !(fam.isEmpty) &&
  fam.all fun q => isPerturbedPrefTable a₀ (fam.getD 0 (0, [])) q

/-- Language for multi-instance single-agent `\RPMTwoSd` (`thm:multiple-instances`,
`main.tex:534`). -/
def RPMTwoSidedMultiLanguage : Set RPMTwoSidedMultiInput :=
  { x | ∃ (hne : 0 < x.2.length)
      (_ : ∀ i : Fin x.2.length, validPrefTable x.2[i] = true)
      (hA : ∀ i : Fin x.2.length, x.2[0].2.length = x.2[i].2.length)
      (hB : ∀ i : Fin x.2.length, x.2[0].1 = x.2[i].1)
      (ha : x.1 < x.2[0].2.length),
      let famInst : Fin x.2.length → TwoSidedOneTieInstance (Fin x.2[0].2.length) (Fin x.2[0].1) :=
        fun i =>
          { adj := fun e => (toTwoSided x.2[i]).adj (Fin.cast (hA i) e.1, Fin.cast (hB i) e.2)
            rankA := fun a b => (toTwoSided x.2[i]).rankA (Fin.cast (hA i) a) (Fin.cast (hB i) b)
            strictA := fun a b₁ b₂ h1 h2 heq => by
              have h := (toTwoSided x.2[i]).strictA (Fin.cast (hA i) a)
                (Fin.cast (hB i) b₁) (Fin.cast (hB i) b₂) h1 h2 heq
              exact Fin.ext (congrArg (fun y : Fin x.2[i].1 => y.val) h) }
      TwoSidedOneTieInstance.MultiPerturbedAt ⟨x.1, ha⟩ famInst ∧
        ∃ M, TwoSidedOneTieInstance.IsMultiRobustPopular famInst M }

/-- Computable generalized hybrid preference table for a list `fam` at edge `(a₀, b₀)`. -/
def mkMultiHybridPrefTable (a₀ b₀ : ℕ) (fam : List PrefTable) : PrefTable :=
  let p0 := fam.getD 0 (0, [])
  let L0 := p0.2.getD a₀ []
  let pred := fun b =>
    fam.any fun q =>
      decide (((q.2.getD a₀ []).findIdx fun y => decide (y = b)) <
        ((q.2.getD a₀ []).findIdx fun y => decide (y = b₀)))
  let above := L0.filter pred
  let below := L0.filter fun b => decide (b ≠ b₀) && !(pred b)
  let newRow := above ++ [b₀] ++ below
  (p0.1, (List.range p0.2.length).map fun a => if decide (a = a₀) then newRow else p0.2.getD a [])

/-- Polynomial-time decider for multi-instance single-agent `\RPMTwoSd`
(`thm:multiple-instances`, `main.tex:534`). -/
def decideRPMTwoSidedMulti (x : RPMTwoSidedMultiInput) : Bool :=
  let a₀ := x.1
  let fam := x.2
  if isValidMultiInput a₀ fam then
    let p0 := fam.getD 0 (0, [])
    solverRunImpl p0 (1, a₀, 0) ||
    (p0.2.getD a₀ []).any fun b₀ => solverRunImpl (mkMultiHybridPrefTable a₀ b₀ fam) (2, a₀, b₀)
  else false

private theorem computableInPolyTime_isValidMultiInput :
    ComputableInPolyTime (fun x : RPMTwoSidedMultiInput => isValidMultiInput x.1 x.2)
      encRPMTwoSidedMulti encBool := by
  have hNe : ComputableInPolyTime (fun x : RPMTwoSidedMultiInput => !(x.2.isEmpty))
      encRPMTwoSidedMulti encBool :=
    ComputableInPolyTime.bool_not.comp'
      ((ComputableInPolyTime.listIsEmpty' encPrefTable).comp'
        (by fun_prop : ComputableInPolyTime (fun x : RPMTwoSidedMultiInput => x.2)
          encRPMTwoSidedMulti (encList encPrefTable)))
  have hStep : ComputableInPolyTime
      (fun p : RPMTwoSidedMultiInput × PrefTable =>
        isPerturbedPrefTable p.1.1 (p.1.2.getD 0 (0, [])) p.2)
      (encPair encRPMTwoSidedMulti encPrefTable) encBool :=
    computableInPolyTime_isPerturbedPrefTable.comp
      (by fun_prop : ComputableInPolyTime
        (fun p : RPMTwoSidedMultiInput × PrefTable => (p.1.1, (p.1.2.getD 0 (0, []), p.2)))
        (encPair encRPMTwoSidedMulti encPrefTable) encRPMOneSided)
  have hAll : ComputableInPolyTime
      (fun x : RPMTwoSidedMultiInput =>
        x.2.all fun q => isPerturbedPrefTable x.1 (x.2.getD 0 (0, [])) q)
      encRPMTwoSidedMulti encBool :=
    ComputableInPolyTime.allWith hStep ComputableInPolyTime.id'
      (by fun_prop : ComputableInPolyTime (fun x : RPMTwoSidedMultiInput => x.2)
        encRPMTwoSidedMulti (encList encPrefTable))
  have h := ComputableInPolyTime.bool_and.comp (hNe.prod hAll)
  unfold isValidMultiInput
  exact h

private theorem computableInPolyTime_mkMultiHybridPrefTable :
    ComputableInPolyTime
      (fun x : (ℕ × ℕ) × List PrefTable => mkMultiHybridPrefTable x.1.1 x.1.2 x.2)
      (encPair (encPair encUnary encUnary) (encList encPrefTable)) encPrefTable := by
  simp only [mkMultiHybridPrefTable]
  fun_prop

private theorem computableInPolyTime_decideRPMTwoSidedMulti :
    ComputableInPolyTime (fun x : RPMTwoSidedMultiInput => decideRPMTwoSidedMulti x)
      encRPMTwoSidedMulti encBool := by
  have hForbid : ComputableInPolyTime
      (fun x : RPMTwoSidedMultiInput => solverRunImpl (x.2.getD 0 (0, [])) (1, x.1, 0))
      encRPMTwoSidedMulti encBool :=
    computableInPolyTime_solverRunImpl.comp
      (by fun_prop : ComputableInPolyTime
        (fun x : RPMTwoSidedMultiInput => (x.2.getD 0 (0, []), (1, x.1, 0)))
        encRPMTwoSidedMulti (encPair encPrefTable encModeCode))
  have hHybStep : ComputableInPolyTime
      (fun p : RPMTwoSidedMultiInput × ℕ =>
        solverRunImpl (mkMultiHybridPrefTable p.1.1 p.2 p.1.2) (2, p.1.1, p.2))
      (encPair encRPMTwoSidedMulti encUnary) encBool := by
    have hHyb : ComputableInPolyTime
        (fun p : RPMTwoSidedMultiInput × ℕ => mkMultiHybridPrefTable p.1.1 p.2 p.1.2)
        (encPair encRPMTwoSidedMulti encUnary) encPrefTable :=
      computableInPolyTime_mkMultiHybridPrefTable.comp
        (by fun_prop : ComputableInPolyTime
          (fun p : RPMTwoSidedMultiInput × ℕ => ((p.1.1, p.2), p.1.2))
          (encPair encRPMTwoSidedMulti encUnary)
          (encPair (encPair encUnary encUnary) (encList encPrefTable)))
    have hMode : ComputableInPolyTime
        (fun p : RPMTwoSidedMultiInput × ℕ => ((2 : ℕ), p.1.1, p.2))
        (encPair encRPMTwoSidedMulti encUnary) encModeCode := by fun_prop
    exact computableInPolyTime_solverRunImpl.comp (hHyb.prod hMode)
  have hList : ComputableInPolyTime
      (fun x : RPMTwoSidedMultiInput => (x.2.getD 0 (0, [])).2.getD x.1 [])
      encRPMTwoSidedMulti (encList encUnary) := by fun_prop
  have hAny : ComputableInPolyTime
      (fun x : RPMTwoSidedMultiInput =>
        ((x.2.getD 0 (0, [])).2.getD x.1 []).any fun b₀ =>
          solverRunImpl (mkMultiHybridPrefTable x.1 b₀ x.2) (2, x.1, b₀))
      encRPMTwoSidedMulti encBool :=
    ComputableInPolyTime.anyWithInput hList hHybStep
  have hThen := ComputableInPolyTime.bool_or.comp' (hForbid.prod hAny)
  have h := ComputableInPolyTime.ite' computableInPolyTime_isValidMultiInput hThen
    (ComputableInPolyTime.const false)
  refine Eq.mpr (congrArg (fun f => ComputableInPolyTime f encRPMTwoSidedMulti encBool) ?_) h
  funext x
  unfold decideRPMTwoSidedMulti
  rfl

private def castTwoSided {nA nB : ℕ} (p : PrefTable) (hA : nA = p.2.length) (hB : nB = p.1) :
    TwoSidedOneTieInstance (Fin nA) (Fin nB) where
  adj e := (toTwoSided p).adj (Fin.cast hA e.1, Fin.cast hB e.2)
  rankA a b := (toTwoSided p).rankA (Fin.cast hA a) (Fin.cast hB b)
  strictA a b₁ b₂ h1 h2 heq := by
    have h := (toTwoSided p).strictA (Fin.cast hA a) (Fin.cast hB b₁) (Fin.cast hB b₂) h1 h2 heq
    exact Fin.ext (congrArg (fun y : Fin p.1 => y.val) h)

private lemma isValidMultiInput_iff (a₀ : ℕ) (fam : List PrefTable) :
    isValidMultiInput a₀ fam = true ↔
      ∃ (hne : 0 < fam.length)
        (_ : ∀ i : Fin fam.length, validPrefTable fam[i] = true)
        (hA : ∀ i : Fin fam.length, fam[0].2.length = fam[i].2.length)
        (hB : ∀ i : Fin fam.length, fam[0].1 = fam[i].1)
        (ha : a₀ < fam[0].2.length),
        TwoSidedOneTieInstance.MultiPerturbedAt ⟨a₀, ha⟩
          (fun i => castTwoSided fam[i] (hA i) (hB i)) := by
  simp only [isValidMultiInput, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true]
  constructor
  · rintro ⟨hneList, hall⟩
    have hne : 0 < fam.length := List.length_pos_iff.mpr hneList
    have h0get : fam.getD 0 (0, []) = fam[0] := List.getD_eq_getElem fam (0, []) hne
    have hEach : ∀ i : Fin fam.length, isPerturbedPrefTable a₀ fam[0] fam[i] = true := fun i =>
      h0get ▸ hall fam[i] (List.getElem_mem i.isLt)
    have hval : ∀ i : Fin fam.length, validPrefTable fam[i] = true := fun i =>
      ((isPerturbedPrefTable_iff a₀ fam[0] fam[i]).mp (hEach i)).2.1
    have hA : ∀ i : Fin fam.length, fam[0].2.length = fam[i].2.length := fun i =>
      ((isPerturbedPrefTable_iff a₀ fam[0] fam[i]).mp (hEach i)).2.2.1
    have hB : ∀ i : Fin fam.length, fam[0].1 = fam[i].1 := fun i =>
      ((isPerturbedPrefTable_iff a₀ fam[0] fam[i]).mp (hEach i)).2.2.2.1
    have ha : a₀ < fam[0].2.length :=
      ((isPerturbedPrefTable_iff a₀ fam[0] fam[0]).mp (hEach ⟨0, hne⟩)).2.2.2.2.1
    refine ⟨hne, hval, hA, hB, ha, TwoSidedOneTieInstance.multiPerturbedAt_iff.mpr fun i j => ?_⟩
    have hpi := ((isPerturbedPrefTable_iff a₀ fam[0] fam[i]).mp (hEach i)).2.2.2.2.2
    have hpj := ((isPerturbedPrefTable_iff a₀ fam[0] fam[j]).mp (hEach j)).2.2.2.2.2
    obtain ⟨hadjI, hrankI⟩ := OneSidedInstance.perturbedAt_iff.mp hpi
    obtain ⟨hadjJ, hrankJ⟩ := OneSidedInstance.perturbedAt_iff.mp hpj
    rw [TwoSidedOneTieInstance.perturbedAt_iff]
    refine ⟨?_, fun a hneA => ?_⟩
    · simpa only [castTwoSided, toTwoSided_adj_eq] using hadjI.symm.trans hadjJ
    · simpa only [castTwoSided, toTwoSided_rankA_eq] using
        (hrankI a hneA).symm.trans (hrankJ a hneA)
  · rintro ⟨hne, hval, hA, hB, ha, hmp⟩
    have hneList : fam ≠ [] := List.length_pos_iff.mp hne
    have h0get : fam.getD 0 (0, []) = fam[0] := List.getD_eq_getElem fam (0, []) hne
    refine ⟨hneList, fun q hq => ?_⟩
    rw [h0get]
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
    have hpert0i := (TwoSidedOneTieInstance.multiPerturbedAt_iff.mp hmp) ⟨0, hne⟩ ⟨i, hi⟩
    obtain ⟨hadj0i, hrank0i⟩ := TwoSidedOneTieInstance.perturbedAt_iff.mp hpert0i
    rw [isPerturbedPrefTable_iff]
    refine ⟨hval ⟨0, hne⟩, hval ⟨i, hi⟩, hA ⟨i, hi⟩, hB ⟨i, hi⟩, ha,
      OneSidedInstance.perturbedAt_iff.mpr ⟨?_, fun a hneA => ?_⟩⟩
    · funext ⟨a, b⟩
      have h := congrFun hadj0i (a, b)
      simpa only [castTwoSided, toTwoSided_adj_eq, Fin.cast_refl, id_eq,
        Fin.getElem_fin] using h
    · funext b
      have h := congrFun (hrank0i a hneA) b
      simpa only [castTwoSided, toTwoSided_rankA_eq, Fin.cast_refl, id_eq,
        Fin.getElem_fin] using h

private lemma mkMultiHybridPrefTable_dims (a₀ b₀ : ℕ) (fam : List PrefTable)
    (hne : 0 < fam.length) :
    (mkMultiHybridPrefTable a₀ b₀ fam).1 = fam[0].1 ∧
      (mkMultiHybridPrefTable a₀ b₀ fam).2.length = fam[0].2.length := by
  have h0get : fam.getD 0 (0, []) = fam[0] := List.getD_eq_getElem fam (0, []) hne
  dsimp only [mkMultiHybridPrefTable]
  rw [h0get]
  exact ⟨rfl, by simp⟩

private lemma mkMultiHybridPrefTable_spec (a₀ b₀ : ℕ) (fam : List PrefTable)
    (hne : 0 < fam.length)
    (hval : ∀ i : Fin fam.length, validPrefTable fam[i] = true)
    (hA : ∀ i : Fin fam.length, fam[0].2.length = fam[i].2.length)
    (hB : ∀ i : Fin fam.length, fam[0].1 = fam[i].1)
    (ha₀ : a₀ < fam[0].2.length) (hb₀Mem : b₀ ∈ fam[0].2.getD a₀ []) :
    ∃ _ : validPrefTable (mkMultiHybridPrefTable a₀ b₀ fam) = true,
      (mkMultiHybridPrefTable a₀ b₀ fam).1 = fam[0].1 ∧
      (mkMultiHybridPrefTable a₀ b₀ fam).2.length = fam[0].2.length ∧
      let hb₀Lt : b₀ < fam[0].1 :=
        ((validPrefTable_eq_true_iff fam[0]).mp (hval ⟨0, hne⟩) _
          (by rw [List.getD_eq_getElem fam[0].2 [] ha₀]; exact List.getElem_mem ha₀)).1 b₀ hb₀Mem
      let famInst : Fin fam.length →
          TwoSidedOneTieInstance (Fin fam[0].2.length) (Fin fam[0].1) :=
        fun i => castTwoSided fam[i] (hA i) (hB i)
      let H : TwoSidedOneTieInstance (Fin fam[0].2.length) (Fin fam[0].1) :=
        castTwoSided (mkMultiHybridPrefTable a₀ b₀ fam)
          (mkMultiHybridPrefTable_dims a₀ b₀ fam hne).2.symm
          (mkMultiHybridPrefTable_dims a₀ b₀ fam hne).1.symm
      TwoSidedOneTieInstance.IsMultiHybridInstance ⟨0, hne⟩ ⟨a₀, ha₀⟩ ⟨b₀, hb₀Lt⟩ famInst H := by
  have h0get : fam.getD 0 (0, []) = fam[0] := List.getD_eq_getElem fam (0, []) hne
  have hdims := mkMultiHybridPrefTable_dims a₀ b₀ fam hne
  let L0 := fam[0].2.getD a₀ []
  let pred := fun b =>
    fam.any fun q =>
      decide (((q.2.getD a₀ []).findIdx fun y => decide (y = b)) <
        ((q.2.getD a₀ []).findIdx fun y => decide (y = b₀)))
  have hLvalid : (∀ x ∈ L0, x < fam[0].1) ∧ L0.Nodup := by
    dsimp only [L0]
    rw [List.getD_eq_getElem fam[0].2 [] ha₀]
    exact (validPrefTable_eq_true_iff fam[0]).mp (hval ⟨0, hne⟩) _ (List.getElem_mem ha₀)
  have hpred0 : pred b₀ = false := by dsimp only [pred]; simp
  obtain ⟨hndR, hmemR, hidxR⟩ := hybridRow_spec L0 pred b₀ hLvalid.2 hb₀Mem hpred0
  have hHvalid : validPrefTable (mkMultiHybridPrefTable a₀ b₀ fam) = true := by
    rw [validPrefTable_eq_true_iff]
    intro row hrow
    rw [hdims.1]
    dsimp only [mkMultiHybridPrefTable] at hrow
    rw [h0get] at hrow
    simp only [List.mem_map, List.mem_range] at hrow
    obtain ⟨a, ha, rfl⟩ := hrow
    by_cases haa : a = a₀
    · simp only [haa, decide_true, ↓reduceIte]
      exact ⟨fun b hb => hLvalid.1 b ((hmemR b).mp hb), hndR⟩
    · simp only [haa, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [List.getD_eq_getElem fam[0].2 [] ha]
      exact (validPrefTable_eq_true_iff fam[0]).mp (hval ⟨0, hne⟩) _ (List.getElem_mem ha)
  refine ⟨hHvalid, hdims.1, hdims.2, ?_⟩
  rw [TwoSidedOneTieInstance.isMultiHybridInstance_iff]
  refine ⟨?_, ?_, ?_⟩
  · funext ⟨a, b⟩
    dsimp only [castTwoSided]
    simp only [toTwoSided_adj, Fin.val_cast]
    dsimp only [mkMultiHybridPrefTable]
    rw [h0get]
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
    by_cases haa : a.val = a₀
    · simp only [haa, decide_true, ↓reduceIte]
      rw [Bool.eq_iff_iff]
      simp only [List.any_eq_true, decide_eq_true_eq]
      exact ⟨fun ⟨x, hx, hxb⟩ => ⟨x, (hmemR x).mp hx, hxb⟩,
        fun ⟨x, hx, hxb⟩ => ⟨x, (hmemR x).mpr hx, hxb⟩⟩
    · simp [haa]
  · intro a hneA
    have hneV : a.val ≠ a₀ := fun h => hneA (Fin.ext h)
    funext b
    dsimp only [castTwoSided]
    simp only [toTwoSided_rankA, Fin.val_cast]
    dsimp only [mkMultiHybridPrefTable]
    rw [h0get]
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
    simp [hneV]
  · intro b hbAdj
    have hbMem : b.val ∈ L0 := by
      simpa [castTwoSided, toTwoSided_adj, L0, List.any_eq_true, ha₀] using hbAdj
    dsimp only [castTwoSided]
    simp only [toTwoSided_rankA, Fin.val_cast]
    dsimp only [mkMultiHybridPrefTable]
    rw [h0get]
    rw [List.getD_eq_getElem _ _ (by simp [ha₀]), List.getElem_map, List.getElem_range]
    simp only [decide_true, ↓reduceIte]
    rw [hidxR b.val hbMem]
    simp only [pred, findIdx_decide_eq_idxOf, List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨q, hq, hlt⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
      exact ⟨⟨i, hi⟩, hlt⟩
    · rintro ⟨i, hlt⟩
      exact ⟨fam[i], List.getElem_mem i.isLt, hlt⟩

/-- Correctness of `decideRPMTwoSidedMulti` (`thm:multiple-instances`, `main.tex:534`). -/
theorem decideRPMTwoSidedMulti_eq_true_iff (x : RPMTwoSidedMultiInput) :
    decideRPMTwoSidedMulti x = true ↔ x ∈ RPMTwoSidedMultiLanguage := by
  classical
  rcases x with ⟨a₀, fam⟩
  unfold decideRPMTwoSidedMulti
  by_cases hvalB : isValidMultiInput a₀ fam = true
  · simp only [hvalB, ↓reduceIte, Bool.or_eq_true, List.any_eq_true]
    obtain ⟨hne, hval, hA, hB, ha, hmp⟩ := (isValidMultiInput_iff a₀ fam).mp hvalB
    have h0get : fam.getD 0 (0, []) = fam[0] := List.getD_eq_getElem fam (0, []) hne
    rw [h0get]
    let famInst : Fin fam.length →
        TwoSidedOneTieInstance (Fin fam[0].2.length) (Fin fam[0].1) :=
      fun i => castTwoSided fam[i] (hA i) (hB i)
    have hfam0_eq : famInst ⟨0, hne⟩ = toTwoSided fam[0] := by
      ext ⟨a, b⟩ <;> rfl
    have hForbid : solverRunImpl fam[0] (1, a₀, 0) = true ↔
        ∃ M, partnerA M ⟨a₀, ha⟩ = none ∧ (famInst ⟨0, hne⟩).IsPopular M := by
      rw [hfam0_eq]
      have h := solverRunImpl_eq_true_iff fam[0] (hval ⟨0, hne⟩) (1, a₀, 0) (.forbidA ⟨a₀, ha⟩)
        (decodeMode_forbidA ha)
      rw [h, TwoSidedOneTieInstance.hasPopularInMode_iff]
      exact ⟨fun ⟨M, h1, h2⟩ => ⟨M, h2, h1⟩, fun ⟨M, h1, h2⟩ => ⟨M, h2, h1⟩⟩
    have hEdgeBranch :
        (∃ b₀ ∈ fam[0].2.getD a₀ [],
          solverRunImpl (mkMultiHybridPrefTable a₀ b₀ fam) (2, a₀, b₀) = true) ↔
        ∃ b₀ : Fin fam[0].1, (famInst ⟨0, hne⟩).adj (⟨a₀, ha⟩, b₀) = true ∧
          ∃ M, (⟨a₀, ha⟩, b₀) ∈ M ∧ TwoSidedOneTieInstance.IsMultiRobustPopular famInst M := by
      have hvalidA : (∀ x ∈ fam[0].2.getD a₀ [], x < fam[0].1) ∧ (fam[0].2.getD a₀ []).Nodup := by
        rw [List.getD_eq_getElem fam[0].2 [] ha]
        exact (validPrefTable_eq_true_iff fam[0]).mp (hval ⟨0, hne⟩) _ (List.getElem_mem ha)
      constructor
      · rintro ⟨b₀, hb₀Mem, hrun⟩
        have hb₀Lt : b₀ < fam[0].1 := hvalidA.1 b₀ hb₀Mem
        obtain ⟨hH, hBH, hLenH, hIsHyb⟩ :=
          mkMultiHybridPrefTable_spec a₀ b₀ fam hne hval hA hB ha hb₀Mem
        let q := mkMultiHybridPrefTable a₀ b₀ fam
        have haH : a₀ < q.2.length := hLenH.symm ▸ ha
        have hbH : b₀ < q.1 := hBH.symm ▸ hb₀Lt
        have hrun' := (solverRunImpl_eq_true_iff q hH (2, a₀, b₀)
          (.forceEdge ⟨a₀, haH⟩ ⟨b₀, hbH⟩) (decodeMode_forceEdge haH hbH)).mp hrun
        obtain ⟨M, hpopM, heM⟩ := TwoSidedOneTieInstance.hasPopularInMode_iff.mp hrun'
        let eA : Fin q.2.length ≃ Fin fam[0].2.length := finCongr hLenH
        let eB : Fin q.1 ≃ Fin fam[0].1 := finCongr hBH
        let M' : Finset (Fin fam[0].2.length × Fin fam[0].1) := M.image fun e => (eA e.1, eB e.2)
        have hhe : (⟨a₀, ha⟩, ⟨b₀, hb₀Lt⟩) ∈ M' :=
          Finset.mem_image.mpr ⟨(⟨a₀, haH⟩, ⟨b₀, hbH⟩), heM, rfl⟩
        let Hcast : TwoSidedOneTieInstance (Fin fam[0].2.length) (Fin fam[0].1) :=
          castTwoSided q (mkMultiHybridPrefTable_dims a₀ b₀ fam hne).2.symm
            (mkMultiHybridPrefTable_dims a₀ b₀ fam hne).1.symm
        have hpopM' : Hcast.IsPopular M' := isPopular_map_equiv eA eB
          (fun a b => by simp only [Hcast, castTwoSided, eA, eB, finCongr_apply, Fin.cast_cast,
            Fin.cast_refl, id_eq])
          (fun a b => by simp only [Hcast, castTwoSided, eA, eB, finCongr_apply, Fin.cast_cast,
            Fin.cast_refl, id_eq]) hpopM
        exact ⟨⟨b₀, hb₀Lt⟩,
          by simpa [famInst, castTwoSided, toTwoSided_adj, List.any_eq_true, ha] using hb₀Mem,
          M', hhe, TwoSidedOneTieInstance.multiHybrid_popular_implies_robust hmp hIsHyb hhe hpopM'⟩
      · rintro ⟨b₀, hb₀Adj, M', hhe, hrob⟩
        have hb₀Mem : b₀.val ∈ fam[0].2.getD a₀ [] := by
          simpa [famInst, castTwoSided, toTwoSided_adj, List.any_eq_true, ha] using hb₀Adj
        refine ⟨b₀.val, hb₀Mem, ?_⟩
        obtain ⟨hH, hBH, hLenH, hIsHyb⟩ :=
          mkMultiHybridPrefTable_spec a₀ b₀.val fam hne hval hA hB ha hb₀Mem
        let q := mkMultiHybridPrefTable a₀ b₀.val fam
        have haH : a₀ < q.2.length := hLenH.symm ▸ ha
        have hbH : b₀.val < q.1 := hBH.symm ▸ b₀.isLt
        let Hcast : TwoSidedOneTieInstance (Fin fam[0].2.length) (Fin fam[0].1) :=
          castTwoSided q (mkMultiHybridPrefTable_dims a₀ b₀.val fam hne).2.symm
            (mkMultiHybridPrefTable_dims a₀ b₀.val fam hne).1.symm
        have hpopHcast : Hcast.IsPopular M' :=
          TwoSidedOneTieInstance.multiRobust_implies_hybrid_popular hmp hIsHyb hhe hrob
        let eA : Fin fam[0].2.length ≃ Fin q.2.length := finCongr hLenH.symm
        let eB : Fin fam[0].1 ≃ Fin q.1 := finCongr hBH.symm
        let M : Finset (Fin q.2.length × Fin q.1) := M'.image fun e => (eA e.1, eB e.2)
        have heM : (⟨a₀, haH⟩, ⟨b₀.val, hbH⟩) ∈ M :=
          Finset.mem_image.mpr ⟨(⟨a₀, ha⟩, b₀), hhe, rfl⟩
        have hpopM : (toTwoSided q).IsPopular M := isPopular_map_equiv eA eB
          (fun a b => by simp only [Hcast, castTwoSided, eA, eB, finCongr_apply])
          (fun a b => by simp only [Hcast, castTwoSided, eA, eB, finCongr_apply]) hpopHcast
        exact (solverRunImpl_eq_true_iff q hH (2, a₀, b₀.val)
          (.forceEdge ⟨a₀, haH⟩ ⟨b₀.val, hbH⟩) (decodeMode_forceEdge haH hbH)).mpr
          (TwoSidedOneTieInstance.hasPopularInMode_iff.mpr ⟨M, hpopM, heM⟩)
    rw [hForbid, hEdgeBranch]
    constructor
    · rintro (⟨M, hunm, hpop0⟩ | ⟨b₀, _, M, _, hrob⟩)
      · exact ⟨hne, hval, hA, hB, ha, hmp, M,
          (TwoSidedOneTieInstance.multiUnmatched_robust_iff hmp hunm).mpr hpop0⟩
      · exact ⟨hne, hval, hA, hB, ha, hmp, M, hrob⟩
    · rintro ⟨_, _, _, _, _, _, M, hrob⟩
      have hpop0 := (TwoSidedOneTieInstance.isMultiRobustPopular_iff.mp hrob) ⟨0, hne⟩
      have hM0 := ((famInst ⟨0, hne⟩).isPopular_iff.mp hpop0).1
      cases hMa₀ : partnerA M ⟨a₀, ha⟩ with
      | none => exact Or.inl ⟨M, hMa₀, hpop0⟩
      | some b₀ =>
        have hhe : (⟨a₀, ha⟩, b₀) ∈ M := (partnerA_eq_some_iff hM0).mp hMa₀
        exact Or.inr ⟨b₀, hM0.1 _ hhe, M, hhe, hrob⟩
  · simp only [hvalB, ↓reduceIte, Bool.false_eq_true, false_iff]
    rintro ⟨hne, hval, hA, hB, ha, hmp, _⟩
    exact hvalB ((isValidMultiInput_iff a₀ fam).mpr ⟨hne, hval, hA, hB, ha, hmp⟩)

/-- **Theorem `thm:multiple-instances` (`main.tex:534`)**:
multi-instance single-agent `\RPMTwoSd` belongs to `Cslib.Complexity.P encRPMTwoSidedMulti`. -/
theorem rpmTwoSided_multipleInstances_mem_P :
    RPMTwoSidedMultiLanguage ∈ P encRPMTwoSidedMulti :=
  ⟨decideRPMTwoSidedMulti, computableInPolyTime_decideRPMTwoSidedMulti,
    fun x => (decideRPMTwoSidedMulti_eq_true_iff x).symm⟩

end Papers.arxiv_2510_25209
