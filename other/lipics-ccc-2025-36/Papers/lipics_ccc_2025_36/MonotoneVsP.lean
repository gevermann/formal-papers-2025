/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanna F. de Rezende and Marc Vinyals,
   "Lifting with Colourful Sunflowers", lipics-ccc-2025-36, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2025.36. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

import CslibFrontier.Computability.Complexity.Classes.P
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import PaperLib.Computability.Circuit.TardosSeparator
import Papers.lipics_ccc_2025_36.Defs
import Papers.lipics_ccc_2025_36.Expanders
import Papers.lipics_ccc_2025_36.Lifting
import Papers.lipics_ccc_2025_36.OnlineMatching
import Papers.lipics_ccc_2025_36.Reductions

import CslibFrontier.Computability.Complexity.Problems.Clique
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.RotationMap.Family
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.RotationMap.Walk
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lifting with Colourful Sunflowers — Monotone vs. Non-Monotone Separation (Theorem 10)

Formalizes Theorem 10 from *Lifting with Colourful Sunflowers* by Susanna F. de Rezende and Marc
Vinyals (LIPIcs CCC 2025, `doi:10.4230/LIPIcs.CCC.2025.36`), proving the existence of a uniform
monotone language `L ∈ Cslib.Complexity.P encBits` whose monotone real circuits (and `Cslib`
monotone Boolean circuits) on every large input length `N` require size at least
`exp(Ω((N / log² N) ^ (1 / 3)))` (and hence `exp(Ω(N ^ (1 / 3 - ε)))` for every `ε > 0`).

All results in this module, including the Tardos (1988) monotone polynomial-time clique-colouring
separator (`PaperLib.Circuit.tardos_monotone_clique_coloring_in_P`), are proved unconditionally
under standard Lean axioms.

## Main results

* `Papers.lipics_ccc_2025_36.theorem_10_monotone_vs_P`: Theorem 10 — uniform monotone language in
  `P` with `exp(Ω((N / log² N)^(1/3)))` monotone real circuit and monotone Boolean circuit lower
  bounds on all sufficiently large input lengths `N`.
* `Papers.lipics_ccc_2025_36.theorem_10_monotone_vs_P_eps`: `exp(Ω(N ^ (1 / 3 - ε)))` form for
  every `ε > 0`.
-/

namespace Papers.lipics_ccc_2025_36

open Cslib.BitString.Graph Cslib.Circuits Cslib.Communication Cslib.Complexity Cslib.RotationMap
open Turing.MultiTapeTM

/-! ### 1. Polynomial-Time Construction of the Restricted Expander Clique-Colouring Graph -/

private noncomputable def allExpLabels : List ExplicitExpanderLabel :=
  (Finset.univ : Finset ExplicitExpanderLabel).toList

private lemma mem_allExpLabels (ℓ : ExplicitExpanderLabel) : ℓ ∈ allExpLabels :=
  Finset.mem_toList.mpr (Finset.mem_univ ℓ)

private noncomputable def explicitStepNat (k p : ℕ) (ℓ : ExplicitExpanderLabel) : ℕ :=
  let v := (powRotWithInput arithmeticExpanderRotate explicitExpanderPower (k, p, ℓ)).1
  if decide (v < k - 1) then v else 0

private lemma explicitStepNat_eq {k : ℕ} (hk : 2 ≤ k) (p : Fin k) (ℓ : ExplicitExpanderLabel) :
    explicitStepNat k p.val ℓ =
      ((explicitBipartiteExpander k hk).nbr p (Fintype.equivFin ExplicitExpanderLabel ℓ)).val := by
  have hrot : ∀ (v : Fin k) (d : AffinePlaneFamilyLabel (ZMod 257) 257),
      arithmeticExpanderRotate (k, v.val, d) =
        (((arithmeticExpander k).rot (v, d)).1.val, ((arithmeticExpander k).rot (v, d)).2) :=
    fun v d ↦ arithmeticExpanderRotate_eq k v d
  have hpow := powRotWithInput_eq arithmeticExpanderRotate k (arithmeticExpander k) Fin.val hrot
    explicitExpanderPower p ℓ
  rw [explicitBipartiteExpander_nbr_val hk p ℓ]
  simp only [explicitStepNat, hpow]
  by_cases hlt : (((arithmeticExpander k).pow explicitExpanderPower).rot (p, ℓ)).1.val < k - 1 <;>
    simp [hlt]

private noncomputable def shareNbrBool (k p₁ p₂ : ℕ) : Bool :=
  allExpLabels.any fun ℓ₁ ↦ allExpLabels.any fun ℓ₂ ↦
    explicitStepNat k p₁ ℓ₁ == explicitStepNat k p₂ ℓ₂

private lemma shareNbrBool_eq_true_iff {k : ℕ} (hk : 2 ≤ k) (p₁ p₂ : Fin k) :
    shareNbrBool k p₁.val p₂.val = true ↔
      ∃ i j : Fin explicitExpanderDeg,
        (explicitBipartiteExpander k hk).nbr p₁ i =
          (explicitBipartiteExpander k hk).nbr p₂ j := by
  simp only [shareNbrBool, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨ℓ₁, _, ℓ₂, _, hEq⟩
    rw [explicitStepNat_eq hk p₁ ℓ₁, explicitStepNat_eq hk p₂ ℓ₂] at hEq
    exact ⟨Fintype.equivFin _ ℓ₁, Fintype.equivFin _ ℓ₂, Fin.ext hEq⟩
  · rintro ⟨i, j, hEq⟩
    let eL : ExplicitExpanderLabel ≃ Fin explicitExpanderDeg :=
      Fintype.equivFin ExplicitExpanderLabel
    refine ⟨eL.symm i, mem_allExpLabels _, eL.symm j, mem_allExpLabels _, ?_⟩
    rw [explicitStepNat_eq hk p₁ (eL.symm i), explicitStepNat_eq hk p₂ (eL.symm j)]
    have hi : Fintype.equivFin ExplicitExpanderLabel (eL.symm i) = i := eL.apply_symm_apply i
    have hj : Fintype.equivFin ExplicitExpanderLabel (eL.symm j) = j := eL.apply_symm_apply j
    change ((explicitBipartiteExpander k hk).nbr p₁
        (Fintype.equivFin ExplicitExpanderLabel (eL.symm i))).val =
      ((explicitBipartiteExpander k hk).nbr p₂
        (Fintype.equivFin ExplicitExpanderLabel (eL.symm j))).val
    rw [hi, hj]
    exact congrArg Fin.val hEq

private noncomputable def activePairs (k m : ℕ) : List (ℕ × ℕ) :=
  (List.range k).flatMap fun p₁ ↦
    ((List.range k).filter fun p₂ ↦ decide (p₁ < p₂) && shareNbrBool k p₁ p₂).flatMap fun p₂ ↦
      (List.range m).flatMap fun s₁ ↦
        (List.range m).map fun s₂ ↦ (s₁ * k + p₁, s₂ * k + p₂)

private noncomputable def fixedPairsB (k m : ℕ) : List (ℕ × ℕ) :=
  (List.range k).flatMap fun p₁ ↦
    ((List.range k).filter fun p₂ ↦ decide (p₁ < p₂) && !shareNbrBool k p₁ p₂).flatMap fun p₂ ↦
      (List.range m).flatMap fun s₁ ↦
        (List.range m).map fun s₂ ↦ (s₁ * k + p₁, s₂ * k + p₂)

private noncomputable def activeEdgesOfWord (w : List Bool) (k m : ℕ) : List (ℕ × ℕ) :=
  ((activePairs k m).zipIdx.filter fun e ↦ w.getD e.2 false).map Prod.fst

private noncomputable def mParam (C_m k : ℕ) : ℕ :=
  C_m * k * (encNat k).length

private noncomputable def edgeBudget (C_m k : ℕ) : ℕ :=
  2 * explicitExpanderDeg ^ 2 * (mParam C_m k) ^ 2 * k

private noncomputable def validK (C_m K_min N k : ℕ) : Bool :=
  decide (K_min ≤ k) && decide (edgeBudget C_m k ≤ N)

private noncomputable def chooseK (C_m K_min N : ℕ) : ℕ :=
  (((List.range (N + 1)).filter (validK C_m K_min N)).reverse).headD 0

private noncomputable def buildRestrictedGraph (C_m K_min : ℕ) (w : List Bool) :
    Cslib.Complexity.Graph :=
  let k := chooseK C_m K_min w.length
  let m := mParam C_m k
  { vertices := List.range (m * k)
    edges := activeEdgesOfWord w k m ++ fixedPairsB k m }

private noncomputable def buildCliqueInst (C_m K_min : ℕ) (w : List Bool) :
    Cslib.Complexity.CliqueInstance :=
  { graph := buildRestrictedGraph C_m K_min w
    m := chooseK C_m K_min w.length }

/-! ### 2. Polynomial-Time Certificates for `buildCliqueInst` -/

private lemma polytime_congr_fun {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → β} (h : ComputableInPolyTime f encA encB) (heq : ∀ x, f x = g x) :
    ComputableInPolyTime g encA encB := by
  have : f = g := funext heq
  exact this ▸ h

private lemma polytime_explicitStepNat (ℓ : ExplicitExpanderLabel) :
    ComputableInPolyTime (fun q : ℕ × ℕ ↦ explicitStepNat q.1 q.2 ℓ)
      (encPair encUnary encUnary) encUnary := by
  let encL := encFinite (AffinePlaneFamilyLabel (ZMod 257) 257)
  have hrot := polytime_arithmeticExpanderRotate encL
  have hpow := ComputableInPolyTime.rotationMap_powRotWithInput hrot explicitExpanderPower
  have hk := ComputableInPolyTime.fst encUnary encUnary
  have hp := ComputableInPolyTime.snd encUnary encUnary
  have hval : ComputableInPolyTime
      (fun q : ℕ × ℕ ↦
        (powRotWithInput arithmeticExpanderRotate explicitExpanderPower (q.1, q.2, ℓ)).1)
      (encPair encUnary encUnary) encUnary :=
    (hpow.comp (hk.prod (hp.prod (ComputableInPolyTime.const (encOut := encPi encL) ℓ)))).fst'
  have hk1 : ComputableInPolyTime (fun q : ℕ × ℕ ↦ q.1 - 1)
      (encPair encUnary encUnary) encUnary :=
    ComputableInPolyTime.unary_sub' hk (ComputableInPolyTime.const 1)
  have hcond := ComputableInPolyTime.unary_lt' hval hk1
  exact hcond.ite' hval (ComputableInPolyTime.const 0)

private lemma polytime_shareNbrBool :
    ComputableInPolyTime (fun t : ℕ × (ℕ × ℕ) ↦ shareNbrBool t.1 t.2.1 t.2.2)
      (encPair encUnary (encPair encUnary encUnary)) encBool := by
  have hk := ComputableInPolyTime.fst encUnary (encPair encUnary encUnary)
  have hp1 := (ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).fst'
  have hp2 := (ComputableInPolyTime.snd encUnary (encPair encUnary encUnary)).snd'
  refine ComputableInPolyTime.anyConst allExpLabels fun ℓ₁ _ ↦ ?_
  refine ComputableInPolyTime.anyConst allExpLabels fun ℓ₂ _ ↦ ?_
  exact ComputableInPolyTime.unary_beq
    ((polytime_explicitStepNat ℓ₁).comp (hk.prod hp1))
    ((polytime_explicitStepNat ℓ₂).comp (hk.prod hp2))

private lemma polytime_activePairs :
    ComputableInPolyTime (fun q : ℕ × ℕ ↦ activePairs q.1 q.2)
      (encPair encUnary encUnary) (encList (encPair encUnary encUnary)) := by
  let encKM := encPair encUnary encUnary
  have hk0 := ComputableInPolyTime.fst encUnary encUnary
  refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.unary_range' hk0) ?_
  -- Input: `((k, m), p₁)`
  have hkm1 := ComputableInPolyTime.fst encKM encUnary
  have hk1 := hkm1.fst'
  have hp1 := ComputableInPolyTime.snd encKM encUnary
  have hfilt : ComputableInPolyTime
      (fun a : (ℕ × ℕ) × ℕ ↦
        (List.range a.1.1).filter fun p₂ ↦ decide (a.2 < p₂) && shareNbrBool a.1.1 a.2 p₂)
      (encPair encKM encUnary) (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.unary_range' hk1) ?_
    -- Input: `(((k, m), p₁), p₂)`
    have houter := ComputableInPolyTime.fst (encPair encKM encUnary) encUnary
    have hp2 := ComputableInPolyTime.snd (encPair encKM encUnary) encUnary
    have hlt := ComputableInPolyTime.unary_lt' houter.snd' hp2
    have hsh := polytime_shareNbrBool.comp
      (houter.fst'.fst'.prod (houter.snd'.prod hp2))
    exact ComputableInPolyTime.bool_and.comp (hlt.prod hsh)
  refine ComputableInPolyTime.flatMapWithInput hfilt ?_
  -- Input: `(((k, m), p₁), p₂)`
  have houter2 := ComputableInPolyTime.fst (encPair encKM encUnary) encUnary
  have hm2 := houter2.fst'.snd'
  refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.unary_range' hm2) ?_
  -- Input: `((((k, m), p₁), p₂), s₁)`
  have houter3 := ComputableInPolyTime.fst (encPair (encPair encKM encUnary) encUnary) encUnary
  have hm3 := houter3.fst'.fst'.snd'
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.unary_range' hm3) ?_
  -- Input: `(((((k, m), p₁), p₂), s₁), s₂)`
  let enc4 := encPair (encPair (encPair encKM encUnary) encUnary) encUnary
  have hall := ComputableInPolyTime.fst enc4 encUnary
  have hs2 := ComputableInPolyTime.snd enc4 encUnary
  have hs1 := hall.snd'
  have hp2 := hall.fst'.snd'
  have hp1' := hall.fst'.fst'.snd'
  have hk' := hall.fst'.fst'.fst'.fst'
  exact (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hs1 hk') hp1').prod
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hs2 hk') hp2)

private lemma polytime_fixedPairsB :
    ComputableInPolyTime (fun q : ℕ × ℕ ↦ fixedPairsB q.1 q.2)
      (encPair encUnary encUnary) (encList (encPair encUnary encUnary)) := by
  let encKM := encPair encUnary encUnary
  have hk0 := ComputableInPolyTime.fst encUnary encUnary
  refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.unary_range' hk0) ?_
  have hkm1 := ComputableInPolyTime.fst encKM encUnary
  have hk1 := hkm1.fst'
  have hfilt : ComputableInPolyTime
      (fun a : (ℕ × ℕ) × ℕ ↦
        (List.range a.1.1).filter fun p₂ ↦ decide (a.2 < p₂) && !shareNbrBool a.1.1 a.2 p₂)
      (encPair encKM encUnary) (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.unary_range' hk1) ?_
    have houter := ComputableInPolyTime.fst (encPair encKM encUnary) encUnary
    have hp2 := ComputableInPolyTime.snd (encPair encKM encUnary) encUnary
    have hlt := ComputableInPolyTime.unary_lt' houter.snd' hp2
    have hsh := ComputableInPolyTime.bool_not.comp
      (polytime_shareNbrBool.comp (houter.fst'.fst'.prod (houter.snd'.prod hp2)))
    exact ComputableInPolyTime.bool_and.comp (hlt.prod hsh)
  refine ComputableInPolyTime.flatMapWithInput hfilt ?_
  have houter2 := ComputableInPolyTime.fst (encPair encKM encUnary) encUnary
  have hm2 := houter2.fst'.snd'
  refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.unary_range' hm2) ?_
  have houter3 := ComputableInPolyTime.fst (encPair (encPair encKM encUnary) encUnary) encUnary
  have hm3 := houter3.fst'.fst'.snd'
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.unary_range' hm3) ?_
  have hall := ComputableInPolyTime.fst
    (encPair (encPair (encPair encKM encUnary) encUnary) encUnary) encUnary
  have hs2 := ComputableInPolyTime.snd
    (encPair (encPair (encPair encKM encUnary) encUnary) encUnary) encUnary
  have hs1 := hall.snd'
  have hp2 := hall.fst'.snd'
  have hp1' := hall.fst'.fst'.snd'
  have hk' := hall.fst'.fst'.fst'.fst'
  exact (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hs1 hk') hp1').prod
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' hs2 hk') hp2)

private lemma polytime_mParam (C_m : ℕ) :
    ComputableInPolyTime (mParam C_m) encUnary encUnary := by
  have hk : ComputableInPolyTime (fun k : ℕ ↦ k) encUnary encUnary :=
    ComputableInPolyTime.of_eq fun _ ↦ rfl
  have hlen : ComputableInPolyTime (fun k : ℕ ↦ (encNat k).length) encUnary encUnary :=
    (ComputableInPolyTime.encoding_length encNat).comp ComputableInPolyTime.unary_to_binary
  exact ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const C_m) hk) hlen

private lemma polytime_edgeBudget (C_m : ℕ) :
    ComputableInPolyTime (edgeBudget C_m) encUnary encUnary := by
  have hk : ComputableInPolyTime (fun k : ℕ ↦ k) encUnary encUnary :=
    ComputableInPolyTime.of_eq fun _ ↦ rfl
  have hm := polytime_mParam C_m
  have hm2 := (ComputableInPolyTime.unary_pow 2).comp hm
  exact ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.const (2 * explicitExpanderDeg ^ 2)) hm2) hk

private lemma polytime_chooseK (C_m K_min : ℕ) :
    ComputableInPolyTime (fun w : List Bool ↦ chooseK C_m K_min w.length) encBits encUnary := by
  have hN : ComputableInPolyTime (fun w : List Bool ↦ w.length) encBits encUnary :=
    ComputableInPolyTime.length_bits
  have hN1 : ComputableInPolyTime (fun w : List Bool ↦ w.length + 1) encBits encUnary :=
    ComputableInPolyTime.unary_succ.comp hN
  have hfilt : ComputableInPolyTime
      (fun w : List Bool ↦ (List.range (w.length + 1)).filter (validK C_m K_min w.length))
      encBits (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.unary_range' hN1) ?_
    have hw := ComputableInPolyTime.fst encBits encUnary
    have hk := ComputableInPolyTime.snd encBits encUnary
    have h1 := ComputableInPolyTime.unary_le' (ComputableInPolyTime.const K_min) hk
    have h2 := ComputableInPolyTime.unary_le' ((polytime_edgeBudget C_m).comp hk) (hN.comp hw)
    exact ComputableInPolyTime.bool_and.comp (h1.prod h2)
  have hrev := ComputableInPolyTime.listReverseWithInput hfilt
  exact ComputableInPolyTime.listHeadDWithInput hrev (ComputableInPolyTime.const 0)

private lemma polytime_activeEdgesOfWord (C_m K_min : ℕ) :
    ComputableInPolyTime
      (fun w : List Bool ↦
        activeEdgesOfWord w (chooseK C_m K_min w.length) (mParam C_m (chooseK C_m K_min w.length)))
      encBits (encList (encPair encUnary encUnary)) := by
  have hk := polytime_chooseK C_m K_min
  have hm : ComputableInPolyTime (fun w : List Bool ↦ mParam C_m (chooseK C_m K_min w.length))
      encBits encUnary :=
    polytime_congr_fun ((polytime_mParam C_m).comp hk) fun _ ↦ rfl
  have hap : ComputableInPolyTime
      (fun w : List Bool ↦ activePairs (chooseK C_m K_min w.length)
        (mParam C_m (chooseK C_m K_min w.length)))
      encBits (encList (encPair encUnary encUnary)) :=
    polytime_congr_fun (polytime_activePairs.comp (hk.prod hm)) fun _ ↦ rfl
  have hzip : ComputableInPolyTime
      (fun w : List Bool ↦
        (activePairs (chooseK C_m K_min w.length) (mParam C_m (chooseK C_m K_min w.length))).zipIdx)
      encBits (encList (encPair (encPair encUnary encUnary) encUnary)) :=
    polytime_congr_fun ((ComputableInPolyTime.zipIdx (encPair encUnary encUnary)).comp hap)
      fun _ ↦ rfl
  have hfiltA : ComputableInPolyTime
      (fun w : List Bool ↦
        (activePairs (chooseK C_m K_min w.length)
          (mParam C_m (chooseK C_m K_min w.length))).zipIdx.filter
          fun e ↦ w.getD e.2 false)
      encBits (encList (encPair (encPair encUnary encUnary) encUnary)) := by
    refine ComputableInPolyTime.filterWithInput hzip ?_
    let encE := encPair (encPair encUnary encUnary) encUnary
    have hw := ComputableInPolyTime.fst encBits encE
    have hidx := (ComputableInPolyTime.snd encBits encE).snd'
    exact ComputableInPolyTime.bitsGetDWithInput hw hidx false
  refine polytime_congr_fun
    ((ComputableInPolyTime.map
      (ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary)).comp hfiltA)
    fun _ ↦ rfl

private lemma polytime_buildCliqueInst (C_m K_min : ℕ) :
    ComputableInPolyTime (buildCliqueInst C_m K_min) encBits encCliqueInstance := by
  have hk := polytime_chooseK C_m K_min
  have hm : ComputableInPolyTime (fun w : List Bool ↦ mParam C_m (chooseK C_m K_min w.length))
      encBits encUnary :=
    polytime_congr_fun ((polytime_mParam C_m).comp hk) fun _ ↦ rfl
  have hmk := ComputableInPolyTime.unary_mul' hm hk
  have hverts_u := ComputableInPolyTime.unary_range' hmk
  have hverts : ComputableInPolyTime
      (fun w : List Bool ↦
        List.range (mParam C_m (chooseK C_m K_min w.length) * chooseK C_m K_min w.length))
      encBits (encList encNat) :=
    polytime_congr_fun
      ((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp hverts_u)
      fun _ ↦ List.map_id' _
  have hedgesA := polytime_activeEdgesOfWord C_m K_min
  have hedgesB : ComputableInPolyTime
      (fun w : List Bool ↦
        fixedPairsB (chooseK C_m K_min w.length) (mParam C_m (chooseK C_m K_min w.length)))
      encBits (encList (encPair encUnary encUnary)) :=
    polytime_congr_fun (polytime_fixedPairsB.comp (hk.prod hm)) fun _ ↦ rfl
  have hedges_u := ComputableInPolyTime.listAppend' hedgesA hedgesB
  have hpair_bin : ComputableInPolyTime (fun p : ℕ × ℕ ↦ p)
      (encPair encUnary encUnary) (encPair encNat encNat) :=
    (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.fst encUnary encUnary)).prod
      (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encUnary encUnary))
  have hedges : ComputableInPolyTime
      (fun w : List Bool ↦
        activeEdgesOfWord w (chooseK C_m K_min w.length)
          (mParam C_m (chooseK C_m K_min w.length)) ++
        fixedPairsB (chooseK C_m K_min w.length) (mParam C_m (chooseK C_m K_min w.length)))
      encBits (encList (encPair encNat encNat)) :=
    polytime_congr_fun ((ComputableInPolyTime.map hpair_bin).comp hedges_u)
      fun _ ↦ List.map_id' _
  have hgraph : ComputableInPolyTime (buildRestrictedGraph C_m K_min) encBits encGraph :=
    polytime_congr_fun (encGraph_mk_polyTime hverts hedges) fun _ ↦ rfl
  have hk_bin :
      ComputableInPolyTime (fun w : List Bool ↦ chooseK C_m K_min w.length) encBits encNat :=
    polytime_congr_fun (ComputableInPolyTime.unary_to_binary.comp hk) fun _ ↦ rfl
  exact polytime_congr_fun (encCliqueInstance_mk_polyTime hgraph hk_bin) fun _ ↦ rfl

/-! ### 3. Structural Properties of `activePairs`, `fixedPairsB`, and `chooseK` -/

private lemma mem_activePairs_iff {k m u v : ℕ} :
    (u, v) ∈ activePairs k m ↔
      ∃ p₁ p₂ s₁ s₂ : ℕ, p₁ < k ∧ p₂ < k ∧ p₁ < p₂ ∧ shareNbrBool k p₁ p₂ = true ∧
        s₁ < m ∧ s₂ < m ∧ u = s₁ * k + p₁ ∧ v = s₂ * k + p₂ := by
  simp only [activePairs, List.mem_flatMap, List.mem_range, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨p₁, hp1, p₂, ⟨hp2, hlt, hsh⟩, s₁, hs1, s₂, hs2, h1, h2⟩
    exact ⟨p₁, p₂, s₁, s₂, hp1, hp2, hlt, hsh, hs1, hs2, h1.symm, h2.symm⟩
  · rintro ⟨p₁, p₂, s₁, s₂, hp1, hp2, hlt, hsh, hs1, hs2, rfl, rfl⟩
    exact ⟨p₁, hp1, p₂, ⟨hp2, hlt, hsh⟩, s₁, hs1, s₂, hs2, rfl, rfl⟩

private lemma mem_fixedPairsB_iff {k m u v : ℕ} :
    (u, v) ∈ fixedPairsB k m ↔
      ∃ p₁ p₂ s₁ s₂ : ℕ, p₁ < k ∧ p₂ < k ∧ p₁ < p₂ ∧ shareNbrBool k p₁ p₂ = false ∧
        s₁ < m ∧ s₂ < m ∧ u = s₁ * k + p₁ ∧ v = s₂ * k + p₂ := by
  simp only [fixedPairsB, List.mem_flatMap, List.mem_range, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨p₁, hp1, p₂, ⟨hp2, hlt, hsh⟩, s₁, hs1, s₂, hs2, h1, h2⟩
    exact ⟨p₁, p₂, s₁, s₂, hp1, hp2, hlt, hsh, hs1, hs2, h1.symm, h2.symm⟩
  · rintro ⟨p₁, p₂, s₁, s₂, hp1, hp2, hlt, hsh, hs1, hs2, rfl, rfl⟩
    exact ⟨p₁, hp1, p₂, ⟨hp2, hlt, hsh⟩, s₁, hs1, s₂, hs2, rfl, rfl⟩

private lemma length_activePairs_le {k m : ℕ} (hk : 2 ≤ k) :
    (activePairs k m).length ≤ 2 * explicitExpanderDeg ^ 2 * m ^ 2 * k := by
  classical
  have hspec := (explicitBipartiteExpander_spec hk).2
  have hflat : ∀ (L : List ℕ),
      (L.flatMap fun p₁ ↦
        ((List.range k).filter fun p₂ ↦ decide (p₁ < p₂) && shareNbrBool k p₁ p₂).flatMap
          fun p₂ ↦ (List.range m).flatMap fun s₁ ↦
            (List.range m).map fun s₂ ↦ (s₁ * k + p₁, s₂ * k + p₂)).length =
      (L.map fun p₁ ↦
        ((List.range k).filter fun p₂ ↦ decide (p₁ < p₂) && shareNbrBool k p₁ p₂).length *
          (m * m)).sum := by
    intro L
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, ih]
      congr 1
      have hinner : ∀ (L₂ : List ℕ),
          (L₂.flatMap fun p₂ ↦ (List.range m).flatMap fun s₁ ↦
            (List.range m).map fun s₂ ↦ (s₁ * k + a, s₂ * k + p₂)).length =
          L₂.length * (m * m) := by
        intro L₂
        induction L₂ with
        | nil => simp
        | cons b t2 ih2 =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons, ih2]
          have hm2 : ((List.range m).flatMap fun s₁ ↦
              (List.range m).map fun s₂ ↦ (s₁ * k + a, s₂ * k + b)).length = m * m := by
            have hgen : ∀ (L₁ : List ℕ),
                (L₁.flatMap fun s₁ ↦
                  (List.range m).map fun s₂ ↦ (s₁ * k + a, s₂ * k + b)).length =
                L₁.length * m := by
              intro L₁
              induction L₁ with
              | nil => simp
              | cons c t1 ih1 =>
                simp only [List.flatMap_cons, List.length_append, List.length_map,
                  List.length_range, List.length_cons, ih1]
                ring
            have h := hgen (List.range m)
            rwa [List.length_range] at h
          rw [hm2]; ring
      exact hinner _
  have hsum_range : ∀ (n : ℕ) (f : ℕ → ℕ),
      ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
    intro n f
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
      simp
  have hlen_eq : (activePairs k m).length =
      ∑ p₁ ∈ Finset.range k,
        ((List.range k).filter fun p₂ ↦ decide (p₁ < p₂) && shareNbrBool k p₁ p₂).length *
          (m * m) := by
    rw [activePairs, hflat, hsum_range]
  rw [hlen_eq]
  -- Bound each `p₁ < k` term by `2 * D₀² * m²`.
  have hterm_le : ∀ p₁ ∈ Finset.range k,
      ((List.range k).filter fun p₂ ↦ decide (p₁ < p₂) && shareNbrBool k p₁ p₂).length ≤
        2 * explicitExpanderDeg ^ 2 := by
    intro p₁ hp1_mem
    have hp1 : p₁ < k := Finset.mem_range.mp hp1_mem
    let Lf := (List.range k).filter fun p₂ ↦ decide (p₁ < p₂) && shareNbrBool k p₁ p₂
    have hnodup : Lf.Nodup := List.nodup_range.filter _
    let S : Finset (Fin k) := Finset.univ.filter fun p₂ : Fin k ↦
      shareNbrBool k p₁ p₂.val = true
    have hLf_le : Lf.length ≤ S.card := by
      rw [← List.toFinset_card_of_nodup hnodup]
      have hinj : ∀ a ∈ Lf.toFinset, a < k := fun a ha ↦
        List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp ha)).1
      let emb : ℕ → Fin k := fun a ↦ if h : a < k then ⟨a, h⟩ else ⟨0, by omega⟩
      have hcard_img : (Lf.toFinset.image emb).card = Lf.toFinset.card := by
        refine Finset.card_image_of_injOn fun a ha b hb hEq ↦ ?_
        have ha' := hinj a ha
        have hb' := hinj b hb
        simp only [emb, ha', hb', ↓reduceDIte, Fin.mk.injEq] at hEq
        exact hEq
      rw [← hcard_img]
      refine Finset.card_le_card fun p₂ hp₂ ↦ ?_
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp₂
      have ha' := hinj a ha
      have hsh := (Bool.and_eq_true_iff.mp (List.mem_filter.mp (List.mem_toFinset.mp ha)).2).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [emb, ha'] using hsh⟩
    have hS_sub : S ⊆ (Finset.univ : Finset (Fin explicitExpanderDeg)).biUnion fun i ↦
        Finset.univ.filter fun p₂ : Fin k ↦
          ∃ j : Fin explicitExpanderDeg,
            (explicitBipartiteExpander k hk).nbr p₂ j =
              (explicitBipartiteExpander k hk).nbr ⟨p₁, hp1⟩ i := by
      intro p₂ hp₂
      have hsh := (Finset.mem_filter.mp hp₂).2
      obtain ⟨i, j, hEq⟩ := (shareNbrBool_eq_true_iff hk ⟨p₁, hp1⟩ p₂).mp hsh
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, hEq.symm⟩⟩⟩
    calc Lf.length ≤ S.card := hLf_le
      _ ≤ ((Finset.univ : Finset (Fin explicitExpanderDeg)).biUnion fun i ↦
            Finset.univ.filter fun p₂ : Fin k ↦
              ∃ j : Fin explicitExpanderDeg,
                (explicitBipartiteExpander k hk).nbr p₂ j =
                  (explicitBipartiteExpander k hk).nbr ⟨p₁, hp1⟩ i).card :=
          Finset.card_le_card hS_sub
      _ ≤ ∑ i : Fin explicitExpanderDeg,
            (Finset.univ.filter fun p₂ : Fin k ↦
              ∃ j : Fin explicitExpanderDeg,
                (explicitBipartiteExpander k hk).nbr p₂ j =
                  (explicitBipartiteExpander k hk).nbr ⟨p₁, hp1⟩ i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin explicitExpanderDeg, (2 * explicitExpanderDeg) :=
          Finset.sum_le_sum fun i _ ↦ hspec ((explicitBipartiteExpander k hk).nbr ⟨p₁, hp1⟩ i)
      _ = 2 * explicitExpanderDeg ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring
  calc ∑ p₁ ∈ Finset.range k,
          ((List.range k).filter fun p₂ ↦ decide (p₁ < p₂) && shareNbrBool k p₁ p₂).length *
            (m * m)
      ≤ ∑ _p₁ ∈ Finset.range k, (2 * explicitExpanderDeg ^ 2) * (m * m) :=
        Finset.sum_le_sum fun p₁ hp1 ↦ Nat.mul_le_mul_right _ (hterm_le p₁ hp1)
    _ = 2 * explicitExpanderDeg ^ 2 * m ^ 2 * k := by
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
        ring

private lemma nodup_activePairs {k m : ℕ} (hk : 2 ≤ k) : (activePairs k m).Nodup := by
  have h1 : ∀ {p₁ p₂ s₁ s₂ p₁' p₂' s₁' s₂' : ℕ},
      p₁ < k → p₂ < k → p₁' < k → p₂' < k →
      (s₁ * k + p₁, s₂ * k + p₂) = (s₁' * k + p₁', s₂' * k + p₂') →
      p₁ = p₁' ∧ p₂ = p₂' ∧ s₁ = s₁' ∧ s₂ = s₂' := by
    intro p₁ p₂ s₁ s₂ p₁' p₂' s₁' s₂' h1 h2 h1' h2' hEq
    rcases Prod.mk.inj hEq with ⟨hL, hR⟩
    have hp1 : p₁ = p₁' := by
      have := congrArg (· % k) hL
      simpa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h1'] using this
    have hp2 : p₂ = p₂' := by
      have := congrArg (· % k) hR
      simpa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h2'] using this
    have hs1 : s₁ = s₁' := by
      have := congrArg (· / k) hL
      have hk0 : 0 < k := by omega
      rw [Nat.mul_comm s₁ k, Nat.mul_comm s₁' k, Nat.mul_add_div hk0, Nat.mul_add_div hk0,
        Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h1'] at this
      omega
    have hs2 : s₂ = s₂' := by
      have := congrArg (· / k) hR
      have hk0 : 0 < k := by omega
      rw [Nat.mul_comm s₂ k, Nat.mul_comm s₂' k, Nat.mul_add_div hk0, Nat.mul_add_div hk0,
        Nat.div_eq_of_lt h2, Nat.div_eq_of_lt h2'] at this
      omega
    exact ⟨hp1, hp2, hs1, hs2⟩
  refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
  · intro p₁ hp1
    have hp1' : p₁ < k := List.mem_range.mp hp1
    refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
    · intro p₂ hp2
      have hp2' : p₂ < k := List.mem_range.mp (List.mem_filter.mp hp2).1
      refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
      · intro s₁ _
        exact List.nodup_range.map fun a b hEq ↦ (h1 hp1' hp2' hp1' hp2' hEq).2.2.2
      · exact List.nodup_range.pairwise_of_forall_ne fun a _ b _ hab ↦ by
          intro x hx1 hx2
          obtain ⟨s₂, _, rfl⟩ := List.mem_map.mp hx1
          obtain ⟨s₂', _, hEq⟩ := List.mem_map.mp hx2
          exact hab (h1 hp1' hp2' hp1' hp2' hEq.symm).2.2.1
    · exact (List.nodup_range.filter _).pairwise_of_forall_ne fun a ha b hb hab ↦ by
        intro x hx1 hx2
        obtain ⟨s₁, _, hx1'⟩ := List.mem_flatMap.mp hx1
        obtain ⟨s₂, _, rfl⟩ := List.mem_map.mp hx1'
        obtain ⟨s₁', _, hx2'⟩ := List.mem_flatMap.mp hx2
        obtain ⟨s₂', _, hEq⟩ := List.mem_map.mp hx2'
        exact hab (h1 hp1' (List.mem_range.mp (List.mem_filter.mp ha).1)
          hp1' (List.mem_range.mp (List.mem_filter.mp hb).1) hEq.symm).2.1
  · exact List.nodup_range.pairwise_of_forall_ne fun a ha b hb hab ↦ by
      intro x hx1 hx2
      obtain ⟨p₂, hp2, hx1'⟩ := List.mem_flatMap.mp hx1
      obtain ⟨s₁, _, hx1''⟩ := List.mem_flatMap.mp hx1'
      obtain ⟨s₂, _, rfl⟩ := List.mem_map.mp hx1''
      obtain ⟨p₂', hp2', hx2'⟩ := List.mem_flatMap.mp hx2
      obtain ⟨s₁', _, hx2''⟩ := List.mem_flatMap.mp hx2'
      obtain ⟨s₂', _, hEq⟩ := List.mem_map.mp hx2''
      exact hab (h1 (List.mem_range.mp ha) (List.mem_range.mp (List.mem_filter.mp hp2).1)
        (List.mem_range.mp hb) (List.mem_range.mp (List.mem_filter.mp hp2').1) hEq.symm).1

private lemma mParam_pos {C_m j : ℕ} (hCm : 1 ≤ C_m) (hj : 1 ≤ j) : 1 ≤ mParam C_m j := by
  have hlen1 : 1 ≤ (encNat j).length := by
    have h := log2_succ_le_length_encNat (j - 1)
    rw [Nat.sub_add_cancel hj] at h; omega
  dsimp only [mParam]
  exact Nat.mul_pos (Nat.mul_pos hCm hj) hlen1

private lemma le_edgeBudget {C_m j : ℕ} (hCm : 1 ≤ C_m) (hj : 1 ≤ j) :
    j ≤ edgeBudget C_m j := by
  have hDpos : 1 ≤ explicitExpanderDeg := explicitExpanderDeg_pos
  have hm1 : 1 ≤ mParam C_m j := mParam_pos hCm hj
  have hfac : 1 ≤ 2 * explicitExpanderDeg ^ 2 * (mParam C_m j) ^ 2 := by
    have h1 : 1 ≤ explicitExpanderDeg ^ 2 := one_le_pow₀ hDpos
    have h2 : 1 ≤ (mParam C_m j) ^ 2 := one_le_pow₀ hm1
    nlinarith
  dsimp only [edgeBudget]
  calc j = 1 * j := (one_mul j).symm
    _ ≤ 2 * explicitExpanderDeg ^ 2 * (mParam C_m j) ^ 2 * j := Nat.mul_le_mul_right j hfac

private lemma chooseK_spec {C_m K_min N : ℕ} (hCm : 1 ≤ C_m) (hKmin : 2 ≤ K_min)
    (hN : edgeBudget C_m K_min ≤ N) :
    let k := chooseK C_m K_min N
    K_min ≤ k ∧ edgeBudget C_m k ≤ N ∧ N < edgeBudget C_m (k + 1) := by
  intro k
  have hbud_ge_id : ∀ j : ℕ, 1 ≤ j → j ≤ edgeBudget C_m j := fun _ hj ↦ le_edgeBudget hCm hj
  have hKmin_le_N : K_min ≤ N := le_trans (hbud_ge_id K_min (by omega)) hN
  let L := (List.range (N + 1)).filter (validK C_m K_min N)
  have hKmin_mem : K_min ∈ L :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true le_rfl, decide_eq_true hN⟩⟩
  have hL_ne : L.reverse ≠ [] := by
    intro hnil
    have : L = [] := List.reverse_eq_nil_iff.mp hnil
    rw [this] at hKmin_mem; cases hKmin_mem
  have hk_mem : k ∈ L := by
    have hhead : L.reverse.headD 0 ∈ L.reverse := by
      cases hrev : L.reverse with
      | nil => exact absurd hrev hL_ne
      | cons a t => simp
    exact List.mem_reverse.mp hhead
  have hk_valid := List.mem_filter.mp hk_mem
  have hk_cond := Bool.and_eq_true_iff.mp hk_valid.2
  have hk_ge : K_min ≤ k := of_decide_eq_true hk_cond.1
  have hk_bud : edgeBudget C_m k ≤ N := of_decide_eq_true hk_cond.2
  -- Show `k` is the maximum element of `L` (since `L` is strictly sorted).
  have hk_max : ∀ j ∈ L, j ≤ k := by
    have hsort : L.Pairwise (· < ·) := List.pairwise_lt_range.filter _
    have hrev_sort : L.reverse.Pairwise (· > ·) := List.pairwise_reverse.mpr hsort
    intro j hj
    have hj_rev : j ∈ L.reverse := List.mem_reverse.mpr hj
    cases hrev : L.reverse with
    | nil => exact absurd hrev hL_ne
    | cons a t =>
      have ha_eq : k = a := by simp [k, chooseK, L, hrev]
      rw [ha_eq]
      rw [hrev] at hj_rev hrev_sort
      rcases List.mem_cons.mp hj_rev with rfl | hjt
      · exact le_rfl
      · exact le_of_lt ((List.pairwise_cons.mp hrev_sort).1 j hjt)
  refine ⟨hk_ge, hk_bud, ?_⟩
  by_contra hle
  push Not at hle
  have hk1_le_N : k + 1 ≤ N := le_trans (hbud_ge_id (k + 1) (by omega)) hle
  have hk1_mem : k + 1 ∈ L :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega), decide_eq_true hle⟩⟩
  have := hk_max (k + 1) hk1_mem
  omega

private lemma k_ge_of_edgeBudget_succ {C_m k N : ℕ} (hCm : 1 ≤ C_m) (hk : 1 ≤ k) (hN4 : 4 ≤ N)
    (hk_bud : edgeBudget C_m k ≤ N) (hN_lt_succ : N < edgeBudget C_m (k + 1)) :
    let B_const : ℝ := 1024 * (explicitExpanderDeg : ℝ) ^ 2 * (C_m : ℝ) ^ 2
    ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) ^ (1 / 3 : ℝ) / B_const ^ (1 / 3 : ℝ) ≤ (k : ℝ) := by
  intro B_const
  have hDpos : (0 : ℝ) < (explicitExpanderDeg : ℝ) := by exact_mod_cast explicitExpanderDeg_pos
  have hCm_pos : (0 : ℝ) < (C_m : ℝ) := by exact_mod_cast hCm
  have hB_pos : 0 < B_const := by positivity
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [one_div, Real.log_inv] at h; linarith
  have hk_le_N : k ≤ N := (le_edgeBudget hCm hk).trans hk_bud
  have hlen_succ : ((encNat (k + 1)).length : ℝ) ≤ 8 * Real.log (N : ℝ) := by
    have hle := length_encNat_le_log2 (j := k + 1) (N := k + 1) le_rfl
    have hpow_le : (2 : ℝ) ^ Nat.log2 (k + 1) ≤ ((k + 1 : ℕ) : ℝ) := by
      rw [Nat.log2_eq_log_two]
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : k + 1 ≠ 0)
    have hlog2_mul : (Nat.log2 (k + 1) : ℝ) * Real.log 2 ≤ Real.log ((k + 1 : ℕ) : ℝ) := by
      have := Real.log_le_log (by positivity) hpow_le
      rwa [Real.log_pow] at this
    have hlog_k1 : Real.log ((k + 1 : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
      have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by
        have h1 : k + 1 ≤ N * N := by nlinarith
        have hcast : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) * (N : ℝ) := by exact_mod_cast h1
        linarith [sq (N : ℝ)]
      calc Real.log ((k + 1 : ℕ) : ℝ) ≤ Real.log ((N : ℝ) ^ 2) :=
            Real.log_le_log (by positivity) hk1_le
        _ = 2 * Real.log (N : ℝ) := by rw [Real.log_pow]; norm_num
    have hlogN_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have hle4 : Real.log 4 ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hN4)
      linarith
    have hle_r : ((encNat (k + 1)).length : ℝ) ≤ (Nat.log2 (k + 1) : ℝ) + 1 := by
      exact_mod_cast hle
    nlinarith
  have hN_le_k3 : (N : ℝ) ≤ B_const * (Real.log (N : ℝ)) ^ 2 * (k : ℝ) ^ 3 := by
    have hN_r : (N : ℝ) ≤ (edgeBudget C_m (k + 1) : ℝ) := by exact_mod_cast hN_lt_succ.le
    have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
      push_cast; linarith [show (1 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk]
    have hbud_eq : (edgeBudget C_m (k + 1) : ℝ) =
        2 * (explicitExpanderDeg : ℝ) ^ 2 *
          ((C_m : ℝ) * ((k + 1 : ℕ) : ℝ) * ((encNat (k + 1)).length : ℝ)) ^ 2 *
          ((k + 1 : ℕ) : ℝ) := by
      dsimp only [edgeBudget, mParam]; push_cast; ring
    rw [hbud_eq] at hN_r
    calc (N : ℝ) ≤ 2 * (explicitExpanderDeg : ℝ) ^ 2 *
            ((C_m : ℝ) * ((k + 1 : ℕ) : ℝ) * ((encNat (k + 1)).length : ℝ)) ^ 2 *
            ((k + 1 : ℕ) : ℝ) := hN_r
      _ ≤ 2 * (explicitExpanderDeg : ℝ) ^ 2 *
            ((C_m : ℝ) * (2 * (k : ℝ)) * (8 * Real.log (N : ℝ))) ^ 2 * (2 * (k : ℝ)) := by gcongr
      _ = B_const * (Real.log (N : ℝ)) ^ 2 * (k : ℝ) ^ 3 := by dsimp only [B_const]; ring
  have hdiv_le : (N : ℝ) / (Real.log (N : ℝ)) ^ 2 / B_const ≤ (k : ℝ) ^ 3 := by
    rw [div_le_iff₀ hB_pos, div_le_iff₀ (by positivity)]
    linarith
  have hrpow := Real.rpow_le_rpow (by positivity) hdiv_le (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rw [Real.div_rpow (by positivity) hB_pos.le, ← Real.rpow_natCast (k : ℝ),
    ← Real.rpow_mul (Nat.cast_nonneg k)] at hrpow
  norm_num at hrpow
  exact hrpow

/-! ### 4. Theorem 10: Monotone vs. Non-Monotone Separation in `P` -/

/-- **Theorem 10 (`exp(Ω((N / log² N)^(1/3)))` form)**: There exists a uniform language
`L ∈ Cslib.Complexity.P encBits` that is monotone on every input length `N`, together with
universal constants `c > 0` and `N₀ : ℕ`, such that for every `N ≥ N₀`:
1. every `MonotoneRealCircuit N` computing the `N`-bit slice of `L` has size at least
   `Real.exp (c * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) ^ (1 / 3 : ℝ))`; and
2. every `Cslib` monotone Boolean circuit `C : Circuit Monotone.signature N 1` computing the
   `N`-bit slice of `L` has total size `(C.size : ℝ) + 1` at least
   `Real.exp (c * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) ^ (1 / 3 : ℝ))`.

Uses the Tardos (1988) monotone polynomial-time clique-colouring separator
`PaperLib.Circuit.tardos_monotone_clique_coloring_in_P` (proved unconditionally under standard Lean
axioms in `PaperLib.Computability.Circuit.TardosSeparator`). -/
theorem theorem_10_monotone_vs_P :
    ∃ (L : Set (List Bool)) (c : ℝ) (N₀ : ℕ),
      0 < c ∧
      L ∈ Cslib.Complexity.P encBits ∧
      (∀ w₁ w₂ : List Bool, w₁.length = w₂.length →
        (∀ i : ℕ, w₁.getD i false = true → w₂.getD i false = true) →
        w₁ ∈ L → w₂ ∈ L) ∧
      (∀ {N : ℕ}, N₀ ≤ N →
        (∀ C : MonotoneRealCircuit N,
          C.Separates {x : Fin N → Bool | List.ofFn x ∈ L}
            {y : Fin N → Bool | List.ofFn y ∉ L} →
          Real.exp (c * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) ^ (1 / 3 : ℝ)) ≤ (C.size : ℝ)) ∧
        (∀ C : Circuit Monotone.signature N 1,
          (∀ x : Fin N → Bool, C.eval Monotone.interpretation x 0 = true ↔ List.ofFn x ∈ L) →
          Real.exp (c * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) ^ (1 / 3 : ℝ)) ≤ (C.size : ℝ) + 1)) := by
  classical
  obtain ⟨A₁₁, hA11_pos, hLift⟩ := theorem_11_lifting
  obtain ⟨T, hTP, hTmono, hTcliq, hTcol⟩ := PaperLib.Circuit.tardos_monotone_clique_coloring_in_P
  obtain ⟨fT, hfT_poly, hfT_spec⟩ := (Cslib.Complexity.mem_P).mp hTP
  let D₀ : ℕ := explicitExpanderDeg
  have hD0_pos : 1 ≤ D₀ := explicitExpanderDeg_pos
  let C_m : ℕ := max 4 (Nat.ceil (8 * A₁₁ * (D₀ : ℝ)))
  have hCm4 : 4 ≤ C_m := le_max_left _ _
  have hCm_ge : 8 * A₁₁ * (D₀ : ℝ) ≤ (C_m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 4 _)
  let K_min : ℕ := max 384 (4 * C_m)
  have hKmin384 : 384 ≤ K_min := le_max_left _ _
  have hKmin_4Cm : 4 * C_m ≤ K_min := le_max_right _ _
  let L : Set (List Bool) :=
    {w | K_min ≤ chooseK C_m K_min w.length ∧ buildCliqueInst C_m K_min w ∈ T}
  let N₀ : ℕ := max 4 (edgeBudget C_m K_min)
  let B_const : ℝ := 1024 * (D₀ : ℝ) ^ 2 * (C_m : ℝ) ^ 2
  have hB_pos : 0 < B_const := by
    have hD_pos : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD0_pos
    have hC_pos : (0 : ℝ) < (C_m : ℝ) := by exact_mod_cast (by omega : 0 < C_m)
    positivity
  let c : ℝ := Real.log 2 / (384 * B_const ^ (1 / 3 : ℝ))
  have hc_pos : 0 < c := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  refine ⟨L, c, N₀, hc_pos, ?_, ?_, ?_⟩
  · -- (1) `L ∈ P encBits`.
    rw [Cslib.Complexity.mem_P]
    let dec : List Bool → Bool := fun w ↦
      decide (K_min ≤ chooseK C_m K_min w.length) && fT (buildCliqueInst C_m K_min w)
    refine ⟨dec, ?_, fun w ↦ ?_⟩
    · have h1 := ComputableInPolyTime.unary_le'
        (ComputableInPolyTime.const K_min) (polytime_chooseK C_m K_min)
      have h2 := hfT_poly.comp (polytime_buildCliqueInst C_m K_min)
      exact ComputableInPolyTime.bool_and.comp (h1.prod h2)
    · simp only [L, Set.mem_ofPred_eq, dec, Bool.and_eq_true, decide_eq_true_eq, hfT_spec]
  · -- (2) Monotonicity on every fixed length.
    intro w₁ w₂ hlen hmono ⟨hK1, hT1⟩
    have hk_eq : chooseK C_m K_min w₁.length = chooseK C_m K_min w₂.length := by rw [hlen]
    refine ⟨hk_eq ▸ hK1, ?_⟩
    have hstep := hTmono (buildRestrictedGraph C_m K_min w₁) (buildRestrictedGraph C_m K_min w₂)
      (chooseK C_m K_min w₁.length) (by simp [buildRestrictedGraph, hk_eq]) ?_ hT1
    · simpa [buildCliqueInst, hk_eq] using hstep
    · intro u _ v _ hadj
      rw [Graph.toSimpleGraph_adj] at hadj ⊢
      refine ⟨hadj.1, ?_⟩
      have hsub : ∀ p : ℕ × ℕ,
          p ∈ (buildRestrictedGraph C_m K_min w₁).edges →
          p ∈ (buildRestrictedGraph C_m K_min w₂).edges := by
        intro p hp
        simp only [buildRestrictedGraph, List.mem_append, activeEdgesOfWord, List.mem_map,
          List.mem_filter, hk_eq] at hp ⊢
        rcases hp with ⟨e, ⟨hezip, hbit⟩, rfl⟩ | hB
        · left; exact ⟨e, ⟨hezip, hmono e.2 hbit⟩, rfl⟩
        · right; exact hB
      exact hadj.2.imp (hsub _) (hsub _)
  · -- (3) Exponential lower bound for every `N ≥ N₀`.
    intro N hN
    have hN4 : 4 ≤ N := le_trans (le_max_left _ _) hN
    have hN_bud : edgeBudget C_m K_min ≤ N := le_trans (le_max_right _ _) hN
    obtain ⟨hk_ge, hk_bud, hN_lt_succ⟩ := chooseK_spec (by omega) (by omega) hN_bud
    set k : ℕ := chooseK C_m K_min N
    set m : ℕ := mParam C_m k
    have hk2 : 2 ≤ k := by omega
    have hk384 : 384 ≤ k := by omega
    have hm1 : 1 ≤ m := mParam_pos (by omega) (by omega)
    let G := explicitBipartiteExpander k hk2
    have hG_exp := (explicitBipartiteExpander_spec hk2).1
    -- Helper: `(gridEquiv m k (s, p)).val = s.val * k + p.val`.
    have hgrid_val : ∀ (s : Fin m) (p : Fin k),
        ((gridEquiv m k) (s, p)).val = s.val * k + p.val :=
      fun s p ↦ gridEquiv_val s p
    -- Helper: `gridEquiv` inverse coordinates match `/ k` and `% k`.
    have hgrid_symm : ∀ (u : Fin (m * k)),
        u.val = ((gridEquiv m k).symm u).1.val * k + ((gridEquiv m k).symm u).2.val := by
      intro u
      have := hgrid_val ((gridEquiv m k).symm u).1 ((gridEquiv m k).symm u).2
      simpa using this
    -- Core `TriangleDAG` lower bound `2 ^ (k / 96) ≤ D.size` for any `D` separating `L_N` from
    -- `L_Nᶜ`.
    have hdag_lb : ∀ D : TriangleDAG (Fin N → Bool) (Fin N → Bool) (Fin N),
        D.SolvesOn ExceedsAt {x : Fin N → Bool | List.ofFn x ∈ L}
          {y : Fin N → Bool | List.ofFn y ∉ L} →
        (2 : ℝ) ^ ((k : ℝ) / 96) ≤ (D.size : ℝ) := by
      intro D hD
      have hlen_ap : (activePairs k m).length ≤ N :=
        (length_activePairs_le (k := k) (m := m) hk2).trans hk_bud
      have hnodup_ap := nodup_activePairs (k := k) (m := m) hk2
      -- Map each entry `(u, v)` of `activePairs k m` to its canonical `RestrictedEdgeA (m := m) G`.
      let toRestrEdge : (p : ℕ × ℕ) → p ∈ activePairs k m → RestrictedEdgeA (m := m) G :=
        fun p hp ↦
        let hex := mem_activePairs_iff.mp hp
        let p₁ := hex.choose
        let p₂ := hex.choose_spec.choose
        let s₁ := hex.choose_spec.choose_spec.choose
        let s₂ := hex.choose_spec.choose_spec.choose_spec.choose
        let hsp := hex.choose_spec.choose_spec.choose_spec.choose_spec
        let u : Fin (m * k) := gridEquiv m k (⟨s₁, hsp.2.2.2.2.1⟩, ⟨p₁, hsp.1⟩)
        let v : Fin (m * k) := gridEquiv m k (⟨s₂, hsp.2.2.2.2.2.1⟩, ⟨p₂, hsp.2.1⟩)
        have hpne : (⟨p₁, hsp.1⟩ : Fin k) ≠ ⟨p₂, hsp.2.1⟩ := by
          intro hEq; have := congrArg Fin.val hEq; dsimp at this; omega
        have huv : u ≠ v := fun hEq ↦ hpne (congrArg Prod.snd ((gridEquiv m k).injective hEq))
        ⟨edge huv, by
          refine ⟨u, v, rfl, ?_, ?_⟩
          · simpa [u, v] using hpne
          · have hsh := (shareNbrBool_eq_true_iff hk2 ⟨p₁, hsp.1⟩ ⟨p₂, hsp.2.1⟩).mp hsp.2.2.2.1
            simpa [u, v] using hsh⟩
      -- Prove `toRestrEdge (u, v) hp` has underlying Sym2 equal to `s(⟨u, _⟩, ⟨v, _⟩)`.
      have htoRestr_val : ∀ (p : ℕ × ℕ) (hp : p ∈ activePairs k m) (hu : p.1 < m * k)
          (hv : p.2 < m * k),
          (toRestrEdge p hp).1.1 = s((⟨p.1, hu⟩ : Fin (m * k)), (⟨p.2, hv⟩ : Fin (m * k))) := by
        intro p hp hu hv
        dsimp only [toRestrEdge]
        set hex := mem_activePairs_iff.mp hp
        set p₁ := hex.choose
        set p₂ := hex.choose_spec.choose
        set s₁ := hex.choose_spec.choose_spec.choose
        set s₂ := hex.choose_spec.choose_spec.choose_spec.choose
        have hsp := hex.choose_spec.choose_spec.choose_spec.choose_spec
        have huEq : gridEquiv m k (⟨s₁, hsp.2.2.2.2.1⟩, ⟨p₁, hsp.1⟩) = ⟨p.1, hu⟩ :=
          Fin.ext (by rw [hgrid_val]; exact hsp.2.2.2.2.2.2.1.symm)
        have hvEq : gridEquiv m k (⟨s₂, hsp.2.2.2.2.2.1⟩, ⟨p₂, hsp.2.1⟩) = ⟨p.2, hv⟩ :=
          Fin.ext (by rw [hgrid_val]; exact hsp.2.2.2.2.2.2.2.symm)
        change s(gridEquiv m k (⟨s₁, hsp.2.2.2.2.1⟩, ⟨p₁, hsp.1⟩),
          gridEquiv m k (⟨s₂, hsp.2.2.2.2.2.1⟩, ⟨p₂, hsp.2.1⟩)) = _
        rw [huEq, hvEq]
      -- Construct a witness element of `RestrictedEdgeA (m := m) G` by pigeonhole on `G.nbr _ 0`.
      have hRestr_ne : Nonempty (RestrictedEdgeA (m := m) G) := by
        have hcard_lt : Fintype.card (Fin (k - 1)) < Fintype.card (Fin k) := by
          simp only [Fintype.card_fin]; omega
        obtain ⟨p₁, p₂, hpne, hEq⟩ :=
          Fintype.exists_ne_map_eq_of_card_lt (fun p : Fin k ↦ G.nbr p ⟨0, hD0_pos⟩) hcard_lt
        let u : Fin (m * k) := gridEquiv m k (⟨0, hm1⟩, p₁)
        let v : Fin (m * k) := gridEquiv m k (⟨0, hm1⟩, p₂)
        have huv : u ≠ v := fun h ↦ hpne (congrArg Prod.snd ((gridEquiv m k).injective h))
        exact ⟨⟨edge huv, ⟨u, v, rfl, by simpa [u, v] using hpne,
          by simpa [u, v] using ⟨⟨0, hD0_pos⟩, ⟨0, hD0_pos⟩, hEq⟩⟩⟩⟩
      let embed : (RestrictedEdgeA (m := m) G → Bool) → (Fin N → Bool) := fun xA idx ↦
        if hlt : idx.val < (activePairs k m).length then
          xA (toRestrEdge ((activePairs k m)[idx.val]'hlt) (List.getElem_mem hlt))
        else false
      -- Graph isomorphism `(buildRestrictedGraph ... (List.ofFn (embed xA))).induced ≃g graph
      -- (expandRestricted G xA)`.
      have hiso : ∀ xA : RestrictedEdgeA (m := m) G → Bool,
          Nonempty ((buildRestrictedGraph C_m K_min (List.ofFn (embed xA))).induced ≃g
            graph (expandRestricted G xA)) := by
        intro xA
        let w := List.ofFn (embed xA)
        have hw_len : w.length = N := List.length_ofFn
        let BG := buildRestrictedGraph C_m K_min w
        have hverts : BG.vertices = List.range (m * k) := by
          simp [BG, buildRestrictedGraph, hw_len, k, m]
        let eV : {v // v ∈ BG.vertices} ≃ Fin (m * k) :=
          { toFun := fun ⟨v, hv⟩ ↦ ⟨v, List.mem_range.mp (hverts ▸ hv)⟩
            invFun := fun u ↦ ⟨u.val, hverts ▸ List.mem_range.mpr u.isLt⟩
            left_inv := fun ⟨_, _⟩ ↦ rfl
            right_inv := fun _ ↦ rfl }
        -- Helper: membership in `activeEdgesOfWord w k m`.
        have hmem_act : ∀ (a b : ℕ) (ha : a < m * k) (hb : b < m * k),
            (a, b) ∈ activeEdgesOfWord w k m ↔
              ∃ hp : (a, b) ∈ activePairs k m, xA (toRestrEdge (a, b) hp) = true := by
          intro a b ha hb
          simp only [activeEdgesOfWord, List.mem_map, List.mem_filter, Prod.exists]
          constructor
          · rintro ⟨a', b', idx, ⟨hzip, hget⟩, hEq⟩
            rcases Prod.mk.inj hEq.symm with ⟨rfl, rfl⟩
            have hidx_lt : idx < (activePairs k m).length := by
              have hlen_z : idx < (activePairs k m).zipIdx.length := by
                have := (List.mem_iff_getElem.mp hzip)
                obtain ⟨j, hj, hjEq⟩ := this
                rw [List.getElem_zipIdx] at hjEq
                have hje : idx = j := by simpa using (congrArg Prod.snd hjEq).symm
                rw [hje]; simpa using hj
              simpa using hlen_z
            have hget_ap : (activePairs k m)[idx]'hidx_lt = (a, b) := by
              obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp hzip
              rw [List.getElem_zipIdx] at hjEq
              have hje : j = idx := by simpa using congrArg Prod.snd hjEq
              subst hje
              exact congrArg Prod.fst hjEq
            have hp : (a, b) ∈ activePairs k m := hget_ap ▸ List.getElem_mem hidx_lt
            have hbit : w.getD idx false = xA (toRestrEdge (a, b) hp) := by
              have hltN : idx < N := lt_of_lt_of_le hidx_lt hlen_ap
              simp only [w, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hltN, ↓reduceDIte,
                Option.getD_some, embed, hidx_lt]
              congr 1; apply Subtype.ext; apply Subtype.ext
              have h1 := htoRestr_val ((activePairs k m)[idx]'hidx_lt) (List.getElem_mem hidx_lt)
                (by rw [hget_ap]; exact ha) (by rw [hget_ap]; exact hb)
              have h2 := htoRestr_val (a, b) hp ha hb
              rw [h1, h2]; simp [hget_ap]
            exact ⟨hp, hbit ▸ hget⟩
          · rintro ⟨hp, hxA⟩
            obtain ⟨idx, hidx_lt, hget_ap⟩ := List.mem_iff_getElem.mp hp
            refine ⟨a, b, idx, ⟨?_, ?_⟩, rfl⟩
            · rw [List.mem_iff_getElem]
              refine ⟨idx, by simpa using hidx_lt, ?_⟩
              rw [List.getElem_zipIdx]; simp [hget_ap]
            · have hltN : idx < N := lt_of_lt_of_le hidx_lt hlen_ap
              simp only [w, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hltN, ↓reduceDIte,
                Option.getD_some, embed, hidx_lt]
              have hEqE : toRestrEdge ((activePairs k m)[idx]'hidx_lt) (List.getElem_mem hidx_lt) =
                  toRestrEdge (a, b) hp := by
                apply Subtype.ext; apply Subtype.ext
                have h1 := htoRestr_val ((activePairs k m)[idx]'hidx_lt) (List.getElem_mem hidx_lt)
                  (by rw [hget_ap]; exact ha) (by rw [hget_ap]; exact hb)
                have h2 := htoRestr_val (a, b) hp ha hb
                rw [h1, h2]; simp [hget_ap]
              rwa [hEqE]
        -- Helper: `shareNbrBool` is symmetric.
        have hsh_symm : ∀ (p₁ p₂ : Fin k), shareNbrBool k p₁.val p₂.val =
          shareNbrBool k p₂.val p₁.val := by
          intro p₁ p₂
          apply Bool.eq_iff_iff.mpr
          rw [shareNbrBool_eq_true_iff hk2 p₁ p₂, shareNbrBool_eq_true_iff hk2 p₂ p₁]
          exact ⟨fun ⟨i, j, h⟩ ↦ ⟨j, i, h.symm⟩, fun ⟨i, j, h⟩ ↦ ⟨j, i, h.symm⟩⟩
        refine ⟨{ toEquiv := eV, map_rel_iff' := ?_ }⟩
        intro ⟨u, hu⟩ ⟨v, hv⟩
        have hu_lt : u < m * k := List.mem_range.mp (hverts ▸ hu)
        have hv_lt : v < m * k := List.mem_range.mp (hverts ▸ hv)
        let uF : Fin (m * k) := ⟨u, hu_lt⟩
        let vF : Fin (m * k) := ⟨v, hv_lt⟩
        change (graph (expandRestricted G xA)).Adj uF vF ↔ BG.induced.Adj ⟨u, hu⟩ ⟨v, hv⟩
        rw [Graph.induced_adj, Graph.toSimpleGraph_adj]
        by_cases huv_eq : u = v
        · subst huv_eq; simp [uF, vF]
        have huvF : uF ≠ vF := fun h ↦ huv_eq (congrArg Fin.val h)
        rw [graph_adj huvF]
        have hBG_edges : BG.edges = activeEdgesOfWord w k m ++ fixedPairsB k m := by
          simp [BG, buildRestrictedGraph, hw_len, k, m]
        rw [hBG_edges]
        simp only [List.mem_append, huv_eq, ne_eq, not_false_eq_true, true_and]
        set sp1 := (gridEquiv m k).symm uF
        set sp2 := (gridEquiv m k).symm vF
        have hu_eq : u = sp1.1.val * k + sp1.2.val := hgrid_symm uF
        have hv_eq : v = sp2.1.val * k + sp2.2.val := hgrid_symm vF
        -- Characterize `inRestrictedEdgeA` and `inRestrictedEdgeB` for `e = edge huvF`.
        let e : Edge (m * k) := edge huvF
        have hA_iff : inRestrictedEdgeA G e ↔
            sp1.2 ≠ sp2.2 ∧ shareNbrBool k sp1.2.val sp2.2.val = true := by
          constructor
          · rintro ⟨a, b, hab, hne, i, j, hEq⟩
            rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hne, (shareNbrBool_eq_true_iff hk2 _ _).mpr ⟨i, j, hEq⟩⟩
            · exact ⟨hne.symm, (shareNbrBool_eq_true_iff hk2 _ _).mpr ⟨j, i, hEq.symm⟩⟩
          · rintro ⟨hne, hsh⟩
            obtain ⟨i, j, hEq⟩ := (shareNbrBool_eq_true_iff hk2 sp1.2 sp2.2).mp hsh
            exact ⟨uF, vF, rfl, hne, i, j, hEq⟩
        have hB_iff : inRestrictedEdgeB G e ↔
            sp1.2 ≠ sp2.2 ∧ shareNbrBool k sp1.2.val sp2.2.val = false := by
          constructor
          · rintro ⟨a, b, hab, hne, hno⟩
            have hne' : sp1.2 ≠ sp2.2 := by
              rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hne
              · exact hne.symm
            refine ⟨hne', Bool.eq_false_iff.mpr fun htr ↦ ?_⟩
            obtain ⟨i, j, hEq⟩ := (shareNbrBool_eq_true_iff hk2 sp1.2 sp2.2).mp htr
            rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hno i j hEq
            · exact hno j i hEq.symm
          · rintro ⟨hne, hsh⟩
            refine ⟨uF, vF, rfl, hne, fun i j hEq ↦ ?_⟩
            have := (shareNbrBool_eq_true_iff hk2 sp1.2 sp2.2).mpr ⟨i, j, hEq⟩
            rw [hsh] at this; cases this
        -- Uniquely extract `(sp1.2, sp2.2)` from `mem_activePairs_iff` / `mem_fixedPairsB_iff`.
        have hmod_u : u % k = sp1.2.val := by
          rw [hu_eq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt sp1.2.isLt]
        have hmod_v : v % k = sp2.2.val := by
          rw [hv_eq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt sp2.2.isLt]
        have hap_uv : (u, v) ∈ activePairs k m ↔
            sp1.2.val < sp2.2.val ∧ shareNbrBool k sp1.2.val sp2.2.val = true := by
          rw [mem_activePairs_iff]
          constructor
          · rintro ⟨p₁, p₂, s₁, s₂, hp1, hp2, hlt, hsh, _, _, hu', hv'⟩
            have h1 : p₁ = sp1.2.val := by
              have := congrArg (· % k) hu'
              rw [hmod_u, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hp1] at this; exact this.symm
            have h2 : p₂ = sp2.2.val := by
              have := congrArg (· % k) hv'
              rw [hmod_v, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hp2] at this; exact this.symm
            subst h1; subst h2; exact ⟨hlt, hsh⟩
          · rintro ⟨hlt, hsh⟩
            exact ⟨sp1.2.val, sp2.2.val, sp1.1.val, sp2.1.val, sp1.2.isLt, sp2.2.isLt, hlt, hsh,
              sp1.1.isLt, sp2.1.isLt, hu_eq, hv_eq⟩
        have hap_vu : (v, u) ∈ activePairs k m ↔
            sp2.2.val < sp1.2.val ∧ shareNbrBool k sp2.2.val sp1.2.val = true := by
          rw [mem_activePairs_iff]
          constructor
          · rintro ⟨p₁, p₂, s₁, s₂, hp1, hp2, hlt, hsh, _, _, hv', hu'⟩
            have h1 : p₁ = sp2.2.val := by
              have := congrArg (· % k) hv'
              rw [hmod_v, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hp1] at this; exact this.symm
            have h2 : p₂ = sp1.2.val := by
              have := congrArg (· % k) hu'
              rw [hmod_u, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hp2] at this; exact this.symm
            subst h1; subst h2; exact ⟨hlt, hsh⟩
          · rintro ⟨hlt, hsh⟩
            exact ⟨sp2.2.val, sp1.2.val, sp2.1.val, sp1.1.val, sp2.2.isLt, sp1.2.isLt, hlt, hsh,
              sp2.1.isLt, sp1.1.isLt, hv_eq, hu_eq⟩
        have hfb_uv : (u, v) ∈ fixedPairsB k m ↔
            sp1.2.val < sp2.2.val ∧ shareNbrBool k sp1.2.val sp2.2.val = false := by
          rw [mem_fixedPairsB_iff]
          constructor
          · rintro ⟨p₁, p₂, s₁, s₂, hp1, hp2, hlt, hsh, _, _, hu', hv'⟩
            have h1 : p₁ = sp1.2.val := by
              have := congrArg (· % k) hu'
              rw [hmod_u, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hp1] at this; exact this.symm
            have h2 : p₂ = sp2.2.val := by
              have := congrArg (· % k) hv'
              rw [hmod_v, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hp2] at this; exact this.symm
            subst h1; subst h2; exact ⟨hlt, hsh⟩
          · rintro ⟨hlt, hsh⟩
            exact ⟨sp1.2.val, sp2.2.val, sp1.1.val, sp2.1.val, sp1.2.isLt, sp2.2.isLt, hlt, hsh,
              sp1.1.isLt, sp2.1.isLt, hu_eq, hv_eq⟩
        have hfb_vu : (v, u) ∈ fixedPairsB k m ↔
            sp2.2.val < sp1.2.val ∧ shareNbrBool k sp2.2.val sp1.2.val = false := by
          rw [mem_fixedPairsB_iff]
          constructor
          · rintro ⟨p₁, p₂, s₁, s₂, hp1, hp2, hlt, hsh, _, _, hv', hu'⟩
            have h1 : p₁ = sp2.2.val := by
              have := congrArg (· % k) hv'
              rw [hmod_v, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hp1] at this; exact this.symm
            have h2 : p₂ = sp1.2.val := by
              have := congrArg (· % k) hu'
              rw [hmod_u, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hp2] at this; exact this.symm
            subst h1; subst h2; exact ⟨hlt, hsh⟩
          · rintro ⟨hlt, hsh⟩
            exact ⟨sp2.2.val, sp1.2.val, sp2.1.val, sp1.1.val, sp2.2.isLt, sp1.2.isLt, hlt, hsh,
              sp2.1.isLt, sp1.1.isLt, hv_eq, hu_eq⟩
        rw [hmem_act u v hu_lt hv_lt, hmem_act v u hv_lt hu_lt, hfb_uv, hfb_vu]
        by_cases hpeq : sp1.2 = sp2.2
        · have hnotA : ¬ inRestrictedEdgeA G e := fun h ↦ (hA_iff.mp h).1 hpeq
          have hnotB : ¬ inRestrictedEdgeB G e := fun h ↦ (hB_iff.mp h).1 hpeq
          rw [expandRestricted_of_notMem G xA hnotA hnotB]
          simp only [Bool.false_eq_true, false_iff, not_or, not_exists, not_and]
          refine ⟨⟨fun hp _ ↦ by have := (hap_uv.mp hp).1; omega, fun hlt _ ↦ by omega⟩,
            ⟨fun hp _ ↦ by have := (hap_vu.mp hp).1; omega, fun hlt _ ↦ by omega⟩⟩
        · cases hsh : shareNbrBool k sp1.2.val sp2.2.val with
          | true =>
            have hA : inRestrictedEdgeA G e := hA_iff.mpr ⟨hpeq, hsh⟩
            have hsh' : shareNbrBool k sp2.2.val sp1.2.val = true := by rw [← hsh_symm]; exact hsh
            rw [expandRestricted_of_mem_A G xA hA]
            simp only [hsh', Bool.true_eq_false, and_false, or_false]
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hpeq) with hlt | hgt
            · have hp : (u, v) ∈ activePairs k m := hap_uv.mpr ⟨hlt, hsh⟩
              have hnp : (v, u) ∉ activePairs k m := fun h ↦ by have := (hap_vu.mp h).1; omega
              have hEqE : toRestrEdge (u, v) hp = ⟨e, hA⟩ := by
                apply Subtype.ext; apply Subtype.ext
                exact htoRestr_val (u, v) hp hu_lt hv_lt
              constructor
              · intro hx; left; exact ⟨hp, by rwa [hEqE]⟩
              · rintro (⟨hp', hx⟩ | ⟨hp', _⟩)
                · rwa [hEqE] at hx
                · exact absurd hp' hnp
            · have hp : (v, u) ∈ activePairs k m := hap_vu.mpr ⟨hgt, hsh'⟩
              have hnp : (u, v) ∉ activePairs k m := fun h ↦ by have := (hap_uv.mp h).1; omega
              have hEqE : toRestrEdge (v, u) hp = ⟨e, hA⟩ := by
                apply Subtype.ext; apply Subtype.ext
                exact (htoRestr_val (v, u) hp hv_lt hu_lt).trans Sym2.eq_swap
              constructor
              · intro hx; right; exact ⟨hp, by rwa [hEqE]⟩
              · rintro (⟨hp', _⟩ | ⟨hp', hx⟩)
                · exact absurd hp' hnp
                · rwa [hEqE] at hx
          | false =>
            have hnotA : ¬ inRestrictedEdgeA G e := by
              intro h; have := (hA_iff.mp h).2; rw [hsh] at this; cases this
            have hB : inRestrictedEdgeB G e := hB_iff.mpr ⟨hpeq, hsh⟩
            have hsh' : shareNbrBool k sp2.2.val sp1.2.val = false := by rw [← hsh_symm]; exact hsh
            rw [expandRestricted_of_mem_B G xA hnotA hB]
            simp only [hsh', and_true, true_iff]
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hpeq) with hlt | hgt
            · exact Or.inl (Or.inr hlt)
            · exact Or.inr (Or.inr hgt)
      -- Package `embed` as a `CommReduction`.
      let redEmb : CommReduction
          ExceedsAt (restrictedHasCliqueSet (m := m) G) (restrictedColorableSet (m := m) G)
          ExceedsAt {x : Fin N → Bool | List.ofFn x ∈ L} {y : Fin N → Bool | List.ofFn y ∉ L} :=
        { mapAlice := embed
          mapBob := embed
          mapOut := fun idx ↦
            if hlt : idx.val < (activePairs k m).length then
              toRestrEdge ((activePairs k m)[idx.val]'hlt) (List.getElem_mem hlt)
            else Classical.choice hRestr_ne
          alice_mem := fun xA hxA ↦ by
            simp only [L, Set.mem_ofPred_eq, buildCliqueInst, List.length_ofFn]
            refine ⟨hk_ge, hTcliq _ k ?_⟩
            obtain ⟨iso⟩ := hiso xA
            obtain ⟨S, hScliq, hScard⟩ := hxA
            rw [mem_Clique_iff_mk]
            let w := List.ofFn (embed xA)
            let BG := buildRestrictedGraph C_m K_min w
            let S' : Finset ℕ := S.image fun u ↦ (iso.symm u).val
            have hinj : Function.Injective fun u : Fin (m * k) ↦ (iso.symm u).val :=
              fun a b h ↦ iso.symm.injective (Subtype.ext h)
            refine ⟨S', fun v hv ↦ ?_, ?_, by rw [Finset.card_image_of_injective _ hinj, hScard]⟩
            · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hv
              exact (iso.symm u).property
            · intro v₁ hv₁ v₂ hv₂ hne
              obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hv₁
              obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp hv₂
              have hu_ne : u₁ ≠ u₂ := fun h ↦ hne (by rw [h])
              have hadj := iso.symm.map_rel_iff.mpr (hScliq hu₁ hu₂ hu_ne)
              exact Graph.induced_adj.mp hadj
          bob_mem := fun yA hyA ↦ by
            simp only [L, Set.mem_ofPred_eq, buildCliqueInst, List.length_ofFn, not_and]
            intro _
            obtain ⟨iso⟩ := hiso yA
            obtain ⟨χ⟩ := hyA
            have hcol : (buildRestrictedGraph C_m K_min (List.ofFn (embed yA))).induced.Colorable
                (k - 1) :=
              ⟨SimpleGraph.Coloring.mk (fun v ↦ χ (iso v)) fun hadj ↦
                χ.valid (iso.map_rel_iff.mpr hadj)⟩
            exact hTcol _ k (by omega) hcol
          correct := fun xA _ yA _ idx ⟨hA, hB⟩ ↦ by
            by_cases hlt : idx.val < (activePairs k m).length
            · simp only [hlt, ↓reduceDIte, ExceedsAt]
              simp only [embed, hlt, ↓reduceDIte] at hA hB
              exact ⟨hA, hB⟩
            · simp only [embed, hlt, ↓reduceDIte] at hA
              cases hA }
      have : Nonempty (Fin explicitExpanderDeg) := ⟨⟨0, explicitExpanderDeg_pos⟩⟩
      let R := (lemma_20_cphp_to_restricted_clique_col (m := m) G).trans redEmb
      let D' := R.pullbackTriangleDAG D
      have hL := hLift (cPHPSearch G) D' (R.solvesOn_pullbackTriangleDAG hD)
      rw [R.size_pullbackTriangleDAG D] at hL
      obtain ⟨hw_lo, hw_hi⟩ := theorem_28_cphp_width_bounds G hD0_pos (by omega) hG_exp
      set w : ℕ := relWidth (cPHPSearch G)
      have hw_ge : (k : ℝ) / 96 ≤ (w : ℝ) := by
        have h1 : 1 ≤ k / 24 := Nat.div_pos (by omega) (by omega)
        have h2 : k ≤ 48 * (k / 24) := by omega
        have h2r : (k : ℝ) ≤ 48 * ((k / 24 : ℕ) : ℝ) := by exact_mod_cast h2
        have : (k : ℝ) / 96 ≤ ((2 : ℝ) - 1) * ((k / 24 : ℕ) : ℝ) / 2 := by linarith
        exact this.trans hw_lo
      have hw_le_k : w ≤ k := by omega
      -- Show `Real.log (m * k) ≤ 4 * (encNat k).length` and `m / (A₁₁ * D₀ * w * log(m * k)) ≥ 2`.
      have hlogk_le_len : Real.log (k : ℝ) ≤ ((encNat k).length : ℝ) := by
        have hlen := log2_succ_le_length_encNat (k - 1)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hlen
        have hpow : k ≤ 2 ^ (encNat k).length := by
          have hlt := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (k - 1)
          rw [← Nat.log2_eq_log_two] at hlt
          have hmono := Nat.pow_le_pow_right (by omega : 0 < 2) hlen
          omega
        have hpow_r : (k : ℝ) ≤ (2 : ℝ) ^ (encNat k).length := by exact_mod_cast hpow
        have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < k)) hpow_r
        rw [Real.log_pow] at h1
        have hlog2_le1 : Real.log 2 ≤ 1 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h2 : ((encNat k).length : ℝ) * Real.log 2 ≤ ((encNat k).length : ℝ) :=
          mul_le_of_le_one_right (Nat.cast_nonneg _) hlog2_le1
        exact h1.trans h2
      have hlog_mk_le : Real.log ((m * k : ℕ) : ℝ) ≤ 4 * ((encNat k).length : ℝ) := by
        have hmk_le_k4 : m * k ≤ k ^ 4 := by
          have hlen_le : (encNat k).length ≤ k := length_encNat_le_self k
          have hCm_le : C_m ≤ k := by omega
          dsimp only [m, mParam]
          calc C_m * k * (encNat k).length * k
              ≤ k * k * k * k := by gcongr
            _ = k ^ 4 := by ring
        have hmk_pos : 0 < m * k := Nat.mul_pos hm1 (by omega)
        have h1 : Real.log ((m * k : ℕ) : ℝ) ≤ Real.log ((k : ℝ) ^ 4) :=
          Real.log_le_log (Nat.cast_pos.mpr hmk_pos)
            (by rw [← Nat.cast_pow]; exact Nat.cast_le.mpr hmk_le_k4)
        rw [Real.log_pow, Nat.cast_ofNat] at h1
        linarith
      have hlog_mk_pos : 0 < Real.log ((m * k : ℕ) : ℝ) := by
        have hmk_gt1 : 1 < m * k := by
          have : 1 * 2 ≤ m * k := Nat.mul_le_mul hm1 hk2
          omega
        exact Real.log_pos (Nat.one_lt_cast.mpr hmk_gt1)
      have hw_pos : 0 < (w : ℝ) := lt_of_lt_of_le (by positivity) hw_ge
      have hbase_ge2 : (2 : ℝ) ≤ (m : ℝ) /
          (A₁₁ * (Fintype.card (Fin explicitExpanderDeg) : ℝ) * (w : ℝ) *
            Real.log ((m * k : ℕ) : ℝ)) := by
        simp only [Fintype.card_fin]
        have hD_pos : (0 : ℝ) < (explicitExpanderDeg : ℝ) := by exact_mod_cast hD0_pos
        rw [le_div_iff₀ (by positivity)]
        have hw_kr : (w : ℝ) ≤ (k : ℝ) := by exact_mod_cast hw_le_k
        have hm_eq : (m : ℝ) = (C_m : ℝ) * (k : ℝ) * ((encNat k).length : ℝ) := by
          dsimp only [m, mParam]; push_cast; ring
        calc 2 * (A₁₁ * (explicitExpanderDeg : ℝ) * (w : ℝ) * Real.log ((m * k : ℕ) : ℝ))
            ≤ 2 * (A₁₁ * (D₀ : ℝ) * (k : ℝ) * (4 * ((encNat k).length : ℝ))) := by gcongr
          _ = (8 * A₁₁ * (D₀ : ℝ)) * (k : ℝ) * ((encNat k).length : ℝ) := by ring
          _ ≤ (C_m : ℝ) * (k : ℝ) * ((encNat k).length : ℝ) := by gcongr
          _ = (m : ℝ) := hm_eq.symm
      calc (2 : ℝ) ^ ((k : ℝ) / 96)
          ≤ (2 : ℝ) ^ (w : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hw_ge
        _ = (2 : ℝ) ^ w := Real.rpow_natCast 2 w
        _ ≤ ((m : ℝ) / (A₁₁ * (Fintype.card (Fin explicitExpanderDeg) : ℝ) * (w : ℝ) *
              Real.log ((m * k : ℕ) : ℝ))) ^ w := pow_le_pow_left₀ (by norm_num) hbase_ge2 w
        _ ≤ (D.size : ℝ) := hL
    -- Relate `k` to `(N / (Real.log N)^2)^(1/3)`.
    have hk_ge_N : ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) ^ (1 / 3 : ℝ) / B_const ^ (1 / 3 : ℝ) ≤
        (k : ℝ) :=
      k_ge_of_edgeBudget_succ (by omega) (by omega) hN4 hk_bud hN_lt_succ
    have hexp_le_2 : Real.exp (c * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) ^ (1 / 3 : ℝ)) ≤
        (2 : ℝ) ^ ((k : ℝ) / 384) := by
      have h1 : c * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) ^ (1 / 3 : ℝ) ≤
          ((k : ℝ) / 384) * Real.log 2 := by
        have hB13 : (0 : ℝ) < B_const ^ (1 / 3 : ℝ) := by positivity
        have hlog2_div : (0 : ℝ) ≤ Real.log 2 / 384 := by
          have : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
          positivity
        have hmul := mul_le_mul_of_nonneg_left hk_ge_N hlog2_div
        have heq : Real.log 2 / 384 *
            (((N : ℝ) / (Real.log (N : ℝ)) ^ 2) ^ (1 / 3 : ℝ) / B_const ^ (1 / 3 : ℝ)) =
            c * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) ^ (1 / 3 : ℝ) := by
          dsimp only [c]; ring
        linarith
      calc Real.exp (c * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) ^ (1 / 3 : ℝ))
          ≤ Real.exp (((k : ℝ) / 384) * Real.log 2) := Real.exp_le_exp.mpr h1
        _ = (2 : ℝ) ^ ((k : ℝ) / 384) := by
            rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
    have : NeZero N := ⟨by omega⟩
    constructor
    · -- Monotone real circuits.
      intro C hC
      have h1 := hdag_lb C.toTriangleDAG hC.toTriangleDAG
      rw [C.size_toTriangleDAG] at h1
      have h2 : (2 : ℝ) ^ ((k : ℝ) / 384) ≤ (2 : ℝ) ^ ((k : ℝ) / 96) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
      exact hexp_le_2.trans (h2.trans h1)
    · -- `Cslib` monotone Boolean circuits.
      intro C hC
      have hsep : (monotoneCircuitToReal C).Separates
          {x : Fin N → Bool | List.ofFn x ∈ L} {y : Fin N → Bool | List.ofFn y ∉ L} := by
        constructor
        · intro x hx
          have htrue : C.eval Monotone.interpretation x 0 = true := (hC x).mpr hx
          rw [eval_monotoneCircuitToReal, htrue]; rfl
        · intro y hy
          have hfalse : C.eval Monotone.interpretation y 0 = false :=
            Bool.eq_false_iff.mpr fun h ↦ hy ((hC y).mp h)
          rw [eval_monotoneCircuitToReal, hfalse]; rfl
      have h1 := hdag_lb (monotoneCircuitToReal C).toTriangleDAG hsep.toTriangleDAG
      rw [MonotoneRealCircuit.size_toTriangleDAG, size_monotoneCircuitToReal] at h1
      have h4le : 4 * (2 : ℝ) ^ ((k : ℝ) / 384) ≤ (2 : ℝ) ^ ((k : ℝ) / 96) := by
        have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        rw [h4, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hk384_r : (384 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk384
        linarith
      have hcast : ((3 * C.size + 1 : ℕ) : ℝ) ≤ 4 * ((C.size : ℝ) + 1) := by push_cast; linarith
      linarith

/-- **Theorem 10 (`exp(Ω(N ^ (1 / 3 - ε)))` form)**: For every `ε > 0`, there exist a uniform
monotone language `L ∈ Cslib.Complexity.P encBits` and constants `c > 0`, `N₀ : ℕ` such that for
every `N ≥ N₀`, every monotone real circuit (and every `Cslib` monotone Boolean circuit) computing
the `N`-bit slice of `L` has size at least `Real.exp (c * (N : ℝ) ^ ((1 / 3 : ℝ) - ε))`. -/
theorem theorem_10_monotone_vs_P_eps {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : Set (List Bool)) (c : ℝ) (N₀ : ℕ),
      0 < c ∧
      L ∈ Cslib.Complexity.P encBits ∧
      (∀ w₁ w₂ : List Bool, w₁.length = w₂.length →
        (∀ i : ℕ, w₁.getD i false = true → w₂.getD i false = true) →
        w₁ ∈ L → w₂ ∈ L) ∧
      (∀ {N : ℕ}, N₀ ≤ N →
        (∀ C : MonotoneRealCircuit N,
          C.Separates {x : Fin N → Bool | List.ofFn x ∈ L}
            {y : Fin N → Bool | List.ofFn y ∉ L} →
          Real.exp (c * (N : ℝ) ^ ((1 / 3 : ℝ) - ε)) ≤ (C.size : ℝ)) ∧
        (∀ C : Circuit Monotone.signature N 1,
          (∀ x : Fin N → Bool, C.eval Monotone.interpretation x 0 = true ↔ List.ofFn x ∈ L) →
          Real.exp (c * (N : ℝ) ^ ((1 / 3 : ℝ) - ε)) ≤ (C.size : ℝ) + 1)) := by
  obtain ⟨L, c, N₁, hc_pos, hLP, hLmono, hLlb⟩ := theorem_10_monotone_vs_P
  let t : ℝ := 3 * ε / 4
  have ht_pos : 0 < t := by positivity
  let N₀ : ℕ := max (max N₁ 4) (Nat.ceil ((1 / t) ^ (1 / t)))
  refine ⟨L, c, N₀, hc_pos, hLP, hLmono, fun {N} hN ↦ ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN4 : 4 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlog_le : Real.log (N : ℝ) ≤ (N : ℝ) ^ (3 * ε / 2) := by
    have h1 : Real.log ((N : ℝ) ^ t) ≤ (N : ℝ) ^ t := by
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hN_pos t)]
    rw [Real.log_rpow hN_pos] at h1
    have h2 : Real.log (N : ℝ) ≤ (1 / t) * (N : ℝ) ^ t := by
      have := (le_div_iff₀ ht_pos).mpr (by linarith : Real.log (N : ℝ) * t ≤ (N : ℝ) ^ t)
      linarith [show (N : ℝ) ^ t / t = (1 / t) * (N : ℝ) ^ t by ring]
    have h3 : 1 / t ≤ (N : ℝ) ^ t := by
      have hceil : (1 / t) ^ (1 / t) ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hN)
      have hp := Real.rpow_le_rpow (by positivity) hceil ht_pos.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel ht_pos.ne', Real.rpow_one] at hp
      exact hp
    calc Real.log (N : ℝ) ≤ (1 / t) * (N : ℝ) ^ t := h2
      _ ≤ (N : ℝ) ^ t * (N : ℝ) ^ t := by gcongr
      _ = (N : ℝ) ^ (t + t) := (Real.rpow_add hN_pos t t).symm
      _ = (N : ℝ) ^ (3 * ε / 2) := by congr 1; dsimp [t]; ring
  have hstep : (N : ℝ) ^ ((1 / 3 : ℝ) - ε) ≤ ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) ^ (1 / 3 : ℝ) := by
    have hlog2 : (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) ^ (3 * ε) := by
      calc (Real.log (N : ℝ)) ^ 2 ≤ ((N : ℝ) ^ (3 * ε / 2)) ^ 2 :=
            pow_le_pow_left₀ hlog_pos.le hlog_le 2
        _ = (N : ℝ) ^ (3 * ε) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; congr 1; ring
    have hdiv : (N : ℝ) ^ (1 - 3 * ε) ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      calc (N : ℝ) ^ (1 - 3 * ε) * (Real.log (N : ℝ)) ^ 2
          ≤ (N : ℝ) ^ (1 - 3 * ε) * (N : ℝ) ^ (3 * ε) :=
            mul_le_mul_of_nonneg_left hlog2 (Real.rpow_nonneg hN_pos.le _)
        _ = (N : ℝ) ^ (1 - 3 * ε + 3 * ε) := (Real.rpow_add hN_pos _ _).symm
        _ = (N : ℝ) := by ring_nf; exact Real.rpow_one _
    calc (N : ℝ) ^ ((1 / 3 : ℝ) - ε)
        = ((N : ℝ) ^ (1 - 3 * ε)) ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_mul hN_pos.le]; congr 1; ring
      _ ≤ ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hN_pos.le _) hdiv (by norm_num)
  have hexp_le : Real.exp (c * (N : ℝ) ^ ((1 / 3 : ℝ) - ε)) ≤
      Real.exp (c * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) ^ (1 / 3 : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hstep hc_pos.le)
  exact ⟨fun C hC ↦ hexp_le.trans ((hLlb hN1).1 C hC),
    fun C hC ↦ hexp_le.trans ((hLlb hN1).2 C hC)⟩

end Papers.lipics_ccc_2025_36
