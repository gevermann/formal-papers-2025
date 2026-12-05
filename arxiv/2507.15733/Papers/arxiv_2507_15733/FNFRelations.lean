module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dietrich Kuske, "The theory of reachability
   in trace-pushdown systems", arXiv:2507.15733, https://arxiv.org/abs/2507.15733, DOI:
   https://doi.org/10.46298/fi.16091. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2507_15733.FNFRational
import Cslib.Computability.Languages.RegularLanguage
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith

/-!
# Lemma `L-fnf-sr` and Corollary `C-recognizable->fnf-automatic`

This module formalizes **Lemma `L-fnf-sr`** (`main.tex` lines 1049–1264) and
**Corollary `C-recognizable->fnf-automatic`** (`main.tex` lines 1270–1285) from Section 3
of Dietrich Kuske, *The theory of reachability in trace-pushdown systems*
(`arXiv:2507.15733`), including the effective `FinNFA` constructions `fnfSRRightNFA`,
`fnfSRNFA`, and `recToFNFNFA`.
-/

public section

namespace Papers.arxiv_2507_15733

universe u

namespace FinNFA

/-! ### Effective `FinNFA` Construction for Lemma `L-fnf-sr` (`main.tex` L1049–1264) -/

/-- Raw 4-tuple NFA for `ℜ · (𝒦 × {1})` (`main.tex` lines 1138–1163), before intersecting with
`efnfTupleNFA 2`. -/
def fnfSRRightRawNFA (S M : ℕ) (dep : ℕ → ℕ → Bool)
    (indepMask : ℕ → ℕ) (maskToIdx : ℕ → ℕ) (A₁ A₂ : FinNFA) : FinNFA :=
  let numM := 2 ^ S
  let Q₁ := A₁.numStates
  let Q₂ := A₂.numStates
  let init' :=
    A₁.validInit.flatMap fun p₁ =>
      A₂.validInit.map fun p₂ =>
        enc4 numM Q₁ Q₂ (fullMask S) p₁ p₂ 0
  let trans' :=
    (List.range numM).flatMap fun x₁ =>
      (List.range numM).flatMap fun x₂ =>
        A₁.validTrans.flatMap fun t₁ =>
          (List.range Q₂).flatMap fun p₂ =>
            (List.range M).flatMap fun idxA =>
              (List.range M).flatMap fun idxC =>
                (List.range M).flatMap fun idxB =>
                  let mA := indepMask idxA
                  let mB := indepMask idxB
                  let mDiff := sdiffMask S mA mB
                  let idxDiff := maskToIdx mDiff
                  if isSubsetMask S mB mA = true ∧
                      depSubsetMask S dep x₁ mDiff = true ∧
                      t₁.2.1 = idxDiff + M * idxC ∧
                      indepMasks S dep x₂ mDiff = true then
                    (reachPermStates S A₂ mB p₂).map fun q₂ =>
                      (enc4 numM Q₁ Q₂ x₁ t₁.1 p₂ x₂,
                        idxA + M * idxC,
                        enc4 numM Q₁ Q₂ mDiff t₁.2.2 q₂ (unionMask S x₂ mB))
                  else []
  let accept' :=
    (List.range numM).flatMap fun y₁ =>
      A₁.validAccept.flatMap fun q₁ =>
        A₂.validAccept.flatMap fun q₂ =>
          (List.range numM).map fun y₂ =>
            enc4 numM Q₁ Q₂ y₁ q₁ q₂ y₂
  ⟨numM * Q₁ * Q₂ * numM, init', trans', accept'⟩

/-- Complete effective `FinNFA` for `ℜ · (𝒦 × {1})`. -/
def fnfSRRightNFA (S M : ℕ) (dep : ℕ → ℕ → Bool) (efnfStep : ℕ → ℕ → Bool)
    (indepMask : ℕ → ℕ) (maskToIdx : ℕ → ℕ) (A₁ A₂ : FinNFA) : FinNFA :=
  (fnfSRRightRawNFA S M dep indepMask maskToIdx A₁ A₂).inter (efnfTupleNFA M efnfStep 2)

/-- Complete effective `FinNFA` for `ℜ · (𝒦 × 𝔏)` (`main.tex` lines 1060–1068):
`(ℜ · (𝒦 × {1})) ∘ (Id_𝕄 · (𝔏 × {1}))⁻¹`. -/
def fnfSRNFA (S M emptyIdx : ℕ) (dep : ℕ → ℕ → Bool) (efnfStep : ℕ → ℕ → Bool)
    (indepMask : ℕ → ℕ) (maskToIdx : ℕ → ℕ) (A_R A_K A_L : FinNFA) : FinNFA :=
  let left := fnfSRRightNFA S M dep efnfStep indepMask maskToIdx A_R A_K
  let right :=
    invRelNFA M 2 (fnfSRRightNFA S M dep efnfStep indepMask maskToIdx (idRelNFA M efnfStep) A_L)
  compRelNFA M emptyIdx left right

/-- Effective `FinNFA` converting a recognizable trace language `𝔏` (accepted by `A_L`) into an
fnf-automatic 1-track `FinNFA` (`Corollary C-recognizable->fnf-automatic`, `main.tex` L1275–1280).
-/
def recToFNFNFA (S M emptyIdx : ℕ) (dep : ℕ → ℕ → Bool) (efnfStep : ℕ → ℕ → Bool)
    (indepMask : ℕ → ℕ) (maskToIdx : ℕ → ℕ) (A_L : FinNFA) : FinNFA :=
  let pairNFA := fnfSRRightNFA S M dep efnfStep indepMask maskToIdx (onePairNFA M emptyIdx) A_L
  projLastNFA M 1 emptyIdx pairNFA

/-! ### Primitive Recursiveness of `fnfSRRightNFA`, `fnfSRNFA`, and `recToFNFNFA` -/

theorem primrec_fnfSRRightRawNFA {α : Type*} [Primcodable α]
    {S M : α → ℕ} {dep : α → ℕ → ℕ → Bool}
    {indepMask maskToIdx : α → ℕ → ℕ} {A₁ A₂ : α → FinNFA}
    (hS : Primrec S) (hM : Primrec M)
    (hdep : Primrec fun p : α × ℕ × ℕ => dep p.1 p.2.1 p.2.2)
    (hind : Primrec₂ indepMask) (hidx : Primrec₂ maskToIdx)
    (hA₁ : Primrec A₁) (hA₂ : Primrec A₂) :
    Primrec fun a => fnfSRRightRawNFA (S a) (M a) (dep a) (indepMask a) (maskToIdx a)
      (A₁ a) (A₂ a) := by
  have hnumM : Primrec fun a => 2 ^ S a := primrec₂_nat_pow.comp (Primrec.const 2) hS
  have hQ₁ : Primrec fun a => (A₁ a).numStates := primrec_numStates.comp hA₁
  have hQ₂ : Primrec fun a => (A₂ a).numStates := primrec_numStates.comp hA₂
  have hinit : Primrec fun a =>
      (A₁ a).validInit.flatMap fun p₁ =>
        (A₂ a).validInit.map fun p₂ =>
          enc4 (2 ^ S a) (A₁ a).numStates (A₂ a).numStates (fullMask (S a)) p₁ p₂ 0 :=
    Primrec.list_flatMap (primrec_validInit.comp hA₁)
      (Primrec.list_map (primrec_validInit.comp (hA₂.comp Primrec.fst))
        (primrec_enc4 (hnumM.comp (Primrec.fst.comp Primrec.fst))
          (hQ₁.comp (Primrec.fst.comp Primrec.fst)) (hQ₂.comp (Primrec.fst.comp Primrec.fst))
          (primrec_fullMask.comp (hS.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.snd.comp Primrec.fst) Primrec.snd (Primrec.const 0)).to₂).to₂
  have hacc : Primrec fun a =>
      (List.range (2 ^ S a)).flatMap fun y₁ =>
        (A₁ a).validAccept.flatMap fun q₁ =>
          (A₂ a).validAccept.flatMap fun q₂ =>
            (List.range (2 ^ S a)).map fun y₂ =>
              enc4 (2 ^ S a) (A₁ a).numStates (A₂ a).numStates y₁ q₁ q₂ y₂ :=
    Primrec.list_flatMap (Primrec.list_range.comp hnumM)
      (Primrec.list_flatMap (primrec_validAccept.comp (hA₁.comp Primrec.fst))
        (Primrec.list_flatMap
          (primrec_validAccept.comp (hA₂.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.list_map
            (Primrec.list_range.comp (hnumM.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
            (primrec_enc4
              (hnumM.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
              (hQ₁.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
              (hQ₂.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
              (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
              (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
              (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂).to₂).to₂
  let step : α × ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) → List (ℕ × ℕ × ℕ) :=
    fun z =>
      let a := z.1
      let x₁ := z.2.1.1
      let x₂ := z.2.1.2.1
      let p₂ := z.2.1.2.2
      let t₁ := z.2.2.1
      let idxA := z.2.2.2.1
      let idxC := z.2.2.2.2.1
      let idxB := z.2.2.2.2.2
      let mA := indepMask a idxA
      let mB := indepMask a idxB
      let mDiff := sdiffMask (S a) mA mB
      let idxDiff := maskToIdx a mDiff
      if isSubsetMask (S a) mB mA = true ∧
          depSubsetMask (S a) (dep a) x₁ mDiff = true ∧
          t₁.2.1 = idxDiff + M a * idxC ∧
          indepMasks (S a) (dep a) x₂ mDiff = true then
        (reachPermStates (S a) (A₂ a) mB p₂).map fun q₂ =>
          (enc4 (2 ^ S a) (A₁ a).numStates (A₂ a).numStates x₁ t₁.1 p₂ x₂,
            idxA + M a * idxC,
            enc4 (2 ^ S a) (A₁ a).numStates (A₂ a).numStates mDiff t₁.2.2 q₂
              (unionMask (S a) x₂ mB))
      else []
  have hstep : Primrec step := by
    let Z := α × ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))
    have ha : Primrec fun z : Z => z.1 := Primrec.fst
    have hx₁ : Primrec fun z : Z => z.2.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
    have hx₂ : Primrec fun z : Z => z.2.1.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
    have hp₂ : Primrec fun z : Z => z.2.1.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
    have ht₁ : Primrec fun z : Z => z.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have hidxA : Primrec fun z : Z => z.2.2.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    have hidxC : Primrec fun z : Z => z.2.2.2.2.1 :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    have hidxB : Primrec fun z : Z => z.2.2.2.2.2 :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    have hmA := hind.comp ha hidxA
    have hmB := hind.comp ha hidxB
    have hmDiff := primrec_sdiffMask (hS.comp ha) hmA hmB
    have hidxDiff := hidx.comp ha hmDiff
    have hdepZ : Primrec fun p : Z × ℕ × ℕ => dep p.1.1 p.2.1 p.2.2 :=
      hdep.comp ((ha.comp Primrec.fst).pair Primrec.snd)
    have hcond : PrimrecPred fun z : Z =>
        isSubsetMask (S z.1) (indepMask z.1 z.2.2.2.2.2) (indepMask z.1 z.2.2.2.1) = true ∧
          depSubsetMask (S z.1) (dep z.1) z.2.1.1
            (sdiffMask (S z.1) (indepMask z.1 z.2.2.2.1) (indepMask z.1 z.2.2.2.2.2)) = true ∧
          z.2.2.1.2.1 = maskToIdx z.1
            (sdiffMask (S z.1) (indepMask z.1 z.2.2.2.1) (indepMask z.1 z.2.2.2.2.2)) +
              M z.1 * z.2.2.2.2.1 ∧
          indepMasks (S z.1) (dep z.1) z.2.1.2.1
            (sdiffMask (S z.1) (indepMask z.1 z.2.2.2.1) (indepMask z.1 z.2.2.2.2.2)) = true :=
      PrimrecPred.and (Primrec.eq.comp (primrec_isSubsetMask (hS.comp ha) hmB hmA)
          (Primrec.const true))
        (PrimrecPred.and
          (Primrec.eq.comp (primrec_depSubsetMask (hS.comp ha) hdepZ hx₁ hmDiff)
            (Primrec.const true))
          (PrimrecPred.and
            (Primrec.eq.comp (Primrec.fst.comp (Primrec.snd.comp ht₁))
              (Primrec.nat_add.comp hidxDiff (Primrec.nat_mul.comp (hM.comp ha) hidxC)))
            (Primrec.eq.comp (primrec_indepMasks (hS.comp ha) hdepZ hx₂ hmDiff)
              (Primrec.const true))))
    have hbody : Primrec fun z : Z =>
        (reachPermStates (S z.1) (A₂ z.1) (indepMask z.1 z.2.2.2.2.2) z.2.1.2.2).map fun q₂ =>
          (enc4 (2 ^ S z.1) (A₁ z.1).numStates (A₂ z.1).numStates z.2.1.1 z.2.2.1.1 z.2.1.2.2
              z.2.1.2.1,
            z.2.2.2.1 + M z.1 * z.2.2.2.2.1,
            enc4 (2 ^ S z.1) (A₁ z.1).numStates (A₂ z.1).numStates
              (sdiffMask (S z.1) (indepMask z.1 z.2.2.2.1) (indepMask z.1 z.2.2.2.2.2))
              z.2.2.1.2.2 q₂
              (unionMask (S z.1) z.2.1.2.1 (indepMask z.1 z.2.2.2.2.2))) :=
      Primrec.list_map (primrec_reachPermStates (hS.comp ha) (hA₂.comp ha) hmB hp₂)
        ((primrec_enc4 (hnumM.comp (ha.comp Primrec.fst)) (hQ₁.comp (ha.comp Primrec.fst))
            (hQ₂.comp (ha.comp Primrec.fst)) (hx₁.comp Primrec.fst)
            (Primrec.fst.comp (ht₁.comp Primrec.fst)) (hp₂.comp Primrec.fst)
            (hx₂.comp Primrec.fst)).pair
          ((Primrec.nat_add.comp (hidxA.comp Primrec.fst)
              (Primrec.nat_mul.comp (hM.comp (ha.comp Primrec.fst))
                (hidxC.comp Primrec.fst))).pair
            (primrec_enc4 (hnumM.comp (ha.comp Primrec.fst)) (hQ₁.comp (ha.comp Primrec.fst))
              (hQ₂.comp (ha.comp Primrec.fst)) (hmDiff.comp Primrec.fst)
              (Primrec.snd.comp (Primrec.snd.comp (ht₁.comp Primrec.fst))) Primrec.snd
              (primrec_unionMask (hS.comp (ha.comp Primrec.fst)) (hx₂.comp Primrec.fst)
                (hmB.comp Primrec.fst))))).to₂
    exact Primrec.ite hcond hbody (Primrec.const [])
  have hL1 : Primrec fun a =>
      (List.range (2 ^ S a)).flatMap fun x₁ =>
        (List.range (2 ^ S a)).map fun x₂ => (x₁, x₂) :=
    Primrec.list_flatMap (Primrec.list_range.comp hnumM)
      (Primrec.list_map (Primrec.list_range.comp (hnumM.comp Primrec.fst))
        ((Primrec.snd.comp Primrec.fst).pair Primrec.snd).to₂).to₂
  have hL2 : Primrec fun a =>
      (A₁ a).validTrans.flatMap fun t₁ =>
        (List.range (A₂ a).numStates).map fun p₂ => (t₁, p₂) :=
    Primrec.list_flatMap (primrec_validTrans.comp hA₁)
      (Primrec.list_map (Primrec.list_range.comp (hQ₂.comp Primrec.fst))
        ((Primrec.snd.comp Primrec.fst).pair Primrec.snd).to₂).to₂
  have hL3 : Primrec fun a =>
      (List.range (M a)).flatMap fun idxA =>
        (List.range (M a)).flatMap fun idxC =>
          (List.range (M a)).map fun idxB => (idxA, idxC, idxB) :=
    Primrec.list_flatMap (Primrec.list_range.comp hM)
      (Primrec.list_flatMap (Primrec.list_range.comp (hM.comp Primrec.fst))
        (Primrec.list_map (Primrec.list_range.comp (hM.comp (Primrec.fst.comp Primrec.fst)))
          ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair
            ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)).to₂).to₂).to₂
  have hL12 : Primrec fun a =>
      ((List.range (2 ^ S a)).flatMap fun x₁ =>
        (List.range (2 ^ S a)).map fun x₂ => (x₁, x₂)).flatMap fun p1 =>
          ((A₁ a).validTrans.flatMap fun t₁ =>
            (List.range (A₂ a).numStates).map fun p₂ => (t₁, p₂)).map fun p2 =>
              ((p1.1, p1.2, p2.2), p2.1) :=
    Primrec.list_flatMap hL1
      (Primrec.list_map (hL2.comp Primrec.fst)
        ((((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
            ((Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair
              (Primrec.snd.comp Primrec.snd))).pair
          (Primrec.fst.comp Primrec.snd))).to₂).to₂
  have hLall : Primrec fun a =>
      (((List.range (2 ^ S a)).flatMap fun x₁ =>
        (List.range (2 ^ S a)).map fun x₂ => (x₁, x₂)).flatMap fun p1 =>
          ((A₁ a).validTrans.flatMap fun t₁ =>
            (List.range (A₂ a).numStates).map fun p₂ => (t₁, p₂)).map fun p2 =>
              ((p1.1, p1.2, p2.2), p2.1)).flatMap fun q1 =>
                ((List.range (M a)).flatMap fun idxA =>
                  (List.range (M a)).flatMap fun idxC =>
                    (List.range (M a)).map fun idxB => (idxA, idxC, idxB)).map fun q2 =>
                      (q1.1, q1.2, q2) :=
    Primrec.list_flatMap hL12
      (Primrec.list_map (hL3.comp Primrec.fst)
        ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
          ((Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)).to₂).to₂
  have htrans : Primrec fun a =>
      (List.range (2 ^ S a)).flatMap fun x₁ =>
        (List.range (2 ^ S a)).flatMap fun x₂ =>
          (A₁ a).validTrans.flatMap fun t₁ =>
            (List.range (A₂ a).numStates).flatMap fun p₂ =>
              (List.range (M a)).flatMap fun idxA =>
                (List.range (M a)).flatMap fun idxC =>
                  (List.range (M a)).flatMap fun idxB =>
                    step (a, (x₁, x₂, p₂), t₁, (idxA, idxC, idxB)) := by
    refine Primrec.of_eq (Primrec.list_flatMap hLall hstep.to₂) fun a => ?_
    simp [List.flatMap_assoc, List.flatMap_map]
  exact primrec_mk
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp hnumM hQ₁) hQ₂) hnumM)
    hinit htrans hacc

theorem primrec_fnfSRRightNFA {α : Type*} [Primcodable α]
    {S M : α → ℕ} {dep efnfStep : α → ℕ → ℕ → Bool}
    {indepMask maskToIdx : α → ℕ → ℕ} {A₁ A₂ : α → FinNFA}
    (hS : Primrec S) (hM : Primrec M)
    (hdep : Primrec fun p : α × ℕ × ℕ => dep p.1 p.2.1 p.2.2)
    (hefnf : Primrec fun p : α × ℕ × ℕ => efnfStep p.1 p.2.1 p.2.2)
    (hind : Primrec₂ indepMask) (hidx : Primrec₂ maskToIdx)
    (hA₁ : Primrec A₁) (hA₂ : Primrec A₂) :
    Primrec fun a => fnfSRRightNFA (S a) (M a) (dep a) (efnfStep a) (indepMask a) (maskToIdx a)
      (A₁ a) (A₂ a) :=
  primrec₂_inter.comp (primrec_fnfSRRightRawNFA hS hM hdep hind hidx hA₁ hA₂)
    (primrec_efnfTupleNFA hM hefnf (Primrec.const 2))

theorem primrec_fnfSRNFA {α : Type*} [Primcodable α]
    {S M emptyIdx : α → ℕ} {dep efnfStep : α → ℕ → ℕ → Bool}
    {indepMask maskToIdx : α → ℕ → ℕ} {A_R A_K A_L : α → FinNFA}
    (hS : Primrec S) (hM : Primrec M) (he : Primrec emptyIdx)
    (hdep : Primrec fun p : α × ℕ × ℕ => dep p.1 p.2.1 p.2.2)
    (hefnf : Primrec fun p : α × ℕ × ℕ => efnfStep p.1 p.2.1 p.2.2)
    (hind : Primrec₂ indepMask) (hidx : Primrec₂ maskToIdx)
    (hR : Primrec A_R) (hK : Primrec A_K) (hL : Primrec A_L) :
    Primrec fun a => fnfSRNFA (S a) (M a) (emptyIdx a) (dep a) (efnfStep a)
      (indepMask a) (maskToIdx a) (A_R a) (A_K a) (A_L a) :=
  primrec_compRelNFA hM he
    (primrec_fnfSRRightNFA hS hM hdep hefnf hind hidx hR hK)
    (primrec_invRelNFA hM (Primrec.const 2)
      (primrec_fnfSRRightNFA hS hM hdep hefnf hind hidx (primrec_idRelNFA hM hefnf) hL))

theorem primrec_recToFNFNFA {α : Type*} [Primcodable α]
    {S M emptyIdx : α → ℕ} {dep efnfStep : α → ℕ → ℕ → Bool}
    {indepMask maskToIdx : α → ℕ → ℕ} {A_L : α → FinNFA}
    (hS : Primrec S) (hM : Primrec M) (he : Primrec emptyIdx)
    (hdep : Primrec fun p : α × ℕ × ℕ => dep p.1 p.2.1 p.2.2)
    (hefnf : Primrec fun p : α × ℕ × ℕ => efnfStep p.1 p.2.1 p.2.2)
    (hind : Primrec₂ indepMask) (hidx : Primrec₂ maskToIdx) (hL : Primrec A_L) :
    Primrec fun a => recToFNFNFA (S a) (M a) (emptyIdx a) (dep a) (efnfStep a)
      (indepMask a) (maskToIdx a) (A_L a) :=
  primrec_projLastNFA hM (Primrec.const 1) he
    (primrec_fnfSRRightNFA hS hM hdep hefnf hind hidx (primrec₂_onePairNFA.comp hM he) hL)

end FinNFA

namespace DependenceAlphabet

variable {α : Type u} (D : DependenceAlphabet α)

/-! ### Lemma `L-fnf-sr` (`main.tex` L1049–1264) and Corollary `C-recognizable->fnf-automatic` -/

/-- Recursive `eFNF` predicate seeded by a preceding alphabet `X₁`. -/
private def IsEFNFAfter (X₁ : Finset α) : List (IndepSet D) → Prop
  | [] => True
  | A :: As => (A.toFinset : Set α) ⊆ D.depSet (X₁ : Set α) ∧ IsEFNFAfter A.toFinset As

private theorem isEFNFAfter_cons (A : IndepSet D) (As : List (IndepSet D)) :
    D.IsEFNFAfter A.toFinset As ↔ D.IsEFNF (A :: As) := by
  induction As generalizing A with
  | nil =>
    simp [IsEFNFAfter, D.isEFNF_singleton]
  | cons B Bs ih =>
    rw [IsEFNFAfter, D.isEFNF_cons_cons, ih B]

private theorem isEFNFAfter_univ [Fintype α] (W : List (IndepSet D)) :
    D.IsEFNFAfter Finset.univ W ↔ D.IsEFNF W := by
  cases W with
  | nil => simp [IsEFNFAfter, D.isEFNF_nil]
  | cons A As =>
    rw [IsEFNFAfter, D.isEFNFAfter_cons]
    have hsub : (A.toFinset : Set α) ⊆ D.depSet ((Finset.univ : Finset α) : Set α) := by
      intro x _
      exact (D.mem_depSet).mpr ⟨x, by simp, D.refl x⟩
    exact ⟨And.right, fun h => ⟨hsub, h⟩⟩

/-- Recursive independence invariant seeded by accumulated guessed letters `X₂`. -/
private def IndepAfter [DecidableEq α] (X₂ : Finset α) :
    List (IndepSet D × IndepSet D) → Prop
  | [] => True
  | (A, B) :: rest =>
      D.SetIndep (X₂ : Set α) ((A.sdiff B.toFinset).toFinset : Set α) ∧
      IndepAfter (X₂ ∪ B.toFinset) rest

private theorem indepAfter_iff [DecidableEq α] (X₂ : Finset α)
    (L : List (IndepSet D × IndepSet D)) :
    D.IndepAfter X₂ L ↔
      (∀ (j : ℕ) (hj : j < L.length),
        D.SetIndep (X₂ : Set α) ((L[j].1.sdiff L[j].2.toFinset).toFinset : Set α)) ∧
      (∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j →
        D.SetIndep (L[i].2.toFinset : Set α)
          ((L[j].1.sdiff L[j].2.toFinset).toFinset : Set α)) := by
  induction L generalizing X₂ with
  | nil => simp [IndepAfter]
  | cons p rest ih =>
    rcases p with ⟨A, B⟩
    rw [IndepAfter, ih (X₂ ∪ B.toFinset)]
    constructor
    · rintro ⟨h0, h1, h2⟩
      refine ⟨fun j hj => ?_, fun i j hi hj hij => ?_⟩
      · cases j with
        | zero => exact h0
        | succ j' =>
          have h := h1 j' (by simpa using hj)
          rw [D.setIndep_iff] at h ⊢
          intro x hx y hy
          exact h x (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp hx))) y hy
      · cases i with
        | zero =>
          cases j with
          | zero => omega
          | succ j' =>
            have h := h1 j' (by simpa using hj)
            rw [D.setIndep_iff] at h ⊢
            intro x hx y hy
            exact h x (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_coe.mp hx))) y hy
        | succ i' =>
          cases j with
          | zero => omega
          | succ j' => exact h2 i' j' (by simpa using hi) (by simpa using hj) (by omega)
    · rintro ⟨h1, h2⟩
      refine ⟨h1 0 (by simp), fun j hj => ?_, fun i j hi hj hij => ?_⟩
      · rw [D.setIndep_iff]
        intro x hx y hy
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxX | hxB
        · exact (D.setIndep_iff.mp (h1 (j + 1) (by simpa using hj))) x hxX y hy
        · exact (D.setIndep_iff.mp (h2 0 (j + 1) (by simp) (by simpa using hj)
            (Nat.zero_lt_succ j))) x hxB y hy
      · exact h2 (i + 1) (j + 1) (by simpa using hi) (by simpa using hj) (Nat.succ_lt_succ hij)

private theorem toTrace_eq_indepSet_iff {B : IndepSet D} {w : List α} :
    D.toTrace w = B.toTrace ↔ w.Nodup ∧ ∀ a, a ∈ w ↔ a ∈ B.toFinset := by
  classical
  constructor
  · intro h
    have hcnt : ∀ a : α, w.count a = if a ∈ B.toFinset then 1 else 0 := by
      intro a
      have hc := congrArg (fun t => D.traceCount t a) h
      rw [D.traceCount_toTrace, IndepSet.traceCount_toTrace] at hc
      exact hc
    refine ⟨List.nodup_iff_count_le_one.mpr fun a => ?_, fun a => ?_⟩
    · rw [hcnt a]; split_ifs <;> omega
    · rw [← List.count_pos_iff, hcnt a]
      split_ifs with ha <;> simp [ha]
  · rintro ⟨hnodup, hmem⟩
    exact IndepSet.toTrace_eq_of_nodup D hnodup hmem

/-- `AcceptsTrace` specifies that `A : FinNFA` accepts `{w | [w] ∈ K}` under `eα : α ≃ Fin S`. -/
def AcceptsTrace {S : ℕ} (eα : α ≃ Fin S) (A : FinNFA) (K : Set D.TraceMonoid) : Prop :=
  ∀ w : List α, D.toTrace w ∈ K ↔ w.map (fun a => (eα a).val) ∈ A.accepts

/-- Characterization of `AcceptsTrace`. -/
theorem acceptsTrace_iff {S : ℕ} {eα : α ≃ Fin S} {A : FinNFA} {K : Set D.TraceMonoid} :
    D.AcceptsTrace eα A K ↔
      ∀ w : List α, D.toTrace w ∈ K ↔ w.map (fun a => (eα a).val) ∈ A.accepts :=
  Iff.rfl

/-- Every recognizable trace language over a finite alphabet is accepted by some `FinNFA`. -/
theorem exists_finNFA_of_isRecognizable [Finite α] {S : ℕ} (eα : α ≃ Fin S)
    {K : Set D.TraceMonoid} (hK : D.IsRecognizable K) :
    ∃ A : FinNFA, D.AcceptsTrace eα A K := by
  let enc : α ↪ ℕ := ⟨fun a => (eα a).val, fun _ _ h => eα.injective (Fin.ext h)⟩
  obtain ⟨A, hA⟩ := FinNFA.exists_finNFA_of_isRegular enc (D.isRecognizable_iff.mp hK)
  refine ⟨A, fun w => ?_⟩
  have h := hA w
  rw [D.mem_tracePreimage] at h
  exact h

/-- Any trace language accepted by a `FinNFA` is recognizable. -/
theorem AcceptsTrace.isRecognizable {S : ℕ} {eα : α ≃ Fin S} {A : FinNFA}
    {K : Set D.TraceMonoid} (h : D.AcceptsTrace eα A K) :
    D.IsRecognizable K := by
  have heq : D.tracePreimage K = List.map (fun a => (eα a).val) ⁻¹' A.accepts := by
    ext w
    rw [D.mem_tracePreimage]
    exact h w
  rw [D.isRecognizable_iff, heq]
  exact A.isRegular_comap _

/-- Boolean dependence table derived from `eα : α ≃ Fin S`. -/
def depFn [DecidableRel D.rel] {S : ℕ} (eα : α ≃ Fin S) (a b : ℕ) : Bool :=
  if ha : a < S then
    if hb : b < S then decide (D.rel (eα.symm ⟨a, ha⟩) (eα.symm ⟨b, hb⟩)) else false
  else false

/-- Bitmask lookup for encoded independent sets `< M`. -/
def indepMaskFn [DecidableEq α] {S M : ℕ} (eα : α ≃ Fin S) (e : IndepSet D ≃ Fin M)
    (idx : ℕ) : ℕ :=
  if h : idx < M then FinNFA.maskOfFinset eα (e.symm ⟨idx, h⟩).toFinset else 0

/-- Reverse lookup from bitmask `< 2 ^ S` to independent-set index `< M`. -/
def maskToIdxFn [DecidableEq α] {S M : ℕ} (eα : α ≃ Fin S) (e : IndepSet D ≃ Fin M)
    (m : ℕ) : ℕ :=
  ((List.range M).find? (fun idx => decide (D.indepMaskFn eα e idx = m))).getD 0

theorem depFn_apply [DecidableRel D.rel] {S : ℕ} (eα : α ≃ Fin S) (a b : α) :
    D.depFn eα (eα a).val (eα b).val = decide (D.rel a b) := by
  simp [depFn, (eα a).isLt, (eα b).isLt]

/-- Full boolean specification of `depFn`, including out-of-range indices. -/
theorem depFn_eq_true_iff [DecidableRel D.rel] {S : ℕ} (eα : α ≃ Fin S) (a b : ℕ) :
    D.depFn eα a b = true ↔
      ∃ ha : a < S, ∃ hb : b < S, D.rel (eα.symm ⟨a, ha⟩) (eα.symm ⟨b, hb⟩) := by
  unfold depFn
  split_ifs with ha hb
  · simp [ha, hb]
  · simp [ha, hb]
  · simp [ha]

/-- Full equation for `indepMaskFn`. -/
theorem indepMaskFn_eq [DecidableEq α] {S M : ℕ} (eα : α ≃ Fin S) (e : IndepSet D ≃ Fin M)
    (idx : ℕ) :
    D.indepMaskFn eα e idx =
      if h : idx < M then FinNFA.maskOfFinset eα (e.symm ⟨idx, h⟩).toFinset else 0 := by rfl

/-- Full equation for `maskToIdxFn`. -/
theorem maskToIdxFn_eq [DecidableEq α] {S M : ℕ} (eα : α ≃ Fin S) (e : IndepSet D ≃ Fin M)
    (m : ℕ) :
    D.maskToIdxFn eα e m =
      ((List.range M).find? (fun idx => decide (D.indepMaskFn eα e idx = m))).getD 0 := by rfl

private theorem indepMaskFn_apply [DecidableEq α] {S M : ℕ} (eα : α ≃ Fin S)
    (e : IndepSet D ≃ Fin M) (A : IndepSet D) :
    D.indepMaskFn eα e (e A).val = FinNFA.maskOfFinset eα A.toFinset := by
  simp [indepMaskFn, (e A).isLt]

private theorem maskToIdxFn_apply [DecidableEq α] {S M : ℕ} (eα : α ≃ Fin S)
    (e : IndepSet D ≃ Fin M) (A : IndepSet D) :
    D.maskToIdxFn eα e (FinNFA.maskOfFinset eα A.toFinset) = (e A).val := by
  unfold maskToIdxFn
  have hex : ∃ idx ∈ List.range M, decide (D.indepMaskFn eα e idx =
      FinNFA.maskOfFinset eα A.toFinset) = true :=
    ⟨(e A).val, List.mem_range.mpr (e A).isLt, by simp [D.indepMaskFn_apply]⟩
  obtain ⟨idx, hfind⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  rw [hfind, Option.getD_some]
  have hmem := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
  have hpred := List.find?_some hfind
  rw [decide_eq_true_eq] at hpred
  simp only [indepMaskFn, hmem, ↓reduceDIte] at hpred
  have hset : (e.symm ⟨idx, hmem⟩).toFinset = A.toFinset := FinNFA.maskOfFinset_inj eα hpred
  have heqA : e.symm ⟨idx, hmem⟩ = A := IndepSet.ext hset
  have := congrArg (fun X => (e X).val) heqA
  simpa using this

/-- Binary trace relation concatenation `ℜ · (𝒦 × 𝔏)` (`main.tex` line 1053). -/
def relConcat (R : Set (D.TraceMonoid × D.TraceMonoid)) (K L : Set D.TraceMonoid) :
    Set (D.TraceMonoid × D.TraceMonoid) :=
  {p | ∃ x₁ x₂ y z, (x₁, x₂) ∈ R ∧ y ∈ K ∧ z ∈ L ∧ p = (x₁ * y, x₂ * z)}

/-- Membership in `D.relConcat R K L`. -/
theorem mem_relConcat {R : Set (D.TraceMonoid × D.TraceMonoid)} {K L : Set D.TraceMonoid}
    {s t : D.TraceMonoid} :
    (s, t) ∈ D.relConcat R K L ↔
      ∃ x₁ x₂ y z, (x₁, x₂) ∈ R ∧ y ∈ K ∧ z ∈ L ∧ s = x₁ * y ∧ t = x₂ * z := by
  simp only [relConcat, Set.mem_ofPred_eq, Prod.mk.injEq]

/-- Effective correctness of `fnfSRRightNFA` for `ℜ · (𝒦 × {1})` (`main.tex` lines 1070–1264). -/
theorem acceptsRel₂_fnfSRRightNFA [Finite α] [DecidableEq α] [DecidableRel D.rel]
    {S M : ℕ} (eα : α ≃ Fin S) (e : IndepSet D ≃ Fin M) {A₁ A₂ : FinNFA}
    {R : Set (D.TraceMonoid × D.TraceMonoid)} {K : Set D.TraceMonoid}
    (hR : D.AcceptsRel₂ e A₁ R) (hK : D.AcceptsTrace eα A₂ K) :
    D.AcceptsRel₂ e
      (FinNFA.fnfSRRightNFA S M (D.depFn eα) (D.efnfStepFn e)
        (D.indepMaskFn eα e) (D.maskToIdxFn eα e) A₁ A₂)
      (D.relConcat R K {1}) := by
  have : Fintype α := Fintype.ofFinite α
  let numM := 2 ^ S
  let Q₁ := A₁.numStates
  let Q₂ := A₂.numStates
  let raw := FinNFA.fnfSRRightRawNFA S M (D.depFn eα) (D.indepMaskFn eα e)
    (D.maskToIdxFn eα e) A₁ A₂
  have hdep_iff : ∀ (X Y : Finset α),
      FinNFA.depSubsetMask S (D.depFn eα) (FinNFA.maskOfFinset eα X)
          (FinNFA.maskOfFinset eα Y) = true ↔
        (Y : Set α) ⊆ D.depSet (X : Set α) := by
    intro X Y
    rw [FinNFA.depSubsetMask_eq_true]
    constructor
    · intro h y hy
      obtain ⟨a, haS, haX, hadep⟩ :=
        h (eα y).val (eα y).isLt ((FinNFA.bitAt_maskOfFinset_apply eα Y y).mpr hy)
      have haX' : eα.symm ⟨a, haS⟩ ∈ X := ((FinNFA.bitAt_maskOfFinset eα X a).mp haX).2
      have hrel : D.rel (eα.symm ⟨a, haS⟩) y := by
        have h1 := D.depFn_apply eα (eα.symm ⟨a, haS⟩) y
        simp only [Equiv.apply_symm_apply] at h1
        rw [h1, decide_eq_true_eq] at hadep
        exact hadep
      exact (D.mem_depSet).mpr ⟨eα.symm ⟨a, haS⟩, haX', hrel⟩
    · intro h b hbS hbY
      have hy : eα.symm ⟨b, hbS⟩ ∈ Y := ((FinNFA.bitAt_maskOfFinset eα Y b).mp hbY).2
      obtain ⟨x, hxX, hrel⟩ := (D.mem_depSet).mp (h hy)
      refine ⟨(eα x).val, (eα x).isLt, (FinNFA.bitAt_maskOfFinset_apply eα X x).mpr hxX, ?_⟩
      have h1 := D.depFn_apply eα x (eα.symm ⟨b, hbS⟩)
      simp only [Equiv.apply_symm_apply] at h1
      rw [h1, decide_eq_true_eq]
      exact hrel
  have hind_iff : ∀ (X Y : Finset α),
      FinNFA.indepMasks S (D.depFn eα) (FinNFA.maskOfFinset eα X)
          (FinNFA.maskOfFinset eα Y) = true ↔
        D.SetIndep (X : Set α) (Y : Set α) := by
    intro X Y
    rw [FinNFA.indepMasks_eq_true, D.setIndep_iff]
    constructor
    · intro h x hx y hy
      rw [D.indep_iff_not_rel]
      have hfalse := h (eα x).val (eα x).isLt ((FinNFA.bitAt_maskOfFinset_apply eα X x).mpr hx)
        (eα y).val (eα y).isLt ((FinNFA.bitAt_maskOfFinset_apply eα Y y).mpr hy)
      rw [D.depFn_apply, decide_eq_false_iff_not] at hfalse
      exact hfalse
    · intro h a haS haX b hbS hbY
      have hx : eα.symm ⟨a, haS⟩ ∈ X := ((FinNFA.bitAt_maskOfFinset eα X a).mp haX).2
      have hy : eα.symm ⟨b, hbS⟩ ∈ Y := ((FinNFA.bitAt_maskOfFinset eα Y b).mp hbY).2
      have h1 := D.depFn_apply eα (eα.symm ⟨a, haS⟩) (eα.symm ⟨b, hbS⟩)
      simp only [Equiv.apply_symm_apply] at h1
      rw [h1, decide_eq_false_iff_not]
      exact (h _ hx _ hy).not_rel
  have hsub_iff : ∀ (B A : Finset α),
      FinNFA.isSubsetMask S (FinNFA.maskOfFinset eα B) (FinNFA.maskOfFinset eα A) = true ↔
        B ⊆ A := by
    intro B A
    rw [FinNFA.isSubsetMask_eq_true]
    constructor
    · intro h x hx
      exact (FinNFA.bitAt_maskOfFinset_apply eα A x).mp
        (h (eα x).val (eα x).isLt ((FinNFA.bitAt_maskOfFinset_apply eα B x).mpr hx))
    · intro h i hi hbi
      have hx : eα.symm ⟨i, hi⟩ ∈ B := ((FinNFA.bitAt_maskOfFinset eα B i).mp hbi).2
      exact (FinNFA.bitAt_maskOfFinset eα A i).mpr ⟨hi, h hx⟩
  have hpair_inj : ∀ {A₁' C₁' A₂' C₂' : IndepSet D},
      (e A₁').val + M * (e C₁').val = (e A₂').val + M * (e C₂').val → A₁' = A₂' ∧ C₁' = C₂' := by
    intro A₁' C₁' A₂' C₂' heq
    have h1 : FinNFA.tupleEnc ![e A₁', e C₁'] = FinNFA.tupleEnc ![e A₂', e C₂'] := by
      simpa [FinNFA.tupleEnc_fin2] using heq
    have h2 := FinNFA.tupleEnc_inj h1
    exact ⟨e.injective (congrFun h2 0), e.injective (congrFun h2 1)⟩
  have hperm_iff : ∀ (B : IndepSet D) (p₂ q₂ : ℕ),
      q₂ ∈ FinNFA.reachPermStates S A₂ (FinNFA.maskOfFinset eα B.toFinset) p₂ ↔
        ∃ w : List α, D.toTrace w = B.toTrace ∧ A₂.Reach p₂ (w.map fun a => (eα a).val) q₂ := by
    intro B p₂ q₂
    rw [FinNFA.mem_reachPermStates_iff S A₂ (FinNFA.maskOfFinset_lt eα B.toFinset)]
    constructor
    · rintro ⟨w, hnodup, hbits, hreach⟩
      have hwS : ∀ x ∈ w, x < S := fun x hx => ((hbits x).mp hx).1
      let w' : List α := w.attach.map fun x => eα.symm ⟨x.val, hwS x.val x.property⟩
      have hmap : w'.map (fun a => (eα a).val) = w := by
        apply List.ext_getElem
        · simp [w']
        · intro i hi1 hi2
          simp [w']
      refine ⟨w', (D.toTrace_eq_indepSet_iff).mpr ⟨?_, fun a => ?_⟩, hmap ▸ hreach⟩
      · have hnod_map : (w'.map fun a => (eα a).val).Nodup := hmap ▸ hnodup
        exact List.Nodup.of_map _ hnod_map
      · constructor
        · intro ha
          have hmem : (eα a).val ∈ w := hmap ▸ List.mem_map_of_mem ha
          exact (FinNFA.bitAt_maskOfFinset_apply eα B.toFinset a).mp ((hbits _).mp hmem).2
        · intro ha
          have hmem : (eα a).val ∈ w :=
            (hbits _).mpr ⟨(eα a).isLt, (FinNFA.bitAt_maskOfFinset_apply eα B.toFinset a).mpr ha⟩
          rw [← hmap, List.mem_map] at hmem
          obtain ⟨a', ha', heqa⟩ := hmem
          exact (eα.injective (Fin.ext heqa)) ▸ ha'
    · rintro ⟨w, htr, hreach⟩
      obtain ⟨hnodup, hmem⟩ := (D.toTrace_eq_indepSet_iff).mp htr
      refine ⟨w.map (fun a => (eα a).val),
        hnodup.map (fun _ _ h => eα.injective (Fin.ext h)), fun c => ?_, hreach⟩
      constructor
      · intro hc
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
        exact ⟨(eα a).isLt, (FinNFA.bitAt_maskOfFinset_apply eα B.toFinset a).mpr ((hmem a).mp ha)⟩
      · rintro ⟨hcS, hbit⟩
        have haB : eα.symm ⟨c, hcS⟩ ∈ B.toFinset :=
          ((FinNFA.bitAt_maskOfFinset eα B.toFinset c).mp hbit).2
        exact List.mem_map.mpr ⟨eα.symm ⟨c, hcS⟩, (hmem _).mpr haB, by simp⟩
  have hstep_raw : ∀ (X₁ X₂ : Finset α) (p₁ p₂ : ℕ) (A C : IndepSet D) (r : ℕ),
      p₁ < Q₁ → p₂ < Q₂ →
      (raw.Step (FinNFA.enc4 numM Q₁ Q₂ (FinNFA.maskOfFinset eα X₁) p₁ p₂
          (FinNFA.maskOfFinset eα X₂))
        ((e A).val + M * (e C).val) r ↔
        ∃ (B : IndepSet D) (r₁ r₂ : ℕ),
          B.toFinset ⊆ A.toFinset ∧
          ((A.sdiff B.toFinset).toFinset : Set α) ⊆ D.depSet (X₁ : Set α) ∧
          D.SetIndep (X₂ : Set α) ((A.sdiff B.toFinset).toFinset : Set α) ∧
          A₁.Step p₁ ((e (A.sdiff B.toFinset)).val + M * (e C).val) r₁ ∧
          (∃ w : List α, D.toTrace w = B.toTrace ∧ A₂.Reach p₂ (w.map fun a => (eα a).val) r₂) ∧
          r = FinNFA.enc4 numM Q₁ Q₂ (FinNFA.maskOfFinset eα (A.sdiff B.toFinset).toFinset)
            r₁ r₂ (FinNFA.maskOfFinset eα (X₂ ∪ B.toFinset))) := by
    intro X₁ X₂ p₁ p₂ A C r hp₁ hp₂
    rw [FinNFA.step_iff]
    simp only [raw, FinNFA.fnfSRRightRawNFA, List.mem_flatMap, List.mem_range]
    constructor
    · rintro ⟨_, _, x₁, hx₁, x₂, hx₂, ⟨u₁, sym₁, v₁⟩, ht₁, p₂', hp₂', idxA, hA, idxC, hC,
        idxB, hB, hmem⟩
      have ht₁' : (u₁, sym₁, v₁) ∈ A₁.trans ∧ u₁ < Q₁ ∧ v₁ < Q₁ := FinNFA.mem_validTrans.mp ht₁
      split_ifs at hmem with hcond
      · simp only [List.mem_map] at hmem
        obtain ⟨q₂, hq₂, heq⟩ := hmem
        have hsrc := (Prod.mk.inj heq).1
        have hsym := (Prod.mk.inj (Prod.mk.inj heq).2).1
        have hdst := (Prod.mk.inj (Prod.mk.inj heq).2).2
        obtain ⟨hx1_eq, hu1_eq, hp2_eq, hx2_eq⟩ :=
          FinNFA.enc4_inj ht₁'.2.1 hp₁ hp₂' hp₂ hx₂ (FinNFA.maskOfFinset_lt eα X₂) hsrc
        subst hx1_eq; subst hu1_eq; subst hp2_eq; subst hx2_eq
        let A' : IndepSet D := e.symm ⟨idxA, hA⟩
        let C' : IndepSet D := e.symm ⟨idxC, hC⟩
        let B : IndepSet D := e.symm ⟨idxB, hB⟩
        have hAC : A' = A ∧ C' = C := hpair_inj (by simpa [A', C'] using hsym)
        rcases hAC with ⟨hAeq, hCeq⟩
        have hmA : D.indepMaskFn eα e idxA = FinNFA.maskOfFinset eα A.toFinset := by
          have : idxA = (e A).val := by rw [← hAeq]; simp [A']
          rw [this, D.indepMaskFn_apply]
        have hmB : D.indepMaskFn eα e idxB = FinNFA.maskOfFinset eα B.toFinset := by
          have : idxB = (e B).val := by simp [B]
          rw [this, D.indepMaskFn_apply]
        have hmDiff : FinNFA.sdiffMask S (D.indepMaskFn eα e idxA) (D.indepMaskFn eα e idxB) =
            FinNFA.maskOfFinset eα (A.sdiff B.toFinset).toFinset := by
          rw [hmA, hmB, IndepSet.toFinset_sdiff, FinNFA.maskOfFinset_sdiff]
        have hidxDiff : D.maskToIdxFn eα e
            (FinNFA.sdiffMask S (D.indepMaskFn eα e idxA) (D.indepMaskFn eα e idxB)) =
            (e (A.sdiff B.toFinset)).val := by
          rw [hmDiff, D.maskToIdxFn_apply]
        have hCval : idxC = (e C).val := by rw [← hCeq]; simp [C']
        obtain ⟨hsub, hdep, hsym₁, hind⟩ := hcond
        rw [hmA, hmB, hsub_iff] at hsub
        rw [hmDiff, hdep_iff] at hdep
        rw [hmDiff, hind_iff] at hind
        rw [hidxDiff, hCval] at hsym₁
        rw [hmB] at hq₂
        obtain ⟨w, htr, hreach₂⟩ := (hperm_iff B p₂' q₂).mp hq₂
        refine ⟨B, v₁, q₂, hsub, hdep, hind,
          FinNFA.step_iff.mpr ⟨hp₁, ht₁'.2.2, hsym₁ ▸ ht₁'.1⟩,
          ⟨w, htr, hreach₂⟩, ?_⟩
        rw [← hdst, hmDiff, hmB, FinNFA.maskOfFinset_union]
      · simp at hmem
    · rintro ⟨B, r₁, r₂, hsub, hdep, hind, hstep₁, ⟨w, htr, hreach₂⟩, rfl⟩
      obtain ⟨hp₁', hr₁, htr₁⟩ := FinNFA.step_iff.mp hstep₁
      have hr₂ : r₂ < Q₂ := hreach₂.lt_right
      refine ⟨FinNFA.enc4_lt (FinNFA.maskOfFinset_lt eα X₁) hp₁ hp₂
          (FinNFA.maskOfFinset_lt eα X₂),
        FinNFA.enc4_lt (FinNFA.maskOfFinset_lt eα _) hr₁ hr₂ (FinNFA.maskOfFinset_lt eα _),
        FinNFA.maskOfFinset eα X₁, FinNFA.maskOfFinset_lt eα X₁,
        FinNFA.maskOfFinset eα X₂, FinNFA.maskOfFinset_lt eα X₂,
        (p₁, (e (A.sdiff B.toFinset)).val + M * (e C).val, r₁),
        FinNFA.mem_validTrans.mpr ⟨htr₁, hp₁', hr₁⟩,
        p₂, hp₂, (e A).val, (e A).isLt, (e C).val, (e C).isLt, (e B).val, (e B).isLt, ?_⟩
      have hmA := D.indepMaskFn_apply eα e A
      have hmB := D.indepMaskFn_apply eα e B
      have hmDiff : FinNFA.sdiffMask S (D.indepMaskFn eα e (e A).val)
          (D.indepMaskFn eα e (e B).val) =
          FinNFA.maskOfFinset eα (A.sdiff B.toFinset).toFinset := by
        rw [hmA, hmB, IndepSet.toFinset_sdiff, FinNFA.maskOfFinset_sdiff]
      have hcond : FinNFA.isSubsetMask S (D.indepMaskFn eα e (e B).val)
            (D.indepMaskFn eα e (e A).val) = true ∧
          FinNFA.depSubsetMask S (D.depFn eα) (FinNFA.maskOfFinset eα X₁)
            (FinNFA.sdiffMask S (D.indepMaskFn eα e (e A).val)
              (D.indepMaskFn eα e (e B).val)) = true ∧
          (e (A.sdiff B.toFinset)).val + M * (e C).val =
            D.maskToIdxFn eα e (FinNFA.sdiffMask S (D.indepMaskFn eα e (e A).val)
              (D.indepMaskFn eα e (e B).val)) + M * (e C).val ∧
          FinNFA.indepMasks S (D.depFn eα) (FinNFA.maskOfFinset eα X₂)
            (FinNFA.sdiffMask S (D.indepMaskFn eα e (e A).val)
              (D.indepMaskFn eα e (e B).val)) = true := by
        refine ⟨by rw [hmA, hmB, hsub_iff]; exact hsub,
          by rw [hmDiff, hdep_iff]; exact hdep,
          by rw [hmDiff, D.maskToIdxFn_apply],
          by rw [hmDiff, hind_iff]; exact hind⟩
      simp only [hcond, and_self, ↓reduceIte, List.mem_map]
      refine ⟨r₂, ?_, ?_⟩
      · rw [hmB]; exact (hperm_iff B p₂ r₂).mpr ⟨w, htr, hreach₂⟩
      · rw [hmDiff, hmB, FinNFA.maskOfFinset_union]
  have hmem_accept_raw : ∀ (Y₁ Y₂ : Finset α) (q₁ q₂ : ℕ), q₁ < Q₁ → q₂ < Q₂ →
      (FinNFA.enc4 numM Q₁ Q₂ (FinNFA.maskOfFinset eα Y₁) q₁ q₂ (FinNFA.maskOfFinset eα Y₂) ∈
        raw.accept ↔ q₁ ∈ A₁.accept ∧ q₂ ∈ A₂.accept) := by
    intro Y₁ Y₂ q₁ q₂ hq₁ hq₂
    simp only [raw, FinNFA.fnfSRRightRawNFA, List.mem_flatMap, List.mem_map, List.mem_range,
      FinNFA.mem_validAccept]
    constructor
    · rintro ⟨y₁, hy₁, q₁', ⟨hq₁'acc, hq₁'lt⟩, q₂', ⟨hq₂'acc, hq₂'lt⟩, y₂, hy₂, heq⟩
      obtain ⟨_, h1, h2, _⟩ :=
        FinNFA.enc4_inj hq₁'lt hq₁ hq₂'lt hq₂ hy₂ (FinNFA.maskOfFinset_lt eα Y₂) heq
      exact ⟨h1 ▸ hq₁'acc, h2 ▸ hq₂'acc⟩
    · rintro ⟨hq₁acc, hq₂acc⟩
      exact ⟨FinNFA.maskOfFinset eα Y₁, FinNFA.maskOfFinset_lt eα Y₁,
        q₁, ⟨hq₁acc, hq₁⟩, q₂, ⟨hq₂acc, hq₂⟩,
        FinNFA.maskOfFinset eα Y₂, FinNFA.maskOfFinset_lt eα Y₂, rfl⟩
  have hreach_raw : ∀ (W : List (IndepSet D × IndepSet D)) (X₁ X₂ : Finset α)
      (p₁ p₂ : ℕ), p₁ < Q₁ → p₂ < Q₂ →
      ((∃ q ∈ raw.accept,
          raw.Reach
            (FinNFA.enc4 numM Q₁ Q₂ (FinNFA.maskOfFinset eα X₁) p₁ p₂
              (FinNFA.maskOfFinset eα X₂))
            (W.map fun p => (e p.1).val + M * (e p.2).val) q) ↔
        ∃ (Bs : List (IndepSet D)) (q₁ q₂ : ℕ),
          q₁ ∈ A₁.accept ∧ q₂ ∈ A₂.accept ∧
          ∃ hlen : Bs.length = W.length,
          (∀ (i : ℕ) (hi : i < W.length),
            (Bs[i]'(hlen.symm ▸ hi)).toFinset ⊆ W[i].1.toFinset) ∧
          D.IsEFNFAfter X₁ (List.zipWith (fun p B => p.1.sdiff B.toFinset) W Bs) ∧
          A₁.Reach p₁
            (List.zipWith (fun p B => (e (p.1.sdiff B.toFinset)).val + M * (e p.2).val) W Bs)
            q₁ ∧
          (∃ ws : List (List α), ∃ hws : ws.length = Bs.length,
            (∀ (i : ℕ) (hi : i < Bs.length), D.toTrace (ws[i]'(hws.symm ▸ hi)) = Bs[i].toTrace) ∧
            A₂.Reach p₂ (ws.flatten.map fun a => (eα a).val) q₂) ∧
          D.IndepAfter X₂ (List.zip (W.map Prod.fst) Bs)) := by
    intro W
    induction W with
    | nil =>
      intro X₁ X₂ p₁ p₂ hp₁ hp₂
      simp only [List.map_nil, FinNFA.reach_nil]
      constructor
      · rintro ⟨q, hqacc, _, rfl⟩
        obtain ⟨hp₁acc, hp₂acc⟩ := (hmem_accept_raw X₁ X₂ p₁ p₂ hp₁ hp₂).mp hqacc
        exact ⟨[], p₁, p₂, hp₁acc, hp₂acc, rfl, fun _ hi => absurd hi (Nat.not_lt_zero _),
          trivial, FinNFA.reach_nil.mpr ⟨hp₁, rfl⟩,
          ⟨[], rfl, fun _ hi => absurd hi (Nat.not_lt_zero _), FinNFA.reach_nil.mpr ⟨hp₂, rfl⟩⟩,
          trivial⟩
      · rintro ⟨Bs, q₁, q₂, hq₁acc, hq₂acc, hlen, _, _, hr₁, ⟨ws, hws, _, hr₂⟩, _⟩
        have hBs : Bs = [] := List.eq_nil_of_length_eq_zero hlen
        subst hBs
        have hws' : ws = [] := List.eq_nil_of_length_eq_zero hws
        subst hws'
        simp only [List.zipWith_nil_left, FinNFA.reach_nil, List.flatten_nil, List.map_nil]
          at hr₁ hr₂
        rcases hr₁ with ⟨_, rfl⟩
        rcases hr₂ with ⟨_, rfl⟩
        refine ⟨_, (hmem_accept_raw X₁ X₂ p₁ p₂ hp₁ hp₂).mpr ⟨hq₁acc, hq₂acc⟩,
          FinNFA.enc4_lt (FinNFA.maskOfFinset_lt eα X₁) hp₁ hp₂ (FinNFA.maskOfFinset_lt eα X₂),
          rfl⟩
    | cons p Ws ih =>
      rcases p with ⟨A, C⟩
      intro X₁ X₂ p₁ p₂ hp₁ hp₂
      simp only [List.map_cons, FinNFA.reach_cons]
      constructor
      · rintro ⟨q, hqacc, r, hstep, hrest⟩
        obtain ⟨B, r₁, r₂, hsub, hdep, hind, hstep₁, ⟨w₀, htr₀, hreach₂₀⟩, rfl⟩ :=
          (hstep_raw X₁ X₂ p₁ p₂ A C r hp₁ hp₂).mp hstep
        have hr₁lt : r₁ < Q₁ := (FinNFA.step_iff.mp hstep₁).2.1
        obtain ⟨Bs, q₁, q₂, hq₁acc, hq₂acc, hlen, hsubs, hefnf, hr₁, ⟨ws, hws, htrs, hr₂⟩, hinds⟩ :=
          (ih (A.sdiff B.toFinset).toFinset (X₂ ∪ B.toFinset) r₁ r₂
            hr₁lt hreach₂₀.lt_right).mp ⟨q, hqacc, hrest⟩
        refine ⟨B :: Bs, q₁, q₂, hq₁acc, hq₂acc, by simp [hlen], fun i hi => ?_,
          ⟨hdep, hefnf⟩, FinNFA.reach_cons.mpr ⟨r₁, hstep₁, hr₁⟩,
          ⟨w₀ :: ws, by simp [hws], fun i hi => ?_, ?_⟩, ⟨hind, hinds⟩⟩
        · cases i with
          | zero => exact hsub
          | succ j => exact hsubs j (by simpa using hi)
        · cases i with
          | zero => exact htr₀
          | succ j => exact htrs j (by simpa using hi)
        · rw [List.flatten_cons, List.map_append]
          exact FinNFA.reach_append.mpr ⟨r₂, hreach₂₀, hr₂⟩
      · rintro ⟨Bs, q₁, q₂, hq₁acc, hq₂acc, hlen, hsubs, hefnf, hr₁, ⟨ws, hws, htrs, hr₂⟩, hinds⟩
        cases Bs with
        | nil => simp at hlen
        | cons B Bs' =>
          cases ws with
          | nil => simp at hws
          | cons w₀ ws' =>
            simp only [List.zipWith_cons_cons, FinNFA.reach_cons, IsEFNFAfter,
              List.zip_cons_cons, IndepAfter, List.flatten_cons, List.map_append,
              FinNFA.reach_append] at hefnf hr₁ hr₂ hinds
            obtain ⟨r₁, hstep₁, hr₁'⟩ := hr₁
            obtain ⟨r₂, hreach₂₀, hr₂'⟩ := hr₂
            have hstep := (hstep_raw X₁ X₂ p₁ p₂ A C _ hp₁ hp₂).mpr
              ⟨B, r₁, r₂, hsubs 0 (by simp), hefnf.1, hinds.1, hstep₁,
                ⟨w₀, htrs 0 (by simp), hreach₂₀⟩, rfl⟩
            have hr₁lt : r₁ < Q₁ := (FinNFA.step_iff.mp hstep₁).2.1
            obtain ⟨q, hqacc, hrest⟩ :=
              (ih (A.sdiff B.toFinset).toFinset (X₂ ∪ B.toFinset) r₁ r₂
                hr₁lt hreach₂₀.lt_right).mpr
              ⟨Bs', q₁, q₂, hq₁acc, hq₂acc, by simpa using hlen,
                fun j hj => hsubs (j + 1) (Nat.succ_lt_succ hj), hefnf.2, hr₁',
                ⟨ws', by simpa using hws, fun j hj => htrs (j + 1) (Nat.succ_lt_succ hj), hr₂'⟩,
                hinds.2⟩
            exact ⟨q, hqacc, _, hstep, hrest⟩
  have hraw_accepts : ∀ (W : List (IndepSet D × IndepSet D)),
      D.IsEFNF (W.map Prod.fst) → D.IsEFNF (W.map Prod.snd) →
      ((W.map fun p => (e p.1).val + M * (e p.2).val) ∈ raw.accepts ↔
        (D.evalFNF (W.map Prod.fst), D.evalFNF (W.map Prod.snd)) ∈ D.relConcat R K {1}) := by
    intro W hW1 hW2
    rw [FinNFA.mem_accepts]
    have hinit_iff : ∀ s, s ∈ raw.init ↔
        ∃ p₁ ∈ A₁.init, ∃ p₂ ∈ A₂.init, p₁ < Q₁ ∧ p₂ < Q₂ ∧
          s = FinNFA.enc4 numM Q₁ Q₂ (FinNFA.maskOfFinset eα Finset.univ) p₁ p₂
            (FinNFA.maskOfFinset eα ∅) := by
      intro s
      simp only [raw, FinNFA.fnfSRRightRawNFA, List.mem_flatMap, List.mem_map,
        FinNFA.mem_validInit, FinNFA.maskOfFinset_univ, FinNFA.maskOfFinset_empty]
      constructor
      · rintro ⟨p₁, ⟨hp₁, hp₁lt⟩, p₂, ⟨hp₂, hp₂lt⟩, rfl⟩
        exact ⟨p₁, hp₁, p₂, hp₂, hp₁lt, hp₂lt, rfl⟩
      · rintro ⟨p₁, hp₁, p₂, hp₂, hp₁lt, hp₂lt, rfl⟩
        exact ⟨p₁, ⟨hp₁, hp₁lt⟩, p₂, ⟨hp₂, hp₂lt⟩, rfl⟩
    constructor
    · rintro ⟨s, hs, q, hq, hreach⟩
      obtain ⟨p₁, hp₁, p₂, hp₂, hp₁lt, hp₂lt, rfl⟩ := (hinit_iff s).mp hs
      obtain ⟨Bs, q₁, q₂, hq₁, hq₂, hlen, hsubs, hefnf, hr₁, ⟨ws, hws, htrs, hr₂⟩, hinds⟩ :=
        (hreach_raw W Finset.univ ∅ p₁ p₂ hp₁lt hp₂lt).mp ⟨q, hq, hreach⟩
      have hzip_eq : List.zipWith (fun p B => p.1.sdiff B.toFinset) W Bs =
          List.zipWith (fun A B => A.sdiff B.toFinset) (W.map Prod.fst) Bs := by
        apply List.ext_getElem
        · simp [hlen]
        · intro i hi1 _
          simp [List.getElem_zipWith]
      have hA1_in : List.zipWith (fun p B => (p.1.sdiff B.toFinset, p.2)) W Bs ∈ D.relLang₂ R := by
        rw [(D.acceptsRel₂_iff).mp hR]
        have hmap_eq : (List.zipWith (fun p B => (p.1.sdiff B.toFinset, p.2)) W Bs).map
              (fun p => (e p.1).val + M * (e p.2).val) =
            List.zipWith (fun p B => (e (p.1.sdiff B.toFinset)).val + M * (e p.2).val) W Bs := by
          apply List.ext_getElem
          · simp [hlen]
          · intro i hi1 _; simp [List.getElem_zipWith]
        rw [hmap_eq]
        exact FinNFA.mem_accepts.mpr ⟨p₁, hp₁, q₁, hq₁, hr₁⟩
      obtain ⟨_, _, hRmem⟩ := (D.mem_relLang₂).mp hA1_in
      have hfst_eq : (List.zipWith (fun p B => (p.1.sdiff B.toFinset, p.2)) W Bs).map Prod.fst =
          List.zipWith (fun A B => A.sdiff B.toFinset) (W.map Prod.fst) Bs := by
        apply List.ext_getElem
        · simp [hlen]
        · intro i hi1 _; simp [List.getElem_zipWith]
      have hsnd_eq : (List.zipWith (fun p B => (p.1.sdiff B.toFinset, p.2)) W Bs).map Prod.snd =
          W.map Prod.snd := by
        apply List.ext_getElem
        · simp [hlen]
        · intro i hi1 _; simp [List.getElem_zipWith]
      rw [hfst_eq, hsnd_eq] at hRmem
      have hflat_trace : D.toTrace ws.flatten = D.evalFNF Bs := by
        have hflat : ∀ (ws : List (List α)) (Bs : List (IndepSet D)) (hws : ws.length = Bs.length),
            (∀ (i : ℕ) (hi : i < Bs.length), D.toTrace (ws[i]'(hws.symm ▸ hi)) = Bs[i].toTrace) →
            D.toTrace ws.flatten = D.evalFNF Bs := by
          intro ws'
          induction ws' with
          | nil =>
            intro Bs' hws' _
            have : Bs' = [] := List.eq_nil_of_length_eq_zero hws'.symm
            subst this; simp
          | cons w₀ ws'' ih =>
            intro Bs' hws' htrs'
            cases Bs' with
            | nil => simp at hws'
            | cons B Bs'' =>
              have h0 : D.toTrace w₀ = B.toTrace := htrs' 0 (Nat.zero_lt_succ _)
              rw [List.flatten_cons, D.toTrace_append, D.evalFNF_cons, h0,
                ih Bs'' (by simpa using hws') (fun j hj => htrs' (j + 1) (Nat.succ_lt_succ hj))]
        exact hflat ws Bs hws htrs
      have hKin : D.evalFNF Bs ∈ K := by
        rw [← hflat_trace, hK]
        exact FinNFA.mem_accepts.mpr ⟨p₂, hp₂, q₂, hq₂, hr₂⟩
      have hprod : D.evalFNF (List.zipWith (fun A B => A.sdiff B.toFinset) (W.map Prod.fst) Bs) *
          D.evalFNF Bs = D.evalFNF (W.map Prod.fst) := by
        rw [D.levi_fnf_product hW1]
        refine ⟨Bs, by simpa using hlen, fun i hi => by simpa using hsubs i (by simpa using hi),
          ?_, fun i j hi hj hij => ?_, rfl, rfl⟩
        · rw [← hzip_eq]; exact (D.isEFNFAfter_univ _).mp hefnf
        · have hind2 := ((D.indepAfter_iff ∅ _).mp hinds).2 i j (by simp [hlen]; simpa using hi)
            (by simp [hlen]; simpa using hj) hij
          simpa [List.getElem_zip] using hind2
      exact ⟨D.evalFNF (List.zipWith (fun A B => A.sdiff B.toFinset) (W.map Prod.fst) Bs),
        D.evalFNF (W.map Prod.snd), D.evalFNF Bs, 1, hRmem, hKin, rfl,
        Prod.ext hprod.symm (mul_one _).symm⟩
    · rintro ⟨x, z, y, u, hxR, hyK, hu, heq⟩
      have hu1 : u = 1 := hu
      subst hu1
      simp only [mul_one, Prod.mk.injEq] at heq
      obtain ⟨hxy, hz⟩ := heq
      obtain ⟨Bs, hlen', hsubs', hefnf', hinds', rfl, rfl⟩ :=
        (D.levi_fnf_product hW1).mp hxy.symm
      have hlen : Bs.length = W.length := by simpa using hlen'
      have hA1_in : List.zipWith (fun p B => (p.1.sdiff B.toFinset, p.2)) W Bs ∈ D.relLang₂ R := by
        rw [mem_relLang₂]
        have hfst : (List.zipWith (fun p B => (p.1.sdiff B.toFinset, p.2)) W Bs).map Prod.fst =
            List.zipWith (fun A B => A.sdiff B.toFinset) (W.map Prod.fst) Bs := by
          apply List.ext_getElem
          · simp [hlen]
          · intro i hi1 _; simp [List.getElem_zipWith]
        have hsnd : (List.zipWith (fun p B => (p.1.sdiff B.toFinset, p.2)) W Bs).map Prod.snd =
            W.map Prod.snd := by
          apply List.ext_getElem
          · simp [hlen]
          · intro i hi1 _; simp [List.getElem_zipWith]
        rw [hfst, hsnd, hz]
        exact ⟨hefnf', hW2, hxR⟩
      have hA1_acc := ((D.acceptsRel₂_iff).mp hR _).mp hA1_in
      have hmap_eq : (List.zipWith (fun p B => (p.1.sdiff B.toFinset, p.2)) W Bs).map
            (fun p => (e p.1).val + M * (e p.2).val) =
          List.zipWith (fun p B => (e (p.1.sdiff B.toFinset)).val + M * (e p.2).val) W Bs := by
        apply List.ext_getElem
        · simp [hlen]
        · intro i hi1 _; simp [List.getElem_zipWith]
      rw [hmap_eq] at hA1_acc
      obtain ⟨p₁, hp₁, q₁, hq₁, hr₁⟩ := FinNFA.mem_accepts.mp hA1_acc
      let ws : List (List α) := Bs.map (fun B => B.toFinset.toList)
      have hws_len : ws.length = Bs.length := by simp [ws]
      have htrs : ∀ (i : ℕ) (hi : i < Bs.length),
          D.toTrace (ws[i]'(hws_len.symm ▸ hi)) = Bs[i].toTrace := by
        intro i hi
        simp only [ws, List.getElem_map]
        exact IndepSet.toTrace_eq_of_nodup D (Finset.nodup_toList _) (fun a => Finset.mem_toList)
      have hflat_trace : D.toTrace ws.flatten = D.evalFNF Bs := by
        have hflat : ∀ (Bs' : List (IndepSet D)),
            D.toTrace (Bs'.map (fun B => B.toFinset.toList)).flatten = D.evalFNF Bs' := by
          intro Bs'
          induction Bs' with
          | nil => simp
          | cons B Bs'' ih =>
            simp only [List.map_cons, List.flatten_cons, D.toTrace_append, D.evalFNF_cons]
            rw [IndepSet.toTrace_eq_of_nodup D (Finset.nodup_toList _) (fun a => Finset.mem_toList),
              ih]
        exact hflat Bs
      have hA2_acc : ws.flatten.map (fun a => (eα a).val) ∈ A₂.accepts :=
        (hK ws.flatten).mp (hflat_trace.symm ▸ hyK)
      obtain ⟨p₂, hp₂, q₂, hq₂, hr₂⟩ := FinNFA.mem_accepts.mp hA2_acc
      have hzip_eq : List.zipWith (fun p B => p.1.sdiff B.toFinset) W Bs =
          List.zipWith (fun A B => A.sdiff B.toFinset) (W.map Prod.fst) Bs := by
        apply List.ext_getElem
        · simp [hlen]
        · intro i hi1 _; simp [List.getElem_zipWith]
      have hinds_after : D.IndepAfter ∅ (List.zip (W.map Prod.fst) Bs) := by
        rw [D.indepAfter_iff]
        refine ⟨fun j _ => by rw [D.setIndep_iff]; simp, fun i j hi hj hij => ?_⟩
        have hi' : i < (W.map Prod.fst).length := by
          simp only [List.length_zip, List.length_map, hlen, min_self] at hi ⊢
          exact hi
        have hj' : j < (W.map Prod.fst).length := by
          simp only [List.length_zip, List.length_map, hlen, min_self] at hj ⊢
          exact hj
        simpa [List.getElem_zip] using hinds' i j hi' hj' hij
      obtain ⟨q, hq, hreach⟩ :=
        (hreach_raw W Finset.univ ∅ p₁ p₂ hr₁.lt_left hr₂.lt_left).mpr
          ⟨Bs, q₁, q₂, hq₁, hq₂, hlen, fun i hi => by
              have hs := hsubs' i (by simpa using hi)
              simpa only [List.getElem_map] using hs,
            (D.isEFNFAfter_univ _).mpr (hzip_eq.symm ▸ hefnf'), hr₁,
            ⟨ws, hws_len, htrs, hr₂⟩, hinds_after⟩
      exact ⟨_, (hinit_iff _).mpr ⟨p₁, hp₁, p₂, hp₂, hr₁.lt_left, hr₂.lt_left, rfl⟩, q, hq, hreach⟩
  rw [acceptsRel₂_iff]
  intro W
  rw [FinNFA.fnfSRRightNFA, FinNFA.accepts_inter, Language.mem_inf, mem_relLang₂]
  have hefnf_univ : D.AcceptsRel₂ e (FinNFA.efnfTupleNFA M (D.efnfStepFn e) 2) Set.univ := by
    rw [D.acceptsRel₂_def]
    have hbin : D.binaryRel (Set.univ : Set (D.TraceMonoid × D.TraceMonoid)) = Set.univ := by
      ext v; simp [D.mem_binaryRel]
    rw [hbin]
    exact D.acceptsRel_efnfTupleNFA e
  have hefnf2 := (D.acceptsRel₂_iff.mp hefnf_univ) W
  rw [mem_relLang₂] at hefnf2
  simp only [Set.mem_univ, and_true] at hefnf2
  constructor
  · rintro ⟨hW1, hW2, hmem⟩
    exact ⟨(hraw_accepts W hW1 hW2).mpr hmem, hefnf2.mp ⟨hW1, hW2⟩⟩
  · rintro ⟨hraw, hefnf_acc⟩
    obtain ⟨hW1, hW2⟩ := hefnf2.mpr hefnf_acc
    exact ⟨hW1, hW2, (hraw_accepts W hW1 hW2).mp hraw⟩

/-- Effective correctness of `fnfSRNFA` for `ℜ · (𝒦 × 𝔏)` (`Lemma L-fnf-sr`, `main.tex`
lines 1049–1264). -/
theorem acceptsRel₂_fnfSRNFA [Finite α] [DecidableEq α] [DecidableRel D.rel]
    {S M : ℕ} (eα : α ≃ Fin S) (e : IndepSet D ≃ Fin M) {A_R A_K A_L : FinNFA}
    {R : Set (D.TraceMonoid × D.TraceMonoid)} {K L : Set D.TraceMonoid}
    (hR : D.AcceptsRel₂ e A_R R) (hK : D.AcceptsTrace eα A_K K) (hL : D.AcceptsTrace eα A_L L) :
    D.AcceptsRel₂ e
      (FinNFA.fnfSRNFA S M (e (IndepSet.empty D)).val (D.depFn eα) (D.efnfStepFn e)
        (D.indepMaskFn eα e) (D.maskToIdxFn eα e) A_R A_K A_L)
      (D.relConcat R K L) := by
  have hleft := D.acceptsRel₂_fnfSRRightNFA eα e hR hK
  have hright := AcceptsRel₂.inv D (D.acceptsRel₂_fnfSRRightNFA eα e (D.acceptsRel₂_idRelNFA e) hL)
  have hcomp := AcceptsRel₂.comp D hleft hright
  have heq : D.relComp (D.relConcat R K {1})
      {p | (p.2, p.1) ∈ D.relConcat {q | q.1 = q.2} L {1}} = D.relConcat R K L := by
    ext ⟨u, v⟩
    rw [D.mem_relComp]
    simp only [relConcat, Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨w, ⟨x₁, x₂, y, z₁, hxR, hyK, rfl, h1, h2⟩, ⟨a₁, a₂, z, z₂, haeq, hzL, rfl, h3, h4⟩⟩
      simp only [mul_one] at h2 h4
      subst h2; subst h4; subst haeq
      exact ⟨x₁, a₁, y, z, hxR, hyK, hzL, h1, h3⟩
    · rintro ⟨x₁, x₂, y, z, hxR, hyK, hzL, rfl, rfl⟩
      exact ⟨x₂, ⟨x₁, x₂, y, 1, hxR, hyK, rfl, rfl, (mul_one _).symm⟩,
        ⟨x₂, x₂, z, 1, rfl, hzL, rfl, rfl, (mul_one _).symm⟩⟩
  rwa [heq] at hcomp

/-- **Lemma `L-fnf-sr`** (`main.tex` lines 1049–1056): if `ℜ ⊆ 𝕄²` is fnf-automatic and
`𝒦, 𝔏 ⊆ 𝕄` are recognizable, then `ℜ · (𝒦 × 𝔏)` is fnf-automatic. -/
theorem isFNFAutomatic_concat_rec [Finite α]
    {R : Set (D.TraceMonoid × D.TraceMonoid)} {K L : Set D.TraceMonoid}
    (hR : D.IsFNFAutomatic (D.binaryRel R)) (hK : D.IsRecognizable K) (hL : D.IsRecognizable L) :
    D.IsFNFAutomatic (D.binaryRel (D.relConcat R K L)) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let eα := Fintype.equivFin α
  let e := Fintype.equivFin (IndepSet D)
  obtain ⟨A_R, hA_R⟩ := D.exists_finNFA_of_isFNFAutomatic e hR
  obtain ⟨A_K, hA_K⟩ := D.exists_finNFA_of_isRecognizable eα hK
  obtain ⟨A_L, hA_L⟩ := D.exists_finNFA_of_isRecognizable eα hL
  exact (D.acceptsRel₂_fnfSRNFA eα e (D.acceptsRel₂_def.mpr hA_R) hA_K hA_L).isFNFAutomatic

/-- Effective conversion from a recognizable language `FinNFA` to an fnf-automatic `FinNFA`
(`Corollary C-recognizable->fnf-automatic`, `main.tex` lines 1275–1280). -/
theorem acceptsRel₁_recToFNFNFA [Finite α] [DecidableEq α] [DecidableRel D.rel]
    {S M : ℕ} (eα : α ≃ Fin S) (e : IndepSet D ≃ Fin M) {A_L : FinNFA} {L : Set D.TraceMonoid}
    (hL : D.AcceptsTrace eα A_L L) :
    D.AcceptsRel₁ e
      (FinNFA.recToFNFNFA S M (e (IndepSet.empty D)).val (D.depFn eα) (D.efnfStepFn e)
        (D.indepMaskFn eα e) (D.maskToIdxFn eα e) A_L)
      L := by
  have hpair := D.acceptsRel₂_fnfSRRightNFA eα e (D.acceptsRel₂_onePairNFA e) hL
  have hproj := AcceptsRel.projLast D (D.acceptsRel₂_def.mp hpair)
  have heq : {x : Fin 1 → D.TraceMonoid |
      ∃ y : D.TraceMonoid, Fin.snoc x y ∈ D.binaryRel (D.relConcat {(1, 1)} L {1})} =
      D.unaryRel L := by
    ext x
    rw [D.mem_unaryRel]
    simp only [Set.mem_ofPred_eq, D.mem_binaryRel, relConcat, Set.mem_singleton_iff,
      Prod.mk.injEq]
    constructor
    · rintro ⟨y, x₁, x₂, u, z, ⟨rfl, rfl⟩, huL, rfl, h0, _⟩
      have h0' : x 0 = u := by simpa [Fin.snoc_castSucc] using h0
      exact h0'.symm ▸ huL
    · intro hxL
      refine ⟨1, 1, 1, x 0, 1, ⟨rfl, rfl⟩, hxL, rfl, ?_, ?_⟩
      · simp
      · rw [mul_one]
        exact Fin.snoc_last (α := fun _ => D.TraceMonoid) (1 : D.TraceMonoid) x
  rw [D.acceptsRel₁_def]
  rwa [heq] at hproj

/-- **Corollary `C-recognizable->fnf-automatic`** (Part 1, `main.tex` lines 1270–1280): every
recognizable trace language is fnf-automatic. -/
theorem isFNFAutomatic_of_isRecognizable [Finite α] {L : Set D.TraceMonoid}
    (hL : D.IsRecognizable L) : D.IsFNFAutomatic (D.unaryRel L) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let eα := Fintype.equivFin α
  let e := Fintype.equivFin (IndepSet D)
  obtain ⟨A_L, hA_L⟩ := D.exists_finNFA_of_isRecognizable eα hL
  exact (D.acceptsRel₁_recToFNFNFA eα e hA_L).isFNFAutomatic

/-- **Corollary `C-recognizable->fnf-automatic`** (Part 2, `main.tex` lines 1270–1285): for
independent letters `a ∥ b`, the trace language `{[ab]^n | n ∈ ℕ} = {[a^n b^n] | n ∈ ℕ}` is
fnf-automatic but not recognizable. -/
theorem exists_fnfAutomatic_not_recognizable {a b : α} (hab : D.indep a b) :
    ∃ L : Set D.TraceMonoid, D.IsFNFAutomatic (D.unaryRel L) ∧ ¬ D.IsRecognizable L := by
  classical
  let L : Set D.TraceMonoid := {x | ∃ n : ℕ, x = (D.toTrace [a, b]) ^ n}
  let sAB : IndepSet D := ⟨{a, b}, by
    intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · exact hab
    · exact D.indep_symm hab
    · exact absurd rfl hxy⟩
  let sE : IndepSet D := IndepSet.empty D
  have hsAB_trace : sAB.toTrace = D.toTrace [a, b] := by
    symm
    apply IndepSet.toTrace_eq_of_nodup D (by simp [hab.ne])
    intro x; simp [sAB]
  have hrep_trace : ∀ n : ℕ, D.evalFNF (List.replicate n sAB) = (D.toTrace [a, b]) ^ n := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [List.replicate_succ, D.evalFNF_cons, hsAB_trace, ih, pow_succ']
  have hrep_fnf : ∀ n : ℕ, D.IsFNF (List.replicate n sAB) := by
    intro n
    rw [D.isFNF_iff, D.isEFNF_iff]
    refine ⟨fun i hi => ?_, fun X hX => List.eq_of_mem_replicate hX ▸ ⟨a, by simp [sAB]⟩⟩
    rw [List.getElem_replicate, List.getElem_replicate]
    exact D.subset_depSet _
  refine ⟨L, ?_, ?_⟩
  · rw [D.isFNFAutomatic_unaryRel_iff]
    have heq : D.relLang₁ L =
        KStar.kstar ({[sAB]} : Language (IndepSet D)) *
        KStar.kstar ({[sE]} : Language (IndepSet D)) := by
      ext W
      rw [mem_relLang₁, Language.mem_mul]
      constructor
      · rintro ⟨hW, n, hn⟩
        obtain ⟨m, hm⟩ := (D.isEFNF_and_evalFNF_eq_iff).mp ⟨hW, hn⟩
        have hfnf : D.fnf ((D.toTrace [a, b]) ^ n) = List.replicate n sAB := by
          rw [← hrep_trace n]; exact D.fnf_evalFNF (hrep_fnf n)
        rw [hfnf] at hm
        rw [hm]
        exact ⟨List.replicate n sAB, Language.mem_kstar.mpr ⟨List.replicate n [sAB], by simp,
          fun y hy => by simpa using List.eq_of_mem_replicate hy⟩,
          List.replicate m sE, Language.mem_kstar.mpr ⟨List.replicate m [sE], by simp,
          fun y hy => by simpa using List.eq_of_mem_replicate hy⟩, rfl⟩
      · rintro ⟨u, hu, v, hv, rfl⟩
        obtain ⟨us, rfl, hus⟩ := Language.mem_kstar.mp hu
        obtain ⟨vs, rfl, hvs⟩ := Language.mem_kstar.mp hv
        have hu_eq : us.flatten = List.replicate us.length sAB := by
          clear hvs hv hu
          induction us with
          | nil => rfl
          | cons y ys ih =>
            have hy : y = [sAB] := hus y List.mem_cons_self
            simp [hy, ih (fun z hz => hus z (List.mem_cons_of_mem y hz)), List.replicate_succ]
        have hv_eq : vs.flatten = List.replicate vs.length sE := by
          clear hus hu hv hu_eq
          induction vs with
          | nil => rfl
          | cons y ys ih =>
            have hy : y = [sE] := hvs y List.mem_cons_self
            simp [hy, ih (fun z hz => hvs z (List.mem_cons_of_mem y hz)), List.replicate_succ]
        rw [hu_eq, hv_eq]
        exact ⟨((D.isFNF_iff).mp (hrep_fnf us.length)).1.append_replicate_empty vs.length,
          us.length, by rw [D.evalFNF_append_replicate_empty, hrep_trace]⟩
    rw [heq]
    exact Cslib.Language.IsRegular.mul
      (Cslib.Language.IsRegular.kstar (Cslib.Language.IsRegular.char sAB))
      (Cslib.Language.IsRegular.kstar (Cslib.Language.IsRegular.char sE))
  · intro hrec
    rw [D.isRecognizable_iff] at hrec
    obtain ⟨σ, hfin, M, hM⟩ := hrec
    let f : Fin (Fintype.card σ + 1) → σ := fun k => M.eval (List.replicate k.val a)
    obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
    have hcomm : Commute (D.toTrace [a]) (D.toTrace [b]) := D.toTrace_singleton_comm hab
    have hrep_ab : ∀ n : ℕ,
        D.toTrace (List.replicate n a ++ List.replicate n b) = (D.toTrace [a, b]) ^ n := by
      intro n
      have h1 : D.toTrace [a, b] = D.toTrace [a] * D.toTrace [b] := rfl
      have h2 : ∀ (x : α) (k : ℕ), D.toTrace (List.replicate k x) = (D.toTrace [x]) ^ k := by
        intro x k; induction k with
        | zero => simp
        | succ k ih =>
          rw [List.replicate_succ,
            show x :: List.replicate k x = [x] ++ List.replicate k x from rfl,
            D.toTrace_append, ih, pow_succ']
      rw [D.toTrace_append, h2, h2, h1, hcomm.mul_pow]
    have hmem_i : List.replicate i.val a ++ List.replicate i.val b ∈ M.accepts := by
      rw [hM, D.mem_tracePreimage]; exact ⟨i.val, hrep_ab i.val⟩
    have hmem_j : List.replicate j.val a ++ List.replicate i.val b ∈ M.accepts := by
      rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append] at hmem_i ⊢
      dsimp only [f, DFA.eval] at hfeq
      rw [← hfeq]; exact hmem_i
    rw [hM, D.mem_tracePreimage] at hmem_j
    obtain ⟨n, hn⟩ := hmem_j
    have hcnt_pow : ∀ (x : D.TraceMonoid) (k : ℕ) (z : α),
        D.traceCount (x ^ k) z = k * D.traceCount x z := by
      intro x k z; induction k with
      | zero => rw [pow_zero, Nat.zero_mul, ← D.toTrace_nil, D.traceCount_toTrace]; rfl
      | succ k ih => rw [pow_succ', D.traceCount_mul, ih, Nat.succ_mul, Nat.add_comm]
    have hca := congrArg (fun t => D.traceCount t a) hn
    have hcb := congrArg (fun t => D.traceCount t b) hn
    simp only [hcnt_pow, D.traceCount_toTrace, List.count_append, List.count_replicate,
      List.count_cons, List.count_nil, beq_self_eq_true, beq_iff_eq, hab.ne, hab.ne.symm,
      ↓reduceIte, Nat.add_zero, Nat.zero_add, mul_one] at hca hcb
    exact hij (Fin.ext (hcb.trans hca.symm))

end DependenceAlphabet

end Papers.arxiv_2507_15733
