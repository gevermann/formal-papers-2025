module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franck Ramaharo, "The bracket polynomial of
   the Celtic link shadow $CK_4^{2n}$", arXiv:2508.10410, https://arxiv.org/abs/2508.10410.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_10410.CelticDiagram
public import TauCeti.KnotTheory.PDCode.VertexResolution
import all TauCeti.KnotTheory.PDCode.Basic
import all TauCeti.KnotTheory.PDCode.VertexResolution
import Mathlib.Tactic.Ring

/-!
# Recursive Bracket Identities for the Celtic Link Shadow $\mathit{CK}_4^{2n}$

Formalization of Lemma 3.2 (`\label{eq:R1}`--`\label{eq:R4}`) and Lemma 3.3
(`\label{eq:Rec2}`--`\label{eq:Rec5}`) of Franck Ramaharo, *The bracket polynomial of the Celtic
link shadow $CK_4^{2n}$* (`arXiv:2508.10410`).

## Main declarations

* `Papers.arxiv_2508_10410.shadowBracket_celticShadow_zero`,
  `Papers.arxiv_2508_10410.shadowBracket_v21Celtic_zero`: base cases `\label{eq:Rec2}`,
  `\label{eq:Rec3}`.
* `Papers.arxiv_2508_10410.shadowBracket_hCeltic_succ`,
  `Papers.arxiv_2508_10410.shadowBracket_vvCeltic_succ`,
  `Papers.arxiv_2508_10410.shadowBracket_hhvCeltic_succ`,
  `Papers.arxiv_2508_10410.shadowBracket_vhvCeltic_succ`: Lemma 3.2
  (`\label{eq:R1}`--`\label{eq:R4}`).
* `Papers.arxiv_2508_10410.shadowBracket_celticShadow_succ`,
  `Papers.arxiv_2508_10410.shadowBracket_v21Celtic_succ`: Lemma 3.3.

## Source correspondence

* `main.tex` (`\label{eq:R1}`--`\label{eq:R4}`,
  `\label{eq:Rec2}`--`\label{eq:Rec5}`).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2508_10410

open TauCeti TauCeti.PDCode Equiv Equiv.Perm

section CelticRecursion

/-- Base case `\label{eq:Rec2}`: $\langle \mathit{CK}_4^2 \rangle = x^2 + x$. -/
theorem shadowBracket_celticShadow_zero :
    shadowBracket (celticShadow 0) = Polynomial.X ^ 2 + Polynomial.X := by
  rw [shadowBracket_one_crossing]
  have hslot : ∀ (i : Fin 1) (s : Fin 4),
      (celticShadow 0).edgePair.val (crossingSlotEquiv 1 (i, s)) =
        crossingSlotEquiv 1 (celticBaseSlotPair.val (i, s)) := fun i s ↦ by
    change (PerfectMatching.congr (crossingSlotEquiv 1) celticBaseSlotPair).val
      (crossingSlotEquiv 1 (i, s)) = _
    rw [PerfectMatching.congr_val_apply_apply]
  have h1 : (celticShadow 0).stateLoopCount (fun _ ↦ true) = 2 := by
    rw [← slotOrbitCount_eq (celticShadow 0) (fun p ↦ celticBaseSlotPair.val p)
      rfl rfl (fun _ ↦ rfl) (fun ⟨i, s⟩ ↦ hslot i s), slotOrbitCount_def,
      celticBaseSlotPair_def, PerfectMatching.val_mk]
    decide
  have h0 : (celticShadow 0).stateLoopCount (fun _ ↦ false) = 1 := by
    rw [← slotOrbitCount_eq (celticShadow 0) (fun p ↦ celticBaseSlotPair.val p)
      rfl rfl (fun _ ↦ rfl) (fun ⟨i, s⟩ ↦ hslot i s), slotOrbitCount_def,
      celticBaseSlotPair_def, PerfectMatching.val_mk]
    decide
  simp only [h1, h0, pow_one, add_comm]

/-- Base case `\label{eq:Rec3}`: $\langle V_2^1 \mathit{CK}_4^2 \rangle = x$. -/
theorem shadowBracket_v21Celtic_zero : shadowBracket (v21Celtic 0) = Polynomial.X := by
  rw [shadowBracket_def,
    Fintype.sum_eq_single Fin.elim0 (fun s hs ↦ absurd (funext fun i ↦ i.elim0) hs)]
  have hslot : celticBase.edgePair.val (crossingSlotEquiv 1 (0, 0)) =
      crossingSlotEquiv 1 (0, 1) := by
    change (PerfectMatching.congr (crossingSlotEquiv 1) celticBaseSlotPair).val
      (crossingSlotEquiv 1 (0, 0)) = _
    rw [PerfectMatching.congr_val_apply_apply, celticBaseSlotPair_def, PerfectMatching.val_mk]
    decide
  have hslot2 : celticBase.edgePair.val (crossingSlotEquiv 1 (0, 2)) =
      crossingSlotEquiv 1 (0, 3) := by
    change (PerfectMatching.congr (crossingSlotEquiv 1) celticBaseSlotPair).val
      (crossingSlotEquiv 1 (0, 2)) = _
    rw [PerfectMatching.congr_val_apply_apply, celticBaseSlotPair_def, PerfectMatching.val_mk]
    decide
  have hne13 : crossingSlotEquiv 1 (0, 1) ≠ crossingSlotEquiv 1 (0, 3) :=
    fun h ↦ absurd ((crossingSlotEquiv 1).injective h) (by decide)
  have hne31 : crossingSlotEquiv 1 (0, 3) ≠ crossingSlotEquiv 1 (0, 1) := hne13.symm
  have hne30 : crossingSlotEquiv 1 (0, 3) ≠ crossingSlotEquiv 1 (0, 0) :=
    fun h ↦ absurd ((crossingSlotEquiv 1).injective h) (by decide)
  have hcc : (v21Celtic 0).crossinglessComponentCount = 1 := by
    rw [v21Celtic_def, celticLastMiddle_def, celticShadow_zero,
      resolveCrossing_crossinglessComponentCount, detachedCircleCount_eq]
    have hov0 : celticBase.overPair (Fin.last (3 * 0)) = true := rfl
    have hcc0 : celticBase.crossinglessComponentCount = 0 := rfl
    have hs0 : slotSmoothing (bif false then celticBase.overPair (Fin.last (3 * 0))
        else !celticBase.overPair (Fin.last (3 * 0))) 0 = 3 := by
      simp only [Bool.cond_false, hov0, Bool.not_true, ← celticSlotSmooth_eq]; decide
    have hs2 : slotSmoothing (bif false then celticBase.overPair (Fin.last (3 * 0))
        else !celticBase.overPair (Fin.last (3 * 0))) 2 = 1 := by
      simp only [Bool.cond_false, hov0, Bool.not_true, ← celticSlotSmooth_eq]; decide
    have hcr0 : celticBase.crossing (Fin.last (3 * 0)) 0 = crossingSlotEquiv 1 (0, 0) := by
      rw [crossing_apply]; rfl
    have hcr1 : celticBase.crossing (Fin.last (3 * 0)) 1 = crossingSlotEquiv 1 (0, 1) := by
      rw [crossing_apply]; rfl
    have hcr2 : celticBase.crossing (Fin.last (3 * 0)) 2 = crossingSlotEquiv 1 (0, 2) := by
      rw [crossing_apply]; rfl
    have hcr3 : celticBase.crossing (Fin.last (3 * 0)) 3 = crossingSlotEquiv 1 (0, 3) := by
      rw [crossing_apply]; rfl
    simp only [hs0, hs2, hcr0, hcr1, hcr2, hcr3, hslot, hslot2, hne13, hne31, hne30,
      hcc0, true_and, false_and, false_or, ↓reduceIte, zero_add]
  have horb : orbitCount ((v21Celtic 0).statePerm Fin.elim0) = 0 := by
    rw [show (v21Celtic 0).statePerm Fin.elim0 = 1 from Perm.ext fun x ↦ x.elim0,
      orbitCount_one, Nat.card_eq_fintype_card, Fintype.card_fin]
  have h0 : (v21Celtic 0).stateLoopCount Fin.elim0 = 1 := by
    rw [stateLoopCount_def, hcc, horb]
  simp only [h0, pow_one]

theorem appendCelticCell_edgePair_inl {k : ℕ} (D : PDCode k) (p₁ p₂ : Fin (4 * k))
    (hp : p₂ ≠ p₁) (hpe : p₂ ≠ D.edgePair.val p₁) (x : Fin (4 * k)) :
    (appendCelticCell D p₁ p₂ hp hpe).edgePair.val (celticCellHalfEquiv k (.inl x)) =
      celticCellHalfEquiv k (appendCelticCellFun D.edgePair.val p₁ p₂ (.inl x)) :=
  appendCelticCell_edgePair_val_apply D p₁ p₂ hp hpe (.inl x)

theorem appendCelticCell_edgePair_inr {k : ℕ} (D : PDCode k) (p₁ p₂ : Fin (4 * k))
    (hp : p₂ ≠ p₁) (hpe : p₂ ≠ D.edgePair.val p₁) (j : Fin 3) (s : Fin 4) :
    (appendCelticCell D p₁ p₂ hp hpe).edgePair.val (celticCellHalfEquiv k (.inr (j, s))) =
      celticCellHalfEquiv k (appendCelticCellFun D.edgePair.val p₁ p₂ (.inr (j, s))) :=
  appendCelticCell_edgePair_val_apply D p₁ p₂ hp hpe (.inr (j, s))

/-- Resolving the rightmost three crossings `M, T, B` of `appendCelticCell D p₁ p₂` gives all
diagrammatic reductions of Lemma 3.2 (`eq:R1`--`eq:R4`). -/
theorem resolveCrossing_appendCelticCell_steps {k : ℕ} (D : PDCode k) (hD_he : D.halfEdge = 1)
    (hD_ov : D.overPair = fun _ ↦ true) (p₁ p₂ : Fin (4 * k))
    (hp : p₂ ≠ p₁) (hpe : p₂ ≠ D.edgePair.val p₁) :
    let C := appendCelticCell D p₁ p₂ hp hpe
    let H := C.resolveCrossing (Fin.last (k + 2)) true
    let HH := H.resolveCrossing ⟨k, by omega⟩ true
    let V := C.resolveCrossing (Fin.last (k + 2)) false
    let VV := V.resolveCrossing ⟨k, by omega⟩ false
    let HV := V.resolveCrossing ⟨k, by omega⟩ true
    H.overPair ⟨k, by omega⟩ = true ∧
      H.edgePair.val (H.crossing ⟨k, by omega⟩ 1) = H.crossing ⟨k, by omega⟩ 2 ∧
      H.edgePair.val (H.crossing ⟨k, by omega⟩ 0) ≠ H.crossing ⟨k, by omega⟩ 3 ∧
      VV.overPair ⟨k, by omega⟩ = true ∧
      VV.edgePair.val (VV.crossing ⟨k, by omega⟩ 1) = VV.crossing ⟨k, by omega⟩ 2 ∧
      VV.edgePair.val (VV.crossing ⟨k, by omega⟩ 0) ≠ VV.crossing ⟨k, by omega⟩ 3 ∧
      HH = VV ∧ VV.resolveCrossing ⟨k, by omega⟩ true = D ∧
      HV.resolveCrossing ⟨k, by omega⟩ true = D.reconnect p₁ p₂ ∧
      HV.resolveCrossing ⟨k, by omega⟩ false = D := by
  intro C H HH V VV HV
  have hcT : ∀ s : Fin 4, C.crossing ((Fin.last (k + 2)).succAbove ⟨k, by omega⟩) s =
      celticCellHalfEquiv k (.inr (0, s)) := fun s ↦ by
    have h : (Fin.last (k + 2)).succAbove ⟨k, by omega⟩ = Fin.natAdd k (0 : Fin 3) := by
      ext
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_last, show k < k + 2 by omega,
        ↓reduceIte, Fin.val_castSucc, Fin.val_natAdd, Fin.val_zero, add_zero]
    rw [crossing_apply, h, celticCellHalfEquiv_inr]; rfl
  have hcB : ∀ s : Fin 4, C.crossing ((Fin.last (k + 2)).succAbove ⟨k + 1, by omega⟩) s =
      celticCellHalfEquiv k (.inr (1, s)) := fun s ↦ by
    have h : (Fin.last (k + 2)).succAbove ⟨k + 1, by omega⟩ = Fin.natAdd k (1 : Fin 3) := by
      ext
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_last, show k + 1 < k + 2 by omega,
        ↓reduceIte, Fin.val_castSucc, Fin.val_natAdd, Fin.val_one]
    rw [crossing_apply, h, celticCellHalfEquiv_inr]; rfl
  have hcM : ∀ s : Fin 4, C.crossing (Fin.last (k + 2)) s =
      celticCellHalfEquiv k (.inr (2, s)) := fun s ↦ by
    have h : Fin.last (k + 2) = Fin.natAdd k (2 : Fin 3) := by ext; simp
    rw [crossing_apply, h, celticCellHalfEquiv_inr]; rfl
  have hcOld : ∀ (i : Fin k) (s : Fin 4),
      C.crossing ((Fin.last (k + 2)).succAbove (Fin.castAdd 2 i)) s =
        celticCellHalfEquiv k (.inl (crossingSlotEquiv k (i, s))) := fun i s ↦ by
    have h : (Fin.last (k + 2)).succAbove (Fin.castAdd 2 i) = Fin.castAdd 3 i := by
      ext
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_last, Fin.val_castAdd,
        show i.val < k + 2 by omega, ↓reduceIte, Fin.val_castSucc]
    rw [crossing_apply, h, celticCellHalfEquiv_inl]; rfl
  obtain ⟨⟨ip₁, sp₁⟩, hsp₁⟩ := (crossingSlotEquiv k).surjective p₁
  obtain ⟨⟨iep₁, sep₁⟩, hsep₁⟩ := (crossingSlotEquiv k).surjective (D.edgePair.val p₁)
  obtain ⟨⟨ip₂, sp₂⟩, hsp₂⟩ := (crossingSlotEquiv k).surjective p₂
  obtain ⟨⟨iep₂, sep₂⟩, hsep₂⟩ := (crossingSlotEquiv k).surjective (D.edgePair.val p₂)
  have hB_succ : (⟨k, by omega⟩ : Fin (k + 2)).succAbove ⟨k, by omega⟩ = ⟨k + 1, by omega⟩ := by
    ext; simp [Fin.succAbove]
  have hOld1 : ∀ i : Fin k,
      (⟨k, by omega⟩ : Fin (k + 2)).succAbove (Fin.castAdd 1 i) = Fin.castAdd 2 i := fun i ↦ by
    ext
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castAdd, show i.val < k by omega,
      ↓reduceIte, Fin.val_castSucc]
  have hOld2 : ∀ i : Fin k, (⟨k, by omega⟩ : Fin (k + 1)).succAbove i = Fin.castAdd 1 i :=
    fun i ↦ by
      ext
      simp only [Fin.succAbove, Fin.lt_def, show i.val < k by omega, ↓reduceIte,
        Fin.val_castSucc, Fin.val_castAdd]
  have hH_T12 : H.edgePair.val (H.crossing ⟨k, by omega⟩ 1) = H.crossing ⟨k, by omega⟩ 2 := by
    rw [crossing_resolveCrossing, crossing_resolveCrossing]
    exact C.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing (Fin.last (k + 2)) true
      (m := 3)
      (by rw [hcT, hcM, appendCelticCell_edgePair_inr]; rfl)
      (by dsimp only [C]; rw [hcM, hcT, appendCelticCell_edgePair_inr]; rfl)
  have hH_T0 : H.edgePair.val (H.crossing ⟨k, by omega⟩ 0) =
      crossingSlotEquiv (k + 2) (Fin.castAdd 2 ip₁, sp₁) := by
    rw [crossing_resolveCrossing]; exact C.resolveCrossing_edgePair_val_of_edgePair_val_eq _ true
      (by rw [hcT, hcOld, appendCelticCell_edgePair_inr, appendCelticCellFun_def, ← hsp₁])
  have hH_T3 : H.edgePair.val (H.crossing ⟨k, by omega⟩ 3) =
      crossingSlotEquiv (k + 2) (Fin.castAdd 2 iep₁, sep₁) := by
    rw [crossing_resolveCrossing]; exact C.resolveCrossing_edgePair_val_of_edgePair_val_eq _ true
      (by rw [hcT, hcOld, appendCelticCell_edgePair_inr, appendCelticCellFun_def, ← hsep₁])
  have hH_T03 : H.edgePair.val (H.crossing ⟨k, by omega⟩ 0) ≠ H.crossing ⟨k, by omega⟩ 3 := by
    rw [hH_T0, crossing_resolveCrossing, ne_eq, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
    rintro ⟨h, _⟩; have := congrArg Fin.val h; simp at this; omega
  have hH_B12 :
      H.edgePair.val (H.crossing ⟨k + 1, by omega⟩ 1) = H.crossing ⟨k + 1, by omega⟩ 2 := by
    rw [crossing_resolveCrossing, crossing_resolveCrossing]
    exact C.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing (Fin.last (k + 2)) true
      (m := 1)
      (by rw [hcB, hcM, appendCelticCell_edgePair_inr]; rfl)
      (by dsimp only [C]; rw [hcM, hcB, appendCelticCell_edgePair_inr]; rfl)
  have hH_B0 : H.edgePair.val (H.crossing ⟨k + 1, by omega⟩ 0) =
      crossingSlotEquiv (k + 2) (Fin.castAdd 2 iep₂, sep₂) := by
    rw [crossing_resolveCrossing]; exact C.resolveCrossing_edgePair_val_of_edgePair_val_eq _ true
      (by rw [hcB, hcOld, appendCelticCell_edgePair_inr, appendCelticCellFun_def, ← hsep₂])
  have hH_B3 : H.edgePair.val (H.crossing ⟨k + 1, by omega⟩ 3) =
      crossingSlotEquiv (k + 2) (Fin.castAdd 2 ip₂, sp₂) := by
    rw [crossing_resolveCrossing]; exact C.resolveCrossing_edgePair_val_of_edgePair_val_eq _ true
      (by rw [hcB, hcOld, appendCelticCell_edgePair_inr, appendCelticCellFun_def, ← hsp₂])
  have hV_T0 : V.edgePair.val (V.crossing ⟨k, by omega⟩ 0) =
      crossingSlotEquiv (k + 2) (Fin.castAdd 2 ip₁, sp₁) := by
    rw [crossing_resolveCrossing]; exact C.resolveCrossing_edgePair_val_of_edgePair_val_eq _ false
      (by rw [hcT, hcOld, appendCelticCell_edgePair_inr, appendCelticCellFun_def, ← hsp₁])
  have hV_T3 : V.edgePair.val (V.crossing ⟨k, by omega⟩ 3) =
      crossingSlotEquiv (k + 2) (Fin.castAdd 2 iep₁, sep₁) := by
    rw [crossing_resolveCrossing]; exact C.resolveCrossing_edgePair_val_of_edgePair_val_eq _ false
      (by rw [hcT, hcOld, appendCelticCell_edgePair_inr, appendCelticCellFun_def, ← hsep₁])
  have hV_T1_B2 : V.edgePair.val (V.crossing ⟨k, by omega⟩ 1) = V.crossing ⟨k + 1, by omega⟩ 2 := by
    rw [crossing_resolveCrossing, crossing_resolveCrossing]
    exact C.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing (Fin.last (k + 2)) false
      (m := 3)
      (by rw [hcT, hcM, appendCelticCell_edgePair_inr]; rfl)
      (by dsimp only [C]; rw [hcM, hcB, appendCelticCell_edgePair_inr]; rfl)
  have hV_T2_B1 : V.edgePair.val (V.crossing ⟨k, by omega⟩ 2) = V.crossing ⟨k + 1, by omega⟩ 1 := by
    rw [crossing_resolveCrossing, crossing_resolveCrossing]
    exact C.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing (Fin.last (k + 2)) false
      (m := 2)
      (by rw [hcT, hcM, appendCelticCell_edgePair_inr]; rfl)
      (by dsimp only [C]; rw [hcM, hcB, appendCelticCell_edgePair_inr]; rfl)
  have hV_B0 : V.edgePair.val (V.crossing ⟨k + 1, by omega⟩ 0) =
      crossingSlotEquiv (k + 2) (Fin.castAdd 2 iep₂, sep₂) := by
    rw [crossing_resolveCrossing]; exact C.resolveCrossing_edgePair_val_of_edgePair_val_eq _ false
      (by rw [hcB, hcOld, appendCelticCell_edgePair_inr, appendCelticCellFun_def, ← hsep₂])
  have hV_B3 : V.edgePair.val (V.crossing ⟨k + 1, by omega⟩ 3) =
      crossingSlotEquiv (k + 2) (Fin.castAdd 2 ip₂, sp₂) := by
    rw [crossing_resolveCrossing]; exact C.resolveCrossing_edgePair_val_of_edgePair_val_eq _ false
      (by rw [hcB, hcOld, appendCelticCell_edgePair_inr, appendCelticCellFun_def, ← hsp₂])
  have hVV_B12 : VV.edgePair.val (VV.crossing ⟨k, by omega⟩ 1) = VV.crossing ⟨k, by omega⟩ 2 := by
    rw [crossing_resolveCrossing, crossing_resolveCrossing]
    exact V.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing ⟨k, by omega⟩ false (m := 2)
      (by rw [hB_succ]; exact V.edgePair.apply_eq_of_apply_eq hV_T2_B1)
      (by dsimp only [V, C]; rw [hB_succ]; exact hV_T1_B2)
  have hVV_B0 : VV.edgePair.val (VV.crossing ⟨k, by omega⟩ 0) =
      crossingSlotEquiv (k + 1) (Fin.castAdd 1 iep₂, sep₂) := by
    rw [crossing_resolveCrossing]; exact V.resolveCrossing_edgePair_val_of_edgePair_val_eq _ false
      (by rw [hB_succ, hOld1]; exact hV_B0)
  have hVV_B3 : VV.edgePair.val (VV.crossing ⟨k, by omega⟩ 3) =
      crossingSlotEquiv (k + 1) (Fin.castAdd 1 ip₂, sp₂) := by
    rw [crossing_resolveCrossing]; exact V.resolveCrossing_edgePair_val_of_edgePair_val_eq _ false
      (by rw [hB_succ, hOld1]; exact hV_B3)
  have hVV_B03 : VV.edgePair.val (VV.crossing ⟨k, by omega⟩ 0) ≠ VV.crossing ⟨k, by omega⟩ 3 := by
    rw [hVV_B0, crossing_resolveCrossing, ne_eq, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
    rintro ⟨h, _⟩; have := congrArg Fin.val h; simp at this; omega
  have hOld_unchanged : ∀ (i j : Fin k) (s u : Fin 4),
      crossingSlotEquiv k (i, s) ≠ p₁ → crossingSlotEquiv k (i, s) ≠ D.edgePair.val p₁ →
      crossingSlotEquiv k (i, s) ≠ p₂ → crossingSlotEquiv k (i, s) ≠ D.edgePair.val p₂ →
      D.edgePair.val (crossingSlotEquiv k (i, s)) = crossingSlotEquiv k (j, u) →
      C.edgePair.val (C.crossing ((Fin.last (k + 2)).succAbove (Fin.castAdd 2 i)) s) =
        C.crossing ((Fin.last (k + 2)).succAbove (Fin.castAdd 2 j)) u := by
    intro i j s u hz1 hz2 hz3 hz4 hju
    rw [hcOld, hcOld, appendCelticCell_edgePair_inl]
    simp only [appendCelticCellFun_def, hz1, hz2, hz3, hz4, ↓reduceIte, hju]
  have hdet_C : ∀ t : Bool, detachedCircleCount C (Fin.last (k + 2)) t = 0 := fun t ↦ by
    rw [detachedCircleCount_eq, Nat.add_eq_zero_iff, ite_eq_right_iff, ite_eq_right_iff]
    refine ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩
    · rw [hcM, hcM, appendCelticCell_edgePair_inr, appendCelticCellFun_def] at h1
      have h2 := (celticCellHalfEquiv k).injective h1
      cases h2
    · rcases h1 with h1 | ⟨h1, _⟩ | ⟨_, h1⟩
      · rw [hcM, hcM, appendCelticCell_edgePair_inr, appendCelticCellFun_def] at h1
        have h2 := (celticCellHalfEquiv k).injective h1
        cases h2
      · rw [hcM, hcM, appendCelticCell_edgePair_inr, appendCelticCellFun_def] at h1
        have h2 := (celticCellHalfEquiv k).injective h1
        cases h2
      · rw [hcM, hcM, appendCelticCell_edgePair_inr, appendCelticCellFun_def] at h1
        have h2 := (celticCellHalfEquiv k).injective h1
        cases h2
  have hdet_H : detachedCircleCount H ⟨k, by omega⟩ true = 0 := by
    rw [detachedCircleCount_eq, Nat.add_eq_zero_iff, ite_eq_right_iff, ite_eq_right_iff]
    refine ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩
    · rw [hH_T0, crossing_resolveCrossing] at h1
      have h2 := congrArg (fun p ↦ p.1.val) ((crossingSlotEquiv (k + 2)).injective h1)
      simp at h2; omega
    · have hs0 : slotSmoothing (bif true then H.overPair ⟨k, by omega⟩ else
          !H.overPair ⟨k, by omega⟩) 0 = 1 := rfl
      have hs2 : slotSmoothing (bif true then H.overPair ⟨k, by omega⟩ else
          !H.overPair ⟨k, by omega⟩) 2 = 3 := rfl
      rw [hs0, hs2] at h1
      rcases h1 with h1 | ⟨h1, _⟩ | ⟨_, h1⟩
      · rw [H.edgePair.apply_eq_of_apply_eq hH_T12, crossing_resolveCrossing,
          crossing_resolveCrossing] at h1
        have h2 := congrArg Prod.snd ((crossingSlotEquiv (k + 2)).injective h1)
        simp at h2
      · rw [H.edgePair.apply_eq_of_apply_eq hH_T12, crossing_resolveCrossing,
          crossing_resolveCrossing] at h1
        have h2 := congrArg Prod.snd ((crossingSlotEquiv (k + 2)).injective h1)
        simp at h2
      · exact absurd h1 hH_T03
  have hdet_V : ∀ t : Bool, detachedCircleCount V ⟨k, by omega⟩ t = 0 := fun t ↦ by
    rw [detachedCircleCount_eq, Nat.add_eq_zero_iff, ite_eq_right_iff, ite_eq_right_iff]
    refine ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩
    · rw [hV_T0, crossing_resolveCrossing] at h1
      have h2 := congrArg (fun p ↦ p.1.val) ((crossingSlotEquiv (k + 2)).injective h1)
      simp at h2; omega
    · rcases h1 with h1 | ⟨h1, _⟩ | ⟨_, h1⟩
      · rw [hV_T2_B1, crossing_resolveCrossing, crossing_resolveCrossing] at h1
        have h2 := congrArg (fun p ↦ p.1.val) ((crossingSlotEquiv (k + 2)).injective h1)
        simp at h2
      · rw [hV_T2_B1, crossing_resolveCrossing, crossing_resolveCrossing] at h1
        have h2 := congrArg (fun p ↦ p.1.val) ((crossingSlotEquiv (k + 2)).injective h1)
        simp at h2
      · rw [hV_T0, crossing_resolveCrossing] at h1
        have h2 := congrArg (fun p ↦ p.1.val) ((crossingSlotEquiv (k + 2)).injective h1)
        simp at h2; omega
  have hdet_V_false : detachedCircleCount V ⟨k, by omega⟩ false = 0 := hdet_V false
  have hdet_V_true : detachedCircleCount V ⟨k, by omega⟩ true = 0 := hdet_V true
  have hHH_eq_VV : HH = VV := by
    apply PDCode.ext
    · rfl
    · refine Subtype.ext (Equiv.ext fun x ↦ ?_)
      obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv (k + 1)).surjective x
      rcases eq_or_ne i ⟨k, by omega⟩ with rfl | hik
      · fin_cases s
        · change HH.edgePair.val (crossingSlotEquiv (k + 1) (⟨k, by omega⟩, 0)) =
            VV.edgePair.val (crossingSlotEquiv (k + 1) (⟨k, by omega⟩, 0))
          rw [← V.crossing_resolveCrossing ⟨k, by omega⟩ false ⟨k, by omega⟩ 0, hVV_B0]
          dsimp only [HH]
          exact H.resolveCrossing_edgePair_val_of_edgePair_val_eq ⟨k, by omega⟩ true
            (by rw [hB_succ, hOld1]; exact hH_B0)
        · change HH.edgePair.val (crossingSlotEquiv (k + 1) (⟨k, by omega⟩, 1)) =
            VV.edgePair.val (crossingSlotEquiv (k + 1) (⟨k, by omega⟩, 1))
          rw [← V.crossing_resolveCrossing ⟨k, by omega⟩ false ⟨k, by omega⟩ 1, hVV_B12,
            V.crossing_resolveCrossing ⟨k, by omega⟩ false ⟨k, by omega⟩ 2]
          dsimp only [HH]
          exact H.resolveCrossing_edgePair_val_of_edgePair_val_eq ⟨k, by omega⟩ true
            (by rw [hB_succ]; exact hH_B12)
        · change HH.edgePair.val (crossingSlotEquiv (k + 1) (⟨k, by omega⟩, 2)) =
            VV.edgePair.val (crossingSlotEquiv (k + 1) (⟨k, by omega⟩, 2))
          rw [← V.crossing_resolveCrossing ⟨k, by omega⟩ false ⟨k, by omega⟩ 2,
            VV.edgePair.apply_eq_of_apply_eq hVV_B12,
            V.crossing_resolveCrossing ⟨k, by omega⟩ false ⟨k, by omega⟩ 1]
          dsimp only [HH]
          exact H.resolveCrossing_edgePair_val_of_edgePair_val_eq ⟨k, by omega⟩ true
            (by rw [hB_succ]; exact H.edgePair.apply_eq_of_apply_eq hH_B12)
        · change HH.edgePair.val (crossingSlotEquiv (k + 1) (⟨k, by omega⟩, 3)) =
            VV.edgePair.val (crossingSlotEquiv (k + 1) (⟨k, by omega⟩, 3))
          rw [← V.crossing_resolveCrossing ⟨k, by omega⟩ false ⟨k, by omega⟩ 3, hVV_B3]
          dsimp only [HH]
          exact H.resolveCrossing_edgePair_val_of_edgePair_val_eq ⟨k, by omega⟩ true
            (by rw [hB_succ, hOld1]; exact hH_B3)
      · obtain ⟨i₀, rfl⟩ := Fin.exists_succAbove_eq hik; rw [hOld2]
        let z := crossingSlotEquiv k (i₀, s)
        by_cases hz1 : z = p₁
        · obtain ⟨rfl, rfl⟩ := (crossingSlotEquiv k).injective (hz1.trans hsp₁.symm)
          dsimp only [HH, VV]
          rw [H.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing_twice ⟨k, by omega⟩ true
              (m := 0) (m' := 2)
              (by rw [hOld1, crossing_resolveCrossing]; exact H.edgePair.apply_eq_of_apply_eq hH_T0)
              (by simp only [cond_eq_ite, ↓reduceIte, Fin.isValue, crossing_apply]; exact hH_T12)
              (by simp only [cond_eq_ite, ↓reduceIte, Fin.isValue, crossing_apply]
                  rw [hOld1]; exact hH_T3),
            V.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing ⟨k, by omega⟩ false
              (m := 0)
              (by rw [hOld1, crossing_resolveCrossing]; exact V.edgePair.apply_eq_of_apply_eq hV_T0)
              (by dsimp only [V, C]; rw [hOld1]; exact hV_T3)]
        · by_cases hz2 : z = D.edgePair.val p₁
          · obtain ⟨rfl, rfl⟩ := (crossingSlotEquiv k).injective (hz2.trans hsep₁.symm)
            dsimp only [HH, VV]
            rw [H.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing_twice ⟨k, by omega⟩ true
                (m := 3) (m' := 1)
                (by rw [hOld1, crossing_resolveCrossing]
                    exact H.edgePair.apply_eq_of_apply_eq hH_T3)
                (by simp only [cond_eq_ite, ↓reduceIte, Fin.isValue, crossing_apply]
                    exact H.edgePair.apply_eq_of_apply_eq hH_T12)
                (by simp only [cond_eq_ite, ↓reduceIte, Fin.isValue, crossing_apply]
                    rw [hOld1]; exact hH_T0),
              V.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing ⟨k, by omega⟩ false
                (m := 3)
                (by rw [hOld1, crossing_resolveCrossing]
                    exact V.edgePair.apply_eq_of_apply_eq hV_T3)
                (by dsimp only [V, C]; rw [hOld1]; exact hV_T0)]
          · by_cases hz3 : z = p₂
            · obtain ⟨rfl, rfl⟩ := (crossingSlotEquiv k).injective (hz3.trans hsp₂.symm)
              dsimp only [HH, VV]
              rw [H.resolveCrossing_edgePair_val_of_edgePair_val_eq ⟨k, by omega⟩ true
                  (i := Fin.castAdd 1 ip₂) (k := sp₂) (j := ⟨k, by omega⟩) (l := 3)
                  (by dsimp only [H]; rw [hOld1, hB_succ, crossing_resolveCrossing]
                      exact H.edgePair.apply_eq_of_apply_eq hH_B3),
                V.resolveCrossing_edgePair_val_of_edgePair_val_eq ⟨k, by omega⟩ false
                  (i := Fin.castAdd 1 ip₂) (k := sp₂) (j := ⟨k, by omega⟩) (l := 3)
                  (by dsimp only [V]; rw [hOld1, hB_succ, crossing_resolveCrossing]
                      exact V.edgePair.apply_eq_of_apply_eq hV_B3)]
            · by_cases hz4 : z = D.edgePair.val p₂
              · obtain ⟨rfl, rfl⟩ := (crossingSlotEquiv k).injective (hz4.trans hsep₂.symm)
                dsimp only [HH, VV]
                rw [H.resolveCrossing_edgePair_val_of_edgePair_val_eq ⟨k, by omega⟩ true
                    (i := Fin.castAdd 1 iep₂) (k := sep₂) (j := ⟨k, by omega⟩) (l := 0)
                    (by dsimp only [H]; rw [hOld1, hB_succ, crossing_resolveCrossing]
                        exact H.edgePair.apply_eq_of_apply_eq hH_B0),
                  V.resolveCrossing_edgePair_val_of_edgePair_val_eq ⟨k, by omega⟩ false
                    (i := Fin.castAdd 1 iep₂) (k := sep₂) (j := ⟨k, by omega⟩) (l := 0)
                    (by dsimp only [V]; rw [hOld1, hB_succ, crossing_resolveCrossing]
                        exact V.edgePair.apply_eq_of_apply_eq hV_B0)]
              · obtain ⟨⟨j, u⟩, hju⟩ := (crossingSlotEquiv k).surjective (D.edgePair.val z)
                have hC := hOld_unchanged i₀ j s u hz1 hz2 hz3 hz4 hju.symm
                dsimp only [HH, VV]
                rw [H.resolveCrossing_edgePair_val_of_edgePair_val_eq ⟨k, by omega⟩ true
                    (i := Fin.castAdd 1 i₀) (k := s) (j := Fin.castAdd 1 j) (l := u)
                    (by dsimp only [H]
                        rw [hOld1, hOld1, crossing_resolveCrossing, crossing_resolveCrossing]
                        exact C.resolveCrossing_edgePair_val_of_edgePair_val_eq
                          (Fin.last (k + 2)) true hC),
                  V.resolveCrossing_edgePair_val_of_edgePair_val_eq ⟨k, by omega⟩ false
                    (i := Fin.castAdd 1 i₀) (k := s) (j := Fin.castAdd 1 j) (l := u)
                    (by dsimp only [V]
                        rw [hOld1, hOld1, crossing_resolveCrossing, crossing_resolveCrossing]
                        exact C.resolveCrossing_edgePair_val_of_edgePair_val_eq
                          (Fin.last (k + 2)) false hC)]
    · dsimp only [HH, VV]
      rw [resolveCrossing_crossinglessComponentCount, resolveCrossing_crossinglessComponentCount]
      change H.crossinglessComponentCount + detachedCircleCount H ⟨k, by omega⟩ true =
        V.crossinglessComponentCount + detachedCircleCount V ⟨k, by omega⟩ false
      rw [hdet_H, hdet_V_false]
      dsimp only [H, V]
      rw [resolveCrossing_crossinglessComponentCount, resolveCrossing_crossinglessComponentCount,
        hdet_C true, hdet_C false]
    · rfl
  have hHV_B0 : HV.edgePair.val (HV.crossing ⟨k, by omega⟩ 0) =
      crossingSlotEquiv (k + 1) (Fin.castAdd 1 iep₂, sep₂) := by
    rw [crossing_resolveCrossing]; exact V.resolveCrossing_edgePair_val_of_edgePair_val_eq _ true
      (by rw [hB_succ, hOld1]; exact hV_B0)
  have hHV_B1 : HV.edgePair.val (HV.crossing ⟨k, by omega⟩ 1) =
      crossingSlotEquiv (k + 1) (Fin.castAdd 1 iep₁, sep₁) := by
    rw [crossing_resolveCrossing]
    exact V.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing ⟨k, by omega⟩ true (m := 2)
      (by rw [hB_succ]; exact V.edgePair.apply_eq_of_apply_eq hV_T2_B1)
      (by dsimp only [V, C]; rw [hOld1]; exact hV_T3)
  have hHV_B2 : HV.edgePair.val (HV.crossing ⟨k, by omega⟩ 2) =
      crossingSlotEquiv (k + 1) (Fin.castAdd 1 ip₁, sp₁) := by
    rw [crossing_resolveCrossing]
    exact V.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing ⟨k, by omega⟩ true (m := 1)
      (by rw [hB_succ]; exact V.edgePair.apply_eq_of_apply_eq hV_T1_B2)
      (by dsimp only [V, C]; rw [hOld1]; exact hV_T0)
  have hHV_B3 : HV.edgePair.val (HV.crossing ⟨k, by omega⟩ 3) =
      crossingSlotEquiv (k + 1) (Fin.castAdd 1 ip₂, sp₂) := by
    rw [crossing_resolveCrossing]; exact V.resolveCrossing_edgePair_val_of_edgePair_val_eq _ true
      (by rw [hB_succ, hOld1]; exact hV_B3)
  have hlast : (⟨k, by omega⟩ : Fin (k + 1)) = Fin.last k := by ext; simp
  have hHV_rest : ∀ (i : Fin k) (s : Fin 4),
      (∀ m : Fin 4,
        crossingSlotEquiv k (i, s) ≠ ![D.edgePair.val p₂, D.edgePair.val p₁, p₁, p₂] m) →
      HV.edgePair.val (crossingSlotEquiv (k + 1) ((Fin.last k).succAbove i, s)) =
        crossingSlotEquiv (k + 1) ((Fin.last k).succAbove ((crossingSlotEquiv k).symm
          (D.edgePair.val (crossingSlotEquiv k (i, s)))).1,
          ((crossingSlotEquiv k).symm (D.edgePair.val (crossingSlotEquiv k (i, s)))).2) := by
    intro i s hm
    obtain ⟨⟨j, u⟩, hju⟩ :=
      (crossingSlotEquiv k).surjective (D.edgePair.val (crossingSlotEquiv k (i, s)))
    have hC := hOld_unchanged i j s u (hm 2) (hm 1) (hm 3) (hm 0) hju.symm
    have hHV_arc := V.resolveCrossing_edgePair_val_of_edgePair_val_eq ⟨k, by omega⟩ true
      (i := Fin.castAdd 1 i) (k := s) (j := Fin.castAdd 1 j) (l := u)
      (by dsimp only [V]
          rw [hOld1, hOld1, crossing_resolveCrossing, crossing_resolveCrossing]
          exact C.resolveCrossing_edgePair_val_of_edgePair_val_eq (Fin.last (k + 2)) false hC)
    dsimp only [HV]
    rw [← hlast, hOld2, hHV_arc, ← hju, Equiv.symm_apply_apply, hOld2]
  have hHV_ha : ∀ m : Fin 4, HV.edgePair.val (crossingSlotEquiv (k + 1) (Fin.last k, m)) =
      crossingSlotEquiv (k + 1) ((Fin.last k).succAbove ((crossingSlotEquiv k).symm
        (![D.edgePair.val p₂, D.edgePair.val p₁, p₁, p₂] m)).1,
        ((crossingSlotEquiv k).symm (![D.edgePair.val p₂, D.edgePair.val p₁, p₁, p₂] m)).2) := by
    intro m; rw [← hlast]
    match m with
    | 0 =>
      rw [← V.crossing_resolveCrossing ⟨k, by omega⟩ true ⟨k, by omega⟩ 0, hHV_B0]
      simp [← hsep₂, hOld2]
    | 1 =>
      rw [← V.crossing_resolveCrossing ⟨k, by omega⟩ true ⟨k, by omega⟩ 1, hHV_B1]
      simp [← hsep₁, hOld2]
    | 2 =>
      rw [← V.crossing_resolveCrossing ⟨k, by omega⟩ true ⟨k, by omega⟩ 2, hHV_B2]
      simp [← hsp₁, hOld2]
    | 3 =>
      rw [← V.crossing_resolveCrossing ⟨k, by omega⟩ true ⟨k, by omega⟩ 3, hHV_B3]
      simp [← hsp₂, hOld2]
  have hHV_cc : HV.crossinglessComponentCount = D.crossinglessComponentCount := by
    dsimp only [HV]
    rw [resolveCrossing_crossinglessComponentCount]
    change V.crossinglessComponentCount + detachedCircleCount V ⟨k, by omega⟩ true = _
    rw [hdet_V_true]
    dsimp only [V]
    rw [resolveCrossing_crossinglessComponentCount, hdet_C false]
    exact appendCelticCell_crossinglessComponentCount D p₁ p₂ hp hpe
  have hVV_cc : VV.crossinglessComponentCount = D.crossinglessComponentCount := by
    dsimp only [VV]
    rw [resolveCrossing_crossinglessComponentCount]
    change V.crossinglessComponentCount + detachedCircleCount V ⟨k, by omega⟩ false = _
    rw [hdet_V_false]
    dsimp only [V]
    rw [resolveCrossing_crossinglessComponentCount, hdet_C false]
    exact appendCelticCell_crossinglessComponentCount D p₁ p₂ hp hpe
  have hp2_inv : D.edgePair.val (D.edgePair.val p₂) = p₂ := D.edgePair.apply_apply p₂
  refine ⟨rfl, hH_T12, hH_T03, rfl, hVV_B12, hVV_B03, hHH_eq_VV, ?_, ?_, ?_⟩
  · rw [hlast]
    refine resolveLast_of_selfLoop VV D rfl hD_he (fun _ ↦ rfl) (fun i ↦ by rw [hD_ov])
      hVV_cc (D.edgePair.val p₂)
      (by rw [← hlast, ← V.crossing_resolveCrossing ⟨k, by omega⟩ false ⟨k, by omega⟩ 1,
          ← V.crossing_resolveCrossing ⟨k, by omega⟩ false ⟨k, by omega⟩ 2]; exact hVV_B12)
      (by rw [← hlast, ← V.crossing_resolveCrossing ⟨k, by omega⟩ false ⟨k, by omega⟩ 0,
          hVV_B0, ← hsep₂, Equiv.symm_apply_apply, hOld2])
      (by rw [← hlast, ← V.crossing_resolveCrossing ⟨k, by omega⟩ false ⟨k, by omega⟩ 3,
          hVV_B3]
          simp only [hp2_inv]
          simp only [← hsp₂, Equiv.symm_apply_apply, hOld2])
      (fun i s hne1 hne2 ↦ ?_)
    rw [D.edgePair.apply_apply] at hne2
    let z := crossingSlotEquiv k (i, s)
    by_cases hz1 : z = p₁
    · obtain ⟨rfl, rfl⟩ := (crossingSlotEquiv k).injective (hz1.trans hsp₁.symm)
      have h2 :=
        V.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing ⟨k, by omega⟩ false (m := 0)
          (by rw [hOld1, crossing_resolveCrossing]; exact V.edgePair.apply_eq_of_apply_eq hV_T0)
          (by dsimp only [V, C]; rw [hOld1]; exact hV_T3)
      rw [← hlast, hOld2, h2]
      simp [hsp₁, ← hsep₁, Equiv.symm_apply_apply, hOld2]
    · by_cases hz2 : z = D.edgePair.val p₁
      · obtain ⟨rfl, rfl⟩ := (crossingSlotEquiv k).injective (hz2.trans hsep₁.symm)
        have h2 :=
          V.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing ⟨k, by omega⟩ false (m := 3)
            (by rw [hOld1, crossing_resolveCrossing]; exact V.edgePair.apply_eq_of_apply_eq hV_T3)
            (by dsimp only [V, C]; rw [hOld1]; exact hV_T0)
        rw [← hlast, hOld2, h2]
        simp [hsep₁, D.edgePair.apply_apply, ← hsp₁, Equiv.symm_apply_apply, hOld2]
      · obtain ⟨⟨j, u⟩, hju⟩ := (crossingSlotEquiv k).surjective (D.edgePair.val z)
        have hC := hOld_unchanged i j s u hz1 hz2 hne2 hne1 hju.symm
        have hVV_arc := V.resolveCrossing_edgePair_val_of_edgePair_val_eq ⟨k, by omega⟩ false
          (i := Fin.castAdd 1 i) (k := s) (j := Fin.castAdd 1 j) (l := u)
          (by rw [hOld1, hOld1, crossing_resolveCrossing, crossing_resolveCrossing]
              exact C.resolveCrossing_edgePair_val_of_edgePair_val_eq (Fin.last (k + 2)) false hC)
        rw [← hlast, hOld2, hVV_arc, ← hju, Equiv.symm_apply_apply, hOld2]
  · rw [hlast]
    have hrec_eq : D.reconnect (D.edgePair.val p₂) (D.edgePair.val p₁) = D.reconnect p₁ p₂ := by
      apply PDCode.ext
      · rfl
      · refine Subtype.ext (Equiv.ext fun z ↦ ?_)
        rw [reconnect_edgePair_val, reconnect_edgePair_val, permCongr_apply, permCongr_apply,
          Equiv.symm_swap, Equiv.symm_swap, D.edgePair.apply_apply, Equiv.swap_comm]
      · rfl
      · rfl
    rw [← hrec_eq]
    refine resolveLast_of_four_arcs HV D true rfl hD_he (fun _ ↦ rfl) (fun i ↦ by rw [hD_ov])
      hHV_cc ![D.edgePair.val p₂, D.edgePair.val p₁, p₁, p₂]
      (fun m ↦ by
        fin_cases m
        · exact ⟨3, D.edgePair.apply_apply p₂⟩
        · exact ⟨2, D.edgePair.apply_apply p₁⟩
        · exact ⟨1, rfl⟩
        · exact ⟨0, rfl⟩)
      hHV_ha hHV_rest (fun m ↦ ?_)
    have hne1 : D.edgePair.val p₁ ≠ D.edgePair.val p₂ :=
      fun h ↦ hp (D.edgePair.val.injective h.symm)
    fin_cases m <;> dsimp only
    · change D.edgePair.val p₁ =
        (D.reconnect (D.edgePair.val p₂) (D.edgePair.val p₁)).edgePair.val (D.edgePair.val p₂)
      rw [reconnect_edgePair_val, permCongr_apply, Equiv.symm_swap, D.edgePair.apply_apply,
        Equiv.swap_apply_of_ne_of_ne (D.edgePair.apply_ne p₂) hne1.symm, D.edgePair.apply_apply,
        Equiv.swap_apply_left]
    · change D.edgePair.val p₂ =
        (D.reconnect (D.edgePair.val p₂) (D.edgePair.val p₁)).edgePair.val (D.edgePair.val p₁)
      rw [reconnect_edgePair_val, permCongr_apply, Equiv.symm_swap, D.edgePair.apply_apply,
        Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (D.edgePair.apply_ne p₂) hne1.symm]
    · change p₂ = (D.reconnect (D.edgePair.val p₂) (D.edgePair.val p₁)).edgePair.val p₁
      rw [reconnect_edgePair_val, permCongr_apply, Equiv.symm_swap, D.edgePair.apply_apply,
        Equiv.swap_apply_of_ne_of_ne hp.symm (D.edgePair.apply_ne p₁).symm, Equiv.swap_apply_right]
    · change p₁ = (D.reconnect (D.edgePair.val p₂) (D.edgePair.val p₁)).edgePair.val p₂
      rw [reconnect_edgePair_val, permCongr_apply, Equiv.symm_swap, D.edgePair.apply_apply,
        Equiv.swap_apply_left, D.edgePair.apply_apply,
        Equiv.swap_apply_of_ne_of_ne hp.symm (D.edgePair.apply_ne p₁).symm]
  · rw [hlast]
    have hrec_id : D.reconnect (D.edgePair.val p₂) p₂ = D := by
      apply PDCode.ext
      · rfl
      · refine Subtype.ext (Equiv.ext fun z ↦ ?_)
        rw [reconnect_edgePair_val, permCongr_apply, Equiv.symm_swap]
        by_cases h1 : z = D.edgePair.val p₂
        · subst h1; simp [D.edgePair.apply_apply]
        by_cases h2 : z = p₂
        · subst h2; simp [D.edgePair.apply_apply]
        have h1' : D.edgePair.val z ≠ D.edgePair.val p₂ := fun h ↦ h2 (D.edgePair.val.injective h)
        have h2' : D.edgePair.val z ≠ p₂ := fun h ↦ h1 (by rw [← h, D.edgePair.apply_apply])
        simp
      · rfl
      · rfl
    have h0_eq : ![D.edgePair.val p₂, D.edgePair.val p₁, p₁, p₂] (slotSmoothing false 0) = p₂ := rfl
    have h00_eq : ![D.edgePair.val p₂, D.edgePair.val p₁, p₁, p₂] 0 = D.edgePair.val p₂ := rfl
    rw [← hrec_id]
    refine resolveLast_of_four_arcs HV D false rfl hD_he (fun _ ↦ rfl) (fun i ↦ by rw [hD_ov])
      hHV_cc ![D.edgePair.val p₂, D.edgePair.val p₁, p₁, p₂]
      (fun m ↦ by
        fin_cases m
        · exact ⟨3, D.edgePair.apply_apply p₂⟩
        · exact ⟨2, D.edgePair.apply_apply p₁⟩
        · exact ⟨1, rfl⟩
        · exact ⟨0, rfl⟩)
      hHV_ha hHV_rest (fun m ↦ by
        rw [h00_eq, h0_eq, hrec_id]
        fin_cases m
        · exact (D.edgePair.apply_apply p₂).symm
        · exact (D.edgePair.apply_apply p₁).symm
        · rfl
        · rfl)

/-- Helper: in `celticShadow n`, `(M_n, 0)` is never paired with `(M_n, 3)`. -/
theorem celticShadow_last_zero_ne_three (n : ℕ) :
    (celticShadow n).edgePair.val (crossingSlotEquiv (3 * n + 1) (celticLastMiddle n, 0)) ≠
      crossingSlotEquiv (3 * n + 1) (celticLastMiddle n, 3) := by
  cases n with
  | zero =>
    rw [celticShadow_zero, celticLastMiddle_def]
    have hslot : celticBaseSlotPair.val (0, 0) = (0, 1) := by
      rw [celticBaseSlotPair_def, PerfectMatching.val_mk]; decide
    change (PerfectMatching.congr (crossingSlotEquiv 1) celticBaseSlotPair).val
      (crossingSlotEquiv 1 (0, 0)) ≠ crossingSlotEquiv 1 (0, 3)
    rw [PerfectMatching.congr_val_apply_apply, hslot]
    decide
  | succ n =>
    rw [celticShadow_succ]
    have h0 : crossingSlotEquiv (3 * (n + 1) + 1) (celticLastMiddle (n + 1), 0) =
        celticCellHalfEquiv (3 * n + 1) (.inr (2, 0)) := by
      rw [celticLastMiddle_def, celticCellHalfEquiv_inr]
      ext; simp [crossingSlotEquiv_apply_val]; omega
    have h3 : crossingSlotEquiv (3 * (n + 1) + 1) (celticLastMiddle (n + 1), 3) =
        celticCellHalfEquiv (3 * n + 1) (.inr (2, 3)) := by
      rw [celticLastMiddle_def, celticCellHalfEquiv_inr]
      ext; simp [crossingSlotEquiv_apply_val]; omega
    rw [h0, h3, appendCelticCell_edgePair_inr]
    intro h; cases (celticCellHalfEquiv (3 * n + 1)).injective h

/-- Reconnecting `(M_n, 2)` and `(M_n, 1)` in `celticShadow n` creates a `1–2` self-loop at `M_n`
whose horizontal resolution is `v21Celtic n`,
yielding bracket `(X + 1) * ⟨V_2^{2n+1} CK_4^{2(n+1)}⟩`. -/
theorem shadowBracket_celticShadow_reconnect_right (n : ℕ) :
    shadowBracket ((celticShadow n).reconnect (celticRightTop n) (celticRightBot n)) =
      (Polynomial.X + 1) * shadowBracket (v21Celtic n) := by
  cases n with
  | zero =>
    let R := (celticShadow 0).reconnect (celticRightTop 0) (celticRightBot 0)
    let rSlot : Perm (Fin 1 × Fin 4) := Equiv.swap (0, 1) (0, 2) * Equiv.swap (0, 0) (0, 3)
    have hbase : ∀ p : Fin 1 × Fin 4,
        (celticShadow 0).edgePair.val (crossingSlotEquiv 1 p) =
          crossingSlotEquiv 1 (celticBaseSlotPair.val p) := fun p ↦ by
      change (PerfectMatching.congr (crossingSlotEquiv 1) celticBaseSlotPair).val
        (crossingSlotEquiv 1 p) = _
      rw [PerfectMatching.congr_val_apply_apply]
    have hslot : ∀ (i : Fin 1) (s : Fin 4),
        R.edgePair.val (crossingSlotEquiv 1 (i, s)) = crossingSlotEquiv 1 (rSlot (i, s)) := by
      intro i s
      rw [reconnect_edgePair_val, permCongr_apply]
      have htop : celticRightTop 0 = crossingSlotEquiv 1 (0, 2) := rfl
      have hbot : celticRightBot 0 = crossingSlotEquiv 1 (0, 1) := rfl
      rw [htop, hbot, hbase (0, 2)]
      have h23 : celticBaseSlotPair.val (0, 2) = (0, 3) := by
        rw [celticBaseSlotPair_def, PerfectMatching.val_mk]; decide
      rw [h23]
      let sw := Equiv.swap (crossingSlotEquiv 1 (0, 3)) (crossingSlotEquiv 1 (0, 1))
      change sw.symm ((celticShadow 0).edgePair.val (sw.symm (crossingSlotEquiv 1 (i, s)))) =
        crossingSlotEquiv 1 (rSlot (i, s))
      fin_cases i; fin_cases s
      · change sw.symm ((celticShadow 0).edgePair.val (sw.symm (crossingSlotEquiv 1 (0, 0)))) =
          crossingSlotEquiv 1 (rSlot (0, 0))
        rw [Equiv.symm_swap]
        nth_rw 2 [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
        rw [hbase, celticBaseSlotPair_def, PerfectMatching.val_mk]; decide
      · change sw.symm ((celticShadow 0).edgePair.val (sw.symm (crossingSlotEquiv 1 (0, 1)))) =
          crossingSlotEquiv 1 (rSlot (0, 1))
        rw [Equiv.symm_swap, Equiv.swap_apply_right,
          hbase, celticBaseSlotPair_def, PerfectMatching.val_mk]; decide
      · change sw.symm ((celticShadow 0).edgePair.val (sw.symm (crossingSlotEquiv 1 (0, 2)))) =
          crossingSlotEquiv 1 (rSlot (0, 2))
        rw [Equiv.symm_swap]
        nth_rw 2 [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
        rw [hbase, celticBaseSlotPair_def, PerfectMatching.val_mk]; decide
      · change sw.symm ((celticShadow 0).edgePair.val (sw.symm (crossingSlotEquiv 1 (0, 3)))) =
          crossingSlotEquiv 1 (rSlot (0, 3))
        rw [Equiv.symm_swap, Equiv.swap_apply_left,
          hbase, celticBaseSlotPair_def, PerfectMatching.val_mk]; decide
    change shadowBracket R = (Polynomial.X + 1) * shadowBracket (v21Celtic 0)
    rw [shadowBracket_one_crossing]
    have h1 : R.stateLoopCount (fun _ ↦ true) = 1 := by
      rw [← slotOrbitCount_eq R rSlot rfl rfl (fun _ ↦ rfl)
        (fun ⟨i, s⟩ ↦ hslot i s), slotOrbitCount_def]
      decide
    have h0 : R.stateLoopCount (fun _ ↦ false) = 2 := by
      rw [← slotOrbitCount_eq R rSlot rfl rfl (fun _ ↦ rfl)
        (fun ⟨i, s⟩ ↦ hslot i s), slotOrbitCount_def]
      decide
    rw [h1, h0, shadowBracket_v21Celtic_zero]
    ring
  | succ m =>
    let n := m + 1
    let D := celticShadow n; let pTop := celticRightTop n; let pBot := celticRightBot n
    let R := D.reconnect pTop pBot; let c := celticLastMiddle n
    have hpTop_eq : pTop = crossingSlotEquiv (3 * n + 1) (c, 2) := rfl
    have hpBot_eq : pBot = crossingSlotEquiv (3 * n + 1) (c, 1) := rfl
    have hne_tb : pBot ≠ pTop := celticRightBot_ne_top n
    have hne_teb : pBot ≠ D.edgePair.val pTop := celticShadow_right_ne n
    have hne_etb : D.edgePair.val pBot ≠ pTop :=
      fun h ↦ hne_teb (by rw [← h, D.edgePair.apply_apply])
    have hne_eteb : D.edgePair.val pBot ≠ D.edgePair.val pTop :=
      fun h ↦ hne_tb (D.edgePair.val.injective h)
    have hR_val : ∀ z : Fin (4 * (3 * n + 1)), R.edgePair.val z =
        if z = pBot then pTop else if z = pTop then pBot
        else if z = D.edgePair.val pTop then D.edgePair.val pBot
        else if z = D.edgePair.val pBot then D.edgePair.val pTop else D.edgePair.val z := by
      intro z
      by_cases h1 : z = pBot
      · subst h1
        simp only [R, reconnect_edgePair_val, permCongr_apply, Equiv.symm_swap,
          Equiv.swap_apply_right, D.edgePair.apply_apply,
          Equiv.swap_apply_of_ne_of_ne (D.edgePair.apply_ne pTop).symm hne_tb.symm, ↓reduceIte]
      by_cases h2 : z = pTop
      · subst h2
        simp only [R, reconnect_edgePair_val, permCongr_apply, Equiv.symm_swap,
          Equiv.swap_apply_of_ne_of_ne (D.edgePair.apply_ne pTop).symm hne_tb.symm,
          Equiv.swap_apply_left, hne_tb.symm, ↓reduceIte]
      by_cases h3 : z = D.edgePair.val pTop
      · subst h3
        simp only [R, reconnect_edgePair_val, permCongr_apply, Equiv.symm_swap,
          Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne hne_eteb (D.edgePair.apply_ne pBot),
          hne_teb.symm, D.edgePair.apply_ne pTop, ↓reduceIte]
      by_cases h4 : z = D.edgePair.val pBot
      · subst h4
        simp only [R, reconnect_edgePair_val, permCongr_apply, Equiv.symm_swap,
          Equiv.swap_apply_of_ne_of_ne hne_eteb (D.edgePair.apply_ne pBot),
          D.edgePair.apply_apply, Equiv.swap_apply_right,
          D.edgePair.apply_ne pBot, hne_etb, hne_eteb, ↓reduceIte]
      have h1' : D.edgePair.val z ≠ pBot := fun h ↦ h4 (by rw [← h, D.edgePair.apply_apply])
      have h2' : D.edgePair.val z ≠ pTop := fun h ↦ h3 (by rw [← h, D.edgePair.apply_apply])
      have h3' : D.edgePair.val z ≠ D.edgePair.val pTop := fun h ↦ h2 (D.edgePair.val.injective h)
      have h4' : D.edgePair.val z ≠ D.edgePair.val pBot := fun h ↦ h1 (D.edgePair.val.injective h)
      simp only [R, reconnect_edgePair_val, permCongr_apply, Equiv.symm_swap,
        Equiv.swap_apply_of_ne_of_ne h3 h1, Equiv.swap_apply_of_ne_of_ne h3' h1',
        h1, h2, h3, h4, ↓reduceIte]
    have hDc : ∀ k : Fin 4, D.crossing c k = crossingSlotEquiv (3 * n + 1) (c, k) :=
      fun k ↦ by rw [crossing_apply, celticShadow_halfEdge, Perm.one_apply]
    have hRc : ∀ k : Fin 4, R.crossing c k = crossingSlotEquiv (3 * n + 1) (c, k) :=
      fun k ↦ by rw [crossing_apply, reconnect_halfEdge, celticShadow_halfEdge, Perm.one_apply]
    have h12 : R.edgePair.val (R.crossing c 1) = R.crossing c 2 := by
      rw [hRc, hRc, ← hpBot_eq, ← hpTop_eq, hR_val]; simp
    have h03_ne : ∀ u : Fin 4, u = 0 ∨ u = 3 →
        D.crossing c u ≠ pTop ∧ D.crossing c u ≠ pBot ∧
        D.crossing c u ≠ D.edgePair.val pTop ∧ D.crossing c u ≠ D.edgePair.val pBot := by
      intro u hu
      have hinr : ∀ k : Fin 4, crossingSlotEquiv (3 * (m + 1) + 1) (celticLastMiddle (m + 1), k) =
          celticCellHalfEquiv (3 * m + 1) (.inr (2, k)) := by
        intro k; rw [celticLastMiddle_def, celticCellHalfEquiv_inr]
        ext; simp [crossingSlotEquiv_apply_val]; omega
      refine ⟨?_, ?_, fun h ↦ ?_, fun h ↦ ?_⟩
      · rw [hDc, hpTop_eq]; intro h
        have h' := (crossingSlotEquiv (3 * n + 1)).injective h
        rcases hu with rfl | rfl <;> simp at h'
      · rw [hDc, hpBot_eq]; intro h
        have h' := (crossingSlotEquiv (3 * n + 1)).injective h
        rcases hu with rfl | rfl <;> simp at h'
      · have h' := congrArg D.edgePair.val h
        rw [D.edgePair.apply_apply, hDc, hpTop_eq] at h'
        change (celticShadow (m + 1)).edgePair.val
            (crossingSlotEquiv (3 * (m + 1) + 1) (celticLastMiddle (m + 1), u)) =
          crossingSlotEquiv (3 * (m + 1) + 1) (celticLastMiddle (m + 1), 2) at h'
        rw [celticShadow_succ, hinr u, hinr 2, appendCelticCell_edgePair_inr] at h'
        rcases hu with rfl | rfl <;> simp [appendCelticCellFun_def] at h'
      · have h' := congrArg D.edgePair.val h
        rw [D.edgePair.apply_apply, hDc, hpBot_eq] at h'
        change (celticShadow (m + 1)).edgePair.val
            (crossingSlotEquiv (3 * (m + 1) + 1) (celticLastMiddle (m + 1), u)) =
          crossingSlotEquiv (3 * (m + 1) + 1) (celticLastMiddle (m + 1), 1) at h'
        rw [celticShadow_succ, hinr u, hinr 1, appendCelticCell_edgePair_inr] at h'
        rcases hu with rfl | rfl <;> simp [appendCelticCellFun_def] at h'
    have h03 : R.edgePair.val (R.crossing c 0) ≠ R.crossing c 3 := by
      rw [hRc, hRc, hR_val]
      obtain ⟨h1, h2, h3, h4⟩ := h03_ne 0 (.inl rfl)
      simp only [hDc] at h1 h2 h3 h4
      simp only [h1, h2, h3, h4, ↓reduceIte]
      exact celticShadow_last_zero_ne_three n
    have hres : R.resolveCrossing c true = v21Celtic n := by
      apply PDCode.ext
      · rw [v21Celtic_def, resolveCrossing_halfEdge, resolveCrossing_halfEdge]
      · refine Subtype.ext (Equiv.ext fun x ↦ ?_)
        obtain ⟨⟨i, s⟩, rfl⟩ := (crossingSlotEquiv (3 * n)).surjective x
        obtain ⟨y, hy⟩ := D.edgePair.val.surjective (D.crossing (c.succAbove i) s)
        obtain ⟨z, rfl⟩ := D.halfEdge.surjective y
        obtain ⟨⟨j', t⟩, rfl⟩ := (crossingSlotEquiv (3 * n + 1)).surjective z
        rw [← crossing_apply] at hy; have hy' := D.edgePair.apply_eq_of_apply_eq hy
        have hsucc_ne : ∀ (a : Fin (3 * n)) (sa : Fin 4),
            D.crossing (c.succAbove a) sa ≠ pTop ∧ D.crossing (c.succAbove a) sa ≠ pBot :=
          fun a sa ↦ by
            rw [crossing_apply, celticShadow_halfEdge, Perm.one_apply, hpTop_eq, hpBot_eq]
            refine ⟨?_, ?_⟩ <;>
              · intro h
                have h' := (crossingSlotEquiv (3 * n + 1)).injective h
                rw [Prod.mk.injEq] at h'
                exact Fin.succAbove_ne c a h'.1
        rcases eq_or_ne j' c with rfl | hjc
        · obtain ⟨u, hu⟩ := D.edgePair.val.surjective (D.crossing c (slotSmoothing false t))
          obtain ⟨w, rfl⟩ := D.halfEdge.surjective u
          obtain ⟨⟨l', r⟩, rfl⟩ := (crossingSlotEquiv (3 * n + 1)).surjective w
          rw [← crossing_apply] at hu; have hu' := D.edgePair.apply_eq_of_apply_eq hu
          have hlc : l' ≠ c := by
            rintro rfl
            simp only [hDc] at hy hu hu'
            fin_cases t <;> dsimp only at hy hu hu'
            · fin_cases r <;> dsimp only at hu hu'
              · change D.edgePair.val (crossingSlotEquiv (3 * n + 1) (c, 3)) =
                  crossingSlotEquiv (3 * n + 1) (c, 0) at hu'
                exact celticShadow_last_zero_ne_three n (D.edgePair.apply_eq_of_apply_eq hu')
              · change D.edgePair.val (D.crossing c 3) = crossingSlotEquiv (3 * n + 1) (c, 1) at hu'
                have h1 := D.edgePair.apply_eq_of_apply_eq hu'
                rw [← hpBot_eq] at h1
                exact (h03_ne 3 (.inr rfl)).2.2.2 h1.symm
              · change D.edgePair.val (D.crossing c 3) = crossingSlotEquiv (3 * n + 1) (c, 2) at hu'
                have h1 := D.edgePair.apply_eq_of_apply_eq hu'
                rw [← hpTop_eq] at h1
                exact (h03_ne 3 (.inr rfl)).2.2.1 h1.symm
              · exact D.edgePair.apply_ne _ hu'
            · fin_cases r <;> dsimp only at hu hu'
              · change D.edgePair.val (crossingSlotEquiv (3 * n + 1) (c, 2)) =
                  crossingSlotEquiv (3 * n + 1) (c, 0) at hu'
                rw [← hpTop_eq, ← hDc] at hu'; exact (h03_ne 0 (.inl rfl)).2.2.1 hu'.symm
              · change D.edgePair.val (crossingSlotEquiv (3 * n + 1) (c, 2)) =
                  crossingSlotEquiv (3 * n + 1) (c, 1) at hu'
                rw [← hpTop_eq, ← hpBot_eq] at hu'; exact hne_teb hu'.symm
              · exact D.edgePair.apply_ne _ hu'
              · change D.edgePair.val (crossingSlotEquiv (3 * n + 1) (c, 2)) =
                  crossingSlotEquiv (3 * n + 1) (c, 3) at hu'
                rw [← hpTop_eq, ← hDc] at hu'; exact (h03_ne 3 (.inr rfl)).2.2.1 hu'.symm
            · fin_cases r <;> dsimp only at hu hu'
              · change D.edgePair.val (crossingSlotEquiv (3 * n + 1) (c, 1)) =
                  crossingSlotEquiv (3 * n + 1) (c, 0) at hu'
                rw [← hpBot_eq, ← hDc] at hu'; exact (h03_ne 0 (.inl rfl)).2.2.2 hu'.symm
              · exact D.edgePair.apply_ne _ hu'
              · change D.edgePair.val (crossingSlotEquiv (3 * n + 1) (c, 1)) =
                  crossingSlotEquiv (3 * n + 1) (c, 2) at hu'
                rw [← hpBot_eq, ← hpTop_eq] at hu'; exact hne_etb hu'
              · change D.edgePair.val (crossingSlotEquiv (3 * n + 1) (c, 1)) =
                  crossingSlotEquiv (3 * n + 1) (c, 3) at hu'
                rw [← hpBot_eq, ← hDc] at hu'; exact (h03_ne 3 (.inr rfl)).2.2.2 hu'.symm
            · fin_cases r <;> dsimp only at hu hu'
              · exact D.edgePair.apply_ne _ hu'
              · change D.edgePair.val (D.crossing c 0) = crossingSlotEquiv (3 * n + 1) (c, 1) at hu'
                have h1 := D.edgePair.apply_eq_of_apply_eq hu'
                rw [← hpBot_eq] at h1
                exact (h03_ne 0 (.inl rfl)).2.2.2 h1.symm
              · change D.edgePair.val (D.crossing c 0) = crossingSlotEquiv (3 * n + 1) (c, 2) at hu'
                have h1 := D.edgePair.apply_eq_of_apply_eq hu'
                rw [← hpTop_eq] at h1
                exact (h03_ne 0 (.inl rfl)).2.2.1 h1.symm
              · exact celticShadow_last_zero_ne_three n hu'
          obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hlc
          have hover_c : (bif false then D.overPair c else !D.overPair c) = false := by
            simp [D, celticShadow_overPair]
          have hu_over : D.edgePair.val
              (D.crossing c (slotSmoothing (bif false then D.overPair c else !D.overPair c) t)) =
              D.crossing (c.succAbove l) r := by
            rw [hover_c]; exact hu'
          have hD_rhs : (D.resolveCrossing c false).edgePair.val
              ((D.resolveCrossing c false).crossing i s) = crossingSlotEquiv (3 * n) (l, r) := by
            rw [crossing_resolveCrossing,
              D.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing
                c false (m := t) hy' hu_over]
          change (R.resolveCrossing c true).edgePair.val (crossingSlotEquiv (3 * n) (i, s)) =
            (D.resolveCrossing c false).edgePair.val (crossingSlotEquiv (3 * n) (i, s))
          nth_rw 1 [← crossing_resolveCrossing (D := R) (c := c) (t := true)]
          nth_rw 1 [← crossing_resolveCrossing (D := D) (c := c) (t := false)]
          rw [hD_rhs]
          have hRov : R.overPair c = true := rfl
          have hsm_t0 : slotSmoothing true 0 = 1 := rfl
          have hsm_t1 : slotSmoothing true 1 = 0 := rfl
          have hsm_t2 : slotSmoothing true 2 = 3 := rfl
          have hsm_t3 : slotSmoothing true 3 = 2 := rfl
          fin_cases t <;> dsimp only at hy' hu hu'
          · change D.edgePair.val (D.crossing (c.succAbove i) s) = D.crossing c 0 at hy'
            change D.edgePair.val (D.crossing c 3) = D.crossing (c.succAbove l) r at hu'
            have hyR : R.edgePair.val (R.crossing (c.succAbove i) s) = R.crossing c 0 := by
              rw [crossing_apply, reconnect_halfEdge, ← crossing_apply, hR_val]
              obtain ⟨h1, h2⟩ := hsucc_ne i s
              have h3 : D.crossing (c.succAbove i) s ≠ D.edgePair.val pTop := fun h ↦
                (h03_ne 0 (.inl rfl)).1 (hy'.symm.trans (D.edgePair.apply_eq_of_apply_eq h.symm))
              have h4 : D.crossing (c.succAbove i) s ≠ D.edgePair.val pBot := fun h ↦
                (h03_ne 0 (.inl rfl)).2.1 (hy'.symm.trans (D.edgePair.apply_eq_of_apply_eq h.symm))
              simp only [h1, h2, h3, h4, ↓reduceIte, hy', hRc, hDc]
            have huR : R.edgePair.val (R.crossing c 3) = R.crossing (c.succAbove l) r := by
              rw [hRc, hR_val]; obtain ⟨h1, h2, h3, h4⟩ := h03_ne 3 (.inr rfl)
              simp only [h1, h2, h3, h4, ↓reduceIte, ← hDc]
              simpa [R, crossing_apply, reconnect_halfEdge] using hu'
            exact R.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing_twice
              c true (m := 0) (m' := 2) hyR
              (by simp only [hRov, Bool.cond_true, hsm_t0]; exact h12)
              (by simp only [hRov, Bool.cond_true, hsm_t2]; exact huR)
          · change D.edgePair.val (D.crossing (c.succAbove i) s) = D.crossing c 1 at hy'
            change D.edgePair.val (D.crossing c 2) = D.crossing (c.succAbove l) r at hu'
            have hy_ebot : D.crossing (c.succAbove i) s = D.edgePair.val pBot := by
              have := D.edgePair.apply_eq_of_apply_eq hy'
              rw [hDc, ← hpBot_eq] at this
              exact this.symm
            refine R.resolveCrossing_edgePair_val_of_edgePair_val_eq c true ?_
            rw [crossing_apply, reconnect_halfEdge, ← crossing_apply, hy_ebot, hR_val]
            simp only [hne_etb, hne_eteb, ↓reduceIte]
            rw [hDc, ← hpTop_eq] at hu'
            simpa [R, crossing_apply, reconnect_halfEdge] using hu'
          · change D.edgePair.val (D.crossing (c.succAbove i) s) = D.crossing c 2 at hy'
            change D.edgePair.val (D.crossing c 1) = D.crossing (c.succAbove l) r at hu'
            have hy_etop : D.crossing (c.succAbove i) s = D.edgePair.val pTop := by
              have := D.edgePair.apply_eq_of_apply_eq hy'
              rw [hDc, ← hpTop_eq] at this
              exact this.symm
            refine R.resolveCrossing_edgePair_val_of_edgePair_val_eq c true ?_
            rw [crossing_apply, reconnect_halfEdge, ← crossing_apply, hy_etop, hR_val]
            simp only [hne_teb.symm, ↓reduceIte]
            rw [hDc, ← hpBot_eq] at hu'
            simpa [R, crossing_apply, reconnect_halfEdge] using hu'
          · change D.edgePair.val (D.crossing (c.succAbove i) s) = D.crossing c 3 at hy'
            change D.edgePair.val (D.crossing c 0) = D.crossing (c.succAbove l) r at hu'
            have hyR : R.edgePair.val (R.crossing (c.succAbove i) s) = R.crossing c 3 := by
              rw [crossing_apply, reconnect_halfEdge, ← crossing_apply, hR_val]
              obtain ⟨h1, h2⟩ := hsucc_ne i s
              have h3 : D.crossing (c.succAbove i) s ≠ D.edgePair.val pTop := fun h ↦
                (h03_ne 3 (.inr rfl)).1 (hy'.symm.trans (D.edgePair.apply_eq_of_apply_eq h.symm))
              have h4 : D.crossing (c.succAbove i) s ≠ D.edgePair.val pBot := fun h ↦
                (h03_ne 3 (.inr rfl)).2.1 (hy'.symm.trans (D.edgePair.apply_eq_of_apply_eq h.symm))
              simp only [h1, h2, h3, h4, ↓reduceIte, hy', hRc, hDc]
            have huR : R.edgePair.val (R.crossing c 0) = R.crossing (c.succAbove l) r := by
              rw [hRc, hR_val]; obtain ⟨h1, h2, h3, h4⟩ := h03_ne 0 (.inl rfl)
              simp only [h1, h2, h3, h4, ↓reduceIte, ← hDc]
              simpa [R, crossing_apply, reconnect_halfEdge] using hu'
            exact R.resolveCrossing_edgePair_val_of_edgePair_val_eq_crossing_twice
              c true (m := 3) (m' := 1) hyR
              (by
                simp only [hRov, Bool.cond_true, hsm_t3]
                exact R.edgePair.apply_eq_of_apply_eq h12)
              (by simp only [hRov, Bool.cond_true, hsm_t1]; exact huR)
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hjc
          obtain ⟨h1, h2⟩ := hsucc_ne i s; obtain ⟨h3, h4⟩ := hsucc_ne j t
          have hyR :
              R.edgePair.val (R.crossing (c.succAbove i) s) = R.crossing (c.succAbove j) t := by
            rw [crossing_apply, reconnect_halfEdge, ← crossing_apply, hR_val]
            have he1 : D.crossing (c.succAbove i) s ≠ D.edgePair.val pTop := fun h ↦
              h3 (hy'.symm.trans
                (by simpa [D.edgePair.apply_apply] using D.edgePair.apply_eq_of_apply_eq h.symm))
            have he2 : D.crossing (c.succAbove i) s ≠ D.edgePair.val pBot := fun h ↦
              h4 (hy'.symm.trans
                (by simpa [D.edgePair.apply_apply] using D.edgePair.apply_eq_of_apply_eq h.symm))
            rw [crossing_apply] at h1 h2 he1 he2 hy'
            simp [h1, h2, he1, he2, hy', R, reconnect_halfEdge]
          rw [v21Celtic_def, R.resolveCrossing_edgePair_val_of_edgePair_val_eq c true hyR,
            D.resolveCrossing_edgePair_val_of_edgePair_val_eq c false hy']
      · have hRov : R.overPair c = true := rfl
        have hR01 : R.edgePair.val (R.crossing c 0) ≠ R.crossing c 1 := by
          rw [hRc, hR_val, ← hDc]; obtain ⟨h1, h2, h3, h4⟩ := h03_ne 0 (.inl rfl)
          simp only [h1, h2, h3, h4, ↓reduceIte]
          intro h
          have h' := congrArg D.edgePair.val h
          rw [D.edgePair.apply_apply, hRc, ← hpBot_eq] at h'
          exact (h03_ne 0 (.inl rfl)).2.2.2 h'
        have hR23 : R.edgePair.val (R.crossing c 2) ≠ R.crossing c 3 := by
          rw [R.edgePair.apply_eq_of_apply_eq h12, hRc, hRc]
          intro h; have := (crossingSlotEquiv (3 * n + 1)).injective h; simp at this
        have hR20 : R.edgePair.val (R.crossing c 2) ≠ R.crossing c 0 := by
          rw [R.edgePair.apply_eq_of_apply_eq h12, hRc, hRc]
          intro h; have := (crossingSlotEquiv (3 * n + 1)).injective h; simp at this
        have hD12 : D.edgePair.val (D.crossing c 1) ≠ D.crossing c 2 := fun h ↦
          hne_teb (by
            rw [hpBot_eq, hpTop_eq, ← hDc, ← hDc]
            exact (D.edgePair.apply_eq_of_apply_eq h).symm)
        have hD03 : D.edgePair.val (D.crossing c 0) ≠ D.crossing c 3 := by
          rw [hDc, hDc]; exact celticShadow_last_zero_ne_three n
        have hD21 : D.edgePair.val (D.crossing c 2) ≠ D.crossing c 1 := fun h ↦
          hD12 (D.edgePair.apply_eq_of_apply_eq h)
        have hD20 : D.edgePair.val (D.crossing c 2) ≠ D.crossing c 0 := by
          rw [hDc, ← hpTop_eq]; exact (h03_ne 0 (.inl rfl)).2.2.1.symm
        have hD23 : D.edgePair.val (D.crossing c 2) ≠ D.crossing c 3 := by
          rw [hDc, ← hpTop_eq]; exact (h03_ne 3 (.inr rfl)).2.2.1.symm
        have hRcc : R.crossinglessComponentCount = 0 := celticShadow_crossinglessComponentCount n
        have hDcc : D.crossinglessComponentCount = 0 := celticShadow_crossinglessComponentCount n
        have hDov : D.overPair c = true := celticShadow_overPair n c
        have hsm_t0 : slotSmoothing true 0 = 1 := rfl
        have hsm_t2 : slotSmoothing true 2 = 3 := rfl
        have hsm_f0 : slotSmoothing false 0 = 3 := rfl
        have hsm_f2 : slotSmoothing false 2 = 1 := rfl
        change (R.resolveCrossing c true).crossinglessComponentCount =
          (D.resolveCrossing c false).crossinglessComponentCount
        rw [resolveCrossing_crossinglessComponentCount, resolveCrossing_crossinglessComponentCount,
          detachedCircleCount_eq, detachedCircleCount_eq]
        simp only [hRov, hDov, Bool.cond_true, Bool.cond_false, Bool.not_true,
          hsm_t0, hsm_t2, hsm_f0, hsm_f2,
          hR01, hR23, hR20, h03, hD03, hD21, hD20, hD23, hRcc, hDcc,
          and_false, false_and, or_self, ↓reduceIte]
      · rfl
    have hRov : R.overPair c = true := rfl
    rw [shadowBracket_eq_mul_resolveCrossing_of_selfLoop R c hRov h12 h03, hres]

/-- Lemma 3.2: $\langle H_2^{2n+3} \mathit{CK}_4^{2(n+2)} \rangle =
(x + 1)^2 \langle \mathit{CK}_4^{2(n+1)} \rangle$. -/
theorem shadowBracket_hCeltic_succ (n : ℕ) :
    shadowBracket (hCeltic (n + 1)) = (Polynomial.X + 1) ^ 2 * shadowBracket (celticShadow n) := by
  rcases resolveCrossing_appendCelticCell_steps (celticShadow n) (celticShadow_halfEdge n)
    (funext (celticShadow_overPair n)) (celticRightTop n) (celticRightBot n)
    (celticRightBot_ne_top n) (celticShadow_right_ne n)
    with ⟨ho₁, h12₁, h03₁, _, h12₂, h03₂, hHH, hfin, _, _⟩
  have hlast : celticLastMiddle (n + 1) = Fin.last ((3 * n + 1) + 2) := by
    ext; simp [celticLastMiddle_def]; omega
  rw [hCeltic_def, h2Celtic_def, celticShadow_succ, hlast,
    shadowBracket_eq_mul_resolveCrossing_of_selfLoop _ ⟨3 * n + 1, by omega⟩ ho₁ h12₁ h03₁,
    shadowBracket_eq_mul_resolveCrossing_of_selfLoop _ ⟨3 * n + 1, by omega⟩ rfl
      (by simpa [hHH] using h12₂) (by simpa [hHH] using h03₂),
    show (((appendCelticCell (celticShadow n) (celticRightTop n) (celticRightBot n)
      (celticRightBot_ne_top n) (celticShadow_right_ne n)).resolveCrossing
      (Fin.last ((3 * n + 1) + 2)) true).resolveCrossing ⟨3 * n + 1, by omega⟩
      true).resolveCrossing ⟨3 * n + 1, by omega⟩ true = celticShadow n by simpa [hHH] using hfin]
  ring

/-- Lemma 3.2: $\langle V_1^{2n+2} V_2^{2n+3} \mathit{CK}_4^{2(n+2)} \rangle =
(x + 1) \langle \mathit{CK}_4^{2(n+1)} \rangle$. -/
theorem shadowBracket_vvCeltic_succ (n : ℕ) :
    shadowBracket (vvCeltic (n + 1)) = (Polynomial.X + 1) * shadowBracket (celticShadow n) := by
  rcases resolveCrossing_appendCelticCell_steps (celticShadow n) (celticShadow_halfEdge n)
    (funext (celticShadow_overPair n)) (celticRightTop n) (celticRightBot n)
    (celticRightBot_ne_top n) (celticShadow_right_ne n) with ⟨_, _, _, ho, h12, h03, _, hfin, _, _⟩
  have hlast : celticLastMiddle (n + 1) = Fin.last ((3 * n + 1) + 2) := by
    ext; simp [celticLastMiddle_def]; omega
  rw [vvCeltic_succ_eq, v21Celtic_def, celticShadow_succ, hlast,
    shadowBracket_eq_mul_resolveCrossing_of_selfLoop _ ⟨3 * n + 1, by omega⟩ ho h12 h03, hfin]

/-- Lemma 3.2:
$\langle H_3^{2n+2} H_1^{2n+2} V_2^{2n+3} \mathit{CK}_4^{2(n+2)} \rangle =
(x + 1) \langle V_2^{2n+1} \mathit{CK}_4^{2(n+1)} \rangle$. -/
theorem shadowBracket_hhvCeltic_succ (n : ℕ) :
    shadowBracket (hhvCeltic (n + 1)) = (Polynomial.X + 1) * shadowBracket (v21Celtic n) := by
  rcases resolveCrossing_appendCelticCell_steps (celticShadow n) (celticShadow_halfEdge n)
    (funext (celticShadow_overPair n)) (celticRightTop n) (celticRightBot n)
    (celticRightBot_ne_top n) (celticShadow_right_ne n) with ⟨_, _, _, _, _, _, _, _, hrec, _⟩
  have hlast : celticLastMiddle (n + 1) = Fin.last ((3 * n + 1) + 2) := by
    ext; simp [celticLastMiddle_def]; omega
  rw [hhvCeltic_succ_eq, v21Celtic_def, celticShadow_succ, hlast, hrec,
    shadowBracket_celticShadow_reconnect_right]

/-- Lemma 3.2:
$\langle V_3^{2n+2} H_1^{2n+2} V_2^{2n+3} \mathit{CK}_4^{2(n+2)} \rangle =
\langle \mathit{CK}_4^{2(n+1)} \rangle$. -/
theorem shadowBracket_vhvCeltic_succ (n : ℕ) :
    shadowBracket (vhvCeltic (n + 1)) = shadowBracket (celticShadow n) := by
  rcases resolveCrossing_appendCelticCell_steps (celticShadow n) (celticShadow_halfEdge n)
    (funext (celticShadow_overPair n)) (celticRightTop n) (celticRightBot n)
    (celticRightBot_ne_top n) (celticShadow_right_ne n) with ⟨_, _, _, _, _, _, _, _, _, hfin⟩
  have hlast : celticLastMiddle (n + 1) = Fin.last ((3 * n + 1) + 2) := by
    ext; simp [celticLastMiddle_def]; omega
  rw [vhvCeltic_succ_eq, v21Celtic_def, celticShadow_succ, hlast, hfin]

/-- Lemma 3.3: $\langle \mathit{CK}_4^{2(n+2)} \rangle =
(x + 1)^2 \langle \mathit{CK}_4^{2(n+1)} \rangle +
\langle V_2^{2n+3} \mathit{CK}_4^{2(n+2)} \rangle$. -/
theorem shadowBracket_celticShadow_succ (n : ℕ) :
    shadowBracket (celticShadow (n + 1)) =
      (Polynomial.X + 1) ^ 2 * shadowBracket (celticShadow n) +
        shadowBracket (v21Celtic (n + 1)) := by
  rw [shadowBracket_eq_resolveCrossing (celticShadow (n + 1)) (celticLastMiddle (n + 1))]
  change shadowBracket (hCeltic (n + 1)) + shadowBracket (v21Celtic (n + 1)) = _
  rw [shadowBracket_hCeltic_succ]

/-- Lemma 3.3: $\langle V_2^{2n+3} \mathit{CK}_4^{2(n+2)} \rangle =
(x + 1) \langle V_2^{2n+1} \mathit{CK}_4^{2(n+1)} \rangle +
(x + 2) \langle \mathit{CK}_4^{2(n+1)} \rangle$. -/
theorem shadowBracket_v21Celtic_succ (n : ℕ) :
    shadowBracket (v21Celtic (n + 1)) =
      (Polynomial.X + 1) * shadowBracket (v21Celtic n) +
        (Polynomial.X + 2) * shadowBracket (celticShadow n) := by
  have hk1 : 3 * n + 1 < 3 * (n + 1) := by ring_nf; omega
  have hk2 : 3 * n + 1 < 3 * (n + 1) - 1 := by ring_nf; omega
  rw [shadowBracket_eq_resolveCrossing (v21Celtic (n + 1)) ⟨3 * n + 1, hk1⟩,
    shadowBracket_eq_resolveCrossing
      ((v21Celtic (n + 1)).resolveCrossing ⟨3 * n + 1, hk1⟩ true) ⟨3 * n + 1, hk2⟩]
  change (shadowBracket (hhvCeltic (n + 1)) + shadowBracket (vhvCeltic (n + 1))) +
    shadowBracket (vvCeltic (n + 1)) = _
  rw [shadowBracket_hhvCeltic_succ, shadowBracket_vhvCeltic_succ, shadowBracket_vvCeltic_succ]; ring

end CelticRecursion

end Papers.arxiv_2508_10410
