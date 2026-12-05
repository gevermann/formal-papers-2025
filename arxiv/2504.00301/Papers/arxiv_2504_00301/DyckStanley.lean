module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjay Ramassamy, Benjamin Terlat,
   "Wall-crossing phenomenon for the liquid bin model", arXiv:2504.00301,
   https://arxiv.org/abs/2504.00301, DOI: https://doi.org/10.4171/aihpd/237. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Papers.arxiv_2504_00301.DCGraph

import TauCeti.Combinatorics.Enumerative.DyckWord
import TauCeti.Data.List.OfFn

/-!
# Catalan Bijection with Dyck Words, Stanley Lattice Order, and Initial-Component Enumeration

This module formalizes the Catalan bijection between downward closed graphs `DCGraph N` and Dyck
words of semilength `N`, its order compatibility with the Stanley lattice on Dyck words, and the
Catalan enumeration of connected downward closed graphs and initial connected components of vertex
`0` (`arXiv:2504.00301`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2504_00301.dcGraphEquivDyckWord`,
  `Papers.arxiv_2504_00301.DCGraph.le_iff_forall_count_U_take_le`,
  `Papers.arxiv_2504_00301.card_dcGraph`
- `Papers.arxiv_2504_00301.connectedDCGraphEquivDyckWord`,
  `Papers.arxiv_2504_00301.card_connectedDCGraph`
- `Papers.arxiv_2504_00301.zeroComponents`,
  `Papers.arxiv_2504_00301.zeroComponentsEquivSigmaConnected`,
  `Papers.arxiv_2504_00301.card_zeroComponents`

## Source correspondence

- `main.tex`:
  - `\label{subsec:LBMproperties}` (lines 208–209, 230, 253): `dcGraphEquivDyckWord`,
    `DCGraph.le_iff_forall_count_U_take_le`, `card_dcGraph`, `connectedDCGraphEquivDyckWord`,
    `card_connectedDCGraph`, `zeroComponentsEquivSigmaConnected`, `card_zeroComponents`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_00301

section DyckWordBijection

private def posD {N : ℕ} (b : Fin N → Fin N) (k : Fin N) : Fin (2 * N) :=
  ⟨k.val + (b k).val + 1, by have hk := k.isLt; have hb := (b k).isLt; omega⟩

private theorem mono_posD_val {N : ℕ} {b : Fin N → Fin N} (hmono : Monotone b) :
    Monotone fun k : Fin N ↦ k.val + (b k).val + 1 := fun i j hij ↦ by
  have hbij := Fin.le_def.mp (hmono hij); have hij' := Fin.le_def.mp hij; dsimp; omega

private theorem strictMono_posD {N : ℕ} {b : Fin N → Fin N} (hmono : Monotone b) :
    StrictMono (posD b) := fun k₁ k₂ hlt ↦ by
  have hb := Fin.le_def.mp (hmono hlt.le); rw [Fin.lt_def] at hlt ⊢; dsimp [posD]; omega

private def dyckStepOfRightEnd {N : ℕ} (b : Fin N → Fin N) (p : Fin (2 * N)) : DyckStep :=
  if p ∈ Finset.univ.image (posD b) then DyckStep.D else DyckStep.U

private theorem card_filter_lt_val {N : ℕ} (c : ℕ) (hc : c ≤ N) :
    (Finset.univ.filter fun j : Fin N ↦ j.val < c).card = c := by
  let emb : Fin c → Fin N := fun i ↦ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hc⟩
  have hinj : Function.Injective emb := fun i₁ i₂ h ↦
    Fin.ext (show (emb i₁).val = (emb i₂).val from congrArg Fin.val h)
  have heq : (Finset.univ.filter fun j : Fin N ↦ j.val < c) = Finset.univ.image emb := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩
  rw [heq, Finset.card_image_of_injective Finset.univ hinj, Finset.card_fin]

private theorem sublevel_lt_iff_le_card {N : ℕ} {f : Fin N → ℕ} (hmono : Monotone f)
    (m : ℕ) (k : Fin N) :
    f k < m ↔ k.val + 1 ≤ (Finset.univ.filter fun j : Fin N ↦ f j < m).card := by
  constructor
  · intro hfk
    have hsub : (Finset.univ.filter fun j : Fin N ↦ j.val < k.val + 1) ⊆
        Finset.univ.filter fun j : Fin N ↦ f j < m := fun j hj ↦ by
      have hj' := (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j,
        Nat.lt_of_le_of_lt (hmono (Fin.le_def.mpr (Nat.lt_succ_iff.mp hj'))) hfk⟩
    exact (card_filter_lt_val (k.val + 1) k.isLt).symm.trans_le (Finset.card_le_card hsub)
  · intro hcard
    by_contra! hm
    have hsub : (Finset.univ.filter fun j : Fin N ↦ f j < m) ⊆
        Finset.univ.filter fun j : Fin N ↦ j.val < k.val := fun j hj ↦ by
      have hj' := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
      by_contra! hkj
      exact (lt_of_le_of_lt (hm.trans (hmono (Fin.le_def.mpr hkj))) hj').false
    have hle := (Finset.card_le_card hsub).trans_eq (card_filter_lt_val k.val k.isLt.le)
    omega

private theorem count_D_take_ofFn_dyckStepOfRightEnd {N : ℕ} {b : Fin N → Fin N}
    (hmono : Monotone b) (m : ℕ) :
    ((List.ofFn (dyckStepOfRightEnd b)).take m).count DyckStep.D =
      (Finset.univ.filter fun k : Fin N ↦ k.val + (b k).val + 1 < m).card := by
  rw [List.count_take_ofFn]
  have heq : (Finset.univ.filter fun p : Fin (2 * N) ↦
        p.val < m ∧ dyckStepOfRightEnd b p = DyckStep.D) =
      (Finset.univ.filter fun k : Fin N ↦ k.val + (b k).val + 1 < m).image (posD b) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hpm, hpD⟩
      simp only [dyckStepOfRightEnd] at hpD
      split_ifs at hpD with himg
      rcases Finset.mem_image.mp himg with ⟨k, _, rfl⟩
      exact ⟨k, hpm, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      refine ⟨hk, ?_⟩
      simp only [dyckStepOfRightEnd, Finset.mem_image, Finset.mem_univ, true_and,
        exists_apply_eq_apply, ↓reduceIte]
  rw [heq, Finset.card_image_of_injective _ (strictMono_posD hmono).injective]

private def dyckWordOfRightEnd {N : ℕ} (b : Fin N → Fin N) (hmono : Monotone b)
    (hle : ∀ k, k ≤ b k) : { w : DyckWord // w.semilength = N } := by
  have htotD : (List.ofFn (dyckStepOfRightEnd b)).count DyckStep.D = N := by
    rw [← List.take_length (l := List.ofFn (dyckStepOfRightEnd b)), List.length_ofFn,
      count_D_take_ofFn_dyckStepOfRightEnd hmono]
    have hall : (Finset.univ.filter fun k : Fin N ↦ k.val + (b k).val + 1 < 2 * N) =
        Finset.univ := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hk := k.isLt; have hbk := (b k).isLt; omega
    rw [hall, Finset.card_fin]
  have htotU : (List.ofFn (dyckStepOfRightEnd b)).count DyckStep.U = N := by
    have hsum := List.count_U_add_count_D (List.ofFn (dyckStepOfRightEnd b))
    rw [List.length_ofFn, htotD] at hsum; omega
  refine ⟨⟨List.ofFn (dyckStepOfRightEnd b), htotU.trans htotD.symm, fun m ↦ ?_⟩, htotU⟩
  rcases le_or_gt m (2 * N) with hm | hm
  · have hsum := List.count_U_add_count_D ((List.ofFn (dyckStepOfRightEnd b)).take m)
    rw [List.length_take, List.length_ofFn, min_eq_left hm] at hsum
    set c := ((List.ofFn (dyckStepOfRightEnd b)).take m).count DyckStep.D
    have hc_eq : c = (Finset.univ.filter fun k : Fin N ↦ k.val + (b k).val + 1 < m).card :=
      count_D_take_ofFn_dyckStepOfRightEnd hmono m
    rcases Nat.eq_zero_or_pos c with hc0 | hcpos
    · omega
    · have hcN : c ≤ N := hc_eq ▸ (Finset.card_le_univ _).trans_eq (Finset.card_fin N)
      let k₀ : Fin N := ⟨c - 1, by omega⟩
      have hk₀ : k₀.val + (b k₀).val + 1 < m :=
        (sublevel_lt_iff_le_card (mono_posD_val hmono) m k₀).mpr
          (by rw [← hc_eq]; dsimp [k₀]; omega)
      have hle₀ : k₀.val ≤ (b k₀).val := Fin.le_def.mp (hle k₀)
      dsimp only [k₀] at hk₀ hle₀; omega
  · rw [List.take_of_length_le (by rw [List.length_ofFn]; omega), htotD, htotU]

private theorem count_take_add_le (l : List DyckStep) (s : DyckStep) (m d : ℕ) :
    (l.take (m + d)).count s ≤ (l.take m).count s + d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, List.take_add_one, List.count_append]
    have h1 : l[m + d]?.toList.count s ≤ 1 :=
      List.count_le_length.trans (by cases l[m + d]? <;> simp)
    omega

private theorem count_take_mono (l : List DyckStep) (s : DyckStep) {a m : ℕ} (ham : a ≤ m) :
    (l.take a).count s ≤ (l.take m).count s := by
  induction m, ham using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    rw [List.take_add_one, List.count_append]
    exact ih.trans (Nat.le_add_right _ _)

private theorem dyckWord_count_D_take_last {N : ℕ} (w : DyckWord) (hw : w.semilength = N)
    (k : Fin N) :
    k.val + 1 ≤ (w.toList.take (k.val + (N - 1) + 2)).count DyckStep.D := by
  have hlen : w.toList.length = 2 * N := by have h2 := w.two_mul_semilength_eq_length; omega
  set m := k.val + (N - 1) + 2
  have hm_le : m ≤ 2 * N := by have hk := k.isLt; omega
  have hsum := List.count_U_add_count_D (w.toList.take m)
  rw [List.length_take, hlen, min_eq_left hm_le] at hsum
  have hU_le : (w.toList.take m).count DyckStep.U ≤ N := by
    calc (w.toList.take m).count DyckStep.U
      _ ≤ (w.toList.take m).count DyckStep.U + (w.toList.drop m).count DyckStep.U :=
        Nat.le_add_right _ _
      _ = w.toList.count DyckStep.U := by rw [← List.count_append, List.take_append_drop]
      _ = N := hw
  have hk := k.isLt; omega

private def rightEndOfDyckWord {N : ℕ} (w : { w : DyckWord // w.semilength = N }) :
    { b : Fin N → Fin N // Monotone b ∧ ∀ k, k ≤ b k } :=
  let S : Fin N → Finset (Fin N) := fun k ↦
    Finset.univ.filter fun j : Fin N ↦
      k.val + 1 ≤ (w.val.toList.take (k.val + j.val + 2)).count DyckStep.D
  let hS : ∀ k : Fin N, (S k).Nonempty := fun k ↦
    ⟨⟨N - 1, Nat.sub_lt (Nat.zero_lt_of_lt k.isLt) Nat.one_pos⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, dyckWord_count_D_take_last w.val w.property k⟩⟩
  let b : Fin N → Fin N := fun k ↦ (S k).min' (hS k)
  ⟨b, by
    refine ⟨fun k₁ k₂ hk ↦ ?_, fun k ↦ ?_⟩
    · refine Finset.min'_le (S k₁) (b k₂) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      have hk₂ : k₂.val + 1 ≤ (w.val.toList.take (k₂.val + (b k₂).val + 2)).count DyckStep.D :=
        (Finset.mem_filter.mp (Finset.min'_mem (S k₂) (hS k₂))).2
      have hkle := Fin.le_def.mp hk
      have hstep := count_take_add_le w.val.toList DyckStep.D
        (k₁.val + (b k₂).val + 2) (k₂.val - k₁.val)
      have heq : (k₁.val + (b k₂).val + 2) + (k₂.val - k₁.val) = k₂.val + (b k₂).val + 2 := by omega
      rw [heq] at hstep; omega
    · by_contra! hlt
      have hbk : k.val + 1 ≤ (w.val.toList.take (k.val + (b k).val + 2)).count DyckStep.D :=
        (Finset.mem_filter.mp (Finset.min'_mem (S k) (hS k))).2
      have hdu := w.val.count_D_le_count_U (k.val + (b k).val + 2)
      have hsum := List.count_U_add_count_D (w.val.toList.take (k.val + (b k).val + 2))
      have hlen := List.length_take_le (k.val + (b k).val + 2) w.val.toList
      have hlt' := Fin.lt_def.mp hlt; omega⟩

private theorem list_eq_of_forall_count_D_take {l₁ l₂ : List DyckStep}
    (hlen : l₁.length = l₂.length)
    (hcnt : ∀ m ≤ l₁.length, (l₁.take m).count DyckStep.D = (l₂.take m).count DyckStep.D) :
    l₁ = l₂ := by
  refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
  have hc₀ := hcnt i hi₁.le
  have hc₁ := hcnt (i + 1) hi₁
  rw [List.take_add_one, List.take_add_one, List.getElem?_eq_getElem hi₁,
    List.getElem?_eq_getElem hi₂, List.count_append, List.count_append, hc₀] at hc₁
  have hstep := Nat.add_left_cancel hc₁
  rcases DyckStep.dichotomy l₁[i] with h1 | h1 <;> rcases DyckStep.dichotomy l₂[i] with h2 | h2
  · exact h1.trans h2.symm
  · rw [h1, h2] at hstep; exact absurd hstep (by decide)
  · rw [h1, h2] at hstep; exact absurd hstep (by decide)
  · exact h1.trans h2.symm

private theorem rightEnd_equiv_dyckWord_left_inv {N : ℕ}
    (b : { b : Fin N → Fin N // Monotone b ∧ ∀ k, k ≤ b k }) :
    rightEndOfDyckWord (dyckWordOfRightEnd b.val b.property.1 b.property.2) = b := by
  set w := dyckWordOfRightEnd b.val b.property.1 b.property.2
  ext1; ext k
  have hmem_iff : ∀ j : Fin N,
      k.val + 1 ≤ (w.val.toList.take (k.val + j.val + 2)).count DyckStep.D ↔ b.val k ≤ j := by
    intro j
    change k.val + 1 ≤
      ((List.ofFn (dyckStepOfRightEnd b.val)).take (k.val + j.val + 2)).count DyckStep.D ↔ _
    rw [count_D_take_ofFn_dyckStepOfRightEnd b.property.1,
      ← sublevel_lt_iff_le_card (mono_posD_val b.property.1) (k.val + j.val + 2) k, Fin.le_def]
    omega
  let S := Finset.univ.filter fun j : Fin N ↦
    k.val + 1 ≤ (w.val.toList.take (k.val + j.val + 2)).count DyckStep.D
  have hmem_self : b.val k ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem_iff (b.val k)).mpr le_rfl⟩
  have hmin_mem : (rightEndOfDyckWord w).val k ∈ S := Finset.min'_mem S ⟨b.val k, hmem_self⟩
  exact Fin.val_eq_of_eq (le_antisymm
    (Finset.min'_le S (b.val k) hmem_self)
    ((hmem_iff _).mp (Finset.mem_filter.mp hmin_mem).2))

private theorem rightEnd_equiv_dyckWord_right_inv {N : ℕ}
    (w : { w : DyckWord // w.semilength = N }) :
    dyckWordOfRightEnd (rightEndOfDyckWord w).val (rightEndOfDyckWord w).property.1
      (rightEndOfDyckWord w).property.2 = w := by
  set b := rightEndOfDyckWord w
  ext1; ext1
  have hlen₁ : (dyckWordOfRightEnd b.val b.property.1 b.property.2).val.toList.length = 2 * N :=
    List.length_ofFn
  have hlen₂ : w.val.toList.length = 2 * N := by
    have h2 := w.val.two_mul_semilength_eq_length; have hw := w.property; omega
  refine list_eq_of_forall_count_D_take (hlen₁.trans hlen₂.symm) fun m hm ↦ ?_
  rw [hlen₁] at hm
  change ((List.ofFn (dyckStepOfRightEnd b.val)).take m).count DyckStep.D = _
  rw [count_D_take_ofFn_dyckStepOfRightEnd b.property.1]
  set c := (w.val.toList.take m).count DyckStep.D
  have hcN : c ≤ N := by
    have htotD : w.val.toList.count DyckStep.D = N :=
      w.val.semilength_eq_count_D.symm.trans w.property
    rw [← htotD, ← List.take_append_drop m w.val.toList, List.count_append]
    exact Nat.le_add_right _ _
  have hset : (Finset.univ.filter fun k : Fin N ↦ k.val + (b.val k).val + 1 < m) =
      Finset.univ.filter fun k : Fin N ↦ k.val < c := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    let S := Finset.univ.filter fun j : Fin N ↦
      k.val + 1 ≤ (w.val.toList.take (k.val + j.val + 2)).count DyckStep.D
    have hS : S.Nonempty := ⟨⟨N - 1, Nat.sub_lt (Nat.zero_lt_of_lt k.isLt) Nat.one_pos⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, dyckWord_count_D_take_last w.val w.property k⟩⟩
    constructor
    · intro hlt
      have hk_mem : k.val + 1 ≤
          (w.val.toList.take (k.val + (b.val k).val + 2)).count DyckStep.D :=
        (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
      have hmono_take : (w.val.toList.take (k.val + (b.val k).val + 2)).count DyckStep.D ≤ c :=
        count_take_mono w.val.toList DyckStep.D (by omega)
      omega
    · intro hkc
      have hdu := w.val.count_D_le_count_U m
      have hsum := List.count_U_add_count_D (w.val.toList.take m)
      rw [List.length_take, hlen₂, min_eq_left hm] at hsum
      set j₀ := m - k.val - 2
      have hm_eq : m = k.val + j₀ + 2 := by omega
      by_cases hj₀ : j₀ < N
      · have hmin : b.val k ≤ ⟨j₀, hj₀⟩ :=
          Finset.min'_le S ⟨j₀, hj₀⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            dsimp; rw [← hm_eq]; omega⟩)
        have hbk := Fin.le_def.mp hmin; dsimp at hbk; omega
      · have hbk := (b.val k).isLt; omega
  rw [hset, card_filter_lt_val c hcN]

/-- Explicit Catalan equivalence between downward closed graphs `DCGraph N` and Dyck words of
semilength `N` (`{ w : DyckWord // w.semilength = N }`), placing the `k`-th down step `D` at
index `k + b_G(k) + 1`. -/
def dcGraphEquivDyckWord (N : ℕ) : DCGraph N ≃ { w : DyckWord // w.semilength = N } :=
  (dcGraphOrderIsoRightEnd N).toEquiv.trans
    { toFun := fun b ↦ dyckWordOfRightEnd b.val b.property.1 b.property.2
      invFun := rightEndOfDyckWord
      left_inv := rightEnd_equiv_dyckWord_left_inv
      right_inv := rightEnd_equiv_dyckWord_right_inv }

/-- Count of `D` steps in prefixes of `dcGraphEquivDyckWord N G` in terms of `G.rightEnd`. -/
theorem count_D_take_dcGraphEquivDyckWord {N : ℕ} (G : DCGraph N) (m : ℕ) :
    (((dcGraphEquivDyckWord N G).val.toList).take m).count DyckStep.D =
      (Finset.univ.filter fun k : Fin N ↦ k.val + (G.rightEnd k).val + 1 < m).card := by
  change ((List.ofFn (dyckStepOfRightEnd (dcGraphOrderIsoRightEnd N G).val)).take m).count
    DyckStep.D = _
  rw [coe_dcGraphOrderIsoRightEnd_apply]
  exact count_D_take_ofFn_dyckStepOfRightEnd G.rightEnd_mono m

/-- **Stanley lattice compatibility.** Two downward closed graphs satisfy `G₁ ≤ G₂` in the
Stanley order if and only if at every prefix length `m ≤ 2 * N`, the Dyck word of `G₁` has at
most as many up steps `U` as that of `G₂`. -/
theorem DCGraph.le_iff_forall_count_U_take_le {N : ℕ} {G₁ G₂ : DCGraph N} :
    G₁ ≤ G₂ ↔ ∀ m ≤ 2 * N,
      (((dcGraphEquivDyckWord N G₁).val.toList).take m).count DyckStep.U ≤
        (((dcGraphEquivDyckWord N G₂).val.toList).take m).count DyckStep.U := by
  have hlen (G : DCGraph N) (m : ℕ) (hm : m ≤ 2 * N) :
      (((dcGraphEquivDyckWord N G).val.toList).take m).count DyckStep.U +
        (((dcGraphEquivDyckWord N G).val.toList).take m).count DyckStep.D = m := by
    rw [List.count_U_add_count_D, List.length_take, ← DyckWord.two_mul_semilength_eq_length,
      (dcGraphEquivDyckWord N G).property, min_eq_left hm]
  rw [DCGraph.le_iff_rightEnd_le]
  constructor
  · intro hle m hm
    have h₁ := hlen G₁ m hm; have h₂ := hlen G₂ m hm
    have hD : (((dcGraphEquivDyckWord N G₂).val.toList).take m).count DyckStep.D ≤
        (((dcGraphEquivDyckWord N G₁).val.toList).take m).count DyckStep.D := by
      rw [count_D_take_dcGraphEquivDyckWord, count_D_take_dcGraphEquivDyckWord]
      refine Finset.card_le_card fun k hk ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      have hbk := Fin.le_def.mp (hle k); omega
    omega
  · intro hU k
    set m := k.val + (G₂.rightEnd k).val + 2
    have hm : m ≤ 2 * N := by have hk := k.isLt; have hb₂ := (G₂.rightEnd k).isLt; omega
    have h₁ := hlen G₁ m hm; have h₂ := hlen G₂ m hm; have hUm := hU m hm
    have hD : (((dcGraphEquivDyckWord N G₂).val.toList).take m).count DyckStep.D ≤
        (((dcGraphEquivDyckWord N G₁).val.toList).take m).count DyckStep.D := by omega
    rw [count_D_take_dcGraphEquivDyckWord, count_D_take_dcGraphEquivDyckWord] at hD
    have hk₂ : k.val + 1 ≤
        (Finset.univ.filter fun j : Fin N ↦ j.val + (G₂.rightEnd j).val + 1 < m).card :=
      (sublevel_lt_iff_le_card (mono_posD_val G₂.rightEnd_mono) m k).mp (by omega)
    have hk₁ : k.val + (G₁.rightEnd k).val + 1 < m :=
      (sublevel_lt_iff_le_card (mono_posD_val G₁.rightEnd_mono) m k).mpr (hk₂.trans hD)
    exact Fin.le_def.mpr (by omega)

/-- The number of downward closed graphs on `Fin N` is the `N`-th Catalan number `catalan N`. -/
@[simp]
theorem card_dcGraph (N : ℕ) : Fintype.card (DCGraph N) = catalan N := by
  rw [Fintype.card_congr (dcGraphEquivDyckWord N), DyckWord.card_dyckWord_semilength_eq_catalan]

end DyckWordBijection

section ConnectedCatalan

private def extendRightEndSucc {N' : ℕ} (G₀ : DCGraph N') : Fin (N' + 1) → Fin (N' + 1) :=
  Fin.lastCases (Fin.last N') fun k : Fin N' ↦ (G₀.rightEnd k).succ

private theorem monotone_extendRightEndSucc {N' : ℕ} (G₀ : DCGraph N') :
    Monotone (extendRightEndSucc G₀) := by
  intro i₁ i₂
  refine Fin.lastCases (fun hi ↦ ?_) (fun k₁ ↦ ?_) i₁
  · rw [le_antisymm (Fin.le_last i₂) hi]
  · refine Fin.lastCases (fun _ ↦ ?_) (fun k₂ hi ↦ ?_) i₂
    · simp only [extendRightEndSucc, Fin.lastCases_castSucc, Fin.lastCases_last]
      exact Fin.le_last _
    · simp only [extendRightEndSucc, Fin.lastCases_castSucc]
      exact Fin.succ_le_succ_iff.mpr (G₀.rightEnd_mono (Fin.castSucc_le_castSucc_iff.mp hi))

private theorem le_extendRightEndSucc {N' : ℕ} (G₀ : DCGraph N') (i : Fin (N' + 1)) :
    i ≤ extendRightEndSucc G₀ i := by
  refine Fin.lastCases
    (by simp only [extendRightEndSucc, Fin.lastCases_last]; exact le_rfl) (fun k ↦ ?_) i
  simp only [extendRightEndSucc, Fin.lastCases_castSucc]
  have hle₀ := Fin.le_def.mp (G₀.le_rightEnd k)
  rw [Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega

private def shrinkRightEndPred {N' : ℕ} (G : { G : DCGraph (N' + 1) // G.IsConnected })
    (k : Fin N') : Fin N' :=
  ⟨(G.val.rightEnd k.castSucc).val - 1, by
    have hb := (G.val.rightEnd k.castSucc).isLt
    have hpos := Fin.lt_def.mp ((DCGraph.isConnected_iff_lt_rightEnd (Nat.succ_pos N')).mp
      G.property k.castSucc (by simp only [Fin.val_castSucc]; omega))
    rw [Fin.val_castSucc] at hpos; omega⟩

private theorem monotone_shrinkRightEndPred {N' : ℕ}
    (G : { G : DCGraph (N' + 1) // G.IsConnected }) :
    Monotone (shrinkRightEndPred G) := fun _ _ hk ↦ by
  have hmono := Fin.le_def.mp (G.val.rightEnd_mono (Fin.castSucc_le_castSucc_iff.mpr hk))
  rw [Fin.le_def]; dsimp [shrinkRightEndPred]; omega

private theorem le_shrinkRightEndPred {N' : ℕ} (G : { G : DCGraph (N' + 1) // G.IsConnected })
    (k : Fin N') : k ≤ shrinkRightEndPred G k := by
  have hpos := Fin.lt_def.mp ((DCGraph.isConnected_iff_lt_rightEnd (Nat.succ_pos N')).mp
    G.property k.castSucc (by simp only [Fin.val_castSucc]; omega))
  rw [Fin.val_castSucc] at hpos; rw [Fin.le_def]; dsimp [shrinkRightEndPred]; omega

private def connectedDCGraphEquivDCGraph (N' : ℕ) :
    { G : DCGraph (N' + 1) // G.IsConnected } ≃ DCGraph N' where
  toFun G :=
    DCGraph.ofRightEnd (shrinkRightEndPred G) (monotone_shrinkRightEndPred G)
      (le_shrinkRightEndPred G)
  invFun G₀ :=
    ⟨DCGraph.ofRightEnd (extendRightEndSucc G₀) (monotone_extendRightEndSucc G₀)
        (le_extendRightEndSucc G₀),
      (DCGraph.isConnected_iff_lt_rightEnd (Nat.succ_pos N')).mpr fun i hi ↦ by
        have hre : (DCGraph.ofRightEnd (extendRightEndSucc G₀)
            (monotone_extendRightEndSucc G₀) (le_extendRightEndSucc G₀)).rightEnd i =
            extendRightEndSucc G₀ i :=
          congrFun (DCGraph.rightEnd_ofRightEnd _ _ _) i
        rw [hre]
        revert hi
        refine Fin.lastCases (fun hlast ↦ ?_) (fun k _ ↦ ?_) i
        · simp only [Fin.val_last] at hlast; omega
        · simp only [extendRightEndSucc, Fin.lastCases_castSucc]
          have hle₀ := Fin.le_def.mp (G₀.le_rightEnd k)
          rw [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega⟩
  left_inv G := by
    ext1; apply (dcGraphOrderIsoRightEnd (N' + 1)).injective; apply Subtype.ext
    rw [coe_dcGraphOrderIsoRightEnd_apply, coe_dcGraphOrderIsoRightEnd_apply]
    dsimp only
    rw [DCGraph.rightEnd_ofRightEnd]
    ext i
    refine Fin.lastCases
      (by simp only [extendRightEndSucc, Fin.lastCases_last, G.val.rightEnd_last]) (fun k ↦ ?_) i
    simp only [extendRightEndSucc, Fin.lastCases_castSucc]
    have hre : (DCGraph.ofRightEnd (shrinkRightEndPred G) (monotone_shrinkRightEndPred G)
        (le_shrinkRightEndPred G)).rightEnd k = shrinkRightEndPred G k :=
      congrFun (DCGraph.rightEnd_ofRightEnd _ _ _) k
    rw [hre, Fin.val_succ]
    dsimp only [shrinkRightEndPred]
    have hpos := Fin.lt_def.mp ((DCGraph.isConnected_iff_lt_rightEnd (Nat.succ_pos N')).mp
      G.property k.castSucc (by simp only [Fin.val_castSucc]; omega))
    rw [Fin.val_castSucc] at hpos; omega
  right_inv G₀ := by
    apply (dcGraphOrderIsoRightEnd N').injective; apply Subtype.ext
    rw [coe_dcGraphOrderIsoRightEnd_apply, coe_dcGraphOrderIsoRightEnd_apply]
    dsimp only
    rw [DCGraph.rightEnd_ofRightEnd]
    ext k
    dsimp only [shrinkRightEndPred]
    have hre : (DCGraph.ofRightEnd (extendRightEndSucc G₀) (monotone_extendRightEndSucc G₀)
        (le_extendRightEndSucc G₀)).rightEnd k.castSucc =
        extendRightEndSucc G₀ k.castSucc :=
      congrFun (DCGraph.rightEnd_ofRightEnd _ _ _) k.castSucc
    rw [hre]
    simp only [extendRightEndSucc, Fin.lastCases_castSucc, Fin.val_succ, Nat.add_sub_cancel]

/-- Explicit Catalan equivalence between connected downward closed graphs on `N' + 1` vertices and
Dyck words of semilength `N'`. -/
def connectedDCGraphEquivDyckWord (N' : ℕ) :
    { G : DCGraph (N' + 1) // G.IsConnected } ≃ { w : DyckWord // w.semilength = N' } :=
  (connectedDCGraphEquivDCGraph N').trans (dcGraphEquivDyckWord N')

/-- The number of connected downward closed graphs on `N' + 1` vertices is `catalan N'`. -/
@[simp]
theorem card_connectedDCGraph (N' : ℕ) :
    Fintype.card { G : DCGraph (N' + 1) // G.IsConnected } = catalan N' := by
  rw [Fintype.card_congr (connectedDCGraphEquivDyckWord N'),
    DyckWord.card_dyckWord_semilength_eq_catalan]

/-- The finite set of all connected components of vertex `0` arising across `G : DCGraph N`
(`0 < N`). -/
def zeroComponents (N : ℕ) (hN : 0 < N) :
    Finset (Finset (Fin N) × Finset (DirectedEdge N)) :=
  Finset.univ.image (DCGraph.zeroComponent hN)

/-- Definitional unfolding of `zeroComponents`. -/
theorem zeroComponents_def (N : ℕ) (hN : 0 < N) :
    zeroComponents N hN = Finset.univ.image (DCGraph.zeroComponent hN) := by rfl

private def extendConnectedAtZero {N : ℕ} (k : Fin N) (G₀ : DCGraph (k.val + 1)) : DCGraph N where
  edges := Finset.univ.filter fun e : DirectedEdge N ↦
    ∃ h : e.dst.val < k.val + 1,
      DirectedEdge.mk' ⟨e.src.val, Nat.lt_trans (Fin.lt_def.mp e.src_lt_dst) h⟩ ⟨e.dst.val, h⟩
        e.src_lt_dst ∈ G₀.edges
  lower' e e' hle he := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    rcases he with ⟨hdst, hm⟩
    rw [DirectedEdge.le_iff, Fin.le_def, Fin.le_def] at hle
    have hdst' : e'.dst.val < k.val + 1 := by omega
    exact ⟨hdst', G₀.lower'
      (e := DirectedEdge.mk' ⟨e.src.val, Nat.lt_trans (Fin.lt_def.mp e.src_lt_dst) hdst⟩
        ⟨e.dst.val, hdst⟩ e.src_lt_dst)
      (e' := DirectedEdge.mk' ⟨e'.src.val, Nat.lt_trans (Fin.lt_def.mp e'.src_lt_dst) hdst'⟩
        ⟨e'.dst.val, hdst'⟩ e'.src_lt_dst)
      (DirectedEdge.le_iff.mpr ⟨by simp only [DirectedEdge.src_mk', Fin.le_def]; exact hle.1,
        by simp only [DirectedEdge.dst_mk', Fin.le_def]; exact hle.2⟩) hm⟩

private theorem mem_edges_extendConnectedAtZero {N : ℕ} (k : Fin N) (G₀ : DCGraph (k.val + 1))
    (e : DirectedEdge N) :
    e ∈ (extendConnectedAtZero k G₀).edges ↔
      ∃ h : e.dst.val < k.val + 1,
        DirectedEdge.mk' ⟨e.src.val, Nat.lt_trans (Fin.lt_def.mp e.src_lt_dst) h⟩ ⟨e.dst.val, h⟩
          e.src_lt_dst ∈ G₀.edges := by
  simp only [extendConnectedAtZero, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem firstFixedRightEnd_extendConnectedAtZero {N : ℕ} (hN : 0 < N) (k : Fin N)
    {G₀ : DCGraph (k.val + 1)} (hconn : G₀.IsConnected) :
    (extendConnectedAtZero k G₀).firstFixedRightEnd hN = k := by
  set G := extendConnectedAtZero k G₀
  have hk_fix : G.rightEnd k = k := by
    refine le_antisymm ?_ (G.le_rightEnd k)
    rcases G.rightEnd_eq_or_adj k with heq | hadj
    · exact heq.le
    · rcases DCGraph.adj_iff.mp hadj with ⟨hlt_re, hm⟩
      rw [mem_edges_extendConnectedAtZero] at hm
      rcases hm with ⟨hdst, _⟩
      rw [DirectedEdge.dst_mk'] at hdst
      have hlt' := Fin.lt_def.mp hlt_re
      omega
  refine le_antisymm (G.firstFixedRightEnd_le hN hk_fix) ?_
  by_contra! hlt
  set i := G.firstFixedRightEnd hN
  have hi_lt := Fin.lt_def.mp hlt
  have hadj₀ := (DCGraph.isConnected_iff_forall_adj_succ (Nat.succ_pos k.val)).mp hconn
    ⟨i.val, by omega⟩ (by dsimp; omega)
  have hadj : G.adj i ⟨i.val + 1, Nat.lt_of_le_of_lt hi_lt k.isLt⟩ := by
    refine DCGraph.adj_iff.mpr ⟨Fin.lt_def.mpr (Nat.lt_succ_self _), ?_⟩
    rw [mem_edges_extendConnectedAtZero]
    simp only [DirectedEdge.src_mk', DirectedEdge.dst_mk']
    exact ⟨by omega, (DCGraph.adj_iff.mp hadj₀).2⟩
  have hle_re := (DCGraph.adj_iff_lt_and_le_rightEnd.mp hadj).2
  rw [G.rightEnd_firstFixedRightEnd hN, Fin.le_def] at hle_re; dsimp at hle_re; omega

private theorem zeroComponent_fst_eq_filter_le {N : ℕ} (hN : 0 < N) (G : DCGraph N) :
    (G.zeroComponent hN).1 = Finset.univ.filter fun j : Fin N ↦ j ≤ G.firstFixedRightEnd hN := by
  ext j
  simp only [G.mem_zeroComponent_fst hN, G.reachable_zero_iff_le_firstFixedRightEnd hN,
    Finset.mem_filter, Finset.mem_univ, true_and]

private theorem max'_filter_le_eq {N : ℕ} (k : Fin N)
    (hne : (Finset.univ.filter fun j : Fin N ↦ j ≤ k).Nonempty) :
    (Finset.univ.filter fun j : Fin N ↦ j ≤ k).max' hne = k :=
  le_antisymm (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
    (Finset.le_max' (Finset.univ.filter fun j : Fin N ↦ j ≤ k) k
      (Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩))

private theorem exists_zeroComponent_eq {N : ℕ} {hN : 0 < N}
    (C : zeroComponents N hN) : ∃ G : DCGraph N, G.zeroComponent hN = C.val := by
  rcases Finset.mem_image.mp C.property with ⟨G, _, hG⟩
  exact ⟨G, hG⟩

private theorem zero_mem_zeroComponent_fst {N : ℕ} {hN : 0 < N}
    (C : zeroComponents N hN) : (⟨0, hN⟩ : Fin N) ∈ C.val.1 := by
  rcases exists_zeroComponent_eq C with ⟨G, hG⟩
  rw [← hG, G.mem_zeroComponent_fst hN]

private def zeroComponentMax {N : ℕ} {hN : 0 < N} (C : zeroComponents N hN) : Fin N :=
  C.val.1.max' ⟨⟨0, hN⟩, zero_mem_zeroComponent_fst C⟩

private theorem zeroComponentMax_eq_firstFixedRightEnd {N : ℕ} {hN : 0 < N}
    (C : zeroComponents N hN) {G : DCGraph N} (hG : G.zeroComponent hN = C.val) :
    zeroComponentMax C = G.firstFixedRightEnd hN := by
  have h1 : C.val.1 = Finset.univ.filter fun j : Fin N ↦ j ≤ G.firstFixedRightEnd hN := by
    rw [← hG, zeroComponent_fst_eq_filter_le]
  unfold zeroComponentMax
  generalize_proofs hne
  revert hne
  rw [h1]
  intro hne
  exact max'_filter_le_eq (G.firstFixedRightEnd hN) hne

private def extractConnectedAtZero {N : ℕ} {hN : 0 < N} (C : zeroComponents N hN) :
    { G₀ : DCGraph ((zeroComponentMax C).val + 1) // G₀.IsConnected } :=
  let k : Fin N := zeroComponentMax C
  ⟨{ edges := Finset.univ.filter fun e₀ : DirectedEdge (k.val + 1) ↦
       DirectedEdge.mk' ⟨e₀.src.val, Nat.lt_of_lt_of_le e₀.src.isLt k.isLt⟩
         ⟨e₀.dst.val, Nat.lt_of_lt_of_le e₀.dst.isLt k.isLt⟩
         (Fin.lt_def.mpr (Fin.lt_def.mp e₀.src_lt_dst)) ∈ C.val.2
     lower' := fun e₀ e₀' hle he₀ ↦ by
       simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₀ ⊢
       rcases exists_zeroComponent_eq C with ⟨G, hG⟩
       have hk_eq := zeroComponentMax_eq_firstFixedRightEnd C hG
       rw [← hG, G.mem_zeroComponent_snd hN] at he₀ ⊢
       rw [DirectedEdge.le_iff, Fin.le_def, Fin.le_def] at hle
       refine ⟨G.lower'
         (e := DirectedEdge.mk' ⟨e₀.src.val, Nat.lt_of_lt_of_le e₀.src.isLt k.isLt⟩
           ⟨e₀.dst.val, Nat.lt_of_lt_of_le e₀.dst.isLt k.isLt⟩
           (Fin.lt_def.mpr (Fin.lt_def.mp e₀.src_lt_dst)))
         (e' := DirectedEdge.mk' ⟨e₀'.src.val, Nat.lt_of_lt_of_le e₀'.src.isLt k.isLt⟩
           ⟨e₀'.dst.val, Nat.lt_of_lt_of_le e₀'.dst.isLt k.isLt⟩
           (Fin.lt_def.mpr (Fin.lt_def.mp e₀'.src_lt_dst)))
         (DirectedEdge.le_iff.mpr ⟨by simp only [DirectedEdge.src_mk', Fin.le_def]; exact hle.1,
           by simp only [DirectedEdge.dst_mk', Fin.le_def]; exact hle.2⟩) he₀.1, ?_⟩
       rw [DirectedEdge.src_mk', G.reachable_zero_iff_le_firstFixedRightEnd hN, ← hk_eq]
       exact Fin.le_def.mpr (Nat.lt_succ_iff.mp e₀'.src.isLt) },
   by
     rcases exists_zeroComponent_eq C with ⟨G, hG⟩
     have hk_eq := zeroComponentMax_eq_firstFixedRightEnd C hG
     rw [DCGraph.isConnected_iff_forall_adj_succ (Nat.succ_pos k.val)]
     intro i₀ hi₀
     refine DCGraph.adj_iff.mpr ⟨Fin.lt_def.mpr (Nat.lt_succ_self _), ?_⟩
     rw [Finset.mem_filter]
     refine ⟨Finset.mem_univ _, ?_⟩
     simp only [DirectedEdge.src_mk', DirectedEdge.dst_mk', ← hG, G.mem_zeroComponent_snd hN]
     have hi_lt_k : (⟨i₀.val, Nat.lt_of_lt_of_le i₀.isLt k.isLt⟩ : Fin N) <
         G.firstFixedRightEnd hN := by
       rw [← hk_eq, Fin.lt_def]; dsimp [k]; omega
     have hlt_re := Fin.lt_def.mp (G.lt_rightEnd_of_lt_firstFixedRightEnd hN hi_lt_k)
     have hadj : G.adj ⟨i₀.val, Nat.lt_of_lt_of_le i₀.isLt k.isLt⟩
         ⟨i₀.val + 1, Nat.lt_of_lt_of_le hi₀ k.isLt⟩ :=
       DCGraph.adj_iff_lt_and_le_rightEnd.mpr
         ⟨Fin.lt_def.mpr (Nat.lt_succ_self _), Fin.le_def.mpr hlt_re⟩
     exact ⟨(DCGraph.adj_iff.mp hadj).2,
       (G.reachable_zero_iff_le_firstFixedRightEnd hN _).mpr hi_lt_k.le⟩⟩

private theorem mem_edges_extractConnectedAtZero {N : ℕ} {hN : 0 < N} (C : zeroComponents N hN)
    (e₀ : DirectedEdge ((zeroComponentMax C).val + 1)) :
    e₀ ∈ (extractConnectedAtZero C).val.edges ↔
      DirectedEdge.mk' ⟨e₀.src.val, Nat.lt_of_lt_of_le e₀.src.isLt (zeroComponentMax C).isLt⟩
        ⟨e₀.dst.val, Nat.lt_of_lt_of_le e₀.dst.isLt (zeroComponentMax C).isLt⟩
        (Fin.lt_def.mpr (Fin.lt_def.mp e₀.src_lt_dst)) ∈ C.val.2 := by
  simp only [extractConnectedAtZero, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem mk'_eta_val {N : ℕ} (e : DirectedEdge N) (hs : e.src.val < N) (hd : e.dst.val < N)
    (hlt : (⟨e.src.val, hs⟩ : Fin N) < ⟨e.dst.val, hd⟩) :
    DirectedEdge.mk' ⟨e.src.val, hs⟩ ⟨e.dst.val, hd⟩ hlt = e :=
  DirectedEdge.ext (by rw [DirectedEdge.src_mk']) (by rw [DirectedEdge.dst_mk'])

private theorem sigmaConnected_ext {N : ℕ}
    {s₁ s₂ : Σ k : Fin N, { G₀ : DCGraph (k.val + 1) // G₀.IsConnected }} (hk : s₁.1 = s₂.1)
    (hedges : ∀ (i j : ℕ) (hi : i < j) (hj₁ : j < s₁.1.val + 1) (hj₂ : j < s₂.1.val + 1),
      DirectedEdge.mk' ⟨i, Nat.lt_trans hi hj₁⟩ ⟨j, hj₁⟩ (Fin.lt_def.mpr hi) ∈ s₁.2.val.edges ↔
        DirectedEdge.mk' ⟨i, Nat.lt_trans hi hj₂⟩ ⟨j, hj₂⟩ (Fin.lt_def.mpr hi) ∈ s₂.2.val.edges) :
    s₁ = s₂ := by
  rcases s₁ with ⟨k₁, ⟨G₁, _⟩⟩; rcases s₂ with ⟨k₂, ⟨G₂, _⟩⟩
  dsimp only at hk hedges; subst hk; congr 1; ext1; apply DCGraph.ext; ext e
  rw [← DirectedEdge.mk'_src_dst e]
  exact hedges e.src.val e.dst.val (Fin.lt_def.mp e.src_lt_dst) e.dst.isLt e.dst.isLt

private def zeroComponentOfSigma {N : ℕ} (hN : 0 < N)
    (s : Σ k : Fin N, { G₀ : DCGraph (k.val + 1) // G₀.IsConnected }) : zeroComponents N hN :=
  ⟨(extendConnectedAtZero s.1 s.2.val).zeroComponent hN,
    by rw [zeroComponents_def]; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩

private theorem zeroComponentOfSigma_right_inv {N : ℕ} (hN : 0 < N)
    (s : Σ k : Fin N, { G₀ : DCGraph (k.val + 1) // G₀.IsConnected }) :
    (⟨zeroComponentMax (zeroComponentOfSigma hN s),
      extractConnectedAtZero (zeroComponentOfSigma hN s)⟩ :
        Σ k : Fin N, { G₀ : DCGraph (k.val + 1) // G₀.IsConnected }) = s := by
  have hval : (zeroComponentOfSigma hN s).val =
      (extendConnectedAtZero s.1 s.2.val).zeroComponent hN := rfl
  have hk' : zeroComponentMax (zeroComponentOfSigma hN s) = s.1 :=
    (zeroComponentMax_eq_firstFixedRightEnd (zeroComponentOfSigma hN s) hval.symm).trans
      (firstFixedRightEnd_extendConnectedAtZero hN s.1 s.2.property)
  refine sigmaConnected_ext hk' fun i j hi hj₁ hj₂ ↦ ?_
  let e₀ : DirectedEdge ((zeroComponentMax (zeroComponentOfSigma hN s)).val + 1) :=
    DirectedEdge.mk' ⟨i, Nat.lt_trans hi hj₁⟩ ⟨j, hj₁⟩ (Fin.lt_def.mpr hi)
  change e₀ ∈ (extractConnectedAtZero (zeroComponentOfSigma hN s)).val.edges ↔ _
  rw [mem_edges_extractConnectedAtZero]
  have hd : DirectedEdge.mk'
      ⟨e₀.src.val,
        Nat.lt_of_lt_of_le e₀.src.isLt (zeroComponentMax (zeroComponentOfSigma hN s)).isLt⟩
      ⟨e₀.dst.val,
        Nat.lt_of_lt_of_le e₀.dst.isLt (zeroComponentMax (zeroComponentOfSigma hN s)).isLt⟩
      (Fin.lt_def.mpr (Fin.lt_def.mp e₀.src_lt_dst)) =
      DirectedEdge.mk' ⟨i, Nat.lt_of_lt_of_le (Nat.lt_trans hi hj₂) s.1.isLt⟩
        ⟨j, Nat.lt_of_lt_of_le hj₂ s.1.isLt⟩ (Fin.lt_def.mpr hi) :=
    DirectedEdge.ext (by simp only [e₀, DirectedEdge.src_mk'])
      (by simp only [e₀, DirectedEdge.dst_mk'])
  rw [hd, hval, DCGraph.mem_zeroComponent_snd, DCGraph.reachable_zero_iff_le_firstFixedRightEnd,
    firstFixedRightEnd_extendConnectedAtZero hN s.1 s.2.property, mem_edges_extendConnectedAtZero]
  constructor
  · rintro ⟨⟨h, hm⟩, _⟩
    suffices heq : DirectedEdge.mk'
        ⟨(DirectedEdge.mk' ⟨i, Nat.lt_of_lt_of_le (Nat.lt_trans hi hj₂) s.1.isLt⟩
            ⟨j, Nat.lt_of_lt_of_le hj₂ s.1.isLt⟩ (Fin.lt_def.mpr hi)).src.val, _⟩
        ⟨(DirectedEdge.mk' ⟨i, Nat.lt_of_lt_of_le (Nat.lt_trans hi hj₂) s.1.isLt⟩
            ⟨j, Nat.lt_of_lt_of_le hj₂ s.1.isLt⟩ (Fin.lt_def.mpr hi)).dst.val, h⟩ _ =
        DirectedEdge.mk' ⟨i, Nat.lt_trans hi hj₂⟩ ⟨j, hj₂⟩ (Fin.lt_def.mpr hi) by
      rwa [← heq]
    exact DirectedEdge.ext (by simp only [DirectedEdge.src_mk'])
      (by simp only [DirectedEdge.dst_mk'])
  · intro hm
    have hj' : (DirectedEdge.mk' ⟨i, Nat.lt_of_lt_of_le (Nat.lt_trans hi hj₂) s.1.isLt⟩
        ⟨j, Nat.lt_of_lt_of_le hj₂ s.1.isLt⟩ (Fin.lt_def.mpr hi)).dst.val < s.1.val + 1 := by
      rw [DirectedEdge.dst_mk']; exact hj₂
    refine ⟨⟨hj', ?_⟩, ?_⟩
    · suffices heq : DirectedEdge.mk'
          ⟨(DirectedEdge.mk' ⟨i, Nat.lt_of_lt_of_le (Nat.lt_trans hi hj₂) s.1.isLt⟩
              ⟨j, Nat.lt_of_lt_of_le hj₂ s.1.isLt⟩ (Fin.lt_def.mpr hi)).src.val, _⟩
          ⟨(DirectedEdge.mk' ⟨i, Nat.lt_of_lt_of_le (Nat.lt_trans hi hj₂) s.1.isLt⟩
              ⟨j, Nat.lt_of_lt_of_le hj₂ s.1.isLt⟩ (Fin.lt_def.mpr hi)).dst.val, hj'⟩ _ =
          DirectedEdge.mk' ⟨i, Nat.lt_trans hi hj₂⟩ ⟨j, hj₂⟩ (Fin.lt_def.mpr hi) by
        rwa [heq]
      exact DirectedEdge.ext (by simp only [DirectedEdge.src_mk'])
        (by simp only [DirectedEdge.dst_mk'])
    · rw [DirectedEdge.src_mk', Fin.le_def]; dsimp; omega

/-- Bijection between the set `zeroComponents N hN` of connected components of vertex `0` across
`DCGraph N` (`0 < N`) and `Σ k : Fin N, { G₀ : DCGraph (k.val + 1) // G₀.IsConnected }`. -/
def zeroComponentsEquivSigmaConnected {N : ℕ} (hN : 0 < N) :
    zeroComponents N hN ≃ Σ k : Fin N, { G₀ : DCGraph (k.val + 1) // G₀.IsConnected } where
  toFun C := ⟨zeroComponentMax C, extractConnectedAtZero C⟩
  invFun := zeroComponentOfSigma hN
  left_inv C := by
    rcases exists_zeroComponent_eq C with ⟨G, hG⟩
    have hk_eq := zeroComponentMax_eq_firstFixedRightEnd C hG
    have hconn := (extractConnectedAtZero C).property
    ext1
    change ((extendConnectedAtZero (zeroComponentMax C)
      (extractConnectedAtZero C).val).zeroComponent hN) = C.val
    refine Prod.ext ?_ ?_
    · rw [zeroComponent_fst_eq_filter_le,
        firstFixedRightEnd_extendConnectedAtZero hN (zeroComponentMax C) hconn, ← hG,
        zeroComponent_fst_eq_filter_le, hk_eq]
    · ext e
      rw [DCGraph.mem_zeroComponent_snd, DCGraph.reachable_zero_iff_le_firstFixedRightEnd,
        firstFixedRightEnd_extendConnectedAtZero hN (zeroComponentMax C) hconn,
        mem_edges_extendConnectedAtZero, ← hG, G.mem_zeroComponent_snd hN,
        G.reachable_zero_iff_le_firstFixedRightEnd hN, ← hk_eq]
      constructor
      · rintro ⟨⟨_, hm⟩, hsrc⟩
        rw [mem_edges_extractConnectedAtZero] at hm
        simp only [DirectedEdge.src_mk', DirectedEdge.dst_mk', mk'_eta_val e, ← hG,
          G.mem_zeroComponent_snd hN] at hm
        exact ⟨hm.1, hsrc⟩
      · rintro ⟨heG, hsrc⟩
        have hdst_le : e.dst ≤ zeroComponentMax C :=
          (DCGraph.mem_edges_iff_le_rightEnd.mp heG).trans
            (hk_eq ▸ (G.rightEnd_mono (hk_eq ▸ hsrc)).trans_eq
              (G.rightEnd_firstFixedRightEnd hN))
        have hdst : e.dst.val < (zeroComponentMax C).val + 1 :=
          Nat.lt_succ_of_le (Fin.le_def.mp hdst_le)
        refine ⟨⟨hdst, ?_⟩, hsrc⟩
        rw [mem_edges_extractConnectedAtZero]
        simp only [DirectedEdge.src_mk', DirectedEdge.dst_mk', mk'_eta_val e, ← hG,
          G.mem_zeroComponent_snd hN, G.reachable_zero_iff_le_firstFixedRightEnd hN, ← hk_eq]
        exact ⟨heG, hsrc⟩
  right_inv := zeroComponentOfSigma_right_inv hN

/-- For `0 < N`, the number of distinct connected components of vertex `0` across all
`G : DCGraph N` equals `∑ k ∈ Finset.range N, catalan k` ($C_0 + \dots + C_{N - 1}$). -/
theorem card_zeroComponents {N : ℕ} (hN : 0 < N) :
    (zeroComponents N hN).card = ∑ k ∈ Finset.range N, catalan k := by
  rw [← Fintype.card_coe, Fintype.card_congr (zeroComponentsEquivSigmaConnected hN),
    Fintype.card_sigma]
  simp only [card_connectedDCGraph]
  exact Fin.sum_univ_eq_sum_range catalan N

end ConnectedCatalan

end Papers.arxiv_2504_00301

end
