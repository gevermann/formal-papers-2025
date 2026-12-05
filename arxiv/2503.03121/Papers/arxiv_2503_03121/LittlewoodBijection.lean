module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyunsoo Cho, Eunmi Kim, Ae Ja Yee, "The
   Littlewood decomposition via colored Frobenius partitions", arXiv:2503.03121,
   https://arxiv.org/abs/2503.03121, DOI: https://doi.org/10.1007/s11139-025-01186-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.Abacus
public import Papers.arxiv_2503_03121.ColoredFrobenius
public import Papers.arxiv_2503_03121.FrobeniusCore
public import Papers.arxiv_2503_03121.WrightMap

import Mathlib.Tactic.Linarith

/-!
# The Littlewood Decomposition via Colored Frobenius Partitions

Formalizes the Frobenius-partition construction of the Littlewood bijection
$\varphi : \mathcal{P} \to \mathcal{C}_t \times \mathcal{P}^t$ from Cho, Kim, and Yee,
*The Littlewood decomposition via colored Frobenius partitions* (`arXiv:2503.03121`, Section 1
Theorem `\ref{main2}` and Section 3.1), its weight identity, its exact comparison with
`YoungDiagram.pCoreQuotientEquiv`, and the worked example $t = 3$, $\lambda = (8, 7, 7, 4, 4, 2)$.
All declarations live in `namespace Papers.arxiv_2503_03121`.

## Main declarations

- `characteristicVector`, `sum_characteristicVector_eq_zero`, `characteristicVector_bot`,
  `characteristicVector_transpose`.
- `coreColorSlice`, `sum_coreColorSlice_card_eq`, `coreOfCharge`, `youngColorSlice_coreOfCharge`,
  `characteristicVector_coreOfCharge`, `coreOfCharge_isCore`,
  `coreOfCharge_characteristicVector_eq_self`, `coreEquivZeroSumVec`.
- `two_mul_card_coreOfCharge_int`, `card_coreOfCharge_int`, `two_mul_card_coreOfCharge_sq_int`,
  `two_mul_card_coreOfCharge_shifted_int`.
- `littlewoodCore`, `littlewoodQuotient`, `littlewoodCore_isCore`,
  `characteristicVector_littlewoodCore`, `littlewoodCore_of_isCore`,
  `littlewoodQuotient_of_isCore`, `littlewoodEquiv`, `littlewoodEquiv_apply`,
  `littlewoodEquiv_symm_apply`, `youngColorSlice_littlewoodEquiv_symm`,
  `card_eq_card_littlewoodCore_add_mul_sum_littlewoodQuotient`, `partitionLittlewoodEquiv`,
  `partitionLittlewoodEquiv_weight`.
- `abacusRunner_zero_eq_shiftedBetaSet_littlewoodQuotient`,
  `abacusRunner_succ_eq_shiftedBetaSet_littlewoodQuotient`,
  `littlewoodCore_eq_pCoreQuotientEquiv_fst`, `littlewoodQuotient_eq_pCoreQuotientEquiv_snd`.
- `exampleDiagram877442_characteristicVector`, `exampleDiagram877442_littlewoodCore_rowLens`,
  `exampleDiagram877442_littlewoodQuotient_zero_rowLens`,
  `exampleDiagram877442_littlewoodQuotient_one_rowLens`,
  `exampleDiagram877442_littlewoodQuotient_two_rowLens`.

## Source correspondence

Source file:
`Littlewood_decomposition_via_colored_Frobenius_partitions_re.tex`
(`arXiv:2503.03121`): Section 1 Theorem `\ref{main2}` (lines 162–168), Section 3
`\eqref{new-bijection1}`/`\eqref{char}`/`\eqref{bijection2}` (lines 431–446), and Section 3.1
bijection $\varphi$, weight identity `\eqref{weight}`, and example (lines 449–522).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Finset

namespace Papers.arxiv_2503_03121

/-! ### Characteristic vector $c(\lambda) = (w_0, \dots, w_{t-1})$ -/

/-- The characteristic vector $c(\mu) = (w_0, \dots, w_{t-1})$ of a Young diagram `μ` for `0 < t`,
where $w_j = u_j - v_j$ is the charge of the color-$j$ slice `youngColorSlice ht μ j`. -/
def characteristicVector {t : ℕ} (ht : 0 < t) (μ : YoungDiagram) : Fin t → ℤ :=
  fun j ↦ arrayCharge (youngColorSlice ht μ j).1 (youngColorSlice ht μ j).2

/-- Definitional formula for `characteristicVector`. -/
theorem characteristicVector_def {t : ℕ} (ht : 0 < t) (μ : YoungDiagram) (j : Fin t) :
    characteristicVector ht μ j =
      arrayCharge (youngColorSlice ht μ j).1 (youngColorSlice ht μ j).2 := rfl

/-- The entries of `characteristicVector ht μ` sum to `0`. -/
@[simp, grind =]
theorem sum_characteristicVector_eq_zero {t : ℕ} (ht : 0 < t) (μ : YoungDiagram) :
    ∑ j : Fin t, characteristicVector ht μ j = 0 := by
  simp_rw [characteristicVector_def, arrayCharge_def]
  exact sum_youngColorSlice_charge_eq_zero ht μ

/-- The characteristic vector of the empty diagram `⊥` is `0`. -/
@[simp, grind =]
theorem characteristicVector_bot {t : ℕ} (ht : 0 < t) : characteristicVector ht ⊥ = 0 := by
  funext j; simp [characteristicVector_def]

/-- Transposing a Young diagram negates and reverses its characteristic vector:
`characteristicVector ht μ.transpose j = -characteristicVector ht μ j.rev`. -/
@[simp, grind =]
theorem characteristicVector_transpose {t : ℕ} (ht : 0 < t) (μ : YoungDiagram) (j : Fin t) :
    characteristicVector ht μ.transpose j = -characteristicVector ht μ j.rev := by
  rw [characteristicVector_def, characteristicVector_def, youngColorSlice_transpose_fst,
    youngColorSlice_transpose_snd, arrayCharge_swap]

/-! ### Core reconstruction from a balanced charge vector -/

/-- The canonical $t$-core color-$j$ slice attached to a charge vector `w : Fin t → ℤ`:
`(Finset.range (w j).toNat, ∅)` if `0 ≤ w j`, and `(∅, Finset.range (-w j).toNat)` otherwise. -/
def coreColorSlice {t : ℕ} (w : Fin t → ℤ) (j : Fin t) : Finset ℕ × Finset ℕ :=
  if 0 ≤ w j then (Finset.range (w j).toNat, ∅) else (∅, Finset.range (-w j).toNat)

/-- Definitional formula for `coreColorSlice`. -/
theorem coreColorSlice_def {t : ℕ} (w : Fin t → ℤ) (j : Fin t) :
    coreColorSlice w j =
      if 0 ≤ w j then (Finset.range (w j).toNat, ∅) else (∅, Finset.range (-w j).toNat) := rfl

/-- The charge of `coreColorSlice w j` equals `w j`. -/
@[simp, grind =]
theorem arrayCharge_coreColorSlice {t : ℕ} (w : Fin t → ℤ) (j : Fin t) :
    arrayCharge (coreColorSlice w j).1 (coreColorSlice w j).2 = w j := by
  rw [coreColorSlice_def, arrayCharge_def]
  split_ifs with hw
  · simp [Int.toNat_of_nonneg hw]
  · simp only [Finset.card_empty, Nat.cast_zero, Finset.card_range, zero_sub]; omega

/-- Applying `wrightPartition` to `coreColorSlice w j` yields the empty diagram `⊥`. -/
@[simp, grind =]
theorem wrightPartition_coreColorSlice {t : ℕ} (w : Fin t → ℤ) (j : Fin t) :
    wrightPartition (coreColorSlice w j).1 (coreColorSlice w j).2 = ⊥ := by
  rw [wrightPartition_eq_bot_iff, arrayCharge_coreColorSlice, coreColorSlice_def]
  split_ifs with hw <;> exact ⟨rfl, rfl⟩

/-- When `∑ j, w j = 0`, the top and bottom cardinalities of `coreColorSlice w` have equal
sums. -/
theorem sum_coreColorSlice_card_eq {t : ℕ} {w : Fin t → ℤ} (hw : ∑ j : Fin t, w j = 0) :
    ∑ j : Fin t, (coreColorSlice w j).1.card = ∑ j : Fin t, (coreColorSlice w j).2.card := by
  have hint :
      (∑ j : Fin t, ((coreColorSlice w j).1.card : ℤ)) -
        (∑ j : Fin t, ((coreColorSlice w j).2.card : ℤ)) = 0 := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.sum_congr rfl fun j _ ↦ arrayCharge_coreColorSlice w j).trans hw
  exact Nat.cast_injective (R := ℤ) (by push_cast; omega)

/-- The $t$-core Young diagram reconstructed from a zero-sum charge vector `w : Fin t → ℤ`. -/
def coreOfCharge {t : ℕ} (ht : 0 < t) (w : Fin t → ℤ) (hw : ∑ j : Fin t, w j = 0) :
    YoungDiagram :=
  (youngColorSlicesEquiv ht).symm ⟨coreColorSlice w, sum_coreColorSlice_card_eq hw⟩

/-- Definitional formula for `coreOfCharge`. -/
theorem coreOfCharge_def {t : ℕ} (ht : 0 < t) (w : Fin t → ℤ) (hw : ∑ j : Fin t, w j = 0) :
    coreOfCharge ht w hw =
      (youngColorSlicesEquiv ht).symm ⟨coreColorSlice w, sum_coreColorSlice_card_eq hw⟩ := rfl

private theorem youngColorSlice_of_symm_apply {t : ℕ} (ht : 0 < t)
    (S : Fin t → Finset ℕ × Finset ℕ)
    (hbal : ∑ j : Fin t, (S j).1.card = ∑ j : Fin t, (S j).2.card) (j : Fin t) :
    youngColorSlice ht ((youngColorSlicesEquiv ht).symm ⟨S, hbal⟩) j = S j := by
  have h := congrFun
    (congrArg Subtype.val ((youngColorSlicesEquiv ht).apply_symm_apply ⟨S, hbal⟩)) j
  rwa [youngColorSlicesEquiv_apply] at h

/-- The color-$j$ slice of `coreOfCharge ht w hw` is `coreColorSlice w j`. -/
@[simp, grind =]
theorem youngColorSlice_coreOfCharge {t : ℕ} (ht : 0 < t) (w : Fin t → ℤ)
    (hw : ∑ j : Fin t, w j = 0) (j : Fin t) :
    youngColorSlice ht (coreOfCharge ht w hw) j = coreColorSlice w j :=
  youngColorSlice_of_symm_apply ht (coreColorSlice w) (sum_coreColorSlice_card_eq hw) j

/-- The characteristic vector of `coreOfCharge ht w hw` is `w`. -/
@[simp, grind =]
theorem characteristicVector_coreOfCharge {t : ℕ} (ht : 0 < t) (w : Fin t → ℤ)
    (hw : ∑ j : Fin t, w j = 0) :
    characteristicVector ht (coreOfCharge ht w hw) = w := by
  funext j
  rw [characteristicVector_def, youngColorSlice_coreOfCharge, arrayCharge_coreColorSlice]

/-- Every diagram `coreOfCharge ht w hw` is a $t$-core, proved directly via Kolitsch's
$t$-colored Frobenius characterization `isCore_iff_kolitschMap`. -/
theorem coreOfCharge_isCore {t : ℕ} (ht : 0 < t) (w : Fin t → ℤ) (hw : ∑ j : Fin t, w j = 0) :
    (coreOfCharge ht w hw).IsCore t := by
  rw [isCore_iff_kolitschMap ht]
  have htop : ∀ x : ColoredNat t,
      x ∈ (kolitschMap ht (coreOfCharge ht w hw)).top ↔ x.val ∈ (coreColorSlice w x.color).1 :=
    fun x ↦ by
      rw [← mem_colorTopSlice_iff, ← ColoredFrobeniusPartition.colorSlice_fst,
        ← youngColorSlice_def, youngColorSlice_coreOfCharge]
  have hbot : ∀ y : ColoredNat t,
      y ∈ (kolitschMap ht (coreOfCharge ht w hw)).bot ↔ y.val ∈ (coreColorSlice w y.color).2 :=
    fun y ↦ by
      rw [← mem_colorBotSlice_iff, ← ColoredFrobeniusPartition.colorSlice_snd,
        ← youngColorSlice_def, youngColorSlice_coreOfCharge]
  refine ⟨fun x hx y hy hcol ↦ ?_, fun x hx q' hlt ↦ ?_, fun y hy q' hlt ↦ ?_⟩
  · rw [htop] at hx; rw [hbot, ← hcol] at hy; rw [coreColorSlice_def] at hx hy
    split_ifs at hx hy <;> simp at hx hy
  · rw [htop] at hx ⊢; dsimp only; rw [coreColorSlice_def] at hx ⊢
    split_ifs at hx ⊢
    · exact Finset.mem_range.mpr (lt_trans hlt (Finset.mem_range.mp hx))
    · simp at hx
  · rw [hbot] at hy ⊢; dsimp only; rw [coreColorSlice_def] at hy ⊢
    split_ifs at hy ⊢
    · simp at hy
    · exact Finset.mem_range.mpr (lt_trans hlt (Finset.mem_range.mp hy))

private theorem finset_eq_range_of_downward_closed {S : Finset ℕ}
    (hdown : ∀ a ∈ S, ∀ b < a, b ∈ S) : S = Finset.range S.card := by
  refine Finset.eq_of_subset_of_card_le (fun a ha ↦ Finset.mem_range.mpr ?_) (by simp)
  have hsub : Finset.range (a + 1) ⊆ S := fun b hb ↦ by
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)) with hlt | rfl
    · exact hdown a ha b hlt
    · exact ha
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard; omega

/-- Every $t$-core Young diagram `μ` is recovered by `coreOfCharge` from its own characteristic
vector `characteristicVector ht μ`. -/
theorem coreOfCharge_characteristicVector_eq_self {t : ℕ} (ht : 0 < t) {μ : YoungDiagram}
    (hcore : μ.IsCore t) :
    coreOfCharge ht (characteristicVector ht μ) (sum_characteristicVector_eq_zero ht μ) = μ := by
  obtain ⟨hdisj, htop_down, hbot_down⟩ := (isCore_iff_kolitschMap ht μ).mp hcore
  apply (youngColorSlicesEquiv ht).injective; apply Subtype.ext; funext j
  rw [youngColorSlicesEquiv_apply, youngColorSlicesEquiv_apply, youngColorSlice_coreOfCharge,
    coreColorSlice_def, characteristicVector_def, arrayCharge_def]
  set A := (youngColorSlice ht μ j).1
  set B := (youngColorSlice ht μ j).2
  have hA_mem : ∀ a, a ∈ A ↔ ColoredNat.mk a j ∈ (kolitschMap ht μ).top :=
    fun a ↦ by simp [A, youngColorSlice_def]
  have hB_mem : ∀ b, b ∈ B ↔ ColoredNat.mk b j ∈ (kolitschMap ht μ).bot :=
    fun b ↦ by simp [B, youngColorSlice_def]
  have hA_down : ∀ a ∈ A, ∀ b < a, b ∈ A := fun a ha b hlt ↦
    (hA_mem b).mpr (htop_down ⟨a, j⟩ ((hA_mem a).mp ha) b hlt)
  have hB_down : ∀ a ∈ B, ∀ b < a, b ∈ B := fun a ha b hlt ↦
    (hB_mem b).mpr (hbot_down ⟨a, j⟩ ((hB_mem a).mp ha) b hlt)
  have hAB_empty : A = ∅ ∨ B = ∅ := by
    by_contra hnot; push Not at hnot
    obtain ⟨a, ha⟩ := hnot.1; obtain ⟨b, hb⟩ := hnot.2
    exact hdisj ⟨a, j⟩ ((hA_mem a).mp ha) ⟨b, j⟩ ((hB_mem b).mp hb) rfl
  rcases hAB_empty with hA | hB
  · by_cases hB0 : B = ∅
    · change (if (0 : ℤ) ≤ (A.card : ℤ) - (B.card : ℤ) then _ else _) = (A, B); simp [hA, hB0]
    · have hBpos : 0 < B.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hB0)
      have hneg : ¬ (0 : ℤ) ≤ (A.card : ℤ) - (B.card : ℤ) := by rw [hA, Finset.card_empty]; omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hneg]
      have htoNat : (-((A.card : ℤ) - (B.card : ℤ))).toNat = B.card := by
        rw [hA, Finset.card_empty]; omega
      exact Prod.ext hA.symm (by rw [htoNat, ← finset_eq_range_of_downward_closed hB_down])
  · have hnonneg : (0 : ℤ) ≤ (A.card : ℤ) - (B.card : ℤ) := by rw [hB, Finset.card_empty]; omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hnonneg h]
    have htoNat : ((A.card : ℤ) - (B.card : ℤ)).toNat = A.card := by
      rw [hB, Finset.card_empty]; omega
    exact Prod.ext (by rw [htoNat, ← finset_eq_range_of_downward_closed hA_down]) hB.symm

/-- Bijection between $t$-core Young diagrams and zero-sum integer vectors `w : Fin t → ℤ`. -/
def coreEquivZeroSumVec {t : ℕ} (ht : 0 < t) :
    {ν : YoungDiagram // ν.IsCore t} ≃ {w : Fin t → ℤ // ∑ j : Fin t, w j = 0} where
  toFun ν := ⟨characteristicVector ht ν.1, sum_characteristicVector_eq_zero ht ν.1⟩
  invFun w := ⟨coreOfCharge ht w.1 w.2, coreOfCharge_isCore ht w.1 w.2⟩
  left_inv ν := Subtype.ext (coreOfCharge_characteristicVector_eq_self ht ν.2)
  right_inv w := Subtype.ext (characteristicVector_coreOfCharge ht w.1 w.2)

/-- Forward evaluation of `coreEquivZeroSumVec`. -/
@[simp, grind =]
theorem coreEquivZeroSumVec_apply {t : ℕ} (ht : 0 < t) (ν : {ν : YoungDiagram // ν.IsCore t}) :
    (coreEquivZeroSumVec ht ν : Fin t → ℤ) = characteristicVector ht ν.1 := rfl

/-- Inverse evaluation of `coreEquivZeroSumVec`. -/
@[simp, grind =]
theorem coreEquivZeroSumVec_symm_apply {t : ℕ} (ht : 0 < t)
    (w : {w : Fin t → ℤ // ∑ j : Fin t, w j = 0}) :
    ((coreEquivZeroSumVec ht).symm w : YoungDiagram) = coreOfCharge ht w.1 w.2 := rfl

/-! ### Exact size formulas for $t$-cores -/

private theorem two_mul_sum_range_int (n : ℕ) :
    2 * (∑ a ∈ Finset.range n, (a : ℤ)) = (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ]; ring

/-- Doubled integer cell count of `coreOfCharge ht w hw`:
`2 * |coreOfCharge ht w hw| = ∑ j, (t * w_j * (w_j - 1) + 2 * j * w_j)`. -/
theorem two_mul_card_coreOfCharge_int {t : ℕ} (ht : 0 < t) (w : Fin t → ℤ)
    (hw : ∑ j : Fin t, w j = 0) :
    2 * ((coreOfCharge ht w hw).card : ℤ) =
      ∑ j : Fin t, ((t : ℤ) * (w j * (w j - 1)) + 2 * (j.val : ℤ) * w j) := by
  rw [card_eq_sum_youngColorSlice_int ht, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [youngColorSlice_coreOfCharge, coreColorSlice_def]
  split_ifs with hwj
  · have hcast : ((w j).toNat : ℤ) = w j := Int.toNat_of_nonneg hwj
    have hsum := two_mul_sum_range_int (w j).toNat; rw [hcast] at hsum
    simp only [Finset.sum_empty, Finset.card_range, Finset.card_empty, Nat.cast_zero, sub_zero,
      mul_zero, add_zero, hcast]
    have : 2 * ((t : ℤ) * ∑ x ∈ Finset.range (w j).toNat, (x : ℤ) + (j.val : ℤ) * w j) =
        (t : ℤ) * (2 * ∑ x ∈ Finset.range (w j).toNat, (x : ℤ)) + 2 * (j.val : ℤ) * w j := by ring
    rw [this, hsum]
  · have hcast : ((-w j).toNat : ℤ) = -w j := Int.toNat_of_nonneg (by omega)
    have hsum := two_mul_sum_range_int (-w j).toNat; rw [hcast] at hsum
    simp only [Finset.sum_empty, Finset.card_empty, Finset.card_range, Nat.cast_zero, zero_sub,
      mul_zero, zero_add, hcast]
    have h1 : 2 * ((t : ℤ) * ∑ x ∈ Finset.range (-w j).toNat, (x : ℤ) + (j.val : ℤ) * -(-w j) +
        (t : ℤ) * -w j) = (t : ℤ) * (2 * ∑ x ∈ Finset.range (-w j).toNat, (x : ℤ)) +
          2 * (j.val : ℤ) * w j - 2 * (t : ℤ) * w j := by ring
    rw [h1, hsum]; ring

/-- Exact integer cell count of `coreOfCharge ht w hw` matching the Section 3.1 formula:
`|coreOfCharge ht w hw| = ∑ j, (t * (w_j * (w_j - 1) / 2) + j * w_j)`. -/
theorem card_coreOfCharge_int {t : ℕ} (ht : 0 < t) (w : Fin t → ℤ) (hw : ∑ j : Fin t, w j = 0) :
    ((coreOfCharge ht w hw).card : ℤ) =
      ∑ j : Fin t, ((t : ℤ) * (w j * (w j - 1) / 2) + (j.val : ℤ) * w j) := by
  have h2 := two_mul_card_coreOfCharge_int ht w hw
  have hmul :
      2 * (∑ j : Fin t, ((t : ℤ) * (w j * (w j - 1) / 2) + (j.val : ℤ) * w j)) =
        ∑ j : Fin t, ((t : ℤ) * (w j * (w j - 1)) + 2 * (j.val : ℤ) * w j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heven : 2 * (w j * (w j - 1) / 2) = w j * (w j - 1) := by
      rcases Int.even_or_odd (w j) with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [hk, show (k + k) * (k + k - 1) = 2 * (k * (k + k - 1)) by ring,
          Int.mul_ediv_cancel_left _ (by decide)]
      · rw [hk, show (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((2 * k + 1) * k) by ring,
          Int.mul_ediv_cancel_left _ (by decide)]
    have h1 : 2 * ((t : ℤ) * (w j * (w j - 1) / 2) + (j.val : ℤ) * w j) =
        (t : ℤ) * (2 * (w j * (w j - 1) / 2)) + 2 * (j.val : ℤ) * w j := by ring
    rw [h1, heven]
  linarith

/-- Garvan–Kim–Stanton quadratic form for the size of a $t$-core:
`2 * |coreOfCharge ht w hw| = t * ∑ j, (w j)^2 + 2 * ∑ j, j * w j`. -/
theorem two_mul_card_coreOfCharge_sq_int {t : ℕ} (ht : 0 < t) (w : Fin t → ℤ)
    (hw : ∑ j : Fin t, w j = 0) :
    2 * ((coreOfCharge ht w hw).card : ℤ) =
      (t : ℤ) * (∑ j : Fin t, (w j) ^ 2) + 2 * ∑ j : Fin t, (j.val : ℤ) * w j := by
  rw [two_mul_card_coreOfCharge_int ht w hw, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : ∑ j : Fin t, w j * (w j - 1) = ∑ j : Fin t, (w j) ^ 2 := by
    have hsub : ∑ j : Fin t, w j * (w j - 1) = (∑ j : Fin t, (w j) ^ 2) - ∑ j : Fin t, w j := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsub, hw, sub_zero]
  rw [h1]; congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Shifted-index form ($m_{j+1} = w_j$) of the $t$-core size formula:
`2 * |coreOfCharge ht w hw| = t * ∑ j, w j * (w j - 1) + 2 * ∑ j, (j + 1) * w j`. -/
theorem two_mul_card_coreOfCharge_shifted_int {t : ℕ} (ht : 0 < t) (w : Fin t → ℤ)
    (hw : ∑ j : Fin t, w j = 0) :
    2 * ((coreOfCharge ht w hw).card : ℤ) =
      (t : ℤ) * (∑ j : Fin t, w j * (w j - 1)) +
        2 * ∑ j : Fin t, ((j.val : ℤ) + 1) * w j := by
  rw [two_mul_card_coreOfCharge_int ht w hw, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hshift : ∑ j : Fin t, ((j.val : ℤ) + 1) * w j = ∑ j : Fin t, (j.val : ℤ) * w j := by
    have hsplit : ∑ j : Fin t, ((j.val : ℤ) + 1) * w j =
        (∑ j : Fin t, (j.val : ℤ) * w j) + ∑ j : Fin t, w j := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, hw, add_zero]
  rw [hshift]; congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-! ### The Littlewood bijection $\varphi$ -/

/-- The $t$-core $\mu^{(t)}$ constructed by the colored Frobenius Littlewood map. -/
def littlewoodCore {t : ℕ} (ht : 0 < t) (μ : YoungDiagram) : YoungDiagram :=
  coreOfCharge ht (characteristicVector ht μ) (sum_characteristicVector_eq_zero ht μ)

/-- Definitional formula for `littlewoodCore`. -/
theorem littlewoodCore_def {t : ℕ} (ht : 0 < t) (μ : YoungDiagram) :
    littlewoodCore ht μ =
      coreOfCharge ht (characteristicVector ht μ) (sum_characteristicVector_eq_zero ht μ) := rfl

/-- The $j$-th $t$-quotient component $\mu_{(j)}$ constructed by applying Wright's map to the
color-$j$ slice of `μ`. -/
def littlewoodQuotient {t : ℕ} (ht : 0 < t) (μ : YoungDiagram) (j : Fin t) : YoungDiagram :=
  wrightPartition (youngColorSlice ht μ j).1 (youngColorSlice ht μ j).2

/-- Definitional formula for `littlewoodQuotient`. -/
theorem littlewoodQuotient_def {t : ℕ} (ht : 0 < t) (μ : YoungDiagram) (j : Fin t) :
    littlewoodQuotient ht μ j =
      wrightPartition (youngColorSlice ht μ j).1 (youngColorSlice ht μ j).2 := rfl

/-- `littlewoodCore ht μ` is a $t$-core Young diagram. -/
theorem littlewoodCore_isCore {t : ℕ} (ht : 0 < t) (μ : YoungDiagram) :
    (littlewoodCore ht μ).IsCore t :=
  coreOfCharge_isCore ht (characteristicVector ht μ) (sum_characteristicVector_eq_zero ht μ)

/-- `littlewoodCore` preserves the characteristic vector. -/
@[simp, grind =]
theorem characteristicVector_littlewoodCore {t : ℕ} (ht : 0 < t) (μ : YoungDiagram) :
    characteristicVector ht (littlewoodCore ht μ) = characteristicVector ht μ :=
  characteristicVector_coreOfCharge ht (characteristicVector ht μ)
    (sum_characteristicVector_eq_zero ht μ)

/-- If `μ` is already a $t$-core, then `littlewoodCore ht μ = μ`. -/
@[grind =]
theorem littlewoodCore_of_isCore {t : ℕ} (ht : 0 < t) {μ : YoungDiagram} (hcore : μ.IsCore t) :
    littlewoodCore ht μ = μ :=
  coreOfCharge_characteristicVector_eq_self ht hcore

/-- If `μ` is already a $t$-core, then every $t$-quotient component `littlewoodQuotient ht μ j`
equals `⊥`. -/
@[grind =]
theorem littlewoodQuotient_of_isCore {t : ℕ} (ht : 0 < t) {μ : YoungDiagram} (hcore : μ.IsCore t)
    (j : Fin t) :
    littlewoodQuotient ht μ j = ⊥ := by
  have hslice : youngColorSlice ht μ j = coreColorSlice (characteristicVector ht μ) j := by
    conv_lhs => rw [← coreOfCharge_characteristicVector_eq_self ht hcore]
    exact youngColorSlice_coreOfCharge ht _ _ j
  rw [littlewoodQuotient_def, hslice, wrightPartition_coreColorSlice]

/-- On the empty diagram `⊥`, `littlewoodCore` equals `⊥`. -/
@[simp, grind =]
theorem littlewoodCore_bot {t : ℕ} (ht : 0 < t) : littlewoodCore ht ⊥ = ⊥ :=
  littlewoodCore_of_isCore ht (YoungDiagram.isCore_bot t)

/-- On the empty diagram `⊥`, every `littlewoodQuotient` component equals `⊥`. -/
@[simp, grind =]
theorem littlewoodQuotient_bot {t : ℕ} (ht : 0 < t) (j : Fin t) :
    littlewoodQuotient ht ⊥ j = ⊥ :=
  littlewoodQuotient_of_isCore ht (YoungDiagram.isCore_bot t) j

/-- The color slices reconstructed from `(characteristicVector ht ν.1 j, q j)` via
`wrightEquiv.symm` have balanced total top and bottom cardinalities. -/
theorem sum_wrightEquiv_symm_card_eq {t : ℕ} (ht : 0 < t)
    (ν : {ν : YoungDiagram // ν.IsCore t}) (q : Fin t → YoungDiagram) :
    ∑ j : Fin t, (wrightEquiv.symm (characteristicVector ht ν.1 j, q j)).1.card =
      ∑ j : Fin t, (wrightEquiv.symm (characteristicVector ht ν.1 j, q j)).2.card := by
  have hint :
      (∑ j : Fin t, ((wrightEquiv.symm (characteristicVector ht ν.1 j, q j)).1.card : ℤ)) -
        (∑ j : Fin t, ((wrightEquiv.symm (characteristicVector ht ν.1 j, q j)).2.card : ℤ)) = 0 :=
    by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (sum_characteristicVector_eq_zero ht ν.1)
      rw [wrightEquiv_symm_apply, ← arrayCharge_def, arrayCharge_wrightTopOf_wrightBotOf]
  exact Nat.cast_injective (R := ℤ) (by push_cast; omega)

/-- **The Littlewood bijection** $\varphi : \mathcal{P} \simeq \mathcal{C}_t \times \mathcal{P}^t$
constructed via $t$-colored Frobenius partitions and Wright's map. -/
def littlewoodEquiv {t : ℕ} (ht : 0 < t) :
    YoungDiagram ≃ {ν : YoungDiagram // ν.IsCore t} × (Fin t → YoungDiagram) where
  toFun μ := (⟨littlewoodCore ht μ, littlewoodCore_isCore ht μ⟩, littlewoodQuotient ht μ)
  invFun x :=
    (youngColorSlicesEquiv ht).symm
      ⟨fun j ↦ wrightEquiv.symm (characteristicVector ht x.1.1 j, x.2 j),
        sum_wrightEquiv_symm_card_eq ht x.1 x.2⟩
  left_inv μ := by
    apply (youngColorSlicesEquiv ht).injective; apply Subtype.ext; funext j
    rw [youngColorSlicesEquiv_apply, youngColorSlicesEquiv_apply]
    dsimp only
    rw [youngColorSlice_of_symm_apply ht, characteristicVector_littlewoodCore,
      characteristicVector_def, littlewoodQuotient_def]
    exact wrightEquiv.left_inv (youngColorSlice ht μ j)
  right_inv x := by
    rcases x with ⟨ν, q⟩
    let μ' := (youngColorSlicesEquiv ht).symm
      ⟨fun j ↦ wrightEquiv.symm (characteristicVector ht ν.1 j, q j),
        sum_wrightEquiv_symm_card_eq ht ν q⟩
    have hslice : ∀ j : Fin t,
        youngColorSlice ht μ' j = wrightEquiv.symm (characteristicVector ht ν.1 j, q j) :=
      fun j ↦ youngColorSlice_of_symm_apply ht _ _ j
    apply Prod.ext
    · apply Subtype.ext; change littlewoodCore ht μ' = ν.1
      have hvec : characteristicVector ht μ' = characteristicVector ht ν.1 := by
        funext j; rw [characteristicVector_def, hslice j, wrightEquiv_symm_apply,
          arrayCharge_wrightTopOf_wrightBotOf]
      rw [littlewoodCore_def]
      calc
        coreOfCharge ht (characteristicVector ht μ') (sum_characteristicVector_eq_zero ht μ')
            = coreOfCharge ht (characteristicVector ht ν.1)
                (sum_characteristicVector_eq_zero ht ν.1) := by
              apply (youngColorSlicesEquiv ht).injective; apply Subtype.ext; funext j
              rw [youngColorSlicesEquiv_apply, youngColorSlicesEquiv_apply,
                youngColorSlice_coreOfCharge, youngColorSlice_coreOfCharge, hvec]
        _ = ν.1 := coreOfCharge_characteristicVector_eq_self ht ν.2
    · funext j; change littlewoodQuotient ht μ' j = q j
      rw [littlewoodQuotient_def, hslice j, wrightEquiv_symm_apply,
        wrightPartition_wrightTopOf_wrightBotOf]

/-- Forward evaluation of `littlewoodEquiv`. -/
@[simp, grind =]
theorem littlewoodEquiv_apply {t : ℕ} (ht : 0 < t) (μ : YoungDiagram) :
    littlewoodEquiv ht μ =
      (⟨littlewoodCore ht μ, littlewoodCore_isCore ht μ⟩, littlewoodQuotient ht μ) := rfl

/-- Inverse evaluation of `littlewoodEquiv`. -/
theorem littlewoodEquiv_symm_apply {t : ℕ} (ht : 0 < t)
    (x : {ν : YoungDiagram // ν.IsCore t} × (Fin t → YoungDiagram)) :
    (littlewoodEquiv ht).symm x =
      (youngColorSlicesEquiv ht).symm
        ⟨fun j ↦ wrightEquiv.symm (characteristicVector ht x.1.1 j, x.2 j),
          sum_wrightEquiv_symm_card_eq ht x.1 x.2⟩ := rfl

/-- The color-$j$ slice of `(littlewoodEquiv ht).symm x` is
`wrightEquiv.symm (characteristicVector ht x.1.1 j, x.2 j)`. -/
@[simp, grind =]
theorem youngColorSlice_littlewoodEquiv_symm {t : ℕ} (ht : 0 < t)
    (x : {ν : YoungDiagram // ν.IsCore t} × (Fin t → YoungDiagram)) (j : Fin t) :
    youngColorSlice ht ((littlewoodEquiv ht).symm x) j =
      wrightEquiv.symm (characteristicVector ht x.1.1 j, x.2 j) := by
  rw [littlewoodEquiv_symm_apply]
  exact youngColorSlice_of_symm_apply ht _ _ j

/-- **Weight identity for the Littlewood bijection**:
`μ.card = (littlewoodCore ht μ).card + t * ∑ j, (littlewoodQuotient ht μ j).card`. -/
theorem card_eq_card_littlewoodCore_add_mul_sum_littlewoodQuotient {t : ℕ} (ht : 0 < t)
    (μ : YoungDiagram) :
    μ.card = (littlewoodCore ht μ).card + t * ∑ j : Fin t, (littlewoodQuotient ht μ j).card := by
  have h2μ : 2 * (μ.card : ℤ) =
      2 * ((littlewoodCore ht μ).card : ℤ) +
        (t : ℤ) * ∑ j : Fin t, 2 * ((littlewoodQuotient ht μ j).card : ℤ) := by
    rw [card_eq_sum_youngColorSlice_int ht μ, littlewoodCore_def,
      two_mul_card_coreOfCharge_int ht, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [littlewoodQuotient_def, two_mul_card_wrightPartition_int, characteristicVector_def,
      arrayCharge_def]
    ring
  have hsum :
      (t : ℤ) * ∑ j : Fin t, 2 * ((littlewoodQuotient ht μ j).card : ℤ) =
        2 * ((t : ℤ) * ∑ j : Fin t, ((littlewoodQuotient ht μ j).card : ℤ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hcast :
      2 * (μ.card : ℤ) =
        2 * (((littlewoodCore ht μ).card +
          t * ∑ j : Fin t, (littlewoodQuotient ht μ j).card : ℕ) : ℤ) := by
    rw [h2μ, hsum]; push_cast; ring
  omega

/-- Equivalent `Nat.Partition` packaging of the Littlewood bijection on the sigma type
`Σ n, n.Partition` of all integer partitions. -/
noncomputable def partitionLittlewoodEquiv {t : ℕ} (ht : 0 < t) :
    (Σ n : ℕ, n.Partition) ≃
      {p : Σ n : ℕ, n.Partition // p.2.IsCore t} × (Fin t → Σ n : ℕ, n.Partition) :=
  let e : (Σ n : ℕ, n.Partition) ≃ YoungDiagram :=
    { toFun p := YoungDiagram.ofPartition p.2
      invFun μ := ⟨μ.card, μ.toPartition rfl⟩
      left_inv p := by
        rcases p with ⟨n, p⟩
        refine Sigma.ext (YoungDiagram.card_ofPartition p) ?_
        have hrec : ∀ {m : ℕ} (hm : (YoungDiagram.ofPartition p).card = m),
            HEq ((YoungDiagram.ofPartition p).toPartition rfl)
              ((YoungDiagram.ofPartition p).toPartition hm) := fun hm ↦ by cases hm; rfl
        exact (hrec (YoungDiagram.card_ofPartition p)).trans
          (heq_of_eq YoungDiagram.toPartition_ofPartition)
      right_inv μ := YoungDiagram.ofPartition_toPartition rfl }
  let eCore : {ν : YoungDiagram // ν.IsCore t} ≃ {p : Σ n : ℕ, n.Partition // p.2.IsCore t} :=
    { toFun ν := ⟨e.symm ν.1, by
        change (ν.1.toPartition rfl).IsCore t
        rw [Nat.Partition.isCore_iff, YoungDiagram.ofPartition_toPartition rfl]; exact ν.2⟩
      invFun p := ⟨e p.1, Nat.Partition.isCore_iff.mp p.2⟩
      left_inv ν := Subtype.ext (e.apply_symm_apply ν.1)
      right_inv p := Subtype.ext (e.symm_apply_apply p.1) }
  e.trans
    ((littlewoodEquiv ht).trans (Equiv.prodCongr eCore (Equiv.arrowCongr (Equiv.refl _) e.symm)))

/-- Weight identity for `partitionLittlewoodEquiv`: the size of `p` equals the size of its
$t$-core plus `t` times the sum of the sizes of its $t$-quotient components. -/
theorem partitionLittlewoodEquiv_weight {t : ℕ} (ht : 0 < t) (p : Σ n : ℕ, n.Partition) :
    p.1 = (partitionLittlewoodEquiv ht p).1.1.1 +
      t * ∑ j : Fin t, ((partitionLittlewoodEquiv ht p).2 j).1 := by
  rw [← YoungDiagram.card_ofPartition p.2]
  exact card_eq_card_littlewoodCore_add_mul_sum_littlewoodQuotient ht
    (YoungDiagram.ofPartition p.2)

/-! ### Exact comparison with James–Kerber abacus decomposition -/

private theorem mem_shiftedBetaSet_littlewoodQuotient_iff {t : ℕ} (ht : 0 < t) (μ : YoungDiagram)
    (j : Fin t) (z : ℤ) :
    z ∈ (littlewoodQuotient ht μ j).shiftedBetaSet (characteristicVector ht μ j) ↔
      (t : ℤ) * (z - 1) + ((j.1 + 1 : ℕ) : ℤ) ∈ μ.shiftedBetaSet 0 := by
  rw [littlewoodQuotient_def, characteristicVector_def, mem_shiftedBetaSet_wrightPartition_iff,
    mem_youngColorSlice_fst_iff, mem_youngColorSlice_snd_iff, shiftedBetaSet_zero_eq_frobenius,
    Set.mem_ofPred_eq]
  have ht_pos : (0 : ℤ) < (t : ℤ) := Int.natCast_pos.mpr ht
  have hj_lt : j.1 < t := j.isLt
  have hpos_eq : ∀ (hz : 0 < z),
      t * (z - 1).toNat + j.1 = ((t : ℤ) * (z - 1) + ((j.1 + 1 : ℕ) : ℤ) - 1).toNat :=
    fun hz ↦ Nat.cast_injective (R := ℤ) <| by
      have hz1 : ((z - 1).toNat : ℤ) = z - 1 := Int.toNat_of_nonneg (by omega)
      have hmul : 0 ≤ (t : ℤ) * (z - 1) := mul_nonneg (le_of_lt ht_pos) (by omega)
      have htz : (((t : ℤ) * (z - 1) + ((j.1 + 1 : ℕ) : ℤ) - 1).toNat : ℤ) =
          (t : ℤ) * (z - 1) + (j.1 : ℤ) := by
        have h1 :=
          Int.toNat_of_nonneg (by omega : 0 ≤ (t : ℤ) * (z - 1) + ((j.1 + 1 : ℕ) : ℤ) - 1)
        push_cast at h1 ⊢; omega
      rw [Nat.cast_add, Nat.cast_mul, hz1, htz]
  have hneg_eq : ∀ (hz : z ≤ 0),
      t * (-z).toNat + (t - 1 - j.1) = (-((t : ℤ) * (z - 1) + ((j.1 + 1 : ℕ) : ℤ))).toNat :=
    fun hz ↦ Nat.cast_injective (R := ℤ) <| by
      have hz0 : ((-z).toNat : ℤ) = -z := Int.toNat_of_nonneg (by omega)
      have hmul : (t : ℤ) * (z - 1) ≤ -(t : ℤ) := by nlinarith
      have htz : ((-((t : ℤ) * (z - 1) + ((j.1 + 1 : ℕ) : ℤ))).toNat : ℤ) =
          -((t : ℤ) * (z - 1) + ((j.1 + 1 : ℕ) : ℤ)) := Int.toNat_of_nonneg (by omega)
      have hsub : ((t - 1 - j.1 : ℕ) : ℤ) = (t : ℤ) - 1 - (j.1 : ℤ) := by omega
      rw [Nat.cast_add, Nat.cast_mul, hz0, hsub, htz]; push_cast; ring
  constructor
  · rintro (⟨hz, htop⟩ | ⟨hz, hbot⟩)
    · have hmul : 0 ≤ (t : ℤ) * (z - 1) := mul_nonneg (le_of_lt ht_pos) (by omega)
      exact Or.inl ⟨by omega, hpos_eq hz ▸ htop⟩
    · have hmul : (t : ℤ) * (z - 1) ≤ -(t : ℤ) := by nlinarith
      exact Or.inr ⟨by omega, hneg_eq hz ▸ hbot⟩
  · rintro (⟨hpos, htop⟩ | ⟨hle, hbot⟩)
    · have hz : 0 < z := by
        by_contra hle; have hmul : (t : ℤ) * (z - 1) ≤ -(t : ℤ) := by nlinarith
        omega
      exact Or.inl ⟨hz, (hpos_eq hz).symm ▸ htop⟩
    · have hz : z ≤ 0 := by
        by_contra hgt
        have hmul : 0 ≤ (t : ℤ) * (z - 1) := mul_nonneg (le_of_lt ht_pos) (by omega)
        omega
      exact Or.inr ⟨hz, (hneg_eq hz).symm ▸ hbot⟩

/-- Runner `0` of `μ.abacusRunner t` coincides with the shifted $\beta$-set of the last
Littlewood quotient component `littlewoodQuotient ht μ ⟨t - 1, _⟩` at its charge. -/
theorem abacusRunner_zero_eq_shiftedBetaSet_littlewoodQuotient {t : ℕ} (ht : 0 < t)
    (μ : YoungDiagram) :
    μ.abacusRunner t 0 =
      (littlewoodQuotient ht μ ⟨t - 1, Nat.sub_lt ht Nat.one_pos⟩).shiftedBetaSet
        (characteristicVector ht μ ⟨t - 1, Nat.sub_lt ht Nat.one_pos⟩) := by
  ext q
  rw [YoungDiagram.mem_abacusRunner_iff, mem_shiftedBetaSet_littlewoodQuotient_iff,
    YoungDiagram.mem_shiftedBetaSet_iff]
  have harg : (t : ℤ) * (q - 1) + ((t - 1 + 1 : ℕ) : ℤ) = (t : ℤ) * q + (0 : ℕ) := by
    rw [Nat.sub_add_cancel ht, Nat.cast_zero, add_zero]; ring
  simp only [add_zero, harg]

/-- For every `j : Fin t`, runner `j.1 + 1` of `μ.abacusRunner t` coincides with the shifted
$\beta$-set of `littlewoodQuotient ht μ j` at shifted charge
`characteristicVector ht μ j - 1`. -/
theorem abacusRunner_succ_eq_shiftedBetaSet_littlewoodQuotient {t : ℕ} (ht : 0 < t)
    (μ : YoungDiagram) (j : Fin t) :
    μ.abacusRunner t (j.1 + 1) =
      (littlewoodQuotient ht μ j).shiftedBetaSet (characteristicVector ht μ j - 1) := by
  ext q
  have hshift :
      q ∈ (littlewoodQuotient ht μ j).shiftedBetaSet (characteristicVector ht μ j - 1) ↔
        q + 1 ∈ (littlewoodQuotient ht μ j).shiftedBetaSet (characteristicVector ht μ j) := by
    simp only [YoungDiagram.mem_shiftedBetaSet_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, by omega⟩, fun ⟨i, hi⟩ ↦ ⟨i, by omega⟩⟩
  rw [YoungDiagram.mem_abacusRunner_iff, hshift, mem_shiftedBetaSet_littlewoodQuotient_iff,
    YoungDiagram.mem_shiftedBetaSet_iff]
  simp only [add_sub_cancel_right, add_zero]

private theorem pCoreQuotientEquiv_eq_littlewood {t : ℕ} (ht : 0 < t) (μ : YoungDiagram) :
    YoungDiagram.pCoreQuotientEquiv t ht μ =
      (⟨littlewoodCore ht μ, littlewoodCore_isCore ht μ⟩,
        fun r : Fin t ↦ littlewoodQuotient ht μ ⟨(r.1 + t - 1) % t, Nat.mod_lt _ ht⟩) := by
  rw [YoungDiagram.pCoreQuotientEquiv_eq_iff]
  let c : Fin t → ℤ := fun r ↦
    if r.1 = 0 then characteristicVector ht μ ⟨t - 1, Nat.sub_lt ht Nat.one_pos⟩
    else characteristicVector ht μ ⟨r.1 - 1, by omega⟩ - 1
  refine ⟨c, fun r ↦ ?_, fun r ↦ ?_⟩
  · by_cases hr : r.1 = 0
    · have hfin : (⟨(r.1 + t - 1) % t, Nat.mod_lt _ ht⟩ : Fin t) =
          ⟨t - 1, Nat.sub_lt ht Nat.one_pos⟩ :=
        Fin.ext (by rw [hr, zero_add]; exact Nat.mod_eq_of_lt (Nat.sub_lt ht Nat.one_pos))
      dsimp only [c]; rw [hfin, ite_eq_left_iff.mpr fun h ↦ absurd hr h, hr]
      exact abacusRunner_zero_eq_shiftedBetaSet_littlewoodQuotient ht μ
    · have hmod : (r.1 + t - 1) % t = r.1 - 1 := by
        rw [show r.1 + t - 1 = (r.1 - 1) + t by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have hfin : (⟨(r.1 + t - 1) % t, Nat.mod_lt _ ht⟩ : Fin t) = ⟨r.1 - 1, by omega⟩ :=
        Fin.ext hmod
      have hsucc : (⟨r.1 - 1, by omega⟩ : Fin t).1 + 1 = r.1 := by dsimp only; omega
      dsimp only [c]; rw [hfin, ite_eq_right_iff.mpr fun h ↦ absurd h hr]
      have hrun := abacusRunner_succ_eq_shiftedBetaSet_littlewoodQuotient ht μ ⟨r.1 - 1, by omega⟩
      rwa [hsucc] at hrun
  · have hcore := littlewoodCore_isCore ht μ
    by_cases hr : r.1 = 0
    · dsimp only [c]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hr h, hr]
      have hrun := abacusRunner_zero_eq_shiftedBetaSet_littlewoodQuotient ht (littlewoodCore ht μ)
      rwa [littlewoodQuotient_of_isCore ht hcore, characteristicVector_littlewoodCore] at hrun
    · have hsucc : (⟨r.1 - 1, by omega⟩ : Fin t).1 + 1 = r.1 := by dsimp only; omega
      dsimp only [c]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hr]
      have hrun := abacusRunner_succ_eq_shiftedBetaSet_littlewoodQuotient ht (littlewoodCore ht μ)
        ⟨r.1 - 1, by omega⟩
      rwa [hsucc, littlewoodQuotient_of_isCore ht hcore,
        characteristicVector_littlewoodCore] at hrun

/-- The colored-Frobenius $t$-core `littlewoodCore ht μ` agrees identically with the James–Kerber
abacus $t$-core `(YoungDiagram.pCoreQuotientEquiv t ht μ).1.1`. -/
theorem littlewoodCore_eq_pCoreQuotientEquiv_fst {t : ℕ} (ht : 0 < t) (μ : YoungDiagram) :
    littlewoodCore ht μ = (YoungDiagram.pCoreQuotientEquiv t ht μ).1.1 := by
  rw [pCoreQuotientEquiv_eq_littlewood ht μ]

/-- The $j$-th colored-Frobenius $t$-quotient `littlewoodQuotient ht μ j` agrees with the
cyclically shifted James–Kerber abacus $t$-quotient at runner `(j.1 + 1) % t`. -/
theorem littlewoodQuotient_eq_pCoreQuotientEquiv_snd {t : ℕ} (ht : 0 < t) (μ : YoungDiagram)
    (j : Fin t) :
    littlewoodQuotient ht μ j =
      (YoungDiagram.pCoreQuotientEquiv t ht μ).2 ⟨(j.1 + 1) % t, Nat.mod_lt _ ht⟩ := by
  rw [pCoreQuotientEquiv_eq_littlewood ht μ]; dsimp only; congr 1; apply Fin.ext; dsimp only
  by_cases hj : j.1 + 1 < t
  · rw [Nat.mod_eq_of_lt hj, show j.1 + 1 + t - 1 = j.1 + t by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt j.isLt]
  · rw [show j.1 + 1 = t by omega, Nat.mod_self, zero_add,
      Nat.mod_eq_of_lt (Nat.sub_lt ht Nat.one_pos)]
    omega

/-! ### Worked example: $t = 3$, $\lambda = (8, 7, 7, 4, 4, 2)$ -/

private theorem rowLens_wrightPartition_of_shiftedBetaSet {A B : Finset ℕ} {L : List ℕ} {w : ℤ}
    (hL_pos : ∀ x ∈ L, 0 < x) (hL_sorted : L.SortedGE) (hw : arrayCharge A B = w)
    (hβ : ∀ z : ℤ,
      ((0 < z ∧ (z - 1).toNat ∈ A) ∨ (z ≤ 0 ∧ (-z).toNat ∉ B)) ↔
        z ≤ w - (L.length : ℤ) ∨ ∃ i : Fin L.length, (L[i] : ℤ) - (i.1 : ℤ) + w = z) :
    (wrightPartition A B).rowLens = L := by
  have heq : (wrightPartition A B).shiftedBetaSet w =
      (YoungDiagram.ofRowLens L hL_sorted).shiftedBetaSet w := by
    rw [← hw, shiftedBetaSet_wrightPartition]; ext z
    rw [Set.mem_ofPred_eq, YoungDiagram.mem_shiftedBetaSet_iff, hβ z, hw]
    have hcol : (YoungDiagram.ofRowLens L hL_sorted).colLen 0 = L.length := by
      rw [← YoungDiagram.length_rowLens, YoungDiagram.rowLens_ofRowLens_eq_self hL_pos]
    constructor
    · rintro (hle | ⟨i, hi⟩)
      · exact ⟨(w - z).toNat, by
          rw [(YoungDiagram.ofRowLens L hL_sorted).intBetaNumber_eq_neg_of_colLen_le (by omega)]
          omega⟩
      · exact ⟨i.1, by
          rw [YoungDiagram.intBetaNumber_apply, ← YoungDiagram.getD_rowLens,
            YoungDiagram.rowLens_ofRowLens_eq_self hL_pos, List.getD_eq_getElem _ _ i.isLt]
          exact hi⟩
    · rintro ⟨i, hi⟩
      by_cases hlt : i < L.length
      · exact Or.inr ⟨⟨i, hlt⟩, by
          rwa [YoungDiagram.intBetaNumber_apply, ← YoungDiagram.getD_rowLens,
            YoungDiagram.rowLens_ofRowLens_eq_self hL_pos, List.getD_eq_getElem _ _ hlt] at hi⟩
      · rw [(YoungDiagram.ofRowLens L hL_sorted).intBetaNumber_eq_neg_of_colLen_le
          (by omega)] at hi
        exact Or.inl (by omega)
  rw [(YoungDiagram.shiftedBetaSet_inj.mp heq).2, YoungDiagram.rowLens_ofRowLens_eq_self hL_pos]

/-- Worked example ($t = 3$, $\lambda = (8, 7, 7, 4, 4, 2)$): the characteristic vector is
`![-1, 0, 1]`. -/
theorem exampleDiagram877442_characteristicVector :
    characteristicVector (by decide : 0 < 3) exampleDiagram877442 = ![-1, 0, 1] := by
  have hs := exampleDiagram877442_colorSlices
  funext j; fin_cases j
  · rw [characteristicVector_def]; dsimp only [Fin.zero_eta, Fin.isValue]
    rw [hs.2.2.1, arrayCharge_def]; decide
  · rw [characteristicVector_def]; dsimp only [Fin.mk_one, Fin.isValue]
    rw [hs.2.2.2.1, arrayCharge_def]; decide
  · rw [characteristicVector_def]; dsimp only [Fin.reduceFinMk, Fin.isValue]
    rw [hs.2.2.2.2, arrayCharge_def]; decide

/-- Worked example ($t = 3$, $\lambda = (8, 7, 7, 4, 4, 2)$): the $3$-core is `(3, 1, 1)`. -/
theorem exampleDiagram877442_littlewoodCore_rowLens :
    (littlewoodCore (by decide : 0 < 3) exampleDiagram877442).rowLens = [3, 1, 1] := by
  let ht : 0 < 3 := by decide
  let ν := coreOfCharge ht ![-1, 0, 1] (by decide)
  have hcore_eq : littlewoodCore ht exampleDiagram877442 = ν := by
    apply (youngColorSlicesEquiv ht).injective; apply Subtype.ext; funext j
    simp [littlewoodCore_def, ν, exampleDiagram877442_characteristicVector]
  have htop : ν.frobeniusTop = {2} := by
    dsimp only [ν]; rw [coreOfCharge_def, youngColorSlicesEquiv_symm_apply,
      frobeniusTop_kolitschEquiv_symm]; decide
  have hbot : ν.frobeniusBot = {2} := by
    dsimp only [ν]; rw [coreOfCharge_def, youngColorSlicesEquiv_symm_apply,
      frobeniusBot_kolitschEquiv_symm]; decide
  rw [hcore_eq, ← wrightPartition_frobenius ν, htop, hbot]
  refine rowLens_wrightPartition_of_shiftedBetaSet (w := 0) (by decide) (by decide)
    (by rw [arrayCharge_def]; decide) fun z ↦ ?_
  simp only [Finset.mem_singleton, Fin.exists_fin_succ, Fin.isValue, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, IsEmpty.exists_iff, or_false, List.length_cons, List.length_nil]
  change (0 < z ∧ (z - 1).toNat = 2) ∨ (z ≤ 0 ∧ (-z).toNat ≠ 2) ↔
    z ≤ 0 - (3 : ℤ) ∨ (3 : ℤ) - 0 + 0 = z ∨ (1 : ℤ) - 1 + 0 = z ∨ (1 : ℤ) - 2 + 0 = z
  omega

/-- Worked example ($t = 3$, $\lambda = (8, 7, 7, 4, 4, 2)$): $\lambda_{(0)} = (2)$. -/
theorem exampleDiagram877442_littlewoodQuotient_zero_rowLens :
    (littlewoodQuotient (by decide : 0 < 3) exampleDiagram877442 0).rowLens = [2] := by
  rw [littlewoodQuotient_def, exampleDiagram877442_colorSlices.2.2.1]
  refine rowLens_wrightPartition_of_shiftedBetaSet (w := -1) (by decide) (by decide)
    (by rw [arrayCharge_def]; decide) fun z ↦ ?_
  simp only [Finset.mem_singleton, Finset.mem_insert, not_or, Fin.exists_fin_succ, Fin.isValue,
    IsEmpty.exists_iff, or_false, List.length_cons, List.length_nil]
  change (0 < z ∧ (z - 1).toNat = 0) ∨ (z ≤ 0 ∧ (-z).toNat ≠ 1 ∧ (-z).toNat ≠ 0) ↔
    z ≤ -1 - (1 : ℤ) ∨ (2 : ℤ) - 0 + (-1) = z
  omega

/-- Worked example ($t = 3$, $\lambda = (8, 7, 7, 4, 4, 2)$): $\lambda_{(1)} = (3, 3)$. -/
theorem exampleDiagram877442_littlewoodQuotient_one_rowLens :
    (littlewoodQuotient (by decide : 0 < 3) exampleDiagram877442 1).rowLens = [3, 3] := by
  rw [littlewoodQuotient_def, exampleDiagram877442_colorSlices.2.2.2.1]
  refine rowLens_wrightPartition_of_shiftedBetaSet (w := 0) (by decide) (by decide)
    (by rw [arrayCharge_def]; decide) fun z ↦ ?_
  simp only [Finset.mem_singleton, Finset.mem_insert, not_or, Fin.exists_fin_succ, Fin.isValue,
    Fin.succ_zero_eq_one, IsEmpty.exists_iff, or_false, List.length_cons, List.length_nil]
  change (0 < z ∧ ((z - 1).toNat = 2 ∨ (z - 1).toNat = 1)) ∨
      (z ≤ 0 ∧ (-z).toNat ≠ 1 ∧ (-z).toNat ≠ 0) ↔
    z ≤ 0 - (2 : ℤ) ∨ (3 : ℤ) - 0 + 0 = z ∨ (3 : ℤ) - 1 + 0 = z
  omega

/-- Worked example ($t = 3$, $\lambda = (8, 7, 7, 4, 4, 2)$): $\lambda_{(2)} = (1)$. -/
theorem exampleDiagram877442_littlewoodQuotient_two_rowLens :
    (littlewoodQuotient (by decide : 0 < 3) exampleDiagram877442 2).rowLens = [1] := by
  rw [littlewoodQuotient_def, exampleDiagram877442_colorSlices.2.2.2.2]
  refine rowLens_wrightPartition_of_shiftedBetaSet (w := 1) (by decide) (by decide)
    (by rw [arrayCharge_def]; decide) fun z ↦ ?_
  simp only [Finset.mem_singleton, Finset.notMem_empty, not_false_eq_true, and_true,
    Fin.exists_fin_succ, Fin.isValue, IsEmpty.exists_iff, or_false, List.length_cons,
    List.length_nil]
  change (0 < z ∧ (z - 1).toNat = 1) ∨ z ≤ 0 ↔ z ≤ 1 - (1 : ℤ) ∨ (1 : ℤ) - 0 + 1 = z
  omega

end Papers.arxiv_2503_03121
