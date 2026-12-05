module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnaswami Alladi, "Basis partitions and
   their signature", arXiv:2507.14734, https://arxiv.org/abs/2507.14734. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_14734.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Structural Core of Ordinary Basis Partitions

Proves the fundamental column/row multiplicity identities for Durfee decompositions, the
explicit rank-vector construction `basisOfRankVector`, the disjointness characterization of
basis partitions (`isBasisDiagram_iff_basisChar`), the signature-multiplicity identity
(`signature_eq_bottomDistinctCount`), and defines the basis partition counting functions.

## Main declarations

- `Papers.«arxiv-2507.14734».rankDiff_eq_mult_sub`: $\delta_i = m_{\pi_r}(i+1) - m_{\pi_b}(i+1)$.
- `Papers.«arxiv-2507.14734».basisOfRankVector`: explicit construction of the unique basis
  diagram for any successive rank vector `r : Fin k → ℤ`.
- `Papers.«arxiv-2507.14734».isBasisDiagram_iff_basisChar`: characterization of basis partitions.
- `Papers.«arxiv-2507.14734».signature_eq_bottomDistinctCount`: $\Sigma(\mu) = \nu_d(\pi_b)$.
- `Papers.«arxiv-2507.14734».basisCount`, `basisSigCount`, `basisTotalSigCount`,
  `basisTotalCount`, `completeBasisCount`, `completeBasisSigCount`.

## Source correspondence

Corresponds to Section 2 (Characterization), Section 4 (Steps 1–5), and Section 5 (`eq:5.1`)
of K. Alladi, *Basis partitions and their signature* (`arXiv:2507.14734v2`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_14734

open Finset

/-- Row length inside the Durfee square decomposes as `μ.durfee + μ.durfeeRightArm.colLen i`. -/
theorem rowLen_eq_durfee_add_rightArm_colLen (μ : YoungDiagram) {i : ℕ} (hi : i < μ.durfee) :
    μ.rowLen i = μ.durfee + μ.durfeeRightArm.colLen i := by
  have hle : μ.durfee ≤ μ.rowLen i := by
    by_contra hlt
    push Not at hlt
    have hdiag : (i, μ.durfee - 1) ∈ μ := by
      have hdd : (μ.durfee - 1, μ.durfee - 1) ∈ μ :=
        (YoungDiagram.lt_durfee_iff).mp (by omega)
      exact μ.up_left_mem (by omega) (le_refl _) hdd
    rw [YoungDiagram.mem_iff_lt_rowLen] at hdiag
    omega
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have hmem : (i, μ.durfee + μ.durfeeRightArm.colLen i) ∈ μ := by
      rw [YoungDiagram.mem_iff_lt_rowLen]
      omega
    have hmem' : (μ.durfeeRightArm.colLen i, i) ∈ μ.durfeeRightArm := by
      rw [YoungDiagram.mem_durfeeRightArm]
      exact hmem
    rw [YoungDiagram.mem_iff_lt_colLen] at hmem'
    omega
  · by_cases hc : μ.durfeeRightArm.colLen i = 0
    · omega
    · have hmem' : (μ.durfeeRightArm.colLen i - 1, i) ∈ μ.durfeeRightArm := by
        rw [YoungDiagram.mem_iff_lt_colLen]
        omega
      rw [YoungDiagram.mem_durfeeRightArm] at hmem'
      dsimp only at hmem'
      rw [YoungDiagram.mem_iff_lt_rowLen] at hmem'
      omega

/-- Column length inside the Durfee square decomposes as `μ.durfee + μ.durfeeBottomLeg.colLen i`. -/
theorem colLen_eq_durfee_add_bottomLeg_colLen (μ : YoungDiagram) {i : ℕ} (hi : i < μ.durfee) :
    μ.colLen i = μ.durfee + μ.durfeeBottomLeg.colLen i := by
  have h := rowLen_eq_durfee_add_rightArm_colLen μ.transpose
    (by simpa [YoungDiagram.durfee_transpose] using hi)
  simpa [YoungDiagram.rowLen_transpose, YoungDiagram.durfee_transpose,
    YoungDiagram.durfeeRightArm_transpose] using h

/-- Successive rank equals the difference of right-arm and bottom-leg column lengths. -/
theorem succRank_eq_colLen_sub (μ : YoungDiagram) (i : Fin μ.durfee) :
    succRank μ i =
      (μ.durfeeRightArm.colLen i.1 : ℤ) - (μ.durfeeBottomLeg.colLen i.1 : ℤ) := by
  rw [succRank_def, rowLen_eq_durfee_add_rightArm_colLen μ i.2,
    colLen_eq_durfee_add_bottomLeg_colLen μ i.2]
  push_cast
  ring

private theorem colLen_eq_count_gt (α : YoungDiagram) (m : ℕ) :
    α.colLen m = (α.rowLens.filter fun r ↦ decide (m < r)).length := by
  have h1 : α.colLen m = ((Finset.range α.rowLens.length).filter
      fun r ↦ m < α.rowLen r).card := by
    rw [YoungDiagram.colLen_eq_card]
    refine Finset.card_bij (fun c _ ↦ c.1) ?_ ?_ ?_
    · intro c hc
      rw [YoungDiagram.mem_col_iff] at hc
      rw [Finset.mem_filter, Finset.mem_range, YoungDiagram.length_rowLens]
      refine ⟨?_, ?_⟩
      · rw [← YoungDiagram.mem_iff_lt_colLen]
        exact α.up_left_mem (le_refl _) (Nat.zero_le _) hc.1
      · rw [← YoungDiagram.mem_iff_lt_rowLen, ← hc.2]
        exact hc.1
    · intro c₁ hc₁ c₂ hc₂ heq
      rw [YoungDiagram.mem_col_iff] at hc₁ hc₂
      exact Prod.ext heq (hc₁.2.trans hc₂.2.symm)
    · intro r hr
      rw [Finset.mem_filter, Finset.mem_range] at hr
      refine ⟨(r, m), ?_, rfl⟩
      rw [YoungDiagram.mem_col_iff, YoungDiagram.mem_iff_lt_rowLen]
      exact ⟨hr.2, rfl⟩
  rw [h1]
  have h2 : α.rowLens = (List.range α.rowLens.length).map fun r ↦ α.rowLen r := by
    apply List.ext_getElem
    · simp
    · intro i hi _
      simp [YoungDiagram.get_rowLens]
  conv_rhs => rw [h2, List.filter_map, List.length_map]
  rw [← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)]
  congr 1
  ext r
  simp

/-- Adjacent column lengths differ by the multiplicity of row length `m + 1`. -/
theorem colLen_sub_colLen_succ (α : YoungDiagram) (m : ℕ) :
    α.colLen m = α.colLen (m + 1) + α.rowLens.count (m + 1) := by
  rw [colLen_eq_count_gt, colLen_eq_count_gt, List.count_eq_length_filter]
  have hpart : ∀ L : List ℕ,
      (L.filter fun r ↦ decide (m < r)).length =
        (L.filter fun r ↦ decide (m + 1 < r)).length +
        (L.filter fun r ↦ (r == m + 1)).length := by
    intro L
    induction L with
    | nil => simp
    | cons x xs ih =>
      simp only [List.filter_cons]
      by_cases h1 : m + 1 < x
      · have h2 : m < x := by omega
        have h3 : (x == m + 1) = false := beq_false_of_ne (by omega)
        simp [h1, h2, h3, ih]
        omega
      · by_cases h2 : x = m + 1
        · subst h2
          simp [ih]
          omega
        · have h3 : ¬ (m < x) := by omega
          have h4 : (x == m + 1) = false := beq_false_of_ne h2
          simp [h1, h3, h4, ih]
  exact hpart α.rowLens

/-- Column `d` is empty whenever the top row has length at most `d`. -/
theorem colLen_eq_zero_of_rowLen_zero_le {α : YoungDiagram} {d : ℕ} (hd : α.rowLen 0 ≤ d) :
    α.colLen d = 0 := by
  by_contra hne
  have hmem : (0, d) ∈ α := by
    rw [YoungDiagram.mem_iff_lt_colLen]
    omega
  rw [YoungDiagram.mem_iff_lt_rowLen] at hmem
  omega

/-- Key identity connecting successive rank differences to column and row multiplicities:
$\delta_i = m_{\pi_r}(i+1) - m_{\pi_b}(i+1)$ for every `i < μ.durfee`. -/
theorem rankDiff_eq_mult_sub (μ : YoungDiagram) (i : Fin μ.durfee) :
    rankDiff μ i = (rightColMult μ (i.1 + 1) : ℤ) - (bottomRowMult μ (i.1 + 1) : ℤ) := by
  rw [rankDiff_def, succRank_eq_colLen_sub, rightColMult_def, bottomRowMult_def]
  have hR := colLen_sub_colLen_succ μ.durfeeRightArm i.1
  have hB := colLen_sub_colLen_succ μ.durfeeBottomLeg i.1
  split_ifs with h
  · rw [succRank_eq_colLen_sub]
    dsimp only
    omega
  · have hi : i.1 + 1 = μ.durfee := by omega
    have hR0 : μ.durfeeRightArm.colLen (i.1 + 1) = 0 := by
      rw [hi]
      exact colLen_eq_zero_of_rowLen_zero_le μ.durfeeRightArm_rowLen_zero_le
    have hB0 : μ.durfeeBottomLeg.colLen (i.1 + 1) = 0 := by
      rw [hi]
      exact colLen_eq_zero_of_rowLen_zero_le μ.durfeeBottomLeg_rowLen_zero_le
    omega

/-- Column length `i` equals the sum of multiplicities of row lengths from `i + 1` to `d`. -/
theorem colLen_eq_sum_count {α : YoungDiagram} {d : ℕ} (hd : α.rowLen 0 ≤ d) (i : ℕ) :
    α.colLen i = ∑ l ∈ Finset.Icc (i + 1) d, α.rowLens.count l := by
  by_cases hid : d ≤ i
  · have hzero : α.colLen i = 0 :=
      Nat.eq_zero_of_le_zero
        ((α.colLen_anti d i hid).trans_eq (colLen_eq_zero_of_rowLen_zero_le hd))
    have hemp : Finset.Icc (i + 1) d = ∅ := Finset.Icc_eq_empty (by omega)
    simp [hzero, hemp]
  · have hstep : ∀ k : ℕ, k ≤ d →
        α.colLen (d - k) = ∑ l ∈ Finset.Icc (d - k + 1) d, α.rowLens.count l := by
      intro k
      induction k with
      | zero =>
        intro _
        simp [colLen_eq_zero_of_rowLen_zero_le hd]
      | succ k ih =>
        intro hk
        have hsub : d - (k + 1) + 1 = d - k := by omega
        rw [colLen_sub_colLen_succ, hsub, ih (by omega)]
        have hIcc : Finset.Icc (d - k) d = insert (d - k) (Finset.Icc (d - k + 1) d) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hIcc, Finset.sum_insert (by simp)]
        omega
    have h := hstep (d - i) (Nat.sub_le d i)
    rwa [Nat.sub_sub_self (by omega)] at h

/-- Total cell count expressed via row-length multiplicities up to `d`. -/
theorem card_eq_sum_mul_count {α : YoungDiagram} {d : ℕ} (hd : α.rowLen 0 ≤ d) :
    α.card = ∑ l ∈ Finset.Icc 1 d, l * α.rowLens.count l := by
  rw [← YoungDiagram.sum_rowLens_eq_card]
  have hmem : ∀ x ∈ α.rowLens, x ∈ Finset.Icc 1 d := by
    intro x hx
    rw [Finset.mem_Icc]
    refine ⟨YoungDiagram.pos_of_mem_rowLens α x hx, ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    rw [YoungDiagram.get_rowLens]
    exact (α.rowLen_anti 0 i (Nat.zero_le _)).trans hd
  have hlist : ∀ L : List ℕ, (∀ x ∈ L, x ∈ Finset.Icc 1 d) →
      L.sum = ∑ l ∈ Finset.Icc 1 d, l * L.count l := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hxs
      have hx : x ∈ Finset.Icc 1 d := hxs x List.mem_cons_self
      rw [List.sum_cons, ih (fun y hy ↦ hxs y (List.mem_cons_of_mem x hy))]
      have hcount : ∀ l ∈ Finset.Icc 1 d,
          l * (x :: xs).count l = l * xs.count l + if l = x then x else 0 := by
        intro l _
        rw [List.count_cons]
        by_cases h : l = x
        · subst h
          simp [mul_add]
        · have hbeq : (x == l) = false := beq_false_of_ne (Ne.symm h)
          simp [h, hbeq]
      rw [Finset.sum_congr rfl hcount, Finset.sum_add_distrib, Finset.sum_ite_eq' _ x,
        ite_eq_left_iff.mpr (fun hnot ↦ absurd hx hnot)]
      ring
  exact hlist α.rowLens hmem

/-- Total cell count decomposed into Durfee square area plus weighted arm and leg multiplicities. -/
theorem card_eq_durfee_sq_add_sum_mult (μ : YoungDiagram) :
    μ.card = μ.durfee ^ 2 +
      ∑ l ∈ Finset.Icc 1 μ.durfee, l * (rightColMult μ l + bottomRowMult μ l) := by
  rw [YoungDiagram.card_eq_durfee_sq_add,
    card_eq_sum_mul_count μ.durfeeRightArm_rowLen_zero_le,
    card_eq_sum_mul_count μ.durfeeBottomLeg_rowLen_zero_le]
  simp only [rightColMult_def, bottomRowMult_def, mul_add, Finset.sum_add_distrib]
  omega

/-- Construct the unique basis diagram with prescribed successive rank vector `r : Fin k → ℤ`. -/
def basisOfRankVector {k : ℕ} (r : Fin k → ℤ) : YoungDiagram :=
  let δ : ℕ → ℤ := fun l ↦
    if h1 : 1 ≤ l ∧ l ≤ k then
      r ⟨l - 1, by omega⟩ - if h2 : l < k then r ⟨l, h2⟩ else 0
    else 0
  YoungDiagram.ofDurfeeDecomp k
    (ofPartMult k fun l ↦ (δ l).toNat)
    (ofPartMult k fun l ↦ (-δ l).toNat)
    (rowLen_zero_ofPartMult_le k fun l ↦ (δ l).toNat)
    (rowLen_zero_ofPartMult_le k fun l ↦ (-δ l).toNat)

/-- The Durfee square side length of `basisOfRankVector r` equals `k`. -/
theorem durfee_basisOfRankVector {k : ℕ} (r : Fin k → ℤ) :
    (basisOfRankVector r).durfee = k := by
  unfold basisOfRankVector
  exact YoungDiagram.durfee_ofDurfeeDecomp _ _ _ _ _

/-- Right-arm column multiplicity of `basisOfRankVector r` at length `1 ≤ l ≤ k`. -/
theorem rightColMult_basisOfRankVector {k : ℕ} (r : Fin k → ℤ) {l : ℕ}
    (hl1 : 1 ≤ l) (hl2 : l ≤ k) :
    rightColMult (basisOfRankVector r) l =
      (r ⟨l - 1, by omega⟩ - if h2 : l < k then r ⟨l, h2⟩ else 0).toNat := by
  unfold basisOfRankVector
  rw [rightColMult_def, YoungDiagram.durfeeRightArm_ofDurfeeDecomp, count_rowLens_ofPartMult]
  simp [hl1, hl2]

/-- Bottom-leg row multiplicity of `basisOfRankVector r` at length `1 ≤ l ≤ k`. -/
theorem bottomRowMult_basisOfRankVector {k : ℕ} (r : Fin k → ℤ) {l : ℕ}
    (hl1 : 1 ≤ l) (hl2 : l ≤ k) :
    bottomRowMult (basisOfRankVector r) l =
      (-(r ⟨l - 1, by omega⟩ - if h2 : l < k then r ⟨l, h2⟩ else 0)).toNat := by
  unfold basisOfRankVector
  rw [bottomRowMult_def, YoungDiagram.durfeeBottomLeg_ofDurfeeDecomp, count_rowLens_ofPartMult]
  simp [hl1, hl2]

/-- The successive rank vector of `basisOfRankVector r` recovers `r`. -/
theorem succRank_basisOfRankVector {k : ℕ} (r : Fin k → ℤ) (i : Fin k) :
    succRank (basisOfRankVector r) (i.cast (durfee_basisOfRankVector r).symm) = r i := by
  rw [succRank_eq_colLen_sub]
  have hd : (basisOfRankVector r).durfee = k := durfee_basisOfRankVector r
  have hR := colLen_eq_sum_count (basisOfRankVector r).durfeeRightArm_rowLen_zero_le i.1
  have hB := colLen_eq_sum_count (basisOfRankVector r).durfeeBottomLeg_rowLen_zero_le i.1
  rw [hd] at hR hB
  simp only [Fin.val_cast, hR, hB]
  push_cast
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ l ∈ Finset.Icc (i.1 + 1) k,
      ((basisOfRankVector r).durfeeRightArm.rowLens.count l : ℤ) -
        ((basisOfRankVector r).durfeeBottomLeg.rowLens.count l : ℤ) =
        if h : 1 ≤ l ∧ l ≤ k then
          r ⟨l - 1, by omega⟩ - if h2 : l < k then r ⟨l, h2⟩ else 0
        else 0 := by
    intro l hl
    rw [Finset.mem_Icc] at hl
    have hl1 : 1 ≤ l := by omega
    have hr := rightColMult_basisOfRankVector r hl1 hl.2
    have hb := bottomRowMult_basisOfRankVector r hl1 hl.2
    rw [rightColMult_def] at hr
    rw [bottomRowMult_def] at hb
    rw [hr, hb]
    simp only [hl1, hl.2, and_self, ↓reduceDIte]
    omega
  rw [Finset.sum_congr rfl hterm]
  have htel : ∀ m : ℕ, m ≤ k →
      ∑ l ∈ Finset.Icc (k - m + 1) k,
        (if h : 1 ≤ l ∧ l ≤ k then
          r ⟨l - 1, by omega⟩ - if h2 : l < k then r ⟨l, h2⟩ else 0
        else 0) =
        if h : k - m < k then r ⟨k - m, h⟩ else 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro hm
      have hIcc : Finset.Icc (k - (m + 1) + 1) k =
          insert (k - (m + 1) + 1) (Finset.Icc (k - m + 1) k) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert (by simp; omega), ih (by omega)]
      have hlt : k - (m + 1) < k := by omega
      have hbd1 : 1 ≤ k - (m + 1) + 1 := by omega
      have hbd2 : k - (m + 1) + 1 ≤ k := by omega
      simp only [hbd1, hbd2, and_self, hlt, ↓reduceDIte]
      have heq1 : (⟨k - (m + 1) + 1 - 1, by omega⟩ : Fin k) = ⟨k - (m + 1), hlt⟩ := by
        ext; dsimp only; omega
      rw [heq1]
      by_cases hm0 : m = 0
      · subst hm0
        have hnot1 : ¬ (k - 1 + 1 < k) := by omega
        have hnot2 : ¬ (k - 0 < k) := by omega
        simp only [hnot1, hnot2, ↓reduceDIte]
        ring
      · have hlt2 : k - (m + 1) + 1 < k := by omega
        have hlt3 : k - m < k := by omega
        have heq2 : (⟨k - (m + 1) + 1, hlt2⟩ : Fin k) = ⟨k - m, hlt3⟩ := by
          ext; dsimp only; omega
        simp only [hlt2, hlt3, ↓reduceDIte, heq2]
        ring
  have hfin := htel (k - i.1) (Nat.sub_le k i.1)
  have hsub : k - (k - i.1) = i.1 := Nat.sub_sub_self (le_of_lt i.2)
  simp only [hsub, i.2, ↓reduceDIte] at hfin
  exact hfin

/-- Two Young diagrams share the same successive rank vector if and only if they have the same
Durfee square size and identical successive rank differences. -/
theorem sameSuccRank_iff_rankDiff_eq {μ ν : YoungDiagram} :
    SameSuccRank μ ν ↔
      ∃ h : ν.durfee = μ.durfee,
        ∀ i : Fin μ.durfee, rankDiff ν (i.cast h.symm) = rankDiff μ i := by
  rw [sameSuccRank_iff]
  constructor
  · rintro ⟨h, hr⟩
    refine ⟨h, fun i ↦ ?_⟩
    rw [rankDiff_def, rankDiff_def, hr i]
    congr 1
    split_ifs with h1 h2 h3
    · exact hr ⟨i.1 + 1, h2⟩
    · exfalso; exact h2 (by simpa [h] using h1)
    · exfalso; exact h1 (by simpa [h] using h3)
    · rfl
  · rintro ⟨h, hd⟩
    refine ⟨h, ?_⟩
    have hstep : ∀ m : ℕ, (hm : m < μ.durfee) →
        succRank ν ⟨μ.durfee - 1 - m, by omega⟩ =
          succRank μ ⟨μ.durfee - 1 - m, by omega⟩ := by
      intro m
      induction m with
      | zero =>
        intro hm
        have hdi := hd ⟨μ.durfee - 1, by omega⟩
        rw [rankDiff_def, rankDiff_def] at hdi
        have hnot1 : ¬ (μ.durfee - 1 + 1 < ν.durfee) := by omega
        have hnot2 : ¬ (μ.durfee - 1 + 1 < μ.durfee) := by omega
        simp only [Fin.cast_mk, hnot1, hnot2, ↓reduceDIte, sub_zero] at hdi
        simpa using hdi
      | succ m ih =>
        intro hm
        have hdi := hd ⟨μ.durfee - 1 - (m + 1), by omega⟩
        rw [rankDiff_def, rankDiff_def] at hdi
        have hlt1 : μ.durfee - 1 - (m + 1) + 1 < ν.durfee := by omega
        have hlt2 : μ.durfee - 1 - (m + 1) + 1 < μ.durfee := by omega
        simp only [Fin.cast_mk, hlt1, hlt2, ↓reduceDIte] at hdi
        have hnext : succRank ν ⟨μ.durfee - 1 - (m + 1) + 1, hlt1⟩ =
            succRank μ ⟨μ.durfee - 1 - (m + 1) + 1, hlt2⟩ := by
          have heq : μ.durfee - 1 - (m + 1) + 1 = μ.durfee - 1 - m := by omega
          convert ih (by omega) using 2 <;> exact Fin.ext heq
        omega
    intro i
    have hi := hstep (μ.durfee - 1 - i.1) (by omega)
    have heq : μ.durfee - 1 - (μ.durfee - 1 - i.1) = i.1 := by omega
    convert hi using 2 <;> exact Fin.ext heq.symm

/-- A Young diagram is a basis diagram if and only if no column to the right of its Durfee
square equals in length any row below its Durfee square. -/
theorem isBasisDiagram_iff_basisChar (μ : YoungDiagram) :
    IsBasisDiagram μ ↔ basisChar μ := by
  rw [isBasisDiagram_iff, basisChar_iff]
  constructor
  · intro hbasis l hlR hlB
    have hlpos : 0 < l := YoungDiagram.pos_of_mem_rowLens _ l hlR
    have hld : l ≤ μ.durfee := by
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hlR
      rw [YoungDiagram.get_rowLens]
      exact (μ.durfeeRightArm.rowLen_anti 0 idx (Nat.zero_le _)).trans
        μ.durfeeRightArm_rowLen_zero_le
    let r : Fin μ.durfee → ℤ := fun i ↦ succRank μ i
    let ν := basisOfRankVector r
    have hsame : SameSuccRank μ ν :=
      (sameSuccRank_iff μ ν).mpr
        ⟨durfee_basisOfRankVector r, fun i ↦ succRank_basisOfRankVector r i⟩
    have hle : μ.card ≤ ν.card := hbasis ν hsame
    rw [card_eq_durfee_sq_add_sum_mult μ, card_eq_durfee_sq_add_sum_mult ν,
      durfee_basisOfRankVector] at hle
    have hterm_le : ∀ j ∈ Finset.Icc 1 μ.durfee,
        j * (rightColMult ν j + bottomRowMult ν j) ≤
          j * (rightColMult μ j + bottomRowMult μ j) := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have hνR := rightColMult_basisOfRankVector r hj.1 hj.2
      have hνB := bottomRowMult_basisOfRankVector r hj.1 hj.2
      have hdiff := rankDiff_eq_mult_sub μ ⟨j - 1, by omega⟩
      have hsub : j - 1 + 1 = j := by omega
      rw [rankDiff_def, hsub] at hdiff
      have h1 : rightColMult ν j + bottomRowMult ν j =
          ((rightColMult μ j : ℤ) - bottomRowMult μ j).natAbs := by
        rw [hνR, hνB]
        have heq : r ⟨j - 1, by omega⟩ - (if h2 : j < μ.durfee then r ⟨j, h2⟩ else 0) =
            (rightColMult μ j : ℤ) - bottomRowMult μ j := by
          simpa [r, hsub] using hdiff
        rw [heq]
        omega
      rw [h1]
      exact Nat.mul_le_mul_left j (by omega)
    have hlt_l : l * (rightColMult ν l + bottomRowMult ν l) <
        l * (rightColMult μ l + bottomRowMult μ l) := by
      have hνR := rightColMult_basisOfRankVector r hlpos hld
      have hνB := bottomRowMult_basisOfRankVector r hlpos hld
      have hdiff := rankDiff_eq_mult_sub μ ⟨l - 1, by omega⟩
      have hsub : l - 1 + 1 = l := by omega
      rw [rankDiff_def, hsub] at hdiff
      have h1 : rightColMult ν l + bottomRowMult ν l =
          ((rightColMult μ l : ℤ) - bottomRowMult μ l).natAbs := by
        rw [hνR, hνB]
        have heq : r ⟨l - 1, by omega⟩ - (if h2 : l < μ.durfee then r ⟨l, h2⟩ else 0) =
            (rightColMult μ l : ℤ) - bottomRowMult μ l := by
          simpa [r, hsub] using hdiff
        rw [heq]
        omega
      rw [h1]
      have hcR : 0 < rightColMult μ l := by
        rw [rightColMult_def]; exact List.count_pos_iff.mpr hlR
      have hcB : 0 < bottomRowMult μ l := by
        rw [bottomRowMult_def]; exact List.count_pos_iff.mpr hlB
      exact Nat.mul_lt_mul_of_pos_left (by omega) hlpos
    have hsum_lt : ∑ j ∈ Finset.Icc 1 μ.durfee, j * (rightColMult ν j + bottomRowMult ν j) <
        ∑ j ∈ Finset.Icc 1 μ.durfee, j * (rightColMult μ j + bottomRowMult μ j) :=
      Finset.sum_lt_sum hterm_le ⟨l, Finset.mem_Icc.mpr ⟨hlpos, hld⟩, hlt_l⟩
    omega
  · intro hchar ν hsame
    obtain ⟨hd, hdiff⟩ := sameSuccRank_iff_rankDiff_eq.mp hsame
    rw [card_eq_durfee_sq_add_sum_mult μ, card_eq_durfee_sq_add_sum_mult ν, hd]
    refine Nat.add_le_add_left (Finset.sum_le_sum fun l hl ↦ ?_) _
    rw [Finset.mem_Icc] at hl
    have hdi := hdiff ⟨l - 1, by omega⟩
    rw [rankDiff_eq_mult_sub, rankDiff_eq_mult_sub] at hdi
    have hsub : l - 1 + 1 = l := by omega
    simp only [Fin.val_cast, hsub] at hdi
    have hdisj : rightColMult μ l = 0 ∨ bottomRowMult μ l = 0 := by
      by_contra h
      push Not at h
      have h1 : l ∈ μ.durfeeRightArm.rowLens := by
        apply List.count_pos_iff.mp
        rw [← rightColMult_def]
        exact Nat.pos_of_ne_zero h.1
      have h2 : l ∈ μ.durfeeBottomLeg.rowLens := by
        apply List.count_pos_iff.mp
        rw [← bottomRowMult_def]
        exact Nat.pos_of_ne_zero h.2
      exact hchar l h1 h2
    exact Nat.mul_le_mul_left l (by omega)

/-- Decidability of `IsBasisDiagram`. -/
instance instDecidableIsBasisDiagram (μ : YoungDiagram) : Decidable (IsBasisDiagram μ) :=
  decidable_of_iff (basisChar μ) (isBasisDiagram_iff_basisChar μ).symm

/-- Decidability of `IsBasisPartition`. -/
instance instDecidableIsBasisPartition {n : ℕ} (p : Nat.Partition n) :
    Decidable (IsBasisPartition p) :=
  decidable_of_iff (IsBasisDiagram (YoungDiagram.ofPartition p)) (isBasisPartition_iff p).symm

/-- Decidability of `IsCompleteBasis`. -/
instance instDecidableIsCompleteBasis {n : ℕ} (p : Nat.Partition n) :
    Decidable (IsCompleteBasis p) :=
  decidable_of_iff
    (IsBasisDiagram (YoungDiagram.ofPartition p) ∧
      ∀ j ∈ Finset.Ico 1 (YoungDiagram.ofPartition p).durfee,
        j ∈ (YoungDiagram.ofPartition p).durfeeRightArm.rowLens ∨
          j ∈ (YoungDiagram.ofPartition p).durfeeBottomLeg.rowLens)
    (isCompleteBasis_iff p).symm

/-- For a basis diagram, the signature $\Sigma(\mu)$ equals the number of distinct row lengths
below the Durfee square $\nu_d(\pi_b)$. -/
theorem signature_eq_bottomDistinctCount {μ : YoungDiagram} (hμ : IsBasisDiagram μ) :
    signature μ = bottomDistinctCount μ := by
  have hchar := (basisChar_iff μ).mp ((isBasisDiagram_iff_basisChar μ).mp hμ)
  rw [signature_def, bottomDistinctCount_def]
  refine Finset.card_bij (fun i _ ↦ i.1 + 1) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi
    have hlt := hi.2
    rw [rankDiff_eq_mult_sub] at hlt
    rw [List.mem_toFinset]
    have hpos : 0 < bottomRowMult μ (i.1 + 1) := by omega
    rw [bottomRowMult_def] at hpos
    exact List.count_pos_iff.mp hpos
  · intro i₁ _ i₂ _ h
    exact Fin.ext (by omega)
  · intro l hl
    rw [List.mem_toFinset] at hl
    have hlpos : 0 < l := YoungDiagram.pos_of_mem_rowLens _ l hl
    have hld : l ≤ μ.durfee := by
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hl
      rw [YoungDiagram.get_rowLens]
      exact (μ.durfeeBottomLeg.rowLen_anti 0 idx (Nat.zero_le _)).trans
        μ.durfeeBottomLeg_rowLen_zero_le
    refine ⟨⟨l - 1, by omega⟩, ?_, by dsimp only; omega⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [rankDiff_eq_mult_sub]
    dsimp only
    have hsub : l - 1 + 1 = l := by omega
    rw [hsub]
    have hR0 : rightColMult μ l = 0 := by
      rw [rightColMult_def, List.count_eq_zero]
      intro hmemR
      exact hchar l hmemR hl
    have hBpos : 0 < bottomRowMult μ l := by
      rw [bottomRowMult_def]
      exact List.count_pos_iff.mpr hl
    omega

/-- Number $b(n, k)$ of basis partitions of $n$ with a $k \times k$ Durfee square. -/
def basisCount (n k : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Nat.Partition n ↦ IsBasisPartition p ∧ p.durfee = k).card

theorem basisCount_def (n k : ℕ) :
    basisCount n k =
      (Finset.univ.filter fun p : Nat.Partition n ↦ IsBasisPartition p ∧ p.durfee = k).card := by
  rfl

/-- Number $b(n, k, s)$ of basis partitions of $n$ with a $k \times k$ Durfee square and
signature $s$. -/
def basisSigCount (n k s : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Nat.Partition n ↦
    IsBasisPartition p ∧ p.durfee = k ∧ partSignature p = s).card

theorem basisSigCount_def (n k s : ℕ) :
    basisSigCount n k s =
      (Finset.univ.filter fun p : Nat.Partition n ↦
        IsBasisPartition p ∧ p.durfee = k ∧ partSignature p = s).card := by
  rfl

/-- Number $B(n; j)$ of basis partitions of $n$ with signature $j$. -/
def basisTotalSigCount (n j : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Nat.Partition n ↦
    IsBasisPartition p ∧ partSignature p = j).card

theorem basisTotalSigCount_def (n j : ℕ) :
    basisTotalSigCount n j =
      (Finset.univ.filter fun p : Nat.Partition n ↦
        IsBasisPartition p ∧ partSignature p = j).card := by
  rfl

/-- Total number $b(n)$ of basis partitions of $n$. -/
def basisTotalCount (n : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Nat.Partition n ↦ IsBasisPartition p).card

theorem basisTotalCount_def (n : ℕ) :
    basisTotalCount n =
      (Finset.univ.filter fun p : Nat.Partition n ↦ IsBasisPartition p).card := by
  rfl

/-- Number $b_c(n)$ of complete basis partitions of $n$. -/
def completeBasisCount (n : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Nat.Partition n ↦ IsCompleteBasis p).card

theorem completeBasisCount_def (n : ℕ) :
    completeBasisCount n =
      (Finset.univ.filter fun p : Nat.Partition n ↦ IsCompleteBasis p).card := by
  rfl

/-- Number $b_c(n; j)$ of complete basis partitions of $n$ with signature $j$. -/
def completeBasisSigCount (n j : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Nat.Partition n ↦
    IsCompleteBasis p ∧ partSignature p = j).card

theorem completeBasisSigCount_def (n j : ℕ) :
    completeBasisSigCount n j =
      (Finset.univ.filter fun p : Nat.Partition n ↦
        IsCompleteBasis p ∧ partSignature p = j).card := by
  rfl

end Papers.arxiv_2507_14734
