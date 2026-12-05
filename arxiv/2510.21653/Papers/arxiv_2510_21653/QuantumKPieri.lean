module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xingyu Cheng, Reese Lance, Nikhil
   Nagabandi, Andrey Smirnov, "Quantum Difference Equations for Grassmannians", arXiv:2510.21653
   (v1), https://arxiv.org/abs/2510.21653. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2510_21653.Combinatorics
public import Papers.arxiv_2510_21653.SymmetricPolynomials
public import TauCeti.Analysis.SpecialFunctions.QPochhammer

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# K-Theoretic Pieri Rule, `q`-Pochhammer Splitting, and Boundary Rook-Strip Splitting

Formalization of Subsections 4.1 and 4.3 (`Proposition \ref{kpieri}`, Example 4.2,
`Lemma \ref{pochsplit}`, and `Lemma \ref{gkpieri}`) of Cheng, Lance, Nagabandi, and Smirnov
(`arXiv:2510.21653v1`). All results are proved under standard Lean axioms.

## Main declarations

- **Operator $M(z)$ and Pieri rule (`Proposition \ref{kpieri}`, Example 4.2)**:
  `qkStripFirstRowCol`, `qkMOperator`, `qkMOperator_basisVec`, `qkMOperator_zero`,
  `toggleRow`, `rowLen_toggleRow`, `sum_boxRookStrips_involution`,
  `sum_boxRookStrips_stripFirstRowCol_eq_zero_of_rowLen_lt`,
  `qkMOperator_quantum_term_eq_zero_of_rowLen_lt`, `qkMOperator_gr24_00`–`qkMOperator_gr24_22`.
- **$q$-Pochhammer product and splitting (`Lemma \ref{pochsplit}`)**: `qPochhammerInf`,
  `multipliable_qPochhammerInf`, `qPochhammerInf_ne_zero`, `qPochhammerInf_mul_one_sub`,
  `qPochhammerInf_eq_prod_mul_shift`, `qPochhammerInf_div_shift_nat`,
  `qPochhammerInf_div_shift_neg_nat`, `weightW`, `prod_sub_eq_inv_weightW_mul_qPochhammer`.
- **Boundary rook-strip splitting (`Lemma \ref{gkpieri}`)**:
  `prod_mul_evalDoubleGrothendieck_of_rowLen_eq`.

## Source correspondence

- `maindraft.tex`:
  - Section 4.1, `Proposition \ref{kpieri}` and Example 4.2: `qkStripFirstRowCol`,
    `qkMOperator`, `qkMOperator_basisVec`, `qkMOperator_zero`,
    `qkMOperator_quantum_term_eq_zero_of_rowLen_lt`, `qkMOperator_gr24_00`–`qkMOperator_gr24_22`.
  - Section 4.3, `Lemma \ref{pochsplit}`: `qPochhammerInf`, `weightW`,
    `prod_sub_eq_inv_weightW_mul_qPochhammer`.
  - Section 4.3, `Lemma \ref{gkpieri}`: `prod_mul_evalDoubleGrothendieck_of_rowLen_eq`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2510_21653

open YoungDiagram

/-! ### Operator `M(z)` and the K-theoretic Pieri rule (`Proposition \ref{kpieri}`) -/

/-- Box-diagram wrapper around `stripFirstRowCol` with exposed underlying `YoungDiagram`. -/
@[expose] def qkStripFirstRowCol {k m : ℕ} (ν : BoxDiagram k m) : BoxDiagram k m :=
  ⟨stripFirstRowCol ν.1, fitsInBox_stripFirstRowCol ν.2⟩

/-- Underlying `YoungDiagram` of `qkStripFirstRowCol ν`. -/
@[simp] theorem val_qkStripFirstRowCol {k m : ℕ} (ν : BoxDiagram k m) :
    (qkStripFirstRowCol ν).1 = stripFirstRowCol ν.1 := rfl

/-- The quantum multiplication operator `M(z) = O(-1) \star` acting on
`BoxDiagram k (n - k) → K` (`Proposition \ref{kpieri}`). -/
def qkMOperator {K : Type*} [CommRing K] (k n : ℕ) (hk : k ≤ n) (u : ℕ → K) (z : K)
    (f : BoxDiagram k (n - k) → K) : BoxDiagram k (n - k) → K :=
  ∑ lam : BoxDiagram k (n - k),
    f lam • ((∏ i : Fin k, u (subsetEmb hk lam i).val) •
      ∑ ν ∈ boxRookStrips k (n - k) lam,
        (-1 : K) ^ (ν.1.card - lam.1.card) •
          (basisVec ν - z • basisVec (qkStripFirstRowCol ν)))

/-- **K-theoretic Pieri rule** (`Proposition \ref{kpieri}`): action of `M(z)` on the Schubert
structure sheaf basis element `O_lam`. -/
theorem qkMOperator_basisVec {K : Type*} [CommRing K] (k n : ℕ) (hk : k ≤ n) (u : ℕ → K) (z : K)
    (lam : BoxDiagram k (n - k)) :
    qkMOperator k n hk u z (basisVec lam) =
      (∏ i : Fin k, u (subsetEmb hk lam i).val) •
        ∑ ν ∈ boxRookStrips k (n - k) lam,
          (-1 : K) ^ (ν.1.card - lam.1.card) •
            (basisVec ν - z • basisVec (qkStripFirstRowCol ν)) := by
  classical
  rw [qkMOperator, Finset.sum_eq_single lam]
  · simp [basisVec_self]
  · intro μ _ hμ; simp [basisVec_of_ne hμ]
  · intro hmem; exact absurd (Finset.mem_univ lam) hmem

/-- At `z = 0`, `M(0)` acts as classical multiplication by `O(-1)` in `K_T(Gr(k, n))`. -/
theorem qkMOperator_zero {K : Type*} [CommRing K] (k n : ℕ) (hk : k ≤ n) (u : ℕ → K)
    (lam : BoxDiagram k (n - k)) :
    qkMOperator k n hk u 0 (basisVec lam) =
      (∏ i : Fin k, u (subsetEmb hk lam i).val) •
        ∑ ν ∈ boxRookStrips k (n - k) lam,
          (-1 : K) ^ (ν.1.card - lam.1.card) • basisVec ν := by
  simp [qkMOperator_basisVec]

private def toggleRowFn {k m : ℕ} (ν : BoxDiagram k m) (s a : ℕ) (i : Fin k) : ℕ :=
  if i.val = s then (if ν.1.rowLen s = a then a + 1 else a) else ν.1.rowLen i.val

private theorem antitone_toggleRow {k m : ℕ} (lam : BoxDiagram k m)
    {ν : BoxDiagram k m} (hν : ν ∈ boxRookStrips k m lam) {s a : ℕ}
    (hlam_s : lam.1.rowLen s = a)
    (hprev : ∀ (_ : 1 ≤ s), a + 1 ≤ lam.1.rowLen (s - 1)) :
    Antitone (toggleRowFn ν s a) := by
  have hrook := isRookStrip_iff.mp (mem_boxRookStrips_iff.mp hν)
  intro i j hij; dsimp only [toggleRowFn]; obtain ⟨_, _, hs3⟩ := hrook s
  by_cases hi : i.val = s <;> by_cases hj : j.val = s
  · simp [hi, hj]
  · simp only [hi, hj, ↓reduceIte]
    have h2 : ν.1.rowLen j.val ≤ ν.1.rowLen (s + 1) :=
      ν.1.rowLen_anti (s + 1) j.val (by omega)
    split_ifs <;> omega
  · simp only [hi, hj, ↓reduceIte]
    have h1 : a + 1 ≤ ν.1.rowLen (s - 1) := (hprev (by omega)).trans (hrook (s - 1)).1
    have h2 : ν.1.rowLen (s - 1) ≤ ν.1.rowLen i.val :=
      ν.1.rowLen_anti i.val (s - 1) (by omega)
    split_ifs <;> omega
  · simp only [hi, hj, ↓reduceIte]; exact ν.1.rowLen_anti i.val j.val hij

/-- Sign-reversing involution on `boxRookStrips k m lam` toggling row `s` between `a` and
`a + 1` whenever `lam.1.rowLen s = a` and row `s - 1` has length at least `a + 1`. -/
def toggleRow {k m : ℕ} (lam : BoxDiagram k m)
    (ν : BoxDiagram k m) (hν : ν ∈ boxRookStrips k m lam) {s a : ℕ}
    (ha_m : a + 1 ≤ m) (hlam_s : lam.1.rowLen s = a)
    (hprev : ∀ (_ : 1 ≤ s), a + 1 ≤ lam.1.rowLen (s - 1)) : BoxDiagram k m :=
  ⟨ofRowLensFin (toggleRowFn ν s a) (antitone_toggleRow lam hν hlam_s hprev),
   fitsInBox_iff.mpr ⟨colLen_zero_ofRowLensFin_le _ _, by
     rcases Nat.eq_zero_or_pos k with rfl | hk
     · exact (rowLen_ofRowLensFin_eq_zero_of_le _ _ le_rfl).trans_le (Nat.zero_le m)
     · rw [rowLen_ofRowLensFin _ (antitone_toggleRow lam hν hlam_s hprev) ⟨0, hk⟩]
       dsimp only [toggleRowFn]; have h0 := ν.rowLen_le 0; split_ifs <;> omega⟩⟩

/-- Row lengths of `toggleRow lam ν ...`. -/
theorem rowLen_toggleRow {k m : ℕ} (lam : BoxDiagram k m)
    (ν : BoxDiagram k m) (hν : ν ∈ boxRookStrips k m lam) {s a : ℕ}
    (ha_m : a + 1 ≤ m) (hlam_s : lam.1.rowLen s = a)
    (hprev : ∀ (_ : 1 ≤ s), a + 1 ≤ lam.1.rowLen (s - 1)) (i : ℕ) :
    (toggleRow lam ν hν ha_m hlam_s hprev).1.rowLen i =
      if i < k then
        (if i = s then (if ν.1.rowLen s = a then a + 1 else a) else ν.1.rowLen i)
      else 0 := by
  rw [toggleRow]
  by_cases hi : i < k
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
    simpa [toggleRowFn] using
      rowLen_ofRowLensFin _ (antitone_toggleRow lam hν hlam_s hprev) ⟨i, hi⟩
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
    exact rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hi)

private theorem toggleRow_mem {k m : ℕ} (lam : BoxDiagram k m)
    (ν : BoxDiagram k m) (hν : ν ∈ boxRookStrips k m lam) {s a : ℕ}
    (ha_m : a + 1 ≤ m) (hlam_s : lam.1.rowLen s = a)
    (hprev : ∀ (_ : 1 ≤ s), a + 1 ≤ lam.1.rowLen (s - 1)) :
    toggleRow lam ν hν ha_m hlam_s hprev ∈ boxRookStrips k m lam := by
  have hrook := isRookStrip_iff.mp (mem_boxRookStrips_iff.mp hν)
  refine mem_boxRookStrips_iff.mpr (isRookStrip_iff.mpr fun i ↦ ?_)
  rw [rowLen_toggleRow, rowLen_toggleRow]
  by_cases hik : i < k
  · obtain ⟨h1, h2, h3⟩ := hrook i
    by_cases his : i = s
    · subst his; split_ifs <;> omega
    · by_cases his1 : i + 1 = s
      · have hp : a + 1 ≤ lam.1.rowLen i := by
          simpa [show s - 1 = i by omega] using hprev (by omega)
        split_ifs <;> omega
      · split_ifs <;> omega
  · have hlam0 : lam.1.rowLen i = 0 :=
      rowLen_eq_zero_of_colLen_le (lam.colLen_zero_le.trans (Nat.not_lt.mp hik))
    split_ifs <;> omega

private theorem toggleRow_involutive {k m : ℕ} (lam : BoxDiagram k m)
    (ν : BoxDiagram k m) (hν : ν ∈ boxRookStrips k m lam) {s a : ℕ}
    (ha_m : a + 1 ≤ m) (hlam_s : lam.1.rowLen s = a)
    (hprev : ∀ (_ : 1 ≤ s), a + 1 ≤ lam.1.rowLen (s - 1)) :
    toggleRow lam (toggleRow lam ν hν ha_m hlam_s hprev)
      (toggleRow_mem lam ν hν ha_m hlam_s hprev) ha_m hlam_s hprev = ν := by
  obtain ⟨h1, h2, _⟩ := isRookStrip_iff.mp (mem_boxRookStrips_iff.mp hν) s
  apply Subtype.ext; refine rowLen_injective (funext fun i ↦ ?_)
  rw [rowLen_toggleRow]; by_cases hik : i < k
  · by_cases his : i = s
    · subst his
      simp only [rowLen_toggleRow, hik, ↓reduceIte]
      split_ifs <;> omega
    · simp only [rowLen_toggleRow, hik, his, ↓reduceIte]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hik)]
    exact (rowLen_eq_zero_of_colLen_le (ν.colLen_zero_le.trans (Nat.not_lt.mp hik))).symm

private theorem toggleRow_ne_self {k m : ℕ} (lam : BoxDiagram k m)
    (ν : BoxDiagram k m) (hν : ν ∈ boxRookStrips k m lam) {s a : ℕ} (hsk : s < k)
    (ha_m : a + 1 ≤ m) (hlam_s : lam.1.rowLen s = a)
    (hprev : ∀ (_ : 1 ≤ s), a + 1 ≤ lam.1.rowLen (s - 1)) :
    toggleRow lam ν hν ha_m hlam_s hprev ≠ ν := by
  intro heq
  have h0 := congrArg (fun μ : BoxDiagram k m ↦ μ.1.rowLen s) heq
  rw [rowLen_toggleRow, ite_eq_left_iff.mpr (fun h ↦ absurd hsk h)] at h0
  split_ifs at h0 <;> omega

/-- General sign-reversing involution cancellation over `boxRookStrips k m lam` for any
observable `g` invariant under `toggleRow`. -/
theorem sum_boxRookStrips_involution {K M : Type*} [CommRing K] [AddCommGroup M]
    [Module K M] {k m : ℕ} (lam : BoxDiagram k m) {s a : ℕ} (hsk : s < k)
    (ha_m : a + 1 ≤ m) (hlam_s : lam.1.rowLen s = a)
    (hprev : ∀ (_ : 1 ≤ s), a + 1 ≤ lam.1.rowLen (s - 1))
    (g : BoxDiagram k m → M)
    (hg : ∀ ν (hν : ν ∈ boxRookStrips k m lam),
      g (toggleRow lam ν hν ha_m hlam_s hprev) = g ν) :
    ∑ ν ∈ boxRookStrips k m lam, (-1 : K) ^ (ν.1.card - lam.1.card) • g ν = 0 := by
  refine Finset.sum_involution
    (fun ν hν ↦ toggleRow lam ν hν ha_m hlam_s hprev)
    (fun ν hν ↦ ?_)
    (fun ν hν _ ↦ toggleRow_ne_self lam ν hν hsk ha_m hlam_s hprev)
    (fun ν hν ↦ toggleRow_mem lam ν hν ha_m hlam_s hprev)
    (fun ν hν ↦ toggleRow_involutive lam ν hν ha_m hlam_s hprev)
  rw [hg ν hν]
  have hle : lam.1.card ≤ ν.1.card := Finset.card_le_card (mem_boxRookStrips_iff.mp hν).le
  have hle' : lam.1.card ≤ (toggleRow lam ν hν ha_m hlam_s hprev).1.card :=
    Finset.card_le_card (mem_boxRookStrips_iff.mp (toggleRow_mem lam ν hν ha_m hlam_s hprev)).le
  obtain ⟨hs1, hs2, _⟩ := isRookStrip_iff.mp (mem_boxRookStrips_iff.mp hν) s
  have hcard :
      (toggleRow lam ν hν ha_m hlam_s hprev).1.card + ν.1.rowLen s =
        ν.1.card + if ν.1.rowLen s = a then a + 1 else a := by
    rw [card_eq_sum_range_rowLen _ (toggleRow lam ν hν ha_m hlam_s hprev).colLen_zero_le,
      card_eq_sum_range_rowLen _ ν.colLen_zero_le,
      ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hsk),
      ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hsk)]
    have hrest :
        ∑ i ∈ (Finset.range k).erase s, (toggleRow lam ν hν ha_m hlam_s hprev).1.rowLen i =
          ∑ i ∈ (Finset.range k).erase s, ν.1.rowLen i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      obtain ⟨his, hik⟩ := Finset.mem_erase.mp hi
      rw [rowLen_toggleRow, ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_range.mp hik) h)]
      simp [his]
    rw [rowLen_toggleRow, ite_eq_left_iff.mpr (fun h ↦ absurd hsk h), hrest]
    simp only [↓reduceIte]; omega
  by_cases hs : ν.1.rowLen s = a
  · simp only [hs, ↓reduceIte] at hcard
    have hexp : (toggleRow lam ν hν ha_m hlam_s hprev).1.card - lam.1.card =
        (ν.1.card - lam.1.card) + 1 := by omega
    rw [hexp, pow_succ, mul_neg_one, neg_smul, add_neg_cancel]
  · simp only [hs, ↓reduceIte] at hcard
    have hexp : ν.1.card - lam.1.card =
        ((toggleRow lam ν hν ha_m hlam_s hprev).1.card - lam.1.card) + 1 := by omega
    rw [hexp, pow_succ, mul_neg_one, neg_smul, neg_add_cancel]

/-- When `1 ≤ k` and `lam.1.rowLen 0 < m`, any alternating sum of a function of
`qkStripFirstRowCol ν` over `boxRookStrips k m lam` cancels to zero by pairing `ν` with
`toggleRow` on row `0`. -/
theorem sum_boxRookStrips_stripFirstRowCol_eq_zero_of_rowLen_lt {K M : Type*} [CommRing K]
    [AddCommGroup M] [Module K M] {k m : ℕ} (hk : 1 ≤ k) (lam : BoxDiagram k m)
    (hrow : lam.1.rowLen 0 < m) (g : BoxDiagram k m → M) :
    ∑ ν ∈ boxRookStrips k m lam,
      (-1 : K) ^ (ν.1.card - lam.1.card) • g (qkStripFirstRowCol ν) = 0 := by
  refine sum_boxRookStrips_involution lam hk (by omega : lam.1.rowLen 0 + 1 ≤ m) rfl
    (fun h ↦ absurd h (by omega)) (fun ν ↦ g (qkStripFirstRowCol ν)) fun ν _ ↦ ?_
  congr 1; apply Subtype.ext; refine rowLen_injective (funext fun i ↦ ?_)
  dsimp only [qkStripFirstRowCol]
  rw [rowLen_stripFirstRowCol, rowLen_stripFirstRowCol, rowLen_toggleRow]
  by_cases hik : i + 1 < k
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hik h),
      ite_eq_right_iff.mpr (fun h ↦ by omega)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hik),
      rowLen_eq_zero_of_colLen_le (ν.colLen_zero_le.trans (Nat.not_lt.mp hik))]

/-- When `1 ≤ k` and `lam.1.rowLen 0 < n - k`, the `-z` quantum correction in `M(z) O_lam`
cancels to zero identically. -/
theorem qkMOperator_quantum_term_eq_zero_of_rowLen_lt {K : Type*} [CommRing K]
    (k n : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ n) (u : ℕ → K) (z : K)
    {lam : BoxDiagram k (n - k)} (hrow : lam.1.rowLen 0 < n - k) :
    qkMOperator k n hk u z (basisVec lam) = qkMOperator k n hk u 0 (basisVec lam) := by
  rw [qkMOperator_basisVec, qkMOperator_zero]; congr 1
  have hsub : ∀ ν ∈ boxRookStrips k (n - k) lam,
      (-1 : K) ^ (ν.1.card - lam.1.card) •
        (basisVec ν - z • basisVec (qkStripFirstRowCol ν)) =
      (-1 : K) ^ (ν.1.card - lam.1.card) • basisVec ν -
        z • ((-1 : K) ^ (ν.1.card - lam.1.card) • basisVec (qkStripFirstRowCol ν)) :=
    fun ν _ ↦ by
      rw [smul_sub ((-1 : K) ^ (ν.1.card - lam.1.card)) (basisVec ν : BoxDiagram k (n - k) → K)
        (z • basisVec (qkStripFirstRowCol ν)),
        smul_comm ((-1 : K) ^ (ν.1.card - lam.1.card)) z]
  rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib, ← Finset.smul_sum,
    sum_boxRookStrips_stripFirstRowCol_eq_zero_of_rowLen_lt (K := K)
      (M := BoxDiagram k (n - k) → K) hk1 lam hrow basisVec, smul_zero, sub_zero]

/-! #### Example 4.2: Action of `M(z)` on `QK_T(Gr(2, 4))` -/

private theorem gr24Antitone {a b : ℕ} (hab : b ≤ a) : Antitone ![a, b] :=
  fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all

private def gr24Box (a b : ℕ) (hab : b ≤ a) (ha : a ≤ 2) : BoxDiagram 2 (4 - 2) :=
  ⟨ofRowLensFin ![a, b] (gr24Antitone hab),
   fitsInBox_iff.mpr ⟨colLen_zero_ofRowLensFin_le _ _, by
     have h0 := rowLen_ofRowLensFin ![a, b] (gr24Antitone hab) ⟨0, by omega⟩
     simpa using h0.trans_le ha⟩⟩

private theorem rowLen_gr24Box_zero {a b : ℕ} (hab : b ≤ a) (ha : a ≤ 2) :
    (gr24Box a b hab ha).1.rowLen 0 = a := by
  simpa [gr24Box] using rowLen_ofRowLensFin ![a, b] (gr24Antitone hab) ⟨0, by omega⟩

private theorem rowLen_gr24Box_one {a b : ℕ} (hab : b ≤ a) (ha : a ≤ 2) :
    (gr24Box a b hab ha).1.rowLen 1 = b := by
  simpa [gr24Box] using rowLen_ofRowLensFin ![a, b] (gr24Antitone hab) ⟨1, by omega⟩

private theorem card_gr24Box {a b : ℕ} (hab : b ≤ a) (ha : a ≤ 2) :
    (gr24Box a b hab ha).1.card = a + b := by
  change (ofRowLensFin ![a, b] (gr24Antitone hab)).card = a + b
  rw [card_ofRowLensFin, Fin.sum_univ_two]; rfl

private theorem gr24Part_eq_box {μ : BoxDiagram 2 (4 - 2)} {a b : ℕ} (hab : b ≤ a) (ha : a ≤ 2)
    (hsub : subsetFinset (by omega : 2 ≤ 4) μ =
      ({⟨b, by omega⟩, ⟨a + 1, by omega⟩} : Finset (Fin 4))) :
    μ = gr24Box a b hab ha := by
  apply subsetFinset_injective (by omega : 2 ≤ 4); rw [hsub]
  ext x; rw [mem_subsetFinset_iff]
  refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · exact ⟨0, Fin.ext (by simp [coe_subsetEmb_apply, rowLen_gr24Box_one])⟩
    · exact ⟨1, Fin.ext (by simp [coe_subsetEmb_apply, rowLen_gr24Box_zero])⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hi ⊢
    fin_cases i <;>
      simp [coe_subsetEmb_apply, rowLen_gr24Box_zero, rowLen_gr24Box_one] at hi <;> omega

private theorem gr24Part00_eq : gr24Part00 = gr24Box 0 0 le_rfl (by decide) :=
  gr24Part_eq_box le_rfl (by decide) subsetFinset_gr24Part00
private theorem gr24Part10_eq : gr24Part10 = gr24Box 1 0 (by decide) (by decide) :=
  gr24Part_eq_box (by decide) (by decide) subsetFinset_gr24Part10
private theorem gr24Part11_eq : gr24Part11 = gr24Box 1 1 le_rfl (by decide) :=
  gr24Part_eq_box le_rfl (by decide) subsetFinset_gr24Part11
private theorem gr24Part20_eq : gr24Part20 = gr24Box 2 0 (by decide) le_rfl :=
  gr24Part_eq_box (by decide) le_rfl subsetFinset_gr24Part20
private theorem gr24Part21_eq : gr24Part21 = gr24Box 2 1 (by decide) le_rfl :=
  gr24Part_eq_box (by decide) le_rfl subsetFinset_gr24Part21
private theorem gr24Part22_eq : gr24Part22 = gr24Box 2 2 le_rfl le_rfl :=
  gr24Part_eq_box le_rfl le_rfl subsetFinset_gr24Part22

private theorem eq_gr24Part_of_rowLens {ν : BoxDiagram 2 (4 - 2)}
    {a b : ℕ} (ha : ν.1.rowLen 0 = a) (hb : ν.1.rowLen 1 = b) :
    ν = if a = 0 then gr24Part00
      else if a = 1 then (if b = 0 then gr24Part10 else gr24Part11)
      else if b = 0 then gr24Part20 else if b = 1 then gr24Part21 else gr24Part22 := by
  have ha_le : a ≤ 2 := by rw [← ha]; exact ν.rowLen_le 0
  have hb_le : b ≤ a := by rw [← ha, ← hb]; exact ν.1.rowLen_anti 0 1 (Nat.zero_le 1)
  have hmk : ∀ (x y : ℕ) (hxy : y ≤ x) (hx : x ≤ 2),
      ν.1.rowLen 0 = x → ν.1.rowLen 1 = y → ν = gr24Box x y hxy hx := by
    intro x y hxy hx hx0 hy0
    apply Subtype.ext; refine rowLen_injective (funext fun i ↦ ?_)
    match i with
    | 0 => rw [hx0, rowLen_gr24Box_zero]
    | 1 => rw [hy0, rowLen_gr24Box_one]
    | i + 2 =>
      rw [rowLen_eq_zero_of_colLen_le (ν.colLen_zero_le.trans (by omega)),
        rowLen_eq_zero_of_colLen_le ((gr24Box x y hxy hx).colLen_zero_le.trans (by omega))]
  interval_cases a <;> interval_cases b <;> simp only [↓reduceIte, one_ne_zero,
    OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
  · exact (hmk 0 0 le_rfl (by decide) ha hb).trans gr24Part00_eq.symm
  · exact (hmk 1 0 (by decide) (by decide) ha hb).trans gr24Part10_eq.symm
  · exact (hmk 1 1 le_rfl (by decide) ha hb).trans gr24Part11_eq.symm
  · exact (hmk 2 0 (by decide) le_rfl ha hb).trans gr24Part20_eq.symm
  · exact (hmk 2 1 (by decide) le_rfl ha hb).trans gr24Part21_eq.symm
  · exact (hmk 2 2 le_rfl le_rfl ha hb).trans gr24Part22_eq.symm

private theorem isRookStrip_gr24Box_iff {a b a' b' : ℕ}
    (hab : b ≤ a) (ha : a ≤ 2) (hab' : b' ≤ a') (ha' : a' ≤ 2) :
    IsRookStrip (gr24Box a' b' hab' ha').1 (gr24Box a b hab ha).1 ↔
      a ≤ a' ∧ a' ≤ a + 1 ∧ b' ≤ a ∧ b ≤ b' ∧ b' ≤ b + 1 := by
  rw [isRookStrip_iff]; refine ⟨fun h ↦ ?_, fun h i ↦ ?_⟩
  · have h0 := h 0; have h1 := h 1
    rw [rowLen_gr24Box_zero, rowLen_gr24Box_zero, rowLen_gr24Box_one] at h0
    rw [rowLen_gr24Box_one, rowLen_gr24Box_one] at h1
    exact ⟨h0.1, h0.2.1, h0.2.2, h1.1, h1.2.1⟩
  · match i with
    | 0 => simp [rowLen_gr24Box_zero, rowLen_gr24Box_one]; omega
    | 1 =>
      have h0 : (gr24Box a' b' hab' ha').1.rowLen 2 = 0 :=
        rowLen_eq_zero_of_colLen_le ((gr24Box a' b' hab' ha').colLen_zero_le.trans le_rfl)
      simp [rowLen_gr24Box_one, h0]; omega
    | i + 2 =>
      have h1 : (gr24Box a' b' hab' ha').1.rowLen (i + 2) = 0 :=
        rowLen_eq_zero_of_colLen_le ((gr24Box a' b' hab' ha').colLen_zero_le.trans (by omega))
      have h2 : (gr24Box a' b' hab' ha').1.rowLen (i + 3) = 0 :=
        rowLen_eq_zero_of_colLen_le ((gr24Box a' b' hab' ha').colLen_zero_le.trans (by omega))
      have h3 : (gr24Box a b hab ha).1.rowLen (i + 2) = 0 :=
        rowLen_eq_zero_of_colLen_le ((gr24Box a b hab ha).colLen_zero_le.trans (by omega))
      simp [h1, h2, h3]

private theorem gr24Box_ne_of_ne {a b a' b' : ℕ}
    {hab : b ≤ a} {ha : a ≤ 2} {hab' : b' ≤ a'} {ha' : a' ≤ 2} (hne : a ≠ a' ∨ b ≠ b') :
    gr24Box a b hab ha ≠ gr24Box a' b' hab' ha' := by
  intro heq
  rcases hne with ha_ne | hb_ne
  · have h := congrArg (fun μ : BoxDiagram 2 (4 - 2) ↦ μ.1.rowLen 0) heq
    rw [rowLen_gr24Box_zero, rowLen_gr24Box_zero] at h; exact ha_ne h
  · have h := congrArg (fun μ : BoxDiagram 2 (4 - 2) ↦ μ.1.rowLen 1) heq
    rw [rowLen_gr24Box_one, rowLen_gr24Box_one] at h; exact hb_ne h

private theorem uProd_gr24 {K : Type*} [CommRing K] (u : ℕ → K) (lam : BoxDiagram 2 (4 - 2)) :
    (∏ i : Fin 2, u (subsetEmb (by omega : 2 ≤ 4) lam i).val) =
      u (lam.1.rowLen 1) * u (lam.1.rowLen 0 + 1) := by
  rw [Fin.prod_univ_two]; simp [coe_subsetEmb_apply]

private theorem strip_gr24Box {a b : ℕ} (hab : b ≤ a) (ha : a ≤ 2) :
    qkStripFirstRowCol (gr24Box a b hab ha) =
      if b ≤ 1 then gr24Part00 else gr24Part10 := by
  have hr0 : (qkStripFirstRowCol (gr24Box a b hab ha)).1.rowLen 0 = b - 1 := by
    dsimp only [qkStripFirstRowCol]; rw [rowLen_stripFirstRowCol, rowLen_gr24Box_one]
  have hr1 : (qkStripFirstRowCol (gr24Box a b hab ha)).1.rowLen 1 = 0 := by
    dsimp only [qkStripFirstRowCol]
    rw [rowLen_stripFirstRowCol,
      rowLen_eq_zero_of_colLen_le ((gr24Box a b hab ha).colLen_zero_le.trans le_rfl)]
  have h := eq_gr24Part_of_rowLens hr0 hr1
  have hb2 : b ≤ 2 := hab.trans ha
  interval_cases b
  · exact h.trans (by simp)
  · exact h.trans (by simp)
  · exact h.trans (by simp)

private theorem boxRookStrips_gr24Box_eq {a b : ℕ} (hab : b ≤ a) (ha : a ≤ 2) :
    boxRookStrips 2 (4 - 2) (gr24Box a b hab ha) =
      ({gr24Part00, gr24Part10, gr24Part11, gr24Part20, gr24Part21, gr24Part22} :
        Finset (BoxDiagram 2 (4 - 2))).filter fun ν ↦
        a ≤ ν.1.rowLen 0 ∧ ν.1.rowLen 0 ≤ a + 1 ∧ ν.1.rowLen 1 ≤ a ∧
        b ≤ ν.1.rowLen 1 ∧ ν.1.rowLen 1 ≤ b + 1 := by
  ext ν; rw [mem_boxRookStrips_iff, Finset.mem_filter]
  have h := eq_gr24Part_of_rowLens (ν := ν) rfl rfl
  split_ifs at h <;> subst h <;>
    simp only [gr24Part00_eq, gr24Part10_eq, gr24Part11_eq, gr24Part20_eq, gr24Part21_eq,
      gr24Part22_eq, isRookStrip_gr24Box_iff, rowLen_gr24Box_zero, rowLen_gr24Box_one,
      Finset.mem_insert, Finset.mem_singleton, true_or, or_true, true_and]

private theorem gr24_le00 : (0 : ℕ) ≤ 0 := by decide
private theorem gr24_le01 : (0 : ℕ) ≤ 1 := by decide
private theorem gr24_le02 : (0 : ℕ) ≤ 2 := by decide
private theorem gr24_le03 : (0 : ℕ) ≤ 3 := by decide
private theorem gr24_le11 : (1 : ℕ) ≤ 1 := by decide
private theorem gr24_le12 : (1 : ℕ) ≤ 2 := by decide
private theorem gr24_le13 : (1 : ℕ) ≤ 3 := by decide
private theorem gr24_le22 : (2 : ℕ) ≤ 2 := by decide
private theorem gr24_le23 : (2 : ℕ) ≤ 3 := by decide
private theorem gr24_nle10 : ¬ ((1 : ℕ) ≤ 0) := by decide
private theorem gr24_nle20 : ¬ ((2 : ℕ) ≤ 0) := by decide
private theorem gr24_nle21 : ¬ ((2 : ℕ) ≤ 1) := by decide

/-- Example 4.2 (1): `M(z) O_{(0,0)} = u_0 u_1 (O_{(0,0)} - O_{(1,0)})`. -/
theorem qkMOperator_gr24_00 {K : Type*} [CommRing K] (u : ℕ → K) (z : K) :
    qkMOperator 2 4 (by omega) u z (basisVec gr24Part00) =
      (u 0 * u 1) • (basisVec gr24Part00 - basisVec gr24Part10) := by
  have hrow : gr24Part00.1.rowLen 0 < 4 - 2 := by rw [gr24Part00_eq, rowLen_gr24Box_zero]; omega
  rw [qkMOperator_quantum_term_eq_zero_of_rowLen_lt 2 4 (by omega) (by omega) u z hrow,
    qkMOperator_zero, uProd_gr24, gr24Part00_eq, rowLen_gr24Box_zero, rowLen_gr24Box_one,
    Nat.zero_add, boxRookStrips_gr24Box_eq]
  simp only [Finset.filter_insert, Finset.filter_singleton, gr24Part00_eq, gr24Part10_eq,
    gr24Part11_eq, gr24Part20_eq, gr24Part21_eq, gr24Part22_eq, rowLen_gr24Box_zero,
    rowLen_gr24Box_one, Nat.zero_add, gr24_le00, gr24_le01, gr24_le11, gr24_nle10, gr24_nle20,
    gr24_nle21, ↓reduceIte, and_self, and_false, and_true]
  rw [Finset.sum_insert (by
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false]
      exact gr24Box_ne_of_ne (by omega)),
    Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
  simp [card_gr24Box, sub_eq_add_neg]

/-- Example 4.2 (2):
`M(z) O_{(1,0)} = u_0 u_2 (O_{(1,0)} - O_{(2,0)} - O_{(1,1)} + O_{(2,1)})`. -/
theorem qkMOperator_gr24_10 {K : Type*} [CommRing K] (u : ℕ → K) (z : K) :
    qkMOperator 2 4 (by omega) u z (basisVec gr24Part10) =
      (u 0 * u 2) •
        (basisVec gr24Part10 - basisVec gr24Part20 -
          basisVec gr24Part11 + basisVec gr24Part21) := by
  have hrow : gr24Part10.1.rowLen 0 < 4 - 2 := by
    rw [gr24Part10_eq, rowLen_gr24Box_zero]; omega
  rw [qkMOperator_quantum_term_eq_zero_of_rowLen_lt 2 4 (by omega) (by omega) u z hrow,
    qkMOperator_zero, uProd_gr24, gr24Part10_eq, rowLen_gr24Box_zero, rowLen_gr24Box_one,
    boxRookStrips_gr24Box_eq]
  simp only [Finset.filter_insert, Finset.filter_singleton, gr24Part00_eq, gr24Part10_eq,
    gr24Part11_eq, gr24Part20_eq, gr24Part21_eq, gr24Part22_eq, rowLen_gr24Box_zero,
    rowLen_gr24Box_one, Nat.reduceAdd, gr24_le00, gr24_le01, gr24_le02, gr24_le11, gr24_le12,
    gr24_le22, gr24_nle10, gr24_nle21, ↓reduceIte, and_self, and_false, and_true]
  have hne1 : gr24Box 1 0 (by decide) (by decide) ∉
      (insert (gr24Box 1 1 le_rfl (by decide))
        (insert (gr24Box 2 0 (by decide) le_rfl)
          (insert (gr24Box 2 1 (by decide) le_rfl) ∅)) :
        Finset (BoxDiagram 2 (4 - 2))) := by
    simp only [Finset.mem_insert, Finset.notMem_empty, or_false]; rintro (h | h | h) <;>
      exact absurd h (gr24Box_ne_of_ne (by omega))
  have hne2 : gr24Box 1 1 le_rfl (by decide) ∉
      (insert (gr24Box 2 0 (by decide) le_rfl)
        (insert (gr24Box 2 1 (by decide) le_rfl) ∅) :
        Finset (BoxDiagram 2 (4 - 2))) := by
    simp only [Finset.mem_insert, Finset.notMem_empty, or_false]; rintro (h | h) <;>
      exact absurd h (gr24Box_ne_of_ne (by omega))
  have hne3 : gr24Box 2 0 (by decide) le_rfl ∉
      (insert (gr24Box 2 1 (by decide) le_rfl) ∅ :
        Finset (BoxDiagram 2 (4 - 2))) := by
    simp only [Finset.mem_insert, Finset.notMem_empty, or_false]
    exact gr24Box_ne_of_ne (by omega)
  rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_insert hne3,
    Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
  simp only [card_gr24Box, Nat.sub_self, pow_zero, one_smul, show 2 + 0 - 1 = 1 by decide,
    show 2 + 1 - 1 = 2 by decide, pow_one, neg_one_sq, neg_one_smul]
  abel_nf

/-- Example 4.2 (3): `M(z) O_{(1,1)} = u_1 u_2 (O_{(1,1)} - O_{(2,1)})`. -/
theorem qkMOperator_gr24_11 {K : Type*} [CommRing K] (u : ℕ → K) (z : K) :
    qkMOperator 2 4 (by omega) u z (basisVec gr24Part11) =
      (u 1 * u 2) • (basisVec gr24Part11 - basisVec gr24Part21) := by
  have hrow : gr24Part11.1.rowLen 0 < 4 - 2 := by rw [gr24Part11_eq, rowLen_gr24Box_zero]; omega
  rw [qkMOperator_quantum_term_eq_zero_of_rowLen_lt 2 4 (by omega) (by omega) u z hrow,
    qkMOperator_zero, uProd_gr24, gr24Part11_eq, rowLen_gr24Box_zero, rowLen_gr24Box_one,
    boxRookStrips_gr24Box_eq]
  simp only [Finset.filter_insert, Finset.filter_singleton, gr24Part00_eq, gr24Part10_eq,
    gr24Part11_eq, gr24Part20_eq, gr24Part21_eq, gr24Part22_eq, rowLen_gr24Box_zero,
    rowLen_gr24Box_one, Nat.reduceAdd, Nat.zero_le, gr24_le11, gr24_le12, gr24_le22,
    gr24_nle10, gr24_nle21, ↓reduceIte, and_self, and_false, and_true]
  rw [Finset.sum_insert (by
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false]
      exact gr24Box_ne_of_ne (by omega)),
    Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
  simp [card_gr24Box, sub_eq_add_neg]

/-- Example 4.2 (4): `M(z) O_{(2,0)} = u_0 u_3 (O_{(2,0)} - O_{(2,1)})`. -/
theorem qkMOperator_gr24_20 {K : Type*} [CommRing K] (u : ℕ → K) (z : K) :
    qkMOperator 2 4 (by omega) u z (basisVec gr24Part20) =
      (u 0 * u 3) • (basisVec gr24Part20 - basisVec gr24Part21) := by
  rw [qkMOperator_basisVec, uProd_gr24, gr24Part20_eq, rowLen_gr24Box_zero, rowLen_gr24Box_one,
    boxRookStrips_gr24Box_eq]
  simp only [Finset.filter_insert, Finset.filter_singleton, gr24Part00_eq, gr24Part10_eq,
    gr24Part11_eq, gr24Part20_eq, gr24Part21_eq, gr24Part22_eq, rowLen_gr24Box_zero,
    rowLen_gr24Box_one, Nat.reduceAdd, gr24_le00, gr24_le01, gr24_le02, gr24_le11, gr24_le12,
    gr24_le22, gr24_le23, gr24_nle20, gr24_nle21, ↓reduceIte, and_self, false_and, and_false,
    and_true]
  rw [Finset.sum_insert (by
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false]
      exact gr24Box_ne_of_ne (by omega)),
    Finset.sum_insert (Finset.notMem_empty _), Finset.sum_empty, add_zero]
  simp only [card_gr24Box, strip_gr24Box, Nat.zero_le, ↓reduceIte, Nat.le_refl, Nat.sub_self,
    pow_zero, one_smul, show 2 + 1 - 2 = 1 by decide, pow_one, neg_one_smul]
  abel_nf

/-- Example 4.2 (5):
`M(z) O_{(2,1)} = u_1 u_3 (O_{(2,1)} - O_{(2,2)} - z O_{(0,0)} + z O_{(1,0)})`. -/
theorem qkMOperator_gr24_21 {K : Type*} [CommRing K] (u : ℕ → K) (z : K) :
    qkMOperator 2 4 (by omega) u z (basisVec gr24Part21) =
      (u 1 * u 3) •
        (basisVec gr24Part21 - basisVec gr24Part22 -
          z • basisVec gr24Part00 + z • basisVec gr24Part10) := by
  rw [qkMOperator_basisVec, uProd_gr24, gr24Part21_eq, rowLen_gr24Box_zero, rowLen_gr24Box_one,
    boxRookStrips_gr24Box_eq]
  simp only [Finset.filter_insert, Finset.filter_singleton, gr24Part00_eq, gr24Part10_eq,
    gr24Part11_eq, gr24Part20_eq, gr24Part21_eq, gr24Part22_eq, rowLen_gr24Box_zero,
    rowLen_gr24Box_one, Nat.reduceAdd, gr24_le02, gr24_le11, gr24_le12, gr24_le22, gr24_le23,
    gr24_nle10, gr24_nle20, gr24_nle21, ↓reduceIte, and_self, false_and, and_false, and_true]
  rw [Finset.sum_insert (by
      simp only [Finset.mem_singleton]
      exact gr24Box_ne_of_ne (by omega)),
    Finset.sum_singleton]
  simp only [card_gr24Box, strip_gr24Box, gr24Part00_eq, gr24Part10_eq, Nat.le_refl, ↓reduceIte,
    show ¬ (2 ≤ 1) by omega, Nat.sub_self, pow_zero, one_smul, show 2 + 2 - 3 = 1 by decide,
    pow_one, neg_one_smul]
  abel_nf

/-- Example 4.2 (6): `M(z) O_{(2,2)} = u_2 u_3 (O_{(2,2)} - z O_{(1,0)})`. -/
theorem qkMOperator_gr24_22 {K : Type*} [CommRing K] (u : ℕ → K) (z : K) :
    qkMOperator 2 4 (by omega) u z (basisVec gr24Part22) =
      (u 2 * u 3) • (basisVec gr24Part22 - z • basisVec gr24Part10) := by
  rw [qkMOperator_basisVec, uProd_gr24, gr24Part22_eq, rowLen_gr24Box_zero, rowLen_gr24Box_one,
    boxRookStrips_gr24Box_eq]
  simp only [Finset.filter_insert, Finset.filter_singleton, gr24Part00_eq, gr24Part10_eq,
    gr24Part11_eq, gr24Part20_eq, gr24Part21_eq, gr24Part22_eq, rowLen_gr24Box_zero,
    rowLen_gr24Box_one, Nat.reduceAdd, gr24_le02, gr24_le03, gr24_le12, gr24_le13, gr24_le22,
    gr24_le23, gr24_nle20, gr24_nle21, ↓reduceIte, and_self, false_and, and_false]
  rw [Finset.sum_singleton]
  simp [card_gr24Box, strip_gr24Box, gr24Part10_eq]

/-! ### `q`-Pochhammer product and splitting identity (`Lemma \ref{pochsplit}`) -/

/-- The infinite `q`-Pochhammer symbol `(x q, q)_∞ = ∏_{a = 1}^∞ (1 - x q^a)`
(`Lemma \ref{pochsplit}`). -/
noncomputable def qPochhammerInf (x q : ℂ) : ℂ :=
  ∏' a : ℕ, (1 - x * q ^ (a + 1))

/-- Unfolds `qPochhammerInf x q` into the infinite product `∏' a : ℕ, (1 - x * q ^ (a + 1))`. -/
theorem qPochhammerInf_def (x q : ℂ) :
    qPochhammerInf x q = ∏' a : ℕ, (1 - x * q ^ (a + 1)) :=
  (rfl)

/-- For `‖q‖ < 1`, the infinite `q`-Pochhammer product `(x q, q)_∞` converges (`Multipliable`). -/
theorem multipliable_qPochhammerInf (x : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    Multipliable fun a : ℕ ↦ 1 - x * q ^ (a + 1) := by
  simpa only [mul_comm x] using TauCeti.multipliable_one_sub_pow_mul hq x

/-- For `‖q‖ < 1`, `(x q, q)_∞ ≠ 0` whenever every factor `1 - x q^{a + 1}` is nonzero. -/
theorem qPochhammerInf_ne_zero {x q : ℂ} (hq : ‖q‖ < 1) (hx : ∀ a : ℕ, x * q ^ (a + 1) ≠ 1) :
    qPochhammerInf x q ≠ 0 := by
  have h := TauCeti.tprod_one_sub_pow_mul_ne_zero (w := x) hq fun a heq ↦
    hx a (by rw [mul_comm, sub_eq_zero] at heq; exact heq.symm)
  simpa only [qPochhammerInf, mul_comm x] using h

/-- Fundamental `q`-shift identity `(1 - x q) (x q^2, q)_∞ = (x q, q)_∞` for `‖q‖ < 1`. -/
theorem qPochhammerInf_mul_one_sub (x : ℂ) {q : ℂ} (hq : ‖q‖ < 1) :
    (1 - x * q) * qPochhammerInf (x * q) q = qPochhammerInf x q := by
  have h := TauCeti.tprod_one_sub_pow_mul_eq hq x
  simpa only [qPochhammerInf, mul_comm q x, mul_comm (q ^ _) _] using h.symm

/-- Iterated `ℕ`-shift identity `(x q, q)_∞ = (∏_{r < d} (1 - x q^{r + 1})) (x q^{d+1}, q)_∞`. -/
theorem qPochhammerInf_eq_prod_mul_shift (x : ℂ) {q : ℂ} (hq : ‖q‖ < 1) (d : ℕ) :
    qPochhammerInf x q =
      (∏ r ∈ Finset.range d, (1 - x * q ^ (r + 1))) * qPochhammerInf (x * q ^ d) q := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [ih, Finset.prod_range_succ, mul_assoc, ← qPochhammerInf_mul_one_sub (x * q ^ d) hq,
      pow_succ, ← mul_assoc, mul_assoc x (q ^ d) q]
    ring

/-- Quotient form of the `ℕ`-shift identity for `qPochhammerInf`. -/
theorem qPochhammerInf_div_shift_nat {x q : ℂ} (hq : ‖q‖ < 1) (d : ℕ)
    (hd : ∀ a : ℕ, x * q ^ (d + a + 1) ≠ 1) :
    qPochhammerInf x q / qPochhammerInf (x * q ^ d) q =
      ∏ r ∈ Finset.range d, (1 - x * q ^ (r + 1)) := by
  have hne : qPochhammerInf (x * q ^ d) q ≠ 0 :=
    qPochhammerInf_ne_zero hq fun a ↦ by
      simpa only [mul_assoc, ← pow_add, Nat.add_assoc] using hd a
  rw [qPochhammerInf_eq_prod_mul_shift x hq d, mul_div_cancel_right₀ _ hne]

/-- Quotient form of the negative-integer shift identity for `qPochhammerInf`. -/
theorem qPochhammerInf_div_shift_neg_nat {x q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (d : ℕ)
    (hx : ∀ a : ℕ, x * q ^ (a + 1) ≠ 1) :
    qPochhammerInf x q / qPochhammerInf (x * q ^ (-(d : ℤ))) q =
      (∏ r ∈ Finset.range d, (1 - x * q ^ (-(d : ℤ) + (r + 1 : ℤ))))⁻¹ := by
  have hshift : (x * q ^ (-(d : ℤ))) * q ^ d = x := by
    rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ hq0, neg_add_cancel, zpow_zero, mul_one]
  have heq := qPochhammerInf_eq_prod_mul_shift (x * q ^ (-(d : ℤ))) hq d
  rw [hshift] at heq
  have hprod_eq :
      (∏ r ∈ Finset.range d, (1 - (x * q ^ (-(d : ℤ))) * q ^ (r + 1))) =
        ∏ r ∈ Finset.range d, (1 - x * q ^ (-(d : ℤ) + (r + 1 : ℤ))) :=
    Finset.prod_congr rfl fun r _ ↦ by
      rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ hq0, Nat.cast_add, Nat.cast_one]
  rw [hprod_eq] at heq
  rw [heq, div_mul_eq_div_div, div_right_comm, div_self (qPochhammerInf_ne_zero hq hx), one_div]

private theorem int_tri_succ (m : ℤ) : (m + 1) * (m + 1 - 1) / 2 = m * (m - 1) / 2 + m := by
  have h : (m + 1) * (m + 1 - 1) = m * (m - 1) + m * 2 := by ring
  rw [h, Int.add_mul_ediv_right _ _ (by decide)]

private theorem prod_one_sub_nat_identity {y q : ℂ} (hy0 : y ≠ 0) (hq0 : q ≠ 0) (n : ℕ) :
    (1 - y) * (∏ r ∈ Finset.range n, (1 - y * q ^ (r + 1))) =
      (1 - y * q ^ n) * (-y) ^ n * q ^ ((n : ℤ) * ((n : ℤ) - 1) / 2) *
        ∏ r ∈ Finset.range n, (1 - y⁻¹ * q ^ (-(r : ℤ))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, Finset.prod_range_succ]
    have hqinv : q ^ (-(n : ℤ)) * q ^ (n : ℤ) = 1 := by
      rw [← zpow_add₀ hq0, neg_add_cancel, zpow_zero]
    have hstep : 1 - y⁻¹ * q ^ (-(n : ℤ)) = (-y⁻¹ * q ^ (-(n : ℤ))) * (1 - y * q ^ n) := by
      rw [← zpow_natCast]
      calc
        1 - y⁻¹ * q ^ (-(n : ℤ))
          = (y⁻¹ * y) * (q ^ (-(n : ℤ)) * q ^ (n : ℤ)) - y⁻¹ * q ^ (-(n : ℤ)) := by
              rw [inv_mul_cancel₀ hy0, hqinv, mul_one]
        _ = (-y⁻¹ * q ^ (-(n : ℤ))) * (1 - y * q ^ n) := by rw [zpow_natCast]; ring
    have hexp : (((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - 1) / 2) =
        ((n : ℤ) * ((n : ℤ) - 1) / 2) + (n : ℤ) := by
      push_cast; exact int_tri_succ (n : ℤ)
    rw [hstep, hexp, zpow_add₀ hq0, pow_succ, zpow_natCast]
    have h1 : (-y⁻¹ * q ^ (-(n : ℤ))) * (-y) * q ^ n = 1 := by
      rw [← zpow_natCast]
      calc
        (-y⁻¹ * q ^ (-(n : ℤ))) * (-y) * q ^ (n : ℤ)
          = (y⁻¹ * y) * (q ^ (-(n : ℤ)) * q ^ (n : ℤ)) := by ring
        _ = 1 := by rw [inv_mul_cancel₀ hy0, hqinv, mul_one]
    set E : ℤ := (n : ℤ) * ((n : ℤ) - 1) / 2
    calc
      (1 - y * q ^ n) * (-y) ^ n * q ^ E *
          (∏ r ∈ Finset.range n, (1 - y⁻¹ * q ^ (-(r : ℤ)))) * (1 - y * q ^ (n + 1))
        = (1 - y * q ^ n) * (-y) ^ n * q ^ E *
            (∏ r ∈ Finset.range n, (1 - y⁻¹ * q ^ (-(r : ℤ)))) * (1 - y * q ^ (n + 1)) *
            ((-y⁻¹ * q ^ (-(n : ℤ))) * (-y) * q ^ n) := by rw [h1, mul_one]
      _ = _ := by ring

private theorem qPochPairRatio_nat {y q : ℂ} (hy0 : y ≠ 0) (hy1 : y ≠ 1)
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (n : ℕ)
    (hm : ∀ a : ℕ, (y * q ^ (n : ℤ)) * q ^ (a + 1) ≠ 1 ∧ (y⁻¹ * q ^ (-(n : ℤ))) * q ^ (a + 1) ≠ 1) :
    (qPochhammerInf y q / qPochhammerInf (y * q ^ (n : ℤ)) q) *
        (qPochhammerInf y⁻¹ q / qPochhammerInf (y⁻¹ * q ^ (-(n : ℤ))) q) =
      ((1 - y * q ^ (n : ℤ)) / (1 - y)) * (-y) ^ (n : ℤ) * q ^ ((n : ℤ) * ((n : ℤ) - 1) / 2) := by
  have hy_sub : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy1)
  have hd1 : ∀ a : ℕ, y * q ^ (n + a + 1) ≠ 1 := fun a ↦ by
    have h := (hm a).1; rw [zpow_natCast, mul_assoc, ← pow_add] at h
    rw [show n + a + 1 = n + (a + 1) by omega]; exact h
  have hd2 : ∀ r ∈ Finset.range n, y⁻¹ * q ^ (-(n : ℤ) + (r + 1 : ℤ)) ≠ 1 := fun r _ ↦ by
    have h := (hm r).2
    rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ hq0, Nat.cast_add, Nat.cast_one] at h
    exact h
  have hx2 : ∀ a : ℕ, y⁻¹ * q ^ (a + 1) ≠ 1 := fun a ↦ by
    have h := (hm (n + a)).2
    have harg : y⁻¹ * q ^ (a + 1) = (y⁻¹ * q ^ (-(n : ℤ))) * q ^ (n + a + 1) := by
      rw [← zpow_natCast, ← zpow_natCast, mul_assoc, ← zpow_add₀ hq0]
      congr 2; rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]; omega
    rwa [harg]
  rw [zpow_natCast, qPochhammerInf_div_shift_nat hq n hd1,
    qPochhammerInf_div_shift_neg_nat hq hq0 n hx2]
  have hrefl :
      (∏ r ∈ Finset.range n, (1 - y⁻¹ * q ^ (-(n : ℤ) + (r + 1 : ℤ)))) =
        ∏ r ∈ Finset.range n, (1 - y⁻¹ * q ^ (-(r : ℤ))) := by
    rw [← Finset.prod_range_reflect]; refine Finset.prod_congr rfl fun r hr ↦ ?_
    have hr' := Finset.mem_range.mp hr
    congr 3
    rw [Nat.cast_sub (by omega : r ≤ n - 1), Nat.cast_pred (by omega : 0 < n)]
    omega
  rw [hrefl]
  have hprod_ne : (∏ r ∈ Finset.range n, (1 - y⁻¹ * q ^ (-(r : ℤ)))) ≠ 0 := by
    rw [← hrefl]
    exact Finset.prod_ne_zero_iff.mpr fun r hr ↦ sub_ne_zero.mpr (Ne.symm (hd2 r hr))
  rw [← div_eq_mul_inv, div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_eq_div_iff hprod_ne hy_sub, zpow_natCast]
  calc
    (∏ r ∈ Finset.range n, (1 - y * q ^ (r + 1))) * (1 - y)
      = (1 - y) * (∏ r ∈ Finset.range n, (1 - y * q ^ (r + 1))) := by ring
    _ = _ := prod_one_sub_nat_identity hy0 hq0 n

private theorem qPochPairRatio_eq {y q : ℂ} (hy0 : y ≠ 0) (hy1 : y ≠ 1)
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (m : ℤ)
    (hm : ∀ a : ℕ, (y * q ^ m) * q ^ (a + 1) ≠ 1 ∧ (y⁻¹ * q ^ (-m)) * q ^ (a + 1) ≠ 1) :
    (qPochhammerInf y q / qPochhammerInf (y * q ^ m) q) *
        (qPochhammerInf y⁻¹ q / qPochhammerInf (y⁻¹ * q ^ (-m)) q) =
      ((1 - y * q ^ m) / (1 - y)) * (-y) ^ m * q ^ (m * (m - 1) / 2) := by
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · exact qPochPairRatio_nat hy0 hy1 hq hq0 n hm
  · have hyinv0 : y⁻¹ ≠ 0 := inv_ne_zero hy0
    have hyinv1 : y⁻¹ ≠ 1 := fun h ↦ hy1 (inv_injective (h.trans inv_one.symm))
    have hm' : ∀ a : ℕ,
        (y⁻¹ * q ^ (n : ℤ)) * q ^ (a + 1) ≠ 1 ∧
        ((y⁻¹)⁻¹ * q ^ (-(n : ℤ))) * q ^ (a + 1) ≠ 1 := fun a ↦ by
      rw [inv_inv]; exact ⟨by simpa using (hm a).2, (hm a).1⟩
    have h := qPochPairRatio_nat hyinv0 hyinv1 hq hq0 n hm'
    rw [inv_inv] at h
    have hlhs :
        (qPochhammerInf y q / qPochhammerInf (y * q ^ (-(n : ℤ))) q) *
          (qPochhammerInf y⁻¹ q / qPochhammerInf (y⁻¹ * q ^ (-(-(n : ℤ)))) q) =
        (qPochhammerInf y⁻¹ q / qPochhammerInf (y⁻¹ * q ^ (n : ℤ)) q) *
          (qPochhammerInf y q / qPochhammerInf (y * q ^ (-(n : ℤ))) q) := by
      rw [neg_neg, mul_comm]
    rw [hlhs, h]
    have hy_sub : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy1)
    have hyinv_sub : 1 - y⁻¹ ≠ 0 := sub_ne_zero.mpr (Ne.symm hyinv1)
    have hpow_neg : (-y) ^ (-(n : ℤ)) = (-y⁻¹) ^ n := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, neg_inv]
    have hq_exp : ((-(n : ℤ)) * (-(n : ℤ) - 1) / 2) = ((n : ℤ) * ((n : ℤ) - 1) / 2) + (n : ℤ) := by
      have h2 : (-(n : ℤ)) * (-(n : ℤ) - 1) = (n : ℤ) * ((n : ℤ) - 1) + (n : ℤ) * 2 := by ring
      rw [h2, Int.add_mul_ediv_right _ _ (by decide)]
    have hfrac : (1 - y⁻¹ * q ^ (n : ℤ)) / (1 - y⁻¹) =
        ((1 - y * q ^ (-(n : ℤ))) / (1 - y)) * q ^ (n : ℤ) := by
      rw [div_mul_eq_mul_div]
      refine (div_eq_div_iff hyinv_sub hy_sub).mpr ?_
      rw [zpow_neg, zpow_natCast]
      field_simp [hy0, pow_ne_zero _ hq0]
      ring
    rw [hfrac, hpow_neg, hq_exp, zpow_add₀ hq0, zpow_natCast, zpow_natCast]
    ring

/-- The weight function `W(d)` appearing in the `q`-Pochhammer splitting identity
(`Lemma \ref{pochsplit}`). -/
@[expose] noncomputable def weightW (k : ℕ) (x : Fin k → ℂ) (q : ℂ) (d : Fin k → ℕ) : ℂ :=
  ∏ i : Fin k, ∏ j ∈ Finset.Ioi i,
    (x j - x i)⁻¹ * (-x j / x i) ^ ((d j : ℤ) - (d i : ℤ)) *
      q ^ (((d j : ℤ) - (d i : ℤ)) * ((d j : ℤ) - (d i : ℤ) - 1) / 2 - (d i : ℤ))

private theorem weightW_ne_zero (k : ℕ) {x : Fin k → ℂ} (hx0 : ∀ i, x i ≠ 0)
    (hxinj : Function.Injective x) {q : ℂ} (hq0 : q ≠ 0) (d : Fin k → ℕ) :
    weightW k x q d ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
  have hne : x j ≠ x i := hxinj.ne (Finset.mem_Ioi.mp hj).ne'
  refine mul_ne_zero (mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr hne)) ?_)
    (zpow_ne_zero _ hq0)
  exact zpow_ne_zero _ (div_ne_zero (neg_ne_zero.mpr (hx0 j)) (hx0 i))

/-- **`q`-Pochhammer splitting identity** (`Lemma \ref{pochsplit}`): expresses the deformed
Vandermonde product `∏_{i < j} (x_j q^{d_j} - x_i q^{d_i})` in terms of `W(d)⁻¹` and a double
product of `q`-Pochhammer ratios. -/
theorem prod_sub_eq_inv_weightW_mul_qPochhammer (k : ℕ) {x : Fin k → ℂ}
    (hx0 : ∀ i, x i ≠ 0) (hxinj : Function.Injective x) {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (d : Fin k → ℕ)
    (hdenom : ∀ b c : Fin k, ∀ a : ℕ,
      ((x b * q ^ d b) / (x c * q ^ d c)) * q ^ (a + 1) ≠ 1) :
    (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (x j * q ^ d j - x i * q ^ d i)) =
      (weightW k x q d)⁻¹ *
        ∏ b : Fin k, ∏ c : Fin k,
          qPochhammerInf (x b / x c) q /
            qPochhammerInf ((x b * q ^ d b) / (x c * q ^ d c)) q := by
  have hW_ne := weightW_ne_zero k hx0 hxinj hq0 d
  symm; rw [inv_mul_eq_iff_eq_mul₀ hW_ne]
  let f (b c : Fin k) : ℂ :=
    qPochhammerInf (x b / x c) q /
      qPochhammerInf ((x b * q ^ d b) / (x c * q ^ d c)) q
  have hdiag : ∀ b : Fin k, f b b = 1 := fun b ↦ by
    have hxb : x b * q ^ d b ≠ 0 := mul_ne_zero (hx0 b) (pow_ne_zero _ hq0)
    have hqne : qPochhammerInf 1 q ≠ 0 := qPochhammerInf_ne_zero hq fun a h ↦ by
      rw [one_mul] at h
      have h1 : ‖q ^ (a + 1)‖ = 1 := by rw [h, norm_one]
      rw [norm_pow] at h1; linarith [pow_lt_one₀ (norm_nonneg q) hq (by omega : a + 1 ≠ 0)]
    simp [f, div_self (hx0 b), div_self hxb, div_self hqne]
  have hsplit : (∏ b : Fin k, ∏ c : Fin k, f b c) =
      ∏ b : Fin k, ∏ c ∈ Finset.Ioi b, (f b c * f c b) := by
    have h1 : (∏ b : Fin k, ∏ c : Fin k, f b c) =
        (∏ b : Fin k, ∏ c ∈ Finset.Ioi b, f b c) *
          (∏ b : Fin k, ∏ c ∈ Finset.Iio b, f b c) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun b _ ↦ ?_
      rw [← Finset.prod_union (Finset.disjoint_left.mpr fun c hc1 hc2 ↦
        (Finset.mem_Ioi.mp hc1).not_gt (Finset.mem_Iio.mp hc2))]
      have huniv : (Finset.univ : Finset (Fin k)) =
          insert b (Finset.Ioi b ∪ Finset.Iio b) := by
        ext c; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_Ioi,
          Finset.mem_Iio, true_iff]
        rcases lt_trichotomy b c with hlt | rfl | hgt
        · exact Or.inr (Or.inl hlt)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hgt)
      rw [huniv, Finset.prod_insert (by simp), hdiag b, one_mul]
    have h2 : (∏ b : Fin k, ∏ c ∈ Finset.Iio b, f b c) =
        ∏ b : Fin k, ∏ c ∈ Finset.Ioi b, f c b := by
      have hfilter_lt : ∀ b : Fin k, (∏ c ∈ Finset.Iio b, f b c) =
          ∏ c : Fin k, if c < b then f b c else 1 := fun b ↦ by
        rw [← Finset.prod_filter]; congr 1; ext c; simp
      have hfilter_gt : ∀ b : Fin k, (∏ c ∈ Finset.Ioi b, f c b) =
          ∏ c : Fin k, if b < c then f c b else 1 := fun b ↦ by
        rw [← Finset.prod_filter]; congr 1; ext c; simp
      simp_rw [hfilter_lt, hfilter_gt]; exact Finset.prod_comm
    rw [h1, h2, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b _ ↦ by rw [Finset.prod_mul_distrib]
  rw [hsplit, weightW, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c hc ↦ ?_
  have hbc : b < c := Finset.mem_Ioi.mp hc
  let y : ℂ := x c / x b
  let m : ℤ := (d c : ℤ) - (d b : ℤ)
  have hy0 : y ≠ 0 := div_ne_zero (hx0 c) (hx0 b)
  have hy1 : y ≠ 1 := fun h ↦ hxinj.ne hbc.ne' ((div_eq_one_iff_eq (hx0 b)).mp h)
  have hy_pow : y * q ^ m = (x c * q ^ d c) / (x b * q ^ d b) := by
    dsimp only [y, m]; rw [zpow_sub₀ hq0, zpow_natCast, zpow_natCast]
    field_simp [hx0 b, hx0 c, pow_ne_zero _ hq0]
  have hyinv_pow : y⁻¹ * q ^ (-m) = (x b * q ^ d b) / (x c * q ^ d c) := by
    dsimp only [y, m]; rw [inv_div, neg_sub, zpow_sub₀ hq0, zpow_natCast, zpow_natCast]
    field_simp [hx0 b, hx0 c, pow_ne_zero _ hq0]
  have hpair : f b c * f c b =
      (qPochhammerInf y q / qPochhammerInf (y * q ^ m) q) *
        (qPochhammerInf y⁻¹ q / qPochhammerInf (y⁻¹ * q ^ (-m)) q) := by
    dsimp only [f]; rw [mul_comm, hy_pow, hyinv_pow, inv_div]
  rw [hpair, qPochPairRatio_eq hy0 hy1 hq hq0 m fun a ↦
    ⟨by rw [hy_pow]; exact hdenom c b a, by rw [hyinv_pow]; exact hdenom b c a⟩]
  have hfrac : (1 - y * q ^ m) / (1 - y) =
      (x c * q ^ d c - x b * q ^ d b) * (x c - x b)⁻¹ * q ^ (-(d b : ℤ)) := by
    have hy_sub : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy1)
    have hxc_sub : x c - x b ≠ 0 := sub_ne_zero.mpr (hxinj.ne hbc.ne')
    refine (div_eq_iff hy_sub).mpr ?_
    have h1y : 1 - y = -((x c - x b) * (x b)⁻¹) := by
      dsimp only [y]; rw [div_eq_mul_inv]; field_simp [hx0 b]; ring
    have hqdb : q ^ (-(d b : ℤ)) * q ^ d b = 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hq0)]
    have hqm : q ^ d c * q ^ (-(d b : ℤ)) = q ^ m := by
      dsimp only [m]; rw [zpow_sub₀ hq0, zpow_natCast, zpow_natCast, div_eq_mul_inv,
        zpow_neg, zpow_natCast]
    rw [h1y]
    calc
      1 - y * q ^ m
        = (x b - x c * q ^ m) * (x b)⁻¹ := by
            dsimp only [y]; rw [div_eq_mul_inv]; field_simp [hx0 b]
      _ = -(x c * (q ^ d c * q ^ (-(d b : ℤ))) - x b * (q ^ (-(d b : ℤ)) * q ^ d b)) *
            (x b)⁻¹ := by rw [hqdb, hqm, mul_one]; ring
      _ = ((x c - x b) * (x c - x b)⁻¹) *
            (-(x c * q ^ d c - x b * q ^ d b)) * (x b)⁻¹ * q ^ (-(d b : ℤ)) := by
            rw [mul_inv_cancel₀ hxc_sub]; ring
      _ = (x c * q ^ d c - x b * q ^ d b) * (x c - x b)⁻¹ * q ^ (-(d b : ℤ)) *
            (-((x c - x b) * (x b)⁻¹)) := by ring
  rw [hfrac]
  have hqcomb : q ^ (-(d b : ℤ)) * q ^ (m * (m - 1) / 2) =
      q ^ (((d c : ℤ) - (d b : ℤ)) * ((d c : ℤ) - (d b : ℤ) - 1) / 2 - (d b : ℤ)) := by
    rw [← zpow_add₀ hq0]; congr 1; dsimp only [m]; omega
  calc
    (x c * q ^ d c - x b * q ^ d b) * (x c - x b)⁻¹ * q ^ (-(d b : ℤ)) *
        (-y) ^ m * q ^ (m * (m - 1) / 2)
      = (x c - x b)⁻¹ * (-x c / x b) ^ ((d c : ℤ) - (d b : ℤ)) *
          (q ^ (-(d b : ℤ)) * q ^ (m * (m - 1) / 2)) * (x c * q ^ d c - x b * q ^ d b) := by
          dsimp only [y, m]; rw [neg_div]; ring
    _ = _ := by rw [hqcomb]

/-! ### Boundary rook-strip splitting (`Lemma \ref{gkpieri}`) -/

private theorem sum_rookStrips_split_box {K : Type*} [CommRing K]
    {k m : ℕ} (hk : 1 ≤ k) (lam : BoxDiagram k m) (hlam : lam.1.rowLen 0 = m)
    (F : YoungDiagram → K) :
    (∑ ν ∈ rookStrips k lam.1, (-1 : K) ^ (ν.card - lam.1.card) * F ν) =
      ∑ ν ∈ boxRookStrips k m lam,
        (-1 : K) ^ (ν.1.card - lam.1.card) * (F ν.1 - F (extendFirstRow k ν.1)) := by
  let : DecidablePred (fun σ : YoungDiagram ↦ σ.FitsInBox k m) :=
    fun σ ↦ decidable_of_iff (σ.colLen 0 ≤ k ∧ σ.rowLen 0 ≤ m) fitsInBox_iff.symm
  rw [← Finset.sum_filter_add_sum_filter_not (s := rookStrips k lam.1)
    (p := fun σ : YoungDiagram ↦ σ.FitsInBox k m)]
  have hin :
      (∑ σ ∈ (rookStrips k lam.1).filter (fun σ : YoungDiagram ↦ σ.FitsInBox k m),
        (-1 : K) ^ (σ.card - lam.1.card) * F σ) =
      ∑ ν ∈ boxRookStrips k m lam, (-1 : K) ^ (ν.1.card - lam.1.card) * F ν.1 :=
    Finset.sum_bij
      (fun σ hσ ↦ (⟨σ, (Finset.mem_filter.mp hσ).2⟩ : BoxDiagram k m))
      (fun σ hσ ↦
        mem_boxRookStrips_iff.mpr (mem_rookStrips_iff.mp (Finset.mem_filter.mp hσ).1).1)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun ν hν ↦ ⟨ν.1, Finset.mem_filter.mpr
        ⟨val_mem_rookStrips_of_mem_boxRookStrips hν, ν.2⟩, Subtype.ext rfl⟩)
      (fun _ _ ↦ rfl)
  have hout :
      (∑ σ ∈ (rookStrips k lam.1).filter (fun σ : YoungDiagram ↦ ¬ σ.FitsInBox k m),
        (-1 : K) ^ (σ.card - lam.1.card) * F σ) =
      ∑ ν ∈ boxRookStrips k m lam,
        (-1 : K) ^ (ν.1.card - lam.1.card) * (-F (extendFirstRow k ν.1)) := by
    refine Finset.sum_bij
      (fun σ hσ ↦ (boxRookStripsEquivOutside hk lam hlam).symm ⟨σ, hσ⟩)
      (fun σ hσ ↦ ((boxRookStripsEquivOutside hk lam hlam).symm ⟨σ, hσ⟩).2)
      (fun σ₁ hσ₁ σ₂ hσ₂ h ↦ by
        have h' := congrArg (boxRookStripsEquivOutside hk lam hlam) (Subtype.ext h)
        simp only [Equiv.apply_symm_apply] at h'
        exact congrArg Subtype.val h')
      (fun ν hν ↦ ⟨extendFirstRow k ν.1,
        Finset.mem_filter.mpr (extendFirstRow_mem_rookStrips_and_not_fitsInBox hk hlam hν),
        by
          have h' : (⟨extendFirstRow k ν.1,
              Finset.mem_filter.mpr
                (extendFirstRow_mem_rookStrips_and_not_fitsInBox hk hlam hν)⟩ :
              {σ ∈ rookStrips k lam.1 | ¬ σ.FitsInBox k m}) =
            boxRookStripsEquivOutside hk lam hlam ⟨ν, hν⟩ :=
            Subtype.ext (coe_boxRookStripsEquivOutside_apply hk lam hlam ⟨ν, hν⟩).symm
          rw [h', Equiv.symm_apply_apply]⟩)
      (fun σ hσ ↦ by
        let s' : {σ ∈ rookStrips k lam.1 | ¬ σ.FitsInBox k m} := ⟨σ, hσ⟩
        have heq : extendFirstRow k ((boxRookStripsEquivOutside hk lam hlam).symm s').1.1 = σ :=
          (coe_boxRookStripsEquivOutside_apply hk lam hlam
            ((boxRookStripsEquivOutside hk lam hlam).symm s')).symm.trans
            (congrArg Subtype.val ((boxRookStripsEquivOutside hk lam hlam).apply_symm_apply s'))
        have hcol : (((boxRookStripsEquivOutside hk lam hlam).symm s').1.1).colLen 0 ≤ k :=
          ((boxRookStripsEquivOutside hk lam hlam).symm s').1.colLen_zero_le
        have hcard := card_extendFirstRow hk hcol
        rw [heq] at hcard
        have hle : lam.1.card ≤ (((boxRookStripsEquivOutside hk lam hlam).symm s').1.1).card :=
          Finset.card_le_card
            (mem_boxRookStrips_iff.mp ((boxRookStripsEquivOutside hk lam hlam).symm s').2).le
        have hexp : σ.card - lam.1.card =
            ((((boxRookStripsEquivOutside hk lam hlam).symm s').1.1).card - lam.1.card) + 1 := by
          omega
        rw [heq, hexp, pow_succ]; ring)
  rw [hin, hout, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ ↦ by ring

/-- **Boundary rook-strip splitting** (`Lemma \ref{gkpieri}`): when `1 ≤ k` and `lam` touches
the right boundary (`lam.1.rowLen 0 = m`), the Pieri expansion of `(∏ x_j) G_lam(x; u)` splits
into pairs `G_ν(x; u) - G_{ν^a}(x; u)` indexed by `ν ∈ boxRookStrips k m lam`. -/
theorem prod_mul_evalDoubleGrothendieck_of_rowLen_eq {K : Type*} [Field K]
    {k m : ℕ} (hk : 1 ≤ k) (lam : BoxDiagram k m) (hlam : lam.1.rowLen 0 = m)
    (x : Fin k → K) {u : ℕ → K} (hu : ∀ j, u j ≠ 0) :
    (∏ j : Fin k, x j) * evalDoubleGrothendieck k lam.1 x u =
      (∏ i : Fin k, u (lam.1.rowLen (k - 1 - i.val) + i.val)) *
        ∑ ν ∈ boxRookStrips k m lam,
          (-1 : K) ^ (ν.1.card - lam.1.card) *
            (evalDoubleGrothendieck k ν.1 x u -
              evalDoubleGrothendieck k (extendFirstRow k ν.1) x u) := by
  rw [prod_mul_evalDoubleGrothendieck_eq_sum_rookStrips k lam.colLen_zero_le x hu,
    sum_rookStrips_split_box hk lam hlam]

end Papers.arxiv_2510_21653
