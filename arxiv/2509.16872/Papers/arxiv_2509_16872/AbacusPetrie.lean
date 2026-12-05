module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saintan Wu, Sen-Peng Eu, Kuo-Han Ku,
   Yu-Sheng Shih, "Combinatorial proofs of Petrie Pieri rule and Plethystic Pieri rule",
   arXiv:2509.16872, https://arxiv.org/abs/2509.16872v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.Abacus
public import PaperLib.Combinatorics.Young.RimHookRemoval
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Linarith

/-!
# Maya Diagrams, $k$-Petrie Matrices, Petrie Numbers, and the Abacus Dictionary

Formalizes Maya diagrams of Young diagrams (`mayaSeq`), $k$-Petrie matrices and
$k$-Petrie numbers (`petrieBlockMatrix`, `petrieNumber`), the
extended Petrie graph and abacus dictionary (`rowCell`,
`clusterOfCell`, `skewPetrieEndpoints`,
`hasVerticalEdge`), and the five-part correspondence for removing and adding
$k$-ribbons (`rimHookStartContent`).

## Main declarations

- `mayaSeq`, `mayaSeq_eq_true_iff`,
  `mayaSeq_eq_false_iff_transpose`,
  `mayaSeq_mul_add_eq_true_iff_mem_abacusRunner`: Maya diagram and its conjugate
  and $k$-abacus characterizations.
- `petrieBlockMatrix`, `petrieNumber`,
  `det_petrieBlockMatrix_succ`, `petrieNumber_eq_det`,
  `petrieNumber_eq_zero_of_not_le`,
  `petrieNumber_eq_zero_of_rowLen_ge`,
  `petrieNumber_eq_mul_of_split`, `petrieNumber_consRow`:
  $k$-Petrie matrices and $k$-Petrie numbers.
- `rowCell`, `clusterOfCell`,
  `skewPetrieEndpoints`, `petrieBlockMatrix_apply_eq_interval`,
  `hasVerticalEdge`, `hasVerticalEdge_iff_mayaSeq`,
  `clusterOfCell_eq_succ_iff_mayaSeq`: extended Petrie graph and abacus dictionary.
- `rimHookStartContent`, `mayaSeq_removeRimHook`,
  `existsUnique_isRimHook_of_mayaSeq`: removing and adding $k$-ribbons.

## Source correspondence

Source: `Rev1-Petri.tex` (`arXiv:2509.16872v2`):

- `prop:petk` (§1.1): `petrieNumber_eq_zero_of_not_le`,
  `det_petrieBlockMatrix_eq_zero_of_not_le`,
  `petrieNumber_eq_zero_of_rowLen_ge`,
  `det_petrieBlockMatrix_eq_zero_of_rowLen_ge`,
  `det_petrieBlockMatrix_add_eq_mul`,
  `petrieNumber_eq_mul_of_split`,
  `det_petrieBlockMatrix_succ`, `petrieNumber_eq_det`,
  `petrieBlockMatrix_eq_of_rowLen_eq_add`, `petrieNumber_consRow`.
- `prop:corr1` (§4): `mayaSeq_eq_true_iff_exists_rowCell`,
  `skewPetrieEndpoints_bot_eq`,
  `rowLen_zero_ge_iff_exists_skewPetrieEndpoints_bot_eq_zero`.
- `prop:PetrieAbacus` (§4): `hasVerticalEdge_iff_mayaSeq`,
  `clusterOfCell_eq_succ_iff_mayaSeq`.
- `prop:removingHook` (§5): `rimHookStartContent`,
  `mayaSeq_removeRimHook`, `card_filter_mayaSeq_Ioo`,
  `abacusRunner_removeRimHook`, `hasVerticalEdge_removeRimHook`,
  `card_filter_rowCell_removeRimHook`,
  `rowCell_removeRimHook_eq_update_comp_cycleIcc`,
  `petrieBlockMatrix_removeRimHook`,
  `det_petrieBlockMatrix_removeRimHook`,
  `existsUnique_isRimHook_of_mayaSeq`.
-/

public section

namespace Papers.arxiv_2509_16872

/-! ### 1. Maya diagrams of Young diagrams -/

/-- The **Maya diagram** of `μ` at `m : ℤ`: `true` iff `m = μ.intBetaNumber r` for some `r`. -/
def mayaSeq (μ : YoungDiagram) (m : ℤ) : Bool :=
  decide (m ≤ -(μ.colLen 0 : ℤ) ∨ ∃ r ∈ Finset.range (μ.colLen 0), μ.intBetaNumber r = m)

/-- Definitional formula for `mayaSeq`. -/
theorem mayaSeq_def (μ : YoungDiagram) (m : ℤ) :
    mayaSeq μ m =
      decide (m ≤ -(μ.colLen 0 : ℤ) ∨ ∃ r ∈ Finset.range (μ.colLen 0), μ.intBetaNumber r = m) :=
  (rfl)

/-- `mayaSeq μ m` is `true` if and only if `m = μ.intBetaNumber r` for some `r`. -/
@[simp, grind =]
theorem mayaSeq_eq_true_iff (μ : YoungDiagram) (m : ℤ) :
    mayaSeq μ m = true ↔ ∃ r : ℕ, μ.intBetaNumber r = m := by
  rw [mayaSeq_def, decide_eq_true_iff]
  refine ⟨fun hm ↦ hm.elim (fun h ↦ ⟨(-m).toNat, by
      rw [μ.intBetaNumber_eq_neg_of_colLen_le (by omega), Int.toNat_of_nonneg (by omega)]; ring⟩)
    fun ⟨r, _, hr⟩ ↦ ⟨r, hr⟩, fun ⟨r, hr⟩ ↦ ?_⟩
  rcases lt_or_ge r (μ.colLen 0) with h | h
  · exact Or.inr ⟨r, Finset.mem_range.mpr h, hr⟩
  · exact Or.inl (by rw [← hr, μ.intBetaNumber_eq_neg_of_colLen_le h]; omega)

/-- `mayaSeq μ m = true` iff `m ∈ μ.shiftedBetaSet 0`. -/
theorem mayaSeq_eq_true_iff_mem_shiftedBetaSet (μ : YoungDiagram) (m : ℤ) :
    mayaSeq μ m = true ↔ m ∈ μ.shiftedBetaSet 0 := by
  rw [mayaSeq_eq_true_iff, YoungDiagram.shiftedBetaSet_zero, Set.mem_range]

/-- Conjugate characterization: `mayaSeq μ m = false` iff `m = c + 1 - μ.colLen c` for some `c`. -/
theorem mayaSeq_eq_false_iff_transpose (μ : YoungDiagram) (m : ℤ) :
    mayaSeq μ m = false ↔ ∃ c : ℕ, m = (c : ℤ) + 1 - (μ.colLen c : ℤ) := by
  classical
  rw [Bool.eq_false_iff, ne_eq, mayaSeq_eq_true_iff]
  refine ⟨fun hnot ↦ ?_, fun ⟨c, hc⟩ ⟨r, hr⟩ ↦ ?_⟩
  · have hex : ∃ k : ℕ, μ.intBetaNumber k ≤ m := ⟨μ.colLen 0 + (-m).toNat, by
      rw [μ.intBetaNumber_eq_neg_of_colLen_le (Nat.le_add_right _ _)]; omega⟩
    set k₀ := Nat.find hex with hk₀_def
    have hk₀ : μ.intBetaNumber k₀ < m :=
      lt_of_le_of_ne (Nat.find_spec hex) fun heq ↦ hnot ⟨k₀, heq⟩
    rw [YoungDiagram.intBetaNumber_apply] at hk₀
    let c := (m + (k₀ : ℤ) - 1).toNat
    have hc : (c : ℤ) = m + (k₀ : ℤ) - 1 := Int.toNat_of_nonneg (by omega)
    have hcol_le : μ.colLen c ≤ k₀ := not_lt.mp (mt YoungDiagram.mem_iff_lt_colLen.mpr
      (by rw [YoungDiagram.mem_iff_lt_rowLen]; omega))
    have hk₀_le : k₀ ≤ μ.colLen c := by
      rcases eq_or_ne k₀ 0 with hk0 | hkpos; · exact hk0 ▸ Nat.zero_le _
      have hprev := Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hkpos) Nat.one_pos)
      rw [← hk₀_def, YoungDiagram.intBetaNumber_apply] at hprev
      have hmem : (k₀ - 1, c) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
      have hcol := YoungDiagram.mem_iff_lt_colLen.mp hmem
      omega
    exact ⟨c, by have := le_antisymm hcol_le hk₀_le; omega⟩
  · have := μ.rowLen_add_colLen_ne_add_add_one r c
    rw [YoungDiagram.intBetaNumber_apply] at hr; omega

/-- Bridge between `mayaSeq` and `abacusRunner`: `mayaSeq μ (k * q + r) = true ↔ q ∈ runner`. -/
theorem mayaSeq_mul_add_eq_true_iff_mem_abacusRunner (k : ℕ) (μ : YoungDiagram) (r : ℕ)
    (q : ℤ) : mayaSeq μ ((k : ℤ) * q + (r : ℤ)) = true ↔ q ∈ μ.abacusRunner k r := by
  rw [mayaSeq_eq_true_iff, YoungDiagram.mem_abacusRunner_iff]

/-! ### 2. $k$-Petrie matrices and $k$-Petrie numbers -/

/-- The **$n \times n$ $k$-Petrie matrix** of `lam` and `mu`. -/
def petrieBlockMatrix (k : ℕ) (lam mu : YoungDiagram) (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j : Fin n ↦
    if 0 ≤ lam.intBetaNumber i - mu.intBetaNumber j ∧
        lam.intBetaNumber i - mu.intBetaNumber j < (k : ℤ) then 1 else 0

/-- Definitional formula for `petrieBlockMatrix`. -/
theorem petrieBlockMatrix_def (k : ℕ) (lam mu : YoungDiagram) (n : ℕ) :
    petrieBlockMatrix k lam mu n =
      Matrix.of fun i j : Fin n ↦
        if 0 ≤ lam.intBetaNumber i - mu.intBetaNumber j ∧
            lam.intBetaNumber i - mu.intBetaNumber j < (k : ℤ) then 1 else 0 := (rfl)

/-- Entrywise evaluation of `petrieBlockMatrix`. -/
@[simp, grind =]
theorem petrieBlockMatrix_apply (k : ℕ) (lam mu : YoungDiagram) (n : ℕ) (i j : Fin n) :
    petrieBlockMatrix k lam mu n i j =
      if 0 ≤ lam.intBetaNumber i - mu.intBetaNumber j ∧
          lam.intBetaNumber i - mu.intBetaNumber j < (k : ℤ) then 1 else 0 := (rfl)

/-- Every entry of `petrieBlockMatrix` is `0` or `1`. -/
theorem petrieBlockMatrix_mem_zero_one (k : ℕ) (lam mu : YoungDiagram) (n : ℕ) (i j : Fin n) :
    petrieBlockMatrix k lam mu n i j = 0 ∨ petrieBlockMatrix k lam mu n i j = 1 := by
  rw [petrieBlockMatrix_apply]; split_ifs <;> simp

/-- Any `0`-entry of `petrieBlockMatrix` extends to the upper-right or lower-left quadrant. -/
theorem petrieBlockMatrix_zero_upperRight_or_lowerLeft (k : ℕ) (lam mu : YoungDiagram) (n : ℕ)
    {i j : Fin n} (hij : petrieBlockMatrix k lam mu n i j = 0) :
    (∀ i' ≤ i, ∀ j' ≥ j, petrieBlockMatrix k lam mu n i' j' = 0) ∨
      (∀ i' ≥ i, ∀ j' ≤ j, petrieBlockMatrix k lam mu n i' j' = 0) := by
  rw [petrieBlockMatrix_apply] at hij
  have hnot := fun h ↦ one_ne_zero (ite_eq_left h ▸ hij)
  rcases lt_or_ge (lam.intBetaNumber i - mu.intBetaNumber j) 0 with hlt | hge
  · refine Or.inr fun i' hi' j' hj' ↦ ?_
    have := lam.strictAnti_intBetaNumber.antitone (Fin.le_iff_val_le_val.mp hi')
    have := mu.strictAnti_intBetaNumber.antitone (Fin.le_iff_val_le_val.mp hj')
    rw [petrieBlockMatrix_apply, ite_eq_right]; omega
  · refine Or.inl fun i' hi' j' hj' ↦ ?_
    have := lam.strictAnti_intBetaNumber.antitone (Fin.le_iff_val_le_val.mp hi')
    have := mu.strictAnti_intBetaNumber.antitone (Fin.le_iff_val_le_val.mp hj')
    rw [petrieBlockMatrix_apply, ite_eq_right]; omega

/-- The **$k$-Petrie number** $\mathrm{pet}_k(\lambda, \mu)$. -/
def petrieNumber (k : ℕ) (lam mu : YoungDiagram) : ℤ :=
  (petrieBlockMatrix k lam mu (max (lam.colLen 0) (mu.colLen 0))).det

/-- Definitional formula for `petrieNumber`. -/
theorem petrieNumber_def (k : ℕ) (lam mu : YoungDiagram) :
    petrieNumber k lam mu =
      (petrieBlockMatrix k lam mu (max (lam.colLen 0) (mu.colLen 0))).det := (rfl)

/-- Trailing-zero invariance of `(petrieBlockMatrix k lam mu n).det` when `1 ≤ k`. -/
theorem det_petrieBlockMatrix_succ {k : ℕ} (hk : 1 ≤ k) (lam mu : YoungDiagram) {n : ℕ}
    (hlam : lam.colLen 0 ≤ n) (hmu : mu.colLen 0 ≤ n) :
    (petrieBlockMatrix k lam mu (n + 1)).det = (petrieBlockMatrix k lam mu n).det := by
  rw [Matrix.det_succ_row _ (Fin.last n)]
  have hsum : ∀ j : Fin (n + 1),
      (-1 : ℤ) ^ ((Fin.last n : ℕ) + (j : ℕ)) *
          petrieBlockMatrix k lam mu (n + 1) (Fin.last n) j *
          ((petrieBlockMatrix k lam mu (n + 1)).submatrix
            (Fin.last n).succAbove j.succAbove).det =
        if j = Fin.last n then (petrieBlockMatrix k lam mu n).det else 0 := fun j ↦ by
    by_cases hj : j = Fin.last n
    · subst hj
      have heven : Even ((Fin.last n : ℕ) + (Fin.last n : ℕ)) := ⟨n, by simp⟩
      have hdiag : petrieBlockMatrix k lam mu (n + 1) (Fin.last n) (Fin.last n) = 1 := by
        rw [petrieBlockMatrix_apply, Fin.val_last, lam.intBetaNumber_eq_neg_of_colLen_le hlam,
          mu.intBetaNumber_eq_neg_of_colLen_le hmu, ite_eq_left]; omega
      have hsub : (petrieBlockMatrix k lam mu (n + 1)).submatrix
          (Fin.last n).succAbove (Fin.last n).succAbove = petrieBlockMatrix k lam mu n := by
        ext a b; simp [Fin.succAbove_last]
      rw [ite_eq_left rfl, heven.neg_one_pow, hdiag, one_mul, one_mul, hsub]
    · have hlt : (j : ℕ) < n := Nat.lt_of_le_of_ne (Fin.is_le j) fun h ↦ hj (Fin.ext (by simp [h]))
      have := mu.strictAnti_intBetaNumber hlt; have := mu.intBetaNumber_eq_neg_of_colLen_le hmu
      have hzero : petrieBlockMatrix k lam mu (n + 1) (Fin.last n) j = 0 := by
        rw [petrieBlockMatrix_apply, Fin.val_last, lam.intBetaNumber_eq_neg_of_colLen_le hlam,
          ite_eq_right]; omega
      rw [ite_eq_right hj, hzero, mul_zero, zero_mul]
  simp_rw [hsum, Finset.sum_ite_eq', Finset.mem_univ, ite_eq_left trivial]

/-- For `1 ≤ k`, `petrieNumber k lam mu` equals `(petrieBlockMatrix k lam mu n).det` for any `n`
bounding both `lam.colLen 0` and `mu.colLen 0`. -/
theorem petrieNumber_eq_det {k : ℕ} (hk : 1 ≤ k) (lam mu : YoungDiagram) {n : ℕ}
    (hlam : lam.colLen 0 ≤ n) (hmu : mu.colLen 0 ≤ n) :
    petrieNumber k lam mu = (petrieBlockMatrix k lam mu n).det := by
  set m0 := max (lam.colLen 0) (mu.colLen 0) with hm0_def
  obtain ⟨d, rfl⟩ : ∃ d, n = m0 + d := ⟨n - m0, (Nat.add_sub_cancel' (max_le hlam hmu)).symm⟩
  induction d with
  | zero => rw [Nat.add_zero, hm0_def, petrieNumber_def]
  | succ d ih =>
    have h1 : lam.colLen 0 ≤ m0 + d := (le_max_left _ _).trans (hm0_def ▸ Nat.le_add_right m0 d)
    have h2 : mu.colLen 0 ≤ m0 + d := (le_max_right _ _).trans (hm0_def ▸ Nat.le_add_right m0 d)
    rw [← Nat.add_assoc, det_petrieBlockMatrix_succ hk lam mu h1 h2, ih h1 h2]

/-- When `k = 0`, `petrieBlockMatrix` is identically zero. -/
@[simp]
theorem petrieBlockMatrix_zero_left (lam mu : YoungDiagram) (n : ℕ) :
    petrieBlockMatrix 0 lam mu n = 0 := by
  ext i j; rw [petrieBlockMatrix_apply, Matrix.zero_apply, ite_eq_right]; omega

/-- Determinant of the `n × n` `0`-Petrie matrix: `1` if `n = 0` and `0` otherwise. -/
theorem det_petrieBlockMatrix_zero_left (lam mu : YoungDiagram) (n : ℕ) :
    (petrieBlockMatrix 0 lam mu n).det = if n = 0 then 1 else 0 := by
  rw [petrieBlockMatrix_zero_left]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; simp [Nat.ne_of_gt hn]

/-- Evaluation of `petrieNumber` at `k = 0` when both diagrams are empty. -/
theorem petrieNumber_zero_bot : petrieNumber 0 ⊥ ⊥ = 1 := by
  rw [petrieNumber_def, det_petrieBlockMatrix_zero_left, YoungDiagram.colLen_bot, max_self,
    ite_eq_left rfl]

/-- Evaluation of `petrieNumber` at `k = 0` when at least one diagram is non-empty. -/
theorem petrieNumber_zero_of_ne {lam mu : YoungDiagram} (h : lam ≠ ⊥ ∨ mu ≠ ⊥) :
    petrieNumber 0 lam mu = 0 := by
  rw [petrieNumber_def, det_petrieBlockMatrix_zero_left, ite_eq_right]
  simp only [ne_eq, ← YoungDiagram.colLen_zero_eq_zero_iff] at h; omega

/-- Evaluation of `petrieNumber` at `k = 0`. -/
theorem petrieNumber_zero (lam mu : YoungDiagram) :
    petrieNumber 0 lam mu = if lam.cells = ∅ ∧ mu.cells = ∅ then 1 else 0 := by
  have heq : ∀ d : YoungDiagram, d.cells = ∅ ↔ d = ⊥ := fun d ↦
    ⟨fun h ↦ YoungDiagram.ext (by simp [h]), fun h ↦ by subst h; simp⟩
  by_cases hbot : lam.cells = ∅ ∧ mu.cells = ∅
  · rw [ite_eq_left hbot]
    have hlam : lam = ⊥ := (heq lam).mp hbot.1
    have hmu : mu = ⊥ := (heq mu).mp hbot.2
    subst hlam; subst hmu; exact petrieNumber_zero_bot
  · rw [ite_eq_right hbot]
    apply petrieNumber_zero_of_ne
    rw [not_and_or, heq lam, heq mu] at hbot
    exact hbot

/-- When `mu ≤ lam`, `petrieNumber` equals `(petrieBlockMatrix k lam mu n).det` for `lam.colLen 0
≤ n` (assuming `1 ≤ k` or `n = lam.colLen 0`). -/
theorem petrieNumber_eq_det_of_le (k : ℕ) {lam mu : YoungDiagram} (hle : mu ≤ lam) {n : ℕ}
    (hlam : lam.colLen 0 ≤ n) (hk : 1 ≤ k ∨ n = lam.colLen 0) :
    petrieNumber k lam mu = (petrieBlockMatrix k lam mu n).det := by
  have hmu : mu.colLen 0 ≤ lam.colLen 0 := YoungDiagram.colLen_le_of_le hle 0
  rcases hk with hk1 | rfl
  · exact petrieNumber_eq_det hk1 lam mu hlam (hmu.trans hlam)
  · rw [petrieNumber_def, max_eq_left hmu]

private theorem det_eq_zero_of_lowerLeft_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (i : Fin n) (hzero : ∀ a : Fin n, i ≤ a → ∀ b : Fin n, b ≤ i → M a b = 0) : M.det = 0 := by
  rw [Matrix.det_apply']; refine Finset.sum_eq_zero fun σ _ ↦ ?_
  have hcard : (Finset.univ.filter fun a : Fin n ↦ a < i).card <
      ((Finset.univ.filter fun b : Fin n ↦ b ≤ i).image σ).card := by
    rw [Finset.card_image_of_injective _ σ.injective]
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun _ hx ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.le⟩).mpr
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩,
        fun h ↦ lt_irrefl i (Finset.mem_filter.mp h).2⟩)
  have hnot_sub : ¬ (Finset.univ.filter fun b : Fin n ↦ b ≤ i).image σ ⊆
      Finset.univ.filter fun a : Fin n ↦ a < i := fun hsub ↦ (Finset.card_le_card hsub).not_gt hcard
  obtain ⟨_, ha_img, ha_not⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha_img
  have ha_ge : i ≤ σ b := not_lt.mp fun h ↦ ha_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hzero_prod : (∏ x : Fin n, M (σ x) x) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ b) (hzero (σ b) ha_ge b (Finset.mem_filter.mp hb).2)
  rw [hzero_prod, mul_zero]

private theorem det_eq_zero_of_upperRight_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (i : Fin n) (hzero : ∀ a : Fin n, a ≤ i → ∀ b : Fin n, i ≤ b → M a b = 0) : M.det = 0 := by
  rw [← Matrix.det_transpose]
  exact det_eq_zero_of_lowerLeft_zero M.transpose i fun a ha b hb ↦ hzero b hb a ha

/-- If `¬ mu ≤ lam` and `mu.colLen 0 ≤ n`, `(petrieBlockMatrix k lam mu n).det = 0`. -/
theorem det_petrieBlockMatrix_eq_zero_of_not_le (k : ℕ) {lam mu : YoungDiagram}
    (hnot : ¬ mu ≤ lam) {n : ℕ} (hmu : mu.colLen 0 ≤ n) :
    (petrieBlockMatrix k lam mu n).det = 0 := by
  have hex : ∃ i : ℕ, lam.rowLen i < mu.rowLen i := by
    by_contra! h; exact hnot (YoungDiagram.le_of_forall_rowLen_le h)
  rcases hex with ⟨i, hi⟩
  have hin : i < n := lt_of_lt_of_le
    (YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))) hmu
  refine det_eq_zero_of_lowerLeft_zero _ ⟨i, hin⟩ fun a ha b hb ↦ ?_
  have := lam.strictAnti_intBetaNumber.antitone (Fin.le_iff_val_le_val.mp ha)
  have := mu.strictAnti_intBetaNumber.antitone (Fin.le_iff_val_le_val.mp hb)
  have h3 : lam.intBetaNumber i < mu.intBetaNumber i := by
    rw [YoungDiagram.intBetaNumber_apply, YoungDiagram.intBetaNumber_apply]; omega
  dsimp only at *; rw [petrieBlockMatrix_apply, ite_eq_right]; omega

/-- If `¬ mu ≤ lam`, then `petrieNumber k lam mu = 0`. -/
theorem petrieNumber_eq_zero_of_not_le (k : ℕ) {lam mu : YoungDiagram} (hnot : ¬ mu ≤ lam) :
    petrieNumber k lam mu = 0 :=
  det_petrieBlockMatrix_eq_zero_of_not_le k hnot (le_max_right _ _)

/-- If `mu.rowLen i + k ≤ lam.rowLen i` for `i < n`, `(petrieBlockMatrix k lam mu n).det = 0`. -/
theorem det_petrieBlockMatrix_eq_zero_of_rowLen_ge (k : ℕ) {lam mu : YoungDiagram} {i : ℕ}
    (hi : mu.rowLen i + k ≤ lam.rowLen i) {n : ℕ} (hin : i < n) :
    (petrieBlockMatrix k lam mu n).det = 0 := by
  refine det_eq_zero_of_upperRight_zero _ ⟨i, hin⟩ fun a ha b hb ↦ ?_
  have := lam.strictAnti_intBetaNumber.antitone (Fin.le_iff_val_le_val.mp ha)
  have := mu.strictAnti_intBetaNumber.antitone (Fin.le_iff_val_le_val.mp hb)
  have h3 : (k : ℤ) ≤ lam.intBetaNumber i - mu.intBetaNumber i := by
    rw [YoungDiagram.intBetaNumber_apply, YoungDiagram.intBetaNumber_apply]; omega
  dsimp only at *; rw [petrieBlockMatrix_apply, ite_eq_right]; omega

/-- If `1 ≤ k` and `mu.rowLen i + k ≤ lam.rowLen i`, then `petrieNumber k lam mu = 0`. -/
theorem petrieNumber_eq_zero_of_rowLen_ge {k : ℕ} (hk : 1 ≤ k) {lam mu : YoungDiagram} {i : ℕ}
    (hi : mu.rowLen i + k ≤ lam.rowLen i) : petrieNumber k lam mu = 0 :=
  det_petrieBlockMatrix_eq_zero_of_rowLen_ge k hi
    ((YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))).trans_le
      (le_max_left _ _))

/-- Shifting the first `p` row lengths of `D` down by `c` preserves antitoneness. -/
theorem antitone_rowLen_sub (p c : ℕ) (D : YoungDiagram) :
    Antitone fun i : Fin p ↦ D.rowLen i - c :=
  fun _ _ hij ↦ Nat.sub_le_sub_right (D.rowLen_anti _ _ hij) c

/-- The top `p`-row horizontal truncation of `D` shifted left by `c` columns. -/
def topSkewPart (p c : ℕ) (D : YoungDiagram) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (fun i : Fin p ↦ D.rowLen i - c) (antitone_rowLen_sub p c D)

/-- Definitional formula for `topSkewPart`. -/
theorem topSkewPart_def (p c : ℕ) (D : YoungDiagram) :
    topSkewPart p c D =
      YoungDiagram.ofRowLensFin (fun i : Fin p ↦ D.rowLen i - c) (antitone_rowLen_sub p c D) :=
  (rfl)

/-- For `i < p`, row `i` of `topSkewPart p c D` has length `D.rowLen i - c`. -/
@[simp, grind =]
theorem rowLen_topSkewPart_lt (p c : ℕ) (D : YoungDiagram) {i : ℕ} (hi : i < p) :
    (topSkewPart p c D).rowLen i = D.rowLen i - c :=
  YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi⟩

/-- For `p ≤ i`, row `i` of `topSkewPart p c D` has length `0`. -/
@[simp, grind =]
theorem rowLen_topSkewPart_ge (p c : ℕ) (D : YoungDiagram) {i : ℕ} (hi : p ≤ i) :
    (topSkewPart p c D).rowLen i = 0 :=
  YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hi

/-- `topSkewPart p c D` has at most `p` rows. -/
theorem colLen_topSkewPart_le (p c : ℕ) (D : YoungDiagram) :
    (topSkewPart p c D).colLen 0 ≤ p :=
  YoungDiagram.colLen_zero_ofRowLensFin_le _ _

/-- Shifting the row indices of `D` by `p` preserves antitoneness. -/
theorem antitone_rowLen_add (p : ℕ) (D : YoungDiagram) :
    Antitone fun i : Fin (D.colLen 0) ↦ D.rowLen (p + i) :=
  fun _ _ hij ↦ D.rowLen_anti _ _ (Nat.add_le_add_left hij p)

/-- The bottom Young diagram obtained from `D` by dropping its first `p` rows. -/
def botSkewPart (p : ℕ) (D : YoungDiagram) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (fun i : Fin (D.colLen 0) ↦ D.rowLen (p + i)) (antitone_rowLen_add p D)

/-- Definitional formula for `botSkewPart`. -/
theorem botSkewPart_def (p : ℕ) (D : YoungDiagram) :
    botSkewPart p D =
      YoungDiagram.ofRowLensFin (fun i : Fin (D.colLen 0) ↦ D.rowLen (p + i))
        (antitone_rowLen_add p D) := (rfl)

/-- Row `i` of `botSkewPart p D` has length `D.rowLen (p + i)` for every `i`. -/
@[simp, grind =]
theorem rowLen_botSkewPart (p : ℕ) (D : YoungDiagram) (i : ℕ) :
    (botSkewPart p D).rowLen i = D.rowLen (p + i) := by
  by_cases hi : i < D.colLen 0
  · exact YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  · rw [botSkewPart_def, YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (not_lt.mp hi),
      YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)]

/-- `botSkewPart p D` has at most `D.colLen 0 - p` rows. -/
theorem colLen_botSkewPart_le (p : ℕ) (D : YoungDiagram) :
    (botSkewPart p D).colLen 0 ≤ D.colLen 0 - p := by
  by_contra! hlt
  have hmem : (D.colLen 0 - p, 0) ∈ botSkewPart p D := YoungDiagram.mem_iff_lt_colLen.mpr hlt
  rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_botSkewPart,
    YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)] at hmem
  exact Nat.not_lt_zero 0 hmem

/-- Block-triangular determinant factorization of `petrieBlockMatrix` under horizontal split. -/
theorem det_petrieBlockMatrix_add_eq_mul (k p m c : ℕ) {lam mu : YoungDiagram}
    (htop_lam : ∀ i < p, c ≤ lam.rowLen i) (htop_mu : ∀ i < p, c ≤ mu.rowLen i)
    (hbot_lam : lam.rowLen p ≤ c) :
    (petrieBlockMatrix k lam mu (p + m)).det =
      (petrieBlockMatrix k (topSkewPart p c lam) (topSkewPart p c mu) p).det *
        (petrieBlockMatrix k (botSkewPart p lam) (botSkewPart p mu) m).det := by
  let M := petrieBlockMatrix k lam mu (p + m)
  let P : Fin (p + m) → Prop := fun x ↦ (x : ℕ) < p
  have hll : ∀ i : Fin (p + m), ¬ P i → ∀ j : Fin (p + m), P j → M i j = 0 := fun i hi j hj ↦ by
    have hip : p ≤ (i : ℕ) := not_lt.mp hi; have _hjp : (j : ℕ) < p := hj
    have hlam_i := (lam.rowLen_anti p i hip).trans hbot_lam
    have hmu_j := (htop_mu (p - 1) (by omega)).trans (mu.rowLen_anti j (p - 1) (by omega))
    dsimp only [M]; rw [petrieBlockMatrix_apply, ite_eq_right]
    simp only [YoungDiagram.intBetaNumber_apply]; omega
  rw [Matrix.twoBlockTriangular_det M P hll]
  let eTop : {x : Fin (p + m) // P x} ≃ Fin p :=
    ⟨fun x ↦ ⟨x.1.1, x.2⟩, fun x ↦ ⟨⟨x.1, Nat.lt_of_lt_of_le x.2 (Nat.le_add_right _ _)⟩, x.2⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  let eBot : {x : Fin (p + m) // ¬ P x} ≃ Fin m :=
    ⟨fun x ↦ ⟨x.1.1 - p, by have := x.1.2; have := not_lt.mp x.2; omega⟩,
      fun x ↦ ⟨⟨p + x.1, by omega⟩, by simp [P]⟩,
      fun x ↦ by ext; have := not_lt.mp x.2; dsimp; omega, fun ⟨_, _⟩ ↦ by ext; dsimp; omega⟩
  have heTop (i : Fin p) : ((eTop.symm i : Fin (p + m)) : ℕ) = i := rfl
  have heBot (i : Fin m) : ((eBot.symm i : Fin (p + m)) : ℕ) = p + i := rfl
  congr 1
  · rw [← Matrix.det_submatrix_equiv_self eTop.symm]; congr 1; ext i j
    simp only [M, Matrix.submatrix_apply, Matrix.toSquareBlockProp_def, Matrix.of_apply,
      petrieBlockMatrix_apply, YoungDiagram.intBetaNumber_apply, heTop,
      rowLen_topSkewPart_lt p c lam i.2, rowLen_topSkewPart_lt p c mu j.2]
    have := htop_lam i.1 i.2; have := htop_mu j.1 j.2
    rw [show ((lam.rowLen i - c : ℕ) : ℤ) - (i : ℤ) - (((mu.rowLen j - c : ℕ) : ℤ) - (j : ℤ)) =
      (lam.rowLen i : ℤ) - (i : ℤ) - ((mu.rowLen j : ℤ) - (j : ℤ)) by omega]
  · rw [← Matrix.det_submatrix_equiv_self eBot.symm]; congr 1; ext i j
    simp only [M, Matrix.submatrix_apply, Matrix.toSquareBlockProp_def, Matrix.of_apply,
      petrieBlockMatrix_apply, YoungDiagram.intBetaNumber_apply, heBot, rowLen_botSkewPart]
    rw [show ((lam.rowLen (p + i) : ℤ) - ((p + i : ℕ) : ℤ)) -
        ((mu.rowLen (p + j) : ℤ) - ((p + j : ℕ) : ℤ)) =
        ((lam.rowLen (p + i) : ℤ) - (i : ℤ)) - ((mu.rowLen (p + j) : ℤ) - (j : ℤ)) by
      push_cast; ring]

private theorem colLen_le_add_botSkewPart (p : ℕ) (D : YoungDiagram) :
    D.colLen 0 ≤ p + (botSkewPart p D).colLen 0 := by
  by_cases hp : D.colLen 0 ≤ p; · exact hp.trans (Nat.le_add_right _ _)
  have hmem := YoungDiagram.mem_iff_lt_rowLen.mp
    (YoungDiagram.mem_iff_lt_colLen.mpr (by omega) : (D.colLen 0 - 1, 0) ∈ D)
  by_contra! hlt
  have h0 : (botSkewPart p D).rowLen (D.colLen 0 - p - 1) = 0 :=
    YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)
  rw [rowLen_botSkewPart, show p + (D.colLen 0 - p - 1) = D.colLen 0 - 1 by omega] at h0; omega

/-- Multiplicativity of `petrieNumber` under a horizontal split (assuming `1 ≤ k`). -/
theorem petrieNumber_eq_mul_of_split {k : ℕ} (hk : 1 ≤ k) (p c : ℕ) {lam mu : YoungDiagram}
    (htop_lam : ∀ i < p, c ≤ lam.rowLen i) (htop_mu : ∀ i < p, c ≤ mu.rowLen i)
    (hbot_lam : lam.rowLen p ≤ c) :
    petrieNumber k lam mu =
      petrieNumber k (topSkewPart p c lam) (topSkewPart p c mu) *
        petrieNumber k (botSkewPart p lam) (botSkewPart p mu) := by
  let m := max ((botSkewPart p lam).colLen 0) ((botSkewPart p mu).colLen 0)
  rw [petrieNumber_eq_det hk lam mu
      ((colLen_le_add_botSkewPart p lam).trans (Nat.add_le_add_left (le_max_left _ _) p))
      ((colLen_le_add_botSkewPart p mu).trans (Nat.add_le_add_left (le_max_right _ _) p)),
    petrieNumber_eq_det hk (topSkewPart p c lam) (topSkewPart p c mu)
      (colLen_topSkewPart_le p c lam) (colLen_topSkewPart_le p c mu),
    petrieNumber_eq_det hk (botSkewPart p lam) (botSkewPart p mu)
      (le_max_left _ _) (le_max_right _ _)]
  exact det_petrieBlockMatrix_add_eq_mul k p m c htop_lam htop_mu hbot_lam

/-- Shifting the first `n` rows of both `lam` and `mu` right by `c` preserves
`petrieBlockMatrix`. -/
theorem petrieBlockMatrix_eq_of_rowLen_eq_add (k n c : ℕ) {lam lam' mu mu' : YoungDiagram}
    (hlam : ∀ i < n, lam'.rowLen i = lam.rowLen i + c)
    (hmu : ∀ i < n, mu'.rowLen i = mu.rowLen i + c) :
    petrieBlockMatrix k lam' mu' n = petrieBlockMatrix k lam mu n := by
  ext i j
  simp only [petrieBlockMatrix_apply, YoungDiagram.intBetaNumber_apply, hlam i.1 i.2, hmu j.1 j.2]
  rw [show ((lam.rowLen i + c : ℕ) : ℤ) - (i : ℤ) - (((mu.rowLen j + c : ℕ) : ℤ) - (j : ℤ)) =
    (lam.rowLen i : ℤ) - (i : ℤ) - ((mu.rowLen j : ℤ) - (j : ℤ)) by push_cast; ring]

/-- Prepending an identical top row `r₀` to both `lam` and `mu` preserves `petrieNumber`
(`1 ≤ k`). -/
theorem petrieNumber_consRow {k : ℕ} (hk : 1 ≤ k) (r₀ : ℕ) {lam mu : YoungDiagram}
    (hlam : lam.rowLen 0 ≤ r₀) (hmu : mu.rowLen 0 ≤ r₀) :
    petrieNumber k (lam.consRow r₀ hlam) (mu.consRow r₀ hmu) = petrieNumber k lam mu := by
  have hsplit := petrieNumber_eq_mul_of_split hk 1 r₀
    (lam := lam.consRow r₀ hlam) (mu := mu.consRow r₀ hmu)
    (fun i hi ↦ by
      obtain rfl : i = 0 := by omega
      exact (YoungDiagram.rowLen_consRow_zero r₀ lam hlam).symm.le)
    (fun i hi ↦ by
      obtain rfl : i = 0 := by omega
      exact (YoungDiagram.rowLen_consRow_zero r₀ mu hmu).symm.le)
    (by simpa using hlam)
  have htop_lam : topSkewPart 1 r₀ (lam.consRow r₀ hlam) = ⊥ :=
    YoungDiagram.rowLen_injective (funext fun i ↦ by rcases i with _ | i <;> simp)
  have htop_mu : topSkewPart 1 r₀ (mu.consRow r₀ hmu) = ⊥ :=
    YoungDiagram.rowLen_injective (funext fun i ↦ by rcases i with _ | i <;> simp)
  have hbot_lam : botSkewPart 1 (lam.consRow r₀ hlam) = lam :=
    YoungDiagram.rowLen_injective (funext fun i ↦ by
      rw [rowLen_botSkewPart, Nat.add_comm 1 i]
      exact YoungDiagram.rowLen_consRow_succ r₀ lam hlam i)
  have hbot_mu : botSkewPart 1 (mu.consRow r₀ hmu) = mu :=
    YoungDiagram.rowLen_injective (funext fun i ↦ by
      rw [rowLen_botSkewPart, Nat.add_comm 1 i]
      exact YoungDiagram.rowLen_consRow_succ r₀ mu hmu i)
  have hbot : petrieNumber k ⊥ ⊥ = 1 := by
    rw [petrieNumber_eq_det hk ⊥ ⊥ (by simp [YoungDiagram.colLen_bot])
      (by simp [YoungDiagram.colLen_bot]), Matrix.det_fin_zero]
  rw [htop_lam, htop_mu, hbot_lam, hbot_mu, hbot, one_mul] at hsplit; exact hsplit

/-! ### 3. Cells, clusters, extended Petrie graph, and the abacus dictionary -/

/-- The **cell index** $i - \lambda_i = -\beta_i^{\mathbb{Z}}(\lambda)$ of row `i : ℕ`. -/
def rowCell (lam : YoungDiagram) (i : ℕ) : ℤ := -lam.intBetaNumber i

/-- Definitional formula for `rowCell`. -/
theorem rowCell_def (lam : YoungDiagram) (i : ℕ) : rowCell lam i = -lam.intBetaNumber i := (rfl)

/-- Evaluation of `rowCell` as `(i : ℤ) - (lam.rowLen i : ℤ)`. -/
@[simp, grind =]
theorem rowCell_apply (lam : YoungDiagram) (i : ℕ) :
    rowCell lam i = (i : ℤ) - (lam.rowLen i : ℤ) := by
  rw [rowCell_def, YoungDiagram.intBetaNumber_apply]; ring

/-- `rowCell` is strictly monotone in the row index `i`. -/
theorem strictMono_rowCell (lam : YoungDiagram) : StrictMono (rowCell lam) :=
  fun _ _ hij ↦ neg_lt_neg (lam.strictAnti_intBetaNumber hij)

/-- The **cluster** of cell `c : ℤ` in the `n`-row Petrie graph of `mu`. -/
def clusterOfCell (mu : YoungDiagram) (n : ℕ) (c : ℤ) : Fin (n + 1) :=
  ⟨((Finset.univ : Finset (Fin n)).filter fun j ↦ -mu.intBetaNumber j.1 < c).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩

theorem clusterOfCell_def (mu : YoungDiagram) (n : ℕ) (c : ℤ) :
    clusterOfCell mu n c =
      ⟨((Finset.univ : Finset (Fin n)).filter fun j ↦ -mu.intBetaNumber j.1 < c).card,
        Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans (by simp))⟩ := (rfl)

@[simp, grind =]
theorem coe_clusterOfCell (mu : YoungDiagram) (n : ℕ) (c : ℤ) :
    (clusterOfCell mu n c : ℕ) =
      ((Finset.univ : Finset (Fin n)).filter fun j ↦ -mu.intBetaNumber j.1 < c).card := (rfl)

@[grind =]
theorem coe_clusterOfCell_le_iff (mu : YoungDiagram) (n : ℕ) (c : ℤ) (j : Fin n) :
    (clusterOfCell mu n c : ℕ) ≤ (j : ℕ) ↔ c ≤ -mu.intBetaNumber j.1 := by
  rw [coe_clusterOfCell]
  let S := (Finset.univ : Finset (Fin n)).filter fun j' ↦ -mu.intBetaNumber j'.1 < c
  refine ⟨fun hcard ↦ ?_, fun hle ↦ ?_⟩
  · by_contra! hlt
    let f : ℕ → Fin n := fun x ↦ if hx : x < n then ⟨x, hx⟩ else j
    have hsub : (Finset.range ((j : ℕ) + 1)).card ≤ S.card :=
      Finset.card_le_card_of_injOn f (fun x hx ↦ by
        have hxn : x < n := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)) j.isLt
        have := mu.strictAnti_intBetaNumber.antitone (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx))
        simp only [f, dite_eq_left hxn, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
          true_and, S]; omega) (fun x hx y hy hxy ↦ by
        have hxn : x < n := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)) j.isLt
        have hyn : y < n := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)) j.isLt
        simpa [f, dite_eq_left hxn, dite_eq_left hyn, Fin.ext_iff] using hxy)
    rw [Finset.card_range] at hsub; dsimp only [S] at hsub; omega
  · have hsub : S.card ≤ (Finset.range (j : ℕ)).card :=
      Finset.card_le_card_of_injOn (fun x ↦ (x : ℕ)) (fun x hx ↦ by
        have := lt_of_lt_of_le (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2 hle
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by
          by_contra! hge; have := mu.strictAnti_intBetaNumber.antitone hge; omega)))
        (fun _ _ _ _ h ↦ Fin.ext h)
    rwa [Finset.card_range] at hsub

theorem lt_coe_clusterOfCell_iff (mu : YoungDiagram) (n : ℕ) (c : ℤ) (j : Fin n) :
    (j : ℕ) < (clusterOfCell mu n c : ℕ) ↔ -mu.intBetaNumber j.1 < c := by
  rw [← not_le, coe_clusterOfCell_le_iff, not_le]

/-- `clusterOfCell mu n` is monotone in `c`. -/
theorem monotone_clusterOfCell (mu : YoungDiagram) (n : ℕ) : Monotone (clusterOfCell mu n) := by
  intro c₁ c₂ hc; rw [Fin.le_iff_val_le_val, coe_clusterOfCell, coe_clusterOfCell]
  exact Finset.card_le_card fun _ hx ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hx).2 hc⟩

theorem clusterOfCell_eq_zero_iff (mu : YoungDiagram) {n : ℕ} (hn : 1 ≤ n) (c : ℤ) :
    clusterOfCell mu n c = 0 ↔ c ≤ -(mu.rowLen 0 : ℤ) := by
  rw [Fin.ext_iff, Fin.val_zero, ← Nat.le_zero, coe_clusterOfCell_le_iff mu n c ⟨0, hn⟩,
    Fin.val_mk, YoungDiagram.intBetaNumber_apply, Nat.cast_zero, sub_zero]

theorem clusterOfCell_eq_last_iff (mu : YoungDiagram) {n : ℕ} (hn : 1 ≤ n) (c : ℤ) :
    clusterOfCell mu n c = Fin.last n ↔ rowCell mu (n - 1) < c := by
  have := (clusterOfCell mu n c).is_le
  rw [Fin.ext_iff, Fin.val_last, show (clusterOfCell mu n c : ℕ) = n ↔
      n - 1 < (clusterOfCell mu n c : ℕ) by omega,
    lt_coe_clusterOfCell_iff mu n c ⟨n - 1, by omega⟩, rowCell_def]

theorem clusterOfCell_eq_last_iff_of_colLen_lt (mu : YoungDiagram) {n : ℕ} (hn : 1 ≤ n)
    (hmu : mu.colLen 0 < n) (c : ℤ) : clusterOfCell mu n c = Fin.last n ↔ (n : ℤ) ≤ c := by
  rw [clusterOfCell_eq_last_iff mu hn c, rowCell_apply,
    YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)]; omega

/-- For any `(n : ℤ) ≤ c`, `clusterOfCell mu n c` equals `Fin.last n`. -/
theorem clusterOfCell_eq_last_of_le (mu : YoungDiagram) {n : ℕ} (c : ℤ) (hc : (n : ℤ) ≤ c) :
    clusterOfCell mu n c = Fin.last n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Fin.ext (by have := (clusterOfCell mu 0 c).isLt; simp)
  · rw [clusterOfCell_eq_last_iff mu hn c, rowCell_apply]; omega

/-- Explicit formula for `clusterOfCell ⊥ n c`. -/
theorem clusterOfCell_bot (n : ℕ) (c : ℤ) : (clusterOfCell ⊥ n c : ℕ) = min c.toNat n := by
  rw [coe_clusterOfCell, ← Finset.card_range (min c.toNat n)]
  refine Finset.card_bij (fun j _ ↦ (j : ℕ)) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ?_)
  · have hjc := (Finset.mem_filter.mp hj).2
    simp only [YoungDiagram.intBetaNumber_apply, YoungDiagram.rowLen_bot, Nat.cast_zero,
      zero_sub, neg_neg] at hjc
    exact Finset.mem_range.mpr (lt_min (by omega) j.isLt)
  · have hk' := Finset.mem_range.mp hk
    refine ⟨⟨k, lt_of_lt_of_le hk' (min_le_right _ _)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ?_⟩, rfl⟩
    simp only [YoungDiagram.intBetaNumber_apply, YoungDiagram.rowLen_bot, Nat.cast_zero,
      zero_sub, neg_neg]; have := lt_of_lt_of_le hk' (min_le_left _ _); omega

/-- Endpoint pair `(a_i, b_i)` of row `i` of `petrieBlockMatrix k lam mu n`. -/
def skewPetrieEndpoints (k : ℕ) (lam mu : YoungDiagram) (n : ℕ) (i : Fin n) :
    Fin (n + 1) × Fin (n + 1) :=
  (clusterOfCell mu n (rowCell lam i), clusterOfCell mu n (rowCell lam i + (k : ℤ)))

theorem skewPetrieEndpoints_def (k : ℕ) (lam mu : YoungDiagram) (n : ℕ) (i : Fin n) :
    skewPetrieEndpoints k lam mu n i =
      (clusterOfCell mu n (rowCell lam i), clusterOfCell mu n (rowCell lam i + (k : ℤ))) := (rfl)

/-- The first endpoint of `skewPetrieEndpoints` is at most the second. -/
theorem skewPetrieEndpoints_fst_le_snd (k : ℕ) (lam mu : YoungDiagram) (n : ℕ) (i : Fin n) :
    (skewPetrieEndpoints k lam mu n i).1 ≤ (skewPetrieEndpoints k lam mu n i).2 :=
  monotone_clusterOfCell mu n (by omega)

/-- Row `i` of `petrieBlockMatrix k lam mu n` is the indicator of `[a_i, b_i)`. -/
theorem petrieBlockMatrix_apply_eq_interval (k : ℕ) (lam mu : YoungDiagram) (n : ℕ) (i j : Fin n) :
    petrieBlockMatrix k lam mu n i j =
      if ((skewPetrieEndpoints k lam mu n i).1 : ℕ) ≤ (j : ℕ) ∧
          (j : ℕ) < ((skewPetrieEndpoints k lam mu n i).2 : ℕ) then 1 else 0 := by
  rw [petrieBlockMatrix_apply, skewPetrieEndpoints_def]
  simp only [coe_clusterOfCell_le_iff, lt_coe_clusterOfCell_iff, rowCell_def]
  congr 1; simp only [eq_iff_iff]; omega

/-- Vertical adjacency in the extended $k$-Petrie graph: `d = c + k` and `c = rowCell lam i`. -/
def hasVerticalEdge (k : ℕ) (lam : YoungDiagram) (c d : ℤ) : Prop :=
  d = c + (k : ℤ) ∧ ∃ i : ℕ, rowCell lam i = c

@[simp, grind =]
theorem hasVerticalEdge_iff (k : ℕ) (lam : YoungDiagram) (c d : ℤ) :
    hasVerticalEdge k lam c d ↔ d = c + (k : ℤ) ∧ ∃ i : ℕ, rowCell lam i = c := Iff.rfl

/-- Vertical edge `(c, c + k)` corresponds to `mayaSeq lam (-c) = true`. -/
theorem hasVerticalEdge_iff_mayaSeq (k : ℕ) (lam : YoungDiagram) (c : ℤ) :
    hasVerticalEdge k lam c (c + (k : ℤ)) ↔ mayaSeq lam (-c) = true := by
  rw [hasVerticalEdge_iff, mayaSeq_eq_true_iff]
  exact ⟨fun ⟨_, i, hi⟩ ↦ ⟨i, by rw [rowCell_def] at hi; omega⟩,
    fun ⟨i, hi⟩ ↦ ⟨rfl, i, by rw [rowCell_def]; omega⟩⟩

/-- Cells `c` and `c + 1` (`c + 1 ≤ n`) merge iff `mayaSeq mu (-c) = false`. -/
theorem clusterOfCell_eq_succ_iff_mayaSeq (mu : YoungDiagram) {n : ℕ} (hmu : mu.colLen 0 ≤ n)
    {c : ℤ} (hc : c + 1 ≤ (n : ℤ)) :
    clusterOfCell mu n c = clusterOfCell mu n (c + 1) ↔ mayaSeq mu (-c) = false := by
  let S₁ := (Finset.univ : Finset (Fin n)).filter fun j ↦ -mu.intBetaNumber j.1 < c
  let S₂ := (Finset.univ : Finset (Fin n)).filter fun j ↦ -mu.intBetaNumber j.1 < c + 1
  have hsub : S₁ ⊆ S₂ := fun _ hx ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hx).2 (by omega)⟩
  have hcard : S₁.card = S₂.card ↔ ¬ ∃ j : Fin n, -mu.intBetaNumber j.1 = c := by
    refine ⟨fun h ⟨j, hj⟩ ↦ ?_, fun hnot ↦ congrArg Finset.card (by
      ext j; simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ by omega, fun h ↦ lt_of_le_of_ne (by omega) fun heq ↦ hnot ⟨j, heq⟩⟩)⟩
    have hj2 : j ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    rw [← Finset.eq_of_subset_of_card_le hsub h.ge] at hj2
    have := (Finset.mem_filter.mp hj2).2; omega
  rw [Fin.ext_iff, coe_clusterOfCell, coe_clusterOfCell, hcard, Bool.eq_false_iff, ne_eq,
    mayaSeq_eq_true_iff]
  refine not_congr ⟨fun ⟨j, hj⟩ ↦ ⟨j.1, by omega⟩, fun ⟨r, hr⟩ ↦ ?_⟩
  by_cases hrn : r < n
  · exact ⟨⟨r, hrn⟩, by dsimp only; omega⟩
  · have := mu.intBetaNumber_eq_neg_of_colLen_le (hmu.trans (not_lt.mp hrn)); omega

/-- For `lam.colLen 0 ≤ n` and `j < n`, `mayaSeq lam (-j) = true` iff `j` is a row cell. -/
theorem mayaSeq_eq_true_iff_exists_rowCell {lam : YoungDiagram} {n : ℕ} (hlam : lam.colLen 0 ≤ n)
    {j : ℤ} (hj : j < (n : ℤ)) : mayaSeq lam (-j) = true ↔ ∃ i : Fin n, rowCell lam i = j := by
  rw [mayaSeq_eq_true_iff]
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ⟨i.1, by rw [rowCell_def] at hi; omega⟩⟩
  by_cases hrn : r < n
  · exact ⟨⟨r, hrn⟩, by rw [rowCell_def]; dsimp only; omega⟩
  · have := lam.intBetaNumber_eq_neg_of_colLen_le (hlam.trans (not_lt.mp hrn)); omega

/-- Endpoints of row `i` in `skewPetrieEndpoints k lam ⊥ n` clamp into `Fin (n + 1)`. -/
theorem skewPetrieEndpoints_bot_eq (k : ℕ) (lam : YoungDiagram) (n : ℕ) (i : Fin n) :
    ((skewPetrieEndpoints k lam ⊥ n i).1 : ℕ) = min (rowCell lam i).toNat n ∧
      ((skewPetrieEndpoints k lam ⊥ n i).2 : ℕ) = min (rowCell lam i + (k : ℤ)).toNat n :=
  ⟨clusterOfCell_bot n _, clusterOfCell_bot n _⟩

/-- For `1 ≤ k` and `lam.colLen 0 ≤ n`, `k ≤ lam.rowLen 0` iff `lam / ⊥` has self-loop `(0, 0)`. -/
theorem rowLen_zero_ge_iff_exists_skewPetrieEndpoints_bot_eq_zero {k : ℕ} (hk : 1 ≤ k)
    (lam : YoungDiagram) {n : ℕ} (hlam : lam.colLen 0 ≤ n) :
    k ≤ lam.rowLen 0 ↔ ∃ i : Fin n, skewPetrieEndpoints k lam ⊥ n i = (0, 0) := by
  refine ⟨fun hrow ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · have hcol : 0 < lam.colLen 0 :=
      YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr (by omega))
    refine ⟨⟨0, lt_of_lt_of_le hcol hlam⟩, Prod.ext ?_ ?_⟩ <;>
    · simp only [Fin.ext_iff, Fin.val_zero, skewPetrieEndpoints_def, clusterOfCell_bot,
        rowCell_apply, Nat.cast_zero, zero_sub]; omega
  · have h0 := congrArg Prod.snd hi
    simp only [skewPetrieEndpoints_def, Fin.ext_iff, Fin.val_zero, clusterOfCell_bot,
      rowCell_apply] at h0
    have := i.isLt; have := lam.rowLen_anti 0 i (Nat.zero_le _); omega

/-! ### 4. Removing and adding a $k$-ribbon on Maya diagrams, abaci, and Petrie matrices -/

/-- Starting content of a rim hook `lam / nu`: `nu.intBetaNumber b` at the maximum row `b`. -/
def rimHookStartContent (lam nu : YoungDiagram) : ℤ :=
  if h : (lam.rimHookRows nu).Nonempty then nu.intBetaNumber ((lam.rimHookRows nu).max' h) else 0

theorem rimHookStartContent_def (lam nu : YoungDiagram) :
    rimHookStartContent lam nu =
      if h : (lam.rimHookRows nu).Nonempty then nu.intBetaNumber ((lam.rimHookRows nu).max' h)
      else 0 := (rfl)

/-- For `lam.rimHookRows nu = Finset.Icc a b`, `rimHookStartContent lam nu = nu.intBetaNumber b`. -/
theorem rimHookStartContent_eq_of_rimHookRows_eq_Icc {lam nu : YoungDiagram} {a b : ℕ}
    (h : lam.IsRimHook nu) (hab : lam.rimHookRows nu = Finset.Icc a b) :
    rimHookStartContent lam nu = nu.intBetaNumber b := by
  rw [rimHookStartContent_def, dite_eq_left h.rimHookRows_nonempty]
  exact congrArg nu.intBetaNumber ((Finset.max'_eq_iff _ _ b).mpr
    ⟨hab ▸ Finset.mem_Icc.mpr ⟨h.le_of_rimHookRows_eq_Icc hab, le_rfl⟩,
      fun y hy ↦ (Finset.mem_Icc.mp (hab ▸ hy)).2⟩)

/-- `rimHookStartContent lam nu` equals `YoungDiagram.cellContent (b, nu.rowLen b)`. -/
theorem rimHookStartContent_eq_cellContent {lam nu : YoungDiagram} {a b : ℕ}
    (h : lam.IsRimHook nu) (hab : lam.rimHookRows nu = Finset.Icc a b) :
    rimHookStartContent lam nu = YoungDiagram.cellContent (b, nu.rowLen b) := by
  rw [rimHookStartContent_eq_of_rimHookRows_eq_Icc h hab, YoungDiagram.intBetaNumber_apply,
    YoungDiagram.cellContent_mk]

/-- `(b, nu.rowLen b)` is the bottom-leftmost cell of `lam.cells \ nu.cells`. -/
theorem bottomLeftCell_mem_sdiff {lam nu : YoungDiagram} {a b : ℕ} (h : lam.IsRimHook nu)
    (hab : lam.rimHookRows nu = Finset.Icc a b) :
    (b, nu.rowLen b) ∈ lam.cells \ nu.cells ∧
      ∀ c ∈ lam.cells \ nu.cells, c.1 ≤ b ∧ (c.1 = b → nu.rowLen b ≤ c.2) := by
  have hb :=
    YoungDiagram.rowLen_lt_of_rimHookRows_eq_Icc hab (h.le_of_rimHookRows_eq_Icc hab) le_rfl
  refine ⟨Finset.mem_sdiff.mpr ⟨YoungDiagram.mem_iff_lt_rowLen.mpr hb,
    fun hm ↦ lt_irrefl _ (YoungDiagram.mem_iff_lt_rowLen.mp hm)⟩, ?_⟩
  intro c hc; rcases Finset.mem_sdiff.mp hc with ⟨hlam, hnu⟩
  rw [YoungDiagram.mem_cells] at hlam hnu
  have hlam' : c.2 < lam.rowLen c.1 := YoungDiagram.mem_iff_lt_rowLen.mp hlam
  have hnu' : ¬ c.2 < nu.rowLen c.1 := mt YoungDiagram.mem_iff_lt_rowLen.mpr hnu
  have hc_mem : c.1 ∈ lam.rimHookRows nu := YoungDiagram.mem_rimHookRows.mpr (by omega)
  rw [hab, Finset.mem_Icc] at hc_mem
  exact ⟨hc_mem.2, fun heq ↦ by rw [heq] at hnu'; omega⟩

private theorem intBetaNumber_eq_of_notMem_rimHookRows {lam nu : YoungDiagram} {a b i : ℕ}
    (h : lam.IsRimHook nu) (hab : lam.rimHookRows nu = Finset.Icc a b) (hi : i < a ∨ b < i) :
    nu.intBetaNumber i = lam.intBetaNumber i := by
  simp only [YoungDiagram.intBetaNumber_apply, YoungDiagram.rowLen_eq_of_notMem_rimHookRows h.le
    (i := i) (by rw [hab, Finset.mem_Icc]; omega)]

private theorem intBetaNumber_eq_succ_of_rimHook {lam nu : YoungDiagram} {a b i : ℕ}
    (h : lam.IsRimHook nu) (hab : lam.rimHookRows nu = Finset.Icc a b) (hai : a ≤ i)
    (hib : i < b) : nu.intBetaNumber i = lam.intBetaNumber (i + 1) := by
  have h1 := h.betaNumber_eq_betaNumber_succ hab hai hib (Nat.lt_succ_self b); zify at h1
  rw [nu.betaNumber_eq_intBetaNumber_add (by omega : i < b + 1),
    lam.betaNumber_eq_intBetaNumber_add (by omega : i + 1 < b + 1)] at h1; omega

private theorem intBetaNumber_top_eq_start_add_card {lam nu : YoungDiagram} {a b : ℕ}
    (h : lam.IsRimHook nu) (hab : lam.rimHookRows nu = Finset.Icc a b) :
    lam.intBetaNumber a = rimHookStartContent lam nu + ((lam.card - nu.card : ℕ) : ℤ) := by
  have hle := h.le_of_rimHookRows_eq_Icc hab; have hlt := h.card_lt
  have h1 := h.card_add_betaNumber hab (Nat.lt_succ_self b); zify at h1
  rw [lam.betaNumber_eq_intBetaNumber_add (by omega : a < b + 1),
    nu.betaNumber_eq_intBetaNumber_add (Nat.lt_succ_self b),
    ← rimHookStartContent_eq_of_rimHookRows_eq_Icc h hab] at h1; omega

private theorem intBetaNumber_ne_start_add_card {lam nu : YoungDiagram} {a b : ℕ}
    (h : lam.IsRimHook nu) (hab : lam.rimHookRows nu = Finset.Icc a b) (i : ℕ) :
    nu.intBetaNumber i ≠ rimHookStartContent lam nu + ((lam.card - nu.card : ℕ) : ℤ) := by
  let r := max i b + 1; have hlt := h.card_lt
  have hne := h.betaNumber_ne_betaNumber_add hab (by omega : i < r) (by omega : b < r); zify at hne
  rw [nu.betaNumber_eq_intBetaNumber_add (by omega : i < r),
    nu.betaNumber_eq_intBetaNumber_add (by omega : b < r),
    ← rimHookStartContent_eq_of_rimHookRows_eq_Icc h hab] at hne; omega

private theorem intBetaNumber_lam_ne_start {lam nu : YoungDiagram} {a b : ℕ}
    (h : lam.IsRimHook nu) (hab : lam.rimHookRows nu = Finset.Icc a b) (i : ℕ) :
    lam.intBetaNumber i ≠ rimHookStartContent lam nu := by
  have hle := h.le_of_rimHookRows_eq_Icc hab; have hlt := h.card_lt
  rw [rimHookStartContent_eq_of_rimHookRows_eq_Icc h hab]; intro heq
  rcases lt_or_ge i a with hia | hai
  · exact absurd (nu.strictAnti_intBetaNumber.injective
      ((intBetaNumber_eq_of_notMem_rimHookRows h hab (Or.inl hia)).trans heq)) (by omega)
  · rcases eq_or_lt_of_le hai with rfl | hai'
    · have htop := intBetaNumber_top_eq_start_add_card h hab
      rw [rimHookStartContent_eq_of_rimHookRows_eq_Icc h hab] at htop; omega
    · rcases le_or_gt i b with hib | hbi
      · have h1 := intBetaNumber_eq_succ_of_rimHook h hab (by omega : a ≤ i - 1) (by omega)
        rw [show i - 1 + 1 = i by omega] at h1
        exact absurd (nu.strictAnti_intBetaNumber.injective (h1.trans heq)) (by omega)
      · exact absurd (nu.strictAnti_intBetaNumber.injective
          ((intBetaNumber_eq_of_notMem_rimHookRows h hab (Or.inr hbi)).trans heq)) (by omega)

/-- Removing a $k$-ribbon `lam / nu` starting at `s = rimHookStartContent lam nu` sets `mayaSeq`
at `s` to `true` and at `s + k` to `false`, leaving all other entries unchanged. -/
theorem mayaSeq_removeRimHook {lam nu : YoungDiagram} (h : lam.IsRimHook nu) (z : ℤ) :
    mayaSeq nu z =
      if z = rimHookStartContent lam nu then true
      else if z = rimHookStartContent lam nu + ((lam.card - nu.card : ℕ) : ℤ) then false
      else mayaSeq lam z := by
  classical
  obtain ⟨a, b, _, hab⟩ := h.exists_rimHookRows_eq_Icc
  by_cases hzs : z = rimHookStartContent lam nu
  · rw [ite_eq_left hzs, mayaSeq_eq_true_iff]
    exact ⟨b, (rimHookStartContent_eq_of_rimHookRows_eq_Icc h hab ▸ hzs).symm⟩
  · rw [ite_eq_right hzs]
    by_cases hzsk : z = rimHookStartContent lam nu + ((lam.card - nu.card : ℕ) : ℤ)
    · rw [ite_eq_left hzsk, Bool.eq_false_iff, ne_eq, mayaSeq_eq_true_iff]
      exact fun ⟨i, hi⟩ ↦ intBetaNumber_ne_start_add_card h hab i (hi.trans hzsk)
    · rw [ite_eq_right hzsk, Bool.eq_iff_iff, mayaSeq_eq_true_iff, mayaSeq_eq_true_iff]
      refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
      · rcases lt_or_ge i a with hia | hai
        · exact ⟨i, (intBetaNumber_eq_of_notMem_rimHookRows h hab (Or.inl hia)).symm.trans hi⟩
        · rcases lt_trichotomy i b with hib | rfl | hbi
          · exact ⟨i + 1, (intBetaNumber_eq_succ_of_rimHook h hab hai hib).symm.trans hi⟩
          · exact False.elim
              (hzs (hi.symm.trans (rimHookStartContent_eq_of_rimHookRows_eq_Icc h hab).symm))
          · exact ⟨i, (intBetaNumber_eq_of_notMem_rimHookRows h hab (Or.inr hbi)).symm.trans hi⟩
      · rcases lt_or_ge i a with hia | hai
        · exact ⟨i, (intBetaNumber_eq_of_notMem_rimHookRows h hab (Or.inl hia)).trans hi⟩
        · rcases eq_or_lt_of_le hai with rfl | hai'
          · exact False.elim (hzsk (hi.symm.trans (intBetaNumber_top_eq_start_add_card h hab)))
          · rcases le_or_gt i b with hib | hbi
            · have h1 := intBetaNumber_eq_succ_of_rimHook h hab (by omega : a ≤ i - 1) (by omega)
              rw [show i - 1 + 1 = i by omega] at h1; exact ⟨i - 1, h1.trans hi⟩
            · exact ⟨i, (intBetaNumber_eq_of_notMem_rimHookRows h hab (Or.inr hbi)).trans hi⟩

/-- `lam.rimHookHeight nu` equals the count of `true` entries of `mayaSeq lam` in `(s, s + k)`. -/
theorem card_filter_mayaSeq_Ioo {lam nu : YoungDiagram} (h : lam.IsRimHook nu) :
    ((Finset.Ioo (rimHookStartContent lam nu)
        (rimHookStartContent lam nu + ((lam.card - nu.card : ℕ) : ℤ))).filter
      fun z ↦ mayaSeq lam z = true).card = lam.rimHookHeight nu := by
  obtain ⟨a, b, hle, hab⟩ := h.exists_rimHookRows_eq_Icc
  symm; rw [← h.card_filter_betaNumber hab (Nat.lt_succ_self b)]
  refine Finset.card_bij (fun i _ ↦ lam.intBetaNumber i) (fun i hi ↦ ?_)
    (fun _ _ _ _ hij ↦ lam.strictAnti_intBetaNumber.injective hij) (fun z hz ↦ ?_)
  · obtain ⟨hir, hlow, hhigh⟩ := Finset.mem_filter.mp hi; rw [Finset.mem_range] at hir
    zify at hlow hhigh
    rw [nu.betaNumber_eq_intBetaNumber_add (Nat.lt_succ_self b),
      lam.betaNumber_eq_intBetaNumber_add hir] at hlow
    rw [lam.betaNumber_eq_intBetaNumber_add hir,
      lam.betaNumber_eq_intBetaNumber_add (by omega : a < b + 1)] at hhigh
    have htop := intBetaNumber_top_eq_start_add_card h hab
    rw [rimHookStartContent_eq_of_rimHookRows_eq_Icc h hab] at htop
    rw [Finset.mem_filter, Finset.mem_Ioo, rimHookStartContent_eq_of_rimHookRows_eq_Icc h hab]
    exact ⟨⟨by omega, by omega⟩, (mayaSeq_eq_true_iff lam _).mpr ⟨i, rfl⟩⟩
  · obtain ⟨hz_ioo, hz_maya⟩ := Finset.mem_filter.mp hz; rw [Finset.mem_Ioo] at hz_ioo
    obtain ⟨i, rfl⟩ := (mayaSeq_eq_true_iff lam z).mp hz_maya
    have hib : i < b + 1 := by
      by_contra! hbi
      have := intBetaNumber_eq_of_notMem_rimHookRows h hab (Or.inr (by omega : b < i))
      have := nu.strictAnti_intBetaNumber (by omega : b < i)
      rw [rimHookStartContent_eq_of_rimHookRows_eq_Icc h hab] at hz_ioo; omega
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hib, ?_⟩, rfl⟩
    zify; rw [nu.betaNumber_eq_intBetaNumber_add (Nat.lt_succ_self b),
      lam.betaNumber_eq_intBetaNumber_add hib,
      lam.betaNumber_eq_intBetaNumber_add (by omega : a < b + 1),
      intBetaNumber_top_eq_start_add_card h hab,
      ← rimHookStartContent_eq_of_rimHookRows_eq_Icc h hab]; omega

/-- Abacus-runner description of removing a $k$-ribbon on runner `r` of `s = k * q₀ + r`. -/
theorem abacusRunner_removeRimHook {lam nu : YoungDiagram} (h : lam.IsRimHook nu)
    {r : ℕ} {q₀ : ℤ} (hr : r < lam.card - nu.card)
    (hs : rimHookStartContent lam nu = ((lam.card - nu.card : ℕ) : ℤ) * q₀ + (r : ℤ)) :
    q₀ ∉ lam.abacusRunner (lam.card - nu.card) r ∧
      q₀ + 1 ∈ lam.abacusRunner (lam.card - nu.card) r ∧
      nu.abacusRunner (lam.card - nu.card) r =
        insert q₀ (lam.abacusRunner (lam.card - nu.card) r \ {q₀ + 1}) ∧
      ∀ r' < lam.card - nu.card, r' ≠ r →
        nu.abacusRunner (lam.card - nu.card) r' = lam.abacusRunner (lam.card - nu.card) r' := by
  let k := lam.card - nu.card; obtain ⟨a, b, _, hab⟩ := h.exists_rimHookRows_eq_Icc
  refine ⟨fun hmem ↦ by
      obtain ⟨i, hi⟩ := YoungDiagram.mem_abacusRunner_iff.mp hmem
      exact intBetaNumber_lam_ne_start h hab i (hi.trans hs.symm),
    YoungDiagram.mem_abacusRunner_iff.mpr
      ⟨a, by rw [intBetaNumber_top_eq_start_add_card h hab, hs]; ring⟩, ?_, fun r' hr' hne ↦ ?_⟩
  · ext q; rw [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff,
      ← mayaSeq_mul_add_eq_true_iff_mem_abacusRunner,
      ← mayaSeq_mul_add_eq_true_iff_mem_abacusRunner, mayaSeq_removeRimHook h]
    have hq0 : (k : ℤ) * q + (r : ℤ) = rimHookStartContent lam nu ↔ q = q₀ :=
      ⟨fun hq ↦ by rw [hs] at hq; nlinarith, fun hq ↦ by subst hq; exact hs.symm⟩
    have hq1 : (k : ℤ) * q + (r : ℤ) = rimHookStartContent lam nu + (k : ℤ) ↔ q = q₀ + 1 :=
      ⟨fun hq ↦ by rw [hs] at hq; nlinarith, fun hq ↦ by subst hq; rw [hs]; ring⟩
    by_cases h0 : q = q₀
    · rw [ite_eq_left (hq0.mpr h0)]; simp [h0]
    · by_cases h1 : q = q₀ + 1
      · rw [ite_eq_right (mt hq0.mp h0), ite_eq_left (hq1.mpr h1)]; simp [h1]
      · rw [ite_eq_right (mt hq0.mp h0), ite_eq_right (mt hq1.mp h1)]; simp [h0, h1]
  · ext q; rw [← mayaSeq_mul_add_eq_true_iff_mem_abacusRunner,
      ← mayaSeq_mul_add_eq_true_iff_mem_abacusRunner, mayaSeq_removeRimHook h]
    have hmod : ∀ c : ℤ, (k : ℤ) * q + (r' : ℤ) ≠ (k : ℤ) * c + (r : ℤ) := fun c heq ↦ by
      have hm := congrArg (· % (k : ℤ)) heq
      rw [Int.mul_add_emod_self_left, Int.mul_add_emod_self_left,
        Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at hm
      exact hne (by omega)
    rw [ite_eq_right (by rw [hs]; exact hmod q₀),
      ite_eq_right (by rw [hs]; exact fun heq ↦ hmod (q₀ + 1) (by linarith))]

/-- Extended Petrie-graph effect of removing a $k$-ribbon `lam / nu`: the vertical edge
`(m - k, m)` moves to `(m, m + k)`, while all others remain unchanged. -/
theorem hasVerticalEdge_removeRimHook {lam nu : YoungDiagram} (h : lam.IsRimHook nu) :
    let k := lam.card - nu.card; let m := -rimHookStartContent lam nu
    hasVerticalEdge k lam (m - (k : ℤ)) m ∧ ¬ hasVerticalEdge k lam m (m + (k : ℤ)) ∧
      ¬ hasVerticalEdge k nu (m - (k : ℤ)) m ∧ hasVerticalEdge k nu m (m + (k : ℤ)) ∧
      ∀ c : ℤ, c ≠ m - (k : ℤ) → c ≠ m →
        (hasVerticalEdge k nu c (c + (k : ℤ)) ↔ hasVerticalEdge k lam c (c + (k : ℤ))) := by
  intro k m; obtain ⟨a, b, _, hab⟩ := h.exists_rimHookRows_eq_Icc
  have h1 : hasVerticalEdge k lam (m - (k : ℤ)) m := by
    refine ⟨by ring, a, ?_⟩
    rw [rowCell_def, intBetaNumber_top_eq_start_add_card h hab]; dsimp [m, k]; ring
  have h3' : ¬ hasVerticalEdge k nu (m - (k : ℤ)) ((m - (k : ℤ)) + (k : ℤ)) := by
    rw [hasVerticalEdge_iff_mayaSeq, mayaSeq_removeRimHook h,
      ite_eq_right (by have := h.card_lt; dsimp [m, k]; omega),
      ite_eq_left (by dsimp [m, k]; ring)]; exact Bool.false_ne_true
  refine ⟨h1, fun hve ↦ ?_, by simpa [sub_add_cancel] using h3',
    by rw [hasVerticalEdge_iff_mayaSeq, mayaSeq_removeRimHook h, ite_eq_left (by dsimp [m]; ring)],
    fun c hc1 hc2 ↦ by
      rw [hasVerticalEdge_iff_mayaSeq, hasVerticalEdge_iff_mayaSeq, mayaSeq_removeRimHook h,
        ite_eq_right (by dsimp [m] at hc2; omega), ite_eq_right (by dsimp [m, k] at hc1; omega)]⟩
  rw [hasVerticalEdge_iff_mayaSeq] at hve; dsimp [m] at hve
  rw [neg_neg, mayaSeq_eq_true_iff] at hve
  exact absurd hve.choose_spec (intBetaNumber_lam_ne_start h hab _)

/-- `lam.rimHookHeight nu` equals the count of rows `r < n` with `m - k < rowCell lam r < m`. -/
theorem card_filter_rowCell_removeRimHook {lam nu : YoungDiagram} (h : lam.IsRimHook nu) {n : ℕ}
    (hlam : lam.colLen 0 ≤ n) :
    ((Finset.range n).filter fun r ↦
        -rimHookStartContent lam nu - ((lam.card - nu.card : ℕ) : ℤ) < rowCell lam r ∧
          rowCell lam r < -rimHookStartContent lam nu).card = lam.rimHookHeight nu := by
  obtain ⟨a, b, _, hab⟩ := h.exists_rimHookRows_eq_Icc
  have hbn : b < n := (h.lt_colLen_of_rimHookRows_eq_Icc hab).trans_le hlam
  rw [← card_filter_mayaSeq_Ioo h]
  refine Finset.card_bij (fun r _ ↦ -rowCell lam r)
    (fun r hr ↦ by
      have := (Finset.mem_filter.mp hr).2
      rw [Finset.mem_filter, Finset.mem_Ioo, mayaSeq_eq_true_iff]
      exact ⟨⟨by omega, by omega⟩, ⟨r, by rw [rowCell_def, neg_neg]⟩⟩)
    (fun _ _ _ _ heq ↦ lam.strictAnti_intBetaNumber.injective (by simpa [rowCell_def] using heq))
    (fun z hz ↦ ?_)
  obtain ⟨hz_ioo, hz_maya⟩ := Finset.mem_filter.mp hz; rw [Finset.mem_Ioo] at hz_ioo
  obtain ⟨r, hr⟩ := (mayaSeq_eq_true_iff lam z).mp hz_maya
  have hrn : r < n := by
    by_contra! hnr; have := intBetaNumber_eq_of_notMem_rimHookRows h hab (Or.inr (by omega : b < r))
    have := nu.strictAnti_intBetaNumber (by omega : b < r)
    rw [rimHookStartContent_eq_of_rimHookRows_eq_Icc h hab] at hz_ioo; omega
  exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrn, by rw [rowCell_def, hr]; omega⟩,
    by rw [rowCell_def, neg_neg, hr]⟩

/-- Removing `lam / nu` replaces `rowCell lam a` with `-rimHookStartContent lam nu` and cycles
rows `a, …, b` via `Fin.cycleIcc`. -/
theorem rowCell_removeRimHook_eq_update_comp_cycleIcc {lam nu : YoungDiagram}
    (h : lam.IsRimHook nu) {a b n : ℕ} (hab : lam.rimHookRows nu = Finset.Icc a b)
    (hbn : b < n) :
    (fun r : Fin n ↦ rowCell nu r.1) =
      Function.update (fun r : Fin n ↦ rowCell lam r.1)
          ⟨a, (h.le_of_rimHookRows_eq_Icc hab).trans_lt hbn⟩ (-rimHookStartContent lam nu) ∘
        Fin.cycleIcc ⟨a, (h.le_of_rimHookRows_eq_Icc hab).trans_lt hbn⟩ ⟨b, hbn⟩ := by
  have hle := h.le_of_rimHookRows_eq_Icc hab; have : NeZero n := ⟨by omega⟩
  funext ⟨i, hi⟩; simp only [Function.comp_apply]
  rcases lt_or_ge i a with hia | hai
  · rw [Fin.cycleIcc_of_lt (Fin.mk_lt_mk.mpr hia),
      Function.update_of_ne (by simp [Fin.ext_iff]; omega),
      rowCell_def, rowCell_def, intBetaNumber_eq_of_notMem_rimHookRows h hab (Or.inl hia)]
  · rcases lt_trichotomy i b with hib | rfl | hbi
    · rw [Fin.cycleIcc_of_ge_of_lt (Fin.mk_le_mk.mpr hai) (Fin.mk_lt_mk.mpr hib),
        Function.update_of_ne (by
          simp only [ne_eq, Fin.ext_iff, Fin.val_add, Fin.val_one']
          rw [Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega : i + 1 < n)]; omega)]
      simp only [rowCell_def, Fin.val_add, Fin.val_one', Nat.add_mod_mod,
        Nat.mod_eq_of_lt (by omega : i + 1 < n), intBetaNumber_eq_succ_of_rimHook h hab hai hib]
    · rw [Fin.cycleIcc_of_last (Fin.mk_le_mk.mpr hle), Function.update_self, rowCell_def,
        rimHookStartContent_eq_of_rimHookRows_eq_Icc h hab]
    · rw [Fin.cycleIcc_of_gt (Fin.mk_lt_mk.mpr hbi),
        Function.update_of_ne (by simp [Fin.ext_iff]; omega),
        rowCell_def, rowCell_def, intBetaNumber_eq_of_notMem_rimHookRows h hab (Or.inr hbi)]

/-- Matrix-level effect of removing a $k$-ribbon `lam / nu` on `petrieBlockMatrix`. -/
theorem petrieBlockMatrix_removeRimHook {lam nu : YoungDiagram} (h : lam.IsRimHook nu)
    (k : ℕ) (mu : YoungDiagram) {a b n : ℕ} (hab : lam.rimHookRows nu = Finset.Icc a b)
    (hbn : b < n) :
    petrieBlockMatrix k nu mu n =
      (Matrix.updateRow (petrieBlockMatrix k lam mu n)
          ⟨a, (h.le_of_rimHookRows_eq_Icc hab).trans_lt hbn⟩
          (fun j : Fin n ↦
            if 0 ≤ rimHookStartContent lam nu - mu.intBetaNumber j.1 ∧
                rimHookStartContent lam nu - mu.intBetaNumber j.1 < (k : ℤ) then
              1 else 0)).submatrix
        (Fin.cycleIcc ⟨a, (h.le_of_rimHookRows_eq_Icc hab).trans_lt hbn⟩ ⟨b, hbn⟩) id := by
  have hrc := rowCell_removeRimHook_eq_update_comp_cycleIcc h hab hbn
  let aFin : Fin n := ⟨a, (h.le_of_rimHookRows_eq_Icc hab).trans_lt hbn⟩
  ext i j; rw [Matrix.submatrix_apply, id_eq, petrieBlockMatrix_apply]
  have hi := congrFun hrc i; dsimp only [Function.comp_apply] at hi
  by_cases hca : Fin.cycleIcc aFin ⟨b, hbn⟩ i = aFin
  · rw [hca, Matrix.updateRow_self]; rw [hca, Function.update_self] at hi
    rw [show nu.intBetaNumber i.1 = rimHookStartContent lam nu by have := rowCell_def nu i.1; omega]
  · rw [Matrix.updateRow_ne hca, petrieBlockMatrix_apply]; rw [Function.update_of_ne hca] at hi
    rw [show nu.intBetaNumber i.1 = lam.intBetaNumber (Fin.cycleIcc aFin ⟨b, hbn⟩ i).1 by
      rw [rowCell_def, rowCell_def] at hi; omega]

/-- Determinant relation for `petrieBlockMatrix_removeRimHook`. -/
theorem det_petrieBlockMatrix_removeRimHook {lam nu : YoungDiagram} (h : lam.IsRimHook nu)
    (k : ℕ) (mu : YoungDiagram) {a b n : ℕ} (hab : lam.rimHookRows nu = Finset.Icc a b)
    (hbn : b < n) :
    (petrieBlockMatrix k nu mu n).det =
      (-1 : ℤ) ^ lam.rimHookHeight nu *
        (Matrix.updateRow (petrieBlockMatrix k lam mu n)
            ⟨a, (h.le_of_rimHookRows_eq_Icc hab).trans_lt hbn⟩
            (fun j : Fin n ↦
              if 0 ≤ rimHookStartContent lam nu - mu.intBetaNumber j.1 ∧
                  rimHookStartContent lam nu - mu.intBetaNumber j.1 < (k : ℤ) then
                1 else 0)).det := by
  rw [petrieBlockMatrix_removeRimHook h k mu hab hbn, Matrix.det_permute,
    Fin.sign_cycleIcc_of_le (Fin.mk_le_mk.mpr (h.le_of_rimHookRows_eq_Icc hab)),
    YoungDiagram.rimHookHeight_eq_sub hab]; simp

/-- Unique converse of rim-hook removal: if `mayaSeq nu (-m) = true` and
`mayaSeq nu (-m + k) = false`, there is a unique `lam` with `lam.IsRimHook nu`,
`lam.card = nu.card + k`, and `rimHookStartContent lam nu = -m`. -/
theorem existsUnique_isRimHook_of_mayaSeq {nu : YoungDiagram} {k : ℕ} {m : ℤ}
    (hm : mayaSeq nu (-m) = true) (hmk : mayaSeq nu (-m + (k : ℤ)) = false) :
    ∃! lam : YoungDiagram,
      lam.IsRimHook nu ∧ lam.card = nu.card + k ∧ rimHookStartContent lam nu = -m := by
  obtain ⟨b, hb⟩ := (mayaSeq_eq_true_iff nu (-m)).mp hm
  let r := max (nu.colLen 0) (b + 1)
  have hfree : ∀ i < r, nu.betaNumber r i ≠ nu.betaNumber r b + k := fun i hir heq ↦ by
    zify at heq; rw [nu.betaNumber_eq_intBetaNumber_add hir,
      nu.betaNumber_eq_intBetaNumber_add (by omega : b < r), hb] at heq
    exact Bool.false_ne_true (hmk ▸ (mayaSeq_eq_true_iff nu _).mpr ⟨i, by omega⟩)
  obtain ⟨lam, hrim, _, hcard, a, hab⟩ :=
    YoungDiagram.exists_isRimHook_rimHookRows_eq_Icc (s := k) (le_max_left _ _) (by omega) hfree
  refine ⟨lam, ⟨hrim, hcard, (rimHookStartContent_eq_of_rimHookRows_eq_Icc hrim hab).trans hb⟩, ?_⟩
  rintro lam' ⟨hrim', hcard', hstart'⟩
  obtain ⟨a', b', _, hab'⟩ := hrim'.exists_rimHookRows_eq_Icc
  rw [rimHookStartContent_eq_of_rimHookRows_eq_Icc hrim' hab'] at hstart'
  obtain rfl : b' = b := nu.strictAnti_intBetaNumber.injective (hstart'.trans hb.symm)
  exact hrim'.eq_of_card_eq_of_rimHookRows_eq_Icc hrim (hcard'.trans hcard.symm) hab' hab

end Papers.arxiv_2509_16872

end
