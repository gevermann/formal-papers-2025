module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong Huang, Jungong Xue, "Exact deflation
   for accurate SVD computation of nonnegative bidiagonal products of arbitrary rank",
   arXiv:2510.10502, https://arxiv.org/abs/2510.10502v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10502.DeflationCore

/-!
# Zero-Row and Zero-Column Deletion Scans on Condensed Bidiagonal Representations

This module formalizes the recursive first-column zero-row and first-row zero-column deletion
scans (`deleteZeroRowsFromFirstColBD`, `deleteZeroColsFromFirstRowBD`) on condensed bidiagonal
representations `BDRep n' m' ℝ` together with their full correctness specifications for Rong Huang
and Jungong Xue, *Exact deflation for accurate SVD computation of nonnegative bidiagonal products
of arbitrary rank* (`arXiv:2510.10502v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_10502.deleteZeroRowsFromFirstColBD`,
  `Papers.arxiv_2510_10502.deleteZeroRowsFromFirstColBD_le`,
  `Papers.arxiv_2510_10502.deleteZeroRowsFromFirstColBD_htn`,
  `Papers.arxiv_2510_10502.deleteZeroRowsFromFirstColBD_spec`: recursive zero-row deletion scan
  along column `0` of `B : BDRep n' m' ℝ`.
* `Papers.arxiv_2510_10502.deleteZeroColsFromFirstRowBD`,
  `Papers.arxiv_2510_10502.deleteZeroColsFromFirstRowBD_le`,
  `Papers.arxiv_2510_10502.deleteZeroColsFromFirstRowBD_htm`,
  `Papers.arxiv_2510_10502.deleteZeroColsFromFirstRowBD_spec`: recursive zero-column deletion
  scan along row `0` (`j ≥ 2`) of `B : BDRep n' m' ℝ`.

## Source correspondence

* `JOMP-FinalVersion.tex` (`arXiv:2510.10502v1`), Section 4.1
  (lines 540–633) and Section 4.2 (lines 677–828).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_10502

open Matrix Finset

section ZeroScansBD

/-- Recursive zero-row deletion scan along column `0` of `B : BDRep n' m' ℝ`, preserving active
row-dimension bound `t + n'' ≤ n₀`, orthogonality of `G`, and `deflateStageMatrix`. -/
noncomputable def deleteZeroRowsFromFirstColBD {n₀ t m' : ℕ} :
    ∀ (k n' : ℕ), t + n' ≤ n₀ → k ≤ n' →
      BDRep n' m' ℝ → Matrix (Fin n₀) (Fin n₀) ℝ →
      (n'' : ℕ) × BDRep n'' m' ℝ × Matrix (Fin n₀) (Fin n₀) ℝ
  | 0, n', _, _, B, G => ⟨n', B, G⟩
  | 1, n', _, _, B, G => ⟨n', B, G⟩
  | k + 2, n', htn, hkn, B, G =>
    if hm : 0 < m' then
      let idx : Fin n' := ⟨k + 1, by omega⟩
      if B.gBar idx ⟨0, hm⟩ = 0 then
        let p : Fin n' := ⟨k, by omega⟩
        let B' := (deleteRowBD p B).castDim rfl rfl
        let G' := G * embedSubblockOrthog htn (cycleToEndPerm n' p ℝ)
        deleteZeroRowsFromFirstColBD (k + 1) (n' - 1)
          (Nat.le_trans (Nat.add_le_add_left (Nat.sub_le n' 1) t) htn) (by omega) B' G'
      else
        deleteZeroRowsFromFirstColBD (k + 1) n' htn (by omega) B G
    else ⟨n', B, G⟩

/-- Row-count bound for `deleteZeroRowsFromFirstColBD`. -/
theorem deleteZeroRowsFromFirstColBD_le {n₀ t m' : ℕ} :
    ∀ (k n' : ℕ) (htn : t + n' ≤ n₀) (hkn : k ≤ n')
      (B : BDRep n' m' ℝ) (G : Matrix (Fin n₀) (Fin n₀) ℝ),
      (deleteZeroRowsFromFirstColBD k n' htn hkn B G).1 ≤ n'
  | 0, _, _, _, _, _ => le_rfl
  | 1, _, _, _, _, _ => le_rfl
  | k + 2, n', htn, hkn, B, G => by
    dsimp only [deleteZeroRowsFromFirstColBD]
    split_ifs with hm h0
    · have ih := deleteZeroRowsFromFirstColBD_le (k + 1) (n' - 1)
        (Nat.le_trans (Nat.add_le_add_left (Nat.sub_le n' 1) t) htn) (by omega)
        ((deleteRowBD ⟨k, by omega⟩ B).castDim rfl rfl)
        (G * embedSubblockOrthog htn (cycleToEndPerm n' ⟨k, by omega⟩ ℝ))
      omega
    · exact deleteZeroRowsFromFirstColBD_le (k + 1) n' htn (by omega) B G
    · exact le_rfl

/-- Dimension bound `t + n'' ≤ n₀` preserved by `deleteZeroRowsFromFirstColBD`. -/
theorem deleteZeroRowsFromFirstColBD_htn {n₀ t m' k n' : ℕ}
    (htn : t + n' ≤ n₀) (hkn : k ≤ n') (B : BDRep n' m' ℝ) (G : Matrix (Fin n₀) (Fin n₀) ℝ) :
    t + (deleteZeroRowsFromFirstColBD k n' htn hkn B G).1 ≤ n₀ :=
  Nat.le_trans (Nat.add_le_add_left (deleteZeroRowsFromFirstColBD_le k n' htn hkn B G) t) htn

/-- Step unfolding of `deleteZeroRowsFromFirstColBD` when the first-column `gBar` entry is `0`. -/
theorem deleteZeroRowsFromFirstColBD_step_zero {n₀ t m' k n' : ℕ}
    (htn : t + n' ≤ n₀) (hkn : k + 2 ≤ n') (B : BDRep n' m' ℝ) (G : Matrix (Fin n₀) (Fin n₀) ℝ)
    (hm : 0 < m') (h0 : B.gBar ⟨k + 1, by omega⟩ ⟨0, hm⟩ = 0) :
    let p : Fin n' := ⟨k, by omega⟩
    let B' := (deleteRowBD p B).castDim rfl rfl
    let G' := G * embedSubblockOrthog htn (cycleToEndPerm n' p ℝ)
    deleteZeroRowsFromFirstColBD (k + 2) n' htn hkn B G =
      deleteZeroRowsFromFirstColBD (k + 1) (n' - 1)
        (Nat.le_trans (Nat.add_le_add_left (Nat.sub_le n' 1) t) htn) (by omega) B' G' := by
  dsimp only [deleteZeroRowsFromFirstColBD]
  rw [dite_eq_left hm, ite_eq_left h0]

/-- Step unfolding of `deleteZeroRowsFromFirstColBD` when the first-column `gBar` entry is
nonzero. -/
theorem deleteZeroRowsFromFirstColBD_step_nonzero {n₀ t m' k n' : ℕ}
    (htn : t + n' ≤ n₀) (hkn : k + 2 ≤ n') (B : BDRep n' m' ℝ) (G : Matrix (Fin n₀) (Fin n₀) ℝ)
    (hm : 0 < m') (h0 : B.gBar ⟨k + 1, by omega⟩ ⟨0, hm⟩ ≠ 0) :
    deleteZeroRowsFromFirstColBD (k + 2) n' htn hkn B G =
      deleteZeroRowsFromFirstColBD (k + 1) n' htn (by omega) B G := by
  dsimp only [deleteZeroRowsFromFirstColBD]
  rw [dite_eq_left hm, ite_eq_right h0]

/-- Correctness specification for `deleteZeroRowsFromFirstColBD`. -/
theorem deleteZeroRowsFromFirstColBD_spec {n₀ n_K t m' : ℕ} :
    ∀ (k n' : ℕ) (htn : t + n' ≤ n₀) (htm : t + m' ≤ n_K) (hkn : k ≤ n')
      (B : BDRep n' m' ℝ) (G : Matrix (Fin n₀) (Fin n₀) ℝ)
      (d e : Fin t → ℝ) (A_init : Matrix (Fin n₀) (Fin n_K) ℝ) (V : Matrix (Fin n_K) (Fin n_K) ℝ),
      B.IsUnitNormalized → B.IsNonneg →
      (∀ hm : 0 < m', ∀ (i : Fin n'), k ≤ (i : ℕ) → B.gBar i ⟨0, hm⟩ = 1) →
      G ∈ Matrix.orthogonalGroup (Fin n₀) ℝ →
      Gᵀ * A_init * V = deflateStageMatrix n₀ n_K t n' m' htn htm d e B.eval →
      let res := deleteZeroRowsFromFirstColBD k n' htn hkn B G
      res.2.1.IsUnitNormalized ∧ res.2.1.IsNonneg ∧
        (0 < m' → res.2.1.HasUnitFirstColBar) ∧
        res.2.2 ∈ Matrix.orthogonalGroup (Fin n₀) ℝ ∧
        ∀ (htn_out : t + res.1 ≤ n₀),
          res.2.2ᵀ * A_init * V =
            deflateStageMatrix n₀ n_K t res.1 m' htn_out htm d e res.2.1.eval
  | 0, n', _, _, _, B, _, _, _, _, _, hu, hnn, htail, hG, hmat => by
    refine ⟨hu, hnn, fun hm ↦ (BDRep.hasUnitFirstColBar_def B).mpr fun i j hj _ ↦ ?_,
      hG, fun _ ↦ hmat⟩
    rw [show j = ⟨0, hm⟩ from Fin.ext hj]
    exact htail hm i (Nat.zero_le _)
  | 1, n', _, _, _, B, _, _, _, _, _, hu, hnn, htail, hG, hmat => by
    refine ⟨hu, hnn, fun hm ↦ (BDRep.hasUnitFirstColBar_def B).mpr fun i j hj hi ↦ ?_,
      hG, fun _ ↦ hmat⟩
    rw [show j = ⟨0, hm⟩ from Fin.ext hj]
    exact htail hm i hi
  | k + 2, n', htn, htm, hkn, B, G, d, e, A_init, V, hu, hnn, htail, hG, hmat => by
    by_cases hm : 0 < m'
    · let idx : Fin n' := ⟨k + 1, by omega⟩
      by_cases h0 : B.gBar idx ⟨0, hm⟩ = 0
      · let p : Fin n' := ⟨k, by omega⟩
        let B' := (deleteRowBD p B).castDim rfl rfl
        let G' := G * embedSubblockOrthog htn (cycleToEndPerm n' p ℝ)
        have hrow0 : ∀ j : Fin m', B.eval p j = 0 := fun j ↦ by
          have hp_eq : p = ⟨(idx : ℕ) - 1, by omega⟩ := Fin.ext rfl
          rw [hp_eq]
          exact B.eval_row_eq_zero_of_gBar_firstCol_eq_zero (by dsimp [idx]; omega)
            (fun _ ↦ h0) j
        have hu' : B'.IsUnitNormalized := deleteRowBD_isUnitNormalized p hu
        have hnn' : B'.IsNonneg := deleteRowBD_isNonneg p hnn
        have hG' : G' ∈ Matrix.orthogonalGroup (Fin n₀) ℝ :=
          Submonoid.mul_mem _ hG
            (embedSubblockOrthog_mem_orthogonalGroup htn (cycleToEndPerm_mem_orthogonalGroup n' p))
        have hmat' : G'ᵀ * A_init * V =
            deflateStageMatrix n₀ n_K t (n' - 1) m'
              (Nat.le_trans (Nat.add_le_add_left (Nat.sub_le n' 1) t) htn) htm d e B'.eval := by
          have hB'ev : B'.eval = deleteRow p B.eval := deleteRowBD_eval p hnn
          rw [hB'ev]
          calc G'ᵀ * A_init * V
              = (embedSubblockOrthog htn (cycleToEndPerm n' p ℝ))ᵀ * (Gᵀ * A_init * V) := by
                dsimp [G']; rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
            _ = (embedSubblockOrthog htn (cycleToEndPerm n' p ℝ))ᵀ *
                  deflateStageMatrix n₀ n_K t n' m' htn htm d e B.eval := by rw [hmat]
            _ = deflateStageMatrix n₀ n_K t (n' - 1) m' _ htm d e (deleteRow p B.eval) :=
                deflateStageMatrix_cycleZeroRow_shrink htn htm p d e B.eval hrow0
        have htail' : ∀ hm' : 0 < m', ∀ (i : Fin (n' - 1)),
            k + 1 ≤ (i : ℕ) → B'.gBar i ⟨0, hm'⟩ = 1 := fun hm' i hik ↦
          deleteRowBD_firstCol_tail p
            (fun u v hv hu_row ↦ by
              rw [show v = ⟨0, hm⟩ from Fin.ext hv]
              exact htail hm u hu_row)
            i ⟨0, hm'⟩ rfl hik
        have hkn' : k + 1 ≤ n' - 1 := by have hkn2 : k + 2 ≤ n' := hkn; omega
        have ih := deleteZeroRowsFromFirstColBD_spec (k + 1) (n' - 1)
          (Nat.le_trans (Nat.add_le_add_left (Nat.sub_le n' 1) t) htn) htm hkn'
          B' G' d e A_init V hu' hnn' htail' hG' hmat'
        rw [deleteZeroRowsFromFirstColBD_step_zero htn hkn B G hm h0]
        exact ih
      · have hidx1 : B.gBar idx ⟨0, hm⟩ = 1 :=
          (hu idx ⟨0, hm⟩ (by dsimp [idx]; omega)).resolve_left h0
        have ih := deleteZeroRowsFromFirstColBD_spec (k + 1) n' htn htm (by omega) B G d e A_init V
          hu hnn (fun hm' i hik ↦ by
            rcases eq_or_lt_of_le hik with h_eq | h_gt
            · rw [show i = idx from Fin.ext (by dsimp [idx]; exact h_eq.symm)]; exact hidx1
            · exact htail hm' i h_gt)
          hG hmat
        rw [deleteZeroRowsFromFirstColBD_step_nonzero htn hkn B G hm h0]
        exact ih
    · have heq : deleteZeroRowsFromFirstColBD (k + 2) n' htn hkn B G = ⟨n', B, G⟩ := by
        dsimp only [deleteZeroRowsFromFirstColBD]; rw [dite_eq_right hm]
      rw [heq]
      exact ⟨hu, hnn, fun hm0 ↦ absurd hm0 hm, hG, fun _ ↦ hmat⟩

/-- Recursive zero-column deletion scan along row `0` of `B : BDRep n' m' ℝ` at indices `j ≥ 2`
(keeping column `0` untouched so `HasZeroFirstColSubdiag` and coupling `e_{t-1}` are preserved). -/
noncomputable def deleteZeroColsFromFirstRowBD {n_K t n' : ℕ} :
    ∀ (k m' : ℕ), t + m' ≤ n_K → k ≤ m' →
      BDRep n' m' ℝ → Matrix (Fin n_K) (Fin n_K) ℝ →
      (m'' : ℕ) × BDRep n' m'' ℝ × Matrix (Fin n_K) (Fin n_K) ℝ
  | 0, m', _, _, B, V => ⟨m', B, V⟩
  | 1, m', _, _, B, V => ⟨m', B, V⟩
  | 2, m', _, _, B, V => ⟨m', B, V⟩
  | k + 3, m', htm, hkm, B, V =>
    if hn : 0 < n' then
      let idx : Fin m' := ⟨k + 2, by omega⟩
      if B.gBar ⟨0, hn⟩ idx = 0 then
        let q : Fin m' := ⟨k + 1, by omega⟩
        let B' := (deleteColBD q B).castDim rfl rfl
        let V' := V * embedSubblockOrthog htm (cycleToEndPerm m' q ℝ)
        deleteZeroColsFromFirstRowBD (k + 2) (m' - 1)
          (Nat.le_trans (Nat.add_le_add_left (Nat.sub_le m' 1) t) htm) (by omega) B' V'
      else
        deleteZeroColsFromFirstRowBD (k + 2) m' htm (by omega) B V
    else ⟨m', B, V⟩

/-- Column-count bound for `deleteZeroColsFromFirstRowBD`. -/
theorem deleteZeroColsFromFirstRowBD_le {n_K t n' : ℕ} :
    ∀ (k m' : ℕ) (htm : t + m' ≤ n_K) (hkm : k ≤ m')
      (B : BDRep n' m' ℝ) (V : Matrix (Fin n_K) (Fin n_K) ℝ),
      (deleteZeroColsFromFirstRowBD k m' htm hkm B V).1 ≤ m'
  | 0, _, _, _, _, _ => le_rfl
  | 1, _, _, _, _, _ => le_rfl
  | 2, _, _, _, _, _ => le_rfl
  | k + 3, m', htm, hkm, B, V => by
    dsimp only [deleteZeroColsFromFirstRowBD]
    split_ifs with hn h0
    · have ih := deleteZeroColsFromFirstRowBD_le (k + 2) (m' - 1)
        (Nat.le_trans (Nat.add_le_add_left (Nat.sub_le m' 1) t) htm) (by omega)
        ((deleteColBD ⟨k + 1, by omega⟩ B).castDim rfl rfl)
        (V * embedSubblockOrthog htm (cycleToEndPerm m' ⟨k + 1, by omega⟩ ℝ))
      omega
    · exact deleteZeroColsFromFirstRowBD_le (k + 2) m' htm (by omega) B V
    · exact le_rfl

/-- Dimension bound `t + m'' ≤ n_K` preserved by `deleteZeroColsFromFirstRowBD`. -/
theorem deleteZeroColsFromFirstRowBD_htm {n_K t n' k m' : ℕ}
    (htm : t + m' ≤ n_K) (hkm : k ≤ m') (B : BDRep n' m' ℝ) (V : Matrix (Fin n_K) (Fin n_K) ℝ) :
    t + (deleteZeroColsFromFirstRowBD k m' htm hkm B V).1 ≤ n_K :=
  Nat.le_trans (Nat.add_le_add_left (deleteZeroColsFromFirstRowBD_le k m' htm hkm B V) t) htm

/-- Step unfolding of `deleteZeroColsFromFirstRowBD` when the first-row `gBar` entry is `0`. -/
theorem deleteZeroColsFromFirstRowBD_step_zero {n_K t n' k m' : ℕ}
    (htm : t + m' ≤ n_K) (hkm : k + 3 ≤ m') (B : BDRep n' m' ℝ) (V : Matrix (Fin n_K) (Fin n_K) ℝ)
    (hn : 0 < n') (h0 : B.gBar ⟨0, hn⟩ ⟨k + 2, by omega⟩ = 0) :
    let q : Fin m' := ⟨k + 1, by omega⟩
    let B' := (deleteColBD q B).castDim rfl rfl
    let V' := V * embedSubblockOrthog htm (cycleToEndPerm m' q ℝ)
    deleteZeroColsFromFirstRowBD (k + 3) m' htm hkm B V =
      deleteZeroColsFromFirstRowBD (k + 2) (m' - 1)
        (Nat.le_trans (Nat.add_le_add_left (Nat.sub_le m' 1) t) htm) (by omega) B' V' := by
  dsimp only [deleteZeroColsFromFirstRowBD]
  rw [dite_eq_left hn, ite_eq_left h0]

/-- Step unfolding of `deleteZeroColsFromFirstRowBD` when the first-row `gBar` entry is
nonzero. -/
theorem deleteZeroColsFromFirstRowBD_step_nonzero {n_K t n' k m' : ℕ}
    (htm : t + m' ≤ n_K) (hkm : k + 3 ≤ m') (B : BDRep n' m' ℝ) (V : Matrix (Fin n_K) (Fin n_K) ℝ)
    (hn : 0 < n') (h0 : B.gBar ⟨0, hn⟩ ⟨k + 2, by omega⟩ ≠ 0) :
    deleteZeroColsFromFirstRowBD (k + 3) m' htm hkm B V =
      deleteZeroColsFromFirstRowBD (k + 2) m' htm (by omega) B V := by
  dsimp only [deleteZeroColsFromFirstRowBD]
  rw [dite_eq_left hn, ite_eq_right h0]

/-- Correctness specification for `deleteZeroColsFromFirstRowBD`. -/
theorem deleteZeroColsFromFirstRowBD_spec {n₀ n_K t n' : ℕ} :
    ∀ (k m' : ℕ) (htn : t + n' ≤ n₀) (htm : t + m' ≤ n_K) (hkm : k ≤ m')
      (B : BDRep n' m' ℝ) (V : Matrix (Fin n_K) (Fin n_K) ℝ)
      (d e : Fin t → ℝ) (A_init : Matrix (Fin n₀) (Fin n_K) ℝ) (G : Matrix (Fin n₀) (Fin n₀) ℝ),
      B.IsUnitNormalized → B.IsNonneg → B.HasZeroFirstColSubdiag →
      (∀ hn : 0 < n', ∀ (j : Fin m'), k ≤ (j : ℕ) → B.gBar ⟨0, hn⟩ j = 1) →
      V ∈ Matrix.orthogonalGroup (Fin n_K) ℝ →
      Gᵀ * A_init * V = deflateStageMatrix n₀ n_K t n' m' htn htm d e B.eval →
      let res := deleteZeroColsFromFirstRowBD k m' htm hkm B V
      res.2.1.IsUnitNormalized ∧ res.2.1.IsNonneg ∧
        res.2.1.HasZeroFirstColSubdiag ∧
        (0 < n' → res.2.1.HasUnitFirstRowBarFrom 2) ∧
        res.2.2 ∈ Matrix.orthogonalGroup (Fin n_K) ℝ ∧
        ∀ (htm_out : t + res.1 ≤ n_K),
          Gᵀ * A_init * res.2.2 =
            deflateStageMatrix n₀ n_K t n' res.1 htn htm_out d e res.2.1.eval
  | 0, m', _, _, _, B, _, _, _, _, _, hu, hnn, hcol0, htail, hV, hmat => by
    refine ⟨hu, hnn, hcol0, fun hn ↦ (BDRep.hasUnitFirstRowBarFrom_def 2 B).mpr fun i j hi _ ↦ ?_,
      hV, fun _ ↦ hmat⟩
    rw [show i = ⟨0, hn⟩ from Fin.ext hi]
    exact htail hn j (Nat.zero_le _)
  | 1, m', _, _, _, B, _, _, _, _, _, hu, hnn, hcol0, htail, hV, hmat => by
    refine ⟨hu, hnn, hcol0, fun hn ↦ (BDRep.hasUnitFirstRowBarFrom_def 2 B).mpr fun i j hi hj ↦ ?_,
      hV, fun _ ↦ hmat⟩
    rw [show i = ⟨0, hn⟩ from Fin.ext hi]
    exact htail hn j (by omega)
  | 2, m', _, _, _, B, _, _, _, _, _, hu, hnn, hcol0, htail, hV, hmat => by
    refine ⟨hu, hnn, hcol0, fun hn ↦ (BDRep.hasUnitFirstRowBarFrom_def 2 B).mpr fun i j hi hj ↦ ?_,
      hV, fun _ ↦ hmat⟩
    rw [show i = ⟨0, hn⟩ from Fin.ext hi]
    exact htail hn j hj
  | k + 3, m', htn, htm, hkm, B, V, d, e, A_init, G, hu, hnn, hcol0, htail, hV, hmat => by
    by_cases hn : 0 < n'
    · let idx : Fin m' := ⟨k + 2, by omega⟩
      by_cases h0 : B.gBar ⟨0, hn⟩ idx = 0
      · let q : Fin m' := ⟨k + 1, by omega⟩
        let B' := (deleteColBD q B).castDim rfl rfl
        let V' := V * embedSubblockOrthog htm (cycleToEndPerm m' q ℝ)
        have hcol_zero : ∀ i : Fin n', B.eval i q = 0 := fun i ↦ by
          have hq_eq : q = ⟨(idx : ℕ) - 1, by omega⟩ := Fin.ext rfl
          rw [hq_eq]
          exact B.eval_col_eq_zero_of_gBar_firstRow_eq_zero (by dsimp [idx]; omega)
            (fun _ ↦ h0) i
        have hu' : B'.IsUnitNormalized := deleteColBD_isUnitNormalized q hu
        have hnn' : B'.IsNonneg := deleteColBD_isNonneg q hnn
        have hcol0' : B'.HasZeroFirstColSubdiag := by
          rw [BDRep.hasZeroFirstColSubdiag_def] at hcol0 ⊢
          intro i j hj hi
          exact deleteColBD_firstCol_subdiag (c := q) (by dsimp [q]; omega) hcol0 i j hj hi
        have hV' : V' ∈ Matrix.orthogonalGroup (Fin n_K) ℝ :=
          Submonoid.mul_mem _ hV
            (embedSubblockOrthog_mem_orthogonalGroup htm (cycleToEndPerm_mem_orthogonalGroup m' q))
        have hmat' : Gᵀ * A_init * V' =
            deflateStageMatrix n₀ n_K t n' (m' - 1) htn
              (Nat.le_trans (Nat.add_le_add_left (Nat.sub_le m' 1) t) htm) d e B'.eval := by
          have hB'ev : B'.eval = deleteCol q B.eval := deleteColBD_eval q hnn
          rw [hB'ev]
          calc Gᵀ * A_init * V'
              = (Gᵀ * A_init * V) * embedSubblockOrthog htm (cycleToEndPerm m' q ℝ) := by
                dsimp [V']; simp only [Matrix.mul_assoc]
            _ = deflateStageMatrix n₀ n_K t n' m' htn htm d e B.eval *
                  embedSubblockOrthog htm (cycleToEndPerm m' q ℝ) := by rw [hmat]
            _ = deflateStageMatrix n₀ n_K t n' (m' - 1) htn _ d e (deleteCol q B.eval) :=
                deflateStageMatrix_cycleZeroCol_shrink htn htm q d e B.eval hcol_zero
                  (Or.inl (by dsimp [q]; omega))
        have htail' : ∀ hn' : 0 < n', ∀ (j : Fin (m' - 1)),
            k + 2 ≤ (j : ℕ) → B'.gBar ⟨0, hn'⟩ j = 1 := fun hn' j hjk ↦
          deleteColBD_firstRow_tail q
            (fun u v hu_row hv_col ↦ by
              rw [show u = ⟨0, hn⟩ from Fin.ext hu_row]
              exact htail hn v hv_col)
            ⟨0, hn'⟩ j rfl hjk
        have hkm' : k + 2 ≤ m' - 1 := by have hkm3 : k + 3 ≤ m' := hkm; omega
        have ih := deleteZeroColsFromFirstRowBD_spec (k + 2) (m' - 1) htn
          (Nat.le_trans (Nat.add_le_add_left (Nat.sub_le m' 1) t) htm) hkm'
          B' V' d e A_init G hu' hnn' hcol0' htail' hV' hmat'
        rw [deleteZeroColsFromFirstRowBD_step_zero htm hkm B V hn h0]
        exact ih
      · have hidx1 : B.gBar ⟨0, hn⟩ idx = 1 :=
          (hu ⟨0, hn⟩ idx (by dsimp [idx]; omega)).resolve_left h0
        have ih := deleteZeroColsFromFirstRowBD_spec (k + 2) m' htn htm (by omega) B V d e A_init G
          hu hnn hcol0 (fun hn' j hjk ↦ by
            rcases eq_or_lt_of_le hjk with h_eq | h_gt
            · rw [show j = idx from Fin.ext (by dsimp [idx]; exact h_eq.symm)]; exact hidx1
            · exact htail hn' j h_gt) hV hmat
        rw [deleteZeroColsFromFirstRowBD_step_nonzero htm hkm B V hn h0]
        exact ih
    · have heq : deleteZeroColsFromFirstRowBD (k + 3) m' htm hkm B V = ⟨m', B, V⟩ := by
        dsimp only [deleteZeroColsFromFirstRowBD]; rw [dite_eq_right hn]
      rw [heq]
      exact ⟨hu, hnn, hcol0, fun hn0 ↦ absurd hn0 hn, hV, fun _ ↦ hmat⟩

/-- Two-factor outer zero-row deletion scan specification for `B₂.eval * B₁.eval`. -/
theorem deleteZeroRowsFromFirstColBD_twoFactor_spec {n₀ n_K t r m' : ℕ} :
    ∀ (k n' : ℕ) (htn : t + n' ≤ n₀) (htm : t + m' ≤ n_K) (hkn : k ≤ n')
      (B₂ : BDRep n' r ℝ) (B₁ : BDRep r m' ℝ) (G : Matrix (Fin n₀) (Fin n₀) ℝ)
      (d e : Fin t → ℝ) (A_init : Matrix (Fin n₀) (Fin n_K) ℝ) (V : Matrix (Fin n_K) (Fin n_K) ℝ),
      B₂.IsUnitNormalized → B₂.IsNonneg →
      (∀ hr : 0 < r, ∀ (i : Fin n'), k ≤ (i : ℕ) → B₂.gBar i ⟨0, hr⟩ = 1) →
      G ∈ Matrix.orthogonalGroup (Fin n₀) ℝ →
      Gᵀ * A_init * V = deflateStageMatrix n₀ n_K t n' m' htn htm d e (B₂.eval * B₁.eval) →
      let res := deleteZeroRowsFromFirstColBD k n' htn hkn B₂ G
      res.2.1.IsUnitNormalized ∧ res.2.1.IsNonneg ∧
        (0 < r → res.2.1.HasUnitFirstColBar) ∧
        res.2.2 ∈ Matrix.orthogonalGroup (Fin n₀) ℝ ∧
        ∀ (htn_out : t + res.1 ≤ n₀),
          res.2.2ᵀ * A_init * V =
            deflateStageMatrix n₀ n_K t res.1 m' htn_out htm d e (res.2.1.eval * B₁.eval)
  | 0, n', _, _, _, B₂, _, _, _, _, _, _, hu, hnn, htail, hG, hmat =>
    ⟨hu, hnn, fun hr ↦ (BDRep.hasUnitFirstColBar_def B₂).mpr fun i j hj _ ↦ by
      rw [show j = ⟨0, hr⟩ from Fin.ext hj]; exact htail hr i (Nat.zero_le _), hG, fun _ ↦ hmat⟩
  | 1, n', _, _, _, B₂, _, _, _, _, _, _, hu, hnn, htail, hG, hmat =>
    ⟨hu, hnn, fun hr ↦ (BDRep.hasUnitFirstColBar_def B₂).mpr fun i j hj hi ↦ by
      rw [show j = ⟨0, hr⟩ from Fin.ext hj]; exact htail hr i hi, hG, fun _ ↦ hmat⟩
  | k + 2, n', htn, htm, hkn, B₂, B₁, G, d, e, A_init, V, hu, hnn, htail, hG, hmat => by
    by_cases hr : 0 < r
    · by_cases h0 : B₂.gBar ⟨k + 1, by omega⟩ ⟨0, hr⟩ = 0
      · let p : Fin n' := ⟨k, by omega⟩
        let B₂' := (deleteRowBD p B₂).castDim rfl rfl
        let G' := G * embedSubblockOrthog htn (cycleToEndPerm n' p ℝ)
        have hrow0 : ∀ c : Fin m', (B₂.eval * B₁.eval) p c = 0 := fun c ↦ by
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun s _ ↦ ?_
          have hp_eq : p = ⟨(⟨k + 1, by omega⟩ : Fin n').val - 1, by omega⟩ := Fin.ext rfl
          rw [hp_eq, B₂.eval_row_eq_zero_of_gBar_firstCol_eq_zero (by dsimp; omega)
            (fun _ ↦ h0) s, zero_mul]
        have hB₂'_ev : B₂'.eval * B₁.eval = deleteRow p (B₂.eval * B₁.eval) := by
          dsimp [B₂']; rw [BDRep.castDim_eval, deleteRowBD_eval p hnn,
            show (deleteRow p B₂.eval).submatrix (Fin.cast rfl.symm) (Fin.cast rfl.symm) =
              deleteRow p B₂.eval from by ext; rfl,
            ← rectRowDel_mul, ← rectRowDel_mul, Matrix.mul_assoc]
        have hG' : G' ∈ Matrix.orthogonalGroup (Fin n₀) ℝ :=
          Submonoid.mul_mem _ hG
            (embedSubblockOrthog_mem_orthogonalGroup htn (cycleToEndPerm_mem_orthogonalGroup n' p))
        have hmat' : G'ᵀ * A_init * V =
            deflateStageMatrix n₀ n_K t (n' - 1) m'
              (Nat.le_trans (Nat.add_le_add_left (Nat.sub_le n' 1) t) htn) htm d e
              (B₂'.eval * B₁.eval) := by
          rw [hB₂'_ev]
          calc G'ᵀ * A_init * V
              = (embedSubblockOrthog htn (cycleToEndPerm n' p ℝ))ᵀ * (Gᵀ * A_init * V) := by
                dsimp [G']; rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
            _ = deflateStageMatrix n₀ n_K t (n' - 1) m' _ htm d e
                  (deleteRow p (B₂.eval * B₁.eval)) := by
                rw [hmat]; exact deflateStageMatrix_cycleZeroRow_shrink htn htm p d e _ hrow0
        have ih := deleteZeroRowsFromFirstColBD_twoFactor_spec (k + 1) (n' - 1)
          (Nat.le_trans (Nat.add_le_add_left (Nat.sub_le n' 1) t) htn) htm (by omega) B₂' B₁ G'
          d e A_init V (deleteRowBD_isUnitNormalized p hu) (deleteRowBD_isNonneg p hnn)
          (fun hr' i hik ↦ deleteRowBD_firstCol_tail p (fun u v hv hu_row ↦ by
            rw [show v = ⟨0, hr⟩ from Fin.ext hv]; exact htail hr u hu_row) i ⟨0, hr'⟩ rfl hik)
          hG' hmat'
        rw [deleteZeroRowsFromFirstColBD_step_zero htn hkn B₂ G hr h0]
        exact ih
      · have hidx1 : B₂.gBar ⟨k + 1, by omega⟩ ⟨0, hr⟩ = 1 :=
          (hu ⟨k + 1, by omega⟩ ⟨0, hr⟩ (by dsimp; omega)).resolve_left h0
        have ih := deleteZeroRowsFromFirstColBD_twoFactor_spec (k + 1) n' htn htm (by omega)
          B₂ B₁ G d e A_init V hu hnn (fun hr' i hik ↦ by
            rcases eq_or_lt_of_le hik with heq | hgt
            · rw [show i = ⟨k + 1, by omega⟩ from Fin.ext (by dsimp; exact heq.symm)]; exact hidx1
            · exact htail hr' i hgt)
          hG hmat
        rw [deleteZeroRowsFromFirstColBD_step_nonzero htn hkn B₂ G hr h0]
        exact ih
    · have heq : deleteZeroRowsFromFirstColBD (k + 2) n' htn hkn B₂ G = ⟨n', B₂, G⟩ := by
        dsimp only [deleteZeroRowsFromFirstColBD]; rw [dite_eq_right hr]
      rw [heq]; exact ⟨hu, hnn, fun hr0 ↦ absurd hr0 hr, hG, fun _ ↦ hmat⟩

/-- Two-factor outer zero-column deletion scan specification for `B₂.eval * B₁.eval`. -/
theorem deleteZeroColsFromFirstRowBD_twoFactor_spec {n₀ n_K t n' r : ℕ} :
    ∀ (k m' : ℕ) (htn : t + n' ≤ n₀) (htm : t + m' ≤ n_K) (hkm : k ≤ m')
      (B₂ : BDRep n' r ℝ) (B₁ : BDRep r m' ℝ) (V : Matrix (Fin n_K) (Fin n_K) ℝ)
      (d e : Fin t → ℝ) (A_init : Matrix (Fin n₀) (Fin n_K) ℝ) (G : Matrix (Fin n₀) (Fin n₀) ℝ),
      B₁.IsUnitNormalized → B₁.IsNonneg → B₁.HasZeroFirstColSubdiag →
      (∀ hr : 0 < r, ∀ (j : Fin m'), k ≤ (j : ℕ) → B₁.gBar ⟨0, hr⟩ j = 1) →
      V ∈ Matrix.orthogonalGroup (Fin n_K) ℝ →
      Gᵀ * A_init * V = deflateStageMatrix n₀ n_K t n' m' htn htm d e (B₂.eval * B₁.eval) →
      let res := deleteZeroColsFromFirstRowBD k m' htm hkm B₁ V
      res.2.1.IsUnitNormalized ∧ res.2.1.IsNonneg ∧ res.2.1.HasZeroFirstColSubdiag ∧
        (0 < r → res.2.1.HasUnitFirstRowBarFrom 2) ∧
        res.2.2 ∈ Matrix.orthogonalGroup (Fin n_K) ℝ ∧
        ∀ (htm_out : t + res.1 ≤ n_K),
          Gᵀ * A_init * res.2.2 =
            deflateStageMatrix n₀ n_K t n' res.1 htn htm_out d e (B₂.eval * res.2.1.eval)
  | 0, m', _, _, _, _, B₁, _, _, _, _, _, hu, hnn, hcol0, htail, hV, hmat =>
    ⟨hu, hnn, hcol0, fun hr ↦ (BDRep.hasUnitFirstRowBarFrom_def 2 B₁).mpr fun i j hi _ ↦ by
      rw [show i = ⟨0, hr⟩ from Fin.ext hi]; exact htail hr j (Nat.zero_le _), hV, fun _ ↦ hmat⟩
  | 1, m', _, _, _, _, B₁, _, _, _, _, _, hu, hnn, hcol0, htail, hV, hmat =>
    ⟨hu, hnn, hcol0, fun hr ↦ (BDRep.hasUnitFirstRowBarFrom_def 2 B₁).mpr fun i j hi hj ↦ by
      rw [show i = ⟨0, hr⟩ from Fin.ext hi]; exact htail hr j (by omega), hV, fun _ ↦ hmat⟩
  | 2, m', _, _, _, _, B₁, _, _, _, _, _, hu, hnn, hcol0, htail, hV, hmat =>
    ⟨hu, hnn, hcol0, fun hr ↦ (BDRep.hasUnitFirstRowBarFrom_def 2 B₁).mpr fun i j hi hj ↦ by
      rw [show i = ⟨0, hr⟩ from Fin.ext hi]; exact htail hr j hj, hV, fun _ ↦ hmat⟩
  | k + 3, m', htn, htm, hkm, B₂, B₁, V, d, e, A_init, G, hu, hnn, hcol0, htail, hV, hmat => by
    by_cases hr : 0 < r
    · by_cases h0 : B₁.gBar ⟨0, hr⟩ ⟨k + 2, by omega⟩ = 0
      · let q : Fin m' := ⟨k + 1, by omega⟩
        let B₁' := (deleteColBD q B₁).castDim rfl rfl
        let V' := V * embedSubblockOrthog htm (cycleToEndPerm m' q ℝ)
        have hcol_zero : ∀ i : Fin n', (B₂.eval * B₁.eval) i q = 0 := fun i ↦ by
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_zero fun s _ ↦ ?_
          have hq_eq : q = ⟨(⟨k + 2, by omega⟩ : Fin m').val - 1, by omega⟩ := Fin.ext rfl
          rw [hq_eq, B₁.eval_col_eq_zero_of_gBar_firstRow_eq_zero (by dsimp; omega)
            (fun _ ↦ h0) s, mul_zero]
        have hB₁'_ev : B₂.eval * B₁'.eval = deleteCol q (B₂.eval * B₁.eval) := by
          dsimp [B₁']; rw [BDRep.castDim_eval, deleteColBD_eval q hnn,
            show (deleteCol q B₁.eval).submatrix (Fin.cast rfl.symm) (Fin.cast rfl.symm) =
              deleteCol q B₁.eval from by ext; rfl,
            ← mul_rectColDel, ← mul_rectColDel, Matrix.mul_assoc]
        have hcol0' : B₁'.HasZeroFirstColSubdiag := by
          rw [BDRep.hasZeroFirstColSubdiag_def] at hcol0 ⊢
          intro i j hj hi
          exact deleteColBD_firstCol_subdiag (c := q) (by dsimp [q]; omega) hcol0 i j hj hi
        have hV' : V' ∈ Matrix.orthogonalGroup (Fin n_K) ℝ :=
          Submonoid.mul_mem _ hV
            (embedSubblockOrthog_mem_orthogonalGroup htm (cycleToEndPerm_mem_orthogonalGroup m' q))
        have hmat' : Gᵀ * A_init * V' =
            deflateStageMatrix n₀ n_K t n' (m' - 1) htn
              (Nat.le_trans (Nat.add_le_add_left (Nat.sub_le m' 1) t) htm) d e
              (B₂.eval * B₁'.eval) := by
          rw [hB₁'_ev]
          calc Gᵀ * A_init * V'
              = (Gᵀ * A_init * V) * embedSubblockOrthog htm (cycleToEndPerm m' q ℝ) := by
                dsimp [V']; simp only [Matrix.mul_assoc]
            _ = deflateStageMatrix n₀ n_K t n' (m' - 1) htn _ d e
                  (deleteCol q (B₂.eval * B₁.eval)) := by
                rw [hmat]; exact deflateStageMatrix_cycleZeroCol_shrink htn htm q d e _ hcol_zero
                  (Or.inl (by dsimp [q]; omega))
        have ih := deleteZeroColsFromFirstRowBD_twoFactor_spec (k + 2) (m' - 1) htn
          (Nat.le_trans (Nat.add_le_add_left (Nat.sub_le m' 1) t) htm) (by omega)
          B₂ B₁' V' d e A_init G (deleteColBD_isUnitNormalized q hu) (deleteColBD_isNonneg q hnn)
          hcol0' (fun hr' j hjk ↦ deleteColBD_firstRow_tail q (fun u v hu_row hv_col ↦ by
            rw [show u = ⟨0, hr⟩ from Fin.ext hu_row]; exact htail hr v hv_col) ⟨0, hr'⟩ j rfl hjk)
          hV' hmat'
        rw [deleteZeroColsFromFirstRowBD_step_zero htm hkm B₁ V hr h0]
        exact ih
      · have hidx1 : B₁.gBar ⟨0, hr⟩ ⟨k + 2, by omega⟩ = 1 :=
          (hu ⟨0, hr⟩ ⟨k + 2, by omega⟩ (by dsimp; omega)).resolve_left h0
        have ih := deleteZeroColsFromFirstRowBD_twoFactor_spec (k + 2) m' htn htm (by omega)
          B₂ B₁ V d e A_init G hu hnn hcol0 (fun hr' j hjk ↦ by
            rcases eq_or_lt_of_le hjk with heq | hgt
            · rw [show j = ⟨k + 2, by omega⟩ from Fin.ext (by dsimp; exact heq.symm)]; exact hidx1
            · exact htail hr' j hgt)
          hV hmat
        rw [deleteZeroColsFromFirstRowBD_step_nonzero htm hkm B₁ V hr h0]
        exact ih
    · have heq : deleteZeroColsFromFirstRowBD (k + 3) m' htm hkm B₁ V = ⟨m', B₁, V⟩ := by
        dsimp only [deleteZeroColsFromFirstRowBD]; rw [dite_eq_right hr]
      rw [heq]; exact ⟨hu, hnn, hcol0, fun hr0 ↦ absurd hr0 hr, hV, fun _ ↦ hmat⟩

/-- Recursive inner zero-row/column deletion scan along column `0` of `B₁`, simultaneously
deleting row `i - 1` of `B₁` and column `i - 1` of `B₂` while preserving `B₂.eval * B₁.eval`. -/
noncomputable def deleteZeroInnerRowsColBD {n' m' : ℕ} :
    ∀ (k r' : ℕ), k ≤ r' → BDRep n' r' ℝ → BDRep r' m' ℝ →
      (r'' : ℕ) × BDRep n' r'' ℝ × BDRep r'' m' ℝ
  | 0, r', _, B₂, B₁ => ⟨r', B₂, B₁⟩
  | 1, r', _, B₂, B₁ => ⟨r', B₂, B₁⟩
  | k + 2, r', hkr, B₂, B₁ =>
    if hm : 0 < m' then
      if B₁.gBar ⟨k + 1, by omega⟩ ⟨0, hm⟩ = 0 then
        let p : Fin r' := ⟨k, by omega⟩
        deleteZeroInnerRowsColBD (k + 1) (r' - 1) (by omega)
          ((deleteColBD p B₂).castDim rfl rfl) ((deleteRowBD p B₁).castDim rfl rfl)
      else
        deleteZeroInnerRowsColBD (k + 1) r' (by omega) B₂ B₁
    else ⟨r', B₂, B₁⟩

/-- Bounds and positivity preservation for `deleteZeroInnerRowsColBD`. -/
theorem deleteZeroInnerRowsColBD_bounds {n' m' : ℕ} :
    ∀ (k r' : ℕ) (hkr : k ≤ r') (B₂ : BDRep n' r' ℝ) (B₁ : BDRep r' m' ℝ),
      let res := deleteZeroInnerRowsColBD k r' hkr B₂ B₁
      res.1 ≤ r' ∧ (0 < r' → 0 < res.1)
  | 0, _, _, _, _ => ⟨le_rfl, id⟩
  | 1, _, _, _, _ => ⟨le_rfl, id⟩
  | k + 2, r', hkr, B₂, B₁ => by
    dsimp only [deleteZeroInnerRowsColBD]; split_ifs with hm h0
    · have ih := deleteZeroInnerRowsColBD_bounds (k + 1) (r' - 1) (by omega)
        ((deleteColBD ⟨k, by omega⟩ B₂).castDim rfl rfl)
        ((deleteRowBD ⟨k, by omega⟩ B₁).castDim rfl rfl)
      exact ⟨by omega, fun _ ↦ ih.2 (by omega)⟩
    · exact deleteZeroInnerRowsColBD_bounds (k + 1) r' (by omega) B₂ B₁
    · exact ⟨le_rfl, id⟩

/-- Correctness specification for `deleteZeroInnerRowsColBD`. -/
theorem deleteZeroInnerRowsColBD_spec {n' m' : ℕ} :
    ∀ (k r' : ℕ) (hkr : k ≤ r') (B₂ : BDRep n' r' ℝ) (B₁ : BDRep r' m' ℝ),
      B₂.IsUnitNormalized → B₂.IsNonneg → B₁.IsUnitNormalized → B₁.IsNonneg →
      (∀ hm : 0 < m', ∀ (i : Fin r'), k ≤ (i : ℕ) → B₁.gBar i ⟨0, hm⟩ = 1) →
      let res := deleteZeroInnerRowsColBD k r' hkr B₂ B₁
      res.2.1.IsUnitNormalized ∧ res.2.1.IsNonneg ∧
        res.2.2.IsUnitNormalized ∧ res.2.2.IsNonneg ∧
        (0 < m' → res.2.2.HasUnitFirstColBar) ∧
        res.2.1.eval * res.2.2.eval = B₂.eval * B₁.eval
  | 0, _, _, B₂, B₁, hu₂, hnn₂, hu₁, hnn₁, htail =>
    ⟨hu₂, hnn₂, hu₁, hnn₁, fun hm ↦ (BDRep.hasUnitFirstColBar_def B₁).mpr fun i j hj _ ↦ by
      rw [show j = ⟨0, hm⟩ from Fin.ext hj]; exact htail hm i (Nat.zero_le _), rfl⟩
  | 1, _, _, B₂, B₁, hu₂, hnn₂, hu₁, hnn₁, htail =>
    ⟨hu₂, hnn₂, hu₁, hnn₁, fun hm ↦ (BDRep.hasUnitFirstColBar_def B₁).mpr fun i j hj hi ↦ by
      rw [show j = ⟨0, hm⟩ from Fin.ext hj]; exact htail hm i hi, rfl⟩
  | k + 2, r', hkr, B₂, B₁, hu₂, hnn₂, hu₁, hnn₁, htail => by
    dsimp only [deleteZeroInnerRowsColBD]
    by_cases hm : 0 < m'
    · rw [dite_eq_left hm]
      by_cases h0 : B₁.gBar ⟨k + 1, by omega⟩ ⟨0, hm⟩ = 0
      · rw [ite_eq_left h0]
        let p : Fin r' := ⟨k, by omega⟩
        have hrow0 : ∀ j : Fin m', B₁.eval p j = 0 := fun j ↦ by
          have hp_eq : p = ⟨(⟨k + 1, by omega⟩ : Fin r').val - 1, by omega⟩ := Fin.ext rfl
          rw [hp_eq]
          exact B₁.eval_row_eq_zero_of_gBar_firstCol_eq_zero (by dsimp; omega) (fun _ ↦ h0) j
        have ih := deleteZeroInnerRowsColBD_spec (k + 1) (r' - 1) (by omega)
          ((deleteColBD p B₂).castDim rfl rfl) ((deleteRowBD p B₁).castDim rfl rfl)
          (deleteColBD_isUnitNormalized p hu₂) (deleteColBD_isNonneg p hnn₂)
          (deleteRowBD_isUnitNormalized p hu₁) (deleteRowBD_isNonneg p hnn₁)
          (fun hm' i hik ↦ deleteRowBD_firstCol_tail p (fun u v hv hu_row ↦ by
            rw [show v = ⟨0, hm⟩ from Fin.ext hv]; exact htail hm u hu_row) i ⟨0, hm'⟩ rfl hik)
        refine ⟨ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2.1, ?_⟩
        rw [ih.2.2.2.2.2, BDRep.castDim_eval, BDRep.castDim_eval,
          deleteColBD_eval p hnn₂, deleteRowBD_eval p hnn₁]
        exact innerProduct_deleteCol_deleteRow_eq B₂.eval B₁.eval p (Or.inl hrow0)
      · rw [ite_eq_right h0]
        have hidx1 : B₁.gBar ⟨k + 1, by omega⟩ ⟨0, hm⟩ = 1 :=
          (hu₁ ⟨k + 1, by omega⟩ ⟨0, hm⟩ (by dsimp; omega)).resolve_left h0
        exact deleteZeroInnerRowsColBD_spec (k + 1) r' (by omega) B₂ B₁ hu₂ hnn₂ hu₁ hnn₁
          (fun hm' i hik ↦ by
            rcases eq_or_lt_of_le hik with heq | hgt
            · rw [show i = ⟨k + 1, by omega⟩ from Fin.ext (by dsimp; exact heq.symm)]; exact hidx1
            · exact htail hm' i hgt)
    · rw [dite_eq_right hm]
      exact ⟨hu₂, hnn₂, hu₁, hnn₁, fun hm0 ↦ absurd hm0 hm, rfl⟩

/-- Recursive inner zero-column/row deletion scan along row `0` (`j ≥ 2`) of `B₂`, deleting
column `j - 1` of `B₂` and row `j - 1` of `B₁` while preserving `B₂.eval * B₁.eval` and
`HasZeroFirstColSubdiag` on both factors. -/
noncomputable def deleteZeroInnerColsRowBD2 {n' m' : ℕ} :
    ∀ (k r' : ℕ), k ≤ r' → BDRep n' r' ℝ → BDRep r' m' ℝ →
      (r'' : ℕ) × BDRep n' r'' ℝ × BDRep r'' m' ℝ
  | 0, r', _, B₂, B₁ => ⟨r', B₂, B₁⟩
  | 1, r', _, B₂, B₁ => ⟨r', B₂, B₁⟩
  | 2, r', _, B₂, B₁ => ⟨r', B₂, B₁⟩
  | k + 3, r', hkr, B₂, B₁ =>
    if hn : 0 < n' then
      if B₂.gBar ⟨0, hn⟩ ⟨k + 2, by omega⟩ = 0 then
        let q : Fin r' := ⟨k + 1, by omega⟩
        deleteZeroInnerColsRowBD2 (k + 2) (r' - 1) (by omega)
          ((deleteColBD q B₂).castDim rfl rfl) ((deleteRowBD q B₁).castDim rfl rfl)
      else
        deleteZeroInnerColsRowBD2 (k + 2) r' (by omega) B₂ B₁
    else ⟨r', B₂, B₁⟩

/-- Bounds and positivity preservation for `deleteZeroInnerColsRowBD2`. -/
theorem deleteZeroInnerColsRowBD2_bounds {n' m' : ℕ} :
    ∀ (k r' : ℕ) (hkr : k ≤ r') (B₂ : BDRep n' r' ℝ) (B₁ : BDRep r' m' ℝ),
      let res := deleteZeroInnerColsRowBD2 k r' hkr B₂ B₁
      res.1 ≤ r' ∧ (0 < r' → 0 < res.1)
  | 0, _, _, _, _ => ⟨le_rfl, id⟩
  | 1, _, _, _, _ => ⟨le_rfl, id⟩
  | 2, _, _, _, _ => ⟨le_rfl, id⟩
  | k + 3, r', hkr, B₂, B₁ => by
    dsimp only [deleteZeroInnerColsRowBD2]; split_ifs with hn h0
    · have ih := deleteZeroInnerColsRowBD2_bounds (k + 2) (r' - 1) (by omega)
        ((deleteColBD ⟨k + 1, by omega⟩ B₂).castDim rfl rfl)
        ((deleteRowBD ⟨k + 1, by omega⟩ B₁).castDim rfl rfl)
      exact ⟨by omega, fun _ ↦ ih.2 (by omega)⟩
    · exact deleteZeroInnerColsRowBD2_bounds (k + 2) r' (by omega) B₂ B₁
    · exact ⟨le_rfl, id⟩

/-- Correctness specification for `deleteZeroInnerColsRowBD2`. -/
theorem deleteZeroInnerColsRowBD2_spec {n' m' : ℕ} :
    ∀ (k r' : ℕ) (hkr : k ≤ r') (B₂ : BDRep n' r' ℝ) (B₁ : BDRep r' m' ℝ),
      B₂.IsUnitNormalized → B₂.IsNonneg → B₂.HasZeroFirstColSubdiag →
      B₁.IsUnitNormalized → B₁.IsNonneg → B₁.HasZeroFirstColSubdiag →
      (∀ hn : 0 < n', ∀ (j : Fin r'), k ≤ (j : ℕ) → B₂.gBar ⟨0, hn⟩ j = 1) →
      let res := deleteZeroInnerColsRowBD2 k r' hkr B₂ B₁
      res.2.1.IsUnitNormalized ∧ res.2.1.IsNonneg ∧ res.2.1.HasZeroFirstColSubdiag ∧
        (0 < n' → res.2.1.HasUnitFirstRowBarFrom 2) ∧
        res.2.2.IsUnitNormalized ∧ res.2.2.IsNonneg ∧ res.2.2.HasZeroFirstColSubdiag ∧
        res.2.1.eval * res.2.2.eval = B₂.eval * B₁.eval
  | 0, _, _, B₂, B₁, hu₂, hnn₂, hcol₂, hu₁, hnn₁, hcol₁, htail =>
    ⟨hu₂, hnn₂, hcol₂, fun hn ↦ (BDRep.hasUnitFirstRowBarFrom_def 2 B₂).mpr fun i j hi _ ↦ by
      rw [show i = ⟨0, hn⟩ from Fin.ext hi]; exact htail hn j (Nat.zero_le _),
     hu₁, hnn₁, hcol₁, rfl⟩
  | 1, _, _, B₂, B₁, hu₂, hnn₂, hcol₂, hu₁, hnn₁, hcol₁, htail =>
    ⟨hu₂, hnn₂, hcol₂, fun hn ↦ (BDRep.hasUnitFirstRowBarFrom_def 2 B₂).mpr fun i j hi hj ↦ by
      rw [show i = ⟨0, hn⟩ from Fin.ext hi]; exact htail hn j (by omega),
     hu₁, hnn₁, hcol₁, rfl⟩
  | 2, _, _, B₂, B₁, hu₂, hnn₂, hcol₂, hu₁, hnn₁, hcol₁, htail =>
    ⟨hu₂, hnn₂, hcol₂, fun hn ↦ (BDRep.hasUnitFirstRowBarFrom_def 2 B₂).mpr fun i j hi hj ↦ by
      rw [show i = ⟨0, hn⟩ from Fin.ext hi]; exact htail hn j hj,
     hu₁, hnn₁, hcol₁, rfl⟩
  | k + 3, r', hkr, B₂, B₁, hu₂, hnn₂, hcol₂, hu₁, hnn₁, hcol₁, htail => by
    dsimp only [deleteZeroInnerColsRowBD2]
    by_cases hn : 0 < n'
    · rw [dite_eq_left hn]
      by_cases h0 : B₂.gBar ⟨0, hn⟩ ⟨k + 2, by omega⟩ = 0
      · rw [ite_eq_left h0]
        let q : Fin r' := ⟨k + 1, by omega⟩
        have hcol0 : ∀ i : Fin n', B₂.eval i q = 0 := fun i ↦ by
          have hq_eq : q = ⟨(⟨k + 2, by omega⟩ : Fin r').val - 1, by omega⟩ := Fin.ext rfl
          rw [hq_eq]
          exact B₂.eval_col_eq_zero_of_gBar_firstRow_eq_zero (by dsimp; omega) (fun _ ↦ h0) i
        have hcol₂' : ((deleteColBD q B₂).castDim rfl rfl).HasZeroFirstColSubdiag := by
          rw [BDRep.hasZeroFirstColSubdiag_def] at hcol₂ ⊢
          intro i j hj hi
          exact deleteColBD_firstCol_subdiag (c := q) (by dsimp [q]; omega) hcol₂ i j hj hi
        have hcol₁' : ((deleteRowBD q B₁).castDim rfl rfl).HasZeroFirstColSubdiag := by
          rw [BDRep.hasZeroFirstColSubdiag_def] at hcol₁ ⊢
          intro i j hj hi
          exact deleteRowBD_firstCol_subdiag q hcol₁ i j hj hi
        have ih := deleteZeroInnerColsRowBD2_spec (k + 2) (r' - 1) (by omega)
          ((deleteColBD q B₂).castDim rfl rfl) ((deleteRowBD q B₁).castDim rfl rfl)
          (deleteColBD_isUnitNormalized q hu₂) (deleteColBD_isNonneg q hnn₂) hcol₂'
          (deleteRowBD_isUnitNormalized q hu₁) (deleteRowBD_isNonneg q hnn₁) hcol₁'
          (fun hn' j hjk ↦ deleteColBD_firstRow_tail q (fun u v hu_row hv_col ↦ by
            rw [show u = ⟨0, hn⟩ from Fin.ext hu_row]; exact htail hn v hv_col) ⟨0, hn'⟩ j rfl hjk)
        refine ⟨ih.1, ih.2.1, ih.2.2.1, ih.2.2.2.1, ih.2.2.2.2.1, ih.2.2.2.2.2.1,
          ih.2.2.2.2.2.2.1, ?_⟩
        rw [ih.2.2.2.2.2.2.2, BDRep.castDim_eval, BDRep.castDim_eval,
          deleteColBD_eval q hnn₂, deleteRowBD_eval q hnn₁]
        exact innerProduct_deleteCol_deleteRow_eq B₂.eval B₁.eval q (Or.inr hcol0)
      · rw [ite_eq_right h0]
        have hidx1 : B₂.gBar ⟨0, hn⟩ ⟨k + 2, by omega⟩ = 1 :=
          (hu₂ ⟨0, hn⟩ ⟨k + 2, by omega⟩ (by dsimp; omega)).resolve_left h0
        exact deleteZeroInnerColsRowBD2_spec (k + 2) r' (by omega) B₂ B₁ hu₂ hnn₂ hcol₂ hu₁ hnn₁
          hcol₁ (fun hn' j hjk ↦ by
            rcases eq_or_lt_of_le hjk with heq | hgt
            · rw [show j = ⟨k + 2, by omega⟩ from Fin.ext (by dsimp; exact heq.symm)]; exact hidx1
            · exact htail hn' j hgt)
    · rw [dite_eq_right hn]
      exact ⟨hu₂, hnn₂, hcol₂, fun hn0 ↦ absurd hn0 hn, hu₁, hnn₁, hcol₁, rfl⟩

end ZeroScansBD

end Papers.arxiv_2510_10502
