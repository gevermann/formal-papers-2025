module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Diemen Delgado-Cano, Erick Kracht, Urban Fasel, and Benjamin Herrmann, "SINDy on slow manifolds",
arXiv:2507.00747v1 (2025-07-01), https://arxiv.org/abs/2507.00747. Original paper copyright (c)
2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2507_00747.SlowManifoldTangency
public import Papers.arxiv_2507_00747.ManifoldConditioning

/-!
# Table 1 Scaling Bounds, Trajectory NMTE, and Fast-Mode Truncation

Formalization of Section 5.2, Table 1 (`\label{tab:conditions and sizes}`), the weighted
normalized mean trajectory error (`\eqref{eq:NTME}`), and Appendix A.2 (fast-mode truncation)
of Delgado-Cano, Kracht, Fasel, and Herrmann, *SINDy on slow manifolds* (`arXiv:2507.00747v1`).

## Main declarations

- `beam_denseLibrarySize_eq`, `beam_table1_library_bounds`, `airfoil_denseLibrarySize_eq`,
  `airfoil_table1_library_bounds`.
- `nmte`, `nmte_def`, `nmte_of_isEmpty`, `nmte_of_nonempty`, `nmte_nonneg`, `nmte_self`,
  `nmte_eq_zero_iff`, `nmte_smul`, `nmte_zero_le_one`, `nmte_sub_le`, `nmte_le_add_of_ref`,
  `nmte_reconstructed_le`, `nmte_reconstructed_ratio_le`, `nmte_reconstructed_le_of_MOrthogonal`,
  `nmte_fastModeTruncation_eq`, `nmte_fastModeTruncation_pos`,
  `nmte_fastModeTruncation_of_isSlowFastBiorthogonal`, `nmte_fastModeTruncation_of_MOrthogonal`,
  `fastModeTruncation_witness_fin_three`.

## Source correspondence

- `manuscript_arxiv.tex` (`arXiv:2507.00747v1`), Section 5.2,
  Table 1 (`\label{tab:conditions and sizes}`), Eq. `\eqref{eq:NTME}`, and Appendix A.2.
-/

@[expose] public section

namespace Papers.arxiv_2507_00747

open Matrix

/-! ### 1. Table 1 Combinatorial Counts and Conditioning Bounds -/

section Table1Bounds

/-- **Table 1 beam combinatorial counts** (`n_x = 4`, `n_y = 20`, `n_z = 24`, `d_z = 3`,
`d_y = 2`, `d_x = 6`, `\label{tab:conditions and sizes}`). -/
theorem beam_denseLibrarySize_eq :
    denseLibrarySize 24 3 = 2925 ∧
      denseLibrarySizeNoBias 24 3 = 2924 ∧
      denseLibrarySize 4 6 = 210 ∧
      denseLibrarySizeNoBias 4 6 = 209 ∧
      denseLibrarySize 4 3 + (3 - 3 / 2) = 37 ∧
      denseLibrarySizeNoBias 4 3 + (3 - 3 / 2) = 36 := by
  rw [denseLibrarySize_eq_choose 24 3,
    denseLibrarySizeNoBias_eq_choose_sub_one 24 3,
    denseLibrarySize_eq_choose 4 6,
    denseLibrarySizeNoBias_eq_choose_sub_one 4 6,
    denseLibrarySize_eq_choose 4 3,
    denseLibrarySizeNoBias_eq_choose_sub_one 4 3]
  decide

/-- **Table 1 beam library-size and conditioning theorem**: for *any* degree-`2` beam slow
manifold `h : Fin 20 → MvPolynomial (Fin 4) ℝ` with `Finset.univ.sup (fun r ↦ (h r).totalDegree)
= 2`, `37 ≤ (manifoldInformedLibrary h 3).card ≤ 210` (and `36 ≤ ... ≤ 209` without bias), `Θ_z`
is rank-deficient on the manifold, and `Θ_bar.l2CondNumberRect ≤ Θ_x.l2CondNumberRect`. -/
theorem beam_table1_library_bounds {h : Fin 20 → MvPolynomial (Fin 4) ℝ}
    (hdeg : Finset.univ.sup (fun r ↦ (h r).totalDegree) = 2) :
    37 ≤ (manifoldInformedLibrary h 3).card ∧
      (manifoldInformedLibrary h 3).card ≤ 210 ∧
      36 ≤ (manifoldInformedLibraryNoBias h 3).card ∧
      ((∀ r, (h r).coeff 0 = 0) → (manifoldInformedLibraryNoBias h 3).card ≤ 209) ∧
      (∀ {m : ℕ} (x_pts : Fin m → Fin 4 → ℝ),
        let y_pts : Fin m → Fin 20 → ℝ := fun j r ↦ MvPolynomial.eval (x_pts j) (h r)
        let Θ_z := manifoldAgnosticMatrix 3 x_pts y_pts
        ∃ c : denseMonomialExponents (Fin 4 ⊕ Fin 20) 3 → ℝ,
          c ≠ 0 ∧ Θ_z *ᵥ c = 0 ∧ Θ_z.minSingularValue = 0 ∧ (Θ_zᵀ * Θ_z).det = 0) ∧
      (∀ {m : ℕ} (x_pts : Fin m → Fin 4 → ℝ),
        0 < (manifoldAwareMatrix 6 x_pts).minSingularValue →
          0 < (manifoldInformedMatrix h 3 x_pts).minSingularValue ∧
            (manifoldInformedMatrix h 3 x_pts).l2CondNumberRect ≤
              (manifoldAwareMatrix 6 x_pts).l2CondNumberRect) ∧
      ((∀ r, (h r).coeff 0 = 0) → ∀ {m : ℕ} (x_pts : Fin m → Fin 4 → ℝ),
          0 < (manifoldAwareMatrixNoBias 6 x_pts).minSingularValue →
            0 < (manifoldInformedMatrixNoBias h 3 x_pts).minSingularValue ∧
              (manifoldInformedMatrixNoBias h 3 x_pts).l2CondNumberRect ≤
                (manifoldAwareMatrixNoBias 6 x_pts).l2CondNumberRect) := by
  have hh : ∀ r : Fin 20, (h r).totalDegree ≤ 2 := fun r ↦
    (Finset.le_sup (Finset.mem_univ r)).trans hdeg.le
  have hsup : (2 : ℕ) = Finset.univ.sup (fun r : Fin 20 ↦ (h r).totalDegree) := hdeg.symm
  have hc := beam_denseLibrarySize_eq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hlb := le_card_manifoldInformedLibrary h 3 hsup (by decide)
    rw [Fintype.card_fin] at hlb
    linarith [hc.2.2.2.2.1]
  · have hub := card_manifoldInformedLibrary_le (d_z := 3) (d_y := 2) (by decide) hh
    rw [Fintype.card_fin, show 3 * 2 = 6 by decide, hc.2.2.1] at hub
    exact hub
  · have hlb := le_card_manifoldInformedLibraryNoBias h 3 hsup (by decide)
    rw [Fintype.card_fin] at hlb
    linarith [hc.2.2.2.2.2]
  · intro hh0
    have hub := card_manifoldInformedLibraryNoBias_le (d_z := 3) (d_y := 2) (by decide) hh hh0
    rw [Fintype.card_fin, show 3 * 2 = 6 by decide, hc.2.2.2.1] at hub
    exact hub
  · exact fun x_pts ↦ manifoldAgnosticMatrix_rank_deficient_on_manifold
      (by decide) ⟨0, (hh 0).trans (by decide)⟩ x_pts
  · exact fun x_pts hσ ↦ l2CondNumberRect_manifoldInformedMatrix_le (d_z := 3) (d_y := 2)
      (by decide) hh x_pts (by simpa using hσ)
  · exact fun hh0 _ x_pts hσ ↦ l2CondNumberRect_manifoldInformedMatrixNoBias_le (d_z := 3)
      (d_y := 2) (by decide) (by decide) (by decide) hh hh0 x_pts (by simpa using hσ)

/-- **Table 1 NACA 0012 airfoil combinatorial counts** (`n_x = 2`, `n_y = 7`, `n_z = 9`, `d_z = 2`,
`d_y = 4`, `d_x = 8`, `\label{tab:conditions and sizes}`). -/
theorem airfoil_denseLibrarySize_eq :
    denseLibrarySize 9 2 = 55 ∧ denseLibrarySizeNoBias 9 2 = 54 ∧
      denseLibrarySize 2 8 = 45 ∧ denseLibrarySizeNoBias 2 8 = 44 ∧
      denseLibrarySize 2 2 + (2 - 2 / 4) = 8 ∧
      denseLibrarySizeNoBias 2 2 + (2 - 2 / 4) = 7 := by
  rw [denseLibrarySize_eq_choose 9 2,
    denseLibrarySizeNoBias_eq_choose_sub_one 9 2,
    denseLibrarySize_eq_choose 2 8,
    denseLibrarySizeNoBias_eq_choose_sub_one 2 8,
    denseLibrarySize_eq_choose 2 2,
    denseLibrarySizeNoBias_eq_choose_sub_one 2 2]
  decide

/-- **Table 1 NACA 0012 airfoil library-size and conditioning theorem**: for *any* degree-`4`
airfoil slow manifold `h : Fin 7 → MvPolynomial (Fin 2) ℝ` with `Finset.univ.sup (fun r ↦
(h r).totalDegree) = 4`, `8 ≤ (manifoldInformedLibrary h 2).card ≤ 45` (and `7 ≤ ... ≤ 44`
without bias), and `Θ_bar.l2CondNumberRect ≤ Θ_x.l2CondNumberRect`. -/
theorem airfoil_table1_library_bounds {h : Fin 7 → MvPolynomial (Fin 2) ℝ}
    (hdeg : Finset.univ.sup (fun r ↦ (h r).totalDegree) = 4) :
    8 ≤ (manifoldInformedLibrary h 2).card ∧
      (manifoldInformedLibrary h 2).card ≤ 45 ∧
      7 ≤ (manifoldInformedLibraryNoBias h 2).card ∧
      ((∀ r, (h r).coeff 0 = 0) → (manifoldInformedLibraryNoBias h 2).card ≤ 44) ∧
      (∀ {m : ℕ} (x_pts : Fin m → Fin 2 → ℝ),
        0 < (manifoldAwareMatrix 8 x_pts).minSingularValue →
          0 < (manifoldInformedMatrix h 2 x_pts).minSingularValue ∧
            (manifoldInformedMatrix h 2 x_pts).l2CondNumberRect ≤
              (manifoldAwareMatrix 8 x_pts).l2CondNumberRect) ∧
      ((∀ r, (h r).coeff 0 = 0) → ∀ {m : ℕ} (x_pts : Fin m → Fin 2 → ℝ),
          0 < (manifoldAwareMatrixNoBias 8 x_pts).minSingularValue →
            0 < (manifoldInformedMatrixNoBias h 2 x_pts).minSingularValue ∧
              (manifoldInformedMatrixNoBias h 2 x_pts).l2CondNumberRect ≤
                (manifoldAwareMatrixNoBias 8 x_pts).l2CondNumberRect) := by
  have hh : ∀ r : Fin 7, (h r).totalDegree ≤ 4 := fun r ↦
    (Finset.le_sup (Finset.mem_univ r)).trans hdeg.le
  have hsup : (4 : ℕ) = Finset.univ.sup (fun r : Fin 7 ↦ (h r).totalDegree) := hdeg.symm
  have hc := airfoil_denseLibrarySize_eq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hlb := le_card_manifoldInformedLibrary h 2 hsup (by decide)
    rw [Fintype.card_fin] at hlb
    linarith [hc.2.2.2.2.1]
  · have hub := card_manifoldInformedLibrary_le (d_z := 2) (d_y := 4) (by decide) hh
    rw [Fintype.card_fin, show 2 * 4 = 8 by decide, hc.2.2.1] at hub
    exact hub
  · have hlb := le_card_manifoldInformedLibraryNoBias h 2 hsup (by decide)
    rw [Fintype.card_fin] at hlb
    linarith [hc.2.2.2.2.2]
  · intro hh0
    have hub := card_manifoldInformedLibraryNoBias_le (d_z := 2) (d_y := 4) (by decide) hh hh0
    rw [Fintype.card_fin, show 2 * 4 = 8 by decide, hc.2.2.2.1] at hub
    exact hub
  · exact fun x_pts hσ ↦ l2CondNumberRect_manifoldInformedMatrix_le (d_z := 2) (d_y := 4)
      (by decide) hh x_pts (by simpa using hσ)
  · exact fun hh0 _ x_pts hσ ↦ l2CondNumberRect_manifoldInformedMatrixNoBias_le (d_z := 2)
      (d_y := 4) (by decide) (by decide) (by decide) hh hh0 x_pts (by simpa using hσ)

end Table1Bounds

/-! ### 2. Weighted NMTE Metric (`\eqref{eq:NTME}`) and Fast-Mode Truncation (Appendix A.2) -/

section TrajectoryNMTE

section NMTEDefs

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Normalized mean trajectory error (`\eqref{eq:NTME}`, Section 5.2) in the $M$-weighted energy
norm: $\frac{1}{|m| \max_j \|y_j\|_M} \sum_{j \in m} \|y_j - \hat{y}_j\|_M$ (evaluating to `0`
when `m` is empty or $\max_j \|y_j\|_M = 0$). -/
noncomputable def nmte (M : Matrix n n ℝ) (y yHat : m → n → ℝ) : ℝ :=
  if h : (Finset.univ : Finset m).Nonempty then
    ((Fintype.card m : ℝ) * (Finset.univ.sup' h fun j ↦ qNorm M (y j)))⁻¹ *
      ∑ j : m, qNorm M (y j - yHat j)
  else 0

/-- Definitional expansion of `nmte`. -/
theorem nmte_def (M : Matrix n n ℝ) (y yHat : m → n → ℝ) :
    nmte M y yHat =
      if h : (Finset.univ : Finset m).Nonempty then
        ((Fintype.card m : ℝ) * (Finset.univ.sup' h fun j ↦ qNorm M (y j)))⁻¹ *
          ∑ j : m, qNorm M (y j - yHat j)
      else 0 :=
  rfl

/-- Totalized-value guard: on an empty sample index type `m`, `nmte` vanishes. -/
@[simp, grind =]
theorem nmte_of_isEmpty [IsEmpty m] (M : Matrix n n ℝ) (y yHat : m → n → ℝ) :
    nmte M y yHat = 0 := by
  rw [nmte_def]
  split_ifs with h
  · exact absurd h (by simp [Finset.univ_eq_empty])
  · rfl

/-- Expansion of `nmte` under `[Nonempty m]`. -/
theorem nmte_of_nonempty [Nonempty m] (M : Matrix n n ℝ) (y yHat : m → n → ℝ) :
    nmte M y yHat =
      ((Fintype.card m : ℝ) *
        (Finset.univ.sup' Finset.univ_nonempty fun j ↦ qNorm M (y j)))⁻¹ *
        ∑ j : m, qNorm M (y j - yHat j) := by
  rw [nmte_def]
  split_ifs with h
  · rfl
  · exact absurd Finset.univ_nonempty h

/-- Unconditional nonnegativity of `nmte`. -/
theorem nmte_nonneg (M : Matrix n n ℝ) (y yHat : m → n → ℝ) : 0 ≤ nmte M y yHat := by
  rw [nmte_def]
  split_ifs with h
  · refine mul_nonneg (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) ?_)) ?_
    · obtain ⟨j₀, hj₀⟩ := h
      exact (qNorm_nonneg M (y j₀)).trans (Finset.le_sup' (fun j ↦ qNorm M (y j)) hj₀)
    · exact Finset.sum_nonneg fun j _ ↦ qNorm_nonneg M (y j - yHat j)
  · exact le_rfl

/-- Self-NMTE vanishes identically. -/
@[simp, grind =]
theorem nmte_self (M : Matrix n n ℝ) (y : m → n → ℝ) : nmte M y y = 0 := by
  rw [nmte_def]
  split_ifs with h
  · simp
  · rfl

/-- Exact-reconstruction characterization: when `m` is nonempty, `M.PosDef`, and `y` is not
identically zero, `nmte M y yHat = 0` iff `yHat = y`. -/
theorem nmte_eq_zero_iff [Nonempty m] {M : Matrix n n ℝ} (hM : M.PosDef) {y yHat : m → n → ℝ}
    (hy : ∃ j : m, y j ≠ 0) : nmte M y yHat = 0 ↔ yHat = y := by
  rw [nmte_of_nonempty]
  obtain ⟨j₀, hj₀⟩ := hy
  have hsup_pos : 0 < Finset.univ.sup' Finset.univ_nonempty fun j ↦ qNorm M (y j) :=
    (qNorm_pos hM hj₀).trans_le (Finset.le_sup' (fun j ↦ qNorm M (y j)) (Finset.mem_univ j₀))
  have hcard_pos : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
  have hden_ne :
      ((Fintype.card m : ℝ) *
        (Finset.univ.sup' Finset.univ_nonempty fun j ↦ qNorm M (y j)))⁻¹ ≠ 0 :=
    inv_ne_zero (mul_pos hcard_pos hsup_pos).ne'
  rw [mul_eq_zero, or_iff_right hden_ne,
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ qNorm_nonneg M (y j - yHat j))]
  simp only [Finset.mem_univ, true_implies, qNorm_eq_zero_iff hM, sub_eq_zero]
  exact ⟨fun h ↦ funext fun j ↦ (h j).symm, fun h j ↦ (congrFun h j).symm⟩

/-- Scale invariance of `nmte` under nonzero trajectory rescaling. -/
theorem nmte_smul (M : Matrix n n ℝ) {c : ℝ} (hc : c ≠ 0) (y yHat : m → n → ℝ) :
    nmte M (c • y) (c • yHat) = nmte M y yHat := by
  rw [nmte_def, nmte_def]
  split_ifs with h
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    have hsup :
        (Finset.univ.sup' h fun j ↦ qNorm M ((c • y) j)) =
          |c| * Finset.univ.sup' h fun j ↦ qNorm M (y j) := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le h _ fun j _ ↦ ?_
        rw [Pi.smul_apply, qNorm_smul]
        exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j' ↦ qNorm M (y j'))
          (Finset.mem_univ j)) hc_pos.le
      · obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_sup' h (fun j ↦ qNorm M (y j))
        rw [hj₀, ← qNorm_smul]
        exact Finset.le_sup' (fun j ↦ qNorm M ((c • y) j)) (Finset.mem_univ j₀)
    have hsum :
        (∑ j : m, qNorm M ((c • y) j - (c • yHat) j)) =
          |c| * ∑ j : m, qNorm M (y j - yHat j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, qNorm_smul]
    rw [hsup, hsum, show (Fintype.card m : ℝ) * (|c| *
          Finset.univ.sup' h fun j ↦ qNorm M (y j)) =
        |c| * ((Fintype.card m : ℝ) * Finset.univ.sup' h fun j ↦ qNorm M (y j)) by ring,
      mul_inv]
    calc
      |c|⁻¹ * ((Fintype.card m : ℝ) * Finset.univ.sup' h fun j ↦ qNorm M (y j))⁻¹ *
          (|c| * ∑ j : m, qNorm M (y j - yHat j))
        = ((Fintype.card m : ℝ) * Finset.univ.sup' h fun j ↦ qNorm M (y j))⁻¹ *
            ((|c|⁻¹ * |c|) * ∑ j : m, qNorm M (y j - yHat j)) := by ring
      _ = ((Fintype.card m : ℝ) * Finset.univ.sup' h fun j ↦ qNorm M (y j))⁻¹ *
            ∑ j : m, qNorm M (y j - yHat j) := by
          rw [inv_mul_cancel₀ hc_pos.ne', one_mul]
  · rfl

/-- The NMTE relative to the zero baseline trajectory never exceeds `1`. -/
theorem nmte_zero_le_one (M : Matrix n n ℝ) (y : m → n → ℝ) : nmte M y 0 ≤ 1 := by
  rw [nmte_def]
  split_ifs with h
  · let S : ℝ := Finset.univ.sup' h fun j ↦ qNorm M (y j)
    have hS_nn : 0 ≤ S := by
      obtain ⟨j₀, hj₀⟩ := h
      exact (qNorm_nonneg M (y j₀)).trans (Finset.le_sup' (fun j ↦ qNorm M (y j)) hj₀)
    rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
    · simp [S, ← hS0]
    · have hsum_le : (∑ j : m, qNorm M (y j - 0)) ≤ (Fintype.card m : ℝ) * S := by
        calc
          ∑ j : m, qNorm M (y j - 0)
            = ∑ j : m, qNorm M (y j) := by simp
          _ ≤ ∑ _j : m, S := Finset.sum_le_sum fun j _ ↦
              Finset.le_sup' (fun j' ↦ qNorm M (y j')) (Finset.mem_univ j)
          _ = (Fintype.card m : ℝ) * S := by simp
      have hden_pos : 0 < (Fintype.card m : ℝ) * S :=
        mul_pos (Nat.cast_pos.mpr (Finset.Nonempty.card_pos h)) hS_pos
      calc
        ((Fintype.card m : ℝ) * S)⁻¹ * ∑ j : m, qNorm M (y j - 0)
          ≤ ((Fintype.card m : ℝ) * S)⁻¹ * ((Fintype.card m : ℝ) * S) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hden_pos.le)
        _ = 1 := inv_mul_cancel₀ hden_pos.ne'
  · exact zero_le_one

/-- Subtractive triangle inequality for `nmte` when `M.PosSemidef`. -/
theorem nmte_sub_le {M : Matrix n n ℝ} (hM : M.PosSemidef) (y yHat : m → n → ℝ) :
    nmte M y yHat ≤ nmte M y 0 + nmte M y (y - yHat) := by
  rw [nmte_def, nmte_def, nmte_def]
  split_ifs with h
  · rw [← mul_add, ← Finset.sum_add_distrib]
    have hden_nn :
        0 ≤ ((Fintype.card m : ℝ) * Finset.univ.sup' h fun j ↦ qNorm M (y j))⁻¹ := by
      obtain ⟨j₀, hj₀⟩ := h
      exact inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _)
        ((qNorm_nonneg M (y j₀)).trans (Finset.le_sup' (fun j ↦ qNorm M (y j)) hj₀)))
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hden_nn
    simpa [Pi.zero_apply, Pi.sub_apply] using qNorm_sub_le hM (y j) (yHat j)
  · norm_num

/-- Reference-trajectory triangle inequality for `nmte` when `M.PosSemidef`. -/
theorem nmte_le_add_of_ref [Nonempty m] {M : Matrix n n ℝ} (hM : M.PosSemidef)
    (y yRef yHat : m → n → ℝ)
    (hpos : 0 < Finset.univ.sup' Finset.univ_nonempty fun j ↦ qNorm M (yRef j))
    (hle :
      Finset.univ.sup' Finset.univ_nonempty (fun j ↦ qNorm M (yRef j)) ≤
        Finset.univ.sup' Finset.univ_nonempty (fun j ↦ qNorm M (y j))) :
    nmte M y yHat ≤ nmte M y yRef + nmte M yRef yHat := by
  rw [nmte_of_nonempty, nmte_of_nonempty, nmte_of_nonempty]
  let Sy : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j ↦ qNorm M (y j)
  let Sref : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j ↦ qNorm M (yRef j)
  have hcard_pos : (0 : ℝ) < Fintype.card m := Nat.cast_pos.mpr Fintype.card_pos
  have hden_y_pos : 0 < (Fintype.card m : ℝ) * Sy := mul_pos hcard_pos (hpos.trans_le hle)
  have hden_ref_pos : 0 < (Fintype.card m : ℝ) * Sref := mul_pos hcard_pos hpos
  have hinv_le : ((Fintype.card m : ℝ) * Sy)⁻¹ ≤ ((Fintype.card m : ℝ) * Sref)⁻¹ :=
    inv_anti₀ hden_ref_pos (mul_le_mul_of_nonneg_left hle hcard_pos.le)
  have hsum_split :
      (∑ j : m, qNorm M (y j - yHat j)) ≤
        (∑ j : m, qNorm M (y j - yRef j)) + ∑ j : m, qNorm M (yRef j - yHat j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    calc
      qNorm M (y j - yHat j)
        = qNorm M ((y j - yRef j) - (yHat j - yRef j)) := by congr 1; abel
      _ ≤ qNorm M (y j - yRef j) + qNorm M (yHat j - yRef j) := qNorm_sub_le hM _ _
      _ = qNorm M (y j - yRef j) + qNorm M (yRef j - yHat j) := by
          rw [← qNorm_neg M (yHat j - yRef j), neg_sub]
  have h1 :
      ((Fintype.card m : ℝ) * Sy)⁻¹ * ∑ j : m, qNorm M (y j - yHat j) ≤
        ((Fintype.card m : ℝ) * Sy)⁻¹ *
          ((∑ j : m, qNorm M (y j - yRef j)) + ∑ j : m, qNorm M (yRef j - yHat j)) :=
    mul_le_mul_of_nonneg_left hsum_split (inv_nonneg.mpr hden_y_pos.le)
  have h2 :
      ((Fintype.card m : ℝ) * Sy)⁻¹ * ∑ j : m, qNorm M (yRef j - yHat j) ≤
        ((Fintype.card m : ℝ) * Sref)⁻¹ * ∑ j : m, qNorm M (yRef j - yHat j) :=
    mul_le_mul_of_nonneg_right hinv_le (Finset.sum_nonneg fun j _ ↦ qNorm_nonneg M _)
  calc
    ((Fintype.card m : ℝ) * Sy)⁻¹ * ∑ j : m, qNorm M (y j - yHat j)
      ≤ ((Fintype.card m : ℝ) * Sy)⁻¹ * ∑ j : m, qNorm M (y j - yRef j) +
          ((Fintype.card m : ℝ) * Sy)⁻¹ * ∑ j : m, qNorm M (yRef j - yHat j) := by
        simpa [mul_add] using h1
    _ ≤ ((Fintype.card m : ℝ) * Sy)⁻¹ * ∑ j : m, qNorm M (y j - yRef j) +
          ((Fintype.card m : ℝ) * Sref)⁻¹ * ∑ j : m, qNorm M (yRef j - yHat j) :=
        add_le_add le_rfl h2

end NMTEDefs

section PhysicalSpaceAndTruncation

private lemma qInner_mulVec_mulVec {n r s : Type*} [Fintype n] [Fintype r] [Fintype s]
    (M : Matrix n n ℝ) (V : Matrix n r ℝ) (W : Matrix n s ℝ) (u : r → ℝ) (v : s → ℝ) :
    qInner M (V *ᵥ u) (W *ᵥ v) = dotProduct u ((Vᵀ * M * W) *ᵥ v) := by
  rw [qInner_def, ← mulVec_mulVec, ← vecMul_transpose V u, dotProduct_mulVec, vecMul_vecMul,
    ← dotProduct_mulVec]

private lemma qNorm_mulVec_eq_induced {n r : Type*} [Fintype n] [Fintype r]
    (M : Matrix n n ℝ) (V : Matrix n r ℝ) (u : r → ℝ) :
    qNorm M (V *ᵥ u) = qNorm (Vᵀ * M * V) u := by
  rw [qNorm_def, qNorm_def, qNormSq_def, qNormSq_def, qInner_mulVec_mulVec, qInner_def]

private lemma qNorm_sub_proj_eq {n r s : Type*} [Fintype n] [Fintype r] [Fintype s]
    (M : Matrix n n ℝ) (V_x : Matrix n r ℝ) (V_y : Matrix n s ℝ) (x : r → ℝ) (y : s → ℝ) :
    qNorm M ((V_x *ᵥ x + V_y *ᵥ y) - V_x *ᵥ x) = qNorm M (V_y *ᵥ y) := by
  rw [add_sub_cancel_left]

private lemma qNorm_le_qNorm_add_of_qInner_eq_zero {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.PosSemidef) {u v : n → ℝ} (huv : qInner M u v = 0) :
    qNorm M u ≤ qNorm M (u + v) := by
  rw [qNorm_def, qNorm_def]
  refine Real.sqrt_le_sqrt ?_
  have hsymm : M.IsSymm := by
    change Mᵀ = M
    simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hM.isHermitian
  rw [qNormSq_add hsymm, huv, mul_zero, add_zero]
  linarith [qNormSq_nonneg hM v]

/-- **Physical-space trajectory reconstruction bound**: when `q_j = V_x *ᵥ x_j + V_y *ᵥ y_j`,
`qHat_j = V_x *ᵥ xHat_j + V_y *ᵥ yHat_j`, and `M.PosSemidef`, the physical-space NMTE splits into
slow and fast reconstruction sums under `V_xᵀ * M * V_x` and `V_yᵀ * M * V_y`. -/
theorem nmte_reconstructed_le {m n n_x n_y : Type*} [Fintype m] [Fintype n]
    [Fintype n_x] [Fintype n_y] [Nonempty m] {M : Matrix n n ℝ} (hM : M.PosSemidef)
    (V_x : Matrix n n_x ℝ) (V_y : Matrix n n_y ℝ) (x xHat : m → n_x → ℝ) (y yHat : m → n_y → ℝ) :
    let q : m → n → ℝ := fun j ↦ V_x *ᵥ x j + V_y *ᵥ y j
    let qHat : m → n → ℝ := fun j ↦ V_x *ᵥ xHat j + V_y *ᵥ yHat j
    let M_ref : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j ↦ qNorm M (q j)
    nmte M q qHat ≤
      ((Fintype.card m : ℝ) * M_ref)⁻¹ * ∑ j : m, qNorm (V_xᵀ * M * V_x) (x j - xHat j) +
        ((Fintype.card m : ℝ) * M_ref)⁻¹ * ∑ j : m, qNorm (V_yᵀ * M * V_y) (y j - yHat j) := by
  intro q qHat M_ref
  rw [nmte_of_nonempty, ← mul_add, ← Finset.sum_add_distrib]
  obtain ⟨j₀, hj₀⟩ := Finset.univ_nonempty (α := m)
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (inv_nonneg.mpr (mul_nonneg
    (Nat.cast_nonneg _) ((qNorm_nonneg M (q j₀)).trans (Finset.le_sup' (fun j ↦ qNorm M (q j))
      hj₀))))
  have hdiff : q j - qHat j = V_x *ᵥ (x j - xHat j) + V_y *ᵥ (y j - yHat j) := by
    simp only [q, qHat, mulVec_sub]; abel
  rw [hdiff, ← qNorm_mulVec_eq_induced M V_x, ← qNorm_mulVec_eq_induced M V_y]
  exact qNorm_add_le hM _ _

private lemma ratio_mul_nmte_eq {m n : Type*} [Fintype m] [Fintype n] [Nonempty m]
    (M : Matrix n n ℝ) (u uHat : m → n → ℝ) {M_ref : ℝ} (hM_ref : M_ref ≠ 0)
    (hS : 0 < Finset.univ.sup' Finset.univ_nonempty fun j ↦ qNorm M (u j)) :
    let S : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j ↦ qNorm M (u j)
    (S / M_ref) * nmte M u uHat =
      ((Fintype.card m : ℝ) * M_ref)⁻¹ * ∑ j : m, qNorm M (u j - uHat j) := by
  intro S
  have hcard_ne : (Fintype.card m : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  rw [nmte_of_nonempty]
  have h1 : (S / M_ref) * (((Fintype.card m : ℝ) * S)⁻¹ * ∑ j : m, qNorm M (u j - uHat j)) =
      (S * ∑ j : m, qNorm M (u j - uHat j)) / (M_ref * ((Fintype.card m : ℝ) * S)) := by ring
  rw [h1]
  conv_rhs => rw [inv_mul_eq_div]
  rw [div_eq_div_iff (mul_ne_zero hM_ref (mul_ne_zero hcard_ne hS.ne'))
    (mul_ne_zero hcard_ne hM_ref)]
  ring

/-- **Ratio form of physical-space reconstruction bound**: when the slow, fast, and physical
trajectory norms all have positive maxima, `nmte M q qHat` is bounded by a weighted sum of the
slow and fast NMTEs. -/
theorem nmte_reconstructed_ratio_le {m n n_x n_y : Type*} [Fintype m] [Fintype n]
    [Fintype n_x] [Fintype n_y] [Nonempty m] {M : Matrix n n ℝ} (hM : M.PosSemidef)
    (V_x : Matrix n n_x ℝ) (V_y : Matrix n n_y ℝ) (x xHat : m → n_x → ℝ) (y yHat : m → n_y → ℝ)
    (hS_x : 0 < Finset.univ.sup' Finset.univ_nonempty fun j ↦ qNorm (V_xᵀ * M * V_x) (x j))
    (hS_y : 0 < Finset.univ.sup' Finset.univ_nonempty fun j ↦ qNorm (V_yᵀ * M * V_y) (y j))
    (hM_ref : 0 < Finset.univ.sup' Finset.univ_nonempty
      fun j ↦ qNorm M (V_x *ᵥ x j + V_y *ᵥ y j)) :
    let q : m → n → ℝ := fun j ↦ V_x *ᵥ x j + V_y *ᵥ y j
    let qHat : m → n → ℝ := fun j ↦ V_x *ᵥ xHat j + V_y *ᵥ yHat j
    let S_x : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j ↦ qNorm (V_xᵀ * M * V_x) (x j)
    let S_y : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j ↦ qNorm (V_yᵀ * M * V_y) (y j)
    let M_ref : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j ↦ qNorm M (q j)
    nmte M q qHat ≤ (S_x / M_ref) * nmte (V_xᵀ * M * V_x) x xHat +
        (S_y / M_ref) * nmte (V_yᵀ * M * V_y) y yHat := by
  dsimp only
  rw [ratio_mul_nmte_eq (V_xᵀ * M * V_x) x xHat hM_ref.ne' hS_x,
    ratio_mul_nmte_eq (V_yᵀ * M * V_y) y yHat hM_ref.ne' hS_y]
  exact nmte_reconstructed_le hM V_x V_y x xHat y yHat

/-- **Pure NMTE reconstruction bound under $M$-orthogonality**: when `V_xᵀ * M * V_y = 0`, `M` is
positive semidefinite, and both slow and fast trajectory norms have positive maxima,
`nmte M q qHat ≤ nmte M_x x xHat + nmte M_y y yHat`. -/
theorem nmte_reconstructed_le_of_MOrthogonal {m n n_x n_y : Type*} [Fintype m]
    [Fintype n] [Fintype n_x] [Fintype n_y] [Nonempty m] {M : Matrix n n ℝ} (hM : M.PosSemidef)
    {V_x : Matrix n n_x ℝ} {V_y : Matrix n n_y ℝ} (horth : V_xᵀ * M * V_y = 0)
    (x xHat : m → n_x → ℝ) (y yHat : m → n_y → ℝ)
    (hS_x : 0 < Finset.univ.sup' Finset.univ_nonempty fun j ↦ qNorm (V_xᵀ * M * V_x) (x j))
    (hS_y : 0 < Finset.univ.sup' Finset.univ_nonempty fun j ↦ qNorm (V_yᵀ * M * V_y) (y j)) :
    let q : m → n → ℝ := fun j ↦ V_x *ᵥ x j + V_y *ᵥ y j
    let qHat : m → n → ℝ := fun j ↦ V_x *ᵥ xHat j + V_y *ᵥ yHat j
    nmte M q qHat ≤ nmte (V_xᵀ * M * V_x) x xHat + nmte (V_yᵀ * M * V_y) y yHat := by
  dsimp only
  have hsymm : M.IsSymm := by
    change Mᵀ = M; simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hM.1
  have hxy : ∀ j : m, qInner M (V_x *ᵥ x j) (V_y *ᵥ y j) = 0 := fun j ↦ by
    rw [qInner_mulVec_mulVec, horth, zero_mulVec, dotProduct_zero]
  have hSx_le :
      (Finset.univ.sup' Finset.univ_nonempty fun j ↦ qNorm (V_xᵀ * M * V_x) (x j)) ≤
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ qNorm M (V_x *ᵥ x j + V_y *ᵥ y j) :=
    Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ by
      rw [← qNorm_mulVec_eq_induced M V_x]
      exact (qNorm_le_qNorm_add_of_qInner_eq_zero hM (hxy j)).trans
        (Finset.le_sup' (fun k ↦ qNorm M (V_x *ᵥ x k + V_y *ᵥ y k)) (Finset.mem_univ j))
  have hSy_le :
      (Finset.univ.sup' Finset.univ_nonempty fun j ↦ qNorm (V_yᵀ * M * V_y) (y j)) ≤
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ qNorm M (V_x *ᵥ x j + V_y *ᵥ y j) :=
    Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ by
      rw [← qNorm_mulVec_eq_induced M V_y]
      have hle := qNorm_le_qNorm_add_of_qInner_eq_zero hM (by rw [qInner_symm hsymm, hxy j])
      rw [add_comm] at hle
      exact hle.trans
        (Finset.le_sup' (fun k ↦ qNorm M (V_x *ᵥ x k + V_y *ᵥ y k)) (Finset.mem_univ j))
  have hM_ref := hS_x.trans_le hSx_le
  exact (nmte_reconstructed_ratio_le hM V_x V_y x xHat y yHat hS_x hS_y hM_ref).trans
    (add_le_add (mul_le_of_le_one_left (nmte_nonneg _ _ _) ((div_le_one hM_ref).mpr hSx_le))
      (mul_le_of_le_one_left (nmte_nonneg _ _ _) ((div_le_one hM_ref).mpr hSy_le)))

/-- **Appendix A.2 exact fast-mode truncation identity**: truncating `V_y *ᵥ y_j` from
`q_j = V_x *ᵥ x_j + V_y *ᵥ y_j` gives NMTE equal to `(∑ j, ‖V_y *ᵥ y_j‖_M) / (m * max_j
‖q_j‖_M)`. -/
theorem nmte_fastModeTruncation_eq {m n n_x n_y : ℕ} [Nonempty (Fin m)]
    (M : Matrix (Fin n) (Fin n) ℝ) (V_x : Matrix (Fin n) (Fin n_x) ℝ)
    (V_y : Matrix (Fin n) (Fin n_y) ℝ) (x : Fin m → Fin n_x → ℝ) (y : Fin m → Fin n_y → ℝ) :
    let q : Fin m → Fin n → ℝ := fun j ↦ V_x *ᵥ x j + V_y *ᵥ y j
    let qSlow : Fin m → Fin n → ℝ := fun j ↦ V_x *ᵥ x j
    let M_ref : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j ↦ qNorm M (q j)
    nmte M q qSlow = (∑ j : Fin m, qNorm M (V_y *ᵥ y j)) / ((m : ℝ) * M_ref) := by
  dsimp only
  rw [nmte_of_nonempty, Fintype.card_fin, div_eq_inv_mul]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ qNorm_sub_proj_eq M V_x V_y (x j) (y j)

/-- **Appendix A.2 fast-mode truncation positivity**: when `M.PosDef`, `Nonempty (Fin m)`,
`V_y.mulVec` is injective, `∃ j, q j ≠ 0`, and `∃ j, y j ≠ 0`, omitting the fast modes incurs
strictly positive NMTE. -/
theorem nmte_fastModeTruncation_pos {m n n_x n_y : ℕ} [Nonempty (Fin m)]
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) (V_x : Matrix (Fin n) (Fin n_x) ℝ)
    {V_y : Matrix (Fin n) (Fin n_y) ℝ} (hVy : Function.Injective V_y.mulVec)
    (x : Fin m → Fin n_x → ℝ) {y : Fin m → Fin n_y → ℝ}
    (hq : ∃ j : Fin m, V_x *ᵥ x j + V_y *ᵥ y j ≠ 0) (hy : ∃ j : Fin m, y j ≠ 0) :
    0 < nmte M (fun j ↦ V_x *ᵥ x j + V_y *ᵥ y j) (fun j ↦ V_x *ᵥ x j) ∧
      nmte M (fun j ↦ V_x *ᵥ x j + V_y *ᵥ y j) (fun j ↦ V_x *ᵥ x j) =
        (∑ j : Fin m, qNorm M (V_y *ᵥ y j)) /
          ((m : ℝ) * Finset.univ.sup' Finset.univ_nonempty
            fun j ↦ qNorm M (V_x *ᵥ x j + V_y *ᵥ y j)) := by
  have heq := nmte_fastModeTruncation_eq M V_x V_y x y
  refine ⟨?_, heq⟩
  rw [heq]
  obtain ⟨j₁, hj₁⟩ := hq
  obtain ⟨j₀, hj₀⟩ := hy
  have hVy0 : V_y *ᵥ y j₀ ≠ 0 := fun h0 ↦ hj₀ (hVy (h0.trans (mulVec_zero V_y).symm))
  have hnum_pos : 0 < ∑ j : Fin m, qNorm M (V_y *ᵥ y j) := lt_of_lt_of_le (qNorm_pos hM hVy0)
    (Finset.single_le_sum (fun j _ ↦ qNorm_nonneg M (V_y *ᵥ y j)) (Finset.mem_univ j₀))
  have hMref_pos : 0 < Finset.univ.sup' Finset.univ_nonempty
      fun j ↦ qNorm M (V_x *ᵥ x j + V_y *ᵥ y j) :=
    (qNorm_pos hM hj₁).trans_le
      (Finset.le_sup' (fun j ↦ qNorm M (V_x *ᵥ x j + V_y *ᵥ y j)) (Finset.mem_univ j₁))
  exact div_pos hnum_pos
    (mul_pos (Nat.cast_pos.mpr (Fintype.card_fin m ▸ Fintype.card_pos)) hMref_pos)

/-- **Appendix A.2 fast-mode truncation under slow–fast biorthogonality**: under
`IsSlowFastBiorthogonal V_x W_x V_y W_y`, `M.PosDef`, `Nonempty (Fin m)`, and
`∃ j, y j ≠ 0`, omitting the fast modes incurs strictly positive NMTE. -/
theorem nmte_fastModeTruncation_of_isSlowFastBiorthogonal {m n n_x n_y : ℕ} [Nonempty (Fin m)]
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    {V_x W_x : Matrix (Fin n) (Fin n_x) ℝ} {V_y W_y : Matrix (Fin n) (Fin n_y) ℝ}
    (hsf : IsSlowFastBiorthogonal V_x W_x V_y W_y)
    (x : Fin m → Fin n_x → ℝ) {y : Fin m → Fin n_y → ℝ} (hy : ∃ j : Fin m, y j ≠ 0) :
    0 < nmte M (fun j ↦ V_x *ᵥ x j + V_y *ᵥ y j) (fun j ↦ V_x *ᵥ x j) ∧
      nmte M (fun j ↦ V_x *ᵥ x j + V_y *ᵥ y j) (fun j ↦ V_x *ᵥ x j) =
        (∑ j : Fin m, qNorm M (V_y *ᵥ y j)) /
          ((m : ℝ) * Finset.univ.sup' Finset.univ_nonempty
            fun j ↦ qNorm M (V_x *ᵥ x j + V_y *ᵥ y j)) := by
  have hsf' := (isSlowFastBiorthogonal_iff).mp hsf
  have hWyVy : W_yᵀ * V_y = 1 := (isBiorthogonalPair_real_iff).mp hsf'.2.1
  have hVy_inj : Function.Injective V_y.mulVec := fun u v huv ↦ by
    have hmul : (W_yᵀ * V_y) *ᵥ u = (W_yᵀ * V_y) *ᵥ v := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, huv]
    simpa only [hWyVy, one_mulVec] using hmul
  obtain ⟨j₀, hj₀⟩ := hy
  have hq : ∃ j : Fin m, V_x *ᵥ x j + V_y *ᵥ y j ≠ 0 := ⟨j₀, fun h0 ↦ hj₀ (by
    have hWy0 : W_yᵀ *ᵥ (V_x *ᵥ x j₀ + V_y *ᵥ y j₀) = 0 := by rw [h0, mulVec_zero]
    rwa [mulVec_add, mulVec_mulVec, mulVec_mulVec, hsf'.2.2.1, hWyVy, zero_mulVec, one_mulVec,
      zero_add] at hWy0)⟩
  exact nmte_fastModeTruncation_pos hM V_x hVy_inj x hq ⟨j₀, hj₀⟩

/-- **Appendix A.2 fast-mode truncation under $M$-orthogonality**: when `V_xᵀ * M * V_y = 0`,
`V_y.mulVec` is injective, `M.PosDef`, `Nonempty (Fin m)`, and `∃ j, y j ≠ 0`, omitting the fast
modes incurs strictly positive NMTE. -/
theorem nmte_fastModeTruncation_of_MOrthogonal {m n n_x n_y : ℕ} [Nonempty (Fin m)]
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    {V_x : Matrix (Fin n) (Fin n_x) ℝ} {V_y : Matrix (Fin n) (Fin n_y) ℝ}
    (horth : V_xᵀ * M * V_y = 0) (hVy : Function.Injective V_y.mulVec)
    (x : Fin m → Fin n_x → ℝ) {y : Fin m → Fin n_y → ℝ} (hy : ∃ j : Fin m, y j ≠ 0) :
    0 < nmte M (fun j ↦ V_x *ᵥ x j + V_y *ᵥ y j) (fun j ↦ V_x *ᵥ x j) ∧
      nmte M (fun j ↦ V_x *ᵥ x j + V_y *ᵥ y j) (fun j ↦ V_x *ᵥ x j) =
        (∑ j : Fin m, qNorm M (V_y *ᵥ y j)) /
          ((m : ℝ) * Finset.univ.sup' Finset.univ_nonempty
            fun j ↦ qNorm M (V_x *ᵥ x j + V_y *ᵥ y j)) := by
  obtain ⟨j₀, hj₀⟩ := hy
  have hsymm : M.IsSymm := by
    change Mᵀ = M; simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hM.1
  have hinner_yx : qInner M (V_y *ᵥ y j₀) (V_x *ᵥ x j₀) = 0 := by
    rw [qInner_symm hsymm, qInner_mulVec_mulVec, horth, zero_mulVec, dotProduct_zero]
  have hle := qNorm_le_qNorm_add_of_qInner_eq_zero hM.posSemidef hinner_yx
  have hpos_Vy : 0 < qNorm M (V_y *ᵥ y j₀) :=
    qNorm_pos hM fun h0 ↦ hj₀ (hVy (h0.trans (mulVec_zero V_y).symm))
  have hq : ∃ j : Fin m, V_x *ᵥ x j + V_y *ᵥ y j ≠ 0 := ⟨j₀, fun h0 ↦ by
    rw [add_comm] at h0; rw [h0, qNorm_zero] at hle; linarith⟩
  exact nmte_fastModeTruncation_pos hM V_x hVy x hq ⟨j₀, hj₀⟩

end PhysicalSpaceAndTruncation

end TrajectoryNMTE

section ConcreteNMTEWitness

/-- **Concrete Appendix A.2 fast-mode truncation witness on `Fin 3`**: with non-identity positive
definite weight `M = diag(1, 2, 3) ≠ 1` and the oblique biorthogonal slow–fast bases
`(witnessVx, witnessWx, witnessVy, witnessWy)` from `LatentReduction`, omitting the fast modes
(`V_y = 0`) on `m = 2` snapshots incurs strictly positive NMTE equal to the normalized truncated
fast-mode energy sum. -/
theorem fastModeTruncation_witness_fin_three :
    let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 2, 3]
    let x : Fin 2 → Fin 1 → ℝ := fun j _ ↦ (j : ℝ) + 1
    let y : Fin 2 → Fin 1 → ℝ := fun j _ ↦ if j = 0 then 1 else 2
    let q : Fin 2 → Fin 3 → ℝ := fun j ↦ witnessVx *ᵥ x j + witnessVy *ᵥ y j
    let qSlow : Fin 2 → Fin 3 → ℝ := fun j ↦ witnessVx *ᵥ x j
    let M_ref : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j ↦ qNorm M (q j)
    M ≠ 1 ∧ M.PosDef ∧ 0 < nmte M q qSlow ∧
      nmte M q qSlow = (∑ j : Fin 2, qNorm M (witnessVy *ᵥ y j)) / ((2 : ℝ) * M_ref) := by
  intro M x y q qSlow M_ref
  have hM_ne : M ≠ 1 := fun h ↦ by
    have h11 := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ A 1 1) h; simp [M] at h11
  have hM_pd : M.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hsf := witness_fin3_isSlowFastBiorthogonal.2.2.2.1
  have hy : ∃ j : Fin 2, y j ≠ 0 := ⟨0, fun h ↦ by have h0 := congrFun h 0; simp [y] at h0⟩
  obtain ⟨hpos, heq⟩ := nmte_fastModeTruncation_of_isSlowFastBiorthogonal hM_pd hsf x hy
  exact ⟨hM_ne, hM_pd, hpos, heq⟩

end ConcreteNMTEWitness

end Papers.arxiv_2507_00747
