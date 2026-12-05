module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Navdeep Kumar, Adarsh Gupta, Maxence
   Mohamed Elfatihi, Giorgia Ramponi, Kfir Yehuda Levy, Shie Mannor, "Dual Formulation for
   Non-Rectangular Lp Robust Markov Decision Processes", arXiv:2502.09432,
   https://arxiv.org/abs/2502.09432. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09432.GSTD

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Order.Compact

/-!
# Centering Projections and Bilinear Maximization Reductions

This module formalizes the centering projection matrix
$\Phi = I - \frac{1}{S}\mathbf{1}\mathbf{1}^\top$ and the bilinear maximization reductions from
Section F of `arXiv:2502.09432` (Proposition `app:rs:ortho` and Proposition
`app:rs:projection2matrix`).

## Main definitions

- `centeringMatrix`: the orthogonal centering projection
  $\Phi = I - \frac{1}{S}\mathbf{1}\mathbf{1}^\top$.
- `projPertDirSet`: the projected unit ball $\mathcal{W}_p = \{\Phi k \mid \|k\|_p \le 1\}$.

## Main results

- `pertDirSet_eq_projPertDirSet_two`: Proposition `app:rs:ortho` for $p = 2$
  ($\mathcal{K}_2 = \mathcal{W}_2$).
- `ortho_literal_counterexample_one`, `ortho_literal_counterexample_top`: counterexamples showing
  $\mathcal{K}_p \neq \mathcal{W}_p$ for $p = 1$ and $p = \infty$ on `Fin 3`.
- `bilinear_max_eq_sSup_gstd`: repaired general-$p$ bilinear reduction
  $\max_{(b, k) \in B \times \mathcal{K}_p} k^\top A b = \max_{b \in B} \sigma_q(A b)$.
- `projection2matrix_two`: Proposition `app:rs:projection2matrix` for $p = 2$, together with
  `projection2matrix_literal_counterexample_one` showing the literal $p = 1$ statement fails.
-/

public section

open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2502_09432

section CenteringProjection

variable {S ι : Type*}

/-- The orthogonal centering projection matrix `Φ = I - (1 / S) 1 1ᵀ`. -/
noncomputable def centeringMatrix (S : Type*) [Fintype S] [DecidableEq S] : Matrix S S ℝ :=
  1 - ((Fintype.card S : ℝ)⁻¹) • Matrix.of (fun _ _ : S ↦ (1 : ℝ))

/-- The projected unit ball `W_p = {Φ k | ‖k‖_p ≤ 1}` from Proposition `app:rs:ortho`. -/
noncomputable def projPertDirSet [Fintype S] [DecidableEq S] (p : ℝ≥0∞) : Set (S → ℝ) :=
  (fun k ↦ centeringMatrix S *ᵥ k) '' {k | lpNorm p k ≤ 1}

/-- Coordinate formula for `Φ k`: `(Φ k)(s) = k(s) - (∑ t, k(t)) / |S|`. -/
theorem centeringMatrix_mulVec_apply [Fintype S] [DecidableEq S] (k : S → ℝ) (s : S) :
    (centeringMatrix S *ᵥ k) s = k s - (∑ t : S, k t) / Fintype.card S := by
  unfold centeringMatrix
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.of_apply, one_mul, div_eq_inv_mul]

/-- The centering matrix is symmetric: `Φᵀ = Φ`. -/
theorem centeringMatrix_transpose [Fintype S] [DecidableEq S] :
    (centeringMatrix S)ᵀ = centeringMatrix S := by
  ext i j
  simp only [Matrix.transpose_apply, centeringMatrix, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, eq_comm]

/-- For nonempty `S`, `Φ k` has zero sum: `∑ s, (Φ k)(s) = 0`. -/
theorem sum_centeringMatrix_mulVec [Fintype S] [DecidableEq S] [Nonempty S] (k : S → ℝ) :
    ∑ s : S, (centeringMatrix S *ᵥ k) s = 0 := by
  simp_rw [centeringMatrix_mulVec_apply]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hne : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp
  ring

/-- If `∑ s, k(s) = 0`, then `Φ k = k`. -/
theorem centeringMatrix_mulVec_of_sum_zero [Fintype S] [DecidableEq S] {k : S → ℝ}
    (hk : ∑ s : S, k s = 0) : centeringMatrix S *ᵥ k = k := by
  ext s
  rw [centeringMatrix_mulVec_apply, hk, zero_div, sub_zero]

/-- In `L_2`, the centering projection is non-expansive: `‖Φ k‖_2 ≤ ‖k‖_2`. -/
theorem lpNorm_two_centeringMatrix_le [Fintype S] [DecidableEq S] [Nonempty S] (k : S → ℝ) :
    lpNorm 2 (centeringMatrix S *ᵥ k) ≤ lpNorm 2 k := by
  have hsq : lpNorm 2 (centeringMatrix S *ᵥ k) ^ 2 ≤ lpNorm 2 k ^ 2 := by
    rw [lpNorm_two_sq, lpNorm_two_sq]
    simp_rw [centeringMatrix_mulVec_apply]
    let c : ℝ := (∑ t : S, k t) / Fintype.card S
    have hSne : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hSpos : 0 < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hsum : ∑ s : S, (k s - c) ^ 2 = (∑ s : S, k s ^ 2) - Fintype.card S * c ^ 2 := by
      have hpt : ∀ s : S, (k s - c) ^ 2 = k s ^ 2 - 2 * c * k s + c ^ 2 := fun s ↦ by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hkc : ∑ t : S, k t = Fintype.card S * c := by simp only [c]; field_simp
      rw [hkc]
      ring
    rw [hsum]
    nlinarith [sq_nonneg c]
  have h1 := lpNorm_nonneg 2 (centeringMatrix S *ᵥ k)
  have h2 := lpNorm_nonneg 2 k
  nlinarith

/-- For `L_2`, `σ_2(v) = ‖Φ v‖_2`. -/
theorem gstd_two_eq_lpNorm_centering [Fintype S] [DecidableEq S] [Nonempty S] (v : S → ℝ) :
    gstd 2 v = lpNorm 2 (centeringMatrix S *ᵥ v) := by
  rw [gstd_two, lpNorm_two]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [sq_abs, centeringMatrix_mulVec_apply]

/-- **Proposition `app:rs:ortho` (valid for $p = 2$, `main.tex:1330–1336`):**
For `p = 2` and nonempty `S`, `K_2 = W_2`. -/
theorem pertDirSet_eq_projPertDirSet_two [Fintype S] [DecidableEq S] [Nonempty S] :
    pertDirSet (S := S) 2 = projPertDirSet (S := S) 2 := by
  ext k
  constructor
  · intro hk
    obtain ⟨hkn, hks⟩ := mem_pertDirSet.mp hk
    exact ⟨k, hkn, centeringMatrix_mulVec_of_sum_zero hks⟩
  · rintro ⟨u, hun, rfl⟩
    exact mem_pertDirSet.mpr ⟨le_trans (lpNorm_two_centeringMatrix_le u) hun,
      sum_centeringMatrix_mulVec u⟩

/-- **Counterexample to Proposition `app:rs:ortho` (`main.tex:1330`) for $p = 1$:**
On `S = Fin 3`, `k = ![1, 0, 0]` has `‖k‖_1 = 1` yet `‖Φ k‖_1 = 4 / 3 > 1`, so `K_1 ≠ W_1`. -/
theorem ortho_literal_counterexample_one :
    pertDirSet (S := Fin 3) 1 ≠ projPertDirSet (S := Fin 3) 1 := by
  intro heq
  let k : Fin 3 → ℝ := ![1, 0, 0]
  have hk_norm : lpNorm 1 k ≤ 1 := by
    rw [lpNorm_one]
    simp [k, Fin.sum_univ_three]
  have hmem : centeringMatrix (Fin 3) *ᵥ k ∈ projPertDirSet 1 := ⟨k, hk_norm, rfl⟩
  rw [← heq, mem_pertDirSet] at hmem
  have hnorm_gt : 1 < lpNorm 1 (centeringMatrix (Fin 3) *ᵥ k) := by
    rw [lpNorm_one]
    have hsum : ∑ i : Fin 3, |(centeringMatrix (Fin 3) *ᵥ k) i| = 4 / 3 := by
      simp_rw [centeringMatrix_mulVec_apply]
      simp [k, Fin.sum_univ_three]
      norm_num
    rw [hsum]
    norm_num
  linarith [hmem.1]

/-- **Counterexample to Proposition `app:rs:ortho` (`main.tex:1330`) for $p = \infty$:**
On `S = Fin 3`, `k = ![1, -1, -1]` has `‖k‖_∞ = 1` yet `‖Φ k‖_∞ = 4 / 3 > 1`, so `K_∞ ≠ W_∞`. -/
theorem ortho_literal_counterexample_top :
    pertDirSet (S := Fin 3) ∞ ≠ projPertDirSet (S := Fin 3) ∞ := by
  intro heq
  let k : Fin 3 → ℝ := ![1, -1, -1]
  have hk_norm : lpNorm ∞ k ≤ 1 := by
    rw [lpNorm_top]
    refine ciSup_le fun i ↦ ?_
    fin_cases i <;> simp [k]
  have hmem : centeringMatrix (Fin 3) *ᵥ k ∈ projPertDirSet ∞ := ⟨k, hk_norm, rfl⟩
  rw [← heq, mem_pertDirSet] at hmem
  have h0 : |(centeringMatrix (Fin 3) *ᵥ k) 0| = 4 / 3 := by
    rw [centeringMatrix_mulVec_apply]
    simp [k, Fin.sum_univ_three]
    norm_num
  have hnorm_ge : 4 / 3 ≤ lpNorm ∞ (centeringMatrix (Fin 3) *ᵥ k) := by
    rw [← h0]
    exact abs_le_lpNorm _ 0
  linarith [hmem.1]

/-- **Repaired general-$p$ bilinear reduction (Proposition `app:rs:projection2matrix`,
`main.tex:1347`):** for any Hölder conjugates `p, q ∈ [1, ∞]`, any nonempty compact set
`B ⊆ ℝ^ι`, and any matrix `A : Matrix S ι ℝ`,
`sup_{(b, k) ∈ B × K_p} kᵀ A b = sup_{b ∈ B} σ_q(A b)`. -/
theorem bilinear_max_eq_sSup_gstd [Fintype S] [Nonempty S] [Fintype ι] {p q : ℝ≥0∞}
    (hpq : p.HolderConjugate q) (A : Matrix S ι ℝ) {B : Set (ι → ℝ)}
    (hB_ne : B.Nonempty) (hB_comp : IsCompact B) :
    sSup ((fun bk : (ι → ℝ) × (S → ℝ) ↦ bk.2 ⬝ᵥ (A *ᵥ bk.1)) '' (B ×ˢ pertDirSet p)) =
      sSup ((fun b : ι → ℝ ↦ gstd q (A *ᵥ b)) '' B) := by
  have hp1 : Fact (1 ≤ p) := ⟨one_le_left_of_holderConjugate hpq⟩
  have hq1 : Fact (1 ≤ q) := ⟨one_le_right_of_holderConjugate hpq⟩
  have hcont_Ab : Continuous (fun b : ι → ℝ ↦ A *ᵥ b) := by
    refine continuous_pi fun s ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  have hcont_g : Continuous (fun b : ι → ℝ ↦ gstd q (A *ᵥ b)) :=
    (continuous_gstd q).comp hcont_Ab
  obtain ⟨b₀, hb₀B, hb₀max⟩ := hB_comp.exists_isMaxOn hB_ne hcont_g.continuousOn
  have hR_eq : sSup ((fun b : ι → ℝ ↦ gstd q (A *ᵥ b)) '' B) = gstd q (A *ᵥ b₀) := by
    apply le_antisymm
    · refine csSup_le ⟨gstd q (A *ᵥ b₀), b₀, hb₀B, rfl⟩ ?_
      rintro _ ⟨b, hbB, rfl⟩
      exact hb₀max hbB
    · exact le_csSup ⟨gstd q (A *ᵥ b₀), by
        rintro _ ⟨b, hbB, rfl⟩; exact hb₀max hbB⟩ ⟨b₀, hb₀B, rfl⟩
  rw [hR_eq]
  obtain ⟨k₀, hk₀_mem, hk₀_eq⟩ := gstd_exists_dual_maximizer hpq (A *ᵥ b₀)
  have hbdd_L : BddAbove
      ((fun bk : (ι → ℝ) × (S → ℝ) ↦ bk.2 ⬝ᵥ (A *ᵥ bk.1)) '' (B ×ˢ pertDirSet p)) := by
    refine ⟨gstd q (A *ᵥ b₀), ?_⟩
    rintro _ ⟨⟨b, k⟩, ⟨hbB, hk⟩, rfl⟩
    exact le_trans (dotProduct_le_gstd_of_mem_pertDirSet hpq hk (A *ᵥ b)) (hb₀max hbB)
  apply le_antisymm
  · refine csSup_le ⟨k₀ ⬝ᵥ (A *ᵥ b₀), (b₀, k₀), ⟨hb₀B, hk₀_mem⟩, rfl⟩ ?_
    rintro _ ⟨⟨b, k⟩, ⟨hbB, hk⟩, rfl⟩
    exact le_trans (dotProduct_le_gstd_of_mem_pertDirSet hpq hk (A *ᵥ b)) (hb₀max hbB)
  · rw [← hk₀_eq]
    exact le_csSup hbdd_L ⟨(b₀, k₀), ⟨hb₀B, hk₀_mem⟩, rfl⟩

/-- **Proposition `app:rs:projection2matrix` (valid for $p = 2$, `main.tex:1347–1352`):**
For `p = 2`, nonempty `S`, and nonempty compact `B`,
`max_{(b, k) ∈ B × K_2} kᵀ A b = max_{b ∈ B, ‖k‖_2 = 1} kᵀ Φ A b = max_{b ∈ B} ‖Φ A b‖_2`. -/
theorem projection2matrix_two [Fintype S] [DecidableEq S] [Nonempty S] [Fintype ι]
    (A : Matrix S ι ℝ) {B : Set (ι → ℝ)} (hB_ne : B.Nonempty) (hB_comp : IsCompact B) :
    sSup ((fun bk : (ι → ℝ) × (S → ℝ) ↦ bk.2 ⬝ᵥ (A *ᵥ bk.1)) '' (B ×ˢ pertDirSet 2)) =
      sSup ((fun bk : (ι → ℝ) × (S → ℝ) ↦ bk.2 ⬝ᵥ (centeringMatrix S *ᵥ (A *ᵥ bk.1))) ''
        (B ×ˢ {k | lpNorm 2 k = 1})) ∧
    sSup ((fun bk : (ι → ℝ) × (S → ℝ) ↦ bk.2 ⬝ᵥ (A *ᵥ bk.1)) '' (B ×ˢ pertDirSet 2)) =
      sSup ((fun b : ι → ℝ ↦ lpNorm 2 (centeringMatrix S *ᵥ (A *ᵥ b))) '' B) := by
  have h2 : (2 : ℝ≥0∞).HolderConjugate 2 := by
    rw [ENNReal.holderConjugate_iff, ← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  have hmain := bilinear_max_eq_sSup_gstd h2 A hB_ne hB_comp
  have hnorm_eq : (fun b : ι → ℝ ↦ gstd 2 (A *ᵥ b)) =
      (fun b : ι → ℝ ↦ lpNorm 2 (centeringMatrix S *ᵥ (A *ᵥ b))) := by
    ext b; exact gstd_two_eq_lpNorm_centering (A *ᵥ b)
  rw [hnorm_eq] at hmain
  refine ⟨?_, hmain⟩
  rw [hmain]
  have hcont_PhiAb : Continuous (fun b : ι → ℝ ↦ lpNorm 2 (centeringMatrix S *ᵥ (A *ᵥ b))) := by
    have h1 : Continuous (fun v : S → ℝ ↦ centeringMatrix S *ᵥ v) :=
      continuous_pi fun s ↦ by simp only [Matrix.mulVec, dotProduct]; fun_prop
    have h2 : Continuous (fun b : ι → ℝ ↦ A *ᵥ b) :=
      continuous_pi fun s ↦ by simp only [Matrix.mulVec, dotProduct]; fun_prop
    exact (continuous_lpNorm 2).comp (h1.comp h2)
  obtain ⟨b₀, hb₀B, hb₀max⟩ := hB_comp.exists_isMaxOn hB_ne hcont_PhiAb.continuousOn
  have hR_eq : sSup ((fun b : ι → ℝ ↦ lpNorm 2 (centeringMatrix S *ᵥ (A *ᵥ b))) '' B) =
      lpNorm 2 (centeringMatrix S *ᵥ (A *ᵥ b₀)) := by
    apply le_antisymm
    · refine csSup_le ⟨_, b₀, hb₀B, rfl⟩ ?_
      rintro _ ⟨b, hbB, rfl⟩; exact hb₀max hbB
    · exact le_csSup ⟨_, by rintro _ ⟨b, hbB, rfl⟩; exact hb₀max hbB⟩ ⟨b₀, hb₀B, rfl⟩
  rw [hR_eq]
  have hunit_ex : ∃ k : S → ℝ, lpNorm 2 k = 1 ∧
      k ⬝ᵥ (centeringMatrix S *ᵥ (A *ᵥ b₀)) = lpNorm 2 (centeringMatrix S *ᵥ (A *ᵥ b₀)) := by
    let w := centeringMatrix S *ᵥ (A *ᵥ b₀)
    by_cases hw : lpNorm 2 w = 0
    · let s₀ : S := Classical.arbitrary S
      refine ⟨Pi.single s₀ 1, ?_, ?_⟩
      · rw [lpNorm_two]
        have hsq : ∑ i : S, |(Pi.single s₀ (1 : ℝ) : S → ℝ) i| ^ 2 = 1 := by
          simp [Pi.single_apply]
        rw [hsq, Real.sqrt_one]
      · have hw0 : w = 0 := lpNorm_eq_zero_iff.mp hw
        change Pi.single s₀ (1 : ℝ) ⬝ᵥ w = lpNorm 2 w
        rw [hw, hw0, dotProduct_zero]
    · have hw_pos : 0 < lpNorm 2 w := lt_of_le_of_ne (lpNorm_nonneg 2 w) (Ne.symm hw)
      refine ⟨(lpNorm 2 w)⁻¹ • w, ?_, ?_⟩
      · rw [lpNorm_smul, abs_inv, abs_of_pos hw_pos, inv_mul_cancel₀ (ne_of_gt hw_pos)]
      · change ((lpNorm 2 w)⁻¹ • w) ⬝ᵥ w = lpNorm 2 w
        simp only [dotProduct, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
        have hsq : ∑ s : S, w s * w s = lpNorm 2 w ^ 2 := by
          rw [lpNorm_two_sq]; refine Finset.sum_congr rfl fun s _ ↦ by ring
        rw [hsq, sq, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hw_pos), one_mul]
  obtain ⟨k₀, hk₀_unit, hk₀_eq⟩ := hunit_ex
  have hbdd : BddAbove ((fun bk : (ι → ℝ) × (S → ℝ) ↦
      bk.2 ⬝ᵥ (centeringMatrix S *ᵥ (A *ᵥ bk.1))) '' (B ×ˢ {k | lpNorm 2 k = 1})) := by
    refine ⟨lpNorm 2 (centeringMatrix S *ᵥ (A *ᵥ b₀)), ?_⟩
    rintro _ ⟨⟨b, k⟩, ⟨hbB, hk⟩, rfl⟩
    calc k ⬝ᵥ (centeringMatrix S *ᵥ (A *ᵥ b))
        ≤ lpNorm 2 k * lpNorm 2 (centeringMatrix S *ᵥ (A *ᵥ b)) :=
          dotProduct_le_lpNorm_mul h2 _ _
      _ = lpNorm 2 (centeringMatrix S *ᵥ (A *ᵥ b)) := by rw [hk, one_mul]
      _ ≤ lpNorm 2 (centeringMatrix S *ᵥ (A *ᵥ b₀)) := hb₀max hbB
  apply le_antisymm
  · rw [← hk₀_eq]
    exact le_csSup hbdd ⟨(b₀, k₀), ⟨hb₀B, hk₀_unit⟩, rfl⟩
  · refine csSup_le ⟨_, (b₀, k₀), ⟨hb₀B, hk₀_unit⟩, rfl⟩ ?_
    rintro _ ⟨⟨b, k⟩, ⟨hbB, hk⟩, rfl⟩
    calc k ⬝ᵥ (centeringMatrix S *ᵥ (A *ᵥ b))
        ≤ lpNorm 2 k * lpNorm 2 (centeringMatrix S *ᵥ (A *ᵥ b)) :=
          dotProduct_le_lpNorm_mul h2 _ _
      _ = lpNorm 2 (centeringMatrix S *ᵥ (A *ᵥ b)) := by rw [hk, one_mul]
      _ ≤ lpNorm 2 (centeringMatrix S *ᵥ (A *ᵥ b₀)) := hb₀max hbB

/-- **Counterexample to Proposition `app:rs:projection2matrix` (`main.tex:1347`) for $p = 1$:**
On `S = Fin 3`, `ι = Fin 1`, `A` with column `(1, 0, 0)ᵀ`, and `B = {b : Fin 1 → ℝ | ‖b‖_1 ≤ 1}`,
`max_{k ∈ K_1, b ∈ B} kᵀ A b = σ_∞(1, 0, 0) = 1 / 2`, whereas
`max_{‖k‖_1 = 1, b ∈ B} kᵀ Φ A b = ‖(2/3, -1/3, -1/3)‖_∞ = 2 / 3 ≠ 1 / 2`. -/
theorem projection2matrix_literal_counterexample_one :
    let A : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let B : Set (Fin 1 → ℝ) := {b | lpNorm 1 b ≤ 1}
    sSup ((fun bk : (Fin 1 → ℝ) × (Fin 3 → ℝ) ↦ bk.2 ⬝ᵥ (A *ᵥ bk.1)) '' (B ×ˢ pertDirSet 1)) =
      1 / 2 ∧
    sSup ((fun bk : (Fin 1 → ℝ) × (Fin 3 → ℝ) ↦ bk.2 ⬝ᵥ (centeringMatrix (Fin 3) *ᵥ (A *ᵥ bk.1))) ''
      (B ×ˢ {k | lpNorm 1 k = 1})) = 2 / 3 := by
  intro A B
  have hB_eq : ∀ b : Fin 1 → ℝ, b ∈ B ↔ |b 0| ≤ 1 := by
    intro b; simp [B, lpNorm_one]
  have hAb : ∀ b : Fin 1 → ℝ, A *ᵥ b = ![b 0, 0, 0] := by
    intro b
    ext i
    fin_cases i <;> simp [A, Matrix.mulVec, dotProduct]
  constructor
  · have hupper1 : ∀ b ∈ B, ∀ k ∈ pertDirSet (S := Fin 3) 1, k ⬝ᵥ (A *ᵥ b) ≤ 1 / 2 := by
      intro b hb k hk
      obtain ⟨hk1, hks⟩ := mem_pertDirSet.mp hk
      rw [hAb b]
      have hval : k ⬝ᵥ ![b 0, 0, 0] = k 0 * b 0 := by simp [dotProduct, Fin.sum_univ_three]
      rw [hval]
      have hk0 : |k 0| ≤ 1 / 2 := by
        rw [lpNorm_one, Fin.sum_univ_three] at hk1
        rw [Fin.sum_univ_three] at hks
        have htri : |k 0| ≤ |k 1| + |k 2| := by
          have : k 0 = -(k 1 + k 2) := by linarith
          rw [this, abs_neg]
          exact abs_add_le _ _
        linarith
      have hb0 : |b 0| ≤ 1 := (hB_eq b).mp hb
      calc k 0 * b 0 ≤ |k 0 * b 0| := le_abs_self _
        _ = |k 0| * |b 0| := abs_mul _ _
        _ ≤ (1 / 2) * 1 := mul_le_mul hk0 hb0 (abs_nonneg _) (by norm_num)
        _ = 1 / 2 := mul_one _
    have hbdd : BddAbove ((fun bk : (Fin 1 → ℝ) × (Fin 3 → ℝ) ↦ bk.2 ⬝ᵥ (A *ᵥ bk.1)) ''
        (B ×ˢ pertDirSet 1)) := by
      refine ⟨1 / 2, ?_⟩
      rintro _ ⟨⟨b, k⟩, ⟨hb, hk⟩, rfl⟩
      exact hupper1 b hb k hk
    let b₁ : Fin 1 → ℝ := fun _ ↦ 1
    let k₁ : Fin 3 → ℝ := ![1 / 2, -(1 / 2), 0]
    have hb₁ : b₁ ∈ B := (hB_eq b₁).mpr (by simp [b₁])
    have hk₁ : k₁ ∈ pertDirSet 1 := mem_pertDirSet.mpr ⟨by
      rw [lpNorm_one, Fin.sum_univ_three]; simp [k₁]; norm_num, by
      rw [Fin.sum_univ_three]; simp [k₁]⟩
    have hval₁ : k₁ ⬝ᵥ (A *ᵥ b₁) = 1 / 2 := by
      rw [hAb b₁]; simp [dotProduct, k₁, b₁, Fin.sum_univ_three]
    apply le_antisymm
    · refine csSup_le ⟨1 / 2, (b₁, k₁), ⟨hb₁, hk₁⟩, hval₁⟩ ?_
      rintro _ ⟨⟨b, k⟩, ⟨hb, hk⟩, rfl⟩
      exact hupper1 b hb k hk
    · rw [← hval₁]
      exact le_csSup hbdd ⟨(b₁, k₁), ⟨hb₁, hk₁⟩, rfl⟩
  · have hPhiAb : ∀ b : Fin 1 → ℝ,
        centeringMatrix (Fin 3) *ᵥ (A *ᵥ b) = ![(2 / 3 : ℝ) * b 0, -(1 / 3 : ℝ) * b 0,
          -(1 / 3 : ℝ) * b 0] := by
      intro b
      rw [hAb b]
      ext i
      rw [centeringMatrix_mulVec_apply]
      fin_cases i <;> simp [Fin.sum_univ_three] <;> ring
    have hupper : ∀ b ∈ B, ∀ k : Fin 3 → ℝ, lpNorm 1 k = 1 →
        k ⬝ᵥ (centeringMatrix (Fin 3) *ᵥ (A *ᵥ b)) ≤ 2 / 3 := by
      intro b hb k hk1
      rw [hPhiAb b]
      have hb0 : |b 0| ≤ 1 := (hB_eq b).mp hb
      rw [lpNorm_one, Fin.sum_univ_three] at hk1
      have hdot : k ⬝ᵥ ![(2 / 3 : ℝ) * b 0, -(1 / 3 : ℝ) * b 0, -(1 / 3 : ℝ) * b 0] =
          k 0 * ((2 / 3 : ℝ) * b 0) + k 1 * (-(1 / 3 : ℝ) * b 0) + k 2 * (-(1 / 3 : ℝ) * b 0) := by
        simp [dotProduct, Fin.sum_univ_three]
      rw [hdot]
      have h0 : k 0 * ((2 / 3 : ℝ) * b 0) ≤ (2 / 3 : ℝ) * |k 0| := by
        calc k 0 * ((2 / 3 : ℝ) * b 0) ≤ |k 0 * ((2 / 3 : ℝ) * b 0)| := le_abs_self _
          _ = |k 0| * ((2 / 3 : ℝ) * |b 0|) := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
          _ ≤ |k 0| * ((2 / 3 : ℝ) * 1) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb0 (by norm_num)) (abs_nonneg _)
          _ = (2 / 3 : ℝ) * |k 0| := by ring
      have h1 : k 1 * (-(1 / 3 : ℝ) * b 0) ≤ (2 / 3 : ℝ) * |k 1| := by
        calc k 1 * (-(1 / 3 : ℝ) * b 0) ≤ |k 1 * (-(1 / 3 : ℝ) * b 0)| := le_abs_self _
          _ = |k 1| * ((1 / 3 : ℝ) * |b 0|) := by
              rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
          _ ≤ |k 1| * ((2 / 3 : ℝ) * 1) := by
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              nlinarith [abs_nonneg (b 0)]
          _ = (2 / 3 : ℝ) * |k 1| := by ring
      have h2 : k 2 * (-(1 / 3 : ℝ) * b 0) ≤ (2 / 3 : ℝ) * |k 2| := by
        calc k 2 * (-(1 / 3 : ℝ) * b 0) ≤ |k 2 * (-(1 / 3 : ℝ) * b 0)| := le_abs_self _
          _ = |k 2| * ((1 / 3 : ℝ) * |b 0|) := by
              rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
          _ ≤ |k 2| * ((2 / 3 : ℝ) * 1) := by
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              nlinarith [abs_nonneg (b 0)]
          _ = (2 / 3 : ℝ) * |k 2| := by ring
      linarith
    let b₁ : Fin 1 → ℝ := fun _ ↦ 1
    let k₁ : Fin 3 → ℝ := ![1, 0, 0]
    have hb₁ : b₁ ∈ B := (hB_eq b₁).mpr (by simp [b₁])
    have hk₁ : lpNorm 1 k₁ = 1 := by
      rw [lpNorm_one, Fin.sum_univ_three]; simp [k₁]
    have hval₁ : k₁ ⬝ᵥ (centeringMatrix (Fin 3) *ᵥ (A *ᵥ b₁)) = 2 / 3 := by
      rw [hPhiAb b₁]; simp [dotProduct, k₁, b₁, Fin.sum_univ_three]
    have hbdd : BddAbove ((fun bk : (Fin 1 → ℝ) × (Fin 3 → ℝ) ↦
        bk.2 ⬝ᵥ (centeringMatrix (Fin 3) *ᵥ (A *ᵥ bk.1))) '' (B ×ˢ {k | lpNorm 1 k = 1})) := by
      refine ⟨2 / 3, ?_⟩
      rintro _ ⟨⟨b, k⟩, ⟨hb, hk⟩, rfl⟩
      exact hupper b hb k hk
    apply le_antisymm
    · refine csSup_le ⟨2 / 3, (b₁, k₁), ⟨hb₁, hk₁⟩, hval₁⟩ ?_
      rintro _ ⟨⟨b, k⟩, ⟨hb, hk⟩, rfl⟩
      exact hupper b hb k hk
    · rw [← hval₁]
      exact le_csSup hbdd ⟨(b₁, k₁), ⟨hb₁, hk₁⟩, rfl⟩

end CenteringProjection

end Papers.arxiv_2502_09432
