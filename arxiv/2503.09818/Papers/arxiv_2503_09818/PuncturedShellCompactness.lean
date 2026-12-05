module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Negar Mohammadnejad, "Positive singular
   solutions of a certain elliptic PDE", arXiv:2503.09818, https://arxiv.org/abs/2503.09818,
   DOI: https://doi.org/10.1016/j.jmaa.2025.130033. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09818.ShellCompactness

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Punctured Ball and Full-Space Shell Compactness Extraction (`B_1 \ {0}` and `ℝ^N \ {0}`)

This module specializes the local `C^{1, 1/2}` shell regularity, Arzelà–Ascoli compactness, and
diagonal extraction of `Papers/arxiv_2503_09818/ShellCompactness.lean` to the two blow-up domains
of Theorem 2.5 in `main.tex`:

- `Papers.arxiv_2503_09818.exists_subseq_tendsto_puncturedBall_shell`: Case 1 compactness on
  `puncturedBall N 1` and `puncturedClosedBall N 1`, including uniform convergence up to
  `Metric.sphere 0 1` on outer shells `puncturedClosedBall N 1 ∩ {x | r ≤ ‖x‖}` (`0 < r < 1`).
- `Papers.arxiv_2503_09818.exists_subseq_tendsto_puncturedUniv_shell`: Case 2 compactness on
  `ℝ^N \ {0}` (`{0}ᶜ`) from expanding balls `puncturedBall N (R_seq m)` with `R_seq m → ∞`.

## Source correspondence

Supports Case 1 and Case 2 compactness extraction in Theorem 2.5 of
`main.tex`.

## Formalization Notes

None.
-/

public section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient RealInnerProductSpace

namespace Papers.arxiv_2503_09818

/-- **Case 1 shell `C¹_loc` compactness on `puncturedBall N 1` and `puncturedClosedBall N 1`.**
Let `1 ≤ N`, `p : ℝ`, and suppose `φ_seq, g_seq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ` satisfy
`solvesNegLaplacianOn (puncturedBallOpens N 1) (φ_seq m) (g_seq m)`,
`ContinuousOn (φ_seq m) (puncturedClosedBall N 1)`, `φ_seq m = 0` on `Metric.sphere 0 1`,
weighted `C¹` norm bound
`‖x‖ ^ sigmaParam p * |φ_seq m x| + ‖x‖ ^ (sigmaParam p + 1) * ‖∇ (φ_seq m) x‖ ≤ C_X`
on `puncturedBall N 1`, and
`∀ r ∈ Ioo 0 1, ∃ G_r ≥ 0, ∀ m, ∀ x ∈ puncturedBall N 1, r ≤ ‖x‖ → |g_seq m x| ≤ G_r`.
Then there exist a strictly monotone subsequence `ψ : ℕ → ℕ` and a limit
`φ : EuclideanSpace ℝ (Fin N) → ℝ` such that `ContDiffOn ℝ 1 φ (puncturedBall N 1)`,
`ContinuousOn φ (puncturedClosedBall N 1)`, `∀ x ∈ Metric.sphere 0 1, φ x = 0`,
`TendstoUniformlyOn (fun k ↦ φ_seq (ψ k)) φ atTop K` and
`TendstoUniformlyOn (fun k ↦ ∇ (φ_seq (ψ k))) (∇ φ) atTop K` for every compact
`K ⊆ puncturedBall N 1`, and `TendstoUniformlyOn (fun k ↦ φ_seq (ψ k)) φ atTop
(puncturedClosedBall N 1 ∩ {x | r ≤ ‖x‖})` for every `0 < r < 1`. -/
theorem exists_subseq_tendsto_puncturedBall_shell {N : ℕ} (hN : 1 ≤ N) (p : ℝ)
    {φ_seq g_seq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hsol : ∀ m, solvesNegLaplacianOn (puncturedBallOpens N 1) (φ_seq m) (g_seq m))
    (hcont : ∀ m, ContinuousOn (φ_seq m) (puncturedClosedBall N 1))
    (hbdry : ∀ m, ∀ x ∈ Metric.sphere 0 1, φ_seq m x = 0)
    {C_X : ℝ} (hCX : 0 ≤ C_X)
    (hX_bdd : ∀ m, ∀ x ∈ puncturedBall N 1,
      ‖x‖ ^ sigmaParam p * |φ_seq m x| +
        ‖x‖ ^ (sigmaParam p + 1) * ‖∇ (φ_seq m) x‖ ≤ C_X)
    (hg_bdd : ∀ r ∈ Ioo (0 : ℝ) 1, ∃ G_r ≥ 0,
      ∀ m, ∀ x ∈ puncturedBall N 1, r ≤ ‖x‖ → |g_seq m x| ≤ G_r) :
    ∃ (φ : EuclideanSpace ℝ (Fin N) → ℝ) (ψ : ℕ → ℕ),
      StrictMono ψ ∧
      ContDiffOn ℝ 1 φ (puncturedBall N 1) ∧
      ContinuousOn φ (puncturedClosedBall N 1) ∧
      (∀ x ∈ Metric.sphere 0 1, φ x = 0) ∧
      (∀ K ⊆ puncturedBall N 1, IsCompact K →
        TendstoUniformlyOn (fun k ↦ φ_seq (ψ k)) φ atTop K ∧
        TendstoUniformlyOn (fun k ↦ ∇ (φ_seq (ψ k))) (∇ φ) atTop K) ∧
      (∀ r ∈ Ioo (0 : ℝ) 1,
        TendstoUniformlyOn (fun k ↦ φ_seq (ψ k)) φ atTop
          (puncturedClosedBall N 1 ∩ {x | r ≤ ‖x‖})) := by
  let r_k : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 4)
  let R_k : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 4)
  have hrk_pos : ∀ k, 0 < r_k k := fun k ↦ by dsimp only [r_k]; positivity
  have hrk_lt_Rk : ∀ k, r_k k < R_k k := fun k ↦ by
    dsimp only [r_k, R_k]
    have h4 : (4 : ℝ) ≤ (k : ℝ) + 4 := by linarith
    have hlt : 1 / ((k : ℝ) + 4) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
    linarith
  have hRk_lt1 : ∀ k, R_k k < 1 := fun k ↦ sub_lt_self 1 (hrk_pos k)
  let K_set : ℕ → Set (EuclideanSpace ℝ (Fin N)) :=
    fun k ↦ {x | r_k k ≤ ‖x‖ ∧ ‖x‖ ≤ R_k k}
  have hK_sub_pb : ∀ k, K_set k ⊆ puncturedBall N 1 := fun k x hx ↦
    mem_puncturedBall_iff.mpr ⟨hx.2.trans_lt (hRk_lt1 k),
      norm_ne_zero_iff.mp (by linarith [hrk_pos k, hx.1])⟩
  have hstep : ∀ k (φ_prev : ℕ → ℕ), StrictMono φ_prev →
      ∃ (u_k : EuclideanSpace ℝ (Fin N) → ℝ)
        (V_k : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
        (ψ : ℕ → ℕ), StrictMono ψ ∧
        TendstoUniformlyOn (fun j ↦ φ_seq (φ_prev (ψ j))) u_k atTop (K_set k) ∧
        TendstoUniformlyOn (fun j ↦ ∇ (φ_seq (φ_prev (ψ j)))) V_k atTop (K_set k) := by
    intro k φ_prev _
    let r_half : ℝ := r_k k / 2
    have hr_half_pos : 0 < r_half := half_pos (hrk_pos k)
    have hr_half_lt1 : r_half < 1 := by dsimp only [r_half]; linarith [hrk_lt_Rk k, hRk_lt1 k]
    obtain ⟨G_k, hGk_nonneg, hGk⟩ := hg_bdd r_half ⟨hr_half_pos, hr_half_lt1⟩
    let U_k : Set (EuclideanSpace ℝ (Fin N)) := puncturedBall N 1 ∩ {x | r_half < ‖x‖}
    have hUk_open : IsOpen U_k :=
      (isOpen_puncturedBall N 1).inter (isOpen_lt continuous_const continuous_norm)
    have hKU : K_set k ⊆ U_k := fun x hx ↦ by
      refine ⟨hK_sub_pb k hx, ?_⟩
      change r_k k / 2 < ‖x‖
      have h1 : r_k k ≤ ‖x‖ := hx.1
      have h0 : 0 < r_k k := hrk_pos k
      linarith
    have hsol_k : ∀ j, solvesNegLaplacianOn ⟨U_k, hUk_open⟩
        (φ_seq (φ_prev j)) (g_seq (φ_prev j)) := fun j ↦
      solvesNegLaplacianOn_mono (hsol (φ_prev j)) fun _ hx ↦
        mem_puncturedBallOpens_iff.mpr (mem_puncturedBall_iff.mp hx.1)
    let M_k : ℝ := max G_k
      (C_X * (max (r_half ^ (-sigmaParam p)) 1 + max (r_half ^ (-(sigmaParam p + 1))) 1))
    have hMk_nonneg : 0 ≤ M_k := le_max_of_le_left hGk_nonneg
    have hbdd_k : ∀ j, ∀ x ∈ U_k,
        |φ_seq (φ_prev j) x| ≤ M_k ∧ ‖∇ (φ_seq (φ_prev j)) x‖ ≤ M_k ∧
          |g_seq (φ_prev j) x| ≤ M_k := by
      intro j x ⟨hx_pb, hx_gt⟩
      have hx1 : ‖x‖ ≤ 1 := (mem_puncturedBall_iff.mp hx_pb).1.le
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr (mem_puncturedBall_iff.mp hx_pb).2
      have hxb := hX_bdd (φ_prev j) x hx_pb
      have hw0 : 0 ≤ ‖x‖ ^ sigmaParam p * |φ_seq (φ_prev j) x| :=
        mul_nonneg (Real.rpow_nonneg hx_pos.le _) (abs_nonneg _)
      have hw1 : 0 ≤ ‖x‖ ^ (sigmaParam p + 1) * ‖∇ (φ_seq (φ_prev j)) x‖ :=
        mul_nonneg (Real.rpow_nonneg hx_pos.le _) (norm_nonneg _)
      have hval_le : |φ_seq (φ_prev j) x| ≤ C_X * max (r_half ^ (-sigmaParam p)) 1 := by
        have h1 : |φ_seq (φ_prev j) x| ≤ C_X * ‖x‖ ^ (-sigmaParam p) := by
          rw [Real.rpow_neg hx_pos.le, ← div_eq_mul_inv,
            le_div_iff₀ (Real.rpow_pos_of_pos hx_pos _), mul_comm]
          linarith
        have h2 : ‖x‖ ^ (-sigmaParam p) ≤ max (r_half ^ (-sigmaParam p)) 1 := by
          simpa using rpow_le_max_one_of_Icc hr_half_pos (le_of_lt hx_gt) hx1 (α := -sigmaParam p)
        exact h1.trans (mul_le_mul_of_nonneg_left h2 hCX)
      have hgrad_le : ‖∇ (φ_seq (φ_prev j)) x‖ ≤
          C_X * max (r_half ^ (-(sigmaParam p + 1))) 1 := by
        have h1 : ‖∇ (φ_seq (φ_prev j)) x‖ ≤ C_X * ‖x‖ ^ (-(sigmaParam p + 1)) := by
          rw [Real.rpow_neg hx_pos.le, ← div_eq_mul_inv,
            le_div_iff₀ (Real.rpow_pos_of_pos hx_pos _), mul_comm]
          linarith
        have h2 : ‖x‖ ^ (-(sigmaParam p + 1)) ≤ max (r_half ^ (-(sigmaParam p + 1))) 1 := by
          simpa using
            rpow_le_max_one_of_Icc hr_half_pos (le_of_lt hx_gt) hx1 (α := -(sigmaParam p + 1))
        exact h1.trans (mul_le_mul_of_nonneg_left h2 hCX)
      have hg_le : |g_seq (φ_prev j) x| ≤ M_k :=
        (hGk (φ_prev j) x hx_pb hx_gt.le).trans (le_max_left _ _)
      have ha1 : 0 ≤ max (r_half ^ (-sigmaParam p)) 1 := le_max_of_le_right zero_le_one
      have ha2 : 0 ≤ max (r_half ^ (-(sigmaParam p + 1))) 1 := le_max_of_le_right zero_le_one
      refine ⟨hval_le.trans (le_trans (by nlinarith) (le_max_right _ _)),
        hgrad_le.trans (le_trans (by nlinarith) (le_max_right _ _)), hg_le⟩
    exact shell_holder_and_c0_on_compact hN puncturedBall_shell_compact
      hUk_open hKU hsol_k hMk_nonneg hbdd_k
  obtain ⟨φ_diag, V_diag, ψ_diag, hψ_diag, h_unif⟩ :=
    exists_diagonal_subseq_of_exhaustion K_set hstep
  classical
  let φ : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun x ↦ if x ∈ puncturedBall N 1 then φ_diag x else 0
  have hφ_eq_diag : Set.EqOn φ φ_diag (puncturedBall N 1) := fun x hx ↦ by
    dsimp only [φ]; split_ifs; rfl
  have h_unif_φ : ∀ k, TendstoUniformlyOn (fun j ↦ φ_seq (ψ_diag j)) φ atTop (K_set k) ∧
      TendstoUniformlyOn (fun j ↦ ∇ (φ_seq (ψ_diag j))) V_diag atTop (K_set k) := fun k ↦
    ⟨(h_unif k).1.congr_right fun x hx ↦ (hφ_eq_diag (hK_sub_pb k hx)).symm, (h_unif k).2⟩
  have hK_cov_pb : ∀ K ⊆ puncturedBall N 1, IsCompact K → ∃ k, K ⊆ K_set k := by
    intro K hK_sub hK_cpt
    by_cases hKe : K = ∅
    · subst hKe; exact ⟨0, empty_subset _⟩
    · have hKne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hKe
      obtain ⟨x_min, hx_min_K, hx_min⟩ :=
        hK_cpt.exists_isMinOn hKne continuous_norm.continuousOn
      obtain ⟨x_max, hx_max_K, hx_max⟩ :=
        hK_cpt.exists_isMaxOn hKne continuous_norm.continuousOn
      have hmin_pos : 0 < ‖x_min‖ := norm_pos_iff.mpr (mem_puncturedBall_iff.mp (hK_sub hx_min_K)).2
      have hmax_lt1 : ‖x_max‖ < 1 := (mem_puncturedBall_iff.mp (hK_sub hx_max_K)).1
      let δ : ℝ := min ‖x_min‖ (1 - ‖x_max‖)
      have hδ : 0 < δ := lt_min hmin_pos (sub_pos.mpr hmax_lt1)
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
      have hk4 : 1 / ((k : ℝ) + 4) < δ := by
        have h1 : 1 / ((k : ℝ) + 4) ≤ 1 / ((k : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        exact h1.trans_lt hk
      refine ⟨k, fun x hxK ↦ ⟨?_, ?_⟩⟩
      · have h1 : r_k k < ‖x_min‖ := hk4.trans_le (min_le_left _ _)
        exact h1.le.trans (hx_min hxK)
      · have h2 : ‖x_max‖ < R_k k := by
          dsimp only [R_k]
          linarith [hk4.trans_le (min_le_right ‖x_min‖ (1 - ‖x_max‖))]
        exact (hx_max hxK).trans h2.le
  have hK_unif : ∀ K ⊆ puncturedBall N 1, IsCompact K →
      TendstoUniformlyOn (fun j ↦ φ_seq (ψ_diag j)) φ atTop K ∧
      TendstoUniformlyOn (fun j ↦ ∇ (φ_seq (ψ_diag j))) V_diag atTop K := fun K hK_sub hK_cpt ↦ by
    obtain ⟨k, hk⟩ := hK_cov_pb K hK_sub hK_cpt
    exact ⟨(h_unif_φ k).1.mono hk, (h_unif_φ k).2.mono hk⟩
  have hV_cont : ContinuousOn V_diag (puncturedBall N 1) := by
    intro x hx
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp (isOpen_puncturedBall N 1) x hx
    have hcl_sub : Metric.closedBall x (ρ / 2) ⊆ puncturedBall N 1 :=
      (Metric.closedBall_subset_ball (half_lt_self hρ)).trans hball
    have hV_ball := ((hK_unif (Metric.closedBall x (ρ / 2)) hcl_sub
      (isCompact_closedBall _ _)).2).continuousOn (Frequently.of_forall fun j ↦ by
        have hsol_j := (solvesNegLaplacianOn_def (puncturedBallOpens N 1)
          (φ_seq (ψ_diag j)) (g_seq (ψ_diag j))).mp (hsol (ψ_diag j))
        exact ((toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp_continuousOn
          (hsol_j.1.continuousOn_fderiv_of_isOpen (puncturedBallOpens N 1).isOpen
            le_rfl)).mono (by rw [coe_puncturedBallOpens]; exact hcl_sub))
    exact (hV_ball x (Metric.mem_closedBall_self (half_pos hρ).le)).mono_of_mem_nhdsWithin
      (nhdsWithin_le_nhds (Metric.closedBall_mem_nhds x (half_pos hρ)))
  obtain ⟨hφ_c1, hφ_grad⟩ := c1_of_tendstoUniformlyOn_ball (isOpen_puncturedBall N 1)
    (fun j ↦ by
      rw [← coe_puncturedBallOpens N 1]
      exact ((solvesNegLaplacianOn_def (puncturedBallOpens N 1)
        (φ_seq (ψ_diag j)) (g_seq (ψ_diag j))).mp (hsol (ψ_diag j))).1) hV_cont
    (fun K hK_sub hK_cpt ↦ (hK_unif K hK_sub hK_cpt).1)
    (fun K hK_sub hK_cpt ↦ (hK_unif K hK_sub hK_cpt).2)
  have hK_grad_unif : ∀ K ⊆ puncturedBall N 1, IsCompact K →
      TendstoUniformlyOn (fun k ↦ φ_seq (ψ_diag k)) φ atTop K ∧
      TendstoUniformlyOn (fun k ↦ ∇ (φ_seq (ψ_diag k))) (∇ φ) atTop K := fun K hK_sub hK_cpt ↦
    ⟨(hK_unif K hK_sub hK_cpt).1,
      (hK_unif K hK_sub hK_cpt).2.congr_right fun x hx ↦ (hφ_grad x (hK_sub hx)).symm⟩
  have hφ_bdry_zero : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin N)) 1, φ x = 0 := fun x hx ↦ by
    dsimp only [φ]
    split_ifs with hm
    · exact False.elim ((mem_puncturedBall_iff.mp hm).1.ne (by simpa using hx))
    · rfl
  have hbdry_unif : ∀ r ∈ Ioo (0 : ℝ) 1,
      TendstoUniformlyOn (fun k ↦ φ_seq (ψ_diag k)) φ atTop
        (puncturedClosedBall N 1 ∩ {x | r ≤ ‖x‖}) := by
    intro r ⟨hr0, hr1⟩
    let r2 : ℝ := r / 2
    have hr2_pos : 0 < r2 := half_pos hr0
    let M_r : ℝ := C_X * max (r2 ^ (-(sigmaParam p + 1))) 1
    have hMr_nonneg : 0 ≤ M_r := mul_nonneg hCX (le_max_of_le_right zero_le_one)
    have hgrad_shell : ∀ m, ∀ x ∈ puncturedBall N 1, r2 ≤ ‖x‖ →
        ‖∇ (φ_seq m) x‖ ≤ M_r := fun m x hx hrx ↦ by
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr (mem_puncturedBall_iff.mp hx).2
      have hx1 : ‖x‖ ≤ 1 := (mem_puncturedBall_iff.mp hx).1.le
      have hxb := hX_bdd m x hx
      have hw0 : 0 ≤ ‖x‖ ^ sigmaParam p * |φ_seq m x| :=
        mul_nonneg (Real.rpow_nonneg hx_pos.le _) (abs_nonneg _)
      have h1 : ‖∇ (φ_seq m) x‖ ≤ C_X * ‖x‖ ^ (-(sigmaParam p + 1)) := by
        rw [Real.rpow_neg hx_pos.le, ← div_eq_mul_inv,
          le_div_iff₀ (Real.rpow_pos_of_pos hx_pos _), mul_comm]
        linarith
      have h2 : ‖x‖ ^ (-(sigmaParam p + 1)) ≤ max (r2 ^ (-(sigmaParam p + 1))) 1 := by
        simpa using rpow_le_max_one_of_Icc hr2_pos hrx hx1 (α := -(sigmaParam p + 1))
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hCX)
    have h_shell_bnd : ∀ m, ∀ x ∈ puncturedClosedBall N 1, r ≤ ‖x‖ →
        |φ_seq m x| ≤ M_r * (1 - ‖x‖) := fun m x hx hrx ↦ by
      obtain ⟨hx1, hx0⟩ := mem_puncturedClosedBall_iff.mp hx
      rcases eq_or_lt_of_le hx1 with heq | hlt
      · rw [hbdry m x (by simpa using heq), heq, sub_self, mul_zero, abs_zero]
      · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        let θ : EuclideanSpace ℝ (Fin N) := ‖x‖⁻¹ • x
        have hθ_norm : ‖θ‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
        let ray : ℝ → ℝ := fun s ↦ φ_seq m (s • θ)
        have hray_cont : ContinuousOn ray (Icc ‖x‖ 1) :=
          (hcont m).comp (continuous_id.smul continuous_const).continuousOn fun s hs ↦ by
            have hs0 : 0 < s := hx_pos.trans_le hs.1
            have hsn : ‖s • θ‖ = s := by
              rw [norm_smul, hθ_norm, mul_one, Real.norm_of_nonneg hs0.le]
            exact mem_puncturedClosedBall_iff.mpr
              ⟨hsn.trans_le hs.2, norm_ne_zero_iff.mp (by linarith)⟩
        have hray_diff : ∀ s ∈ Ioo ‖x‖ 1,
            HasDerivAt ray ⟪∇ (φ_seq m) (s • θ), θ⟫_ℝ s ∧
              |⟪∇ (φ_seq m) (s • θ), θ⟫_ℝ| ≤ M_r := by
          intro s hs
          have hs0 : 0 < s := hx_pos.trans hs.1
          have hsn : ‖s • θ‖ = s := by
            rw [norm_smul, hθ_norm, mul_one, Real.norm_of_nonneg hs0.le]
          have hsm : s • θ ∈ puncturedBall N 1 :=
            mem_puncturedBall_iff.mpr ⟨hsn.trans_lt hs.2, norm_ne_zero_iff.mp (by linarith)⟩
          have hd : DifferentiableAt ℝ (φ_seq m) (s • θ) := by
            have hsol_m := (solvesNegLaplacianOn_def (puncturedBallOpens N 1)
              (φ_seq m) (g_seq m)).mp (hsol m)
            exact (hsol_m.1.differentiableOn one_ne_zero).differentiableAt
              ((puncturedBallOpens N 1).isOpen.mem_nhds (by rw [coe_puncturedBallOpens]; exact hsm))
          have hdg : HasDerivAt ray ⟪∇ (φ_seq m) (s • θ), θ⟫_ℝ s := by
            rw [inner_gradient_left]
            exact hd.hasFDerivAt.comp_hasDerivAt s
              (((hasDerivAt_id s).smul_const θ).congr_deriv (one_smul ℝ θ))
          have hgm : ‖∇ (φ_seq m) (s • θ)‖ ≤ M_r :=
            hgrad_shell m (s • θ) hsm (by rw [hsn]; dsimp only [r2]; linarith [hs.1, hr0])
          have hcs : |⟪∇ (φ_seq m) (s • θ), θ⟫_ℝ| ≤ M_r := by
            calc |⟪∇ (φ_seq m) (s • θ), θ⟫_ℝ|
                ≤ ‖∇ (φ_seq m) (s • θ)‖ := by
                  simpa [hθ_norm] using abs_real_inner_le_norm (∇ (φ_seq m) (s • θ)) θ
              _ ≤ M_r := hgm
          exact ⟨hdg, hcs⟩
        have hmv := exists_hasDerivAt_eq_slope ray (fun s ↦ ⟪∇ (φ_seq m) (s • θ), θ⟫_ℝ) hlt
          hray_cont (fun s hs ↦ (hray_diff s hs).1)
        obtain ⟨c, hc_mem, hc_eq⟩ := hmv
        have hray1 : ray 1 = 0 := by
          dsimp only [ray]
          exact hbdry m (1 • θ) (by simpa using hθ_norm)
        have hray_x : ray ‖x‖ = φ_seq m x := by
          dsimp only [ray, θ]
          rw [smul_inv_smul₀ hx_pos.ne']
        have hsub_eq : ray 1 - ray ‖x‖ = -φ_seq m x := by rw [hray1, hray_x, zero_sub]
        have habs_slope : |ray 1 - ray ‖x‖| ≤ M_r * (1 - ‖x‖) := by
          have hle : |⟪∇ (φ_seq m) (c • θ), θ⟫_ℝ| ≤ M_r := (hray_diff c hc_mem).2
          have hden : 0 < 1 - ‖x‖ := sub_pos.mpr hlt
          rw [hc_eq, abs_div, abs_of_pos hden, div_le_iff₀ hden] at hle
          exact hle
        simpa [hsub_eq, abs_neg] using habs_slope
    have hφ_shell_bnd : ∀ x ∈ puncturedClosedBall N 1, r ≤ ‖x‖ →
        |φ x| ≤ M_r * (1 - ‖x‖) := fun x hx hrx ↦ by
      obtain ⟨hx1, hx0⟩ := mem_puncturedClosedBall_iff.mp hx
      rcases eq_or_lt_of_le hx1 with heq | hlt
      · rw [hφ_bdry_zero x (by simpa using heq), heq, sub_self, mul_zero, abs_zero]
      · have hx_pb : x ∈ puncturedBall N 1 := mem_puncturedBall_iff.mpr ⟨hlt, hx0⟩
        have htend :=
          (hK_grad_unif {x} (singleton_subset_iff.mpr hx_pb) isCompact_singleton).1.tendsto_at
            (mem_singleton x)
        exact le_of_tendsto htend.abs (Eventually.of_forall fun k ↦ h_shell_bnd (ψ_diag k) x hx hrx)
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let ρ_cut : ℝ := max r (1 - ε / (4 * (M_r + 1)))
    have hρ_lt1 : ρ_cut < 1 := max_lt hr1 (sub_lt_self 1 (by positivity))
    let K_int_shell : Set (EuclideanSpace ℝ (Fin N)) := {x | r ≤ ‖x‖ ∧ ‖x‖ ≤ ρ_cut}
    have hK_int_cpt : IsCompact K_int_shell := puncturedBall_shell_compact
    have hK_int_sub : K_int_shell ⊆ puncturedBall N 1 := fun x hx ↦
      mem_puncturedBall_iff.mpr
        ⟨hx.2.trans_lt hρ_lt1, norm_ne_zero_iff.mp (by linarith [hr0, hx.1])⟩
    have hunif_int := (hK_grad_unif K_int_shell hK_int_sub hK_int_cpt).1
    rw [Metric.tendstoUniformlyOn_iff] at hunif_int
    filter_upwards [hunif_int ε hε] with k hk x hx
    obtain ⟨hx_pcb, hrx⟩ := hx
    by_cases hx_rho : ‖x‖ ≤ ρ_cut
    · exact hk x ⟨hrx, hx_rho⟩
    · have hx_gt : ρ_cut < ‖x‖ := lt_of_not_ge hx_rho
      have h1 : 1 - ‖x‖ < ε / (4 * (M_r + 1)) := by
        have hgt' : 1 - ε / (4 * (M_r + 1)) < ‖x‖ := (le_max_right _ _).trans_lt hx_gt
        linarith
      have hb1 := h_shell_bnd (ψ_diag k) x hx_pcb hrx
      have hb2 := hφ_shell_bnd x hx_pcb hrx
      have h_b1 : |φ_seq (ψ_diag k) x| < ε / 3 := by
        calc |φ_seq (ψ_diag k) x|
            ≤ M_r * (1 - ‖x‖) := hb1
          _ ≤ (M_r + 1) * (1 - ‖x‖) :=
              mul_le_mul_of_nonneg_right (by linarith)
                (sub_nonneg.mpr (mem_puncturedClosedBall_iff.mp hx_pcb).1)
          _ < (M_r + 1) * (ε / (4 * (M_r + 1))) :=
              mul_lt_mul_of_pos_left h1 (by positivity)
          _ = ε / 4 := by
              have hm1 : M_r + 1 ≠ 0 := by positivity
              field_simp [hm1]
          _ < ε / 3 := by linarith
      have h_b2 : |φ x| < ε / 3 := by
        calc |φ x|
            ≤ M_r * (1 - ‖x‖) := hb2
          _ ≤ (M_r + 1) * (1 - ‖x‖) :=
              mul_le_mul_of_nonneg_right (by linarith)
                (sub_nonneg.mpr (mem_puncturedClosedBall_iff.mp hx_pcb).1)
          _ < (M_r + 1) * (ε / (4 * (M_r + 1))) :=
              mul_lt_mul_of_pos_left h1 (by positivity)
          _ = ε / 4 := by
              have hm1 : M_r + 1 ≠ 0 := by positivity
              field_simp [hm1]
          _ < ε / 3 := by linarith
      rw [Real.dist_eq]
      exact (abs_sub_le (φ x) 0 (φ_seq (ψ_diag k) x)).trans_lt
        (by rw [sub_zero, zero_sub, abs_neg]; linarith)
  have hφ_cont_closed : ContinuousOn φ (puncturedClosedBall N 1) := by
    intro x hx_pcb
    obtain ⟨_, hx0⟩ := mem_puncturedClosedBall_iff.mp hx_pcb
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let r₀ : ℝ := min (‖x‖ / 2) (1 / 2)
    have hr₀_pos : 0 < r₀ := lt_min (half_pos hx_pos) (by norm_num)
    have hr₀_lt1 : r₀ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have h_cont_shell := (hbdry_unif r₀ ⟨hr₀_pos, hr₀_lt1⟩).continuousOn
      (Frequently.of_forall fun k ↦ (hcont (ψ_diag k)).mono inter_subset_left)
    have hmem_shell : x ∈ puncturedClosedBall N 1 ∩ {y | r₀ ≤ ‖y‖} :=
      ⟨hx_pcb, (min_le_left (‖x‖ / 2) (1 / 2)).trans (by linarith [hx_pos])⟩
    have hnhds : puncturedClosedBall N 1 ∩ {y | r₀ ≤ ‖y‖} ∈ 𝓝[puncturedClosedBall N 1] x := by
      rw [mem_nhdsWithin]
      refine ⟨{y | r₀ < ‖y‖}, isOpen_lt continuous_const continuous_norm, ?_,
        fun y ⟨hy_gt, hy_pcb⟩ ↦ ⟨hy_pcb, show r₀ ≤ ‖y‖ from LT.lt.le hy_gt⟩⟩
      exact (min_le_left (‖x‖ / 2) (1 / 2)).trans_lt (half_lt_self hx_pos)
    exact (h_cont_shell x hmem_shell).mono_of_mem_nhdsWithin hnhds
  exact ⟨φ, ψ_diag, hψ_diag, hφ_c1, hφ_cont_closed, hφ_bdry_zero, hK_grad_unif, hbdry_unif⟩

/-- **Case 2 shell `C¹_loc` compactness on `puncturedDomain N ⊤ = ℝ^N \ {0}`.**
Let `1 ≤ N`, `p : ℝ`, and suppose `ζ_seq, G_seq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ` satisfy
`solvesNegLaplacianOn (puncturedBallOpens N (R_seq m)) (ζ_seq m) (G_seq m)` with `R_seq m → ∞`,
uniform weighted `C¹` bound on `puncturedBall N (R_seq m)`:
`‖x‖ ^ sigmaParam p * |ζ_seq m x| + ‖x‖ ^ (sigmaParam p + 1) * ‖∇ (ζ_seq m) x‖ ≤ C_X`,
and uniform `L^∞` forcing bound on every annulus `a ≤ ‖x‖ ≤ b`:
`∀ a b : ℝ, 0 < a → a < b → ∃ B_ab ≥ 0, ∃ m₀, ∀ m ≥ m₀, ∀ x, a ≤ ‖x‖ → ‖x‖ ≤ b →`
`|G_seq m x| ≤ B_ab`.
Then there exist a strictly monotone subsequence `ψ : ℕ → ℕ` and a limit
`ζ : EuclideanSpace ℝ (Fin N) → ℝ` such that `ContDiffOn ℝ 1 ζ ({0}ᶜ)`,
`∀ K ⊆ ({0}ᶜ), IsCompact K → TendstoUniformlyOn (fun k ↦ ζ_seq (ψ k)) ζ atTop K` and
`TendstoUniformlyOn (fun k ↦ ∇ (ζ_seq (ψ k))) (∇ ζ) atTop K`,
and `∀ x ≠ 0, ‖x‖ ^ sigmaParam p * |ζ x| + ‖x‖ ^ (sigmaParam p + 1) * ‖∇ ζ x‖ ≤ C_X`. -/
theorem exists_subseq_tendsto_puncturedUniv_shell {N : ℕ} (hN : 1 ≤ N) (p : ℝ)
    {R_seq : ℕ → ℝ} (hR_tend : Tendsto R_seq atTop atTop)
    {ζ_seq G_seq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hsol : ∀ m, solvesNegLaplacianOn (puncturedBallOpens N (R_seq m)) (ζ_seq m) (G_seq m))
    {C_X : ℝ} (hCX : 0 ≤ C_X)
    (hX_bdd : ∀ m, ∀ x ∈ puncturedBall N (R_seq m),
      ‖x‖ ^ sigmaParam p * |ζ_seq m x| +
        ‖x‖ ^ (sigmaParam p + 1) * ‖∇ (ζ_seq m) x‖ ≤ C_X)
    (hG_bdd : ∀ a b : ℝ, 0 < a → a < b → ∃ B_ab ≥ 0, ∃ m₀ : ℕ,
      ∀ m ≥ m₀, ∀ x : EuclideanSpace ℝ (Fin N), a ≤ ‖x‖ → ‖x‖ ≤ b → |G_seq m x| ≤ B_ab) :
    ∃ (ζ : EuclideanSpace ℝ (Fin N) → ℝ) (ψ : ℕ → ℕ),
      StrictMono ψ ∧
      ContDiffOn ℝ 1 ζ ({0}ᶜ) ∧
      (∀ K ⊆ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))), IsCompact K →
        TendstoUniformlyOn (fun k ↦ ζ_seq (ψ k)) ζ atTop K ∧
        TendstoUniformlyOn (fun k ↦ ∇ (ζ_seq (ψ k))) (∇ ζ) atTop K) ∧
      (∀ x : EuclideanSpace ℝ (Fin N), x ≠ 0 →
        ‖x‖ ^ sigmaParam p * |ζ x| + ‖x‖ ^ (sigmaParam p + 1) * ‖∇ ζ x‖ ≤ C_X) := by
  let a_k : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 4)
  let b_k : ℕ → ℝ := fun k ↦ (k : ℝ) + 4
  have hak_pos : ∀ k, 0 < a_k k := fun k ↦ by dsimp only [a_k]; positivity
  have hbk_gt : ∀ k, a_k k < b_k k := fun k ↦ by
    dsimp only [a_k, b_k]
    have h4 : (4 : ℝ) ≤ (k : ℝ) + 4 := by linarith
    have h1 : 1 / ((k : ℝ) + 4) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
    linarith
  let K_set : ℕ → Set (EuclideanSpace ℝ (Fin N)) :=
    fun k ↦ {x | a_k k ≤ ‖x‖ ∧ ‖x‖ ≤ b_k k}
  have hstep : ∀ k (φ_prev : ℕ → ℕ), StrictMono φ_prev →
      ∃ (u_k : EuclideanSpace ℝ (Fin N) → ℝ)
        (V_k : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
        (ψ : ℕ → ℕ), StrictMono ψ ∧
        TendstoUniformlyOn (fun j ↦ ζ_seq (φ_prev (ψ j))) u_k atTop (K_set k) ∧
        TendstoUniformlyOn (fun j ↦ ∇ (ζ_seq (φ_prev (ψ j)))) V_k atTop (K_set k) := by
    intro k φ_prev hφ_prev
    let a_half : ℝ := a_k k / 2
    let b_dbl : ℝ := b_k k + 2
    have ha_pos : 0 < a_half := half_pos (hak_pos k)
    have hab_lt : a_half < b_dbl := by
      dsimp only [a_half, b_dbl]
      have h1 : a_k k < b_k k := hbk_gt k
      have h0 : 0 < a_k k := hak_pos k
      linarith
    obtain ⟨B_k, hBk_nonneg, m₀, hm₀⟩ := hG_bdd a_half b_dbl ha_pos hab_lt
    obtain ⟨m₁, hm₁⟩ := Filter.eventually_atTop.mp (hR_tend.eventually_gt_atTop (b_dbl + 1))
    let m_cut : ℕ := max m₀ m₁
    let U_k : Set (EuclideanSpace ℝ (Fin N)) := {x | a_half < ‖x‖ ∧ ‖x‖ < b_dbl}
    have hUk_open : IsOpen U_k :=
      (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    have hKU : K_set k ⊆ U_k := fun x hx ↦ by
      refine ⟨?_, ?_⟩
      · change a_k k / 2 < ‖x‖
        have hle : a_k k ≤ ‖x‖ := hx.1
        have hpos : 0 < a_k k := hak_pos k
        linarith
      · change ‖x‖ < b_k k + 2
        linarith [hx.2]
    let shift : ℕ → ℕ := fun j ↦ j + m_cut
    have hshift_mono : StrictMono shift := strictMono_nat_of_lt_succ fun j ↦ by
      change j + m_cut < j + 1 + m_cut; omega
    have hshift_ge : ∀ j, m_cut ≤ φ_prev (shift j) := fun j ↦
      (Nat.le_add_left m_cut j).trans (hφ_prev.id_le (shift j))
    have hU_sub : ∀ j, U_k ⊆ puncturedBall N (R_seq (φ_prev (shift j))) := fun j x hx ↦ by
      have hR_gt : b_dbl + 1 < R_seq (φ_prev (shift j)) :=
        hm₁ _ ((le_max_right m₀ m₁).trans (hshift_ge j))
      exact mem_puncturedBall_iff.mpr
        ⟨hx.2.trans (by linarith), norm_ne_zero_iff.mp (by linarith [ha_pos, hx.1])⟩
    have hsol_k : ∀ j, solvesNegLaplacianOn ⟨U_k, hUk_open⟩
        (ζ_seq (φ_prev (shift j))) (G_seq (φ_prev (shift j))) := fun j ↦
      solvesNegLaplacianOn_mono (hsol (φ_prev (shift j))) fun _ hx ↦
        mem_puncturedBallOpens_iff.mpr (mem_puncturedBall_iff.mp (hU_sub j hx))
    let M_k : ℝ := max B_k
      (C_X * (max (a_half ^ (-sigmaParam p)) (b_dbl ^ (-sigmaParam p)) +
        max (a_half ^ (-(sigmaParam p + 1))) (b_dbl ^ (-(sigmaParam p + 1)))))
    have hMk_nonneg : 0 ≤ M_k := le_max_of_le_left hBk_nonneg
    have hbdd_k : ∀ j, ∀ x ∈ U_k,
        |ζ_seq (φ_prev (shift j)) x| ≤ M_k ∧
          ‖∇ (ζ_seq (φ_prev (shift j))) x‖ ≤ M_k ∧
          |G_seq (φ_prev (shift j)) x| ≤ M_k := by
      intro j x ⟨hx_gt, hx_lt⟩
      have hx_pb : x ∈ puncturedBall N (R_seq (φ_prev (shift j))) := hU_sub j ⟨hx_gt, hx_lt⟩
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr (mem_puncturedBall_iff.mp hx_pb).2
      have hxb := hX_bdd (φ_prev (shift j)) x hx_pb
      have hw0 : 0 ≤ ‖x‖ ^ sigmaParam p * |ζ_seq (φ_prev (shift j)) x| :=
        mul_nonneg (Real.rpow_nonneg hx_pos.le _) (abs_nonneg _)
      have hw1 : 0 ≤ ‖x‖ ^ (sigmaParam p + 1) * ‖∇ (ζ_seq (φ_prev (shift j))) x‖ :=
        mul_nonneg (Real.rpow_nonneg hx_pos.le _) (norm_nonneg _)
      have hval_le : |ζ_seq (φ_prev (shift j)) x| ≤
          C_X * max (a_half ^ (-sigmaParam p)) (b_dbl ^ (-sigmaParam p)) := by
        have h1 : |ζ_seq (φ_prev (shift j)) x| ≤ C_X * ‖x‖ ^ (-sigmaParam p) := by
          rw [Real.rpow_neg hx_pos.le, ← div_eq_mul_inv,
            le_div_iff₀ (Real.rpow_pos_of_pos hx_pos _), mul_comm]
          linarith
        exact h1.trans (mul_le_mul_of_nonneg_left
          (rpow_le_max_one_of_Icc ha_pos hx_gt.le hx_lt.le) hCX)
      have hgrad_le : ‖∇ (ζ_seq (φ_prev (shift j))) x‖ ≤
          C_X * max (a_half ^ (-(sigmaParam p + 1))) (b_dbl ^ (-(sigmaParam p + 1))) := by
        have h1 : ‖∇ (ζ_seq (φ_prev (shift j))) x‖ ≤ C_X * ‖x‖ ^ (-(sigmaParam p + 1)) := by
          rw [Real.rpow_neg hx_pos.le, ← div_eq_mul_inv,
            le_div_iff₀ (Real.rpow_pos_of_pos hx_pos _), mul_comm]
          linarith
        exact h1.trans (mul_le_mul_of_nonneg_left
          (rpow_le_max_one_of_Icc ha_pos hx_gt.le hx_lt.le) hCX)
      have hg_le : |G_seq (φ_prev (shift j)) x| ≤ M_k := by
        have hm := hm₀ _ ((le_max_left m₀ m₁).trans (hshift_ge j)) x hx_gt.le hx_lt.le
        exact hm.trans (le_max_left _ _)
      have ha1 : 0 ≤ max (a_half ^ (-sigmaParam p)) (b_dbl ^ (-sigmaParam p)) :=
        le_max_of_le_left (Real.rpow_nonneg ha_pos.le _)
      have ha2 : 0 ≤ max (a_half ^ (-(sigmaParam p + 1))) (b_dbl ^ (-(sigmaParam p + 1))) :=
        le_max_of_le_left (Real.rpow_nonneg ha_pos.le _)
      refine ⟨hval_le.trans (le_trans (by nlinarith) (le_max_right _ _)),
        hgrad_le.trans (le_trans (by nlinarith) (le_max_right _ _)), hg_le⟩
    obtain ⟨u_k, V_k, ψ_sub, hψ_sub, hu_k, hV_k⟩ :=
      shell_holder_and_c0_on_compact hN puncturedBall_shell_compact
        hUk_open hKU hsol_k hMk_nonneg hbdd_k
    exact ⟨u_k, V_k, shift ∘ ψ_sub, hshift_mono.comp hψ_sub, hu_k, hV_k⟩
  obtain ⟨ζ, V_diag, ψ, hψ_mono, h_unif⟩ := exists_diagonal_subseq_of_exhaustion K_set hstep
  have hK_cov_compl : ∀ K ⊆ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))), IsCompact K →
      ∃ k, K ⊆ K_set k := by
    intro K hK_sub hK_cpt
    by_cases hKe : K = ∅
    · subst hKe; exact ⟨0, empty_subset _⟩
    · have hKne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hKe
      obtain ⟨x_min, hx_min_K, hx_min⟩ :=
        hK_cpt.exists_isMinOn hKne continuous_norm.continuousOn
      obtain ⟨x_max, hx_max_K, hx_max⟩ :=
        hK_cpt.exists_isMaxOn hKne continuous_norm.continuousOn
      have hmin_pos : 0 < ‖x_min‖ := norm_pos_iff.mpr (mem_compl_singleton_iff.mp (hK_sub hx_min_K))
      obtain ⟨k₁, hk₁⟩ := exists_nat_one_div_lt hmin_pos
      obtain ⟨k₂, hk₂⟩ := exists_nat_gt ‖x_max‖
      let k : ℕ := max k₁ k₂
      refine ⟨k, fun x hxK ↦ ⟨?_, ?_⟩⟩
      · have h1 : a_k k < ‖x_min‖ := by
          dsimp only [a_k]
          have hle : 1 / ((k : ℝ) + 4) ≤ 1 / ((k₁ : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : k₁ + 1 ≤ k + 4))
          exact hle.trans_lt hk₁
        exact h1.le.trans (hx_min hxK)
      · have h2 : ‖x_max‖ ≤ b_k k := by
          dsimp only [b_k]
          have hle : (k₂ : ℝ) ≤ (k : ℝ) + 4 := by exact_mod_cast (by omega : k₂ ≤ k + 4)
          exact hk₂.le.trans hle
        exact (hx_max hxK).trans h2
  have hK_unif : ∀ K ⊆ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))), IsCompact K →
      TendstoUniformlyOn (fun j ↦ ζ_seq (ψ j)) ζ atTop K ∧
      TendstoUniformlyOn (fun j ↦ ∇ (ζ_seq (ψ j))) V_diag atTop K := fun K hK_sub hK_cpt ↦ by
    obtain ⟨k, hk⟩ := hK_cov_compl K hK_sub hK_cpt
    exact ⟨(h_unif k).1.mono hk, (h_unif k).2.mono hk⟩
  have hV_cont : ContinuousOn V_diag ({0}ᶜ) := by
    intro x hx
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isClosed_singleton.isOpen_compl x hx
    have hcl_sub : Metric.closedBall x (ρ / 2) ⊆ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) :=
      (Metric.closedBall_subset_ball (half_lt_self hρ)).trans hball
    obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp
      (hR_tend.eventually_gt_atTop (‖x‖ + ρ / 2 + 1))
    have hball_sub_R : ∀ j ≥ m₀,
        Metric.closedBall x (ρ / 2) ⊆ puncturedBall N (R_seq (ψ j)) := fun j hj y hy ↦ by
      have hR : ‖x‖ + ρ / 2 + 1 < R_seq (ψ j) := hm₀ _ (hj.trans (hψ_mono.id_le j))
      have hy_dist : ‖y‖ ≤ ‖x‖ + ρ / 2 := by
        have hny : ‖y - x‖ ≤ ρ / 2 := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hy
        calc ‖y‖ = ‖x + (y - x)‖ := by simp
          _ ≤ ‖x‖ + ‖y - x‖ := norm_add_le _ _
          _ ≤ ‖x‖ + ρ / 2 := by linarith
      exact mem_puncturedBall_iff.mpr
        ⟨hy_dist.trans_lt (by linarith), norm_ne_zero_iff.mp fun h0 ↦ by
          have := hcl_sub hy; simp [norm_eq_zero.mp h0] at this⟩
    have hV_ball := ((hK_unif (Metric.closedBall x (ρ / 2)) hcl_sub
      (isCompact_closedBall _ _)).2).continuousOn (by
        rw [Filter.frequently_atTop]
        intro n
        refine ⟨max n m₀, le_max_left _ _, ?_⟩
        have hsub := hball_sub_R (max n m₀) (le_max_right _ _)
        have hsol_j := (solvesNegLaplacianOn_def (puncturedBallOpens N (R_seq (ψ (max n m₀))))
          (ζ_seq (ψ (max n m₀))) (G_seq (ψ (max n m₀)))).mp (hsol (ψ (max n m₀)))
        exact ((toDual ℝ (EuclideanSpace ℝ (Fin N))).symm.continuous.comp_continuousOn
          (hsol_j.1.continuousOn_fderiv_of_isOpen
            (puncturedBallOpens N (R_seq (ψ (max n m₀)))).isOpen le_rfl)).mono
          (by rw [coe_puncturedBallOpens]; exact hsub))
    exact (hV_ball x (Metric.mem_closedBall_self (half_pos hρ).le)).mono_of_mem_nhdsWithin
      (nhdsWithin_le_nhds (Metric.closedBall_mem_nhds x (half_pos hρ)))
  have hζ_c1_and_grad : ContDiffOn ℝ 1 ζ ({0}ᶜ) ∧
      ∀ x ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))), ∇ ζ x = V_diag x := by
    have hloc : ∀ x ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))),
        ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ ({0}ᶜ) ∧ ContDiffOn ℝ 1 ζ U ∧ ∀ y ∈ U, ∇ ζ y = V_diag y := by
      intro x hx
      obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isClosed_singleton.isOpen_compl x hx
      let U := Metric.ball x (ρ / 2)
      have hcl_sub : Metric.closedBall x (ρ / 2) ⊆ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) :=
        (Metric.closedBall_subset_ball (half_lt_self hρ)).trans hball
      obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp
        (hR_tend.eventually_gt_atTop (‖x‖ + ρ / 2 + 1))
      have hU_sub : ∀ j, U ⊆ puncturedBall N (R_seq (ψ (j + m₀))) := fun j y hy ↦ by
        have hR : ‖x‖ + ρ / 2 + 1 < R_seq (ψ (j + m₀)) :=
          hm₀ _ ((Nat.le_add_left m₀ j).trans (hψ_mono.id_le (j + m₀)))
        have hy_dist : ‖y‖ ≤ ‖x‖ + ρ / 2 := by
          have hny : ‖y - x‖ < ρ / 2 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hy
          calc ‖y‖ = ‖x + (y - x)‖ := by simp
            _ ≤ ‖x‖ + ‖y - x‖ := norm_add_le _ _
            _ ≤ ‖x‖ + ρ / 2 := by linarith
        exact mem_puncturedBall_iff.mpr
          ⟨hy_dist.trans_lt (by linarith),
           mem_compl_singleton_iff.mp (hcl_sub (Metric.ball_subset_closedBall hy))⟩
      have hshift_tend : Tendsto (fun j ↦ j + m₀) atTop atTop :=
        tendsto_atTop_mono (fun j ↦ Nat.le_add_right j m₀) tendsto_id
      have hgrad_unif_U : ∀ K ⊆ U, IsCompact K →
          TendstoUniformlyOn (fun j ↦ ∇ (ζ_seq (ψ (j + m₀)))) V_diag atTop K := fun K hKU hK_cpt ↦
        (((hK_unif K (hKU.trans (Metric.ball_subset_closedBall.trans hcl_sub))
          hK_cpt).2.tendstoUniformlyOnFilter).mono_left hshift_tend).tendstoUniformlyOn
      have hval_unif_U : ∀ K ⊆ U, IsCompact K →
          TendstoUniformlyOn (fun j ↦ ζ_seq (ψ (j + m₀))) ζ atTop K := fun K hKU hK_cpt ↦
        (((hK_unif K (hKU.trans (Metric.ball_subset_closedBall.trans hcl_sub))
          hK_cpt).1.tendstoUniformlyOnFilter).mono_left hshift_tend).tendstoUniformlyOn
      obtain ⟨hc1_U, hgrad_U⟩ := c1_of_tendstoUniformlyOn_ball Metric.isOpen_ball
        (fun j ↦ by
          have hsol_j := (solvesNegLaplacianOn_def (puncturedBallOpens N (R_seq (ψ (j + m₀))))
            (ζ_seq (ψ (j + m₀))) (G_seq (ψ (j + m₀)))).mp (hsol (ψ (j + m₀)))
          exact hsol_j.1.mono (by rw [coe_puncturedBallOpens]; exact hU_sub j))
        (hV_cont.mono (Metric.ball_subset_closedBall.trans hcl_sub))
        hval_unif_U hgrad_unif_U
      exact ⟨U, Metric.isOpen_ball, Metric.mem_ball_self (half_pos hρ),
        Metric.ball_subset_closedBall.trans hcl_sub, hc1_U, hgrad_U⟩
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨U, hU_open, hxU, _, hc1_U, _⟩ := hloc x hx
      exact (hc1_U.contDiffAt (hU_open.mem_nhds hxU)).contDiffWithinAt
    · obtain ⟨U, _, hxU, _, _, hgrad_U⟩ := hloc x hx
      exact hgrad_U x hxU
  refine ⟨ζ, ψ, hψ_mono, hζ_c1_and_grad.1, fun K hK_sub hK_cpt ↦ ?_, fun x hx ↦ ?_⟩
  · exact ⟨(hK_unif K hK_sub hK_cpt).1,
      (hK_unif K hK_sub hK_cpt).2.congr_right fun x hx ↦ (hζ_c1_and_grad.2 x (hK_sub hx)).symm⟩
  · have hx_compl : x ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin N))) := mem_compl_singleton_iff.mpr hx
    have ht_val :=
      (hK_unif {x} (singleton_subset_iff.mpr hx_compl) isCompact_singleton).1.tendsto_at
        (mem_singleton x)
    have ht_grad :=
      (hK_unif {x} (singleton_subset_iff.mpr hx_compl) isCompact_singleton).2.tendsto_at
        (mem_singleton x)
    rw [← hζ_c1_and_grad.2 x hx_compl] at ht_grad
    obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (hR_tend.eventually_gt_atTop (‖x‖ + 1))
    have ht_sum : Tendsto (fun k ↦ ‖x‖ ^ sigmaParam p * |ζ_seq (ψ k) x| +
        ‖x‖ ^ (sigmaParam p + 1) * ‖∇ (ζ_seq (ψ k)) x‖) atTop
        (𝓝 (‖x‖ ^ sigmaParam p * |ζ x| + ‖x‖ ^ (sigmaParam p + 1) * ‖∇ ζ x‖)) :=
      ((ht_val.abs.const_mul _).add (ht_grad.norm.const_mul _))
    refine le_of_tendsto ht_sum (Filter.eventually_atTop.mpr ⟨m₀, fun k hk ↦ ?_⟩)
    have hR : ‖x‖ + 1 < R_seq (ψ k) := hm₀ _ (hk.trans (hψ_mono.id_le k))
    exact hX_bdd (ψ k) x (mem_puncturedBall_iff.mpr ⟨by linarith, hx⟩)

end Papers.arxiv_2503_09818
