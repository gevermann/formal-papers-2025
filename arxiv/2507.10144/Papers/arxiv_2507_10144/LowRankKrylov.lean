module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nian Shao, "A structural bound for cluster
   robustness of randomized small-block Lanczos", arXiv:2507.10144 (v2),
   https://arxiv.org/abs/2507.10144. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2507_10144.LowRankSylvesterBound
/-! # Deterministic Low-Rank Krylov Approximation
(`arXiv:2507.10144v2`, Sec. 3.2.3 `\label{cor:lr}`)
Proves `meyer_lowRank_and_ritz_of_tan_le` (`[Meyer2023, Thm. 2]`, `arXiv_new.tex:1134--1154`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). -/
public section
namespace Papers.arxiv_2507_10144
open Polynomial
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius
/-! ### 1. Truncated-SVD Residual Identities and Subspace Rayleigh-Ritz Helpers -/
section InternalHelpers
private lemma l2OpNorm_sub_truncatedSVD_eq {N n : ℕ} (A_hat : Matrix (Fin N) (Fin n) ℝ) (k : ℕ) :
    Matrix.l2OpNorm (A_hat - A_hat.truncatedSVD k) = A_hat.toEuclideanLin.singularValues k := by
  rw [Matrix.l2OpNorm_def]; open scoped Matrix.Norms.L2Operator in
  rw [← Matrix.l2_opNorm_def, Matrix.l2_opNorm_sub_truncatedSVD]
private lemma frobenius_norm_sub_truncatedSVD_sq_eq_sum {N n : ℕ}
    (A_hat : Matrix (Fin N) (Fin n) ℝ) (k : ℕ) :
    ‖A_hat - A_hat.truncatedSVD k‖ ^ 2 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j.1),
        (A_hat.toEuclideanLin.singularValues j.1) ^ 2 := by
  rw [Matrix.frobenius_norm_sub_truncatedSVD_sq]
  let m₀ := min (Fintype.card (Fin n)) (Fintype.card (Fin N))
  have hm₀_le : m₀ ≤ n := (min_le_left _ _).trans_eq (Fintype.card_fin n)
  let emb : Fin m₀ ↪ Fin n := ⟨Fin.castLE hm₀_le, Fin.castLE_injective hm₀_le⟩
  let S₀ := Finset.univ.filter (fun i : Fin m₀ ↦ k ≤ (i : ℕ))
  have himg : ∑ i ∈ S₀, (A_hat.toEuclideanLin.singularValues (i : ℕ)) ^ 2 =
      ∑ j ∈ S₀.map emb, (A_hat.toEuclideanLin.singularValues j.1) ^ 2 := by
    rw [Finset.sum_map]; rfl
  rw [himg]; refine Finset.sum_subset (fun j hj ↦ ?_) (fun j hj hnot ↦ ?_)
  · rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  · have hge : m₀ ≤ j.1 := by
      by_contra hlt
      exact hnot (Finset.mem_map.mpr ⟨⟨j.1, Nat.lt_of_not_ge hlt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, Fin.ext rfl⟩)
    have hNj : N ≤ j.1 := by
      have hmin : min n N ≤ j.1 := by simpa only [m₀, Fintype.card_fin] using hge
      have hjn := j.isLt; omega
    have hfin : Module.finrank ℝ (LinearMap.range A_hat.toEuclideanLin) ≤ j.1 :=
      (Submodule.finrank_le _).trans (by rw [finrank_euclideanSpace_fin]; exact hNj)
    rw [A_hat.toEuclideanLin.singularValues_eq_zero_iff_le_finrank_range.mpr hfin, sq, mul_zero]
private lemma frobenius_norm_sq_eq_sum_lam {N n : ℕ} (A_hat : Matrix (Fin N) (Fin n) ℝ)
    {E : Matrix (Fin n) (Fin n) ℝ} (hEEt : E * Eᵀ = 1) {lam : Fin n → ℝ}
    (hEtAE : Eᵀ * (A_hatᵀ * A_hat) * E = Matrix.diagonal lam) :
    ‖A_hat‖ ^ 2 = ∑ j : Fin n, lam j := by
  have hEt_orth : (Eᵀ)ᵀ * Eᵀ = 1 := by simpa only [Matrix.transpose_transpose] using hEEt
  rw [← frobenius_norm_transpose A_hat, ← frobenius_norm_orth_left_mul hEt_orth A_hatᵀ,
    ← Matrix.transpose_mul, frobenius_norm_transpose, frobenius_norm_sq_eq_sum_col]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [toEuclideanLin_mul_apply, toEuclideanLin_single_eq_toLp_col,
    norm_sq_toEuclideanLin_col A_hat E j, hEtAE, Matrix.diagonal_apply_eq]
private lemma frobenius_norm_mul_subCols_sq {N n m : ℕ} (A_hat : Matrix (Fin N) (Fin n) ℝ)
    {E : Matrix (Fin n) (Fin n) ℝ} (hEtE : Eᵀ * E = 1) (hEEt : E * Eᵀ = 1) {lam : Fin n → ℝ}
    (hEtAE : Eᵀ * (A_hatᵀ * A_hat) * E = Matrix.diagonal lam) (f : Fin m ↪ Fin n) :
    ‖A_hat * subCols E f‖ ^ 2 = ∑ c : Fin m, lam (f c) := by
  rw [frobenius_norm_sq_eq_sum_col]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hQ := mul_subCols_of_diagonal hEEt hEtAE f
  rw [toEuclideanLin_mul_apply, toEuclideanLin_single_eq_toLp_col,
    norm_sq_toEuclideanLin_col A_hat (subCols E f) c, Matrix.mul_assoc, hQ, ← Matrix.mul_assoc,
    subCols_transpose_mul_self hEtE f, Matrix.one_mul, Matrix.diagonal_apply_eq]
private lemma frobenius_norm_diagonal_sqrt_sq {m : ℕ} {d : Fin m → ℝ} (hd : ∀ c, 0 ≤ d c) :
    ‖Matrix.diagonal (fun c ↦ Real.sqrt (d c))‖ ^ 2 = ∑ c : Fin m, d c := by
  rw [frobenius_norm_sq_eq_sum_col]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [toEuclideanLin_single_eq_toLp_col, EuclideanSpace.norm_sq_eq,
    Finset.sum_eq_single c (fun b _ hbc ↦ by simp [Matrix.col_apply, hbc])
      (fun hc ↦ absurd (Finset.mem_univ c) hc)]
  simp [Matrix.col_apply, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hd c)]
private lemma exists_right_inv_of_norm_le {s : ℕ} (R : Matrix (Fin s) (Fin s) ℝ)
    (hR : ∀ u : EuclideanSpace ℝ (Fin s), ‖u‖ ≤ ‖R.toEuclideanLin u‖) :
    ∃ R_inv : Matrix (Fin s) (Fin s) ℝ, R * R_inv = 1 ∧ Matrix.l2OpNorm R_inv ≤ 1 := by
  have hinj : Function.Injective R.toEuclideanLin := fun a b hab ↦ sub_eq_zero.mp <|
    norm_le_zero_iff.mp ((hR (a - b)).trans_eq (by rw [map_sub, hab, sub_self, norm_zero]))
  have hfin : Module.finrank ℝ (LinearMap.range R.toEuclideanLin) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin s)) := by
    rw [LinearMap.finrank_range_of_inj hinj]
  have htop : LinearMap.range R.toEuclideanLin = ⊤ := Submodule.eq_top_of_finrank_eq hfin
  have hsurj (b : Fin s) :
      ∃ g : EuclideanSpace ℝ (Fin s), R.toEuclideanLin g = EuclideanSpace.single b 1 :=
    LinearMap.mem_range.mp (htop.symm ▸ Submodule.mem_top)
  choose g hg using hsurj
  let R_inv : Matrix (Fin s) (Fin s) ℝ := Matrix.of fun a b ↦ (g b).ofLp a
  have hmul : R * R_inv = 1 := by
    ext a b
    have hcol := congrArg (fun v : EuclideanSpace ℝ (Fin s) ↦ v.ofLp a) (hg b)
    simpa [R_inv, Matrix.mul_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, EuclideanSpace.single, Matrix.one_apply] using hcol
  refine ⟨R_inv, hmul, l2OpNorm_le_of_forall_norm_toEuclideanLin R_inv zero_le_one fun x ↦ ?_⟩
  simpa only [one_mul, ← toEuclideanLin_mul_apply R R_inv x, hmul, toEuclideanLin_one_apply]
    using hR (R_inv.toEuclideanLin x)
private lemma le_eigenvalues₀_ritzGram_of_inj_matrix {N n p : ℕ}
    (A_hat : Matrix (Fin N) (Fin n) ℝ) {Z : Matrix (Fin n) (Fin p) ℝ} (hZ : Zᵀ * Z = 1)
    (i : Fin p) (M : Matrix (Fin n) (Fin (i.1 + 1)) ℝ)
    (hM_mem : ∀ a : Fin (i.1 + 1), WithLp.toLp 2 (M.col a) ∈ LinearMap.range Z.toEuclideanLin)
    (hM_inj : Function.Injective M.toEuclideanLin)
    {c : ℝ} (hc : ∀ y : EuclideanSpace ℝ (Fin (i.1 + 1)),
      c * ‖M.toEuclideanLin y‖ ^ 2 ≤ ‖A_hat.toEuclideanLin (M.toEuclideanLin y)‖ ^ 2) :
    c ≤ (ritzGram_isHermitian (isHermitian_transpose_mul_self A_hat) Z).eigenvalues₀
      (finCongr (Fintype.card_fin p).symm i) := by
  let hA := isHermitian_transpose_mul_self A_hat; let hH := ritzGram_isHermitian hA Z
  obtain ⟨U_H, hUHtUH, hUHUHt, hUH_diag, _, hμ_anti, _⟩ := ritzGram_desc_eigenbasis A_hat hA Z
  let μ : Fin p → ℝ := fun s ↦ hH.eigenvalues₀ (finCongr (Fintype.card_fin p).symm s)
  let ZU := Z * U_H
  have hZU_orth : ZUᵀ * ZU = 1 := by
    rw [show ZU = Z * U_H from rfl, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Zᵀ Z, hZ, Matrix.one_mul, hUHtUH]
  have hZU_mem (a : Fin (i.1 + 1)) :
      WithLp.toLp 2 (M.col a) ∈ LinearMap.range ZU.toEuclideanLin := by
    obtain ⟨v, hv⟩ := hM_mem a
    refine ⟨U_Hᵀ.toEuclideanLin v, ?_⟩
    rw [show ZU = Z * U_H from rfl, toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply U_H U_Hᵀ,
      hUHUHt, toEuclideanLin_one_apply, hv]
  let C_H : Matrix (Fin p) (Fin (i.1 + 1)) ℝ := ZUᵀ * M
  have hZUC : ZU * C_H = M := mul_transpose_mul_eq_self_of_range hZU_orth hZU_mem
  have hCH_inj : Function.Injective C_H.toEuclideanLin := fun a b hab ↦
    hM_inj (by rw [← hZUC, toEuclideanLin_mul_apply ZU C_H a, toEuclideanLin_mul_apply ZU C_H b,
      hab])
  let W₁ := LinearMap.range C_H.toEuclideanLin
  have hfin1 : Module.finrank ℝ W₁ = i.1 + 1 := by
    simpa [finrank_euclideanSpace_fin] using LinearMap.finrank_range_of_inj hCH_inj
  let J := subCols (1 : Matrix (Fin p) (Fin p) ℝ) (segEmb i.1 (p - i.1) (by omega))
  have hJtJ : Jᵀ * J = 1 := subCols_transpose_mul_self (by simp) _
  let W₂ := LinearMap.range J.toEuclideanLin
  have hfin2 : Module.finrank ℝ W₂ = p - i.1 := by
    simpa [finrank_euclideanSpace_fin] using
      LinearMap.finrank_range_of_inj (injective_toEuclideanLin_of_orth hJtJ)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
  have hsup_le : Module.finrank ℝ ↥(W₁ ⊔ W₂) ≤ p :=
    (Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin
  have hinf_pos : 1 ≤ Module.finrank ℝ ↥(W₁ ⊓ W₂) := by have := i.isLt; omega
  have hne_bot : W₁ ⊓ W₂ ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hinf_pos; omega
  obtain ⟨u, ⟨⟨y, hy⟩, ⟨v, hv⟩⟩, hu_ne⟩ := (Submodule.ne_bot_iff _).mp hne_bot
  have hMy : M.toEuclideanLin y = ZU.toEuclideanLin u := by
    rw [← hZUC, toEuclideanLin_mul_apply, hy]
  have hMy_norm : ‖M.toEuclideanLin y‖ = ‖u‖ := by rw [hMy, isometry_toEuclideanLin hZU_orth]
  have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne)
  have hZUA : ZUᵀ * (A_hatᵀ * A_hat) * ZU = Matrix.diagonal μ := by
    calc ZUᵀ * (A_hatᵀ * A_hat) * ZU = U_Hᵀ * ritzGram (A_hatᵀ * A_hat) Z * U_H := by
          simp only [ZU, ritzGram_def, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Matrix.diagonal μ := hUH_diag
  have hA_quad : ‖A_hat.toEuclideanLin (M.toEuclideanLin y)‖ ^ 2 =
      ∑ s : Fin p, μ s * u.ofLp s ^ 2 := by
    rw [hMy, ← toEuclideanLin_mul_apply A_hat ZU, ← inner_transpose_mul_self (A_hat * ZU) u]
    have hprod : (A_hat * ZU)ᵀ * (A_hat * ZU) = Matrix.diagonal μ := by
      rw [Matrix.transpose_mul, ← hZUA]; simp only [Matrix.mul_assoc]
    rw [hprod, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    change (Matrix.diagonal μ *ᵥ u.ofLp) s * starRingEnd ℝ (u.ofLp s) = μ s * u.ofLp s ^ 2
    rw [Matrix.mulVec_diagonal, conj_trivial]; ring
  have hu_zero_lt (s : Fin p) (hs : s.1 < i.1) : u.ofLp s = 0 := by
    rw [← hv]; change ∑ b : Fin (p - i.1), J s b * v.ofLp b = 0
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hne : s ≠ segEmb i.1 (p - i.1) (by omega) b := fun heq ↦ by
      have := congrArg Fin.val heq; simp only [segEmb_apply] at this; omega
    simp [J, subCols_apply, Matrix.one_apply_ne hne]
  have hsum_le : ∑ s : Fin p, μ s * u.ofLp s ^ 2 ≤ μ i * ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    by_cases hsi : s.1 < i.1
    · rw [hu_zero_lt s hsi]; simp
    · exact mul_le_mul_of_nonneg_right (hμ_anti (Fin.le_def.mpr (Nat.le_of_not_lt hsi)))
        (sq_nonneg _)
  have hcomb : c * ‖u‖ ^ 2 ≤ μ i * ‖u‖ ^ 2 := by
    have h1 := hc y; rw [hMy_norm, hA_quad] at h1; exact h1.trans hsum_le
  exact le_of_mul_le_mul_right hcomb hu_pos
private lemma step_count_eps0_le {ε γ : ℝ} (hγ : 0 ≤ γ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let ε₀ := min ε (1 / 2)
    10 / Real.sqrt ε₀ * (Real.log (1 / ε₀) + Real.log (1 + γ) + 1) ≤
      30 / Real.sqrt ε * (Real.log (1 / ε) + Real.log (1 + γ) + 1) := by
  intro ε₀
  have hlog_γ : 0 ≤ Real.log (1 + γ) := Real.log_nonneg (by linarith)
  have hlog_ε : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
  have hs_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
  by_cases hle : ε ≤ 1 / 2
  · have hε0_eq : ε₀ = ε := min_eq_left hle
    rw [hε0_eq]; refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    exact div_le_div_of_nonneg_right (by norm_num) hs_pos.le
  · have hε0_eq : ε₀ = 1 / 2 := min_eq_right (le_of_not_ge hle)
    rw [hε0_eq]
    have h10_le : 10 / Real.sqrt (1 / 2 : ℝ) ≤ 15 / Real.sqrt ε := by
      have hsqrt_half : (2 / 3 : ℝ) ≤ Real.sqrt (1 / 2 : ℝ) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 3)]; exact Real.sqrt_le_sqrt (by norm_num)
      have hsqrt_le1 : Real.sqrt ε ≤ 1 := by simpa using Real.sqrt_le_sqrt hε1
      calc 10 / Real.sqrt (1 / 2 : ℝ) ≤ 10 / (2 / 3 : ℝ) :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsqrt_half
        _ = 15 / 1 := by norm_num
        _ ≤ 15 / Real.sqrt ε := div_le_div_of_nonneg_left (by norm_num) hs_pos hsqrt_le1
    have hlog2 : Real.log (1 / (1 / 2 : ℝ)) ≤ 1 := by
      rw [show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num]
      exact (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])
    have hsum_le : Real.log (1 / (1 / 2 : ℝ)) + Real.log (1 + γ) + 1 ≤
        2 * (Real.log (1 / ε) + Real.log (1 + γ) + 1) := by linarith
    calc 10 / Real.sqrt (1 / 2 : ℝ) * (Real.log (1 / (1 / 2 : ℝ)) + Real.log (1 + γ) + 1)
        ≤ (15 / Real.sqrt ε) * (2 * (Real.log (1 / ε) + Real.log (1 + γ) + 1)) :=
          mul_le_mul h10_le hsum_le
            (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 1 / (1 / 2))])
            (by positivity)
      _ = 30 / Real.sqrt ε * (Real.log (1 / ε) + Real.log (1 + γ) + 1) := by ring
private lemma subCols_part3_eq_one {n k r : ℕ} {E : Matrix (Fin n) (Fin n) ℝ}
    (hrk : r ≤ k) (hkn : k ≤ n) (hEEt : E * Eᵀ = 1) :
    subCols E (segEmb 0 r (by omega)) * (subCols E (segEmb 0 r (by omega)))ᵀ +
      subCols E (segEmb r (k - r) (by omega)) * (subCols E (segEmb r (k - r) (by omega)))ᵀ +
      subCols E (segEmb k (n - k) (by omega)) *
        (subCols E (segEmb k (n - k) (by omega)))ᵀ = 1 := by
  have h1 := subCols_seg_mul_transpose_add E (by omega : 0 + r ≤ n)
    (by omega : 0 + (r + (k - r)) ≤ n)
  simp only [zero_add] at h1
  rw [h1.trans (subCols_seg_congr_len E (Nat.add_sub_of_le hrk) _ (by omega : 0 + k ≤ n)),
    subCols_seg_two_mul_transpose E hkn (by omega) (by omega), hEEt]
end InternalHelpers
/-! ### 2. Main Deterministic Low-Rank Krylov Approximation Theorem -/
section MainLowRankTheorem
private lemma meyer_frob_bound_aux {N n b d ℓ p k r : ℕ}
    (hd : 1 ≤ d) (hdℓ : d + 1 ≤ ℓ) (hrk : r ≤ k) (hkn : k ≤ n) (hkp : k ≤ p) (hk_lt_n : k < n)
    (A_hat : Matrix (Fin N) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin b) ℝ)
    {Q : Matrix (Fin n) (Fin k) ℝ} (hQ : Qᵀ * Q = 1)
    {Z : Matrix (Fin n) (Fin p) ℝ} (hZ : Zᵀ * Z = 1)
    (hZ_range : LinearMap.range Z.toEuclideanLin = blockKrylovSubspace (A_hatᵀ * A_hat) Ω ℓ)
    (hgap : (LinearMap.range Q.toEuclideanLin).directedProjectionGap
      (blockKrylovSubspace (A_hatᵀ * A_hat) Ω d) < 1)
    {γ ε ε₀ δ₁ : ℝ} (hγ : 0 ≤ γ)
    (htan : Real.tan ((LinearMap.range Q.toEuclideanLin).principalAngles
      (blockKrylovSubspace (A_hatᵀ * A_hat) Ω d) 0) ≤ γ)
    (hε₀_pos : 0 < ε₀) (hε₀_half : ε₀ ≤ 1 / 2) (hε₀_le : ε₀ ≤ ε)
    (hδ₁_eq : γ / chebReal (ℓ - d - 1) (1 + ε₀) = δ₁) (hδ₁_nn : 0 ≤ δ₁) (hδ₁_le : δ₁ ≤ ε₀ ^ 2 / 64)
    {E : Matrix (Fin n) (Fin n) ℝ} (hEtE : Eᵀ * E = 1) (hEEt : E * Eᵀ = 1)
    (hEQ : ∀ i : Fin k, E.col (Fin.castLE hkn i) = Q.col i)
    {sv : ℕ → ℝ} (hsv_eq : ∀ j, (A_hat.toEuclideanLin.singularValues j) ^ 2 = sv j)
    (hsv_anti : ∀ i j, i ≤ j → sv j ≤ sv i)
    (hEtAE : Eᵀ * (A_hatᵀ * A_hat) * E = Matrix.diagonal (fun j : Fin n ↦ sv j.1))
    (hlam_k_pos : 0 < sv k) (hr_iff : ∀ j : Fin n, (1 + ε₀ / 2) * sv k < sv j.1 ↔ j.1 < r)
    {X₁ : Matrix (Fin n) (Fin r) ℝ}
    (hX₁_mem : ∀ a : Fin r, WithLp.toLp 2 (X₁.col a) ∈ LinearMap.range Z.toEuclideanLin)
    (hX₁_top : (subCols E (segEmb 0 r (by omega)))ᵀ * X₁ = 1)
    (hX₁_mid : (subCols E (segEmb r (k - r) (by omega)))ᵀ * X₁ = 0)
    {S_tail : Matrix (Fin (n - k)) (Fin r) ℝ}
    (hQt_X₁' : (subCols E (segEmb k (n - k) (by omega)))ᵀ * X₁ =
      Matrix.diagonal (fun c ↦ Real.sqrt (sv (segEmb k (n - k) (n := n) (by omega) c).1)) *
        S_tail)
    (hS_Dsqrt1 : Matrix.l2OpNorm (S_tail *
      Matrix.diagonal (fun a : Fin r ↦ Real.sqrt (sv (Fin.castLE (hrk.trans hkn) a).1))) ≤ δ₁) :
    let V := topRitzVectors (A_hatᵀ * A_hat) (isHermitian_transpose_mul_self A_hat) Z hkp
    ‖A_hat - A_hat * V * Vᵀ‖ ≤ (1 + ε) * ‖A_hat - A_hat.truncatedSVD k‖ := by
  intro V; let hA := isHermitian_transpose_mul_self A_hat
  let lam : Fin n → ℝ := fun j ↦ sv j.1; let lam_k : ℝ := sv k
  have hlam0 (j : Fin n) : 0 ≤ lam j := by dsimp only [lam]; rw [← hsv_eq]; exact sq_nonneg _
  have hEtAE' : Eᵀ * (A_hatᵀ * A_hat) * E = Matrix.diagonal lam := hEtAE
  have hsqrt_pos : 0 < Real.sqrt lam_k := Real.sqrt_pos.mpr hlam_k_pos
  have hsqrt_ne : Real.sqrt lam_k ≠ 0 := hsqrt_pos.ne'; have hlam_k_ne : lam_k ≠ 0 := hlam_k_pos.ne'
  let f₁ : Fin r ↪ Fin k := ⟨Fin.castLE hrk, Fin.castLE_injective hrk⟩
  have hf₁_trans : f₁.trans (castLEEmb hkn) = segEmb 0 r (by omega) := by
    ext a; simp [f₁, segEmb_apply]
  let Q₁ := subCols E (segEmb 0 r (by omega)); let Q_mid := subCols E (segEmb r (k - r) (by omega))
  let Q_tail := subCols E (segEmb k (n - k) (by omega))
  let D_sqrt1 := Matrix.diagonal fun a : Fin r ↦ Real.sqrt (lam (Fin.castLE (hrk.trans hkn) a))
  let D₁ := Matrix.diagonal fun a : Fin r ↦ lam (Fin.castLE (hrk.trans hkn) a)
  let D_sqrt_tail :=
    Matrix.diagonal fun c : Fin (n - k) ↦ Real.sqrt (lam (segEmb k (n - k) (by omega) c))
  have hE_part3 : Q₁ * Q₁ᵀ + Q_mid * Q_midᵀ + Q_tail * Q_tailᵀ = 1 :=
    subCols_part3_eq_one hrk hkn hEEt
  let lam_bd₂ : ℝ := lam_k / (1 + ε₀ / 2)
  have hlam_bd₂_pos : 0 < lam_bd₂ := div_pos hlam_k_pos (by linarith)
  let k₂ := (Finset.univ.filter fun j : Fin n ↦ lam_bd₂ < sv j.1).card
  obtain ⟨hk₂_n, hk₂_iff⟩ := antitone_filter_gt_iff_lt_card hsv_anti lam_bd₂
  have hk_lt_k₂ : k < k₂ := (hk₂_iff ⟨k, hk_lt_n⟩).mp (by
    dsimp only [lam_bd₂, lam_k]; rw [div_lt_iff₀ (by linarith)]
    nlinarith only [hlam_k_pos, hε₀_pos])
  let s := k - r; let m₂ := k₂ - r
  have hsm₂ : s ≤ m₂ := by omega
  let f₂ : Fin s ↪ Fin k := segEmb r s (by omega)
  have hf₂_trans : f₂.trans (castLEEmb hkn) = segEmb r s (by omega) := by
    ext a; simp [f₂, segEmb_apply]
  obtain ⟨X₂, hX₂_K, hX₂_mid0, hX₂_orth0, hX₂_far_gen⟩ :=
    cheb_poly_lift hd hdℓ hkn hQ hEtE hEEt hEQ hlam0 hEtAE hgap hγ htan hlam_bd₂_pos f₂
      (fun a ↦ (div_le_self hlam_k_pos.le (by linarith)).trans
        (hsv_anti (Fin.castLE hkn (f₂ a)).1 k (by simp [f₂, segEmb_apply]; omega)))
  have hX₂_mem (a : Fin s) : WithLp.toLp 2 (X₂.col a) ∈ LinearMap.range Z.toEuclideanLin := by
    rw [hZ_range]; exact hX₂_K a
  let Q₂ := subCols E (segEmb r m₂ (by omega))
  let Q_far := subCols E (segEmb k₂ (n - k₂) (by omega))
  have hX₂_mid : Q_midᵀ * X₂ = 1 := by simpa only [Q_mid, s, hf₂_trans] using hX₂_mid0
  have hX₂_top : Q₁ᵀ * X₂ = 0 := by
    simpa only [Q₁, hf₁_trans] using hX₂_orth0 f₁ (fun b a ↦ by
      intro heq; have := congrArg Fin.val heq; simp [f₁, f₂, segEmb_apply] at this; omega)
  obtain ⟨S_far, hQfar_X₂, hS_far_bd⟩ :=
    hX₂_far_gen (segEmb k₂ (n - k₂) (by omega)) (fun c ↦ by simp [segEmb_apply]; omega)
      (fun c ↦ le_of_not_gt fun hgt ↦ by
        have := (hk₂_iff _).mp hgt; rw [segEmb_apply] at this; omega)
      (x_cheb := 1 + ε₀) (by linarith)
      (fun a ↦ by
        have hge_k : lam_k ≤ lam (Fin.castLE hkn (f₂ a)) :=
          hsv_anti (Fin.castLE hkn (f₂ a)).1 k (by simp [f₂, segEmb_apply]; omega)
        have hdiv : 1 + ε₀ / 2 ≤ lam (Fin.castLE hkn (f₂ a)) / lam_bd₂ := by
          dsimp only [lam_bd₂]
          rw [le_div_iff₀ hlam_bd₂_pos, mul_div_cancel₀ _ (by linarith)]; exact hge_k
        linarith [show 2 * lam (Fin.castLE hkn (f₂ a)) / lam_bd₂ =
          2 * (lam (Fin.castLE hkn (f₂ a)) / lam_bd₂) by ring])
  have hS_far_norm : Matrix.l2OpNorm S_far ≤ δ₁ / Real.sqrt lam_k := by
    have h := hS_far_bd (fun _ ↦ 1) (1 / lam_k) (by positivity) fun a ↦ by
      rw [abs_one]
      exact one_div_le_one_div_of_le hlam_k_pos
        (hsv_anti (Fin.castLE hkn (f₂ a)).1 k (by simp [f₂, segEmb_apply]; omega))
    rw [hδ₁_eq] at h; simpa only [Matrix.diagonal_one, Matrix.mul_one] using h.trans
      (by
        have hbd_le : Real.sqrt lam_bd₂ ≤ Real.sqrt lam_k :=
          Real.sqrt_le_sqrt (div_le_self hlam_k_pos.le (by linarith))
        calc Real.sqrt lam_bd₂ * δ₁ * (1 / lam_k)
            ≤ Real.sqrt lam_k * δ₁ * (1 / lam_k) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbd_le hδ₁_nn)
                (by positivity)
          _ = δ₁ / Real.sqrt lam_k := by
              rw [eq_div_iff hsqrt_ne]
              calc Real.sqrt lam_k * δ₁ * (1 / lam_k) * Real.sqrt lam_k
                  = δ₁ * ((Real.sqrt lam_k * Real.sqrt lam_k) / lam_k) := by ring
                _ = δ₁ := by rw [Real.mul_self_sqrt hlam_k_pos.le, div_self hlam_k_ne, mul_one])
  let C₂ : Matrix (Fin m₂) (Fin s) ℝ := Q₂ᵀ * X₂
  have hC₂_norm_lb (u : EuclideanSpace ℝ (Fin s)) : ‖u‖ ≤ ‖C₂.toEuclideanLin u‖ := by
    let J_s := subCols (1 : Matrix (Fin m₂) (Fin m₂) ℝ) (segEmb 0 s (by omega))
    have hJs_C₂ : J_sᵀ * C₂ = 1 := by
      have hQ₂_Js : Q₂ * J_s = Q_mid := by
        ext row a; simp only [Matrix.mul_apply, Q₂, J_s, Q_mid, subCols_apply, Matrix.one_apply,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        congr 1; ext; simp [segEmb_apply]
      calc J_sᵀ * C₂ = (Q₂ * J_s)ᵀ * X₂ := by
            simp only [C₂, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hQ₂_Js, hX₂_mid]
    have hJs_norm : Matrix.l2OpNorm J_sᵀ ≤ 1 :=
      l2OpNorm_transpose_le_one (subCols_transpose_mul_self (by simp) _)
    calc ‖u‖ = ‖(J_sᵀ * C₂).toEuclideanLin u‖ := by rw [hJs_C₂, toEuclideanLin_one_apply]
      _ = ‖J_sᵀ.toEuclideanLin (C₂.toEuclideanLin u)‖ := by rw [toEuclideanLin_mul_apply]
      _ ≤ Matrix.l2OpNorm J_sᵀ * ‖C₂.toEuclideanLin u‖ := norm_toEuclideanLin_le_l2OpNorm _ _
      _ ≤ 1 * ‖C₂.toEuclideanLin u‖ :=
        mul_le_mul_of_nonneg_right hJs_norm (norm_nonneg _)
      _ = ‖C₂.toEuclideanLin u‖ := one_mul _
  have hC₂_inj : Function.Injective C₂.toEuclideanLin := fun a b hab ↦ sub_eq_zero.mp <|
    norm_le_zero_iff.mp
      ((hC₂_norm_lb (a - b)).trans_eq (by rw [map_sub, hab, sub_self, norm_zero]))
  have hdimC₂ : Module.finrank ℝ (LinearMap.range C₂.toEuclideanLin) = s := by
    simpa [finrank_euclideanSpace_fin] using LinearMap.finrank_range_of_inj hC₂_inj
  obtain ⟨U₂, hU₂tU₂, hU₂_rng⟩ :=
    exists_orthonormalMatrix_range_eq_of_finrank (LinearMap.range C₂.toEuclideanLin) hdimC₂
  let R₂ : Matrix (Fin s) (Fin s) ℝ := U₂ᵀ * C₂
  have hU₂_R₂ : U₂ * R₂ = C₂ := mul_transpose_mul_eq_self_of_range hU₂tU₂ fun a ↦ by
    rw [hU₂_rng, ← toEuclideanLin_single_eq_toLp_col]; exact ⟨EuclideanSpace.single a 1, rfl⟩
  obtain ⟨R₂_inv, hR₂_mul, hR₂_inv_norm⟩ := exists_right_inv_of_norm_le R₂ fun u ↦ by
    calc ‖u‖ ≤ ‖C₂.toEuclideanLin u‖ := hC₂_norm_lb u
      _ = ‖U₂.toEuclideanLin (R₂.toEuclideanLin u)‖ := by rw [← hU₂_R₂, toEuclideanLin_mul_apply]
      _ = ‖R₂.toEuclideanLin u‖ := isometry_toEuclideanLin hU₂tU₂ _
  let Y₂ : Matrix (Fin n) (Fin s) ℝ := X₂ * R₂_inv
  have hY₂_mem (a : Fin s) : WithLp.toLp 2 (Y₂.col a) ∈ LinearMap.range Z.toEuclideanLin := by
    have hcol : WithLp.toLp 2 (Y₂.col a) = ∑ b : Fin s, R₂_inv b a • WithLp.toLp 2 (X₂.col b) := by
      ext row; simp [Y₂, Matrix.col_apply, Matrix.mul_apply, mul_comm]
    rw [hcol]; exact Submodule.sum_mem _ fun b _ ↦ Submodule.smul_mem _ _ (hX₂_mem b)
  have hQ₁_Y₂ : Q₁ᵀ * Y₂ = 0 := by
    dsimp only [Y₂]; rw [← Matrix.mul_assoc, hX₂_top, Matrix.zero_mul]
  have hQ₂_Y₂ : Q₂ᵀ * Y₂ = U₂ := by
    dsimp only [Y₂]; rw [← Matrix.mul_assoc, show Q₂ᵀ * X₂ = U₂ * R₂ from hU₂_R₂.symm,
      Matrix.mul_assoc, hR₂_mul, Matrix.mul_one]
  have hE_part_k₂ : Q₁ * Q₁ᵀ + Q₂ * Q₂ᵀ + Q_far * Q_farᵀ = 1 := by
    have h1 := subCols_seg_mul_transpose_add E (by omega : 0 + r ≤ n)
      (by omega : 0 + (r + m₂) ≤ n)
    simp only [zero_add] at h1
    have h1' := h1.trans
      (subCols_seg_congr_len E (show r + m₂ = k₂ by omega) _ (by omega : 0 + k₂ ≤ n))
    rw [h1', subCols_seg_two_mul_transpose E hk₂_n (by omega) (by omega), hEEt]
  let Δ_F : ℝ := ‖A_hat - A_hat.truncatedSVD k‖
  have hΔ_sq : Δ_F ^ 2 = ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j.1), lam j := by
    simpa only [hsv_eq, lam] using frobenius_norm_sub_truncatedSVD_sq_eq_sum A_hat k
  let W_cols : Matrix (Fin n) (Fin (r + s)) ℝ :=
    (Matrix.fromCols X₁ Y₂).submatrix id finSumFinEquiv.symm
  let W_sub := LinearMap.range W_cols.toEuclideanLin
  have hW_le_Z : W_sub ≤ LinearMap.range Z.toEuclideanLin := by
    rintro _ ⟨u, rfl⟩
    have hsum : W_cols.toEuclideanLin u =
        ∑ c : Fin (r + s), u.ofLp c • WithLp.toLp 2 (W_cols.col c) := by
      ext row; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.col_apply, mul_comm]
    rw [hsum]; refine Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ ?_
    rcases hc : finSumFinEquiv.symm c with a | b
    · have hcol : W_cols.col c = X₁.col a := by ext row; simp [W_cols, hc]
      rw [hcol]; exact hX₁_mem a
    · have hcol : W_cols.col c = Y₂.col b := by ext row; simp [W_cols, hc]
      rw [hcol]; exact hY₂_mem b
  obtain ⟨B_F, hBF_orth, hBF_rng⟩ := exists_orthonormalMatrix_range_eq W_sub
  have hBF_rank : Module.finrank ℝ W_sub ≤ k :=
    (LinearMap.finrank_range_le W_cols.toEuclideanLin).trans
      (by rw [finrank_euclideanSpace_fin]; omega)
  have hBF_mem (c) : WithLp.toLp 2 (B_F.col c) ∈ LinearMap.range Z.toEuclideanLin := by
    have hm : WithLp.toLp 2 (B_F.col c) ∈ LinearMap.range B_F.toEuclideanLin := by
      rw [← toEuclideanLin_single_eq_toLp_col]; exact ⟨EuclideanSpace.single c 1, rfl⟩
    rw [hBF_rng] at hm; exact hW_le_Z hm
  let M_Ft : Matrix (Fin n) (Fin N) ℝ := X₁ * (Q₁ᵀ * A_hatᵀ) + Y₂ * (U₂ᵀ * (Q₂ᵀ * A_hatᵀ))
  let M_F : Matrix (Fin N) (Fin n) ℝ := M_Ftᵀ
  have hMF_rows (j : Fin N) : WithLp.toLp 2 (M_Fᵀ.col j) ∈ LinearMap.range B_F.toEuclideanLin := by
    rw [hBF_rng, show M_Fᵀ = M_Ft by simp [M_F], ← toEuclideanLin_single_eq_toLp_col M_Ft j]
    let u₁ := (Q₁ᵀ * A_hatᵀ).toEuclideanLin (EuclideanSpace.single j 1)
    let u₂ := (U₂ᵀ * (Q₂ᵀ * A_hatᵀ)).toEuclideanLin (EuclideanSpace.single j 1)
    refine ⟨WithLp.toLp 2 fun c ↦ match finSumFinEquiv.symm c with
      | Sum.inl a => u₁.ofLp a | Sum.inr b => u₂.ofLp b, ?_⟩
    dsimp only [M_Ft]
    rw [map_add, LinearMap.add_apply, toEuclideanLin_mul_apply X₁, toEuclideanLin_mul_apply Y₂]
    ext row
    change ∑ c : Fin (r + s), W_cols row c * _ =
      (X₁.toEuclideanLin u₁ + Y₂.toEuclideanLin u₂).ofLp row
    rw [← finSumFinEquiv.sum_comp]
    simp [W_cols, Fintype.sum_sum_type, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct]
  have hV_le_MF : ‖A_hat - A_hat * V * Vᵀ‖ ≤ ‖A_hat - M_F‖ :=
    (frobenius_norm_sub_topRitzVectors_le_of_range_le A_hat hA hZ hkp hBF_rank hBF_orth
      hBF_mem).trans (frobenius_norm_sub_proj_le_of_range_transpose_le A_hat hBF_orth hMF_rows)
  have hX₁_decomp : X₁ = Q₁ + Q_tail * (Q_tailᵀ * X₁) := by
    calc X₁ = (Q₁ * Q₁ᵀ + Q_mid * Q_midᵀ + Q_tail * Q_tailᵀ) * X₁ := by
          rw [hE_part3, Matrix.one_mul]
      _ = Q₁ * (Q₁ᵀ * X₁) + Q_mid * (Q_midᵀ * X₁) + Q_tail * (Q_tailᵀ * X₁) := by
          simp only [Matrix.add_mul, Matrix.mul_assoc]
      _ = Q₁ + Q_tail * (Q_tailᵀ * X₁) := by
          rw [hX₁_top, hX₁_mid, Matrix.mul_one, Matrix.mul_zero, add_zero]
  have hY₂_decomp : Y₂ = Q₂ * U₂ + Q_far * (Q_farᵀ * Y₂) := by
    calc Y₂ = (Q₁ * Q₁ᵀ + Q₂ * Q₂ᵀ + Q_far * Q_farᵀ) * Y₂ := by
          rw [hE_part_k₂, Matrix.one_mul]
      _ = Q₁ * (Q₁ᵀ * Y₂) + Q₂ * (Q₂ᵀ * Y₂) + Q_far * (Q_farᵀ * Y₂) := by
          simp only [Matrix.add_mul, Matrix.mul_assoc]
      _ = Q₂ * U₂ + Q_far * (Q_farᵀ * Y₂) := by rw [hQ₁_Y₂, hQ₂_Y₂, Matrix.mul_zero, zero_add]
  let P₀ := Q₂ * ((1 - U₂ * U₂ᵀ) * (Q₂ᵀ * A_hatᵀ)) + Q_far * (Q_farᵀ * A_hatᵀ)
  let P₁ := Q_tail * ((Q_tailᵀ * X₁) * (Q₁ᵀ * A_hatᵀ))
  let P₂ := Q_far * ((Q_farᵀ * Y₂) * (U₂ᵀ * (Q₂ᵀ * A_hatᵀ)))
  have hdiff_eq : A_hatᵀ - M_Ft = P₀ - P₁ - P₂ := by
    have hAt : A_hatᵀ = Q₁ * (Q₁ᵀ * A_hatᵀ) + Q₂ * (Q₂ᵀ * A_hatᵀ) + Q_far * (Q_farᵀ * A_hatᵀ) := by
      calc A_hatᵀ = (Q₁ * Q₁ᵀ + Q₂ * Q₂ᵀ + Q_far * Q_farᵀ) * A_hatᵀ := by
            rw [hE_part_k₂, Matrix.one_mul]
        _ = _ := by simp only [Matrix.add_mul, Matrix.mul_assoc]
    conv_lhs => rw [hAt]; dsimp only [M_Ft]; rw [hX₁_decomp, hY₂_decomp]
    dsimp only [P₀, P₁, P₂]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.add_mul, Matrix.mul_assoc]
    abel
  have hQ₂_diag : Q₂ᵀ * (A_hatᵀ * A_hat) * Q₂ =
      Matrix.diagonal (fun c ↦ lam (segEmb r m₂ (by omega) c)) := by
    rw [Matrix.mul_assoc, mul_subCols_of_diagonal hEEt hEtAE', ← Matrix.mul_assoc,
      subCols_transpose_mul_self hEtE, Matrix.one_mul]
  have hP₀_le : ‖P₀‖ ≤ (1 + ε₀ / 2) * Δ_F := by
    have hQ₂_far : Q₂ᵀ * Q_far = 0 :=
      subCols_transpose_mul_disjoint hEtE fun a b ↦ by
        intro heq; have := congrArg Fin.val heq; simp [segEmb_apply] at this; omega
    have hsq := frobenius_norm_orth_add_sq (subCols_transpose_mul_self hEtE _)
      (subCols_transpose_mul_self hEtE _) hQ₂_far
      ((1 - U₂ * U₂ᵀ) * (Q₂ᵀ * A_hatᵀ)) (Q_farᵀ * A_hatᵀ)
    have hcompl_le := frobenius_norm_proj_compl_mul_le A_hat hQ₂_diag
      (lamMax := (1 + ε₀ / 2) * lam_k) (fun c ↦ le_of_not_gt fun hgt ↦ by
        have := (hr_iff _).mp hgt; rw [segEmb_apply] at this; omega) hU₂tU₂ hsm₂
    have hms : m₂ - s = k₂ - k := by omega
    rw [hms] at hcompl_le
    have hnear_sum : (1 + ε₀ / 2) * lam_k * ((k₂ - k : ℕ) : ℝ) ≤
        (1 + ε₀ / 2) ^ 2 *
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j.1 ∧ j.1 < k₂), lam j := by
      have hcard : (Finset.univ.filter (fun j : Fin n ↦ k ≤ j.1 ∧ j.1 < k₂)).card = k₂ - k := by
        have hbij : (Finset.univ.filter (fun j : Fin n ↦ k ≤ j.1 ∧ j.1 < k₂)).card =
            (Finset.univ : Finset (Fin (k₂ - k))).card :=
          Finset.card_bij (fun j hj ↦ ⟨j.1 - k, by have := (Finset.mem_filter.mp hj).2; omega⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun j₁ hj₁ j₂ hj₂ h ↦ Fin.ext (by
              have := (Finset.mem_filter.mp hj₁).2; have := (Finset.mem_filter.mp hj₂).2
              have := congrArg Fin.val h; dsimp at this; omega))
            (fun c _ ↦ ⟨⟨k + c.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
        rw [hbij, Finset.card_univ, Fintype.card_fin]
      rw [← hcard, ← nsmul_eq_mul', ← Finset.sum_const, Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hgt : lam_bd₂ < lam j := (hk₂_iff j).mpr (Finset.mem_filter.mp hj).2.2
      have hlk : lam_k < (1 + ε₀ / 2) * lam j := by
        dsimp only [lam_bd₂] at hgt; rwa [div_lt_iff₀ (by linarith), mul_comm] at hgt
      rw [sq, mul_assoc]; exact mul_le_mul_of_nonneg_left hlk.le (by linarith)
    have hfar_sq : ‖Q_farᵀ * A_hatᵀ‖ ^ 2 =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k₂ ≤ j.1), lam j := by
      rw [← frobenius_norm_transpose (Q_farᵀ * A_hatᵀ), Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.transpose_transpose]; dsimp only [Q_far]
      rw [frobenius_norm_mul_subCols_sq A_hat hEtE hEEt hEtAE']
      exact Finset.sum_bij (fun c _ ↦ segEmb k₂ (n - k₂) (by omega) c)
        (fun c _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [segEmb_apply]⟩)
        (fun _ _ _ _ h ↦ (segEmb k₂ (n - k₂) (by omega)).injective h)
        (fun j hj ↦ ⟨⟨j.1 - k₂, by have := (Finset.mem_filter.mp hj).2; omega⟩, Finset.mem_univ _,
          Fin.ext (by simp [segEmb_apply]; have := (Finset.mem_filter.mp hj).2; omega)⟩)
        (fun _ _ ↦ rfl)
    have hsplit_Δ : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j.1 ∧ j.1 < k₂), lam j +
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k₂ ≤ j.1), lam j = Δ_F ^ 2 := by
      rw [hΔ_sq, ← Finset.sum_filter_add_sum_filter_not
        (Finset.univ.filter fun j : Fin n ↦ k ≤ j.1) (fun j : Fin n ↦ j.1 < k₂)]
      congr 1
      · refine Finset.sum_congr (by ext j; simp) (fun _ _ ↦ rfl)
      · refine Finset.sum_congr (by ext j; simp; omega) (fun _ _ ↦ rfl)
    have hP₀_sq : ‖P₀‖ ^ 2 ≤ ((1 + ε₀ / 2) * Δ_F) ^ 2 := by
      have hfar_mul : ‖Q_farᵀ * A_hatᵀ‖ ^ 2 ≤
          (1 + ε₀ / 2) ^ 2 * ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k₂ ≤ j.1), lam j := by
        rw [hfar_sq]
        exact le_mul_of_one_le_left
          (Finset.sum_nonneg fun j _ ↦ hlam0 j) (by nlinarith only [hε₀_pos])
      calc ‖P₀‖ ^ 2
          ≤ (1 + ε₀ / 2) ^ 2 *
              (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j.1 ∧ j.1 < k₂), lam j +
                ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k₂ ≤ j.1), lam j) := by
            linarith [hsq, hcompl_le, hnear_sum, hfar_mul]
        _ = ((1 + ε₀ / 2) * Δ_F) ^ 2 := by rw [hsplit_Δ, mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hP₀_sq
  have hP₁_le : ‖P₁‖ ≤ δ₁ * Δ_F := by
    have hQ₁_diag : Q₁ᵀ * (A_hatᵀ * A_hat) * Q₁ = D₁ := by
      rw [Matrix.mul_assoc, mul_subCols_of_diagonal hEEt hEtAE', ← Matrix.mul_assoc,
        subCols_transpose_mul_self hEtE, Matrix.one_mul]
      exact congrArg Matrix.diagonal
        (funext fun a ↦ congrArg lam (Fin.ext (by simp [segEmb_apply])))
    have hDst_frob : ‖D_sqrt_tail‖ = Δ_F := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [frobenius_norm_diagonal_sqrt_sq (fun _ ↦ hlam0 _), hΔ_sq]
      exact Finset.sum_bij (fun c _ ↦ segEmb k (n - k) (by omega) c)
        (fun c _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [segEmb_apply]⟩)
        (fun _ _ _ _ h ↦ (segEmb k (n - k) (by omega)).injective h)
        (fun j hj ↦ ⟨⟨j.1 - k, by have := (Finset.mem_filter.mp hj).2; omega⟩, Finset.mem_univ _,
          Fin.ext (by simp [segEmb_apply]; have := (Finset.mem_filter.mp hj).2; omega)⟩)
        (fun _ _ ↦ rfl)
    rw [frobenius_norm_orth_left_mul (subCols_transpose_mul_self hEtE _),
      frobenius_norm_mul_of_transpose_mul_self_eq_diagonal A_hat (fun _ ↦ hlam0 _) hQ₁_diag,
      show (Q_tailᵀ * X₁) * D_sqrt1 = D_sqrt_tail * (S_tail * D_sqrt1) by
        rw [hQt_X₁', Matrix.mul_assoc]]
    exact (frobenius_norm_mul_right_le _ _).trans
      (by rw [hDst_frob, mul_comm]; exact mul_le_mul_of_nonneg_right hS_Dsqrt1 (norm_nonneg _))
  have hP₂_le : ‖P₂‖ ≤ 2 * δ₁ * Δ_F := by
    let D_sqrt_far :=
      Matrix.diagonal fun c : Fin (n - k₂) ↦ Real.sqrt (lam (segEmb k₂ (n - k₂) (by omega) c))
    have hDsf_frob : ‖D_sqrt_far‖ ≤ Δ_F := by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [frobenius_norm_diagonal_sqrt_sq (fun _ ↦ hlam0 _), hΔ_sq]
      have hsub_sum : ∑ c : Fin (n - k₂), lam (segEmb k₂ (n - k₂) (by omega) c) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k₂ ≤ j.1), lam j :=
        Finset.sum_bij (fun c _ ↦ segEmb k₂ (n - k₂) (by omega) c)
          (fun c _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [segEmb_apply]⟩)
          (fun _ _ _ _ h ↦ (segEmb k₂ (n - k₂) (by omega)).injective h)
          (fun j hj ↦ ⟨⟨j.1 - k₂, by have := (Finset.mem_filter.mp hj).2; omega⟩, Finset.mem_univ _,
            Fin.ext (by simp [segEmb_apply]; have := (Finset.mem_filter.mp hj).2; omega)⟩)
          (fun _ _ ↦ rfl)
      rw [hsub_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hk_lt_k₂.le.trans (Finset.mem_filter.mp hj).2⟩) (fun j _ _ ↦ hlam0 j)
    have hQ₂A_norm : Matrix.l2OpNorm (Q₂ᵀ * A_hatᵀ) ≤ 2 * Real.sqrt lam_k := by
      rw [show Q₂ᵀ * A_hatᵀ = (A_hat * Q₂)ᵀ by simp, Matrix.l2OpNorm_transpose]
      refine l2OpNorm_le_of_forall_norm_toEuclideanLin _ (by positivity) fun x ↦ ?_
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      have hprod : (A_hat * Q₂)ᵀ * (A_hat * Q₂) =
          Matrix.diagonal (fun c ↦ lam (segEmb r m₂ (by omega) c)) := by
        rw [Matrix.transpose_mul, ← hQ₂_diag]; simp only [Matrix.mul_assoc]
      rw [← inner_transpose_mul_self (A_hat * Q₂) x, hprod, PiLp.inner_apply, mul_pow, mul_pow,
        Real.sq_sqrt hlam_k_pos.le, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun c _ ↦ ?_
      change (Matrix.diagonal _ *ᵥ x.ofLp) c * starRingEnd ℝ (x.ofLp c) ≤ _
      rw [Matrix.mulVec_diagonal, conj_trivial, Real.norm_eq_abs, sq_abs]
      have hle_c : lam (segEmb r m₂ (by omega) c) ≤ (2 : ℝ) ^ 2 * lam_k := by
        have h1 : lam (segEmb r m₂ (by omega) c) ≤ (1 + ε₀ / 2) * lam_k :=
          le_of_not_gt fun hgt ↦ by
            have := (hr_iff _).mp hgt; rw [segEmb_apply] at this; omega
        nlinarith only [h1, hε₀_half, hlam_k_pos]
      rw [mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_right hle_c (sq_nonneg _)
    have hmid_norm : Matrix.l2OpNorm (S_far * (R₂_inv * (U₂ᵀ * (Q₂ᵀ * A_hatᵀ)))) ≤ 2 * δ₁ := by
      have hm1 := l2OpNorm_mul_le_mul (l2OpNorm_transpose_le_one hU₂tU₂) hQ₂A_norm zero_le_one
      have hm2 := l2OpNorm_mul_le_mul hR₂_inv_norm hm1 zero_le_one
      have hm3 := l2OpNorm_mul_le_mul hS_far_norm hm2 (by positivity)
      exact hm3.trans_eq (by field_simp)
    have hQfar_X₂' : Q_farᵀ * X₂ = D_sqrt_far * S_far := hQfar_X₂
    rw [frobenius_norm_orth_left_mul (subCols_transpose_mul_self hEtE _),
      show (Q_farᵀ * Y₂) * (U₂ᵀ * (Q₂ᵀ * A_hatᵀ)) =
        D_sqrt_far * (S_far * (R₂_inv * (U₂ᵀ * (Q₂ᵀ * A_hatᵀ)))) by
        dsimp only [Y₂]; rw [← Matrix.mul_assoc Q_farᵀ X₂, hQfar_X₂']; simp only [Matrix.mul_assoc]]
    exact (frobenius_norm_mul_right_le _ _).trans
      ((mul_le_mul hDsf_frob hmid_norm (Matrix.l2OpNorm_nonneg _) (norm_nonneg _)).trans_eq
        (mul_comm _ _))
  have hMF_le : ‖A_hat - M_F‖ ≤ (1 + ε) * Δ_F := by
    rw [← frobenius_norm_transpose (A_hat - M_F), Matrix.transpose_sub,
      show M_Fᵀ = M_Ft by simp [M_F], hdiff_eq]
    have htri : ‖P₀ - P₁ - P₂‖ ≤ ‖P₀‖ + ‖P₁‖ + ‖P₂‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    have hcoef : 1 + ε₀ / 2 + δ₁ + 2 * δ₁ ≤ 1 + ε := by
      nlinarith only [hδ₁_le, hε₀_pos, hε₀_half, hε₀_le]
    calc ‖P₀ - P₁ - P₂‖ ≤ ‖P₀‖ + ‖P₁‖ + ‖P₂‖ := htri
      _ ≤ (1 + ε₀ / 2) * Δ_F + δ₁ * Δ_F + 2 * δ₁ * Δ_F :=
        add_le_add (add_le_add hP₀_le hP₁_le) hP₂_le
      _ = (1 + ε₀ / 2 + δ₁ + 2 * δ₁) * Δ_F := by ring
      _ ≤ (1 + ε) * Δ_F := mul_le_mul_of_nonneg_right hcoef (norm_nonneg _)
  exact hV_le_MF.trans hMF_le
private lemma meyer_ritz_bound_aux {N n b d ℓ p k r : ℕ}
    (hd : 1 ≤ d) (hdℓ : d + 1 ≤ ℓ) (hrk : r ≤ k) (hkn : k ≤ n) (hkp : k ≤ p) (hk_lt_n : k < n)
    (A_hat : Matrix (Fin N) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin b) ℝ)
    {Q : Matrix (Fin n) (Fin k) ℝ} (hQ : Qᵀ * Q = 1)
    {Z : Matrix (Fin n) (Fin p) ℝ} (hZ : Zᵀ * Z = 1)
    (hZ_range : LinearMap.range Z.toEuclideanLin = blockKrylovSubspace (A_hatᵀ * A_hat) Ω ℓ)
    (hgap : (LinearMap.range Q.toEuclideanLin).directedProjectionGap
      (blockKrylovSubspace (A_hatᵀ * A_hat) Ω d) < 1)
    {γ ε ε₀ δ₁ : ℝ} (hγ : 0 ≤ γ)
    (htan : Real.tan ((LinearMap.range Q.toEuclideanLin).principalAngles
      (blockKrylovSubspace (A_hatᵀ * A_hat) Ω d) 0) ≤ γ)
    (hε₀_pos : 0 < ε₀) (hε₀_half : ε₀ ≤ 1 / 2) (hε₀_le : ε₀ ≤ ε)
    (hδ₁_eq : γ / chebReal (ℓ - d - 1) (1 + ε₀) = δ₁) (hδ₁_nn : 0 ≤ δ₁) (hδ₁_le : δ₁ ≤ ε₀ ^ 2 / 64)
    {E : Matrix (Fin n) (Fin n) ℝ} (hEtE : Eᵀ * E = 1) (hEEt : E * Eᵀ = 1)
    (hEQ : ∀ i : Fin k, E.col (Fin.castLE hkn i) = Q.col i)
    {sv : ℕ → ℝ} (hsv_eq : ∀ j, (A_hat.toEuclideanLin.singularValues j) ^ 2 = sv j)
    (hsv_anti : ∀ i j, i ≤ j → sv j ≤ sv i)
    (hEtAE : Eᵀ * (A_hatᵀ * A_hat) * E = Matrix.diagonal (fun j : Fin n ↦ sv j.1))
    (hlam_k_pos : 0 < sv k) (hr_iff : ∀ j : Fin n, (1 + ε₀ / 2) * sv k < sv j.1 ↔ j.1 < r)
    {X₁ : Matrix (Fin n) (Fin r) ℝ}
    (hX₁_mem : ∀ a : Fin r, WithLp.toLp 2 (X₁.col a) ∈ LinearMap.range Z.toEuclideanLin)
    (hX₁_top : (subCols E (segEmb 0 r (by omega)))ᵀ * X₁ = 1)
    (hX₁_mid : (subCols E (segEmb r (k - r) (by omega)))ᵀ * X₁ = 0)
    (hX₁_tail_D1 : Matrix.l2OpNorm (((subCols E (segEmb k (n - k) (by omega)))ᵀ * X₁) *
      Matrix.diagonal (fun a : Fin r ↦ Real.sqrt (sv (Fin.castLE (hrk.trans hkn) a).1))) ≤
      δ₁ * Real.sqrt (sv k))
    (i : Fin k) :
    let V := topRitzVectors (A_hatᵀ * A_hat) (isHermitian_transpose_mul_self A_hat) Z hkp
    |‖A_hat.toEuclideanLin (WithLp.toLp 2 (V.col i))‖ ^ 2 - sv i.1| ≤ ε * sv k := by
  intro V; let hA := isHermitian_transpose_mul_self A_hat; let hH := ritzGram_isHermitian hA Z
  let lam : Fin n → ℝ := fun j ↦ sv j.1; let lam_k : ℝ := sv k
  have hlam0 (j : Fin n) : 0 ≤ lam j := by dsimp only [lam]; rw [← hsv_eq]; exact sq_nonneg _
  have hEtAE' : Eᵀ * (A_hatᵀ * A_hat) * E = Matrix.diagonal lam := hEtAE
  have hlam_top (a : Fin r) : (1 + ε₀ / 2) * lam_k < lam (Fin.castLE (hrk.trans hkn) a) :=
    (hr_iff _).mpr a.isLt
  let Q₁ := subCols E (segEmb 0 r (by omega)); let Q_mid := subCols E (segEmb r (k - r) (by omega))
  let Q_tail := subCols E (segEmb k (n - k) (by omega))
  let D_sqrt1 := Matrix.diagonal fun a : Fin r ↦ Real.sqrt (lam (Fin.castLE (hrk.trans hkn) a))
  let D₁ := Matrix.diagonal fun a : Fin r ↦ lam (Fin.castLE (hrk.trans hkn) a)
  have hE_part3 : Q₁ * Q₁ᵀ + Q_mid * Q_midᵀ + Q_tail * Q_tailᵀ = 1 :=
    subCols_part3_eq_one hrk hkn hEEt
  have hV_eq : ‖A_hat.toEuclideanLin (WithLp.toLp 2 (V.col i))‖ ^ 2 =
      hH.eigenvalues₀ (finCongr (Fintype.card_fin p).symm (Fin.castLE hkp i)) := by
    rw [norm_toEuclideanLin_col_topRitzVectors_sq A_hat Z hkp hH i]; congr 1
  have hup : hH.eigenvalues₀ (finCongr (Fintype.card_fin p).symm (Fin.castLE hkp i)) ≤ sv i.1 := by
    simpa [hsv_eq] using eigenvalues₀_ritzGram_le A_hat hZ hH
      (finCongr (Fintype.card_fin p).symm (Fin.castLE hkp i))
  have hlo : sv i.1 - ε * lam_k ≤
      hH.eigenvalues₀ (finCongr (Fintype.card_fin p).symm (Fin.castLE hkp i)) := by
    by_cases hi_r : i.1 < r
    · let J_i := subCols (1 : Matrix (Fin r) (Fin r) ℝ) (segEmb 0 (i.1 + 1) (by omega))
      let M_i : Matrix (Fin n) (Fin (i.1 + 1)) ℝ := X₁ * J_i
      have hMi_mem (a : Fin (i.1 + 1)) :
          WithLp.toLp 2 (M_i.col a) ∈ LinearMap.range Z.toEuclideanLin := by
        have hcol : M_i.col a = X₁.col ⟨a.1, by omega⟩ := by
          ext row; simp only [M_i, J_i, Matrix.col_apply, Matrix.mul_apply, subCols_apply,
            Matrix.one_apply]
          rw [Finset.sum_eq_single ⟨a.1, by omega⟩
            (fun x _ hne ↦ by simp [Fin.ext_iff, segEmb_apply] at hne ⊢; omega)
            (fun h ↦ absurd (Finset.mem_univ _) h)]
          simp [Fin.ext_iff, segEmb_apply]
        rw [hcol]; exact hX₁_mem _
      have hJi_orth : J_iᵀ * J_i = 1 := subCols_transpose_mul_self (by simp) _
      have hMi_inj : Function.Injective M_i.toEuclideanLin := fun a b hab ↦ by
        have h := congrArg (J_iᵀ * Q₁ᵀ).toEuclideanLin hab
        have hmul : (J_iᵀ * Q₁ᵀ) * M_i = 1 := by
          dsimp only [M_i]; rw [Matrix.mul_assoc J_iᵀ, ← Matrix.mul_assoc Q₁ᵀ X₁, hX₁_top,
            Matrix.one_mul, hJi_orth]
        rwa [← toEuclideanLin_mul_apply (J_iᵀ * Q₁ᵀ) M_i a,
          ← toEuclideanLin_mul_apply (J_iᵀ * Q₁ᵀ) M_i b, hmul,
          toEuclideanLin_one_apply, toEuclideanLin_one_apply] at h
      refine le_eigenvalues₀_ritzGram_of_inj_matrix A_hat hZ (Fin.castLE hkp i) M_i hMi_mem
        hMi_inj fun y ↦ ?_
      let u := J_i.toEuclideanLin y; let w := M_i.toEuclideanLin y
      have hw_eq : w = X₁.toEuclideanLin u := toEuclideanLin_mul_apply X₁ J_i y
      have hQ₁w : Q₁ᵀ.toEuclideanLin w = u := by
        rw [hw_eq, ← toEuclideanLin_mul_apply Q₁ᵀ X₁, hX₁_top, toEuclideanLin_one_apply]
      have hQmw : Q_midᵀ.toEuclideanLin w = 0 := by
        rw [hw_eq, ← toEuclideanLin_mul_apply Q_midᵀ X₁, hX₁_mid, map_zero, LinearMap.zero_apply]
      have hw_split :
          w = Q₁.toEuclideanLin u + Q_tail.toEuclideanLin (Q_tailᵀ.toEuclideanLin w) := by
        conv_lhs => rw [← toEuclideanLin_one_apply w, ← hE_part3]
        simp only [map_add, LinearMap.add_apply, toEuclideanLin_mul_apply, hQ₁w, hQmw,
          map_zero, add_zero]
      have hw_norm_sq : ‖w‖ ^ 2 = ‖u‖ ^ 2 + ‖Q_tailᵀ.toEuclideanLin w‖ ^ 2 := by
        have horth : ⟪Q₁.toEuclideanLin u,
            Q_tail.toEuclideanLin (Q_tailᵀ.toEuclideanLin w)⟫_ℝ = 0 := by
          rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
            Matrix.conjTranspose_eq_transpose_of_trivial, ← toEuclideanLin_mul_apply Q_tailᵀ Q₁,
            subCols_transpose_mul_disjoint hEtE (fun a b heq ↦ by
              have := congrArg Fin.val heq; simp [segEmb_apply] at this; omega),
            map_zero, LinearMap.zero_apply, inner_zero_left]
        conv_lhs => rw [hw_split, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth,
          ← sq, ← sq, isometry_toEuclideanLin (subCols_transpose_mul_self hEtE _),
          isometry_toEuclideanLin (subCols_transpose_mul_self hEtE _)]
      have hsv_i_pos : 0 < sv i.1 := lt_of_lt_of_le (by positivity) (hlam_top ⟨i.1, hi_r⟩).le
      let z : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 fun a ↦
        (Real.sqrt (lam (Fin.castLE (hrk.trans hkn) a)))⁻¹ * u.ofLp a
      have hDz : D_sqrt1.toEuclideanLin z = u := by
        ext a; change (D_sqrt1 *ᵥ z.ofLp) a = u.ofLp a; rw [Matrix.mulVec_diagonal]
        have hpos_a : 0 < Real.sqrt (lam (Fin.castLE (hrk.trans hkn) a)) :=
          Real.sqrt_pos.mpr (lt_of_lt_of_le (by positivity) (hlam_top a).le)
        have hpos_a_ne := hpos_a.ne'; dsimp only [z]; field_simp
      have hu_zero_gt (a : Fin r) (ha : i.1 < a.1) : u.ofLp a = 0 := by
        change ∑ b : Fin (i.1 + 1), J_i a b * y.ofLp b = 0
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        have hne : a ≠ segEmb 0 (i.1 + 1) (by omega) b := fun heq ↦ by
          have := congrArg Fin.val heq; simp [segEmb_apply] at this; omega
        simp [J_i, subCols_apply, Matrix.one_apply_ne hne]
      have hz_sq : ‖z‖ ^ 2 ≤ ‖u‖ ^ 2 / sv i.1 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_div]
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
        by_cases hai : a.1 ≤ i.1
        · have hge_sv : sv i.1 ≤ lam (Fin.castLE (hrk.trans hkn) a) := hsv_anti a.1 i.1 hai
          have hpos_a : 0 < lam (Fin.castLE (hrk.trans hkn) a) := hsv_i_pos.trans_le hge_sv
          dsimp only [z]; rw [mul_pow, inv_pow, Real.sq_sqrt hpos_a.le, inv_mul_eq_div]
          exact div_le_div_of_nonneg_left (sq_nonneg _) hsv_i_pos hge_sv
        · rw [show z.ofLp a = (Real.sqrt _)⁻¹ * u.ofLp a from rfl,
            hu_zero_gt a (Nat.lt_of_not_ge hai)]; simp
      have hQtw_sq : ‖Q_tailᵀ.toEuclideanLin w‖ ^ 2 ≤ δ₁ ^ 2 * lam_k * (‖u‖ ^ 2 / sv i.1) := by
        conv_lhs => rw [hw_eq, ← hDz, ← toEuclideanLin_mul_apply Q_tailᵀ X₁,
          ← toEuclideanLin_mul_apply (Q_tailᵀ * X₁) D_sqrt1]
        have h1 := pow_le_pow_left₀ (norm_nonneg _)
          ((norm_toEuclideanLin_le_l2OpNorm ((Q_tailᵀ * X₁) * D_sqrt1) z).trans
            (mul_le_mul_of_nonneg_right hX₁_tail_D1 (norm_nonneg _))) 2
        rw [mul_pow, mul_pow, Real.sq_sqrt hlam_k_pos.le] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hz_sq (by positivity))
      have hAw_ge : sv i.1 * ‖u‖ ^ 2 ≤ ‖A_hat.toEuclideanLin w‖ ^ 2 := by
        have hQ₁A : (A_hat * Q₁)ᵀ * (A_hat * Q₁) = D₁ := by
          rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A_hatᵀ A_hat Q₁,
            mul_subCols_of_diagonal hEEt hEtAE', ← Matrix.mul_assoc,
            subCols_transpose_mul_self hEtE, Matrix.one_mul]
          exact congrArg Matrix.diagonal
            (funext fun a ↦ congrArg lam (Fin.ext (by simp [segEmb_apply])))
        have hproj_le : ‖A_hat.toEuclideanLin (Q₁.toEuclideanLin u)‖ ^ 2 ≤
            ‖A_hat.toEuclideanLin w‖ ^ 2 := by
          have horthA : ⟪A_hat.toEuclideanLin (Q₁.toEuclideanLin u), A_hat.toEuclideanLin
                (Q_tail.toEuclideanLin (Q_tailᵀ.toEuclideanLin w))⟫_ℝ = 0 := by
            rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
              Matrix.conjTranspose_eq_transpose_of_trivial, ← toEuclideanLin_mul_apply A_hatᵀ A_hat,
              ← toEuclideanLin_mul_apply (A_hatᵀ * A_hat) Q_tail,
              mul_subCols_of_diagonal hEEt hEtAE', toEuclideanLin_mul_apply Q_tail,
              ← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
              Matrix.conjTranspose_eq_transpose_of_trivial, ← toEuclideanLin_mul_apply Q_tailᵀ Q₁,
              subCols_transpose_mul_disjoint hEtE (fun a b heq ↦ by
                have := congrArg Fin.val heq; simp [segEmb_apply] at this; omega),
              map_zero, LinearMap.zero_apply, inner_zero_left]
          conv_rhs => rw [hw_split, map_add, sq,
            norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horthA, ← sq, ← sq]
          linarith [sq_nonneg
            ‖A_hat.toEuclideanLin (Q_tail.toEuclideanLin (Q_tailᵀ.toEuclideanLin w))‖]
        refine le_trans ?_ hproj_le
        rw [← toEuclideanLin_mul_apply A_hat Q₁, ← inner_transpose_mul_self (A_hat * Q₁) u,
          hQ₁A, PiLp.inner_apply, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ ↦ ?_
        change (D₁ *ᵥ u.ofLp) a * starRingEnd ℝ (u.ofLp a) ≥ _
        rw [Matrix.mulVec_diagonal, conj_trivial, Real.norm_eq_abs, sq_abs]
        by_cases hai : a.1 ≤ i.1
        · exact (by ring : lam (Fin.castLE (hrk.trans hkn) a) * u.ofLp a * u.ofLp a =
            lam (Fin.castLE (hrk.trans hkn) a) * u.ofLp a ^ 2) ▸
            mul_le_mul_of_nonneg_right (hsv_anti a.1 i.1 hai) (sq_nonneg _)
        · rw [hu_zero_gt a (Nat.lt_of_not_ge hai)]; simp
      have htail_mul : (sv i.1 - ε * lam_k) * ‖Q_tailᵀ.toEuclideanLin w‖ ^ 2 ≤
          δ₁ ^ 2 * lam_k * ‖u‖ ^ 2 :=
        calc (sv i.1 - ε * lam_k) * ‖Q_tailᵀ.toEuclideanLin w‖ ^ 2
            ≤ sv i.1 * (δ₁ ^ 2 * lam_k * (‖u‖ ^ 2 / sv i.1)) :=
              mul_le_mul (by nlinarith only [hε₀_pos, hε₀_le, hlam_k_pos]) hQtw_sq
                (sq_nonneg _) hsv_i_pos.le
          _ = δ₁ ^ 2 * lam_k * ‖u‖ ^ 2 := by have := hsv_i_pos.ne'; field_simp
      have hδ_lin : δ₁ ≤ ε₀ / 128 := by nlinarith only [hδ₁_le, hε₀_pos, hε₀_half]
      have hδ_sq_le_ε : δ₁ ^ 2 ≤ ε := by nlinarith only [hδ₁_nn, hδ_lin, hε₀_pos, hε₀_half, hε₀_le]
      have hsub_u : (δ₁ ^ 2 - ε) * (lam_k * ‖u‖ ^ 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      calc (sv i.1 - ε * lam_k) * ‖w‖ ^ 2
          = (sv i.1 - ε * lam_k) * ‖u‖ ^ 2 +
              (sv i.1 - ε * lam_k) * ‖Q_tailᵀ.toEuclideanLin w‖ ^ 2 := by
            rw [hw_norm_sq, mul_add]
        _ ≤ (sv i.1 - ε * lam_k) * ‖u‖ ^ 2 + δ₁ ^ 2 * lam_k * ‖u‖ ^ 2 :=
            add_le_add le_rfl htail_mul
        _ ≤ sv i.1 * ‖u‖ ^ 2 := by linarith
        _ ≤ ‖A_hat.toEuclideanLin w‖ ^ 2 := hAw_ge
    · -- Subcase `r ≤ i.1`: `sv i.1 ≤ (1 + ε₀ / 2) * lam_k`; lift `k` columns above `lam_bd₂`.
      let lam_bd₂ : ℝ := lam_k / (1 + ε₀ / 2)
      have hlam_bd₂_pos : 0 < lam_bd₂ := div_pos hlam_k_pos (by linarith)
      let k₂ := (Finset.univ.filter fun j : Fin n ↦ lam_bd₂ < sv j.1).card
      obtain ⟨hk₂_n, hk₂_iff⟩ := antitone_filter_gt_iff_lt_card hsv_anti lam_bd₂
      have hk_lt_k₂ : k < k₂ := (hk₂_iff ⟨k, hk_lt_n⟩).mp (by
        dsimp only [lam_bd₂, lam_k]; rw [div_lt_iff₀ (by linarith)]
        nlinarith only [hlam_k_pos, hε₀_pos])
      let Q_far := subCols E (segEmb k₂ (n - k₂) (by omega))
      have hk_pos : 1 ≤ k := Nat.succ_le_of_lt i.pos
      obtain ⟨X₃, hX₃_K, hX₃_top0, _, hX₃_far_gen⟩ :=
        cheb_poly_lift hd hdℓ hkn hQ hEtE hEEt hEQ hlam0 hEtAE hgap hγ htan hlam_bd₂_pos
          (Function.Embedding.refl (Fin k))
          (fun a ↦ (div_le_self hlam_k_pos.le (by linarith)).trans (hsv_anti a.1 k a.isLt.le))
      have hX₃_mem (a : Fin k) : WithLp.toLp 2 (X₃.col a) ∈ LinearMap.range Z.toEuclideanLin := by
        rw [hZ_range]; exact hX₃_K a
      let Q_top := subCols E (segEmb 0 k (by omega))
      let Q_above := subCols E (segEmb 0 k₂ (by omega))
      have hX₃_top : Q_topᵀ * X₃ = 1 := by
        have hemb : (Function.Embedding.refl (Fin k)).trans (castLEEmb hkn) =
            segEmb 0 k (by omega) := by ext a; simp [segEmb_apply]
        simpa only [Q_top, hemb] using hX₃_top0
      obtain ⟨S₃, hQfar_X₃, hS₃_bd⟩ :=
        hX₃_far_gen (segEmb k₂ (n - k₂) (by omega)) (fun c ↦ by simp [segEmb_apply]; omega)
          (fun c ↦ le_of_not_gt fun hgt ↦ by
            have := (hk₂_iff _).mp hgt; rw [segEmb_apply] at this; omega)
          (x_cheb := 1 + ε₀) (by linarith)
          (fun a ↦ by
            rw [Function.Embedding.refl_apply]
            have hge_k : lam_k ≤ lam (Fin.castLE hkn a) := hsv_anti a.1 k a.isLt.le
            have hdiv : 1 + ε₀ / 2 ≤ lam (Fin.castLE hkn a) / lam_bd₂ := by
              dsimp only [lam_bd₂]
              rw [le_div_iff₀ hlam_bd₂_pos, mul_div_cancel₀ _ (by linarith)]; exact hge_k
            linarith [show 2 * lam (Fin.castLE hkn a) / lam_bd₂ =
              2 * (lam (Fin.castLE hkn a) / lam_bd₂) by ring])
      have hQfar_X₃_norm : Matrix.l2OpNorm (Q_farᵀ * X₃) ≤ δ₁ := by
        have hDsf_norm : Matrix.l2OpNorm
            (Matrix.diagonal fun c : Fin (n - k₂) ↦
              Real.sqrt (lam (segEmb k₂ (n - k₂) (by omega) c))) ≤ Real.sqrt lam_bd₂ :=
          l2OpNorm_diagonal_le _ (Real.sqrt_nonneg _) fun c ↦ by
            rw [abs_of_nonneg (Real.sqrt_nonneg _)]
            exact Real.sqrt_le_sqrt (le_of_not_gt fun hgt ↦ by
              have := (hk₂_iff _).mp hgt; rw [segEmb_apply] at this; omega)
        have hS₃_norm : Matrix.l2OpNorm S₃ ≤ Real.sqrt lam_bd₂ * δ₁ * (1 / lam_k) := by
          have h0 := hS₃_bd (fun _ ↦ 1) (1 / lam_k) (by positivity) fun a ↦ by
            rw [abs_one]; exact one_div_le_one_div_of_le hlam_k_pos (hsv_anti a.1 k a.isLt.le)
          rw [hδ₁_eq] at h0; simpa only [Matrix.diagonal_one, Matrix.mul_one] using h0
        have hQfar_X₃' : Q_farᵀ * X₃ = (Matrix.diagonal fun c : Fin (n - k₂) ↦
          Real.sqrt (lam (segEmb k₂ (n - k₂) (by omega) c))) * S₃ := hQfar_X₃
        rw [hQfar_X₃']
        exact (l2OpNorm_mul_le_mul hDsf_norm hS₃_norm (Real.sqrt_nonneg _)).trans
          (by
            rw [← mul_assoc, ← mul_assoc, Real.mul_self_sqrt hlam_bd₂_pos.le]
            have hle1 : lam_bd₂ / lam_k ≤ 1 :=
              (div_le_one hlam_k_pos).mpr (div_le_self hlam_k_pos.le (by linarith))
            calc lam_bd₂ * δ₁ * (1 / lam_k) = (lam_bd₂ / lam_k) * δ₁ := by ring
              _ ≤ 1 * δ₁ := mul_le_mul_of_nonneg_right hle1 hδ₁_nn
              _ = δ₁ := one_mul _)
      let idx_last : Fin p := ⟨k - 1, by omega⟩
      have hidx_len : idx_last.1 + 1 = k := Nat.sub_add_cancel hk_pos
      let M_last : Matrix (Fin n) (Fin (idx_last.1 + 1)) ℝ := X₃.submatrix id (finCongr hidx_len)
      have hMlast_mem (a : Fin (idx_last.1 + 1)) :
          WithLp.toLp 2 (M_last.col a) ∈ LinearMap.range Z.toEuclideanLin := by
        have hcol : M_last.col a = X₃.col (finCongr hidx_len a) := by ext row; rfl
        rw [hcol]; exact hX₃_mem _
      have hMlast_inj : Function.Injective M_last.toEuclideanLin := fun a b hab ↦ by
        let e_k := finCongr hidx_len
        have hX₃_inj : Function.Injective X₃.toEuclideanLin := fun u₁ u₂ hu ↦ by
          have h := congrArg Q_topᵀ.toEuclideanLin hu
          rwa [← toEuclideanLin_mul_apply Q_topᵀ X₃ u₁,
            ← toEuclideanLin_mul_apply Q_topᵀ X₃ u₂, hX₃_top,
            toEuclideanLin_one_apply, toEuclideanLin_one_apply] at h
        have hrel (x : EuclideanSpace ℝ (Fin (idx_last.1 + 1))) :
            M_last.toEuclideanLin x =
              X₃.toEuclideanLin (WithLp.toLp 2 fun c ↦ x.ofLp (e_k.symm c)) := by
          ext row; change ∑ t, X₃ row (e_k t) * x.ofLp t = ∑ c, X₃ row c * x.ofLp (e_k.symm c)
          exact e_k.sum_comp fun c ↦ X₃ row c * x.ofLp (e_k.symm c)
        rw [hrel, hrel] at hab
        have heq := hX₃_inj hab
        ext t
        have ht := congrArg (fun v : EuclideanSpace ℝ (Fin k) ↦ v.ofLp (e_k t)) heq
        simpa using ht
      have hμ_last : (1 - ε₀ / 2) * lam_k ≤
          hH.eigenvalues₀ (finCongr (Fintype.card_fin p).symm idx_last) := by
        refine le_eigenvalues₀_ritzGram_of_inj_matrix A_hat hZ idx_last M_last hMlast_mem
          hMlast_inj fun y ↦ ?_
        let e_k := finCongr hidx_len
        let u : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun c ↦ y.ofLp (e_k.symm c)
        let w := M_last.toEuclideanLin y
        have hw_eq : w = X₃.toEuclideanLin u := by
          ext row; change ∑ t, X₃ row (e_k t) * y.ofLp t = ∑ c, X₃ row c * y.ofLp (e_k.symm c)
          exact e_k.sum_comp fun c ↦ X₃ row c * y.ofLp (e_k.symm c)
        have hpart_k₂ : Q_above * Q_aboveᵀ + Q_far * Q_farᵀ = 1 := by
          rw [subCols_seg_two_mul_transpose E hk₂_n (by omega) (by omega), hEEt]
        have hw_split : w = Q_above.toEuclideanLin (Q_aboveᵀ.toEuclideanLin w) +
            Q_far.toEuclideanLin (Q_farᵀ.toEuclideanLin w) := by
          conv_lhs => rw [← toEuclideanLin_one_apply w, ← hpart_k₂]
          simp only [map_add, LinearMap.add_apply, toEuclideanLin_mul_apply]
        have horth : ⟪Q_above.toEuclideanLin (Q_aboveᵀ.toEuclideanLin w),
            Q_far.toEuclideanLin (Q_farᵀ.toEuclideanLin w)⟫_ℝ = 0 := by
          rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
            Matrix.conjTranspose_eq_transpose_of_trivial, ← toEuclideanLin_mul_apply Q_farᵀ Q_above,
            subCols_transpose_mul_disjoint hEtE (fun a b heq ↦ by
              have := congrArg Fin.val heq; simp [segEmb_apply] at this; omega),
            map_zero, LinearMap.zero_apply, inner_zero_left]
        have hw_norm_sq : ‖w‖ ^ 2 =
            ‖Q_aboveᵀ.toEuclideanLin w‖ ^ 2 + ‖Q_farᵀ.toEuclideanLin w‖ ^ 2 := by
          conv_lhs => rw [hw_split, sq,
            norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth, ← sq, ← sq,
            isometry_toEuclideanLin (subCols_transpose_mul_self hEtE _),
            isometry_toEuclideanLin (subCols_transpose_mul_self hEtE _)]
        have hu_le_above : ‖u‖ ≤ ‖Q_aboveᵀ.toEuclideanLin w‖ := by
          have hQt_u : Q_topᵀ.toEuclideanLin w = u := by
            rw [hw_eq, ← toEuclideanLin_mul_apply Q_topᵀ X₃, hX₃_top, toEuclideanLin_one_apply]
          let J_k := subCols (1 : Matrix (Fin k₂) (Fin k₂) ℝ) (segEmb 0 k (by omega))
          have hJk_eq : Q_above * J_k = Q_top := by
            ext row a; simp only [Matrix.mul_apply, Q_above, J_k, Q_top, subCols_apply,
              Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
              ↓reduceIte]; congr 1; ext; simp [segEmb_apply]
          have hJk_norm : Matrix.l2OpNorm J_kᵀ ≤ 1 :=
            l2OpNorm_transpose_le_one (subCols_transpose_mul_self (by simp) _)
          calc ‖u‖ = ‖J_kᵀ.toEuclideanLin (Q_aboveᵀ.toEuclideanLin w)‖ := by
                rw [← toEuclideanLin_mul_apply J_kᵀ Q_aboveᵀ, ← Matrix.transpose_mul, hJk_eq, hQt_u]
            _ ≤ 1 * ‖Q_aboveᵀ.toEuclideanLin w‖ :=
                (norm_toEuclideanLin_le_l2OpNorm _ _).trans
                  (mul_le_mul_of_nonneg_right hJk_norm (norm_nonneg _))
            _ = ‖Q_aboveᵀ.toEuclideanLin w‖ := one_mul _
        have hfar_le : ‖Q_farᵀ.toEuclideanLin w‖ ≤ δ₁ * ‖Q_aboveᵀ.toEuclideanLin w‖ := by
          conv_lhs => rw [hw_eq, ← toEuclideanLin_mul_apply Q_farᵀ X₃]
          exact ((norm_toEuclideanLin_le_l2OpNorm (Q_farᵀ * X₃) u).trans
            (mul_le_mul_of_nonneg_right hQfar_X₃_norm (norm_nonneg _))).trans
            (mul_le_mul_of_nonneg_left hu_le_above hδ₁_nn)
        have hw_le_above : ‖w‖ ^ 2 ≤ (1 + δ₁ ^ 2) * ‖Q_aboveᵀ.toEuclideanLin w‖ ^ 2 := by
          have hfsq := (pow_le_pow_left₀ (norm_nonneg _) hfar_le 2).trans_eq (mul_pow _ _ _)
          linarith [hw_norm_sq, hfsq]
        have hAw_ge : lam_bd₂ * ‖Q_aboveᵀ.toEuclideanLin w‖ ^ 2 ≤ ‖A_hat.toEuclideanLin w‖ ^ 2 := by
          have horthA : ⟪A_hat.toEuclideanLin
                (Q_above.toEuclideanLin (Q_aboveᵀ.toEuclideanLin w)),
              A_hat.toEuclideanLin
                (Q_far.toEuclideanLin (Q_farᵀ.toEuclideanLin w))⟫_ℝ = 0 := by
            rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
              Matrix.conjTranspose_eq_transpose_of_trivial, ← toEuclideanLin_mul_apply A_hatᵀ A_hat,
              ← toEuclideanLin_mul_apply (A_hatᵀ * A_hat) Q_far,
              mul_subCols_of_diagonal hEEt hEtAE', toEuclideanLin_mul_apply Q_far,
              ← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
              Matrix.conjTranspose_eq_transpose_of_trivial,
              ← toEuclideanLin_mul_apply Q_farᵀ Q_above,
              subCols_transpose_mul_disjoint hEtE (fun a b heq ↦ by
                have := congrArg Fin.val heq; simp [segEmb_apply] at this; omega),
              map_zero, LinearMap.zero_apply, inner_zero_left]
          have hproj_le :
              ‖A_hat.toEuclideanLin (Q_above.toEuclideanLin (Q_aboveᵀ.toEuclideanLin w))‖ ^ 2 ≤
              ‖A_hat.toEuclideanLin w‖ ^ 2 := by
            conv_rhs => rw [hw_split, map_add, sq,
              norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horthA, ← sq, ← sq]
            linarith [sq_nonneg
              ‖A_hat.toEuclideanLin (Q_far.toEuclideanLin (Q_farᵀ.toEuclideanLin w))‖]
          refine le_trans ?_ hproj_le
          have hQaA : (A_hat * Q_above)ᵀ * (A_hat * Q_above) =
              Matrix.diagonal (fun c ↦ lam (segEmb 0 k₂ (by omega) c)) := by
            rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A_hatᵀ A_hat Q_above,
              mul_subCols_of_diagonal hEEt hEtAE', ← Matrix.mul_assoc,
              subCols_transpose_mul_self hEtE, Matrix.one_mul]
          rw [← toEuclideanLin_mul_apply A_hat Q_above,
            ← inner_transpose_mul_self (A_hat * Q_above), hQaA, PiLp.inner_apply,
            EuclideanSpace.norm_sq_eq, Finset.mul_sum]
          refine Finset.sum_le_sum fun c _ ↦ ?_
          let vc := (Q_aboveᵀ.toEuclideanLin w).ofLp c
          change lam_bd₂ * ‖vc‖ ^ 2 ≤
            (Matrix.diagonal (fun c ↦ lam (segEmb 0 k₂ (by omega) c)) *ᵥ
              (Q_aboveᵀ.toEuclideanLin w).ofLp) c * starRingEnd ℝ vc
          rw [Matrix.mulVec_diagonal, conj_trivial, Real.norm_eq_abs, sq_abs]
          have hge_bd : lam_bd₂ ≤ lam (segEmb 0 k₂ (by omega) c) :=
            ((hk₂_iff _).mpr (by rw [segEmb_apply, zero_add]; exact c.isLt)).le
          exact (by ring : lam (segEmb 0 k₂ (by omega) c) * vc * vc =
            lam (segEmb 0 k₂ (by omega) c) * vc ^ 2) ▸
            mul_le_mul_of_nonneg_right hge_bd (sq_nonneg _)
        have hcoef : (1 - ε₀ / 2) * lam_k * (1 + δ₁ ^ 2) ≤ lam_bd₂ := by
          dsimp only [lam_bd₂]; rw [le_div_iff₀ (by linarith)]
          have h1 : (1 - ε₀ / 2) * (1 + ε₀ / 2) * (1 + δ₁ ^ 2) ≤ 1 := by
            have hδ_lin : δ₁ ≤ ε₀ / 128 := by nlinarith only [hδ₁_le, hε₀_pos, hε₀_half]
            have hδ2 : δ₁ ^ 2 ≤ ε₀ ^ 2 / 64 := by nlinarith only [hδ₁_nn, hδ_lin]
            nlinarith only [hδ2, sq_nonneg ε₀, mul_nonneg (sq_nonneg ε₀) (sq_nonneg δ₁)]
          calc (1 - ε₀ / 2) * lam_k * (1 + δ₁ ^ 2) * (1 + ε₀ / 2)
              = ((1 - ε₀ / 2) * (1 + ε₀ / 2) * (1 + δ₁ ^ 2)) * lam_k := by ring
            _ ≤ 1 * lam_k := mul_le_mul_of_nonneg_right h1 hlam_k_pos.le
            _ = lam_k := one_mul _
        calc (1 - ε₀ / 2) * lam_k * ‖w‖ ^ 2
            ≤ (1 - ε₀ / 2) * lam_k * ((1 + δ₁ ^ 2) * ‖Q_aboveᵀ.toEuclideanLin w‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hw_le_above (by nlinarith only [hε₀_half, hlam_k_pos])
          _ = ((1 - ε₀ / 2) * lam_k * (1 + δ₁ ^ 2)) * ‖Q_aboveᵀ.toEuclideanLin w‖ ^ 2 := by ring
          _ ≤ lam_bd₂ * ‖Q_aboveᵀ.toEuclideanLin w‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
          _ ≤ ‖A_hat.toEuclideanLin w‖ ^ 2 := hAw_ge
      have hanti := hH.eigenvalues₀_antitone (show finCongr (Fintype.card_fin p).symm
          (Fin.castLE hkp i) ≤ finCongr (Fintype.card_fin p).symm idx_last from
        Fin.le_def.mpr (by have := i.isLt; change i.1 ≤ k - 1; omega))
      have hsv_le : sv i.1 ≤ (1 + ε₀ / 2) * lam_k :=
        le_of_not_gt fun hgt ↦ hi_r ((hr_iff ⟨i.1, i.isLt.trans_le hkn⟩).mp hgt)
      linarith [hμ_last.trans hanti, hsv_le, mul_le_mul_of_nonneg_right hε₀_le hlam_k_pos.le]
  rw [hV_eq, abs_le]; exact ⟨by linarith, by linarith⟩
private lemma meyer_deg_case_aux {N n b d ℓ p k : ℕ}
    (hd : 1 ≤ d) (hdℓ : d + 1 ≤ ℓ) (hkn : k ≤ n) (hkp : k ≤ p)
    (A_hat : Matrix (Fin N) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin b) ℝ)
    (Q : Matrix (Fin n) (Fin k) ℝ) (hQ : Qᵀ * Q = 1) (Z : Matrix (Fin n) (Fin p) ℝ)
    (hZ : Zᵀ * Z = 1)
    (hZ_range : LinearMap.range Z.toEuclideanLin = blockKrylovSubspace (A_hatᵀ * A_hat) Ω ℓ)
    (hgap : (LinearMap.range Q.toEuclideanLin).directedProjectionGap
      (blockKrylovSubspace (A_hatᵀ * A_hat) Ω d) < 1)
    {γ ε : ℝ} (htan : Real.tan ((LinearMap.range Q.toEuclideanLin).principalAngles
      (blockKrylovSubspace (A_hatᵀ * A_hat) Ω d) 0) ≤ γ) (hε0 : 0 < ε)
    {E : Matrix (Fin n) (Fin n) ℝ} (hEtE : Eᵀ * E = 1) (hEEt : E * Eᵀ = 1)
    (hEQ : ∀ i : Fin k, E.col (Fin.castLE hkn i) = Q.col i)
    (hEtAE : Eᵀ * (A_hatᵀ * A_hat) * E =
      Matrix.diagonal (fun j : Fin n ↦ (A_hat.toEuclideanLin.singularValues j.1) ^ 2))
    (hlam_k0 : 0 = (A_hat.toEuclideanLin.singularValues k) ^ 2) :
    let V := topRitzVectors (A_hatᵀ * A_hat) (isHermitian_transpose_mul_self A_hat) Z hkp
    Matrix.l2OpNorm (A_hat - A_hat * V * Vᵀ) ≤
      (1 + ε) * Matrix.l2OpNorm (A_hat - A_hat.truncatedSVD k) ∧
    ‖A_hat - A_hat * V * Vᵀ‖ ≤ (1 + ε) * ‖A_hat - A_hat.truncatedSVD k‖ ∧
    (∀ i : Fin k, |‖A_hat.toEuclideanLin (WithLp.toLp 2 (V.col i))‖ ^ 2 -
      (A_hat.toEuclideanLin.singularValues i.1) ^ 2| ≤
        ε * (A_hat.toEuclideanLin.singularValues k) ^ 2) := by
  intro V; let A := A_hatᵀ * A_hat; let hA := isHermitian_transpose_mul_self A_hat
  have hVtV : Vᵀ * V = 1 := topRitzVectors_transpose_mul_self A hA Z hZ hkp
  let hH := ritzGram_isHermitian hA Z
  let sv : ℕ → ℝ := fun j ↦ (A_hat.toEuclideanLin.singularValues j) ^ 2
  let lam : Fin n → ℝ := fun j ↦ sv j.1; let lam_k : ℝ := sv k
  have hEtAE' : Eᵀ * (A_hatᵀ * A_hat) * E = Matrix.diagonal lam := hEtAE
  have hlam0 (j : Fin n) : 0 ≤ lam j := sq_nonneg _
  have hsv_anti : ∀ i j, i ≤ j → sv j ≤ sv i :=
    fun _ _ h ↦ A_hat.toEuclideanLin.sq_singularValues_antitone h
  have hlam_k_zero : lam_k = 0 := hlam_k0.symm
  let r₀ := (Finset.univ.filter fun j : Fin n ↦ 0 < sv j.1).card
  obtain ⟨hr₀_n, hr₀_iff⟩ := antitone_filter_gt_iff_lt_card hsv_anti 0
  have hr₀_k : r₀ ≤ k := by
    by_contra hgt
    have hk_lt_r₀ : k < r₀ := Nat.lt_of_not_ge hgt; have hk_lt_n : k < n := hk_lt_r₀.trans_le hr₀_n
    have hpos : 0 < sv k := (hr₀_iff ⟨k, hk_lt_n⟩).mpr hk_lt_r₀
    linarith [hlam_k_zero]
  have hlam_zero_of_ge (j : Fin n) (hj : r₀ ≤ j.1) : lam j = 0 :=
    le_antisymm (le_of_not_gt fun hpos ↦ Nat.not_lt.mpr hj ((hr₀_iff j).mp hpos)) (hlam0 j)
  obtain ⟨L, hLWd, hLproj, _⟩ := exists_linear_lift_of_directedProjectionGap_lt_one
    (LinearMap.range Q.toEuclideanLin) (blockKrylovSubspace A Ω d) hgap htan
  let B₀ := subCols E (segEmb 0 r₀ (by omega))
  have hB₀_orth : B₀ᵀ * B₀ = 1 := subCols_transpose_mul_self hEtE _
  have hB₀_mem (a : Fin r₀) : WithLp.toLp 2 (B₀.col a) ∈ LinearMap.range Z.toEuclideanLin := by
    let qa : Fin k := ⟨a.1, a.isLt.trans_le hr₀_k⟩
    have hQmem : WithLp.toLp 2 (Q.col qa) ∈ LinearMap.range Q.toEuclideanLin :=
      toEuclideanLin_single_eq_toLp_col Q qa ▸ ⟨EuclideanSpace.single qa 1, rfl⟩
    let u := L ⟨WithLp.toLp 2 (Q.col qa), hQmem⟩
    let w := aeval A.toEuclideanLin (Polynomial.X : ℝ[X]) u
    have hw_mem : w ∈ blockKrylovSubspace A Ω ℓ :=
      aeval_mem_blockKrylovSubspace (hLWd _) hd (by omega) (by rw [natDegree_X]; omega)
    have hpos_a : 0 < lam ⟨a.1, a.isLt.trans_le hr₀_n⟩ := (hr₀_iff _).mpr a.isLt
    have hvec_eq : WithLp.toLp 2 (B₀.col a) = (lam ⟨a.1, a.isLt.trans_le hr₀_n⟩)⁻¹ • w := by
      have hEt_eq : Eᵀ.toEuclideanLin ((lam ⟨a.1, a.isLt.trans_le hr₀_n⟩)⁻¹ • w) =
          EuclideanSpace.single ⟨a.1, a.isLt.trans_le hr₀_n⟩ 1 := by
        ext j; rw [map_smul, PiLp.smul_apply, smul_eq_mul]
        have haeval : (Eᵀ.toEuclideanLin w).ofLp j = lam j * (Eᵀ.toEuclideanLin u).ofLp j := by
          dsimp only [w]
          rw [Matrix.aeval_toEuclideanLin_eq, ← toEuclideanLin_mul_apply Eᵀ,
            aeval_eq_mul_diagonal_mul_transpose hEtE hEEt hEtAE Polynomial.X]
          simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Eᵀ E, hEtE, Matrix.one_mul, eval_X]
          rw [toEuclideanLin_mul_apply (Matrix.diagonal _)]
          change ((Matrix.diagonal lam) *ᵥ (Eᵀ.toEuclideanLin u).ofLp) j = _
          rw [Matrix.mulVec_diagonal]
        rw [haeval]
        by_cases hj : j.1 < r₀
        · let qj : Fin k := ⟨j.1, hj.trans_le hr₀_k⟩
          have hQmem_j : WithLp.toLp 2 (Q.col qj) ∈ LinearMap.range Q.toEuclideanLin :=
            toEuclideanLin_single_eq_toLp_col Q qj ▸ ⟨EuclideanSpace.single qj 1, rfl⟩
          have hsplit :=
            (LinearMap.range Q.toEuclideanLin).starProjection_add_starProjection_orthogonal u
          rw [hLproj ⟨WithLp.toLp 2 (Q.col qa), hQmem⟩] at hsplit
          have hdot : (Eᵀ.toEuclideanLin u).ofLp j = ⟪WithLp.toLp 2 (Q.col qj), u⟫_ℝ := by
            change ∑ s, E s j * u.ofLp s = _; rw [inner_toLp_col]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            have hj_eq : j = Fin.castLE hkn qj := Fin.ext rfl
            rw [hj_eq, show E s (Fin.castLE hkn qj) = Q s qj from congrFun (hEQ qj) s]
          rw [hdot, ← hsplit, inner_add_right, Submodule.inner_right_of_mem_orthogonal hQmem_j
              ((LinearMap.range Q.toEuclideanLin)ᗮ.starProjection_apply_mem u),
            add_zero, inner_toLp_col]
          change _ * (_ * (Qᵀ * Q) qj qa) = _; rw [hQ, Matrix.one_apply]
          by_cases hja : j.1 = a.1
          · have hqj : qj = qa := Fin.ext hja
            have hjeq : j = ⟨a.1, a.isLt.trans_le hr₀_n⟩ := Fin.ext hja
            subst hjeq
            simp [hqj, hpos_a.ne', EuclideanSpace.single]
          · have hqj : qj ≠ qa := fun h ↦ hja (congrArg Fin.val h)
            have hjeq : j ≠ ⟨a.1, a.isLt.trans_le hr₀_n⟩ := fun h ↦ hja (congrArg Fin.val h)
            simp [hqj, hjeq, EuclideanSpace.single]
        · have hz := hlam_zero_of_ge j (Nat.le_of_not_lt hj)
          have hjeq : j ≠ ⟨a.1, a.isLt.trans_le hr₀_n⟩ := fun h ↦ hj (h ▸ a.isLt)
          simp [hz, hjeq, EuclideanSpace.single]
      have h1 := congrArg E.toEuclideanLin hEt_eq
      rw [← toEuclideanLin_mul_apply E Eᵀ, hEEt, toEuclideanLin_one_apply,
        toEuclideanLin_single_eq_toLp_col] at h1
      have hcol_eq : B₀.col a = E.col ⟨a.1, a.isLt.trans_le hr₀_n⟩ := by
        ext s; simp only [Matrix.col_apply, B₀, subCols_apply]
        exact congrArg (E s) (Fin.ext (by simp [segEmb_apply]))
      rw [hcol_eq, h1]
    rw [hZ_range, hvec_eq]; exact Submodule.smul_mem _ _ hw_mem
  have hV_zero : A_hat - A_hat * V * Vᵀ = 0 := by
    have hB₀_frob : ‖A_hat - A_hat * B₀ * B₀ᵀ‖ ^ 2 = 0 := by
      rw [frobenius_norm_sq_sub_mul_transpose_of_orthonormal A_hat hB₀_orth,
        frobenius_norm_sq_eq_sum_lam A_hat hEEt hEtAE']
      have hB₀_sum : ∑ a : Fin r₀, ‖A_hat.toEuclideanLin (WithLp.toLp 2 (B₀.col a))‖ ^ 2 =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < r₀), lam j := by
        have h1 := frobenius_norm_mul_subCols_sq A_hat hEtE hEEt hEtAE' (segEmb 0 r₀ (by omega))
        rw [frobenius_norm_sq_eq_sum_col] at h1
        have hcol (a : Fin r₀) :
            (A_hat * B₀).toEuclideanLin (EuclideanSpace.single a 1) =
              A_hat.toEuclideanLin (WithLp.toLp 2 (B₀.col a)) := by
          rw [toEuclideanLin_mul_apply, toEuclideanLin_single_eq_toLp_col]
        simp_rw [← hcol]; rw [h1]
        exact Finset.sum_bij (fun a _ ↦ segEmb 0 r₀ (by omega) a)
          (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [segEmb_apply]⟩)
          (fun _ _ _ _ h ↦ (segEmb 0 r₀ (by omega)).injective h)
          (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _,
            Fin.ext (by simp [segEmb_apply])⟩)
          (fun _ _ ↦ rfl)
      rw [hB₀_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.1 < r₀)]
      have hrest : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 < r₀), lam j = 0 :=
        Finset.sum_eq_zero fun j hj ↦
          hlam_zero_of_ge j (Nat.le_of_not_lt (Finset.mem_filter.mp hj).2)
      rw [hrest, add_zero, sub_self]
    have hle := frobenius_norm_sub_topRitzVectors_le_of_range_le A_hat hA hZ hkp hr₀_k
      hB₀_orth hB₀_mem
    have hB₀_n0 : ‖A_hat - A_hat * B₀ * B₀ᵀ‖ = 0 := by
      nlinarith only [hB₀_frob, norm_nonneg (A_hat - A_hat * B₀ * B₀ᵀ)]
    exact norm_eq_zero.mp (le_antisymm (hle.trans_eq hB₀_n0) (norm_nonneg _))
  refine ⟨?_, ?_, fun i ↦ ?_⟩
  · rw [hV_zero, Matrix.l2OpNorm_def, map_zero, norm_zero]
    exact mul_nonneg (by linarith) (Matrix.l2OpNorm_nonneg _)
  · rw [hV_zero, norm_zero]; exact mul_nonneg (by linarith) (norm_nonneg _)
  · have hsum_eq : ∑ a : Fin k, ‖A_hat.toEuclideanLin (WithLp.toLp 2 (V.col a))‖ ^ 2 =
        ∑ a : Fin k, sv a.1 := by
      have hf0 : ‖A_hat - A_hat * V * Vᵀ‖ ^ 2 = 0 := by rw [hV_zero, norm_zero, sq, mul_zero]
      rw [frobenius_norm_sq_sub_mul_transpose_of_orthonormal A_hat hVtV,
        frobenius_norm_sq_eq_sum_lam A_hat hEEt hEtAE', sub_eq_zero] at hf0
      rw [← hf0, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.1 < k)]
      have htail0 : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 < k), lam j = 0 :=
        Finset.sum_eq_zero fun j hj ↦
          hlam_zero_of_ge j (hr₀_k.trans (Nat.le_of_not_lt (Finset.mem_filter.mp hj).2))
      rw [htail0, add_zero]
      exact (Finset.sum_bij (fun (a : Fin k) _ ↦ Fin.castLE hkn a)
        (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩)
        (fun _ _ _ _ h ↦ Fin.castLE_injective hkn h)
        (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)).symm
    have hle_each (a : Fin k) : ‖A_hat.toEuclideanLin (WithLp.toLp 2 (V.col a))‖ ^ 2 ≤ sv a.1 := by
      rw [norm_toEuclideanLin_col_topRitzVectors_sq A_hat Z hkp hH a]
      exact eigenvalues₀_ritzGram_le A_hat hZ hH _
    have heq_i := (Finset.sum_eq_sum_iff_of_le fun a _ ↦ hle_each a).mp hsum_eq i
      (Finset.mem_univ i)
    rw [heq_i, sub_self, abs_zero,
      show (A_hat.toEuclideanLin.singularValues k) ^ 2 = lam_k from rfl, hlam_k_zero, mul_zero]

/-- **Deterministic low-rank Krylov approximation and Ritz value bound**
(`[Meyer2023, Thm. 2]`, deterministic core of `\label{cor:lr}` in `arXiv_new.tex:1135--1152`):
if `Q` spans top-`k` right singular vectors of `A_hat`, `Z` is an orthonormal basis of
`K_ℓ(A_hatᵀ * A_hat, Ω)`, `directedProjectionGap (range Q) (K_d(A_hatᵀ * A_hat, Ω)) < 1` with
`tan θ₀ ≤ γ`, and `ℓ - d - 1 ≥ (30 / √ε) * (log (1 / ε) + log (1 + γ) + 1)` (`0 < ε ≤ 1`),
then the top-`k` Ritz vectors `V` satisfy:
1. `‖A_hat - A_hat * V * Vᵀ‖₂ ≤ (1 + ε) * ‖A_hat - A_hat.truncatedSVD k‖₂`,
2. `‖A_hat - A_hat * V * Vᵀ‖_F ≤ (1 + ε) * ‖A_hat - A_hat.truncatedSVD k‖_F`, and
3. `∀ i : Fin k, |‖A_hat *ᵥ V.col i‖₂^2 - σ_i^2| ≤ ε * σ_k^2`. -/
theorem meyer_lowRank_and_ritz_of_tan_le {N n b d ℓ p k : ℕ}
    (hd : 1 ≤ d) (hdℓ : d + 1 ≤ ℓ) (hkn : k ≤ n) (hkp : k ≤ p)
    (A_hat : Matrix (Fin N) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin b) ℝ)
    (Q : Matrix (Fin n) (Fin k) ℝ) (hQ : Qᵀ * Q = 1)
    (hAQ : (A_hatᵀ * A_hat) * Q =
      Q * Matrix.diagonal (fun i : Fin k ↦ (A_hat.toEuclideanLin.singularValues i.1) ^ 2))
    (Z : Matrix (Fin n) (Fin p) ℝ) (hZ : Zᵀ * Z = 1)
    (hZ_range : LinearMap.range Z.toEuclideanLin = blockKrylovSubspace (A_hatᵀ * A_hat) Ω ℓ)
    (hgap : (LinearMap.range Q.toEuclideanLin).directedProjectionGap
      (blockKrylovSubspace (A_hatᵀ * A_hat) Ω d) < 1)
    {γ ε : ℝ} (hγ : 0 ≤ γ)
    (htan : Real.tan ((LinearMap.range Q.toEuclideanLin).principalAngles
      (blockKrylovSubspace (A_hatᵀ * A_hat) Ω d) 0) ≤ γ)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hℓ : 30 / Real.sqrt ε * (Real.log (1 / ε) + Real.log (1 + γ) + 1) ≤
      ((ℓ - d - 1 : ℕ) : ℝ)) :
    let V := topRitzVectors (A_hatᵀ * A_hat) (isHermitian_transpose_mul_self A_hat) Z hkp
    Matrix.l2OpNorm (A_hat - A_hat * V * Vᵀ) ≤
      (1 + ε) * Matrix.l2OpNorm (A_hat - A_hat.truncatedSVD k) ∧
    ‖A_hat - A_hat * V * Vᵀ‖ ≤ (1 + ε) * ‖A_hat - A_hat.truncatedSVD k‖ ∧
    (∀ i : Fin k, |‖A_hat.toEuclideanLin (WithLp.toLp 2 (V.col i))‖ ^ 2 -
        (A_hat.toEuclideanLin.singularValues i.1) ^ 2| ≤
        ε * (A_hat.toEuclideanLin.singularValues k) ^ 2) := by
  let A := A_hatᵀ * A_hat; let hA := isHermitian_transpose_mul_self A_hat
  let V := topRitzVectors A hA Z hkp
  have hVtV : Vᵀ * V = 1 := topRitzVectors_transpose_mul_self A hA Z hZ hkp
  obtain ⟨E, hEtE, hEEt, hEQ, hEtAE⟩ := extend_eigenbasis hkn A_hat Q hQ hAQ
  let sv : ℕ → ℝ := fun j ↦ (A_hat.toEuclideanLin.singularValues j) ^ 2
  let lam : Fin n → ℝ := fun j ↦ sv j.1; let lam_k : ℝ := sv k
  have hEtAE' : Eᵀ * (A_hatᵀ * A_hat) * E = Matrix.diagonal lam := hEtAE
  have hlam0 (j : Fin n) : 0 ≤ lam j := sq_nonneg _
  have hsv_anti : ∀ i j, i ≤ j → sv j ≤ sv i :=
    fun _ _ h ↦ A_hat.toEuclideanLin.sq_singularValues_antitone h
  have hsvd_l2 : Matrix.l2OpNorm (A_hat - A_hat.truncatedSVD k) = Real.sqrt lam_k := by
    rw [l2OpNorm_sub_truncatedSVD_eq, Real.sqrt_sq (A_hat.toEuclideanLin.singularValues_nonneg k)]
  rcases eq_or_lt_of_le (sq_nonneg (A_hat.toEuclideanLin.singularValues k) : 0 ≤ lam_k) with
    hlam_k0 | hlam_k_pos
  · exact meyer_deg_case_aux hd hdℓ hkn hkp A_hat Ω Q hQ Z hZ hZ_range hgap htan hε0
      hEtE hEEt hEQ hEtAE hlam_k0
  · -- Non-degenerate case `0 < σ_k^2`: `k < n`, Chebyshev lifts, Sylvester/Frobenius/Ritz bounds.
    have hk_lt_n : k < n := by
      by_contra hge
      have hfin : Module.finrank ℝ (LinearMap.range A_hat.toEuclideanLin) ≤ k :=
        LinearMap.finrank_range_le A_hat.toEuclideanLin |>.trans
          (by rw [finrank_euclideanSpace_fin]; omega)
      have hz := A_hat.toEuclideanLin.singularValues_eq_zero_iff_le_finrank_range.mpr hfin
      have : lam_k = 0 := by dsimp only [lam_k, sv]; rw [hz, sq, mul_zero]
      linarith
    let ε₀ : ℝ := min ε (1 / 2); have hε₀_pos : 0 < ε₀ := lt_min hε0 (by norm_num)
    have hε₀_half : ε₀ ≤ 1 / 2 := min_le_right _ _; have hε₀_le : ε₀ ≤ ε := min_le_left _ _
    let m_deg := ℓ - d - 1
    have hm_deg : 10 / Real.sqrt ε₀ * (Real.log (1 / ε₀) + Real.log (1 + γ) + 1) ≤ m_deg :=
      (step_count_eps0_le hγ hε0 hε1).trans hℓ
    let δ₁ : ℝ := γ / chebReal m_deg (1 + ε₀)
    have hcheb_lb : 64 * (1 + γ) / ε₀ ^ 2 ≤ chebReal m_deg (1 + ε₀) := by
      simpa only [one_mul] using chebReal_ge_of_log_le hε₀_pos hε₀_half hγ le_rfl
        (by linarith : 1 * (1 + ε₀ / 2) ≤ 1 + ε₀) hm_deg
    have hcheb_pos : 0 < chebReal m_deg (1 + ε₀) := lt_of_lt_of_le (by positivity) hcheb_lb
    have hδ₁_nn : 0 ≤ δ₁ := div_nonneg hγ hcheb_pos.le
    have hδ₁_le : δ₁ ≤ ε₀ ^ 2 / 64 := by
      have hε₀_ne : ε₀ ≠ 0 := hε₀_pos.ne'
      dsimp only [δ₁]; rw [div_le_iff₀ hcheb_pos]
      calc γ ≤ (1 + γ) := by linarith
        _ = (ε₀ ^ 2 / 64) * (64 * (1 + γ) / ε₀ ^ 2) := by field_simp
        _ ≤ (ε₀ ^ 2 / 64) * chebReal m_deg (1 + ε₀) :=
          mul_le_mul_of_nonneg_left hcheb_lb (by positivity)
    let r := (Finset.univ.filter fun j : Fin n ↦ (1 + ε₀ / 2) * lam_k < sv j.1).card
    obtain ⟨hr_n, hr_iff⟩ := antitone_filter_gt_iff_lt_card hsv_anti ((1 + ε₀ / 2) * lam_k)
    have hrk : r ≤ k := by
      by_contra hgt; have h := (hr_iff ⟨k, hk_lt_n⟩).mpr (Nat.lt_of_not_ge hgt)
      change (1 + ε₀ / 2) * lam_k < lam_k at h; nlinarith only [h, hε₀_pos, hlam_k_pos]
    have hlam_top (a : Fin r) : (1 + ε₀ / 2) * lam_k < lam (Fin.castLE (hrk.trans hkn) a) :=
      (hr_iff _).mpr a.isLt
    have hlam_tail (j : Fin n) (hj : k ≤ j.1) : lam j ≤ lam_k := hsv_anti k j.1 hj
    have hsqrt_pos : 0 < Real.sqrt lam_k := Real.sqrt_pos.mpr hlam_k_pos
    have hsqrt_ne : Real.sqrt lam_k ≠ 0 := hsqrt_pos.ne'
    have hlam_k_ne : lam_k ≠ 0 := hlam_k_pos.ne'
    let f₁ : Fin r ↪ Fin k := ⟨Fin.castLE hrk, Fin.castLE_injective hrk⟩
    have hlam_f₁ (a : Fin r) : (1 + ε₀ / 2) * lam_k < lam (Fin.castLE hkn (f₁ a)) := hlam_top a
    have hf₁_trans : f₁.trans (castLEEmb hkn) = segEmb 0 r (by omega) := by
      ext a; simp [f₁, segEmb_apply]
    obtain ⟨X₁, hX₁_K, hX₁_top0, hX₁_orth0, hX₁_tail_gen⟩ :=
      cheb_poly_lift hd hdℓ hkn hQ hEtE hEEt hEQ hlam0 hEtAE hgap hγ htan hlam_k_pos f₁
        (fun a ↦ by nlinarith only [hlam_f₁ a, hε₀_pos, hlam_k_pos])
    have hX₁_mem (a : Fin r) : WithLp.toLp 2 (X₁.col a) ∈ LinearMap.range Z.toEuclideanLin :=
      hZ_range ▸ hX₁_K a
    let Q₁ := subCols E (segEmb 0 r (by omega))
    let Q_mid := subCols E (segEmb r (k - r) (by omega))
    let Q_tail := subCols E (segEmb k (n - k) (by omega))
    have hX₁_top : Q₁ᵀ * X₁ = 1 := by simpa only [Q₁, hf₁_trans] using hX₁_top0
    have hX₁_mid : Q_midᵀ * X₁ = 0 := by
      let g_mid : Fin (k - r) ↪ Fin k := segEmb r (k - r) (by omega)
      have hg_eq : g_mid.trans (castLEEmb hkn) = segEmb r (k - r) (by omega) := by
        ext b; simp [g_mid, segEmb_apply]
      simpa only [Q_mid, hg_eq] using hX₁_orth0 g_mid (fun b a heq ↦ by
        have := congrArg Fin.val heq; simp [g_mid, f₁, segEmb_apply] at this; omega)
    obtain ⟨S_tail, hQt_X₁, hS_tail_bd⟩ :=
      hX₁_tail_gen (segEmb k (n - k) (by omega)) (fun c ↦ by simp [segEmb_apply])
        (fun c ↦ hlam_tail _ (by simp [segEmb_apply])) (x_cheb := 1 + ε₀) (by linarith)
        (fun a ↦ by
          have hdiv := (lt_div_iff₀ hlam_k_pos).mpr (hlam_f₁ a)
          linarith [show 2 * lam (Fin.castLE hkn (f₁ a)) / lam_k =
            2 * (lam (Fin.castLE hkn (f₁ a)) / lam_k) by ring])
    let D_sqrt1 := Matrix.diagonal fun a : Fin r ↦ Real.sqrt (lam (Fin.castLE (hrk.trans hkn) a))
    let D₁ := Matrix.diagonal fun a : Fin r ↦ lam (Fin.castLE (hrk.trans hkn) a)
    let D_sqrt_tail :=
      Matrix.diagonal fun c : Fin (n - k) ↦ Real.sqrt (lam (segEmb k (n - k) (by omega) c))
    let D_tail := Matrix.diagonal fun c : Fin (n - k) ↦ lam (segEmb k (n - k) (by omega) c)
    have hDst_norm : Matrix.l2OpNorm D_sqrt_tail ≤ Real.sqrt lam_k :=
      l2OpNorm_diagonal_le _ (Real.sqrt_nonneg _) fun c ↦ by
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt (hlam_tail _ (by simp [segEmb_apply]))
    have hS_Dsqrt1 : Matrix.l2OpNorm (S_tail * D_sqrt1) ≤ δ₁ := by
      refine (hS_tail_bd (fun a ↦ Real.sqrt (lam (Fin.castLE (hrk.trans hkn) a)))
        (1 / Real.sqrt lam_k) (by positivity) fun a ↦ ?_).trans_eq ?_
      · have hta : lam_k ≤ lam (Fin.castLE hkn (f₁ a)) := by
          nlinarith only [hlam_f₁ a, hε₀_pos, hlam_k_pos]
        have hpos_a : 0 < lam (Fin.castLE hkn (f₁ a)) := lt_of_lt_of_le hlam_k_pos hta
        rw [abs_of_nonneg (Real.sqrt_nonneg _), show Fin.castLE (hrk.trans hkn) a =
          Fin.castLE hkn (f₁ a) from rfl, show Real.sqrt (lam (Fin.castLE hkn (f₁ a))) /
          lam (Fin.castLE hkn (f₁ a)) = 1 / Real.sqrt (lam (Fin.castLE hkn (f₁ a))) by
            rw [div_eq_div_iff hpos_a.ne' (Real.sqrt_pos.mpr hpos_a).ne', one_mul,
              Real.mul_self_sqrt hpos_a.le]]
        exact one_div_le_one_div_of_le hsqrt_pos (Real.sqrt_le_sqrt hta)
      · change Real.sqrt lam_k * δ₁ * (1 / Real.sqrt lam_k) = δ₁
        field_simp
    have hQt_X₁' : Q_tailᵀ * X₁ = D_sqrt_tail * S_tail := hQt_X₁
    have hX₁_tail_D1 : Matrix.l2OpNorm ((Q_tailᵀ * X₁) * D_sqrt1) ≤ δ₁ * Real.sqrt lam_k := by
      rw [hQt_X₁', Matrix.mul_assoc]
      exact (l2OpNorm_mul_le_mul hDst_norm hS_Dsqrt1 (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _)
    have hS_one : Matrix.l2OpNorm S_tail ≤ δ₁ / Real.sqrt lam_k := by
      simpa only [Matrix.diagonal_one, Matrix.mul_one] using
        (hS_tail_bd (fun _ ↦ 1) (1 / lam_k) (by positivity) fun a ↦ by
          rw [abs_one]
          exact one_div_le_one_div_of_le hlam_k_pos
            (by nlinarith only [hlam_f₁ a, hε₀_pos, hlam_k_pos])
        ).trans_eq (by
          change Real.sqrt lam_k * δ₁ * (1 / lam_k) = δ₁ / Real.sqrt lam_k; rw [eq_div_iff hsqrt_ne]
          calc Real.sqrt lam_k * δ₁ * (1 / lam_k) * Real.sqrt lam_k
              = δ₁ * ((Real.sqrt lam_k * Real.sqrt lam_k) / lam_k) := by ring
            _ = δ₁ := by rw [Real.mul_self_sqrt hlam_k_pos.le, div_self hlam_k_ne, mul_one])
    have hX₁_tail : Matrix.l2OpNorm (Q_tailᵀ * X₁) ≤ δ₁ := by
      rw [hQt_X₁']; exact (l2OpNorm_mul_le_mul hDst_norm hS_one (Real.sqrt_nonneg _)).trans_eq
        (mul_div_cancel₀ δ₁ hsqrt_ne)
    have hX₁_tail_lam : Matrix.l2OpNorm (D_tail * (Q_tailᵀ * X₁)) ≤ δ₁ * lam_k := by
      have hD_prod : Matrix.l2OpNorm (D_tail * D_sqrt_tail) ≤ lam_k * Real.sqrt lam_k := by
        rw [Matrix.diagonal_mul_diagonal]; refine l2OpNorm_diagonal_le _ (by positivity) fun c ↦ ?_
        have hle := hlam_tail _ (by simp [segEmb_apply] : k ≤ (segEmb k (n - k) (by omega) c).1)
        rw [abs_mul, abs_of_nonneg (hlam0 _), abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_mul hle (Real.sqrt_le_sqrt hle) (Real.sqrt_nonneg _) hlam_k_pos.le
      rw [hQt_X₁', ← Matrix.mul_assoc]
      exact (l2OpNorm_mul_le_mul hD_prod hS_one (by positivity)).trans_eq (by field_simp)
    have hX₁_tail_lam1 : Matrix.l2OpNorm ((Q_tailᵀ * X₁) * D₁) ≤ δ₁ * lam_k := by
      have hS_D1 : Matrix.l2OpNorm (S_tail * D₁) ≤ Real.sqrt lam_k * δ₁ :=
        (hS_tail_bd (fun a ↦ lam (Fin.castLE (hrk.trans hkn) a)) 1 zero_le_one fun a ↦ by
          have hpos_a : 0 < lam (Fin.castLE hkn (f₁ a)) :=
            lt_of_lt_of_le (by positivity) (hlam_f₁ a).le
          change |lam (Fin.castLE hkn (f₁ a))| / lam (Fin.castLE hkn (f₁ a)) ≤ 1
          rw [abs_of_pos hpos_a]; exact (div_self hpos_a.ne').le).trans_eq (mul_one _)
      rw [hQt_X₁', Matrix.mul_assoc]
      exact (l2OpNorm_mul_le_mul hDst_norm hS_D1 (Real.sqrt_nonneg _)).trans_eq
        (by rw [← mul_assoc, Real.mul_self_sqrt hlam_k_pos.le, mul_comm])
    have hE_part3 : Q₁ * Q₁ᵀ + Q_mid * Q_midᵀ + Q_tail * Q_tailᵀ = 1 :=
      subCols_part3_eq_one hrk hkn hEEt
    have hsyl := sylvester_orth_top_bound hrk hkn hkp hZ hEtE hEEt hlam0 (fun _ ↦ rfl) hEtAE'
      hlam_k_pos hε₀_pos hε₀_half hδ₁_le hδ₁_nn hlam_top hlam_tail X₁ hX₁_mem hX₁_top hX₁_mid
      hX₁_tail_D1 hX₁_tail_lam hX₁_tail_lam1 hX₁_tail
    have hl2_bound : Matrix.l2OpNorm (A_hat - A_hat * V * Vᵀ) ≤
        (1 + ε) * Matrix.l2OpNorm (A_hat - A_hat.truncatedSVD k) := by
      rw [hsvd_l2]
      refine l2OpNorm_le_of_forall_norm_toEuclideanLin _ (by positivity) fun x ↦ ?_
      let y := (1 - V * Vᵀ).toEuclideanLin x
      have hy_eq : y = x - (LinearMap.range V.toEuclideanLin).starProjection x := by
        dsimp only [y]
        rw [map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply,
          ← starProjection_range_eq_mul_transpose hVtV]
      have hy_orth : y ∈ (LinearMap.range V.toEuclideanLin)ᗮ :=
        hy_eq ▸ (LinearMap.range V.toEuclideanLin).sub_starProjection_mem_orthogonal x
      have hy_norm : ‖y‖ ≤ ‖x‖ := by
        have hp :=
          Submodule.norm_sq_eq_add_norm_sq_starProjection x (LinearMap.range V.toEuclideanLin)
        rw [Submodule.starProjection_orthogonal_val, ← hy_eq] at hp
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
          linarith [sq_nonneg ‖(LinearMap.range V.toEuclideanLin).starProjection x‖])
      let pZ := (LinearMap.range Z.toEuclideanLin).starProjection y; let qZ := y - pZ
      have hqZ_le : ‖qZ‖ ≤ ‖y‖ := by
        have hp :=
          Submodule.norm_sq_eq_add_norm_sq_starProjection y (LinearMap.range Z.toEuclideanLin)
        rw [Submodule.starProjection_orthogonal_val] at hp
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith [sq_nonneg ‖pZ‖])
      have hX1_qZ : X₁ᵀ.toEuclideanLin qZ = 0 := by
        ext a; change ∑ s, X₁ s a * qZ.ofLp s = 0; rw [← inner_toLp_col]
        exact Submodule.inner_right_of_mem_orthogonal (hX₁_mem a)
          ((LinearMap.range Z.toEuclideanLin).sub_starProjection_mem_orthogonal y)
      have hQ1_qZ : D_sqrt1.toEuclideanLin (Q₁ᵀ.toEuclideanLin qZ) =
          -(((Q_tailᵀ * X₁) * D_sqrt1)ᵀ.toEuclideanLin (Q_tailᵀ.toEuclideanLin qZ)) := by
        have hX1tQ1 : X₁ᵀ * Q₁ = 1 := by
          simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hX₁_top
        have hX1tQm : X₁ᵀ * Q_mid = 0 := by
          simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hX₁_mid
        have hmat : Q₁ᵀ + (Q_tailᵀ * X₁)ᵀ * Q_tailᵀ = X₁ᵀ := by
          calc Q₁ᵀ + (Q_tailᵀ * X₁)ᵀ * Q_tailᵀ
              = (X₁ᵀ * Q₁) * Q₁ᵀ + (X₁ᵀ * Q_mid) * Q_midᵀ + (X₁ᵀ * Q_tail) * Q_tailᵀ := by
                rw [hX1tQ1, hX1tQm, Matrix.one_mul, Matrix.zero_mul, add_zero]
                simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
            _ = X₁ᵀ * (Q₁ * Q₁ᵀ + Q_mid * Q_midᵀ + Q_tail * Q_tailᵀ) := by
                simp only [Matrix.mul_add, Matrix.mul_assoc]
            _ = X₁ᵀ := by rw [hE_part3, Matrix.mul_one]
        have hsum0 :
            Q₁ᵀ.toEuclideanLin qZ + (Q_tailᵀ * X₁)ᵀ.toEuclideanLin (Q_tailᵀ.toEuclideanLin qZ) =
              0 := by
          rw [← toEuclideanLin_mul_apply (Q_tailᵀ * X₁)ᵀ Q_tailᵀ qZ, ← LinearMap.add_apply,
            ← map_add, hmat, hX1_qZ]
        rw [eq_neg_of_add_eq_zero_left hsum0, map_neg]; congr 1
        have hDtr : D_sqrt1ᵀ = D_sqrt1 := Matrix.diagonal_transpose _
        conv_lhs =>
          rw [← toEuclideanLin_mul_apply D_sqrt1 (Q_tailᵀ * X₁)ᵀ, ← hDtr, ← Matrix.transpose_mul]
      have hD1_qZ_le : ‖D_sqrt1.toEuclideanLin (Q₁ᵀ.toEuclideanLin qZ)‖ ≤
          δ₁ * Real.sqrt lam_k * ‖y‖ := by
        rw [hQ1_qZ, norm_neg]
        have htr_norm : Matrix.l2OpNorm ((Q_tailᵀ * X₁) * D_sqrt1)ᵀ ≤ δ₁ * Real.sqrt lam_k := by
          rw [Matrix.l2OpNorm_transpose]; exact hX₁_tail_D1
        have hQt_qZ : ‖Q_tailᵀ.toEuclideanLin qZ‖ ≤ ‖y‖ :=
          ((norm_toEuclideanLin_le_l2OpNorm Q_tailᵀ qZ).trans
            (mul_le_mul_of_nonneg_right
              (l2OpNorm_transpose_le_one (subCols_transpose_mul_self hEtE _))
              (norm_nonneg _))).trans
            (by rw [one_mul]; exact hqZ_le)
        exact (norm_toEuclideanLin_le_l2OpNorm _ _).trans
          (mul_le_mul htr_norm hQt_qZ (norm_nonneg _) (by positivity))
      have hD1_y : ‖D_sqrt1.toEuclideanLin (Q₁ᵀ.toEuclideanLin y)‖ ≤
          (ε₀ / 2) * Real.sqrt lam_k * ‖y‖ := by
        have hy_split : y = pZ + qZ := (add_sub_cancel pZ y).symm
        conv_lhs => rw [hy_split, map_add, map_add]
        have h1 := (hsyl y hy_orth).trans
          (mul_le_mul_of_nonneg_left
            ((LinearMap.range Z.toEuclideanLin).norm_starProjection_apply_le y) (by positivity))
        have hcoef : ε₀ / 4 + δ₁ ≤ ε₀ / 2 := by nlinarith only [hδ₁_le, hε₀_pos, hε₀_half]
        calc ‖D_sqrt1.toEuclideanLin (Q₁ᵀ.toEuclideanLin pZ) +
                D_sqrt1.toEuclideanLin (Q₁ᵀ.toEuclideanLin qZ)‖
            ≤ (ε₀ / 4) * Real.sqrt lam_k * ‖y‖ + δ₁ * Real.sqrt lam_k * ‖y‖ :=
              (norm_add_le _ _).trans (add_le_add h1 hD1_qZ_le)
          _ = (ε₀ / 4 + δ₁) * Real.sqrt lam_k * ‖y‖ := by ring
          _ ≤ (ε₀ / 2) * Real.sqrt lam_k * ‖y‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _)) (norm_nonneg _)
      have hAy_sq : ‖A_hat.toEuclideanLin y‖ ^ 2 ≤ ((1 + ε) * Real.sqrt lam_k * ‖x‖) ^ 2 := by
        have hAy_E : ‖A_hat.toEuclideanLin y‖ ^ 2 =
            ∑ j : Fin n, lam j * (Eᵀ.toEuclideanLin y).ofLp j ^ 2 := by
          have hAEt : E * Matrix.diagonal lam * Eᵀ = A := by
            calc E * Matrix.diagonal lam * Eᵀ = E * (Eᵀ * A * E) * Eᵀ := by rw [hEtAE']
              _ = (E * Eᵀ) * A * (E * Eᵀ) := by simp only [Matrix.mul_assoc]
              _ = A := by rw [hEEt, Matrix.one_mul, Matrix.mul_one]
          have hE_adj : E.toEuclideanLin = LinearMap.adjoint Eᵀ.toEuclideanLin := by
            rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
              Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
          conv_lhs =>
            rw [← inner_transpose_mul_self A_hat y, show A_hatᵀ * A_hat = A from rfl, ← hAEt,
              Matrix.mul_assoc E, toEuclideanLin_mul_apply E, hE_adj,
              LinearMap.adjoint_inner_right, toEuclideanLin_mul_apply (Matrix.diagonal lam) Eᵀ,
              PiLp.inner_apply]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          change (Matrix.diagonal lam *ᵥ (Eᵀ.toEuclideanLin y).ofLp) j *
            starRingEnd ℝ ((Eᵀ.toEuclideanLin y).ofLp j) = _
          rw [Matrix.mulVec_diagonal, conj_trivial]; ring
        have hD1_eq : ‖D_sqrt1.toEuclideanLin (Q₁ᵀ.toEuclideanLin y)‖ ^ 2 =
            ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < r),
              lam j * (Eᵀ.toEuclideanLin y).ofLp j ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          refine Finset.sum_bij (fun a _ ↦ Fin.castLE (hrk.trans hkn) a)
            (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩)
            (fun _ _ _ _ h ↦ Fin.castLE_injective _ h)
            (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            fun a _ ↦ ?_
          change ‖(D_sqrt1 *ᵥ (Q₁ᵀ.toEuclideanLin y).ofLp) a‖ ^ 2 = _
          rw [Matrix.mulVec_diagonal, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (hlam0 _)]
          congr 2
          simp only [Q₁, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
            dotProduct, Matrix.transpose_apply, subCols_apply]
          exact Finset.sum_congr rfl fun s _ ↦ by
            rw [show segEmb 0 r (by omega) a = Fin.castLE (hrk.trans hkn) a from
              Fin.ext (by simp [segEmb_apply])]
        have hrest_le : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 < r),
              lam j * (Eᵀ.toEuclideanLin y).ofLp j ^ 2 ≤
            (1 + ε₀ / 2) * lam_k * ‖y‖ ^ 2 := by
          have hle_j (j : Fin n) (hj : ¬ j.1 < r) : lam j ≤ (1 + ε₀ / 2) * lam_k :=
            le_of_not_gt fun hgt ↦ hj ((hr_iff j).mp hgt)
          calc ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 < r),
                lam j * (Eᵀ.toEuclideanLin y).ofLp j ^ 2
              ≤ ∑ j : Fin n, (1 + ε₀ / 2) * lam_k * (Eᵀ.toEuclideanLin y).ofLp j ^ 2 :=
                (Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right
                  (hle_j j (Finset.mem_filter.mp hj).2) (sq_nonneg _)).trans
                  (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity)
            _ = (1 + ε₀ / 2) * lam_k * ‖Eᵀ.toEuclideanLin y‖ ^ 2 := by
                rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
                simp_rw [Real.norm_eq_abs, sq_abs]
            _ = (1 + ε₀ / 2) * lam_k * ‖y‖ ^ 2 := by
                have hEt_orth : (Eᵀ)ᵀ * Eᵀ = 1 := by simpa using hEEt
                rw [isometry_toEuclideanLin hEt_orth]
        have hD1_sq : ‖D_sqrt1.toEuclideanLin (Q₁ᵀ.toEuclideanLin y)‖ ^ 2 ≤
            (ε₀ / 2) ^ 2 * lam_k * ‖y‖ ^ 2 := by
          have hlk_nn : 0 ≤ lam_k := hlam_k_pos.le
          have h := pow_le_pow_left₀ (norm_nonneg _) hD1_y 2
          rw [mul_pow, mul_pow, Real.sq_sqrt hlk_nn] at h; linarith only [h]
        rw [hAy_E, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.1 < r),
          ← hD1_eq]
        calc ‖D_sqrt1.toEuclideanLin (Q₁ᵀ.toEuclideanLin y)‖ ^ 2 +
              ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 < r),
                lam j * (Eᵀ.toEuclideanLin y).ofLp j ^ 2
            ≤ ((ε₀ / 2) ^ 2 + (1 + ε₀ / 2)) * lam_k * ‖y‖ ^ 2 := by linarith [hD1_sq, hrest_le]
          _ ≤ (1 + ε) ^ 2 * lam_k * ‖y‖ ^ 2 := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right ?_ hlam_k_pos.le) (sq_nonneg _)
              nlinarith only [hε₀_le, hε₀_pos]
          _ ≤ (1 + ε) ^ 2 * lam_k * ‖x‖ ^ 2 :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg _) hy_norm 2) (by positivity)
          _ = ((1 + ε) * Real.sqrt lam_k * ‖x‖) ^ 2 := by
              rw [mul_pow, mul_pow, Real.sq_sqrt hlam_k_pos.le]
      have hAx_eq : (A_hat - A_hat * V * Vᵀ).toEuclideanLin x = A_hat.toEuclideanLin y := by
        dsimp only [y]
        rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, toEuclideanLin_one_apply,
          Matrix.mul_assoc A_hat V Vᵀ, toEuclideanLin_mul_apply A_hat (V * Vᵀ), ← map_sub]
      rw [hAx_eq]; exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hAy_sq
    have hfrob_bound : ‖A_hat - A_hat * V * Vᵀ‖ ≤
        (1 + ε) * ‖A_hat - A_hat.truncatedSVD k‖ :=
      meyer_frob_bound_aux hd hdℓ hrk hkn hkp hk_lt_n A_hat Ω hQ hZ hZ_range hgap hγ htan
        hε₀_pos hε₀_half hε₀_le rfl hδ₁_nn hδ₁_le hEtE hEEt hEQ (fun _ ↦ rfl) hsv_anti hEtAE
        hlam_k_pos hr_iff hX₁_mem hX₁_top hX₁_mid hQt_X₁' hS_Dsqrt1
    have hritz_bound (i : Fin k) :
        |‖A_hat.toEuclideanLin (WithLp.toLp 2 (V.col i))‖ ^ 2 - sv i.1| ≤ ε * lam_k :=
      meyer_ritz_bound_aux hd hdℓ hrk hkn hkp hk_lt_n A_hat Ω hQ hZ hZ_range hgap hγ htan
        hε₀_pos hε₀_half hε₀_le rfl hδ₁_nn hδ₁_le hEtE hEEt hEQ (fun _ ↦ rfl) hsv_anti
        hEtAE hlam_k_pos hr_iff hX₁_mem hX₁_top hX₁_mid hX₁_tail_D1 i
    exact ⟨hl2_bound, hfrob_bound, hritz_bound⟩
end MainLowRankTheorem
end Papers.arxiv_2507_10144
