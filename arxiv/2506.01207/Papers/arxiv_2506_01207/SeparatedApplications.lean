module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irina-Beatrice Haas, Yuji Nakatsukasa,
   "Sharp error bounds for approximate eigenvalues and singular values from subspace methods",
   arXiv:2506.01207 (v2), https://arxiv.org/abs/2506.01207. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_01207.SeparatedBounds

import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Asymptotic Sharpness and Applications for Separated Ritz Values

Asymptotic convergence, quartic sharpness, and end-to-end Rayleigh–Ritz, approximate-gap, Lanczos,
and graded-residual applications for well-separated Ritz values of Hermitian matrices over
`[RCLike 𝕜]`, formalizing the asymptotic analysis of Sections 1 and 3.1 together with Sections 5.1
and 6 of `main.tex` (`arXiv:2506.01207v2`).

## Main declarations

- `Papers.«arxiv-2506.01207».tendsto_separated_factor_nhds_zero`,
  `Papers.«arxiv-2506.01207».existsUnique_eigenvalues₀_blockDiag_eq_of_separated`,
  `Papers.«arxiv-2506.01207».abs_eigenvalues₀_sub_sq_div_le_quartic_of_scalar_compl`,
  `Papers.«arxiv-2506.01207».tendsto_separated_error_div_norm_sq_scalar_compl`,
  `Papers.«arxiv-2506.01207».exists_embedding_rayleighRitz_separated_error_le`,
  `Papers.«arxiv-2506.01207».exists_eigenvalues₀_abs_sub_le_of_approx_ritz_gap`,
  `Papers.«arxiv-2506.01207».exists_eigenvalues₀_lanczos_separated_error_le`,
  `Papers.«arxiv-2506.01207».exists_graded_ritz_strictly_sharper_than_weyl_and_global`.

## Source correspondence

`main.tex` (`arXiv:2506.01207v2`, Sections 1, 3.1, and 5.1): asymptotic and quartic sharpness
(`Papers.«arxiv-2506.01207».tendsto_separated_factor_nhds_zero`..
`Papers.«arxiv-2506.01207».tendsto_separated_error_div_norm_sq_scalar_compl`), and
Rayleigh–Ritz, approximate-gap, Lanczos, and graded-residual witnesses
(`Papers.«arxiv-2506.01207».exists_embedding_rayleighRitz_separated_error_le`..
`Papers.«arxiv-2506.01207».exists_graded_ritz_strictly_sharper_than_weyl_and_global`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_01207

open Filter Topology Matrix
open scoped InnerProductSpace Matrix

/-! ### 1. Asymptotic Convergence and Quartic Sharpness -/

section AsymptoticsAndSharpness

private lemma norm_toLp_real_smul_col {𝕜 m k : Type*} [RCLike 𝕜] [Fintype m]
    (E : Matrix m k 𝕜) (ε : ℝ) (j : k) :
    ‖WithLp.toLp 2 (((ε : 𝕜) • E).col j)‖ = |ε| * ‖WithLp.toLp 2 (E.col j)‖ := by
  rw [show (WithLp.toLp 2 (((ε : 𝕜) • E).col j) : EuclideanSpace 𝕜 m) =
    (ε : 𝕜) • WithLp.toLp 2 (E.col j) by ext; rfl, norm_smul, RCLike.norm_ofReal]

private lemma tendsto_sum_finset {α β ι : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] {x : α} {s : Finset ι} {f : ι → α → β} {g : ι → β}
    (hf : ∀ j ∈ s, Tendsto (f j) (𝓝 x) (𝓝 (g j))) :
    Tendsto (fun a ↦ ∑ j ∈ s, f j a) (𝓝 x) (𝓝 (∑ j ∈ s, g j)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add (ih fun r hr ↦ hf r (Finset.mem_insert_of_mem hr))

private lemma isHermitian_scalar_mul_one {𝕜 m : Type*} [RCLike 𝕜] [DecidableEq m] (c : ℝ) :
    ((c : 𝕜) • (1 : Matrix m m 𝕜)).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, conjTranspose_one, RCLike.star_def, RCLike.conj_ofReal]

private lemma quartic_eps_bounds {k : Type*} [Fintype k] [DecidableEq k] (i : k)
    {g_c : ℝ} (hg_c : 0 < g_c) {g_off nG : k → ℝ} (hg_off : ∀ j, j ≠ i → 0 < g_off j)
    (hnG : ∀ j, 0 ≤ nG j) :
    let S₀ := ∑ j ∈ Finset.univ.erase i, 2 * nG j ^ 2 / g_off j
    let C_lam := 4 * nG i ^ 2 / g_c; let C_y := 4 * nG i / g_c
    let C_x : k → ℝ := fun j ↦ 2 * nG j * C_y / g_off j
    let S_x := ∑ j ∈ Finset.univ.erase i, C_x j ^ 2
    ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, |ε| < ε₀ →
      |ε| ≤ 1 ∧ ε ^ 2 ≤ |ε| ∧ ε ^ 4 ≤ |ε| ∧
      |ε| * nG i ≤ g_c / 2 ∧ (∀ j, j ≠ i → |ε| * nG i ≤ g_off j / 2) ∧
      ε ^ 2 * S₀ ≤ g_c / 4 ∧ C_lam * ε ^ 2 ≤ g_c / 2 ∧
      (∀ j, j ≠ i → C_lam * ε ^ 2 ≤ g_off j / 2) ∧
      (C_y * |ε|) ^ 2 ≤ 1 / 4 ∧ ε ^ 4 * S_x ≤ 1 / 4 := by
  intro S₀ C_lam C_y C_x S_x
  let S_off := ∑ j ∈ Finset.univ.erase i, (g_off j)⁻¹
  have hS_off : 0 ≤ S_off := Finset.sum_nonneg fun j hj ↦
    inv_nonneg.mpr (hg_off j (Finset.ne_of_mem_erase hj)).le
  have hS₀ : 0 ≤ S₀ := Finset.sum_nonneg fun j hj ↦
    div_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (hg_off j (Finset.ne_of_mem_erase hj)).le
  have hS_x : 0 ≤ S_x := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _; have hCi := hnG i
  have hClam : 0 ≤ C_lam := div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hg_c.le
  let t1 := 2 * nG i / g_c; let t2 := 2 * nG i * S_off; let t3 := 4 * S₀ / g_c
  let t4 := 2 * C_lam / g_c; let t5 := 2 * C_lam * S_off; let t6 := 4 * C_y ^ 2; let t7 := 4 * S_x
  have ht : 0 ≤ t1 ∧ 0 ≤ t2 ∧ 0 ≤ t3 ∧ 0 ≤ t4 ∧ 0 ≤ t5 ∧ 0 ≤ t6 ∧ 0 ≤ t7 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> positivity
  let M₀ := 1 + t1 + t2 + t3 + t4 + t5 + t6 + t7; have hM₀ : 1 ≤ M₀ := by dsimp [M₀]; linarith
  refine ⟨M₀⁻¹, inv_pos.mpr (by linarith), fun ε hε ↦ ?_⟩
  have hε_M₀ : |ε| * M₀ ≤ 1 := ((lt_div_iff₀ (by linarith)).mp (by simpa [one_div] using hε)).le
  have hε_one : |ε| ≤ 1 := (le_mul_of_one_le_right (abs_nonneg _) hM₀).trans hε_M₀
  have hε_sq : ε ^ 2 ≤ |ε| := by
    rw [← sq_abs, sq]; exact mul_le_of_le_one_right (abs_nonneg _) hε_one
  have hε_4 : ε ^ 4 ≤ |ε| := (show ε ^ 4 = ε ^ 2 * ε ^ 2 by ring) ▸
    (mul_le_of_le_one_left (sq_nonneg _) (hε_sq.trans hε_one)).trans hε_sq
  have hinv : ∀ j, j ≠ i → (g_off j)⁻¹ ≤ S_off := fun j hij ↦
    Finset.single_le_sum (fun r hr ↦ inv_nonneg.mpr (hg_off r (Finset.ne_of_mem_erase hr)).le)
      (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩)
  have hε_t : ∀ {t : ℝ}, t ≤ t1 + t2 + t3 + t4 + t5 + t6 + t7 → |ε| * t ≤ 1 := fun h ↦
    (mul_le_mul_of_nonneg_left (by dsimp [M₀]; linarith) (abs_nonneg _)).trans hε_M₀
  have hgc : ∀ {x : ℝ}, x / g_c ≤ t1 + t2 + t3 + t4 + t5 + t6 + t7 → |ε| * x ≤ g_c := fun h ↦ by
    have h1 := hε_t h; rwa [mul_div_assoc', div_le_one hg_c] at h1
  have hoff : ∀ {j : k} {x : ℝ} (hij : j ≠ i),
      0 ≤ x → x * S_off ≤ t1 + t2 + t3 + t4 + t5 + t6 + t7 → |ε| * x ≤ g_off j :=
    fun {j x} hij hx h ↦ by
      have h1 := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hinv j hij) hx)
        (abs_nonneg _)).trans (hε_t h)
      rwa [← mul_assoc, ← div_eq_mul_inv, div_le_one (hg_off j hij)] at h1
  refine ⟨hε_one, hε_sq, hε_4, ?_, fun j hij ↦ ?_, ?_, ?_, fun j hij ↦ ?_, ?_, ?_⟩
  · linarith [hgc (x := 2 * nG i) (by dsimp [t1]; linarith)]
  · linarith [hoff hij (mul_nonneg zero_le_two (hnG i)) (by dsimp [t2]; linarith)]
  · linarith [hgc (x := 4 * S₀) (by dsimp [t3]; linarith),
      mul_le_mul_of_nonneg_right hε_sq (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hS₀)]
  · linarith [hgc (x := 2 * C_lam) (by dsimp [t4]; linarith), mul_le_mul_of_nonneg_left hε_sq hClam]
  · linarith [hoff hij (mul_nonneg zero_le_two hClam) (by dsimp [t5]; linarith),
      mul_le_mul_of_nonneg_left hε_sq hClam]
  · exact ((mul_le_mul_of_nonneg_left hε_sq (sq_nonneg _)).trans_eq
      (show C_y ^ 2 * |ε| = |ε| * t6 / 4 by dsimp [t6]; ring)).trans' (by rw [mul_pow, sq_abs])
      |>.trans (by linarith [hε_t (t := t6) (by linarith)])
  · exact ((mul_le_mul_of_nonneg_right hε_4 hS_x).trans_eq
      (show |ε| * S_x = |ε| * t7 / 4 by dsimp [t7]; ring)).trans
      (by linarith [hε_t (t := t7) (by linarith)])

variable {𝕜 m k : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]

/-- **Asymptotic denominator and constant convergence (`eq:goal`, `eq:asympt`)**: as `E → 0`
in `Matrix m k 𝕜`, the separated denominator tends to `η_i = inf' l, |θ i - hA₂.eigenvalues l|`,
`d_i(E) → η_i⁻¹`, and `η_i * d_i(E) → 1`. -/
theorem tendsto_separated_factor_nhds_zero [Nonempty m] (θ : k → ℝ) (i : k)
    {A₂ : Matrix m m 𝕜} (hA₂ : A₂.IsHermitian)
    (hη : 0 < Finset.univ.inf' Finset.univ_nonempty (fun l : m ↦ |θ i - hA₂.eigenvalues l|))
    (hsep : ∀ j : k, j ≠ i → θ i ≠ θ j) :
    let ηi := Finset.univ.inf' Finset.univ_nonempty (fun l : m ↦ |θ i - hA₂.eigenvalues l|)
    let denom := fun E : Matrix m k 𝕜 ↦ (ηi - ‖WithLp.toLp 2 (E.col i)‖) -
      ∑ j ∈ Finset.univ.erase i,
        ‖WithLp.toLp 2 (E.col j)‖ ^ 2 / (|θ i - θ j| - ‖WithLp.toLp 2 (E.col i)‖)
    let d := fun E : Matrix m k 𝕜 ↦ (denom E)⁻¹
    Tendsto denom (𝓝 (0 : Matrix m k 𝕜)) (𝓝 ηi) ∧
      Tendsto d (𝓝 (0 : Matrix m k 𝕜)) (𝓝 ηi⁻¹) ∧
      Tendsto (fun E ↦ ηi * d E) (𝓝 (0 : Matrix m k 𝕜)) (𝓝 1) := by
  intro ηi denom d
  have hcol_lim : ∀ j : k,
      Tendsto (fun E : Matrix m k 𝕜 ↦ ‖WithLp.toLp 2 (E.col j)‖) (𝓝 0) (𝓝 0) := fun j ↦ by
    let colMap : Matrix m k 𝕜 →ₗ[𝕜] EuclideanSpace 𝕜 m :=
      { toFun := fun E ↦ WithLp.toLp 2 (E.col j), map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl }
    exact (show ‖colMap 0‖ = 0 by simp [colMap]) ▸
      (continuous_norm.comp colMap.continuous_of_finiteDimensional).tendsto 0
  have hterm_lim : ∀ j ∈ Finset.univ.erase i, Tendsto (fun E : Matrix m k 𝕜 ↦
      ‖WithLp.toLp 2 (E.col j)‖ ^ 2 / (|θ i - θ j| - ‖WithLp.toLp 2 (E.col i)‖))
      (𝓝 0) (𝓝 0) := fun j hj ↦ by
    have hne : |θ i - θ j| - 0 ≠ 0 := by
      simpa [sub_eq_zero] using hsep j (Finset.ne_of_mem_erase hj)
    simpa [Pi.div_def] using ((hcol_lim j).pow 2).div
      ((tendsto_const_nhds (x := |θ i - θ j|)).sub (hcol_lim i)) hne
  have hdenom_lim : Tendsto denom (𝓝 0) (𝓝 ηi) := by
    simpa [denom] using ((tendsto_const_nhds (x := ηi)).sub (hcol_lim i)).sub
      (by simpa using tendsto_sum_finset hterm_lim : Tendsto (fun E : Matrix m k 𝕜 ↦
        ∑ j ∈ Finset.univ.erase i,
          ‖WithLp.toLp 2 (E.col j)‖ ^ 2 / (|θ i - θ j| - ‖WithLp.toLp 2 (E.col i)‖))
        (𝓝 0) (𝓝 0))
  have hd_lim := hdenom_lim.inv₀ hη.ne'
  refine ⟨hdenom_lim, hd_lim, ?_⟩
  have hmul := (tendsto_const_nhds (x := ηi)).mul hd_lim; rwa [mul_inv_cancel₀ hη.ne'] at hmul

private lemma eigenvalues_scalar_mul_one (c : ℝ)
    (hA₂ : ((c : 𝕜) • (1 : Matrix m m 𝕜)).IsHermitian) (l : m) : hA₂.eigenvalues l = c := by
  let v := hA₂.eigenvectorBasis l
  have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp <| by
    rw [hA₂.eigenvectorBasis.orthonormal.1 l]; exact one_ne_zero
  have h1 : ((c : 𝕜) • (1 : Matrix m m 𝕜)).toEuclideanLin v = (c : 𝕜) • v := by
    ext r; simp [toLpLin_apply, mulVec, dotProduct, Matrix.one_apply]
  have h2 : ((c : 𝕜) • (1 : Matrix m m 𝕜)).toEuclideanLin v = (hA₂.eigenvalues l : 𝕜) • v := by
    rw [← RCLike.real_smul_eq_coe_smul (K := 𝕜) (hA₂.eigenvalues l) v]
    exact WithLp.ofLp_injective 2 (by
      simpa only [toLpLin_apply, WithLp.ofLp_smul] using hA₂.mulVec_eigenvectorBasis l)
  exact RCLike.ofReal_inj.mp (smul_left_injective 𝕜 hv_ne (h2.symm.trans h1))

/-- **Unique unperturbed index**: if `θ i` is separated from all eigenvalues of `A₂` and all
other `θ j` (`j ≠ i`), there is a unique `r₀` with
`(isHermitian_rayleighRitz_fromBlocks θ 0 hA₂).eigenvalues₀ r₀ = θ i`. -/
theorem existsUnique_eigenvalues₀_blockDiag_eq_of_separated (θ : k → ℝ) (i : k)
    {A₂ : Matrix m m 𝕜} (hA₂ : A₂.IsHermitian) (hgap₂ : ∀ l : m, θ i ≠ hA₂.eigenvalues l)
    (hsep : ∀ j : k, j ≠ i → θ j ≠ θ i) :
    ∃! r₀ : Fin (Fintype.card (k ⊕ m)),
      (isHermitian_rayleighRitz_fromBlocks θ 0 hA₂).eigenvalues₀ r₀ = θ i := by
  have hδi : ∃ δi : ℝ, 0 < δi ∧ ∀ l : m, δi ≤ |θ i - hA₂.eigenvalues l| := by
    rcases isEmpty_or_nonempty m with hm | hm
    · exact ⟨1, one_pos, fun l ↦ hm.elim l⟩
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty (fun l : m ↦ |θ i - hA₂.eigenvalues l|),
        (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun l _ ↦
          abs_pos.mpr (sub_ne_zero.mpr (hgap₂ l)),
        fun l ↦ Finset.inf'_le (fun l' : m ↦ |θ i - hA₂.eigenvalues l'|) (Finset.mem_univ l)⟩
  obtain ⟨δi, hδi_pos, hδi_le⟩ := hδi
  obtain ⟨r₀, hr₀, -, huniq, -⟩ := existsUnique_eigenvalues₀_blockDiag_and_deleteColPerturb
    θ (0 : Matrix m k 𝕜) i hA₂ hδi_le
    (fun j hij ↦ ⟨abs_pos.mpr (sub_ne_zero.mpr (hsep j hij)), le_rfl⟩) (by simp [hδi_pos])
  exact ⟨r₀, hr₀, huniq⟩

private lemma scalar_compl_eig_row_inl_eq (θ : k → ℝ) (E : Matrix m k 𝕜) (i : k)
    (A₂ : Matrix m m 𝕜) {lam : ℝ} {v : EuclideanSpace 𝕜 (k ⊕ m)}
    (heig : (fromBlocks (diagonal (RCLike.ofReal ∘ θ)) Eᴴ E A₂).toEuclideanLin v =
      (lam : 𝕜) • v) (hvi : v.ofLp (Sum.inl i) = 1) :
    ((lam - θ i : ℝ) : 𝕜) =
      ⟪WithLp.toLp 2 (E.col i), WithLp.toLp 2 (v.ofLp ∘ Sum.inr)⟫_𝕜 := by
  have hrow := congrArg (fun w : EuclideanSpace 𝕜 (k ⊕ m) ↦ w.ofLp (Sum.inl i)) heig
  simp only [toLpLin_apply, mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks_apply₁₁,
    fromBlocks_apply₁₂, conjTranspose_apply, PiLp.smul_apply, smul_eq_mul] at hrow
  have hdiag : (∑ l : k, diagonal (RCLike.ofReal ∘ θ) i l * v.ofLp (Sum.inl l)) = (θ i : 𝕜) := by
    rw [Finset.sum_eq_single i (fun l _ hli ↦ by simp [diagonal_apply_ne _ hli.symm])
      (fun h ↦ absurd (Finset.mem_univ i) h)]; simp [hvi]
  have hinner : ⟪WithLp.toLp 2 (E.col i), WithLp.toLp 2 (v.ofLp ∘ Sum.inr)⟫_𝕜 =
      ∑ r : m, star (E r i) * v.ofLp (Sum.inr r) := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun r _ ↦ by
      simp [RCLike.star_def, col_apply, mul_comm]
  rw [hdiag, hvi, mul_one] at hrow; rw [hinner, RCLike.ofReal_sub]; linear_combination hrow.symm

private lemma scalar_compl_eig_row_inr_eq (θ : k → ℝ) (E : Matrix m k 𝕜) (i : k) (c : ℝ)
    {lam : ℝ} {v : EuclideanSpace 𝕜 (k ⊕ m)}
    (heig : (fromBlocks (diagonal (RCLike.ofReal ∘ θ)) Eᴴ E
        ((c : 𝕜) • (1 : Matrix m m 𝕜))).toEuclideanLin v = (lam : 𝕜) • v)
    (hvi : v.ofLp (Sum.inl i) = 1) :
    let y : EuclideanSpace 𝕜 m := WithLp.toLp 2 (v.ofLp ∘ Sum.inr)
    ((c - lam : ℝ) : 𝕜) • y = -WithLp.toLp 2 (E.col i) -
      ∑ j ∈ Finset.univ.erase i, v.ofLp (Sum.inl j) • WithLp.toLp 2 (E.col j) := by
  intro y; ext r
  have hrow := congrArg (fun w : EuclideanSpace 𝕜 (k ⊕ m) ↦ w.ofLp (Sum.inr r)) heig
  simp only [toLpLin_apply, mulVec, dotProduct, Fintype.sum_sum_type, fromBlocks_apply₂₁,
    fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul, PiLp.smul_apply] at hrow
  rw [Finset.sum_eq_single r (fun s _ hrs ↦ by simp [hrs.symm])
    (fun h ↦ absurd (Finset.mem_univ r) h), Matrix.one_apply_eq, mul_one] at hrow
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hvi, mul_one,
    Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)] at hrow
  simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
    y, Function.comp_apply, col_apply, smul_eq_mul, RCLike.ofReal_sub]
  linear_combination hrow

private lemma abs_sub_sq_div_le_quartic_of_eigenvector_bounds
    (θ : k → ℝ) (G : Matrix m k 𝕜) (c : ℝ) (i : k) (hc : c ≠ θ i)
    {ε lam C_lam : ℝ} {C_x : k → ℝ} {u : EuclideanSpace 𝕜 (k ⊕ m)}
    (hu_eig : (fromBlocks (diagonal (RCLike.ofReal ∘ θ)) ((ε : 𝕜) • G)ᴴ ((ε : 𝕜) • G)
      ((c : 𝕜) • (1 : Matrix m m 𝕜))).toEuclideanLin u = (lam : 𝕜) • u)
    (hui : 1 / 2 ≤ ‖u.ofLp (Sum.inl i)‖) (hlam : |lam - θ i| ≤ C_lam * ε ^ 2)
    (hxj : ∀ j : k, j ≠ i → ‖u.ofLp (Sum.inl j)‖ ≤ C_x j * ε ^ 2) :
    abs (|lam - θ i| - ‖WithLp.toLp 2 (((ε : 𝕜) • G).col i)‖ ^ 2 / |c - θ i|) ≤
      (C_lam ^ 2 + ∑ j ∈ Finset.univ.erase i,
        2 * C_x j * ‖WithLp.toLp 2 (G.col i)‖ * ‖WithLp.toLp 2 (G.col j)‖) / |c - θ i| *
        ε ^ 4 := by
  let A₂ : Matrix m m 𝕜 := (c : 𝕜) • (1 : Matrix m m 𝕜)
  let nG := fun j ↦ ‖WithLp.toLp 2 (G.col j)‖
  have hinv_le : ‖(u.ofLp (Sum.inl i))⁻¹‖ ≤ 2 := by
    rw [norm_inv, inv_le_comm₀ (by linarith) two_pos]; linarith
  let v := (u.ofLp (Sum.inl i))⁻¹ • u
  have hv_eig : (fromBlocks (diagonal (RCLike.ofReal ∘ θ)) ((ε : 𝕜) • G)ᴴ ((ε : 𝕜) • G)
      A₂).toEuclideanLin v = (lam : 𝕜) • v := by dsimp [v]; rw [map_smul, hu_eig, smul_comm]
  have hvi : v.ofLp (Sum.inl i) = 1 :=
    inv_mul_cancel₀ (norm_ne_zero_iff.mp (by linarith) : u.ofLp (Sum.inl i) ≠ 0)
  have hre : (c - lam) * (lam - θ i) = -‖WithLp.toLp 2 (((ε : 𝕜) • G).col i)‖ ^ 2 -
      RCLike.re (∑ j ∈ Finset.univ.erase i, v.ofLp (Sum.inl j) *
        ⟪WithLp.toLp 2 (((ε : 𝕜) • G).col i), WithLp.toLp 2 (((ε : 𝕜) • G).col j)⟫_𝕜) := by
    have hp := congrArg (fun w ↦ ⟪WithLp.toLp 2 (((ε : 𝕜) • G).col i), w⟫_𝕜)
      (scalar_compl_eig_row_inr_eq θ ((ε : 𝕜) • G) i c hv_eig hvi)
    dsimp only at hp; rw [inner_smul_right, ← scalar_compl_eig_row_inl_eq θ ((ε : 𝕜) • G) i A₂
      hv_eig hvi, inner_sub_right, inner_neg_right, inner_sum, inner_self_eq_norm_sq_to_K,
      ← RCLike.ofReal_mul, ← RCLike.ofReal_pow] at hp
    simp_rw [inner_smul_right] at hp; simpa [RCLike.ofReal_re] using congrArg RCLike.re hp
  have hsum_err : |RCLike.re (∑ j ∈ Finset.univ.erase i, v.ofLp (Sum.inl j) *
      ⟪WithLp.toLp 2 (((ε : 𝕜) • G).col i), WithLp.toLp 2 (((ε : 𝕜) • G).col j)⟫_𝕜)| ≤
      (∑ j ∈ Finset.univ.erase i, 2 * C_x j * nG i * nG j) * ε ^ 4 := by
    refine (RCLike.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j hj ↦ ?_
    have hvj : ‖v.ofLp (Sum.inl j)‖ ≤ 2 * C_x j * ε ^ 2 := by
      change ‖(u.ofLp (Sum.inl i))⁻¹ * u.ofLp (Sum.inl j)‖ ≤ _; rw [norm_mul]
      exact (mul_le_mul hinv_le (hxj j (Finset.ne_of_mem_erase hj)) (norm_nonneg _)
        zero_le_two).trans_eq (by ring)
    have hinn : ‖⟪WithLp.toLp 2 (((ε : 𝕜) • G).col i),
        WithLp.toLp 2 (((ε : 𝕜) • G).col j)⟫_𝕜‖ ≤ ε ^ 2 * (nG i * nG j) :=
      (norm_inner_le_norm _ _).trans_eq (by
        rw [norm_toLp_real_smul_col, norm_toLp_real_smul_col, ← sq_abs ε]; dsimp [nG]; ring)
    rw [norm_mul]
    exact (mul_le_mul hvj hinn (norm_nonneg _) ((norm_nonneg _).trans hvj)).trans_eq (by ring)
  have hnum_err : |(c - θ i) * (lam - θ i) + ‖WithLp.toLp 2 (((ε : 𝕜) • G).col i)‖ ^ 2| ≤
      (C_lam ^ 2 + ∑ j ∈ Finset.univ.erase i, 2 * C_x j * nG i * nG j) * ε ^ 4 := by
    rw [show (c - θ i) * (lam - θ i) + ‖WithLp.toLp 2 (((ε : 𝕜) • G).col i)‖ ^ 2 =
        (lam - θ i) ^ 2 - RCLike.re (∑ j ∈ Finset.univ.erase i, v.ofLp (Sum.inl j) *
          ⟪WithLp.toLp 2 (((ε : 𝕜) • G).col i), WithLp.toLp 2 (((ε : 𝕜) • G).col j)⟫_𝕜) by linarith]
    have hsq : |(lam - θ i) ^ 2| ≤ C_lam ^ 2 * ε ^ 4 := by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) hlam 2).trans_eq (by ring)
    exact (abs_sub _ _).trans ((add_le_add hsq hsum_err).trans_eq (by rw [← add_mul]))
  have hdiv : |(lam - θ i) + ‖WithLp.toLp 2 (((ε : 𝕜) • G).col i)‖ ^ 2 / (c - θ i)| ≤
      (C_lam ^ 2 + ∑ j ∈ Finset.univ.erase i, 2 * C_x j * nG i * nG j) / |c - θ i| * ε ^ 4 := by
    rw [show (lam - θ i) + ‖WithLp.toLp 2 (((ε : 𝕜) • G).col i)‖ ^ 2 / (c - θ i) =
        ((c - θ i) * (lam - θ i) + ‖WithLp.toLp 2 (((ε : 𝕜) • G).col i)‖ ^ 2) / (c - θ i) by
      field_simp [sub_ne_zero.mpr hc], abs_div]
    exact (div_le_div_of_nonneg_right hnum_err (abs_nonneg _)).trans_eq (by ring)
  refine le_trans ?_ hdiv
  rw [show ‖WithLp.toLp 2 (((ε : 𝕜) • G).col i)‖ ^ 2 / |c - θ i| =
      |-(‖WithLp.toLp 2 (((ε : 𝕜) • G).col i)‖ ^ 2 / (c - θ i))| by
    rw [abs_neg, abs_div, abs_of_nonneg (sq_nonneg ‖WithLp.toLp 2 (((ε : 𝕜) • G).col i)‖)]]
  simpa [sub_neg_eq_add] using abs_abs_sub_abs_le_abs_sub (lam - θ i)
    (-(‖WithLp.toLp 2 (((ε : 𝕜) • G).col i)‖ ^ 2 / (c - θ i)))

/-- **Quartic sharpness (`\label{eq:expansion}`)**: for scalar complement block
`A₂ = (c : 𝕜) • (1 : Matrix m m 𝕜)` with `c ≠ θ i` and `∀ j ≠ i, θ j ≠ θ i`, along
`E(ε) = (ε : 𝕜) • G` there exist `C ≥ 0` and `ε₀ > 0` such that for `|ε| < ε₀` at the canonical
unperturbed index `r₀`,
`abs (|hA(ε).eigenvalues₀ r₀ - θ i| - ‖WithLp.toLp 2 (((ε : 𝕜) • G).col i)‖ ^ 2 / |c - θ i|) ≤
C * ε ^ 4`. -/
theorem abs_eigenvalues₀_sub_sq_div_le_quartic_of_scalar_compl
    (θ : k → ℝ) (G : Matrix m k 𝕜) (c : ℝ) (i : k) (hc : c ≠ θ i)
    (hsep : ∀ j : k, j ≠ i → θ j ≠ θ i) {r₀ : Fin (Fintype.card (k ⊕ m))}
    (hr₀ : (isHermitian_rayleighRitz_fromBlocks θ 0
      (by rw [IsHermitian, conjTranspose_smul, conjTranspose_one, RCLike.star_def,
        RCLike.conj_ofReal] : ((c : 𝕜) • (1 : Matrix m m 𝕜)).IsHermitian)).eigenvalues₀ r₀ = θ i) :
    let A₂ : Matrix m m 𝕜 := (c : 𝕜) • (1 : Matrix m m 𝕜)
    let hA₂ : A₂.IsHermitian := by
      rw [IsHermitian, conjTranspose_smul, conjTranspose_one, RCLike.star_def, RCLike.conj_ofReal]
    ∃ C ≥ (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∀ ε : ℝ, |ε| < ε₀ →
      let hA := isHermitian_rayleighRitz_fromBlocks θ ((ε : 𝕜) • G) hA₂
      abs (|hA.eigenvalues₀ r₀ - θ i| -
        ‖WithLp.toLp 2 (((ε : 𝕜) • G).col i)‖ ^ 2 / |c - θ i|) ≤ C * ε ^ 4 := by
  intro A₂ hA₂
  let g_c := |c - θ i|; have hg_c : 0 < g_c := abs_pos.mpr (sub_ne_zero.mpr hc)
  let g_off : k → ℝ := fun j ↦ |θ j - θ i|
  have hg_off : ∀ j : k, j ≠ i → 0 < g_off j := fun j h ↦ abs_pos.mpr (sub_ne_zero.mpr (hsep j h))
  let nG : k → ℝ := fun j ↦ ‖WithLp.toLp 2 (G.col j)‖
  let C_lam := 4 * nG i ^ 2 / g_c; let C_y := 4 * nG i / g_c
  let C_x : k → ℝ := fun j ↦ 2 * nG j * C_y / g_off j
  let S_x := ∑ j ∈ Finset.univ.erase i, C_x j ^ 2
  let C := (C_lam ^ 2 + ∑ j ∈ Finset.univ.erase i, 2 * C_x j * nG i * nG j) / g_c
  have hC : 0 ≤ C := div_nonneg (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j hj ↦
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (div_nonneg (by positivity)
      (hg_off j (Finset.ne_of_mem_erase hj)).le)) (norm_nonneg _)) (norm_nonneg _))) hg_c.le
  obtain ⟨ε₀, hε₀, hεb⟩ := quartic_eps_bounds i hg_c hg_off
    fun j ↦ norm_nonneg (WithLp.toLp 2 (G.col j))
  refine ⟨C, hC, ε₀, hε₀, fun ε hε ↦ ?_⟩; intro hA
  obtain ⟨-, -, -, h1, h2, h3, h4, h5, h6, h7⟩ := hεb ε hε
  let δi := g_c - |ε| * nG i; let δij : k → ℝ := fun j ↦ g_off j - |ε| * nG i
  have hδij_pos : ∀ j, j ≠ i → g_off j / 2 ≤ δij j := fun j h ↦ by dsimp [δij]; linarith [h2 j h]
  have hsum_half : ∑ j ∈ Finset.univ.erase i,
      ‖WithLp.toLp 2 (((ε : 𝕜) • G).col j)‖ ^ 2 / (g_off j / 2) ≤ g_c / 4 := by
    refine le_of_eq_of_le ?_ h3; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [norm_toLp_real_smul_col, mul_pow, sq_abs]; ring
  have hdenom : g_c / 4 ≤ δi - ∑ j ∈ Finset.univ.erase i,
      ‖WithLp.toLp 2 (((ε : 𝕜) • G).col j)‖ ^ 2 / δij j := by
    have hsum_le := (Finset.sum_le_sum fun j hj ↦ div_le_div_of_nonneg_left (sq_nonneg _)
      (by linarith [hg_off j (Finset.ne_of_mem_erase hj)])
      (hδij_pos j (Finset.ne_of_mem_erase hj))).trans hsum_half
    calc g_c / 4 = g_c / 2 - g_c / 4 := by ring
      _ ≤ δi - ∑ j ∈ Finset.univ.erase i,
            ‖WithLp.toLp 2 (((ε : 𝕜) • G).col j)‖ ^ 2 / δij j :=
          sub_le_sub (by dsimp [δi, nG]; linarith) hsum_le
  have hmain := (abs_eigenvalues₀_sub_le_of_separated_weyl_gap_of_blockDiag θ ((ε : 𝕜) • G) i hA₂
    hr₀ (δi := δi) (δij := δij) (fun l ↦ by
      rw [norm_toLp_real_smul_col, eigenvalues_scalar_mul_one c hA₂ l, abs_sub_comm]
      dsimp [δi, nG]; linarith)
    (fun j hij ↦ ⟨by linarith [hg_off j hij, hδij_pos j hij],
      by rw [norm_toLp_real_smul_col]; dsimp [δij, g_off, nG]; linarith⟩) (by linarith)).1
  set lam := hA.eigenvalues₀ r₀
  have hlam_bound : |lam - θ i| ≤ C_lam * ε ^ 2 := by
    have hdi : (δi - ∑ j ∈ Finset.univ.erase i,
        ‖WithLp.toLp 2 (((ε : 𝕜) • G).col j)‖ ^ 2 / δij j)⁻¹ ≤ 4 / g_c := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) hg_c]; linarith
    refine hmain.trans ?_; rw [norm_toLp_real_smul_col, mul_pow, sq_abs]
    exact (mul_le_mul_of_nonneg_right hdi (by positivity)).trans_eq (by dsimp [C_lam, nG]; ring)
  let b := (isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis finrank_euclideanSpace
  let u := b r₀; have hu_norm : ‖u‖ = 1 := b.orthonormal.1 r₀
  have hu_eig : (fromBlocks (diagonal (RCLike.ofReal ∘ θ)) ((ε : 𝕜) • G)ᴴ ((ε : 𝕜) • G)
      A₂).toEuclideanLin u = (lam : 𝕜) • u := by
    simpa only [u, b, lam, IsHermitian.eigenvalues₀] using
      (isSymmetric_toEuclideanLin_iff.mpr hA).apply_eigenvectorBasis finrank_euclideanSpace r₀
  have hu_pencil : (fromBlocks (diagonal (RCLike.ofReal ∘ θ))
        (deleteColPerturb ((ε : 𝕜) • G) i)ᴴ (deleteColPerturb ((ε : 𝕜) • G) i) A₂ +
      ((1 : ℝ) : 𝕜) • blockDilation (singleColPerturb ((ε : 𝕜) • G) i)ᴴ).toEuclideanLin u =
      (lam : 𝕜) • u := by
    simpa only [RCLike.ofReal_one, one_smul,
      ← rayleighRitz_fromBlocks_eq_add_singleColPerturb θ ((ε : 𝕜) • G) i A₂] using hu_eig
  have hgap₂_lam : ∀ l : m, g_c / 2 ≤ |lam - hA₂.eigenvalues l| := fun l ↦ by
    rw [eigenvalues_scalar_mul_one c hA₂ l]; have htri := abs_sub_le (θ i) lam c
    rw [abs_sub_comm (θ i) lam, abs_sub_comm (θ i) c] at htri; linarith [hlam_bound, h4]
  have hgap₁_lam : ∀ j : k, j ≠ i → 0 < g_off j / 2 ∧ g_off j / 2 ≤ |lam - θ j| := fun j hij ↦
    ⟨by linarith [hg_off j hij], by
      have htri := abs_sub_le (θ i) lam (θ j)
      rw [abs_sub_comm (θ i) lam, abs_sub_comm (θ i) (θ j)] at htri
      linarith [hlam_bound, h5 j hij]⟩
  have hy_bound : ‖WithLp.toLp 2 (u.ofLp ∘ Sum.inr)‖ ≤ C_y * |ε| := by
    have hinv : (g_c / 2 - ∑ j ∈ Finset.univ.erase i,
        ‖WithLp.toLp 2 (((ε : 𝕜) • G).col j)‖ ^ 2 / (g_off j / 2))⁻¹ ≤ 4 / g_c := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) hg_c]; linarith
    refine (norm_eigenvector_tail_le_of_separated_gap hA₂ zero_le_one hu_norm hu_pencil
      hgap₂_lam hgap₁_lam (by linarith)).trans ?_
    rw [one_mul, norm_toLp_real_smul_col]
    exact (mul_le_mul_of_nonneg_right hinv (by positivity)).trans_eq (by dsimp [C_y, nG]; ring)
  have hxj_bound : ∀ j : k, j ≠ i → ‖u.ofLp (Sum.inl j)‖ ≤ C_x j * ε ^ 2 := fun j hij ↦ by
    refine (norm_eigenvector_separated_off_coord_le θ ((ε : 𝕜) • G) i A₂ 1 lam hu_pencil hij
      ((hgap₁_lam j hij).1.trans_le (hgap₁_lam j hij).2)).trans ?_; rw [norm_toLp_real_smul_col]
    exact ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy_bound (by positivity))
      (by linarith [(hgap₁_lam j hij).1, (hgap₁_lam j hij).2])).trans
      (div_le_div_of_nonneg_left (by positivity) (hgap₁_lam j hij).1 (hgap₁_lam j hij).2)).trans_eq
      (by rw [← sq_abs ε]; dsimp [C_x, nG]; ring)
  have hnorm_sq_split : ‖u.ofLp (Sum.inl i)‖ ^ 2 +
      (∑ j ∈ Finset.univ.erase i, ‖u.ofLp (Sum.inl j)‖ ^ 2) +
      ‖WithLp.toLp 2 (u.ofLp ∘ Sum.inr)‖ ^ 2 = 1 := by
    have hsq1 : ∑ x, ‖u.ofLp x‖ ^ 2 = 1 := by rw [← EuclideanSpace.norm_sq_eq, hu_norm, one_pow]
    rw [← hsq1, Fintype.sum_sum_type, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      EuclideanSpace.norm_sq_eq]
    change ‖u.ofLp (Sum.inl i)‖ ^ 2 + ∑ j ∈ Finset.univ.erase i, ‖u.ofLp (Sum.inl j)‖ ^ 2 +
      ∑ r : m, ‖u.ofLp (Sum.inr r)‖ ^ 2 = _; ring
  have hsum_xj_sq : ∑ j ∈ Finset.univ.erase i, ‖u.ofLp (Sum.inl j)‖ ^ 2 ≤ 1 / 4 :=
    (Finset.sum_le_sum fun j hj ↦ pow_le_pow_left₀ (norm_nonneg _)
      (hxj_bound j (Finset.ne_of_mem_erase hj)) 2).trans <| le_of_eq_of_le
      (by dsimp [S_x]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring) h7
  have hy_sq : ‖WithLp.toLp 2 (u.ofLp ∘ Sum.inr)‖ ^ 2 ≤ 1 / 4 :=
    (pow_le_pow_left₀ (norm_nonneg _) hy_bound 2).trans h6
  exact abs_sub_sq_div_le_quartic_of_eigenvector_bounds θ G c i hc hu_eig
    (by nlinarith [norm_nonneg (u.ofLp (Sum.inl i))]) hlam_bound hxj_bound

/-- **Asymptotic sharpness of the separated error bound (`\label{eq:asympt}`)**: when
`G.col i ≠ 0` and `θ i < c`, `|λ_i(ε) - θ i| / ‖((ε : 𝕜) • G).col i‖ ^ 2 → (c - θ i)⁻¹`
along `𝓝[≠] 0`. -/
theorem tendsto_separated_error_div_norm_sq_scalar_compl
    (θ : k → ℝ) (G : Matrix m k 𝕜) (c : ℝ) (i : k) (hlt : θ i < c)
    (hsep : ∀ j : k, j ≠ i → θ j ≠ θ i) (hGi : G.col i ≠ 0)
    {r₀ : Fin (Fintype.card (k ⊕ m))}
    (hr₀ : (isHermitian_rayleighRitz_fromBlocks θ 0
      (by rw [IsHermitian, conjTranspose_smul, conjTranspose_one, RCLike.star_def,
        RCLike.conj_ofReal] : ((c : 𝕜) • (1 : Matrix m m 𝕜)).IsHermitian)).eigenvalues₀ r₀ = θ i) :
    let A₂ : Matrix m m 𝕜 := (c : 𝕜) • (1 : Matrix m m 𝕜)
    let hA₂ : A₂.IsHermitian := by
      rw [IsHermitian, conjTranspose_smul, conjTranspose_one, RCLike.star_def, RCLike.conj_ofReal]
    Tendsto (fun ε : ℝ ↦
      |(isHermitian_rayleighRitz_fromBlocks θ ((ε : 𝕜) • G) hA₂).eigenvalues₀ r₀ - θ i| /
        ‖WithLp.toLp 2 (((ε : 𝕜) • G).col i)‖ ^ 2) (𝓝[≠] 0) (𝓝 ((c - θ i)⁻¹)) := by
  intro A₂ hA₂
  obtain ⟨C, -, ε₀, hε₀, hquart⟩ := abs_eigenvalues₀_sub_sq_div_le_quartic_of_scalar_compl
    θ G c i hlt.ne' hsep hr₀
  have hnGi : 0 < ‖WithLp.toLp 2 (G.col i)‖ :=
    norm_pos_iff.mpr fun h ↦ hGi (congrArg (WithLp.ofLp (p := 2)) h)
  have hcol_norm (ε : ℝ) : ‖WithLp.toLp 2 (((ε : 𝕜) • G).col i)‖ ^ 2 =
      ε ^ 2 * ‖WithLp.toLp 2 (G.col i)‖ ^ 2 := by rw [norm_toLp_real_smul_col, mul_pow, sq_abs]
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
    ?_ (by simpa using ((tendsto_const_nhds (x := C / ‖WithLp.toLp 2 (G.col i)‖ ^ 2)).mul
      ((continuousAt_id (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds |>.pow 2))))
  have hball : ∀ᶠ ε : ℝ in 𝓝[≠] (0 : ℝ), |ε| < ε₀ := nhdsWithin_le_nhds
    (Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℝ) hε₀)
      fun ε hε ↦ by simpa [Real.dist_eq] using hε)
  filter_upwards [self_mem_nhdsWithin, hball] with ε hε_ne hε_lt
  have hε_ne' : ε ≠ 0 := Set.mem_compl_singleton_iff.mp hε_ne
  have hden_pos : 0 < ‖WithLp.toLp 2 (((ε : 𝕜) • G).col i)‖ ^ 2 :=
    (hcol_norm ε).symm ▸ mul_pos (sq_pos_of_ne_zero hε_ne') (sq_pos_of_pos hnGi)
  have hnorm_ne := sq_pos_iff.mp hden_pos; have hq := hquart ε hε_lt
  rw [abs_of_pos (sub_pos.mpr hlt)] at hq
  rw [Real.dist_eq, show |(isHermitian_rayleighRitz_fromBlocks θ ((ε : 𝕜) • G)
        hA₂).eigenvalues₀ r₀ - θ i| / ‖WithLp.toLp 2 (((ε : 𝕜) • G).col i)‖ ^ 2 - (c - θ i)⁻¹ =
      (|(isHermitian_rayleighRitz_fromBlocks θ ((ε : 𝕜) • G) hA₂).eigenvalues₀ r₀ - θ i| -
        ‖WithLp.toLp 2 (((ε : 𝕜) • G).col i)‖ ^ 2 / (c - θ i)) /
      ‖WithLp.toLp 2 (((ε : 𝕜) • G).col i)‖ ^ 2 by
        field_simp [hnorm_ne, (sub_pos.mpr hlt).ne'], abs_div, abs_of_pos hden_pos]
  exact (div_le_div_of_nonneg_right hq hden_pos.le).trans_eq (by
    rw [hcol_norm ε]; field_simp [hε_ne', hnGi.ne'])

end AsymptoticsAndSharpness

/-! ### 2. End-to-End Rayleigh–Ritz, Approximate-Gap, Lanczos, and Graded Witnesses -/

section ApplicationsAndWitnesses

open scoped Matrix.Norms.L2Operator

variable {𝕜 m k : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]

/-- **End-to-end Rayleigh–Ritz separated error bound** on `A : Matrix n n 𝕜` in terms of the
exact Ritz vector residuals `‖A x̂_j - θ_j x̂_j‖`. -/
theorem exists_embedding_rayleighRitz_separated_error_le {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) {Q₁ : Matrix n k 𝕜} (hQ₁ : Q₁ᴴ * Q₁ = 1)
    {Y : Matrix k k 𝕜} (hY : Y ∈ unitaryGroup k 𝕜) {θ : k → ℝ}
    (hRR : Q₁ᴴ * A * Q₁ = Y * diagonal (RCLike.ofReal ∘ θ) * Yᴴ)
    {X_perp : Matrix n m 𝕜} (hX_perp : X_perpᴴ * X_perp = 1)
    (horth : (ritzVectors Q₁ Y)ᴴ * X_perp = 0)
    (hsum : ritzVectors Q₁ Y * (ritzVectors Q₁ Y)ᴴ + X_perp * X_perpᴴ = 1)
    {δ : k → ℝ} {δ_off : k → k → ℝ}
    (hgap₂ : ∀ i : k, ∀ l : m,
      let hA₂ : (X_perpᴴ * A * X_perp).IsHermitian := by
        simp [IsHermitian, conjTranspose_mul, hA.eq, Matrix.mul_assoc]
      δ i + ‖A.toEuclideanLin (WithLp.toLp 2 ((ritzVectors Q₁ Y).col i)) -
        (θ i : 𝕜) • WithLp.toLp 2 ((ritzVectors Q₁ Y).col i)‖ ≤ |θ i - hA₂.eigenvalues l|)
    (hgap₁ : ∀ i j : k, j ≠ i → 0 < δ_off i j ∧
      δ_off i j + ‖A.toEuclideanLin (WithLp.toLp 2 ((ritzVectors Q₁ Y).col i)) -
        (θ i : 𝕜) • WithLp.toLp 2 ((ritzVectors Q₁ Y).col i)‖ ≤ |θ j - θ i|)
    (hdenom : ∀ i : k, 0 < δ i - ∑ j ∈ Finset.univ.erase i,
      ‖A.toEuclideanLin (WithLp.toLp 2 ((ritzVectors Q₁ Y).col j)) -
        (θ j : 𝕜) • WithLp.toLp 2 ((ritzVectors Q₁ Y).col j)‖ ^ 2 / δ_off i j) :
    let res := fun j : k ↦ ‖A.toEuclideanLin (WithLp.toLp 2 ((ritzVectors Q₁ Y).col j)) -
      (θ j : 𝕜) • WithLp.toLp 2 ((ritzVectors Q₁ Y).col j)‖
    let d := fun i : k ↦ (δ i - ∑ j ∈ Finset.univ.erase i, res j ^ 2 / δ_off i j)⁻¹
    ∃ τ : k ↪ Fin (Fintype.card n),
      (∀ i j : k, θ i < θ j → τ j < τ i) ∧
      (∀ i : k, |hA.eigenvalues₀ (τ i) - θ i| ≤ d i * res i ^ 2 ∧
        |hA.eigenvalues₀ (τ i) - θ i| ≤ res i) := by
  intro res d; let E := X_perpᴴ * A * ritzVectors Q₁ Y
  let hA₂ : (X_perpᴴ * A * X_perp).IsHermitian := by
    simp [IsHermitian, conjTranspose_mul, hA.eq, Matrix.mul_assoc]
  have hres : ∀ j : k, ‖WithLp.toLp 2 (E.col j)‖ = res j :=
    norm_rayleighRitz_residual_col A hQ₁ hY hRR horth hsum
  obtain ⟨σ, hσ_anti, -, hσ_err⟩ := exists_embedding_abs_eigenvalues₀_sub_le_of_separated_weyl_gap
    θ E hA₂ (fun i l ↦ by simpa only [hres i] using hgap₂ i l)
    (fun i j hij ↦ by simpa only [hres i] using hgap₁ i j hij)
    (fun i ↦ by simpa only [hres] using hdenom i)
  refine ⟨σ.trans (finCongr (card_sum_eq_of_orthonormal_partition
    (conjTranspose_ritzVectors_mul_self hQ₁ hY) hX_perp horth hsum)).toEmbedding,
    fun i j hij ↦ by simpa only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      finCongr_apply, Fin.lt_def, Fin.val_cast] using hσ_anti i j hij, fun i ↦ ?_⟩
  have heig := eigenvalues₀_rayleighRitz_fromBlocks hA hQ₁ hY hRR hX_perp horth hsum (σ i)
  dsimp only at heig; simpa only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
    finCongr_apply, ← heig, hres] using hσ_err i

/-- **Practical approximate-gap bound**: when `[Nonempty k]` and the Ritz gap
`max_r |θ i - θ r|` lower-bounds `|θ i - hA₂.eigenvalues l|` for all `l : m`, the separated bound
holds with `δi = sup' r, |θ i - θ r| - ‖WithLp.toLp 2 (E.col i)‖`. -/
theorem exists_eigenvalues₀_abs_sub_le_of_approx_ritz_gap [Nonempty k]
    (θ : k → ℝ) (E : Matrix m k 𝕜) (i : k) {A₂ : Matrix m m 𝕜} (hA₂ : A₂.IsHermitian)
    (happrox : ∀ r : k, ∀ l : m, |θ i - θ r| ≤ |θ i - hA₂.eigenvalues l|)
    (hδij : ∀ j : k, j ≠ i → 0 < |θ i - θ j| - ‖WithLp.toLp 2 (E.col i)‖)
    (hdenom : 0 <
      (Finset.univ.sup' Finset.univ_nonempty (fun r : k ↦ |θ i - θ r|) -
          ‖WithLp.toLp 2 (E.col i)‖) -
        ∑ j ∈ Finset.univ.erase i,
          ‖WithLp.toLp 2 (E.col j)‖ ^ 2 / (|θ i - θ j| - ‖WithLp.toLp 2 (E.col i)‖)) :
    let hA := isHermitian_rayleighRitz_fromBlocks θ E hA₂
    let δi := Finset.univ.sup' Finset.univ_nonempty (fun r : k ↦ |θ i - θ r|) -
      ‖WithLp.toLp 2 (E.col i)‖
    let di := (δi - ∑ j ∈ Finset.univ.erase i,
      ‖WithLp.toLp 2 (E.col j)‖ ^ 2 / (|θ i - θ j| - ‖WithLp.toLp 2 (E.col i)‖))⁻¹
    ∃ r : Fin (Fintype.card (k ⊕ m)),
      |hA.eigenvalues₀ r - θ i| ≤ di * ‖WithLp.toLp 2 (E.col i)‖ ^ 2 ∧
        |hA.eigenvalues₀ r - θ i| ≤ ‖WithLp.toLp 2 (E.col i)‖ :=
  exists_eigenvalues₀_abs_sub_le_of_separated_weyl_gap θ E i hA₂ (fun l ↦ by
      have hsup : Finset.univ.sup' Finset.univ_nonempty (fun r : k ↦ |θ i - θ r|) ≤
          |θ i - hA₂.eigenvalues l| := Finset.sup'_le Finset.univ_nonempty _ fun r _ ↦ happrox r l
      linarith) (fun j hij ↦ ⟨hδij j hij, by rw [abs_sub_comm (θ j) (θ i)]; linarith⟩) hdenom

/-- **End-to-end Lanczos separated Ritz value error bound** (`\label{sec:exp_sym}`, lines
661–691) with explicit `(‖t_next‖ * ‖U ⟨k - 1, _⟩ i‖) ^ 2` numerator. -/
theorem exists_eigenvalues₀_lanczos_separated_error_le {n : Type*} [Fintype n]
    [DecidableEq n] {k : ℕ} [NeZero k] {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {Q₁ : Matrix n (Fin k) 𝕜} {T_k : Matrix (Fin k) (Fin k) 𝕜} {t_next : 𝕜}
    {q_next : EuclideanSpace 𝕜 n} (hArn : A.IsArnoldiDecomp Q₁ T_k t_next q_next)
    (hq : ‖q_next‖ = 1) {U : Matrix (Fin k) (Fin k) 𝕜} (hU : U ∈ unitaryGroup (Fin k) 𝕜)
    {θ : Fin k → ℝ} (hT : T_k = U * diagonal (RCLike.ofReal ∘ θ) * Uᴴ)
    {Q_perp : Matrix n m 𝕜} (hQ_perp : Q_perpᴴ * Q_perp = 1)
    (horth : (fromCols Q₁ (Matrix.of fun j (_ : Unit) ↦ q_next.ofLp j))ᴴ * Q_perp = 0)
    (hsum : fromCols Q₁ (Matrix.of fun j (_ : Unit) ↦ q_next.ofLp j) *
      (fromCols Q₁ (Matrix.of fun j (_ : Unit) ↦ q_next.ofLp j))ᴴ + Q_perp * Q_perpᴴ = 1)
    (i : Fin k) {δi : ℝ} {δij : Fin k → ℝ}
    (hgap₂ : ∀ l : Unit ⊕ m,
      let X_perp := fromCols (Matrix.of fun j (_ : Unit) ↦ q_next.ofLp j) Q_perp
      let hA₂ : (X_perpᴴ * A * X_perp).IsHermitian := by
        simp [IsHermitian, conjTranspose_mul, hA.eq, Matrix.mul_assoc]
      δi + ‖t_next‖ * ‖U ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩ i‖ ≤
        |θ i - hA₂.eigenvalues l|)
    (hgap₁ : ∀ j : Fin k, j ≠ i → 0 < δij j ∧
      δij j + ‖t_next‖ * ‖U ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩ i‖ ≤ |θ j - θ i|)
    (hdenom : 0 < δi - ∑ j ∈ Finset.univ.erase i,
      (‖t_next‖ * ‖U ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩ j‖) ^ 2 / δij j) :
    let di := (δi - ∑ j ∈ Finset.univ.erase i,
      (‖t_next‖ * ‖U ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩ j‖) ^ 2 / δij j)⁻¹
    ∃ r : Fin (Fintype.card n),
      |hA.eigenvalues₀ r - θ i| ≤
        di * (‖t_next‖ * ‖U ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩ i‖) ^ 2 ∧
      |hA.eigenvalues₀ r - θ i| ≤
        ‖t_next‖ * ‖U ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩ i‖ := by
  intro di; let X_perp := fromCols (Matrix.of fun j (_ : Unit) ↦ q_next.ofLp j) Q_perp
  let E := X_perpᴴ * A * ritzVectors Q₁ U
  let hA₂ : (X_perpᴴ * A * X_perp).IsHermitian := by
    simp [IsHermitian, conjTranspose_mul, hA.eq, Matrix.mul_assoc]
  have hQ₁ := (isArnoldiDecomp_iff.mp hArn).1
  have hQq := conjTranspose_fromCols_qNext_mul_self_of_isArnoldiDecomp hArn hq
  dsimp only at hQq
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols, ← fromBlocks_one,
    fromBlocks_inj] at hQq
  have horth_split := horth
  rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul, ← fromRows_zero,
    fromRows_ext_iff] at horth_split
  have hX_perp := conjTranspose_fromCols_mul_self_eq_one hQq.2.2.2 hQ_perp horth_split.2
  have horth_X : (ritzVectors Q₁ U)ᴴ * X_perp = 0 := by
    rw [ritzVectors_def, conjTranspose_mul, Matrix.mul_assoc, mul_fromCols, hQq.2.1,
      horth_split.1, fromCols_zero, Matrix.mul_zero]
  have hsum_X : ritzVectors Q₁ U * (ritzVectors Q₁ U)ᴴ + X_perp * X_perpᴴ = 1 := by
    rw [ritzVectors_mul_conjTranspose_self Q₁ hU, conjTranspose_fromCols_eq_fromRows_conjTranspose,
      fromCols_mul_fromRows, ← add_assoc]
    simpa only [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows] using hsum
  have hres : ∀ j : Fin k, ‖WithLp.toLp 2 (E.col j)‖ =
      ‖t_next‖ * ‖U ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩ j‖ :=
    fun j ↦ norm_lanczos_residual_col hArn hq U horth j
  obtain ⟨r, hr₁, hr₂⟩ := exists_eigenvalues₀_abs_sub_le_of_separated_weyl_gap θ E i hA₂
    (fun l ↦ by simpa only [hres i] using hgap₂ l)
    (fun j hij ↦ by simpa only [hres i] using hgap₁ j hij) (by simpa only [hres] using hdenom)
  refine ⟨Fin.cast (card_sum_eq_of_orthonormal_partition (conjTranspose_ritzVectors_mul_self hQ₁ hU)
    hX_perp horth_X hsum_X) r, ?_⟩
  have heig := eigenvalues₀_rayleighRitz_fromBlocks hA hQ₁ hU (hArn.conjTranspose_mul_mul.trans hT)
    hX_perp horth_X hsum_X r
  dsimp only at heig; simpa only [← heig, hres] using And.intro hr₁ hr₂

/-- **Graded-residual separation witness (`Fin 2 × Fin 1`)**: over any `[RCLike 𝕜]`, there
exists a Hermitian block matrix with strictly graded residuals `0 < ‖E.col 0‖ < ‖E.col 1‖` where
the separated bound `d₀ * ‖E.col 0‖ ^ 2` is strictly smaller than both Weyl's `‖E.col 0‖` and the
homogeneous `‖E‖ ^ 2 / η₀` bound. -/
theorem exists_graded_ritz_strictly_sharper_than_weyl_and_global :
    ∃ (θ : Fin 2 → ℝ) (E : Matrix (Fin 1) (Fin 2) 𝕜) (A₂ : Matrix (Fin 1) (Fin 1) 𝕜)
      (hA₂ : A₂.IsHermitian),
      0 < ‖WithLp.toLp 2 (E.col 0)‖ ∧ ‖WithLp.toLp 2 (E.col 0)‖ < ‖WithLp.toLp 2 (E.col 1)‖ ∧
      let η₀ := Finset.univ.inf' Finset.univ_nonempty (fun l : Fin 1 ↦ |θ 0 - hA₂.eigenvalues l|)
      let δ₀ := η₀ - ‖WithLp.toLp 2 (E.col 0)‖
      let d₀ := (δ₀ - ∑ j ∈ Finset.univ.erase (0 : Fin 2),
        ‖WithLp.toLp 2 (E.col j)‖ ^ 2 / (|θ 0 - θ j| - ‖WithLp.toLp 2 (E.col 0)‖))⁻¹
      0 < η₀ ∧ 0 < d₀ ∧
      d₀ * ‖WithLp.toLp 2 (E.col 0)‖ ^ 2 < ‖WithLp.toLp 2 (E.col 0)‖ ∧
      d₀ * ‖WithLp.toLp 2 (E.col 0)‖ ^ 2 < ‖E‖ ^ 2 / η₀ ∧
      ∃ r : Fin (Fintype.card (Fin 2 ⊕ Fin 1)),
        |(isHermitian_rayleighRitz_fromBlocks θ E hA₂).eigenvalues₀ r - θ 0| ≤
          d₀ * ‖WithLp.toLp 2 (E.col 0)‖ ^ 2 := by
  let θ : Fin 2 → ℝ := fun j ↦ if j = 0 then 0 else 20
  let E : Matrix (Fin 1) (Fin 2) 𝕜 := Matrix.of fun _ j ↦ if j = 0 then 1 else ((10 : ℝ) : 𝕜)
  let A₂ : Matrix (Fin 1) (Fin 1) 𝕜 := ((40 : ℝ) : 𝕜) • (1 : Matrix (Fin 1) (Fin 1) 𝕜)
  have hA₂ : A₂.IsHermitian := isHermitian_scalar_mul_one 40
  have hcol : ∀ j : Fin 2, ‖WithLp.toLp 2 (E.col j)‖ = ‖E 0 j‖ := fun j ↦
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [EuclideanSpace.norm_sq_eq, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton]; rfl
  have hcol0 : ‖WithLp.toLp 2 (E.col 0)‖ = 1 := by rw [hcol 0]; simp [E]
  have hcol1 : ‖WithLp.toLp 2 (E.col 1)‖ = 10 := by rw [hcol 1]; simp [E]
  have hη₀ : Finset.univ.inf' Finset.univ_nonempty (fun l : Fin 1 ↦ |θ 0 - hA₂.eigenvalues l|) =
      40 := by simp [Finset.univ_unique, eigenvalues_scalar_mul_one 40 hA₂, θ]
  have hsum_val : (∑ j ∈ Finset.univ.erase (0 : Fin 2),
      ‖WithLp.toLp 2 (E.col j)‖ ^ 2 / (|θ 0 - θ j| - ‖WithLp.toLp 2 (E.col 0)‖)) = 100 / 19 := by
    rw [show Finset.univ.erase (0 : Fin 2) = {1} by ext j; fin_cases j <;> simp,
      Finset.sum_singleton, hcol1, hcol0]; norm_num [θ]
  have hE1_le : 10 ≤ ‖E‖ := by
    simpa [show E.toEuclideanLin (EuclideanSpace.single 1 1) = WithLp.toLp 2 (E.col 1) by
      ext r; simp [toLpLin_apply, EuclideanSpace.single], hcol1] using
      E.l2_opNorm_mulVec (EuclideanSpace.single 1 1)
  have hhom : (19 : ℝ) / 641 < ‖E‖ ^ 2 / 40 := by nlinarith [hE1_le]
  obtain ⟨r, hr, -⟩ := exists_eigenvalues₀_abs_sub_le_of_separated_inf' θ E 0 hA₂ (fun j hij ↦ by
    have hj1 : j = 1 := by fin_cases j <;> simp_all
    rw [hj1, hcol0]; norm_num [θ]) (by rw [hη₀, hsum_val, hcol0]; norm_num)
  refine ⟨θ, E, A₂, hA₂, by rw [hcol0]; positivity, by rw [hcol0, hcol1]; norm_num, ?_⟩
  dsimp only; rw [hη₀, hsum_val, hcol0, show ((40 - 1 : ℝ) - 100 / 19)⁻¹ = 19 / 641 by norm_num]
  refine ⟨by norm_num, by norm_num, by norm_num, by simpa using hhom, r, ?_⟩
  rw [hη₀, hsum_val, hcol0, show ((40 - 1 : ℝ) - 100 / 19)⁻¹ = 19 / 641 by norm_num] at hr
  simpa using hr

end ApplicationsAndWitnesses

end Papers.arxiv_2506_01207

end
