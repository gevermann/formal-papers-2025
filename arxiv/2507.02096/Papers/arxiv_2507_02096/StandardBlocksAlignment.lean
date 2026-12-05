module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Habib Ammari, Silvio Barandun, Clemens
   Thalhammer, Alexander Uhlmann, "Competing edge and bulk localisation in non-reciprocal
   disordered systems", arXiv:2507.02096 (v2), https://arxiv.org/abs/2507.02096v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02096.BlockBandgap
public import Papers.arxiv_2507_02096.DichotomyEstimate

/-!
# Source--Sink Alignment and Bandgap Witnesses for Standard Blocks

Formalization of Footnote 2 (`main.tex:493`) of Ammari, Barandun, Thalhammer, and Uhlmann,
*Competing edge and bulk localisation in non-reciprocal disordered systems* (`arXiv:2507.02096v2`),
together with explicit shared-bandgap non-vacuity witnesses for the standard monomer--dimer
family of `\label{ex:standard_blocks}`, proved under standard Lean axioms.

## Main declarations

- `blockSymmPropMat_standardMonomerBlock`, `blockSymmPropMat_standardDimerBlock`,
  `trace_mul_standardMonomer_standardDimer`, `standardBlocks_source_sink_aligned`: explicit block
  propagation matrices, the trace identity $\mathrm{tr}(\tilde{P}_1\tilde{P}_2) =
  \mathrm{tr}(\tilde{P}_1)\mathrm{tr}(\tilde{P}_2) - 2$, and unconditional proof of Footnote 2
  (`main.tex:493`) across the entire shared bandgap of `standardBlocks gamma`.
- `sharedBandgap_standardBlocks_of_neg`, `sharedBandgap_standardBlocks_four_mul_zeta`,
  `sharedBandgap_standardBlocks_four_mul_zeta_of_nonneg`: non-vacuity of the shared bandgap for
  all negative frequencies $\lambda < 0$ and for the positive frequency
  $\lambda = 4\zeta(2|\gamma|)$ (respectively $4\zeta(2\gamma)$ for $\gamma \ge 0$).

## Source correspondence

- Footnote 2 and `\label{ex:standard_blocks}` shared-bandgap analysis: Section 4.1
  (`main.tex:486-496`).
-/

public section

noncomputable section

open scoped BigOperators Matrix LinearAlgebra.Projectivization

namespace Papers.arxiv_2507_02096

/-! ### Footnote 2: Unconditional Alignment for the Standard Monomer--Dimer Family -/

private lemma zeta_two_mul (gamma : ℝ) :
    2 * zeta gamma = zeta (2 * gamma) * (1 + Real.exp (-gamma)) := by
  by_cases hg : gamma = 0
  · subst hg; norm_num
  · have h2g : 2 * gamma ≠ 0 := fun h ↦ hg (by linarith)
    rw [zeta_of_ne_zero hg, zeta_of_ne_zero h2g]
    have h1 : 1 - Real.exp (-gamma) ≠ 0 := sub_ne_zero.mpr fun h ↦ by
      rcases lt_trichotomy gamma 0 with hlt | rfl | hgt
      · linarith [Real.one_lt_exp_iff.mpr (neg_pos.mpr hlt)]
      · exact hg rfl
      · linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hgt)]
    have hpos_e : 0 < 1 + Real.exp (-gamma) := by positivity
    have h2 : 1 - Real.exp (-(2 * gamma)) = (1 - Real.exp (-gamma)) * (1 + Real.exp (-gamma)) := by
      rw [show Real.exp (-(2 * gamma)) = Real.exp (-gamma) * Real.exp (-gamma) from by
        rw [← Real.exp_add]; congr 1; ring]; ring
    rw [h2]; field_simp [h1, hpos_e.ne']

/-- Explicit formula for the symmetrised propagation matrix of `standardMonomerBlock gamma`. -/
lemma blockSymmPropMat_standardMonomerBlock (gamma lambda : ℝ) :
    blockSymmPropMat (standardMonomerBlock gamma) lambda =
      Matrix.of ![![Real.exp gamma * (1 - 4 * lambda / zeta (2 * gamma)), 2 * Real.exp (-gamma)],
                  ![-2 * Real.exp gamma * lambda / zeta (2 * gamma), Real.exp (-gamma)]] := by
  rw [blockSymmPropMat_def, ResonatorChain.totalSymmPropMat_def]
  change (standardMonomerBlock gamma).chain.symmPropPrefix lambda 1 = _
  rw [ResonatorChain.symmPropPrefix_succ]
  simp only [standardMonomerBlock_len, zero_lt_one, ↓reduceDIte, ResonatorChain.symmPropPrefix_zero,
    Matrix.mul_one, ResonatorChain.symmPropMatAt_def, symmPropMat_def, propMat_def,
    standardMonomerBlock_speed, standardMonomerBlock_ell, standardMonomerBlock_spacing,
    standardMonomerBlock_gamma]
  rw [← Matrix.ext_iff, Fin.forall_fin_two]
  simp only [Fin.forall_fin_two, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
  have h1 : (1 / 2 : ℝ) * gamma * 2 = gamma := by ring
  have h2 : gamma * 2 = 2 * gamma := by ring
  have h3 : Real.exp gamma * Real.exp (-gamma * 2) = Real.exp (-gamma) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h1, h2]; have hz : zeta (2 * gamma) ≠ 0 := zeta_ne_zero _
  refine ⟨⟨by field_simp [hz]; ring, by linear_combination 2 * h3⟩, ?_, h3⟩; field_simp [hz]

/-- Explicit formula for the symmetrised propagation matrix of `standardDimerBlock gamma`. -/
lemma blockSymmPropMat_standardDimerBlock (gamma lambda : ℝ) :
    blockSymmPropMat (standardDimerBlock gamma) lambda =
      Matrix.of
        ![![Real.exp gamma * (1 - 2 * lambda / zeta gamma) * (1 - lambda / zeta gamma) -
              2 * lambda / zeta gamma,
            1 - 2 * lambda / zeta gamma + 2 * Real.exp (-gamma)],
          ![-Real.exp gamma * (lambda / zeta gamma) * (1 - lambda / zeta gamma) -
              lambda / zeta gamma,
            -(lambda / zeta gamma) + Real.exp (-gamma)]] := by
  rw [blockSymmPropMat_def, ResonatorChain.totalSymmPropMat_def]
  change (standardDimerBlock gamma).chain.symmPropPrefix lambda 2 = _
  rw [ResonatorChain.symmPropPrefix_succ]; simp only [standardDimerBlock_len, Nat.one_lt_ofNat,
    ↓reduceDIte]
  rw [ResonatorChain.symmPropPrefix_succ]
  simp only [standardDimerBlock_len, zero_lt_two, ↓reduceDIte, ResonatorChain.symmPropPrefix_zero,
    Matrix.mul_one, ResonatorChain.symmPropMatAt_def, symmPropMat_def, propMat_def,
    standardDimerBlock_speed, standardDimerBlock_ell, standardDimerBlock_gamma,
    standardDimerBlock_spacing_zero, standardDimerBlock_spacing_one]
  set e := Real.exp (1 / 2 * gamma); have he_ne : e ≠ 0 := Real.exp_ne_zero _
  have he_self : Real.exp (1 / 2 * gamma) = e := rfl
  have he_pos : Real.exp gamma = e * e := by dsimp [e]; rw [← Real.exp_add]; congr 1; ring
  have he_neg : Real.exp (-gamma) = (e * e)⁻¹ := by rw [Real.exp_neg, he_pos]
  have hz : zeta gamma ≠ 0 := zeta_ne_zero _
  rw [← Matrix.ext_iff, Fin.forall_fin_two]
  simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    smul_eq_mul, mul_one, one_pow]
  rw [he_self, he_pos, he_neg]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> field_simp [hz, he_ne] <;> ring

/-- Trace identity $\mathrm{tr}(\tilde{P}_{B_{\mathrm{monomer}}}(\lambda)
\tilde{P}_{B_{\mathrm{dimer}}}(\lambda)) = \mathrm{tr}(\tilde{P}_{B_{\mathrm{monomer}}}(\lambda))
\,\mathrm{tr}(\tilde{P}_{B_{\mathrm{dimer}}}(\lambda)) - 2$ underlying standard block alignment.
-/
theorem trace_mul_standardMonomer_standardDimer (gamma lambda : ℝ) :
    (blockSymmPropMat (standardMonomerBlock gamma) lambda *
        blockSymmPropMat (standardDimerBlock gamma) lambda).trace =
      (blockSymmPropMat (standardMonomerBlock gamma) lambda).trace *
        (blockSymmPropMat (standardDimerBlock gamma) lambda).trace - 2 := by
  rw [blockSymmPropMat_standardMonomerBlock, blockSymmPropMat_standardDimerBlock]
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hz1 : zeta gamma ≠ 0 := zeta_ne_zero _
  have hrel : zeta (2 * gamma) = 2 * zeta gamma / (1 + Real.exp (-gamma)) := by
    have hpos : 0 < 1 + Real.exp (-gamma) := by positivity
    rw [eq_div_iff hpos.ne']; exact (zeta_two_mul gamma).symm
  have he_pos : Real.exp gamma ≠ 0 := Real.exp_ne_zero _
  have h1p : 1 + (Real.exp gamma)⁻¹ ≠ 0 := by positivity
  rw [hrel, Real.exp_neg]; field_simp [hz1, he_pos, h1p]; ring

private lemma sl_add_inv_eq_trace_smul {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det = 1) :
    M + M⁻¹ = M.trace • 1 := by
  rw [sl2_inv_explicit hdet, Matrix.trace_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp; ring

private lemma sharedBandgap_aligned_of_trace_mul_eq (B₁ B₂ : ResonatorBlock) (lambda : ℝ)
    (h₁ : InBlockBandgap B₁ lambda) (h₂ : InBlockBandgap B₂ lambda)
    (htr : (blockSymmPropMat B₁ lambda * blockSymmPropMat B₂ lambda).trace =
      (blockSymmPropMat B₁ lambda).trace * (blockSymmPropMat B₂ lambda).trace - 2) :
    ∃ C : Set (ℙ ℝ (Fin 2 → ℝ)), IsConnected C ∧ sourceFixedPoint B₁ lambda h₁ ∉ C ∧
      sourceFixedPoint B₂ lambda h₂ ∉ C ∧
      sinkFixedPoint B₁ lambda h₁ ∈ C ∧ sinkFixedPoint B₂ lambda h₂ ∈ C := by
  set M₁ := blockSymmPropMat B₁ lambda; set M₂ := blockSymmPropMat B₂ lambda
  set ξ₁ := sinkEigenvalue B₁ lambda; set ξ₂ := sinkEigenvalue B₂ lambda
  have hξ₁_abs : 1 < |ξ₁| := one_lt_abs_sinkEigenvalue h₁
  have hξ₂_abs : 1 < |ξ₂| := one_lt_abs_sinkEigenvalue h₂
  have hξ₁_ne : ξ₁ ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hξ₁_abs; linarith
  have hξ₂_ne : ξ₂ ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hξ₂_abs; linarith
  have hξ₁_inv : sourceEigenvalue B₁ lambda = ξ₁⁻¹ := by
    have := sourceEigenvalue_mul_sinkEigenvalue h₁; field_simp [hξ₁_ne]; linarith
  have hξ₂_inv : sourceEigenvalue B₂ lambda = ξ₂⁻¹ := by
    have := sourceEigenvalue_mul_sinkEigenvalue h₂; field_simp [hξ₂_ne]; linarith
  obtain ⟨vs₁, hvs₁, hmks₁, hmuls₁⟩ := exists_rep_sourceFixedPoint B₁ lambda h₁
  obtain ⟨vu₁, hvu₁, hmku₁, hmulu₁⟩ := exists_rep_sinkFixedPoint B₁ lambda h₁
  obtain ⟨vs₂, hvs₂, hmks₂, hmuls₂⟩ := exists_rep_sourceFixedPoint B₂ lambda h₂
  obtain ⟨vu₂, hvu₂, hmku₂, hmulu₂⟩ := exists_rep_sinkFixedPoint B₂ lambda h₂
  rw [hξ₁_inv] at hmuls₁; rw [hξ₂_inv] at hmuls₂
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![vs₁ 0, vu₁ 0], ![vs₁ 1, vu₁ 1]]
  have hG_det : G.det ≠ 0 := fun h0 ↦ by
    rw [Matrix.det_fin_two] at h0; simp only [G, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0
    apply sourceFixedPoint_ne_sinkFixedPoint B₁ lambda h₁
    rw [← hmks₁, ← hmku₁, Projectivization.mk_eq_mk_iff']
    by_cases hvu11 : vu₁ 1 = 0
    · have hvu10 : vu₁ 0 ≠ 0 := fun h ↦ hvu₁ (by ext i; fin_cases i <;> assumption)
      have hvs11 : vs₁ 1 = 0 := by
        rw [hvu11, mul_zero, zero_sub, neg_eq_zero] at h0
        exact (mul_eq_zero.mp h0).resolve_left hvu10
      refine ⟨vs₁ 0 / vu₁ 0, by ext i; fin_cases i <;> simp [hvu11, hvs11, div_mul_cancel₀ _ hvu10]⟩
    · refine ⟨vs₁ 1 / vu₁ 1, ?_⟩; ext i; fin_cases i
      · change (vs₁ 1 / vu₁ 1) * vu₁ 0 = vs₁ 0; field_simp [hvu11]; linarith
      · simp [div_mul_cancel₀ _ hvu11]
  have hG_unit : IsUnit G.det := IsUnit.mk0 _ hG_det
  have hG_col0 : G.mulVec ![1, 0] = vs₁ := by
    ext i; fin_cases i <;> simp [G, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hG_col1 : G.mulVec ![0, 1] = vu₁ := by
    ext i; fin_cases i <;> simp [G, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  set A := G⁻¹ * M₁ * G; set B := G⁻¹ * M₂ * G
  have hA_diag : A = Matrix.of ![![ξ₁⁻¹, 0], ![0, ξ₁]] := by
    have heig : ∀ (e v : Fin 2 → ℝ) (c : ℝ),
        G.mulVec e = v → M₁.mulVec v = c • v → A.mulVec e = c • e := fun e v c hGe hMv ↦ by
      dsimp [A]; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hGe, hMv, Matrix.mulVec_smul,
        ← hGe, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G hG_unit, Matrix.one_mulVec]
    have h0 := heig ![1, 0] vs₁ ξ₁⁻¹ hG_col0 hmuls₁; have h1 := heig ![0, 1] vu₁ ξ₁ hG_col1 hmulu₁
    ext i j; fin_cases i <;> fin_cases j <;>
      [simpa using congrFun h0 0; simpa using congrFun h1 0;
       simpa using congrFun h0 1; simpa using congrFun h1 1]
  have hB_det : B.det = 1 := by
    dsimp [B]; rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, det_blockSymmPropMat,
      mul_one, Ring.inverse_mul_cancel _ hG_unit]
  have hBinv_eq : B⁻¹ = G⁻¹ * M₂⁻¹ * G := by
    have hunitM₂ : IsUnit M₂.det := det_blockSymmPropMat B₂ lambda ▸ isUnit_one
    have hmul : (G⁻¹ * M₂⁻¹ * G) * B = 1 := by
      calc (G⁻¹ * M₂⁻¹ * G) * (G⁻¹ * M₂ * G)
          = G⁻¹ * M₂⁻¹ * (G * G⁻¹) * M₂ * G := by simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [Matrix.mul_nonsing_inv G hG_unit, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc M₂⁻¹, Matrix.nonsing_inv_mul M₂ hunitM₂, Matrix.one_mul,
              Matrix.nonsing_inv_mul G hG_unit]
    rw [← Matrix.one_mul B⁻¹, ← hmul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv B (hB_det ▸ isUnit_one), Matrix.mul_one]
  have hABinv_tr : (A * B⁻¹).trace = 2 := by
    have hM₁₂ : (M₁ * M₂⁻¹).trace = 2 := by
      have hsum : M₁ * M₂ + M₁ * M₂⁻¹ = M₂.trace • M₁ := by
        rw [← Matrix.mul_add, sl_add_inv_eq_trace_smul (det_blockSymmPropMat B₂ lambda),
          Matrix.mul_smul, Matrix.mul_one]
      have hts := congrArg Matrix.trace hsum
      rw [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul] at hts; linarith [htr]
    have hconj : A * B⁻¹ = G⁻¹ * (M₁ * M₂⁻¹) * G := by
      calc (G⁻¹ * M₁ * G) * B⁻¹
          = G⁻¹ * M₁ * (G * G⁻¹) * M₂⁻¹ * G := by rw [hBinv_eq]; simp only [Matrix.mul_assoc]
        _ = G⁻¹ * (M₁ * M₂⁻¹) * G := by
            rw [Matrix.mul_nonsing_inv G hG_unit, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hconj, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv G hG_unit,
      Matrix.one_mul, hM₁₂]
  set ws₂ := G⁻¹.mulVec vs₂; set wu₂ := G⁻¹.mulVec vu₂
  have hG_ws₂ : G.mulVec ws₂ = vs₂ := by
    dsimp [ws₂]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hG_unit, Matrix.one_mulVec]
  have hG_wu₂ : G.mulVec wu₂ = vu₂ := by
    dsimp [wu₂]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hG_unit, Matrix.one_mulVec]
  have hwu₂_ne : wu₂ ≠ 0 := fun h ↦ hvu₂ (by rw [← hG_wu₂, h, Matrix.mulVec_zero])
  have hBinv_eig : ∀ {v : Fin 2 → ℝ} {c : ℝ}, c ≠ 0 → M₂.mulVec v = c • v →
      B⁻¹.mulVec (G⁻¹.mulVec v) = c⁻¹ • G⁻¹.mulVec v := fun {v c} hc hmv ↦ by
    have hBv : B.mulVec (G⁻¹.mulVec v) = c • G⁻¹.mulVec v := by
      dsimp [B]; rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (G⁻¹ * M₂) G G⁻¹,
        Matrix.mul_nonsing_inv G hG_unit, Matrix.mul_one, ← Matrix.mulVec_mulVec, hmv,
        Matrix.mulVec_smul]
    have h1 := congrArg (fun z ↦ c⁻¹ • B⁻¹.mulVec z) hBv
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B (hB_det ▸ isUnit_one), Matrix.one_mulVec,
      Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hc, one_smul] at h1
    exact h1.symm
  have hBinv_ws₂ : B⁻¹.mulVec ws₂ = ξ₂ • ws₂ :=
    (hBinv_eig (inv_ne_zero hξ₂_ne) hmuls₂).trans (by rw [inv_inv])
  have hBinv_wu₂ : B⁻¹.mulVec wu₂ = ξ₂⁻¹ • wu₂ := hBinv_eig hξ₂_ne hmulu₂
  have hwu₂1_ne : wu₂ 1 ≠ 0 := fun hwu1 ↦ by
    have hwu0 : wu₂ 0 ≠ 0 := fun h0 ↦ hwu₂_ne (by ext i; fin_cases i <;> assumption)
    have hcol : B⁻¹.mulVec ![1, 0] = ξ₂⁻¹ • ![1, 0] := by
      have hwu_eq : wu₂ = wu₂ 0 • ![1, 0] := by ext i; fin_cases i <;> simp [hwu1]
      rw [hwu_eq, Matrix.mulVec_smul, smul_smul, mul_comm, ← smul_smul] at hBinv_wu₂
      have := congrArg ((wu₂ 0)⁻¹ • ·) hBinv_wu₂
      rwa [smul_smul, inv_mul_cancel₀ hwu0, one_smul, smul_smul, inv_mul_cancel₀ hwu0,
        one_smul] at this
    have h00 := congrFun hcol 0; have h10 := congrFun hcol 1
    simp only [Matrix.mulVec, dotProduct, Fin.isValue, Fin.sum_univ_two, Matrix.cons_val_zero,
      mul_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero,
      Nat.succ_eq_add_one, Nat.reduceAdd, Pi.smul_apply, smul_eq_mul] at h00 h10
    have hdet : B⁻¹.det = 1 := by rw [Matrix.det_nonsing_inv, hB_det, Ring.inverse_one]
    rw [Matrix.det_fin_two, h00, h10] at hdet
    have h11 : B⁻¹ 1 1 = ξ₂ := by
      have h2' := congrArg (ξ₂ * ·) (by linarith : ξ₂⁻¹ * B⁻¹ 1 1 = 1)
      simpa [← mul_assoc, mul_inv_cancel₀ hξ₂_ne] using h2'
    have htr_prod : (A * B⁻¹).trace = ξ₁⁻¹ * ξ₂⁻¹ + ξ₁ * ξ₂ := by
      rw [hA_diag, Matrix.trace_fin_two]; simp [Matrix.mul_apply, Fin.sum_univ_two, h00, h11]
    rw [htr_prod] at hABinv_tr
    have hsq : (ξ₁ * ξ₂ - 1) ^ 2 = 0 := by
      field_simp [hξ₁_ne, hξ₂_ne] at hABinv_tr; linear_combination hABinv_tr
    have habs_gt : 1 < |ξ₁ * ξ₂| := by rw [abs_mul]; nlinarith [hξ₁_abs, hξ₂_abs]
    rw [sub_eq_zero.mp (sq_eq_zero_iff.mp hsq), abs_one] at habs_gt; linarith
  have hvec_smul : ∀ (w : Fin 2 → ℝ), w 1 ≠ 0 → ![w 0 / w 1, 1] = (w 1)⁻¹ • w := fun w hw1 ↦ by
    rw [funext_iff, Fin.forall_fin_two]; simp [div_eq_mul_inv, mul_comm, mul_inv_cancel₀ hw1]
  let chart : ℝ → ℙ ℝ (Fin 2 → ℝ) := fun x ↦
    Projectivization.mk ℝ (G.mulVec ![x, 1]) fun h ↦ by
      have h0 := Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det G).mpr hG_unit)
        (a₁ := ![x, 1]) (a₂ := 0) (by rw [h, Matrix.mulVec_zero])
      simpa using congrFun h0 1
  have hchart_cont : Continuous chart := by
    refine Projectivization.continuous_mk (continuous_pi fun i ↦ ?_) _
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one]
    exact (continuous_const.mul continuous_id).add continuous_const
  set uB := wu₂ 0 / wu₂ 1
  have hchart_zero : chart 0 = sinkFixedPoint B₁ lambda h₁ := by
    rw [← hmku₁, Projectivization.mk_eq_mk_iff']; exact ⟨1, by simp [hG_col1]⟩
  have hchart_uB : chart uB = sinkFixedPoint B₂ lambda h₂ := by
    rw [← hmku₂, Projectivization.mk_eq_mk_iff']
    refine ⟨(wu₂ 1)⁻¹, ?_⟩; rw [← hG_wu₂, ← Matrix.mulVec_smul, hvec_smul wu₂ hwu₂1_ne]
  have hs₁_notMem : ∀ x : ℝ, chart x ≠ sourceFixedPoint B₁ lambda h₁ := fun x heq ↦ by
    rw [← hmks₁, Projectivization.mk_eq_mk_iff'] at heq
    obtain ⟨c, hc⟩ := heq; rw [← hG_col0, ← Matrix.mulVec_smul] at hc
    simpa using congrFun
      (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det G).mpr hG_unit) hc) 1
  refine ⟨chart '' Set.Icc (min 0 uB) (max 0 uB),
    (isConnected_Icc min_le_max).image chart hchart_cont.continuousOn,
    fun ⟨x, _, hx⟩ ↦ hs₁_notMem x hx, ?_,
    ⟨0, ⟨min_le_left _ _, le_max_left _ _⟩, hchart_zero⟩,
    ⟨uB, ⟨min_le_right _ _, le_max_right _ _⟩, hchart_uB⟩⟩
  by_cases hws₂1 : ws₂ 1 = 0
  · rintro ⟨x, _, hx⟩
    have hs₂_eq : sourceFixedPoint B₂ lambda h₂ = sourceFixedPoint B₁ lambda h₁ := by
      rw [← hmks₁, ← hmks₂, Projectivization.mk_eq_mk_iff']
      refine ⟨ws₂ 0, ?_⟩; rw [← hG_col0, ← hG_ws₂, ← Matrix.mulVec_smul]; congr 1
      ext i; fin_cases i <;> simp [hws₂1]
    exact hs₁_notMem x (hx.trans hs₂_eq)
  · set sB := ws₂ 0 / ws₂ 1
    have hsB_ne_uB : sB ≠ uB := fun heq ↦ by
      apply sourceFixedPoint_ne_sinkFixedPoint B₂ lambda h₂
      rw [← hmks₂, ← hmku₂, Projectivization.mk_eq_mk_iff']
      have h0 : ws₂ 0 * wu₂ 1 = wu₂ 0 * ws₂ 1 := (div_eq_div_iff hws₂1 hwu₂1_ne).mp heq
      refine ⟨ws₂ 1 / wu₂ 1, ?_⟩; rw [← hG_wu₂, ← hG_ws₂, ← Matrix.mulVec_smul]; congr 1
      ext i; fin_cases i
      · change (ws₂ 1 / wu₂ 1) * wu₂ 0 = ws₂ 0; field_simp [hwu₂1_ne]; linarith
      · simp [div_mul_cancel₀ _ hwu₂1_ne]
    have hBinv_sB : B⁻¹.mulVec ![sB, 1] = ξ₂ • ![sB, 1] := by
      rw [hvec_smul ws₂ hws₂1, Matrix.mulVec_smul, hBinv_ws₂, smul_smul, mul_comm, ← smul_smul]
    have hBinv_uB : B⁻¹.mulVec ![uB, 1] = ξ₂⁻¹ • ![uB, 1] := by
      rw [hvec_smul wu₂ hwu₂1_ne, Matrix.mulVec_smul, hBinv_wu₂, smul_smul, mul_comm, ← smul_smul]
    have hs0 := congrFun hBinv_sB 0; have hs1 := congrFun hBinv_sB 1
    have hu0 := congrFun hBinv_uB 0; have hu1 := congrFun hBinv_uB 1
    simp only [Matrix.mulVec, dotProduct, Fin.isValue, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, Nat.succ_eq_add_one, Nat.reduceAdd,
      Pi.smul_apply, smul_eq_mul] at hs0 hs1 hu0 hu1
    have hsu_ne : sB - uB ≠ 0 := sub_ne_zero.mpr hsB_ne_uB
    have hB00 : B⁻¹ 0 0 = (ξ₂ * sB - ξ₂⁻¹ * uB) / (sB - uB) :=
      (eq_div_iff hsu_ne).mpr (by linear_combination hs0 - hu0)
    have hB11 : B⁻¹ 1 1 = (-ξ₂ * uB + ξ₂⁻¹ * sB) / (sB - uB) :=
      (eq_div_iff hsu_ne).mpr (by linear_combination (-uB) * hs1 + sB * hu1)
    have htr_A : (A * B⁻¹).trace = ξ₁⁻¹ * B⁻¹ 0 0 + ξ₁ * B⁻¹ 1 1 := by
      rw [hA_diag, Matrix.trace_fin_two]; simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hrel_su : sB * (ξ₁ - ξ₂) ^ 2 = uB * (ξ₁ * ξ₂ - 1) ^ 2 := by
      have htr' := htr_A ▸ hABinv_tr; rw [hB00, hB11] at htr'
      field_simp [hξ₁_ne, hξ₂_ne, hsu_ne] at htr'; linear_combination htr'
    have hξ₁₂_abs : 1 < |ξ₁ * ξ₂| := by rw [abs_mul]; nlinarith [hξ₁_abs, hξ₂_abs]
    have hξ₁₂_sq : 0 < (ξ₁ * ξ₂ - 1) ^ 2 :=
      sq_pos_of_ne_zero fun h ↦ by rw [sub_eq_zero.mp h, abs_one] at hξ₁₂_abs; linarith
    have hsB_ne0 : sB ≠ 0 := fun hs0 ↦ by
      rw [hs0, zero_mul] at hrel_su
      exact hsB_ne_uB (by rw [hs0, ((mul_eq_zero.mp hrel_su.symm).resolve_right hξ₁₂_sq.ne').symm])
    have hsq1 : 1 < ξ₁ ^ 2 := by
      simpa [sq_abs] using pow_lt_pow_left₀ hξ₁_abs zero_le_one (by norm_num : 2 ≠ 0)
    have hsq2 : 1 < ξ₂ ^ 2 := by
      simpa [sq_abs] using pow_lt_pow_left₀ hξ₂_abs zero_le_one (by norm_num : 2 ≠ 0)
    have hprod_pos : 0 < (ξ₁ * ξ₂ - 1) ^ 2 * (sB * (sB - uB)) := by
      have hid : (ξ₁ * ξ₂ - 1) ^ 2 * (sB * (sB - uB)) = sB ^ 2 * (ξ₁ ^ 2 - 1) * (ξ₂ ^ 2 - 1) +
          sB * (sB * (ξ₁ - ξ₂) ^ 2 - uB * (ξ₁ * ξ₂ - 1) ^ 2) := by ring
      rw [hid, hrel_su, sub_self, mul_zero, add_zero]
      have := sq_pos_of_ne_zero hsB_ne0; have := sub_pos.mpr hsq1; have := sub_pos.mpr hsq2
      positivity
    have hsB_sign : 0 < sB * (sB - uB) := pos_of_mul_pos_right hprod_pos hξ₁₂_sq.le
    have hsB_notIcc : sB ∉ Set.Icc (min 0 uB) (max 0 uB) := by
      rintro ⟨hmin, hmax⟩
      rcases lt_or_gt_of_ne hsB_ne0 with hsneg | hspos
      · have : uB ≤ sB := (min_le_iff.mp hmin).resolve_left (not_le.mpr hsneg); nlinarith
      · have : sB ≤ uB := (le_max_iff.mp hmax).resolve_left (not_le.mpr hspos); nlinarith
    rintro ⟨x, hxIcc, hx⟩
    have hchart_sB : chart x = chart sB := by
      rw [hx, ← hmks₂, Projectivization.mk_eq_mk_iff']; refine ⟨ws₂ 1, ?_⟩
      rw [← hG_ws₂, ← Matrix.mulVec_smul, hvec_smul ws₂ hws₂1, smul_smul, mul_inv_cancel₀ hws₂1,
        one_smul]
    dsimp [chart] at hchart_sB; rw [Projectivization.mk_eq_mk_iff'] at hchart_sB
    obtain ⟨c, hc⟩ := hchart_sB; rw [← Matrix.mulVec_smul] at hc
    have hvec := Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det G).mpr hG_unit) hc
    have hc1 : c = 1 := by simpa using congrFun hvec 1
    exact hsB_notIcc ((by simpa [hc1] using (congrFun hvec 0).symm : x = sB) ▸ hxIcc)

/-- Across the entire shared bandgap of `standardBlocks gamma`, the sink fixed points of the
monomer and dimer blocks lie in a common connected component of
$\mathbb{R}\mathbb{P}^1 \setminus \{s(\tilde{P}_{B_1}(\lambda)),
s(\tilde{P}_{B_2}(\lambda))\}$. -/
theorem standardBlocks_source_sink_aligned (gamma lambda : ℝ)
    (hgap : SharedBandgap (standardBlocks gamma) lambda) :
    ∃ C : Set (ℙ ℝ (Fin 2 → ℝ)),
      IsConnected C ∧
        C ⊆ (Set.range fun d : Fin 2 ↦
          sourceFixedPoint (standardBlocks gamma d) lambda (hgap d))ᶜ ∧
        ∀ d : Fin 2, sinkFixedPoint (standardBlocks gamma d) lambda (hgap d) ∈ C := by
  obtain ⟨C, hC_conn, hs0, hs1, hu0, hu1⟩ :=
    sharedBandgap_aligned_of_trace_mul_eq (standardMonomerBlock gamma) (standardDimerBlock gamma)
      lambda (hgap 0) (hgap 1) (trace_mul_standardMonomer_standardDimer gamma lambda)
  refine ⟨C, hC_conn, ?_, fun d ↦ by fin_cases d <;> assumption⟩
  rintro p hp ⟨d, rfl⟩; fin_cases d <;> [exact hs0 hp; exact hs1 hp]

/-! ### Non-Vacuity Witnesses for the Standard Monomer--Dimer Shared Bandgap -/

private lemma two_le_exp_add_exp_neg (gamma : ℝ) : 2 ≤ Real.exp gamma + Real.exp (-gamma) := by
  have h1 := sq_nonneg (Real.exp ((1 / 2 : ℝ) * gamma) - Real.exp (-(1 / 2 : ℝ) * gamma))
  have hp : Real.exp ((1 / 2 : ℝ) * gamma) * Real.exp (-(1 / 2 : ℝ) * gamma) = 1 := by
    rw [← Real.exp_add]; simp
  have hs1 : Real.exp ((1 / 2 : ℝ) * gamma) ^ 2 = Real.exp gamma := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hs2 : Real.exp (-(1 / 2 : ℝ) * gamma) ^ 2 = Real.exp (-gamma) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  linarith

/-- Every strictly negative frequency $\lambda < 0$ lies in the shared bandgap of
`standardBlocks gamma` for all $\gamma \in \mathbb{R}$. -/
theorem sharedBandgap_standardBlocks_of_neg (gamma : ℝ) {lambda : ℝ} (hlambda : lambda < 0) :
    SharedBandgap (standardBlocks gamma) lambda := by
  intro d; rw [inBlockBandgap_iff]
  have hexp_sum := two_le_exp_add_exp_neg gamma; have hneg : 0 < -lambda := neg_pos.mpr hlambda
  fin_cases d
  · change 2 < |(blockSymmPropMat (standardMonomerBlock gamma) lambda).trace|
    rw [blockSymmPropMat_standardMonomerBlock, Matrix.trace_fin_two]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one]
    have hpos : 0 < 4 * Real.exp gamma * (-lambda) / zeta (2 * gamma) :=
      div_pos (mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) hneg) (zeta_pos _)
    have hid : Real.exp gamma * (1 - 4 * lambda / zeta (2 * gamma)) + Real.exp (-gamma) =
        (Real.exp gamma + Real.exp (-gamma)) + 4 * Real.exp gamma * (-lambda) /
          zeta (2 * gamma) := by ring
    exact lt_abs.mpr (Or.inl (by linarith))
  · change 2 < |(blockSymmPropMat (standardDimerBlock gamma) lambda).trace|
    rw [blockSymmPropMat_standardDimerBlock, Matrix.trace_fin_two]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one]
    have hz := zeta_pos gamma; have he := Real.exp_pos gamma
    have hpos1 : 0 < (3 * Real.exp gamma + 3) * (-lambda) / zeta gamma := by positivity
    have hpos2 : 0 < 2 * Real.exp gamma * (-lambda) ^ 2 / zeta gamma ^ 2 := by positivity
    exact lt_abs.mpr (Or.inl (by
      linarith [show Real.exp gamma * (1 - 2 * lambda / zeta gamma) * (1 - lambda / zeta gamma) -
        2 * lambda / zeta gamma + (-(lambda / zeta gamma) + Real.exp (-gamma)) =
        (Real.exp gamma + Real.exp (-gamma)) + (3 * Real.exp gamma + 3) * (-lambda) / zeta gamma +
        2 * Real.exp gamma * (-lambda) ^ 2 / zeta gamma ^ 2 by ring]))

private lemma trace_standardMonomerBlock_neg_gamma (gamma lambda : ℝ) :
    (blockSymmPropMat (standardMonomerBlock (-gamma)) lambda).trace =
      (blockSymmPropMat (standardMonomerBlock gamma) lambda).trace := by
  simp only [blockSymmPropMat_standardMonomerBlock, Nat.succ_eq_add_one, Nat.reduceAdd, mul_neg,
    neg_neg, neg_mul, Matrix.trace_fin_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one]
  rw [zeta_neg_eq_exp_mul_zeta (2 * gamma), show Real.exp (-(2 * gamma)) = (Real.exp gamma)⁻¹ *
    (Real.exp gamma)⁻¹ from by rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring, Real.exp_neg]
  field_simp [zeta_ne_zero (2 * gamma), Real.exp_ne_zero gamma]; ring

private lemma trace_standardDimerBlock_neg_gamma (gamma lambda : ℝ) :
    (blockSymmPropMat (standardDimerBlock (-gamma)) lambda).trace =
      (blockSymmPropMat (standardDimerBlock gamma) lambda).trace := by
  simp only [blockSymmPropMat_standardDimerBlock, Nat.succ_eq_add_one, Nat.reduceAdd, Real.exp_neg,
    zeta_neg_eq_exp_mul_zeta gamma, neg_neg, neg_mul, Matrix.trace_fin_two, Fin.isValue,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one,
    Matrix.cons_val_one]
  field_simp [zeta_ne_zero gamma, Real.exp_ne_zero gamma]; ring

/-- Explicit positive shared-bandgap witness at $\lambda = 4\zeta(2\gamma)$ when $\gamma \ge 0$. -/
theorem sharedBandgap_standardBlocks_four_mul_zeta_of_nonneg {gamma : ℝ} (hgamma : 0 ≤ gamma) :
    SharedBandgap (standardBlocks gamma) (4 * zeta (2 * gamma)) := by
  intro d; rw [inBlockBandgap_iff]; set E := Real.exp gamma
  have hE_ge : 1 ≤ E := Real.one_le_exp hgamma; have hE_pos : 0 < E := Real.exp_pos gamma
  have hz1_ne : zeta gamma ≠ 0 := zeta_ne_zero _
  have hz2_ne : zeta (2 * gamma) ≠ 0 := zeta_ne_zero _
  fin_cases d
  · change 2 < |(blockSymmPropMat (standardMonomerBlock gamma) (4 * zeta (2 * gamma))).trace|
    rw [blockSymmPropMat_standardMonomerBlock, Matrix.trace_fin_two]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, neg_mul, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one]
    have hval : Real.exp gamma * (1 - 4 * (4 * zeta (2 * gamma)) / zeta (2 * gamma)) +
          Real.exp (-gamma) = (1 - 15 * E ^ 2) / E := by
      rw [Real.exp_neg]; change E * (1 - 4 * (4 * zeta (2 * gamma)) / zeta (2 * gamma)) + E⁻¹ = _
      field_simp [hz2_ne, hE_pos.ne']; ring
    rw [hval]; have hlt : (1 - 15 * E ^ 2) / E < -2 := by rw [div_lt_iff₀ hE_pos]; nlinarith
    exact lt_abs.mpr (Or.inr (by linarith))
  · change 2 < |(blockSymmPropMat (standardDimerBlock gamma) (4 * zeta (2 * gamma))).trace|
    rw [blockSymmPropMat_standardDimerBlock, Matrix.trace_fin_two]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, neg_mul, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one]
    set lam := 4 * zeta (2 * gamma); have hE1 : E + 1 ≠ 0 := by linarith
    have hlam_div : lam / zeta gamma = 8 * E / (E + 1) := by
      have hrel := zeta_two_mul gamma; rw [Real.exp_neg] at hrel
      change 2 * zeta gamma = zeta (2 * gamma) * (1 + E⁻¹) at hrel
      field_simp [hE_pos.ne'] at hrel; dsimp [lam]; field_simp [hz1_ne, hE1]
      linear_combination -4 * hrel
    have hid : Real.exp gamma * (1 - 2 * lam / zeta gamma) * (1 - lam / zeta gamma) -
          2 * lam / zeta gamma + (-(lam / zeta gamma) + Real.exp (-gamma)) - 2 =
        (105 * (E - 1) ^ 4 + 372 * (E - 1) ^ 3 + 460 * (E - 1) ^ 2 + 224 * (E - 1) + 32) /
          (E * (E + 1) ^ 2) := by
      rw [Real.exp_neg, show 2 * lam / zeta gamma = 2 * (lam / zeta gamma) by ring, hlam_div]
      change E * (1 - 2 * (8 * E / (E + 1))) * (1 - 8 * E / (E + 1)) -
          2 * (8 * E / (E + 1)) + (-(8 * E / (E + 1)) + E⁻¹) - 2 = _
      field_simp [hE_pos.ne', hE1]; ring
    have ht : 0 ≤ E - 1 := sub_nonneg.mpr hE_ge
    have hpos : 0 < (105 * (E - 1) ^ 4 + 372 * (E - 1) ^ 3 + 460 * (E - 1) ^ 2 +
        224 * (E - 1) + 32) / (E * (E + 1) ^ 2) := by positivity
    exact lt_abs.mpr (Or.inl (by linarith [hid ▸ hpos]))

/-- Unconditional positive shared-bandgap witness at $\lambda = 4\zeta(2|\gamma|) > 0$ for all
$\gamma \in \mathbb{R}$. -/
theorem sharedBandgap_standardBlocks_four_mul_zeta (gamma : ℝ) :
    SharedBandgap (standardBlocks gamma) (4 * zeta (2 * |gamma|)) := by
  rcases le_total 0 gamma with hge | hle
  · simpa [abs_of_nonneg hge] using sharedBandgap_standardBlocks_four_mul_zeta_of_nonneg hge
  · intro d; have hd := sharedBandgap_standardBlocks_four_mul_zeta_of_nonneg (neg_nonneg.mpr hle) d
    rw [abs_of_nonpos hle, inBlockBandgap_iff]; rw [inBlockBandgap_iff] at hd
    fin_cases d <;> [simpa [trace_standardMonomerBlock_neg_gamma] using hd;
      simpa [trace_standardDimerBlock_neg_gamma] using hd]

end Papers.arxiv_2507_02096
