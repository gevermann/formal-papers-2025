module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Benfenati, "Plug and Play
   Splitting Techniques for Poisson Image Restoration", arXiv:2507.19378,
   https://arxiv.org/abs/2507.19378. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
public import Papers.arxiv_2507_19378.PnpSplitPlusProx

/-!
# `PnPSplit+` Maximal Monotone Resolvent Representation and Convergence (Proposition 2)

This module re-exports `PnpSplitPlusProx` and completes the formalization of Proposition 2
(`\label{prp:convpnp}`, `PoissPnP.tex`, lines 362–400) from Section 3
of Alessandro Benfenati, *Plug and Play Splitting Techniques for Poisson Image Restoration*
(`arXiv:2507.19378v2`):

- **Maximal monotone resolvent representation (`exists_isMaximalMonotone_resolvent_of_denoiser`,
  lines 238 & 380–383)**: every firmly nonexpansive denoiser $D : H \to H$ is $J_{\gamma A}$
  for a maximal monotone operator $A$.
- **Proposition 2 (`pnpSplitPlus_converges_of_firmlyNonexpansive`,
  `pnpSplitPlus_converges_of_resolvent`, lines 362–400)**:
  convergence of `PnPSplit+` for arbitrary firmly nonexpansive denoisers $D$ and maximal monotone
  resolvents $J_{\gamma A}$ (via `douglasRachford_pair_converges`), including consensus,
  fixed-point, multiplier stationarity, KL subdifferential, nonnegative normal cone, and the
  monotone inclusion $0 \in H^\top \partial \mathrm{KL}(H\tilde x + b; g) + A(\tilde x) +
  N_{\mathbb{R}_+^n}(\tilde x)$.

## Main declarations

- `exists_isMaximalMonotone_resolvent_of_denoiser`,
  `pnpSplitPlus_converges_of_firmlyNonexpansive`,
  `pnpSplitPlus_converges_of_resolvent`.

## Source correspondence

- Lines 238 & 380–383: `exists_isMaximalMonotone_resolvent_of_denoiser`.
- `\label{prp:convpnp}` (`PoissPnP.tex`, lines 362–400):
  `pnpSplitPlus_converges_of_firmlyNonexpansive`, `pnpSplitPlus_converges_of_resolvent`.

## Implementation notes

See `Papers/arxiv_2507_19378/README.md` (`## Formalization Notes`, items 1–2) regarding the
explicit fixed-point existence hypothesis and maximal monotone resolvent representation in
`\label{prp:convpnp}` (`PoissPnP.tex`, lines 362–400).
-/

public section

open Filter Set Real Matrix
open scoped Topology InnerProductSpace

namespace Papers.arxiv_2507_19378

section PnpSplitPlusMonotone

private lemma tendsto_splitBlocks_of_tendsto {m n : ℕ}
    {w : ℕ → SplitBlockSpace m n} {wHat : SplitBlockSpace m n}
    (hw : Tendsto w atTop (𝓝 wHat)) :
    Tendsto (fun k ↦ splitBlock1 (w k)) atTop (𝓝 (splitBlock1 wHat)) ∧
    Tendsto (fun k ↦ splitBlock2 (w k)) atTop (𝓝 (splitBlock2 wHat)) ∧
    Tendsto (fun k ↦ splitBlock3 (w k)) atTop (𝓝 (splitBlock3 wHat)) :=
  ⟨((WithLp.continuous_fst 2 _ _).tendsto wHat).comp hw,
   (((WithLp.continuous_fst 2 _ _).comp (WithLp.continuous_snd 2 _ _)).tendsto wHat).comp hw,
   (((WithLp.continuous_snd 2 _ _).comp (WithLp.continuous_snd 2 _ _)).tendsto wHat).comp hw⟩

private lemma euclideanSpace_norm_sq_sub_eq_mon {k : ℕ} (a b : EuclideanSpace ℝ (Fin k)) :
    ‖a - b‖ ^ 2 = ∑ i : Fin k, (a.ofLp i - b.ofLp i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]; rfl

private lemma lipschitzWith_one_of_sq_le_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T : H → H}
    (hT : ∀ y₁ y₂ : H, ‖T y₁ - T y₂‖ ^ 2 ≤ ⟪y₁ - y₂, T y₁ - T y₂⟫_ℝ) :
    LipschitzWith 1 T :=
  LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have h := (hT y₁ y₂).trans (real_inner_le_norm (y₁ - y₂) (T y₁ - T y₂))
    rcases eq_or_lt_of_le (norm_nonneg (T y₁ - T y₂)) with h0 | hpos
    · rw [← h0]; exact norm_nonneg _
    · nlinarith

private lemma pnpSplitPlus_multiplier_sum_eq_zero {m n : ℕ}
    (H : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {xHat : EuclideanSpace ℝ (Fin n)}
    {w₁Hat lam₁Hat : EuclideanSpace ℝ (Fin m)}
    {w₂Hat w₃Hat lam₂Hat lam₃Hat : EuclideanSpace ℝ (Fin n)}
    (hx : xHat = deblurStepX H b w₁Hat lam₁Hat w₂Hat w₃Hat lam₂Hat lam₃Hat)
    (hw₁ : w₁Hat = Matrix.toEuclideanLin H xHat + b)
    (hw₂ : w₂Hat = xHat) (hw₃ : w₃Hat = xHat) :
    Matrix.toEuclideanLin Hᵀ lam₁Hat + lam₂Hat + lam₃Hat = 0 := by
  let v : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin Hᵀ lam₁Hat + lam₂Hat + lam₃Hat
  have hmin := (isMin_xSubproblem_iff_eq_deblurStepX H b w₁Hat lam₁Hat w₂Hat w₃Hat
    lam₂Hat lam₃Hat zero_lt_one xHat).mpr hx
  have hadj : ⟪Matrix.toEuclideanLin H v, lam₁Hat⟫_ℝ =
      ⟪v, Matrix.toEuclideanLin Hᵀ lam₁Hat⟫_ℝ := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hquad : ∀ t : ℝ,
      0 ≤ t ^ 2 * (‖Matrix.toEuclideanLin H v‖ ^ 2 + 2 * ‖v‖ ^ 2) + 2 * t * ‖v‖ ^ 2 := by
    intro t
    have ht := hmin (xHat + t • v)
    rw [mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 1 / (2 * 1)),
      splitOp_apply, splitOp_apply, splitShift_def,
      mkSplitBlock_sub, mkSplitBlock_sub, mkSplitBlock_add, mkSplitBlock_add,
      mkSplitBlock_add, mkSplitBlock_add, norm_sq_mkSplitBlock, norm_sq_mkSplitBlock] at ht
    have hc1 : Matrix.toEuclideanLin H xHat - w₁Hat + lam₁Hat + b = lam₁Hat := by
      rw [hw₁]; abel
    have hc2 : xHat - w₂Hat + lam₂Hat + 0 = lam₂Hat := by rw [hw₂]; abel
    have hc3 : xHat - w₃Hat + lam₃Hat + 0 = lam₃Hat := by rw [hw₃]; abel
    have hd1 : Matrix.toEuclideanLin H (xHat + t • v) - w₁Hat + lam₁Hat + b =
        lam₁Hat + t • Matrix.toEuclideanLin H v := by
      rw [hw₁, map_add, map_smul]; abel
    have hd2 : xHat + t • v - w₂Hat + lam₂Hat + 0 = lam₂Hat + t • v := by rw [hw₂]; abel
    have hd3 : xHat + t • v - w₃Hat + lam₃Hat + 0 = lam₃Hat + t • v := by rw [hw₃]; abel
    rw [hc1, hc2, hc3, hd1, hd2, hd3,
      norm_add_sq_real, norm_add_sq_real, norm_add_sq_real] at ht
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right] at ht
    rw [real_inner_comm _ lam₁Hat, real_inner_comm _ lam₂Hat, real_inner_comm _ lam₃Hat,
      hadj] at ht
    have hsum : ⟪v, Matrix.toEuclideanLin Hᵀ lam₁Hat⟫_ℝ + ⟪v, lam₂Hat⟫_ℝ + ⟪v, lam₃Hat⟫_ℝ =
        ‖v‖ ^ 2 := by
      rw [← inner_add_right, ← inner_add_right, real_inner_self_eq_norm_sq]
    have hsum_t : 2 * (t * ⟪v, Matrix.toEuclideanLin Hᵀ lam₁Hat⟫_ℝ) +
        2 * (t * ⟪v, lam₂Hat⟫_ℝ) + 2 * (t * ⟪v, lam₃Hat⟫_ℝ) = 2 * t * ‖v‖ ^ 2 := by
      linear_combination 2 * t * hsum
    have hsq : t ^ 2 * (‖Matrix.toEuclideanLin H v‖ ^ 2 + 2 * ‖v‖ ^ 2) =
        t ^ 2 * ‖Matrix.toEuclideanLin H v‖ ^ 2 + t ^ 2 * ‖v‖ ^ 2 + t ^ 2 * ‖v‖ ^ 2 := by
      ring
    linarith
  set C : ℝ := ‖Matrix.toEuclideanLin H v‖ ^ 2 + 2 * ‖v‖ ^ 2
  have hC_pos : 0 < C + 1 := by positivity
  have htest := hquad (-(‖v‖ ^ 2 / (C + 1)))
  have hle : (-(‖v‖ ^ 2 / (C + 1))) ^ 2 * C + 2 * (-(‖v‖ ^ 2 / (C + 1))) * ‖v‖ ^ 2 ≤
      (-(‖v‖ ^ 2 / (C + 1))) ^ 2 * (C + 1) + 2 * (-(‖v‖ ^ 2 / (C + 1))) * ‖v‖ ^ 2 := by
    nlinarith [sq_nonneg (-(‖v‖ ^ 2 / (C + 1)))]
  have hid : (-(‖v‖ ^ 2 / (C + 1))) ^ 2 * (C + 1) +
      2 * (-(‖v‖ ^ 2 / (C + 1))) * ‖v‖ ^ 2 = -(‖v‖ ^ 4) / (C + 1) := by
    field_simp [hC_pos.ne']; ring
  have hpow4 : ‖v‖ ^ 4 ≤ 0 := by
    have hdiv : 0 ≤ -(‖v‖ ^ 4) / (C + 1) := by linarith
    have hmul := mul_nonneg hdiv hC_pos.le
    rw [div_mul_cancel₀ _ hC_pos.ne'] at hmul
    linarith
  have hv_norm : ‖v‖ = 0 := by
    by_contra hne
    have h4 : 0 < ‖v‖ ^ 4 := pow_pos (lt_of_le_of_ne (norm_nonneg v) (Ne.symm hne)) 4
    linarith
  exact norm_eq_zero.mp hv_norm

private lemma pnpSplitPlus_kl_grad_eq {m : ℕ} {g : Fin m → ℝ} (hg : ∀ i, 0 ≤ g i)
    {γ : ℝ} (hγ : 0 < γ) {zHat lam₁Hat : EuclideanSpace ℝ (Fin m)}
    (hz : zHat = WithLp.toLp 2 (proxKLVec γ g (zHat + lam₁Hat).ofLp)) :
    ∀ i, 0 < zHat.ofLp i → (γ⁻¹ • lam₁Hat).ofLp i = 1 - g i / zHat.ofLp i := by
  intro i hzi
  have hprox : zHat.ofLp i = proxKLScalar γ (g i) (zHat.ofLp i + lam₁Hat.ofLp i) :=
    congrFun (congrArg WithLp.ofLp hz) i
  have hquad := proxKLScalar_quad_eq hγ.le (hg i) (zHat.ofLp i + lam₁Hat.ofLp i)
  rw [← hprox] at hquad
  rw [PiLp.smul_apply, smul_eq_mul]
  field_simp [hγ.ne', hzi.ne']
  linarith

private lemma pnpSplitPlus_kl_subdifferential_mem {m : ℕ} {g : Fin m → ℝ}
    (hg : ∀ i, 0 ≤ g i) {γ : ℝ} (hγ : 0 < γ)
    {zHat lam₁Hat : EuclideanSpace ℝ (Fin m)}
    (hz : zHat = WithLp.toLp 2 (proxKLVec γ g (zHat + lam₁Hat).ofLp)) :
    (γ⁻¹ • lam₁Hat) ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m)))
      (fun z : EuclideanSpace ℝ (Fin m) ↦ klPoissonEReal g z.ofLp) zHat := by
  let φ : EuclideanSpace ℝ (Fin m) → EReal := fun z ↦ klPoissonEReal g z.ofLp
  have hz_ofLp : zHat.ofLp = proxKLVec γ g (zHat + lam₁Hat).ofLp :=
    congrArg WithLp.ofLp hz
  have hmin_vec := (isMin_proxKLVec_iff hγ hg (zHat + lam₁Hat).ofLp zHat.ofLp).mpr hz_ofLp
  have hmin : ∀ z : EuclideanSpace ℝ (Fin m),
      ((1 : ℝ) : EReal) * φ zHat +
        (((1 / (2 * γ)) * ‖(zHat + lam₁Hat) - zHat‖ ^ 2 : ℝ) : EReal) ≤
      ((1 : ℝ) : EReal) * φ z +
        (((1 / (2 * γ)) * ‖(zHat + lam₁Hat) - z‖ ^ 2 : ℝ) : EReal) := by
    intro z
    simpa only [EReal.coe_one, one_mul, φ, euclideanSpace_norm_sq_sub_eq_mon] using hmin_vec z.ofLp
  have hres := (isAdmmWStep_iff_mem_moreauYosidaResolvent 1 φ hγ (zHat + lam₁Hat) zHat).mp hmin
  have hphi_eq : (fun z ↦ ((1 : ℝ) : EReal) * φ z) = φ := by funext z; simp
  rw [hphi_eq] at hres
  have hbot : ∀ z, φ z ≠ ⊥ := fun z ↦ klPoissonEReal_ne_bot g z.ofLp
  have hconv : Convex ℝ {q : EuclideanSpace ℝ (Fin m) × ℝ | φ q.1 ≤ (q.2 : EReal)} :=
    fun p hp q hq a b ha hb hab ↦
      convex_epigraph_klPoissonEReal hg (x := (p.1.ofLp, p.2)) (y := (q.1.ofLp, q.2))
        hp hq ha hb hab
  have hdom : ∃ z₀, φ z₀ ≠ ⊤ :=
    ⟨WithLp.toLp 2 fun _ ↦ 1, by
      change klPoissonEReal g (fun _ ↦ 1) ≠ ⊤
      rw [klPoissonEReal_of_pos (fun _ ↦ zero_lt_one)]
      exact EReal.coe_ne_top _⟩
  have hmem := VariationalAnalysis.mem_subdifferential_of_mem_moreauYosidaResolvent
    (Real.toNNReal_pos.mpr hγ) hbot hconv hdom hres
  simpa [Real.coe_toNNReal γ hγ.le, add_sub_cancel_left] using hmem

private lemma pnpSplitPlus_nonnegOrthant_normalCone_mem {n : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {xHat lam₃Hat : EuclideanSpace ℝ (Fin n)}
    (hx : xHat = WithLp.toLp 2 (projNonneg (xHat + lam₃Hat).ofLp)) :
    (γ⁻¹ • lam₃Hat) ∈ VariationalAnalysis.convexNormalCone
      {z : EuclideanSpace ℝ (Fin n) | z.ofLp ∈ nonnegOrthant n} xHat := by
  rw [VariationalAnalysis.mem_convexNormalCone_iff]
  refine ⟨by rw [Set.mem_ofPred_eq, hx, WithLp.ofLp_toLp]; exact projNonneg_mem _,
    fun y hy ↦ ?_⟩
  rw [Set.mem_ofPred_eq] at hy
  rw [real_inner_smul_left]
  refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hγ.le) ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  refine Finset.sum_nonpos fun i _ ↦ ?_
  have hx_i := congrFun (congrArg WithLp.ofLp hx) i
  simp only [projNonneg_apply, WithLp.ofLp_add, Pi.add_apply] at hx_i
  simp only [WithLp.ofLp_sub, Pi.sub_apply]
  rcases le_total 0 (xHat.ofLp i + lam₃Hat.ofLp i) with hpos | hneg
  · rw [max_eq_right hpos] at hx_i
    have hlam0 : lam₃Hat.ofLp i = 0 := by linarith
    rw [hlam0, mul_zero]
  · rw [max_eq_left hneg] at hx_i
    have hx0 : xHat.ofLp i = 0 := hx_i
    have hlam_le : lam₃Hat.ofLp i ≤ 0 := by linarith
    have hy_ge : 0 ≤ y.ofLp i - xHat.ofLp i := by rw [hx0, sub_zero]; exact hy i
    exact mul_nonpos_of_nonneg_of_nonpos hy_ge hlam_le

private lemma pnpSplitPlus_resolvent_inclusion {m n : ℕ}
    (H : Matrix (Fin m) (Fin n) ℝ) {g : Fin m → ℝ}
    (b : EuclideanSpace ℝ (Fin m)) {γ : ℝ} (hγ : 0 < γ)
    {D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {xHat : EuclideanSpace ℝ (Fin n)}
    {lam₁Hat : EuclideanSpace ℝ (Fin m)} {lam₂Hat lam₃Hat : EuclideanSpace ℝ (Fin n)}
    (hfp₂ : xHat = D (xHat + lam₂Hat))
    (hmult_scaled :
      Matrix.toEuclideanLin Hᵀ (γ⁻¹ • lam₁Hat) + γ⁻¹ • lam₂Hat + γ⁻¹ • lam₃Hat = 0)
    (hsub_kl : (γ⁻¹ • lam₁Hat) ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m)))
      (fun z : EuclideanSpace ℝ (Fin m) ↦ klPoissonEReal g z.ofLp)
      (Matrix.toEuclideanLin H xHat + b))
    (hnc : (γ⁻¹ • lam₃Hat) ∈ VariationalAnalysis.convexNormalCone
      {z : EuclideanSpace ℝ (Fin n) | z.ofLp ∈ nonnegOrthant n} xHat)
    (hgrad : ∀ i, 0 < (Matrix.toEuclideanLin H xHat + b).ofLp i →
      (γ⁻¹ • lam₁Hat).ofLp i = 1 - g i / (Matrix.toEuclideanLin H xHat + b).ofLp i)
    (A : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)))
    (hA : MonotoneOperator.IsMaximalMonotone A)
    (hDA : MonotoneOperator.resolvent A γ = D) :
    (γ⁻¹ • lam₂Hat) ∈ A xHat ∧
    Matrix.toEuclideanLin Hᵀ (γ⁻¹ • lam₁Hat) + γ⁻¹ • lam₂Hat + γ⁻¹ • lam₃Hat = 0 ∧
    (0 : EuclideanSpace ℝ (Fin n)) ∈
      MonotoneOperator.opAdd
        (fun u ↦ Matrix.toEuclideanLin Hᵀ ''
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m)))
            (fun z : EuclideanSpace ℝ (Fin m) ↦ klPoissonEReal g z.ofLp)
            (Matrix.toEuclideanLin H u + b))
        (MonotoneOperator.opAdd A
          (VariationalAnalysis.convexNormalCone
            {z : EuclideanSpace ℝ (Fin n) | z.ofLp ∈ nonnegOrthant n}))
        xHat ∧
    ((∀ i, 0 < (Matrix.toEuclideanLin H xHat + b).ofLp i) →
      (0 : EuclideanSpace ℝ (Fin n)) ∈
        MonotoneOperator.opAdd
          (MonotoneOperator.ofFun fun u ↦ WithLp.toLp 2
            (Hᵀ *ᵥ (fun i ↦ 1 - g i / (Matrix.toEuclideanLin H u + b).ofLp i)))
          (MonotoneOperator.opAdd A
            (VariationalAnalysis.convexNormalCone
              {z : EuclideanSpace ℝ (Fin n) | z.ofLp ∈ nonnegOrthant n}))
          xHat) := by
  have ha_mem : (γ⁻¹ • lam₂Hat) ∈ A xHat := by
    have hx_res : xHat = MonotoneOperator.resolvent A γ (xHat + lam₂Hat) := by
      rw [hDA]; exact hfp₂
    have hm := (hA.eq_resolvent_iff_mem hγ).mp hx_res
    simpa only [add_sub_cancel_left] using hm
  refine ⟨ha_mem, hmult_scaled, ?_, fun hpos ↦ ?_⟩
  · rw [MonotoneOperator.mem_opAdd_iff]
    refine ⟨Matrix.toEuclideanLin Hᵀ (γ⁻¹ • lam₁Hat),
      ⟨γ⁻¹ • lam₁Hat, hsub_kl, rfl⟩, γ⁻¹ • lam₂Hat + γ⁻¹ • lam₃Hat,
      MonotoneOperator.mem_opAdd_iff.mpr ⟨γ⁻¹ • lam₂Hat, ha_mem, γ⁻¹ • lam₃Hat, hnc, rfl⟩, ?_⟩
    rw [← add_assoc]
    exact hmult_scaled
  · rw [MonotoneOperator.mem_opAdd_iff]
    have hgrad_vec : (fun i ↦ 1 - g i / (Matrix.toEuclideanLin H xHat + b).ofLp i) =
        (γ⁻¹ • lam₁Hat).ofLp := funext fun i ↦ (hgrad i (hpos i)).symm
    have hHt_eq : WithLp.toLp 2
        (Hᵀ *ᵥ (fun i ↦ 1 - g i / (Matrix.toEuclideanLin H xHat + b).ofLp i)) =
        Matrix.toEuclideanLin Hᵀ (γ⁻¹ • lam₁Hat) := by
      apply WithLp.ofLp_injective
      rw [WithLp.ofLp_toLp, hgrad_vec, Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
    refine ⟨WithLp.toLp 2
        (Hᵀ *ᵥ (fun i ↦ 1 - g i / (Matrix.toEuclideanLin H xHat + b).ofLp i)),
      rfl, γ⁻¹ • lam₂Hat + γ⁻¹ • lam₃Hat,
      MonotoneOperator.mem_opAdd_iff.mpr ⟨γ⁻¹ • lam₂Hat, ha_mem, γ⁻¹ • lam₃Hat, hnc, rfl⟩, ?_⟩
    rw [hHt_eq, ← add_assoc]
    exact hmult_scaled

/-- **Maximal monotone resolvent representation (`PoissPnP.tex`, lines 238 & 380–383)**:
every firmly nonexpansive denoiser $D : H \to H$ on a real Hilbert space is the resolvent
$J_{\gamma A} = (I + \gamma A)^{-1}$ of a maximal monotone operator $A : H \to 2^H$ for any
`0 < γ`. -/
theorem exists_isMaximalMonotone_resolvent_of_denoiser
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {D : H → H} (hD : IsFirmlyNonexpansive D) {γ : ℝ} (hγ : 0 < γ) :
    ∃ A : H → Set H, MonotoneOperator.IsMaximalMonotone A ∧ MonotoneOperator.resolvent A γ = D :=
  (MonotoneOperator.isFirmlyNonexpansive_iff_exists_isMaximalMonotone_resolvent hγ).mp hD

/-- **Convergence of `PnPSplit+` for arbitrary firmly nonexpansive denoisers
(`\label{prp:convpnp}`, `PoissPnP.tex`, lines 362–400)**:
for `0 < γ`, `0 ≤ g`, shift `b`, blur `H`, and **any** firmly nonexpansive denoiser `D`
admitting a fixed point `(xStar, (w₁Star, w₂Star, w₃Star), (lam₁Star, lam₂Star, lam₃Star))`,
the iterates of `IsPnpSplitPlusTraj` converge to `(xHat, (w₁Hat, w₂Hat, w₃Hat),
(lam₁Hat, lam₂Hat, lam₃Hat))` satisfying the consensus equations, fixed-point equations,
multiplier stationarity, nonnegativity, KL subdifferential and orthant normal-cone inclusions,
and the variational monotone inclusion
`0 ∈ Hᵀ ∂KL(H xHat + b, g) + A xHat + N_{≥ 0}(xHat)` for every maximal monotone operator
`A` with `resolvent A γ = D` (as well as the scaled relation when `resolvent A 1 = D`). -/
theorem pnpSplitPlus_converges_of_firmlyNonexpansive {m n : ℕ}
    (H : Matrix (Fin m) (Fin n) ℝ) {g : Fin m → ℝ} (hg : ∀ i, 0 ≤ g i)
    (b : EuclideanSpace ℝ (Fin m)) {γ : ℝ} (hγ : 0 < γ)
    {D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hD : IsFirmlyNonexpansive D)
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {w₁ : ℕ → EuclideanSpace ℝ (Fin m)}
    {w₂ w₃ : ℕ → EuclideanSpace ℝ (Fin n)}
    {lam₁ : ℕ → EuclideanSpace ℝ (Fin m)}
    {lam₂ lam₃ : ℕ → EuclideanSpace ℝ (Fin n)}
    (htraj : IsPnpSplitPlusTraj H g b γ D x w₁ w₂ w₃ lam₁ lam₂ lam₃)
    {xStar : EuclideanSpace ℝ (Fin n)}
    {w₁Star : EuclideanSpace ℝ (Fin m)}
    {w₂Star w₃Star : EuclideanSpace ℝ (Fin n)}
    {lam₁Star : EuclideanSpace ℝ (Fin m)}
    {lam₂Star lam₃Star : EuclideanSpace ℝ (Fin n)}
    (hfix_x : xStar = deblurStepX H b w₁Star lam₁Star w₂Star w₃Star lam₂Star lam₃Star)
    (hfix_w₁ : w₁Star = WithLp.toLp 2
      (proxKLVec γ g (Matrix.toEuclideanLin H xStar + b + lam₁Star).ofLp))
    (hfix_w₂ : w₂Star = D (xStar + lam₂Star))
    (hfix_w₃ : w₃Star = WithLp.toLp 2 (projNonneg (xStar + lam₃Star).ofLp))
    (hfix_lam₁ : Matrix.toEuclideanLin H xStar - w₁Star + b = 0)
    (hfix_lam₂ : xStar - w₂Star = 0)
    (hfix_lam₃ : xStar - w₃Star = 0) :
    ∃ (w₁Hat lam₁Hat : EuclideanSpace ℝ (Fin m))
      (w₂Hat w₃Hat lam₂Hat lam₃Hat : EuclideanSpace ℝ (Fin n)),
      let xHat := deblurStepX H b w₁Hat lam₁Hat w₂Hat w₃Hat lam₂Hat lam₃Hat
      Tendsto w₁ atTop (𝓝 w₁Hat) ∧
      Tendsto w₂ atTop (𝓝 w₂Hat) ∧
      Tendsto w₃ atTop (𝓝 w₃Hat) ∧
      Tendsto lam₁ atTop (𝓝 lam₁Hat) ∧
      Tendsto lam₂ atTop (𝓝 lam₂Hat) ∧
      Tendsto lam₃ atTop (𝓝 lam₃Hat) ∧
      Tendsto x atTop (𝓝 xHat) ∧
      w₁Hat = Matrix.toEuclideanLin H xHat + b ∧
      w₂Hat = xHat ∧
      w₃Hat = xHat ∧
      w₁Hat = WithLp.toLp 2
        (proxKLVec γ g (Matrix.toEuclideanLin H xHat + b + lam₁Hat).ofLp) ∧
      w₂Hat = D (xHat + lam₂Hat) ∧
      w₃Hat = WithLp.toLp 2 (projNonneg (xHat + lam₃Hat).ofLp) ∧
      Matrix.toEuclideanLin Hᵀ lam₁Hat + lam₂Hat + lam₃Hat = 0 ∧
      xHat.ofLp ∈ nonnegOrthant n ∧
      (∀ i, 0 ≤ (Matrix.toEuclideanLin H xHat + b).ofLp i) ∧
      (∀ i, 0 < g i → 0 < (Matrix.toEuclideanLin H xHat + b).ofLp i) ∧
      (∀ i, 0 < (Matrix.toEuclideanLin H xHat + b).ofLp i →
        (γ⁻¹ • lam₁Hat).ofLp i = 1 - g i / (Matrix.toEuclideanLin H xHat + b).ofLp i) ∧
      (γ⁻¹ • lam₁Hat) ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m)))
        (fun z : EuclideanSpace ℝ (Fin m) ↦ klPoissonEReal g z.ofLp)
        (Matrix.toEuclideanLin H xHat + b) ∧
      (γ⁻¹ • lam₃Hat) ∈ VariationalAnalysis.convexNormalCone
        {z : EuclideanSpace ℝ (Fin n) | z.ofLp ∈ nonnegOrthant n} xHat ∧
      (∃ A : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)),
        MonotoneOperator.IsMaximalMonotone A ∧
        MonotoneOperator.resolvent A γ = D ∧
        (γ⁻¹ • lam₂Hat) ∈ A xHat ∧
        Matrix.toEuclideanLin Hᵀ (γ⁻¹ • lam₁Hat) + γ⁻¹ • lam₂Hat + γ⁻¹ • lam₃Hat = 0 ∧
        (0 : EuclideanSpace ℝ (Fin n)) ∈
          MonotoneOperator.opAdd
            (fun u ↦ Matrix.toEuclideanLin Hᵀ ''
              TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m)))
                (fun z : EuclideanSpace ℝ (Fin m) ↦ klPoissonEReal g z.ofLp)
                (Matrix.toEuclideanLin H u + b))
            (MonotoneOperator.opAdd A
              (VariationalAnalysis.convexNormalCone
                {z : EuclideanSpace ℝ (Fin n) | z.ofLp ∈ nonnegOrthant n}))
            xHat) ∧
      (∀ A : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)),
        MonotoneOperator.IsMaximalMonotone A →
        MonotoneOperator.resolvent A γ = D →
        (γ⁻¹ • lam₂Hat) ∈ A xHat ∧
        Matrix.toEuclideanLin Hᵀ (γ⁻¹ • lam₁Hat) + γ⁻¹ • lam₂Hat + γ⁻¹ • lam₃Hat = 0 ∧
        (0 : EuclideanSpace ℝ (Fin n)) ∈
          MonotoneOperator.opAdd
            (fun u ↦ Matrix.toEuclideanLin Hᵀ ''
              TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m)))
                (fun z : EuclideanSpace ℝ (Fin m) ↦ klPoissonEReal g z.ofLp)
                (Matrix.toEuclideanLin H u + b))
            (MonotoneOperator.opAdd A
              (VariationalAnalysis.convexNormalCone
                {z : EuclideanSpace ℝ (Fin n) | z.ofLp ∈ nonnegOrthant n}))
            xHat ∧
        ((∀ i, 0 < (Matrix.toEuclideanLin H xHat + b).ofLp i) →
          (0 : EuclideanSpace ℝ (Fin n)) ∈
            MonotoneOperator.opAdd
              (MonotoneOperator.ofFun fun u ↦ WithLp.toLp 2
                (Hᵀ *ᵥ (fun i ↦ 1 - g i / (Matrix.toEuclideanLin H u + b).ofLp i)))
              (MonotoneOperator.opAdd A
                (VariationalAnalysis.convexNormalCone
                  {z : EuclideanSpace ℝ (Fin n) | z.ofLp ∈ nonnegOrthant n}))
              xHat)) ∧
      (∀ A : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)),
        MonotoneOperator.IsMaximalMonotone A →
        MonotoneOperator.resolvent A 1 = D →
        lam₂Hat ∈ A xHat ∧
        (γ⁻¹ • lam₂Hat) ∈ MonotoneOperator.opSmul γ⁻¹ A xHat ∧
        Matrix.toEuclideanLin Hᵀ (γ⁻¹ • lam₁Hat) + γ⁻¹ • lam₂Hat + γ⁻¹ • lam₃Hat = 0) := by
  set u : ℕ → SplitBlockSpace m n := fun k ↦ splitOp H (x k) + splitShift b
  set w : ℕ → SplitBlockSpace m n := fun k ↦ mkSplitBlock (w₁ k) (w₂ k) (w₃ k)
  set lam : ℕ → SplitBlockSpace m n := fun k ↦ mkSplitBlock (lam₁ k) (lam₂ k) (lam₃ k)
  set wStar : SplitBlockSpace m n := mkSplitBlock w₁Star w₂Star w₃Star
  set lamStar : SplitBlockSpace m n := mkSplitBlock lam₁Star lam₂Star lam₃Star
  have hlam : ∀ k : ℕ, lam (k + 1) = lam k + u (k + 1) - w (k + 1) := fun k ↦ by
    obtain ⟨_, _, _, _, hl1, hl2, hl3⟩ := htraj k
    dsimp only [lam, u, w]
    rw [splitOp_apply, splitShift_def, mkSplitBlock_add, mkSplitBlock_add, mkSplitBlock_sub,
      hl1, hl2, hl3]
    refine congrArg (WithLp.toLp 2) (Prod.ext ?_ (congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_))) <;>
      abel_nf
  have hu_step : ∀ k : ℕ,
      x (k + 1) = deblurStepX H b (splitBlock1 (w k - lam k)) 0
        (splitBlock2 (w k - lam k)) (splitBlock3 (w k - lam k)) 0 0 := fun k ↦ by
    dsimp only [w, lam]
    rw [mkSplitBlock_sub, splitBlock1_mkSplitBlock, splitBlock2_mkSplitBlock,
      splitBlock3_mkSplitBlock, deblurStepX_zero_lam, ← (htraj k).1]
  have hxStar_step :
      xStar = deblurStepX H b (splitBlock1 (wStar - lamStar)) 0
        (splitBlock2 (wStar - lamStar)) (splitBlock3 (wStar - lamStar)) 0 0 := by
    dsimp only [wStar, lamStar]
    rw [mkSplitBlock_sub, splitBlock1_mkSplitBlock, splitBlock2_mkSplitBlock,
      splitBlock3_mkSplitBlock, deblurStepX_zero_lam, ← hfix_x]
  have huStar_eq : splitOp H xStar + splitShift b = wStar := by
    dsimp only [wStar]; rw [splitOp_apply, splitShift_def, mkSplitBlock_add]
    refine congrArg (WithLp.toLp 2) (Prod.ext ?_ (congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_)))
    · calc Matrix.toEuclideanLin H xStar + b =
          w₁Star + (Matrix.toEuclideanLin H xStar - w₁Star + b) := by abel
        _ = w₁Star := by rw [hfix_lam₁, add_zero]
    · calc xStar + 0 = w₂Star + (xStar - w₂Star) := by abel
        _ = w₂Star := by rw [hfix_lam₂, add_zero]
    · calc xStar + 0 = w₃Star + (xStar - w₃Star) := by abel
        _ = w₃Star := by rw [hfix_lam₃, add_zero]
  set T : SplitBlockSpace m n → SplitBlockSpace m n := fun y ↦
    mkSplitBlock (WithLp.toLp 2 (proxKLVec γ g (splitBlock1 y).ofLp))
      (D (splitBlock2 y)) (WithLp.toLp 2 (projNonneg (splitBlock3 y).ofLp))
  have hT_fne : ∀ y₁ y₂ : SplitBlockSpace m n, ‖T y₁ - T y₂‖ ^ 2 ≤ ⟪y₁ - y₂, T y₁ - T y₂⟫_ℝ := by
    intro y₁ y₂; dsimp only [T]; rw [mkSplitBlock_sub]
    conv_rhs => rw [← mkSplitBlock_eta y₁, ← mkSplitBlock_eta y₂, mkSplitBlock_sub]
    rw [norm_sq_mkSplitBlock, inner_mkSplitBlock]
    simp only [splitBlock1_mkSplitBlock, splitBlock2_mkSplitBlock, splitBlock3_mkSplitBlock]
    have h1 := proxKLVec_firmlyNonexpansive hg hγ (splitBlock1 y₁) (splitBlock1 y₂)
    have h2 : ‖D (splitBlock2 y₁) - D (splitBlock2 y₂)‖ ^ 2 ≤
        ⟪splitBlock2 y₁ - splitBlock2 y₂, D (splitBlock2 y₁) - D (splitBlock2 y₂)⟫_ℝ := by
      have hc := (isFirmlyNonexpansive_iff_isCocoercive_one.mp hD)
        (splitBlock2 y₁) (splitBlock2 y₂)
      rwa [one_mul, real_inner_comm] at hc
    have h3 := projNonneg_firmlyNonexpansive (splitBlock3 y₁) (splitBlock3 y₂)
    linarith
  have hw_eq_T : ∀ k : ℕ, w (k + 1) = T (u (k + 1) + lam k) := fun k ↦ by
    obtain ⟨_, hw1, hw2, hw3, _, _, _⟩ := htraj k
    dsimp only [T, w, u, lam]
    simp only [splitOp_apply, splitShift_def, mkSplitBlock_add,
      splitBlock1_mkSplitBlock, splitBlock2_mkSplitBlock, splitBlock3_mkSplitBlock,
      add_zero, hw1, hw2, hw3]
  have hwStar_eq_T : wStar = T (wStar + lamStar) := by
    have h1 : w₁Star + lam₁Star = Matrix.toEuclideanLin H xStar + b + lam₁Star := by
      calc w₁Star + lam₁Star = (Matrix.toEuclideanLin H xStar + b + lam₁Star) -
          (Matrix.toEuclideanLin H xStar - w₁Star + b) := by abel
        _ = _ := by rw [hfix_lam₁, sub_zero]
    have h2 : w₂Star + lam₂Star = xStar + lam₂Star := by
      calc w₂Star + lam₂Star = (xStar + lam₂Star) - (xStar - w₂Star) := by abel
        _ = _ := by rw [hfix_lam₂, sub_zero]
    have h3 : w₃Star + lam₃Star = xStar + lam₃Star := by
      calc w₃Star + lam₃Star = (xStar + lam₃Star) - (xStar - w₃Star) := by abel
        _ = _ := by rw [hfix_lam₃, sub_zero]
    dsimp only [T, wStar, lamStar]
    rw [mkSplitBlock_add, splitBlock1_mkSplitBlock, splitBlock2_mkSplitBlock,
      splitBlock3_mkSplitBlock, h1, h2, h3, ← hfix_w₁, ← hfix_w₂, ← hfix_w₃]
  obtain ⟨wHat, lamHat, hw_lim, hlam_lim, hu_lim, _, _⟩ :=
    douglasRachford_pair_converges (wStar := wStar) (lamStar := lamStar) hlam
      (fun j k ↦ deblurStepX_firmlyNonexpansive_image H b (w k - lam k) (w j - lam j)
        (hu_step k) (hu_step j))
      (fun j k ↦ by rw [hw_eq_T k, hw_eq_T j]; exact hT_fne _ _)
      (fun k ↦ by
        have h := deblurStepX_firmlyNonexpansive_image H b (w k - lam k) (wStar - lamStar)
          (hu_step k) hxStar_step
        rwa [huStar_eq] at h)
      (fun k ↦ by
        have h := hT_fne (u (k + 1) + lam k) (wStar + lamStar)
        rwa [← hw_eq_T k, ← hwStar_eq_T] at h)
  set w₁Hat := splitBlock1 wHat
  set w₂Hat := splitBlock2 wHat
  set w₃Hat := splitBlock3 wHat
  set lam₁Hat := splitBlock1 lamHat
  set lam₂Hat := splitBlock2 lamHat
  set lam₃Hat := splitBlock3 lamHat
  set xHat := deblurStepX H b w₁Hat lam₁Hat w₂Hat w₃Hat lam₂Hat lam₃Hat
  have hx_succ_lim : Tendsto (fun k ↦ x (k + 1)) atTop (𝓝 xHat) :=
    (((continuous_deblurStepX H b).tendsto (wHat, lamHat)).comp
      (hw_lim.prodMk_nhds hlam_lim)).congr fun k ↦ (htraj k).1.symm
  have hx_lim : Tendsto x atTop (𝓝 xHat) := (tendsto_add_atTop_iff_nat 1).mp hx_succ_lim
  obtain ⟨hw1, hw2, hw3⟩ := tendsto_splitBlocks_of_tendsto hw_lim
  obtain ⟨hl1, hl2, hl3⟩ := tendsto_splitBlocks_of_tendsto hlam_lim
  have hu_eq_wHat : splitOp H xHat + splitShift b = wHat := by
    have hlim' : Tendsto (fun k ↦ u (k + 1)) atTop (𝓝 (splitOp H xHat + splitShift b)) :=
      (((splitOp H).continuous.tendsto xHat).comp hx_succ_lim).add tendsto_const_nhds
    exact tendsto_nhds_unique hlim' hu_lim
  have hcon₁ : w₁Hat = Matrix.toEuclideanLin H xHat + b := by
    simpa [w₁Hat, splitOp_apply, splitShift_def, mkSplitBlock_add] using
      (congrArg splitBlock1 hu_eq_wHat).symm
  have hcon₂ : w₂Hat = xHat := by
    simpa [w₂Hat, splitOp_apply, splitShift_def, mkSplitBlock_add] using
      (congrArg splitBlock2 hu_eq_wHat).symm
  have hcon₃ : w₃Hat = xHat := by
    simpa [w₃Hat, splitOp_apply, splitShift_def, mkSplitBlock_add] using
      (congrArg splitBlock3 hu_eq_wHat).symm
  have hwHat_T : wHat = T (wHat + lamHat) := by
    have hT_cont : Continuous T := (lipschitzWith_one_of_sq_le_inner hT_fne).continuous
    have hw_succ_lim : Tendsto (fun k ↦ w (k + 1)) atTop (𝓝 wHat) :=
      (tendsto_add_atTop_iff_nat 1).mpr hw_lim
    have hT_lim : Tendsto (fun k ↦ T (u (k + 1) + lam k)) atTop (𝓝 (T (wHat + lamHat))) :=
      (hT_cont.tendsto (wHat + lamHat)).comp (hu_lim.add hlam_lim)
    exact tendsto_nhds_unique hw_succ_lim (hT_lim.congr fun k ↦ (hw_eq_T k).symm)
  have hwHat_T' : mkSplitBlock w₁Hat w₂Hat w₃Hat =
      T (mkSplitBlock (w₁Hat + lam₁Hat) (w₂Hat + lam₂Hat) (w₃Hat + lam₃Hat)) := by
    calc mkSplitBlock w₁Hat w₂Hat w₃Hat = wHat := mkSplitBlock_eta wHat
      _ = T (wHat + lamHat) := hwHat_T
      _ = T (mkSplitBlock w₁Hat w₂Hat w₃Hat + mkSplitBlock lam₁Hat lam₂Hat lam₃Hat) := by
        rw [mkSplitBlock_eta, mkSplitBlock_eta]
      _ = T (mkSplitBlock (w₁Hat + lam₁Hat) (w₂Hat + lam₂Hat) (w₃Hat + lam₃Hat)) := by
        rw [mkSplitBlock_add]
  have hfp₁ : w₁Hat = WithLp.toLp 2
      (proxKLVec γ g (Matrix.toEuclideanLin H xHat + b + lam₁Hat).ofLp) := by
    have h1 := congrArg splitBlock1 hwHat_T'
    simpa [T, ← hcon₁] using h1
  have hfp₂ : w₂Hat = D (xHat + lam₂Hat) := by
    have h2 := congrArg splitBlock2 hwHat_T'
    simpa [T, ← hcon₂] using h2
  have hfp₃ : w₃Hat = WithLp.toLp 2 (projNonneg (xHat + lam₃Hat).ofLp) := by
    have h3 := congrArg splitBlock3 hwHat_T'
    simpa [T, ← hcon₃] using h3
  have hmult : Matrix.toEuclideanLin Hᵀ lam₁Hat + lam₂Hat + lam₃Hat = 0 :=
    pnpSplitPlus_multiplier_sum_eq_zero H b rfl hcon₁ hcon₂ hcon₃
  have hmult_scaled :
      Matrix.toEuclideanLin Hᵀ (γ⁻¹ • lam₁Hat) + γ⁻¹ • lam₂Hat + γ⁻¹ • lam₃Hat = 0 := by
    calc Matrix.toEuclideanLin Hᵀ (γ⁻¹ • lam₁Hat) + γ⁻¹ • lam₂Hat + γ⁻¹ • lam₃Hat
        = γ⁻¹ • (Matrix.toEuclideanLin Hᵀ lam₁Hat + lam₂Hat + lam₃Hat) := by
          rw [map_smul, smul_add, smul_add]
      _ = 0 := by rw [hmult, smul_zero]
  have hx_proj : xHat = WithLp.toLp 2 (projNonneg (xHat + lam₃Hat).ofLp) := hcon₃.symm.trans hfp₃
  have hx_nn : xHat.ofLp ∈ nonnegOrthant n := by
    rw [hx_proj, WithLp.ofLp_toLp]; exact projNonneg_mem _
  have hz_prox : Matrix.toEuclideanLin H xHat + b = WithLp.toLp 2
      (proxKLVec γ g (Matrix.toEuclideanLin H xHat + b + lam₁Hat).ofLp) := hcon₁.symm.trans hfp₁
  have hz_nn : ∀ i, 0 ≤ (Matrix.toEuclideanLin H xHat + b).ofLp i := fun i ↦ by
    have hi : (Matrix.toEuclideanLin H xHat + b).ofLp i =
        proxKLScalar γ (g i) ((Matrix.toEuclideanLin H xHat + b + lam₁Hat).ofLp i) :=
      congrFun (congrArg WithLp.ofLp hz_prox) i
    rw [hi]
    exact proxKLScalar_nonneg hγ.le (hg i) _
  have hz_pos : ∀ i, 0 < g i → 0 < (Matrix.toEuclideanLin H xHat + b).ofLp i := fun i hgi ↦ by
    have hi : (Matrix.toEuclideanLin H xHat + b).ofLp i =
        proxKLScalar γ (g i) ((Matrix.toEuclideanLin H xHat + b + lam₁Hat).ofLp i) :=
      congrFun (congrArg WithLp.ofLp hz_prox) i
    rw [hi]
    exact proxKLScalar_pos hγ hgi _
  have hgrad : ∀ i, 0 < (Matrix.toEuclideanLin H xHat + b).ofLp i →
      (γ⁻¹ • lam₁Hat).ofLp i = 1 - g i / (Matrix.toEuclideanLin H xHat + b).ofLp i :=
    pnpSplitPlus_kl_grad_eq hg hγ hz_prox
  have hsub_kl : (γ⁻¹ • lam₁Hat) ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m)))
      (fun z : EuclideanSpace ℝ (Fin m) ↦ klPoissonEReal g z.ofLp)
      (Matrix.toEuclideanLin H xHat + b) :=
    pnpSplitPlus_kl_subdifferential_mem hg hγ hz_prox
  have hnc : (γ⁻¹ • lam₃Hat) ∈ VariationalAnalysis.convexNormalCone
      {z : EuclideanSpace ℝ (Fin n) | z.ofLp ∈ nonnegOrthant n} xHat :=
    pnpSplitPlus_nonnegOrthant_normalCone_mem hγ hx_proj
  have hfor_A : ∀ A : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)),
      MonotoneOperator.IsMaximalMonotone A →
      MonotoneOperator.resolvent A γ = D →
      (γ⁻¹ • lam₂Hat) ∈ A xHat ∧
      Matrix.toEuclideanLin Hᵀ (γ⁻¹ • lam₁Hat) + γ⁻¹ • lam₂Hat + γ⁻¹ • lam₃Hat = 0 ∧
      (0 : EuclideanSpace ℝ (Fin n)) ∈
        MonotoneOperator.opAdd
          (fun u ↦ Matrix.toEuclideanLin Hᵀ ''
            TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m)))
              (fun z : EuclideanSpace ℝ (Fin m) ↦ klPoissonEReal g z.ofLp)
              (Matrix.toEuclideanLin H u + b))
          (MonotoneOperator.opAdd A
            (VariationalAnalysis.convexNormalCone
              {z : EuclideanSpace ℝ (Fin n) | z.ofLp ∈ nonnegOrthant n}))
          xHat ∧
      ((∀ i, 0 < (Matrix.toEuclideanLin H xHat + b).ofLp i) →
        (0 : EuclideanSpace ℝ (Fin n)) ∈
          MonotoneOperator.opAdd
            (MonotoneOperator.ofFun fun u ↦ WithLp.toLp 2
              (Hᵀ *ᵥ (fun i ↦ 1 - g i / (Matrix.toEuclideanLin H u + b).ofLp i)))
            (MonotoneOperator.opAdd A
              (VariationalAnalysis.convexNormalCone
                {z : EuclideanSpace ℝ (Fin n) | z.ofLp ∈ nonnegOrthant n}))
            xHat) := fun A hA hDA ↦
    pnpSplitPlus_resolvent_inclusion H b hγ (hcon₂.symm.trans hfp₂) hmult_scaled
      hsub_kl hnc hgrad A hA hDA
  have hex_A : ∃ A : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)),
      MonotoneOperator.IsMaximalMonotone A ∧
      MonotoneOperator.resolvent A γ = D ∧
      (γ⁻¹ • lam₂Hat) ∈ A xHat ∧
      Matrix.toEuclideanLin Hᵀ (γ⁻¹ • lam₁Hat) + γ⁻¹ • lam₂Hat + γ⁻¹ • lam₃Hat = 0 ∧
      (0 : EuclideanSpace ℝ (Fin n)) ∈
        MonotoneOperator.opAdd
          (fun u ↦ Matrix.toEuclideanLin Hᵀ ''
            TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m)))
              (fun z : EuclideanSpace ℝ (Fin m) ↦ klPoissonEReal g z.ofLp)
              (Matrix.toEuclideanLin H u + b))
          (MonotoneOperator.opAdd A
            (VariationalAnalysis.convexNormalCone
              {z : EuclideanSpace ℝ (Fin n) | z.ofLp ∈ nonnegOrthant n}))
          xHat := by
    obtain ⟨A, hA, hDA⟩ := exists_isMaximalMonotone_resolvent_of_denoiser hD hγ
    obtain ⟨ha_mem, hm_eq, hincl, _⟩ := hfor_A A hA hDA
    exact ⟨A, hA, hDA, ha_mem, hm_eq, hincl⟩
  have hfor_A1 : ∀ A : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)),
      MonotoneOperator.IsMaximalMonotone A →
      MonotoneOperator.resolvent A 1 = D →
      lam₂Hat ∈ A xHat ∧
      (γ⁻¹ • lam₂Hat) ∈ MonotoneOperator.opSmul γ⁻¹ A xHat ∧
      Matrix.toEuclideanLin Hᵀ (γ⁻¹ • lam₁Hat) + γ⁻¹ • lam₂Hat + γ⁻¹ • lam₃Hat = 0 := by
    intro A hA hDA1
    have hx_res1 : xHat = MonotoneOperator.resolvent A 1 (xHat + lam₂Hat) := by
      rw [hDA1]; exact hcon₂.symm.trans hfp₂
    have hm1 : lam₂Hat ∈ A xHat := by
      have hm := (hA.eq_resolvent_iff_mem zero_lt_one).mp hx_res1
      simpa only [inv_one, one_smul, add_sub_cancel_left] using hm
    exact ⟨hm1, ⟨lam₂Hat, hm1, rfl⟩, hmult_scaled⟩
  exact ⟨w₁Hat, lam₁Hat, w₂Hat, w₃Hat, lam₂Hat, lam₃Hat,
    hw1, hw2, hw3, hl1, hl2, hl3, hx_lim,
    hcon₁, hcon₂, hcon₃, hfp₁, hfp₂, hfp₃, hmult, hx_nn, hz_nn, hz_pos, hgrad,
    hsub_kl, hnc, hex_A, hfor_A, hfor_A1⟩

/-- **Convergence of `PnPSplit+` for a denoiser given explicitly as the resolvent $J_{\gamma A}$
(`\label{prp:convpnp}`, `PoissPnP.tex`, lines 362–400)**:
given a maximal monotone operator `A` with `MonotoneOperator.resolvent A γ = D` (`0 < γ`),
the iterates of `IsPnpSplitPlusTraj` converge to a limit `(xHat, (w₁Hat, w₂Hat, w₃Hat),
(lam₁Hat, lam₂Hat, lam₃Hat))` satisfying the consensus and fixed-point equations,
`(γ⁻¹ • lam₂Hat) ∈ A xHat`, and the monotone inclusion
`0 ∈ Hᵀ ∂KL(H xHat + b, g) + A xHat + N_{≥ 0}(xHat)`. -/
theorem pnpSplitPlus_converges_of_resolvent {m n : ℕ}
    (H : Matrix (Fin m) (Fin n) ℝ) {g : Fin m → ℝ} (hg : ∀ i, 0 ≤ g i)
    (b : EuclideanSpace ℝ (Fin m)) {γ : ℝ} (hγ : 0 < γ)
    (A : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)))
    (hA : MonotoneOperator.IsMaximalMonotone A)
    {D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hDA : MonotoneOperator.resolvent A γ = D)
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {w₁ : ℕ → EuclideanSpace ℝ (Fin m)}
    {w₂ w₃ : ℕ → EuclideanSpace ℝ (Fin n)}
    {lam₁ : ℕ → EuclideanSpace ℝ (Fin m)}
    {lam₂ lam₃ : ℕ → EuclideanSpace ℝ (Fin n)}
    (htraj : IsPnpSplitPlusTraj H g b γ D x w₁ w₂ w₃ lam₁ lam₂ lam₃)
    {xStar : EuclideanSpace ℝ (Fin n)}
    {w₁Star : EuclideanSpace ℝ (Fin m)}
    {w₂Star w₃Star : EuclideanSpace ℝ (Fin n)}
    {lam₁Star : EuclideanSpace ℝ (Fin m)}
    {lam₂Star lam₃Star : EuclideanSpace ℝ (Fin n)}
    (hfix_x : xStar = deblurStepX H b w₁Star lam₁Star w₂Star w₃Star lam₂Star lam₃Star)
    (hfix_w₁ : w₁Star = WithLp.toLp 2
      (proxKLVec γ g (Matrix.toEuclideanLin H xStar + b + lam₁Star).ofLp))
    (hfix_w₂ : w₂Star = D (xStar + lam₂Star))
    (hfix_w₃ : w₃Star = WithLp.toLp 2 (projNonneg (xStar + lam₃Star).ofLp))
    (hfix_lam₁ : Matrix.toEuclideanLin H xStar - w₁Star + b = 0)
    (hfix_lam₂ : xStar - w₂Star = 0)
    (hfix_lam₃ : xStar - w₃Star = 0) :
    ∃ (w₁Hat lam₁Hat : EuclideanSpace ℝ (Fin m))
      (w₂Hat w₃Hat lam₂Hat lam₃Hat : EuclideanSpace ℝ (Fin n)),
      let xHat := deblurStepX H b w₁Hat lam₁Hat w₂Hat w₃Hat lam₂Hat lam₃Hat
      Tendsto w₁ atTop (𝓝 w₁Hat) ∧ Tendsto w₂ atTop (𝓝 w₂Hat) ∧
      Tendsto w₃ atTop (𝓝 w₃Hat) ∧ Tendsto lam₁ atTop (𝓝 lam₁Hat) ∧
      Tendsto lam₂ atTop (𝓝 lam₂Hat) ∧ Tendsto lam₃ atTop (𝓝 lam₃Hat) ∧
      Tendsto x atTop (𝓝 xHat) ∧
      w₁Hat = Matrix.toEuclideanLin H xHat + b ∧ w₂Hat = xHat ∧ w₃Hat = xHat ∧
      w₁Hat = WithLp.toLp 2
        (proxKLVec γ g (Matrix.toEuclideanLin H xHat + b + lam₁Hat).ofLp) ∧
      w₂Hat = D (xHat + lam₂Hat) ∧
      w₃Hat = WithLp.toLp 2 (projNonneg (xHat + lam₃Hat).ofLp) ∧
      Matrix.toEuclideanLin Hᵀ lam₁Hat + lam₂Hat + lam₃Hat = 0 ∧
      xHat.ofLp ∈ nonnegOrthant n ∧
      (∀ i, 0 ≤ (Matrix.toEuclideanLin H xHat + b).ofLp i) ∧
      (∀ i, 0 < g i → 0 < (Matrix.toEuclideanLin H xHat + b).ofLp i) ∧
      (∀ i, 0 < (Matrix.toEuclideanLin H xHat + b).ofLp i →
        (γ⁻¹ • lam₁Hat).ofLp i = 1 - g i / (Matrix.toEuclideanLin H xHat + b).ofLp i) ∧
      (γ⁻¹ • lam₁Hat) ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m)))
        (fun z : EuclideanSpace ℝ (Fin m) ↦ klPoissonEReal g z.ofLp)
        (Matrix.toEuclideanLin H xHat + b) ∧
      (γ⁻¹ • lam₃Hat) ∈ VariationalAnalysis.convexNormalCone
        {z : EuclideanSpace ℝ (Fin n) | z.ofLp ∈ nonnegOrthant n} xHat ∧
      (γ⁻¹ • lam₂Hat) ∈ A xHat ∧
      Matrix.toEuclideanLin Hᵀ (γ⁻¹ • lam₁Hat) + γ⁻¹ • lam₂Hat + γ⁻¹ • lam₃Hat = 0 ∧
      (0 : EuclideanSpace ℝ (Fin n)) ∈
        MonotoneOperator.opAdd
          (fun u ↦ Matrix.toEuclideanLin Hᵀ ''
            TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin m)))
              (fun z : EuclideanSpace ℝ (Fin m) ↦ klPoissonEReal g z.ofLp)
              (Matrix.toEuclideanLin H u + b))
          (MonotoneOperator.opAdd A
            (VariationalAnalysis.convexNormalCone
              {z : EuclideanSpace ℝ (Fin n) | z.ofLp ∈ nonnegOrthant n}))
          xHat ∧
      ((∀ i, 0 < (Matrix.toEuclideanLin H xHat + b).ofLp i) →
        (0 : EuclideanSpace ℝ (Fin n)) ∈
          MonotoneOperator.opAdd
            (MonotoneOperator.ofFun fun u ↦ WithLp.toLp 2
              (Hᵀ *ᵥ (fun i ↦ 1 - g i / (Matrix.toEuclideanLin H u + b).ofLp i)))
            (MonotoneOperator.opAdd A
              (VariationalAnalysis.convexNormalCone
                {z : EuclideanSpace ℝ (Fin n) | z.ofLp ∈ nonnegOrthant n}))
            xHat) := by
  have hD : IsFirmlyNonexpansive D := hDA ▸ hA.isFirmlyNonexpansive_resolvent hγ
  obtain ⟨w₁Hat, lam₁Hat, w₂Hat, w₃Hat, lam₂Hat, lam₃Hat,
      hw₁, hw₂, hw₃, hlam₁, hlam₂, hlam₃, hx,
      hcon₁, hcon₂, hcon₃, hfp₁, hfp₂, hfp₃, hmult, hx_nn, hz_nn, hz_pos, hgrad,
      hsub_kl, hnc, -, hfor_A, -⟩ :=
    pnpSplitPlus_converges_of_firmlyNonexpansive H hg b hγ hD
      htraj hfix_x hfix_w₁ hfix_w₂ hfix_w₃ hfix_lam₁ hfix_lam₂ hfix_lam₃
  obtain ⟨ha, hmult_s, hincl, hincl_pos⟩ := hfor_A A hA hDA
  exact ⟨w₁Hat, lam₁Hat, w₂Hat, w₃Hat, lam₂Hat, lam₃Hat,
    hw₁, hw₂, hw₃, hlam₁, hlam₂, hlam₃, hx,
    hcon₁, hcon₂, hcon₃, hfp₁, hfp₂, hfp₃, hmult, hx_nn, hz_nn, hz_pos, hgrad,
    hsub_kl, hnc, ha, hmult_s, hincl, hincl_pos⟩

end PnpSplitPlusMonotone

end Papers.arxiv_2507_19378
