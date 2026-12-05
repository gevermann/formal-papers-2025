module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jyoti, Lalit Kumar Vashisht, "On
   perturbation of Hilbert-Schmidt frames", arXiv:2511.12019 (v1),
   https://arxiv.org/abs/2511.12019v1, DOI: https://doi.org/10.1007/s40840-026-02104-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12019.Defs

/-!
# Weaving of Parseval Hilbert–Schmidt Frames

Formalization of Subsection 3.3 of *On perturbation of Hilbert-Schmidt frames* by Jyoti and
Lalit Kumar Vashisht (`arXiv:2511.12019v1`, `JyotiVashisht.tex`),
covering the weaving theorem for Parseval Hilbert–Schmidt frames under a real-part inner-product
correlation lower bound and the concrete diagonal rank-one perturbation example on `ℓ²(ℕ+, 𝕜)`.
All results are proved under standard Lean axioms.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2511_12019`:

- `summable_inner_of_isGBesselWithBound`: unconditional summability of `⟪F i x, G i x⟫_𝕜` for
  any two g-Bessel Hilbert–Schmidt operator families.
- `isGFrameWithBounds_hsWeaving_of_isParsevalGFrame`: Theorem `\label{th5}`, establishing frame
  bounds `1 - 2 * √(2 * δ)` and `1 + 2 * √(2 * δ)` for every weaving of two Parseval
  Hilbert–Schmidt frames satisfying `(1 - δ) * ‖x‖ ^ 2 ≤ RCLike.re (∑' i, ⟪F i x, G i x⟫_𝕜)`
  with `0 < δ < 1 / 8`.
- `diagRankOneFrame`, `diagRankOneFrame_def`, `diagRankOneFrame_apply`,
  `isParsevalGFrame_diagRankOneFrame`: the diagonal rank-one Parseval Hilbert–Schmidt frame on
  `ℓ²(ℕ+, 𝕜)` from Example `\label{th5exa}`.
- `perturbedDiagRankOneFrame`, `perturbedDiagRankOneFrame_def`,
  `perturbedDiagRankOneFrame_apply`, `isParsevalGFrame_perturbedDiagRankOneFrame`: the perturbed
  diagonal rank-one Parseval Hilbert–Schmidt frame on `ℓ²(ℕ+, 𝕜)` from Example `\label{th5exa}`.
- `re_tsum_inner_perturbedDiagRankOneFrame_diagRankOneFrame`: exact correlation identity
  `RCLike.re (∑' i, ⟪F i x, G i x⟫_𝕜) = 199 / 200 * ‖x‖ ^ 2` for Example `\label{th5exa}`.
- `isGFrameWithBounds_hsWeaving_perturbedDiagRankOneFrame`: Example `\label{th5exa}`, showing
  that every weaving of the two Parseval frames is a `(4 / 5, 6 / 5)`-g-frame.
- `exists_nonvacuous_hsWeaving_perturbedDiagRankOneFrame`: non-vacuity and non-degeneracy
  witness exhibiting an infinite coinfinite subset `σ : Set ℕ+` whose weaving is strictly
  distinct from both constituent Parseval frames and satisfies the `(4 / 5, 6 / 5)` frame bounds.

## Source correspondence

From `JyotiVashisht.tex` (`arXiv:2511.12019v1`):

- Subsection 3.3, `\label{th5}`: `summable_inner_of_isGBesselWithBound`,
  `isGFrameWithBounds_hsWeaving_of_isParsevalGFrame`.
- Subsection 3.3, `\label{th5exa}`: `diagRankOneFrame`, `isParsevalGFrame_diagRankOneFrame`,
  `perturbedDiagRankOneFrame`, `isParsevalGFrame_perturbedDiagRankOneFrame`,
  `re_tsum_inner_perturbedDiagRankOneFrame_diagRankOneFrame`,
  `isGFrameWithBounds_hsWeaving_perturbedDiagRankOneFrame`,
  `exists_nonvacuous_hsWeaving_perturbedDiagRankOneFrame`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_12019

open ContinuousLinearMap Filter InnerProductSpace Set
open scoped InnerProductSpace lp

private lemma tsum_subtype_mul_norm_le {𝕜 H E ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {σ : Set ι} {a : σ → ℝ} (ha : Summable fun i ↦ (a i) ^ 2) {M : ℝ} (hM : 0 ≤ M)
    (ha_le : Real.sqrt (∑' i, (a i) ^ 2) ≤ M)
    {F : ι → H →L[𝕜] E} {B : ℝ} (hF : IsGBesselWithBound F B) (x : H) :
    (∑' i : σ, a i * ‖F i.1 x‖) ≤ M * (Real.sqrt B * ‖x‖) := by
  have hF_σ : Summable fun i : σ ↦ ‖F i.1 x‖ ^ 2 := summable_norm_sq_subtype σ (hF.summable x)
  have hle : (∑' i : σ, ‖F i.1 x‖ ^ 2) ≤ B * ‖x‖ ^ 2 :=
    (tsum_subtype_norm_sq_le σ (hF.summable x)).trans (hF.tsum_le x)
  have hsqrt : Real.sqrt (∑' i : σ, ‖F i.1 x‖ ^ 2) ≤ Real.sqrt B * ‖x‖ := by
    calc Real.sqrt (∑' i : σ, ‖F i.1 x‖ ^ 2)
        ≤ Real.sqrt (B * ‖x‖ ^ 2) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt B * Real.sqrt (‖x‖ ^ 2) := Real.sqrt_mul hF.nonneg _
      _ = Real.sqrt B * ‖x‖ := by rw [Real.sqrt_sq (norm_nonneg x)]
  exact (tsum_mul_le_sqrt_mul_sqrt ha hF_σ).trans
    (mul_le_mul ha_le hsqrt (Real.sqrt_nonneg _) hM)

/-! ### Weaving of Parseval Hilbert–Schmidt frames -/

section ParsevalWeaving

variable {𝕜 H K ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

/-- For two g-Bessel families `F` and `G`, the Hilbert–Schmidt inner products `⟪F i x, G i x⟫_𝕜`
are unconditionally summable for every `x : H`. -/
theorem summable_inner_of_isGBesselWithBound
    {F G : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K} {B_F B_G : ℝ}
    (hF : IsGBesselWithBound F B_F) (hG : IsGBesselWithBound G B_G) (x : H) :
    Summable fun i ↦ ⟪F i x, G i x⟫_𝕜 := by
  refine Summable.of_norm_bounded (((hF.summable x).add (hG.summable x)).div_const 2) fun i ↦ ?_
  refine (norm_inner_le_norm (F i x) (G i x)).trans ?_
  nlinarith [sq_nonneg (‖F i x‖ - ‖G i x‖)]

/-- If `G` and `F` are Parseval g-frames satisfying
`(1 - δ) * ‖x‖ ^ 2 ≤ RCLike.re (∑' i, ⟪F i x, G i x⟫_𝕜)` for all `x : H` with `0 < δ < 1 / 8`,
then every weaving `hsWeaving F G σ` is a g-frame with bounds `1 - 2 * √(2 * δ)` and
`1 + 2 * √(2 * δ)`. -/
theorem isGFrameWithBounds_hsWeaving_of_isParsevalGFrame
    {F G : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K}
    (hG : IsParsevalGFrame G) (hF : IsParsevalGFrame F)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 8)
    (hinner : ∀ x : H, (1 - δ) * ‖x‖ ^ 2 ≤ RCLike.re (∑' i, ⟪F i x, G i x⟫_𝕜))
    (σ : Set ι) :
    IsGFrameWithBounds (hsWeaving F G σ)
      (1 - 2 * Real.sqrt (2 * δ)) (1 + 2 * Real.sqrt (2 * δ)) := by
  have hsqrt_lt : Real.sqrt (2 * δ) < 1 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have hlow_pos : 0 < 1 - 2 * Real.sqrt (2 * δ) := by linarith
  have hlow_le : 1 - 2 * Real.sqrt (2 * δ) ≤ 1 + 2 * Real.sqrt (2 * δ) := by
    linarith [Real.sqrt_nonneg (2 * δ)]
  have hF' : IsGFrameWithBounds F 1 1 := isParsevalGFrame_iff.mp hF
  have hG' : IsGFrameWithBounds G 1 1 := isParsevalGFrame_iff.mp hG
  refine isGFrameWithBounds_iff.mpr ⟨hlow_pos, hlow_le, fun x ↦ ?_⟩
  have hW_sum : Summable fun i ↦ ‖hsWeaving F G σ i x‖ ^ 2 :=
    summable_hsWeaving_of_summable σ (hF'.summable x) (hG'.summable x)
  have hdiff_abs : |∑' i, ‖hsWeaving F G σ i x‖ ^ 2 - ‖x‖ ^ 2| ≤
      2 * Real.sqrt (2 * δ) * ‖x‖ ^ 2 := by
    have habs := abs_tsum_hsWeaving_sub_le σ (hF'.summable x) (hG'.summable x)
    rw [hG.tsum_eq x] at habs
    have hdiff_sum : Summable fun i ↦ ‖(F i - G i) x‖ ^ 2 := by
      refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ ?_)
        (((hF'.summable x).mul_left 2).add ((hG'.summable x).mul_left 2))
      simpa [sub_apply, sub_eq_add_neg, norm_neg] using norm_add_sq_le_two_mul (F i x) (-G i x)
    have hdiff_σ : Summable fun i : σ ↦ ‖(F i.1 - G i.1) x‖ ^ 2 :=
      hdiff_sum.comp_injective Subtype.coe_injective
    have hF_σ := summable_norm_sq_subtype σ (hF'.summable x)
    have hG_σ := summable_norm_sq_subtype σ (hG'.summable x)
    have hmul_F := summable_mul_of_summable_sq hdiff_σ hF_σ
    have hmul_G := summable_mul_of_summable_sq hdiff_σ hG_σ
    have hsplit : ∑' i : σ, ‖(F i.1 - G i.1) x‖ * (‖F i.1 x‖ + ‖G i.1 x‖) =
        (∑' i : σ, ‖(F i.1 - G i.1) x‖ * ‖F i.1 x‖) +
          ∑' i : σ, ‖(F i.1 - G i.1) x‖ * ‖G i.1 x‖ := by
      rw [← hmul_F.tsum_add hmul_G]
      exact tsum_congr fun i ↦ mul_add _ _ _
    have hdiff_tsum_le : (∑' i, ‖(F i - G i) x‖ ^ 2) ≤ (2 * δ) * ‖x‖ ^ 2 := by
      have hinner_sum : Summable fun i ↦ ⟪F i x, G i x⟫_𝕜 :=
        summable_inner_of_isGBesselWithBound hF'.isGBesselWithBound hG'.isGBesselWithBound x
      have hre_sum : Summable fun i ↦ 2 * RCLike.re ⟪F i x, G i x⟫_𝕜 :=
        (RCLike.reCLM.summable hinner_sum).mul_left 2
      have hpol : ∀ i, ‖(F i - G i) x‖ ^ 2 =
          (‖F i x‖ ^ 2 + ‖G i x‖ ^ 2) - 2 * RCLike.re ⟪F i x, G i x⟫_𝕜 := fun i ↦ by
        rw [sub_apply]
        exact norm_sub_sq_eq_add_sub_two_re_inner 𝕜 (F i x) (G i x)
      simp_rw [hpol]
      rw [((hF'.summable x).add (hG'.summable x)).tsum_sub hre_sum,
        (hF'.summable x).tsum_add (hG'.summable x), hF.tsum_eq x, hG.tsum_eq x,
        tsum_mul_left, ← RCLike.re_tsum _ hinner_sum]
      linarith [hinner x]
    have hsqrt_diff : Real.sqrt (∑' i : σ, ‖(F i.1 - G i.1) x‖ ^ 2) ≤
        Real.sqrt (2 * δ) * ‖x‖ := by
      have hle_full : (∑' i : σ, ‖(F i.1 - G i.1) x‖ ^ 2) ≤ ∑' i, ‖(F i - G i) x‖ ^ 2 :=
        hdiff_σ.tsum_le_tsum_of_inj Subtype.val Subtype.coe_injective
          (fun _ _ ↦ sq_nonneg _) (fun _ ↦ le_rfl) hdiff_sum
      calc Real.sqrt (∑' i : σ, ‖(F i.1 - G i.1) x‖ ^ 2)
          ≤ Real.sqrt (2 * δ * ‖x‖ ^ 2) := Real.sqrt_le_sqrt (hle_full.trans hdiff_tsum_le)
        _ = Real.sqrt (2 * δ) * Real.sqrt (‖x‖ ^ 2) := Real.sqrt_mul (by linarith) _
        _ = Real.sqrt (2 * δ) * ‖x‖ := by rw [Real.sqrt_sq (norm_nonneg x)]
    have hcs_F : (∑' i : σ, ‖(F i.1 - G i.1) x‖ * ‖F i.1 x‖) ≤
        Real.sqrt (2 * δ) * ‖x‖ * ‖x‖ := by
      simpa only [Real.sqrt_one, one_mul] using
        tsum_subtype_mul_norm_le hdiff_σ (by positivity) hsqrt_diff hF'.isGBesselWithBound x
    have hcs_G : (∑' i : σ, ‖(F i.1 - G i.1) x‖ * ‖G i.1 x‖) ≤
        Real.sqrt (2 * δ) * ‖x‖ * ‖x‖ := by
      simpa only [Real.sqrt_one, one_mul] using
        tsum_subtype_mul_norm_le hdiff_σ (by positivity) hsqrt_diff hG'.isGBesselWithBound x
    have hlin : Real.sqrt (2 * δ) * ‖x‖ * ‖x‖ + Real.sqrt (2 * δ) * ‖x‖ * ‖x‖ =
        2 * Real.sqrt (2 * δ) * ‖x‖ ^ 2 := by ring
    exact habs.trans (hsplit ▸ (add_le_add hcs_F hcs_G).trans_eq hlin)
  obtain ⟨h1, h2⟩ := abs_sub_le_iff.mp hdiff_abs
  refine ⟨hW_sum, ?_, ?_⟩ <;> linarith

end ParsevalWeaving

/-! ### Concrete Parseval HS-frame weaving example on `ℓ²(ℕ+, 𝕜)` -/

section ParsevalWeavingExample

/-- Diagonal rank-one Hilbert–Schmidt operator family `i ↦ (x ↦ ⟪e_i, x⟫ (e_i ⊗ e_i))` on
`ℓ²(ℕ+, 𝕜)`. -/
noncomputable def diagRankOneFrame (𝕜 : Type*) [RCLike 𝕜] (i : ℕ+) :
    ℓ²(ℕ+, 𝕜) →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 ℓ²(ℕ+, 𝕜) ℓ²(ℕ+, 𝕜) :=
  rankOneCoordCLM (pnatL2Basis 𝕜 i) (pnatL2Basis 𝕜 i) (pnatL2Basis 𝕜 i)

/-- Definitional equation for `diagRankOneFrame`. -/
theorem diagRankOneFrame_def (𝕜 : Type*) [RCLike 𝕜] (i : ℕ+) :
    diagRankOneFrame 𝕜 i =
      rankOneCoordCLM (pnatL2Basis 𝕜 i) (pnatL2Basis 𝕜 i) (pnatL2Basis 𝕜 i) := by rfl

/-- Pointwise evaluation of `diagRankOneFrame`. -/
@[simp, grind =]
theorem diagRankOneFrame_apply {𝕜 : Type*} [RCLike 𝕜] (i : ℕ+) (x : ℓ²(ℕ+, 𝕜)) :
    diagRankOneFrame 𝕜 i x =
      x i • TauCeti.HilbertSchmidtOp.rankOne (pnatL2Basis 𝕜 i) (pnatL2Basis 𝕜 i) := by
  rw [diagRankOneFrame_def, rankOneCoordCLM_apply, inner_pnatL2Basis_apply]

/-- `diagRankOneFrame 𝕜` is a Parseval g-frame for `ℓ²(ℕ+, 𝕜)`. -/
theorem isParsevalGFrame_diagRankOneFrame (𝕜 : Type*) [RCLike 𝕜] :
    IsParsevalGFrame (diagRankOneFrame 𝕜) := by
  refine isParsevalGFrame_iff.mpr (isGFrameWithBounds_iff.mpr ⟨zero_lt_one, le_rfl, fun x ↦ ?_⟩)
  have hnorm : ∀ i : ℕ+, ‖diagRankOneFrame 𝕜 i x‖ ^ 2 = ‖⟪pnatL2Basis 𝕜 i, x⟫_𝕜‖ ^ 2 := fun i ↦ by
    rw [diagRankOneFrame_apply, norm_smul, TauCeti.HilbertSchmidtOp.norm_rankOne,
      norm_pnatL2Basis, inner_pnatL2Basis_apply, mul_one, mul_one]
  simp_rw [hnorm]
  exact ⟨summable_norm_sq_pnatL2 x, by rw [one_mul, tsum_norm_sq_pnatL2],
    by rw [one_mul, tsum_norm_sq_pnatL2]⟩

/-- Perturbed diagonal rank-one Hilbert–Schmidt operator family on `ℓ²(ℕ+, 𝕜)`:
`(199 / 200) • ⟪e_i, x⟫ (e_i ⊗ e_i) + (√399 / 200) • ⟪e_i, x⟫ (e_{i+1} ⊗ e_{i+1})`. -/
noncomputable def perturbedDiagRankOneFrame (𝕜 : Type*) [RCLike 𝕜] (i : ℕ+) :
    ℓ²(ℕ+, 𝕜) →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 ℓ²(ℕ+, 𝕜) ℓ²(ℕ+, 𝕜) :=
  ((199 / 200 : ℝ) : 𝕜) •
      rankOneCoordCLM (pnatL2Basis 𝕜 i) (pnatL2Basis 𝕜 i) (pnatL2Basis 𝕜 i) +
    ((Real.sqrt 399 / 200 : ℝ) : 𝕜) •
      rankOneCoordCLM (pnatL2Basis 𝕜 i) (pnatL2Basis 𝕜 (i + 1)) (pnatL2Basis 𝕜 (i + 1))

/-- Definitional equation for `perturbedDiagRankOneFrame`. -/
theorem perturbedDiagRankOneFrame_def (𝕜 : Type*) [RCLike 𝕜] (i : ℕ+) :
    perturbedDiagRankOneFrame 𝕜 i =
      ((199 / 200 : ℝ) : 𝕜) •
          rankOneCoordCLM (pnatL2Basis 𝕜 i) (pnatL2Basis 𝕜 i) (pnatL2Basis 𝕜 i) +
        ((Real.sqrt 399 / 200 : ℝ) : 𝕜) •
          rankOneCoordCLM (pnatL2Basis 𝕜 i) (pnatL2Basis 𝕜 (i + 1))
            (pnatL2Basis 𝕜 (i + 1)) := by rfl

/-- Pointwise evaluation of `perturbedDiagRankOneFrame`. -/
@[simp, grind =]
theorem perturbedDiagRankOneFrame_apply {𝕜 : Type*} [RCLike 𝕜] (i : ℕ+) (x : ℓ²(ℕ+, 𝕜)) :
    perturbedDiagRankOneFrame 𝕜 i x =
      (((199 / 200 : ℝ) : 𝕜) * x i) •
          TauCeti.HilbertSchmidtOp.rankOne (pnatL2Basis 𝕜 i) (pnatL2Basis 𝕜 i) +
        (((Real.sqrt 399 / 200 : ℝ) : 𝕜) * x i) •
          TauCeti.HilbertSchmidtOp.rankOne (pnatL2Basis 𝕜 (i + 1)) (pnatL2Basis 𝕜 (i + 1)) := by
  rw [perturbedDiagRankOneFrame_def, add_apply, smul_apply, smul_apply, rankOneCoordCLM_apply,
    rankOneCoordCLM_apply, inner_pnatL2Basis_apply, smul_smul, smul_smul]

private lemma pnat_ne_add_one (i : ℕ+) : i ≠ i + 1 := by
  intro h
  have hval : (i : ℕ) = (i : ℕ) + 1 := congrArg PNat.val h
  omega

/-- `perturbedDiagRankOneFrame 𝕜` is a Parseval g-frame for `ℓ²(ℕ+, 𝕜)`. -/
theorem isParsevalGFrame_perturbedDiagRankOneFrame (𝕜 : Type*) [RCLike 𝕜] :
    IsParsevalGFrame (perturbedDiagRankOneFrame 𝕜) := by
  refine isParsevalGFrame_iff.mpr (isGFrameWithBounds_iff.mpr ⟨zero_lt_one, le_rfl, fun x ↦ ?_⟩)
  have hnorm : ∀ i : ℕ+, ‖perturbedDiagRankOneFrame 𝕜 i x‖ ^ 2 = ‖⟪pnatL2Basis 𝕜 i, x⟫_𝕜‖ ^ 2 :=
    fun i ↦ by
    let u : TauCeti.HilbertSchmidtOp 𝕜 ℓ²(ℕ+, 𝕜) ℓ²(ℕ+, 𝕜) :=
      TauCeti.HilbertSchmidtOp.rankOne (𝕜 := 𝕜) (pnatL2Basis 𝕜 i) (pnatL2Basis 𝕜 i)
    let v : TauCeti.HilbertSchmidtOp 𝕜 ℓ²(ℕ+, 𝕜) ℓ²(ℕ+, 𝕜) :=
      TauCeti.HilbertSchmidtOp.rankOne (𝕜 := 𝕜) (pnatL2Basis 𝕜 (i + 1)) (pnatL2Basis 𝕜 (i + 1))
    let a : 𝕜 := ((199 / 200 : ℝ) : 𝕜) * x i
    let b : 𝕜 := ((Real.sqrt 399 / 200 : ℝ) : 𝕜) * x i
    have huv : ⟪a • u, b • v⟫_𝕜 = 0 := by
      rw [inner_smul_left, inner_smul_right, TauCeti.HilbertSchmidtOp.inner_rankOne,
        inner_pnatL2Basis_of_ne (pnat_ne_add_one i).symm, zero_mul, mul_zero, mul_zero]
    have hu : ‖u‖ = 1 := by simp [u]
    have hv : ‖v‖ = 1 := by simp [v]
    have hpyth : ‖a • u + b • v‖ ^ 2 = ‖a • u‖ ^ 2 + ‖b • v‖ ^ 2 := by
      simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (a • u) (b • v) huv
    have ha : ‖a‖ ^ 2 = (199 / 200 : ℝ) ^ 2 * ‖x i‖ ^ 2 := by
      rw [show a = ((199 / 200 : ℝ) : 𝕜) * x i from rfl, norm_mul, RCLike.norm_ofReal,
        abs_of_nonneg (by norm_num), mul_pow]
    have hb : ‖b‖ ^ 2 = (399 / 40000 : ℝ) * ‖x i‖ ^ 2 := by
      rw [show b = ((Real.sqrt 399 / 200 : ℝ) : 𝕜) * x i from rfl, norm_mul, RCLike.norm_ofReal,
        abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (by norm_num)), mul_pow, div_pow,
        Real.sq_sqrt (by norm_num)]
      ring
    rw [perturbedDiagRankOneFrame_apply]
    change ‖a • u + b • v‖ ^ 2 = ‖⟪pnatL2Basis 𝕜 i, x⟫_𝕜‖ ^ 2
    rw [hpyth, norm_smul, norm_smul, hu, hv, mul_one, mul_one, ha, hb, inner_pnatL2Basis_apply]
    ring
  simp_rw [hnorm]
  exact ⟨summable_norm_sq_pnatL2 x, by rw [one_mul, tsum_norm_sq_pnatL2],
    by rw [one_mul, tsum_norm_sq_pnatL2]⟩

private lemma inner_perturbedDiagRankOneFrame_diagRankOneFrame_apply {𝕜 : Type*} [RCLike 𝕜]
    (i : ℕ+) (x : ℓ²(ℕ+, 𝕜)) :
    ⟪perturbedDiagRankOneFrame 𝕜 i x, diagRankOneFrame 𝕜 i x⟫_𝕜 =
      ((199 / 200 * ‖x i‖ ^ 2 : ℝ) : 𝕜) := by
  have h1 : ⟪TauCeti.HilbertSchmidtOp.rankOne (𝕜 := 𝕜) (pnatL2Basis 𝕜 i) (pnatL2Basis 𝕜 i),
      TauCeti.HilbertSchmidtOp.rankOne (𝕜 := 𝕜) (pnatL2Basis 𝕜 i) (pnatL2Basis 𝕜 i)⟫_𝕜 = 1 := by
    rw [TauCeti.HilbertSchmidtOp.inner_rankOne, inner_pnatL2Basis_self, mul_one]
  have h0 : ⟪TauCeti.HilbertSchmidtOp.rankOne (𝕜 := 𝕜) (pnatL2Basis 𝕜 (i + 1))
        (pnatL2Basis 𝕜 (i + 1)),
      TauCeti.HilbertSchmidtOp.rankOne (𝕜 := 𝕜) (pnatL2Basis 𝕜 i) (pnatL2Basis 𝕜 i)⟫_𝕜 = 0 := by
    rw [TauCeti.HilbertSchmidtOp.inner_rankOne, inner_pnatL2Basis_of_ne (pnat_ne_add_one i),
      zero_mul]
  rw [perturbedDiagRankOneFrame_apply, diagRankOneFrame_apply, inner_add_left, inner_smul_left,
    inner_smul_left, inner_smul_right, inner_smul_right, h1, h0, mul_zero, mul_zero, add_zero,
    mul_one, map_mul, RCLike.conj_ofReal, mul_assoc, RCLike.conj_mul, ← RCLike.ofReal_pow,
    ← RCLike.ofReal_mul]

/-- Inner-product series identity for `perturbedDiagRankOneFrame 𝕜` and `diagRankOneFrame 𝕜`:
`RCLike.re (∑' i : ℕ+, ⟪perturbedDiagRankOneFrame 𝕜 i x, diagRankOneFrame 𝕜 i x⟫_𝕜) =
199 / 200 * ‖x‖ ^ 2`. -/
theorem re_tsum_inner_perturbedDiagRankOneFrame_diagRankOneFrame {𝕜 : Type*} [RCLike 𝕜]
    (x : ℓ²(ℕ+, 𝕜)) :
    RCLike.re (∑' i : ℕ+, ⟪perturbedDiagRankOneFrame 𝕜 i x, diagRankOneFrame 𝕜 i x⟫_𝕜) =
      199 / 200 * ‖x‖ ^ 2 := by
  have hsum_real : Summable fun i : ℕ+ ↦ 199 / 200 * ‖x i‖ ^ 2 := by
    have h1 := (summable_norm_sq_pnatL2 x).mul_left (199 / 200 : ℝ)
    refine h1.congr fun i ↦ ?_
    rw [inner_pnatL2Basis_apply]
  have hsum_coe : Summable fun i : ℕ+ ↦ ((199 / 200 * ‖x i‖ ^ 2 : ℝ) : 𝕜) :=
    (RCLike.ofRealCLM (K := 𝕜)).summable hsum_real
  simp_rw [inner_perturbedDiagRankOneFrame_diagRankOneFrame_apply]
  rw [RCLike.re_tsum _ hsum_coe]
  simp only [RCLike.ofReal_re, tsum_mul_left]
  have htsum : (∑' i : ℕ+, ‖x i‖ ^ 2) = ‖x‖ ^ 2 := by
    simpa only [inner_pnatL2Basis_apply] using tsum_norm_sq_pnatL2 x
  rw [htsum]

/-- Every weaving of `perturbedDiagRankOneFrame 𝕜` and `diagRankOneFrame 𝕜` along any `σ : Set ℕ+`
is a `(4 / 5, 6 / 5)`-g-frame for `ℓ²(ℕ+, 𝕜)`. -/
theorem isGFrameWithBounds_hsWeaving_perturbedDiagRankOneFrame (𝕜 : Type*) [RCLike 𝕜]
    (σ : Set ℕ+) :
    IsGFrameWithBounds (hsWeaving (perturbedDiagRankOneFrame 𝕜) (diagRankOneFrame 𝕜) σ)
      (4 / 5) (6 / 5) := by
  have hres := isGFrameWithBounds_hsWeaving_of_isParsevalGFrame
    (isParsevalGFrame_diagRankOneFrame 𝕜)
    (isParsevalGFrame_perturbedDiagRankOneFrame 𝕜)
    (δ := 1 / 200) (by norm_num) (by norm_num) (fun x ↦ by
      rw [re_tsum_inner_perturbedDiagRankOneFrame_diagRankOneFrame]
      norm_num) σ
  have hsqrt : Real.sqrt (2 * (1 / 200)) = 1 / 10 := by
    rw [show (2 * (1 / 200 : ℝ)) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h45 : 1 - 2 * Real.sqrt (2 * (1 / 200)) = 4 / 5 := by rw [hsqrt]; norm_num
  have h65 : 1 + 2 * Real.sqrt (2 * (1 / 200)) = 6 / 5 := by rw [hsqrt]; norm_num
  rw [h45, h65] at hres
  exact hres

/-- Non-vacuity and non-degeneracy witness for the Parseval weaving theorem and concrete example:
there exists an infinite coinfinite subset `σ : Set ℕ+` whose weaving of
`perturbedDiagRankOneFrame 𝕜` and `diagRankOneFrame 𝕜` is strictly distinct from both
constituent Parseval g-frames and is a `(4 / 5, 6 / 5)`-g-frame. -/
theorem exists_nonvacuous_hsWeaving_perturbedDiagRankOneFrame (𝕜 : Type*) [RCLike 𝕜] :
    ∃ σ : Set ℕ+,
      σ.Infinite ∧ σᶜ.Infinite ∧
        IsParsevalGFrame (diagRankOneFrame 𝕜) ∧
        IsParsevalGFrame (perturbedDiagRankOneFrame 𝕜) ∧
        hsWeaving (perturbedDiagRankOneFrame 𝕜) (diagRankOneFrame 𝕜) σ ≠ diagRankOneFrame 𝕜 ∧
        hsWeaving (perturbedDiagRankOneFrame 𝕜) (diagRankOneFrame 𝕜) σ ≠
          perturbedDiagRankOneFrame 𝕜 ∧
        IsGFrameWithBounds
          (hsWeaving (perturbedDiagRankOneFrame 𝕜) (diagRankOneFrame 𝕜) σ) (4 / 5) (6 / 5) := by
  let σ : Set ℕ+ := {i : ℕ+ | Even (i : ℕ)}
  have hσ_inf : σ.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ (⟨2 * n + 2, by omega⟩ : ℕ+))
      ?_ ?_
    · intro m n hmn
      have hval : 2 * m + 2 = 2 * n + 2 := congrArg PNat.val hmn
      omega
    · intro n
      exact ⟨n + 1, by change 2 * n + 2 = (n + 1) + (n + 1); ring⟩
  have hσc_inf : σᶜ.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ (⟨2 * n + 1, by omega⟩ : ℕ+))
      ?_ ?_
    · intro m n hmn
      have hval : 2 * m + 1 = 2 * n + 1 := congrArg PNat.val hmn
      omega
    · intro n hn
      rcases hn with ⟨k, hk⟩
      change 2 * n + 1 = k + k at hk
      omega
  have hne : ∀ i : ℕ+, perturbedDiagRankOneFrame 𝕜 i ≠ diagRankOneFrame 𝕜 i := by
    intro i hi
    have h1 : ⟪perturbedDiagRankOneFrame 𝕜 i (pnatL2Basis 𝕜 i),
        diagRankOneFrame 𝕜 i (pnatL2Basis 𝕜 i)⟫_𝕜 = ((199 / 200 : ℝ) : 𝕜) := by
      rw [inner_perturbedDiagRankOneFrame_diagRankOneFrame_apply, pnatL2Basis_apply]
      simp
    have h2 : ⟪diagRankOneFrame 𝕜 i (pnatL2Basis 𝕜 i),
        diagRankOneFrame 𝕜 i (pnatL2Basis 𝕜 i)⟫_𝕜 = 1 := by
      rw [diagRankOneFrame_apply, pnatL2Basis_apply]
      simp
    have heq : ((199 / 200 : ℝ) : 𝕜) = 1 := by
      rw [← h1, hi, h2]
    have hre := congrArg (RCLike.re (K := 𝕜)) heq
    rw [RCLike.ofReal_re, RCLike.one_re] at hre
    norm_num at hre
  refine ⟨σ, hσ_inf, hσc_inf, isParsevalGFrame_diagRankOneFrame 𝕜,
    isParsevalGFrame_perturbedDiagRankOneFrame 𝕜, ?_, ?_,
    isGFrameWithBounds_hsWeaving_perturbedDiagRankOneFrame 𝕜 σ⟩
  · intro heq
    let two : ℕ+ := ⟨2, by omega⟩
    have h2mem : two ∈ σ := ⟨1, rfl⟩
    have hval := congrFun heq two
    rw [hsWeaving_apply_mem h2mem] at hval
    exact hne two hval
  · intro heq
    have h1notMem : (1 : ℕ+) ∉ σ := by
      rintro ⟨k, hk⟩
      change (1 : ℕ) = k + k at hk
      omega
    have hval := congrFun heq 1
    rw [hsWeaving_apply_notMem h1notMem] at hval
    exact (hne 1).symm hval

end ParsevalWeavingExample

end Papers.arxiv_2511_12019
