module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaogan Mensah, Isiaka Aremua, "Spectral
   Barron spaces of vector-valued functions on compact groups", arXiv:2512.12382,
   https://arxiv.org/abs/2512.12382v4. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_12382.ConvolutionAndEmbeddings
public import Papers.arxiv_2512_12382.MaureyMethod
public import Papers.arxiv_2512_12382.SpectralBarronSpace

import TauCeti.RepresentationTheory.Compact.FourierPeterWeyl

/-!
# Barron-Type Approximation in Spectral Barron Spaces

This module formalizes Section 4 (*A Barron-type approximation theorem*, Theorem 4.1
`\label{thm:main}`, lines 441--554) and proves Pisier's symmetrized Rademacher type-2 Banach
space extension related to Remark 4.2(ii) of Yaogan Mensah and Isiaka Aremua, *Spectral Barron
spaces of vector-valued functions on compact groups* (`arXiv:2512.12382v4`), reusing the general
Maurey empirical method and Rademacher type-2 machinery from
`Papers.arxiv_2512_12382.MaureyMethod`.

## Main definitions

* `Papers.arxiv_2512_12382.SpectralBarronSpace.toLpTwo` and
  `Papers.arxiv_2512_12382.SpectralBarronSpace.toLpTwoCLM`: canonical contractive embedding
  `𝔅^s_γ(G, A) →L[ℂ] L²(G, A)` for `s ≥ 0`.
* `Papers.arxiv_2512_12382.matrixCoeffApproximant`: `n`-term matrix-coefficient approximant
  `f_n(x) = (M / n) ∑_{ℓ=1}^n (1 + γ(σ_ℓ)^2)^{-s/2} u^{σ_ℓ}_{i_ℓ j_ℓ}(x) e_ℓ`.

## Main statements

* `Papers.arxiv_2512_12382.barron_approx`,
  `Papers.arxiv_2512_12382.barron_approx_of_ne_zero`, and
  `Papers.arxiv_2512_12382.barron_approx_lp`: dimension-independent `O(n^{-1/2})` `L²(G, A)`
  approximation theorems (Theorem 4.1 `\label{thm:main}`, generalized to arbitrary nontrivial
  complex Hilbert spaces `A`).
* `Papers.arxiv_2512_12382.IsRademacherType2.lp_two` and
  `Papers.arxiv_2512_12382.pisier_barron_approx_rademacherType2`: `L²(G, B)` preservation of
  Rademacher type `2` and Pisier's symmetrized `2 * C * ‖f‖ / √n` extension related to
  Remark 4.2(ii).
* `Papers.arxiv_2512_12382.nonvacuity_barron_approx`: joint standing-hypothesis non-vacuity
  witness on the one-dimensional torus `𝕋 = Multiplicative (AddCircle (1 : ℝ))`.

## References

* Y. Mensah, I. Aremua, *Spectral Barron spaces of vector-valued functions on compact groups*,
  arXiv:2512.12382v4 (2026).
* G. Pisier, *Remarques sur un résultat non publié de B. Maurey*, Sém. Analyse Fonctionnelle
  (1980--1981), Exp. V.
* G. Pisier, *The Volume of Convex Bodies and Banach Space Geometry*, Cambridge Univ. Press
  (1989).
-/

public section

namespace Papers.arxiv_2512_12382

open MeasureTheory Filter
open scoped InnerProductSpace Topology ENNReal

/-! ### Canonical `L²(G, A)` embedding of `𝔅^s_γ(G, A)` (`s ≥ 0`) -/

section LpTwoEmbedding

variable {G ι A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A]
  {models : ι → TauCeti.IrrepModel ℂ G} {γ : ι → ℝ} {s : ℝ}

/-- The `L²(G, A)` class represented by the continuous Fourier synthesis of `f ∈ 𝔅^s_γ(G, A)`
for `s ≥ 0`. -/
noncomputable def SpectralBarronSpace.toLpTwo (hs : 0 ≤ s)
    (f : SpectralBarronSpace models γ s A) : MeasureTheory.Lp A 2 (TauCeti.haarProb G) :=
  continuousMapToLp 2 (fourierSynthesisCont
    ⟨fourierSesqOfLp models f.toLp, f.property.memAssiamouaSpace_one hs⟩)

theorem SpectralBarronSpace.toLpTwo_def (hs : 0 ≤ s)
    (f : SpectralBarronSpace models γ s A) :
    f.toLpTwo hs =
      continuousMapToLp 2 (fourierSynthesisCont
        ⟨fourierSesqOfLp models f.toLp, f.property.memAssiamouaSpace_one hs⟩) := by
  unfold SpectralBarronSpace.toLpTwo; rfl

/-- For `s ≥ 0`, `f.toLpTwo hs` agrees almost everywhere with `f.toLp`. -/
theorem SpectralBarronSpace.coeFn_toLpTwo (hskel : TauCeti.IsIrrepSkeleton models)
    (hs : 0 ≤ s) (f : SpectralBarronSpace models γ s A) :
    (f.toLpTwo hs : G → A) =ᵐ[TauCeti.haarProb G] f.toLp := by
  let φ : AssiamouaSpace models 1 A :=
    ⟨fourierSesqOfLp models f.toLp, f.property.memAssiamouaSpace_one hs⟩
  have h1_ae :
      (continuousMapToLp 1 (fourierSynthesisCont φ) : G → A) =ᵐ[TauCeti.haarProb G] f.toLp := by
    rw [toLp_fourierSynthesisCont_eq hskel φ
      (fun σ j i ↦ fourierSesqOfLp_apply_basis models f.toLp σ i j)]
  rw [SpectralBarronSpace.toLpTwo_def]
  filter_upwards [coeFn_continuousMapToLp 2 (fourierSynthesisCont φ),
    coeFn_continuousMapToLp 1 (fourierSynthesisCont φ), h1_ae] with x h2 h1' h1f
  exact h2.trans (h1'.symm.trans h1f)

/-- Applying `lpTwoToOne` to `f.toLpTwo hs` recovers `f.toLp`. -/
theorem SpectralBarronSpace.lpTwoToOne_toLpTwo (hskel : TauCeti.IsIrrepSkeleton models)
    (hs : 0 ≤ s) (f : SpectralBarronSpace models γ s A) :
    lpTwoToOne (f.toLpTwo hs) = f.toLp :=
  Lp.ext ((coeFn_lpTwoToOne (f.toLpTwo hs)).trans (f.coeFn_toLpTwo hskel hs))

/-- **L² norm bound**: `‖f.toLpTwo hs‖_{L²} ≤ ‖f‖_{𝔅^s_γ}` for `s ≥ 0`. -/
theorem SpectralBarronSpace.norm_toLpTwo_le (hs : 0 ≤ s)
    (f : SpectralBarronSpace models γ s A) : ‖f.toLpTwo hs‖ ≤ ‖f‖ := by
  let φ : AssiamouaSpace models 1 A :=
    ⟨fourierSesqOfLp models f.toLp, f.property.memAssiamouaSpace_one hs⟩
  have hφ_le : ‖φ‖ ≤ ‖f‖ := by
    have hp := (memAssiamouaSpace_one_iff_summable _).mp (f.property.memAssiamouaSpace_one hs)
    simp only [fourierSesqOfLp_apply_basis] at hp
    rw [AssiamouaSpace.norm_one_eq_tsum, SpectralBarronSpace.norm_eq_tsum]
    simp only [φ, fourierSesqOfLp_apply_basis]
    refine Summable.tsum_le_tsum (fun x ↦ ?_) hp
      ((memSpectralBarronSpace_iff_summable models γ s f.toLp).mp f.property)
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_barronWeight γ hs x.1)) (norm_nonneg _)
  rw [SpectralBarronSpace.toLpTwo_def]
  exact (norm_continuousMapToLp_le 2 (fourierSynthesisCont φ)).trans
    ((norm_fourierSynthesisCont_le φ).trans hφ_le)

/-- **Continuous embedding `𝔅^s_γ(G, A) →L[ℂ] L²(G, A)`** for `s ≥ 0`. -/
noncomputable def SpectralBarronSpace.toLpTwoCLM
    (hskel : TauCeti.IsIrrepSkeleton models) (hs : 0 ≤ s) :
    have : Fact (TauCeti.IsIrrepSkeleton models) := ⟨hskel⟩
    SpectralBarronSpace models γ s A →L[ℂ] MeasureTheory.Lp A 2 (TauCeti.haarProb G) :=
  have : Fact (TauCeti.IsIrrepSkeleton models) := ⟨hskel⟩
  LinearMap.mkContinuous
    { toFun := SpectralBarronSpace.toLpTwo hs
      map_add' := fun f g ↦ Lp.ext (by
        filter_upwards [SpectralBarronSpace.coeFn_toLpTwo hskel hs (f + g),
          Lp.coeFn_add (f.toLpTwo hs) (g.toLpTwo hs),
          Lp.coeFn_add f.toLp g.toLp, SpectralBarronSpace.coeFn_toLpTwo hskel hs f,
          SpectralBarronSpace.coeFn_toLpTwo hskel hs g] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, SpectralBarronSpace.toLp_add, h3, Pi.add_apply, h4, h5])
      map_smul' := fun c f ↦ Lp.ext (by
        filter_upwards [SpectralBarronSpace.coeFn_toLpTwo hskel hs (c • f),
          Lp.coeFn_smul c (f.toLpTwo hs),
          Lp.coeFn_smul c f.toLp, SpectralBarronSpace.coeFn_toLpTwo hskel hs f] with x h1 h2 h3 h4
        simp only [RingHom.id_apply, SpectralBarronSpace.toLp_smul] at h1 ⊢
        rw [h1, h2, Pi.smul_apply, h3, Pi.smul_apply, h4]) }
    1 (fun f ↦ (SpectralBarronSpace.norm_toLpTwo_le hs f).trans_eq (one_mul _).symm)

@[simp]
theorem SpectralBarronSpace.toLpTwoCLM_apply
    (hskel : TauCeti.IsIrrepSkeleton models) (hs : 0 ≤ s) (f : SpectralBarronSpace models γ s A) :
    have : Fact (TauCeti.IsIrrepSkeleton models) := ⟨hskel⟩
    SpectralBarronSpace.toLpTwoCLM hskel hs f = f.toLpTwo hs := by
  unfold SpectralBarronSpace.toLpTwoCLM; rfl

theorem SpectralBarronSpace.norm_toLpTwoCLM_le (hskel : TauCeti.IsIrrepSkeleton models)
    (hs : 0 ≤ s) :
    have : Fact (TauCeti.IsIrrepSkeleton models) := ⟨hskel⟩
    ‖SpectralBarronSpace.toLpTwoCLM (models := models) (γ := γ) (A := A) hskel hs‖ ≤ 1 :=
  have : Fact (TauCeti.IsIrrepSkeleton models) := ⟨hskel⟩
  LinearMap.mkContinuous_norm_le _ zero_le_one
    (fun f ↦ (SpectralBarronSpace.norm_toLpTwo_le hs f).trans_eq (one_mul _).symm)

end LpTwoEmbedding

/-! ### Matrix-coefficient approximants and barycenter decomposition -/

section MatrixCoeffApproximants

variable {G ι A : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup A] [NormedSpace ℂ A]

/-- The `n`-term matrix-coefficient approximant
`f_n(x) = (M / n) ∑_{ℓ=1}^n (1 + γ(σ_ℓ)^2)^{-s/2} u^{σ_ℓ}_{i_ℓ j_ℓ}(x) e_ℓ` in `C(G, A)`. -/
noncomputable def matrixCoeffApproximant
    {models : ι → TauCeti.IrrepModel ℂ G}
    (γ : ι → ℝ) (s : ℝ) {n : ℕ} (M : ℝ)
    (σ : Fin n → ι)
    (i : ∀ ℓ, Fin (models (σ ℓ)).dim)
    (j : ∀ ℓ, Fin (models (σ ℓ)).dim)
    (e : Fin n → A) : C(G, A) where
  toFun x :=
    ((M / (n : ℝ) : ℝ) : ℂ) •
      ∑ ℓ : Fin n, (barronWeight γ (-s) (σ ℓ) : ℂ) •
        (matrixCoeffEntry (models (σ ℓ)) (i ℓ) (j ℓ) x • e ℓ)
  continuous_toFun := by
    have hcont : ∀ ℓ : Fin n,
        Continuous (matrixCoeffEntry (models (σ ℓ)) (i ℓ) (j ℓ)) :=
      fun ℓ ↦ (matrixCoeffEntry (models (σ ℓ)) (i ℓ) (j ℓ)).continuous
    fun_prop

@[simp]
theorem matrixCoeffApproximant_apply
    {models : ι → TauCeti.IrrepModel ℂ G}
    (γ : ι → ℝ) (s : ℝ) {n : ℕ} (M : ℝ)
    (σ : Fin n → ι)
    (i : ∀ ℓ, Fin (models (σ ℓ)).dim)
    (j : ∀ ℓ, Fin (models (σ ℓ)).dim)
    (e : Fin n → A) (x : G) :
    matrixCoeffApproximant γ s M σ i j e x =
      ((M / (n : ℝ) : ℝ) : ℂ) •
        ∑ ℓ : Fin n, (barronWeight γ (-s) (σ ℓ) : ℂ) •
          (matrixCoeffEntry (models (σ ℓ)) (i ℓ) (j ℓ) x • e ℓ) := by
  unfold matrixCoeffApproximant; rfl

private noncomputable def matrixCoeffAtom
    {models : ι → TauCeti.IrrepModel ℂ G}
    (γ : ι → ℝ) (s : ℝ) (σ : ι) (i j : Fin (models σ).dim) (e : A) : C(G, A) where
  toFun x := (barronWeight γ (-s) σ : ℂ) • (matrixCoeffEntry (models σ) i j x • e)
  continuous_toFun :=
    continuous_const.smul ((matrixCoeffEntry (models σ) i j).continuous.smul continuous_const)

private theorem matrixCoeffAtom_apply
    {models : ι → TauCeti.IrrepModel ℂ G}
    (γ : ι → ℝ) (s : ℝ) (σ : ι) (i j : Fin (models σ).dim) (e : A) (x : G) :
    matrixCoeffAtom (models := models) γ s σ i j e x =
      (barronWeight γ (-s) σ : ℂ) • (matrixCoeffEntry (models σ) i j x • e) :=
  rfl

private theorem barronWeight_neg_le_one (γ : ι → ℝ) {s : ℝ} (hs : 0 ≤ s) (σ : ι) :
    barronWeight γ (-s) σ ≤ 1 := by
  have h1 : 1 ≤ barronWeight γ s σ := one_le_barronWeight γ hs σ
  have hmul : barronWeight γ s σ * barronWeight γ (-s) σ = 1 := barronWeight_mul_neg γ s σ
  have hpos : 0 < barronWeight γ (-s) σ := barronWeight_pos γ (-s) σ
  nlinarith

private theorem norm_matrixCoeffAtom_le
    {models : ι → TauCeti.IrrepModel ℂ G} [CompactSpace G]
    (γ : ι → ℝ) {s : ℝ} (hs : 0 ≤ s)
    (σ : ι) (i j : Fin (models σ).dim) {e : A} (he : ‖e‖ ≤ 1) :
    ‖matrixCoeffAtom (models := models) γ s σ i j e‖ ≤ 1 := by
  refine (ContinuousMap.norm_le _ zero_le_one).mpr fun x ↦ ?_
  rw [matrixCoeffAtom_apply, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (barronWeight_pos γ (-s) σ).le, norm_smul]
  have hu : ‖matrixCoeffEntry (models σ) i j x‖ ≤ 1 := norm_matrixCoeffEntry_le_one _ _ _ _
  exact (mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (barronWeight_neg_le_one γ hs σ)).trans ((mul_le_of_le_one_left (norm_nonneg e) hu).trans he)

private theorem norm_continuousMapToLp_matrixCoeffAtom_le
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {models : ι → TauCeti.IrrepModel ℂ G}
    (γ : ι → ℝ) {s : ℝ} (hs : 0 ≤ s)
    (σ : ι) (i j : Fin (models σ).dim) {e : A} (he : ‖e‖ ≤ 1) :
    ‖continuousMapToLp 2 (matrixCoeffAtom (models := models) γ s σ i j e)‖ ≤ 1 :=
  (norm_continuousMapToLp_le 2 _).trans (norm_matrixCoeffAtom_le γ hs σ i j he)

omit [NormedSpace ℂ A] in
private theorem continuousMapToLp_sum
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {κ : Type*} (S : Finset κ) (p : ℝ≥0∞) (f : κ → C(G, A)) :
    continuousMapToLp p (∑ ℓ ∈ S, f ℓ) = ∑ ℓ ∈ S, continuousMapToLp p (f ℓ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, continuousMapToLp_add, ih, Finset.sum_insert ha]

private theorem continuousMapToLp_matrixCoeffApproximant
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {models : ι → TauCeti.IrrepModel ℂ G}
    (γ : ι → ℝ) (s : ℝ) {n : ℕ} (M : ℝ)
    (σ : Fin n → ι)
    (i : ∀ ℓ, Fin (models (σ ℓ)).dim)
    (j : ∀ ℓ, Fin (models (σ ℓ)).dim)
    (e : Fin n → A) :
    continuousMapToLp 2 (matrixCoeffApproximant γ s M σ i j e) =
      ((M / (n : ℝ) : ℝ) : ℂ) •
        ∑ ℓ : Fin n, continuousMapToLp 2 (matrixCoeffAtom γ s (σ ℓ) (i ℓ) (j ℓ) (e ℓ)) := by
  have hcont :
      matrixCoeffApproximant γ s M σ i j e =
        ((M / (n : ℝ) : ℝ) : ℂ) •
          ∑ ℓ : Fin n, matrixCoeffAtom γ s (σ ℓ) (i ℓ) (j ℓ) (e ℓ) := by
    ext x; simp [matrixCoeffApproximant_apply, matrixCoeffAtom_apply]
  rw [hcont, continuousMapToLp_smul, continuousMapToLp_sum]

section Barycenter

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [CompleteSpace A] {models : ι → TauCeti.IrrepModel ℂ G} {γ : ι → ℝ} {s : ℝ}

private noncomputable def continuousMapToLpTwoCLM :
    C(G, A) →L[ℂ] MeasureTheory.Lp A 2 (TauCeti.haarProb G) :=
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  LinearMap.mkContinuous
    { toFun := continuousMapToLp 2
      map_add' := continuousMapToLp_add 2
      map_smul' := continuousMapToLp_smul 2 }
    1 (fun f ↦ (norm_continuousMapToLp_le 2 f).trans_eq (one_mul _).symm)

omit [CompleteSpace A] in
private theorem continuousMapToLpTwoCLM_apply (f : C(G, A)) :
    continuousMapToLpTwoCLM (G := G) (A := A) f = continuousMapToLp 2 f := rfl

private noncomputable def barronCoeffUnit
    (f : SpectralBarronSpace models γ s A)
    (k : Σ σ : ι, Fin (models σ).dim × Fin (models σ).dim) : A :=
  let c := fourierCoeffBasis f.toLp (models k.1) k.2.1 k.2.2
  @ite A (c = 0) (Classical.propDecidable _) 0 ((‖c‖⁻¹ : ℂ) • c)

private theorem norm_barronCoeffUnit_le_one
    (f : SpectralBarronSpace models γ s A)
    (k : Σ σ : ι, Fin (models σ).dim × Fin (models σ).dim) :
    ‖barronCoeffUnit f k‖ ≤ 1 := by
  classical
  dsimp only [barronCoeffUnit]
  split_ifs with hc
  · simp
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc)]

private theorem norm_smul_barronCoeffUnit
    (f : SpectralBarronSpace models γ s A)
    (k : Σ σ : ι, Fin (models σ).dim × Fin (models σ).dim) :
    (‖fourierCoeffBasis f.toLp (models k.1) k.2.1 k.2.2‖ : ℂ) • barronCoeffUnit f k =
      fourierCoeffBasis f.toLp (models k.1) k.2.1 k.2.2 := by
  classical
  dsimp only [barronCoeffUnit]
  split_ifs with hc
  · simp [hc]
  · rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc)), one_smul]

private noncomputable def barronBarycenterWeight
    (f : SpectralBarronSpace models γ s A)
    (k : Σ σ : ι, Fin (models σ).dim × Fin (models σ).dim) : ℝ :=
  ‖f‖⁻¹ * (((models k.1).dim : ℝ) * barronWeight γ s k.1 *
    ‖fourierCoeffBasis f.toLp (models k.1) k.2.1 k.2.2‖)

private theorem barronBarycenterWeight_nonneg
    (f : SpectralBarronSpace models γ s A)
    (k : Σ σ : ι, Fin (models σ).dim × Fin (models σ).dim) :
    0 ≤ barronBarycenterWeight f k :=
  mul_nonneg (inv_nonneg.mpr (SpectralBarronSpace.norm_nonneg' f))
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (barronWeight_pos γ s k.1).le) (norm_nonneg _))

private theorem summable_barronBarycenterWeight (f : SpectralBarronSpace models γ s A) :
    Summable (barronBarycenterWeight f) :=
  ((memSpectralBarronSpace_iff_summable models γ s f.toLp).mp f.property).mul_left ‖f‖⁻¹

private theorem tsum_barronBarycenterWeight
    (f : SpectralBarronSpace models γ s A) (hf_pos : 0 < ‖f‖) :
    ∑' k, barronBarycenterWeight f k = 1 := by
  unfold barronBarycenterWeight
  rw [tsum_mul_left, ← SpectralBarronSpace.norm_eq_tsum f, inv_mul_cancel₀ hf_pos.ne']

private theorem norm_barronCoeffUnit_eq_one_of_pos
    (f : SpectralBarronSpace models γ s A)
    {k : Σ σ : ι, Fin (models σ).dim × Fin (models σ).dim}
    (hk : 0 < barronBarycenterWeight f k) : ‖barronCoeffUnit f k‖ = 1 := by
  classical
  have hc_ne : fourierCoeffBasis f.toLp (models k.1) k.2.1 k.2.2 ≠ 0 := fun hc0 ↦ by
    simp [barronBarycenterWeight, hc0] at hk
  dsimp only [barronCoeffUnit]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc_ne, norm_smul, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc_ne)]

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [CompleteSpace A] in
private theorem inner_rep_inv_basis_eq_matrixCoeffEntry
    (m : TauCeti.IrrepModel ℂ G) (a b : Fin m.dim) (x : G) :
    ⟪m.rep x⁻¹ (m.basis a), m.basis b⟫_ℂ = matrixCoeffEntry m a b x := by
  rw [← m.isUnitary.adjoint_eq_inv, ContinuousLinearMap.adjoint_inner_left,
    matrixCoeffEntry_apply]

private theorem hasSum_barycenter_toLpTwo
    (hs : 0 ≤ s) (f : SpectralBarronSpace models γ s A) :
    HasSum
      (fun k : Σ σ : ι, Fin (models σ).dim × Fin (models σ).dim ↦
        (barronBarycenterWeight f k : ℂ) •
          continuousMapToLp 2 (matrixCoeffAtom γ s k.1 k.2.1 k.2.2 (barronCoeffUnit f k)))
      ((‖f‖⁻¹ : ℂ) • f.toLpTwo hs) := by
  let φ : AssiamouaSpace models 1 A :=
    ⟨fourierSesqOfLp models f.toLp, f.property.memAssiamouaSpace_one hs⟩
  let a : (Σ σ : ι, Fin (models σ).dim × Fin (models σ).dim) → ℝ :=
    fun k ↦ ((models k.1).dim : ℝ) * barronWeight γ s k.1 *
      ‖fourierCoeffBasis f.toLp (models k.1) k.2.1 k.2.2‖
  let u : (Σ σ : ι, Fin (models σ).dim × Fin (models σ).dim) → C(G, A) :=
    fun k ↦ (a k : ℂ) • matrixCoeffAtom γ s k.1 k.2.1 k.2.2 (barronCoeffUnit f k)
  have ha_sum : Summable a := (memSpectralBarronSpace_iff_summable models γ s f.toLp).mp f.property
  have hcomp_C : CompleteSpace C(G, A) :=
    (ContinuousMap.isometryEquivBoundedOfCompact G A).completeSpace_iff.2 inferInstance
  have hu_norm : Summable fun k ↦ ‖u k‖ := by
    refine ha_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    have ha_nn : 0 ≤ a k :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (barronWeight_pos γ s k.1).le) (norm_nonneg _)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha_nn]
    exact mul_le_of_le_one_right ha_nn
      (norm_matrixCoeffAtom_le γ hs k.1 k.2.1 k.2.2 (norm_barronCoeffUnit_le_one f k))
  have hu_sum : Summable u := hu_norm.of_norm
  have hsum_eq : ∑' k, u k = fourierSynthesisCont φ := by
    ext x
    have hL : (∑' k, u k) x = ∑' k, u k x := by
      simpa only [ContinuousMap.evalCLM_apply] using (ContinuousMap.evalCLM ℂ x).map_tsum hu_sum
    have hu_x_sum : Summable fun k ↦ u k x := (ContinuousMap.evalCLM ℂ x).summable hu_sum
    rw [hL, hu_x_sum.tsum_sigma' (fun _ ↦ Summable.of_finite), fourierSynthesisCont_apply]
    refine tsum_congr fun σ ↦ ?_
    rw [tsum_fintype, CompactGroupHarmonic.vecFourierSynthesis_apply, Finset.sum_singleton,
      Fintype.sum_prod_type, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [u, a, ContinuousMap.smul_apply, matrixCoeffAtom_apply]
    dsimp only [φ]
    rw [inner_rep_inv_basis_eq_matrixCoeffEntry (models σ) c b x,
      fourierSesqOfLp_apply_basis models f.toLp σ b c, smul_smul, smul_smul, smul_smul]
    simp only [Complex.ofReal_mul]
    rw [show (((models σ).dim : ℝ) : ℂ) * (barronWeight γ s σ : ℂ) *
        (‖fourierCoeffBasis f.toLp (models σ) c b‖ : ℂ) * (barronWeight γ (-s) σ : ℂ) *
        matrixCoeffEntry (models σ) c b x =
      ((models σ).dim : ℂ) * matrixCoeffEntry (models σ) c b x *
        ((barronWeight γ s σ : ℂ) * (barronWeight γ (-s) σ : ℂ)) *
        (‖fourierCoeffBasis f.toLp (models σ) c b‖ : ℂ) by push_cast; ring,
      ← Complex.ofReal_mul, barronWeight_mul_neg, Complex.ofReal_one, mul_one,
      ← smul_smul, norm_smul_barronCoeffUnit f ⟨σ, (c, b)⟩, ← smul_smul]
  have hhas_L2 :
      HasSum (fun k ↦ (a k : ℂ) •
          continuousMapToLp 2 (matrixCoeffAtom γ s k.1 k.2.1 k.2.2 (barronCoeffUnit f k)))
        (f.toLpTwo hs) := by
    have hmap := (hsum_eq ▸ hu_sum.hasSum).mapL (continuousMapToLpTwoCLM (G := G) (A := A))
    simpa only [u, continuousMapToLpTwoCLM_apply, map_smul, SpectralBarronSpace.toLpTwo_def]
      using hmap
  refine (hhas_L2.mapL ((‖f‖⁻¹ : ℂ) • ContinuousLinearMap.id ℂ
    (MeasureTheory.Lp A 2 (TauCeti.haarProb G)))).congr_fun fun k ↦ ?_
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_smul, barronBarycenterWeight, a,
    Complex.ofReal_mul, Complex.ofReal_inv]

end Barycenter

end MatrixCoeffApproximants

/-! ### Theorem 4.1: Barron-type approximation in `L²(G, A)` -/

section BarronApproximation

private theorem nonempty_of_isIrrepSkeleton
    {G ι : Type*} [Group G] [TopologicalSpace G]
    {models : ι → TauCeti.IrrepModel ℂ G} (hskel : TauCeti.IsIrrepSkeleton models) :
    Nonempty ι := by
  let π := ContRepresentation.trivial ℂ G (EuclideanSpace ℂ (Fin 1))
  have hirr : π.toRepresentation.IsIrreducible :=
    Representation.isIrreducible_of_finrank_eq_one _ (by simp)
  obtain ⟨i, _⟩ :=
    hskel.exists_congr_eq 1 π continuous_const ContRepresentation.isUnitary_trivial hirr
  exact ⟨i⟩

private theorem exists_unit_vector {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [Nontrivial A] : ∃ e : A, ‖e‖ = 1 := by
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  refine ⟨(‖a‖⁻¹ : ℂ) • a, ?_⟩
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg a),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]

private theorem barron_approx_zero_case
    {G ι A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A] [Nontrivial A]
    {models : ι → TauCeti.IrrepModel ℂ G} (hskel : TauCeti.IsIrrepSkeleton models)
    {γ : ι → ℝ} {s : ℝ} (hs : 0 ≤ s) {n : ℕ} (C : ℝ)
    (f : SpectralBarronSpace models γ s A) (hf0 : f.toLp = 0) :
    ∃ (σ : Fin n → ι) (i : ∀ ℓ, Fin (models (σ ℓ)).dim)
      (j : ∀ ℓ, Fin (models (σ ℓ)).dim) (e : Fin n → A), (∀ ℓ, ‖e ℓ‖ = 1) ∧
        ‖f.toLpTwo hs - continuousMapToLp 2 (matrixCoeffApproximant γ s ‖f‖ σ i j e)‖ ≤
          C * ‖f‖ / Real.sqrt n := by
  obtain ⟨σ₀⟩ := nonempty_of_isIrrepSkeleton hskel
  obtain ⟨u, hu⟩ := exists_unit_vector (A := A)
  let i₀ : Fin (models σ₀).dim := ⟨0, (models σ₀).dim_pos⟩
  have : Fact (TauCeti.IsIrrepSkeleton models) := ⟨hskel⟩
  have hf_eq0 : f = 0 := SpectralBarronSpace.ext hf0
  have hnorm0 : ‖f‖ = 0 := by rw [hf_eq0, norm_zero]
  have htoLp0 : f.toLpTwo hs = 0 :=
    Lp.ext ((f.coeFn_toLpTwo hskel hs).trans (by
      filter_upwards [Lp.coeFn_zero A 1 (TauCeti.haarProb G),
        Lp.coeFn_zero A 2 (TauCeti.haarProb G)] with x h1 h2
      rw [hf0] at *; exact h1.trans h2.symm))
  refine ⟨fun _ ↦ σ₀, fun _ ↦ i₀, fun _ ↦ i₀, fun _ ↦ u, fun _ ↦ hu, ?_⟩
  have happrox0 :
      continuousMapToLp 2 (matrixCoeffApproximant (models := models) (n := n) γ s ‖f‖
        (fun _ ↦ σ₀) (fun _ ↦ i₀) (fun _ ↦ i₀) (fun _ ↦ u)) = 0 := by
    rw [continuousMapToLp_matrixCoeffApproximant, hnorm0]; simp
  rw [htoLp0, happrox0, hnorm0, sub_zero, norm_zero, mul_zero, zero_div]

private theorem barron_approx_from_maurey
    {G ι A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A]
    {models : ι → TauCeti.IrrepModel ℂ G} {γ : ι → ℝ} {s : ℝ} {n : ℕ}
    (hs : 0 ≤ s) {f : SpectralBarronSpace models γ s A} (hf_pos : 0 < ‖f‖) {C : ℝ}
    (ω : Fin n → Σ σ : ι, Fin (models σ).dim × Fin (models σ).dim)
    (hω_pos : ∀ ℓ, 0 < barronBarycenterWeight f (ω ℓ))
    (hω_le :
      ‖((n : ℝ)⁻¹ : ℂ) • ∑ ℓ : Fin n,
          continuousMapToLp 2
            (matrixCoeffAtom γ s (ω ℓ).1 (ω ℓ).2.1 (ω ℓ).2.2 (barronCoeffUnit f (ω ℓ))) -
          (‖f‖⁻¹ : ℂ) • f.toLpTwo hs‖ ≤ C / Real.sqrt n) :
    ∃ (σ : Fin n → ι) (i : ∀ ℓ, Fin (models (σ ℓ)).dim)
      (j : ∀ ℓ, Fin (models (σ ℓ)).dim) (e : Fin n → A), (∀ ℓ, ‖e ℓ‖ = 1) ∧
        ‖f.toLpTwo hs - continuousMapToLp 2 (matrixCoeffApproximant γ s ‖f‖ σ i j e)‖ ≤
          C * ‖f‖ / Real.sqrt n := by
  refine ⟨fun ℓ ↦ (ω ℓ).1, fun ℓ ↦ (ω ℓ).2.1, fun ℓ ↦ (ω ℓ).2.2,
    fun ℓ ↦ barronCoeffUnit f (ω ℓ),
    fun ℓ ↦ norm_barronCoeffUnit_eq_one_of_pos f (hω_pos ℓ), ?_⟩
  rw [continuousMapToLp_matrixCoeffApproximant]
  have hdiff :
      f.toLpTwo hs - ((‖f‖ / (n : ℝ) : ℝ) : ℂ) • ∑ ℓ : Fin n,
          continuousMapToLp 2
            (matrixCoeffAtom γ s (ω ℓ).1 (ω ℓ).2.1 (ω ℓ).2.2 (barronCoeffUnit f (ω ℓ))) =
        -((‖f‖ : ℂ) • (((n : ℝ)⁻¹ : ℂ) • ∑ ℓ : Fin n,
            continuousMapToLp 2
              (matrixCoeffAtom γ s (ω ℓ).1 (ω ℓ).2.1 (ω ℓ).2.2 (barronCoeffUnit f (ω ℓ))) -
            (‖f‖⁻¹ : ℂ) • f.toLpTwo hs)) := by
    rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hf_pos.ne'),
      one_smul, Complex.ofReal_div, Complex.ofReal_natCast, div_eq_mul_inv, neg_sub]
  rw [hdiff, norm_neg, norm_smul, Complex.norm_real, Real.norm_of_nonneg hf_pos.le]
  exact (mul_le_mul_of_nonneg_left hω_le hf_pos.le).trans_eq (by ring)

private theorem lpTwoToOne_injective_approx
    {G A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup A] :
    Function.Injective (lpTwoToOne (G := G) (A := A)) := by
  intro f g hfg
  refine Lp.ext ?_
  filter_upwards [coeFn_lpTwoToOne f, coeFn_lpTwoToOne g] with x hf hg
  have hfx : (lpTwoToOne f : G → A) x = (lpTwoToOne g : G → A) x := by rw [hfg]
  exact hf.symm.trans (hfx.trans hg)

/-- **Theorem 4.1 (`\label{thm:main}`, nonzero case without `[Nontrivial A]` or
`[SeparableSpace A]`)**: for any nonzero `f ∈ 𝔅^s_γ(G, A)` (`s ≥ 0`) valued in a complex Hilbert
space `A` and any `n > 0`, there exist `n`-term matrix-coefficient indices and unit vectors
`e_1, ..., e_n ∈ A` achieving `L²(G, A)`-error at most `‖f‖_{𝔅^s_γ} / √n`. -/
theorem barron_approx_of_ne_zero
    {G ι A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A]
    {models : ι → TauCeti.IrrepModel ℂ G} (hskel : TauCeti.IsIrrepSkeleton models)
    {γ : ι → ℝ} {s : ℝ} (hs : 0 ≤ s) {n : ℕ} (hn : 0 < n)
    (f : SpectralBarronSpace models γ s A) (hf_ne : f.toLp ≠ 0) :
    ∃ (σ : Fin n → ι) (i : ∀ ℓ, Fin (models (σ ℓ)).dim)
      (j : ∀ ℓ, Fin (models (σ ℓ)).dim) (e : Fin n → A), (∀ ℓ, ‖e ℓ‖ = 1) ∧
        ‖f.toLpTwo hs - continuousMapToLp 2 (matrixCoeffApproximant γ s ‖f‖ σ i j e)‖ ≤
          ‖f‖ / Real.sqrt n := by
  have : Fact (TauCeti.IsIrrepSkeleton models) := ⟨hskel⟩
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr (fun h0 ↦ hf_ne (congrArg SpectralBarronSpace.toLp h0))
  obtain ⟨ω, hω_pos, hω_le⟩ :=
    maurey_hilbert_approx (barronBarycenterWeight_nonneg f) (summable_barronBarycenterWeight f)
      (tsum_barronBarycenterWeight f hf_pos)
      (fun k ↦ norm_continuousMapToLp_matrixCoeffAtom_le γ hs k.1 k.2.1 k.2.2
        (norm_barronCoeffUnit_le_one f k))
      (hasSum_barycenter_toLpTwo hs f) hn
  simpa only [one_mul] using barron_approx_from_maurey hs hf_pos ω hω_pos hω_le

/-- **Theorem 4.1 (`\label{thm:main}`, Section 4, lines 492--505)**: for any compact Hausdorff
group `G`, nontrivial complex Hilbert space `A` (generalizing the paper's separability assumption),
`f ∈ 𝔅^s_γ(G, A)` with `s ≥ 0`, and `n > 0`, there exist `n`-term matrix-coefficient indices
`(σ_ℓ, i_ℓ, j_ℓ)` and unit vectors `e_1, ..., e_n ∈ A` such that the approximant
`f_n = matrixCoeffApproximant γ s ‖f‖ σ i j e` satisfies `‖f - f_n‖_{L²(G, A)} ≤
  ‖f‖_{𝔅^s_γ} / √n`. -/
theorem barron_approx
    {G ι A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A] [Nontrivial A]
    {models : ι → TauCeti.IrrepModel ℂ G} (hskel : TauCeti.IsIrrepSkeleton models)
    {γ : ι → ℝ} {s : ℝ} (hs : 0 ≤ s) {n : ℕ} (hn : 0 < n)
    (f : SpectralBarronSpace models γ s A) :
    ∃ (σ : Fin n → ι) (i : ∀ ℓ, Fin (models (σ ℓ)).dim)
      (j : ∀ ℓ, Fin (models (σ ℓ)).dim) (e : Fin n → A), (∀ ℓ, ‖e ℓ‖ = 1) ∧
        ‖f.toLpTwo hs - continuousMapToLp 2 (matrixCoeffApproximant γ s ‖f‖ σ i j e)‖ ≤
          ‖f‖ / Real.sqrt n := by
  by_cases hf0 : f.toLp = 0
  · simpa only [one_mul] using barron_approx_zero_case hskel hs 1 f hf0
  · exact barron_approx_of_ne_zero hskel hs hn f hf0

/-- **Theorem 4.1 directly on `L²(G, A)`**: for `f ∈ L²(G, A)` with
`MemSpectralBarronSpace models γ s (lpTwoToOne f)` (`s ≥ 0`) and `n > 0`, there exist `n`-term
matrix-coefficient indices and unit vectors `e_1, ..., e_n ∈ A` approximating `f` in `L²(G, A)`
with error at most `‖f‖_{𝔅^s_γ} / √n`. -/
theorem barron_approx_lp
    {G ι A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A] [Nontrivial A]
    {models : ι → TauCeti.IrrepModel ℂ G} (hskel : TauCeti.IsIrrepSkeleton models)
    {γ : ι → ℝ} {s : ℝ} (hs : 0 ≤ s) {n : ℕ} (hn : 0 < n)
    (f : MeasureTheory.Lp A 2 (TauCeti.haarProb G))
    (hf : MemSpectralBarronSpace models γ s (lpTwoToOne f)) :
    let fB : SpectralBarronSpace models γ s A := ⟨lpTwoToOne f, hf⟩
    ∃ (σ : Fin n → ι) (i : ∀ ℓ, Fin (models (σ ℓ)).dim)
      (j : ∀ ℓ, Fin (models (σ ℓ)).dim) (e : Fin n → A), (∀ ℓ, ‖e ℓ‖ = 1) ∧
        ‖f - continuousMapToLp 2 (matrixCoeffApproximant γ s ‖fB‖ σ i j e)‖ ≤
          ‖fB‖ / Real.sqrt n := by
  intro fB
  have hfeq : fB.toLpTwo hs = f := lpTwoToOne_injective_approx (fB.lpTwoToOne_toLpTwo hskel hs)
  simpa only [hfeq] using barron_approx hskel hs hn fB

end BarronApproximation

/-! ### Pisier symmetrization extension to Banach spaces of Rademacher type 2 (Remark 4.2(ii)) -/

section RademacherType2

/-- If `B` has Rademacher type `2` with constant `C`, then `L²(G, B)` also has Rademacher type `2`
with the same constant `C`. -/
theorem IsRademacherType2.lp_two
    {G B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup B] [NormedSpace ℂ B] {C : ℝ} (hB : IsRademacherType2 B C) :
    IsRademacherType2 (MeasureTheory.Lp B 2 (TauCeti.haarProb G)) C :=
  hB.lp_two_measure

/-- **Pisier's symmetrized Rademacher type-2 Banach space extension** (related to Remark 4.2(ii),
lines 542--553): for a complex Banach space `B` satisfying `IsRademacherType2 B C`, every
`f ∈ 𝔅^s_γ(G, B)` (`s ≥ 0`) and `n > 0` admit an `n`-term matrix-coefficient approximant `f_n`
with `‖f - f_n‖_{L²(G, B)} ≤ 2 * C * ‖f‖_{𝔅^s_γ} / √n`.

Note: Under the standard Rademacher type-2 constant `C` (`IsRademacherType2 B C`), Pisier's
symmetrization over independent copies `(ω, ω')` inherently introduces an explicit factor `2`,
rather than the unproved `1 * T_2(B)` constant written in the prose Remark 4.2(ii). When `B = A`
is Hilbert, the centered variance identity in `barron_approx` avoids symmetrization and achieves
`‖f‖ / √n`. -/
theorem pisier_barron_approx_rademacherType2
    {G ι B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B] [Nontrivial B]
    {models : ι → TauCeti.IrrepModel ℂ G} (hskel : TauCeti.IsIrrepSkeleton models)
    {γ : ι → ℝ} {s : ℝ} (hs : 0 ≤ s) {n : ℕ} (hn : 0 < n)
    {C : ℝ} (hB : IsRademacherType2 B C) (f : SpectralBarronSpace models γ s B) :
    ∃ (σ : Fin n → ι) (i : ∀ ℓ, Fin (models (σ ℓ)).dim)
      (j : ∀ ℓ, Fin (models (σ ℓ)).dim) (e : Fin n → B), (∀ ℓ, ‖e ℓ‖ = 1) ∧
        ‖f.toLpTwo hs - continuousMapToLp 2 (matrixCoeffApproximant γ s ‖f‖ σ i j e)‖ ≤
          2 * C * ‖f‖ / Real.sqrt n := by
  by_cases hf0 : f.toLp = 0
  · exact barron_approx_zero_case hskel hs (2 * C) f hf0
  · have : Fact (TauCeti.IsIrrepSkeleton models) := ⟨hskel⟩
    have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr (fun h0 ↦ hf0 (congrArg SpectralBarronSpace.toLp h0))
    obtain ⟨ω, hω_pos, hω_le⟩ :=
      maurey_rademacherType2_approx (hB.lp_two (G := G))
        (barronBarycenterWeight_nonneg f) (summable_barronBarycenterWeight f)
        (tsum_barronBarycenterWeight f hf_pos)
        (fun k ↦ norm_continuousMapToLp_matrixCoeffAtom_le γ hs k.1 k.2.1 k.2.2
          (norm_barronCoeffUnit_le_one f k))
        (hasSum_barycenter_toLpTwo hs f) hn
    exact barron_approx_from_maurey hs hf_pos ω hω_pos hω_le

end RademacherType2

/-! ### Standing-hypothesis non-vacuity witness -/

section NonVacuity

/-- **Standing-hypothesis non-vacuity witness for `barron_approx`**: on the compact Hausdorff
group `𝕋 = Multiplicative (AddCircle (1 : ℝ))` with `models = TauCeti.fourierIrrepModel (1 : ℝ)`,
`A = ℂ`, strictly positive weight `γ(k) = |k| + 1 > 0`, `s = 1 ≥ 0`, and `n = 1 > 0`, all
standing and local hypotheses of Theorem 4.1 hold simultaneously for a nonzero function
`f ∈ 𝔅^s_γ(𝕋, ℂ)` with `0 < ‖f‖`. -/
theorem nonvacuity_barron_approx :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : CompactSpace G) (_ : MeasurableSpace G) (_ : BorelSpace G)
      (ι : Type) (models : ι → TauCeti.IrrepModel ℂ G)
      (hskel : TauCeti.IsIrrepSkeleton models) (γ : ι → ℝ) (s : ℝ) (n : ℕ),
      Nontrivial G ∧ Nontrivial ι ∧ (∀ σ, 0 < γ σ) ∧ 0 ≤ s ∧ 0 < n ∧
        TopologicalSpace.SeparableSpace ℂ ∧ Nontrivial ℂ ∧
        ∃ f : SpectralBarronSpace models γ s ℂ,
          have : Fact (TauCeti.IsIrrepSkeleton models) := ⟨hskel⟩
          f.toLp ≠ 0 ∧ f ≠ 0 ∧ 0 < ‖f‖ := by
  classical
  let G : Type := Multiplicative (AddCircle (1 : ℝ))
  let models : ℤ → TauCeti.IrrepModel ℂ G := TauCeti.fourierIrrepModel (1 : ℝ)
  let γ : ℤ → ℝ := fun k ↦ (|k| : ℝ) + 1
  have hskel : TauCeti.IsIrrepSkeleton models := TauCeti.isIrrepSkeleton_fourierIrrepModel (1 : ℝ)
  have hG_nontriv : Nontrivial G := by
    refine ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd ((1 / 2 : ℝ) : AddCircle (1 : ℝ)), ?_⟩⟩
    intro h
    have hq : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := (Multiplicative.ofAdd.injective h).symm
    rw [QuotientAddGroup.eq_zero_iff] at hq
    obtain ⟨m, hm⟩ := hq
    simp only [zsmul_eq_mul, mul_one] at hm
    have hm_abs : ((Int.natAbs m : ℕ) : ℝ) < 1 := by
      have h1 : (m : ℝ) = 1 / 2 := hm
      simpa [Int.cast_abs, h1] using (by norm_num : |(1 / 2 : ℝ)| < 1)
    have hm0 : m = 0 := Int.natAbs_eq_zero.mp (Nat.lt_one_iff.mp (by exact_mod_cast hm_abs))
    rw [hm0] at hm; norm_num at hm
  let φ₀ : CoeffFamily models ℂ := fun k _ _ ↦ if k = 0 then 1 else 0
  have hS0 : MemAssiamouaSpace models 1 (sesqOfCoeffFamily models ℂ φ₀) := by
    rw [memAssiamouaSpace_one_iff_summable]
    let heqv : ℤ ≃ Σ k : ℤ, Fin (models k).dim × Fin (models k).dim :=
      { toFun := fun k ↦ ⟨k, ⟨0, (models k).dim_pos⟩, ⟨0, (models k).dim_pos⟩⟩
        invFun := fun x ↦ x.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨k, a, b⟩ ↦ by
          have : Subsingleton (Fin (models k).dim) :=
            (finCongr (TauCeti.fourierIrrepModel_dim (1 : ℝ) k)).subsingleton
          obtain rfl : a = ⟨0, (models k).dim_pos⟩ := Subsingleton.elim _ _
          obtain rfl : b = ⟨0, (models k).dim_pos⟩ := Subsingleton.elim _ _
          rfl }
    rw [← heqv.summable_iff]
    refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    simp only [Finset.mem_singleton] at hk
    have hfst : (heqv k).1 = k := rfl
    simp [sesqOfCoeffFamily_apply_basis, hfst, φ₀, hk]
  let φ : AssiamouaSpace models 1 ℂ := ⟨sesqOfCoeffFamily models ℂ φ₀, hS0⟩
  let fLp : MeasureTheory.Lp ℂ 1 (TauCeti.haarProb G) :=
    continuousMapToLp 1 (fourierSynthesisCont φ)
  have hf_coeff : ∀ k a b, fourierCoeffBasis fLp (models k) a b = φ₀ k a b := fun k a b ↦ by
    rw [fourierCoeffBasis_toLp_fourierSynthesisCont hskel φ k a b]
    exact sesqOfCoeffFamily_apply_basis models ℂ φ₀ k b a
  have hf_mem : MemSpectralBarronSpace models γ 1 fLp := by
    rw [memSpectralBarronSpace_iff_summable]
    refine (((memAssiamouaSpace_one_iff_summable _).mp hS0).mul_left (barronWeight γ 1 0)).congr
      fun x ↦ ?_
    rw [sesqOfCoeffFamily_apply_basis, hf_coeff]
    by_cases hx0 : x.1 = 0
    · simp only [φ₀, hx0, ↓reduceIte, norm_one, mul_one]; ring
    · simp [φ₀, hx0]
  let f : SpectralBarronSpace models γ 1 ℂ := ⟨fLp, hf_mem⟩
  have hf_lp_ne : f.toLp ≠ 0 := by
    intro h0
    let z0 : Fin (models 0).dim := ⟨0, (models 0).dim_pos⟩
    have hc := fourierCoeffBasis_zero (G := G) (A := ℂ) (models 0) z0 z0
    have h1 : fourierCoeffBasis f.toLp (models 0) z0 z0 = 1 := by
      change fourierCoeffBasis fLp (models 0) z0 z0 = 1
      rw [hf_coeff]; simp [φ₀]
    rw [h0, hc] at h1
    exact zero_ne_one h1
  have : Fact (TauCeti.IsIrrepSkeleton models) := ⟨hskel⟩
  have hf_ne : f ≠ 0 := fun h0 ↦ hf_lp_ne (congrArg SpectralBarronSpace.toLp h0)
  refine ⟨G, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ℤ, models, hskel, γ, 1, 1, hG_nontriv, inferInstance,
    fun k ↦ by dsimp only [γ]; positivity, zero_le_one, one_pos, inferInstance, inferInstance,
    f, hf_lp_ne, hf_ne, norm_pos_iff.mpr hf_ne⟩

end NonVacuity

end Papers.arxiv_2512_12382
