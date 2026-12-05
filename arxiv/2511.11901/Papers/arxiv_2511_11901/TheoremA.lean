module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kostiantyn Drach, Kateryna Tatarko, "A
   solution to Bezdek’s conjecture", arXiv:2511.11901v2, https://arxiv.org/abs/2511.11901v2, DOI:
   https://doi.org/10.1090/proc/17860. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11901.VoronoiMeanWidth

/-!
# Theorem A: Reverse Inradius Inequality for Mean Width

Proof of Theorem A (`\label{Thm:Main}`) of K. Drach and K. Tatarko, *A solution to Bezdek's
conjecture* (`BezdekConjecture.tex`, Section 1 and Section 3):
among all $\lambda$-convex bodies in $\mathbb{R}^n$ (`2 ≤ n`, `0 < lam`) of a fixed inradius, the
$\lambda$-convex lens uniquely maximizes $V_1$ and the mean width.

## Main declarations

- `reverse_inradius_meanWidth`: Theorem A in `intrinsicVolume 1` form, with equality iff
  `IsLambdaLens lam K`.
- `meanWidth_le_of_isLambdaLens`: Theorem A in `meanWidth` form, with equality iff
  `IsLambdaLens lam K`.
- `equilateral_finTwo_strict_witness`: planar strictness witness on the equilateral $1$-convex
  triangle.

## Source correspondence

Source paper: `BezdekConjecture.tex`, Theorem A (`\label{Thm:Main}`,
lines 218–227 and lines 393–452).

-/
public section
noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2511_11901

section WithDim

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "S₁" => Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1

/-! ### Private Helpers -/

private lemma continuous_innerSupportFun_sphere (K : ConvexBody E) :
    Continuous fun u : S₁ ↦ K.innerSupportFun u.1 :=
  (K.continuous_supportFun_closedBall.comp (Continuous.subtype_mk
    ((InnerProductSpace.toDual ℝ _).continuous.comp continuous_subtype_val)
    fun u ↦ by simp [norm_eq_of_mem_sphere u])).congr
    fun u ↦ (K.innerSupportFun_eq_supportFun_toDual u.1).symm

private lemma integrable_sphere_of_continuous {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {μ : Measure V} [IsFiniteMeasure μ.toSphere] {f : Metric.sphere (0 : V) 1 → ℝ}
    (hf : Continuous f) : Integrable f μ.toSphere :=
  let _ : CompactSpace (Metric.sphere (0 : V) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)


/-! ### Section 2: Reverse Inradius Inequality for Mean Width (`\label{Thm:Main}`) -/

private lemma reverse_inradius_intrinsicVolume_one (hn : 2 ≤ n) {K L : ConvexBody E}
    (hK : IsLambdaConvexBody 1 K) (hL : IsLambdaLens 1 L) (hinr : inradius K = inradius L) :
    K.intrinsicVolume 1 ≤ L.intrinsicVolume 1 ∧
      (K.intrinsicVolume 1 = L.intrinsicVolume 1 ↔ IsLambdaLens 1 K) := by
  have hd : 2 ≤ Module.finrank ℝ E := by rw [finrank_euclideanSpace_fin]; exact hn
  obtain ⟨hr0, hr_div1⟩ := inradius_pos_and_le_one_div hn zero_lt_one hK
  have hr : inradius K ≤ 1 := by simpa using hr_div1
  obtain ⟨hrL0, hrL1, oL, eL, hL_eq⟩ := exists_lensBody_of_isLambdaLens (by omega) zero_lt_one hL
  set r := inradius K
  have hL_v1 : L.intrinsicVolume 1 =
      (lensBody 1 0 eL r zero_lt_one hr0 hr_div1).intrinsicVolume 1 := by
    rw [hL_eq]; refine (intrinsicVolume_one_lensBody_eq hn hrL0 hrL1 oL 0 eL eL).trans ?_
    congr 1; apply SetLike.coe_injective; simp [coe_lensBody, r, hinr]
  rcases hr.eq_or_lt with hr_eq1 | hr_lt1
  · obtain ⟨⟨oK, hK_ball⟩, hK_lens⟩ :=
      eq_closedBall_of_inradius_eq_one_div hn zero_lt_one hK (by simpa using hr_eq1)
    have hK_eq : K = oK +ᵥ lensBody 1 0 eL r zero_lt_one hr0 hr_div1 := by
      apply SetLike.coe_injective; rw [hK_ball, ConvexBody.coe_vadd, coe_lensBody]
      ext x; simp [r, hr_eq1, Metric.mem_closedBall, dist_eq_norm]
    have heq : K.intrinsicVolume 1 = L.intrinsicVolume 1 := by
      rw [hL_v1, hK_eq, ConvexBody.intrinsicVolume_vadd]
    exact ⟨heq.le, ⟨fun _ ↦ hK_lens, fun _ ↦ heq⟩⟩
  · obtain ⟨_, oK, _, hball⟩ := exists_inscribed_ball (by omega) hK.1
    let K₀ : ConvexBody E := (-oK) +ᵥ K
    have hK₀ : IsLambdaConvexBody 1 K₀ := (isLambdaConvexBody_vadd_iff (-oK) K).mpr hK
    have hinr₀ : inradius K₀ = r := inradius_vadd (-oK) K
    have hball₀ : Metric.closedBall (0 : E) r ⊆ (K₀ : Set E) := fun x hx ↦ by
      rw [ConvexBody.coe_vadd, Set.mem_vadd_set]
      exact ⟨x + oK, hball (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx), by simp⟩
    have hK₀_v1 : K₀.intrinsicVolume 1 = K.intrinsicVolume 1 :=
      ConvexBody.intrinsicVolume_vadd 1 (-oK) K
    obtain ⟨T, hT_fr, hT_ne, _, hT_hemi⟩ := SpaceForm.exists_finset_touching_euclidean (by omega)
      K₀.isCompact hr0 hball₀ (hinr₀.symm.trans (inradius_def K₀))
    have hK₀_sub : (K₀ : Set E) ⊆ ⋂ q ∈ T, Metric.closedBall (-(1 - r) • q.1) 1 := by
      intro x hx; simp only [Set.mem_iInter]; intro q hq
      exact subset_tangentBall_of_mem_frontier hn hr0 hr hK₀ hball₀
        (by simpa only [zero_add] using hT_fr q hq) hx
    let Ktilde : ConvexBody E :=
      { carrier := ⋂ q ∈ T, Metric.closedBall (-(1 - r) • q.1) 1
        convex' := convex_iInter fun _ ↦ convex_iInter fun _ ↦ convex_closedBall _ _
        isCompact' := by
          obtain ⟨q₀, hq₀⟩ := hT_ne
          exact (isCompact_closedBall _ 1).of_isClosed_subset
            (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ Metric.isClosed_closedBall)
            (Set.iInter₂_subset q₀ hq₀)
        nonempty' := let ⟨x₀, hx₀⟩ := K₀.nonempty; ⟨x₀, hK₀_sub hx₀⟩ }
    have hK₀_le : K₀ ≤ Ktilde := SetLike.coe_subset_coe.mp hK₀_sub
    have hKtilde_int : (interior (Ktilde : Set E)).Nonempty := hK₀.1.mono (interior_mono hK₀_sub)
    let L₀ := lensBody 1 0 eL r zero_lt_one hr0 hr_div1
    have hKtilde_le : ∫ u : S₁, Ktilde.innerSupportFun u.1 ∂(volume : Measure E).toSphere ≤
        ∫ u : S₁, lensSupportProfile r (Metric.sphereSetDist T u)
          ∂(volume : Measure E).toSphere := by
      have hcont_prof : Continuous fun u : S₁ ↦ lensSupportProfile r (Metric.sphereSetDist T u) :=
        (continuousOn_lensSupportProfile hr0.le hr).comp_continuous
          (Metric.continuous_sphereSetDist T) fun u ↦ ⟨Metric.sphereSetDist_nonneg T u,
            Metric.sphereSetDist_le_pi_div_two_of_not_subset_openHemisphere hT_hemi u⟩
      refine integral_mono
        (integrable_sphere_of_continuous (continuous_innerSupportFun_sphere Ktilde))
        (integrable_sphere_of_continuous hcont_prof) fun u ↦ ?_
      have hu_mem : u ∈ ⋃ p ∈ T, Metric.sphericalVoronoiCell T p := by
        rw [Metric.biUnion_sphericalVoronoiCell_eq_univ hT_ne]; exact Set.mem_univ u
      obtain ⟨p, hp, hup⟩ := Set.mem_iUnion₂.mp hu_mem
      have hue : 0 ≤ ⟪u.1, p.1⟫ :=
        Metric.mem_closedHemisphere.mp (sphericalVoronoiCell_subset_closedHemisphere hT_hemi p hup)
      calc Ktilde.innerSupportFun u.1
          ≤ lensSupportProfile r (Metric.sphericalDist u p) :=
            innerSupportFun_le_lensSupportProfile_of_subset_iInter hr0 hr hT_hemi Subset.rfl hp hue
        _ = lensSupportProfile r (Metric.sphereSetDist T u) := by
            rw [Metric.mem_sphericalVoronoiCell.mp hup]
    have hprof_le : ∫ u : S₁, lensSupportProfile r (Metric.sphereSetDist T u)
          ∂(volume : Measure E).toSphere ≤
        ∫ u : S₁, lensSupportProfile r (Metric.antipodalDist eL u)
          ∂(volume : Measure E).toSphere :=
      Metric.integral_sphereSetDist_le_antipodalDist hd hT_ne hT_hemi eL
        (monotoneOn_lensSupportProfile hr0 hr)
    have hL₀_eq : ∫ u : S₁, lensSupportProfile r (Metric.antipodalDist eL u)
          ∂(volume : Measure E).toSphere =
        ∫ u : S₁, L₀.innerSupportFun u.1 ∂(volume : Measure E).toSphere :=
      integral_congr_ae (ae_of_all _ fun u ↦
        (innerSupportFun_lensBody_zero zero_lt_one hr0 hr_div1 eL u).symm)
    have hc_nn : 0 ≤ 1 / ConvexBody.unitBallVol (n - 1) :=
      one_div_nonneg.mpr (ConvexBody.unitBallVol_pos (n - 1)).le
    have hV1_tilde : Ktilde.intrinsicVolume 1 ≤ (1 / ConvexBody.unitBallVol (n - 1)) *
        ∫ u : S₁, lensSupportProfile r (Metric.sphereSetDist T u)
          ∂(volume : Measure E).toSphere := by
      rw [intrinsicVolume_one_eq_integral (by omega)]
      exact mul_le_mul_of_nonneg_left hKtilde_le hc_nn
    have hV1_prof : (1 / ConvexBody.unitBallVol (n - 1)) *
          ∫ u : S₁, lensSupportProfile r (Metric.sphereSetDist T u) ∂(volume : Measure E).toSphere ≤
        L₀.intrinsicVolume 1 := by
      rw [intrinsicVolume_one_eq_integral (by omega), ← hL₀_eq]
      exact mul_le_mul_of_nonneg_left hprof_le hc_nn
    have hV1_mono : K₀.intrinsicVolume 1 ≤ Ktilde.intrinsicVolume 1 :=
      ConvexBody.intrinsicVolume_mono 1 hK₀_le
    refine ⟨by rw [← hK₀_v1, hL_v1]; exact hV1_mono.trans (hV1_tilde.trans hV1_prof),
      ⟨fun heq ↦ ?_, fun hK_lens ↦ ?_⟩⟩
    · have hheq : K₀.intrinsicVolume 1 = L₀.intrinsicVolume 1 := by
        rw [← hK₀_v1, hL_v1] at heq; exact heq
      have hK₀_eq : K₀ = Ktilde := by
        by_contra hne
        exact ne_of_lt (intrinsicVolume_strictMono_of_ssubset hn le_rfl (by omega)
          hKtilde_int hK₀_le hne) (by linarith)
      have hint_eq : ∫ u : S₁, lensSupportProfile r (Metric.sphereSetDist T u)
            ∂(volume : Measure E).toSphere =
          ∫ u : S₁, lensSupportProfile r (Metric.antipodalDist eL u)
            ∂(volume : Measure E).toSphere := by
        refine le_antisymm hprof_le ?_
        rw [hK₀_eq] at hheq
        have hV1_eq : (1 / ConvexBody.unitBallVol (n - 1)) *
              ∫ u : S₁, lensSupportProfile r (Metric.sphereSetDist T u)
                ∂(volume : Measure E).toSphere = L₀.intrinsicVolume 1 := by linarith
        rw [intrinsicVolume_one_eq_integral (by omega), ← hL₀_eq] at hV1_eq
        exact (mul_left_cancel₀ (one_div_pos.mpr (ConvexBody.unitBallVol_pos (n - 1))).ne'
          hV1_eq).ge
      obtain ⟨e', hTe'⟩ := Metric.eq_antipodal_pair_of_integral_sphereSetDist_eq hd hT_ne hT_hemi eL
        (strictMonoOn_lensSupportProfile hr0 hr_lt1) hint_eq
      have hKtilde_lens : Ktilde = lensBody 1 0 e' r zero_lt_one hr0 hr_div1 :=
        SetLike.coe_injective (by
          change (⋂ q ∈ T, Metric.closedBall (-(1 - r) • q.1) 1) = _
          rw [hTe', coe_iInter_antipodalPair hr0 hr_div1 e'])
      exact (isLambdaLens_vadd_iff (-oK) K).mp (show IsLambdaLens 1 K₀ by
        rw [hK₀_eq, hKtilde_lens]
        exact isLambdaLens_lensBody (lam := 1) zero_lt_one hr0 hr_div1 0 e')
    · obtain ⟨hrK0, hrK1, oK', eK, hK_eq⟩ :=
        exists_lensBody_of_isLambdaLens (by omega) zero_lt_one hK_lens
      rw [hL_v1, hK_eq]; exact intrinsicVolume_one_lensBody_eq hn hrK0 hrK1 oK' 0 eK eL

/-- **Reverse inradius inequality for mean width** (intrinsic-volume form):
for `2 ≤ n`, `0 < λ`, a $\lambda$-convex body `K` and a $\lambda$-convex lens `L` with
`inradius K = inradius L`, we have `V_1(K) ≤ V_1(L)`, with equality iff `K` is a $\lambda$-convex
lens. -/
theorem reverse_inradius_meanWidth (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {K L : ConvexBody E} (hK : IsLambdaConvexBody lam K) (hL : IsLambdaLens lam L)
    (hinr : inradius K = inradius L) :
    K.intrinsicVolume 1 ≤ L.intrinsicVolume 1 ∧
      (K.intrinsicVolume 1 = L.intrinsicVolume 1 ↔ IsLambdaLens lam K) := by
  have hK' : IsLambdaConvexBody 1 (lam • K) := (isLambdaConvexBody_smul_self_iff hlam K).mpr hK
  have hL' : IsLambdaLens 1 (lam • L) := by
    simpa only [div_self hlam.ne'] using (isLambdaLens_smul_iff hlam L).mpr hL
  have hinr' : inradius (lam • K) = inradius (lam • L) := by
    rw [inradius_smul hlam K, inradius_smul hlam L, hinr]
  obtain ⟨hle, heq⟩ := reverse_inradius_intrinsicVolume_one hn hK' hL' hinr'
  have hVK : (lam • K).intrinsicVolume 1 = lam * K.intrinsicVolume 1 := by
    simpa only [pow_one] using ConvexBody.intrinsicVolume_smul (by omega : 1 ≤ n) hlam.le K
  have hVL : (lam • L).intrinsicVolume 1 = lam * L.intrinsicVolume 1 := by
    simpa only [pow_one] using ConvexBody.intrinsicVolume_smul (by omega : 1 ≤ n) hlam.le L
  have hK_lens_iff : IsLambdaLens 1 (lam • K) ↔ IsLambdaLens lam K := by
    simpa only [div_self hlam.ne'] using isLambdaLens_smul_iff (lam := lam) hlam K
  rw [hVK, hVL] at hle heq
  exact ⟨(mul_le_mul_iff_right₀ hlam).mp hle,
    (mul_right_inj' hlam.ne').symm.trans (heq.trans hK_lens_iff)⟩

/-- **Reverse inradius inequality for mean width** (mean-width form): for
`2 ≤ n`, `0 < λ`, a $\lambda$-convex body `K` and a $\lambda$-convex lens `L` with
`inradius K = inradius L`, we have `meanWidth K ≤ meanWidth L`, with equality iff `K` is a
$\lambda$-convex lens. -/
theorem meanWidth_le_of_isLambdaLens (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {K L : ConvexBody E} (hK : IsLambdaConvexBody lam K) (hL : IsLambdaLens lam L)
    (hinr : inradius K = inradius L) :
    meanWidth K ≤ meanWidth L ∧ (meanWidth K = meanWidth L ↔ IsLambdaLens lam K) := by
  obtain ⟨hle, heq⟩ := reverse_inradius_meanWidth hn hlam hK hL hinr
  have hc : 0 < (n : ℝ) * ConvexBody.unitBallVol n / (2 * ConvexBody.unitBallVol (n - 1)) :=
    div_pos (mul_pos (Nat.cast_pos.mpr (by omega)) (ConvexBody.unitBallVol_pos n))
      (mul_pos two_pos (ConvexBody.unitBallVol_pos (n - 1)))
  rw [intrinsicVolume_one_eq_meanWidth (by omega : 1 ≤ n) K,
    intrinsicVolume_one_eq_meanWidth (by omega : 1 ≤ n) L] at hle heq
  exact ⟨(mul_le_mul_iff_right₀ hc).mp hle, (mul_right_inj' hc.ne').symm.trans heq⟩

end WithDim

/-! ### Section 3: Concrete Non-Vacuity & Strictness Witness in $\mathbb{R}^2$ -/

section Witnesses

private lemma norm_finTwo_eq_one {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]
  simpa [Real.norm_eq_abs, sq_abs] using h

/-- Concrete strict-inequality witness in `ℝ²`: the equilateral-triangle $1$-convex body `K`
formed by intersecting three closed unit balls at `-(1 / 2) • pᵢ` (`p₀, p₁, p₂` at `120°`) has
inradius `1 / 2`, is not a $1$-convex lens, and satisfies `V_1(K) < V_1(L)` and
`meanWidth K < meanWidth L` for a $1$-convex lens `L` of inradius `1 / 2`. -/
theorem equilateral_finTwo_strict_witness :
    ∃ K L : ConvexBody (EuclideanSpace ℝ (Fin 2)),
      IsLambdaConvexBody 1 K ∧ IsLambdaLens 1 L ∧ inradius K = inradius L ∧
        ¬ IsLambdaLens 1 K ∧ K.intrinsicVolume 1 < L.intrinsicVolume 1 ∧
        meanWidth K < meanWidth L := by
  classical
  let s3 : ℝ := Real.sqrt 3; have hs3 : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(1 / 2 : ℝ), s3 / 2]
  let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(1 / 2 : ℝ), -(s3 / 2)]
  have hp₀ : ‖p₀‖ = 1 := norm_finTwo_eq_one (by norm_num)
  have hp₁ : ‖p₁‖ = 1 := norm_finTwo_eq_one (by nlinarith [hs3])
  have hp₂ : ‖p₂‖ = 1 := norm_finTwo_eq_one (by nlinarith [hs3])
  have hsum : p₀ + p₁ + p₂ = 0 := by
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [p₀, p₁, p₂]; ring
  let u₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨p₀, mem_sphere_zero_iff_norm.mpr hp₀⟩
  let u₁ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨p₁, mem_sphere_zero_iff_norm.mpr hp₁⟩
  let u₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨p₂, mem_sphere_zero_iff_norm.mpr hp₂⟩
  let T : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := {u₀, u₁, u₂}
  let K : ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
    { carrier := ⋂ q ∈ T, Metric.closedBall (-(1 / 2 : ℝ) • q.1) 1
      convex' := convex_iInter fun _ ↦ convex_iInter fun _ ↦ convex_closedBall _ _
      isCompact' := (isCompact_closedBall _ 1).of_isClosed_subset
        (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ Metric.isClosed_closedBall)
        (Set.iInter₂_subset u₀ (by simp [T]))
      nonempty' := ⟨0, by
        simp only [Set.mem_iInter, Metric.mem_closedBall, dist_zero_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        intro q _; rw [norm_eq_of_mem_sphere q, mul_one]; norm_num⟩ }
  have hball_K : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) ⊆ (K : Set _) := by
    intro x hx; simp only [K, ConvexBody.coe_mk, Set.mem_iInter, Metric.mem_closedBall,
      dist_eq_norm, neg_smul, sub_neg_eq_add]; intro q _
    have hx' : ‖x‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hq' : ‖(1 / 2 : ℝ) • q.1‖ = 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_eq_of_mem_sphere q, mul_one]
    exact (norm_add_le x _).trans (by linarith)
  have hK_int : (interior (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty := ⟨0, interior_mono
    hball_K (mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds 0 (by norm_num)))⟩
  have hK_body : IsLambdaConvexBody 1 K := isLambdaConvexBody_of_eq_sInter_closedBalls zero_lt_one
    hK_int (ℱ := (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      Metric.closedBall (-(1 / 2 : ℝ) • q.1) (1 / 1)) '' (T : Set _))
    (fun _ ⟨q, _, hB⟩ ↦ ⟨-(1 / 2 : ℝ) • q.1, hB.symm⟩) (by ext x; simp [K])
  have hinr_K : inradius K = 1 / 2 := by
    rw [inradius_def]
    refine le_antisymm ?_ (SpaceForm.le_inradius_of_closedBall_subset (by norm_num) hball_K
      (SpaceForm.bddAbove_inradius_set_of_ne_univ K.isCompact.isBounded
        (z₀ := (2 : ℝ) • p₀) fun hmem ↦ by
          have h0 := (Set.mem_iInter₂.mp hmem) u₀ (by simp [T])
          rw [Metric.mem_closedBall, dist_eq_norm, neg_smul, sub_neg_eq_add, ← add_smul,
            norm_smul, hp₀, mul_one, Real.norm_of_nonneg (by norm_num)] at h0; norm_num at h0))
    rw [SpaceForm.inradius_def]
    refine csSup_le ⟨0, le_rfl, 0, by
        simpa using hball_K (Metric.mem_closedBall_self (by norm_num))⟩ fun r ⟨hr0, x, hxs⟩ ↦ ?_
    have hdot (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (hq : q ∈ T) :
        ⟪x, q.1⟫ + r ≤ 1 / 2 := by
      have hm := (Set.mem_iInter₂.mp (hxs (by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hr0, norm_eq_of_mem_sphere q, mul_one] :
        x + r • q.1 ∈ Metric.closedBall x r))) q hq
      rw [Metric.mem_closedBall, dist_eq_norm, neg_smul, sub_neg_eq_add,
        show x + r • q.1 + (1 / 2 : ℝ) • q.1 = x + (r + 1 / 2) • q.1 by module] at hm
      have hcs := real_inner_le_norm (x + (r + 1 / 2) • q.1) q.1
      rw [norm_eq_of_mem_sphere q, mul_one, inner_add_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere q, one_pow, mul_one] at hcs; linarith
    have hsum0 : ⟪x, p₀⟫ + ⟪x, p₁⟫ + ⟪x, p₂⟫ = 0 := by
      rw [← inner_add_right, ← inner_add_right, hsum, inner_zero_right]
    linarith [hdot u₀ (by simp [T]), hdot u₁ (by simp [T]), hdot u₂ (by simp [T])]
  let L := lensBody 1 0 u₀ (1 / 2) zero_lt_one (by norm_num) (by norm_num)
  have hL_lens : IsLambdaLens 1 L :=
    isLambdaLens_lensBody zero_lt_one (by norm_num) (by norm_num) 0 u₀
  have hinr_L : inradius L = 1 / 2 :=
    inradius_lensBody (by decide) zero_lt_one (by norm_num) (by norm_num) 0 u₀
  have hnot_lens : ¬ IsLambdaLens 1 K := fun hKl ↦ by
    obtain ⟨hrK0, hrK1, o, e, hK_lens⟩ :=
      exists_lensBody_of_isLambdaLens (by decide) zero_lt_one hKl
    have ho : o = 0 := by
      obtain ⟨_, _, huniq⟩ := existsUnique_inscribed_ball_of_isLambdaConvexBody (by decide)
        zero_lt_one hK_body
      have hsub_o : Metric.closedBall o (inradius K) ⊆ (K : Set _) := by
        conv_rhs => rw [hK_lens]
        exact closedBall_subset_lensBody zero_lt_one hrK0 hrK1 o e
      exact (huniq o hsub_o).trans (huniq 0 (hinr_K ▸ hball_K)).symm
    have hK_eq0 : K = lensBody 1 0 e (1 / 2) zero_lt_one (by norm_num) (by norm_num) := by
      rw [hK_lens]; apply SetLike.coe_injective; simp [coe_lensBody, ho, hinr_K]
    let x₀ : EuclideanSpace ℝ (Fin 2) := (3 / 5 : ℝ) • p₀
    have hnx₀ : -x₀ ∈ K := by
      change -x₀ ∈ ⋂ q ∈ T, Metric.closedBall (-(1 / 2 : ℝ) • q.1) 1
      simp only [Set.mem_iInter, Metric.mem_closedBall, dist_eq_norm, neg_smul, sub_neg_eq_add]
      intro q hq
      refine (sq_le_sq₀ (norm_nonneg (-x₀ + (1 / 2 : ℝ) • q.1)) zero_le_one).mp ?_
      have h01 : ⟪p₀, p₁⟫ = -(1 / 2 : ℝ) := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [p₀, p₁]
      have h02 : ⟪p₀, p₂⟫ = -(1 / 2 : ℝ) := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [p₀, p₂]
      rcases Finset.mem_insert.mp hq with rfl | hq
      · rw [show -x₀ + (1 / 2 : ℝ) • u₀.1 = -(1 / 10 : ℝ) • p₀ by
          dsimp only [x₀, u₀]; module, norm_smul, Real.norm_of_nonpos (by norm_num), hp₀]; norm_num
      · have hdot : ⟪p₀, q.1⟫ = -(1 / 2 : ℝ) := by
          rcases Finset.mem_insert.mp hq with rfl | hq
          · exact h01
          · rw [Finset.mem_singleton.mp hq]; exact h02
        rw [norm_add_sq_real, norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num),
          Real.norm_of_nonneg (by norm_num), hp₀, norm_eq_of_mem_sphere q, mul_one, mul_one,
          inner_neg_left, real_inner_smul_left, real_inner_smul_right, hdot]; norm_num
    have hx₀_lens : x₀ ∈ K := by
      rw [hK_eq0, mem_lensBody, zero_add, zero_sub, dist_eq_norm, dist_eq_norm]
      have h := mem_lensBody.mp (hK_eq0 ▸ hnx₀)
      rw [zero_add, zero_sub, dist_eq_norm, dist_eq_norm] at h
      have heq1 :
          ‖x₀ - (1 / 1 - 1 / 2 : ℝ) • e.1‖ = ‖-x₀ - -((1 / 1 - 1 / 2 : ℝ) • e.1)‖ := by
        rw [← norm_neg]; congr 1; module
      have heq2 :
          ‖x₀ - -((1 / 1 - 1 / 2 : ℝ) • e.1)‖ = ‖-x₀ - (1 / 1 - 1 / 2 : ℝ) • e.1‖ := by
        rw [← norm_neg]; congr 1; module
      exact ⟨heq1.trans_le h.2, heq2.trans_le h.1⟩
    have hcontra := (Set.mem_iInter₂.mp hx₀_lens) u₀ (by simp [T])
    rw [Metric.mem_closedBall, dist_eq_norm, show x₀ - -(1 / 2 : ℝ) • u₀.1 = (11 / 10 : ℝ) • p₀
        by dsimp only [x₀, u₀]; module,
      norm_smul, Real.norm_of_nonneg (by norm_num), hp₀, mul_one] at hcontra; norm_num at hcontra
  obtain ⟨hV_le, hV_iff⟩ := reverse_inradius_meanWidth (by decide) zero_lt_one hK_body hL_lens
    (hinr_K.trans hinr_L.symm)
  obtain ⟨hw_le, hw_iff⟩ := meanWidth_le_of_isLambdaLens (by decide) zero_lt_one hK_body hL_lens
    (hinr_K.trans hinr_L.symm)
  exact ⟨K, L, hK_body, hL_lens, hinr_K.trans hinr_L.symm, hnot_lens,
    lt_of_le_of_ne hV_le (fun h ↦ hnot_lens (hV_iff.mp h)),
    lt_of_le_of_ne hw_le (fun h ↦ hnot_lens (hw_iff.mp h))⟩

end Witnesses

end Papers.arxiv_2511_11901
end
