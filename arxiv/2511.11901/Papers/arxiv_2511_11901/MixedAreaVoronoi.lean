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

public import Papers.arxiv_2511_11901.LambdaDuality
public import Papers.arxiv_2511_11901.VoronoiMeanWidth
public import PaperLib.Geometry.Convex.MixedVolume.MixedAreaMeasure

import PaperLib.Geometry.Convex.MixedVolume.SmoothSupport
import PaperLib.MeasureTheory.Geometric.GrassmannianMeasure

/-!
# Mixed-Area Voronoi-Cell Average Inequality and Rigidity (Lemma 5.3)

Unconditional formalization of Lemma 5.3 (`\label{Claim:M2}`, `\label{Eq:M}`) of K. Drach and
K. Tatarko, *A solution to Bezdek's conjecture* (`BezdekConjecture.tex`, Section 5.2–5.3,
lines 607–727): mixed-area domination via $\lambda$-duality, smooth cap-bump localization,
$\mathrm{O}((\mathbb{R} \cdot p)^\perp)$ Haar averaging with Chebyshev's sign-change inequality,
strict cap-gap equality rigidity, and the $\sigma_i$-rotated Voronoi comparison.

## Main declarations

- `lensBallTuple`, `map_unitBall_linearIsometryEquiv`, `map_lensBody_zero_linearIsometryEquiv`,
  `map_lensBallTuple_lensBody_linearIsometryEquiv`, `mixedAreaMeasure_lensBallTuple_le_toSphere`,
  `mixedAreaMeasure_lensBallTuple_hyperplane_eq_zero`,
  `integral_closedHemisphere_lensBallTuple_div_eq`.
- `capBump`, `integral_bump_mixedAreaMeasure_eq_toSphere`,
  `measureReal_sphericalVoronoiCell_mixedAreaMeasure_pos`,
  `voronoiCell_lensBody_mixedAreaMeasure_le`, `voronoiCell_mixedAreaMeasure_support_le_lensBody`,
  `voronoiCell_mixedAreaMeasure_support_eq_lensBody_iff`,
  `voronoiCell_rotated_mixedAreaMeasure_support_le_lensBody`,
  `voronoiCell_rotated_mixedAreaMeasure_support_eq_lensBody_iff`,
  `mixedAreaVoronoi_equilateral_finTwo_witness`.

## Source correspondence

Source paper: `BezdekConjecture.tex`, Lemma 5.3 (`\label{Claim:M2}`,
`\label{Eq:M}`, lines 607–727).

-/
public section
noncomputable section

open ConvexBody (unitBall mixedVolume mixedAreaMeasure areaMeasure consBody consTail afTuple
  funMixedVolume homogC2Submodule homogC2RestrictSphere tangentialHessian)
open Filter MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal Gradient Matrix Pointwise RealInnerProductSpace

namespace Papers.arxiv_2511_11901
section WithDim
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "S₁" => sphere (0 : EuclideanSpace ℝ (Fin n)) 1
local notation "B₁" => ConvexBody.unitBall n
local notation "Vor" => Metric.sphericalVoronoiCell
local notation "antip" => Metric.antipodalPair
local notation "supp" => ConvexBody.innerSupportFun
local notation "OrthG" => Matrix.orthogonalGroup
local notation "toSph" => Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin n)))

/-! ### Section 1: Lens–Ball Tuple and Orthogonal Equivariance -/

/-- The `(n - 1)`-tuple $\mathcal{C} = (\mathscr{L}_{s - 1}, \mathscr{B}_{n - s})$ placing `L` in
the first `s - 1` slots and `unitBall n` in the remaining slots. -/
def lensBallTuple (L : ConvexBody E) (s : ℕ) : Fin (n - 1) → ConvexBody E :=
  fun j ↦ if j.1 < s - 1 then L else B₁
/-- Definitional unfolding of `lensBallTuple`. -/
theorem lensBallTuple_def (L : ConvexBody E) (s : ℕ) :
    lensBallTuple L s = fun j ↦ if j.1 < s - 1 then L else B₁ := by rfl
/-- Coordinate evaluation of `lensBallTuple`. -/
@[simp, grind =] theorem lensBallTuple_apply (L : ConvexBody E) (s : ℕ) (j : Fin (n - 1)) :
    lensBallTuple L s j = if j.1 < s - 1 then L else B₁ := by rfl
/-- The mixed area measure of `lensBallTuple L s` is `areaMeasure (s - 1) L`. -/
theorem mixedAreaMeasure_lensBallTuple_eq_areaMeasure (L : ConvexBody E) (s : ℕ) :
    mixedAreaMeasure (lensBallTuple L s) = areaMeasure (s - 1) L := by
  rw [ConvexBody.areaMeasure_def, lensBallTuple_def]
/-- Linear isometries preserve `unitBall n`. -/
@[simp, grind =] theorem map_unitBall_linearIsometryEquiv (U : E ≃ₗᵢ[ℝ] E) :
    (B₁).map U.toLinearIsometry.toContinuousLinearMap = B₁ :=
  ConvexBody.eq_iff_forall_innerSupportFun_sphere_eq.mpr fun _ ↦ by
    rw [innerSupportFun_map_linearIsometryEquiv, ConvexBody.innerSupportFun_unitBall,
      ConvexBody.innerSupportFun_unitBall, U.symm.norm_map]
/-- A linear isometry `U` sending `p₀` to `p` maps `lensBody 1 0 p₀ r` to `lensBody 1 0 p r`. -/
theorem map_lensBody_zero_linearIsometryEquiv (U : E ≃ₗᵢ[ℝ] E) {p₀ p : S₁} (hU : U p₀.1 = p.1)
    {r : ℝ} (hlam : (0 : ℝ) < 1) (hr0 : 0 < r) (hr : r ≤ 1 / 1) :
    (lensBody 1 0 p₀ r hlam hr0 hr).map U.toLinearIsometry.toContinuousLinearMap =
      lensBody 1 0 p r hlam hr0 hr :=
  ConvexBody.eq_iff_forall_innerSupportFun_sphere_eq.mpr fun u ↦ by
    let u' : S₁ := ⟨U.symm u.1, by simp [norm_eq_of_mem_sphere u]⟩
    have hin : ⟪u'.1, p₀.1⟫ = ⟪u.1, p.1⟫ := by
      dsimp only [u']; rw [← U.inner_map_map (U.symm u.1) p₀.1, U.apply_symm_apply, hU]
    rw [innerSupportFun_map_linearIsometryEquiv, show U.symm u.1 = u'.1 from rfl,
      innerSupportFun_lensBody_zero hlam hr0 hr p₀ u',
      innerSupportFun_lensBody_zero hlam hr0 hr p u, antipodalDist_eq_arccos_abs_inner,
      antipodalDist_eq_arccos_abs_inner, hin]
/-- A linear isometry `U` sending `p₀` to `p` maps `lensBallTuple L₀ s` to `lensBallTuple L_p s`. -/
theorem map_lensBallTuple_lensBody_linearIsometryEquiv (U : E ≃ₗᵢ[ℝ] E) {p₀ p : S₁}
    (hU : U p₀.1 = p.1) {r : ℝ} (hlam : (0 : ℝ) < 1) (hr0 : 0 < r) (hr : r ≤ 1 / 1) (s : ℕ) :
    (fun j ↦ (lensBallTuple (lensBody 1 0 p₀ r hlam hr0 hr) s j).map
        U.toLinearIsometry.toContinuousLinearMap) =
      lensBallTuple (lensBody 1 0 p r hlam hr0 hr) s := funext fun j ↦ by
  simp only [lensBallTuple_apply]; split_ifs
  · exact map_lensBody_zero_linearIsometryEquiv U hU hlam hr0 hr
  · exact map_unitBall_linearIsometryEquiv U

private abbrev lens0 (p : S₁) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1) : ConvexBody E :=
  lensBody 1 0 p r zero_lt_one hr0 (hr.trans_eq (div_one (1 : ℝ)).symm)
private lemma cont_supp (K : ConvexBody E) : Continuous fun u : S₁ ↦ supp K u.1 :=
  (ConvexBody.innerSupportFunOnSphere K).continuous.congr fun u ↦
    ConvexBody.innerSupportFunOnSphere_apply K u
private lemma int_cont (μ : Measure S₁) [IsFiniteMeasure μ] {f : S₁ → ℝ} (hf : Continuous f) :
    Integrable f μ :=
  let _ : CompactSpace S₁ := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
private lemma int_supp (μ : Measure S₁) [IsFiniteMeasure μ] (K : ConvexBody E) :
    Integrable (fun u : S₁ ↦ supp K u.1) μ := int_cont μ (cont_supp K)
private lemma orth_in {p : S₁} (w : (ℝ ∙ p.1)ᗮ) : ⟪(w : E), p.1⟫ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.2

private lemma inner_lt_one_sph {x y : S₁} (hxy : y ≠ x) : ⟪x.1, y.1⟫ < 1 :=
  lt_of_le_of_ne (by simpa only [norm_eq_of_mem_sphere, mul_one] using real_inner_le_norm x.1 y.1)
    fun heq ↦ hxy <| Subtype.ext ((inner_eq_one_iff_of_norm_eq_one
      (norm_eq_of_mem_sphere x) (norm_eq_of_mem_sphere y)).mp heq).symm
private lemma supp_lens_nonneg {p u : S₁} {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1)
    (hue : 0 ≤ ⟪u.1, p.1⟫) :
    supp (lens0 p hr0 hr) u.1 = lensSupportProfile r (sphericalDist u p) := by
  rw [lens0, innerSupportFun_lensBody_zero zero_lt_one hr0 _ p u,
    antipodalDist_eq_arccos_abs_inner, abs_of_nonneg hue, sphericalDist_def]
private lemma supp_lens_even (p u : S₁) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1) :
    supp (lens0 p hr0 hr) (-u : S₁).1 = supp (lens0 p hr0 hr) u.1 := by
  rw [lens0, innerSupportFun_lensBody_zero zero_lt_one hr0 _ p (-u), antipodalDist_neg_right,
    ← innerSupportFun_lensBody_zero zero_lt_one hr0 _ p u]

/-! ### Section 2: Measure Domination via $\lambda$-Duality and Hemisphere Symmetry -/

private def prefTuple (K B : ConvexBody E) (k : ℕ) (j : Fin (n - 1)) : ConvexBody E :=
  if j.1 < k then K else B
private lemma prefTuple_update (K B : ConvexBody E) {m : ℕ} (hm : m < n - 1) :
    Function.update (prefTuple K B m) ⟨m, hm⟩ K = prefTuple K B (m + 1) ∧
      Function.update (prefTuple K B m) ⟨m, hm⟩ B = prefTuple K B m := by
  refine ⟨funext fun j ↦ ?_, funext fun j ↦ ?_⟩ <;> by_cases hj : j = ⟨m, hm⟩
  · subst hj; simp [prefTuple]
  · have : j.1 ≠ m := fun h ↦ hj (Fin.ext h)
    simp only [Function.update_of_ne hj, prefTuple, show j.1 < m + 1 ↔ j.1 < m by omega]
  · subst hj; simp [prefTuple]
  · simp only [Function.update_of_ne hj, prefTuple]

/-- **Measure domination**: for `2 ≤ n` and `0 < r ≤ 1`, the mixed area measure of
`lensBallTuple L_p s` is dominated by `(volume : Measure E).toSphere`. -/
theorem mixedAreaMeasure_lensBallTuple_le_toSphere (hn : 2 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1)
    (p : S₁) (s : ℕ) :
    mixedAreaMeasure
      (lensBallTuple (lensBody 1 0 p r zero_lt_one hr0 (hr.trans_eq (div_one (1 : ℝ)).symm)) s) ≤
      toSph := by
  let K := lens0 p hr0 hr
  have hK : IsLambdaConvexBody 1 K := (isLambdaLens_lensBody zero_lt_one hr0 _ 0 p).1
  let M : ConvexBody E := -lambdaDual 1 K zero_lt_one (hK.exists_subset_closedBall hn zero_lt_one)
  have hKM : K + M = B₁ := by
    have h := add_neg_lambdaDual_eq_smul_unitBall hn zero_lt_one hK; rw [div_one] at h
    exact h.trans (ConvexBody.eq_iff_forall_innerSupportFun_sphere_eq.mpr fun _ ↦ by
      rw [ConvexBody.innerSupportFun_smul zero_le_one, one_mul])
  suffices ∀ k, mixedAreaMeasure (prefTuple K B₁ k) ≤ toSph from this (s - 1)
  intro k; induction k with
  | zero =>
    rw [show prefTuple K B₁ 0 = fun _ ↦ B₁ from funext fun _ ↦ by simp [prefTuple],
      ConvexBody.mixedAreaMeasure_unitBall (by omega)]
  | succ m ih =>
    by_cases hmn : m < n - 1
    · obtain ⟨hupdK, hupdB⟩ := prefTuple_update K B₁ hmn
      have hadd := ConvexBody.mixedAreaMeasure_update_add (prefTuple K B₁ m) ⟨m, hmn⟩ K M
      rw [hKM, hupdB, hupdK] at hadd
      exact (Measure.le_add_right le_rfl).trans (hadd.symm.le.trans ih)
    · rw [show prefTuple K B₁ (m + 1) = prefTuple K B₁ m from funext fun j ↦ by
        simp [prefTuple, show j.1 < m by omega, show j.1 < m + 1 by omega]]; exact ih

/-- Every great-sphere hyperplane `{u : S₁ | ⟪u.1, v⟫ = 0}` (`v ≠ 0`) is null for the mixed area
measure of `lensBallTuple L_p s`. -/
theorem mixedAreaMeasure_lensBallTuple_hyperplane_eq_zero (hn : 2 ≤ n) {r : ℝ} (hr0 : 0 < r)
    (hr : r ≤ 1) (p : S₁) (s : ℕ) {v : E} (hv : v ≠ 0) :
    mixedAreaMeasure
      (lensBallTuple (lensBody 1 0 p r zero_lt_one hr0 (hr.trans_eq (div_one (1 : ℝ)).symm)) s)
      {u : S₁ | ⟪u.1, v⟫ = 0} = 0 := by
  let H : Set S₁ := {u : S₁ | ⟪u.1, v⟫ = 0}
  have hH : MeasurableSet H :=
    (isClosed_eq (continuous_subtype_val.inner continuous_const) continuous_const).measurableSet
  have hsub : Ioo (0 : ℝ) 1 • (((↑) : S₁ → E) '' H) ⊆ ((ℝ ∙ v)ᗮ : Set E) := by
    rintro x ⟨c, _, y, ⟨u, hu, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_smul_left,
      show ⟪u.1, v⟫ = 0 from hu, mul_zero]
  have hne : (ℝ ∙ v)ᗮ ≠ ⊤ := fun htop ↦ hv <| norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
    rw [← real_inner_self_eq_norm_sq]
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (htop ▸ Submodule.mem_top)
  refine nonpos_iff_eq_zero.mp
    ((mixedAreaMeasure_lensBallTuple_le_toSphere hn hr0 hr p s H).trans_eq ?_)
  rw [Measure.toSphere_apply' volume hH,
    measure_mono_null hsub (Measure.addHaar_submodule volume (ℝ ∙ v)ᗮ hne), mul_zero]

private lemma setIntegral_hemisphere_half {μ : Measure S₁} [IsFiniteMeasure μ]
    (hneg : Measure.map (Neg.neg : S₁ → S₁) μ = μ) (p : S₁) (heq0 : μ {u : S₁ | ⟪u.1, p.1⟫ = 0} = 0)
    {f : S₁ → ℝ} (hf : Continuous f) (heven : ∀ u : S₁, f (-u) = f u) :
    ∫ u in closedHemisphere p.1, f u ∂μ = (1 / 2 : ℝ) * ∫ u : S₁, f u ∂μ := by
  let NF : Set S₁ := closedHemisphere p.1; let OH : Set S₁ := {u : S₁ | 0 < ⟪u.1, p.1⟫}
  have hNF_m : MeasurableSet NF := (isClosed_closedHemisphere p.1).measurableSet
  have hOH_m : MeasurableSet OH :=
    (isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const)).measurableSet
  let negH : S₁ ≃ₜ S₁ := Homeomorph.neg S₁
  have hmp : MeasurePreserving negH μ μ := ⟨negH.continuous.measurable, hneg⟩
  have hpre : negH ⁻¹' OH = NFᶜ := by
    ext u; change 0 < ⟪(-u : S₁).1, p.1⟫ ↔ u ∉ NF
    rw [coe_neg_sphere, inner_neg_left, mem_closedHemisphere, not_le]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hcompl : ∫ u in NFᶜ, f u ∂μ = ∫ u in OH, f u ∂μ := by
    rw [← hpre, ← hmp.setIntegral_preimage_emb negH.measurableEmbedding f OH]
    exact setIntegral_congr_fun (hOH_m.preimage negH.measurable) fun u _ ↦ (heven u).symm
  have hOH_eq : ∫ u in OH, f u ∂μ = ∫ u in NF, f u ∂μ := setIntegral_congr_set <| by
    rw [show OH = NF \ {u : S₁ | ⟪u.1, p.1⟫ = 0} by
      ext u; change 0 < ⟪u.1, p.1⟫ ↔ u ∈ NF ∧ ⟪u.1, p.1⟫ ≠ 0; rw [mem_closedHemisphere]
      exact ⟨fun h ↦ ⟨h.le, h.ne'⟩, fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 (Ne.symm h2)⟩]
    exact sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right heq0)
  have hsum := integral_add_compl hNF_m (int_cont μ hf); rw [hcompl, hOH_eq] at hsum; linarith

/-- **Closed-hemisphere mixed-area average identity**: on `N_F`, the `mixedAreaMeasure` mass and
`L_p`-support integral equal `(n / 2) * V(B, C_p)` and `(n / 2) * V(L_p, C_p)`. -/
theorem integral_closedHemisphere_lensBallTuple_div_eq (hn : 2 ≤ n) {r : ℝ} (hr0 : 0 < r)
    (hr : r ≤ 1) (p : S₁) (s : ℕ) :
    let L := lensBody 1 0 p r zero_lt_one hr0 (hr.trans_eq (div_one (1 : ℝ)).symm)
    let C := lensBallTuple L s; let μ := mixedAreaMeasure C; let NF := Vor (antip p) p
    0 < μ.real NF ∧ 0 < mixedVolume (consBody B₁ C) ∧
      μ.real NF = ((n : ℝ) / 2) * mixedVolume (consBody B₁ C) ∧
      ∫ u in NF, supp L u.1 ∂μ = ((n : ℝ) / 2) * mixedVolume (consBody L C) ∧
      (∫ u in NF, supp L u.1 ∂μ) / μ.real NF =
        mixedVolume (consBody L C) / mixedVolume (consBody B₁ C) := by
  intro L C μ NF; have hNF_eq := sphericalVoronoiCell_antipodalPair_eq_closedHemisphere p
  let U : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have hneg : Measure.map (Neg.neg : S₁ → S₁) μ = μ := by
    have hmap := ConvexBody.mixedAreaMeasure_map_linearIsometryEquiv U C
    have hfn : (fun u : S₁ ↦ (⟨U u.1, by
        rw [mem_sphere_zero_iff_norm, U.norm_map, mem_sphere_zero_iff_norm.mp u.2]⟩ : S₁)) =
        (Neg.neg : S₁ → S₁) := funext fun _ ↦ Subtype.ext rfl
    have htup : (fun i ↦ (C i).map U.toLinearIsometry.toContinuousLinearMap) = C :=
      funext fun j ↦ by
        simp only [C, lensBallTuple_apply]; split_ifs
        · exact ConvexBody.eq_iff_forall_innerSupportFun_sphere_eq.mpr fun u ↦ by
            rw [innerSupportFun_map_linearIsometryEquiv]; exact supp_lens_even p u hr0 hr
        · exact map_unitBall_linearIsometryEquiv U
    rwa [hfn, htup] at hmap
  have heq0 := mixedAreaMeasure_lensBallTuple_hyperplane_eq_zero hn hr0 hr p s
    (ne_zero_of_mem_sphere one_ne_zero p)
  have hC_int (j : Fin (n - 1)) : (interior (C j : Set E)).Nonempty := by
    simp only [C, lensBallTuple_apply]; split_ifs
    · exact (isLambdaLens_lensBody zero_lt_one hr0 _ 0 p).1.1
    · exact ⟨0, by rw [ConvexBody.coe_unitBall, interior_closedBall _ one_ne_zero]; simp⟩
  have huniv_pos := ConvexBody.mixedAreaMeasure_real_univ_pos_of_nonempty_interior (by omega) hC_int
  have hmass : μ.real NF = ((n : ℝ) / 2) * mixedVolume (consBody B₁ C) := by
    have h1 := setIntegral_hemisphere_half (μ := μ) hneg p heq0
      (f := fun _ ↦ (1 : ℝ)) continuous_const (fun _ ↦ rfl)
    rw [← hNF_eq, setIntegral_const, smul_eq_mul, mul_one, integral_const, smul_eq_mul, mul_one,
      ConvexBody.mixedAreaMeasure_real_univ] at h1; linarith
  have hMV_pos : 0 < mixedVolume (consBody B₁ C) := by
    have h := ConvexBody.mixedAreaMeasure_real_univ C
    nlinarith [huniv_pos, show (0 : ℝ) < n from Nat.cast_pos.mpr (by omega)]
  have hint_L : ∫ u in NF, supp L u.1 ∂μ = ((n : ℝ) / 2) * mixedVolume (consBody L C) := by
    have h1 := setIntegral_hemisphere_half (μ := μ) hneg p heq0 (cont_supp L)
      (supp_lens_even p · hr0 hr)
    rw [← hNF_eq, ConvexBody.integral_innerSupportFun_mixedAreaMeasure (by omega) L C] at h1
    linarith
  have hn2 : (n : ℝ) / 2 ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) two_ne_zero
  exact ⟨hmass ▸ mul_pos (by positivity) hMV_pos, hMV_pos, hmass, hint_L, by
    rw [hint_L, hmass, mul_div_mul_left _ _ hn2]⟩

/-! ### Section 3: Smooth Cap-Bump Localization and Voronoi-Cell Positivity -/

private lemma hasDerivAt_posPow {k : ℕ} (hk : 2 ≤ k) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ max 0 s ^ k) ((k : ℝ) * max 0 t ^ (k - 1)) t := by
  have hk0 : k ≠ 0 := by omega
  have hk1 : k - 1 ≠ 0 := by omega
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [max_eq_left ht.le, zero_pow hk1, mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq <| by
      filter_upwards [Iio_mem_nhds ht] with s hs; simp [max_eq_left (le_of_lt hs), zero_pow hk0]
  · have hle : HasDerivWithinAt (fun s : ℝ ↦ max 0 s ^ k) 0 (Iic 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Iic (0 : ℝ)) (0 : ℝ)).congr
        (fun s hs ↦ by simp [max_eq_left hs, zero_pow hk0]) (by simp [zero_pow hk0])
    have hge : HasDerivWithinAt (fun s : ℝ ↦ max 0 s ^ k) 0 (Ici 0) 0 := by
      have hp := hasDerivWithinAt_pow k (0 : ℝ) (s := Ici 0); rw [zero_pow hk1, mul_zero] at hp
      exact hp.congr (fun s hs ↦ by simp [max_eq_right hs]) (by simp [zero_pow hk0])
    simpa [zero_pow hk1] using (hle.union hge).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  · rw [max_eq_right ht.le]; exact (hasDerivAt_pow k t).congr_of_eventuallyEq <| by
      filter_upwards [Ioi_mem_nhds ht] with s hs; simp [max_eq_right (le_of_lt hs)]

private lemma contDiff_posCube : ContDiff ℝ 2 (fun t : ℝ ↦ max 0 t ^ 3) := by
  have hd2 (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (3 : ℝ) * max 0 s ^ 2)
      ((3 : ℝ) * ((2 : ℝ) * max 0 t)) t := by
    simpa using (hasDerivAt_posPow (by decide : 2 ≤ 2) t).const_mul (3 : ℝ)
  have hc1 : ContDiff ℝ 1 (fun s : ℝ ↦ (3 : ℝ) * max 0 s ^ 2) :=
    contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hd2 t).differentiableAt,
      (show deriv (fun s : ℝ ↦ (3 : ℝ) * max 0 s ^ 2) = fun t ↦ (3 : ℝ) * ((2 : ℝ) * max 0 t) from
        funext fun t ↦ (hd2 t).deriv) ▸
        continuous_const.mul (continuous_const.mul (continuous_const.max continuous_id))⟩
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
  have hd3 := hasDerivAt_posPow (by decide : 2 ≤ 3)
  refine ⟨fun t ↦ (hd3 t).differentiableAt, by simp, ?_⟩
  rwa [show deriv (fun s : ℝ ↦ max 0 s ^ 3) = fun s ↦ (3 : ℝ) * max 0 s ^ 2 from
    funext fun t ↦ (hd3 t).deriv]

/-- Smooth positively $1$-homogeneous cap bump centered at `u₀ ∈ S₁` with angular parameter `η`:
`capBump u₀ η x = max(0, ⟪x, u₀⟫ - (1 - η) ‖x‖)³ / ‖x‖²` for `x ≠ 0` and `0` at `0`. -/
def capBump (u₀ : S₁) (η : ℝ) (x : E) : ℝ :=
  if x = 0 then 0 else max 0 (⟪x, u₀.1⟫ - (1 - η) * ‖x‖) ^ 3 / ‖x‖ ^ 2
/-- Definitional unfolding of `capBump`. -/
theorem capBump_def (u₀ : S₁) (η : ℝ) : capBump u₀ η =
    fun x : E ↦ if x = 0 then 0 else max 0 (⟪x, u₀.1⟫ - (1 - η) * ‖x‖) ^ 3 / ‖x‖ ^ 2 := by rfl
/-- Pointwise evaluation of `capBump`. -/
@[simp, grind =] theorem capBump_apply (u₀ : S₁) (η : ℝ) (x : E) : capBump u₀ η x =
    if x = 0 then 0 else max 0 (⟪x, u₀.1⟫ - (1 - η) * ‖x‖) ^ 3 / ‖x‖ ^ 2 := by rfl

private lemma capBump_sph (u₀ u : S₁) (η : ℝ) :
    capBump u₀ η u.1 = max 0 (⟪u.1, u₀.1⟫ - (1 - η)) ^ 3 := by
  simp [capBump_apply, ne_zero_of_mem_sphere one_ne_zero u, norm_eq_of_mem_sphere u]
private lemma capBump_le_one {u₀ u : S₁} {η : ℝ} (hη1 : η ≤ 1) : capBump u₀ η u.1 ≤ 1 := by
  rw [capBump_sph]
  have hcs := real_inner_le_norm u.1 u₀.1
  rw [norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere u₀, mul_one] at hcs
  exact pow_le_one₀ (le_max_left 0 _) (max_le zero_le_one (by linarith))

private lemma capBump_mem_homogC2 (u₀ : S₁) (η : ℝ) : capBump u₀ η ∈ homogC2Submodule n := by
  rw [ConvexBody.mem_homogC2Submodule_iff]; refine ⟨?_, fun x c hc ↦ ?_⟩
  · let F : E → ℝ := fun y ↦ (fun t : ℝ ↦ max 0 t ^ 3) (⟪y, u₀.1⟫ - (1 - η) * ‖y‖) / ‖y‖ ^ 2
    refine (show ContDiffOn ℝ 2 F ({0}ᶜ : Set E) from fun x hx ↦ ?_).congr fun y hy ↦ by
      simp [capBump_apply, mem_compl_singleton_iff.mp hy, F]
    have hx0 : x ≠ 0 := mem_compl_singleton_iff.mp hx
    have hnorm : ContDiffAt ℝ 2 (fun y : E ↦ ‖y‖) x := contDiffAt_norm ℝ hx0
    have hin : ContDiffAt ℝ 2 (fun y : E ↦ ⟪y, u₀.1⟫) x :=
      (contDiff_id.inner ℝ contDiff_const).contDiffAt
    exact ((contDiff_posCube.contDiffAt.comp x (hin.sub (contDiffAt_const.mul hnorm))).div
      (hnorm.pow 2) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx0))).contDiffWithinAt
  · rcases hc.eq_or_lt with rfl | hc_pos; · simp [capBump_apply]
    by_cases hx : x = 0; · simp [hx, capBump_apply]
    have hcx : c • x ≠ 0 := smul_ne_zero hc_pos.ne' hx
    set a : ℝ := ⟪x, u₀.1⟫ - (1 - η) * ‖x‖
    have harg : ⟪c • x, u₀.1⟫ - (1 - η) * ‖c • x‖ = c * a := by
      rw [real_inner_smul_left, norm_smul, Real.norm_of_nonneg hc_pos.le]; dsimp only [a]; ring
    have hmx : max 0 (c * a) = c * max 0 a := by
      rcases le_total 0 a with ha | ha
      · rw [max_eq_right (mul_nonneg hc_pos.le ha), max_eq_right ha]
      · rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos hc_pos.le ha), max_eq_left ha, mul_zero]
    rw [capBump_apply, capBump_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hcx,
      ite_eq_right_iff.mpr fun h ↦ absurd h hx, harg, hmx, mul_pow, norm_smul,
      Real.norm_of_nonneg hc_pos.le, mul_pow,
      show c ^ 3 * max 0 a ^ 3 = c ^ 2 * (c * max 0 a ^ 3) by ring,
      mul_div_mul_left _ _ (pow_ne_zero 2 hc_pos.ne'), mul_div_assoc]

private lemma cont_capBump (u₀ : S₁) (η : ℝ) : Continuous fun u : S₁ ↦ capBump u₀ η u.1 :=
  (homogC2RestrictSphere n ⟨capBump u₀ η, capBump_mem_homogC2 u₀ η⟩).continuous.congr fun u ↦
    ConvexBody.homogC2RestrictSphere_apply _ u

private lemma fmv_capBump_consTail_c2 (hn : 2 ≤ n) {L Bp : ConvexBody E} (u₀ : S₁) {η : ℝ}
    (hsupp : ∀ u : S₁, 1 - η ≤ ⟪u.1, u₀.1⟫ → supp L u.1 = supp Bp u.1)
    {A : Fin (n - 2) → ConvexBody E} (hA : ∀ k, (A k).IsC2Plus) :
    funMixedVolume (fun u ↦ capBump u₀ η u.1) (consTail L A) =
      funMixedVolume (fun u ↦ capBump u₀ η u.1) (consTail Bp A) := by
  let φ : S₁ → ℝ := fun u ↦ capBump u₀ η u.1
  have hB_c2 : (B₁).IsC2Plus := by
    rw [show B₁ = ConvexBody.closedBall (0 : E) 1 zero_le_one from
      SetLike.coe_injective (by rw [ConvexBody.coe_unitBall, ConvexBody.coe_closedBall])]
    exact ConvexBody.IsC2Plus.closedBall 0 zero_lt_one
  obtain ⟨δ, hδ_pos, hMt_ex⟩ :=
    ConvexBody.exists_isC2Plus_innerSupportFun_eq_add_smul (capBump_mem_homogC2 u₀ η)
  let t : ℝ := δ / 2; have ht_pos : 0 < t := half_pos hδ_pos
  obtain ⟨Mt, hMt_c2, hMt_supp⟩ := hMt_ex t (by rw [abs_of_pos ht_pos]; dsimp only [t]; linarith)
  have htφ : t • φ = (fun u : S₁ ↦ supp Mt u.1) - (fun u : S₁ ↦ supp B₁ u.1) := funext fun u ↦ by
    have h := congrFun hMt_supp u.1
    change t * capBump u₀ η u.1 = supp Mt u.1 - supp B₁ u.1
    change supp Mt u.1 = supp B₁ u.1 + t * capBump u₀ η u.1 at h; linarith
  have hswap (X Y : ConvexBody E) : mixedVolume (afTuple X Y A) = mixedVolume (afTuple Y X A) := by
    let τ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
    rw [← ConvexBody.mixedVolume_comp_perm (afTuple Y X A) τ]; congr 1; funext r
    rcases r with ⟨_ | _ | m, hm⟩
    · simp [τ, ConvexBody.afTuple_zero hn, ConvexBody.afTuple_one hn]
    · simp [τ, ConvexBody.afTuple_zero hn, ConvexBody.afTuple_one hn]
    · dsimp only [τ]; rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne
        (Fin.ne_of_val_ne (show m + 2 ≠ 0 by omega)) (Fin.ne_of_val_ne (show m + 2 ≠ 1 by omega)),
        ConvexBody.afTuple_add_two X Y A ⟨m, by omega⟩,
        ConvexBody.afTuple_add_two Y X A ⟨m, by omega⟩]
  let I (X Y : ConvexBody E) : ℝ := ∫ u : S₁, supp X u.1 ∂mixedAreaMeasure (consTail Y A)
  have hexpand (X : ConvexBody E) :
      t * funMixedVolume φ (consTail X A) = (n : ℝ)⁻¹ * (I X Mt - I X B₁) := by
    rw [← ConvexBody.funMixedVolume_smul, htφ,
      ConvexBody.funMixedVolume_sub (int_supp _ Mt) (int_supp _ B₁),
      ConvexBody.funMixedVolume_innerSupportFun (by omega),
      ConvexBody.funMixedVolume_innerSupportFun (by omega),
      ConvexBody.consBody_consTail, ConvexBody.consBody_consTail, hswap Mt X, hswap B₁ X,
      ← ConvexBody.consBody_consTail, ← ConvexBody.consBody_consTail,
      ConvexBody.mixedVolume_eq_inv_mul_integral_mixedAreaMeasure (by omega),
      ConvexBody.mixedVolume_eq_inv_mul_integral_mixedAreaMeasure (by omega), mul_sub]
  have hC_c2 {Y : ConvexBody E} (hY : Y.IsC2Plus) (i : Fin (n - 1)) :
      (consTail Y A i).IsC2Plus := by
    rcases i with ⟨_ | k, hk⟩
    · rw [ConvexBody.consTail_zero hn]; exact hY
    · exact ConvexBody.consTail_add_one Y A ⟨k, by omega⟩ ▸ hA ⟨k, by omega⟩
  have hdiff_int (Y : ConvexBody E) (hY : Y.IsC2Plus) : I L Y - I Bp Y =
      ∫ u : S₁, (supp L u.1 - supp Bp u.1) * LinearMap.mixedDiscriminant
        (fun j ↦ tangentialHessian (supp (consTail Y A
          (finCongr (ConvexBody.finrank_orth_span_sphere (by omega) u) j))) u.1) ∂toSph := by
    dsimp only [I]; rw [← integral_sub (int_supp _ L) (int_supp _ Bp),
      ConvexBody.integral_mixedAreaMeasure_eq_integral_of_isC2Plus (by omega) (hC_c2 hY)]
  have hint_eq : I L Mt - I Bp Mt = I L B₁ - I Bp B₁ := by
    rw [hdiff_int Mt hMt_c2, hdiff_int B₁ hB_c2]; congr 1; funext u
    by_cases hlt : ⟪u.1, u₀.1⟫ < 1 - η
    · have hV : IsOpen {x : E | ⟪x, u₀.1⟫ < (1 - η) * ‖x‖} :=
        isOpen_lt (continuous_id.inner continuous_const) (continuous_const.mul continuous_norm)
      have hev : supp Mt =ᶠ[𝓝 u.1] supp B₁ := by
        rw [hMt_supp]
        filter_upwards [hV.mem_nhds (by simp [norm_eq_of_mem_sphere u, hlt])] with x hx
        change supp B₁ x + t * capBump u₀ η x = supp B₁ x; simp only [capBump_apply]; split_ifs
        · simp
        · rw [max_eq_left (le_of_lt (sub_neg.mpr hx)), zero_pow (by decide : 3 ≠ 0), zero_div,
            mul_zero, add_zero]
      obtain ⟨W, hW_sub, hW_open, huW⟩ := _root_.eventually_nhds_iff.mp hev
      have hgrad : gradient (supp Mt) =ᶠ[𝓝 u.1] gradient (supp B₁) := by
        filter_upwards [hW_open.mem_nhds huW] with y hyW
        have hy : supp Mt =ᶠ[𝓝 y] supp B₁ :=
          _root_.eventually_nhds_iff.mpr ⟨W, hW_sub, hW_open, hyW⟩
        change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (supp Mt) y) = _
        rw [hy.fderiv_eq]; rfl
      congr 2; funext j
      rcases finCongr (ConvexBody.finrank_orth_span_sphere (by omega) u) j with ⟨_ | k, hk⟩
      · rw [ConvexBody.consTail_zero hn, ConvexBody.consTail_zero hn,
          ConvexBody.tangentialHessian_def, ConvexBody.tangentialHessian_def, hgrad.fderiv_eq]
      · rw [ConvexBody.consTail_add_one Mt A ⟨k, by omega⟩,
          ConvexBody.consTail_add_one B₁ A ⟨k, by omega⟩]
    · rw [sub_eq_zero.mpr (hsupp u (not_lt.mp hlt)), zero_mul, zero_mul]
  exact mul_left_cancel₀ ht_pos.ne' (by rw [hexpand L, hexpand Bp, show I L Mt - I L B₁ =
    I Bp Mt - I Bp B₁ by linarith [hint_eq]])

private lemma fmv_capBump_update (hn : 2 ≤ n) {L : ConvexBody E} {v : E} (u₀ : S₁) {η : ℝ}
    (hsupp : ∀ u : S₁, 1 - η ≤ ⟪u.1, u₀.1⟫ → supp L u.1 = supp (v +ᵥ B₁) u.1)
    (C : Fin (n - 1) → ConvexBody E) (i : Fin (n - 1)) :
    funMixedVolume (fun u ↦ capBump u₀ η u.1) (Function.update C i L) =
      funMixedVolume (fun u ↦ capBump u₀ η u.1) (Function.update C i B₁) := by
  let Bp := v +ᵥ B₁; let σ : Equiv.Perm (Fin (n - 1)) := Equiv.swap ⟨0, by omega⟩ i
  let A : Fin (n - 2) → ConvexBody E := fun k ↦ C (σ ⟨k.1 + 1, by omega⟩)
  have hperm (X : ConvexBody E) : (Function.update C i X) ∘ σ = consTail X A := by
    funext j; rcases j with ⟨_ | k, hk⟩
    · change Function.update C i X (σ ⟨0, hk⟩) = consTail X A ⟨0, hk⟩
      rw [Equiv.swap_apply_left, Function.update_self, ConvexBody.consTail_zero hn]
    · have hnei : σ ⟨k + 1, hk⟩ ≠ i := fun h ↦ Fin.ne_of_val_ne (Nat.succ_ne_zero k)
        (σ.injective (h.trans (Equiv.swap_apply_left _ _).symm))
      change Function.update C i X (σ ⟨k + 1, hk⟩) = consTail X A ⟨k + 1, hk⟩
      rw [Function.update_of_ne hnei, ConvexBody.consTail_add_one X A ⟨k, by omega⟩]
  have hct_eq : funMixedVolume (fun u ↦ capBump u₀ η u.1) (consTail L A) =
      funMixedVolume (fun u ↦ capBump u₀ η u.1) (consTail Bp A) := by
    choose Am hAm_c2 hAm_dist using fun (m : ℕ) (k : Fin (n - 2)) ↦
      ConvexBody.exists_isC2Plus_dist_lt (A k) (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1))
    have htend : Tendsto Am atTop (𝓝 A) := tendsto_pi_nhds.mpr fun k ↦
      tendsto_atTop.mpr fun ε hε ↦ by
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
        refine ⟨N, fun m hm ↦ (hAm_dist m k).trans_le ?_⟩
        rw [div_le_iff₀ (by positivity), div_lt_iff₀ hε] at *
        nlinarith [show (N : ℝ) ≤ m from Nat.cast_le.mpr hm]
    have hct (X : ConvexBody E) :
        Continuous (fun D : Fin (n - 2) → ConvexBody E ↦ consTail X D) :=
      continuous_pi fun j ↦ by
        rcases j with ⟨_ | k, hk⟩
        · simpa only [ConvexBody.consTail_zero hn] using continuous_const
        · exact (continuous_apply ⟨k, by omega⟩).congr fun D ↦
            (ConvexBody.consTail_add_one X D ⟨k, by omega⟩).symm
    have hfmv_c := ConvexBody.continuous_funMixedVolume_of_continuous (cont_capBump u₀ η)
    have hseq :
        ((fun D ↦ funMixedVolume (fun u ↦ capBump u₀ η u.1) D) ∘ (fun D ↦ consTail L D) ∘ Am) =
        ((fun D ↦ funMixedVolume (fun u ↦ capBump u₀ η u.1) D) ∘
          (fun D ↦ consTail Bp D) ∘ Am) :=
      funext fun m ↦ fmv_capBump_consTail_c2 hn u₀ hsupp (hAm_c2 m)
    exact tendsto_nhds_unique (hseq ▸ ((hfmv_c.comp (hct L)).tendsto A |>.comp htend))
      ((hfmv_c.comp (hct Bp)).tendsto A |>.comp htend)
  rw [← ConvexBody.funMixedVolume_comp_perm _ (Function.update C i L) σ, hperm L, hct_eq,
    ← hperm Bp, ConvexBody.funMixedVolume_comp_perm, ConvexBody.funMixedVolume_def,
    ConvexBody.funMixedVolume_def]; congr 2
  rw [show Function.update C i Bp = Function.update (Function.update C i B₁) i
    (v +ᵥ Function.update C i B₁ i) by funext j; by_cases hj : j = i <;> simp [hj, Bp],
    ConvexBody.mixedAreaMeasure_update_vadd]

/-- **Cap-bump localization**: if `{u : S₁ | 1 - η ≤ ⟪u.1, u₀.1⟫} ⊆ {u : S₁ | 1 - r ≤ ⟪u.1, p.1⟫}`,
`capBump u₀ η` has identical positive integral against `μ` and `(volume : Measure E).toSphere`. -/
theorem integral_bump_mixedAreaMeasure_eq_toSphere (hn : 2 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1)
    (p u₀ : S₁) {η : ℝ} (hη0 : 0 < η)
    (hsub : {u : S₁ | 1 - η ≤ ⟪u.1, u₀.1⟫} ⊆ {u : S₁ | 1 - r ≤ ⟪u.1, p.1⟫}) (s : ℕ) :
    let L := lensBody 1 0 p r zero_lt_one hr0 (hr.trans_eq (div_one (1 : ℝ)).symm)
    ∫ u : S₁, capBump u₀ η u.1 ∂mixedAreaMeasure (lensBallTuple L s) =
        ∫ u : S₁, capBump u₀ η u.1 ∂toSph ∧ 0 < ∫ u : S₁, capBump u₀ η u.1 ∂toSph := by
  intro L
  have hsupp (u : S₁) (hu : 1 - η ≤ ⟪u.1, u₀.1⟫) :
      supp L u.1 = supp ((-(1 - r) • p.1) +ᵥ B₁) u.1 := by
    have hup : 1 - r ≤ ⟪u.1, p.1⟫ := hsub hu
    rw [supp_lens_nonneg hr0 hr (le_trans (sub_nonneg.mpr hr) hup),
      lensSupportProfile_of_le_cos (by rwa [cos_sphericalDist]), cos_sphericalDist,
      ConvexBody.innerSupportFun_vadd, ConvexBody.innerSupportFun_unitBall,
      norm_eq_of_mem_sphere u, neg_smul, inner_neg_left, real_inner_smul_left,
      real_inner_comm p.1 u.1]
    ring
  have hfmv (k : ℕ) : funMixedVolume (fun u ↦ capBump u₀ η u.1) (prefTuple L B₁ k) =
      funMixedVolume (fun u ↦ capBump u₀ η u.1) (prefTuple L B₁ 0) := by
    induction k with
    | zero => rfl
    | succ m ih =>
      by_cases hmn : m < n - 1
      · obtain ⟨hupdL, hupdB⟩ := prefTuple_update L B₁ hmn
        rw [← hupdL, fmv_capBump_update hn u₀ hsupp _ ⟨m, hmn⟩, hupdB, ih]
      · rw [show prefTuple L B₁ (m + 1) = prefTuple L B₁ m from
          funext fun j ↦ by simp [prefTuple, show j.1 < m by omega, show j.1 < m + 1 by omega], ih]
  refine ⟨?_, ?_⟩
  · have h := hfmv (s - 1)
    rw [show prefTuple L B₁ (s - 1) = lensBallTuple L s from rfl,
      show prefTuple L B₁ 0 = fun _ ↦ B₁ from funext fun _ ↦ by simp [prefTuple],
      ConvexBody.funMixedVolume_def, ConvexBody.funMixedVolume_def,
      ConvexBody.mixedAreaMeasure_unitBall (by omega : 1 ≤ n)] at h
    exact mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega : n ≠ 0))) h
  · have hφ_cont := cont_capBump u₀ η
    have hφ_nn (u : S₁) : 0 ≤ capBump u₀ η u.1 := by
      rw [capBump_sph]; exact pow_nonneg (le_max_left 0 _) 3
    let U : Set S₁ := {u : S₁ | (η ^ 3 / 2) < capBump u₀ η u.1}
    have hU_open : IsOpen U := isOpen_lt continuous_const hφ_cont
    have hu₀U : u₀ ∈ U := by
      change (η ^ 3 / 2) < capBump u₀ η u₀.1
      rw [capBump_sph, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u₀, one_pow,
        show (1 : ℝ) - (1 - η) = η by ring, max_eq_right hη0.le]; linarith [pow_pos hη0 3]
    have : Nontrivial E :=
      Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
    have hU_pos : 0 < (toSph).real U :=
      ENNReal.toReal_pos (hU_open.measure_pos toSph ⟨u₀, hu₀U⟩).ne' (measure_ne_top toSph U)
    have hlow : (η ^ 3 / 2) * (toSph).real U ≤ ∫ u in U, capBump u₀ η u.1 ∂toSph := by
      rw [show (η ^ 3 / 2) * (toSph).real U = ∫ _ in U, (η ^ 3 / 2) ∂toSph by
        rw [setIntegral_const, smul_eq_mul, mul_comm]]
      exact setIntegral_mono_on (integrableOn_const (measure_ne_top toSph U))
        (int_cont toSph hφ_cont).integrableOn hU_open.measurableSet fun _ hu ↦ le_of_lt hu
    have hle_all : ∫ u in U, capBump u₀ η u.1 ∂toSph ≤ ∫ u : S₁, capBump u₀ η u.1 ∂toSph :=
      setIntegral_le_integral (int_cont toSph hφ_cont) (ae_of_all _ hφ_nn)
    linarith [mul_pos (show 0 < η ^ 3 / 2 by positivity) hU_pos]

private lemma exists_cap_voronoi {T : Finset S₁} {p u₀ : S₁} (hp : p ∈ T)
    (hvor : ∀ q ∈ T, q ≠ p → ⟪u₀.1, q.1⟫ < ⟪u₀.1, p.1⟫) {V : Set S₁} (hV_open : IsOpen V)
    (hu₀V : u₀ ∈ V) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ {u : S₁ | 1 - η ≤ ⟪u.1, u₀.1⟫} ⊆ Vor T p ∩ V := by
  classical
  let U : Set S₁ := (⋂ q ∈ T.filter (· ≠ p), {u : S₁ | ⟪u.1, q.1⟫ < ⟪u.1, p.1⟫}) ∩ V
  have hU_open : IsOpen U := (isOpen_biInter_finset fun _ _ ↦ isOpen_lt
    (continuous_subtype_val.inner continuous_const)
    (continuous_subtype_val.inner continuous_const)).inter hV_open
  obtain ⟨ε, hε, hball_U⟩ := isOpen_iff.mp hU_open u₀ ⟨by
    simp only [mem_iInter, Finset.mem_filter]; exact fun q hq ↦ hvor q hq.1 hq.2, hu₀V⟩
  let η : ℝ := min (1 / 2 : ℝ) (ε ^ 2 / 4)
  refine ⟨η, lt_min (by norm_num) (by positivity), min_le_left _ _, fun u hu ↦ ?_⟩
  have hu_ge : 1 - η ≤ ⟪u.1, u₀.1⟫ := hu
  have huU : u ∈ U := hball_U <| mem_ball.mpr <| (sq_lt_sq₀ dist_nonneg hε.le).mp <| by
    rw [dist_sq_unitSphere_eq]
    nlinarith [hu_ge, min_le_right (1 / 2 : ℝ) (ε ^ 2 / 4), sq_pos_of_pos hε]
  refine ⟨(mem_sphericalVoronoiCell_iff_forall_inner_le hp).mpr fun q hq ↦ ?_, huU.2⟩
  by_cases hqp : q = p; · subst hqp; exact le_rfl
  · have h1 := huU.1; simp only [mem_iInter, Finset.mem_filter] at h1
    exact le_of_lt (h1 q ⟨hq, hqp⟩)

/-- **Positivity of Voronoi-cell mixed area measure**: for `2 ≤ n`, `0 < r ≤ 1`, and `p ∈ T`,
`mixedAreaMeasure (lensBallTuple L_p s)` assigns positive mass to `sphericalVoronoiCell T p`. -/
theorem measureReal_sphericalVoronoiCell_mixedAreaMeasure_pos (hn : 2 ≤ n) {r : ℝ} (hr0 : 0 < r)
    (hr : r ≤ 1) {T : Finset S₁} {p : S₁} (hp : p ∈ T) (s : ℕ) :
    let L := lensBody 1 0 p r zero_lt_one hr0 (hr.trans_eq (div_one (1 : ℝ)).symm)
    0 < (mixedAreaMeasure (lensBallTuple L s)).real (Vor T p) := by
  intro L; let μ := mixedAreaMeasure (lensBallTuple L s); let NFi := Vor T p
  obtain ⟨η, hη0, hη_half, hcap⟩ := exists_cap_voronoi hp
    (fun q _ hqp ↦ by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere p, one_pow]
      exact inner_lt_one_sph hqp)
    (V := {u : S₁ | 1 - r / 2 < ⟪u.1, p.1⟫})
    (isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const))
    (by
      change 1 - r / 2 < ⟪p.1, p.1⟫
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere p, one_pow]; linarith)
  have hcap_r : {u : S₁ | 1 - η ≤ ⟪u.1, p.1⟫} ⊆ {u : S₁ | 1 - r ≤ ⟪u.1, p.1⟫} := fun u hu ↦ by
    have h2 : 1 - r / 2 < ⟪u.1, p.1⟫ := (hcap hu).2; change 1 - r ≤ ⟪u.1, p.1⟫; linarith
  obtain ⟨hbeq, hbp⟩ := integral_bump_mixedAreaMeasure_eq_toSphere hn hr0 hr p p hη0 hcap_r s
  have hle_ind (u : S₁) : capBump p η u.1 ≤ NFi.indicator (fun _ ↦ (1 : ℝ)) u := by
    by_cases hu : u ∈ NFi
    · rw [indicator_of_mem hu]; exact capBump_le_one (by linarith)
    · rw [indicator_of_notMem hu, capBump_sph, max_eq_left (by
        have hlt : ⟪u.1, p.1⟫ < 1 - η := not_le.mp fun hge ↦ hu (hcap hge).1; linarith),
        zero_pow (by decide : 3 ≠ 0)]
  have hint_le := integral_mono (int_cont μ (cont_capBump p η))
    ((integrable_const (1 : ℝ)).indicator (isClosed_sphericalVoronoiCell T p).measurableSet) hle_ind
  rw [integral_indicator (isClosed_sphericalVoronoiCell T p).measurableSet,
    setIntegral_const, smul_eq_mul, mul_one] at hint_le; linarith [hbeq, hbp]

/-! ### Section 4: $\mathrm{O}((\mathbb{R} \cdot p)^\perp)$ Haar Averaging and Step II -/

private lemma exists_orth_eq {m : ℕ} {x y : EuclideanSpace ℝ (Fin m)} (hnorm : ‖x‖ = ‖y‖) :
    ∃ Q : OrthG (Fin m) ℝ, orthToLinearIsometryEquiv Q x = y := by
  by_cases hxy : x = y; · exact ⟨1, by subst hxy; simp [map_one]⟩
  let v : EuclideanSpace ℝ (Fin m) := x - y
  have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
  let f : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    LinearMap.id - ((2 / ‖v‖ ^ 2 : ℝ) • (innerSL ℝ v).toLinearMap).smulRight v
  have hf_ap (z : EuclideanSpace ℝ (Fin m)) : f z = z - (2 * ⟪v, z⟫ / ‖v‖ ^ 2) • v := by
    simp only [f, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.coe_smulRight,
      LinearMap.smul_apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply, smul_eq_mul]
    congr 1; ring_nf
  have hf_nrm (z : EuclideanSpace ℝ (Fin m)) : ‖f z‖ = ‖z‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      rw [hf_ap, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_right, real_inner_comm z v]; field_simp [hv_pos.ne']; ring
  have hf_inv (z : EuclideanSpace ℝ (Fin m)) : f (f z) = z := by
    rw [hf_ap (f z), hf_ap z, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hv_pos.ne',
      show 2 * (⟪v, z⟫ - 2 * ⟪v, z⟫) / ‖v‖ ^ 2 = -(2 * ⟪v, z⟫ / ‖v‖ ^ 2) by ring]; module
  obtain ⟨Q, hQ⟩ :=
    orthToLinearIsometryEquiv_surjective m ⟨LinearEquiv.ofInvolutive f hf_inv, hf_nrm⟩
  refine ⟨Q, ?_⟩; rw [hQ]; change f x = y; rw [hf_ap]
  have hxv : 2 * ⟪v, x⟫ = ‖v‖ ^ 2 := by
    dsimp only [v]; rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq,
      real_inner_comm y x, hnorm]; ring
  rw [hxv, div_self hv_pos.ne', one_smul]; dsimp only [v]; abel

private def oPr (p : S₁) (x : E) : (ℝ ∙ p.1)ᗮ :=
  ⟨x - ⟪x, p.1⟫ • p.1, Submodule.mem_orthogonal_singleton_iff_inner_left.mpr <| by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere p, one_pow, mul_one, sub_self]⟩
private def eOF (p : S₁) (V : (ℝ ∙ p.1)ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ p.1)ᗮ) (x : E) : E :=
  ⟪x, p.1⟫ • p.1 + (V (oPr p x) : E)
private lemma eOF_comp (p : S₁) (V₁ V₂ : (ℝ ∙ p.1)ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ p.1)ᗮ) (x : E) :
    eOF p V₁ (eOF p V₂ x) = eOF p (V₂.trans V₁) x := by
  have hin : ⟪eOF p V₂ x, p.1⟫ = ⟪x, p.1⟫ := by
    dsimp only [eOF]; rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere p, one_pow, mul_one, orth_in (V₂ (oPr p x)), add_zero]
  have hpr : oPr p (eOF p V₂ x) = V₂ (oPr p x) := by
    apply Subtype.ext; change eOF p V₂ x - ⟪eOF p V₂ x, p.1⟫ • p.1 = _
    rw [hin]; dsimp only [eOF]; abel
  conv_lhs => rw [eOF]
  rw [hin, hpr, eOF, LinearIsometryEquiv.trans_apply]

private def eOE (p : S₁) (V : (ℝ ∙ p.1)ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ p.1)ᗮ) : E ≃ₗᵢ[ℝ] E :=
  { toFun := eOF p V
    map_add' := fun x y ↦ by
      have hlin : oPr p (x + y) = oPr p x + oPr p y :=
        Subtype.ext (by simp only [oPr, Submodule.coe_add, inner_add_left]; module)
      dsimp only [eOF]; rw [inner_add_left, hlin, map_add, Submodule.coe_add]; module
    map_smul' := fun c x ↦ by
      have hlin : oPr p (c • x) = c • oPr p x :=
        Subtype.ext (by simp only [oPr, Submodule.coe_smul, real_inner_smul_left]; module)
      dsimp only [eOF]; rw [real_inner_smul_left, hlin, map_smul, Submodule.coe_smul]
      simp only [RingHom.id_apply]; module
    invFun := eOF p V.symm
    left_inv := fun x ↦ by
      rw [eOF_comp, LinearIsometryEquiv.self_trans_symm]
      change ⟪x, p.1⟫ • p.1 + (x - ⟪x, p.1⟫ • p.1) = x; abel
    right_inv := fun x ↦ by
      rw [eOF_comp, LinearIsometryEquiv.symm_trans_self]
      change ⟪x, p.1⟫ • p.1 + (x - ⟪x, p.1⟫ • p.1) = x; abel
    norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      change ‖⟪x, p.1⟫ • p.1 + (V (oPr p x) : E)‖ ^ 2 = ‖x‖ ^ 2
      conv_rhs => rw [show x = ⟪x, p.1⟫ • p.1 + (oPr p x : E) by
        change x = ⟪x, p.1⟫ • p.1 + (x - ⟪x, p.1⟫ • p.1); abel]
      rw [norm_add_sq_real, norm_add_sq_real, real_inner_smul_left,
        real_inner_comm (V (oPr p x) : E) p.1, orth_in (V (oPr p x)), real_inner_smul_left,
        real_inner_comm (oPr p x : E) p.1, orth_in (oPr p x), Submodule.norm_coe, V.norm_map,
        ← Submodule.norm_coe] }

private def rotEq {m : ℕ} (p : S₁) (eW : (ℝ ∙ p.1)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (Q : OrthG (Fin m) ℝ) : E ≃ₗᵢ[ℝ] E :=
  eOE p (eW.trans ((orthToLinearIsometryEquiv Q).trans eW.symm))
private def rotSph {m : ℕ} (p : S₁) (eW : (ℝ ∙ p.1)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (Q : OrthG (Fin m) ℝ) (u : S₁) : S₁ :=
  ⟨rotEq p eW Q u.1,
    by rw [mem_sphere_zero_iff_norm, (rotEq p eW Q).norm_map, norm_eq_of_mem_sphere u]⟩
private def rotHomeo {m : ℕ} (p : S₁) (eW : (ℝ ∙ p.1)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (Q : OrthG (Fin m) ℝ) : S₁ ≃ₜ S₁ :=
  { toFun := rotSph p eW Q
    invFun := fun u ↦ ⟨(rotEq p eW Q).symm u.1, by
      rw [mem_sphere_zero_iff_norm, (rotEq p eW Q).symm.norm_map, norm_eq_of_mem_sphere u]⟩
    left_inv := fun u ↦ Subtype.ext ((rotEq p eW Q).symm_apply_apply u.1)
    right_inv := fun u ↦ Subtype.ext ((rotEq p eW Q).apply_symm_apply u.1)
    continuous_toFun := Continuous.subtype_mk
      ((rotEq p eW Q).continuous.comp continuous_subtype_val) fun u ↦ (rotSph p eW Q u).2
    continuous_invFun := Continuous.subtype_mk
      ((rotEq p eW Q).symm.continuous.comp continuous_subtype_val) fun u ↦ by
        rw [Function.comp_apply, mem_sphere_zero_iff_norm, (rotEq p eW Q).symm.norm_map,
          norm_eq_of_mem_sphere u] }

private lemma rotEq_self {m : ℕ} (p : S₁) (eW : (ℝ ∙ p.1)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (Q : OrthG (Fin m) ℝ) : rotEq p eW Q p.1 = p.1 := by
  have hpr : oPr p p.1 = 0 := Subtype.ext (by simp [oPr, norm_eq_of_mem_sphere p])
  change ⟪p.1, p.1⟫ • p.1 +
    ((eW.trans ((orthToLinearIsometryEquiv Q).trans eW.symm)) (oPr p p.1) : E) = p.1
  rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere p, one_pow, one_smul, hpr, map_zero,
    Submodule.coe_zero, add_zero]
private lemma inner_rotEq_self {m : ℕ} (p : S₁)
    (eW : (ℝ ∙ p.1)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) (Q : OrthG (Fin m) ℝ) (x : E) :
    ⟪rotEq p eW Q x, p.1⟫ = ⟪x, p.1⟫ := by
  rw [← rotEq_self p eW Q, (rotEq p eW Q).inner_map_map, rotEq_self p eW Q]
private lemma cont_rotSph {m : ℕ} (p : S₁) (eW : (ℝ ∙ p.1)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :
    Continuous (fun q : OrthG (Fin m) ℝ × S₁ ↦ rotSph p eW q.1 q.2) := by
  have hsub : Continuous (fun u : S₁ ↦ u.1 - ⟪u.1, p.1⟫ • p.1) :=
    continuous_subtype_val.sub
      ((Continuous.inner (𝕜 := ℝ) continuous_subtype_val continuous_const).smul continuous_const)
  have hpr : Continuous (fun u : S₁ ↦ eW (oPr p u.1)) :=
    eW.continuous.comp (Continuous.subtype_mk hsub fun u ↦ (oPr p u.1).2)
  have hact : Continuous (fun q : OrthG (Fin m) ℝ × S₁ ↦
      (eW.symm ((orthToLinearIsometryEquiv q.1) (eW (oPr p q.2.1))) : E)) :=
    continuous_subtype_val.comp (eW.symm.continuous.comp
      (((continuous_orthToLinearIsometryEquiv m).comp continuous_fst).clm_apply
        (hpr.comp continuous_snd)))
  exact Continuous.subtype_mk
    (((Continuous.inner (𝕜 := ℝ) (continuous_subtype_val.comp continuous_snd) continuous_const).smul
      continuous_const).add hact) fun q ↦ (rotSph p eW q.1 q.2).2

/-- **Step II mixed-area Voronoi inequality for the lens support function**: for `2 ≤ n`,
`0 < r ≤ 1`, a finite hemisphere-blocking set `T ⊆ S₁`, and `p ∈ T`, the `μ`-average of
`L_p.innerSupportFun` on `N_{F_i}` is at most its `μ`-average on `N_F`. -/
theorem voronoiCell_lensBody_mixedAreaMeasure_le (hn : 2 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1)
    {T : Finset S₁} (hT : ∀ v : S₁, ¬ (T : Set S₁) ⊆ openHemisphere v.1)
    {p : S₁} (hp : p ∈ T) (s : ℕ) :
    let L := lensBody 1 0 p r zero_lt_one hr0 (hr.trans_eq (div_one (1 : ℝ)).symm)
    let C := lensBallTuple L s; let μ := mixedAreaMeasure C
    let NFi := Vor T p; let NF := Vor (antip p) p
    (∫ u in NFi, supp L u.1 ∂μ) / μ.real NFi ≤ (∫ u in NF, supp L u.1 ∂μ) / μ.real NF ∧
      ∫ u in NFi, supp L u.1 ∂μ ≤ ((∫ u in NF, supp L u.1 ∂μ) / μ.real NF) * μ.real NFi := by
  intro L C μ NFi NF; have hr1 : r ≤ 1 / 1 := hr.trans_eq (div_one (1 : ℝ)).symm
  have hNFi_pos := measureReal_sphericalVoronoiCell_mixedAreaMeasure_pos hn hr0 hr hp s
  obtain ⟨hNF_pos, _, _, _, _⟩ := integral_closedHemisphere_lensBallTuple_div_eq hn hr0 hr p s
  have hNF_eq : NF = closedHemisphere p.1 :=
    sphericalVoronoiCell_antipodalPair_eq_closedHemisphere p
  have hNFi_sub : NFi ⊆ NF := hNF_eq ▸ sphericalVoronoiCell_subset_closedHemisphere hT p
  have hNFi_m : MeasurableSet NFi := (isClosed_sphericalVoronoiCell T p).measurableSet
  have hNF_m : MeasurableSet NF := (isClosed_sphericalVoronoiCell _ p).measurableSet
  let W := (ℝ ∙ p.1)ᗮ; let m : ℕ := Module.finrank ℝ W
  have hm_pos : 0 < m := by
    have hsum := (ℝ ∙ p.1).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton (ne_zero_of_mem_sphere one_ne_zero p),
      finrank_euclideanSpace_fin] at hsum
    dsimp only [m, W]; omega
  have : Nontrivial W := Module.nontrivial_of_finrank_pos hm_pos
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W); have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀
  let θ₀ : sphere (0 : W) 1 := ⟨‖w₀‖⁻¹ • w₀, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw₀_pos.le),
      inv_mul_cancel₀ hw₀_pos.ne']⟩
  obtain ⟨eW⟩ : Nonempty (W ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) := ⟨(stdOrthonormalBasis ℝ W).repr⟩
  have hrotS_c := cont_rotSph p eW
  have hrot_mp (Q : OrthG (Fin m) ℝ) : MeasurePreserving (rotSph p eW Q) μ μ := by
    refine ⟨(rotHomeo p eW Q).continuous.measurable, ?_⟩
    have hmap := ConvexBody.mixedAreaMeasure_map_linearIsometryEquiv (rotEq p eW Q) C
    rwa [map_lensBallTuple_lensBody_linearIsometryEquiv (rotEq p eW Q) (rotEq_self p eW Q)
      zero_lt_one hr0 hr1 s] at hmap
  let ν := orthogonalHaarProbMeasure m
  let ψ (u : S₁) : ℝ := ∫ Q, NFi.indicator (fun _ ↦ (1 : ℝ)) (rotSph p eW Q u) ∂ν
  have hψ_in {u₁ u₂ : S₁} (hc : ⟪u₁.1, p.1⟫ = ⟪u₂.1, p.1⟫) : ψ u₁ = ψ u₂ := by
    have hnrm : ‖eW (oPr p u₁.1)‖ = ‖eW (oPr p u₂.1)‖ := by
      rw [eW.norm_map, eW.norm_map, ← Submodule.norm_coe, ← Submodule.norm_coe]
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      change ‖u₁.1 - ⟪u₁.1, p.1⟫ • p.1‖ ^ 2 = ‖u₂.1 - ⟪u₂.1, p.1⟫ • p.1‖ ^ 2
      rw [norm_sub_sq_real, norm_sub_sq_real, norm_eq_of_mem_sphere u₁,
        norm_eq_of_mem_sphere u₂, norm_smul, norm_smul, norm_eq_of_mem_sphere p, mul_one,
        mul_one, real_inner_smul_right, real_inner_smul_right, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs, hc]
    obtain ⟨Q₀, hQ₀⟩ := exists_orth_eq hnrm
    have hstep (Q : OrthG (Fin m) ℝ) : rotSph p eW (Q * Q₀) u₁ = rotSph p eW Q u₂ := by
      apply Subtype.ext
      change ⟪u₁.1, p.1⟫ • p.1 +
          (eW.symm (orthToLinearIsometryEquiv (Q * Q₀) (eW (oPr p u₁.1))) : E) =
        ⟪u₂.1, p.1⟫ • p.1 + (eW.symm (orthToLinearIsometryEquiv Q (eW (oPr p u₂.1))) : E)
      rw [hc, ← hQ₀]; congr 3; simp [orthToLinearIsometryEquiv_apply, Matrix.mulVec_mulVec]
    dsimp only [ψ]
    rw [← integral_mul_right_eq_self
      (fun Q ↦ NFi.indicator (fun _ ↦ (1 : ℝ)) (rotSph p eW Q u₁)) Q₀]
    simp_rw [hstep]
  let Ψ (t : ℝ) : ℝ := ψ (polarSphere p (θ₀, t))
  have hψ_NF (u : S₁) : ψ u = Ψ (sphericalDist u p) :=
    hψ_in (by rw [inner_polarSphere_self, cos_sphericalDist])
  have hΨ_anti : AntitoneOn Ψ (Icc 0 (Real.pi / 2)) := by
    intro t₁ ht₁ t₂ ht₂ h12; dsimp only [Ψ, ψ]
    have hint (u : S₁) :
        Integrable (fun Q ↦ NFi.indicator (fun _ ↦ (1 : ℝ)) (rotSph p eW Q u)) ν :=
      Integrable.of_bound ((measurable_const.indicator hNFi_m).comp
        (hrotS_c.comp (continuous_id.prodMk continuous_const)).measurable).aestronglyMeasurable
        1 (ae_of_all _ fun Q ↦ by by_cases h : rotSph p eW Q u ∈ NFi <;> simp [h])
    refine integral_mono (hint _) (hint _) fun Q ↦ ?_
    let γQ (t : ℝ) : S₁ := rotSph p eW Q (polarSphere p (θ₀, t))
    by_cases hmem2 : γQ t₂ ∈ NFi
    · rw [show rotSph p eW Q (polarSphere p (θ₀, t₂)) = γQ t₂ from rfl, indicator_of_mem hmem2]
      have hmem1 : γQ t₁ ∈ NFi := by
        let VQ : W ≃ₗᵢ[ℝ] W := eW.trans ((orthToLinearIsometryEquiv Q).trans eW.symm)
        let w : E := (VQ θ₀.1 : E)
        have hpol (t : ℝ) : (γQ t).1 = Real.cos t • p.1 + Real.sin t • w := by
          have hin := inner_polarSphere_self p θ₀ t
          have hpr : oPr p (polarSphere p (θ₀, t)).1 = Real.sin t • θ₀.1 := by
            apply Subtype.ext
            change (polarSphere p (θ₀, t)).1 - ⟪(polarSphere p (θ₀, t)).1, p.1⟫ • p.1 =
              Real.sin t • (θ₀.1 : E)
            rw [hin, coe_polarSphere, add_sub_cancel_left]
          change ⟪(polarSphere p (θ₀, t)).1, p.1⟫ • p.1 +
            (VQ (oPr p (polarSphere p (θ₀, t)).1) : E) = _
          rw [hin, hpr, map_smul, Submodule.coe_smul]
        have hexp (t : ℝ) (q : S₁) :
            ⟪(γQ t).1, q.1⟫ = Real.cos t * ⟪p.1, q.1⟫ + Real.sin t * ⟪w, q.1⟫ := by
          rw [hpol t, inner_add_left, real_inner_smul_left, real_inner_smul_left]
        have hexp_p (t : ℝ) : ⟪(γQ t).1, p.1⟫ = Real.cos t := by
          rw [hexp t p, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere p, one_pow, mul_one,
            orth_in (VQ θ₀.1), mul_zero, add_zero]
        rw [mem_sphericalVoronoiCell_iff_forall_inner_le hp] at hmem2 ⊢
        intro q hq; have h2 := hmem2 q hq
        rw [hexp t₂ q, hexp_p t₂] at h2; rw [hexp t₁ q, hexp_p t₁]
        have h1pq : 0 ≤ 1 - ⟪p.1, q.1⟫ := by
          have hcs := real_inner_le_norm p.1 q.1
          rw [norm_eq_of_mem_sphere p, norm_eq_of_mem_sphere q, mul_one] at hcs; linarith
        have hcos1_nn := Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht₁.1, Real.pi_pos], ht₁.2⟩
        have hcos_le := Real.antitoneOn_cos ⟨ht₁.1, ht₁.2.trans (by linarith [Real.pi_pos])⟩
          ⟨ht₂.1, ht₂.2.trans (by linarith [Real.pi_pos])⟩ h12
        have hsin1_nn :=
          Real.sin_nonneg_of_nonneg_of_le_pi ht₁.1 (ht₁.2.trans (by linarith [Real.pi_pos]))
        have hsin_le := Real.monotoneOn_sin ⟨by linarith [ht₁.1, Real.pi_pos], ht₁.2⟩
          ⟨by linarith [ht₂.1, Real.pi_pos], ht₂.2⟩ h12
        rcases le_or_gt ⟪w, q.1⟫ 0 with hwq | hwq
        · linarith [mul_nonneg hcos1_nn h1pq, mul_nonpos_of_nonneg_of_nonpos hsin1_nn hwq]
        · linarith [h2, mul_le_mul_of_nonneg_right hsin_le hwq.le,
            mul_le_mul_of_nonneg_right hcos_le h1pq]
      rw [show rotSph p eW Q (polarSphere p (θ₀, t₁)) = γQ t₁ from rfl, indicator_of_mem hmem1]
    · rw [show rotSph p eW Q (polarSphere p (θ₀, t₂)) = γQ t₂ from rfl,
        indicator_of_notMem hmem2]
      by_cases hmem1 : rotSph p eW Q (polarSphere p (θ₀, t₁)) ∈ NFi <;> simp [hmem1]
  let An : ℝ := (∫ u in NF, supp L u.1 ∂μ) / μ.real NF; let g : S₁ → ℝ := fun u ↦ supp L u.1 - An
  have hg_cont : Continuous g := (cont_supp L).sub continuous_const
  have hg_NF_zero : ∫ u in NF, g u ∂μ = 0 := by
    dsimp only [g, An]; rw [integral_sub (int_supp μ L).integrableOn
      (integrableOn_const (measure_ne_top μ NF)), setIntegral_const, smul_eq_mul,
      mul_comm (μ.real NF), div_mul_cancel₀ _ hNF_pos.ne', sub_self]
  have hg_rot (Q : OrthG (Fin m) ℝ) (u : S₁) : g (rotSph p eW Q u) = g u := by
    dsimp only [g]; congr 1
    rw [innerSupportFun_lensBody_zero zero_lt_one hr0 hr1 p (rotSph p eW Q u),
      innerSupportFun_lensBody_zero zero_lt_one hr0 hr1 p u, antipodalDist_eq_arccos_abs_inner,
      antipodalDist_eq_arccos_abs_inner]
    exact congrArg (fun c : ℝ ↦ lensSupportProfile r (Real.arccos |c|))
      (inner_rotEq_self p eW Q u.1)
  have hrot_NF (Q : OrthG (Fin m) ℝ) (u : S₁) : rotSph p eW Q u ∈ NF ↔ u ∈ NF := by
    rw [hNF_eq, mem_closedHemisphere, mem_closedHemisphere]
    change 0 ≤ ⟪rotEq p eW Q u.1, p.1⟫ ↔ 0 ≤ ⟪u.1, p.1⟫; rw [inner_rotEq_self p eW Q u.1]
  have hQ_eq (Q : OrthG (Fin m) ℝ) : ∫ u in NFi, g u ∂μ =
      ∫ u in NF, g u * NFi.indicator (fun _ ↦ (1 : ℝ)) (rotSph p eW Q u) ∂μ := by
    rw [← integral_indicator hNFi_m,
      ← (hrot_mp Q).integral_comp (rotHomeo p eW Q).measurableEmbedding (NFi.indicator g),
      ← integral_indicator hNF_m]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    by_cases huNF : u ∈ NF
    · rw [indicator_of_mem huNF]; change (NFi.indicator g) (rotSph p eW Q u) = _
      by_cases huNFi : rotSph p eW Q u ∈ NFi <;> simp [huNFi, hg_rot Q u]
    · have hnot : rotSph p eW Q u ∉ NFi := fun hm ↦ huNF ((hrot_NF Q u).mp (hNFi_sub hm))
      change (NFi.indicator g) (rotSph p eW Q u) = _; simp [huNF, hnot]
  let Fp : S₁ × OrthG (Fin m) ℝ → ℝ :=
    fun z ↦ g z.1 * NFi.indicator (fun _ ↦ (1 : ℝ)) (rotSph p eW z.2 z.1)
  have hFp : Integrable Fp ((μ.restrict NF).prod ν) := by
    let _ : CompactSpace S₁ := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hg_cont.continuousOn
    have hmeas : Measurable Fp := (hg_cont.measurable.comp measurable_fst).mul
      ((measurable_const.indicator hNFi_m).comp
        (hrotS_c.comp (continuous_snd.prodMk continuous_fst)).measurable)
    refine Integrable.of_bound hmeas.aestronglyMeasurable M (ae_of_all _ fun z ↦ ?_)
    dsimp only [Fp]; rw [Real.norm_eq_abs, abs_mul]
    have hind : |NFi.indicator (fun _ ↦ (1 : ℝ)) (rotSph p eW z.2 z.1)| ≤ 1 := by
      by_cases h : rotSph p eW z.2 z.1 ∈ NFi <;> simp [h]
    have hgM : |g z.1| ≤ M := by simpa [Real.norm_eq_abs] using hM z.1 (mem_univ _)
    exact (mul_le_mul hgM hind (abs_nonneg _) ((abs_nonneg _).trans hgM)).trans_eq (mul_one M)
  have hfub : ∫ u in NFi, g u ∂μ = ∫ u in NF, g u * ψ u ∂μ := by
    have hconst : ∫ _ : OrthG (Fin m) ℝ, (∫ u in NFi, g u ∂μ) ∂ν = ∫ u in NFi, g u ∂μ := by simp
    rw [← hconst, integral_congr_ae (ae_of_all _ fun Q ↦ hQ_eq Q),
      ← integral_prod_symm Fp hFp, integral_prod Fp hFp]
    exact setIntegral_congr_fun hNF_m fun u _ ↦ by dsimp only [Fp, ψ]; rw [integral_const_mul]
  let G : ℝ → ℝ := fun t ↦ lensSupportProfile r t - An
  have hL_NF (u : S₁) (hu : u ∈ NF) : supp L u.1 = lensSupportProfile r (sphericalDist u p) :=
    supp_lens_nonneg hr0 hr (mem_closedHemisphere.mp (hNF_eq ▸ hu))
  have hd_mem (u : S₁) (hu : u ∈ NF) : sphericalDist u p ∈ Icc 0 (Real.pi / 2) :=
    ⟨sphericalDist_nonneg u p,
      (sphericalDist_le_pi_div_two_iff u p).mpr (mem_closedHemisphere.mp (hNF_eq ▸ hu))⟩
  have hG0 : G 0 ≤ 0 := by
    have hle : ∫ _ in NF, lensSupportProfile r 0 ∂μ ≤ ∫ u in NF, supp L u.1 ∂μ :=
      setIntegral_mono_on (integrableOn_const (measure_ne_top μ NF)) (int_supp μ L).integrableOn
        hNF_m fun u hu ↦ hL_NF u hu ▸ monotoneOn_lensSupportProfile hr0 hr ⟨le_rfl, by positivity⟩
          (hd_mem u hu) (sphericalDist_nonneg u p)
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hle
    exact sub_nonpos.mpr ((le_div_iff₀ hNF_pos).mpr hle)
  have hGpi : 0 ≤ G (Real.pi / 2) := by
    have hle : ∫ u in NF, supp L u.1 ∂μ ≤ ∫ _ in NF, lensSupportProfile r (Real.pi / 2) ∂μ :=
      setIntegral_mono_on (int_supp μ L).integrableOn (integrableOn_const (measure_ne_top μ NF))
        hNF_m fun u hu ↦ hL_NF u hu ▸ monotoneOn_lensSupportProfile hr0 hr (hd_mem u hu)
          ⟨by positivity, le_rfl⟩ (hd_mem u hu).2
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hle
    exact sub_nonneg.mpr ((div_le_iff₀ hNF_pos).mpr hle)
  obtain ⟨t₀, ht₀_mem, ht₀_zero⟩ := intermediate_value_Icc (f := G)
    (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    ((continuousOn_lensSupportProfile hr0.le hr).sub continuousOn_const) ⟨hG0, hGpi⟩
  let ψ₀ : ℝ := Ψ t₀
  have hcheb (u : S₁) (hu : u ∈ NF) : g u * ψ u ≤ ψ₀ * g u := by
    have hg_eq : g u = G (sphericalDist u p) := by dsimp only [g, G]; rw [hL_NF u hu]
    rw [hg_eq, hψ_NF u]; set t := sphericalDist u p
    have ht : t ∈ Icc 0 (Real.pi / 2) := hd_mem u hu
    have hG_mono : MonotoneOn G (Icc 0 (Real.pi / 2)) :=
      fun a ha b hb hab ↦ sub_le_sub_right (monotoneOn_lensSupportProfile hr0 hr ha hb hab) An
    have hprod : G t * (Ψ t - ψ₀) ≤ 0 := by
      rcases le_total t t₀ with htt | htt
      · exact mul_nonpos_of_nonpos_of_nonneg (ht₀_zero ▸ hG_mono ht ht₀_mem htt)
          (sub_nonneg.mpr (hΨ_anti ht ht₀_mem htt))
      · exact mul_nonpos_of_nonneg_of_nonpos (ht₀_zero ▸ hG_mono ht₀_mem ht htt)
          (sub_nonpos.mpr (hΨ_anti ht₀_mem ht htt))
    linarith
  have hgψ_int : IntegrableOn (fun u ↦ g u * ψ u) NF μ :=
    hFp.integral_prod_left.congr
      (ae_of_all _ fun u ↦ by dsimp only [Fp, ψ]; rw [integral_const_mul])
  have hg_NFi_le := calc ∫ u in NFi, g u ∂μ = ∫ u in NF, g u * ψ u ∂μ := hfub
    _ ≤ ∫ u in NF, ψ₀ * g u ∂μ :=
      setIntegral_mono_on hgψ_int ((int_cont μ hg_cont).const_mul ψ₀).integrableOn hNF_m hcheb
    _ = ψ₀ * ∫ u in NF, g u ∂μ := integral_const_mul ψ₀ g
    _ = 0 := by rw [hg_NF_zero, mul_zero]
  have hundiv : ∫ u in NFi, supp L u.1 ∂μ ≤ An * μ.real NFi := by
    dsimp only [g] at hg_NFi_le
    rw [integral_sub (int_supp μ L).integrableOn (integrableOn_const (measure_ne_top μ NFi)),
      setIntegral_const, smul_eq_mul, mul_comm _ An] at hg_NFi_le
    linarith
  exact ⟨(div_le_iff₀ hNFi_pos).mpr hundiv, hundiv⟩

/-! ### Section 5: Lemma 5.3 Inequality, Equality Rigidity, and $\sigma_i$-Rotated Corollary -/

private lemma supp_le_lens_voronoi {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1) {T : Finset S₁}
    (hT : ∀ v : S₁, ¬ (T : Set S₁) ⊆ openHemisphere v.1) {K : ConvexBody E}
    (hK : (K : Set E) ⊆ ⋂ q ∈ T, closedBall (-(1 - r) • q.1) 1) {p u : S₁} (hp : p ∈ T)
    (hu : u ∈ Vor T p) : supp K u.1 ≤ supp (lens0 p hr0 hr) u.1 := by
  have hue := mem_closedHemisphere.mp (sphericalVoronoiCell_subset_closedHemisphere hT p hu)
  exact (innerSupportFun_le_lensSupportProfile_of_subset_iInter hr0 hr hT hK hp hue).trans_eq
    (supp_lens_nonneg hr0 hr hue).symm

/-- **Mixed-area Voronoi-cell comparison (Lemma 5.3 on `lensBallTuple L_p s`)**: for `2 ≤ n`,
`0 < r ≤ 1`, finite hemisphere-blocking `T ⊆ S₁`, `K ⊆ ⋂ q ∈ T, closedBall (-(1 - r) • q) 1`, and
`p ∈ T`, the `μ`-average of `K.innerSupportFun` on `N_{F_i}` is `≤ V(L_p, C_p) / V(B, C_p)`. -/
theorem voronoiCell_mixedAreaMeasure_support_le_lensBody (hn : 2 ≤ n) {r : ℝ} (hr0 : 0 < r)
    (hr : r ≤ 1) {T : Finset S₁} (hT : ∀ v : S₁, ¬ (T : Set S₁) ⊆ openHemisphere v.1)
    {K : ConvexBody E} (hK : (K : Set E) ⊆ ⋂ q ∈ T, closedBall (-(1 - r) • q.1) 1)
    {p : S₁} (hp : p ∈ T) (s : ℕ) :
    let L := lensBody 1 0 p r zero_lt_one hr0 (hr.trans_eq (div_one (1 : ℝ)).symm)
    let C := lensBallTuple L s; let μ := mixedAreaMeasure C
    let NFi := Vor T p; let NF := Vor (antip p) p
    0 < μ.real NFi ∧ 0 < μ.real NF ∧
      (∫ u in NFi, supp K u.1 ∂μ) / μ.real NFi ≤ (∫ u in NF, supp L u.1 ∂μ) / μ.real NF ∧
      (∫ u in NF, supp L u.1 ∂μ) / μ.real NF =
        mixedVolume (consBody L C) / mixedVolume (consBody B₁ C) ∧
      ∫ u in NFi, supp K u.1 ∂μ ≤
        (mixedVolume (consBody L C) / mixedVolume (consBody B₁ C)) * μ.real NFi := by
  intro L C μ NFi NF
  have hNFi_pos := measureReal_sphericalVoronoiCell_mixedAreaMeasure_pos hn hr0 hr hp s
  obtain ⟨hNF_pos, _, _, _, h_mv⟩ := integral_closedHemisphere_lensBallTuple_div_eq hn hr0 hr p s
  have hK_le_L := setIntegral_mono_on (int_supp μ K).integrableOn (int_supp μ L).integrableOn
    (isClosed_sphericalVoronoiCell T p).measurableSet fun _ ↦ supp_le_lens_voronoi hr0 hr hT hK hp
  obtain ⟨hM2_div, hM2_undiv⟩ := voronoiCell_lensBody_mixedAreaMeasure_le hn hr0 hr hT hp s
  exact ⟨hNFi_pos, hNF_pos, ((div_le_div_iff_of_pos_right hNFi_pos).mpr hK_le_L).trans hM2_div,
    h_mv, h_mv ▸ (hK_le_L.trans hM2_undiv)⟩

private lemma one_lt_dist_sq_voronoi_cap {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {p q : S₁}
    (hqp : q ≠ p) (θ₀ : sphere (0 : (ℝ ∙ p.1)ᗮ) 1) (hq_pos : 0 < ⟪(θ₀ : E), q.1⟫) {tv : ℝ}
    (htv_pos : 0 < tv) (htv_lt : tv < Real.pi / 2)
    (hγ_orth : ⟪(polarSphere p (θ₀, tv)).1, p.1 - q.1⟫ = 0) :
    let ts : ℝ := Real.arccos (1 - r)
    0 < ts ∧ ts < Real.pi / 2 ∧
      1 < ‖(polarSphere p (θ₀, min ts tv)).1 - (1 - r) • p.1 + (1 - r) • q.1‖ ^ 2 := by
  intro ts
  have hts_pos : 0 < ts := Real.arccos_one ▸
    Real.strictAntiOn_arccos ⟨by linarith, by linarith⟩ ⟨by norm_num, le_rfl⟩ (by linarith)
  have hts_lt : ts < Real.pi / 2 := Real.arccos_zero ▸
    Real.strictAntiOn_arccos ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith)
  refine ⟨hts_pos, hts_lt, ?_⟩
  rcases le_or_gt ts tv with hle | hlt
  · rw [min_eq_left hle]
    have hcos : Real.cos ts = 1 - r := Real.cos_arccos (by linarith) (by linarith)
    have hsin_pos := Real.sin_pos_of_pos_of_lt_pi hts_pos (by linarith [Real.pi_pos])
    have hsin_sq : Real.sin ts ^ 2 = 1 - (1 - r) ^ 2 := by
      have h := Real.sin_sq_add_cos_sq ts; rw [hcos] at h; linarith
    have hvec : (polarSphere p (θ₀, ts)).1 - (1 - r) • p.1 = Real.sin ts • (θ₀ : E) := by
      rw [coe_polarSphere, hcos]; abel
    have hθ_nrm : ‖(θ₀ : E)‖ = 1 := by
      rw [Submodule.norm_coe]; exact norm_eq_of_mem_sphere θ₀
    rw [hvec, norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hsin_pos.le,
      Real.norm_of_nonneg (by linarith : 0 ≤ 1 - r), hθ_nrm, norm_eq_of_mem_sphere q, mul_one,
      mul_one, real_inner_smul_left, real_inner_smul_right, hsin_sq]
    nlinarith [mul_pos (mul_pos hsin_pos (sub_pos.mpr hr1)) hq_pos]
  · rw [min_eq_right hlt.le]
    rw [show (polarSphere p (θ₀, tv)).1 - (1 - r) • p.1 + (1 - r) • q.1 =
        (polarSphere p (θ₀, tv)).1 - (1 - r) • (p.1 - q.1) by module,
      norm_sub_sq_real, norm_eq_of_mem_sphere (polarSphere p (θ₀, tv)), real_inner_smul_right,
      hγ_orth, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - r), mul_pow]
    have hpq_pos : 0 < ‖p.1 - q.1‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hqp (Subtype.ext h.symm)))
    nlinarith [sq_pos_of_pos (sub_pos.mpr hr1)]

/-- **Strict Voronoi-cell integral drop** when `0 < r < 1` and `Vor T p ≠ Vor (antip p) p`. -/
theorem setIntegral_lt_of_voronoi_ne (hn : 2 ≤ n) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {T : Finset S₁} (hT : ∀ v : S₁, ¬ (T : Set S₁) ⊆ openHemisphere v.1) {K : ConvexBody E}
    (hK : (K : Set E) ⊆ ⋂ q ∈ T, closedBall (-(1 - r) • q.1) 1) {p : S₁} (hp : p ∈ T)
    (hne : Vor T p ≠ Vor (antip p) p) (s : ℕ) :
    let L := lensBody 1 0 p r zero_lt_one hr0 (hr1.le.trans_eq (div_one (1 : ℝ)).symm)
    let μ := mixedAreaMeasure (lensBallTuple L s)
    ∫ u in Vor T p, supp K u.1 ∂μ < ∫ u in Vor T p, supp L u.1 ∂μ := by
  intro L μ; set NFi := Vor T p; have hr : r ≤ 1 := hr1.le
  obtain ⟨y₀, hy₀T, hy₀p, hy₀np⟩ : ∃ y₀ ∈ T, y₀ ≠ p ∧ y₀ ≠ -p := by
    by_contra hall; push Not at hall
    exact hne (congrArg (Vor · p) (eq_antipodalPair_of_subset hT hp fun y hy ↦
      or_iff_not_imp_left.mpr (hall y hy)))
  obtain ⟨θ₀, hθ₀y₀⟩ := exists_orth_inner_pos hy₀p hy₀np
  let w₀ : E := θ₀.1; have hTne : T.Nonempty := ⟨p, hp⟩
  let fcut (y : S₁) : ℝ :=
    if 0 < ⟪w₀, y.1⟫ then Real.arctan ((1 - ⟪p.1, y.1⟫) / ⟪w₀, y.1⟫) else Real.pi / 2
  set tv : ℝ := voronoiRadius T p θ₀
  have htv_def : tv = min (Real.pi / 2) (T.inf' hTne fcut) := by
    dsimp only [tv]; rw [voronoiRadius_def]; simp only [hTne, ↓reduceDIte]; rfl
  have htv_pos : 0 < tv := voronoiRadius_pos T p θ₀
  have hinf_lt : T.inf' hTne fcut < Real.pi / 2 := (Finset.inf'_le fcut hy₀T).trans_lt <| by
    dsimp only [fcut]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hθ₀y₀ h]
    exact Real.arctan_lt_pi_div_two _
  have htv_lt : tv < Real.pi / 2 := htv_def ▸ min_lt_of_right_lt hinf_lt
  obtain ⟨q, hqT, hq_inf⟩ := T.exists_mem_eq_inf' hTne fcut
  have htv_q : tv = fcut q := by rw [htv_def, min_eq_right hinf_lt.le, hq_inf]
  have hq_pos : 0 < ⟪w₀, q.1⟫ := by
    by_contra hnp; dsimp only [fcut] at htv_q
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnp] at htv_q; linarith [htv_lt]
  have hqp : q ≠ p := fun h ↦ by subst h; linarith [orth_in θ₀.1]
  have htv_atan : tv = Real.arctan ((1 - ⟪p.1, q.1⟫) / ⟪w₀, q.1⟫) := by
    dsimp only [fcut] at htv_q; rwa [ite_eq_left_iff.mpr fun h ↦ absurd hq_pos h] at htv_q
  let γ (t : ℝ) : S₁ := polarSphere p (θ₀, t)
  have hγ_orth : ⟪(γ tv).1, p.1 - q.1⟫ = 0 := by
    have hcos_pos := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], htv_lt⟩
    have htan : Real.sin tv / Real.cos tv = (1 - ⟪p.1, q.1⟫) / ⟪w₀, q.1⟫ := by
      rw [← Real.tan_eq_sin_div_cos, htv_atan, Real.tan_arctan]
    rw [div_eq_div_iff hcos_pos.ne' hq_pos.ne'] at htan
    dsimp only [γ]; rw [coe_polarSphere, inner_sub_right, inner_add_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere p, one_pow, mul_one, orth_in θ₀.1,
      mul_zero, add_zero]
    dsimp only [w₀] at htan; linarith
  set ts : ℝ := Real.arccos (1 - r)
  obtain ⟨hts_pos, hts_lt, hFd_gt⟩ :=
    one_lt_dist_sq_voronoi_cap hr0 hr1 hqp θ₀ hq_pos htv_pos htv_lt hγ_orth
  set t₁ : ℝ := min ts tv; have ht₁_pos : 0 < t₁ := lt_min hts_pos htv_pos
  let Fd (t : ℝ) : ℝ := ‖(γ t).1 - (1 - r) • p.1 + (1 - r) • q.1‖ ^ 2
  have hFd_cont : Continuous Fd := (((continuous_subtype_val.comp
    ((continuous_polarSphere p).comp (continuous_const.prodMk continuous_id))).sub
    continuous_const).add continuous_const).norm.pow 2
  obtain ⟨δ₀, hδ₀, hball_F⟩ := isOpen_iff.mp (isOpen_lt continuous_const hFd_cont) t₁ hFd_gt
  set t : ℝ := t₁ - min (t₁ / 2) (δ₀ / 2)
  have ht_pos : 0 < t := by linarith [min_le_left (t₁ / 2) (δ₀ / 2)]
  have ht_lt_t₁ : t < t₁ := sub_lt_self t₁ (lt_min (half_pos ht₁_pos) (half_pos hδ₀))
  have ht_lt_s : t < ts := ht_lt_t₁.trans_le (min_le_left _ _)
  have ht_lt_v : t < tv := ht_lt_t₁.trans_le (min_le_right _ _)
  have hFt_gt : 1 < Fd t := hball_F <| mem_ball.mpr <| by
    rw [Real.dist_eq, show t - t₁ = -min (t₁ / 2) (δ₀ / 2) by dsimp only [t]; ring, abs_neg,
      abs_of_pos (lt_min (half_pos ht₁_pos) (half_pos hδ₀))]
    linarith [min_le_right (t₁ / 2) (δ₀ / 2)]
  let us : S₁ := γ t
  have hus_p : 1 - r < ⟪us.1, p.1⟫ := by
    dsimp only [us, γ]; rw [inner_polarSphere_self,
      ← Real.cos_arccos (by linarith : -1 ≤ 1 - r) (by linarith : 1 - r ≤ 1)]
    exact Real.strictAntiOn_cos ⟨ht_pos.le, (ht_lt_s.trans hts_lt).le.trans (by linarith)⟩
      ⟨hts_pos.le, hts_lt.le.trans (by linarith)⟩ ht_lt_s
  have hus_vor (q' : S₁) (hq'T : q' ∈ T) (hq'p : q' ≠ p) : ⟪us.1, q'.1⟫ < ⟪us.1, p.1⟫ := by
    have ht_pi2 : t < Real.pi / 2 := ht_lt_v.trans htv_lt
    have hcos_pos := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht_pi2⟩
    have hsin_pos := Real.sin_pos_of_pos_of_lt_pi ht_pos (by linarith [Real.pi_pos])
    have hdiff :
        ⟪us.1, p.1⟫ - ⟪us.1, q'.1⟫ = Real.cos t * (1 - ⟪p.1, q'.1⟫) - Real.sin t * ⟪w₀, q'.1⟫ := by
      dsimp only [us, γ, w₀]; rw [inner_polarSphere_self, coe_polarSphere, inner_add_left,
        real_inner_smul_left, real_inner_smul_left]; ring
    by_cases hpos : 0 < ⟪w₀, q'.1⟫
    · have hle : tv ≤ fcut q' := htv_def ▸
        (min_le_right (Real.pi / 2) (T.inf' hTne fcut)).trans (Finset.inf'_le fcut hq'T)
      dsimp only [fcut] at hle; rw [ite_eq_left_iff.mpr fun h ↦ absurd hpos h] at hle
      have htan := Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], ht_pi2⟩
        ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩ (ht_lt_v.trans_le hle)
      rw [Real.tan_arctan, Real.tan_eq_sin_div_cos, div_lt_div_iff₀ hcos_pos hpos] at htan
      linarith
    · nlinarith [not_lt.mp hpos, inner_lt_one_sph hq'p]
  have hK_lt_L : supp K us.1 < supp L us.1 := by
    obtain ⟨y, hyK, hy_supp⟩ := K.exists_mem_inner_eq_innerSupportFun us.1
    have hy_p : y ∈ closedBall (-(1 - r) • p.1) 1 := (mem_iInter₂.mp (hK hyK)) p hp
    have hy_q : y ∈ closedBall (-(1 - r) • q.1) 1 := (mem_iInter₂.mp (hK hyK)) q hqT
    have hy_ne : y ≠ us.1 - (1 - r) • p.1 := fun hyx ↦ by
      rw [hyx, mem_closedBall, dist_eq_norm, show us.1 - (1 - r) • p.1 - -(1 - r) • q.1 =
        us.1 - (1 - r) • p.1 + (1 - r) • q.1 by module] at hy_q
      have hsq : Fd t ≤ 1 := by
        dsimp only [Fd, us] at hy_q ⊢
        nlinarith [norm_nonneg (us.1 - (1 - r) • p.1 + (1 - r) • q.1)]
      linarith [hFt_gt]
    let z : E := y + (1 - r) • p.1
    have hz_norm : ‖z‖ ≤ 1 := by
      rw [mem_closedBall, dist_eq_norm, neg_smul, sub_neg_eq_add] at hy_p; exact hy_p
    have hz_ne : z ≠ us.1 := fun hz ↦
      hy_ne (by rw [show y = z - (1 - r) • p.1 by dsimp only [z]; abel, hz])
    have hz_in : ⟪z, us.1⟫ < 1 := by
      have hp2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne))
      rw [norm_sub_sq_real, norm_eq_of_mem_sphere us] at hp2; nlinarith [norm_nonneg z]
    have hL_eq : supp L us.1 = 1 - (1 - r) * ⟪us.1, p.1⟫ := by
      rw [supp_lens_nonneg hr0 hr (le_trans (sub_nonneg.mpr hr) hus_p.le),
        lensSupportProfile_of_le_cos (by rw [cos_sphericalDist]; exact hus_p.le), cos_sphericalDist]
    dsimp only [z] at hz_in
    rw [inner_add_left, real_inner_smul_left, real_inner_comm us.1 p.1, hy_supp] at hz_in
    linarith
  set c : ℝ := (supp L us.1 - supp K us.1) / 2
  have hc_pos : 0 < c := half_pos (sub_pos.mpr hK_lt_L)
  obtain ⟨η, hη0, hη_half, hcap⟩ := exists_cap_voronoi hp hus_vor
    (V := {u : S₁ | 1 - r < ⟪u.1, p.1⟫} ∩ {u : S₁ | c < supp L u.1 - supp K u.1})
    ((isOpen_lt continuous_const (continuous_subtype_val.inner continuous_const)).inter
      (isOpen_lt continuous_const ((cont_supp L).sub (cont_supp K))))
    ⟨hus_p, by change c < supp L us.1 - supp K us.1; dsimp only [c]; linarith⟩
  have hcap_r : {u : S₁ | 1 - η ≤ ⟪u.1, us.1⟫} ⊆ {u : S₁ | 1 - r ≤ ⟪u.1, p.1⟫} := fun u hu ↦ by
    have h1 : 1 - r < ⟪u.1, p.1⟫ := (hcap hu).2.1; change 1 - r ≤ ⟪u.1, p.1⟫; linarith
  obtain ⟨hbeq, hbp⟩ := integral_bump_mixedAreaMeasure_eq_toSphere hn hr0 hr p us hη0 hcap_r s
  have hlow_pt (u : S₁) :
      c * capBump us η u.1 ≤ NFi.indicator (fun v ↦ supp L v.1 - supp K v.1) u := by
    by_cases hcp : 1 - η ≤ ⟪u.1, us.1⟫
    · have hm := hcap hcp; rw [indicator_of_mem hm.1]
      have h1 := capBump_le_one (u₀ := us) (u := u) (by linarith : η ≤ 1)
      have h2 : c < supp L u.1 - supp K u.1 := hm.2.2
      nlinarith [show 0 ≤ capBump us η u.1 by
        rw [capBump_sph]; exact pow_nonneg (le_max_left 0 _) 3]
    · rw [capBump_sph, max_eq_left (by linarith [not_le.mp hcp]),
        zero_pow (by decide : 3 ≠ 0), mul_zero]
      by_cases hu : u ∈ NFi
      · rw [indicator_of_mem hu]; exact sub_nonneg.mpr (supp_le_lens_voronoi hr0 hr hT hK hp hu)
      · rw [indicator_of_notMem hu]
  have hint_low : c * ∫ u : S₁, capBump us η u.1 ∂μ ≤ ∫ u in NFi, (supp L u.1 - supp K u.1) ∂μ := by
    rw [← integral_const_mul,
      ← integral_indicator (isClosed_sphericalVoronoiCell T p).measurableSet]
    exact integral_mono ((int_cont μ (cont_capBump us η)).const_mul c)
      ((int_cont μ ((cont_supp L).sub (cont_supp K))).indicator
        (isClosed_sphericalVoronoiCell T p).measurableSet) hlow_pt
  rw [integral_sub (int_supp μ L).integrableOn (int_supp μ K).integrableOn] at hint_low
  have hbeq' : ∫ u : S₁, capBump us η u.1 ∂μ = ∫ u : S₁, capBump us η u.1 ∂toSph := hbeq
  linarith [mul_pos hc_pos (hbeq'.trans_gt hbp)]

/-- A circumscribed $1$-convex intersection with `Vor T p = Vor (antip p) p` is a lens. -/
theorem eq_lensBody_of_voronoiCell_eq_antipodalPair {r : ℝ} (hr0 : 0 < r) (hrd : r ≤ 1 / 1)
    {T : Finset S₁} (hT : ∀ v : S₁, ¬ (T : Set S₁) ⊆ openHemisphere v.1) {K : ConvexBody E}
    (hK_eq : (K : Set E) = ⋂ q ∈ T, closedBall (-(1 - r) • q.1) 1) {p : S₁} (hp : p ∈ T)
    (hN_eq : Vor T p = Vor (antip p) p) :
    K = lensBody 1 0 p r zero_lt_one hr0 hrd := by
  have hT_eq : T = antip p := eq_antipodalPair_of_subset hT hp fun y hy ↦ by
    by_contra hnot; push Not at hnot; obtain ⟨θ, hθy⟩ := exists_orth_inner_pos hnot.1 hnot.2
    let u : S₁ := ⟨(θ : E), by
      rw [mem_sphere_zero_iff_norm, Submodule.norm_coe]; exact norm_eq_of_mem_sphere θ⟩
    have hup : ⟪u.1, p.1⟫ = 0 := orth_in θ.1
    have hu_nf : u ∈ Vor (antip p) p := by
      rw [sphericalVoronoiCell_antipodalPair_eq_closedHemisphere p, mem_closedHemisphere, hup]
    have huy := (mem_sphericalVoronoiCell_iff_forall_inner_le hp).mp (hN_eq ▸ hu_nf) y hy
    change 0 < ⟪u.1, y.1⟫ at hθy; linarith
  exact SetLike.coe_injective (hK_eq.trans (hT_eq ▸ coe_iInter_antipodalPair hr0 hrd p))

/-- **Equality rigidity in Lemma 5.3 (on `lensBallTuple L_p s`)**: when `0 < r < 1` and
`K = ⋂ q ∈ T, closedBall (-(1 - r) • q) 1`, equality holds iff `N_{F_i} = N_F`. -/
theorem voronoiCell_mixedAreaMeasure_support_eq_lensBody_iff (hn : 2 ≤ n) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) {T : Finset S₁} (hT : ∀ v : S₁, ¬ (T : Set S₁) ⊆ openHemisphere v.1)
    {K : ConvexBody E} (hK_eq : (K : Set E) = ⋂ q ∈ T, closedBall (-(1 - r) • q.1) 1)
    {p : S₁} (hp : p ∈ T) (s : ℕ) :
    let L := lensBody 1 0 p r zero_lt_one hr0 (hr1.le.trans_eq (div_one (1 : ℝ)).symm)
    let C := lensBallTuple L s; let μ := mixedAreaMeasure C
    let NFi := Vor T p; let NF := Vor (antip p) p
    (∫ u in NFi, supp K u.1 ∂μ) / μ.real NFi = (∫ u in NF, supp L u.1 ∂μ) / μ.real NF ↔
      NFi = NF := by
  intro L C μ NFi NF; have hr : r ≤ 1 := hr1.le
  have hrd : r ≤ 1 / 1 := hr.trans_eq (div_one (1 : ℝ)).symm
  have hNFi_pos := measureReal_sphericalVoronoiCell_mixedAreaMeasure_pos hn hr0 hr hp s
  obtain ⟨hM2_div, _⟩ := voronoiCell_lensBody_mixedAreaMeasure_le hn hr0 hr hT hp s
  refine ⟨fun heq ↦ ?_, fun hN_eq ↦ ?_⟩
  · by_contra hne
    linarith [(div_lt_div_iff_of_pos_right hNFi_pos).mpr
      (setIntegral_lt_of_voronoi_ne hn hr0 hr1 hT hK_eq.subset hp hne s)]
  · have hKL : K = L := eq_lensBody_of_voronoiCell_eq_antipodalPair hr0 hrd hT hK_eq hp hN_eq
    rw [hKL, hN_eq]

/-- **Lemma 5.3 (`\label{Claim:M2}`, `\label{Eq:M}` — $\sigma_i$-rotated inequality)**: for
`L₀ = lensBody 1 0 p₀ r`, `C₀ = lensBallTuple L₀ s`, and `σᵢ : E ≃ₗᵢ[ℝ] E` with `σᵢ p₀ = p ∈ T`,
the `S(σᵢ C₀)`-average of `K.innerSupportFun` on `N_{F_i}` is at most `V(L₀, C₀) / V(B, C₀)`. -/
theorem voronoiCell_rotated_mixedAreaMeasure_support_le_lensBody (hn : 2 ≤ n) {r : ℝ} (hr0 : 0 < r)
    (hr : r ≤ 1) {T : Finset S₁} (hT : ∀ v : S₁, ¬ (T : Set S₁) ⊆ openHemisphere v.1)
    {K : ConvexBody E} (hK : (K : Set E) ⊆ ⋂ q ∈ T, closedBall (-(1 - r) • q.1) 1)
    {p₀ p : S₁} (hp : p ∈ T) (σi : E ≃ₗᵢ[ℝ] E) (hσi : σi p₀.1 = p.1) (s : ℕ) :
    let L₀ := lensBody 1 0 p₀ r zero_lt_one hr0 (hr.trans_eq (div_one (1 : ℝ)).symm)
    let C₀ := lensBallTuple L₀ s; let σL := L₀.map σi.toLinearIsometry.toContinuousLinearMap
    let σC : Fin (n - 1) → ConvexBody E :=
      fun j ↦ (C₀ j).map σi.toLinearIsometry.toContinuousLinearMap
    let μ := mixedAreaMeasure σC; let NFi := Vor T p; let NF := Vor (antip p) p
    0 < μ.real NFi ∧ 0 < μ.real NF ∧ 0 < mixedVolume (consBody B₁ C₀) ∧
      (∫ u in NFi, supp K u.1 ∂μ) / μ.real NFi ≤ (∫ u in NF, supp σL u.1 ∂μ) / μ.real NF ∧
      (∫ u in NF, supp σL u.1 ∂μ) / μ.real NF =
        mixedVolume (consBody L₀ C₀) / mixedVolume (consBody B₁ C₀) ∧
      ∫ u in NFi, supp K u.1 ∂μ ≤
        (mixedVolume (consBody L₀ C₀) / mixedVolume (consBody B₁ C₀)) * μ.real NFi := by
  intro L₀ C₀ σL σC μ NFi NF; have hrd : r ≤ 1 / 1 := hr.trans_eq (div_one (1 : ℝ)).symm
  let Lp := lensBody 1 0 p r zero_lt_one hr0 hrd
  have hσL : σL = Lp := map_lensBody_zero_linearIsometryEquiv σi hσi zero_lt_one hr0 hrd
  have hσC : σC = lensBallTuple Lp s :=
    map_lensBallTuple_lensBody_linearIsometryEquiv σi hσi zero_lt_one hr0 hrd s
  have hmv_rot (X : ConvexBody E) :
      mixedVolume
          (consBody (X.map σi.toLinearIsometry.toContinuousLinearMap) (lensBallTuple Lp s)) =
        mixedVolume (consBody X C₀) := by
    rw [← ConvexBody.mixedVolume_linearIsometryEquiv σi (consBody X C₀)]
    congr 1; funext j; rcases j with ⟨_ | k, hk⟩
    · rw [ConvexBody.consBody_zero (by omega), ConvexBody.consBody_zero (by omega)]
    · rw [ConvexBody.consBody_add_one _ (lensBallTuple Lp s) ⟨k, by omega⟩,
        ConvexBody.consBody_add_one X C₀ ⟨k, by omega⟩]; exact (congrFun hσC ⟨k, by omega⟩).symm
  have hmv_L : mixedVolume (consBody Lp (lensBallTuple Lp s)) = mixedVolume (consBody L₀ C₀) := by
    have h := hmv_rot L₀; change mixedVolume (consBody σL _) = _ at h; rwa [hσL] at h
  have hmv_B := map_unitBall_linearIsometryEquiv σi ▸ hmv_rot B₁
  obtain ⟨_, hMV_pos, _, _, _⟩ := integral_closedHemisphere_lensBallTuple_div_eq hn hr0 hr p s
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    voronoiCell_mixedAreaMeasure_support_le_lensBody hn hr0 hr hT hK hp s
  dsimp only [μ]; rw [hσC, hσL]; rw [hmv_B] at hMV_pos; rw [hmv_L, hmv_B] at h4 h5
  exact ⟨h1, h2, hMV_pos, h3, h4, h5⟩

/-- **Lemma 5.3 (`\label{Claim:M2}`, `\label{Eq:M}` — $\sigma_i$-rotated equality rigidity)**: for
`0 < r < 1` and `K = ⋂ q ∈ T, closedBall (-(1 - r) • q) 1`, equality holds iff `N_{F_i} = N_F`. -/
theorem voronoiCell_rotated_mixedAreaMeasure_support_eq_lensBody_iff (hn : 2 ≤ n) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) {T : Finset S₁} (hT : ∀ v : S₁, ¬ (T : Set S₁) ⊆ openHemisphere v.1)
    {K : ConvexBody E} (hK_eq : (K : Set E) = ⋂ q ∈ T, closedBall (-(1 - r) • q.1) 1)
    {p₀ p : S₁} (hp : p ∈ T) (σi : E ≃ₗᵢ[ℝ] E) (hσi : σi p₀.1 = p.1) (s : ℕ) :
    let L₀ := lensBody 1 0 p₀ r zero_lt_one hr0 (hr1.le.trans_eq (div_one (1 : ℝ)).symm)
    let C₀ := lensBallTuple L₀ s; let σL := L₀.map σi.toLinearIsometry.toContinuousLinearMap
    let σC : Fin (n - 1) → ConvexBody E :=
      fun j ↦ (C₀ j).map σi.toLinearIsometry.toContinuousLinearMap
    let μ := mixedAreaMeasure σC; let NFi := Vor T p; let NF := Vor (antip p) p
    ((∫ u in NFi, supp K u.1 ∂μ) / μ.real NFi =
        (∫ u in NF, supp σL u.1 ∂μ) / μ.real NF ↔ NFi = NF) ∧
      ((∫ u in NFi, supp K u.1 ∂μ) / μ.real NFi =
        mixedVolume (consBody L₀ C₀) / mixedVolume (consBody B₁ C₀) ↔ NFi = NF) := by
  intro L₀ C₀ σL σC μ NFi NF; have hrd : r ≤ 1 / 1 := hr1.le.trans_eq (div_one (1 : ℝ)).symm
  have hσL := map_lensBody_zero_linearIsometryEquiv σi hσi zero_lt_one hr0 hrd
  have hσC := map_lensBallTuple_lensBody_linearIsometryEquiv σi hσi zero_lt_one hr0 hrd s
  obtain ⟨_, _, _, _, h_eq_mv, _⟩ := voronoiCell_rotated_mixedAreaMeasure_support_le_lensBody hn hr0
    hr1.le hT hK_eq.subset hp σi hσi s
  have hiff := voronoiCell_mixedAreaMeasure_support_eq_lensBody_iff hn hr0 hr1 hT hK_eq hp s
  have h1 : (∫ u in NFi, supp K u.1 ∂μ) / μ.real NFi =
      (∫ u in NF, supp σL u.1 ∂μ) / μ.real NF ↔ NFi = NF := by
    dsimp only [μ, σC, C₀, σL, L₀]; rw [hσC, hσL]; exact hiff
  exact ⟨h1, by rw [← h_eq_mv]; exact h1⟩

end WithDim

/-! ### Section 6: Non-Vacuity Witness in $\mathbb{R}^2$ (`s = 2`, `r = 1 / 2`) -/

section Witnesses
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "S₂" => sphere (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- Concrete non-vacuity witness in `ℝ²` (`s = 2`, `r = 1 / 2`): for the 3-disk $1$-convex
intersection `K` on `{e₀, -e₀, e₁}`, `mixedAreaMeasure (lensBallTuple L 2)` gives strictly
positive Voronoi-cell mass and a strict inequality `< V(L, C) / V(B, C)`. -/
theorem mixedAreaVoronoi_equilateral_finTwo_witness :
    ∃ (T : Finset S₂) (p : S₂) (K : ConvexBody E₂),
      p ∈ T ∧ (∀ v : S₂, ¬ (T : Set S₂) ⊆ openHemisphere v.1) ∧
      (K : Set E₂) = ⋂ q ∈ T, closedBall (-(1 - (1 / 2 : ℝ)) • q.1) 1 ∧
      let L := lensBody 1 0 p (1 / 2) zero_lt_one (by norm_num) (by norm_num)
      let C := lensBallTuple L 2; let μ := mixedAreaMeasure C
      let NFi := sphericalVoronoiCell T p; let NF := sphericalVoronoiCell (antipodalPair p) p
      0 < μ.real NFi ∧ NFi ≠ NF ∧
        (∫ u in NFi, K.innerSupportFun u.1 ∂μ) / μ.real NFi <
          mixedVolume (consBody L C) / mixedVolume (consBody (unitBall 2) C) := by
  classical
  let u₀ : S₂ := ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩
  let u₂ : S₂ := ⟨EuclideanSpace.single 1 (1 : ℝ), by simp⟩
  let T : Finset S₂ := {u₀, -u₀, u₂}; have hp : u₀ ∈ T := by simp [T]
  have hT_hemi (v : S₂) : ¬ (T : Set S₂) ⊆ openHemisphere v.1 := fun hsub ↦ by
    have h1 : 0 < ⟪u₀.1, v.1⟫ := mem_openHemisphere.mp (hsub (by simp [T]))
    have h2 : 0 < ⟪(-u₀ : S₂).1, v.1⟫ := mem_openHemisphere.mp (hsub (by simp [T]))
    rw [coe_neg_sphere, inner_neg_left] at h2; linarith
  let K : ConvexBody E₂ :=
    { carrier := ⋂ q ∈ T, closedBall (-(1 - (1 / 2 : ℝ)) • q.1) 1
      convex' := convex_iInter fun _ ↦ convex_iInter fun _ ↦ convex_closedBall _ _
      isCompact' := (isCompact_closedBall _ 1).of_isClosed_subset
        (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_closedBall)
        (iInter₂_subset u₀ hp)
      nonempty' := ⟨0, by
        simp only [mem_iInter, mem_closedBall, dist_zero_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2)]
        intro q _; rw [norm_eq_of_mem_sphere q, mul_one]; norm_num⟩ }
  have hne : sphericalVoronoiCell T u₀ ≠ sphericalVoronoiCell (antipodalPair u₀) u₀ := fun heq ↦ by
    have hin0 : ⟪u₂.1, u₀.1⟫ = 0 := by simp [u₂, u₀, EuclideanSpace.inner_single_left]
    have hu₂_NF : u₂ ∈ sphericalVoronoiCell (antipodalPair u₀) u₀ := by
      rw [sphericalVoronoiCell_antipodalPair_eq_closedHemisphere, mem_closedHemisphere, hin0]
    have hle := (mem_sphericalVoronoiCell_iff_forall_inner_le hp).mp (heq ▸ hu₂_NF) u₂ (by simp [T])
    rw [hin0, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u₂, one_pow] at hle; norm_num at hle
  refine ⟨T, u₀, K, hp, hT_hemi, rfl, ?_⟩
  obtain ⟨hpos, _, hle, hmv, _⟩ := voronoiCell_mixedAreaMeasure_support_le_lensBody (K := K)
    (r := 1 / 2) (by decide : 2 ≤ 2) (by norm_num) (by norm_num) hT_hemi Subset.rfl hp 2
  have hiff := voronoiCell_mixedAreaMeasure_support_eq_lensBody_iff (K := K)
    (r := 1 / 2) (by decide : 2 ≤ 2) (by norm_num) (by norm_num) hT_hemi rfl hp 2
  exact ⟨hpos, hne, lt_of_le_of_ne (hle.trans_eq hmv) (fun h ↦ hne (hiff.mp (h.trans hmv.symm)))⟩

end Witnesses
end Papers.arxiv_2511_11901
end
