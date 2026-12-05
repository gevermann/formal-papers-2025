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

public import Papers.arxiv_2511_11901.SpindleDuality
public import Papers.arxiv_2511_11901.TheoremA

import PaperLib.Geometry.Convex.MixedVolume.KubotaFormula

/-!
# Theorem B: Reverse Circumradius Inequality for Mean Width and Linhart's Inequality

Proof of Theorem B (`\label{Thm:Main2}`) and Linhart's inequality with segment rigidity for
K. Drach and K. Tatarko, *A solution to Bezdek's conjecture*
(`BezdekConjecture.tex`, Section 1 lines 237–253 and Section 4
lines 495–518).

## Main declarations

- `coe_spindleBody_self`, `dist_spindle_vertices_le`, `isLambdaSpindle_iff_exists_spindleBody`,
  `exists_spindleBody_of_isLambdaSpindle`.
- `reverse_circumradius_meanWidth`, `meanWidth_ge_of_isLambdaSpindle`,
  `intrinsicVolume_one_eq_of_isLambdaSpindle`, `meanWidth_eq_of_isLambdaSpindle`.
- `circumradius_eq_of_coe_eq_segment`, `intrinsicVolume_one_eq_of_coe_eq_segment`,
  `linhart_circumradius_le_intrinsicVolume_one`, `linhart_meanWidth_ge`,
  `linhart_intrinsicVolume_one_eq_two_mul_circumradius_iff`, `linhart_meanWidth_eq_iff`,
  `segment_finTwo_linhart_equality_witness`.

## Source correspondence

Source paper: `BezdekConjecture.tex`, Theorem B (`\label{Thm:Main2}`,
lines 237–253 and lines 495–518).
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
private lemma integrable_sphere_of_continuous {f : S₁ → ℝ} (hf : Continuous f) :
    Integrable f (volume : Measure E).toSphere :=
  let _ : CompactSpace S₁ := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
private lemma norm_smul_add_orth_sq {e w : E} (he : ‖e‖ = 1) (hwe : ⟪w, e⟫ = 0) (a : ℝ) :
    ‖a • e + w‖ ^ 2 = a ^ 2 + ‖w‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_comm w e, hwe, mul_zero, mul_zero,
    add_zero, norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs]
private lemma eq_of_forall_innerSupportFun_sphere_eq {K L : ConvexBody E}
    (h : ∀ u : S₁, K.innerSupportFun u.1 = L.innerSupportFun u.1) : K = L := by
  rw [ConvexBody.eq_iff_innerSupportFun_eq]; ext v
  by_cases hv : v = 0; · subst hv; simp
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : S₁ := ⟨‖v‖⁻¹ • v, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
      inv_mul_cancel₀ hv_pos.ne']⟩
  have hv_eq : v = ‖v‖ • u.1 := by simp [u, smul_smul, mul_inv_cancel₀ hv_pos.ne']
  rw [hv_eq, K.innerSupportFun_smul_of_nonneg u.1 hv_pos.le,
    L.innerSupportFun_smul_of_nonneg u.1 hv_pos.le, h u]

/-! ### Section 1: Canonical Spindle Representation & Circumradius API -/

/-- When both vertices coincide (`p = q`), `spindleBody lam p p` is the singleton `{p}`. -/
theorem coe_spindleBody_self {lam : ℝ} (hlam : 0 < lam) (p : E) (hpp : dist p p ≤ 2 / lam) :
    (spindleBody lam p p hlam hpp : Set E) = {p} := by
  have hR : 0 < 1 / lam := one_div_pos.mpr hlam
  ext x; rw [SetLike.mem_coe, mem_spindleBody, mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun hx _ hp _ ↦ hx ▸ hp⟩; by_contra hne
  have hpos : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let u : E := ‖x - p‖⁻¹ • (x - p)
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  let z : E := p - (1 / lam) • u
  have hpz : dist p z ≤ 1 / lam := by
    rw [dist_eq_norm, show p - z = (1 / lam) • u by simp only [z]; abel, norm_smul,
      Real.norm_of_nonneg hR.le, hu, mul_one]
  have hxz : dist x z ≤ 1 / lam := hx z hpz hpz
  have hdiff : x - z = (‖x - p‖ + 1 / lam) • u := by
    have hx_eq : x - p = ‖x - p‖ • u := by
      dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    calc x - z = (x - p) + (1 / lam) • u := by simp only [z]; abel
      _ = ‖x - p‖ • u + (1 / lam) • u := by conv_lhs => rw [hx_eq]
      _ = (‖x - p‖ + 1 / lam) • u := (add_smul _ _ _).symm
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by positivity), hu, mul_one] at hxz
  linarith
/-- Distance between symmetric spindle vertices `o ± R • e` (`0 ≤ R ≤ 1 / lam`) is at most
`2 / lam`. -/
theorem dist_spindle_vertices_le {lam R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ 1 / lam) (o : E) (e : S₁) :
    dist (o + R • e.1) (o - R • e.1) ≤ 2 / lam := by
  rw [dist_eq_norm, show o + R • e.1 - (o - R • e.1) = (2 * R) • e.1 by module,
    norm_smul, Real.norm_of_nonneg (by positivity), norm_eq_of_mem_sphere e, mul_one]
  linarith [show 2 * (1 / lam) = 2 / lam by ring]
/-- Characterization of $\lambda$-convex spindles via `spindleBody` with distinct vertices
(`2 ≤ n`, `0 < lam`). -/
theorem isLambdaSpindle_iff_exists_spindleBody (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {S : ConvexBody E} : IsLambdaSpindle lam S ↔
      ∃ (p q : E) (_ : 0 < dist p q) (hpq : dist p q ≤ 2 / lam),
        S = spindleBody lam p q hlam hpq := by
  refine ⟨?_, fun ⟨p, q, hpq_pos, hpq, hEq⟩ ↦ hEq ▸ isLambdaSpindle_spindleBody hlam hpq_pos hpq⟩
  rintro ⟨hbody, p, q, hpq, hSeq⟩
  have hEq : S = spindleBody lam p q hlam hpq :=
    SetLike.coe_injective (hSeq.trans (coe_spindleBody lam p q hlam hpq).symm)
  have hR_pos : 0 < circumradius S := (circumradius_pos_and_le_one_div hn hlam hbody).1
  rw [hEq, circumradius_spindleBody hlam hpq] at hR_pos
  exact ⟨p, q, by linarith, hpq, hEq⟩
/-- Canonical centered-axis representation of a $\lambda$-convex spindle (`2 ≤ n`, `0 < lam`)
parametrized by its circumradius `R(S) ∈ (0, 1 / lam]`. -/
theorem exists_spindleBody_of_isLambdaSpindle (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {S : ConvexBody E} (hS : IsLambdaSpindle lam S) :
    ∃ (hR0 : 0 < circumradius S) (hR : circumradius S ≤ 1 / lam) (o : E) (e : S₁),
      S = spindleBody lam (o + circumradius S • e.1) (o - circumradius S • e.1) hlam
        (dist_spindle_vertices_le hR0.le hR o e) := by
  obtain ⟨p, q, hpq_pos, hpq, hEq⟩ := (isLambdaSpindle_iff_exists_spindleBody hn hlam).mp hS
  obtain ⟨hR0, hR⟩ := circumradius_pos_and_le_one_div hn hlam hS.1
  have hcirc : circumradius S = dist p q / 2 := hEq ▸ circumradius_spindleBody hlam hpq
  let o : E := (1 / 2 : ℝ) • (p + q)
  let e : S₁ := ⟨(dist p q)⁻¹ • (p - q), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpq_pos.le),
      ← dist_eq_norm, inv_mul_cancel₀ hpq_pos.ne']⟩
  have hRe : circumradius S • e.1 = (1 / 2 : ℝ) • (p - q) := by
    change circumradius S • ((dist p q)⁻¹ • (p - q)) = _
    rw [hcirc, smul_smul, show dist p q / 2 * (dist p q)⁻¹ = 1 / 2 by field_simp [hpq_pos.ne']]
  have hp_eq : o + circumradius S • e.1 = p := by rw [hRe]; dsimp only [o]; module
  have hq_eq : o - circumradius S • e.1 = q := by rw [hRe]; dsimp only [o]; module
  refine ⟨hR0, hR, o, e, SetLike.coe_injective ?_⟩
  conv_lhs => rw [hEq]
  rw [coe_spindleBody, coe_spindleBody, hp_eq, hq_eq]

/-! ### Section 2: Reverse Circumradius Inequality for Mean Width (Theorem B) -/

/-- **Reverse circumradius inequality for mean width** (intrinsic-volume form):
for `2 ≤ n`, `0 < lam`, a $\lambda$-convex body `K` and a $\lambda$-convex spindle `S` with
`circumradius K = circumradius S`, we have `S.intrinsicVolume 1 ≤ K.intrinsicVolume 1`, with
equality iff `K` is a $\lambda$-convex spindle. -/
theorem reverse_circumradius_meanWidth (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {K S : ConvexBody E} (hK : IsLambdaConvexBody lam K) (hS : IsLambdaSpindle lam S)
    (hcirc : circumradius K = circumradius S) :
    S.intrinsicVolume 1 ≤ K.intrinsicVolume 1 ∧
      (K.intrinsicVolume 1 = S.intrinsicVolume 1 ↔ IsLambdaSpindle lam K) := by
  have hR_le : circumradius K ≤ 1 / lam := circumradius_le_one_div hn hlam hK
  rcases hR_le.eq_or_lt with hR_eq | hR_lt
  · obtain ⟨hK_ball, hK_sp⟩ := eq_closedBall_of_circumradius_eq_one_div hn hlam hK hR_eq
    obtain ⟨hS_ball, _⟩ :=
      eq_closedBall_of_circumradius_eq_one_div hn hlam hS.1 (hcirc.symm.trans hR_eq)
    let cK := Metric.circumcenter K.nonempty K.isCompact.isBounded
    let cS := Metric.circumcenter S.nonempty S.isCompact.isBounded
    have hKS : K = (cK - cS) +ᵥ S := by
      apply SetLike.coe_injective
      rw [hK_ball, ConvexBody.coe_vadd, hS_ball]; ext x
      rw [Set.mem_vadd_set]; constructor
      · intro hx
        refine ⟨x - (cK - cS), ?_, by rw [vadd_eq_add]; abel⟩
        rw [Metric.mem_closedBall, dist_eq_norm, show x - (cK - cS) - cS = x - cK by abel]
        exact Metric.mem_closedBall.mp hx
      · rintro ⟨y, hy, rfl⟩
        rw [vadd_eq_add, Metric.mem_closedBall, dist_eq_norm,
          show cK - cS + y - cK = y - cS by abel]
        exact Metric.mem_closedBall.mp hy
    have heq : K.intrinsicVolume 1 = S.intrinsicVolume 1 := by
      rw [hKS, ConvexBody.intrinsicVolume_vadd]
    exact ⟨heq.ge, ⟨fun _ ↦ hK_sp, fun _ ↦ heq⟩⟩
  · have hRS_lt : circumradius S < 1 / lam := hcirc ▸ hR_lt
    set K' := lambdaDual lam K hlam (hK.exists_subset_closedBall hn hlam)
    set L := lambdaDual lam S hlam (hS.1.exists_subset_closedBall hn hlam)
    have hK'_body : IsLambdaConvexBody lam K' :=
      isLambdaConvexBody_lambdaDual_of_circumradius_lt hlam _ hR_lt
    have hL_lens : IsLambdaLens lam L :=
      (isLambdaSpindle_iff_lambdaDual_isLambdaLens hn hlam hS.1 hRS_lt).mp hS
    have hinrK : inradius K' + circumradius K = 1 / lam :=
      inradius_lambdaDual_add_circumradius (by omega) hlam (hK.exists_subset_closedBall hn hlam)
    have hinrS : inradius L + circumradius S = 1 / lam :=
      inradius_lambdaDual_add_circumradius (by omega) hlam (hS.1.exists_subset_closedBall hn hlam)
    have hinr_eq : inradius K' = inradius L := by linarith
    obtain ⟨hV_dual, hV_dual_iff⟩ := reverse_inradius_meanWidth hn hlam hK'_body hL_lens hinr_eq
    have hsumK := intrinsicVolume_one_add_lambdaDual hn hlam hK
    have hsumS := intrinsicVolume_one_add_lambdaDual hn hlam hS.1
    have hsp_iff := isLambdaSpindle_iff_lambdaDual_isLambdaLens hn hlam hK hR_lt
    refine ⟨by linarith, ?_⟩
    exact (show K.intrinsicVolume 1 = S.intrinsicVolume 1 ↔
        K'.intrinsicVolume 1 = L.intrinsicVolume 1 by constructor <;> intro <;> linarith).trans
      (hV_dual_iff.trans hsp_iff.symm)
/-- **Reverse circumradius inequality for mean width** (mean-width form):
for `2 ≤ n`, `0 < lam`, a $\lambda$-convex body `K` and a $\lambda$-convex spindle `S` with
`circumradius K = circumradius S`, we have `meanWidth S ≤ meanWidth K`, with equality iff `K` is a
$\lambda$-convex spindle. -/
theorem meanWidth_ge_of_isLambdaSpindle (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {K S : ConvexBody E} (hK : IsLambdaConvexBody lam K) (hS : IsLambdaSpindle lam S)
    (hcirc : circumradius K = circumradius S) :
    meanWidth S ≤ meanWidth K ∧ (meanWidth K = meanWidth S ↔ IsLambdaSpindle lam K) := by
  obtain ⟨hle, heq⟩ := reverse_circumradius_meanWidth hn hlam hK hS hcirc
  have hc : 0 < (n : ℝ) * ConvexBody.unitBallVol n / (2 * ConvexBody.unitBallVol (n - 1)) :=
    div_pos (mul_pos (Nat.cast_pos.mpr (by omega)) (ConvexBody.unitBallVol_pos n))
      (mul_pos two_pos (ConvexBody.unitBallVol_pos (n - 1)))
  rw [intrinsicVolume_one_eq_meanWidth (by omega : 1 ≤ n) K,
    intrinsicVolume_one_eq_meanWidth (by omega : 1 ≤ n) S] at hle heq
  exact ⟨(mul_le_mul_iff_right₀ hc).mp hle, (mul_right_inj' hc.ne').symm.trans heq⟩
/-- Any two $\lambda$-convex spindles in `ℝⁿ` (`2 ≤ n`, `0 < lam`) with equal `circumradius` have
equal first intrinsic volume `intrinsicVolume 1`. -/
theorem intrinsicVolume_one_eq_of_isLambdaSpindle (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {S S' : ConvexBody E} (hS : IsLambdaSpindle lam S) (hS' : IsLambdaSpindle lam S')
    (hcirc : circumradius S = circumradius S') : S.intrinsicVolume 1 = S'.intrinsicVolume 1 :=
  (reverse_circumradius_meanWidth hn hlam hS.1 hS' hcirc).2.mpr hS
/-- Any two $\lambda$-convex spindles in `ℝⁿ` (`2 ≤ n`, `0 < lam`) with equal `circumradius` have
equal `meanWidth`. -/
theorem meanWidth_eq_of_isLambdaSpindle (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {S S' : ConvexBody E} (hS : IsLambdaSpindle lam S) (hS' : IsLambdaSpindle lam S')
    (hcirc : circumradius S = circumradius S') : meanWidth S = meanWidth S' :=
  (meanWidth_ge_of_isLambdaSpindle hn hlam hS.1 hS' hcirc).2.mpr hS

/-! ### Section 3: Linhart's Inequality, Segment Rigidity, and the $\lambda \to 0^+$ Limit -/

private lemma coe_vadd_symmSegment_eq_segment (p q : E) :
    ((((1 / 2 : ℝ) • (p + q)) +ᵥ
      ConvexBody.symmSegment ((1 / 2 : ℝ) • (p - q)) : ConvexBody E) : Set E) =
      segment ℝ p q := by
  rw [ConvexBody.coe_vadd, ConvexBody.coe_symmSegment, segment_eq_image]
  ext x; simp only [mem_vadd_set, mem_image, mem_Icc, vadd_eq_add]; constructor
  · rintro ⟨_, ⟨s, ⟨hs1, hs2⟩, rfl⟩, rfl⟩
    exact ⟨(1 - s) / 2, ⟨by linarith, by linarith⟩, by module⟩
  · rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    exact ⟨(1 - 2 * θ) • ((1 / 2 : ℝ) • (p - q)),
      ⟨1 - 2 * θ, ⟨by linarith, by linarith⟩, rfl⟩, by module⟩
private lemma circumradius_symmSegment (v : E) :
    circumradius (ConvexBody.symmSegment v) = ‖v‖ := by
  set S := ConvexBody.symmSegment v
  have hsub : (S : Set E) ⊆ Metric.closedBall 0 ‖v‖ := fun x hx ↦ by
    obtain ⟨s, ⟨hs1, hs2⟩, rfl⟩ := ConvexBody.mem_symmSegment.mp hx
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg v) (abs_le.mpr ⟨hs1, hs2⟩)
  refine le_antisymm (circumradius_le_of_subset_closedBall hsub) ?_
  have hvS : v ∈ S := ConvexBody.mem_symmSegment.mpr ⟨1, ⟨by norm_num, le_rfl⟩, one_smul ℝ v⟩
  have hnvS : -v ∈ S := ConvexBody.mem_symmSegment.mpr ⟨-1, ⟨le_rfl, by norm_num⟩, by simp⟩
  let c := Metric.circumcenter S.nonempty S.isCompact.isBounded
  have h1 : dist v c ≤ circumradius S :=
    Metric.mem_closedBall.mp (subset_closedBall_circumcenter S hvS)
  have h2 : dist (-v) c ≤ circumradius S :=
    Metric.mem_closedBall.mp (subset_closedBall_circumcenter S hnvS)
  have htri := dist_triangle v c (-v)
  rw [dist_comm c (-v), dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ v, norm_smul,
    Real.norm_of_nonneg two_pos.le] at htri
  linarith
private lemma intrinsicVolume_one_symmSegment (v : E) :
    (ConvexBody.symmSegment v).intrinsicVolume 1 = 2 * ‖v‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · rw [Subsingleton.elim v 0, norm_zero, mul_zero, ConvexBody.intrinsicVolume_def]; simp
  · rw [intrinsicVolume_one_eq_integral hn1]
    have hfun : (fun u : S₁ ↦ (ConvexBody.symmSegment v).innerSupportFun u.1) =
        fun u : S₁ ↦ |⟪u.1, v⟫| :=
      funext fun u ↦ by rw [ConvexBody.innerSupportFun_symmSegment, real_inner_comm]
    rw [hfun, ConvexBody.integral_abs_inner_toSphere v]
    field_simp [(ConvexBody.unitBallVol_pos (n - 1)).ne']
/-- If `(K : Set E) = segment ℝ p q`, then `circumradius K = dist p q / 2`. -/
theorem circumradius_eq_of_coe_eq_segment {K : ConvexBody E} {p q : E}
    (hK : (K : Set E) = segment ℝ p q) : circumradius K = dist p q / 2 := by
  have hEq : K = ((1 / 2 : ℝ) • (p + q)) +ᵥ ConvexBody.symmSegment ((1 / 2 : ℝ) • (p - q)) :=
    SetLike.coe_injective (hK.trans (coe_vadd_symmSegment_eq_segment p q).symm)
  rw [hEq, circumradius_vadd, circumradius_symmSegment, norm_smul,
    Real.norm_of_nonneg (by positivity), ← dist_eq_norm]; ring
/-- If `(K : Set E) = segment ℝ p q`, then `K.intrinsicVolume 1 = dist p q`. -/
theorem intrinsicVolume_one_eq_of_coe_eq_segment {K : ConvexBody E} {p q : E}
    (hK : (K : Set E) = segment ℝ p q) : K.intrinsicVolume 1 = dist p q := by
  have hEq : K = ((1 / 2 : ℝ) • (p + q)) +ᵥ ConvexBody.symmSegment ((1 / 2 : ℝ) • (p - q)) :=
    SetLike.coe_injective (hK.trans (coe_vadd_symmSegment_eq_segment p q).symm)
  rw [hEq, ConvexBody.intrinsicVolume_vadd, intrinsicVolume_one_symmSegment, norm_smul,
    Real.norm_of_nonneg (by positivity), ← dist_eq_norm]; ring

private lemma exists_coe_eq_segment_of_le_one (hn : n ≤ 1) (K : ConvexBody E) :
    ∃ p q : E, (K : Set E) = segment ℝ p q := by
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · refine ⟨0, 0, ?_⟩
    rw [segment_same]; ext x
    obtain ⟨x₀, hx₀⟩ := K.nonempty
    exact ⟨fun _ ↦ mem_singleton_iff.mpr (Subsingleton.elim x 0),
      fun _ ↦ Subsingleton.elim x x₀ ▸ hx₀⟩
  · have hn_eq : n = 1 := by omega
    subst hn_eq
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    have hx_eq (x : EuclideanSpace ℝ (Fin 1)) : x = ⟪x, e₀⟫ • e₀ := by
      apply WithLp.ofLp_injective 2; ext i; fin_cases i; simp [e₀, PiLp.inner_apply]
    obtain ⟨p, hpK, hp_supp⟩ := K.exists_mem_inner_eq_innerSupportFun (-e₀)
    obtain ⟨q, hqK, hq_supp⟩ := K.exists_mem_inner_eq_innerSupportFun e₀
    set a := ⟪p, e₀⟫; set b := ⟪q, e₀⟫
    have hab : a ≤ b := hq_supp ▸ K.inner_le_innerSupportFun e₀ hpK
    refine ⟨p, q, Subset.antisymm (fun x hxK ↦ ?_) (K.convex.segment_subset hpK hqK)⟩
    set t := ⟪x, e₀⟫
    have hat : a ≤ t := by
      have h1 := K.inner_le_innerSupportFun (-e₀) hxK
      rw [← hp_supp, inner_neg_right, inner_neg_right] at h1; linarith
    have htb : t ≤ b := hq_supp ▸ K.inner_le_innerSupportFun e₀ hxK
    rcases hab.eq_or_lt with hab_eq | hab_lt
    · have htp : t = a := le_antisymm (htb.trans_eq hab_eq.symm) hat
      have hxp : x = p := by rw [hx_eq x, hx_eq p]; exact congrArg (· • e₀) htp
      exact hxp ▸ left_mem_segment ℝ p q
    · rw [segment_eq_image]; refine ⟨(t - a) / (b - a), ⟨div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
      dsimp only
      rw [hx_eq x, hx_eq p, hx_eq q]; change _ • (a • e₀) + _ • (b • e₀) = t • e₀
      rw [smul_smul, smul_smul, ← add_smul]
      congr 1; have hne : b - a ≠ 0 := sub_ne_zero.mpr hab_lt.ne'; field_simp [hne]; ring

private lemma circumcenter_zero_vadd (K : ConvexBody E) :
    let c := Metric.circumcenter K.nonempty K.isCompact.isBounded
    let K₀ : ConvexBody E := (-c) +ᵥ K
    Metric.circumradius (K₀ : Set E) 0 = circumradius K ∧
      Metric.IsCircumcenter (K₀ : Set E) 0 := by
  intro c K₀
  have hrad (y : E) :
      Metric.circumradius (K₀ : Set E) y = Metric.circumradius (K : Set E) (y + c) := by
    rw [Metric.circumradius_def, Metric.circumradius_def, ConvexBody.coe_vadd]
    congr 1; ext r; simp only [mem_image, mem_vadd_set, vadd_eq_add]
    refine ⟨fun ⟨_, ⟨a, ha, rfl⟩, hr⟩ ↦ ⟨a, ha, ?_⟩, fun ⟨a, ha, hr⟩ ↦ ⟨-c + a, ⟨a, ha, rfl⟩, ?_⟩⟩
    · rw [← hr, dist_eq_norm, dist_eq_norm]; congr 1; abel
    · rw [← hr, dist_eq_norm, dist_eq_norm]; congr 1; abel
  refine ⟨by rw [hrad 0, zero_add, circumradius_def], Metric.isCircumcenter_iff.mpr fun y ↦ ?_⟩
  rw [hrad 0, zero_add, hrad y]
  exact (Metric.isCircumcenter_iff.mp
    (Metric.isCircumcenter_circumcenter K.nonempty K.isCompact.isBounded)) (y + c)

private lemma exists_finset_circumcenter_zero_contact (hn : 2 ≤ n) {K₀ : ConvexBody E} {R : ℝ}
    (hR_pos : 0 < R) (hR0_eq : Metric.circumradius (K₀ : Set E) 0 = R)
    (hc₀ : Metric.IsCircumcenter (K₀ : Set E) 0) :
    ∃ T : Finset S₁, T.Nonempty ∧ (∀ q ∈ T, R • q.1 ∈ K₀) ∧
      ∀ v : S₁, ¬ (T : Set S₁) ⊆ Metric.openHemisphere v.1 := by
  classical
  set lam₀ : ℝ := 1 / (2 * R); have hlam₀ : 0 < lam₀ := by positivity
  have h1div : 1 / lam₀ = 2 * R := by dsimp only [lam₀]; field_simp [hR_pos.ne']
  have hK₀_ball : ∃ z : E, (K₀ : Set E) ⊆ Metric.closedBall z (1 / lam₀) := ⟨0, fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, h1div, ← dist_zero_left]
    exact (Metric.dist_le_circumradius K₀.isCompact.isBounded hx 0).trans (by linarith [hR0_eq])⟩
  let M := lambdaDual lam₀ K₀ hlam₀ hK₀_ball
  have hc_zero : Metric.circumcenter K₀.nonempty K₀.isCompact.isBounded = 0 :=
    (Metric.eq_circumcenter_of_isCircumcenter K₀.nonempty K₀.isCompact.isBounded hc₀).symm
  have hR_K₀ : circumradius K₀ = R := by rw [circumradius_def, hc_zero, hR0_eq]
  have hinr_M : R = SpaceForm.inradius (M : Set E) := by
    rw [← inradius_def]
    have h := inradius_lambdaDual_add_circumradius (by omega : 1 ≤ n) hlam₀ hK₀_ball
    rw [hR_K₀, h1div] at h; linarith
  have hball_M : Metric.closedBall (0 : E) R ⊆ (M : Set E) := by
    have hsub := closedBall_circumcenter_sub_subset_lambdaDual hlam₀ hK₀_ball
    rwa [hc_zero, hR_K₀, h1div, show 2 * R - R = R by ring] at hsub
  obtain ⟨Q, hQ_fr, hQ_ne, _, hQ_hemi⟩ :=
    SpaceForm.exists_finset_touching_euclidean (by omega) M.isCompact hR_pos hball_M hinr_M
  refine ⟨Q.image (-·), hQ_ne.image (-·), fun q hq ↦ ?_,
    fun v hsub ↦ hQ_hemi (-v) fun q' hq' ↦ ?_⟩
  · obtain ⟨q', hq'Q, rfl⟩ := Finset.mem_image.mp hq
    have hfr : R • q'.1 ∈ frontier (M : Set E) := by simpa only [zero_add] using hQ_fr q' hq'Q
    have hex_ge : ∃ x ∈ K₀, 2 * R ≤ dist x (R • q'.1) := by
      by_contra hlt; push Not at hlt
      obtain ⟨x_m, hx_m, hmax⟩ := K₀.isCompact.exists_isMaxOn K₀.nonempty
        (f := fun b ↦ dist b (R • q'.1)) (continuous_id.dist continuous_const).continuousOn
      set ε : ℝ := 2 * R - dist x_m (R • q'.1); have hε : 0 < ε := sub_pos.mpr (hlt x_m hx_m)
      refine hfr.2 (mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
        (Metric.ball_mem_nhds _ hε) fun y hy ↦ mem_lambdaDual_iff.mpr fun x hxK₀ ↦ ?_))
      have h1 : dist x (R • q'.1) ≤ dist x_m (R • q'.1) := hmax hxK₀
      have h2 : dist (R • q'.1) y < ε := by rw [dist_comm]; exact Metric.mem_ball.mp hy
      rw [h1div]; linarith [dist_triangle x (R • q'.1) y]
    obtain ⟨x, hxK₀, hdist_ge⟩ := hex_ge
    have hx_norm : ‖x‖ ≤ R := by
      rw [← dist_zero_left, ← hR0_eq]
      exact Metric.dist_le_circumradius K₀.isCompact.isBounded hxK₀ 0
    have hq'_norm : ‖R • q'.1‖ = R := by
      rw [norm_smul, Real.norm_of_nonneg hR_pos.le, norm_eq_of_mem_sphere q', mul_one]
    have hpara : ‖x + R • q'.1‖ ^ 2 + ‖x - R • q'.1‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖R • q'.1‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real]; ring
    rw [dist_eq_norm] at hdist_ge
    have hsum0 : x + R • q'.1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
      (by nlinarith [norm_nonneg x, norm_nonneg (x - R • q'.1), hq'_norm]) (sq_nonneg _)))
    have hx_eq : R • (-q').1 = x := by
      rw [coe_neg_sphere, smul_neg]; exact (eq_neg_of_add_eq_zero_left hsum0).symm
    exact hx_eq ▸ hxK₀
  · have hm := Metric.mem_openHemisphere.mp (hsub (Finset.mem_coe.mpr
      (Finset.mem_image_of_mem (-·) (Finset.mem_coe.mp hq'))))
    rw [Metric.mem_openHemisphere, coe_neg_sphere, inner_neg_right]
    rw [coe_neg_sphere, inner_neg_left] at hm; linarith

private lemma eq_of_le_of_integral_innerSupportFun_eq (hn : 2 ≤ n) {S₀ K₀ : ConvexBody E}
    (hS₀_le : S₀ ≤ K₀)
    (hint_eq : ∫ u : S₁, K₀.innerSupportFun u.1 ∂(volume : Measure E).toSphere =
      ∫ u : S₁, S₀.innerSupportFun u.1 ∂(volume : Measure E).toSphere) :
    K₀ = S₀ := by
  refine eq_of_forall_innerSupportFun_sphere_eq fun u₀ ↦ le_antisymm ?_
    (S₀.innerSupportFun_le_iff.mpr fun x hx ↦ K₀.inner_le_innerSupportFun u₀.1 (hS₀_le hx))
  by_contra hlt; push Not at hlt
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  let σ := (volume : Measure E).toSphere
  let g : S₁ → ℝ := fun u ↦ K₀.innerSupportFun u.1 - S₀.innerSupportFun u.1
  have hg_cont : Continuous g :=
    (continuous_innerSupportFun_sphere K₀).sub (continuous_innerSupportFun_sphere S₀)
  have hg_nn (u : S₁) : 0 ≤ g u := sub_nonneg.mpr
    (S₀.innerSupportFun_le_iff.mpr fun x hx ↦ K₀.inner_le_innerSupportFun u.1 (hS₀_le hx))
  let U : Set S₁ := {u | g u₀ / 2 < g u}
  have hU_open : IsOpen U := isOpen_lt continuous_const hg_cont
  have hU_pos : 0 < σ.real U := ENNReal.toReal_pos
    (hU_open.measure_pos σ ⟨u₀, show g u₀ / 2 < g u₀ by linarith [sub_pos.mpr hlt]⟩).ne'
    (measure_ne_top σ U)
  have h1 : (g u₀ / 2) * σ.real U ≤ ∫ u in U, g u ∂σ :=
    (by rw [setIntegral_const, smul_eq_mul, mul_comm] :
      (g u₀ / 2) * σ.real U = ∫ _ in U, (g u₀ / 2) ∂σ).trans_le <|
      setIntegral_mono_on (integrableOn_const (measure_ne_top σ U))
        (integrable_sphere_of_continuous hg_cont).integrableOn hU_open.measurableSet
        fun _ hu ↦ le_of_lt hu
  have h2 : ∫ u in U, g u ∂σ ≤ ∫ u, g u ∂σ :=
    setIntegral_le_integral (integrable_sphere_of_continuous hg_cont) (ae_of_all _ hg_nn)
  have hg_zero : ∫ u, g u ∂σ = 0 := by
    rw [show ∫ u, g u ∂σ = (∫ u, K₀.innerSupportFun u.1 ∂σ) - ∫ u, S₀.innerSupportFun u.1 ∂σ
      from integral_sub (integrable_sphere_of_continuous (continuous_innerSupportFun_sphere K₀))
        (integrable_sphere_of_continuous (continuous_innerSupportFun_sphere S₀)), hint_eq, sub_self]
  linarith [mul_pos (half_pos (sub_pos.mpr hlt)) hU_pos]

private lemma linhart_main_of_two_le (hn : 2 ≤ n) (K : ConvexBody E) :
    2 * circumradius K ≤ K.intrinsicVolume 1 ∧
      (K.intrinsicVolume 1 = 2 * circumradius K → ∃ p q : E, (K : Set E) = segment ℝ p q) := by
  have hd : 2 ≤ Module.finrank ℝ E := by rw [finrank_euclideanSpace_fin]; exact hn
  let c := Metric.circumcenter K.nonempty K.isCompact.isBounded
  let K₀ : ConvexBody E := (-c) +ᵥ K
  obtain ⟨hR0_eq, hc₀⟩ := circumcenter_zero_vadd K
  set R := circumradius K
  rcases (hR0_eq ▸ Metric.circumradius_nonneg (K₀ : Set E) 0 : 0 ≤ R).eq_or_lt with hR_zero | hR_pos
  · have hK_sing : (K : Set E) = segment ℝ c c := by
      rw [segment_same]; ext x; rw [SetLike.mem_coe, mem_singleton_iff]
      refine ⟨fun hx ↦ dist_eq_zero.mp (le_antisymm
        ((Metric.mem_closedBall.mp (subset_closedBall_circumcenter K hx)).trans_eq hR_zero.symm)
        dist_nonneg), fun hx ↦ ?_⟩
      obtain ⟨x₀, hx₀⟩ := K.nonempty
      have hx₀_eq : x₀ = c := dist_eq_zero.mp (le_antisymm
        ((Metric.mem_closedBall.mp (subset_closedBall_circumcenter K hx₀)).trans_eq hR_zero.symm)
        dist_nonneg)
      exact hx ▸ hx₀_eq ▸ hx₀
    have hV1 : K.intrinsicVolume 1 = 0 := by
      rw [intrinsicVolume_one_eq_of_coe_eq_segment hK_sing, dist_self]
    exact ⟨by linarith, fun _ ↦ ⟨c, c, hK_sing⟩⟩
  · obtain ⟨T, hT_ne, hT_mem, hT_hemi⟩ :=
      exists_finset_circumcenter_zero_contact hn hR_pos hR0_eq hc₀
    let σ := (volume : Measure E).toSphere
    let e₀ : S₁ := ⟨EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), by simp⟩
    have hh_strict : StrictMonoOn (fun t : ℝ ↦ -Real.cos t) (Icc 0 (Real.pi / 2)) :=
      fun a ha b hb hab ↦ neg_lt_neg (Real.strictAntiOn_cos
        ⟨ha.1, by linarith [ha.2, Real.pi_pos]⟩ ⟨hb.1, by linarith [hb.2, Real.pi_pos]⟩ hab)
    have hcont_sd : Continuous fun u : S₁ ↦ Real.cos (Metric.sphereSetDist T u) :=
      Real.continuous_cos.comp (Metric.continuous_sphereSetDist T)
    have hpt (u : S₁) : R * Real.cos (Metric.sphereSetDist T u) ≤ K₀.innerSupportFun u.1 := by
      obtain ⟨q, hqT, hq_eq⟩ := Metric.exists_mem_sphereSetDist_eq hT_ne u
      rw [← hq_eq, Metric.cos_sphericalDist, real_inner_comm, ← real_inner_smul_left]
      exact K₀.inner_le_innerSupportFun u.1 (hT_mem q hqT)
    have hint_le_supp : R * ∫ u : S₁, Real.cos (Metric.sphereSetDist T u) ∂σ ≤
        ∫ u : S₁, K₀.innerSupportFun u.1 ∂σ := by
      rw [← integral_const_mul]
      exact integral_mono (integrable_sphere_of_continuous (continuous_const.mul hcont_sd))
        (integrable_sphere_of_continuous (continuous_innerSupportFun_sphere K₀)) hpt
    have hvor : ∫ u : S₁, Real.cos (Metric.antipodalDist e₀ u) ∂σ ≤
        ∫ u : S₁, Real.cos (Metric.sphereSetDist T u) ∂σ := by
      have h := Metric.integral_sphereSetDist_le_antipodalDist hd hT_ne hT_hemi e₀
        hh_strict.monotoneOn
      rw [integral_neg (f := fun u : S₁ ↦ Real.cos (Metric.sphereSetDist T u)),
        integral_neg (f := fun u : S₁ ↦ Real.cos (Metric.antipodalDist e₀ u))] at h
      linarith
    have hant_eval : ∫ u : S₁, Real.cos (Metric.antipodalDist e₀ u) ∂σ =
        2 * ConvexBody.unitBallVol (n - 1) := by
      have hcongr : (fun u : S₁ ↦ Real.cos (Metric.antipodalDist e₀ u)) =
          fun u : S₁ ↦ |⟪u.1, e₀.1⟫| := funext fun u ↦ by
        rw [Metric.antipodalDist_eq_arccos_abs_inner]
        exact Real.cos_arccos (by linarith [abs_nonneg ⟪u.1, e₀.1⟫])
          (by simpa [norm_eq_of_mem_sphere] using abs_real_inner_le_norm u.1 e₀.1)
      rw [hcongr, ConvexBody.integral_abs_inner_toSphere e₀.1, norm_eq_of_mem_sphere e₀, mul_one]
    have hκ_pos : 0 < ConvexBody.unitBallVol (n - 1) := ConvexBody.unitBallVol_pos (n - 1)
    have hK₀_int : ∫ u : S₁, K₀.innerSupportFun u.1 ∂σ =
        ConvexBody.unitBallVol (n - 1) * K.intrinsicVolume 1 := by
      have h1 := intrinsicVolume_one_eq_integral (by omega : 1 ≤ n) K₀
      rw [ConvexBody.intrinsicVolume_vadd] at h1; field_simp [hκ_pos.ne'] at h1; linarith
    have hchain1 : 2 * ConvexBody.unitBallVol (n - 1) * R ≤
        R * ∫ u : S₁, Real.cos (Metric.sphereSetDist T u) ∂σ := by
      have := mul_le_mul_of_nonneg_left hvor hR_pos.le; rw [hant_eval] at this; linarith
    refine ⟨le_of_mul_le_mul_left (by linarith [hchain1, hint_le_supp, hK₀_int]) hκ_pos,
      fun heq ↦ ?_⟩
    have hK₀_int' : ∫ u : S₁, K₀.innerSupportFun u.1 ∂σ =
        ConvexBody.unitBallVol (n - 1) * (2 * R) := by rw [hK₀_int, heq]
    have hvor_eq : ∫ u : S₁, -Real.cos (Metric.sphereSetDist T u) ∂σ =
        ∫ u : S₁, -Real.cos (Metric.antipodalDist e₀ u) ∂σ := by
      have hsd_eq : R * ∫ u : S₁, Real.cos (Metric.sphereSetDist T u) ∂σ =
          R * ∫ u : S₁, Real.cos (Metric.antipodalDist e₀ u) ∂σ := by
        rw [hant_eval]; linarith [hchain1, hint_le_supp, hK₀_int']
      rw [integral_neg, integral_neg, mul_left_cancel₀ hR_pos.ne' hsd_eq]
    obtain ⟨e', hTe'⟩ := Metric.eq_antipodal_pair_of_integral_sphereSetDist_eq hd hT_ne hT_hemi e₀
      hh_strict hvor_eq
    let S₀ := ConvexBody.symmSegment (R • e'.1)
    have hS₀_le : S₀ ≤ K₀ := fun x hx ↦ by
      obtain ⟨s, ⟨hs1, hs2⟩, rfl⟩ := ConvexBody.mem_symmSegment.mp hx
      have hp1 : R • e'.1 ∈ K₀ := hT_mem e' (hTe' ▸ Metric.mem_antipodalPair.mpr (Or.inl rfl))
      have hp2 : -(R • e'.1) ∈ K₀ := by
        have h := hT_mem (-e') (hTe' ▸ Metric.mem_antipodalPair.mpr (Or.inr rfl))
        rwa [coe_neg_sphere, smul_neg] at h
      rw [show s • (R • e'.1) =
        ((1 + s) / 2) • (R • e'.1) + ((1 - s) / 2) • (-(R • e'.1)) by module]
      exact K₀.convex hp1 hp2 (by linarith) (by linarith) (by ring)
    have hS₀_int : ∫ u : S₁, S₀.innerSupportFun u.1 ∂σ =
        ConvexBody.unitBallVol (n - 1) * (2 * R) := by
      have h1 := intrinsicVolume_one_eq_integral (by omega : 1 ≤ n) S₀
      rw [intrinsicVolume_one_symmSegment, norm_smul, Real.norm_of_nonneg hR_pos.le,
        norm_eq_of_mem_sphere e', mul_one] at h1
      field_simp [hκ_pos.ne'] at h1; linarith
    have hK₀_eq_S₀ : K₀ = S₀ :=
      eq_of_le_of_integral_innerSupportFun_eq hn hS₀_le (hK₀_int'.trans hS₀_int.symm)
    refine ⟨c + R • e'.1, c - R • e'.1, ?_⟩
    have hK_eq : K = c +ᵥ S₀ := by
      rw [← hK₀_eq_S₀]; apply SetLike.coe_injective
      rw [ConvexBody.coe_vadd, ConvexBody.coe_vadd, vadd_vadd, add_neg_cancel, zero_vadd]
    rw [hK_eq, ← coe_vadd_symmSegment_eq_segment (c + R • e'.1) (c - R • e'.1),
      show (1 / 2 : ℝ) • ((c + R • e'.1) + (c - R • e'.1)) = c by module,
      show (1 / 2 : ℝ) • ((c + R • e'.1) - (c - R • e'.1)) = R • e'.1 by module]

/-- **Linhart's inequality** (intrinsic-volume form): for every convex body `K ⊆ ℝⁿ`,
`2 * circumradius K ≤ K.intrinsicVolume 1`. -/
theorem linhart_circumradius_le_intrinsicVolume_one (K : ConvexBody E) :
    2 * circumradius K ≤ K.intrinsicVolume 1 := by
  by_cases hn2 : 2 ≤ n; · exact (linhart_main_of_two_le hn2 K).1
  obtain ⟨p, q, hK⟩ := exists_coe_eq_segment_of_le_one (by omega) K
  rw [circumradius_eq_of_coe_eq_segment hK, intrinsicVolume_one_eq_of_coe_eq_segment hK]; linarith
/-- **Linhart's inequality** (mean-width form, `1 ≤ n`): for every convex body `K ⊆ ℝⁿ`,
`(4 * κ_{n-1} / (n * κ_n)) * circumradius K ≤ meanWidth K`. -/
theorem linhart_meanWidth_ge (hn : 1 ≤ n) (K : ConvexBody E) :
    (4 * ConvexBody.unitBallVol (n - 1) / ((n : ℝ) * ConvexBody.unitBallVol n)) *
      circumradius K ≤ meanWidth K := by
  have hle := linhart_circumradius_le_intrinsicVolume_one K
  rw [intrinsicVolume_one_eq_meanWidth hn K] at hle
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hκn : 0 < ConvexBody.unitBallVol n := ConvexBody.unitBallVol_pos n
  have hκ1 : 0 < ConvexBody.unitBallVol (n - 1) := ConvexBody.unitBallVol_pos (n - 1)
  rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hn_pos hκn)]
  rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos two_pos hκ1)] at hle; linarith
/-- **Segment rigidity in Linhart's inequality** (intrinsic-volume form): for every convex body
`K ⊆ ℝⁿ`, `K.intrinsicVolume 1 = 2 * circumradius K` holds if and only if `(K : Set E)` is a closed
line segment `segment ℝ p q`. -/
theorem linhart_intrinsicVolume_one_eq_two_mul_circumradius_iff (K : ConvexBody E) :
    K.intrinsicVolume 1 = 2 * circumradius K ↔ ∃ p q : E, (K : Set E) = segment ℝ p q := by
  refine ⟨fun heq ↦ ?_, fun ⟨p, q, hK⟩ ↦ ?_⟩
  · by_cases hn2 : 2 ≤ n; · exact (linhart_main_of_two_le hn2 K).2 heq
    exact exists_coe_eq_segment_of_le_one (by omega) K
  · rw [circumradius_eq_of_coe_eq_segment hK, intrinsicVolume_one_eq_of_coe_eq_segment hK]; ring
/-- **Segment rigidity in Linhart's inequality** (mean-width form, `1 ≤ n`): equality holds in
`linhart_meanWidth_ge` if and only if `(K : Set E)` is a closed line segment `segment ℝ p q`. -/
theorem linhart_meanWidth_eq_iff (hn : 1 ≤ n) (K : ConvexBody E) :
    meanWidth K =
      (4 * ConvexBody.unitBallVol (n - 1) / ((n : ℝ) * ConvexBody.unitBallVol n)) *
        circumradius K ↔
      ∃ p q : E, (K : Set E) = segment ℝ p q := by
  rw [← linhart_intrinsicVolume_one_eq_two_mul_circumradius_iff,
    intrinsicVolume_one_eq_meanWidth hn K]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hκn : 0 < ConvexBody.unitBallVol n := ConvexBody.unitBallVol_pos n
  have hκ1 : 0 < ConvexBody.unitBallVol (n - 1) := ConvexBody.unitBallVol_pos (n - 1)
  constructor <;> intro h
  · rw [h]; field_simp [hn_pos.ne', hκn.ne', hκ1.ne']; ring
  · have hc : 0 < (n : ℝ) * ConvexBody.unitBallVol n / (2 * ConvexBody.unitBallVol (n - 1)) :=
      div_pos (mul_pos hn_pos hκn) (mul_pos two_pos hκ1)
    have h2 : ((n : ℝ) * ConvexBody.unitBallVol n / (2 * ConvexBody.unitBallVol (n - 1))) *
        ((4 * ConvexBody.unitBallVol (n - 1) / ((n : ℝ) * ConvexBody.unitBallVol n)) *
          circumradius K) = 2 * circumradius K := by
      field_simp [hn_pos.ne', hκn.ne', hκ1.ne']; ring
    exact mul_left_cancel₀ hc.ne' (h.trans h2.symm)


end WithDim

/-! ### Section 4: Concrete Linhart Equality Witness in $\mathbb{R}^2$ -/

section Witnesses

/-- Concrete Linhart equality witness in `ℝ²`: there exists a convex body `S₀` with carrier
`segment ℝ e₀ (-e₀)` (`e₀ = (1, 0)`) satisfying `circumradius S₀ = 1`, `S₀.intrinsicVolume 1 = 2`,
and `S₀.intrinsicVolume 1 = 2 * circumradius S₀`. -/
theorem segment_finTwo_linhart_equality_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    ∃ S₀ : ConvexBody (EuclideanSpace ℝ (Fin 2)),
      (S₀ : Set (EuclideanSpace ℝ (Fin 2))) = segment ℝ e₀ (-e₀) ∧
        circumradius S₀ = 1 ∧
        S₀.intrinsicVolume 1 = 2 ∧
        S₀.intrinsicVolume 1 = 2 * circumradius S₀ := by
  intro e₀
  let S₀ := ConvexBody.symmSegment e₀
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hseg : (S₀ : Set (EuclideanSpace ℝ (Fin 2))) = segment ℝ e₀ (-e₀) := by
    have h := coe_vadd_symmSegment_eq_segment e₀ (-e₀)
    have hm : (1 / 2 : ℝ) • (e₀ + -e₀) = 0 := by simp
    have hv : (1 / 2 : ℝ) • (e₀ - -e₀) = e₀ := by module
    rw [hm, hv, zero_vadd] at h; exact h
  have hcirc : circumradius S₀ = 1 := by dsimp only [S₀]; rw [circumradius_symmSegment, he₀]
  have hV1 : S₀.intrinsicVolume 1 = 2 := by
    dsimp only [S₀]; rw [intrinsicVolume_one_symmSegment, he₀, mul_one]
  exact ⟨S₀, hseg, hcirc, hV1, by linarith⟩

end Witnesses

end Papers.arxiv_2511_11901
end
