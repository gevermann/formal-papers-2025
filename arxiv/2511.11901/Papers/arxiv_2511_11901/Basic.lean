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

public import Papers.arxiv_2511_11901.Defs

import PaperLib.Geometry.Convex.MixedVolume.KubotaFormula
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Unique Inscribed Ball, Circumradius, Lens Canonical Form, and Intrinsic Volume Monotonicity

Unique inscribed ball for $\lambda$-convex bodies, circumradius and boundary rigidities, canonical
lens representation, and strict monotonicity of intrinsic volumes on proper convex subbodies for
K. Drach and K. Tatarko, *A solution to Bezdek's conjecture*
(`BezdekConjecture.tex`, Sections 2 and 3).

## Main declarations

- `exists_inscribed_ball`, `inradius_pos_and_le_one_div`,
  `existsUnique_inscribed_ball_of_isLambdaConvexBody`, `circumradius_eq_sInf`,
  `circumradius_le_one_div`, `eq_closedBall_of_inradius_eq_one_div`,
  `eq_closedBall_of_circumradius_eq_one_div`.
- `isLambdaLens_lensBody`, `inradius_lensBody`, `isLambdaLens_iff_exists_lensBody`,
  `exists_lensBody_of_isLambdaLens`, `intrinsicVolume_strictMono_of_ssubset`,
  `lensBody_finTwo_witness`.

## Source correspondence

Source paper: `BezdekConjecture.tex` (`\label{background}`,
`\label{ThmAProof}`, `\label{ThmCProof}`).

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


/-! ### Private Euclidean Helpers -/

private lemma parallelogram_sq (a b : E) :
    ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real]; ring
private lemma norm_smul_add_orth_sq {e w : E} (he : ‖e‖ = 1) (hwe : ⟪w, e⟫ = 0) (a : ℝ) :
    ‖a • e + w‖ ^ 2 = a ^ 2 + ‖w‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_comm w e, hwe, mul_zero, mul_zero,
    add_zero, norm_smul, Real.norm_eq_abs, he, mul_one, sq_abs]
private lemma norm_single_zero (hn : 1 ≤ n) :
    ‖EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℝ)‖ = 1 := by rw [PiLp.norm_single, norm_one]
private lemma radius_le_of_closedBall_subset_closedBall (hn : 1 ≤ n) {o c : E} {r R : ℝ}
    (hr : 0 ≤ r) (hsub : Metric.closedBall o r ⊆ Metric.closedBall c R) : r ≤ R := by
  let e : E := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ); have he : ‖e‖ = 1 := norm_single_zero hn
  have h1 : dist (o + r • e) c ≤ R := hsub (by rw [Metric.mem_closedBall, dist_eq_norm,
    add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr, he, mul_one])
  have h2 : dist (o - r • e) c ≤ R := hsub (by rw [Metric.mem_closedBall, dist_eq_norm,
    sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hr, he, mul_one])
  have htri := dist_triangle (o + r • e) c (o - r • e)
  rw [dist_comm c, dist_eq_norm, show o + r • e - (o - r • e) = (2 * r) • e by module,
    norm_smul, Real.norm_of_nonneg (by positivity), he, mul_one] at htri; linarith


/-! ### Section 5: Inradius, Unique Inscribed Ball, Circumradius, and Boundary Rigidities -/

private lemma exists_notMem_of_compact (hn : 1 ≤ n) (K : ConvexBody E) :
    ∃ z₀ : E, z₀ ∉ (K : Set E) := by
  obtain ⟨R, hR, hKR⟩ := K.isCompact.isBounded.exists_pos_norm_le
  refine ⟨(R + 1) • EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), fun hmem ↦ ?_⟩
  have h1 := hKR _ hmem
  rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_single_zero hn, mul_one] at h1; linarith
private lemma bddAbove_inradius_set (hn : 1 ≤ n) (K : ConvexBody E) :
    BddAbove {r : ℝ | 0 ≤ r ∧ ∃ x : E, Metric.closedBall x r ⊆ (K : Set E)} :=
  let ⟨_, hz₀⟩ := exists_notMem_of_compact hn K
  SpaceForm.bddAbove_inradius_set_of_ne_univ K.isCompact.isBounded hz₀
private lemma frontier_nonempty_of_compact (hn : 1 ≤ n) (K : ConvexBody E) :
    (frontier (K : Set E)).Nonempty := by
  obtain ⟨z₀, hz₀⟩ := exists_notMem_of_compact hn K
  by_contra hfr; rw [Set.not_nonempty_iff_eq_empty] at hfr
  rcases isClopen_iff.mp (isClopen_iff_frontier_eq_empty.mpr hfr) with hemp | huniv
  · exact K.nonempty.ne_empty hemp
  · exact hz₀ (huniv ▸ mem_univ z₀)

/-- Every convex body `K ⊆ ℝⁿ` (`1 ≤ n`) with nonempty interior has `0 < inradius K` and admits an
inscribed closed ball `Metric.closedBall o (inradius K) ⊆ K`. -/
theorem exists_inscribed_ball (hn : 1 ≤ n) {K : ConvexBody E}
    (hK_int : (interior (K : Set E)).Nonempty) :
    0 < inradius K ∧ ∃ o ∈ K, Metric.closedBall o (inradius K) ⊆ (K : Set E) := by
  obtain ⟨x₀, hx₀⟩ := hK_int
  obtain ⟨r₀, hr₀, hball₀⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  have hr_pos : 0 < inradius K := by
    rw [inradius_def]
    exact lt_of_lt_of_le hr₀
      (SpaceForm.le_inradius_of_closedBall_subset hr₀.le hball₀ (bddAbove_inradius_set hn K))
  refine ⟨hr_pos, ?_⟩
  rw [inradius_def]
  exact SpaceForm.exists_inscribed_ball K.isCompact K.nonempty
    (fun o ↦ closure_ball o (inradius_def K ▸ hr_pos).ne')

/-- For `2 ≤ n` and `0 < lam`, every $\lambda$-convex body satisfies
`0 < inradius K ∧ inradius K ≤ 1 / lam`. -/
theorem inradius_pos_and_le_one_div (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam) {K : ConvexBody E}
    (hK : IsLambdaConvexBody lam K) : 0 < inradius K ∧ inradius K ≤ 1 / lam := by
  obtain ⟨hr_pos, _, _, hball⟩ := exists_inscribed_ball (by omega) hK.1
  obtain ⟨p, hp⟩ := frontier_nonempty_of_compact (by omega) K
  obtain ⟨_, _, hKz⟩ := hK.isGloballyLambdaConvex hn hlam p hp
  exact ⟨hr_pos, radius_le_of_closedBall_subset_closedBall (by omega) hr_pos.le (hball.trans hKz)⟩

/-- Every $\lambda$-convex body in $\mathbb{R}^n$ (`2 ≤ n`, `0 < lam`) admits a **unique**
inscribed closed ball of radius `inradius K`. -/
theorem existsUnique_inscribed_ball_of_isLambdaConvexBody (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {K : ConvexBody E} (hK : IsLambdaConvexBody lam K) :
    ∃! o : E, Metric.closedBall o (inradius K) ⊆ (K : Set E) := by
  obtain ⟨hr_pos, o₀, _, hball₀⟩ := exists_inscribed_ball (by omega) hK.1
  refine ⟨o₀, hball₀, fun o₁ hball₁ ↦ ?_⟩
  let m : E := (1 / 2 : ℝ) • (o₀ + o₁); let d : E := (1 / 2 : ℝ) • (o₁ - o₀)
  have hball_m : Metric.closedBall m (inradius K) ⊆ (K : Set E) := fun x hx ↦ by
    have hxm : ‖x - m‖ ≤ inradius K := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    have hx0 := hball₀ (by rw [Metric.mem_closedBall, dist_eq_norm,
      show x - d - o₀ = x - m by simp only [m, d]; module]; exact hxm)
    have hx1 := hball₁ (by rw [Metric.mem_closedBall, dist_eq_norm,
      show x + d - o₁ = x - m by simp only [m, d]; module]; exact hxm)
    exact (show (1 / 2 : ℝ) • (x - d) + (1 / 2 : ℝ) • (x + d) = x by module) ▸
      K.convex hx0 hx1 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨Q, hQ_fr, ⟨q, hqQ⟩, _, _⟩ :=
    SpaceForm.exists_finset_touching_euclidean (by omega) K.isCompact hr_pos hball_m
      (inradius_def K)
  let p : E := m + inradius K • q.1
  have hpm : ‖p - m‖ = inradius K := by
    rw [show p - m = inradius K • q.1 by simp [p], norm_smul, Real.norm_of_nonneg hr_pos.le,
      norm_eq_of_mem_sphere q, mul_one]
  obtain ⟨z, hpz, hKz⟩ := hK.isGloballyLambdaConvex hn hlam p (hQ_fr q hqQ)
  have hnorm_p : ‖p - z‖ = 1 / lam := by simpa [Metric.mem_sphere, dist_eq_norm] using hpz
  have hnorm0 : ‖(p - z) - d‖ ≤ 1 / lam := by
    have h := hKz (hball₀ (by rw [Metric.mem_closedBall, dist_eq_norm,
      show p - d - o₀ = p - m by simp only [m, d]; module, hpm]))
    rwa [Metric.mem_closedBall, dist_eq_norm, show p - d - z = (p - z) - d by abel] at h
  have hnorm1 : ‖(p - z) + d‖ ≤ 1 / lam := by
    have h := hKz (hball₁ (by rw [Metric.mem_closedBall, dist_eq_norm,
      show p + d - o₁ = p - m by simp only [m, d]; module, hpm]))
    rwa [Metric.mem_closedBall, dist_eq_norm, show p + d - z = (p - z) + d by abel] at h
  have hpara := parallelogram_sq (p - z) d
  have hd_eq : d = 0 := norm_eq_zero.mp (by
    have hR : 0 < 1 / lam := one_div_pos.mpr hlam
    nlinarith [norm_nonneg ((p - z) + d), norm_nonneg ((p - z) - d), norm_nonneg d, sq_nonneg ‖d‖])
  exact sub_eq_zero.mp (by simpa [d, smul_smul] using congrArg ((2 : ℝ) • ·) hd_eq)

/-- The closed ball around the Bruhat–Tits circumcenter of radius `circumradius K` contains `K`. -/
theorem subset_closedBall_circumcenter (K : ConvexBody E) :
    (K : Set E) ⊆
      Metric.closedBall (Metric.circumcenter K.nonempty K.isCompact.isBounded) (circumradius K) :=
  fun _ ha ↦ Metric.mem_closedBall'.mpr
    (circumradius_def K ▸ Metric.dist_le_circumradius K.isCompact.isBounded ha _)
/-- If `K ⊆ Metric.closedBall z R`, then `circumradius K ≤ R`. -/
theorem circumradius_le_of_subset_closedBall {K : ConvexBody E} {z : E} {R : ℝ}
    (hsub : (K : Set E) ⊆ Metric.closedBall z R) : circumradius K ≤ R := by
  rw [circumradius_def]
  exact ((Metric.isCircumcenter_iff.mp
    (Metric.isCircumcenter_circumcenter K.nonempty K.isCompact.isBounded)) z).trans
    (Metric.circumradius_le K.nonempty fun _ ha ↦ Metric.mem_closedBall'.mp (hsub ha))
/-- `circumradius K` is the infimum of radii of closed balls containing `K`. -/
theorem circumradius_eq_sInf (K : ConvexBody E) :
    circumradius K = sInf {R : ℝ | ∃ z : E, (K : Set E) ⊆ Metric.closedBall z R} := by
  let S : Set ℝ := {R : ℝ | ∃ z : E, (K : Set E) ⊆ Metric.closedBall z R}
  have hmem : circumradius K ∈ S :=
    ⟨Metric.circumcenter K.nonempty K.isCompact.isBounded, subset_closedBall_circumcenter K⟩
  have hlb : ∀ R ∈ S, circumradius K ≤ R := fun _ ⟨_, hz⟩ ↦ circumradius_le_of_subset_closedBall hz
  exact le_antisymm (le_csInf ⟨_, hmem⟩ hlb) (csInf_le ⟨_, hlb⟩ hmem)
/-- For every convex body `K ⊆ ℝⁿ`, `inradius K ≤ circumradius K`. -/
theorem inradius_le_circumradius (K : ConvexBody E) : inradius K ≤ circumradius K := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : inradius K = 0 := by
      rw [inradius_def, SpaceForm.inradius_def]
      refine Real.sSup_of_not_bddAbove fun ⟨M, hM⟩ ↦ ?_
      obtain ⟨x₀, hx₀⟩ := K.nonempty
      linarith [hM (show max M 0 + 1 ∈ _ from
        ⟨by positivity, x₀, fun y _ ↦ (Subsingleton.elim y x₀).symm ▸ hx₀⟩), le_max_left M 0]
    rw [this, circumradius_def]; exact Metric.circumradius_nonneg _ _
  · rw [inradius_def, SpaceForm.inradius_def]; obtain ⟨x₀, hx₀⟩ := K.nonempty
    exact csSup_le ⟨0, le_rfl, x₀, by simpa using hx₀⟩ fun _ ⟨hr0, _, hball⟩ ↦
      radius_le_of_closedBall_subset_closedBall hn hr0
        (hball.trans (subset_closedBall_circumcenter K))
/-- For `2 ≤ n` and `0 < lam`, every $\lambda$-convex body satisfies `circumradius K ≤ 1 / lam`. -/
theorem circumradius_le_one_div (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam) {K : ConvexBody E}
    (hK : IsLambdaConvexBody lam K) : circumradius K ≤ 1 / lam := by
  obtain ⟨p, hp⟩ := frontier_nonempty_of_compact (by omega) K
  obtain ⟨_, _, hKz⟩ := hK.isGloballyLambdaConvex hn hlam p hp
  exact circumradius_le_of_subset_closedBall hKz
/-- For `2 ≤ n` and `0 < lam`, `0 < circumradius K ∧ circumradius K ≤ 1 / lam`. -/
theorem circumradius_pos_and_le_one_div (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam) {K : ConvexBody E}
    (hK : IsLambdaConvexBody lam K) : 0 < circumradius K ∧ circumradius K ≤ 1 / lam :=
  ⟨lt_of_lt_of_le (inradius_pos_and_le_one_div hn hlam hK).1 (inradius_le_circumradius K),
    circumradius_le_one_div hn hlam hK⟩

/-- Boundary case `inradius K = 1 / lam`: `K` is a closed ball of radius `1 / lam` and hence a
$\lambda$-convex lens. -/
theorem eq_closedBall_of_inradius_eq_one_div (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {K : ConvexBody E} (hK : IsLambdaConvexBody lam K) (hinr : inradius K = 1 / lam) :
    (∃ o : E, (K : Set E) = Metric.closedBall o (1 / lam)) ∧ IsLambdaLens lam K := by
  set R : ℝ := 1 / lam; have hR : 0 < R := one_div_pos.mpr hlam
  obtain ⟨_, o, _, hball⟩ := exists_inscribed_ball (by omega) hK.1; rw [hinr] at hball
  obtain ⟨p, hp⟩ := frontier_nonempty_of_compact (by omega) K
  obtain ⟨z, _, hKz⟩ := hK.isGloballyLambdaConvex hn hlam p hp
  have hzo : z = o := by
    by_contra hne; have hpos : 0 < ‖z - o‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    let w := o - (R / ‖z - o‖) • (z - o)
    have hwz : dist w z ≤ R := hKz (hball (by
      rw [Metric.mem_closedBall, dist_eq_norm, show w - o = -((R / ‖z - o‖) • (z - o)) by simp [w],
        norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hpos.ne']))
    rw [dist_eq_norm, show w - z = -((1 + R / ‖z - o‖) • (z - o)) by simp only [w]; module,
      norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul,
      div_mul_cancel₀ _ hpos.ne'] at hwz; linarith
  have hEq : (K : Set E) = Metric.closedBall o R := Subset.antisymm (hzo ▸ hKz) hball
  exact ⟨⟨o, hEq⟩, ⟨hK, o, o, by rw [hEq, inter_self]⟩⟩

/-- Boundary case `circumradius K = 1 / lam`: `K` is the closed ball of radius `1 / lam` around
its circumcenter and hence a $\lambda$-convex spindle. -/
theorem eq_closedBall_of_circumradius_eq_one_div (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {K : ConvexBody E} (hK : IsLambdaConvexBody lam K) (hcirc : circumradius K = 1 / lam) :
    (K : Set E) =
        Metric.closedBall (Metric.circumcenter K.nonempty K.isCompact.isBounded) (1 / lam) ∧
      IsLambdaSpindle lam K := by
  set R : ℝ := 1 / lam; have hR : 0 < R := one_div_pos.mpr hlam
  let c : E := Metric.circumcenter K.nonempty K.isCompact.isBounded
  have hEq : (K : Set E) = Metric.closedBall c R := by
    refine Subset.antisymm (hcirc ▸ subset_closedBall_circumcenter K) ?_
    rw [hK.eq_sInter_closedBalls hn hlam]; intro x hx B ⟨z, hB, hKB⟩; subst hB
    have hrz : Metric.circumradius (K : Set E) z ≤ R :=
      Metric.circumradius_le K.nonempty fun _ ha ↦ Metric.mem_closedBall'.mp (hKB ha)
    have hquad := Metric.circumradius_circumcenter_sq_add_dist_sq_le K.nonempty
      K.isCompact.isBounded z
    have hrc : Metric.circumradius (K : Set E) c = R := circumradius_def K ▸ hcirc
    have hzc : z = c := dist_eq_zero.mp (by
      have hnn := Metric.circumradius_nonneg (K : Set E) z
      nlinarith [sq_nonneg (dist z c), dist_nonneg (x := z) (y := c)])
    exact hzc ▸ hx
  let e : E := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he : ‖e‖ = 1 := norm_single_zero (by omega)
  have hRe : ‖R • e‖ = R := by rw [norm_smul, Real.norm_of_nonneg hR.le, he, mul_one]
  refine ⟨hEq, hK, c + R • e, c - R • e, ?_, ?_⟩
  · have h2R : 2 / lam = 2 * R := by dsimp only [R]; ring
    rw [dist_eq_norm, show c + R • e - (c - R • e) = (2 * R) • e by module, norm_smul,
      Real.norm_of_nonneg (by positivity), he, mul_one, h2R]
  · rw [hEq]
    refine Subset.antisymm (fun x hx B ⟨z, hB, hpz, hqz⟩ ↦ ?_)
      (sInter_subset_of_mem ⟨c, rfl,
        by rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, hRe],
        by rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, hRe]⟩)
    subst hB; have hpara := parallelogram_sq (c - z) (R • e)
    rw [show (c - z) + R • e = c + R • e - z by abel,
      show (c - z) - R • e = c - R • e - z by abel, hRe] at hpara
    have hpz' : ‖c + R • e - z‖ ≤ R := by rwa [Metric.mem_closedBall, dist_eq_norm] at hpz
    have hqz' : ‖c - R • e - z‖ ≤ R := by rwa [Metric.mem_closedBall, dist_eq_norm] at hqz
    have hcz : c = z := sub_eq_zero.mp (norm_eq_zero.mp (by
      nlinarith [norm_nonneg (c + R • e - z), norm_nonneg (c - R • e - z),
        norm_nonneg (c - z), sq_nonneg ‖c - z‖]))
    exact hcz ▸ hx

/-- The inscribed ball `Metric.closedBall o r` is contained in `lensBody lam o e r`. -/
theorem closedBall_subset_lensBody {lam r : ℝ} (hlam : 0 < lam) (hr0 : 0 < r) (hr : r ≤ 1 / lam)
    (o : E) (e : S₁) : Metric.closedBall o r ⊆ (lensBody lam o e r hlam hr0 hr : Set E) := by
  rw [coe_lensBody]
  intro x hx; have hxo : ‖x - o‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  have hshift : ‖(1 / lam - r) • e.1‖ = 1 / lam - r := by
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hr), norm_eq_of_mem_sphere e, mul_one]
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm,
      show x - (o + (1 / lam - r) • e.1) = (x - o) - (1 / lam - r) • e.1 by abel]
    exact (norm_sub_le _ _).trans (by linarith)
  · rw [Metric.mem_closedBall, dist_eq_norm,
      show x - (o - (1 / lam - r) • e.1) = (x - o) + (1 / lam - r) • e.1 by abel]
    exact (norm_add_le _ _).trans (by linarith)
/-- The inradius of `lensBody lam o e r` equals `r` (`1 ≤ n`, `0 < lam`, `0 < r ≤ 1 / lam`). -/
theorem inradius_lensBody (hn : 1 ≤ n) {lam r : ℝ} (hlam : 0 < lam) (hr0 : 0 < r)
    (hr : r ≤ 1 / lam) (o : E) (e : S₁) : inradius (lensBody lam o e r hlam hr0 hr) = r := by
  set L := lensBody lam o e r hlam hr0 hr; set R : ℝ := 1 / lam
  have hsub0 := closedBall_subset_lensBody hlam hr0 hr o e
  rw [inradius_def]
  refine le_antisymm ?_
    (SpaceForm.le_inradius_of_closedBall_subset hr0.le hsub0 (bddAbove_inradius_set hn L))
  rw [SpaceForm.inradius_def]
  refine csSup_le ⟨r, hr0.le, o, hsub0⟩ fun s ⟨hs0, x, hxs⟩ ↦ ?_
  have hmem1 : ‖(x - o) + (s + (R - r)) • e.1‖ ≤ R := by
    have h0 : x + s • e.1 ∈ (L : Set E) := hxs (by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hs0, norm_eq_of_mem_sphere e, mul_one])
    rw [coe_lensBody] at h0; have h := h0.2
    rw [Metric.mem_closedBall, dist_eq_norm] at h
    rwa [show x + s • e.1 - (o - (R - r) • e.1) = (x - o) + (s + (R - r)) • e.1 by module] at h
  have hmem2 : ‖(x - o) - (s + (R - r)) • e.1‖ ≤ R := by
    have h0 : x - s • e.1 ∈ (L : Set E) := hxs (by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg,
        norm_smul, Real.norm_of_nonneg hs0, norm_eq_of_mem_sphere e, mul_one])
    rw [coe_lensBody] at h0; have h := h0.1
    rw [Metric.mem_closedBall, dist_eq_norm] at h
    rwa [show x - s • e.1 - (o + (R - r) • e.1) = (x - o) - (s + (R - r)) • e.1 by module] at h
  have hcs1 := real_inner_le_norm ((x - o) + (s + (R - r)) • e.1) e.1
  have hcs2 := real_inner_le_norm ((x - o) - (s + (R - r)) • e.1) (-e.1)
  rw [norm_eq_of_mem_sphere e, mul_one, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere e, one_pow, mul_one] at hcs1
  rw [norm_neg, norm_eq_of_mem_sphere e, mul_one, inner_neg_right, inner_sub_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere e, one_pow,
    mul_one] at hcs2; linarith
/-- Characterization of $\lambda$-convex lenses via `lensBody` (`1 ≤ n`, `0 < lam`). -/
theorem isLambdaLens_iff_exists_lensBody (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {L : ConvexBody E} : IsLambdaLens lam L ↔
      ∃ (o : E) (e : S₁) (r : ℝ) (hr0 : 0 < r) (hr : r ≤ 1 / lam),
        L = lensBody lam o e r hlam hr0 hr := by
  refine ⟨?_, fun ⟨o, e, r, hr0, hr, hEq⟩ ↦ hEq ▸ isLambdaLens_lensBody hlam hr0 hr o e⟩
  rintro ⟨hbody, z₁, z₂, hEq⟩; set R : ℝ := 1 / lam; have hR : 0 < R := one_div_pos.mpr hlam
  set o : E := (1 / 2 : ℝ) • (z₁ + z₂); set d : E := (1 / 2 : ℝ) • (z₁ - z₂)
  have hz₁ : z₁ = o + d := by simp only [o, d]; module
  have hz₂ : z₂ = o - d := by simp only [o, d]; module
  have hd_lt : ‖d‖ < R := by
    obtain ⟨x₀, hx₀⟩ := hbody.1
    rw [hEq, interior_inter, interior_closedBall z₁ hR.ne', interior_closedBall z₂ hR.ne'] at hx₀
    have htri := dist_triangle z₁ x₀ z₂
    rw [dist_comm z₁ x₀, dist_eq_norm, show z₁ - z₂ = (2 : ℝ) • d by simp only [d]; module,
      norm_smul, Real.norm_of_nonneg two_pos.le] at htri
    linarith [Metric.mem_ball.mp hx₀.1, Metric.mem_ball.mp hx₀.2]
  set r : ℝ := R - ‖d‖
  have hr0 : 0 < r := sub_pos.mpr hd_lt; have hr : r ≤ R := sub_le_self R (norm_nonneg d)
  by_cases hd0 : d = 0
  · refine ⟨o, ⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), by simp⟩, r, hr0, hr,
      SetLike.coe_injective ?_⟩
    have hRr : R - r = 0 := by simp [r, hd0]
    rw [hEq, coe_lensBody, hz₁, hz₂, hd0, hRr, zero_smul]
  · have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd0
    let e : S₁ := ⟨‖d‖⁻¹ • d, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le),
        inv_mul_cancel₀ hd_pos.ne']⟩
    refine ⟨o, e, r, hr0, hr, SetLike.coe_injective ?_⟩
    have hRr : (R - r) • e.1 = d := by
      change (R - (R - ‖d‖)) • (‖d‖⁻¹ • d) = d
      rw [sub_sub_cancel, smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul]
    rw [hEq, coe_lensBody, hz₁, hz₂, hRr]
/-- Canonical representation of a $\lambda$-convex lens using its own inradius. -/
theorem exists_lensBody_of_isLambdaLens (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {L : ConvexBody E} (hL : IsLambdaLens lam L) :
    ∃ (hr0 : 0 < inradius L) (hr : inradius L ≤ 1 / lam) (o : E) (e : S₁),
      L = lensBody lam o e (inradius L) hlam hr0 hr := by
  obtain ⟨o, e, r, hr0, hr, hEq⟩ := (isLambdaLens_iff_exists_lensBody hn hlam).mp hL
  have hinr : inradius L = r := hEq ▸ inradius_lensBody hn hlam hr0 hr o e
  exact ⟨hinr ▸ hr0, hinr ▸ hr, o, e, by subst hinr; exact hEq⟩

/-! ### Section 6: Strict Monotonicity of Intrinsic Volumes -/

private lemma exists_separated_closedBall_of_ssubset {K L : ConvexBody E}
    (hL_int : (interior (L : Set E)).Nonempty) (hKL : K ≤ L) (hne : K ≠ L) :
    ∃ (p : E) (ε : ℝ) (u : S₁) (α : ℝ), 0 < ε ∧ Metric.closedBall p ε ⊆ (L : Set E) ∧
      (∀ x ∈ K, ⟪x, u.1⟫ < α) ∧ (∀ z ∈ Metric.closedBall p ε, α < ⟪z, u.1⟫) := by
  obtain ⟨x₀, hx₀L, hx₀K⟩ : ∃ x₀ ∈ L, x₀ ∉ K := by
    by_contra hall; push Not at hall; exact hne (le_antisymm hKL hall)
  obtain ⟨f, α₀, hfK, hfx₀⟩ := geometric_hahn_banach_closed_point K.convex K.isClosed hx₀K
  let w : E := (InnerProductSpace.toDual ℝ E).symm f
  have hfw : ∀ y : E, f y = ⟪y, w⟫ := fun y ↦ by
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr fun hw0 ↦ by
    obtain ⟨a, ha⟩ := K.nonempty
    have h1 := hfK a ha; rw [hfw] at h1 hfx₀; simp [hw0] at h1 hfx₀; linarith
  let u : S₁ := ⟨‖w‖⁻¹ • w, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le),
      inv_mul_cancel₀ hw_pos.ne']⟩
  let α : ℝ := ‖w‖⁻¹ * α₀
  have huK : ∀ x ∈ K, ⟪x, u.1⟫ < α := fun x hx ↦ by
    change ⟪x, ‖w‖⁻¹ • w⟫ < ‖w‖⁻¹ * α₀
    rw [real_inner_smul_right, ← hfw]; exact mul_lt_mul_of_pos_left (hfK x hx) (inv_pos.mpr hw_pos)
  have hux₀ : α < ⟪x₀, u.1⟫ := by
    change ‖w‖⁻¹ * α₀ < ⟪x₀, ‖w‖⁻¹ • w⟫
    rw [real_inner_smul_right, ← hfw]; exact mul_lt_mul_of_pos_left hfx₀ (inv_pos.mpr hw_pos)
  obtain ⟨y₀, hy₀⟩ := hL_int
  obtain ⟨δ, hδ, hball_y₀⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hy₀)
  set g : ℝ := ⟪x₀, u.1⟫ - α; have hg : 0 < g := sub_pos.mpr hux₀
  set M : ℝ := |⟪y₀ - x₀, u.1⟫| + 1; have hM : 0 < M := by positivity
  set s : ℝ := min (1 / 2) (g / (2 * M))
  have hs_pos : 0 < s := lt_min (by norm_num) (div_pos hg (by positivity))
  have hs_lt1 : s < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let p : E := s • y₀ + (1 - s) • x₀
  have hpu : α < ⟪p, u.1⟫ := by
    rw [show p = x₀ + s • (y₀ - x₀) by simp only [p]; module, inner_add_left, real_inner_smul_left]
    have h1 : s * M ≤ g / 2 := (mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le).trans_eq
      (by field_simp [hM.ne'])
    have h2 : s * |⟪y₀ - x₀, u.1⟫| ≤ g / 2 :=
      (mul_le_mul_of_nonneg_left (by dsimp only [M]; linarith) hs_pos.le).trans h1
    linarith [mul_le_mul_of_nonneg_left (neg_abs_le ⟪y₀ - x₀, u.1⟫) hs_pos.le]
  have hball_p : Metric.closedBall p (s * δ) ⊆ (L : Set E) := fun z hz ↦ by
    let y : E := y₀ + s⁻¹ • (z - p)
    have hyL : y ∈ L := hball_y₀ (by
      rw [Metric.mem_closedBall, dist_eq_norm, show y - y₀ = s⁻¹ • (z - p) by simp [y], norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), ← dist_eq_norm]
      exact (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hz)
        (inv_nonneg.mpr hs_pos.le)).trans_eq (inv_mul_cancel_left₀ hs_pos.ne' δ))
    exact (show s • y + (1 - s) • x₀ = z by
      simp only [y, p, smul_add, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]; abel) ▸
      L.convex hyL hx₀L hs_pos.le (by linarith) (by ring)
  set ε : ℝ := min (s * δ) ((⟪p, u.1⟫ - α) / 2)
  have hε : 0 < ε := lt_min (mul_pos hs_pos hδ) (half_pos (sub_pos.mpr hpu))
  refine ⟨p, ε, u, α, hε, (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hball_p,
    huK, fun z hz ↦ ?_⟩
  have hzp : ⟪p - z, u.1⟫ ≤ ε := by
    have hcs := real_inner_le_norm (p - z) u.1
    rw [norm_eq_of_mem_sphere u, mul_one, ← dist_eq_norm, dist_comm] at hcs
    exact hcs.trans (Metric.mem_closedBall.mp hz)
  rw [inner_sub_left] at hzp; linarith [min_le_right (s * δ) ((⟪p, u.1⟫ - α) / 2)]

private lemma volume_real_lt_of_disjoint_closedBall {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    {A B : Set W} {p : W} {ε : ℝ} (hε : 0 < ε) (hAc : IsCompact A) (hBc : IsCompact B)
    (hAB : A ⊆ B) (hball : Metric.closedBall p ε ⊆ B) (hdisj : Disjoint A (Metric.closedBall p ε)) :
    (volume : Measure W).real A < (volume : Measure W).real B := by
  have hle := measureReal_mono (μ := (volume : Measure W)) (Set.union_subset hAB hball)
    hBc.measure_lt_top.ne
  rw [measureReal_union hdisj Metric.isClosed_closedBall.measurableSet hAc.measure_lt_top.ne
    (isCompact_closedBall p ε).measure_lt_top.ne] at hle
  have hpos : 0 < (volume : Measure W).real (Metric.closedBall p ε) :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos volume p hε).ne'
      (isCompact_closedBall p ε).measure_lt_top.ne
  linarith

/-- **Strict monotonicity of intrinsic volumes**: for `2 ≤ n`, `1 ≤ j ≤ n`, and convex bodies
`K ≤ L` with `K ≠ L` and `(interior (L : Set _)).Nonempty`,
`K.intrinsicVolume j < L.intrinsicVolume j`. -/
theorem intrinsicVolume_strictMono_of_ssubset (hn : 2 ≤ n) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n)
    {K L : ConvexBody E} (hL_int : (interior (L : Set E)).Nonempty) (hKL : K ≤ L) (hne : K ≠ L) :
    K.intrinsicVolume j < L.intrinsicVolume j := by
  obtain ⟨p, ε, u, α, hε, hballL, huK, huB⟩ :=
    exists_separated_closedBall_of_ssubset hL_int hKL hne
  by_cases hjeq : j = n
  · rw [hjeq, ConvexBody.intrinsicVolume_self (by omega),
      ConvexBody.intrinsicVolume_self (by omega)]
    exact volume_real_lt_of_disjoint_closedBall hε K.isCompact L.isCompact hKL hballL
      (Set.disjoint_left.mpr fun z hzK hzB ↦ by linarith [huK z hzK, huB z hzB])
  · have hjn1 : j ≤ n - 1 := by omega
    rw [ConvexBody.intrinsicVolume_def, ConvexBody.intrinsicVolume_def,
      ConvexBody.kubota_formula hn j hj1 hjn1 K, ConvexBody.kubota_formula hn j hj1 hjn1 L]
    have hcoeff : 0 < ((Nat.choose n j : ℝ) / ConvexBody.unitBallVol (n - j)) *
        (ConvexBody.unitBallVol n / ConvexBody.unitBallVol j) :=
      mul_pos (div_pos (Nat.cast_pos.mpr (Nat.choose_pos hjn)) (ConvexBody.unitBallVol_pos _))
        (div_pos (ConvexBody.unitBallVol_pos n) (ConvexBody.unitBallVol_pos j))
    rw [← mul_assoc, ← mul_assoc]; refine mul_lt_mul_of_pos_left ?_ hcoeff
    let ν := MeasureTheory.grassmannianMeasure n j hjn
    let Q := MeasureTheory.orthOfSphereVec (by omega : 1 ≤ n) u
    let P₀ := MeasureTheory.orthConjProj Q (MeasureTheory.stdCoordProj n j hjn)
    have hP₀u : P₀.1 u.1 = u.1 := by
      let e0 : E := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
      have hQe0 := MeasureTheory.orthToLinearIsometryEquiv_orthOfSphereVec (by omega : 1 ≤ n) u
      have hQinv : (MeasureTheory.orthToLinearIsometryEquiv Q).symm u.1 = e0 :=
        (MeasureTheory.orthToLinearIsometryEquiv Q).injective
          (by rw [LinearIsometryEquiv.apply_symm_apply]; exact hQe0.symm)
      have hstd : (MeasureTheory.stdCoordProj n j hjn).1 e0 = e0 :=
        WithLp.ofLp_injective 2 <| funext fun i ↦ by
          rw [MeasureTheory.stdCoordProj_apply_ofLp]
          by_cases hi : i.val = 0
          · simp [show i.val < j by omega]
          · simp [e0, show i ≠ ⟨0, by omega⟩ from fun h ↦ hi (congrArg Fin.val h)]
      change MeasureTheory.orthToLinearIsometryEquiv Q
        ((MeasureTheory.stdCoordProj n j hjn).1
          ((MeasureTheory.orthToLinearIsometryEquiv Q).symm u.1)) = u.1
      rw [hQinv, hstd]; exact hQe0
    have hproj_lt : K.projVol P₀ < L.projVol P₀ := by
      rw [ConvexBody.projVol_def, ConvexBody.projVol_def]
      let W := LinearMap.range P₀.1.toLinearMap
      have hPstar : P₀.1 = W.starProjection :=
        (MeasureTheory.starProjection_range_eq_self_of_mem_projectionGrassmannian P₀.2).symm
      have hPz_eq (y : W) : P₀.1 (p + (y.1 - P₀.1 p)) = y.1 := by
        have hPy : P₀.1 y.1 = y.1 := by
          rw [hPstar]; exact Submodule.starProjection_eq_self_iff.mpr y.2
        have hP2 : P₀.1 (P₀.1 p) = P₀.1 p := congr($(P₀.2.2.1.eq) p)
        simp only [map_add, map_sub, hPy, hP2]; abel
      have hproj_cpt (M : ConvexBody E) :
          IsCompact (Subtype.val ⁻¹' (P₀.1 '' (M : Set E)) : Set W) := by
        have heq : (Subtype.val ⁻¹' (P₀.1 '' (M : Set E)) : Set W) =
            (fun x : E ↦ (⟨P₀.1 x, ⟨x, rfl⟩⟩ : W)) '' (M : Set E) := by
          ext y; exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, Subtype.ext hxy⟩,
            fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, congrArg Subtype.val hxy⟩⟩
        rw [heq]; exact M.isCompact.image (P₀.1.continuous.subtype_mk _)
      let pW : W := ⟨P₀.1 p, ⟨p, rfl⟩⟩
      have hmemB {y : W} (hy : y ∈ Metric.closedBall pW ε) :
          p + (y.1 - P₀.1 p) ∈ Metric.closedBall p ε := by
        rw [Metric.mem_closedBall, Subtype.dist_eq] at hy
        simpa [Metric.mem_closedBall, dist_eq_norm, pW] using hy
      refine volume_real_lt_of_disjoint_closedBall (p := pW) hε (hproj_cpt K) (hproj_cpt L)
        (fun _ ⟨x, hx, hxy⟩ ↦ ⟨x, hKL hx, hxy⟩)
        (fun y hy ↦ ⟨p + (y.1 - P₀.1 p), hballL (hmemB hy), hPz_eq y⟩)
        (Set.disjoint_left.mpr fun y ⟨x, hxK, hxy⟩ hyB ↦ ?_)
      have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp P₀.2.1
      have h1 : ⟪y.1, u.1⟫ < α := by
        rw [← hxy]; exact (hsym x u.1).trans_lt (by simpa [hP₀u] using huK x hxK)
      have h2 : α < ⟪y.1, u.1⟫ := by
        rw [← hPz_eq y]; exact (hsym _ u.1).symm ▸ (by simpa [hP₀u] using huB _ (hmemB hyB))
      linarith
    let _ : CompactSpace (MeasureTheory.projectionGrassmannian E j) :=
      isCompact_iff_compactSpace.mp MeasureTheory.isCompact_projectionGrassmannian
    have hintK := (ConvexBody.continuous_projVol_right (j := j) K).integrable_of_hasCompactSupport
      (μ := ν) (HasCompactSupport.of_compactSpace _)
    have hintL := (ConvexBody.continuous_projVol_right (j := j) L).integrable_of_hasCompactSupport
      (μ := ν) (HasCompactSupport.of_compactSpace _)
    let g : MeasureTheory.projectionGrassmannian E j → ℝ := fun P ↦ L.projVol P - K.projVol P
    set c : ℝ := g P₀ / 2; let U : Set (MeasureTheory.projectionGrassmannian E j) := {P | c < g P}
    have hU_open : IsOpen U := isOpen_lt continuous_const
      ((ConvexBody.continuous_projVol_right L).sub (ConvexBody.continuous_projVol_right K))
    let φ := fun R ↦ MeasureTheory.orthConjProj R (MeasureTheory.stdCoordProj n j hjn)
    have hνU_pos : 0 < ν U := by
      rw [show ν = (MeasureTheory.orthogonalHaarProbMeasure n).map φ from
        MeasureTheory.grassmannianMeasure_def n j hjn,
        Measure.map_apply (MeasureTheory.continuous_orthConjProj_left _).measurable
          hU_open.measurableSet]
      exact (hU_open.preimage (MeasureTheory.continuous_orthConjProj_left _)).measure_pos
        (MeasureTheory.orthogonalHaarProbMeasure n) ⟨Q, half_lt_self (sub_pos.mpr hproj_lt)⟩
    have h1 : c * ν.real U ≤ ∫ P in U, g P ∂ν := by
      calc c * ν.real U = ∫ _ in U, c ∂ν := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ P in U, g P ∂ν := setIntegral_mono_on (integrableOn_const (measure_ne_top ν U))
            (hintL.sub hintK).integrableOn hU_open.measurableSet fun _ hP ↦ hP.le
    have h2 : ∫ P in U, g P ∂ν ≤ ∫ P, g P ∂ν := setIntegral_le_integral (hintL.sub hintK)
      (Eventually.of_forall fun P ↦ sub_nonneg.mpr (ConvexBody.projVol_mono hKL P))
    have hsub : 0 < ∫ P, g P ∂ν :=
      (mul_pos (half_pos (sub_pos.mpr hproj_lt))
        (ENNReal.toReal_pos hνU_pos.ne' (measure_ne_top ν U))).trans_le (h1.trans h2)
    rw [show ∫ P, g P ∂ν = ∫ P, L.projVol P ∂ν - ∫ P, K.projVol P ∂ν from
      integral_sub hintL hintK] at hsub; linarith


end WithDim

/-! ### Section 7: Non-Vacuity Witness in $\mathbb{R}^2$ -/

section Witnesses

/-- Non-vacuity witness: in `ℝ²`, `lensBody 1 0 e (1 / 2)` is a $1$-convex lens, polytope, and
body of inradius `1 / 2` distinct from the unit disk. -/
theorem lensBody_finTwo_witness :
    let e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩
    let L := lensBody 1 0 e (1 / 2) zero_lt_one (by norm_num) (by norm_num)
    IsLambdaLens 1 L ∧ IsLambdaPolytope 1 L ∧ IsLambdaConvexBody 1 L ∧
      inradius L = 1 / 2 ∧ L ≠ ConvexBody.unitBall 2 := by
  intro e L; have hlens : IsLambdaLens 1 L :=
    isLambdaLens_lensBody zero_lt_one (by norm_num) (by norm_num) 0 e
  refine ⟨hlens, hlens.isLambdaPolytope, hlens.1,
    inradius_lensBody (by decide) zero_lt_one (by norm_num) (by norm_num) 0 e, fun hEq ↦ ?_⟩
  have hdist := (mem_lensBody.mp (hEq ▸ ConvexBody.mem_unitBall.mpr (norm_eq_of_mem_sphere e).le)).2
  rw [zero_sub, div_one, dist_eq_norm, sub_neg_eq_add,
    show e.1 + (1 - 1 / 2 : ℝ) • e.1 = (3 / 2 : ℝ) • e.1 by module,
    norm_smul, Real.norm_of_nonneg (by norm_num), norm_eq_of_mem_sphere e, mul_one] at hdist
  norm_num at hdist


end Witnesses
end Papers.arxiv_2511_11901
end
