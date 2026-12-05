module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Kupavskii, Janos Pach,
   "Non-dissective coverings by planks", arXiv:2511.20047, https://arxiv.org/abs/2511.20047.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20047.Defs

import PaperLib.Geometry.Convex.PlanarInradius
import PaperLib.Geometry.Sphere.CapVolume
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Section 2 Lower Bound for Non-Dissective Plank Coverings in $\mathbb{R}^3$ (`arXiv:2511.20047`)

This module formalizes Section 2 (`main.tex:123-181`, Figures 1 and 2) of Kupavskii–Pach
("Non-dissective coverings by planks", `arXiv:2511.20047`), proving unconditionally from standard
Lean axioms the lower bound $f(3, \varepsilon) \ge c\,\varepsilon^{-4/3}$ in Theorem 1:

* `Papers.«arxiv-2511.20047».exists_separated_oneDegree_cap_family`: explicit
  `M × M` planar square grid lifted to the `1°` spherical cap around `northPole3`, yielding
  `k ≥ c₀ * ε ^ (-4 / 3)` unit vectors with pairwise angular separation at least `10 * ε ^ (2 / 3)`.
* `Papers.«arxiv-2511.20047».lem1_no_disk_in_face`: Lemma 1 (`lem1`), showing that for every
  upper-supporting step `i` before the origin is covered, no horizontal slice
  `{x ∈ K̃_i | ⟪x, u_i⟫ = t}` in the plank band `[M_i - ε, M_i]` contains a 2D closed disk of
  radius `10 * ε ^ (1 / 3)`.
* `Papers.«arxiv-2511.20047».volume_real_upperPlankSlice_le`: Fubini slicing combined with
  `Convex.volume_real_le_six_mul_diam_of_isBounded_no_closedBall` bounds the volume cut at each
  upper-supporting step by `120 * ε ^ (4 / 3)`.
* `Papers.«arxiv-2511.20047».lowerBound_theorem1`: Theorem 1 lower bound
  `∃ c > 0, ∀ ε > 0, c * ε ^ (-4 / 3) ≤ (nonDissectiveCoverNum 3 ε : ℝ)`, combining the
  tightened supporting-plank sequence, vertical reflection symmetry `x ↦ -x`, and spherical cap
  volume accounting.
-/

public section

open Convex Convex.Plank MeasureTheory Metric Real Set
open scoped RealInnerProductSpace Pointwise

namespace Papers.arxiv_2511_20047

/-! ### 1. Separated `1°` Cap Family via Grid Lift -/

private noncomputable def mkP3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x, y, z]

@[simp] private lemma mkP3_zero (x y z : ℝ) : mkP3 x y z 0 = x := rfl
@[simp] private lemma mkP3_one (x y z : ℝ) : mkP3 x y z 1 = y := rfl
@[simp] private lemma mkP3_two (x y z : ℝ) : mkP3 x y z 2 = z := rfl

private lemma norm_sq_p3 (u : EuclideanSpace ℝ (Fin 3)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, add_assoc]

private lemma norm_mkP3_sq {x y z : ℝ} : ‖mkP3 x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [norm_sq_p3]; simp

private noncomputable def capGridSide (ε : ℝ) : ℕ :=
  Nat.floor ((2 * (1 / 400 : ℝ)) / (11 * ε ^ (2 / 3 : ℝ))) + 1

private noncomputable def capGridCoord (ε : ℝ) (i : ℕ) : ℝ :=
  -(1 / 400 : ℝ) + (i : ℝ) * (11 * ε ^ (2 / 3 : ℝ))

private noncomputable def capGridVec (ε : ℝ) (a b : Fin (capGridSide ε)) :
    EuclideanSpace ℝ (Fin 3) :=
  let x := capGridCoord ε a.1
  let y := capGridCoord ε b.1
  mkP3 x y (Real.sqrt (1 - x ^ 2 - y ^ 2))

private lemma abs_capGridCoord_le {ε : ℝ} (hε : 0 < ε) {i : ℕ} (hi : i < capGridSide ε) :
    |capGridCoord ε i| ≤ 1 / 400 := by
  have hs_pos : 0 < 11 * ε ^ (2 / 3 : ℝ) := mul_pos (by norm_num) (Real.rpow_pos_of_pos hε _)
  have hi_le : i ≤ Nat.floor ((2 * (1 / 400 : ℝ)) / (11 * ε ^ (2 / 3 : ℝ))) := by
    simpa [capGridSide] using Nat.lt_succ_iff.mp hi
  have hfl : (Nat.floor ((2 * (1 / 400 : ℝ)) / (11 * ε ^ (2 / 3 : ℝ))) : ℝ) ≤
      (2 * (1 / 400 : ℝ)) / (11 * ε ^ (2 / 3 : ℝ)) :=
    Nat.floor_le (div_nonneg (by norm_num) hs_pos.le)
  have hmul : (i : ℝ) * (11 * ε ^ (2 / 3 : ℝ)) ≤ 2 * (1 / 400 : ℝ) :=
    (le_div_iff₀ hs_pos).mp ((Nat.cast_le.mpr hi_le).trans hfl)
  have hnn : 0 ≤ (i : ℝ) * (11 * ε ^ (2 / 3 : ℝ)) := mul_nonneg (Nat.cast_nonneg i) hs_pos.le
  rw [capGridCoord, abs_le]; constructor <;> linarith

private lemma norm_capGridVec {ε : ℝ} (hε : 0 < ε) (a b : Fin (capGridSide ε)) :
    ‖capGridVec ε a b‖ = 1 := by
  have hx := abs_le.mp (abs_capGridCoord_le hε a.isLt)
  have hy := abs_le.mp (abs_capGridCoord_le hε b.isLt)
  have hsub : 0 ≤ 1 - capGridCoord ε a.1 ^ 2 - capGridCoord ε b.1 ^ 2 := by
    nlinarith [hx.1, hx.2, hy.1, hy.2]
  have hsq : ‖capGridVec ε a b‖ ^ 2 = 1 ^ 2 := by
    rw [capGridVec, norm_mkP3_sq, Real.sq_sqrt hsub]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private lemma angle_capGridVec_northPole3_le {ε : ℝ} (hε : 0 < ε) (a b : Fin (capGridSide ε)) :
    InnerProductGeometry.angle (capGridVec ε a b) northPole3 ≤ oneDegree := by
  let u := capGridVec ε a b
  have hu : ‖u‖ = 1 := norm_capGridVec hε a b
  have hx := abs_le.mp (abs_capGridCoord_le hε a.isLt)
  have hy := abs_le.mp (abs_capGridCoord_le hε b.isLt)
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by rw [← norm_sq_p3, hu, one_pow]
  have hz_nn : 0 ≤ u 2 := Real.sqrt_nonneg _
  have hz_le : u 2 ≤ 1 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  have hdiff_sq : ‖u - northPole3‖ ^ 2 = 2 * (1 - u 2) := by
    rw [norm_sub_sq_real, hu, norm_northPole3, inner_northPole3_right]; ring
  have hnorm_sq : ‖u - northPole3‖ ^ 2 ≤ (1 / 200 : ℝ) ^ 2 := by
    have hxy : u 0 ^ 2 + u 1 ^ 2 ≤ 2 * (1 / 400 : ℝ) ^ 2 := by
      change capGridCoord ε a.1 ^ 2 + capGridCoord ε b.1 ^ 2 ≤ _
      nlinarith [hx.1, hx.2, hy.1, hy.2]
    have h1z : 1 - u 2 ≤ u 0 ^ 2 + u 1 ^ 2 := by
      nlinarith [show 1 - u 2 ^ 2 = u 0 ^ 2 + u 1 ^ 2 by linarith]
    rw [hdiff_sq]; nlinarith
  have hnorm_le : ‖u - northPole3‖ ≤ 1 / 200 :=
    (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hnorm_sq
  have hang : InnerProductGeometry.angle u northPole3 ≤ 1 / 100 := by
    linarith [angle_le_two_mul_norm_sub hu norm_northPole3]
  have hpi : (1 / 100 : ℝ) ≤ oneDegree := by rw [oneDegree_def]; linarith [Real.pi_gt_three]
  exact hang.trans hpi

private lemma angle_capGridVec_le {ε : ℝ} (hε : 0 < ε) {a b a' b' : Fin (capGridSide ε)}
    (hne : (a, b) ≠ (a', b')) :
    10 * ε ^ (2 / 3 : ℝ) ≤
      InnerProductGeometry.angle (capGridVec ε a b) (capGridVec ε a' b') := by
  let u := capGridVec ε a b
  let v := capGridVec ε a' b'
  have hu : ‖u‖ = 1 := norm_capGridVec hε a b
  have hv : ‖v‖ = 1 := norm_capGridVec hε a' b'
  let s : ℝ := 11 * ε ^ (2 / 3 : ℝ)
  have hs_pos : 0 < s := mul_pos (by norm_num) (Real.rpow_pos_of_pos hε _)
  have hcoord (p q : Fin (capGridSide ε)) (hpq : p ≠ q) :
      s ≤ |capGridCoord ε p.1 - capGridCoord ε q.1| := by
    rw [show capGridCoord ε p.1 - capGridCoord ε q.1 = ((p.1 : ℝ) - (q.1 : ℝ)) * s by
      simp only [capGridCoord, s]; ring, abs_mul, abs_of_pos hs_pos]
    refine le_mul_of_one_le_left hs_pos.le ?_
    rcases lt_or_gt_of_ne (fun h ↦ hpq (Fin.ext h)) with hlt | hgt
    · have : (p.1 : ℝ) + 1 ≤ (q.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      exact le_trans (by linarith) (neg_le_abs _)
    · have : (q.1 : ℝ) + 1 ≤ (p.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      exact le_trans (by linarith) (le_abs_self _)
  have hnorm_sq : s ^ 2 ≤ ‖u - v‖ ^ 2 := by
    rw [norm_sq_p3]; simp only [PiLp.sub_apply]
    have hnn : 0 ≤ (u 2 - v 2) ^ 2 := sq_nonneg _
    by_cases ha : a = a'
    · have hb : b ≠ b' := fun h ↦ hne (Prod.ext ha h)
      have h1 : s ^ 2 ≤ (u 1 - v 1) ^ 2 := by
        rw [← sq_abs (u 1 - v 1)]; exact pow_le_pow_left₀ hs_pos.le (hcoord b b' hb) 2
      nlinarith [sq_nonneg (u 0 - v 0)]
    · have h0 : s ^ 2 ≤ (u 0 - v 0) ^ 2 := by
        rw [← sq_abs (u 0 - v 0)]; exact pow_le_pow_left₀ hs_pos.le (hcoord a a' ha) 2
      nlinarith [sq_nonneg (u 1 - v 1)]
  have hnorm_ge : s ≤ ‖u - v‖ := (sq_le_sq₀ hs_pos.le (norm_nonneg _)).mp hnorm_sq
  have h10 : 10 * ε ^ (2 / 3 : ℝ) ≤ s := by
    dsimp [s]; linarith [Real.rpow_pos_of_pos hε (2 / 3 : ℝ)]
  exact h10.trans (hnorm_ge.trans (InnerProductGeometry.norm_sub_le_angle hu hv))

/-- Separated `1°` spherical cap packing (`main.tex:125`): for every `0 < ε ≤ 1 / 10000`, there
exist `k ≥ c₀ * ε ^ (-4 / 3)` unit vectors in `EuclideanSpace ℝ (Fin 3)` within angle `oneDegree` of
`northPole3` and pairwise separated by angle at least `10 * ε ^ (2 / 3)`. -/
theorem exists_separated_oneDegree_cap_family :
    ∃ c₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 10000 →
      ∃ (k : ℕ) (u : Fin k → EuclideanSpace ℝ (Fin 3)),
        c₀ * ε ^ (-(4 / 3 : ℝ)) ≤ (k : ℝ) ∧
        (∀ i, ‖u i‖ = 1) ∧
        (∀ i, InnerProductGeometry.angle (u i) northPole3 ≤ oneDegree) ∧
        (∀ i j, i ≠ j → 10 * ε ^ (2 / 3 : ℝ) ≤ InnerProductGeometry.angle (u i) (u j)) := by
  refine ⟨1 / 4840000, by norm_num, fun ε hε _ ↦ ?_⟩
  let M := capGridSide ε
  let u : Fin (M * M) → EuclideanSpace ℝ (Fin 3) :=
    fun idx ↦ capGridVec ε (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  refine ⟨M * M, u, ?_, fun i ↦ norm_capGridVec hε _ _,
    fun i ↦ angle_capGridVec_northPole3_le hε _ _, fun i j hij ↦ ?_⟩
  · have hfl : (2 * (1 / 400 : ℝ)) / (11 * ε ^ (2 / 3 : ℝ)) < (M : ℝ) := by
      simpa [M, capGridSide] using
        Nat.lt_floor_add_one ((2 * (1 / 400 : ℝ)) / (11 * ε ^ (2 / 3 : ℝ)))
    have hside : (1 / 2200 : ℝ) * ε ^ (-(2 / 3 : ℝ)) ≤ (M : ℝ) := by
      rw [Real.rpow_neg hε.le]
      have hid : (1 / 2200 : ℝ) * (ε ^ (2 / 3 : ℝ))⁻¹ =
          (2 * (1 / 400 : ℝ)) / (11 * ε ^ (2 / 3 : ℝ)) := by ring
      linarith
    have hpow : (1 / 4840000 : ℝ) * ε ^ (-(4 / 3 : ℝ)) =
        ((1 / 2200 : ℝ) * ε ^ (-(2 / 3 : ℝ))) * ((1 / 2200 : ℝ) * ε ^ (-(2 / 3 : ℝ))) := by
      rw [show -(4 / 3 : ℝ) = -(2 / 3 : ℝ) + -(2 / 3 : ℝ) by norm_num, Real.rpow_add hε]; ring
    rw [hpow, Nat.cast_mul]
    exact mul_le_mul hside hside (by positivity) (Nat.cast_nonneg M)
  · exact angle_capGridVec_le hε (fun h ↦ hij (finProdFinEquiv.symm.injective h))

/-! ### 2. Orthonormal Plane Splitting and Lemma 1 (`lem1`) -/

private noncomputable def splitPlaneEquiv {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) := by
  have hrank : Module.finrank ℝ (ℝ ∙ u)ᗮ = 2 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ u)
    rw [finrank_span_singleton (norm_ne_zero_iff.mp (hu ▸ one_ne_zero)),
      finrank_euclideanSpace_fin] at hadd
    omega
  let b : OrthonormalBasis (Fin 2) ℝ (ℝ ∙ u)ᗮ :=
    (stdOrthonormalBasis ℝ (ℝ ∙ u)ᗮ).reindex (finCongr hrank)
  have horth_b (z : EuclideanSpace ℝ (Fin 2)) :
      ⟪(b.repr.symm z : EuclideanSpace ℝ (Fin 3)), u⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b.repr.symm z).2
  exact
    { toFun := fun p ↦ p.fst • u + (b.repr.symm p.snd : EuclideanSpace ℝ (Fin 3))
      invFun := fun x ↦ WithLp.toLp 2 (⟪x, u⟫, b.repr ((ℝ ∙ u)ᗮ.orthogonalProjectionOnto x))
      map_add' := fun p q ↦ by simp [add_smul, map_add]; abel
      map_smul' := fun r p ↦ by simp [smul_add, smul_smul, map_smul]
      left_inv := fun p ↦ by
        apply WithLp.ofLp_injective 2; ext
        · simp [inner_add_left, real_inner_smul_left, hu, horth_b]
        · have hpv : (ℝ ∙ u)ᗮ.orthogonalProjectionOnto (p.fst • u) = 0 := by
            apply Subtype.ext
            simp only [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_zero]
            refine (Submodule.starProjection_apply_eq_zero_iff (K := (ℝ ∙ u)ᗮ)).mpr ?_
            rw [Submodule.orthogonal_orthogonal]
            exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)
          have hpz : (ℝ ∙ u)ᗮ.orthogonalProjectionOnto
              (b.repr.symm p.snd : EuclideanSpace ℝ (Fin 3)) = b.repr.symm p.snd := by
            apply Subtype.ext; simp
          simp [map_add, hpv, hpz]
      right_inv := fun x ↦ by
        have h1 : (ℝ ∙ u).starProjection x = ⟪x, u⟫ • u := by
          rw [Submodule.starProjection_unit_singleton ℝ hu, real_inner_comm]
        change ⟪x, u⟫ • u + (b.repr.symm (b.repr ((ℝ ∙ u)ᗮ.orthogonalProjectionOnto x)) :
          EuclideanSpace ℝ (Fin 3)) = x
        rw [LinearIsometryEquiv.symm_apply_apply]
        change (⟪x, u⟫ • u) + (ℝ ∙ u)ᗮ.starProjection x = x
        rw [← h1]; exact Submodule.starProjection_add_starProjection_orthogonal x
      norm_map' := fun p ↦ by
        have horth : ⟪p.fst • u, (b.repr.symm p.snd : EuclideanSpace ℝ (Fin 3))⟫ = 0 := by
          rw [real_inner_smul_left, real_inner_comm, horth_b, mul_zero]
        have hcoe : ‖(b.repr.symm p.snd : EuclideanSpace ℝ (Fin 3))‖ = ‖p.snd‖ :=
          b.repr.symm.norm_map p.snd
        have hsq : ‖p.fst • u + (b.repr.symm p.snd : EuclideanSpace ℝ (Fin 3))‖ ^ 2 =
            ‖p‖ ^ 2 := by
          rw [norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, hu, mul_one,
            hcoe, WithLp.prod_norm_sq_eq_of_L2]
        exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg p))
          (le_of_sq_le_sq hsq.ge (norm_nonneg _)) }

private lemma inner_splitPlaneEquiv {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1)
    (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))) :
    ⟪splitPlaneEquiv hu p, u⟫ = p.fst :=
  congrArg (fun q ↦ (WithLp.ofLp q).1) ((splitPlaneEquiv hu).symm_apply_apply p)

private lemma exists_unit_ortho {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) :
    ∃ e₀ : EuclideanSpace ℝ (Fin 3), ‖e₀‖ = 1 ∧ ⟪e₀, n⟫ = 0 := by
  let p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
    WithLp.toLp 2 (0, EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  refine ⟨splitPlaneEquiv hn p, ?_, inner_splitPlaneEquiv hn p⟩
  rw [(splitPlaneEquiv hn).norm_map]
  have hsq : ‖p‖ ^ 2 = 1 ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; simp [p, PiLp.norm_single]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private lemma convex_cutBall {k : ℕ} (u : Fin k → EuclideanSpace ℝ (Fin 3))
    (isUp : Fin k → Bool) (thresh : Fin k → ℝ) :
    Convex ℝ (Metric.closedBall 0 1 ∩ ⋂ r : Fin k,
      if isUp r then {x | ⟪x, u r⟫ < thresh r} else {x | thresh r < ⟪x, u r⟫}) := by
  refine (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).inter (convex_iInter fun r ↦ ?_)
  have hlin : IsLinearMap ℝ (fun x : EuclideanSpace ℝ (Fin 3) ↦ ⟪x, u r⟫) :=
    { map_add := fun x y ↦ inner_add_left x y (u r)
      map_smul := fun c x ↦ real_inner_smul_left x (u r) c }
  cases isUp r <;> [exact convex_halfSpace_gt hlin _; exact convex_halfSpace_lt hlin _]

private lemma lem1_ray_endpoint_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10000)
    {k : ℕ} (u : Fin k → EuclideanSpace ℝ (Fin 3)) (hu : ∀ r, ‖u r‖ = 1)
    (isUp : Fin k → Bool) (thresh : Fin k → ℝ)
    (n : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1)
    (hsep : ∀ r, 10 * ε ^ (2 / 3 : ℝ) ≤ InnerProductGeometry.angle n (u r))
    (hpos_inner : ∀ r, 0 < ⟪n, u r⟫)
    {K : Set (EuclideanSpace ℝ (Fin 3))}
    (hK_eq : K = Metric.closedBall 0 1 ∩ ⋂ r : Fin k,
      if isUp r then {x | ⟪x, u r⟫ < thresh r} else {x | thresh r < ⟪x, u r⟫})
    {M t : ℝ} (hM_eq : M = sSup ((fun x ↦ ⟪x, n⟫) '' K)) (h0K : (0 : EuclideanSpace ℝ (Fin 3)) ∈ K)
    (ht : t ∈ Icc (M - ε) M) {w : EuclideanSpace ℝ (Fin 3)} (hwn : ⟪w, n⟫ = t)
    (hball : Metric.closedBall w (5 * ε ^ (1 / 3 : ℝ)) ∩ {x | ⟪x, n⟫ = t} ⊆ K) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ ε ∧ ‖w + s • n‖ = 1 ∧
      ‖(w + s • n) - n‖ ≤ (2 / 5 : ℝ) * ε ^ (2 / 3 : ℝ) := by
  let r₀ : ℝ := 5 * ε ^ (1 / 3 : ℝ)
  have hr₀_pos : 0 < r₀ := mul_pos (by norm_num) (Real.rpow_pos_of_pos hε0 _)
  have hwK : w ∈ K := hball ⟨Metric.mem_closedBall_self hr₀_pos.le, hwn⟩
  have hK_bdd_sup : BddAbove ((fun x ↦ ⟪x, n⟫) '' K) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨x, hxK, rfl⟩
    rw [hK_eq] at hxK
    have hx_norm : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hxK.1
    exact (real_inner_le_norm x n).trans (by nlinarith [norm_nonneg n])
  have hM_nonneg : 0 ≤ M := by
    rw [hM_eq]; exact le_csSup hK_bdd_sup ⟨0, h0K, inner_zero_left n⟩
  let S_ray : Set ℝ := {s : ℝ | 0 ≤ s ∧ w + s • n ∈ K}
  have hS_ne : S_ray.Nonempty := ⟨0, le_rfl, by simpa using hwK⟩
  have hS_ub : ∀ s ∈ S_ray, s ≤ ε := fun s ⟨_, hsK⟩ ↦ by
    have hleM : ⟪w + s • n, n⟫ ≤ M := by rw [hM_eq]; exact le_csSup hK_bdd_sup ⟨_, hsK, rfl⟩
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn, one_pow, mul_one,
      hwn] at hleM
    linarith [ht.1]
  have hS_bdd : BddAbove S_ray := ⟨ε, hS_ub⟩
  let s_star : ℝ := sSup S_ray
  have hs_nonneg : 0 ≤ s_star := le_csSup hS_bdd ⟨le_rfl, by simpa using hwK⟩
  have hs_le : s_star ≤ ε := csSup_le hS_ne hS_ub
  let w' : EuclideanSpace ℝ (Fin 3) := w + s_star • n
  have hw'_cl : w' ∈ closure K := by
    rcases eq_or_lt_of_le hs_nonneg with hs0 | hs_pos
    · dsimp [w']; rw [← hs0]; exact subset_closure (by simpa using hwK)
    · rw [Metric.mem_closure_iff]
      intro δ hδ
      have hlt : s_star - min (δ / 2) (s_star / 2) < s_star := by
        linarith [lt_min (by positivity : 0 < δ / 2) (by positivity : 0 < s_star / 2)]
      obtain ⟨s₁, hs₁_mem, hs₁_gt⟩ := exists_lt_of_lt_csSup hS_ne hlt
      refine ⟨w + s₁ • n, hs₁_mem.2, ?_⟩
      have hle_star : s₁ ≤ s_star := le_csSup hS_bdd hs₁_mem
      rw [dist_eq_norm, show w' - (w + s₁ • n) = (s_star - s₁) • n by
        dsimp [w']; rw [sub_smul]; abel, norm_smul, Real.norm_of_nonneg (by linarith), hn, mul_one]
      linarith [min_le_left (δ / 2) (s_star / 2)]
  have hw'_norm_le : ‖w'‖ ≤ 1 := by
    have hcl : closure K ⊆ Metric.closedBall 0 1 :=
      closure_minimal (by rw [hK_eq]; exact Set.inter_subset_left) isClosed_closedBall
    simpa [Metric.mem_closedBall, dist_zero_right] using hcl hw'_cl
  have hw'_half : ∀ r : Fin k,
      if isUp r then ⟪w', u r⟫ ≤ thresh r else thresh r ≤ ⟪w', u r⟫ := fun r ↦ by
    cases hr : isUp r
    · have hsub : K ⊆ {x | thresh r ≤ ⟪x, u r⟫} := fun x hx ↦ by
        rw [hK_eq] at hx
        have hxr := Set.mem_iInter.mp hx.2 r
        simp only [hr, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at hxr
        exact hxr.le
      have hcl : IsClosed {x : EuclideanSpace ℝ (Fin 3) | thresh r ≤ ⟪x, u r⟫} :=
        isClosed_le continuous_const (continuous_id.inner continuous_const)
      simpa [hr] using closure_minimal hsub hcl hw'_cl
    · have hsub : K ⊆ {x | ⟪x, u r⟫ ≤ thresh r} := fun x hx ↦ by
        rw [hK_eq] at hx
        have hxr := Set.mem_iInter.mp hx.2 r
        simp only [hr, ↓reduceIte, Set.mem_ofPred_eq] at hxr
        exact hxr.le
      have hcl : IsClosed {x : EuclideanSpace ℝ (Fin 3) | ⟪x, u r⟫ ≤ thresh r} :=
        isClosed_le (continuous_id.inner continuous_const) continuous_const
      simpa [hr] using closure_minimal hsub hcl hw'_cl
  have hnot_open : ¬ (‖w'‖ < 1 ∧ ∀ r : Fin k,
      if isUp r then ⟪w', u r⟫ < thresh r else thresh r < ⟪w', u r⟫) := by
    rintro ⟨hw'_lt, hw'_int⟩
    let U_open : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1 ∩ ⋂ r : Fin k,
      if isUp r then {x | ⟪x, u r⟫ < thresh r} else {x | thresh r < ⟪x, u r⟫}
    have hU_open : IsOpen U_open := isOpen_ball.inter (isOpen_iInter_of_finite fun r ↦ by
      cases isUp r
      · exact isOpen_lt continuous_const (continuous_id.inner continuous_const)
      · exact isOpen_lt (continuous_id.inner continuous_const) continuous_const)
    have hU_sub : U_open ⊆ K := by
      rw [hK_eq]; exact Set.inter_subset_inter_left _ Metric.ball_subset_closedBall
    have hw'_in_U : w' ∈ U_open :=
      ⟨by simpa [Metric.mem_ball, dist_zero_right] using hw'_lt, Set.mem_iInter.mpr fun r ↦ by
        have h := hw'_int r; cases hr : isUp r <;> simpa [hr] using h⟩
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp (hU_open.mem_nhds hw'_in_U)
    have hpert : w + (s_star + δ / 2) • n ∈ K := by
      refine hU_sub (hδ_ball ?_)
      rw [Metric.mem_ball, dist_eq_norm, show w + (s_star + δ / 2) • n - w' = (δ / 2) • n by
        dsimp [w']; rw [add_smul]; abel, norm_smul, Real.norm_of_nonneg (by positivity), hn,
        mul_one]
      linarith
    linarith [le_csSup hS_bdd ⟨by linarith, hpert⟩]
  have hex_normal : ∃ m : EuclideanSpace ℝ (Fin 3),
      ‖m‖ = 1 ∧ (∀ y ∈ K, ⟪y, m⟫ ≤ ⟪w', m⟫) ∧
        (m = w' ∨ (∃ r : Fin k, isUp r = true ∧ m = u r) ∨
          (∃ r : Fin k, isUp r = false ∧ m = -u r)) := by
    by_cases hw'_sph : ‖w'‖ = 1
    · refine ⟨w', hw'_sph, fun y hyK ↦ ?_, Or.inl rfl⟩
      rw [hK_eq] at hyK
      have hyn : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hyK.1
      calc ⟪y, w'⟫ ≤ ‖y‖ * ‖w'‖ := real_inner_le_norm y w'
        _ ≤ 1 * 1 := mul_le_mul hyn hw'_sph.le (norm_nonneg w') zero_le_one
        _ = ‖w'‖ ^ 2 := by rw [hw'_sph]; norm_num
        _ = ⟪w', w'⟫ := (real_inner_self_eq_norm_sq w').symm
    · have hw'_lt : ‖w'‖ < 1 := lt_of_le_of_ne hw'_norm_le hw'_sph
      have hex_r : ∃ r : Fin k, ¬ (if isUp r then ⟪w', u r⟫ < thresh r else thresh r < ⟪w', u r⟫) :=
        by_contra fun hnot ↦ hnot_open ⟨hw'_lt, by simpa using hnot⟩
      rcases hex_r with ⟨r, hr_not⟩
      cases hr : isUp r
      · have hge : thresh r ≤ ⟪w', u r⟫ := by simpa [hr] using hw'_half r
        have hnot_gt : ¬ thresh r < ⟪w', u r⟫ := by simpa [hr] using hr_not
        have heq : ⟪w', u r⟫ = thresh r := le_antisymm (not_lt.mp hnot_gt) hge
        refine ⟨-u r, by rw [norm_neg, hu r], fun y hyK ↦ ?_, Or.inr (Or.inr ⟨r, hr, rfl⟩)⟩
        rw [hK_eq] at hyK
        have hyr := Set.mem_iInter.mp hyK.2 r
        simp only [hr, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at hyr
        rw [inner_neg_right, inner_neg_right, heq]; linarith
      · have hle : ⟪w', u r⟫ ≤ thresh r := by simpa [hr] using hw'_half r
        have hnot_lt : ¬ ⟪w', u r⟫ < thresh r := by simpa [hr] using hr_not
        have heq : ⟪w', u r⟫ = thresh r := le_antisymm hle (not_lt.mp hnot_lt)
        refine ⟨u r, hu r, fun y hyK ↦ ?_, Or.inr (Or.inl ⟨r, hr, rfl⟩)⟩
        rw [hK_eq] at hyK
        have hyr := Set.mem_iInter.mp hyK.2 r
        simp only [hr, ↓reduceIte, Set.mem_ofPred_eq] at hyr
        rw [heq]; exact hyr.le
  rcases hex_normal with ⟨m, hm_norm, hm_max, hm_cases⟩
  let e : EuclideanSpace ℝ (Fin 3) := m - ⟪m, n⟫ • n
  have he_ortho : ⟪e, n⟫ = 0 := by
    dsimp [e]; rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn, one_pow,
      mul_one, sub_self]
  have he_sq : ⟪m, n⟫ ^ 2 + ‖e‖ ^ 2 = 1 := by
    have hm_eq : m = ⟪m, n⟫ • n + e := by dsimp [e]; abel
    have he_n : ⟪n, e⟫ = 0 := by rw [real_inner_comm]; exact he_ortho
    have horth : ⟪⟪m, n⟫ • n, e⟫ = 0 := by rw [real_inner_smul_left, he_n, mul_zero]
    have hnorm : ‖m‖ ^ 2 = ‖⟪m, n⟫ • n‖ ^ 2 + ‖e‖ ^ 2 := by
      conv_lhs => rw [hm_eq]
      rw [norm_add_sq_real, horth, mul_zero, add_zero]
    rw [hm_norm, one_pow, norm_smul, Real.norm_eq_abs, hn, mul_one, sq_abs] at hnorm
    exact hnorm.symm
  have hpert_ineq (he_pos : 0 < ‖e‖) : r₀ * ‖e‖ ≤ s_star * ⟪n, m⟫ := by
    let y : EuclideanSpace ℝ (Fin 3) := w + (r₀ / ‖e‖) • e
    have hyK : y ∈ K := hball ⟨by
      rw [Metric.mem_closedBall, dist_eq_norm, show y - w = (r₀ / ‖e‖) • e by dsimp [y]; abel,
        norm_smul, Real.norm_of_nonneg (div_nonneg hr₀_pos.le he_pos.le),
        div_mul_cancel₀ _ he_pos.ne'], by
      dsimp [y]; rw [inner_add_left, real_inner_smul_left, he_ortho, mul_zero, add_zero, hwn]⟩
    have hymax : ⟪y, m⟫ ≤ ⟪w', m⟫ := hm_max y hyK
    have hem : ⟪e, m⟫ = ‖e‖ ^ 2 := by
      conv_lhs => rhs; rw [show m = ⟪m, n⟫ • n + e by dsimp [e]; abel]
      rw [inner_add_right, real_inner_smul_right, he_ortho, mul_zero, zero_add,
        real_inner_self_eq_norm_sq]
    have hleft : ⟪y, m⟫ = ⟪w, m⟫ + r₀ * ‖e‖ := by
      dsimp [y]; rw [inner_add_left, real_inner_smul_left, hem]; field_simp [he_pos.ne']
    have hright : ⟪w', m⟫ = ⟪w, m⟫ + s_star * ⟪n, m⟫ := by
      dsimp [w']; rw [inner_add_left, real_inner_smul_left]
    linarith
  have hcontra (hle : ⟪m, n⟫ ≤ 0) (hne : e ≠ 0) : False := by
    have he_pos : 0 < ‖e‖ := norm_pos_iff.mpr hne
    have hpi := hpert_ineq he_pos
    rw [real_inner_comm] at hpi
    linarith [mul_nonpos_of_nonneg_of_nonpos hs_nonneg hle, mul_pos hr₀_pos he_pos]
  have hinner_pos : 0 < ⟪m, n⟫ := by
    rcases hm_cases with rfl | ⟨r, _, rfl⟩ | ⟨r, _, rfl⟩
    · by_contra hle; push Not at hle
      refine hcontra hle fun he0 ↦ ?_
      have hsq1 : ⟪w', n⟫ ^ 2 = 1 := by
        nlinarith [he_sq, show ‖e‖ = 0 by rw [he0, norm_zero]]
      have hw'_ge : -ε ≤ ⟪w', n⟫ := by
        dsimp [w']
        rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn, one_pow,
          mul_one, hwn]
        linarith [ht.1]
      rcases sq_eq_one_iff.mp hsq1 with h1 | h1 <;> linarith
    · rw [real_inner_comm]; exact hpos_inner r
    · have hneg : ⟪-u r, n⟫ < 0 := by
        rw [inner_neg_left, real_inner_comm]; linarith [hpos_inner r]
      exfalso
      refine hcontra hneg.le fun he0 ↦ ?_
      have hsq1 : ⟪-u r, n⟫ ^ 2 = 1 := by
        nlinarith [he_sq, show ‖e‖ = 0 by rw [he0, norm_zero]]
      have hval : ⟪-u r, n⟫ = -1 := (sq_eq_one_iff.mp hsq1).resolve_left (by linarith)
      have hu_eq : u r = n := neg_inj.mp (by rw [sub_eq_zero, hval, neg_one_smul] at he0; exact he0)
      have hang := hsep r
      rw [hu_eq, InnerProductGeometry.angle_self (norm_ne_zero_iff.mp (hn ▸ one_ne_zero))] at hang
      linarith [mul_pos (by norm_num : (0 : ℝ) < 10) (Real.rpow_pos_of_pos hε0 (2 / 3 : ℝ))]
  have he_le : ‖e‖ ≤ (1 / 5 : ℝ) * ε ^ (2 / 3 : ℝ) := by
    rcases eq_or_lt_of_le (norm_nonneg e) with he0 | he_pos
    · rw [← he0]; exact mul_nonneg (by norm_num) (Real.rpow_nonneg hε0.le _)
    · have hnm1 : ⟪n, m⟫ ≤ 1 :=
        (real_inner_le_norm n m).trans (by rw [hn, hm_norm, mul_one])
      have hr0_le_eps : r₀ * ‖e‖ ≤ ε :=
        (hpert_ineq he_pos).trans (by
          simpa using mul_le_mul hs_le hnm1 (by rw [real_inner_comm]; exact hinner_pos.le) hε0.le)
      have hsplit : ε = ε ^ (1 / 3 : ℝ) * ε ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_add hε0, show (1 / 3 : ℝ) + (2 / 3 : ℝ) = 1 by norm_num, Real.rpow_one]
      rw [hsplit] at hr0_le_eps
      have he13 : 0 < ε ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hε0 _
      have h5 : (5 : ℝ) * ‖e‖ ≤ ε ^ (2 / 3 : ℝ) := by
        nlinarith [show r₀ * ‖e‖ = ε ^ (1 / 3 : ℝ) * (5 * ‖e‖) by dsimp [r₀]; ring]
      linarith
  have hmn_le : ‖m - n‖ ≤ (2 / 5 : ℝ) * ε ^ (2 / 3 : ℝ) := by
    have hinner_eq := inner_eq_one_sub_norm_sub_sq_div_two hm_norm hn
    have hle_sq : ‖m - n‖ ^ 2 ≤ (2 * ‖e‖) ^ 2 := by
      have h1mn : 1 - ⟪m, n⟫ ≤ 1 - ⟪m, n⟫ ^ 2 := by nlinarith [hinner_pos]
      nlinarith
    have h2e := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg two_pos.le (norm_nonneg _))).mp hle_sq
    linarith
  rcases hm_cases with rfl | ⟨r, _, rfl⟩ | ⟨r, _, rfl⟩
  · exact ⟨s_star, hs_nonneg, hs_le, hm_norm, hmn_le⟩
  · exfalso
    have hang_le : InnerProductGeometry.angle n (u r) ≤ (4 / 5 : ℝ) * ε ^ (2 / 3 : ℝ) := by
      rw [InnerProductGeometry.angle_comm]
      linarith [angle_le_two_mul_norm_sub (hu r) hn]
    linarith [hsep r, Real.rpow_pos_of_pos hε0 (2 / 3 : ℝ)]
  · exfalso; rw [inner_neg_left, real_inner_comm] at hinner_pos; linarith [hpos_inner r]

/-- Lemma 1 (`lem1`, `main.tex:144-181`): if `K ⊆ closedBall 0 1` is an intersection of
`closedBall 0 1` with `k` open half-spaces bounded by unit vectors `u r` satisfying
`0 < ⟪n, u r⟫` and `10 * ε ^ (2 / 3 : ℝ) ≤ angle n (u r)`, and `0 ∈ K`, then for any
`t ∈ [M - ε, M]` (where `M = sSup ((fun x ↦ ⟪x, n⟫) '' K)`), the horizontal slice
`{x ∈ K | ⟪x, n⟫ = t}` contains no 2D closed disk of radius `10 * ε ^ (1 / 3 : ℝ)`. -/
theorem lem1_no_disk_in_face {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10000)
    {k : ℕ} (u : Fin k → EuclideanSpace ℝ (Fin 3)) (hu : ∀ r, ‖u r‖ = 1)
    (isUp : Fin k → Bool) (thresh : Fin k → ℝ)
    (n : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1)
    (hsep : ∀ r, 10 * ε ^ (2 / 3 : ℝ) ≤ InnerProductGeometry.angle n (u r))
    (hpos_inner : ∀ r, 0 < ⟪n, u r⟫) :
    let K : Set (EuclideanSpace ℝ (Fin 3)) :=
      Metric.closedBall 0 1 ∩ ⋂ r : Fin k,
        if isUp r then {x | ⟪x, u r⟫ < thresh r} else {x | thresh r < ⟪x, u r⟫}
    let M : ℝ := sSup ((fun x ↦ ⟪x, n⟫) '' K)
    (0 : EuclideanSpace ℝ (Fin 3)) ∈ K →
    ∀ t ∈ Icc (M - ε) M,
      ¬ ∃ v : EuclideanSpace ℝ (Fin 3), ⟪v, n⟫ = t ∧
        Metric.closedBall v (10 * ε ^ (1 / 3 : ℝ)) ∩ {x | ⟪x, n⟫ = t} ⊆ {x ∈ K | ⟪x, n⟫ = t} := by
  intro K M h0K t ht ⟨v, hvn, hD⟩
  let r₀ : ℝ := 5 * ε ^ (1 / 3 : ℝ)
  have hr₀_pos : 0 < r₀ := mul_pos (by norm_num) (Real.rpow_pos_of_pos hε0 _)
  obtain ⟨e₀, he₀_norm, he₀_ortho⟩ := exists_unit_ortho hn
  have hpt_inner (σ : ℝ) : ⟪v + σ • e₀, n⟫ = t := by
    rw [inner_add_left, real_inner_smul_left, he₀_ortho, mul_zero, add_zero, hvn]
  have hpt_ball (σ : ℝ) (hσ : |σ| = r₀) :
      Metric.closedBall (v + σ • e₀) r₀ ∩ {x | ⟪x, n⟫ = t} ⊆ K := fun x ⟨hx_ball, hxn⟩ ↦ by
    refine (hD ⟨?_, hxn⟩).1
    rw [Metric.mem_closedBall] at hx_ball ⊢
    have hdist : dist (v + σ • e₀) v = r₀ := by
      rw [dist_eq_norm, show v + σ • e₀ - v = σ • e₀ by abel, norm_smul, Real.norm_eq_abs, hσ,
        he₀_norm, mul_one]
    calc dist x v ≤ dist x (v + σ • e₀) + dist (v + σ • e₀) v := dist_triangle _ _ _
      _ ≤ r₀ + r₀ := add_le_add hx_ball hdist.le
      _ = 10 * ε ^ (1 / 3 : ℝ) := by dsimp [r₀]; ring
  obtain ⟨sP, _, _, _, hsP_bound⟩ := lem1_ray_endpoint_bound hε0 hε1 u hu isUp thresh n hn
    hsep hpos_inner rfl rfl h0K ht (hpt_inner r₀) (hpt_ball r₀ (abs_of_pos hr₀_pos))
  obtain ⟨sM, _, _, _, hsM_bound⟩ := lem1_ray_endpoint_bound hε0 hε1 u hu isUp thresh n hn
    hsep hpos_inner rfl rfl h0K ht (hpt_inner (-r₀))
    (hpt_ball (-r₀) (by rw [abs_neg]; exact abs_of_pos hr₀_pos))
  let wP' := v + r₀ • e₀ + sP • n
  let wM' := v + (-r₀) • e₀ + sM • n
  have htri : ‖wP' - wM'‖ ≤ (4 / 5 : ℝ) * ε ^ (2 / 3 : ℝ) := by
    calc ‖wP' - wM'‖ = ‖(wP' - n) - (wM' - n)‖ := by congr 1; abel
      _ ≤ ‖wP' - n‖ + ‖wM' - n‖ := norm_sub_le _ _
      _ ≤ (2 / 5 : ℝ) * ε ^ (2 / 3 : ℝ) + (2 / 5 : ℝ) * ε ^ (2 / 3 : ℝ) :=
          add_le_add hsP_bound hsM_bound
      _ = (4 / 5 : ℝ) * ε ^ (2 / 3 : ℝ) := by ring
  have hdiff_eq : wP' - wM' = (2 * r₀) • e₀ + (sP - sM) • n := by
    dsimp [wP', wM']; rw [neg_smul, sub_smul, two_mul, add_smul]; abel
  have horth : ⟪(2 * r₀) • e₀, (sP - sM) • n⟫ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, he₀_ortho, mul_zero, mul_zero]
  have hnorm_sq : ‖wP' - wM'‖ ^ 2 = (2 * r₀) ^ 2 + (sP - sM) ^ 2 := by
    rw [hdiff_eq, norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, norm_smul,
      Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, he₀_norm, hn, mul_one, mul_one,
      sq_abs]
  have hlower : 10 * ε ^ (1 / 3 : ℝ) ≤ ‖wP' - wM'‖ := by
    have hsq : (10 * ε ^ (1 / 3 : ℝ)) ^ 2 ≤ ‖wP' - wM'‖ ^ 2 := by
      rw [hnorm_sq, show 2 * r₀ = 10 * ε ^ (1 / 3 : ℝ) by dsimp [r₀]; ring]
      nlinarith [sq_nonneg (sP - sM)]
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq
  have he13_le_one : ε ^ (1 / 3 : ℝ) ≤ 1 := by
    have h1 := Real.rpow_le_rpow hε0.le (by linarith : ε ≤ 1) (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rwa [Real.one_rpow] at h1
  have he23_le : ε ^ (2 / 3 : ℝ) ≤ ε ^ (1 / 3 : ℝ) := by
    rw [show ε ^ (2 / 3 : ℝ) = ε ^ (1 / 3 : ℝ) * ε ^ (1 / 3 : ℝ) by
      rw [← Real.rpow_add hε0]; norm_num]
    nlinarith [Real.rpow_pos_of_pos hε0 (1 / 3 : ℝ)]
  linarith [Real.rpow_pos_of_pos hε0 (1 / 3 : ℝ)]

/-! ### 3. Fubini Slicing and Planar Area Bound (`main.tex:147`) -/

/-- Slice volume bound (`main.tex:147`): for any convex body `K` of the form in Lemma 1, the
volume of the upper plank band `{x ∈ K | M - ε ≤ ⟪x, n⟫ ∧ ⟪x, n⟫ ≤ M}` is at most
`120 * ε ^ (4 / 3 : ℝ)`. -/
theorem volume_real_upperPlankSlice_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10000)
    {k : ℕ} (u : Fin k → EuclideanSpace ℝ (Fin 3)) (hu : ∀ r, ‖u r‖ = 1)
    (isUp : Fin k → Bool) (thresh : Fin k → ℝ)
    (n : EuclideanSpace ℝ (Fin 3)) (hn : ‖n‖ = 1)
    (hsep : ∀ r, 10 * ε ^ (2 / 3 : ℝ) ≤ InnerProductGeometry.angle n (u r))
    (hpos_inner : ∀ r, 0 < ⟪n, u r⟫) :
    let K : Set (EuclideanSpace ℝ (Fin 3)) :=
      Metric.closedBall 0 1 ∩ ⋂ r : Fin k,
        if isUp r then {x | ⟪x, u r⟫ < thresh r} else {x | thresh r < ⟪x, u r⟫}
    let M : ℝ := sSup ((fun x ↦ ⟪x, n⟫) '' K)
    (0 : EuclideanSpace ℝ (Fin 3)) ∈ K →
    volume.real {x ∈ K | M - ε ≤ ⟪x, n⟫ ∧ ⟪x, n⟫ ≤ M} ≤ 120 * ε ^ (4 / 3 : ℝ) := by
  intro K M h0K
  let S : Set (EuclideanSpace ℝ (Fin 3)) := {x ∈ K | M - ε ≤ ⟪x, n⟫ ∧ ⟪x, n⟫ ≤ M}
  have hK_meas : MeasurableSet K := isClosed_closedBall.measurableSet.inter
    (MeasurableSet.iInter fun r ↦ by
      cases isUp r
      · exact (isOpen_lt continuous_const (continuous_id.inner continuous_const)).measurableSet
      · exact (isOpen_lt (continuous_id.inner continuous_const) continuous_const).measurableSet)
  have hS_meas : MeasurableSet S :=
    hK_meas.inter (isClosed_Icc.preimage (continuous_id.inner continuous_const)).measurableSet
  have hS_fin : volume S ≠ ⊤ :=
    ne_top_of_le_ne_top isBounded_closedBall.measure_lt_top.ne (measure_mono fun _ hx ↦ hx.1.1)
  have hK_conv : Convex ℝ K := convex_cutBall u isUp thresh
  let Φ := splitPlaneEquiv hn
  let e : ℝ × EuclideanSpace ℝ (Fin 2) ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
    (MeasurableEquiv.toLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))).trans
      Φ.toHomeomorph.toMeasurableEquiv
  have he_mp : MeasurePreserving e (volume.prod volume) volume :=
    Φ.measurePreserving.comp (WithLp.volume_preserving_toLp ℝ (EuclideanSpace ℝ (Fin 2)))
  have he_inner (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : ⟪e (t, y), n⟫ = t :=
    inner_splitPlaneEquiv hn (WithLp.toLp 2 (t, y))
  have hint_prod : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      S.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) (e p)) (volume.prod volume) := by
    change Integrable (S.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) ∘ e) (volume.prod volume)
    rw [he_mp.integrable_comp_emb e.measurableEmbedding, integrable_indicator_iff hS_meas]
    exact integrableOn_const hS_fin
  have hvol_eq : volume.real S = ∫ t : ℝ, ∫ y : EuclideanSpace ℝ (Fin 2),
      S.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) (e (t, y)) := by
    rw [(integral_indicator_one hS_meas).symm,
      ← he_mp.integral_comp' (g := S.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ)),
      MeasureTheory.integral_prod _ hint_prod]
  let g : ℝ → ℝ := fun t ↦ ∫ y : EuclideanSpace ℝ (Fin 2),
    S.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) (e (t, y))
  let bound : ℝ → ℝ := (Icc (M - ε) M).indicator (fun _ ↦ 120 * ε ^ (1 / 3 : ℝ))
  have hg_le : g ≤ bound := fun t ↦ by
    by_cases ht : t ∈ Icc (M - ε) M
    · rw [show bound t = 120 * ε ^ (1 / 3 : ℝ) from Set.indicator_of_mem ht _]
      let S_t : Set (EuclideanSpace ℝ (Fin 2)) := {y | e (t, y) ∈ K}
      have hslice_eq : (fun y : EuclideanSpace ℝ (Fin 2) ↦
            S.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) (e (t, y))) =
          S_t.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ) := by
        ext y
        by_cases hy : y ∈ S_t
        · have heS : e (t, y) ∈ S := ⟨hy, by rw [he_inner]; exact ht⟩
          rw [Set.indicator_of_mem heS, Set.indicator_of_mem hy]; rfl
        · rw [Set.indicator_of_notMem (fun (h : e (t, y) ∈ S) ↦ hy h.1),
            Set.indicator_of_notMem hy]
      have hSt_meas : MeasurableSet S_t :=
        hK_meas.preimage (e.measurable.comp (measurable_const.prodMk measurable_id))
      have hg_vol : g t = volume.real S_t := by
        dsimp [g]; rw [hslice_eq, integral_indicator_one hSt_meas]
      rw [hg_vol]
      rcases S_t.eq_empty_or_nonempty with h_emp | hSt_ne
      · rw [h_emp, measureReal_empty]; positivity
      · have hSt_sub : S_t ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
          intro y hy
          have hnorm1 : ‖e (t, y)‖ ≤ 1 := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hy.1
          have h1 : ‖e (t, y)‖ ^ 2 = ‖WithLp.toLp 2 (t, y)‖ ^ 2 := congrArg (· ^ 2) (Φ.norm_map _)
          rw [WithLp.prod_norm_sq_eq_of_L2] at h1
          change ‖e (t, y)‖ ^ 2 = ‖t‖ ^ 2 + ‖y‖ ^ 2 at h1
          simp only [Real.norm_eq_abs, sq_abs] at h1
          have hy_sq : ‖y‖ ^ 2 ≤ 1 ^ 2 := by nlinarith [norm_nonneg (e (t, y)), sq_nonneg t]
          simpa [Metric.mem_closedBall, dist_zero_right] using
            (sq_le_sq₀ (norm_nonneg y) zero_le_one).mp hy_sq
        have hSt_bdd : Bornology.IsBounded S_t := isBounded_closedBall.subset hSt_sub
        have hdiam_le : Metric.diam S_t ≤ 2 := by
          have := (Metric.diam_mono hSt_sub isBounded_closedBall).trans
            (Metric.diam_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) zero_le_one)
          linarith
        have hSt_conv : Convex ℝ S_t := fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ by
          change e (t, a • y₁ + b • y₂) ∈ K
          have haff : e (t, a • y₁ + b • y₂) = a • e (t, y₁) + b • e (t, y₂) := by
            change Φ (WithLp.toLp 2 (t, a • y₁ + b • y₂)) =
              a • Φ (WithLp.toLp 2 (t, y₁)) + b • Φ (WithLp.toLp 2 (t, y₂))
            rw [← map_smul Φ, ← map_smul Φ, ← map_add Φ]
            congr 1; apply WithLp.ofLp_injective 2; ext
            · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Prod.fst_add, Prod.smul_fst,
                smul_eq_mul]
              change t = a * t + b * t
              linear_combination -t * hab
            · simp
          rw [haff]; exact hK_conv hy₁ hy₂ ha hb hab
        have hno_disk : ¬ ∃ c, Metric.closedBall c (10 * ε ^ (1 / 3 : ℝ)) ⊆ S_t := by
          rintro ⟨c, hc⟩
          refine lem1_no_disk_in_face hε0 hε1 u hu isUp thresh n hn hsep hpos_inner h0K t ht
            ⟨e (t, c), he_inner t c, fun x ⟨hx_ball, hxn⟩ ↦ ⟨?_, hxn⟩⟩
          let p := Φ.symm x
          have hp1 : p.fst = t := by
            rw [← inner_splitPlaneEquiv hn p]
            change ⟪Φ p, n⟫ = t
            rw [show Φ p = x from Φ.apply_symm_apply x, hxn]
          let y := p.snd
          have hy_eq : e (t, y) = x := by
            have hp_eq : WithLp.toLp 2 (t, y) = p := by
              apply WithLp.ofLp_injective 2; ext <;> simp [hp1, y]
            change Φ (WithLp.toLp 2 (t, y)) = x
            rw [hp_eq]; exact Φ.apply_symm_apply x
          have hy_dist : dist y c ≤ 10 * ε ^ (1 / 3 : ℝ) := by
            have hdist_eq : dist y c = dist (e (t, y)) (e (t, c)) := by
              rw [dist_eq_norm, dist_eq_norm]
              change ‖y - c‖ = ‖Φ (WithLp.toLp 2 (t, y)) - Φ (WithLp.toLp 2 (t, c))‖
              rw [← map_sub Φ, Φ.norm_map, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
                WithLp.prod_norm_sq_eq_of_L2]
              simp
            rw [hdist_eq, hy_eq]; exact Metric.mem_closedBall.mp hx_ball
          rw [← hy_eq]
          exact hc (Metric.mem_closedBall.mpr hy_dist)
        have hvol_le := Convex.volume_real_le_six_mul_diam_of_isBounded_no_closedBall
          hSt_ne hSt_bdd hSt_conv (mul_pos (by norm_num) (Real.rpow_pos_of_pos hε0 _)) hno_disk
        nlinarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) (Real.rpow_nonneg hε0.le (1 / 3 : ℝ))]
    · rw [show bound t = 0 from Set.indicator_of_notMem ht _]
      have hzero (y : EuclideanSpace ℝ (Fin 2)) :
          S.indicator (1 : EuclideanSpace ℝ (Fin 3) → ℝ) (e (t, y)) = 0 :=
        Set.indicator_of_notMem (fun (h : e (t, y) ∈ S) ↦ ht (by rw [← he_inner t y]; exact h.2)) _
      simp [g, hzero]
  have hbound_int : Integrable bound volume :=
    (integrableOn_const (C := 120 * ε ^ (1 / 3 : ℝ))
      (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hmono := MeasureTheory.integral_mono hint_prod.integral_prod_left hbound_int hg_le
  have hbound_eval : ∫ t, bound t = 120 * ε ^ (4 / 3 : ℝ) := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc, max_eq_left (by linarith : 0 ≤ M - (M - ε)),
      show M - (M - ε) = ε by ring, show ε * (120 * ε ^ (1 / 3 : ℝ)) =
        120 * (ε ^ (1 : ℝ) * ε ^ (1 / 3 : ℝ)) by rw [Real.rpow_one]; ring,
      ← Real.rpow_add hε0]
    norm_num
  rw [hvol_eq]; linarith

/-! ### 4. Tightened Supporting Sequence, Reflection Symmetry, and Theorem 1 Lower Bound -/

private noncomputable def tightSeq {f : ℕ} (Q : Fin f → Plank (EuclideanSpace ℝ (Fin 3)))
    (isUp : Fin f → Bool) : ℕ → Set (EuclideanSpace ℝ (Fin 3))
  | 0 => Metric.closedBall 0 1
  | m + 1 =>
    if hm : m < f then
      tightSeq Q isUp m \
        (if isUp ⟨m, hm⟩ then upperSupportPlank (tightSeq Q isUp m) (Q ⟨m, hm⟩)
          else lowerSupportPlank (tightSeq Q isUp m) (Q ⟨m, hm⟩)).closedSet
    else tightSeq Q isUp m

private lemma tightSeq_step {f : ℕ} (Q : Fin f → Plank (EuclideanSpace ℝ (Fin 3)))
    (isUp : Fin f → Bool) {m : ℕ} (hm : m < f) :
    tightSeq Q isUp (m + 1) =
      tightSeq Q isUp m \
        (if isUp ⟨m, hm⟩ then upperSupportPlank (tightSeq Q isUp m) (Q ⟨m, hm⟩)
          else lowerSupportPlank (tightSeq Q isUp m) (Q ⟨m, hm⟩)).closedSet := by
  change (if hm' : m < f then _ else _) = _
  split_ifs <;> rfl

private lemma tightSeq_subset_closedBall {f : ℕ}
    (Q : Fin f → Plank (EuclideanSpace ℝ (Fin 3))) (isUp : Fin f → Bool) (m : ℕ) :
    tightSeq Q isUp m ⊆ Metric.closedBall 0 1 := by
  induction m with
  | zero => exact Subset.rfl
  | succ m ih =>
    by_cases hm : m < f
    · rw [tightSeq_step Q isUp hm]; exact Set.sdiff_subset.trans ih
    · change (if hm' : m < f then _ else tightSeq Q isUp m) ⊆ _
      split_ifs; exact ih

private lemma tightSeq_eq_iInter {f : ℕ} {ε : ℝ}
    (Q : Fin f → Plank (EuclideanSpace ℝ (Fin 3))) (hw : ∀ i, (Q i).width = ε)
    (isUp : Fin f → Bool) (m : ℕ) (hm : m ≤ f) :
    tightSeq Q isUp m =
      Metric.closedBall 0 1 ∩ ⋂ r : Fin m,
        let idx : Fin f := ⟨r.1, lt_of_lt_of_le r.isLt hm⟩
        let u := (Q idx).unitNormal
        if isUp idx then
          {x | ⟪x, u⟫ < sSup ((fun y ↦ ⟪y, u⟫) '' tightSeq Q isUp r.1) - ε}
        else
          {x | sInf ((fun y ↦ ⟪y, u⟫) '' tightSeq Q isUp r.1) + ε < ⟪x, u⟫} := by
  induction m with
  | zero => simp [tightSeq]
  | succ m ih =>
    have hm' : m ≤ f := Nat.le_of_succ_le hm
    have hm_lt : m < f := hm
    have hb : Bornology.IsBounded (tightSeq Q isUp m) :=
      isBounded_closedBall.subset (tightSeq_subset_closedBall Q isUp m)
    have hdiff : tightSeq Q isUp (m + 1) = tightSeq Q isUp m ∩
        (if isUp ⟨m, hm_lt⟩ then
          {x | ⟪x, (Q ⟨m, hm_lt⟩).unitNormal⟫ <
            sSup ((fun y ↦ ⟪y, (Q ⟨m, hm_lt⟩).unitNormal⟫) '' tightSeq Q isUp m) - ε}
        else
          {x | sInf ((fun y ↦ ⟪y, (Q ⟨m, hm_lt⟩).unitNormal⟫) '' tightSeq Q isUp m) + ε <
            ⟪x, (Q ⟨m, hm_lt⟩).unitNormal⟫}) := by
      rw [tightSeq_step Q isUp hm_lt]
      cases hup : isUp ⟨m, hm_lt⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [diff_lowerSupportPlank_eq hb, hw]; rfl
      · simp only [↓reduceIte]; rw [diff_upperSupportPlank_eq hb, hw]; rfl
    rw [hdiff]
    nth_rw 1 [ih hm']
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter]
    constructor
    · rintro ⟨⟨hxB, hprev⟩, hlast⟩
      refine ⟨hxB, fun r ↦ ?_⟩
      by_cases hr : r.1 < m
      · exact hprev ⟨r.1, hr⟩
      · have hrm : r.1 = m := by omega
        simpa only [hrm] using hlast
    · rintro ⟨hxB, hall⟩
      exact ⟨⟨hxB, fun r ↦ hall ⟨r.1, Nat.lt_succ_of_lt r.isLt⟩⟩, hall ⟨m, Nat.lt_succ_self m⟩⟩

private lemma tightSeq_subset_origSeq {f : ℕ} {ε : ℝ}
    (Q : Fin f → Plank (EuclideanSpace ℝ (Fin 3))) (hw : ∀ i, (Q i).width = ε)
    (origSeq : ℕ → Set (EuclideanSpace ℝ (Fin 3))) (horig0 : origSeq 0 = Metric.closedBall 0 1)
    (isUp : Fin f → Bool)
    (hstep : ∀ i : Fin f,
      if isUp i then
        origSeq (i.1 + 1) = {x ∈ origSeq i.1 | ⟪x, (Q i).unitNormal⟫ < (Q i).shift - ε / 2}
      else
        origSeq (i.1 + 1) = {x ∈ origSeq i.1 | (Q i).shift + ε / 2 < ⟪x, (Q i).unitNormal⟫})
    (horig_sub : ∀ i : Fin f, ∀ x ∈ origSeq i.1,
      if isUp i then ⟪x, (Q i).unitNormal⟫ ≤ (Q i).shift + ε / 2
      else (Q i).shift - ε / 2 ≤ ⟪x, (Q i).unitNormal⟫)
    (m : ℕ) (hm : m ≤ f) :
    tightSeq Q isUp m ⊆ origSeq m := by
  induction m with
  | zero => rw [horig0]; exact Subset.rfl
  | succ m ih =>
    have hm_lt : m < f := hm
    have ihm := ih hm_lt.le
    rw [tightSeq_step Q isUp hm_lt]
    rcases (tightSeq Q isUp m).eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Set.empty_sdiff]; exact Set.empty_subset _
    · have hb : Bornology.IsBounded (tightSeq Q isUp m) :=
        isBounded_closedBall.subset (tightSeq_subset_closedBall Q isUp m)
      have hsi := hstep ⟨m, hm_lt⟩
      have hsub_i := horig_sub ⟨m, hm_lt⟩
      cases hup : isUp ⟨m, hm_lt⟩
      · simp only [hup, Bool.false_eq_true, ↓reduceIte] at hsi hsub_i ⊢
        rw [diff_lowerSupportPlank_eq hb, hw, hsi]
        have hinf : (Q ⟨m, hm_lt⟩).shift - ε / 2 ≤
            sInf ((fun y ↦ ⟪y, (Q ⟨m, hm_lt⟩).unitNormal⟫) '' tightSeq Q isUp m) :=
          le_csInf (hne.image _) fun _ ⟨y, hy, hy_eq⟩ ↦ hy_eq ▸ hsub_i y (ihm hy)
        exact fun x ⟨hx_t, hx_lt⟩ ↦ ⟨ihm hx_t, by linarith⟩
      · simp only [hup, ↓reduceIte] at hsi hsub_i ⊢
        rw [diff_upperSupportPlank_eq hb, hw, hsi]
        have hsup : sSup ((fun y ↦ ⟪y, (Q ⟨m, hm_lt⟩).unitNormal⟫) '' tightSeq Q isUp m) ≤
            (Q ⟨m, hm_lt⟩).shift + ε / 2 :=
          csSup_le (hne.image _) fun _ ⟨y, hy, hy_eq⟩ ↦ hy_eq ▸ hsub_i y (ihm hy)
        exact fun x ⟨hx_t, hx_lt⟩ ↦ ⟨ihm hx_t, by linarith⟩

private lemma tightSeq_neg_eq {f : ℕ} {ε : ℝ}
    (Q : Fin f → Plank (EuclideanSpace ℝ (Fin 3))) (hw : ∀ i, (Q i).width = ε)
    (isUp : Fin f → Bool) :
    let Q_neg : Fin f → Plank (EuclideanSpace ℝ (Fin 3)) := fun i ↦
      Plank.ofUnitNormal (Q i).unitNormal (Q i).norm_unitNormal (Q i).width (Q i).width_pos
        (-(Q i).shift)
    ∀ m ≤ f, tightSeq Q_neg (fun i ↦ !isUp i) m = Neg.neg ⁻¹' tightSeq Q isUp m := by
  intro Q_neg m hm
  let isUp_neg : Fin f → Bool := fun i ↦ !isUp i
  have hQn_width : ∀ i, (Q_neg i).width = ε := fun i ↦ by simp [Q_neg, hw i]
  induction m with
  | zero => ext x; simp [tightSeq, Metric.mem_closedBall, dist_zero_right]
  | succ m ih =>
    have hm_lt : m < f := hm
    have ihm : tightSeq Q_neg isUp_neg m = Neg.neg ⁻¹' tightSeq Q isUp m := ih hm_lt.le
    rw [tightSeq_step Q_neg isUp_neg hm_lt, tightSeq_step Q isUp hm_lt]
    rcases (tightSeq Q isUp m).eq_empty_or_nonempty with hemp | hne
    · have hemp_neg : tightSeq Q_neg isUp_neg m = ∅ := by rw [ihm, hemp]; rfl
      rw [hemp, hemp_neg, Set.empty_sdiff, Set.empty_sdiff]; rfl
    · have hb := isBounded_closedBall.subset (tightSeq_subset_closedBall Q isUp m)
      have hb_neg := isBounded_closedBall.subset (tightSeq_subset_closedBall Q_neg isUp_neg m)
      have him_neg : (fun y : EuclideanSpace ℝ (Fin 3) ↦ ⟪y, (Q ⟨m, hm_lt⟩).unitNormal⟫) ''
          tightSeq Q_neg isUp_neg m =
          -((fun y : EuclideanSpace ℝ (Fin 3) ↦ ⟪y, (Q ⟨m, hm_lt⟩).unitNormal⟫) ''
            tightSeq Q isUp m) := by
        ext t; simp only [Set.mem_image, Set.mem_neg, ihm, Set.mem_preimage]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨-x, hx, by rw [inner_neg_left]⟩
        · rintro ⟨x, hx, hxt⟩; exact ⟨-x, by simpa using hx, by rw [inner_neg_left]; linarith⟩
      cases hup : isUp ⟨m, hm_lt⟩
      · simp only [isUp_neg, hup, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
        rw [diff_upperSupportPlank_eq hb_neg, diff_lowerSupportPlank_eq hb,
          hQn_width ⟨m, hm_lt⟩, hw ⟨m, hm_lt⟩]
        have hsup : sSup ((fun y ↦ ⟪y, (Q_neg ⟨m, hm_lt⟩).unitNormal⟫) ''
            tightSeq Q_neg isUp_neg m) =
            -sInf ((fun y ↦ ⟪y, (Q ⟨m, hm_lt⟩).unitNormal⟫) '' tightSeq Q isUp m) := by
          simp only [Q_neg, unitNormal_ofUnitNormal, him_neg]; exact Real.sSup_neg _
        rw [hsup]; ext x
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Q_neg, unitNormal_ofUnitNormal, ihm,
          inner_neg_left]
        constructor <;> rintro ⟨hx, hlt⟩ <;> exact ⟨hx, by linarith⟩
      · simp only [isUp_neg, hup, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [diff_lowerSupportPlank_eq hb_neg, diff_upperSupportPlank_eq hb,
          hQn_width ⟨m, hm_lt⟩, hw ⟨m, hm_lt⟩]
        have hinf : sInf ((fun y ↦ ⟪y, (Q_neg ⟨m, hm_lt⟩).unitNormal⟫) ''
            tightSeq Q_neg isUp_neg m) =
            -sSup ((fun y ↦ ⟪y, (Q ⟨m, hm_lt⟩).unitNormal⟫) '' tightSeq Q isUp m) := by
          simp only [Q_neg, unitNormal_ofUnitNormal, him_neg]; exact Real.sInf_neg _
        rw [hinf]; ext x
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Q_neg, unitNormal_ofUnitNormal, ihm,
          inner_neg_left]
        constructor <;> rintro ⟨hx, hlt⟩ <;> exact ⟨hx, by linarith⟩

private lemma inner_unitCap_ge {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1)
    (hang : InnerProductGeometry.angle u northPole3 ≤ oneDegree)
    {x : EuclideanSpace ℝ (Fin 3)} (hxB : x ∈ Metric.closedBall 0 1) (hx2 : (1 / 20 : ℝ) ≤ x 2) :
    (1 / 36 : ℝ) < ⟪x, u⟫ := by
  have hone : oneDegree < 1 / 45 := by rw [oneDegree_def]; linarith [Real.pi_lt_four]
  have hx_norm : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hxB
  have hcs := real_inner_le_norm x (northPole3 - u)
  rw [norm_sub_rev] at hcs
  have hdiff : ⟪x, northPole3 - u⟫ < 1 / 45 := calc
    ⟪x, northPole3 - u⟫ ≤ 1 * ‖u - northPole3‖ :=
      hcs.trans (mul_le_mul_of_nonneg_right hx_norm (norm_nonneg _))
    _ = ‖u - northPole3‖ := one_mul _
    _ ≤ oneDegree := (InnerProductGeometry.norm_sub_le_angle hu norm_northPole3).trans hang
    _ < 1 / 45 := hone
  rw [inner_sub_right, inner_northPole3_right] at hdiff; linarith

private lemma inner_pair_pos {u v : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hangu : InnerProductGeometry.angle u northPole3 ≤ oneDegree)
    (hangv : InnerProductGeometry.angle v northPole3 ≤ oneDegree) :
    0 < ⟪u, v⟫ := by
  have hone : oneDegree < 1 / 45 := by rw [oneDegree_def]; linarith [Real.pi_lt_four]
  have hnu : ‖u - northPole3‖ ≤ 1 / 45 :=
    ((InnerProductGeometry.norm_sub_le_angle hu norm_northPole3).trans hangu).trans hone.le
  have hnv : ‖v - northPole3‖ ≤ 1 / 45 :=
    ((InnerProductGeometry.norm_sub_le_angle hv norm_northPole3).trans hangv).trans hone.le
  have huv : ‖u - v‖ ≤ 2 / 45 := calc
    ‖u - v‖ = ‖(u - northPole3) - (v - northPole3)‖ := by congr 1; abel
    _ ≤ ‖u - northPole3‖ + ‖v - northPole3‖ := norm_sub_le _ _
    _ ≤ 2 / 45 := by linarith
  have hsq : ‖u - v‖ ^ 2 ≤ (2 / 45 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) huv 2
  rw [inner_eq_one_sub_norm_sub_sq_div_two hu hv]; linarith

private lemma lowerBound_upper_case {f : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 10000)
    (Q : Fin f → Plank (EuclideanSpace ℝ (Fin 3))) (hw : ∀ i, (Q i).width = ε)
    (hang : ∀ i, InnerProductGeometry.angle (Q i).unitNormal northPole3 ≤ oneDegree)
    (hsep : ∀ i₁ i₂, i₁ ≠ i₂ →
      10 * ε ^ (2 / 3 : ℝ) ≤ InnerProductGeometry.angle (Q i₁).unitNormal (Q i₂).unitNormal)
    (isUp : Fin f → Bool) (j : Fin f)
    (h0_le : ∀ m ≤ j.1, (0 : EuclideanSpace ℝ (Fin 3)) ∈ tightSeq Q isUp m)
    (h0_not : (0 : EuclideanSpace ℝ (Fin 3)) ∉ tightSeq Q isUp (j.1 + 1))
    (hj_up : isUp j = true) :
    Metric.unitBallVolume 3 * Metric.capVolume 3 (1 / 20) ≤ (f : ℝ) * (120 * ε ^ (4 / 3 : ℝ)) := by
  classical
  let U_cap : Set (EuclideanSpace ℝ (Fin 3)) := {x ∈ Metric.closedBall 0 1 | (1 / 20 : ℝ) ≤ x 2}
  have hcap_sub : Metric.unitBallCap 3 northPole3 (1 / 20) ⊆ U_cap := fun x hx ↦ by
    rw [Metric.mem_unitBallCap, inner_northPole3_right] at hx
    exact ⟨Metric.ball_subset_closedBall hx.1, hx.2⟩
  have hMj_le : sSup ((fun x ↦ ⟪x, (Q j).unitNormal⟫) '' tightSeq Q isUp j.1) ≤ ε := by
    have hb := isBounded_closedBall.subset (tightSeq_subset_closedBall Q isUp j.1)
    have hstep := tightSeq_step Q isUp j.isLt
    have hj_eta : (⟨j.1, j.isLt⟩ : Fin f) = j := Fin.eta j j.isLt
    simp only [hj_eta, hj_up, ↓reduceIte] at hstep
    rw [diff_upperSupportPlank_eq hb (Q j), hw j] at hstep
    by_contra hgt; push Not at hgt
    exact h0_not (hstep ▸ ⟨h0_le j.1 le_rfl, by rw [inner_zero_left]; linarith⟩)
  have hU_disj_j : Disjoint U_cap (tightSeq Q isUp j.1) := Set.disjoint_left.mpr fun x hxU hxj ↦ by
    have h1 := inner_unitCap_ge (Q j).norm_unitNormal (hang j) hxU.1 hxU.2
    have hb := isBounded_closedBall.subset (tightSeq_subset_closedBall Q isUp j.1)
    have hbdd : BddAbove ((fun y ↦ ⟪y, (Q j).unitNormal⟫) '' tightSeq Q isUp j.1) := by
      rcases hb.subset_closedBall 0 with ⟨R, hR⟩
      refine ⟨max R 0 * ‖(Q j).unitNormal‖, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      have hyR : ‖y‖ ≤ max R 0 := by
        rw [← dist_zero_right]
        exact Metric.mem_closedBall.mp
          (Metric.closedBall_subset_closedBall (le_max_left R 0) (hR hy))
      exact (real_inner_le_norm y _).trans (mul_le_mul_of_nonneg_right hyR (norm_nonneg _))
    linarith [le_csSup hbdd ⟨x, hxj, rfl⟩]
  let Ptilde : Fin f → Set (EuclideanSpace ℝ (Fin 3)) := fun i ↦
    (if isUp i then upperSupportPlank (tightSeq Q isUp i.1) (Q i)
      else lowerSupportPlank (tightSeq Q isUp i.1) (Q i)).closedSet ∩ tightSeq Q isUp i.1
  have hU_disj_low : ∀ i : Fin f, i.1 < j.1 → isUp i = false → Disjoint U_cap (Ptilde i) := by
    intro i hij hlow
    rw [Set.disjoint_left]
    intro x hxU hxi
    have h0_succ := h0_le (i.1 + 1) hij
    have hb := isBounded_closedBall.subset (tightSeq_subset_closedBall Q isUp i.1)
    have hstep := tightSeq_step Q isUp i.isLt
    have hi_eta : (⟨i.1, i.isLt⟩ : Fin f) = i := Fin.eta i i.isLt
    simp only [hi_eta, hlow, Bool.false_eq_true, ↓reduceIte] at hstep
    rw [diff_lowerSupportPlank_eq hb, hw i] at hstep
    rw [hstep] at h0_succ
    have hinf_lt : sInf ((fun y ↦ ⟪y, (Q i).unitNormal⟫) '' tightSeq Q isUp i.1) + ε < 0 := by
      simpa [inner_zero_left] using h0_succ.2
    have hx_mem : x ∈ (lowerSupportPlank (tightSeq Q isUp i.1) (Q i)).closedSet := by
      simpa [Ptilde, hlow] using hxi.1
    rw [mem_closedSet_iff, unitNormal_lowerSupportPlank, width_lowerSupportPlank,
      shift_lowerSupportPlank, hw i, abs_le] at hx_mem
    linarith [inner_unitCap_ge (Q i).norm_unitNormal (hang i) hxU.1 hxU.2]
  let S_up : Finset (Fin f) := Finset.univ.filter fun i : Fin f ↦ i.1 < j.1 ∧ isUp i = true
  have hU_cov : U_cap ⊆ ⋃ i ∈ S_up, Ptilde i := fun x hxU ↦ by
    have hxj : x ∉ tightSeq Q isUp j.1 := Set.disjoint_left.mp hU_disj_j hxU
    let S_x : Finset (Fin f) :=
      Finset.univ.filter fun i : Fin f ↦ i.1 < j.1 ∧ x ∉ tightSeq Q isUp (i.1 + 1)
    have hj_pos : 0 < j.1 := by
      by_contra h0
      exact hxj ((Nat.eq_zero_of_not_pos h0) ▸ hxU.1)
    let j_pred : Fin f := ⟨j.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
    have hj_pred_lt : j_pred.1 < j.1 := Nat.sub_lt hj_pos one_pos
    have hSx_ne : S_x.Nonempty := ⟨j_pred, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hj_pred_lt, by simpa [j_pred, Nat.sub_add_cancel hj_pos] using hxj⟩⟩
    let i₀ := S_x.min' hSx_ne
    have hi₀_mem := Finset.mem_filter.mp (S_x.min'_mem hSx_ne)
    have hi₀_in : x ∈ tightSeq Q isUp i₀.1 := by
      rcases Nat.eq_zero_or_pos i₀.1 with h0 | hpos
      · exact h0 ▸ hxU.1
      · let i₀_pred : Fin f := ⟨i₀.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) i₀.isLt⟩
        have hpred_lt : i₀_pred < i₀ := Nat.sub_lt hpos one_pos
        have hnot : i₀_pred ∉ S_x := fun h ↦ not_lt_of_ge (Finset.min'_le S_x _ h) hpred_lt
        rw [Finset.mem_filter] at hnot
        have hmem : x ∈ tightSeq Q isUp ((i₀.1 - 1) + 1) :=
          by_contra fun hno ↦ hnot ⟨Finset.mem_univ _, lt_trans hpred_lt hi₀_mem.2.1, hno⟩
        rwa [Nat.sub_add_cancel hpos] at hmem
    have hi₀_P : x ∈ Ptilde i₀ := ⟨by_contra fun hnotP ↦
      hi₀_mem.2.2 ((tightSeq_step Q isUp i₀.isLt) ▸ ⟨hi₀_in, hnotP⟩), hi₀_in⟩
    have hi₀_up : isUp i₀ = true := by
      cases hup : isUp i₀
      · exact absurd hi₀_P (Set.disjoint_left.mp (hU_disj_low i₀ hi₀_mem.2.1 hup) hxU)
      · rfl
    exact Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_mem.2.1, hi₀_up⟩,
      hi₀_P⟩
  have hslice_bound : ∀ i ∈ S_up, volume.real (Ptilde i) ≤ 120 * ε ^ (4 / 3 : ℝ) := by
    intro i hi
    have hi_f := Finset.mem_filter.mp hi
    have h0_i := h0_le i.1 hi_f.2.1.le
    let u_sub : Fin i.1 → EuclideanSpace ℝ (Fin 3) :=
      fun r ↦ (Q ⟨r.1, lt_trans r.isLt i.isLt⟩).unitNormal
    let isUp_sub : Fin i.1 → Bool := fun r ↦ isUp ⟨r.1, lt_trans r.isLt i.isLt⟩
    let thresh_sub : Fin i.1 → ℝ := fun r ↦
      let idx : Fin f := ⟨r.1, lt_trans r.isLt i.isLt⟩
      if isUp idx then sSup ((fun y ↦ ⟪y, (Q idx).unitNormal⟫) '' tightSeq Q isUp r.1) - ε
      else sInf ((fun y ↦ ⟪y, (Q idx).unitNormal⟫) '' tightSeq Q isUp r.1) + ε
    have hTi_eq : tightSeq Q isUp i.1 = Metric.closedBall 0 1 ∩ ⋂ r : Fin i.1,
        if isUp_sub r then {x | ⟪x, u_sub r⟫ < thresh_sub r}
        else {x | thresh_sub r < ⟪x, u_sub r⟫} := by
      rw [tightSeq_eq_iInter Q hw isUp i.1 i.isLt.le]
      congr 1; refine Set.iInter_congr fun r ↦ ?_
      by_cases h : isUp ⟨r.1, lt_trans r.isLt i.isLt⟩ = true <;>
        simp [isUp_sub, u_sub, thresh_sub, h]
    have hPtilde_eq : Ptilde i = {x ∈ tightSeq Q isUp i.1 |
        sSup ((fun y ↦ ⟪y, (Q i).unitNormal⟫) '' tightSeq Q isUp i.1) - ε ≤
          ⟪x, (Q i).unitNormal⟫ ∧
        ⟪x, (Q i).unitNormal⟫ ≤ sSup ((fun y ↦ ⟪y, (Q i).unitNormal⟫) '' tightSeq Q isUp i.1)} := by
      ext x
      simp only [Ptilde, hi_f.2.2, ↓reduceIte, Set.mem_inter_iff, mem_closedSet_iff,
        unitNormal_upperSupportPlank, width_upperSupportPlank, shift_upperSupportPlank, hw i,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hx_abs, hx_t⟩; rw [abs_le] at hx_abs; exact ⟨hx_t, by linarith, by linarith⟩
      · rintro ⟨hx_t, hlo, hhi⟩; exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, hx_t⟩
    have hvol := volume_real_upperPlankSlice_le hε0 hε1 u_sub
      (fun r ↦ (Q ⟨r.1, lt_trans r.isLt i.isLt⟩).norm_unitNormal) isUp_sub thresh_sub
      (Q i).unitNormal (Q i).norm_unitNormal
      (fun r ↦ hsep i ⟨r.1, lt_trans r.isLt i.isLt⟩ (Fin.ne_of_gt r.isLt))
      (fun r ↦ inner_pair_pos (Q i).norm_unitNormal
        (Q ⟨r.1, lt_trans r.isLt i.isLt⟩).norm_unitNormal
        (hang i) (hang ⟨r.1, lt_trans r.isLt i.isLt⟩))
      (hTi_eq ▸ h0_i)
    rw [← hTi_eq] at hvol; rw [hPtilde_eq]; exact hvol
  have hB : 0 ≤ 120 * ε ^ (4 / 3 : ℝ) := mul_nonneg (by norm_num) (Real.rpow_nonneg hε0.le _)
  have hsum_enn : volume (Metric.unitBallCap 3 northPole3 (1 / 20)) ≤
      ENNReal.ofReal ((S_up.card : ℝ) * (120 * ε ^ (4 / 3 : ℝ))) := by
    calc volume (Metric.unitBallCap 3 northPole3 (1 / 20))
        ≤ volume (⋃ i ∈ S_up, Ptilde i) := measure_mono (hcap_sub.trans hU_cov)
      _ ≤ ∑ i ∈ S_up, volume (Ptilde i) := measure_biUnion_finset_le S_up Ptilde
      _ ≤ ∑ _i ∈ S_up, ENNReal.ofReal (120 * ε ^ (4 / 3 : ℝ)) := Finset.sum_le_sum fun i hi ↦ by
          have hfin : volume (Ptilde i) ≠ ⊤ :=
            ne_top_of_le_ne_top isBounded_closedBall.measure_lt_top.ne
              (measure_mono fun _ hx ↦ tightSeq_subset_closedBall Q isUp i.1 hx.2)
          rw [← MeasureTheory.ofReal_measureReal hfin]
          exact ENNReal.ofReal_le_ofReal (hslice_bound i hi)
      _ = ENNReal.ofReal ((S_up.card : ℝ) * (120 * ε ^ (4 / 3 : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  have hvol_cap : volume.real (Metric.unitBallCap 3 northPole3 (1 / 20)) =
      Metric.unitBallVolume 3 * Metric.capVolume 3 (1 / 20) :=
    Metric.volume_real_unitBallCap_eq (by norm_num) norm_northPole3 (by norm_num)
  have hreal_le : volume.real (Metric.unitBallCap 3 northPole3 (1 / 20)) ≤
      (S_up.card : ℝ) * (120 * ε ^ (4 / 3 : ℝ)) := by
    rw [Measure.real_def]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (Nat.cast_nonneg _) hB) hsum_enn
  have hcard_le : (S_up.card : ℝ) ≤ (f : ℝ) := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_fin f)
  calc Metric.unitBallVolume 3 * Metric.capVolume 3 (1 / 20)
      = volume.real (Metric.unitBallCap 3 northPole3 (1 / 20)) := hvol_cap.symm
    _ ≤ (S_up.card : ℝ) * (120 * ε ^ (4 / 3 : ℝ)) := hreal_le
    _ ≤ (f : ℝ) * (120 * ε ^ (4 / 3 : ℝ)) := mul_le_mul_of_nonneg_right hcard_le hB

/-- Lower bound in Theorem 1 (`thm1`, `main.tex:115, 123-147`): there exists `c > 0` such that
for every `ε > 0`, `c * ε ^ (-(4 / 3 : ℝ)) ≤ (nonDissectiveCoverNum 3 ε : ℝ)`. -/
theorem lowerBound_theorem1 :
    ∃ c > 0, ∀ ε : ℝ, 0 < ε → c * ε ^ (-(4 / 3 : ℝ)) ≤ (nonDissectiveCoverNum 3 ε : ℝ) := by
  classical
  obtain ⟨c₀, hc₀_pos, hcap⟩ := exists_separated_oneDegree_cap_family
  let ε₀ : ℝ := 1 / 10000
  let v_cap : ℝ := Metric.unitBallVolume 3 * Metric.capVolume 3 (1 / 20)
  have hv_cap_pos : 0 < v_cap := mul_pos (Metric.unitBallVolume_pos 3)
    (Metric.capVolume_pos (by norm_num) ⟨by norm_num, by norm_num⟩)
  let c : ℝ := min (min c₀ (v_cap / 120)) (ε₀ ^ (4 / 3 : ℝ))
  have hc_pos : 0 < c := lt_min (lt_min hc₀_pos (div_pos hv_cap_pos (by norm_num)))
    (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨c, hc_pos, fun ε hε ↦ ?_⟩
  by_cases hε₀ : ε ≤ ε₀
  · let f := nonDissectiveCoverNum 3 ε
    by_cases hfc : c₀ * ε ^ (-(4 / 3 : ℝ)) ≤ (f : ℝ)
    · exact (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _))
        (Real.rpow_nonneg hε.le _)).trans hfc
    · push Not at hfc
      obtain ⟨k, u_fam, hk_lb, hu_norm, hu_ang, hu_sep⟩ := hcap ε hε hε₀
      have hfk : f < k := by exact_mod_cast hfc.trans_le hk_lb
      let P : Fin f → Plank (EuclideanSpace ℝ (Fin 3)) :=
        fun i ↦ Plank.ofUnitNormal (u_fam (Fin.castLE hfk.le i)) (hu_norm _) ε hε 0
      have hcov := nonDissectiveCoverNum_mem (by norm_num : 1 ≤ 3) hε P
        (fun _ ↦ width_ofUnitNormal _ _ _ _ _)
      rw [permitsNonDissectiveCovering_iff] at hcov
      rcases hcov with ⟨c_tr, hc_cov⟩
      rw [isNonDissectiveCovering_iff] at hc_cov
      rcases hc_cov with ⟨σ, hconn, hcover⟩
      let Q : Fin f → Plank (EuclideanSpace ℝ (Fin 3)) := fun i ↦ (P (σ i)).translate (c_tr (σ i))
      have hQ_width : ∀ i, (Q i).width = ε := fun i ↦ by simp [Q, P]
      have hQ_ang : ∀ i, InnerProductGeometry.angle (Q i).unitNormal northPole3 ≤ oneDegree :=
        fun i ↦ by simpa [Q, P] using hu_ang _
      have hQ_sep : ∀ i₁ i₂, i₁ ≠ i₂ →
          10 * ε ^ (2 / 3 : ℝ) ≤
            InnerProductGeometry.angle (Q i₁).unitNormal (Q i₂).unitNormal := fun i₁ i₂ hne ↦ by
        simpa [Q, P] using hu_sep _ _ fun h ↦ hne (σ.injective (Fin.castLE_injective hfk.le h))
      let origSeq : ℕ → Set (EuclideanSpace ℝ (Fin 3)) :=
        Nat.rec (Metric.closedBall 0 1) fun m prev ↦
          if hm : m < f then prev \ (Q ⟨m, hm⟩).closedSet else prev
      have horig_step (m : ℕ) (hm : m < f) :
          origSeq (m + 1) = origSeq m \ (Q ⟨m, hm⟩).closedSet := by
        dsimp only [origSeq]
        split_ifs
        rfl
      have horig_eq (m : ℕ) (hm : m ≤ f) :
          origSeq m = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 \
            ⋃ i : {r : Fin f // r.1 < m}, (Q i.1).closedSet := by
        induction m with
        | zero => ext x; simp [origSeq]
        | succ m ih =>
          have hm_lt : m < f := hm
          rw [horig_step m hm_lt, ih hm_lt.le]
          ext x
          simp only [Set.mem_sdiff, Set.mem_iUnion, not_exists, Subtype.exists]
          constructor
          · rintro ⟨⟨hxB, hnot⟩, hxQ⟩
            refine ⟨hxB, fun i hi_lt ↦ ?_⟩
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi_lt) with hlt | heq
            · exact hnot i hlt
            · rw [(Fin.ext heq : i = ⟨m, hm_lt⟩)]; exact hxQ
          · rintro ⟨hxB, hnot⟩
            exact ⟨⟨hxB, fun i hi ↦ hnot i (Nat.lt_succ_of_lt hi)⟩,
              hnot ⟨m, hm_lt⟩ (Nat.lt_succ_self m)⟩
      have hf_pos : 0 < f :=
        Nat.cast_pos.mp (lt_of_lt_of_le (div_pos two_pos hε)
          (two_div_le_nonDissectiveCoverNum (d := 3) (by norm_num) hε))
      have horig_f : origSeq f = ∅ := by
        rw [horig_eq f le_rfl, Set.sdiff_eq_empty]
        intro x hx
        rcases Set.mem_iUnion.mp (hcover hx) with ⟨i, hi⟩
        exact Set.mem_iUnion.mpr ⟨⟨σ.symm i, (σ.symm i).isLt⟩, by simpa [Q] using hi⟩
      have hdich (i : Fin f) :
          origSeq (i.1 + 1) =
              {x ∈ origSeq i.1 | ⟪x, (Q i).unitNormal⟫ < (Q i).shift - ε / 2} ∨
            origSeq (i.1 + 1) =
              {x ∈ origSeq i.1 | (Q i).shift + ε / 2 < ⟪x, (Q i).unitNormal⟫} := by
        have hstep_i : origSeq (i.1 + 1) = origSeq i.1 \ (Q i).closedSet :=
          horig_step i.1 i.isLt
        have hconn_i : IsPreconnected (origSeq i.1 \ (Q i).closedSet) := by
          rw [← hstep_i, horig_eq (i.1 + 1) i.isLt]
          convert hconn i using 2
          ext x
          simp only [Set.mem_iUnion, Subtype.exists, exists_prop]
          constructor <;> rintro ⟨r, hr, hrx⟩
          · exact ⟨r, Fin.le_def.mpr (Nat.lt_succ_iff.mp hr), hrx⟩
          · exact ⟨r, Nat.lt_succ_iff.mpr (Fin.le_def.mp hr), hrx⟩
        have hres := diff_closedSet_eq_lt_or_gt_of_isPreconnected (Q i) hconn_i
        rw [← hstep_i, hQ_width i] at hres
        exact hres
      let isUp : Fin f → Bool := fun i ↦
        if origSeq (i.1 + 1) = {x ∈ origSeq i.1 | ⟪x, (Q i).unitNormal⟫ < (Q i).shift - ε / 2}
        then true else false
      have horig_step_spec (i : Fin f) :
          if isUp i then
            origSeq (i.1 + 1) = {x ∈ origSeq i.1 | ⟪x, (Q i).unitNormal⟫ < (Q i).shift - ε / 2}
          else
            origSeq (i.1 + 1) =
              {x ∈ origSeq i.1 | (Q i).shift + ε / 2 < ⟪x, (Q i).unitNormal⟫} := by
        by_cases h : origSeq (i.1 + 1) =
            {x ∈ origSeq i.1 | ⟪x, (Q i).unitNormal⟫ < (Q i).shift - ε / 2}
        · simp [isUp, h]
        · have his : isUp i = false := by dsimp [isUp]; split_ifs; rfl
          simp [his, (hdich i).resolve_left h]
      have horig_sub (i : Fin f) (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ origSeq i.1) :
          if isUp i then ⟪x, (Q i).unitNormal⟫ ≤ (Q i).shift + ε / 2
          else (Q i).shift - ε / 2 ≤ ⟪x, (Q i).unitNormal⟫ := by
        have hs := horig_step_spec i
        cases hup : isUp i
        · simp only [hup, Bool.false_eq_true, ↓reduceIte] at hs ⊢
          by_contra hlt; push Not at hlt
          have hmem : x ∈ origSeq i.1 \ (Q i).closedSet := ⟨hx, by
            rw [mem_closedSet_iff, hQ_width i, not_le]
            exact lt_of_lt_of_le (by linarith) (neg_le_abs _)⟩
          rw [← horig_step i.1 i.isLt, hs] at hmem; linarith [hmem.2]
        · simp only [hup, ↓reduceIte] at hs ⊢
          by_contra hlt; push Not at hlt
          have hmem : x ∈ origSeq i.1 \ (Q i).closedSet := ⟨hx, by
            rw [mem_closedSet_iff, hQ_width i, not_le]
            exact lt_of_lt_of_le (by linarith) (le_abs_self _)⟩
          rw [← horig_step i.1 i.isLt, hs] at hmem; linarith [hmem.2]
      have htight_f : tightSeq Q isUp f = ∅ := Set.eq_empty_of_subset
        (tightSeq_subset_origSeq Q hQ_width origSeq rfl isUp horig_step_spec horig_sub f le_rfl)
        horig_f
      let S_zero : Finset (Fin f) := Finset.univ.filter fun i : Fin f ↦
        (0 : EuclideanSpace ℝ (Fin 3)) ∉ tightSeq Q isUp (i.1 + 1)
      have hSz_ne : S_zero.Nonempty := ⟨⟨f - 1, Nat.sub_lt hf_pos one_pos⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          dsimp only
          rw [show f - 1 + 1 = f by omega, htight_f]; exact Set.notMem_empty 0⟩⟩
      let j : Fin f := S_zero.min' hSz_ne
      have hj_not : (0 : EuclideanSpace ℝ (Fin 3)) ∉ tightSeq Q isUp (j.1 + 1) :=
        (Finset.mem_filter.mp (S_zero.min'_mem hSz_ne)).2
      have hj_le (m : ℕ) (hm : m ≤ j.1) : (0 : EuclideanSpace ℝ (Fin 3)) ∈ tightSeq Q isUp m := by
        rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · simp [tightSeq]
        · have hm_lt : m - 1 < j.1 := by omega
          have hnot : (⟨m - 1, lt_trans hm_lt j.isLt⟩ : Fin f) ∉ S_zero :=
            fun h ↦ not_lt_of_ge (Finset.min'_le S_zero _ h) hm_lt
          rw [Finset.mem_filter] at hnot
          have hmem : (0 : EuclideanSpace ℝ (Fin 3)) ∈ tightSeq Q isUp ((m - 1) + 1) :=
            by_contra fun hno ↦ hnot ⟨Finset.mem_univ _, hno⟩
          rwa [Nat.sub_add_cancel hm_pos] at hmem
      have hvol_bound : v_cap ≤ (f : ℝ) * (120 * ε ^ (4 / 3 : ℝ)) := by
        cases hj_up : isUp j
        · let Q_neg : Fin f → Plank (EuclideanSpace ℝ (Fin 3)) := fun i ↦
            Plank.ofUnitNormal (Q i).unitNormal (Q i).norm_unitNormal (Q i).width (Q i).width_pos
              (-(Q i).shift)
          have htight_neg := tightSeq_neg_eq Q hQ_width isUp
          exact lowerBound_upper_case hε hε₀ Q_neg (fun i ↦ by simp [Q_neg, hQ_width i])
            (fun i ↦ by simpa [Q_neg] using hQ_ang i)
            (fun i₁ i₂ hne ↦ by simpa [Q_neg] using hQ_sep i₁ i₂ hne)
            (fun i ↦ !isUp i) j
            (fun m hm ↦ by rw [htight_neg m (le_trans hm j.isLt.le)]; simpa using hj_le m hm)
            (by rw [htight_neg (j.1 + 1) j.isLt]; simpa using hj_not) (by simp [hj_up])
        · exact lowerBound_upper_case hε hε₀ Q hQ_width hQ_ang hQ_sep isUp j hj_le hj_not hj_up
      have hdiv : (v_cap / 120) * ε ^ (-(4 / 3 : ℝ)) ≤ (f : ℝ) := by
        have hr_pos : 0 < ε ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos hε _
        rw [Real.rpow_neg hε.le,
          show (v_cap / 120) * (ε ^ (4 / 3 : ℝ))⁻¹ = v_cap / (120 * ε ^ (4 / 3 : ℝ)) by ring,
          div_le_iff₀ (by positivity)]
        exact hvol_bound
      exact (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _))
        (Real.rpow_nonneg hε.le _)).trans hdiv
  · push Not at hε₀
    have hf_ge1 : (1 : ℝ) ≤ (nonDissectiveCoverNum 3 ε : ℝ) := by
      exact_mod_cast Nat.cast_pos.mp (lt_of_lt_of_le (div_pos two_pos hε)
        (two_div_le_nonDissectiveCoverNum (d := 3) (by norm_num) hε))
    have hrpow_le : ε ^ (-(4 / 3 : ℝ)) ≤ ε₀ ^ (-(4 / 3 : ℝ)) := by
      rw [Real.rpow_neg hε.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ ε₀)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
        (Real.rpow_le_rpow (by norm_num) hε₀.le (by norm_num))
    have hprod : ε₀ ^ (4 / 3 : ℝ) * ε ^ (-(4 / 3 : ℝ)) ≤ 1 := calc
      ε₀ ^ (4 / 3 : ℝ) * ε ^ (-(4 / 3 : ℝ)) ≤ ε₀ ^ (4 / 3 : ℝ) * ε₀ ^ (-(4 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hrpow_le (Real.rpow_nonneg (by norm_num) _)
      _ = 1 := by rw [← Real.rpow_add (by norm_num : (0 : ℝ) < ε₀), add_neg_cancel, Real.rpow_zero]
    exact ((mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hε.le _)).trans
      hprod).trans hf_ge1

end Papers.arxiv_2511_20047
