module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunku Park, Antoine Vigneron, "Coresets for
   Farthest Point Problems in Hyperbolic Space", arXiv:2510.27491,
   https://arxiv.org/abs/2510.27491. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2510_27491.GromovHyperbolic
public import Papers.arxiv_2510_27491.PoincareBall
public import Papers.arxiv_2510_27491.PoincareGeometry
public import Papers.arxiv_2510_27491.SmallDiameter

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Int.Interval
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large-Diameter Coreset Construction and Main Theorem

Formalization of Section 6 of Eunku Park and Antoine Vigneron,
*Coresets for Farthest Point Problems in Hyperbolic Space* (`arXiv:2510.27491`), including:

* Ball grid `G ⊂ B_H(O, 8 log 3)` of size `O_D(1 / ε^D)` with covering radius `≤ ε / 2`.
* Sphere net `H ⊂ S_0 = {p | d_H(O, p) = 7 log 3}` of size `O_D(1 / ε^{(D-1)/2})` with covering
  radius `≤ √ε / (8π)` via radial projection of a circumscribed box grid.
* Cone partition `𝒞` around `O` into `O_D(1 / ε^{(D-1)/2})` cones of angular diameter `≤ √ε / 2`.
* Lemma 17: `O_D(n / ε^D)`-time coreset of size `O_D(1 / ε^D)` with additive
  error `≤ ε` for inputs with `Δ₁ ≥ 5`.
* Theorem 18: Unified `O_D(n / ε^D)`-time coreset of size `O_D(1 / ε^D)`
  simultaneously achieving additive error `≤ ε` and multiplicative factor `(1 - ε)` for arbitrary
  finite point sets in `𝔹^D`.
* Unconditional non-degenerate joint-hypothesis witnesses in `𝔹^2`.

## Main definitions

* `Papers.arxiv_2510_27491.ballNet`: Covering net `G` for the hyperbolic ball `B_H(O, 8 log 3)`.
* `Papers.arxiv_2510_27491.sphereNet`: Covering net `H` on the sphere `S_0` of radius `7 log 3`.
* `Papers.arxiv_2510_27491.largeDiameterCoreset` and
  `Papers.arxiv_2510_27491.largeDiameterCoresetAlgo`: Section 6 coreset construction and
  cost-instrumented algorithm.
* `Papers.arxiv_2510_27491.coresetAlgo`: Unified algorithm combining Sections 3 and 6.

## Main results

* `Papers.arxiv_2510_27491.lemma_far`: Lemma 17.
* `Papers.arxiv_2510_27491.theorem_faralgo`: Theorem 18.
-/

public section

namespace Papers.arxiv_2510_27491

open Real
open scoped RealInnerProductSpace

/-! ### Numerical Constants for `B_0 = B_H(O, 8 log 3)` and `S_0 = ∂B_H(O, 7 log 3)` -/

/-- Euclidean radius `r₀ = tanh((7 / 2) * log 3) = 1093 / 1094` of the hyperbolic sphere `S_0`
centered at `O` of hyperbolic radius `7 log 3`. -/
noncomputable def sphereRadiusS0 : ℝ := 1093 / 1094

private theorem dist_origin_eq_seven_log_three_iff {D : ℕ} (p : PoincareBall D) :
    dist PoincareBall.origin p = 7 * Real.log 3 ↔ ‖p.val‖ = sphereRadiusS0 := by
  rw [PoincareBall.dist_origin_eq_log]
  have h1 : 0 < (1 + ‖p.val‖) / (1 - ‖p.val‖) := div_pos p.one_add_norm_pos p.one_sub_norm_pos
  have h7 : 7 * Real.log 3 = Real.log ((3 : ℝ) ^ 7) := by rw [Real.log_pow]; ring
  rw [h7, Real.log_injOn_pos.eq_iff h1 (Set.mem_Ioi.mpr (by positivity))]
  rw [div_eq_iff p.one_sub_norm_pos.ne']
  unfold sphereRadiusS0
  constructor <;> intro h <;> linarith

private theorem two_mul_cosh_four_log_three_sq_lt :
    2 * Real.cosh (4 * Real.log 3) ^ 2 < 3282 := by
  have he : Real.exp (4 * Real.log 3) = 81 := by
    rw [show 4 * Real.log 3 = Real.log ((3 : ℝ) ^ 4) by rw [Real.log_pow]; ring,
      Real.exp_log (by norm_num)]
    norm_num
  have hcosh : Real.cosh (4 * Real.log 3) = (81 + 81⁻¹) / 2 := by
    rw [Real.cosh_eq, Real.exp_neg, he]
  rw [hcosh]
  norm_num

private theorem two_mul_cosh_seven_halves_log_three_sq_lt :
    2 * Real.cosh (7 / 2 * Real.log 3) ^ 2 < 1095 := by
  have he : Real.exp (7 * Real.log 3) = 2187 := by
    rw [show 7 * Real.log 3 = Real.log ((3 : ℝ) ^ 7) by rw [Real.log_pow]; ring,
      Real.exp_log (by norm_num)]
    norm_num
  have h2 : 2 * Real.cosh (7 / 2 * Real.log 3) ^ 2 = Real.cosh (7 * Real.log 3) + 1 := by
    have h := Real.cosh_two_mul (7 / 2 * Real.log 3)
    have hcs := Real.cosh_sq_sub_sinh_sq (7 / 2 * Real.log 3)
    rw [show 2 * (7 / 2 * Real.log 3) = 7 * Real.log 3 by ring] at h
    linarith
  rw [h2, Real.cosh_eq, Real.exp_neg, he]
  norm_num

private theorem log_three_gt_one : (1 : ℝ) < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  exact lt_trans Real.exp_one_lt_d9 (by norm_num)

private theorem log_three_lt_six_fifths : Real.log 3 < 6 / 5 := by
  have hexp1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hpow : (3 : ℝ) ^ 5 < Real.exp 6 := by
    have h1 : (3 : ℝ) ^ 5 < (2.718 : ℝ) ^ 6 := by norm_num
    have h2 : (2.718 : ℝ) ^ 6 < Real.exp 1 ^ 6 :=
      pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
    have h3 : Real.exp 1 ^ 6 = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hlog : Real.log ((3 : ℝ) ^ 5) < 6 :=
    (Real.log_lt_iff_lt_exp (by positivity)).mpr hpow
  rw [Real.log_pow] at hlog
  norm_num at hlog
  linarith

private theorem two_log_three_add_inv_eight_pi_le :
    2 * Real.log 3 + 1 / (8 * Real.pi) ≤ 5 / 2 := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hinv : 1 / (8 * Real.pi) < 1 / 24 :=
    one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  linarith [log_three_lt_six_fifths]

/-! ### Covering Net `G` for the Hyperbolic Ball `B_0 = B_H(O, 8 log 3)` -/

/-- Explicit finite grid net `G ⊂ 𝔹^D` of size `O_D(1 / ε^D)` covering `B_H(O, 8 log 3)` within
hyperbolic distance `ε / 2`. -/
noncomputable def ballNet (D : ℕ) (ε : ℝ) : Finset (PoincareBall D) := by
  classical
  exact
    if h : D = 0 ∨ ε ≤ 0 then {PoincareBall.origin}
    else
      let α := ε / (6564 * √(D : ℝ))
      let M : ℕ := ⌈6564 * √(D : ℝ) / ε⌉₊
      let box := Fintype.piFinset (fun _ : Fin D => Finset.Icc (-(M : ℤ)) (M : ℤ))
      box.image fun k =>
        if hk : ‖gridVec α k‖ < 1 then ⟨gridVec α k, hk⟩ else PoincareBall.origin

private theorem ballNet_card_le {D : ℕ} (hD : 0 < D) {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ((ballNet D ε).card : ℝ) ≤ (13131 * √(D : ℝ) + 1) ^ D / ε ^ D := by
  classical
  have hcond : ¬(D = 0 ∨ ε ≤ 0) := by push Not; exact ⟨hD.ne', hε₀⟩
  unfold ballNet
  simp only [hcond, ↓reduceDIte]
  set M : ℕ := ⌈6564 * √(D : ℝ) / ε⌉₊
  have h1leD : (1 : ℝ) ≤ √(D : ℝ) := by
    have h1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √(D : ℝ) := Real.sqrt_le_sqrt h1
  have hcard_nat :
      ((Fintype.piFinset (fun _ : Fin D => Finset.Icc (-(M : ℤ)) (M : ℤ))).image
        (fun k => if hk : ‖gridVec (ε / (6564 * √(D : ℝ))) k‖ < 1
          then ⟨gridVec (ε / (6564 * √(D : ℝ))) k, hk⟩ else PoincareBall.origin)).card ≤
        (2 * M + 1) ^ D := by
    calc _ ≤ (Fintype.piFinset (fun _ : Fin D => Finset.Icc (-(M : ℤ)) (M : ℤ))).card :=
          Finset.card_image_le
      _ = (2 * M + 1) ^ D := by
          rw [Fintype.card_piFinset]
          simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          congr 1; omega
  have hM_bound : (2 * (M : ℝ) + 1) ≤ (13131 * √(D : ℝ) + 1) / ε := by
    have hceil : (M : ℝ) < 6564 * √(D : ℝ) / ε + 1 := Nat.ceil_lt_add_one (by positivity)
    have h3 : (3 : ℝ) ≤ 3 / ε := by rw [le_div_iff₀ hε₀]; linarith
    have h4 : (3 : ℝ) ≤ 3 * √(D : ℝ) + 1 := by linarith
    calc (2 * (M : ℝ) + 1) ≤ 2 * (6564 * √(D : ℝ) / ε + 1) + 1 := by linarith
      _ = 13128 * √(D : ℝ) / ε + 3 := by ring
      _ ≤ 13128 * √(D : ℝ) / ε + 3 / ε := by linarith
      _ = (13128 * √(D : ℝ) + 3) / ε := by ring
      _ ≤ (13131 * √(D : ℝ) + 1) / ε := div_le_div_of_nonneg_right (by linarith) hε₀.le
  calc (((Fintype.piFinset (fun _ : Fin D => Finset.Icc (-(M : ℤ)) (M : ℤ))).image _).card : ℝ)
      ≤ ((2 * M + 1 : ℕ) : ℝ) ^ D := by exact_mod_cast hcard_nat
    _ = (2 * (M : ℝ) + 1) ^ D := by push_cast; rfl
    _ ≤ ((13131 * √(D : ℝ) + 1) / ε) ^ D := pow_le_pow_left₀ (by positivity) hM_bound D
    _ = (13131 * √(D : ℝ) + 1) ^ D / ε ^ D := div_pow _ _ D

private theorem exists_ballNet_dist_le {D : ℕ} (hD : 0 < D) {ε : ℝ} (hε₀ : 0 < ε)
    {p : PoincareBall D} (hp : p ∈ Metric.closedBall PoincareBall.origin (8 * Real.log 3)) :
    ∃ g ∈ ballNet D ε, dist p g ≤ ε / 2 := by
  classical
  have hcond : ¬(D = 0 ∨ ε ≤ 0) := by push Not; exact ⟨hD.ne', hε₀⟩
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hsqrtD : 0 < √(D : ℝ) := Real.sqrt_pos.mpr hDpos
  set α := ε / (6564 * √(D : ℝ))
  have hα : 0 < α := by positivity
  set M : ℕ := ⌈6564 * √(D : ℝ) / ε⌉₊
  set g := roundToGrid α hα p
  set k := gridCell α p.val
  have hg_mem_ball : g ∈ Metric.closedBall PoincareBall.origin (8 * Real.log 3) :=
    roundToGrid_mem_closedBall hα (by positivity) hp
  have hk_box : k ∈ Fintype.piFinset (fun _ : Fin D => Finset.Icc (-(M : ℤ)) (M : ℤ)) := by
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hcoord : |(gridVec α k).ofLp i| < 1 := by
      have h1 : ‖(gridVec α k).ofLp i‖ ≤ ‖gridVec α k‖ := PiLp.norm_apply_le (gridVec α k) i
      have h2 : ‖gridVec α k‖ = ‖g.val‖ := congrArg norm (roundToGrid_val α hα p).symm
      rw [Real.norm_eq_abs] at h1
      exact lt_of_le_of_lt h1 (h2 ▸ g.norm_lt_one)
    have hmul : |(k i : ℝ)| * α < 1 := by
      have hval : (gridVec α k).ofLp i = (k i : ℝ) * α := gridVec_apply α k i
      rw [hval, abs_mul, abs_of_pos hα] at hcoord
      exact hcoord
    have hdiv : |(k i : ℝ)| ≤ 6564 * √(D : ℝ) / ε := by
      have h1 : |(k i : ℝ)| < 1 / α := (lt_div_iff₀ hα).mpr hmul
      have heq : 1 / α = 6564 * √(D : ℝ) / ε := by
        dsimp only [α]; field_simp [hε₀.ne', hsqrtD.ne']
      linarith
    have habsM : |(k i : ℝ)| ≤ (M : ℝ) := le_trans hdiv (Nat.le_ceil _)
    have hpair := abs_le.mp habsM
    exact ⟨by exact_mod_cast hpair.1, by exact_mod_cast hpair.2⟩
  have hg_net : g ∈ ballNet D ε := by
    unfold ballNet
    simp only [hcond, ↓reduceDIte]
    refine Finset.mem_image.mpr ⟨k, hk_box, ?_⟩
    have hlt : ‖gridVec α k‖ < 1 := by rw [← roundToGrid_val α hα p]; exact g.norm_lt_one
    split_ifs with hlt'
    · exact PoincareBall.ext (roundToGrid_val α hα p).symm
    · exact absurd hlt hlt'
  refine ⟨g, hg_net, ?_⟩
  have hdist := PoincareBall.dist_le_two_mul_cosh_sq_mul_norm
    (show (0 : ℝ) ≤ 8 * Real.log 3 by positivity) hp hg_mem_ball
  have hhalf : 8 * Real.log 3 / 2 = 4 * Real.log 3 := by ring
  rw [hhalf] at hdist
  have hcosh := two_mul_cosh_four_log_three_sq_lt
  have hnorm := norm_sub_roundToGrid_le hα p
  calc dist p g ≤ 2 * Real.cosh (4 * Real.log 3) ^ 2 * ‖p.val - g.val‖ := hdist
    _ ≤ 3282 * (α * √(D : ℝ)) :=
        mul_le_mul hcosh.le hnorm (norm_nonneg _) (by norm_num)
    _ = ε / 2 := by
        dsimp only [α]; field_simp [hsqrtD.ne']; ring

/-! ### Face-Grid Geometry: Sphere Net `H` and Cone Partition `𝒞` -/

/-- Index type for the `2 * D * (M + 1)^(D - 1)` grid cells on the boundary of `[-1, 1]^D`. -/
private abbrev ConeIdx (D M : ℕ) : Type :=
  Σ axis : Fin D, Bool × ({ j : Fin D // j ≠ axis } → Fin (M + 1))

private theorem card_coneIdx (D M : ℕ) :
    Fintype.card (ConeIdx D M) = 2 * D * (M + 1) ^ (D - 1) := by
  simp only [ConeIdx, Fintype.card_sigma, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fun, Fintype.card_fin]
  have hsub : ∀ axis : Fin D, Fintype.card { j : Fin D // j ≠ axis } = D - 1 := fun axis => by
    have h1 := Fintype.card_subtype_compl (p := fun j : Fin D => j = axis)
    have h2 : Fintype.card { j : Fin D // j = axis } = 1 := Fintype.card_unique
    rw [Fintype.card_fin, h2] at h1
    change Fintype.card { j : Fin D // ¬j = axis } = D - 1
    exact h1
  simp_rw [hsub]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

/-- Boundary point on `∂([-1, 1]^D)` indexed by `idx : ConeIdx D M`. -/
private noncomputable def facePoint {D M : ℕ} (idx : ConeIdx D M) :
    EuclideanSpace ℝ (Fin D) :=
  WithLp.toLp 2 fun j =>
    if h : j = idx.1 then
      if idx.2.1 then (1 : ℝ) else -1
    else
      if M = 0 then 0 else -1 + 2 * (idx.2.2 ⟨j, h⟩ : ℝ) / (M : ℝ)

private theorem facePoint_apply_self {D M : ℕ} (idx : ConeIdx D M) :
    (facePoint idx).ofLp idx.1 = if idx.2.1 then (1 : ℝ) else -1 := by
  simp [facePoint]

private theorem facePoint_apply_ne {D M : ℕ} (hM : 0 < M) (idx : ConeIdx D M)
    {j : Fin D} (hj : j ≠ idx.1) :
    (facePoint idx).ofLp j = -1 + 2 * (idx.2.2 ⟨j, hj⟩ : ℝ) / (M : ℝ) := by
  simp [facePoint, hj, hM.ne']

private theorem one_le_norm_facePoint {D M : ℕ} (idx : ConeIdx D M) :
    1 ≤ ‖facePoint idx‖ := by
  have h1 : ‖(facePoint idx).ofLp idx.1‖ ≤ ‖facePoint idx‖ :=
    PiLp.norm_apply_le (facePoint idx) idx.1
  rw [facePoint_apply_self, Real.norm_eq_abs] at h1
  cases hsign : idx.2.1 <;> simpa [hsign] using h1

private theorem radial_proj_two_lipschitz {D : ℕ} {u v : EuclideanSpace ℝ (Fin D)}
    (hu : 1 ≤ ‖u‖) (hv : 1 ≤ ‖v‖) :
    ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ≤ 2 * ‖u - v‖ := by
  have hu0 : 0 < ‖u‖ := lt_of_lt_of_le zero_lt_one hu
  have hv0 : 0 < ‖v‖ := lt_of_lt_of_le zero_lt_one hv
  have hdecomp : ‖u‖⁻¹ • u - ‖v‖⁻¹ • v = ‖u‖⁻¹ • (u - v) + (‖u‖⁻¹ - ‖v‖⁻¹) • v := by
    rw [smul_sub, sub_smul]
    abel
  have htri : ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ≤ ‖‖u‖⁻¹ • (u - v)‖ + ‖(‖u‖⁻¹ - ‖v‖⁻¹) • v‖ := by
    rw [hdecomp]; exact norm_add_le _ _
  have h1 : ‖‖u‖⁻¹ • (u - v)‖ ≤ ‖u - v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu0)]
    have hinv : ‖u‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu
    nlinarith [norm_nonneg (u - v)]
  have h2 : ‖(‖u‖⁻¹ - ‖v‖⁻¹) • v‖ ≤ ‖u - v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hsub : ‖u‖⁻¹ - ‖v‖⁻¹ = (‖v‖ - ‖u‖) / (‖u‖ * ‖v‖) := by
      field_simp [hu0.ne', hv0.ne']
    rw [hsub, abs_div, abs_of_pos (mul_pos hu0 hv0)]
    have hcancel : |‖v‖ - ‖u‖| / (‖u‖ * ‖v‖) * ‖v‖ = |‖v‖ - ‖u‖| / ‖u‖ := by
      field_simp [hu0.ne', hv0.ne']
    rw [hcancel]
    have hrev : |‖v‖ - ‖u‖| ≤ ‖u - v‖ := by
      rw [abs_sub_comm]; exact abs_norm_sub_norm_le u v
    calc |‖v‖ - ‖u‖| / ‖u‖ ≤ ‖u - v‖ / ‖u‖ := div_le_div_of_nonneg_right hrev hu0.le
      _ ≤ ‖u - v‖ / 1 := div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hu
      _ = ‖u - v‖ := div_one _
  linarith

private noncomputable def quantizeCoord (M : ℕ) (t : ℝ) : Fin (M + 1) :=
  ⟨min M ⌊(t + 1) / 2 * (M : ℝ)⌋₊, Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩

private theorem abs_sub_quantizeCoord_le {M : ℕ} (hM : 0 < M) {t : ℝ}
    (ht1 : -1 ≤ t) (ht2 : t ≤ 1) :
    |t - (-1 + 2 * ((quantizeCoord M t : ℕ) : ℝ) / (M : ℝ))| ≤ 2 / (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  set u := (t + 1) / 2 * (M : ℝ)
  have hu0 : 0 ≤ u := by dsimp only [u]; nlinarith
  have huM : u ≤ (M : ℝ) := by dsimp only [u]; nlinarith
  have hfl_le_M : ⌊u⌋₊ ≤ M := Nat.floor_le_of_le huM
  have hq : (quantizeCoord M t : ℕ) = ⌊u⌋₊ := Nat.min_eq_right hfl_le_M
  rw [hq]
  have h1 : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu0
  have h2 : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
  have hdiff : t - (-1 + 2 * (⌊u⌋₊ : ℝ) / (M : ℝ)) = 2 * (u - (⌊u⌋₊ : ℝ)) / (M : ℝ) := by
    dsimp only [u]; field_simp [hMpos.ne']; ring
  rw [hdiff, abs_of_nonneg (by positivity)]
  rw [div_le_div_iff_of_pos_right hMpos]
  linarith

/-- Maps any vector `x ∈ ℝ^D` to its face-grid cone index in `ConeIdx D M`. -/
private noncomputable def coneId {D : ℕ} (hD : 0 < D) (M : ℕ)
    (x : EuclideanSpace ℝ (Fin D)) : ConeIdx D M :=
  let hne : (Finset.univ : Finset (Fin D)).Nonempty := ⟨⟨0, hD⟩, Finset.mem_univ _⟩
  let axis : Fin D :=
    (Finset.exists_max_image Finset.univ (fun j : Fin D => |x.ofLp j|) hne).choose
  let L : ℝ := |x.ofLp axis|
  let sign : Bool := decide (0 ≤ x.ofLp axis)
  let c : { j : Fin D // j ≠ axis } → Fin (M + 1) :=
    fun j => quantizeCoord M (x.ofLp j.1 / L)
  ⟨axis, (sign, c)⟩

private theorem norm_unit_sub_facePoint_unit_le {D : ℕ} (hD : 0 < D) {M : ℕ} (hM : 0 < M)
    {x : EuclideanSpace ℝ (Fin D)} (hx : x ≠ 0) :
    let y := facePoint (coneId hD M x)
    ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ 4 * √(D : ℝ) / (M : ℝ) := by
  have hne : (Finset.univ : Finset (Fin D)).Nonempty := ⟨⟨0, hD⟩, Finset.mem_univ _⟩
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  set idx := coneId hD M x
  set axis : Fin D := idx.1
  have haxis_max : ∀ j : Fin D, |x.ofLp j| ≤ |x.ofLp axis| := fun j =>
    (Finset.exists_max_image Finset.univ (fun k : Fin D => |x.ofLp k|) hne).choose_spec.2
      j (Finset.mem_univ j)
  set L : ℝ := |x.ofLp axis|
  have hL_pos : 0 < L := by
    by_contra hle; push Not at hle
    have hL0 : L = 0 := le_antisymm hle (abs_nonneg _)
    apply hx
    ext j
    have hj : |x.ofLp j| ≤ 0 := hL0 ▸ haxis_max j
    exact abs_eq_zero.mp (le_antisymm hj (abs_nonneg _))
  set xHat := L⁻¹ • x
  set y := facePoint idx
  have hxHat_norm : 1 ≤ ‖xHat‖ := by
    have h1 : ‖xHat.ofLp axis‖ ≤ ‖xHat‖ := PiLp.norm_apply_le xHat axis
    have hval : ‖xHat.ofLp axis‖ = 1 := by
      change |L⁻¹ * x.ofLp axis| = 1
      rw [abs_mul, abs_of_pos (inv_pos.mpr hL_pos)]
      exact inv_mul_cancel₀ hL_pos.ne'
    linarith
  have hxHat_unit : ‖xHat‖⁻¹ • xHat = ‖x‖⁻¹ • x := by
    dsimp only [xHat]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL_pos), smul_smul,
      mul_inv, inv_inv]
    congr 1
    field_simp [hL_pos.ne']
  have hdiff_le : ‖xHat - y‖ ≤ 2 * √(D : ℝ) / (M : ℝ) := by
    have hsq : ‖xHat - y‖ ^ 2 ≤ (2 * √(D : ℝ) / (M : ℝ)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg D)]
      calc ∑ j : Fin D, ‖(xHat - y).ofLp j‖ ^ 2
          ≤ ∑ _j : Fin D, (2 / (M : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [Real.norm_eq_abs]
            have hcoord : |(xHat - y).ofLp j| ≤ 2 / (M : ℝ) := by
              change |L⁻¹ * x.ofLp j - y.ofLp j| ≤ 2 / (M : ℝ)
              by_cases hj : j = axis
              · rw [hj]
                have hy_eq : y.ofLp axis = if decide (0 ≤ x.ofLp axis) then 1 else -1 :=
                  facePoint_apply_self idx
                rw [hy_eq]
                by_cases hsign : 0 ≤ x.ofLp axis
                · simp only [hsign, decide_true, ↓reduceIte]
                  have hLpos : x.ofLp axis = L := (abs_of_nonneg hsign).symm
                  have h1 : L⁻¹ * x.ofLp axis = 1 := by
                    rw [hLpos]; exact inv_mul_cancel₀ hL_pos.ne'
                  rw [h1, sub_self, abs_zero]
                  positivity
                · simp only [hsign, decide_false, Bool.false_eq_true, ↓reduceIte]
                  push Not at hsign
                  have h1 : L⁻¹ * x.ofLp axis = -1 := by
                    have hLneg : L = -x.ofLp axis := abs_of_neg hsign
                    rw [hLneg, inv_neg, neg_mul, inv_mul_cancel₀ hsign.ne]
                  rw [h1, sub_self, abs_zero]
                  positivity
              · have hy_eq : y.ofLp j =
                    -1 + 2 * ((quantizeCoord M (x.ofLp j / L) : ℕ) : ℝ) / (M : ℝ) :=
                  facePoint_apply_ne hM idx hj
                rw [hy_eq, inv_mul_eq_div]
                have hbd : |x.ofLp j / L| ≤ 1 := by
                  rw [abs_div, abs_of_pos hL_pos, div_le_one hL_pos]
                  exact haxis_max j
                exact abs_sub_quantizeCoord_le hM (abs_le.mp hbd).1 (abs_le.mp hbd).2
            nlinarith [abs_nonneg ((xHat - y).ofLp j)]
        _ = (D : ℝ) * (2 / (M : ℝ)) ^ 2 := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        _ = 2 ^ 2 * (D : ℝ) / (M : ℝ) ^ 2 := by ring
    nlinarith [norm_nonneg (xHat - y), show (0 : ℝ) ≤ 2 * √(D : ℝ) / (M : ℝ) by positivity]
  calc ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖
      = ‖‖xHat‖⁻¹ • xHat - ‖y‖⁻¹ • y‖ := by rw [hxHat_unit]
    _ ≤ 2 * ‖xHat - y‖ := radial_proj_two_lipschitz hxHat_norm (one_le_norm_facePoint _)
    _ ≤ 2 * (2 * √(D : ℝ) / (M : ℝ)) := by gcongr
    _ = 4 * √(D : ℝ) / (M : ℝ) := by ring

/-- Radial projection of a face-grid point onto `S_0` (`‖w‖ = 1093 / 1094`). -/
private noncomputable def projectToS0 {D M : ℕ} (idx : ConeIdx D M) : PoincareBall D where
  val := (sphereRadiusS0 / ‖facePoint idx‖) • facePoint idx
  norm_lt_one := by
    have h1 : 0 < ‖facePoint idx‖ := lt_of_lt_of_le zero_lt_one (one_le_norm_facePoint idx)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by unfold sphereRadiusS0; norm_num) h1),
      div_mul_cancel₀ _ h1.ne']
    unfold sphereRadiusS0; norm_num

private theorem dist_origin_projectToS0 {D M : ℕ} (idx : ConeIdx D M) :
    dist PoincareBall.origin (projectToS0 idx) = 7 * Real.log 3 := by
  rw [dist_origin_eq_seven_log_three_iff]
  have h1 : 0 < ‖facePoint idx‖ := lt_of_lt_of_le zero_lt_one (one_le_norm_facePoint idx)
  change ‖(sphereRadiusS0 / ‖facePoint idx‖) • facePoint idx‖ = sphereRadiusS0
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by unfold sphereRadiusS0; norm_num) h1),
    div_mul_cancel₀ _ h1.ne']

/-- Mesh resolution `M_H = ⌈35040 * π * √D / √ε⌉₊` for the sphere net `H ⊂ S_0`. -/
private noncomputable def sphereMesh (D : ℕ) (ε : ℝ) : ℕ :=
  ⌈35040 * Real.pi * √(D : ℝ) / √ε⌉₊

/-- Mesh resolution `M_C = ⌈8 * π * √D / √ε⌉₊` for the cone partition `𝒞`. -/
private noncomputable def coneMesh (D : ℕ) (ε : ℝ) : ℕ :=
  ⌈8 * Real.pi * √(D : ℝ) / √ε⌉₊

/-- Explicit finite `√ε / (8π)`-net `H ⊂ S_0` on the hyperbolic sphere of radius `7 log 3`,
constructed by radially projecting the circumscribed box grid onto `S_0`. -/
noncomputable def sphereNet (D : ℕ) (ε : ℝ) : Finset (PoincareBall D) := by
  classical
  exact Finset.univ.image (projectToS0 (D := D) (M := sphereMesh D ε))

private theorem sphereNet_dist_origin {D : ℕ} {ε : ℝ} {h : PoincareBall D}
    (hh : h ∈ sphereNet D ε) :
    dist PoincareBall.origin h = 7 * Real.log 3 := by
  classical
  obtain ⟨idx, _, rfl⟩ := Finset.mem_image.mp hh
  exact dist_origin_projectToS0 idx

private theorem sphereNet_card_le (D : ℕ) (ε : ℝ) :
    (sphereNet D ε).card ≤ 2 * D * (sphereMesh D ε + 1) ^ (D - 1) := by
  classical
  unfold sphereNet
  calc (Finset.univ.image (projectToS0 (D := D) (M := sphereMesh D ε))).card
      ≤ (Finset.univ : Finset (ConeIdx D (sphereMesh D ε))).card := Finset.card_image_le
    _ = Fintype.card (ConeIdx D (sphereMesh D ε)) := Finset.card_univ
    _ = 2 * D * (sphereMesh D ε + 1) ^ (D - 1) := card_coneIdx D _

private theorem exists_sphereNet_dist_le {D : ℕ} (hD : 0 < D) {ε : ℝ} (hε₀ : 0 < ε)
    {s : PoincareBall D} (hs : dist PoincareBall.origin s = 7 * Real.log 3) :
    ∃ h ∈ sphereNet D ε, dist s h ≤ √ε / (8 * Real.pi) := by
  classical
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hsqrtD : 0 < √(D : ℝ) := Real.sqrt_pos.mpr hDpos
  have hsqrtε : 0 < √ε := Real.sqrt_pos.mpr hε₀
  set M := sphereMesh D ε
  have hM_pos : 0 < M := Nat.ceil_pos.mpr (by positivity)
  have hM_ge : 35040 * Real.pi * √(D : ℝ) / √ε ≤ (M : ℝ) := Nat.le_ceil _
  have hs_norm : ‖s.val‖ = sphereRadiusS0 := (dist_origin_eq_seven_log_three_iff s).mp hs
  have hs_ne : s.val ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hs_norm; unfold sphereRadiusS0 at hs_norm; norm_num at hs_norm
  set idx := coneId hD M s.val
  set h := projectToS0 idx
  have hh_mem : h ∈ sphereNet D ε := Finset.mem_image_of_mem _ (Finset.mem_univ idx)
  refine ⟨h, hh_mem, ?_⟩
  have hs_ball : s ∈ Metric.closedBall PoincareBall.origin (7 * Real.log 3) := by
    rw [Metric.mem_closedBall, dist_comm, hs]
  have hh_ball : h ∈ Metric.closedBall PoincareBall.origin (7 * Real.log 3) := by
    rw [Metric.mem_closedBall, dist_comm, dist_origin_projectToS0]
  have hdist := PoincareBall.dist_le_two_mul_cosh_sq_mul_norm
    (show (0 : ℝ) ≤ 7 * Real.log 3 by positivity) hs_ball hh_ball
  have hnorm_sub : ‖s.val - h.val‖ ≤ 4 * √(D : ℝ) / (M : ℝ) := by
    set y := facePoint idx
    have hr0_pos : 0 < sphereRadiusS0 := by unfold sphereRadiusS0; norm_num
    have hr0_lt : sphereRadiusS0 < 1 := by unfold sphereRadiusS0; norm_num
    have hfactor : s.val - h.val = sphereRadiusS0 • (‖s.val‖⁻¹ • s.val - ‖y‖⁻¹ • y) := by
      rw [smul_sub, smul_smul, smul_smul, hs_norm, mul_inv_cancel₀ hr0_pos.ne', one_smul]
      rfl
    rw [hfactor, norm_smul, Real.norm_eq_abs, abs_of_pos hr0_pos]
    have hu := norm_unit_sub_facePoint_unit_le hD hM_pos hs_ne
    dsimp only at hu
    calc sphereRadiusS0 * ‖‖s.val‖⁻¹ • s.val - ‖y‖⁻¹ • y‖
        ≤ 1 * (4 * √(D : ℝ) / (M : ℝ)) := mul_le_mul hr0_lt.le hu (norm_nonneg _) zero_le_one
      _ = 4 * √(D : ℝ) / (M : ℝ) := one_mul _
  have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  calc dist s h
      ≤ 2 * Real.cosh (7 * Real.log 3 / 2) ^ 2 * ‖s.val - h.val‖ := hdist
    _ = 2 * Real.cosh (7 / 2 * Real.log 3) ^ 2 * ‖s.val - h.val‖ := by ring_nf
    _ ≤ 1095 * (4 * √(D : ℝ) / (M : ℝ)) :=
        mul_le_mul two_mul_cosh_seven_halves_log_three_sq_lt.le hnorm_sub (norm_nonneg _)
          (by norm_num)
    _ = 4380 * √(D : ℝ) / (M : ℝ) := by ring
    _ ≤ √ε / (8 * Real.pi) := by
        rw [div_le_div_iff₀ hM_real (by positivity)]
        have h1 : 35040 * Real.pi * √(D : ℝ) ≤ (M : ℝ) * √ε :=
          (div_le_iff₀ hsqrtε).mp hM_ge
        linarith

/-- Chord-to-angle inequality: for nonzero Euclidean vectors `u, v`,
`angle u v ≤ (π / 2) * ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖`. -/
private theorem angle_le_pi_div_two_mul_norm_unit_sub {D : ℕ}
    {u v : EuclideanSpace ℝ (Fin D)} (hu : u ≠ 0) (hv : v ≠ 0) :
    InnerProductGeometry.angle u v ≤ (Real.pi / 2) * ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ := by
  set u₀ := ‖u‖⁻¹ • u
  set v₀ := ‖v‖⁻¹ • v
  have hu0 : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hnu : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu0), inv_mul_cancel₀ hu0.ne']
  have hnv : ‖v₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv0), inv_mul_cancel₀ hv0.ne']
  set α := InnerProductGeometry.angle u v
  have hα0 : 0 ≤ α := InnerProductGeometry.angle_nonneg u v
  have hαpi : α ≤ Real.pi := InnerProductGeometry.angle_le_pi u v
  have hinner : ⟪u₀, v₀⟫ = Real.cos α := by
    rw [InnerProductGeometry.cos_angle]
    dsimp only [u₀, v₀]
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    field_simp [hu0.ne', hv0.ne']
  have hsin_sq : ‖u₀ - v₀‖ ^ 2 = (2 * Real.sin (α / 2)) ^ 2 := by
    rw [norm_sub_sq_real, hnu, hnv, hinner]
    have hcos : Real.cos α = 1 - 2 * Real.sin (α / 2) ^ 2 := by
      have h := Real.cos_two_mul' (α / 2)
      have hsc := Real.sin_sq_add_cos_sq (α / 2)
      rw [show 2 * (α / 2) = α by ring] at h
      linarith
    rw [hcos]; ring
  have hsin_nn : 0 ≤ Real.sin (α / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsin_eq : ‖u₀ - v₀‖ = 2 * Real.sin (α / 2) := by
    nlinarith [norm_nonneg (u₀ - v₀)]
  have hmul_le :=
    Real.mul_le_sin (show 0 ≤ α / 2 by linarith) (show α / 2 ≤ Real.pi / 2 by linarith)
  have h1 : 2 / Real.pi * (α / 2) ≤ ‖u₀ - v₀‖ / 2 := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 Real.pi_pos.le
  have hlhs : Real.pi * (2 / Real.pi * (α / 2)) = α := by field_simp [Real.pi_pos.ne']
  have hrhs : Real.pi * (‖u₀ - v₀‖ / 2) = (Real.pi / 2) * ‖u₀ - v₀‖ := by ring
  linarith

private theorem angle_le_half_sqrt_eps_of_coneId_eq {D : ℕ} (hD : 0 < D) {ε : ℝ} (hε₀ : 0 < ε)
    {u v : EuclideanSpace ℝ (Fin D)} (hu : u ≠ 0) (hv : v ≠ 0)
    (heq : coneId hD (coneMesh D ε) u = coneId hD (coneMesh D ε) v) :
    InnerProductGeometry.angle u v ≤ √ε / 2 := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hsqrtD : 0 < √(D : ℝ) := Real.sqrt_pos.mpr hDpos
  have hsqrtε : 0 < √ε := Real.sqrt_pos.mpr hε₀
  set M := coneMesh D ε
  have hM_pos : 0 < M := Nat.ceil_pos.mpr (by positivity)
  have hM_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hM_ge : 8 * Real.pi * √(D : ℝ) / √ε ≤ (M : ℝ) := Nat.le_ceil _
  set y := facePoint (coneId hD M u)
  have hu_bd : ‖‖u‖⁻¹ • u - ‖y‖⁻¹ • y‖ ≤ 4 * √(D : ℝ) / (M : ℝ) :=
    norm_unit_sub_facePoint_unit_le hD hM_pos hu
  have hv_bd : ‖‖v‖⁻¹ • v - ‖y‖⁻¹ • y‖ ≤ 4 * √(D : ℝ) / (M : ℝ) := by
    have h := norm_unit_sub_facePoint_unit_le hD hM_pos hv
    dsimp only at h
    rwa [← heq] at h
  have htri : ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ ≤ 8 * √(D : ℝ) / (M : ℝ) := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub (‖u‖⁻¹ • u) (‖y‖⁻¹ • y) (‖v‖⁻¹ • v)
    rw [norm_sub_rev (‖y‖⁻¹ • y) (‖v‖⁻¹ • v)] at h1
    calc ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖
        ≤ ‖‖u‖⁻¹ • u - ‖y‖⁻¹ • y‖ + ‖‖v‖⁻¹ • v - ‖y‖⁻¹ • y‖ := h1
      _ ≤ 4 * √(D : ℝ) / (M : ℝ) + 4 * √(D : ℝ) / (M : ℝ) := add_le_add hu_bd hv_bd
      _ = 8 * √(D : ℝ) / (M : ℝ) := by ring
  calc InnerProductGeometry.angle u v
      ≤ (Real.pi / 2) * ‖‖u‖⁻¹ • u - ‖v‖⁻¹ • v‖ := angle_le_pi_div_two_mul_norm_unit_sub hu hv
    _ ≤ (Real.pi / 2) * (8 * √(D : ℝ) / (M : ℝ)) :=
        mul_le_mul_of_nonneg_left htri (by positivity)
    _ = 4 * Real.pi * √(D : ℝ) / (M : ℝ) := by ring
    _ ≤ √ε / 2 := by
        rw [div_le_div_iff₀ hM_real two_pos]
        have h1 : 8 * Real.pi * √(D : ℝ) ≤ (M : ℝ) * √ε := (div_le_iff₀ hsqrtε).mp hM_ge
        linarith

/-! ### Large-Diameter Coreset Construction (Lemma 17) -/

/-- At-origin large-diameter coreset on a point set `P₀` (already centered at `m̂ = O`): combines
farthest points of `P₀` from every `g ∈ ballNet D ε` with the farthest-from-`O` point of `μ_h(P₀)`
in every nonempty cone of `𝒞` for every `h ∈ sphereNet D ε`. -/
private noncomputable def largeDiameterCoresetAtOrigin {D : ℕ} (P₀ : Finset (PoincareBall D))
    (hP₀ : P₀.Nonempty) (ε : ℝ) : Finset (PoincareBall D) := by
  classical
  exact
    if hD : 0 < D then
      let ballPts := (ballNet D ε).image (farthestPoint P₀ hP₀)
      let M_C := coneMesh D ε
      let conePts :=
        ((sphereNet D ε) ×ˢ (Finset.univ : Finset (ConeIdx D M_C))).biUnion fun hIdx =>
          let h := hIdx.1
          let idx := hIdx.2
          let S := P₀.filter fun p =>
            (PoincareBall.mobiusToOrigin h p).val ≠ 0 ∧
            coneId hD M_C (PoincareBall.mobiusToOrigin h p).val = idx
          if hS : S.Nonempty then
            {(Finset.exists_max_image S
              (fun p => dist PoincareBall.origin (PoincareBall.mobiusToOrigin h p)) hS).choose}
          else ∅
      ballPts ∪ conePts
    else P₀

private theorem largeDiameterCoresetAtOrigin_subset {D : ℕ} {P₀ : Finset (PoincareBall D)}
    (hP₀ : P₀.Nonempty) (ε : ℝ) :
    largeDiameterCoresetAtOrigin P₀ hP₀ ε ⊆ P₀ := by
  classical
  unfold largeDiameterCoresetAtOrigin
  split_ifs with hD
  · refine Finset.union_subset ?_ ?_
    · intro x hx
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hx
      exact farthestPoint_mem P₀ hP₀ g
    · intro x hx
      rw [Finset.mem_biUnion] at hx
      obtain ⟨hIdx, _, hx_in⟩ := hx
      dsimp only at hx_in
      split_ifs at hx_in with hS
      · rw [Finset.mem_singleton] at hx_in
        rw [hx_in]
        exact (Finset.mem_filter.mp
          (Finset.exists_max_image _ _ hS).choose_spec.1).1
      · simp at hx_in
  · exact Finset.Subset.refl P₀

/-- Explicit size constant `C_far(D)` for Lemma 17. -/
noncomputable def largeCoresetSizeConst (D : ℕ) : ℝ :=
  (13131 * √(D : ℝ) + 1) ^ D +
    (2 * (D : ℝ)) ^ 2 * ((35040 * Real.pi + 2) * (8 * Real.pi + 2) * (D : ℝ)) ^ (D - 1) + 1

theorem largeCoresetSizeConst_pos (D : ℕ) : 0 < largeCoresetSizeConst D := by
  unfold largeCoresetSizeConst
  positivity

private theorem sphereNet_mul_cones_le {D : ℕ} (hD : 0 < D) {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ((sphereNet D ε).card * Fintype.card (ConeIdx D (coneMesh D ε)) : ℝ) ≤
      (2 * (D : ℝ)) ^ 2 *
        ((35040 * Real.pi + 2) * (8 * Real.pi + 2) * (D : ℝ)) ^ (D - 1) / ε ^ D := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hsqrtD : 0 < √(D : ℝ) := Real.sqrt_pos.mpr hDpos
  have hsqrtε : 0 < √ε := Real.sqrt_pos.mpr hε₀
  have hsqrtε1 : √ε < 1 := by
    calc √ε < √1 := Real.sqrt_lt_sqrt hε₀.le hε₁
      _ = 1 := Real.sqrt_one
  have h1leD : (1 : ℝ) ≤ √(D : ℝ) := by
    have h1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    calc (1 : ℝ) = √1 := Real.sqrt_one.symm
      _ ≤ √(D : ℝ) := Real.sqrt_le_sqrt h1
  have h1le_ratio : (1 : ℝ) ≤ √(D : ℝ) / √ε := by
    rw [one_le_div hsqrtε]; linarith
  have hMH : ((sphereMesh D ε : ℝ) + 1) ≤ (35040 * Real.pi + 2) * (√(D : ℝ) / √ε) := by
    have hceil : (sphereMesh D ε : ℝ) < 35040 * Real.pi * √(D : ℝ) / √ε + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hrw : 35040 * Real.pi * √(D : ℝ) / √ε = 35040 * Real.pi * (√(D : ℝ) / √ε) := by ring
    linarith
  have hMC : ((coneMesh D ε : ℝ) + 1) ≤ (8 * Real.pi + 2) * (√(D : ℝ) / √ε) := by
    have hceil : (coneMesh D ε : ℝ) < 8 * Real.pi * √(D : ℝ) / √ε + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hrw : 8 * Real.pi * √(D : ℝ) / √ε = 8 * Real.pi * (√(D : ℝ) / √ε) := by ring
    linarith
  have hprod : ((sphereMesh D ε : ℝ) + 1) * ((coneMesh D ε : ℝ) + 1) ≤
      (35040 * Real.pi + 2) * (8 * Real.pi + 2) * (D : ℝ) / ε := by
    calc ((sphereMesh D ε : ℝ) + 1) * ((coneMesh D ε : ℝ) + 1)
        ≤ ((35040 * Real.pi + 2) * (√(D : ℝ) / √ε)) *
            ((8 * Real.pi + 2) * (√(D : ℝ) / √ε)) :=
          mul_le_mul hMH hMC (by positivity) (by positivity)
      _ = (35040 * Real.pi + 2) * (8 * Real.pi + 2) * ((√(D : ℝ)) ^ 2 / (√ε) ^ 2) := by ring
      _ = (35040 * Real.pi + 2) * (8 * Real.pi + 2) * (D : ℝ) / ε := by
          rw [Real.sq_sqrt (Nat.cast_nonneg D), Real.sq_sqrt hε₀.le]; ring
  have hH_nat := sphereNet_card_le D ε
  have hC_nat := card_coneIdx D (coneMesh D ε)
  have hH_real : ((sphereNet D ε).card : ℝ) ≤
      2 * (D : ℝ) * ((sphereMesh D ε : ℝ) + 1) ^ (D - 1) := by
    exact_mod_cast hH_nat
  have hC_real : (Fintype.card (ConeIdx D (coneMesh D ε)) : ℝ) =
      2 * (D : ℝ) * ((coneMesh D ε : ℝ) + 1) ^ (D - 1) := by
    exact_mod_cast hC_nat
  have hpow_eps : ε ^ D ≤ ε ^ (D - 1) :=
    pow_le_pow_of_le_one hε₀.le hε₁.le (Nat.sub_le D 1)
  calc ((sphereNet D ε).card * Fintype.card (ConeIdx D (coneMesh D ε)) : ℝ)
      ≤ (2 * (D : ℝ) * ((sphereMesh D ε : ℝ) + 1) ^ (D - 1)) *
          (2 * (D : ℝ) * ((coneMesh D ε : ℝ) + 1) ^ (D - 1)) := by
        rw [hC_real]
        exact mul_le_mul_of_nonneg_right hH_real (by positivity)
    _ = (2 * (D : ℝ)) ^ 2 *
          (((sphereMesh D ε : ℝ) + 1) ^ (D - 1) * ((coneMesh D ε : ℝ) + 1) ^ (D - 1)) := by ring
    _ = (2 * (D : ℝ)) ^ 2 *
          (((sphereMesh D ε : ℝ) + 1) * ((coneMesh D ε : ℝ) + 1)) ^ (D - 1) := by
        rw [← mul_pow]
    _ ≤ (2 * (D : ℝ)) ^ 2 *
          ((35040 * Real.pi + 2) * (8 * Real.pi + 2) * (D : ℝ) / ε) ^ (D - 1) := by
        gcongr
    _ = (2 * (D : ℝ)) ^ 2 *
          ((35040 * Real.pi + 2) * (8 * Real.pi + 2) * (D : ℝ)) ^ (D - 1) / ε ^ (D - 1) := by
        rw [div_pow]; ring
    _ ≤ (2 * (D : ℝ)) ^ 2 *
          ((35040 * Real.pi + 2) * (8 * Real.pi + 2) * (D : ℝ)) ^ (D - 1) / ε ^ D :=
        div_le_div_of_nonneg_left (by positivity) (pow_pos hε₀ D) hpow_eps

private theorem card_largeDiameterCoresetAtOrigin_le {D : ℕ} (hD : 0 < D)
    {P₀ : Finset (PoincareBall D)} (hP₀ : P₀.Nonempty) {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ((largeDiameterCoresetAtOrigin P₀ hP₀ ε).card : ℝ) ≤
      largeCoresetSizeConst D / ε ^ D := by
  classical
  unfold largeDiameterCoresetAtOrigin
  simp only [hD, ↓reduceDIte]
  set M_C := coneMesh D ε
  set ballPts := (ballNet D ε).image (farthestPoint P₀ hP₀)
  set conePts :=
    ((sphereNet D ε) ×ˢ (Finset.univ : Finset (ConeIdx D M_C))).biUnion fun hIdx =>
      let h := hIdx.1
      let idx := hIdx.2
      let S := P₀.filter fun p =>
        (PoincareBall.mobiusToOrigin h p).val ≠ 0 ∧
        coneId hD M_C (PoincareBall.mobiusToOrigin h p).val = idx
      if hS : S.Nonempty then
        {(Finset.exists_max_image S
          (fun p => dist PoincareBall.origin (PoincareBall.mobiusToOrigin h p)) hS).choose}
      else ∅
  have hball_le : ballPts.card ≤ (ballNet D ε).card := Finset.card_image_le
  have hcone_le : conePts.card ≤ (sphereNet D ε).card * Fintype.card (ConeIdx D M_C) := by
    calc conePts.card
        ≤ ∑ hIdx ∈ (sphereNet D ε) ×ˢ (Finset.univ : Finset (ConeIdx D M_C)),
            (if hS : (P₀.filter fun p =>
                (PoincareBall.mobiusToOrigin hIdx.1 p).val ≠ 0 ∧
                coneId hD M_C (PoincareBall.mobiusToOrigin hIdx.1 p).val = hIdx.2).Nonempty
              then ({(Finset.exists_max_image _ _ hS).choose} : Finset (PoincareBall D))
              else ∅).card := Finset.card_biUnion_le
      _ ≤ ∑ _hIdx ∈ (sphereNet D ε) ×ˢ (Finset.univ : Finset (ConeIdx D M_C)), 1 := by
          refine Finset.sum_le_sum fun hIdx _ => ?_
          split_ifs <;> simp
      _ = (sphereNet D ε).card * Fintype.card (ConeIdx D M_C) := by
          simp [Finset.card_product]
  have hunion_nat : (ballPts ∪ conePts).card ≤
      (ballNet D ε).card + (sphereNet D ε).card * Fintype.card (ConeIdx D M_C) :=
    le_trans (Finset.card_union_le ballPts conePts) (Nat.add_le_add hball_le hcone_le)
  have hunion_real : ((ballPts ∪ conePts).card : ℝ) ≤
      ((ballNet D ε).card : ℝ) +
        ((sphereNet D ε).card * Fintype.card (ConeIdx D M_C) : ℝ) := by
    exact_mod_cast hunion_nat
  have h1 := ballNet_card_le hD hε₀ hε₁
  have h2 := sphereNet_mul_cones_le hD hε₀ hε₁
  have h3 : (0 : ℝ) ≤ 1 / ε ^ D := by positivity
  calc ((ballPts ∪ conePts).card : ℝ)
      ≤ ((ballNet D ε).card : ℝ) +
          ((sphereNet D ε).card * Fintype.card (ConeIdx D M_C) : ℝ) := hunion_real
    _ ≤ (13131 * √(D : ℝ) + 1) ^ D / ε ^ D +
          (2 * (D : ℝ)) ^ 2 *
            ((35040 * Real.pi + 2) * (8 * Real.pi + 2) * (D : ℝ)) ^ (D - 1) / ε ^ D +
          1 / ε ^ D := by linarith
    _ = largeCoresetSizeConst D / ε ^ D := by unfold largeCoresetSizeConst; ring

/-- Approximate diametral midpoint `m̂` of `[f_P(p₁), f_P(f_P(p₁))]`. -/
noncomputable def approxDiamMidpoint {D : ℕ} (P : Finset (PoincareBall D))
    (hP : P.Nonempty) (p₁ : PoincareBall D) : PoincareBall D :=
  let aHat := farthestPoint P hP p₁
  let bHat := farthestPoint P hP aHat
  PoincareBall.geodesic aHat bHat (1 / 2)

/-- Explicit large-diameter coreset `P_ε ⊆ P` for Section 6 (`Δ₁ ≥ 5`): translates `P` by
`μ_{m̂}` so that `m̂ = O`, constructs the ball-grid + sphere-cone coreset at the origin, and maps
the selected points back into `P` via `μ_{m̂}⁻¹`. -/
noncomputable def largeDiameterCoreset {D : ℕ} (P : Finset (PoincareBall D))
    (hP : P.Nonempty) (p₁ : PoincareBall D) (ε : ℝ) : Finset (PoincareBall D) := by
  classical
  let Φ := PoincareBall.mobiusToOrigin (approxDiamMidpoint P hP p₁)
  exact (largeDiameterCoresetAtOrigin (P.image Φ) (hP.image Φ) ε).image Φ.symm

theorem largeDiameterCoreset_subset {D : ℕ} {P : Finset (PoincareBall D)}
    (hP : P.Nonempty) (p₁ : PoincareBall D) (ε : ℝ) :
    largeDiameterCoreset P hP p₁ ε ⊆ P := by
  classical
  intro x hx
  unfold largeDiameterCoreset at hx
  dsimp only at hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  have hyP := largeDiameterCoresetAtOrigin_subset (hP.image _) ε hy
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hyP
  rwa [IsometryEquiv.symm_apply_apply]

private theorem card_largeDiameterCoreset_le {D : ℕ} (hD : 0 < D)
    {P : Finset (PoincareBall D)} (hP : P.Nonempty) (p₁ : PoincareBall D)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ((largeDiameterCoreset P hP p₁ ε).card : ℝ) ≤ largeCoresetSizeConst D / ε ^ D := by
  classical
  unfold largeDiameterCoreset
  dsimp only
  set Φ := PoincareBall.mobiusToOrigin (approxDiamMidpoint P hP p₁)
  have hle : ((largeDiameterCoresetAtOrigin (P.image Φ) (hP.image Φ) ε).image Φ.symm).card ≤
      (largeDiameterCoresetAtOrigin (P.image Φ) (hP.image Φ) ε).card := Finset.card_image_le
  exact le_trans (by exact_mod_cast hle)
    (card_largeDiameterCoresetAtOrigin_le hD (hP.image Φ) hε₀ hε₁)

/-- Main correctness proof of the Section 6 coreset (`largeDiameterCoreset`): for every query
point `q ∈ 𝔹^D`, there exists `p_ε ∈ largeDiameterCoreset P hP p₁ ε` with
`d_H(q, p_ε) ≥ d_H(q, f_P(q)) - ε`. -/
theorem largeDiameterCoreset_approx {D : ℕ} {P : Finset (PoincareBall D)}
    (hP : P.Nonempty) {p₁ : PoincareBall D} (hp₁ : p₁ ∈ P)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (hΔ₅ : 5 ≤ delta1 P hP p₁)
    (q : PoincareBall D) :
    ∃ pε ∈ largeDiameterCoreset P hP p₁ ε,
      dist q (farthestPoint P hP q) - ε ≤ dist q pε := by
  classical
  -- First note `0 < D`, since `PoincareBall 0` has diameter `0 < 5`.
  have hD : 0 < D := by
    by_contra h0; push Not at h0
    have hD0 : D = 0 := Nat.eq_zero_of_le_zero h0
    subst hD0
    have heq : p₁ = farthestPoint P hP p₁ := by ext i; exact Fin.elim0 i
    have h0' : delta1 P hP p₁ = 0 := by rw [delta1_eq, ← heq, dist_self]
    linarith
  set mHat := approxDiamMidpoint P hP p₁
  set Φ := PoincareBall.mobiusToOrigin mHat
  set P₀ := P.image Φ
  have hP₀ : P₀.Nonempty := hP.image Φ
  set q₀ := Φ q
  set q' := farthestPoint P hP q
  have hq'_mem : q' ∈ P := farthestPoint_mem P hP q
  set q'₀ := Φ q'
  have hq'₀_mem : q'₀ ∈ P₀ := Finset.mem_image_of_mem Φ hq'_mem
  -- Pullback helper: any y ∈ largeDiameterCoresetAtOrigin with dist q₀ y ≥ dist q₀ q'₀ - ε works!
  suffices ∃ y ∈ largeDiameterCoresetAtOrigin P₀ hP₀ ε, dist q₀ q'₀ - ε ≤ dist q₀ y by
    obtain ⟨y, hy, hdist⟩ := this
    refine ⟨Φ.symm y, Finset.mem_image_of_mem Φ.symm hy, ?_⟩
    have h1 : dist q (Φ.symm y) = dist q₀ y := by
      rw [← Φ.dist_eq]; simp [q₀]
    have h2 : dist q₀ q'₀ = dist q q' := Φ.dist_eq q q'
    linarith
  -- Case split on whether q₀ ∈ B₀ = closedBall O (8 log 3).
  by_cases hB0 : q₀ ∈ Metric.closedBall PoincareBall.origin (8 * Real.log 3)
  · -- Case 1: q₀ ∈ B₀. Use the ball grid G!
    obtain ⟨g, hg_net, hdist_q₀g⟩ := exists_ballNet_dist_le hD hε₀ hB0
    set g' := farthestPoint P₀ hP₀ g
    have hg'_in : g' ∈ largeDiameterCoresetAtOrigin P₀ hP₀ ε := by
      unfold largeDiameterCoresetAtOrigin
      simp only [hD, ↓reduceDIte]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hg_net)
    refine ⟨g', hg'_in, ?_⟩
    have h1 : dist g q'₀ ≤ dist g g' := le_dist_farthestPoint P₀ hP₀ g hq'₀_mem
    have h2 : dist g g' ≤ dist g q₀ + dist q₀ g' := dist_triangle g q₀ g'
    have h3 : dist q₀ q'₀ ≤ dist q₀ g + dist g q'₀ := dist_triangle q₀ g q'₀
    rw [dist_comm g q₀] at h2
    linarith
  · -- Case 2: q₀ ∉ B₀, so dist O q₀ > 8 log 3.
    have hq₀_far : 8 * Real.log 3 < dist PoincareBall.origin q₀ := by
      rw [Metric.mem_closedBall, dist_comm, not_le] at hB0
      exact hB0
    have hdiam_ge : 5 ≤ pointSetDiam P := le_trans hΔ₅ (delta1_le_pointSetDiam hP hp₁)
    have h2log3_le : 2 * Real.log 3 ≤ pointSetDiam P := by
      linarith [log_three_lt_six_fifths]
    set γ := PoincareBall.geodesic q' q
    have hγ : TauCeti.IsGeodesicSegment γ q' q := PoincareBall.isGeodesicSegment_geodesic q' q
    obtain ⟨t_m, ht_m, hm_dist⟩ :=
      exists_param_diam_half_sub_delta (by positivity) hP h2log3_le q hγ
    have hm_close : dist (γ t_m) mHat ≤ 7 * Real.log 3 :=
      (lemma_farthest2_poincareBall hP p₁
        (PoincareBall.isGeodesicSegment_geodesic _ _) q hγ ht_m hm_dist).1
    -- Push γ forward through Φ to a geodesic γ₀ from q'₀ to q₀.
    set γ₀ : ℝ → PoincareBall D := fun u => Φ (γ u)
    have hγ₀ : TauCeti.IsGeodesicSegment γ₀ q'₀ q₀ :=
      TauCeti.isGeodesicSegment_of_dist_le
        (by dsimp only [γ₀, q'₀]; rw [hγ.source])
        (by dsimp only [γ₀, q₀]; rw [hγ.target])
        (fun u hu v hv huv => by
          dsimp only [γ₀, q'₀, q₀]
          rw [Φ.dist_eq, Φ.dist_eq, hγ.dist_eq u hu v hv, abs_of_nonpos (by linarith)]
          linarith)
    have hm₀_dist : dist PoincareBall.origin (γ₀ t_m) ≤ 7 * Real.log 3 := by
      dsimp only [γ₀]
      rw [← PoincareBall.mobiusToOrigin_self mHat, Φ.dist_eq, dist_comm]
      exact hm_close
    -- By IVT on u ↦ dist O (γ₀ u) on [t_m, 1], find u_s ∈ [t_m, 1] with dist O (γ₀ u_s) = 7 log 3.
    have hcont : ContinuousOn (fun u => dist PoincareBall.origin (γ₀ u)) (Set.Icc t_m 1) := by
      rw [Metric.continuousOn_iff]
      intro u hu η hη
      refine ⟨η / (dist q'₀ q₀ + 1), by positivity, fun v hv hvu => ?_⟩
      have hu01 : u ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ht_m.1 hu.1, hu.2⟩
      have hv01 : v ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ht_m.1 hv.1, hv.2⟩
      rw [Real.dist_eq] at hvu ⊢
      have hlip : |dist PoincareBall.origin (γ₀ v) - dist PoincareBall.origin (γ₀ u)| ≤
          dist (γ₀ v) (γ₀ u) := by
        rw [dist_comm PoincareBall.origin (γ₀ v), dist_comm PoincareBall.origin (γ₀ u)]
        exact abs_dist_sub_le (γ₀ v) (γ₀ u) PoincareBall.origin
      rw [hγ₀.dist_eq v hv01 u hu01] at hlip
      have hpos : 0 < dist q'₀ q₀ + 1 := by linarith [dist_nonneg (x := q'₀) (y := q₀)]
      have hmul : |v - u| * dist q'₀ q₀ < η / (dist q'₀ q₀ + 1) * (dist q'₀ q₀ + 1) := by
        calc |v - u| * dist q'₀ q₀ ≤ |v - u| * (dist q'₀ q₀ + 1) := by
              nlinarith [abs_nonneg (v - u)]
          _ < η / (dist q'₀ q₀ + 1) * (dist q'₀ q₀ + 1) :=
              mul_lt_mul_of_pos_right hvu hpos
      rw [div_mul_cancel₀ _ hpos.ne'] at hmul
      exact lt_of_le_of_lt hlip hmul
    have h7_mem : 7 * Real.log 3 ∈
        Set.Icc (dist PoincareBall.origin (γ₀ t_m)) (dist PoincareBall.origin (γ₀ 1)) := by
      refine ⟨hm₀_dist, ?_⟩
      rw [hγ₀.target]
      linarith [log_three_gt_one]
    obtain ⟨u_s, hu_s, hs_eq⟩ := intermediate_value_Icc ht_m.2 hcont h7_mem
    have hu_s01 : u_s ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ht_m.1 hu_s.1, hu_s.2⟩
    set s := γ₀ u_s
    -- Distance from q'₀ to s is ≥ diam(P) / 2 - log 3 ≥ 5 / 2 - log 3.
    have hq's_ge : 5 / 2 - Real.log 3 ≤ dist q'₀ s := by
      have h1 : dist q'₀ s = u_s * dist q'₀ q₀ := hγ₀.dist_source_apply hu_s01
      have h2 : dist q'₀ (γ₀ t_m) = t_m * dist q'₀ q₀ := hγ₀.dist_source_apply ht_m
      have h3 : dist q'₀ (γ₀ t_m) = pointSetDiam P / 2 - Real.log 3 := by
        dsimp only [γ₀, q'₀]; rw [Φ.dist_eq]; exact hm_dist
      have hle : t_m * dist q'₀ q₀ ≤ u_s * dist q'₀ q₀ :=
        mul_le_mul_of_nonneg_right hu_s.1 dist_nonneg
      linarith
    -- Pick h ∈ sphereNet D ε within √ε / (8π) of s.
    obtain ⟨h, hh_net, hsh_le⟩ := exists_sphereNet_dist_le hD hε₀ hs_eq
    have hh_origin : dist PoincareBall.origin h = 7 * Real.log 3 := sphereNet_dist_origin hh_net
    have hsqrtε_lt : √ε < 1 := by
      calc √ε < √1 := Real.sqrt_lt_sqrt hε₀.le hε₁
        _ = 1 := Real.sqrt_one
    have hsh_lt_inv : √ε / (8 * Real.pi) < 1 / (8 * Real.pi) :=
      div_lt_div_of_pos_right hsqrtε_lt (by positivity)
    -- Verify d_H(q₀, h) ≥ log 3 and d_H(q'₀, h) ≥ log 3.
    have hq₀h_ge : Real.log 3 ≤ dist q₀ h := by
      have htri := dist_triangle PoincareBall.origin h q₀
      rw [dist_comm h q₀] at htri
      linarith
    have hq'₀h_ge : Real.log 3 ≤ dist q'₀ h := by
      have htri := dist_triangle q'₀ h s
      rw [dist_comm h s] at htri
      linarith [two_log_three_add_inv_eight_pi_le]
    -- Translate by μ_h: q_h = μ_h(q₀), q'_h = μ_h(q'₀).
    set μ := PoincareBall.mobiusToOrigin h
    set q_h := μ q₀
    set q'_h := μ q'₀
    have hOq_h : Real.log 3 ≤ dist PoincareBall.origin q_h := by
      rw [← PoincareBall.mobiusToOrigin_self h, μ.dist_eq, dist_comm]
      exact hq₀h_ge
    have hOq'_h : Real.log 3 ≤ dist PoincareBall.origin q'_h := by
      rw [← PoincareBall.mobiusToOrigin_self h, μ.dist_eq, dist_comm]
      exact hq'₀h_ge
    set γ_h : ℝ → PoincareBall D := fun u => μ (γ₀ u)
    have hγ_h : TauCeti.IsGeodesicSegment γ_h q'_h q_h :=
      TauCeti.isGeodesicSegment_of_dist_le
        (by dsimp only [γ_h, q'_h]; rw [hγ₀.source])
        (by dsimp only [γ_h, q_h]; rw [hγ₀.target])
        (fun u hu v hv huv => by
          dsimp only [γ_h, q'_h, q_h]
          rw [μ.dist_eq, μ.dist_eq, hγ₀.dist_eq u hu v hv, abs_of_nonpos (by linarith)]
          linarith)
    have hhit_h : dist PoincareBall.origin (γ_h u_s) ≤ √ε / (8 * Real.pi) := by
      dsimp only [γ_h]
      rw [← PoincareBall.mobiusToOrigin_self h, μ.dist_eq, dist_comm]
      exact hsh_le
    have hβ_lt : √ε / (8 * Real.pi) < Real.log 3 := by
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have h1 : 1 / (8 * Real.pi) < 1 / 24 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
      linarith [log_three_gt_one]
    -- Apply Lemma 9 (non-strict form) to get ψ = π - ∠ q_h O q'_h ≤ √ε / 2.
    have hψ_le : Real.pi - InnerProductGeometry.angle q_h.val q'_h.val ≤ √ε / 2 := by
      have h9 := lemma_anglegeodesic2_le hOq_h hOq'_h hγ_h.reverse hβ_lt
        ⟨1 - u_s, ⟨by linarith [hu_s01.2], by linarith [hu_s01.1]⟩, by
          rw [sub_sub_cancel]; exact hhit_h⟩
      have h4pi : 4 * Real.pi * (√ε / (8 * Real.pi)) = √ε / 2 := by
        field_simp [Real.pi_pos.ne']; ring
      linarith
    -- Since dist O q'_h ≥ log 3 > 0, q'_h.val ≠ 0, so its cone S in P₀ is nonempty!
    have hq'_h_ne : q'_h.val ≠ 0 := by
      intro h0
      have hd0 : dist PoincareBall.origin q'_h = 0 := by
        rw [PoincareBall.dist_origin_eq_log, h0, norm_zero]; norm_num
      linarith [log_three_gt_one]
    set M_C := coneMesh D ε
    set idx := coneId hD M_C q'_h.val
    set S := P₀.filter fun p => (μ p).val ≠ 0 ∧ coneId hD M_C (μ p).val = idx
    have hq'₀_S : q'₀ ∈ S := Finset.mem_filter.mpr ⟨hq'₀_mem, hq'_h_ne, rfl⟩
    have hS_ne : S.Nonempty := ⟨q'₀, hq'₀_S⟩
    set y := (Finset.exists_max_image S (fun p => dist PoincareBall.origin (μ p)) hS_ne).choose
    have hy_spec :=
      (Finset.exists_max_image S (fun p => dist PoincareBall.origin (μ p)) hS_ne).choose_spec
    have hy_S : y ∈ S := hy_spec.1
    have hy_filter := Finset.mem_filter.mp hy_S
    have hy_coreset : y ∈ largeDiameterCoresetAtOrigin P₀ hP₀ ε := by
      unfold largeDiameterCoresetAtOrigin
      simp only [hD, ↓reduceDIte]
      refine Finset.mem_union_right _ ?_
      rw [Finset.mem_biUnion]
      refine ⟨(h, idx), Finset.mem_product.mpr ⟨hh_net, Finset.mem_univ idx⟩, ?_⟩
      dsimp only
      split_ifs with hS'
      · exact Finset.mem_singleton_self y
      · exact absurd hS_ne hS'
    set c := μ y
    have hc_ge : dist PoincareBall.origin q'_h ≤ dist PoincareBall.origin c := hy_spec.2 q'₀ hq'₀_S
    have hc_ne : c.val ≠ 0 := hy_filter.2.1
    have hcone_eq : coneId hD M_C c.val = coneId hD M_C q'_h.val := hy_filter.2.2
    have hang_c : InnerProductGeometry.angle c.val q'_h.val ≤ √ε / 2 :=
      angle_le_half_sqrt_eps_of_coneId_eq hD hε₀ hc_ne hq'_h_ne hcone_eq
    -- Triangle inequality for angles: π - ∠ q_h O c ≤ ψ + ∠ c O q'_h ≤ √ε < 1.
    set ψ' := Real.pi - InnerProductGeometry.angle q_h.val c.val
    have hψ'_nn : 0 ≤ ψ' := sub_nonneg.mpr (InnerProductGeometry.angle_le_pi _ _)
    have hψ'_le : ψ' ≤ √ε := by
      have htri := InnerProductGeometry.angle_le_angle_add_angle q_h.val c.val q'_h.val
      dsimp only [ψ']
      linarith
    have hψ'_lt : ψ' < 1 := lt_of_le_of_lt hψ'_le hsqrtε_lt
    -- Apply Lemma 7 (`lemma_theta`)!
    have h7 := lemma_theta (u := q_h) (v := c) hψ'_lt
    have hsq_le : ψ' ^ 2 ≤ ε := by
      calc ψ' ^ 2 ≤ (√ε) ^ 2 := by nlinarith
        _ = ε := Real.sq_sqrt hε₀.le
    have htri_q : dist q_h q'_h ≤ dist q_h PoincareBall.origin + dist PoincareBall.origin q'_h :=
      dist_triangle _ _ _
    have hdist_qy : dist q₀ y = dist q_h c := (μ.dist_eq q₀ y).symm
    have hdist_qq' : dist q₀ q'₀ = dist q_h q'_h := (μ.dist_eq q₀ q'₀).symm
    rw [dist_comm q_h PoincareBall.origin] at h7 htri_q
    refine ⟨y, hy_coreset, ?_⟩
    linarith

/-- Cost-instrumented real-RAM algorithm for large-diameter inputs (`Δ₁ ≥ 5`). Counts the exact
number of elementary operations across approximate-diameter centering, ball-net farthest scans,
and sphere-net / cone scans:
`(10 * D + 10) * P.card + ((ballNet D ε).card + (sphereNet D ε).card * |𝒞|) * (6 * D + 8) * P.card`,
which is `O_D(n / ε^D)` with zero hashing assumptions. -/
noncomputable def largeDiameterCoresetAlgo {D : ℕ} (P : Finset (PoincareBall D))
    (hP : P.Nonempty) (p₁ : PoincareBall D) (ε : ℝ) :
    Cslib.Algorithms.Lean.TimeM ℕ (Finset (PoincareBall D)) :=
  ⟨largeDiameterCoreset P hP p₁ ε,
    (10 * D + 10 + ((ballNet D ε).card +
      (sphereNet D ε).card * Fintype.card (ConeIdx D (coneMesh D ε))) * (6 * D + 8)) * P.card⟩

/-- **Lemma 17:** For any fixed dimension `D` and `0 < ε < 1`, given a
nonempty finite set `P` of `n = P.card` points in `𝔹^D` with `p₁ ∈ P` and
`Δ₁ = d_H(p₁, f_P(p₁)) ≥ 5`, we can construct in `O_D(n / ε^D)` time a coreset `P_ε ⊆ P` of
size `O_D(1 / ε^D)` such that for every query point `q ∈ 𝔹^D`, there is `p_ε ∈ P_ε` with
`d_H(q, p_ε) ≥ d_H(q, f_P(q)) - ε`. -/
theorem lemma_far (D : ℕ) :
    ∃ (C_size C_time : ℝ), 0 < C_size ∧ 0 < C_time ∧
      ∀ (P : Finset (PoincareBall D)) (hP : P.Nonempty) (p₁ : PoincareBall D), p₁ ∈ P →
        ∀ (ε : ℝ), 0 < ε → ε < 1 → 5 ≤ delta1 P hP p₁ →
        let res := largeDiameterCoresetAlgo P hP p₁ ε
        res.ret ⊆ P ∧
        (res.ret.card : ℝ) ≤ C_size / ε ^ D ∧
        (res.time : ℝ) ≤ C_time * P.card / ε ^ D ∧
        ∀ q : PoincareBall D, ∃ pε ∈ res.ret,
          dist q (farthestPoint P hP q) - ε ≤ dist q pε := by
  refine ⟨largeCoresetSizeConst D,
    (10 * (D : ℝ) + 10) + largeCoresetSizeConst D * (6 * (D : ℝ) + 8),
    largeCoresetSizeConst_pos D, by have := largeCoresetSizeConst_pos D; positivity, ?_⟩
  intro P hP p₁ hp₁ ε hε₀ hε₁ hΔ₅
  have hD : 0 < D := by
    by_contra h0; push Not at h0
    have hD0 : D = 0 := Nat.eq_zero_of_le_zero h0
    subst hD0
    have heq : p₁ = farthestPoint P hP p₁ := by ext i; exact Fin.elim0 i
    have h0' : delta1 P hP p₁ = 0 := by rw [delta1_eq, ← heq, dist_self]
    linarith
  refine ⟨largeDiameterCoreset_subset hP p₁ ε,
    card_largeDiameterCoreset_le hD hP p₁ hε₀ hε₁, ?_,
    fun q => largeDiameterCoreset_approx hP hp₁ hε₀ hε₁ hΔ₅ q⟩
  -- Bound the explicit real-RAM operation count by C_time * P.card / ε^D.
  change (((10 * D + 10 + ((ballNet D ε).card +
      (sphereNet D ε).card * Fintype.card (ConeIdx D (coneMesh D ε))) * (6 * D + 8)) *
      P.card : ℕ) : ℝ) ≤ _
  push_cast
  have h1 := ballNet_card_le hD hε₀ hε₁
  have h2 := sphereNet_mul_cones_le hD hε₀ hε₁
  have hsum : ((ballNet D ε).card : ℝ) +
      ((sphereNet D ε).card : ℝ) * (Fintype.card (ConeIdx D (coneMesh D ε)) : ℝ) ≤
      largeCoresetSizeConst D / ε ^ D := by
    have h3 : (0 : ℝ) ≤ 1 / ε ^ D := by positivity
    calc ((ballNet D ε).card : ℝ) +
          ((sphereNet D ε).card : ℝ) * (Fintype.card (ConeIdx D (coneMesh D ε)) : ℝ)
        ≤ (13131 * √(D : ℝ) + 1) ^ D / ε ^ D +
            (2 * (D : ℝ)) ^ 2 *
              ((35040 * Real.pi + 2) * (8 * Real.pi + 2) * (D : ℝ)) ^ (D - 1) / ε ^ D +
            1 / ε ^ D := by linarith
      _ = largeCoresetSizeConst D / ε ^ D := by unfold largeCoresetSizeConst; ring
  have hεD_le : ε ^ D ≤ 1 := pow_le_one₀ hε₀.le hε₁.le
  have hεD_pos : 0 < ε ^ D := pow_pos hε₀ D
  have h1_le_inv : (1 : ℝ) ≤ 1 / ε ^ D := (one_le_div hεD_pos).mpr hεD_le
  have hfactor : (10 * (D : ℝ) + 10) +
      (((ballNet D ε).card : ℝ) +
        ((sphereNet D ε).card : ℝ) * (Fintype.card (ConeIdx D (coneMesh D ε)) : ℝ)) *
        (6 * (D : ℝ) + 8) ≤
      ((10 * (D : ℝ) + 10) + largeCoresetSizeConst D * (6 * (D : ℝ) + 8)) / ε ^ D := by
    have ha : (10 * (D : ℝ) + 10) ≤ (10 * (D : ℝ) + 10) / ε ^ D := by
      calc (10 * (D : ℝ) + 10) = (10 * (D : ℝ) + 10) * 1 := (mul_one _).symm
        _ ≤ (10 * (D : ℝ) + 10) * (1 / ε ^ D) := by gcongr
        _ = (10 * (D : ℝ) + 10) / ε ^ D := by ring
    have hb : (((ballNet D ε).card : ℝ) +
        ((sphereNet D ε).card : ℝ) * (Fintype.card (ConeIdx D (coneMesh D ε)) : ℝ)) *
        (6 * (D : ℝ) + 8) ≤
        largeCoresetSizeConst D * (6 * (D : ℝ) + 8) / ε ^ D := by
      calc _ ≤ (largeCoresetSizeConst D / ε ^ D) * (6 * (D : ℝ) + 8) := by gcongr
        _ = largeCoresetSizeConst D * (6 * (D : ℝ) + 8) / ε ^ D := by ring
    calc _ ≤ (10 * (D : ℝ) + 10) / ε ^ D +
            largeCoresetSizeConst D * (6 * (D : ℝ) + 8) / ε ^ D := add_le_add ha hb
      _ = ((10 * (D : ℝ) + 10) + largeCoresetSizeConst D * (6 * (D : ℝ) + 8)) / ε ^ D := by ring
  calc ((10 * (D : ℝ) + 10 + (((ballNet D ε).card : ℝ) +
          ((sphereNet D ε).card : ℝ) * (Fintype.card (ConeIdx D (coneMesh D ε)) : ℝ)) *
          (6 * (D : ℝ) + 8)) * (P.card : ℝ))
      ≤ (((10 * (D : ℝ) + 10) + largeCoresetSizeConst D * (6 * (D : ℝ) + 8)) / ε ^ D) *
          (P.card : ℝ) := mul_le_mul_of_nonneg_right hfactor (Nat.cast_nonneg _)
    _ = ((10 * (D : ℝ) + 10) + largeCoresetSizeConst D * (6 * (D : ℝ) + 8)) *
          (P.card : ℝ) / ε ^ D := by ring

/-! ### Main Theorem (Theorem 18) -/

/-- Unified coreset algorithm combining Sections 3 and 6: chooses an arbitrary pivot `p₁ ∈ P`,
computes `Δ₁ = d_H(p₁, f_P(p₁))`, and dispatches to `smallDiameterCoresetAlgo` with `ε' = ε / 10`
when `Δ₁ ≤ 5`, or to `largeDiameterCoresetAlgo` with `ε` when `Δ₁ > 5`. -/
noncomputable def coresetAlgo {D : ℕ} (P : Finset (PoincareBall D))
    (hP : P.Nonempty) (ε : ℝ) :
    Cslib.Algorithms.Lean.TimeM ℕ (Finset (PoincareBall D)) := by
  classical
  let p₁ := hP.choose
  exact
    if delta1 P hP p₁ ≤ 5 then
      smallDiameterCoresetAlgo P hP p₁ (ε / 10)
    else
      largeDiameterCoresetAlgo P hP p₁ ε

/-- **Theorem 18:** For any fixed dimension `D` and `0 < ε < 1`, given a
nonempty finite set `P` of `n = P.card` points in `𝔹^D`, `coresetAlgo P hP ε` constructs in
`O_D(n / ε^D)` time a coreset `P_ε ⊆ P` of size `O_D(1 / ε^D)` such that for every query point
`q ∈ 𝔹^D`, there is `p_ε ∈ P_ε` satisfying simultaneously
`d_H(q, p_ε) ≥ d_H(q, f_P(q)) - ε` and `d_H(q, p_ε) ≥ (1 - ε) d_H(q, f_P(q))`. -/
theorem theorem_faralgo (D : ℕ) :
    ∃ (C_size C_time : ℝ), 0 < C_size ∧ 0 < C_time ∧
      ∀ (P : Finset (PoincareBall D)) (hP : P.Nonempty) (ε : ℝ),
        0 < ε → ε < 1 →
        let res := coresetAlgo P hP ε
        res.ret ⊆ P ∧
        (res.ret.card : ℝ) ≤ C_size / ε ^ D ∧
        (res.time : ℝ) ≤ C_time * P.card / ε ^ D ∧
        ∀ q : PoincareBall D, ∃ pε ∈ res.ret,
          dist q (farthestPoint P hP q) - ε ≤ dist q pε ∧
          (1 - ε) * dist q (farthestPoint P hP q) ≤ dist q pε := by
  obtain ⟨Cs_s, Ct_s, hCs_s, hCt_s, hsmall⟩ := lemma_small D
  obtain ⟨Cs_f, Ct_f, hCs_f, hCt_f, hfar⟩ := lemma_far D
  refine ⟨max (Cs_s * 10 ^ D) Cs_f, max Ct_s Ct_f,
    lt_of_lt_of_le hCs_f (le_max_right _ _), lt_of_lt_of_le hCt_f (le_max_right _ _), ?_⟩
  intro P hP ε hε₀ hε₁
  set p₁ := hP.choose
  have hp₁ : p₁ ∈ P := hP.choose_spec
  have hεD_pos : 0 < ε ^ D := pow_pos hε₀ D
  have hεD_le : ε ^ D ≤ 1 := pow_le_one₀ hε₀.le hε₁.le
  dsimp only [coresetAlgo]
  split_ifs with hΔ₅
  · -- Small-diameter branch: Δ₁ ≤ 5, run Lemma 5 with ε' = ε / 10.
    have hε'₀ : 0 < ε / 10 := by linarith
    have hε'₁ : ε / 10 < 1 := by linarith
    obtain ⟨hsub, hcard, htime, happrox⟩ := hsmall P hP p₁ hp₁ (ε / 10) hε'₀ hε'₁ hΔ₅
    refine ⟨hsub, ?_, ?_, ?_⟩
    · calc ((smallDiameterCoresetAlgo P hP p₁ (ε / 10)).ret.card : ℝ)
          ≤ Cs_s / (ε / 10) ^ D := hcard
        _ = (Cs_s * 10 ^ D) / ε ^ D := by rw [div_pow]; field_simp [hεD_pos.ne']
        _ ≤ max (Cs_s * 10 ^ D) Cs_f / ε ^ D :=
            div_le_div_of_nonneg_right (le_max_left _ _) hεD_pos.le
    · have h1_le_inv : (1 : ℝ) ≤ 1 / ε ^ D := (one_le_div hεD_pos).mpr hεD_le
      calc ((smallDiameterCoresetAlgo P hP p₁ (ε / 10)).time : ℝ)
          ≤ Ct_s * P.card := htime
        _ ≤ max Ct_s Ct_f * P.card :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
        _ = (max Ct_s Ct_f * P.card) * 1 := (mul_one _).symm
        _ ≤ (max Ct_s Ct_f * P.card) * (1 / ε ^ D) := by gcongr
        _ = max Ct_s Ct_f * P.card / ε ^ D := by ring
    · intro q
      obtain ⟨pε, hpε, hmult, hadd⟩ := happrox q
      have hΔ0 : 0 ≤ delta1 P hP p₁ := delta1_nonneg P hP p₁
      have hadd' : dist q (farthestPoint P hP q) - ε ≤ dist q pε := by nlinarith
      have hmult' : (1 - ε) * dist q (farthestPoint P hP q) ≤ dist q pε := by
        nlinarith [dist_nonneg (x := q) (y := farthestPoint P hP q)]
      exact ⟨pε, hpε, hadd', hmult'⟩
  · -- Large-diameter branch: Δ₁ > 5, run Lemma 17 with ε.
    push Not at hΔ₅
    obtain ⟨hsub, hcard, htime, happrox⟩ := hfar P hP p₁ hp₁ ε hε₀ hε₁ hΔ₅.le
    refine ⟨hsub, ?_, ?_, ?_⟩
    · exact le_trans hcard (div_le_div_of_nonneg_right (le_max_right _ _) hεD_pos.le)
    · exact le_trans htime (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)) hεD_pos.le)
    · intro q
      obtain ⟨pε, hpε, hadd⟩ := happrox q
      have hhalf : delta1 P hP p₁ / 2 ≤ dist q (farthestPoint P hP q) := lemma_half hP hp₁ q
      have hge1 : (1 : ℝ) ≤ dist q (farthestPoint P hP q) := by linarith
      have hmult : (1 - ε) * dist q (farthestPoint P hP q) ≤ dist q pε := by nlinarith
      exact ⟨pε, hpε, hadd, hmult⟩

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Non-degenerate 3-point witness in `𝔹^2` satisfying all hypotheses of Lemma 5 (`Δ₁ ≤ 5`)
and Theorem 18 (`theorem_faralgo`) with `ε = 1 / 2`. -/
theorem witness_small_diameter_poincare2 :
    ∃ (P : Finset (PoincareBall 2)) (hP : P.Nonempty) (p₁ : PoincareBall 2),
      p₁ ∈ P ∧ P.card = 3 ∧ 0 < delta1 P hP p₁ ∧ delta1 P hP p₁ ≤ 5 := by
  classical
  let v₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
  let v₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1 / 2]
  have hv₁ : ‖v₁‖ = 1 / 2 := by
    rw [EuclideanSpace.norm_eq]; simp [v₁, Fin.sum_univ_two]
  have hv₂ : ‖v₂‖ = 1 / 2 := by
    rw [EuclideanSpace.norm_eq]; simp [v₂, Fin.sum_univ_two]
  let p₀ : PoincareBall 2 := PoincareBall.origin
  let p₁ : PoincareBall 2 := ⟨v₁, by rw [hv₁]; norm_num⟩
  let p₂ : PoincareBall 2 := ⟨v₂, by rw [hv₂]; norm_num⟩
  have h01 : p₀ ≠ p₁ := fun h => by
    have := congrArg (fun x : PoincareBall 2 => x.val.ofLp 0) h
    simp [p₀, p₁, PoincareBall.val_origin, v₁] at this
  have h02 : p₀ ≠ p₂ := fun h => by
    have := congrArg (fun x : PoincareBall 2 => x.val.ofLp 1) h
    simp [p₀, p₂, PoincareBall.val_origin, v₂] at this
  have h12 : p₁ ≠ p₂ := fun h => by
    have := congrArg (fun x : PoincareBall 2 => x.val.ofLp 0) h
    simp [p₁, p₂, v₁, v₂] at this
  let P : Finset (PoincareBall 2) := {p₀, p₁, p₂}
  have hP : P.Nonempty := ⟨p₀, by simp [P]⟩
  have hcard : P.card = 3 := by
    simp [P, Finset.card_insert_of_notMem, h01, h02, h12]
  have hd01 : dist p₀ p₁ = Real.log 3 := by
    rw [show p₀ = PoincareBall.origin from rfl, PoincareBall.dist_origin_eq_log,
      show p₁.val = v₁ from rfl, hv₁]; norm_num
  have hd02 : dist p₀ p₂ = Real.log 3 := by
    rw [show p₀ = PoincareBall.origin from rfl, PoincareBall.dist_origin_eq_log,
      show p₂.val = v₂ from rfl, hv₂]; norm_num
  have hΔ_ge : Real.log 3 ≤ delta1 P hP p₀ := by
    rw [delta1_eq, ← hd01]; exact le_dist_farthestPoint P hP p₀ (by simp [P])
  have hΔ_le : delta1 P hP p₀ ≤ Real.log 3 := by
    rw [delta1_eq]
    have hmem := farthestPoint_mem P hP p₀
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h
    · rw [h, dist_self]; exact (Real.log_pos (by norm_num)).le
    · rw [h, hd01]
    · rw [h, hd02]
  refine ⟨P, hP, p₀, by simp [P], hcard, by linarith [log_three_gt_one],
    by linarith [log_three_lt_six_fifths]⟩

/-- Non-degenerate 3-point witness in `𝔹^2` satisfying all hypotheses of Lemma 17 (`Δ₁ ≥ 5`)
and Theorem 18 (`theorem_faralgo`) with `ε = 1 / 2`. -/
theorem witness_large_diameter_poincare2 :
    ∃ (P : Finset (PoincareBall 2)) (hP : P.Nonempty) (p₁ : PoincareBall 2),
      p₁ ∈ P ∧ P.card = 3 ∧ 5 ≤ delta1 P hP p₁ := by
  classical
  let v₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![149 / 150, 0]
  let v₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1 / 2]
  have hv₁ : ‖v₁‖ = 149 / 150 := by
    rw [EuclideanSpace.norm_eq]
    simpa [v₁, Fin.sum_univ_two] using Real.sqrt_sq (show (0 : ℝ) ≤ 149 / 150 by norm_num)
  have hv₂ : ‖v₂‖ = 1 / 2 := by
    rw [EuclideanSpace.norm_eq]; simp [v₂, Fin.sum_univ_two]
  let p₀ : PoincareBall 2 := PoincareBall.origin
  let p₁ : PoincareBall 2 := ⟨v₁, by rw [hv₁]; norm_num⟩
  let p₂ : PoincareBall 2 := ⟨v₂, by rw [hv₂]; norm_num⟩
  have h01 : p₀ ≠ p₁ := fun h => by
    have := congrArg (fun x : PoincareBall 2 => x.val.ofLp 0) h
    simp [p₀, p₁, PoincareBall.val_origin, v₁] at this
    norm_num at this
  have h02 : p₀ ≠ p₂ := fun h => by
    have := congrArg (fun x : PoincareBall 2 => x.val.ofLp 1) h
    simp [p₀, p₂, PoincareBall.val_origin, v₂] at this
  have h12 : p₁ ≠ p₂ := fun h => by
    have := congrArg (fun x : PoincareBall 2 => x.val.ofLp 0) h
    simp [p₁, p₂, v₁, v₂] at this
  let P : Finset (PoincareBall 2) := {p₀, p₁, p₂}
  have hP : P.Nonempty := ⟨p₀, by simp [P]⟩
  have hcard : P.card = 3 := by
    simp [P, Finset.card_insert_of_notMem, h01, h02, h12]
  have hd01 : dist p₀ p₁ = Real.log 299 := by
    rw [show p₀ = PoincareBall.origin from rfl, PoincareBall.dist_origin_eq_log,
      show p₁.val = v₁ from rfl, hv₁]; norm_num
  have hlog299 : (5 : ℝ) ≤ Real.log 299 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have hexp1 : Real.exp 1 < 2.719 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpow : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    have h1 : Real.exp 1 ^ 5 < (2.719 : ℝ) ^ 5 :=
      pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by norm_num)
    linarith [show (2.719 : ℝ) ^ 5 < 299 by norm_num]
  have hΔ_ge : Real.log 299 ≤ delta1 P hP p₀ := by
    rw [delta1_eq, ← hd01]; exact le_dist_farthestPoint P hP p₀ (by simp [P])
  exact ⟨P, hP, p₀, by simp [P], hcard, le_trans hlog299 hΔ_ge⟩

end Papers.arxiv_2510_27491

end
